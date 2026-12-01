module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Finite convex occupations and zero excess coordinates -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace DeterministicGame

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def combinationData (C : Set V) (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → V)) :=
  (Set.pi Set.univ (fun _ : Fin n ↦ Icc (0 : ℝ) 1) ∩ {w | ∑ j, w j = 1}) ×ˢ
    Set.pi Set.univ (fun _ : Fin n ↦ C)

private def combination (n : ℕ) (p : (Fin n → ℝ) × (Fin n → V)) : V :=
  ∑ j, p.1 j • p.2 j

private theorem continuous_combination (n : ℕ) : Continuous (combination (V := V) n) :=
  continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)

omit [NormedSpace ℝ V] in
private theorem compact_combinationData {C : Set V} (hC : IsCompact C) (n : ℕ) :
    IsCompact (combinationData C n) :=
  ((isCompact_univ_pi (fun _ ↦ isCompact_Icc)).inter_right
    (isClosed_eq (continuous_finsetSum _ (fun j _ ↦ continuous_apply j)) continuous_const)).prod
      (isCompact_univ_pi (fun _ ↦ hC))

/-- In finite dimension, the convex hull of a compact feature set is
compact. Carathéodory bounds the number of modes uniformly. -/
theorem isCompact_real_convexHull [FiniteDimensional ℝ V] {C : Set V} (hC : IsCompact C) :
    IsCompact (convexHull ℝ C) := by
  classical
  let d := Module.finrank ℝ V + 1
  have he : convexHull ℝ C =
      ⋃ j : Fin (d+1), (combination j.val) '' combinationData C j.val := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨J, hJ, z, w, hz, hind, hw, hsum, heq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hy
      let _ : Fintype J := hJ
      have hcard : Fintype.card J ≤ d := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let j : Fin (d+1) := ⟨Fintype.card J, Nat.lt_succ_of_le hcard⟩
      let e := Fintype.equivFin J
      let ww : Fin j.val → ℝ := w ∘ e.symm
      let zz : Fin j.val → V := z ∘ e.symm
      have hw₁ (i : J) : w i ≤ 1 :=
        (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ (hw k).le)
          (Finset.mem_univ i)).trans_eq hsum
      refine ⟨j, (ww, zz), ?_, ?_⟩
      · exact ⟨⟨fun k _ ↦ ⟨(hw _).le, hw₁ _⟩, (e.symm.sum_comp w).trans hsum⟩,
          fun k _ ↦ hz (Set.mem_range_self (e.symm k))⟩
      · exact (e.symm.sum_comp (fun i ↦ w i • z i)).trans heq
    · rintro ⟨j, p, hp, rfl⟩
      exact mem_convexHull_of_exists_fintype p.1 p.2
        (fun k ↦ (hp.1.1 k (Set.mem_univ k)).1) hp.1.2
        (fun k ↦ hp.2 k (Set.mem_univ k)) rfl
  rw [he]
  exact isCompact_iUnion (fun j ↦ (compact_combinationData hC j.val).image
    (continuous_combination j.val))

/-- A nonnegative linear excess that vanishes in an occupation vanishes on
every positively weighted mode of some finite representation. -/
theorem mem_convexHull_zero_excess {C : Set V} {y : V} (hy : y ∈ convexHull ℝ C)
    (f : V →ₗ[ℝ] ℝ) (hf : ∀ x ∈ C, 0 ≤ f x) (hz : f y = 0) :
    y ∈ convexHull ℝ (C ∩ {x | f x = 0}) := by
  classical
  obtain ⟨J, hJ, z, w, hmem, _, hw, hs, he⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let _ : Fintype J := hJ
  refine mem_convexHull_of_exists_fintype w z (fun j ↦ (hw j).le) hs (fun j ↦ ?_) he
  have hzj (j : J) : z j ∈ C := hmem (Set.mem_range_self j)
  refine ⟨hzj j, ?_⟩
  have hd : (∑ i, w i * f (z i)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg f he).trans hz
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun k _ ↦ mul_nonneg (hw k).le (hf _ (hzj k))) (Finset.mem_univ j)
  rw [hd] at h
  exact (nonpos_of_mul_nonpos_right h (hw j)).antisymm (hf _ (hzj j))

#print axioms isCompact_real_convexHull
#print axioms mem_convexHull_zero_excess

def empiricalVector {Ω : Type} (x : ℕ → Ω → V) (N : ℕ) (ω : Ω) : V :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.range N, x n ω

theorem empiricalVector_mem_convexHull {Ω : Type} {C : Set V}
    (x : ℕ → Ω → V) (hx : ∀ n ω, x n ω ∈ C)
    (N : ℕ) (hN : 0 < N) (ω : Ω) :
    empiricalVector x N ω ∈ convexHull ℝ C := by
  have hN' := (Nat.cast_pos.mpr hN : 0 < (N : ℝ))
  refine mem_convexHull_of_exists_fintype (ι := Fin N) (fun _ ↦ (N : ℝ)⁻¹)
    (fun j ↦ x j ω) (fun _ ↦ inv_nonneg.mpr hN'.le) ?_ (fun j ↦ hx j ω) ?_
  · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN'.ne']
  · rw [← Finset.smul_sum]
    exact congrArg ((N : ℝ)⁻¹ • ·) (Fin.sum_univ_eq_sum_range (fun n ↦ x n ω) N)

theorem integrable_empiricalVector {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : Set V} (hC : IsCompact C)
    (x : ℕ → Ω → V) (hx : ∀ n ω, x n ω ∈ C) (hm : ∀ n, StronglyMeasurable (x n)) (N : ℕ) :
    Integrable (empiricalVector x N) μ := by
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  have hi (n : ℕ) : Integrable (x n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _ (hx n ω))
  exact Integrable.smul ((N : ℝ)⁻¹) (integrable_finsetSum _ fun n _ ↦ hi n)

theorem mean_empiricalVector_mem_convexHull [FiniteDimensional ℝ V] [CompleteSpace V]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Set V} (hC : IsCompact C) (x : ℕ → Ω → V)
    (hx : ∀ n ω, x n ω ∈ C) (hm : ∀ n, StronglyMeasurable (x n)) (N : ℕ) (hN : 0 < N) :
    (∫ ω, empiricalVector x N ω ∂μ) ∈ convexHull ℝ C :=
  (convex_convexHull ℝ C).integral_mem (isCompact_real_convexHull hC).isClosed
    (ae_of_all _ (empiricalVector_mem_convexHull x hx N hN))
    (integrable_empiricalVector hC x hx hm N)

#print axioms mean_empiricalVector_mem_convexHull


/-- Limits of convex combinations with atoms in a common compact set.
A condition on each subsequential atom limit suffices because the number
of atoms is bounded uniformly by the feature dimension. -/
theorem mem_convexHull_of_compact_atom_limits [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsCompact K) (C : ℕ → Set V) (D : Set V)
    (hsub : ∀ n, C n ⊆ K)
    (atom : ∀ (φ : ℕ → ℕ) (z : ℕ → V) (v : V), StrictMono φ →
      (∀ n, z n ∈ C (φ n)) → Tendsto z atTop (𝓝 v) → v ∈ D)
    (y : ℕ → V) (v : V) (hy : ∀ n, y n ∈ convexHull ℝ (C n))
    (hconv : Tendsto y atTop (𝓝 v)) : v ∈ convexHull ℝ D := by
  classical
  let d := Module.finrank ℝ V + 1
  have rep (n : ℕ) : ∃ j : Fin (d+1), ∃ p ∈ combinationData (C n) j.val,
      combination j.val p = y n := by
    obtain ⟨J, hJ, z, w, hz, hind, hw, hsum, heq⟩ :=
      eq_pos_convex_span_of_mem_convexHull (hy n)
    let _ : Fintype J := hJ
    have hcard : Fintype.card J ≤ d := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let j : Fin (d+1) := ⟨Fintype.card J, Nat.lt_succ_of_le hcard⟩
    let e := Fintype.equivFin J
    let ww : Fin j.val → ℝ := w ∘ e.symm
    let zz : Fin j.val → V := z ∘ e.symm
    have hw₁ (i : J) : w i ≤ 1 :=
      (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) ↦ (hw k).le)
        (Finset.mem_univ i)).trans_eq hsum
    refine ⟨j, (ww, zz), ?_, ?_⟩
    · exact ⟨⟨fun k _ ↦ ⟨(hw _).le, hw₁ _⟩, (e.symm.sum_comp w).trans hsum⟩,
        fun k _ ↦ hz (Set.mem_range_self (e.symm k))⟩
    · exact (e.symm.sum_comp (fun i ↦ w i • z i)).trans heq
  obtain ⟨j, hj⟩ := frequently_exists.mp ((Eventually.of_forall rep).frequently (f := atTop))
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop hj
  choose p hp he using hp
  have mem (n : ℕ) : p n ∈ combinationData K j.val :=
    ⟨(hp n).1, fun k hk ↦ hsub (φ n) ((hp n).2 k hk)⟩
  obtain ⟨p₀, hp₀, ψ, hψ, hlim⟩ := (compact_combinationData hK j.val).isSeqCompact mem
  have hlim' : Tendsto (fun n ↦ combination j.val (p (ψ n))) atTop
      (𝓝 (combination j.val p₀)) := (continuous_combination j.val).continuousAt.tendsto.comp hlim
  have hyv : Tendsto (fun n ↦ combination j.val (p (ψ n))) atTop (𝓝 v) :=
    (hconv.comp (hφ.comp hψ).tendsto_atTop).congr
      (fun n ↦ (he (ψ n)).symm)
  have eq := tendsto_nhds_unique hlim' hyv
  refine mem_convexHull_of_exists_fintype p₀.1 p₀.2
    (fun k ↦ (hp₀.1.1 k (Set.mem_univ k)).1) hp₀.1.2 (fun k ↦ ?_) eq
  exact atom (φ ∘ ψ) (fun n ↦ (p (ψ n)).2 k) (p₀.2 k) (hφ.comp hψ)
    (fun n ↦ (hp (ψ n)).2 k (Set.mem_univ k))
    (((continuous_apply k).comp continuous_snd).continuousAt.tendsto.comp hlim)

#print axioms mem_convexHull_of_compact_atom_limits

end

end DeterministicGame
