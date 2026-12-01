module

public import DeterministicGame.NominalTreePrice
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # A measurable version of the finite nominal-tree price -/

@[expose] public section

open StochasticGame Set Filter
open scoped Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

private theorem sum_charge_raise (w W F : I → ℝ) :
    (∑ i, (W i - F i)) = (∑ i, (w i - F i)) + (∑ i, (W i - w i)) := by
  simp only [Finset.sum_sub_distrib]
  ring

/-- Only the root ceiling is raised, while all child prices and all
terminal values remain the same. -/
theorem NominalTreeCost.raise_root {M : ℝ} {m : I → S → ℝ} {s : S} {w W : I → ℝ} {c : ℝ}
    (T : NominalTreeCost G M m s w c) (h : ∀ i, w i ≤ W i) :
    NominalTreeCost G M m s W (c + ∑ i, (W i - w i)) := by
  cases T with
  | timeout hw =>
    convert NominalTreeCost.timeout (G := G) (M := M) (s := s) (fun i ↦ (hw i).trans (h i)) using 1
    simp only [Finset.sum_sub_distrib]
    ring
  | good hs hz hw cap =>
    convert NominalTreeCost.good hs hz (fun i ↦ (hw i).trans (h i)) (fun i ↦ (cap i).trans (h i)) using 1
    exact (sum_charge_raise w W _).symm
  | branch σ Z v hw cap child =>
    convert NominalTreeCost.branch σ Z v (fun i ↦ (hw i).trans (h i))
      (fun i ↦ (cap i).trans (h i)) child using 1
    simp only [Finset.sum_sub_distrib]
    ring

/-- Subtracting the sum of the coordinates makes the infimum antitone on
each upper orthant. -/
theorem normalized_price_antitone (M : ℝ) (m : I → S → ℝ) (s : S) {w W : I → ℝ}
    (hw : ∀ i, m i s ≤ w i) (h : ∀ i, w i ≤ W i) :
    nominalTreePrice G M m s W - ∑ i, W i ≤ nominalTreePrice G M m s w - ∑ i, w i := by
  apply le_of_forall_pos_le_add
  intro e he
  have nonempty : {v | NominalTreeCost G M m s w v}.Nonempty := ⟨_, NominalTreeCost.timeout hw⟩
  obtain ⟨c, hc, hs⟩ := exists_lt_of_csInf_lt nonempty
    (show nominalTreePrice G M m s w < nominalTreePrice G M m s w + e by linarith)
  have le := nominalTreePrice_le_cost G (hc.raise_root h)
  simp only [Finset.sum_sub_distrib] at le
  linarith only [le,hs]

def orthant (m : I → S → ℝ) (s : S) : Set (I → ℝ) :=
  {w | ∀ i, m i s ≤ w i}

def shiftedCeiling (n : ℕ) (w : I → ℝ) : I → ℝ :=
  fun i ↦ w i + 1 / (n + 1 : ℝ)

def normalizedNominalSlice (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) (n : ℕ) : ℝ :=
  nominalTreePrice G M m s (shiftedCeiling n w) - ∑ i, shiftedCeiling n w i

/-- The limit of nominal prices under common, vanishing upward shifts.
This version has a lower semicontinuous representative on its orthant. -/
def rightNominalPrice (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : ℝ :=
  (⨆ n : ℕ, normalizedNominalSlice (G := G) M m s w n) + ∑ i, w i

omit [Fintype I] [Fintype S] in
private theorem above_mem {m : I → S → ℝ} {s : S} {w : I → ℝ} (hw : w ∈ orthant m s) (n : ℕ) :
    shiftedCeiling n w ∈ orthant m s :=
  fun i ↦ (hw i).trans (le_add_of_nonneg_right (by positivity))

private theorem slice_bdd (M : ℝ) (m : I → S → ℝ) (s : S) {w : I → ℝ} (hw : w ∈ orthant m s) :
    BddAbove (range (normalizedNominalSlice (G := G) M m s w)) := by
  refine ⟨1 - ∑ i, m i s, ?_⟩
  rintro _ ⟨n,rfl⟩
  have hl := nominalTreePrice_le_cost G (M := M) (NominalTreeCost.timeout (above_mem hw n))
  simp only [Finset.sum_sub_distrib] at hl
  dsimp only [normalizedNominalSlice]
  linarith only [hl]

private theorem slice_mono (M : ℝ) (m : I → S → ℝ) (s : S) {w : I → ℝ} (hw : w ∈ orthant m s) :
    Monotone (normalizedNominalSlice (G := G) M m s w) := by
  intro k n hk
  apply normalized_price_antitone M m s (above_mem hw n)
  intro i
  have hcast : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  have hdiv : (1 : ℝ) / (n+1) ≤ 1 / (k+1) := one_div_le_one_div_of_le (by positivity) hcast
  exact add_le_add_right hdiv (w i)

theorem tendsto_rightNominalPrice (M : ℝ) (m : I → S → ℝ) (s : S)
    {w : I → ℝ} (hw : w ∈ orthant m s) :
    Tendsto (fun n ↦ nominalTreePrice G M m s (shiftedCeiling n w)) atTop
      (𝓝 (rightNominalPrice (G := G) M m s w)) := by
  have h := tendsto_atTop_ciSup (slice_mono (G := G) M m s hw) (slice_bdd (G := G) M m s hw)
  have each (i : I) : Tendsto (fun n ↦ shiftedCeiling n w i) atTop (𝓝 (w i)) := by
    have hc : Tendsto (fun _ : ℕ ↦ w i) atTop (𝓝 (w i)) := tendsto_const_nhds
    simpa only [shiftedCeiling, add_zero] using hc.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := tendsto_finsetSum Finset.univ (fun i _ ↦ each i)
  have both := h.add hs
  change Tendsto (fun n ↦ normalizedNominalSlice (G := G) M m s w n + ∑ i, shiftedCeiling n w i) atTop
    (𝓝 (rightNominalPrice (G := G) M m s w)) at both
  simpa only [normalizedNominalSlice, sub_add_cancel] using both

/-- The diagonal right limit has relatively open strict superlevel sets.
The original price may have jumps on the faces of an orthant. -/
theorem rightNominalPrice_lowerSemicontinuousOn (M : ℝ) (m : I → S → ℝ) (s : S) :
    LowerSemicontinuousOn (rightNominalPrice (G := G) M m s) (orthant m s) := by
  have main : LowerSemicontinuousOn
      (fun w ↦ ⨆ n : ℕ, normalizedNominalSlice (G := G) M m s w n) (orthant m s) := by
    apply lowerSemicontinuousOn_iff.2
    intro w hw r hr
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hr
    let δ := (1 : ℝ) / (n+1) / 2
    have δpos : 0 < δ := by dsimp [δ]; positivity
    let k := 2*n+1
    have half : (1 : ℝ)/(k+1) = δ := by
      dsimp [k, δ]
      push_cast
      field_simp
      ring
    have near (i : I) : ∀ᶠ u in 𝓝 w, u i < w i + δ :=
      ((continuous_apply i).tendsto w).eventually (gt_mem_nhds (by linarith only [δpos]))
    have allNear : ∀ᶠ u in 𝓝[orthant m s] w, ∀ i, u i < w i + δ :=
      (Filter.eventually_all.2 near).filter_mono nhdsWithin_le_nhds
    filter_upwards [allNear, self_mem_nhdsWithin] with u hu huv
    have cmp (i : I) : shiftedCeiling k u i ≤ shiftedCeiling n w i := by
      change u i + 1/(k+1 : ℝ) ≤ w i + 1/(n+1 : ℝ)
      rw [half]
      have hd : 2 * δ = 1/(n+1 : ℝ) := by dsimp [δ]; ring
      linarith only [hu i, hd]
    have bound := normalized_price_antitone (G := G) M m s (above_mem huv k) cmp
    exact hn.trans_le (bound.trans (le_ciSup (slice_bdd (G := G) M m s huv) k))
  have hc : Continuous (fun w : I → ℝ ↦ ∑ i, w i) := by fun_prop
  exact main.add hc.continuousOn.lowerSemicontinuousOn

/-- The right-limit version preserves a positive margin throughout its
orthant. -/
theorem rightNominalPrice_margin (M : ℝ) (m : I → S → ℝ) (s : S)
    (margin : ℝ) (pos : ∀ w ∈ orthant m s, margin ≤ nominalTreePrice G M m s w)
    (w : I → ℝ) (hw : w ∈ orthant m s) :
    margin ≤ rightNominalPrice (G := G) M m s w :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_rightNominalPrice M m s hw)
    (fun n ↦ pos _ (above_mem hw n))

private theorem tendsto_translated (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ)
    (hw : w ∈ orthant m s) :
    Tendsto (fun n : ℕ ↦ nominalTreePrice G M m s (shiftedCeiling n w) -
      ∑ _i : I, (1 : ℝ)/(n+1)) atTop (𝓝 (rightNominalPrice (G := G) M m s w)) := by
  have h := (tendsto_rightNominalPrice (G := G) M m s hw).sub
    (tendsto_finsetSum (Finset.univ : Finset I) (fun _ _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat))
  simpa only [Finset.sum_const_zero, sub_zero] using h

/-- Upward translation and subtraction of the shift preserve the nominal
inequalities after taking the right limit. -/
theorem rightNominalPrice_translated (M : ℝ) (m : I → S → ℝ) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    let U (s : S) (w : I → ℝ) := rightNominalPrice (G := G) M m s (w + a) - ∑ i, a i
    (∀ s w, w ∈ orthant m s → U s w ≤ 1 + ∑ i, (w i - m i s)) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
      w ∈ orthant m s → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i - z.1 i)) ∧
    (∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      w ∈ orthant m s → (∀ a, Z a ∈ orthant m a.2) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) := by
  intro U
  let y (n : ℕ) : I → ℝ := fun _ ↦ 1 / (n+1 : ℝ)
  let F (n : ℕ) (s : S) (w : I → ℝ) := nominalTreePrice G M m s (w + (a + y n)) - ∑ i, (a + y n) i
  have next (s : S) (w : I → ℝ) (hw : w ∈ orthant m s) :
      Tendsto (fun n ↦ F n s w) atTop (𝓝 (U s w)) := by
    have hw' : w + a ∈ orthant m s := fun i ↦ (hw i).trans (le_add_of_nonneg_right (ha i))
    have h := (tendsto_translated (G := G) M m s (w+a) hw').sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ∑ i, a i) atTop (𝓝 (∑ i, a i)))
    convert h using 1
    funext n
    dsimp only [F, shiftedCeiling, Pi.add_apply]
    have hs : w + (a + y n) = shiftedCeiling n (w+a) := by
      funext i
      simp only [Pi.add_apply, shiftedCeiling, y, add_assoc]
    rw [hs, Finset.sum_add_distrib]
    dsimp only [y]
    ring
  have leaves (n : ℕ) := translated_nominalTreePrice G M m (a + y n)
    (fun i ↦ add_nonneg (ha i) (by dsimp [y]; positivity))
  refine ⟨?_, ?_, ?_⟩
  · intro s w hw
    exact le_of_tendsto_of_tendsto' (next s w hw) tendsto_const_nhds (fun n ↦ (leaves n).1 s w hw)
  · intro s C hs z hz w hw hc
    exact le_of_tendsto_of_tendsto' (next s w hw) tendsto_const_nhds
      (fun n ↦ (leaves n).2.1 s C hs z hz w hw hc)
  · intro s w σ Z hw hZ hc
    let cost := ∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))
    let future (n : ℕ) := nominalTreeMean G s σ (fun a ↦ F n a.2 (Z a))
    have futureLimit : Tendsto future atTop (𝓝 (nominalTreeMean G s σ (fun a ↦ U a.2 (Z a)))) := by
      dsimp only [future, nominalTreeMean]
      exact tendsto_finsetSum _ fun a _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.mul (next t (Z (a,t)) (hZ (a,t))))
    have limitR : Tendsto (fun n ↦ cost + future n) atTop
        (𝓝 (cost + nominalTreeMean G s σ (fun a ↦ U a.2 (Z a)))) :=
      tendsto_const_nhds.add futureLimit
    exact le_of_tendsto_of_tendsto' (next s w hw) limitR (fun n ↦ (leaves n).2.2 s w σ Z hw hZ hc)

/-- The lower semicontinuous version preserves the pointwise timeout,
regional and Bellman inequalities. -/
theorem rightNominalPrice_certificate (M : ℝ) (m : I → S → ℝ) :
    let U := rightNominalPrice (G := G) M m
    (∀ s w, w ∈ orthant m s → U s w ≤ 1 + ∑ i, (w i - m i s)) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
      w ∈ orthant m s → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i - z.1 i)) ∧
    (∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      w ∈ orthant m s → (∀ a, Z a ∈ orthant m a.2) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) := by
  simpa only [add_zero, Pi.zero_apply, Finset.sum_const_zero, sub_zero] using
    rightNominalPrice_translated (G := G) M m 0 (fun _ ↦ le_rfl)

#print axioms tendsto_rightNominalPrice
#print axioms rightNominalPrice_lowerSemicontinuousOn
#print axioms rightNominalPrice_margin
#print axioms rightNominalPrice_certificate
#print axioms rightNominalPrice_translated

end
end DeterministicGame.RegionalOccupation
