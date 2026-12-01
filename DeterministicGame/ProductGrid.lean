module

public import DeterministicGame.SimplexGrid
public import DeterministicGame.RegionalMenuSchedule

/-! # Barycentric reproduction of independent products by a finite grid -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

open FiniteControl

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance productGridJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

abbrev ProductGrid (G : Game I S) (s : S) (N : ℕ) :=
  ∀ i, SimplexGrid (G.Action i s) N

def nominalWeightMode {s : S} (x : WeightIndex G s → ℝ) : LocalMode G s :=
  (x,fun a t ↦ (G.transition s a t).toReal)

def ProductGrid.weights {s : S} {N : ℕ} (x : ProductGrid G s N) : WeightIndex G s → ℝ :=
  fun a ↦ (x a.1).value a.2

omit [Fintype I] [Fintype S] in
theorem ProductGrid.legal {s : S} {N : ℕ} (hN : 0 < N) (x : ProductGrid G s N) :
    LegalWeight G s x.weights :=
  ⟨fun a ↦ (x a.1).value_nonneg a.2, fun i ↦ (x i).value_mass hN⟩

def ProductGrid.mode {s : S} {N : ℕ} (x : ProductGrid G s N) : LocalMode G s :=
  nominalWeightMode x.weights

omit [Fintype I] in
theorem ProductGrid.admissible {s : S} {N : ℕ} (hN : 0 < N) (x : ProductGrid G s N) :
    x.mode ∈ admissibleModes G s 0 := by
  refine ⟨x.legal hN,fun a _ ↦ ⟨fun t ↦ ?_,?_⟩⟩
  · simp [mode,nominalWeightMode]
  · change ∑ t, (G.transition s a t).toReal = 1
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    simpa only [tsum_fintype,ENNReal.toReal_one] using congrArg ENNReal.toReal (G.transition s a).tsum_coe

omit [Fintype S] in
/-- The complete tuple law of the original product is reproduced,
and each grid product is coordinatewise close to that product.
The mixing weights are used only for the kernel calculation. -/
theorem product_grid_reproduction (s : S) (N : ℕ) (hN : 0 < N)
    (x : WeightIndex G s → ℝ) (hx : LegalWeight G s x) :
    ∃ (L : Type) (_ : Fintype L) (y : L → ProductGrid G s N) (μ : L → ℝ),
      (∀ l, 0 < μ l) ∧ (∑ l, μ l = 1) ∧
      (∀ l a, |(y l).weights a-x a| ≤ (1:ℝ)/N) ∧
      ∀ t : S, (∑ l, μ l*successor G (y l).mode t) = successor G (nominalWeightMode x) t := by
  classical
  choose J jF p z pp pm close mean using fun i : I ↦ simplex_grid_mixture N hN
    (fun a : G.Action i s ↦ x ⟨i,a⟩) (fun a ↦ hx.1 ⟨i,a⟩) (hx.2 i)
  let _ (i : I) : Fintype (J i) := jF i
  let L := ∀ i, J i
  let y (l : L) : ProductGrid G s N := fun i ↦ z i (l i)
  let μ (l : L) := ∏ i, p i (l i)
  refine ⟨L,inferInstance,y,μ,fun l ↦ Finset.prod_pos (fun i _ ↦ pp i (l i)),?_,?_,?_⟩
  · unfold μ
    rw [← Fintype.prod_sum]
    simp only [pm,Finset.prod_const_one]
  · exact fun l a ↦ close a.1 (l a.1) a.2
  · intro t
    have law (a : G.JointAction s) :
        (∑ l, μ l*tupleWeight G (y l).mode a) = tupleWeight G (nominalWeightMode x) a := by
      simp only [μ,tupleWeight,ProductGrid.mode,nominalWeightMode,ProductGrid.weights,y,← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun i j ↦ p i j*(z i j).value (a i))]
      simp only [mean]
    simp only [successor,ProductGrid.mode,nominalWeightMode,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul]
    exact congrArg (fun q : ℝ ↦ q*(G.transition s a t).toReal) (law a)

/-- Fix one denominator at the state before seeing a particular feasible
product. Every sufficiently close grid choice then preserves all caps up
to the specified slack. -/
theorem exists_productGrid_cap_radius (s : S) (m : I → S → ℝ) (ρ : ℝ) (hp : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (x : WeightIndex G s → ℝ), LegalWeight G s x →
      ∀ y : ProductGrid G s N, (∀ a, |y.weights a-x a| ≤ (1:ℝ)/N) →
      ∀ i b, cap G y.mode m i b ≤ cap G (nominalWeightMode x) m i b+ρ := by
  classical
  let f (x : WeightIndex G s → ℝ) (a : WeightIndex G s) :=
    cap G (nominalWeightMode x) m a.1 a.2
  have fc : Continuous f := by
    apply continuous_pi
    intro a
    exact (continuous_cap m a.1 a.2).comp (continuous_id.prodMk continuous_const)
  have uniform := (isCompact_legalWeights G s).uniformContinuousOn_of_continuous fc.continuousOn
  obtain ⟨r,hr,close⟩ := Metric.uniformContinuousOn_iff_le.1 uniform ρ hp
  obtain ⟨N,hn⟩ := exists_nat_gt (max 1 (1/r))
  have npos : 0 < (N:ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hn.le)
  have hN : 0 < N := Nat.cast_pos.1 npos
  refine ⟨N,hN,fun x hx y hy i b ↦ ?_⟩
  have e : (1:ℝ)/N ≤ r := by
    apply (div_le_iff₀ npos).2
    have h := (div_le_iff₀ hr).1 ((le_max_right _ _).trans hn.le)
    linarith only [h]
  have hdist : dist y.weights x ≤ r := (dist_pi_le_iff hr.le).2 fun a ↦ by
    rw [Real.dist_eq]
    exact (hy a).trans e
  have hh := close y.weights (y.legal hN) x hx hdist
  have c := (dist_pi_le_iff hp.le).1 hh (⟨i,b⟩ : WeightIndex G s)
  rw [Real.dist_eq] at c
  change |cap G y.mode m i b-cap G (nominalWeightMode x) m i b| ≤ ρ at c
  linarith only [(abs_le.1 c).2]

#print axioms product_grid_reproduction
#print axioms exists_productGrid_cap_radius

end
end DeterministicGame.RegionalOccupation
