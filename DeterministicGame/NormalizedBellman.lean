module

public import DeterministicGame.MinmaxBellman
public import DeterministicGame.HorizonLimits
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Normalized finite and discounted Bellman operators -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] (G : Game I S)

theorem oneStepMinmax_mono (i : I) (s : S) (f g : G.JointAction s → ℝ)
    (he : ∀ a, f a ≤ g a) : oneStepMinmax G i s f ≤ oneStepMinmax G i s g := by
  apply le_ciInf
  intro x
  exact (oneStepMinmax_le G i s f x).trans (oneStepUpper_mono G i s x f g he)

theorem oneStepMinmax_add_const (i : I) (s : S) (f : G.JointAction s → ℝ) (c : ℝ) :
    oneStepMinmax G i s (fun a ↦ f a + c) = oneStepMinmax G i s f + c := by
  simp only [oneStepMinmax, oneStepUpper_add_const]
  exact ((OrderIso.addRight c).map_ciInf (oneStepUpper_bounded G i s f)).symm

theorem oneStepMinmax_scale (i : I) (s : S) (f : G.JointAction s → ℝ)
    (c : ℝ) (hc : 0 < c) :
    oneStepMinmax G i s (fun a ↦ c * f a) = c * oneStepMinmax G i s f := by
  classical
  have h (x : StateProduct G s) (b : G.Action i s) :
      statePure G i s x (fun a ↦ c * f a) b = c * statePure G i s x f b := by
    simp only [statePure, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  let e := OrderIso.mulLeft₀ c hc
  have he (x : StateProduct G s) :
      oneStepUpper G i s x (fun a ↦ c * f a) = c * oneStepUpper G i s x f := by
    simp only [oneStepUpper, h]
    exact (e.map_ciSup (Set.finite_range _).bddAbove).symm
  simp only [oneStepMinmax, he]
  exact (e.map_ciInf (oneStepUpper_bounded G i s f)).symm

variable [Fintype S]

/-- The one-stage Bellman map with reward weight δ and continuation weight 1−δ. -/
def weightedStep (i : I) (δ : ℝ) (u : S → ℝ) (s : S) : ℝ :=
  oneStepMinmax G i s (fun a ↦
    δ * G.reward i s a + (1 - δ) * ∑ t, (G.transition s a t).toReal * u t)

theorem weightedStep_mono (i : I) (δ : ℝ) (hδ : δ ≤ 1) {u v : S → ℝ}
    (h : ∀ s, u s ≤ v s) (s : S) :
    weightedStep G i δ u s ≤ weightedStep G i δ v s := by
  apply oneStepMinmax_mono
  intro a
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hδ)
  exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (h t) ENNReal.toReal_nonneg

omit [Fintype I] in
private theorem sum_mass (s : S) (a : G.JointAction s) : ∑ t, (G.transition s a t).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
  have h : ∑ t, G.transition s a t = 1 := by
    simpa only [tsum_fintype] using (G.transition s a).tsum_coe
  rw [h, ENNReal.toReal_one]

theorem weightedStep_add_const (i : I) (δ : ℝ) (u : S → ℝ) (c : ℝ) (s : S) :
    weightedStep G i δ (fun t ↦ u t + c) s =
      weightedStep G i δ u s + (1 - δ) * c := by
  let f (a : G.JointAction s) := δ * G.reward i s a +
    (1 - δ) * ∑ t, (G.transition s a t).toReal * u t
  have he (a : G.JointAction s) :
      δ * G.reward i s a + (1 - δ) * ∑ t, (G.transition s a t).toReal * (u t + c) =
        f a + (1 - δ) * c := by
    simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_mass G, one_mul]
    ring
  change oneStepMinmax G i s _ = oneStepMinmax G i s f + (1 - δ) * c
  simp_rw [he]
  exact oneStepMinmax_add_const G i s f ((1 - δ) * c)

theorem weightedStep_contract (i : I) (δ : ℝ) (hδ : δ ≤ 1) (u v : S → ℝ) :
    dist (weightedStep G i δ u) (weightedStep G i δ v) ≤ (1 - δ) * dist u v := by
  have hc := sub_nonneg.mpr hδ
  apply (dist_pi_le_iff (mul_nonneg hc dist_nonneg)).2
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have h : ∀ t, u t ≤ v t + dist u v := fun t ↦
      (sub_le_iff_le_add').1 ((le_abs_self _).trans
        ((Real.dist_eq (u t) (v t)).symm ▸ dist_le_pi_dist u v t))
    have hle := weightedStep_mono G i δ hδ h s
    rw [weightedStep_add_const] at hle
    linarith only [hle]
  · have h : ∀ t, v t ≤ u t + dist u v := by
      intro t
      have he := dist_le_pi_dist v u t
      rw [dist_comm v u, Real.dist_eq] at he
      linarith only [(le_abs_self (v t - u t)).trans he]
    have hle := weightedStep_mono G i δ hδ h s
    rw [weightedStep_add_const] at hle
    linarith only [hle]

theorem weightedStep_contracting (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ContractingWith ⟨1 - δ, sub_nonneg.mpr hδ'⟩ (weightedStep G i δ) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul (weightedStep_contract G i δ hδ')⟩
  exact_mod_cast (sub_lt_self (1 : ℝ) hδ)

/-- The discounted upper Bellman fixed point. -/
def discountedBellman (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) : S → ℝ :=
  (weightedStep_contracting G i δ hδ hδ').fixedPoint (weightedStep G i δ)

theorem discountedBellman_eq (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    discountedBellman G i δ hδ hδ' = weightedStep G i δ (discountedBellman G i δ hδ hδ') :=
  (weightedStep_contracting G i δ hδ hδ').fixedPoint_isFixedPt.eq.symm

theorem finiteUpper_succ (i : I) (n : ℕ) :
    finiteUpper G i (n + 1) = weightedStep G i ((n + 1 : ℝ)⁻¹) (finiteUpper G i n) := by
  funext s
  rw [finiteUpper_eq_minmaxTotal, Nat.cast_succ, minmaxTotal, ← oneStepMinmax_scale]
  · unfold weightedStep
    congr 1
    funext a
    have hprod : (1 - ((n : ℝ) + 1)⁻¹) * (n : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹ ∨ n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · right; rfl
      · left
        have h1 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        field_simp
        ring
    simp only [stateContinuation, mul_add, finiteUpper_eq_minmaxTotal]
    have hs : (∑ x, (G.transition s a x).toReal * ((n : ℝ)⁻¹ * minmaxTotal G i n x)) =
        (n : ℝ)⁻¹ * ∑ x, (G.transition s a x).toReal * minmaxTotal G i n x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [hs, ← mul_assoc]
    rcases hprod with eq | rfl
    · rw [eq]
    · simp [minmaxTotal]
  · positivity

/-- The fixed points sampled at the classical normalized evaluation weights. -/
def discountSample (i : I) (n : ℕ) : S → ℝ :=
  discountedBellman G i ((n + 1 : ℝ)⁻¹) (by positivity) (by
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))

/-- After the normalized discounted curve has been shown to have summable
variation, the actual finite-horizon upper minmax has its limit. -/
theorem finiteUpper_tendsto_of_variation (i : I) (v : S → ℝ)
    (variation : Summable (fun n ↦ dist (discountSample G i n) (discountSample G i (n + 1))))
    (limit : Tendsto (discountSample G i) atTop (𝓝 v)) :
    Tendsto (finiteUpper G i) atTop (𝓝 v) := by
  let F (n : ℕ) := weightedStep G i ((n + 1 : ℝ)⁻¹)
  let d : ℕ → (S → ℝ) := fun n ↦ discountSample G i (n - 1)
  have hd (n : ℕ) : d (n+1) = discountSample G i n := by simp [d]
  have hds : Summable (fun n ↦ dist (d n) (d (n+1))) := by
    apply (summable_nat_add_iff 1).1
    simpa only [hd] using variation
  have he := track_contracting_fixed_points F (finiteUpper G i) d
    (finiteUpper_succ G i) (fun n ↦ by rw [hd]; exact discountedBellman_eq G i _ _ _)
    (fun n x y ↦ by
      have hd' : (1 - ((n : ℝ) + 1)⁻¹) = (n : ℝ) / (n + 1) := by
        field_simp
        ring
      rw [← hd']
      exact weightedStep_contract G i _ (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))) _ _)
    hds
  have hlimit : Tendsto d atTop (𝓝 v) := by
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Function.comp_apply, hd] using limit
  exact tendsto_of_tracking _ _ _ hlimit he

/-- Summable variation gives the shared limit by completeness. -/
theorem common_limit_of_variation (i : I)
    (variation : Summable (fun n ↦ dist (discountSample G i n) (discountSample G i (n + 1)))) :
    ∃ v : S → ℝ, Tendsto (discountSample G i) atTop (𝓝 v) ∧
      Tendsto (finiteUpper G i) atTop (𝓝 v) := by
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist variation)
  exact ⟨v, hv, finiteUpper_tendsto_of_variation G i v variation hv⟩

#print axioms discountedBellman_eq
#print axioms finiteUpper_succ
#print axioms finiteUpper_tendsto_of_variation
#print axioms common_limit_of_variation

end

end DeterministicGame
