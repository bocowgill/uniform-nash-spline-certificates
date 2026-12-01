module

public import DeterministicGame.RobustDiscount

/-! # Robust discounted comparison for the augmented table game -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1)

local notation "E" => tableGame G θ hθ

def nominalTableGame : Game (Option I) S :=
  withRows (E) (fun s a ↦ G.transition s (physicalAction G θ hθ a))

local notation "E₀" => nominalTableGame G θ hθ

private theorem erase_option [DecidableEq I] (i : I) :
    (Finset.univ : Finset (Option I)).erase (some i) =
    insert none ((Finset.univ.erase i).map Function.Embedding.some) := by
  ext j
  cases j <;> simp [Finset.mem_map]

set_option backward.isDefEq.respectTransparency false in
private theorem nominalTable_pure (i : I) (s : S) (x : StateProduct (E₀) s)
    (f : G.JointAction s → ℝ) (b : G.Action i s) :
    statePure (E₀) (some i) s x (fun a ↦ f (physicalAction G θ hθ a)) b =
      statePure G i s (fun j ↦ x (some j)) f b := by
  classical
  let e := tableJointEquiv G θ hθ s
  unfold statePure
  simp only [Finset.sum_filter]
  let z (a : (E).JointAction s) := if a (some i) = b then
    (∏ j ∈ Finset.univ.erase (some i), (x j (a j)).toReal) * f (physicalAction G θ hθ a)
    else 0
  have hp := (Equiv.sum_comp e z).symm
  refine Eq.trans ?_ (hp.trans ?_)
  · change _ = ∑ a : (E).JointAction s, z a
    dsimp only [z]
    congr 2
    · apply Subsingleton.elim
    · funext a
      split_ifs
      · congr 3
        apply Subsingleton.elim
      · rfl
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have term (w : TableAction G θ hθ s) :
      (∏ j ∈ Finset.univ.erase (some i), (x j (e (a, w) j)).toReal) =
      (x none w).toReal * ∏ j ∈ Finset.univ.erase i, (x (some j) (a j)).toReal := by
    rw [erase_option, Finset.prod_insert (by simp [Finset.mem_map]), Finset.prod_map]
    rfl
  have total : ∑ w : TableAction G θ hθ s, (x none w).toReal = 1 := by
    let μ : PMF (TableAction G θ hθ s) := x none
    change ∑ w, (μ w).toReal = 1
    rw [← ENNReal.toReal_sum (fun w _ ↦ μ.apply_ne_top w)]
    have hm : ∑ w, μ w = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [hm, ENNReal.toReal_one]
  have entry : ∀ w : TableAction G θ hθ s, e (a, w) (some i) = a i := fun _ ↦ rfl
  have erased : ∀ w : TableAction G θ hθ s, physicalAction G θ hθ (e (a, w)) = a := fun _ ↦ rfl
  simp only [z, entry, term, erased]
  by_cases hb : a i = b
  · simp only [ite_eq_left hb, mul_assoc, ← Finset.sum_mul, total, one_mul]
    congr 3
  · simp only [ite_eq_right hb, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
theorem nominalTable_weightedStep (i : I) (δ : ℝ) (u : S → ℝ) :
    weightedStep (E₀) (some i) δ u = weightedStep G i δ u := by
  funext s
  let f (a : G.JointAction s) := δ * G.reward i s a +
    (1 - δ) * ∑ t, (G.transition s a t).toReal * u t
  change oneStepMinmax (E₀) (some i) s (fun a ↦ f (physicalAction G θ hθ a)) =
    oneStepMinmax G i s f
  have exactUpper (x : StateProduct (E₀) s) :
      oneStepUpper (E₀) (some i) s x (fun a ↦ f (physicalAction G θ hθ a)) =
        oneStepUpper G i s (fun j ↦ x (some j)) f := by
    unfold oneStepUpper
    exact congrArg iSup (funext fun b ↦ nominalTable_pure G θ hθ i s x f b)
  apply le_antisymm
  · apply le_ciInf
    intro y
    let x : StateProduct (E₀) s
      | none => PMF.pure (Classical.choice (table_action_nonempty G θ hθ s))
      | some j => y j
    exact (oneStepMinmax_le (E₀) (some i) s _ x).trans_eq (exactUpper x)
  · apply le_ciInf
    intro x
    rw [exactUpper]
    exact oneStepMinmax_le G i s f (fun j ↦ x (some j))

theorem nominalTable_discountedBellman (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    discountedBellman (E₀) (some i) δ hδ hδ' = discountedBellman G i δ hδ hδ' := by
  apply (weightedStep_contracting G i δ hδ hδ').fixedPoint_unique
  change weightedStep G i δ (discountedBellman (E₀) (some i) δ hδ hδ') = _
  rw [← nominalTable_weightedStep G θ hθ]
  exact (discountedBellman_eq (E₀) (some i) δ hδ hδ').symm

/-- Convert the two-sided admissible row bounds on finite probabilities to
the common symmetric real comparison used by state elimination. -/
theorem table_relative (hlt : θ < 1) (s : S) (a : (E).JointAction s) (t : S) :
    RelFactor (1 / (1 - θ.toReal)) ((E₀).transition s a t).toReal ((E).transition s a t).toReal := by
  have htop : θ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
  have hθr : θ.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hlt
  have hd : 0 < 1 - θ.toReal := sub_pos.mpr hθr
  let p := G.transition s (physicalAction G θ hθ a)
  let q := (E).transition s a
  have bounds := (catalogs G θ hθ s (physicalAction G θ hθ a)).bounds
    (a none (physicalAction G θ hθ a)) t
  have hL : (1 - θ) * p t ≤ q t := bounds.1
  have hU : q t ≤ (1 + θ) * p t := bounds.2
  have lo := ENNReal.toReal_mono (q.apply_ne_top t) hL
  have hi := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, htop⟩) (p.apply_ne_top t)) hU
  have subreal : (1 - θ).toReal = 1 - θ.toReal := by
    rw [ENNReal.toReal_sub_of_le hθ ENNReal.one_ne_top, ENNReal.toReal_one]
  have addreal : (1 + θ).toReal = 1 + θ.toReal := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top htop, ENNReal.toReal_one]
  rw [ENNReal.toReal_mul, subreal] at lo
  rw [ENNReal.toReal_mul, addreal] at hi
  have hh : 1 + θ.toReal ≤ 1 / (1 - θ.toReal) := by
    apply (le_div_iff₀ hd).2
    nlinarith only [sq_nonneg θ.toReal]
  change RelFactor (1 / (1 - θ.toReal)) (p t).toReal (q t).toReal
  constructor
  · rw [div_div_eq_mul_div, div_one, mul_comm]
    exact lo
  · exact hi.trans (mul_le_mul_of_nonneg_right hh ENNReal.toReal_nonneg)

/-- The table game and the physical game have nearby discounted upper minmax
values. The error depends on the state count and relative tolerance alone
once a reward bound has been fixed. -/
theorem table_discounted_comparison (hlt : θ < 1) (i : I) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (s : S) :
    |discountedBellman (E) (some i) δ hδ hδ' s - discountedBellman G i δ hδ hδ' s| ≤
      2 * G.rewardBound *
        ((1 / (1 - θ.toReal)) ^ ExitSystem.perturbationExponent (Fintype.card S) - 1) := by
  rw [← nominalTable_discountedBellman G θ hθ i δ hδ hδ']
  have hρ : 1 ≤ 1 / (1 - θ.toReal) := by
    have htop : θ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
    have hθr : θ.toReal < 1 := by
      simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).2 hlt
    apply (le_div_iff₀ (sub_pos.mpr hθr)).2
    linarith only [ENNReal.toReal_nonneg (a := θ)]
  exact discountedBellman_robust_rows (E₀) (E).transition _ hρ
    (table_relative G θ hθ hlt) (some i) G.rewardBound (fun t a ↦ by
      have h := G.norm_stageReward_le i ⟨Game.History.initial t, physicalAction G θ hθ a⟩
      rw [Real.norm_eq_abs] at h
      exact h) δ hδ hδ' s

/-- The common nominal and augmented limits satisfy the same perturbation
estimate as every sampled discount. -/
theorem table_limit_comparison (hlt : θ < 1) (i : I) (m u : S → ℝ)
    (nominal : Tendsto (discountSample G i) atTop (𝓝 m))
    (augmented : Tendsto (discountSample (E) (some i)) atTop (𝓝 u)) (s : S) :
    |u s - m s| ≤ 2 * G.rewardBound *
      ((1 / (1 - θ.toReal)) ^ ExitSystem.perturbationExponent (Fintype.card S) - 1) := by
  apply le_of_tendsto' (((tendsto_pi_nhds.1 augmented s).sub (tendsto_pi_nhds.1 nominal s)).abs)
  intro n
  exact table_discounted_comparison G θ hθ hlt i ((n + 1 : ℝ)⁻¹) _ _ s

/-- Under summable variation of the sampled discount curves, the uniform
off-path lower bound holds with a single explicit error for every row
rule, feasible record and fixed opponents' profile. -/
theorem robust_offpath_of_variation (hlt : θ < 1)
    (nominalVariation : ∀ i, Summable fun n ↦ dist (discountSample G i n) (discountSample G i (n+1)))
    (augmentedVariation : ∀ i, Summable fun n ↦
      dist (discountSample (E) (some i) n) (discountSample (E) (some i) (n+1))) :
    ∃ m : I → S → ℝ, (∀ i, Tendsto (finiteUpper G i) atTop (𝓝 (m i))) ∧
      let err := 2 * G.rewardBound *
        ((1 / (1 - θ.toReal)) ^ ExitSystem.perturbationExponent (Fintype.card S) - 1)
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ N ≥ H, ∀ i (Q : RelativeRows G θ)
        (h : G.History) (σ : G.Profile), ∃ τ : G.Strategy i,
          m i h.current - err - ε < Q.expectedAverageFrom hlt h (G.revise σ i τ) i N := by
  choose m hm hm' using fun i ↦ common_limit_of_variation G i (nominalVariation i)
  choose u hu hu' using fun i ↦ common_limit_of_variation (E) (some i) (augmentedVariation i)
  refine ⟨m, hm', uniform_offpath_from_augmented_limits G θ hθ hlt m u _ ?_ ?_⟩
  · intro i s
    exact tendsto_pi_nhds.1 (hu' i) s
  · intro i s
    have hb := (abs_le.mp (table_limit_comparison G θ hθ hlt i (m i) (u i) (hm i) (hu i) s)).1
    linarith only [hb]

#print axioms nominalTable_discountedBellman
#print axioms table_discounted_comparison
#print axioms robust_offpath_of_variation

end

end DeterministicGame
