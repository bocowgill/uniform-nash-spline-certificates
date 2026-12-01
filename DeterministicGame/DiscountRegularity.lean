module

public import DeterministicGame.StationaryMinmax
public import DeterministicGame.RightLocalMonotonicity

/-! # Regularity of the discounted upper minmax curve -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

omit [Fintype I] in
private theorem transition_expectation_bound (s : S) (a : G.JointAction s) (u : S → ℝ)
    (M : ℝ) (h : ∀ t, |u t| ≤ M) :
    |∑ t, (G.transition s a t).toReal * u t| ≤ M := by
  have hsum : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    have hmass : ∑ t, G.transition s a t = 1 := by
      simpa only [tsum_fintype] using (G.transition s a).tsum_coe
    rw [hmass, ENNReal.toReal_one]
  calc
    _ ≤ ∑ t, |(G.transition s a t).toReal * u t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, (G.transition s a t).toReal * |u t| := by
      simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ t, (G.transition s a t).toReal * M :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (h t) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Uniform dependence of a Bellman update on the evaluation weight, on the
common payoff box. This also applies at zero weight. -/
theorem weightedStep_parameter_bound (i : I) (δ η : ℝ) (u : S → ℝ)
    (hu : ∀ t, |u t| ≤ G.rewardBound) :
    dist (weightedStep G i δ u) (weightedStep G i η u) ≤
      2 * G.rewardBound * |δ - η| := by
  let M := G.rewardBound
  let C := 2 * M * |δ - η|
  have hM : 0 ≤ M := G.rewardBound_nonneg
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hM) (abs_nonneg _)
  apply (dist_pi_le_iff hC).2
  intro s
  let f (d : ℝ) (a : G.JointAction s) := d * G.reward i s a +
    (1 - d) * ∑ t, (G.transition s a t).toReal * u t
  have hf (a : G.JointAction s) : |f δ a - f η a| ≤ C := by
    let v := ∑ t, (G.transition s a t).toReal * u t
    have h := G.norm_stageReward_le i ⟨Game.History.initial s, a⟩
    rw [Real.norm_eq_abs] at h
    have hg : |G.reward i s a| ≤ M := h
    have hv : |v| ≤ M := transition_expectation_bound G s a u M hu
    have hval : |G.reward i s a - v| ≤ 2 * M := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith only [(abs_le.mp hg).2, (abs_le.mp hv).1],
        by linarith only [(abs_le.mp hg).1, (abs_le.mp hv).2]⟩
    have eq : f δ a - f η a = (δ - η) * (G.reward i s a - v) := by dsimp [f, v]; ring
    rw [eq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hval (abs_nonneg _)
  rw [Real.dist_eq, abs_sub_le_iff]
  have h₁ := oneStepMinmax_mono G i s (f δ) (fun a ↦ f η a + C)
    (fun a ↦ by linarith only [(abs_le.mp (hf a)).2])
  have h₂ := oneStepMinmax_mono G i s (f η) (fun a ↦ f δ a + C)
    (fun a ↦ by linarith only [(abs_le.mp (hf a)).1])
  rw [oneStepMinmax_add_const] at h₁ h₂
  change oneStepMinmax G i s (f δ) - oneStepMinmax G i s (f η) ≤ C ∧
    oneStepMinmax G i s (f η) - oneStepMinmax G i s (f δ) ≤ C
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- An ordinary real-parameter curve extending the discounted Bellman
values by zero outside their domain. -/
def discountCurve (i : I) (δ : ℝ) : S → ℝ :=
  if h : δ ∈ Ioc (0 : ℝ) 1 then discountedBellman G i δ h.1 h.2 else 0

theorem discountCurve_eq (i : I) (δ : ℝ) (h : δ ∈ Ioc (0 : ℝ) 1) :
    discountCurve G i δ = discountedBellman G i δ h.1 h.2 := by
  rw [discountCurve, dite_eq_left h]

theorem discountCurve_continuousOn (i : I) :
    ContinuousOn (discountCurve G i) (Ioc 0 1) := by
  intro δ hd
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let K := 2 * G.rewardBound / δ
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) G.rewardBound_nonneg) hd.1.le
  refine ⟨ε / (K + 1), div_pos hε (by linarith), ?_⟩
  intro η hη hdist
  let u := discountCurve G i δ
  let v := discountCurve G i η
  have hu : Function.IsFixedPt (weightedStep G i δ) u := by
    rw [show u = discountedBellman G i δ hd.1 hd.2 from discountCurve_eq G i δ hd]
    exact (discountedBellman_eq G i δ hd.1 hd.2).symm
  have hv : weightedStep G i η v = v := by
    rw [show v = discountedBellman G i η hη.1 hη.2 from discountCurve_eq G i η hη]
    exact (discountedBellman_eq G i η hη.1 hη.2).symm
  have he := (weightedStep_contracting G i δ hd.1 hd.2).dist_le_of_fixedPoint v hu
  have he' : dist v u ≤ dist v (weightedStep G i δ v) / δ := by
    change dist v u ≤ dist v (weightedStep G i δ v) / (1 - (1 - δ)) at he
    simpa only [sub_sub_cancel] using he
  have hbound (s : S) : |v s| ≤ G.rewardBound := by
    dsimp only [v]
    rw [discountCurve_eq G i η hη]
    exact discountedBellman_bound G i η hη.1 hη.2 s
  have hparam := weightedStep_parameter_bound G i η δ v hbound
  rw [hv, ← Real.dist_eq] at hparam
  have hmul : dist v u ≤ K * dist η δ := calc
    _ ≤ dist v (weightedStep G i δ v) / δ := he'
    _ ≤ (2 * G.rewardBound * dist η δ) / δ :=
      div_le_div_of_nonneg_right hparam hd.1.le
    _ = _ := by dsimp [K]; ring
  have heps := (lt_div_iff₀ (show 0 < K + 1 by linarith)).mp hdist
  exact hmul.trans_lt (by nlinarith only [heps, dist_nonneg (x := η) (y := δ)])

/-- If the local minimum set has a unary polynomial sign description, the
actual sampled values are eventually monotone in one of the two directions. -/
theorem discountSample_eventually_monotone_of_signs (i : I) (s : S)
    (signs : UnarySignSet {δ | RightLocalMinimum (fun d ↦ discountCurve G i d s) δ}) :
    ∃ k, Monotone (fun n ↦ discountSample G i (n + k) s) ∨
      Antitone (fun n ↦ discountSample G i (n + k) s) := by
  let f (d : ℝ) := discountCurve G i d s
  have hc : ContinuousOn f (Ioo 0 1) :=
    (continuous_apply s).comp_continuousOn ((discountCurve_continuousOn G i).mono
      (fun _ h ↦ ⟨h.1, h.2.le⟩))
  obtain ⟨d, hd, hmono⟩ := eventually_monotone_of_unary_rightMinimum zero_lt_one hc signs
  let w (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hlimit : Tendsto w atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hlimit).2 d hd)
  have hx (n : ℕ) : w (n + k) ∈ Ioo 0 d := ⟨by dsimp [w]; positivity,
    hk _ (Nat.le_add_left _ _)⟩
  have hanti : Antitone w := by
    intro a b hab
    exact inv_anti₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hab) 1)
  have seen (n : ℕ) : f (w n) = discountSample G i n s := by
    have hw : w n ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [w]; positivity,
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
    exact congrFun (discountCurve_eq G i (w n) hw) s
  refine ⟨k, ?_⟩
  rcases hmono with hmono | hmono
  · right
    intro a b hab
    dsimp only
    rw [← seen, ← seen]
    exact hmono (hx b) (hx a) (hanti (Nat.add_le_add_right hab k))
  · left
    intro a b hab
    dsimp only
    rw [← seen, ← seen]
    exact hmono (hx b) (hx a) (hanti (Nat.add_le_add_right hab k))

/-- A limit of the positive discounted fixed points satisfies the
zero-reward Bellman equation. This is the property used at timeout leaves. -/
theorem zeroWeightedStep_of_discountLimit (i : I) (v : S → ℝ)
    (hlim : Tendsto (discountSample G i) atTop (𝓝 v)) :
    weightedStep G i 0 v = v := by
  let u := discountSample G i
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd' (n : ℕ) : δ n ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hfixed (n : ℕ) : weightedStep G i (δ n) (u n) = u n :=
    (discountedBellman_eq G i (δ n) (hd n) (hd' n)).symm
  have hle (n : ℕ) : dist (weightedStep G i 0 (u n)) (u n) ≤ 2 * G.rewardBound * δ n := by
    have h := weightedStep_parameter_bound G i 0 (δ n) (u n)
      (discountedBellman_bound G i (δ n) (hd n) (hd' n))
    simpa only [hfixed n, zero_sub, abs_neg, abs_of_pos (hd n)] using h
  have hcont : Continuous (weightedStep G i 0) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
    simpa only [sub_zero, NNReal.coe_one] using weightedStep_contract G i 0 zero_le_one x y
  have hdist : Tendsto (fun n ↦ dist (weightedStep G i 0 (u n)) (u n)) atTop
      (𝓝 (dist (weightedStep G i 0 v) v)) := (hcont.tendsto v |>.comp hlim).dist hlim
  have hz : Tendsto (fun n ↦ dist (weightedStep G i 0 (u n)) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hle (by simpa only [mul_zero] using hδ.const_mul _)
  exact dist_eq_zero.mp (tendsto_nhds_unique hdist hz)

#print axioms zeroWeightedStep_of_discountLimit
#print axioms discountCurve_continuousOn
#print axioms discountSample_eventually_monotone_of_signs

end

end DeterministicGame
