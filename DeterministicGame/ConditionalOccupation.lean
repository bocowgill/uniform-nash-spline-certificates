module

public import DeterministicGame.ConditionalPayoffs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Conditional empirical reward limits under the common deadline -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

theorem ae_history_length (h : G.History) :
    ∀ᵐ ω ∂Q.lawFrom hθ h σ, ∀ n : ℕ, (ω n).1.length = h.length + n := by
  let μ := Q.lawFrom hθ h σ
  have h0 : ∀ᵐ ω ∂μ, (ω 0).1 = h := by
    have hh : ∀ᵐ x ∂μ.map (fun ω : ℕ → G.Turn ↦ ω 0), x.1 = h := by
      change ∀ᵐ x ∂Q.marginal hθ σ h 0, x.1 = h
      rw [Q.marginal_zero hθ σ h]
      exact actionKernel_ae_history σ h
    exact (ae_map_iff (measurable_pi_apply (0 : ℕ)).aemeasurable (by trivial)).mp hh
  filter_upwards [h0, Q.ae_coherent_turns hθ σ h] with ω hω hc
  intro n
  induction n with
  | zero => simp [hω]
  | succ n ih =>
    obtain ⟨t, ht, hs⟩ := hc n
    rw [hs, Game.History.length_extend, ih]
    omega

/-- The sample average of the first N stage rewards on a trajectory. -/
def empiricalReward (i : I) (N : ℕ) (ω : ℕ → G.Turn) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, G.stageReward i (ω n)

theorem measurable_empiricalReward (i : I) (N : ℕ) :
    Measurable (empiricalReward (G := G) i N) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun n _ ↦
    (G.measurable_stageReward i).comp (measurable_pi_apply n))

theorem empiricalReward_bound (i : I) (N : ℕ) (ω : ℕ → G.Turn) :
    |empiricalReward i N ω| ≤ G.rewardBound := by
  by_cases hN : N = 0
  · simp [hN, empiricalReward, G.rewardBound_nonneg]
  · have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [empiricalReward, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    have hs : |∑ n ∈ Finset.range N, G.stageReward i (ω n)| ≤ N * G.rewardBound := by
      change ‖∑ n ∈ Finset.range N, G.stageReward i (ω n)‖ ≤ N * G.rewardBound
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun n _ ↦
        G.norm_stageReward_le i (ω n)) ?_)
      simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul])

theorem setIntegral_honest_limit_at_prefix {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (h : G.History)
    (i : I) (b : (ℕ → G.Turn) → ℝ)
    (lim : ∀ᵐ ω ∂Q.lawFrom hθ h σ, Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (b ω)))
    (A : Set (ℕ → G.Turn)) (m : ℕ)
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) m] A) :
    let μ := Q.lawFrom hθ h σ
    (∫ ω in A, L.honest (ω (m+1)).1 i ∂μ) = ∫ ω in A, b ω ∂μ := by
  classical
  intro μ
  let f (k : G.History) := L.honest k i
  have hb (k : G.History) : ‖f k‖ ≤ G.rewardBound := L.honest_bound k i
  have hstep (j : ℕ) :
      (∫ ω in A, f (ω (m+j+1+1)).1 ∂μ) = ∫ ω in A, f (ω (m+j+1)).1 ∂μ := by
    have hz : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) (m+j)] A :=
      Filtration.piLE.mono (Nat.le_add_right _ _) A hA
    rw [Q.setIntegral_next_record_succ hθ σ h (m+j) f _ hb A hz]
    apply integral_congr_ae
    exact ae_of_all _ fun ω ↦ (ContinuationLimits.honest_step Q hθ σ L time _ i).symm
  have hc (j : ℕ) : (∫ ω in A, f (ω (m+j+1)).1 ∂μ) = ∫ ω in A, f (ω (m+1)).1 ∂μ := by
    induction j with
    | zero => rfl
    | succ j ih => exact (hstep j).trans ih
  have htime : Tendsto (fun j : ℕ ↦ m+j+1) atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [Ici_mem_atTop j] with k hk
    change j ≤ k at hk
    omega
  have hLim : ∀ᵐ ω ∂μ.restrict A, Tendsto (fun j ↦ f (ω (m+j+1)).1) atTop (𝓝 (b ω)) :=
    ae_restrict_of_ae <| lim.mono fun ω hw ↦ hw.comp htime
  have hdom := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := fun j ω ↦ f (ω (m+j+1)).1) (fun _ ↦ G.rewardBound)
    (fun j ↦ ((measurable_of_countable (fun y : G.Turn ↦ f y.1)).comp
      (measurable_pi_apply (m+j+1))).aestronglyMeasurable)
    (integrable_const _) (fun j ↦ ae_of_all _ fun _ ↦ hb _) hLim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun j ↦ (hc j).symm)) hdom

#print axioms ae_history_length
#print axioms setIntegral_honest_limit_at_prefix

private theorem tendsto_empirical_on_prefix {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (i : I) (b : (ℕ → G.Turn) → ℝ)
    (lim : ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (b ω)))
    (A : Set (ℕ → G.Turn)) (m : ℕ)
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) m] A) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    Tendsto (fun k ↦ ∫ ω in A, empiricalReward i (H (L.subsequence k)) ω ∂μ)
      atTop (𝓝 (∫ ω in A, b ω ∂μ)) := by
  classical
  intro μ
  let N (k : ℕ) := H (L.subsequence k)
  let head (ω : ℕ → G.Turn) := ∑ n ∈ Finset.range (m+1), G.stageReward i (ω n)
  let a (k : ℕ) (ω : ℕ → G.Turn) := honestAccount Q hθ σ (N k) (ω (m+1)).1 i
  let aLim (ω : ℕ → G.Turn) := L.honest (ω (m+1)).1 i
  have htail : Tendsto (fun k ↦ ∫ ω in A, a k ω ∂μ) atTop (𝓝 (∫ ω in A, aLim ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
      (fun _ ↦ G.rewardBound)
      (fun k ↦ ((measurable_of_countable
        (fun y : G.Turn ↦ honestAccount Q hθ σ (N k) y.1 i)).comp
          (measurable_pi_apply (m+1))).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ ae_of_all _ fun ω ↦ honestAccount_bound Q hθ σ (N k) (ω (m+1)).1 i)
      (ae_of_all _ fun ω ↦ L.honest_tendsto (ω (m+1)).1 i)
  have hN : Tendsto N atTop atTop := time.comp L.increasing.tendsto_atTop
  have hInv : Tendsto (fun k ↦ (N k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  let ratio (k : ℕ) : ℝ := 1 - ((m+1 : ℕ) : ℝ) * (N k : ℝ)⁻¹
  have hRatio : Tendsto ratio atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hInv.const_mul ((m+1 : ℕ) : ℝ))
  have h := (hInv.mul_const (∫ ω in A, head ω ∂μ)).add (hRatio.mul htail)
  rw [zero_mul, one_mul, zero_add,
    Q.setIntegral_honest_limit_at_prefix hθ σ L time (Game.History.initial s) i b lim A m hA] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop.1 hN) (m+2)] with k hk
  let d := N k - (m+1)
  let rest (ω : ℕ → G.Turn) := ∑ n ∈ Finset.range d, G.stageReward i (ω (m+1+n))
  have hd : 0 < d := by dsimp [d]; omega
  have hsplit : m+1+d = N k := by dsimp [d]; omega
  have hsum (ω : ℕ → G.Turn) :
      (∑ n ∈ Finset.range (N k), G.stageReward i (ω n)) = head ω + rest ω := by
    calc
      _ = ∑ n ∈ Finset.range (m+1+d), G.stageReward i (ω n) :=
        congrArg (fun q ↦ ∑ n ∈ Finset.range q, G.stageReward i (ω n)) hsplit.symm
      _ = _ := Finset.sum_range_add _ _ _
  have intTurn (n : ℕ) :
      Integrable (fun ω : ℕ → G.Turn ↦ G.stageReward i (ω n)) (μ.restrict A) :=
    Integrable.of_bound ((G.measurable_stageReward i).comp
      (measurable_pi_apply n)).aestronglyMeasurable _ (ae_of_all _ fun _ ↦ G.norm_stageReward_le i _)
  have ih : Integrable head (μ.restrict A) := integrable_finsetSum _ (fun n _ ↦ intTurn n)
  have ir : Integrable rest (μ.restrict A) := integrable_finsetSum _ (fun n _ ↦ intTurn (m+1+n))
  have he : (∫ ω in A, rest ω ∂μ) = (d : ℝ) * ∫ ω in A, a k ω ∂μ := by
    rw [← Q.setIntegral_historyTotal hθ σ (Game.History.initial s) i A d m hA,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Q.ae_history_length hθ σ (Game.History.initial s))] with ω hw
    have hh : (ω (m+1)).1.length = m+1 := by
      simpa only [Game.History.length_initial, zero_add] using hw (m+1)
    dsimp only [a]
    rw [honestAccount, hh, Q.expectedAverage_eq_historyTotal hθ σ]
    change _ = (d : ℝ) * ((d : ℝ)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr hd).ne', one_mul]
  have hrat : (N k : ℝ)⁻¹ * (d : ℝ) = ratio k := by
    have ht : ((m+1 : ℕ) : ℝ) + d = N k := by exact_mod_cast hsplit
    have hNz : (N k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < N k)).ne'
    unfold ratio
    field_simp
    linarith only [ht]
  change (N k : ℝ)⁻¹ * (∫ ω in A, head ω ∂μ) + ratio k * (∫ ω in A, a k ω ∂μ) =
    ∫ ω in A, empiricalReward i (N k) ω ∂μ
  simp only [empiricalReward, hsum, integral_const_mul, integral_add ih ir, he]
  rw [mul_add, ← mul_assoc, hrat]

#print axioms tendsto_empirical_on_prefix

/-- Expected empirical rewards on any measurable trajectory event converge
along the common deadline subsequence to the integral of the honest account
limit. Almost-sure convergence of sample average rewards is unnecessary. -/
theorem tendsto_event_empirical_reward {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (i : I) (b : (ℕ → G.Turn) → ℝ) (mb : Measurable b)
    (lim : ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (b ω)))
    (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    Tendsto (fun k ↦ ∫ ω in E, empiricalReward i (H (L.subsequence k)) ω ∂μ)
      atTop (𝓝 (∫ ω in E, b ω ∂μ)) := by
  intro μ
  let g (ω : ℕ → G.Turn) := max (-G.rewardBound) (min G.rewardBound (b ω))
  have hb : ∀ᵐ ω ∂μ, |b ω| ≤ G.rewardBound :=
    lim.mono fun ω hω ↦ le_of_tendsto' hω.abs (fun n ↦ L.honest_bound (ω n).1 i)
  have heq : g =ᵐ[μ] b := by
    filter_upwards [hb] with ω hw
    rcases abs_le.mp hw with ⟨hl, hu⟩
    simp [g, min_eq_right hu, max_eq_right hl]
  have lim' : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (g ω)) := by
    filter_upwards [lim, heq] with ω hn he
    rwa [he]
  have hg : Measurable g := measurable_const.max (measurable_const.min mb)
  have bG (ω : ℕ → G.Turn) : |g ω| ≤ G.rewardBound :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [G.rewardBound_nonneg]) (min_le_left _ _)⟩
  rw [← integral_congr_ae (ae_restrict_of_ae (s := E) heq)]
  refine tendsto_setIntegral_of_cylinders_of_bound (μ := μ)
    (fun k ↦ empiricalReward i (H (L.subsequence k))) g G.rewardBound
    (fun _ ↦ measurable_empiricalReward _ _) hg (fun _ _ ↦ empiricalReward_bound _ _ _)
    bG ?_ E hE
  intro A hA
  obtain ⟨m, hm⟩ := eventually_atTop.mp (measurable_cylinder_eventually A hA)
  exact Q.tendsto_empirical_on_prefix hθ σ L time s i g lim' A m (hm m le_rfl)

#print axioms tendsto_event_empirical_reward

def empiricalProductReward (i : I) (N : ℕ) (ω : ℕ → G.Turn) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, actionMean σ (G.stageReward i) (ω n).1

theorem tendsto_event_empirical_product_reward {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (i : I) (b : (ℕ → G.Turn) → ℝ) (mb : Measurable b)
    (lim : ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (b ω)))
    (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    Tendsto (fun k ↦ ∫ ω in E, empiricalProductReward σ i (H (L.subsequence k)) ω ∂μ)
      atTop (𝓝 (∫ ω in E, b ω ∂μ)) := by
  intro μ
  let N (k : ℕ) := H (L.subsequence k)
  let f (y : G.Turn) := G.stageReward i y
  let g (y : G.Turn) := actionMean σ f y.1
  have hf (y : G.Turn) : ‖f y‖ ≤ G.rewardBound := G.norm_stageReward_le i y
  have hg (y : G.Turn) : ‖g y‖ ≤ G.rewardBound :=
    norm_actionMean_le σ f _ hf y.1
  have hz (F : G.Turn → ℝ) (hF : ∀ y, ‖F y‖ ≤ G.rewardBound) (n : ℕ) :
      Integrable (fun ω : ℕ → G.Turn ↦ F (ω n)) (μ.restrict E) :=
    Integrable.of_bound ((measurable_of_countable F).comp
      (measurable_pi_apply n)).aestronglyMeasurable _
      (ae_of_all _ fun _ ↦ hF _)
  have hflow := Q.tendsto_event_empirical_reward hθ σ L time s i b mb lim E hE
  have hzero := (Q.tendsto_event_average_sub_actionMean_of_bound hθ σ
    (Game.History.initial s) f _ hf E hE).comp
    (time.comp L.increasing.tendsto_atTop)
  have hl := hflow.sub hzero
  rw [sub_zero] at hl
  refine hl.congr fun k ↦ ?_
  have h₁ : Integrable (empiricalReward (G := G) i (N k)) (μ.restrict E) :=
    (integrable_finsetSum _ (fun n _ ↦ hz f hf n)).const_mul _
  have h₂ : Integrable (fun ω : ℕ → G.Turn ↦ (N k : ℝ)⁻¹ * ∑ n ∈ Finset.range (N k),
      (f (ω n) - g (ω n))) (μ.restrict E) :=
    (integrable_finsetSum _ (fun n _ ↦ (hz f hf n).sub (hz g hg n))).const_mul _
  change (∫ ω in E, empiricalReward i (N k) ω ∂μ) -
    (∫ ω in E, (N k : ℝ)⁻¹ * ∑ n ∈ Finset.range (N k), (f (ω n) - g (ω n)) ∂μ) = _
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with ω
  change (N k : ℝ)⁻¹ * (∑ n ∈ Finset.range (N k), f (ω n)) -
    (N k : ℝ)⁻¹ * (∑ n ∈ Finset.range (N k), (f (ω n) - g (ω n))) =
    (N k : ℝ)⁻¹ * (∑ n ∈ Finset.range (N k), g (ω n))
  rw [Finset.sum_sub_distrib]
  ring

#print axioms tendsto_event_empirical_product_reward

end

end DeterministicGame.RelativeRows
