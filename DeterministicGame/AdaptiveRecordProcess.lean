module

public import DeterministicGame.AdaptiveObservables
public import DeterministicGame.AdaptiveAccounts
public import Mathlib.Probability.Martingale.Convergence

/-! # Conditional continuation values under the actual adaptive trajectory -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

set_option maxHeartbeats 450000 in
theorem condExp_next_turn (h : G.History) (n : ℕ) (F : G.Turn → ℝ) (R : ℝ)
    (bound : ∀ y, ‖F y‖ ≤ R) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ F (ω (n+1))) | Filtration.piLE n] =ᵐ[μ]
      fun ω ↦ ∫ y, F y ∂Q.nextKernel hθ σ (ω n) := by
  intro μ
  let F' (ω : ℕ → G.Turn) := F (ω (n+1))
  let g (y : G.Turn) := ∫ u, F u ∂Q.nextKernel hθ σ y
  let g' (ω : ℕ → G.Turn) := g (ω n)
  have hF : Integrable F' μ :=
    Integrable.of_bound
      ((measurable_of_countable F).comp (measurable_pi_apply (n+1))).aestronglyMeasurable R
      (ae_of_all _ fun _ ↦ bound _)
  have hg : Measurable g := measurable_of_countable _
  have hgb (y : G.Turn) : ‖g y‖ ≤ R := by
    have hh := norm_integral_le_of_norm_le_const (ae_of_all (Q.nextKernel hθ σ y) bound)
    rwa [probReal_univ, mul_one] at hh
  have hgi : Integrable g' μ :=
    Integrable.of_bound (hg.comp (measurable_pi_apply n)).aestronglyMeasurable R
      (ae_of_all _ fun _ ↦ hgb _)
  have hg' : @Measurable _ _ (Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n) _ g' := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    let j : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    let ev (z : Finset.Iic n → G.Turn) := g (z j)
    have hev : Measurable ev := hg.comp (measurable_pi_apply j)
    intro A hA
    exact ⟨ev ⁻¹' A, hev hA, rfl⟩
  change μ[F' | Filtration.piLE n] =ᵐ[μ] g'
  apply (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le n) hF
    (fun _ _ _ ↦ hgi.integrableOn) ?_ hg'.aestronglyMeasurable).symm
  intro A hA _
  exact (Q.setIntegral_next_turn hθ σ h n F R bound A hA).symm

open scoped Classical in
private def extendOrKeep (x : G.Turn) (t : S) : G.History :=
  if ht : G.transition x.1.current x.2 t ≠ 0 then x.1.extend x.2 t ht else x.1

omit [Fintype I] [Fintype S] in
private theorem nextHistory_eq_map (x : G.Turn) :
    Q.nextHistory hθ x = (Q.row x.1 x.2).map (extendOrKeep x) := by
  classical
  ext k
  rw [nextHistory, PMF.bindOnSupport_apply, PMF.map_apply]
  apply tsum_congr
  intro t
  by_cases hz : Q.row x.1 x.2 t = 0
  · simp [hz]
  · have ht := fun hnom ↦ hz ((Q.row_eq_zero_iff hθ _ _ _).2 hnom)
    rw [dite_eq_right hz, extendOrKeep, dite_eq_left ht, PMF.pure_apply, mul_ite, mul_one, mul_zero]

open scoped Classical in
/-- The mean of any bounded account at the next record uses the prescribed
adaptive row after the current joint move is observed. -/
theorem integral_next_record (x : G.Turn) (F : G.History → ℝ) (R : ℝ)
    (bound : ∀ k, ‖F k‖ ≤ R) :
    (∫ y, F y.1 ∂Q.nextKernel hθ σ x) = rowContinuation Q x.1 F x.2 := by
  classical
  have hf : Integrable (fun y : G.Turn ↦ F y.1) (Q.nextKernel hθ σ x) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable R
      (ae_of_all _ fun _ ↦ bound _)
  rw [Q.nextKernel_comp_history hθ σ] at hf ⊢
  rw [Kernel.integral_comp hf]
  have hr : (fun k : G.History ↦ ∫ y, F y.1 ∂actionKernel σ k) = F := by
    funext k
    have he : (fun y : G.Turn ↦ F y.1) =ᵐ[actionKernel σ k] (fun _ ↦ F k) :=
      (actionKernel_ae_history σ k).mono (fun _ hy ↦ congrArg F hy)
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  rw [hr]
  change (∫ k, F k ∂(Q.nextHistory hθ x).toMeasure) = _
  let : MeasurableSpace S := ⊤
  let : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (extendOrKeep x) := measurable_of_countable _
  rw [Q.nextHistory_eq_map hθ, ← PMF.toMeasure_map _ _ hm,
    integral_map hm.aemeasurable (measurable_of_countable F).aestronglyMeasurable,
    PMF.integral_eq_sum, rowContinuation]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : G.transition x.1.current x.2 t ≠ 0
  · simp [extendOrKeep, feasibleContinuation, ht]
  · have hz := (Q.row_eq_zero_iff hθ _ _ _).2 (not_ne_iff.mp ht)
    simp [hz]

#print axioms condExp_next_turn
#print axioms integral_next_record

open scoped Classical in
/-- The expected next record in the pre-action filtration averages the
account first over the row and then over the current independent actions. -/
theorem condExp_next_record_preAction (h : G.History) (n : ℕ) (F : G.History → ℝ)
    (R : ℝ) (bound : ∀ k, ‖F k‖ ≤ R) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ F (ω (n+1)).1) | preActionFiltration G n] =ᵐ[μ]
      fun ω ↦ ∑ a, (G.jointPMF σ (ω n).1 a).toReal * rowContinuation Q (ω n).1 F a := by
  intro μ
  let f (ω : ℕ → G.Turn) := F (ω (n+1)).1
  let g (x : G.Turn) := rowContinuation Q x.1 F x.2
  have hf : Integrable f μ :=
    Integrable.of_bound
      ((measurable_of_countable (fun y : G.Turn ↦ F y.1)).comp
        (measurable_pi_apply (n+1))).aestronglyMeasurable R (ae_of_all _ fun _ ↦ bound _)
  have hg (x : G.Turn) : ‖g x‖ ≤ R := by
    have hh := norm_integral_le_of_norm_le_const
      (ae_of_all (Q.nextKernel hθ σ x) fun (y : G.Turn) ↦ bound y.1)
    rw [probReal_univ, mul_one, Q.integral_next_record hθ σ x F R bound] at hh
    exact hh
  have hturn : μ[f | Filtration.piLE n] =ᵐ[μ] (fun ω ↦ g (ω n)) := by
    filter_upwards [Q.condExp_next_turn hθ σ h n (fun y ↦ F y.1) R (fun y ↦ bound y.1)]
      with ω hω
    exact hω.trans (Q.integral_next_record hθ σ (ω n) F R bound)
  have htower := (condExp_condExp_of_le (μ := μ) (f := f)
    (recordedHistoryInfo_le_turn (G := G) n) (Filtration.piLE.le n)).symm
  change μ[f | preActionFiltration G n] =ᵐ[μ] _
  refine (Q.condExp_preAction_eq_record hθ σ h n f hf).trans
    (htower.trans ((condExp_congr_ae (m := recordedHistoryInfo G n) hturn).trans ?_))
  filter_upwards [Q.condExp_turn_given_record hθ σ h n g R hg] with ω hω
  exact hω.trans (actionMean_eq_sum σ g (ω n).1)

/-- A function of the current public record is adapted to the genuine
pre-action filtration. -/
theorem stronglyAdapted_record (F : G.History → ℝ) :
    StronglyAdapted (preActionFiltration G) (fun n ω ↦ F (ω n).1) := by
  intro n
  have hf : @Measurable _ _ (recordedHistoryInfo G n) _ (fun ω : ℕ → G.Turn ↦ F (ω n).1) :=
    fun A hA ↦ ⟨F ⁻¹' A, (measurable_of_countable F) hA, rfl⟩
  exact (hf.mono (recordedHistoryInfo_le_preAction G n) le_rfl).stronglyMeasurable

private theorem integrable_record (h : G.History) (n : ℕ)
    (F : G.History → ℝ) (R : ℝ) (b : ∀ k, ‖F k‖ ≤ R) :
    Integrable (fun ω : ℕ → G.Turn ↦ F (ω n).1) (Q.lawFrom hθ h σ) :=
  Integrable.of_bound
    ((stronglyAdapted_record F n).mono ((preActionFiltration G).le n)).aestronglyMeasurable
    R (ae_of_all _ fun ω ↦ b (ω n).1)

theorem honest_account_martingale {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (h : G.History) (i : I) :
    Martingale (fun n ω ↦ A.honest (ω n).1 i) (preActionFiltration G) (Q.lawFrom hθ h σ) := by
  let f (k : G.History) := A.honest k i
  have hf (k : G.History) : ‖f k‖ ≤ G.rewardBound := A.honest_bound k i
  refine martingale_nat (stronglyAdapted_record f) (fun n ↦ Q.integrable_record hθ σ h n f _ hf)
    (fun n ↦ ?_)
  filter_upwards [Q.condExp_next_record_preAction hθ σ h n f _ hf] with ω hω
  exact (ContinuationLimits.honest_step Q hθ σ A time (ω n).1 i).trans hω.symm

#print axioms condExp_next_record_preAction
#print axioms honest_account_martingale

theorem reply_account_supermartingale {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (h : G.History) (i : I) :
    Supermartingale (fun n ω ↦ A.reply (ω n).1 i) (preActionFiltration G) (Q.lawFrom hθ h σ) := by
  classical
  let f (k : G.History) := A.reply k i
  have hf (k : G.History) : ‖f k‖ ≤ G.rewardBound := A.reply_bound k i
  refine supermartingale_nat (stronglyAdapted_record f) (fun n ↦ Q.integrable_record hθ σ h n f _ hf)
    (fun n ↦ ?_)
  filter_upwards [Q.condExp_next_record_preAction hθ σ h n f _ hf] with ω hω
  rw [hω]
  let k := (ω n).1
  let g (a : G.JointAction k.current) := rowContinuation Q k f a
  have hre : G.revise σ i (σ i) = σ := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · exact G.revise_other σ (σ i) hj
  have he := responseScore_eq σ i (σ i) k g
  rw [hre] at he
  change (∑ a, (G.jointPMF σ k a).toReal * g a) ≤ A.reply k i
  rw [he]
  have hmass : ∑ b, (σ i k b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (σ i k).apply_ne_top b)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (σ i k).tsum_coe
  calc
    _ ≤ ∑ b, (σ i k b).toReal * A.reply k i := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (ContinuationLimits.reply_step Q hθ σ A time k i b)
        ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]

#print axioms reply_account_supermartingale

open scoped Classical in
/-- An observed prefix through date n may test a one-step record forecast
from date n+1. This identity avoids changing the conditioning event's law. -/
theorem setIntegral_next_record_succ (h : G.History) (n : ℕ) (F : G.History → ℝ) (R : ℝ)
    (b : ∀ k, ‖F k‖ ≤ R) (A : Set (ℕ → G.Turn))
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n] A) :
    let μ := Q.lawFrom hθ h σ
    (∫ ω in A, F (ω (n+1+1)).1 ∂μ) =
      ∫ ω in A, ∑ a, (G.jointPMF σ (ω (n+1)).1 a).toReal *
        rowContinuation Q (ω (n+1)).1 F a ∂μ := by
  intro μ
  let g (x : G.Turn) := rowContinuation Q x.1 F x.2
  have hg (x : G.Turn) : ‖g x‖ ≤ R := by
    have hh := norm_integral_le_of_norm_le_const
      (ae_of_all (Q.nextKernel hθ σ x) fun (y : G.Turn) ↦ b y.1)
    rw [probReal_univ, mul_one, Q.integral_next_record hθ σ x F R b] at hh
    exact hh
  have ha : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) (n+1)] A :=
    Filtration.piLE.mono (Nat.le_succ n) A hA
  rw [Q.setIntegral_next_turn hθ σ h (n+1) (fun y ↦ F y.1) R (fun y ↦ b y.1) A ha]
  calc
    _ = ∫ ω in A, g (ω (n+1)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω ↦ Q.integral_next_record hθ σ (ω (n+1)) F R b
    _ = ∫ ω in A, actionMean σ g (ω (n+1)).1 ∂μ :=
      Q.setIntegral_actionMean_succ hθ σ h n g R hg A hA
    _ = _ := by simp only [actionMean_eq_sum, g]

theorem honest_reply_accounts_converge {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (h : G.History) :
    let μ := Q.lawFrom hθ h σ
    ∃ honest reply : (ℕ → G.Turn) → I → ℝ,
      (∀ i, Measurable (fun ω ↦ honest ω i) ∧ Measurable (fun ω ↦ reply ω i)) ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ A.honest (ω n).1 i) atTop (𝓝 (honest ω i)) ∧
        Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 (reply ω i)) ∧
        honest ω i ≤ reply ω i := by
  intro μ
  let ℱ := preActionFiltration G
  let u (i : I) (n : ℕ) (ω : ℕ → G.Turn) := A.honest (ω n).1 i
  let d (i : I) : ℕ → (ℕ → G.Turn) → ℝ := -(fun n ω ↦ A.reply (ω n).1 i)
  let U (ω : ℕ → G.Turn) (i : I) := ℱ.limitProcess (u i) μ ω
  let D (ω : ℕ → G.Turn) (i : I) := -ℱ.limitProcess (d i) μ ω
  refine ⟨U, D, ?_, ae_all_iff.2 fun i ↦ ?_⟩
  · intro i
    exact ⟨(Filtration.stronglyMeasurable_limit_process' (𝓕 := ℱ) (X := u i) (P := μ)).measurable,
      (Filtration.stronglyMeasurable_limit_process' (𝓕 := ℱ) (X := d i) (P := μ)).measurable.neg⟩
  have huM := (Q.honest_account_martingale hθ σ A time h i).submartingale
  have hdM := (Q.reply_account_supermartingale hθ σ A time h i).neg
  have hU (n : ℕ) : eLpNorm (u i n) 1 μ ≤ ENNReal.ofReal G.rewardBound := by
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) (μ := μ)
        (huM.integrable n).aestronglyMeasurable
        (ae_of_all μ (fun ω ↦ A.honest_bound (ω n).1 i : ∀ ω, ‖u i n ω‖ ≤ G.rewardBound)))
  have hD (n : ℕ) : eLpNorm (d i n) 1 μ ≤ ENNReal.ofReal G.rewardBound := by
    have hn : ∀ ω : ℕ → G.Turn, ‖d i n ω‖ ≤ G.rewardBound := by
      intro ω
      rw [show d i n ω = -A.reply (ω n).1 i from rfl, norm_neg, Real.norm_eq_abs]
      exact A.reply_bound (ω n).1 i
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      (eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) (μ := μ)
        (hdM.integrable n).aestronglyMeasurable (ae_of_all μ hn))
  have hu := huM.ae_tendsto_limitProcess hU
  have hd := hdM.ae_tendsto_limitProcess hD
  filter_upwards [hu, hd] with ω huω hdω
  have hd' : Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 (D ω i)) := by
    simpa only [Pi.neg_apply, neg_neg] using hdω.neg
  exact ⟨huω, hd', le_of_tendsto_of_tendsto' huω hd'
    (fun n ↦ ContinuationLimits.honest_le_reply Q hθ σ A (ω n).1 i)⟩

#print axioms setIntegral_next_record_succ
#print axioms honest_reply_accounts_converge

end

end DeterministicGame.RelativeRows
