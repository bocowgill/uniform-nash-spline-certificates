module

public import DeterministicGame.AdaptiveRecordProcess

/-! # Conditional expected reward at a fixed absolute deadline -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

theorem historyTotal_bound (i : I) (n : ℕ) (k : G.History) :
    ‖Q.historyTotal hθ σ i n k‖ ≤ n * G.rewardBound := by
  have hb := norm_integral_le_of_norm_le_const (ae_of_all (G.initialTurn k σ).toMeasure
    (Q.turnTotal_bound hθ σ i n))
  rw [probReal_univ, mul_one] at hb
  exact hb

include hθ σ in
private theorem rowContinuation_bound (F : G.History → ℝ) (B : ℝ)
    (bound : ∀ k, ‖F k‖ ≤ B) (x : G.Turn) : ‖rowContinuation Q x.1 F x.2‖ ≤ B := by
  rw [← Q.integral_next_record hθ σ x F B bound]
  have hh := norm_integral_le_of_norm_le_const
    (ae_of_all (Q.nextKernel hθ σ x) fun (y : G.Turn) ↦ bound y.1)
  rwa [probReal_univ, mul_one] at hh

/-- Given an event seen by date n, a remaining finite total at the next
record measures exactly the rewards over the subsequent given duration. -/
theorem setIntegral_historyTotal (h : G.History) (i : I) (A : Set (ℕ → G.Turn))
    (k n : ℕ) (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n] A) :
    let μ := Q.lawFrom hθ h σ
    (∫ ω in A, Q.historyTotal hθ σ i k (ω (n+1)).1 ∂μ) =
      ∫ ω in A, ∑ j ∈ Finset.range k, G.stageReward i (ω (n+1+j)) ∂μ := by
  intro μ
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    classical
    let u := Q.historyTotal hθ σ i k
    let g (x : G.Turn) := rowContinuation Q x.1 u x.2
    let f (x : G.Turn) := G.stageReward i x + g x
    have hu := Q.historyTotal_bound hθ σ i k
    have hg : ∀ x, ‖g x‖ ≤ k * G.rewardBound := Q.rowContinuation_bound hθ σ u _ hu
    have hf (x : G.Turn) : ‖f x‖ ≤ G.rewardBound + k * G.rewardBound :=
      (norm_add_le _ _).trans (add_le_add (G.norm_stageReward_le i x) (hg x))
    have he (p : G.History) : Q.historyTotal hθ σ i (k+1) p = actionMean σ f p := by
      rw [Q.historyTotal_succ hθ σ i k, actionMean_eq_sum]
      rfl
    simp_rw [he]
    rw [← Q.setIntegral_actionMean_succ hθ σ h n f _ hf A hA]
    have hr : Integrable (fun ω : ℕ → G.Turn ↦ G.stageReward i (ω (n+1))) (μ.restrict A) :=
      Integrable.of_bound ((G.measurable_stageReward i).comp
        (measurable_pi_apply (n+1))).aestronglyMeasurable _
        (ae_of_all _ fun _ ↦ G.norm_stageReward_le i _)
    have hgi : Integrable (fun ω : ℕ → G.Turn ↦ g (ω (n+1))) (μ.restrict A) :=
      Integrable.of_bound ((measurable_of_countable g).comp
        (measurable_pi_apply (n+1))).aestronglyMeasurable _
        (ae_of_all _ fun _ ↦ hg _)
    change (∫ ω in A, G.stageReward i (ω (n+1)) + g (ω (n+1)) ∂μ) = _
    rw [integral_add hr hgi]
    have ha : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) (n+1)] A :=
      Filtration.piLE.mono (Nat.le_succ n) A hA
    have gt : (∫ ω in A, g (ω (n+1)) ∂μ) = ∫ ω in A, u (ω (n+1+1)).1 ∂μ := by
      rw [Q.setIntegral_next_turn hθ σ h (n+1) (fun y ↦ u y.1) _
        (fun y ↦ hu y.1) A ha]
      apply integral_congr_ae
      exact ae_of_all _ fun ω ↦ (Q.integral_next_record hθ σ (ω (n+1)) u _ hu).symm
    rw [gt, ih (n+1) ha]
    have hi : Integrable (fun ω : ℕ → G.Turn ↦
        ∑ j ∈ Finset.range k, G.stageReward i (ω (n+1+1+j))) (μ.restrict A) :=
      integrable_finsetSum _ fun j _ ↦ Integrable.of_bound
        ((G.measurable_stageReward i).comp
            (measurable_pi_apply (n+1+1+j))).aestronglyMeasurable _
        (ae_of_all _ fun _ ↦ G.norm_stageReward_le i _)
    rw [← integral_add hr hi]
    apply integral_congr_ae
    filter_upwards with ω
    rw [Finset.sum_range_succ', add_comm]
    simp [Nat.add_comm, Nat.add_left_comm]

#print axioms setIntegral_historyTotal

end

end DeterministicGame.RelativeRows
