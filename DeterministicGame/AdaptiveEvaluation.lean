module

public import DeterministicGame.HistoryExpectation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Finite-horizon evaluation under adaptive rows -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

def marginal (h : G.History) (n : ℕ) : Measure G.Turn :=
  (Q.lawFrom hθ h σ).map (fun ω ↦ ω n)

instance marginal_probability (h : G.History) (n : ℕ) :
    IsProbabilityMeasure (Q.marginal hθ σ h n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).2 inferInstance

@[simp] theorem marginal_zero (h : G.History) :
    Q.marginal hθ σ h 0 = (G.initialTurn h σ).toMeasure := by
  have heq : (fun ω : ℕ → G.Turn ↦ ω 0) =
      (fun x : Finset.Iic 0 → G.Turn ↦ x ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  unfold marginal
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop)]
  unfold lawFrom Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (G.initialTurn h σ).toMeasure) using 1
  congr 1

theorem marginal_succ (h : G.History) (n : ℕ) :
    Q.marginal hθ σ h (n + 1) = Q.nextKernel hθ σ ∘ₘ Q.marginal hθ σ h n := by
  let μ := Q.lawFrom hθ h σ
  let π := Preorder.frestrictLe (π := fun _ : ℕ ↦ G.Turn) n
  let ev := fun z : Finset.Iic n → G.Turn ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hπ : Measurable π := by dsimp [π]; fun_prop
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hpair : μ.map π ⊗ₘ Q.turnKernel hθ σ n = μ.map (fun ω ↦ (π ω, ω (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ G.Turn) (κ := Q.turnKernel hθ σ)
      (μ₀ := (G.initialTurn h σ).toMeasure) (a := n)
  have hk : Q.turnKernel hθ σ n =
      Q.nextKernel hθ σ ∘ₖ Kernel.deterministic ev hev := by
    rw [Kernel.comp_deterministic_eq_comap]
    apply Kernel.ext
    intro x
    rfl
  calc
    _ = (μ.map (fun ω ↦ (π ω, ω (n + 1)))).snd :=
      (Measure.map_map measurable_snd (hπ.prodMk (measurable_pi_apply _))).symm
    _ = Q.turnKernel hθ σ n ∘ₘ μ.map π := by rw [← hpair, Measure.snd_compProd]
    _ = Q.nextKernel hθ σ ∘ₘ (μ.map π).map ev := by
      rw [← Measure.deterministic_comp_eq_map hev, Measure.comp_assoc, ← hk]
    _ = _ := by rw [Measure.map_map hev hπ]; rfl

theorem expectedAverage_eq_marginals (h : G.History) (i : I) (N : ℕ) :
    Q.expectedAverageFrom hθ h σ i N =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, G.stageReward i x ∂Q.marginal hθ σ h n := by
  rw [expectedAverageFrom, BoundedPayoffs.Process.expectedAverage_eq]
  apply congrArg ((N : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro n _
  change (∫ x, G.stageReward i (x n) ∂Q.lawFrom hθ h σ) =
    ∫ x, G.stageReward i x ∂((Q.lawFrom hθ h σ).map (fun ω ↦ ω n))
  exact (integral_map (measurable_pi_apply n).aemeasurable
    (G.measurable_stageReward i).aestronglyMeasurable).symm

/-- The expected sum for the remaining dates, starting just after the current move. -/
def turnTotal (i : I) : ℕ → G.Turn → ℝ
  | 0, _ => 0
  | n + 1, x => G.stageReward i x +
      ∫ y, turnTotal i n y ∂Q.nextKernel hθ σ x

theorem turnTotal_bound (i : I) (n : ℕ) (x : G.Turn) :
    ‖Q.turnTotal hθ σ i n x‖ ≤ n * G.rewardBound := by
  induction n generalizing x with
  | zero => simp [turnTotal]
  | succ n ih =>
    have h := norm_integral_le_of_norm_le_const
      (μ := Q.nextKernel hθ σ x) (ae_of_all _ ih)
    rw [probReal_univ, mul_one] at h
    simpa only [turnTotal, Nat.cast_succ, add_mul, one_mul, add_comm] using
      (norm_add_le _ _).trans (add_le_add (G.norm_stageReward_le i x) h)

private theorem turnTotal_integrable (i : I) (n : ℕ) (μ : Measure G.Turn)
    [IsFiniteMeasure μ] : Integrable (Q.turnTotal hθ σ i n) μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _
    (ae_of_all _ (Q.turnTotal_bound hθ σ i n))

/-- The expected sum starts before the current decision. -/
def historyTotal (i : I) (n : ℕ) (h : G.History) : ℝ :=
  ∫ x, Q.turnTotal hθ σ i n x ∂(G.initialTurn h σ).toMeasure

private theorem integral_turnTotal (h : G.History) (i : I) (n k : ℕ) :
    (∫ x, Q.turnTotal hθ σ i n x ∂Q.marginal hθ σ h k) =
      ∑ t ∈ Finset.range n, ∫ x, G.stageReward i x ∂Q.marginal hθ σ h (t + k) := by
  induction n generalizing k with
  | zero => simp [turnTotal]
  | succ n ih =>
    let κ := Q.nextKernel hθ σ
    let μ := Q.marginal hθ σ h k
    have hi : Integrable (Q.turnTotal hθ σ i n) (κ ∘ₘ μ) :=
      Q.turnTotal_integrable hθ σ i n _
    have hr : Integrable (G.stageReward i) μ :=
      Integrable.of_bound (G.measurable_stageReward i).aestronglyMeasurable _
        (ae_of_all _ (G.norm_stageReward_le i))
    change (∫ x, G.stageReward i x + (∫ y, Q.turnTotal hθ σ i n y ∂κ x) ∂μ) = _
    have hcomp : (∫ y, Q.turnTotal hθ σ i n y ∂(κ ∘ₘ μ)) =
        ∫ x, (∫ y, Q.turnTotal hθ σ i n y ∂κ x) ∂μ := by
      rw [Measure.comp_eq_comp_const_apply]
      exact Kernel.integral_comp (by rwa [← Measure.comp_eq_comp_const_apply])
    have hc : Integrable (fun x ↦ ∫ y, Q.turnTotal hθ σ i n y ∂κ x) μ := by
      rw [Measure.comp_eq_comp_const_apply] at hi
      exact hi.integral_comp
    rw [integral_add hr hc, ← hcomp]
    change (∫ x, G.stageReward i x ∂μ) +
      (∫ y, Q.turnTotal hθ σ i n y ∂(Q.nextKernel hθ σ ∘ₘ Q.marginal hθ σ h k)) = _
    rw [← Q.marginal_succ hθ σ h k, ih (k + 1), Finset.sum_range_succ']
    simp only [add_comm, add_left_comm, Nat.add_zero]
    rfl

theorem expectedAverage_eq_historyTotal (h : G.History) (i : I) (n : ℕ) :
    Q.expectedAverageFrom hθ h σ i n = (n : ℝ)⁻¹ * Q.historyTotal hθ σ i n h := by
  rw [expectedAverage_eq_marginals, historyTotal, ← Q.marginal_zero hθ σ h,
    integral_turnTotal]
  simp

open scoped Classical in
theorem integral_initialTurn (h : G.History) (f : G.Turn → ℝ) :
    (∫ x, f x ∂(G.initialTurn h σ).toMeasure) =
      ∑ a, (G.jointPMF σ h a).toReal * f ⟨h, a⟩ := by
  classical
  let : MeasurableSpace (G.JointAction h.current) := ⊤
  let : MeasurableSingletonClass (G.JointAction h.current) := ⟨fun _ ↦ trivial⟩
  have hm : Measurable (fun a : G.JointAction h.current ↦ (⟨h, a⟩ : G.Turn)) :=
    measurable_of_countable _
  rw [Game.initialTurn, ← PMF.toMeasure_map _ _ hm,
    integral_map hm.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    PMF.integral_eq_sum]
  rfl

/-- Conditional continuation after the current joint action. -/
theorem integral_nextTurn (i : I) (n : ℕ) (x : G.Turn) :
    (∫ y, Q.turnTotal hθ σ i n y ∂Q.nextKernel hθ σ x) =
      ∑ t, (Q.row x.1 x.2 t).toReal *
        feasibleContinuation G x.1 (Q.historyTotal hθ σ i n) x.2 t := by
  classical
  let : MeasurableSpace S := ⊤
  let : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let p := Q.row x.1 x.2
  let f (t : S) (ht : p t ≠ 0) :=
    (G.initialTurn (x.1.extend x.2 t (fun hz ↦ ht ((Q.row_eq_zero_iff hθ _ _ _).2 hz))) σ).toMeasure
  let κ : Kernel S G.Turn :=
    ⟨fun t ↦ if ht : p t = 0 then 0 else f t ht, measurable_of_countable _⟩
  have hκ : Q.nextKernel hθ σ x = κ ∘ₘ p.toMeasure := by
    ext u hu
    change (Q.nextTurn hθ σ x).toMeasure u = _
    rw [nextTurn, PMF.toMeasure_bindOnSupport_apply _ _ hu, Measure.bind_apply hu κ.aemeasurable,
      lintegral_fintype, tsum_fintype]
    apply Finset.sum_congr rfl
    intro t _
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton t), mul_comm]
    by_cases hz : p t = 0 <;> simp [κ, f, p, hz]
  rw [hκ, Measure.comp_eq_comp_const_apply, Kernel.integral_comp,
    Kernel.const_apply, PMF.integral_eq_sum]
  · apply Finset.sum_congr rfl
    intro t _
    by_cases ht : p t = 0
    · change (p t).toReal • _ = (p t).toReal * _
      rw [ht]
      simp
    · have ht' := fun hn ↦ ht ((Q.row_eq_zero_iff hθ _ _ _).2 hn)
      change (p t).toReal * (∫ y, Q.turnTotal hθ σ i n y ∂κ t) = (p t).toReal * _
      rw [feasibleContinuation, dite_eq_left ht']
      change (p t).toReal * (∫ y, Q.turnTotal hθ σ i n y ∂(if hy : p t = 0 then 0 else f t hy)) = _
      rw [dite_eq_right ht]
      rfl
  · rw [← Measure.comp_eq_comp_const_apply, ← hκ]
    exact Q.turnTotal_integrable hθ σ i n _

@[simp] theorem historyTotal_zero (i : I) (h : G.History) :
    Q.historyTotal hθ σ i 0 h = 0 := by simp [historyTotal, turnTotal]

open scoped Classical in
/-- The Bellman evaluation formula for a supplied behavioral profile. The
state row may depend on the entire public history and current action. -/
theorem historyTotal_succ (i : I) (n : ℕ) (h : G.History) :
    Q.historyTotal hθ σ i (n + 1) h =
      ∑ a, (G.jointPMF σ h a).toReal * (G.reward i h.current a +
        ∑ t, (Q.row h a t).toReal * feasibleContinuation G h
          (Q.historyTotal hθ σ i n) a t) := by
  rw [historyTotal, integral_initialTurn]
  apply Finset.sum_congr rfl
  intro a _
  rw [turnTotal, integral_nextTurn]
  rfl

theorem norm_expectedAverage_le (h : G.History) (i : I) (N : ℕ) :
    ‖Q.expectedAverageFrom hθ h σ i N‖ ≤ G.rewardBound :=
  (G.rewardProcess i).norm_expectedAverage_le _ N

#print axioms expectedAverage_eq_historyTotal
#print axioms historyTotal_succ

end

end DeterministicGame.RelativeRows
