module

public import DeterministicGame.AdaptivePreAction
public import DeterministicGame.AdaptiveOccupation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Bounded observables and conditional occupation in the adaptive game -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

/-- Exact integration against an observed finite history, for any bounded
observable of the next turn. -/
theorem setIntegral_next_turn (h : G.History) (n : ℕ) (f : G.Turn → ℝ) (R : ℝ)
    (bound : ∀ y, ‖f y‖ ≤ R) (A : Set (ℕ → G.Turn))
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n] A) :
    let μ := Q.lawFrom hθ h σ
    (∫ ω in A, f (ω (n+1)) ∂μ) =
      ∫ ω in A, (∫ y, f y ∂Q.nextKernel hθ σ (ω n)) ∂μ := by
  intro μ
  let π := Preorder.frestrictLe (π := fun _ : ℕ ↦ G.Turn) n
  let κ := Q.turnKernel hθ σ n
  let P (ω : ℕ → G.Turn) := (π ω, ω (n+1))
  have hπ : Measurable π := by dsimp [π]; fun_prop
  have hP : Measurable P := hπ.prodMk (measurable_pi_apply (n+1))
  rw [Filtration.piLE_eq_comap_frestrictLe] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hpair : μ.map π ⊗ₘ κ = μ.map P :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ G.Turn) (κ := Q.turnKernel hθ σ)
      (μ₀ := (G.initialTurn h σ).toMeasure) (a := n)
  have hν : IsProbabilityMeasure (μ.map π) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  let g (z : (Finset.Iic n → G.Turn) × G.Turn) : ℝ := f z.2
  have hg : Measurable g := (measurable_of_countable f).comp measurable_snd
  have hgi : Integrable g (μ.map π ⊗ₘ κ) :=
    Integrable.of_bound hg.aestronglyMeasurable R (ae_of_all _ fun z ↦ bound z.2)
  let C := B ×ˢ (Set.univ : Set G.Turn)
  have hC : MeasurableSet C := hB.prod MeasurableSet.univ
  have hpC : P ⁻¹' C = π ⁻¹' B := by ext x; simp [P, C]
  change (∫ ω in π ⁻¹' B, g (P ω) ∂μ) = _
  rw [← hpC, ← setIntegral_map hC hg.aestronglyMeasurable hP.aemeasurable, ← hpair]
  rw [hpC]
  change (∫ z in B ×ˢ (Set.univ : Set G.Turn), g z ∂(μ.map π ⊗ₘ κ)) =
    ∫ ω in π ⁻¹' B, (∫ y, f y ∂Q.nextKernel hθ σ (ω n)) ∂μ
  rw [Measure.setIntegral_compProd hB MeasurableSet.univ hgi.integrableOn]
  simp only [Measure.restrict_univ]
  let inner (z : Finset.Iic n → G.Turn) := ∫ y, f y ∂κ z
  have hi : Measurable inner := measurable_of_countable _
  change (∫ z in B, inner z ∂μ.map π) = ∫ ω in π ⁻¹' B, inner (π ω) ∂μ
  exact setIntegral_map hB hi.aestronglyMeasurable hπ.aemeasurable

#print axioms setIntegral_next_turn

/-- The mean over the prescribed independent product at a given record. -/
def actionMean (f : G.Turn → ℝ) (k : G.History) : ℝ :=
  ∫ y, f y ∂actionKernel σ k

theorem norm_actionMean_le (f : G.Turn → ℝ) (R : ℝ) (bound : ∀ y, ‖f y‖ ≤ R)
    (k : G.History) : ‖actionMean σ f k‖ ≤ R := by
  have h := norm_integral_le_of_norm_le_const (ae_of_all (actionKernel σ k) bound)
  rw [probReal_univ, mul_one] at h
  exact h

/-- The adaptive next-turn kernel first fixes the record, then draws the
independent current actions. This averaging holds for every observed turn. -/
theorem integral_next_turn_actionMean (f : G.Turn → ℝ) (R : ℝ)
    (bound : ∀ y, ‖f y‖ ≤ R) (x : G.Turn) :
    (∫ y, f y ∂Q.nextKernel hθ σ x) =
      ∫ y, actionMean σ f y.1 ∂Q.nextKernel hθ σ x := by
  have hi : Integrable f (Q.nextKernel hθ σ x) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable R (ae_of_all _ bound)
  have hj : Integrable (fun y : G.Turn ↦ actionMean σ f y.1) (Q.nextKernel hθ σ x) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable R
      (ae_of_all _ fun y ↦ norm_actionMean_le σ f R bound y.1)
  rw [Q.nextKernel_comp_history hθ σ] at hi hj ⊢
  rw [Kernel.integral_comp hi, Kernel.integral_comp hj]
  apply integral_congr_ae
  filter_upwards with k
  have he : (fun y : G.Turn ↦ actionMean σ f y.1) =ᵐ[actionKernel σ k]
      (fun _ ↦ actionMean σ f k) :=
    (actionKernel_ae_history σ k).mono (fun y hy ↦ congrArg (actionMean σ f) hy)
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  rfl

theorem setIntegral_actionMean_succ (h : G.History) (n : ℕ) (f : G.Turn → ℝ) (R : ℝ)
    (bound : ∀ y, ‖f y‖ ≤ R) (A : Set (ℕ → G.Turn))
    (hA : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n] A) :
    let μ := Q.lawFrom hθ h σ
    (∫ ω in A, f (ω (n+1)) ∂μ) =
      ∫ ω in A, actionMean σ f (ω (n+1)).1 ∂μ := by
  intro μ
  rw [Q.setIntegral_next_turn hθ σ h n f R bound A hA,
    Q.setIntegral_next_turn hθ σ h n (fun y ↦ actionMean σ f y.1) R
      (fun y ↦ norm_actionMean_le σ f R bound y.1) A hA]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ Q.integral_next_turn_actionMean hθ σ f R bound (ω n))

#print axioms integral_next_turn_actionMean
#print axioms setIntegral_actionMean_succ

/-- On every measurable event, empirical observations can be replaced in
mean by the prescribed independent-action expectation. The event is never
used to change the action law. -/
theorem tendsto_event_average_sub_actionMean (h : G.History) (f : G.Turn → ℝ)
    (bf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      (f (ω n) - actionMean σ f (ω n).1) ∂μ) atTop (𝓝 0) := by
  intro μ
  let a (n : ℕ) (ω : ℕ → G.Turn) := f (ω n)
  let b (n : ℕ) (ω : ℕ → G.Turn) := actionMean σ f (ω n).1
  have ha (n : ℕ) : Measurable (a n) :=
    (measurable_of_countable f).comp (measurable_pi_apply n)
  have hb (n : ℕ) : Measurable (b n) :=
    (measurable_of_countable (fun z : G.Turn ↦ actionMean σ f z.1)).comp (measurable_pi_apply n)
  have hbound (y : G.Turn) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (bf y).1]
    exact (bf y).2
  have bb (n : ℕ) (ω : ℕ → G.Turn) : b n ω ∈ Icc (0 : ℝ) 1 := by
    have hn : 0 ≤ actionMean σ f (ω n).1 := integral_nonneg (fun _ ↦ (bf _).1)
    have hu := norm_actionMean_le σ f 1 hbound (ω n).1
    rw [Real.norm_eq_abs, abs_of_nonneg hn] at hu
    exact ⟨hn, hu⟩
  refine tendsto_event_average_sub (μ := μ) a b ha hb (fun _ _ ↦ bf _) bb ?_ E hE
  intro A hA
  obtain ⟨d, hd⟩ := eventually_atTop.mp (measurable_cylinder_eventually A hA)
  refine eventually_atTop.mpr ⟨d+1, fun n hn ↦ ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    exact Q.setIntegral_actionMean_succ hθ σ h n f 1 hbound A (hd n (by omega))

open scoped Classical in
theorem actionMean_eq_sum (f : G.Turn → ℝ) (k : G.History) :
    actionMean σ f k = ∑ a, (G.jointPMF σ k a).toReal * f ⟨k,a⟩ :=
  integral_initialTurn σ k f

#print axioms tendsto_event_average_sub_actionMean

open scoped Classical in
/-- Conditional empirical flow balance for the prescribed independent
products and adaptive row tables. -/
theorem tendsto_event_average_product_flow (h : G.History)
    (t : S) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ((if (ω n).1.current = t then 1 else 0) -
        ∑ a, (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal) ∂μ)
      atTop (𝓝 0) := by
  classical
  intro μ
  let f (y : G.Turn) : ℝ := (Q.row y.1 y.2 t).toReal
  have hf (y : G.Turn) : f y ∈ Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Q.row y.1 y.2).coe_le_one t)
  let g (y : G.Turn) : ℝ := if y.1.current = t then 1 else 0
  have hg (y : G.Turn) : ‖g y‖ ≤ 1 := by
    by_cases he : y.1.current = t <;> simp [g, he]
  have hfn (y : G.Turn) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf y).1]
    exact (hf y).2
  have hin (F : G.Turn → ℝ) (bound : ∀ y, ‖F y‖ ≤ 1) (n : ℕ) :
      Integrable (fun ω : ℕ → G.Turn ↦ F (ω n)) (μ.restrict E) :=
    Integrable.of_bound ((measurable_of_countable F).comp (measurable_pi_apply n)).aestronglyMeasurable
      1 (ae_of_all _ fun _ ↦ bound _)
  let d₁ (n : ℕ) (ω : ℕ → G.Turn) := g (ω n) - f (ω n)
  let d₂ (n : ℕ) (ω : ℕ → G.Turn) := f (ω n) - actionMean σ f (ω n).1
  have h₁ : Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, d₁ n ω ∂μ)
      atTop (𝓝 0) := Q.tendsto_event_average_flow_balance hθ σ h t E hE
  have h₂ : Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, d₂ n ω ∂μ)
      atTop (𝓝 0) := Q.tendsto_event_average_sub_actionMean hθ σ h f hf E hE
  have hd := h₁.add h₂
  rw [add_zero] at hd
  refine hd.congr fun N ↦ ?_
  have i₁ : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, d₁ n ω) (μ.restrict E) :=
    (integrable_finsetSum _ (fun n _ ↦ (hin g hg n).sub (hin f hfn n))).const_mul _
  have i₂ : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, d₂ n ω) (μ.restrict E) :=
    (integrable_finsetSum _ (fun n _ ↦ (hin f hfn n).sub
      (hin (fun y ↦ actionMean σ f y.1) (fun y ↦ norm_actionMean_le σ f 1 hfn y.1) n))).const_mul _
  change _ + _ = _
  rw [← integral_add i₁ i₂]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [d₁, d₂, sub_add_sub_cancel, actionMean_eq_sum, g, f]

#print axioms tendsto_event_average_product_flow

/-- The empirical replacement also holds for signed bounded rewards. -/
theorem tendsto_event_average_sub_actionMean_of_bound (h : G.History)
    (f : G.Turn → ℝ) (B : ℝ) (bound : ∀ x, ‖f x‖ ≤ B)
    (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      (f (ω n) - actionMean σ f (ω n).1) ∂μ) atTop (𝓝 0) := by
  intro μ
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let u (x : G.Turn) := (f x + C) / (2 * C)
  have hu (x : G.Turn) : u x ∈ Icc (0 : ℝ) 1 := by
    have hx := abs_le.mp ((bound x).trans (le_max_right 1 B))
    exact ⟨div_nonneg (by linarith only [hx.1]) (by positivity),
      (div_le_iff₀ (by positivity)).2 (by linarith only [hx.2])⟩
  have he (k : G.History) : actionMean σ u k = (actionMean σ f k + C) / (2*C) := by
    have hfi : Integrable f (actionKernel σ k) :=
      Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable B (ae_of_all _ bound)
    unfold actionMean u
    rw [integral_div, integral_add hfi (integrable_const C), integral_const,
      probReal_univ, one_smul]
  have hl := (Q.tendsto_event_average_sub_actionMean hθ σ h u hu E hE).const_mul (2*C)
  rw [mul_zero] at hl
  refine hl.congr fun N ↦ ?_
  change (2*C) * (∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
    (u (ω n) - actionMean σ u (ω n).1) ∂μ) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [he]
  unfold u
  field_simp
  ring

#print axioms tendsto_event_average_sub_actionMean_of_bound

end

end DeterministicGame.RelativeRows
