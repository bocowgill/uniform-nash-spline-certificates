module

public import DeterministicGame.AdaptiveConditionalRows
public import DeterministicGame.CylinderLimits

/-! # Conditional empirical flow in the adaptive trajectory -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]
variable {θ : ℝ≥0∞}

theorem measurable_cylinder_eventually {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (A : Set (∀ n, X n)) (hA : A ∈ measurableCylinders X) :
    ∀ᶠ n in atTop, MeasurableSet[Filtration.piLE (X := X) n] A := by
  obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
  filter_upwards [Ici_mem_atTop (s.sup id)] with n hn
  rw [Filtration.piLE_eq_comap_frestrictLe]
  let incl (i : s) : Finset.Iic n :=
    ⟨i, Finset.mem_Iic.mpr ((Finset.le_sup (f := id) i.property).trans hn)⟩
  let project (z : ∀ j : Finset.Iic n, X j) (i : s) : X i := z (incl i)
  have hp : Measurable project := Measurable.of_eval fun i ↦ measurable_pi_apply (incl i)
  exact ⟨project ⁻¹' B, hp hB, rfl⟩

open scoped Classical in
/-- For any measurable event, the integral of the empirical next-state
frequency minus the corresponding adaptive-row prediction tends to zero.
The predictions are computed under the original law even for a tail event. -/
theorem tendsto_event_average_next_state_sub_row
    (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile) (h : G.History)
    (t : S) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ((if (ω (n+1)).1.current = t then 1 else 0) - (Q.row (ω n).1 (ω n).2 t).toReal) ∂μ)
      atTop (𝓝 0) := by
  classical
  intro μ
  let W : Set G.Turn := {y | y.1.current = t}
  let a (n : ℕ) (ω : ℕ → G.Turn) : ℝ := W.indicator (1 : G.Turn → ℝ) (ω (n+1))
  let b (n : ℕ) (ω : ℕ → G.Turn) : ℝ := (Q.row (ω n).1 (ω n).2 t).toReal
  have ha (n : ℕ) : Measurable (a n) :=
    (measurable_const.indicator (by trivial)).comp (measurable_pi_apply (n+1))
  have hb (n : ℕ) : Measurable (b n) :=
    (measurable_of_countable (fun y : G.Turn ↦ (Q.row y.1 y.2 t).toReal)).comp
      (measurable_pi_apply n)
  have ab (n : ℕ) (ω : ℕ → G.Turn) : a n ω ∈ Icc (0 : ℝ) 1 := by
    by_cases ht : (ω (n+1)).1.current = t <;> simp [a, W, ht]
  have bb (n : ℕ) (ω : ℕ → G.Turn) : b n ω ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using (Q.row (ω n).1 (ω n).2).coe_le_one t)⟩
  have tests (A : Set (ℕ → G.Turn)) (hA : A ∈ measurableCylinders (fun _ : ℕ ↦ G.Turn)) :
      ∀ᶠ n in atTop, (∫ ω in A, a n ω ∂μ) = ∫ ω in A, b n ω ∂μ := by
    filter_upwards [measurable_cylinder_eventually A hA] with n hn
    have hi : Integrable (a n) μ :=
      Integrable.of_bound (ha n).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (ab n ω).1]
        exact (ab n ω).2)
    refine (setIntegral_condExp (Filtration.piLE.le n) hi hn).symm.trans ?_
    exact setIntegral_congr_ae (Filtration.piLE.le n _ hn)
      ((Q.condExp_next_state hθ σ h n t).mono fun _ hv _ ↦ hv)
  have hlim := tendsto_event_average_sub (μ := μ) a b ha hb ab bb tests E hE
  convert hlim using 1
  funext N
  apply integral_congr_ae
  filter_upwards with ω
  rfl

#print axioms tendsto_event_average_next_state_sub_row

open scoped Classical in
/-- The corresponding conditional empirical flow balance uses the current
state on the left. The difference from counting next states is only the
initial and final boundary. -/
theorem tendsto_event_average_flow_balance
    (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile) (h : G.History)
    (t : S) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      ((if (ω n).1.current = t then 1 else 0) - (Q.row (ω n).1 (ω n).2 t).toReal) ∂μ)
      atTop (𝓝 0) := by
  classical
  intro μ
  let f (n : ℕ) (ω : ℕ → G.Turn) : ℝ := if (ω n).1.current = t then 1 else 0
  let b (n : ℕ) (ω : ℕ → G.Turn) : ℝ := (Q.row (ω n).1 (ω n).2 t).toReal
  have hf (n : ℕ) : Measurable (f n) := (measurable_of_countable
    (fun y : G.Turn ↦ if y.1.current = t then (1 : ℝ) else 0)).comp (measurable_pi_apply n)
  have hb (n : ℕ) : Measurable (b n) :=
    (measurable_of_countable (fun y : G.Turn ↦ (Q.row y.1 y.2 t).toReal)).comp
      (measurable_pi_apply n)
  have hfn (n : ℕ) (ω : ℕ → G.Turn) : ‖f n ω‖ ≤ 1 := by
    by_cases ht : (ω n).1.current = t <;> simp [f, ht]
  have hbn (n : ℕ) (ω : ℕ → G.Turn) : ‖b n ω‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Q.row (ω n).1 (ω n).2).coe_le_one t)
  let D (N : ℕ) := ∫ ω in E, f N ω - f 0 ω ∂μ
  have hD (N : ℕ) : |D N| ≤ 2 * μ.real E := by
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
    exact ae_of_all _ fun ω ↦ (norm_sub_le (f N ω) (f 0 ω)).trans (by
      linarith only [hfn N ω, hfn 0 ω])
  have hB : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * D N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_comm] using
      tendsto_bdd_div_atTop_nhds_zero
        (Eventually.of_forall fun N ↦ (abs_le.mp (hD N)).1)
        (Eventually.of_forall fun N ↦ (abs_le.mp (hD N)).2)
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnext := Q.tendsto_event_average_next_state_sub_row hθ σ h t E hE
  refine ((show Tendsto
    (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (f (n+1) ω - b n ω) ∂μ)
    atTop (𝓝 0) from hnext).sub hB).congr ?_ |>.trans
      (by rw [sub_zero])
  intro N
  rw [← integral_const_mul]
  have hi (n : ℕ) : Integrable (fun ω ↦ f (n+1) ω - b n ω) (μ.restrict E) :=
    (Integrable.of_bound (hf (n+1)).aestronglyMeasurable 1 (ae_of_all _ (hfn (n+1)))).sub
      (Integrable.of_bound (hb n).aestronglyMeasurable 1 (ae_of_all _ (hbn n)))
  have hsum := (integrable_finsetSum (Finset.range N) (fun n _ ↦ hi n)).const_mul ((N : ℝ)⁻¹)
  have hfN (n : ℕ) : Integrable (f n) (μ.restrict E) :=
    Integrable.of_bound (hf n).aestronglyMeasurable 1 (ae_of_all _ (hfn n))
  have hbI : Integrable (fun ω ↦ (N : ℝ)⁻¹ * (f N ω - f 0 ω)) (μ.restrict E) :=
    ((hfN N).sub (hfN 0)).const_mul _
  rw [← integral_sub hsum hbI]
  apply integral_congr_ae
  filter_upwards with ω
  change (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, (f (n+1) ω - b n ω)) -
    (N : ℝ)⁻¹ * (f N ω - f 0 ω) =
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (f n ω - b n ω)
  rw [← Finset.sum_range_sub (fun n ↦ f n ω) N, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

#print axioms tendsto_event_average_flow_balance

end

end DeterministicGame.RelativeRows
