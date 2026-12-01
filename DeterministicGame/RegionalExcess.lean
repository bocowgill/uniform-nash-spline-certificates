module

public import DeterministicGame.RegionalModes
public import Mathlib.Probability.ConditionalProbability

/-! # The excess of empirical modes vanishes on a recurrent cell -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

include hθ in
theorem admissible_tolerance_le_one : θ.toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hθ.le

open scoped Classical in
theorem recordLeakage_eq_hazard (C : Finset S) (ω : ℕ → G.Turn) (n : ℕ)
    (hin : (ω n).1.current ∈ C) :
    leakage G (recordMode Q σ (ω n).1) C =
      Q.stateCutHazard σ ω C (Finset.univ \ C) n := by
  classical
  rw [RelativeRows.stateCutHazard, ite_eq_left hin]
  simp only [leakage, successor, recordMode_tupleWeight]
  rfl

open scoped Classical in
/-- Almost-sure closure and cap tests on a cell of the original trajectory
law. Conditionalization does not alter the probabilities used in the tests. -/
theorem ae_record_excess_tendsto_zero {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ A.reply h i)
    (h : G.History) (C : Finset S) (d : I → ℝ) (E : Set (ℕ → G.Turn))
    (cell : ∀ᵐ ω ∂(Q.lawFrom hθ h σ).restrict E,
      RelativeRows.recurrentStates ω = C ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 c)) :
    ∀ᵐ ω ∂(Q.lawFrom hθ h σ).restrict E,
      Tendsto (fun n ↦ excess G (recordMode Q σ (ω n).1) C m d) atTop (𝓝 0) := by
  classical
  filter_upwards [cell, ae_restrict_of_ae (Q.ae_recurrent_hazards hθ σ h)] with ω hω hrec
  obtain ⟨hC, hlim⟩ := hω
  dsimp only at hrec
  have hout := hrec.1
  rw [hC] at hout
  have hinside : ∀ᶠ n in atTop, (ω n).1.current ∈ C := by
    simpa only [hC] using RelativeRows.eventually_mem_recurrentStates ω
  have hleak : Tendsto (fun n ↦ leakage G (recordMode Q σ (ω n).1) C) atTop (𝓝 0) :=
    (hout.tendsto_atTop_zero).congr' (hinside.mono fun n hn ↦
      (recordLeakage_eq_hazard Q σ C ω n hn).symm)
  let count (i : I) : ℝ := ∑ s : S, (Fintype.card (G.Action i s) : ℝ)
  let tail (i : I) (n : ℕ) := max (0 : ℝ) (A.reply (ω n).1 i - d i)
  have ht (i : I) : Tendsto (tail i) atTop (𝓝 0) := by
    obtain ⟨c, hc, hb⟩ := hlim i
    simpa only [max_eq_left (sub_nonpos.mpr hc)] using
      (show Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds).max
        (hb.sub_const (d i))
  have hsum : Tendsto (fun n ↦ ∑ i, count i * tail i n) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset I) (fun i _ ↦ (ht i).const_mul (count i))
  have hh := hleak.add hsum
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun n ↦ mode_excess_nonneg _ _
      (admissible_tolerance_le_one hθ) (recordMode_admissible Q hθ σ _) C m d))
    ?_
  filter_upwards [hinside] with n hn
  simp only [excess, ite_eq_left hn, zero_add]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ∑ _ : G.Action i (ω n).1.current, tail i n := by
      apply Finset.sum_le_sum
      intro b _
      exact max_le_max_left 0 (sub_le_sub_right
        (recordMode_cap_le_reply Q hθ σ A time m floor (ω n).1 i b) (d i))
    _ = (Fintype.card (G.Action i (ω n).1.current) : ℝ) * tail i n := by
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (s := Finset.univ) (f := fun s : S ↦ (Fintype.card (G.Action i s) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ (ω n).1.current)) (le_max_left _ _)

#print axioms ae_record_excess_tendsto_zero

open scoped Classical in
theorem tendsto_average_excess_on_cell {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ A.reply h i)
    (h : G.History) (C : Finset S) (d : I → ℝ) (E : Set (ℕ → G.Turn))
    (cell : ∀ᵐ ω ∂(Q.lawFrom hθ h σ).restrict E,
      RelativeRows.recurrentStates ω = C ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 c)) :
    let μ := Q.lawFrom hθ h σ
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      excess G (recordMode Q σ (ω n).1) C m d ∂μ) atTop (𝓝 0) := by
  intro μ
  let x (n : ℕ) (ω : ℕ → G.Turn) := excess G (recordMode Q σ (ω n).1) C m d
  obtain ⟨B, hB⟩ := (isCompact_featureSet G C m d θ.toReal).isBounded.exists_norm_le
  have hb (n : ℕ) (ω : ℕ → G.Turn) : ‖x n ω‖ ≤ B := by
    have h := hB _ (recordFeature_mem Q hθ σ C m d (ω n).1)
    exact (norm_le_pi_norm (recordFeature Q σ C m d (ω n).1)
      (.inr (.inr ()))).trans h
  have hx (n : ℕ) : Measurable (x n) :=
    (measurable_of_countable (fun y : G.Turn ↦ excess G (recordMode Q σ y.1) C m d)).comp
      (measurable_pi_apply n)
  have ht : Tendsto (fun n ↦ ∫ ω in E, x n ω ∂μ) atTop (𝓝 0) := by
    have hl := tendsto_integral_of_dominated_convergence (μ := μ.restrict E)
      (F := x) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ B)
      (fun n ↦ (hx n).aestronglyMeasurable) (integrable_const B)
      (fun n ↦ ae_of_all _ (hb n)) (ae_record_excess_tendsto_zero Q hθ σ A time m floor h C d E cell)
    simpa only [integral_zero] using hl
  refine ht.cesaro.congr fun N ↦ ?_
  rw [integral_const_mul, integral_finsetSum (f := x) _ (fun n _ ↦
    Integrable.of_bound (hx n).aestronglyMeasurable B (ae_of_all _ (hb n)))]

#print axioms tendsto_average_excess_on_cell

end

end DeterministicGame.RegionalOccupation
