module

public import DeterministicGame.RecordMenus
public import DeterministicGame.RegionalMinmax
public import DeterministicGame.AdaptiveStoppingCost

/-! # Small-cost adaptive public trees with regional terminal options -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

private theorem initial_record_ae (h : G.History) :
    ∀ᵐ ω ∂Q.lawFrom hθ h σ, (ω 0).1 = h := by
  have he : ∀ᵐ x ∂Q.marginal hθ σ h 0, x.1 ∈ ({h} : Set G.History) := by
    rw [Q.marginal_zero]
    exact RelativeRows.actionKernel_ae_history σ h
  exact (ae_map_iff (measurable_pi_apply 0).aemeasurable
    (show MeasurableSet {x : G.Turn | x.1 ∈ ({h} : Set G.History)} from by trivial)).1 he

open scoped Classical in
include hθ in
private theorem honestBellman_norm_le (F : G.History → ℝ) (R : ℝ)
    (bound : ∀ k, ‖F k‖ ≤ R) (h : G.History) :
    ‖honestBellman Q σ h F‖ ≤ R := by
  have b (a : G.JointAction h.current) : ‖rowContinuation Q h F a‖ ≤ R := by
    let x : G.Turn := ⟨h,a⟩
    rw [show rowContinuation Q h F a = ∫ y, F y.1 ∂Q.nextKernel hθ σ x from
      (Q.integral_next_record hθ σ x F R bound).symm]
    have hb := norm_integral_le_of_norm_le_const
      (ae_of_all (Q.nextKernel hθ σ x) fun y ↦ bound y.1)
    simpa only [probReal_univ, mul_one] using hb
  have hs : ∑ a : G.JointAction h.current, (G.jointPMF σ h a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ (G.jointPMF σ h).apply_ne_top a)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (G.jointPMF σ h).tsum_coe
  unfold honestBellman
  calc
    _ ≤ ∑ a, ‖(G.jointPMF σ h a).toReal * rowContinuation Q h F a‖ := norm_sum_le _ _
    _ ≤ ∑ a, (G.jointPMF σ h a).toReal * R := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (b a) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

open scoped Classical in
/-- The canonical honest fold of a bounded terminal function is its expectation
at the fixed physical date under the adaptive trajectory. -/
theorem honest_fold_eq_integral (F : G.History → ℝ) (R : ℝ) (bound : ∀ k, ‖F k‖ ≤ R)
    (n : ℕ) (h : G.History) :
    truncatedAccount (fun _ ↦ False) F (honestBellman Q σ) n h =
      ∫ ω, F (ω n).1 ∂Q.lawFrom hθ h σ := by
  induction n generalizing F h with
  | zero =>
    change F h = ∫ ω, F (ω 0).1 ∂Q.lawFrom hθ h σ
    rw [integral_congr_ae ((initial_record_ae Q hθ σ h).mono (fun _ he ↦ congrArg F he))]
    rw [integral_const, probReal_univ, one_smul]
  | succ n ih =>
    let B (f : G.History → ℝ) (h : G.History) := honestBellman Q σ h f
    have hs (n : ℕ) (h : G.History) :
        truncatedAccount (fun _ ↦ False) F (honestBellman Q σ) (n+1) h =
        truncatedAccount (fun _ ↦ False) (B F) (honestBellman Q σ) n h := by
      induction n generalizing h with
      | zero => simp [truncatedAccount, B]
      | succ n ih =>
        simp only [truncatedAccount, ite_false] at ih ⊢
        exact congrArg (honestBellman Q σ h) (funext ih)
    rw [hs, ih (B F) (honestBellman_norm_le Q hθ σ F R bound)]
    let μ := Q.lawFrom hθ h σ
    have hcond := Q.condExp_next_record_preAction hθ σ h n F R bound
    change μ[(fun ω ↦ F (ω (n + 1)).1) | RelativeRows.preActionFiltration G n] =ᵐ[μ]
      (fun ω ↦ B F (ω n).1) at hcond
    change (∫ ω, B F (ω n).1 ∂μ) = ∫ ω, F (ω (n + 1)).1 ∂μ
    rw [← integral_congr_ae hcond, integral_condExp ((RelativeRows.preActionFiltration G).le n)]

#print axioms honest_fold_eq_integral

/-- At each terminal history choose either a regional payoff and cap at its
state, or a timeout with both values equal to the minmax floor. -/
structure TerminalAssignment (G : Game I S) (r M : ℝ) (m : I → S → ℝ) where
  value : G.History → I → ℝ
  ceiling : G.History → I → ℝ
  timeout : G.History → ℝ
  valid : ∀ h, (timeout h = 1 ∧ value h = fun i ↦ m i h.current) ∧
      ceiling h = (fun i ↦ m i h.current) ∨
    timeout h = 0 ∧ ∃ C : Finset S, h.current ∈ C ∧
      (value h, ceiling h) ∈ regionalMenu G r M C m

open scoped Classical in
theorem exists_terminal_assignment {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (mlimits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (bound : ∀ i t, |m i t| ≤ G.rewardBound)
    (M η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) (hM : G.rewardBound + 2*η < M) :
    ∃ (leaf : TerminalAssignment G θ.toReal M m) (n : ℕ),
      truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n
        (Game.History.initial s) < δ ∧
      (∀ h i, m i h.current ≤ leaf.ceiling h i) ∧
      (∀ h i, leaf.ceiling h i ≤ L.reply h i + 3*η) ∧
      (∀ h i, L.honest h i - 3*η - 2*G.rewardBound * leaf.timeout h ≤ leaf.value h i) := by
  classical
  let Good := recordHasMenu Q hθ σ L m M (3*η)
  let pair (h : G.History) : (I → ℝ) × (I → ℝ) :=
    if hg : Good h then Classical.choose ((Classical.choose_spec hg).2)
    else (fun i ↦ m i h.current, fun i ↦ m i h.current)
  let timeout (h : G.History) : ℝ := if Good h then 0 else 1
  have chooseGood (h : G.History) (hg : Good h) :
      ∃ C : Finset S, h.current ∈ C ∧ pair h ∈ regionalMenu G θ.toReal M C m ∧
        ∀ i, |L.honest h i - (pair h).1 i| ≤ 3*η ∧ (pair h).2 i ≤ L.reply h i + 3*η := by
    refine ⟨Classical.choose hg, (Classical.choose_spec hg).1, ?_⟩
    simpa only [pair, dite_eq_left hg] using Classical.choose_spec ((Classical.choose_spec hg).2)
  let leaf : TerminalAssignment G θ.toReal M m := {
    value := fun h ↦ (pair h).1
    ceiling := fun h ↦ (pair h).2
    timeout := timeout
    valid := fun h ↦ by
      by_cases hg : Good h
      · obtain ⟨C,hs,hm,_⟩ := chooseGood h hg
        exact Or.inr ⟨by simp [timeout, hg], C, hs, hm⟩
      · exact Or.inl ⟨⟨by simp [timeout, hg], by simp [pair, hg]⟩, by simp [pair, hg]⟩ }
  have hfold (n : ℕ) : truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n
        (Game.History.initial s) =
      (Q.lawFrom hθ (Game.History.initial s) σ).real {ω | ¬Good (ω n).1} := by
    have B (k : G.History) : ‖timeout k‖ ≤ 1 := by
      by_cases he : Good k <;> simp [timeout, he]
    rw [honest_fold_eq_integral Q hθ σ timeout 1 B]
    let A : Set (ℕ → G.Turn) := {ω | ¬Good (ω n).1}
    have hA : MeasurableSet A :=
      ((measurable_of_countable (fun x : G.Turn ↦ x.1)).comp (measurable_pi_apply n))
        (show MeasurableSet {h : G.History | ¬Good h} by trivial)
    rw [← integral_indicator_one hA]
    apply integral_congr_ae
    apply ae_of_all
    intro ω
    by_cases he : Good (ω n).1 <;> simp [timeout, A, he]
  have hsmall := (tendsto_record_hasMenu_failure Q hθ σ L time s m floor M η hη hM).eventually_lt_const hδ
  obtain ⟨n, hn⟩ := hsmall.exists
  refine ⟨leaf,n,by rwa [hfold], ?_, ?_, ?_⟩
  · intro h i
    change m i h.current ≤ (pair h).2 i
    by_cases hg : Good h
    · obtain ⟨C, hs, hm, _⟩ := chooseGood h hg
      exact regionalMenu_floor_le_cap hθ M C m mlimits _ hm _ hs i
    · simp [pair, hg]
  · intro h i
    change (pair h).2 i ≤ L.reply h i + 3*η
    by_cases hg : Good h
    · exact (chooseGood h hg).choose_spec.2.2 i |>.2
    · simp only [pair, dite_eq_right hg]
      linarith only [floor h i, hη]
  · intro h i
    change L.honest h i - 3*η - 2*G.rewardBound * timeout h ≤ (pair h).1 i
    by_cases hg : Good h
    · have he := (abs_le.mp ((chooseGood h hg).choose_spec.2.2 i).1).2
      simp only [timeout, ite_eq_left hg, mul_zero, sub_zero]
      linarith
    · have hu := (abs_le.mp (L.honest_bound h i)).2
      have hm := (abs_le.mp (bound i h.current)).1
      simp only [timeout, ite_eq_right hg, mul_one, pair, dite_eq_right hg]
      linarith

#print axioms exists_terminal_assignment

end

end DeterministicGame.RegionalOccupation
