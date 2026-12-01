module

public import DeterministicGame.AuditBadWeight

/-! # Comparing actual simulator payoffs to the corrected adaptive game -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

variable {G} {θ : ℝ≥0∞}

def physicalContinuation (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (n : ℕ) (h : G.History) (a : G.JointAction h.current) : ℝ :=
  mean (Q.row h a) (feasibleContinuation G h (Q.historyTotal hθ σ i n) a)

open scoped Classical in
theorem physical_total_succ (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (n : ℕ) (h : G.History) :
    Q.historyTotal hθ σ i (n+1) h = mean (G.jointPMF σ h) (fun a ↦
      G.reward i h.current a + physicalContinuation Q hθ σ i n h a) :=
  Q.historyTotal_succ hθ σ i n h

theorem physical_total_abs_le (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (n : ℕ) (h : G.History) (hM : G.rewardBound ≤ M) :
    |Q.historyTotal hθ σ i n h| ≤ n * M := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hb := (Q.norm_expectedAverage_le hθ σ h i n).trans hM
    rw [RelativeRows.expectedAverage_eq_historyTotal, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hn'.le), mul_comm, ← div_eq_mul_inv] at hb
    exact (mul_comm M (n : ℝ)) ▸ (div_le_iff₀ hn').mp hb

theorem physicalContinuation_abs_le (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (n : ℕ) (h : G.History) (a : G.JointAction h.current) (hM : G.rewardBound ≤ M) :
    |physicalContinuation Q hθ σ i n h a| ≤ n * M := by
  classical
  unfold physicalContinuation
  apply abs_mean_le
  intro t
  unfold feasibleContinuation
  split
  · exact physical_total_abs_le M Q hθ σ i n _ hM
  · rw [abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (G.rewardBound_nonneg.trans hM)

variable (G)

theorem physicalContinuation_good (π : (E).Profile) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (n : ℕ) (h : G.History) (a : G.JointAction h.current)
    (good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)) :
    physicalContinuation (correctedRows G K L M θ π) hθ σ i n h a =
      mean (selectorPolicy G K L M π h a) (fun t ↦
        (correctedRows G K L M θ π).historyTotal hθ σ i n (h.extend a t t.property)) := by
  classical
  unfold physicalContinuation
  have hrow : (correctedRows G K L M θ π).row h a = selectedRow G K L M π h a := ite_eq_left good
  rw [hrow, selectedRow, mean_map]
  apply congrArg (mean (selectorPolicy G K L M π h a))
  funext t
  exact dite_eq_left t.property

theorem auditPayoff_abs_le (π : (E).Profile) (i : I) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) (n : ℕ) (h : G.History) (a : G.JointAction h.current) :
    |auditPayoff G K L M π (some i) n h a| ≤ n * paymentBound K L M := by
  classical
  unfold auditPayoff
  apply abs_mean_le
  intro b
  apply abs_mean_le
  intro t
  unfold roundContinuation
  split
  · exact roundTotal_abs_le G K L M π i hK hM bound n _
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_receipt_le G K L M i _ hK hM) (Nat.cast_nonneg _)

/-- Bounds on absolute integrand errors pass to the expectation of the
budget, even when that budget varies with the outcome. -/
theorem abs_mean_le_mean {A : Type} [Fintype A] (p : PMF A) {f b : A → ℝ}
    (h : ∀ a, |f a| ≤ b a) : |mean p f| ≤ mean p b := by
  refine abs_le.mpr ⟨?_, mean_mono _ fun a ↦ (abs_le.mp (h a)).2⟩
  have hl := mean_mono p (fun a ↦ (abs_le.mp (h a)).1)
  have hneg : mean p (fun a ↦ -b a) = -mean p b := by
    simpa only [neg_one_mul] using mean_mul p (-1) b
  rwa [hneg] at hl

/-- Payoff error can accrue only after a first report or inadmissible row.
The bound charges the remaining rounds at that event. -/
theorem corrected_honest_error (π : (E).Profile) (hθ : θ < 1) (i : I)
    (hK : 0 ≤ K) (hM : G.rewardBound ≤ M) (bound : physicalRewardBound G M)
    (n : ℕ) (h : G.History) :
    |roundTotal G K L M π (some i) n h -
      (correctedRows G K L M θ π).historyTotal hθ (physicalProfile G K L M π) i n h| ≤
      (paymentBound K L M + M) * (testWeight G K L M π n h + badWeight G K L M θ π n h) := by
  let Q := correctedRows G K L M θ π
  let σ := physicalProfile G K L M π
  let D := paymentBound K L M + M
  have hM₀ := G.rewardBound_nonneg.trans hM
  have hD : 0 ≤ D := by
    unfold D paymentBound
    positivity
  induction n generalizing h with
  | zero => simp [testWeight, badWeight]
  | succ n ih =>
    classical
    rw [roundTotal_succ_audit, physical_total_succ, testWeight_succ_audit, badWeight,
      ← mean_sub, ← mean_add, ← mean_mul]
    apply abs_mean_le_mean
    intro a
    simp only [flow, add_sub_add_left_eq_sub]
    by_cases good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)
    · rw [ite_eq_left good, physicalContinuation_good G K L M π hθ σ i n h a good,
        auditPayoff, auditTestWeight, ← mean_add, ← mean_mul]
      rw [← mean_const (reportLaw G K L M π h a) (mean (selectorPolicy G K L M π h a)
        (fun t ↦ Q.historyTotal hθ σ i n (h.extend a t t.property)))]
      rw [← mean_sub]
      apply abs_mean_le_mean
      intro b
      rw [← mean_sub, ← mean_add, ← mean_mul]
      apply abs_mean_le_mean
      intro t
      by_cases hb : ∀ j, b j = none
      · simpa only [roundContinuation, ite_eq_left hb] using ih (h.extend a t t.property)
      · simp only [roundContinuation, ite_eq_right hb, add_zero]
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hR := mul_le_mul_of_nonneg_left
          (abs_receipt_le G K L M i (zAt G h a, t, b) hK hM₀) (Nat.cast_nonneg (α := ℝ) n)
        linarith only [hR, physical_total_abs_le M Q hθ σ i n (h.extend a t t.property) hM]
    · rw [ite_eq_right good, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have h1 := auditPayoff_abs_le G K L M π i hK hM₀ bound n h a
      have h2 := physicalContinuation_abs_le M Q hθ σ i n h a hM
      have h3 := mul_nonneg hD (auditTestWeight_nonneg G K L M π n h a)
      change _ ≤ D * _
      linarith only [h1, h2, h3, show D = paymentBound K L M + M from rfl]

#print axioms corrected_honest_error

/-- The physical deviation lifts at every canonical history. At an audit it
passes on an admissible row and challenges an inadmissible row. -/
def liftedDeviation (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (τ : G.Strategy i) : (E).Strategy (some i) :=
  decisionOverride G K L M i τ
    (auditOverride G K L M π (some i) (challengeRule θ hθ m hm π i (fun _ _ _ ↦ PMF.pure none)))

theorem lifted_report (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (τ : G.Strategy i) (h : G.History) (a : G.JointAction h.current) :
    let k := inspectHistory G K L M h a
    reportPolicy G K L M ((E).revise π (some i) (liftedDeviation G K L M hθ m hm π i τ)) h a i =
      challengeRule θ hθ m hm π i (fun _ _ _ ↦ PMF.pure none)
        k.val (zAt G h a) k.property := by
  intro k
  let R : AuditRule G K L M (some i) :=
    challengeRule θ hθ m hm π i (fun _ _ _ ↦ PMF.pure none)
  have hh := policyAt_auditOverride G K L M π (some i) R k.val (zAt G h a) k.property
  simp only [policyAt, Game.revise_same] at hh
  change policyAt G K L M ((E).revise π (some i) (liftedDeviation G K L M hθ m hm π i τ))
    (some i) k.val k.property = R k.val (zAt G h a) k.property
  rw [policyAt, Game.revise_same]
  change Eq.mp (congrArg (fun s ↦ PMF (Action G (some i) s)) k.property)
    (decisionOverride G K L M i τ (auditOverride G K L M π (some i) R) k.val) = _
  rw [decisionOverride_audit G K L M i τ (auditOverride G K L M π (some i) R)
    k.val (zAt G h a) k.property]
  exact hh

/-- Every corrected-game behavioral reply is dominated by an actual
simulator deviation at the matching even horizon. -/
theorem lifted_deviation_dominates (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (τ : G.Strategy i) (hM : G.rewardBound ≤ M)
    (hK : 0 ≤ K) (hscale : M+1 ≤ K * (θ.toReal * m) - L)
    (n : ℕ) (h : G.History) :
    (correctedRows G K L M θ π).historyTotal hθ
      (G.revise (physicalProfile G K L M π) i τ) i n h ≤
      roundTotal G K L M ((E).revise π (some i) (liftedDeviation G K L M hθ m hm π i τ))
        (some i) n h := by
  let Q := correctedRows G K L M θ π
  let σ := G.revise (physicalProfile G K L M π) i τ
  let ω := liftedDeviation G K L M hθ m hm π i τ
  let φ := (E).revise π (some i) ω
  have hp : physicalProfile G K L M φ = σ :=
    physicalProfile_decisionOverride G K L M π i τ _
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    classical
    rw [physical_total_succ, roundTotal_succ_audit G K L M φ, hp]
    apply mean_mono
    intro a
    apply add_le_add_right
    by_cases good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)
    · have hr : reportPolicy G K L M φ h a i = PMF.pure none :=
        (lifted_report G K L M hθ m hm π i τ h a).trans
          (challengeRule_good G K L M θ hθ m hm π i _ h a good)
      rw [physicalContinuation_good G K L M π hθ σ i n h a good, auditPayoff,
        selectorPolicy_revise_physical G K L M π i ω h a]
      rw [mean_update_pure _ _ (reportPolicy G K L M π h a) (reportPolicy G K L M φ h a)
        (reportLaw_apply G K L M π h a) (reportLaw_apply G K L M φ h a)
        i none hr (fun j hj ↦ reportPolicy_revise_other G K L M π i j ω h a hj)]
      rw [← mean_const (reportLaw G K L M π h a) (mean (selectorPolicy G K L M π h a)
        (fun t ↦ Q.historyTotal hθ σ i n (h.extend a t t.property)))]
      apply mean_mono
      intro b
      apply mean_mono
      intro t
      unfold roundContinuation
      split
      · exact ih _
      · simp only [receipt, Function.update_self, ite_true]
        exact (abs_le.mp (physical_total_abs_le M Q hθ σ i n _ hM)).2
    · have hr := (lifted_report G K L M hθ m hm π i τ h a).trans
        (challengeRule_bad G K L M θ hθ m hm π i (fun _ _ _ ↦ PMF.pure none) h a good)
      have hlo := auditPayoff_challenge_lower G K L M θ hθ m hm π i n h a good ω hr hK hscale
      have hhi := (abs_le.mp (physicalContinuation_abs_le M Q hθ σ i n h a hM)).2
      linarith only [hlo, hhi, Nat.cast_nonneg (α := ℝ) n]

#print axioms lifted_deviation_dominates

end

end DeterministicGame.TransitionSimulation
