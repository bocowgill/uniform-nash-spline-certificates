module

public import DeterministicGame.AuditRisk

/-! # Bounding weighted biased-row incidence by simulator regret -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

/-- Use the honest reporting strategy until the first row worth challenging. -/
def challengingStrategy (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) : (E).Strategy (some i) :=
  auditOverride G K L M π (some i)
    (challengeRule θ hθ m hm π i (fun k _ hk ↦ policyAt G K L M π (some i) k hk))

abbrev challenged (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) :=
  (E).revise π (some i) (challengingStrategy G K L M θ hθ m hm π i)

theorem challenge_good_law (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (h : G.History) (a : G.JointAction h.current)
    (good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)) :
    reportLaw G K L M (challenged G K L M θ hθ m hm π i) h a = reportLaw G K L M π h a := by
  apply reportLaw_congr
  intro j
  by_cases hj : j = i
  · subst j
    let k := inspectHistory G K L M h a
    change policyAt G K L M (challenged G K L M θ hθ m hm π i) (some i) k.val k.property =
      policyAt G K L M π (some i) k.val k.property
    rw [challenged, challengingStrategy, policyAt_auditOverride]
    exact challengeRule_good G K L M θ hθ m hm π i _ h a good
  · exact reportPolicy_revise_other G K L M π i j _ h a hj

theorem auditPayoff_challenge_lower (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (n : ℕ) (h : G.History) (a : G.JointAction h.current)
    (bad : ¬ Admissible θ (G.transition h.current a) (selectedRow G K L M π h a))
    (τ : (E).Strategy (some i))
    (hp : reportPolicy G K L M ((E).revise π (some i) τ) h a i =
      PMF.pure (signedChallenge G θ hθ m hm (zAt G h a) (selectorPolicy G K L M π h a) bad))
    (hK : 0 ≤ K) (hscale : M + 1 ≤ K * (θ.toReal * m) - L) :
    (n : ℝ) * (M+1) ≤ auditPayoff G K L M ((E).revise π (some i) τ) (some i) n h a := by
  rw [auditPayoff_call G K L M π i τ h a n _
    (signedChallenge_calls G θ hθ m hm _ _ bad) hp]
  exact mul_le_mul_of_nonneg_left
    (hscale.trans (signedChallenge_receipt G θ hθ m hm _ _ bad K L hK))
    (Nat.cast_nonneg _)

theorem challenging_report_of_bad (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (h : G.History) (a : G.JointAction h.current)
    (bad : ¬ Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)) :
    reportPolicy G K L M (challenged G K L M θ hθ m hm π i) h a i =
      PMF.pure (signedChallenge G θ hθ m hm (zAt G h a) (selectorPolicy G K L M π h a) bad) := by
  let k := inspectHistory G K L M h a
  change policyAt G K L M (challenged G K L M θ hθ m hm π i) (some i) k.val k.property = _
  rw [challenged, challengingStrategy, policyAt_auditOverride]
  exact challengeRule_bad G K L M θ hθ m hm π i _ h a bad

/-- Each bad audit gains one unit per remaining round over honest play
with the first-test charge subtracted. No large-horizon limit is involved. -/
theorem badWeight_le_challenge (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) (hscale : M + 1 ≤ K * (θ.toReal * m) - L)
    (n : ℕ) (h : G.History) :
    badWeight G K L M θ π n h ≤
      roundTotal G K L M (challenged G K L M θ hθ m hm π i) (some i) n h -
      roundTotal G K L M π (some i) n h + paymentBound K L M * testWeight G K L M π n h := by
  let φ := challenged G K L M θ hθ m hm π i
  have hphys : physicalProfile G K L M φ = physicalProfile G K L M π :=
    physicalProfile_auditOverride G K L M π (some i) _
  induction n generalizing h with
  | zero => simp [badWeight, testWeight]
  | succ n ih =>
    classical
    rw [badWeight, roundTotal_succ_audit G K L M φ, roundTotal_succ_audit G K L M π, hphys,
      testWeight_succ_audit, ← mean_mul, ← mean_sub, ← mean_add]
    apply mean_mono
    intro a
    rw [add_sub_add_left_eq_sub]
    by_cases good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)
    · rw [ite_eq_left good, auditPayoff, auditPayoff, auditTestWeight]
      have hreport : reportLaw G K L M φ h a = reportLaw G K L M π h a :=
        challenge_good_law G K L M θ hθ m hm π i h a good
      have hselect : selectorPolicy G K L M φ h a = selectorPolicy G K L M π h a :=
        selectorPolicy_revise_physical G K L M π i _ h a
      rw [hreport, hselect, ← mean_mul, ← mean_sub, ← mean_add]
      apply mean_mono
      intro b
      rw [← mean_mul, ← mean_sub, ← mean_add]
      apply mean_mono
      intro t
      by_cases hb : ∀ j, b j = none
      · simpa only [roundContinuation, ite_eq_left hb] using ih (h.extend a t t.property)
      · simp only [roundContinuation, ite_eq_right hb, sub_self, zero_add]
        exact mul_nonneg (by unfold paymentBound; positivity) (Nat.cast_nonneg _)
    · rw [ite_eq_right good]
      have hlo := auditPayoff_challenge_lower G K L M θ hθ m hm π i n h a good
        (challengingStrategy G K L M θ hθ m hm π i)
        (challenging_report_of_bad G K L M θ hθ m hm π i h a good) hK hscale
      have hhi := auditPayoff_penalty_le G K L M π i n h a hK hM bound
      linarith only [hlo, hhi]

theorem badWeight_le_of_regret (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) (hscale : M + 1 ≤ K * (θ.toReal * m) - L)
    (n : ℕ) (h : G.History) (e : ℝ) (hr : RoundRegret G K L M π n h e) :
    badWeight G K L M θ π n h ≤ n * e + paymentBound K L M * testWeight G K L M π n h := by
  have hgain := hr (some i) (challengingStrategy G K L M θ hθ m hm π i)
  have hweight := badWeight_le_challenge G K L M θ hθ m hm π i hK hM bound hscale n h
  linarith only [hgain, hweight]

#print axioms badWeight_le_of_regret

end

end DeterministicGame.TransitionSimulation
