module

public import DeterministicGame.AuditCaller

/-! # Challenging a biased selector without observing its draw -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

/-- The common detectable bias scale is fixed before the simulator horizon. -/
def MassFloor (m : ℝ) : Prop :=
  ∀ (z : G.Stage) (t : S), G.transition z.1 z.2 t ≠ 0 → m ≤ (G.transition z.1 z.2 t).toReal

omit [Fintype I] in
theorem exists_supported_challenge (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ)
    (hm : MassFloor G m) (z : G.Stage) (q : PMF (Successor G z))
    (bad : ¬ Admissible θ (G.transition z.1 z.2) (q.map Subtype.val)) :
    ∃ b : Report S, b ≠ none ∧
      θ.toReal * m ≤ mean q (fun t ↦ reportScore (G.transition z.1 z.2) t b) := by
  have hs (t : S) (ht : G.transition z.1 z.2 t = 0) : (q.map Subtype.val) t = 0 := by
    by_contra hn
    obtain ⟨u, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp
      ((PMF.mem_support_iff _ _).mpr hn)
    exact u.property (he.symm ▸ ht)
  obtain ⟨b, hb, hscore⟩ := bad_row_challenge hθ (G.transition z.1 z.2)
    (q.map Subtype.val) hs m (hm z) bad
  rw [mean_map] at hscore
  exact ⟨b, hb, hscore⟩

def signedChallenge (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (z : G.Stage) (q : PMF (Successor G z))
    (bad : ¬ Admissible θ (G.transition z.1 z.2) (q.map Subtype.val)) : Report S :=
  Classical.choose (exists_supported_challenge G θ hθ m hm z q bad)

omit [Fintype I] in
theorem signedChallenge_calls (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (z : G.Stage) (q : PMF (Successor G z))
    (bad : ¬ Admissible θ (G.transition z.1 z.2) (q.map Subtype.val)) :
    signedChallenge G θ hθ m hm z q bad ≠ none :=
  (Classical.choose_spec (exists_supported_challenge G θ hθ m hm z q bad)).1

omit [Fintype I] in
theorem signedChallenge_receipt (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (z : G.Stage) (q : PMF (Successor G z))
    (bad : ¬ Admissible θ (G.transition z.1 z.2) (q.map Subtype.val))
    (K L : ℝ) (hK : 0 ≤ K) :
    K * (θ.toReal * m) - L ≤
      mean q (fun t ↦ K * reportScore (G.transition z.1 z.2) t
        (signedChallenge G θ hθ m hm z q bad) - L) := by
  rw [mean_sub, mean_const, mean_mul]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Classical.choose_spec (exists_supported_challenge G θ hθ m hm z q bad)).2 hK) L

variable {G K L M}

open scoped Classical in
/-- Choose a signed challenge at an inadmissible audit. On admissible rows
use the supplied legal reporting policy. -/
def challengeRule (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (onGood : AuditRule G K L M (some i)) :
    AuditRule G K L M (some i) :=
  fun k z hk ↦
    let q := policyAt G K L M π none k hk
    if good : Admissible θ (G.transition z.1 z.2) (q.map Subtype.val) then onGood k z hk
    else PMF.pure (signedChallenge G θ hθ m hm z q good)

variable (G K L M)

open scoped Classical in
/-- The remaining expected payoff after the current physical tuple, before
simultaneous audit moves. The current round's two flow rewards are excluded. -/
def auditPayoff (π : (E).Profile) (j : Option I) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) : ℝ :=
  mean (reportLaw G K L M π h a) (fun b ↦
    mean (selectorPolicy G K L M π h a) (fun t ↦ roundContinuation G K L M π j n h a t b))

open scoped Classical in
theorem roundTotal_succ_audit (π : (E).Profile) (j : Option I) (n : ℕ) (h : G.History) :
    roundTotal G K L M π j (n+1) h =
      mean (G.jointPMF (physicalProfile G K L M π) h)
        (fun a ↦ flow G j (zAt G h a) + auditPayoff G K L M π j n h a) :=
  roundTotal_succ G K L M π j n h

theorem reportLaw_congr (π π' : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (hr : ∀ j, reportPolicy G K L M π h a j = reportPolicy G K L M π' h a j) :
    reportLaw G K L M π h a = reportLaw G K L M π' h a := by
  ext b
  simp only [reportLaw_apply, hr]

theorem challengeRule_good (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (R : AuditRule G K L M (some i))
    (h : G.History) (a : G.JointAction h.current)
    (good : Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)) :
    let k := inspectHistory G K L M h a
    challengeRule θ hθ m hm π i R k.val (zAt G h a) k.property =
      R k.val (zAt G h a) k.property := by
  classical
  intro k
  exact dite_eq_left good

theorem challengeRule_bad (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (i : I) (R : AuditRule G K L M (some i))
    (h : G.History) (a : G.JointAction h.current)
    (bad : ¬ Admissible θ (G.transition h.current a) (selectedRow G K L M π h a)) :
    let k := inspectHistory G K L M h a
    challengeRule θ hθ m hm π i R k.val (zAt G h a) k.property =
      PMF.pure (signedChallenge G θ hθ m hm (zAt G h a) (selectorPolicy G K L M π h a) bad) := by
  classical
  intro k
  exact dite_eq_right bad

/-- A pure report enforces its own absorbing receipt independently of all
simultaneous rival reports. -/
theorem auditPayoff_call (π : (E).Profile) (i : I) (τ : (E).Strategy (some i))
    (h : G.History) (a : G.JointAction h.current) (n : ℕ) (r : Report S) (hr : r ≠ none)
    (hp : reportPolicy G K L M ((E).revise π (some i) τ) h a i = PMF.pure r) :
    auditPayoff G K L M ((E).revise π (some i) τ) (some i) n h a =
      n * mean (selectorPolicy G K L M π h a) (fun t ↦
        K * reportScore (G.transition h.current a) t r - L) := by
  classical
  rw [auditPayoff, selectorPolicy_revise_physical]
  rw [mean_update_pure _ _ (reportPolicy G K L M π h a)
    (reportPolicy G K L M ((E).revise π (some i) τ) h a)
    (reportLaw_apply G K L M π h a) (reportLaw_apply G K L M _ h a)
    i r hp (fun j hj ↦ reportPolicy_revise_other G K L M π i j τ h a hj)]
  have hb (b : I → Report S) : ¬ ∀ j, Function.update b i r j = none :=
    fun hh ↦ hr (by simpa only [Function.update_self] using hh i)
  simp only [roundContinuation, ite_eq_right (hb _), receipt, Function.update_self, ite_eq_right hr,
    mean_mul, mean_const]

end

end DeterministicGame.TransitionSimulation
