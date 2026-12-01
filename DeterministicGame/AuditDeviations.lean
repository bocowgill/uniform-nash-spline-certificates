module

public import DeterministicGame.AuditPolicies

/-! # Realizing physical moves and reporting deviations as behavioral strategies -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

abbrev AuditRule (i : Option I) :=
  (k : (E).History) → (z : G.Stage) → k.current = inspect G z →
    PMF (Action G i (inspect G z))

open scoped Classical in
/-- Replace a player's action only at an audit date. The rule sees the full
pre-action history, before any simultaneous audit actions are drawn. -/
def auditOverride (π : (E).Profile) (i : Option I) (R : AuditRule G K L M i) :
    (E).Strategy i :=
  fun k ↦ if h : ∃ z : G.Stage, k.current = inspect G z then
    Eq.mp (congrArg (fun s ↦ PMF (Action G i s)) (Classical.choose_spec h).symm)
      (R k (Classical.choose h) (Classical.choose_spec h))
  else π i k

theorem auditOverride_nonAudit (π : (E).Profile) (i : Option I)
    (R : AuditRule G K L M i) (k : (E).History)
    (hk : ¬ ∃ z : G.Stage, k.current = inspect G z) :
    auditOverride G K L M π i R k = π i k := by
  classical
  rw [auditOverride, dite_eq_right hk]

theorem policyAt_auditOverride (π : (E).Profile) (i : Option I)
    (R : AuditRule G K L M i) (k : (E).History) (z : G.Stage) (hk : k.current = inspect G z) :
    policyAt G K L M ((E).revise π i (auditOverride G K L M π i R)) i k hk = R k z hk := by
  classical
  have he : ∃ z' : G.Stage, k.current = inspect G z' := ⟨z, hk⟩
  have hz : Classical.choose he = z :=
    Sum.inl.inj (Sum.inr.inj ((Classical.choose_spec he).symm.trans hk))
  let F := fun s ↦ PMF (Action G i s)
  have roundtrip (w : G.Stage) (eq : w = z) (hw : k.current = inspect G w) :
      Eq.mp (congrArg F hk) (Eq.mp (congrArg F hw.symm) (R k w hw)) = R k z hk := by
    subst w
    have hproof : hw = hk := Subsingleton.elim _ _
    rw [hproof]
    exact cast_cast _ _ _
  unfold policyAt
  rw [Game.revise_same, auditOverride, dite_eq_left he]
  exact roundtrip (Classical.choose he) hz (Classical.choose_spec he)

theorem physicalProfile_auditOverride (π : (E).Profile) (i : Option I)
    (R : AuditRule G K L M i) :
    physicalProfile G K L M ((E).revise π i (auditOverride G K L M π i R)) =
      physicalProfile G K L M π := by
  funext j h
  let k := encodeHistory G K L M h
  have he : ¬ ∃ z : G.Stage, k.val.current = inspect G z := by
    rintro ⟨z, hz⟩
    have hab := k.property.1.symm.trans hz
    simp at hab
  change policyAt G K L M _ (some j) k.val k.property.1 =
    policyAt G K L M π (some j) k.val k.property.1
  unfold policyAt
  by_cases hji : some j = i
  · subst i
    rw [Game.revise_same, auditOverride_nonAudit G K L M π (some j) R k.val he]
  · rw [Game.revise_other _ _ _ hji]

open scoped Classical in
/-- A physical behavioral deviation acts at the canonical decision records.
The fallback policy supplies audit moves and all other moves. -/
def decisionOverride (i : I) (τ : G.Strategy i) (fallback : (E).Strategy (some i)) :
    (E).Strategy (some i) :=
  fun k ↦ if he : ∃ h : G.History, (encodeHistory G K L M h).val = k then
    let h := Classical.choose he
    let hc : k.current = decide G h.current :=
      (congrArg Game.History.current (Classical.choose_spec he)).symm.trans
        (encodeHistory G K L M h).property.1
    Eq.mp (congrArg (fun s ↦ PMF (Action G (some i) s)) hc.symm) (τ h)
  else fallback k

theorem decisionOverride_audit (i : I) (τ : G.Strategy i) (fallback : (E).Strategy (some i))
    (k : (E).History) (z : G.Stage) (hk : k.current = inspect G z) :
    decisionOverride G K L M i τ fallback k = fallback k := by
  classical
  have he : ¬ ∃ h : G.History, (encodeHistory G K L M h).val = k := by
    rintro ⟨h, hh⟩
    have hcur := congrArg Game.History.current hh
    have hab := (encodeHistory G K L M h).property.1.symm.trans (hcur.trans hk)
    simp at hab
  rw [decisionOverride, dite_eq_right he]

theorem physicalProfile_decisionOverride (π : (E).Profile) (i : I) (τ : G.Strategy i)
    (fallback : (E).Strategy (some i)) :
    physicalProfile G K L M ((E).revise π (some i) (decisionOverride G K L M i τ fallback)) =
      G.revise (physicalProfile G K L M π) i τ := by
  classical
  funext j h
  by_cases hji : j = i
  · subst j
    rw [Game.revise_same]
    let k := encodeHistory G K L M h
    have hex : ∃ p : G.History, (encodeHistory G K L M p).val = k.val := ⟨h, rfl⟩
    have hc : Classical.choose hex = h :=
      encodeHistory_injective G K L M (Classical.choose_spec hex)
    let F := fun s ↦ PMF (Action G (some i) s)
    have roundtrip (p : G.History) (eq : p = h) (he : k.val.current = decide G p.current) :
        Eq.mp (congrArg F k.property.1) (Eq.mp (congrArg F he.symm) (τ p)) = τ h := by
      subst p
      exact cast_cast _ _ _
    change Eq.mp (congrArg F k.property.1) ((E).revise π (some i)
      (decisionOverride G K L M i τ fallback) (some i) k.val) = τ h
    rw [Game.revise_same, decisionOverride, dite_eq_left hex]
    exact roundtrip (Classical.choose hex) hc
      ((congrArg Game.History.current (Classical.choose_spec hex)).symm.trans
        (encodeHistory G K L M (Classical.choose hex)).property.1)
  · rw [Game.revise_other _ _ _ hji]
    unfold physicalProfile policyAt
    rw [Game.revise_other _ _ _ (fun h ↦ hji (Option.some.inj h))]

theorem selectorPolicy_revise_physical (π : (E).Profile) (i : I) (ω : (E).Strategy (some i))
    (h : G.History) (a : G.JointAction h.current) :
    selectorPolicy G K L M ((E).revise π (some i) ω) h a = selectorPolicy G K L M π h a := by
  unfold selectorPolicy policyAt
  rw [Game.revise_other _ _ _ (by simp : (none : Option I) ≠ some i)]

theorem reportPolicy_revise_selector (π : (E).Profile) (ω : (E).Strategy none)
    (h : G.History) (a : G.JointAction h.current) (i : I) :
    reportPolicy G K L M ((E).revise π none ω) h a i = reportPolicy G K L M π h a i := by
  unfold reportPolicy policyAt
  rw [Game.revise_other _ _ _ (by simp : some i ≠ (none : Option I))]

theorem reportPolicy_revise_other (π : (E).Profile) (i j : I) (ω : (E).Strategy (some i))
    (h : G.History) (a : G.JointAction h.current) (hne : j ≠ i) :
    reportPolicy G K L M ((E).revise π (some i) ω) h a j = reportPolicy G K L M π h a j := by
  unfold reportPolicy policyAt
  rw [Game.revise_other _ _ _ (fun he ↦ hne (Option.some.inj he))]

/-- The selector may unilaterally choose the nominal transition row. -/
def truthfulStrategy (π : (E).Profile) : (E).Strategy none :=
  auditOverride G K L M π none (fun _ z _ ↦ truthfulLaw G z)

theorem truthfulStrategy_selects (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) :
    selectorPolicy G K L M ((E).revise π none (truthfulStrategy G K L M π)) h a =
      truthfulLaw G (zAt G h a) :=
  policyAt_auditOverride G K L M π none _ _ _ (inspectHistory G K L M h a).property

#print axioms physicalProfile_decisionOverride
#print axioms policyAt_auditOverride
#print axioms truthfulStrategy_selects

end

end DeterministicGame.TransitionSimulation
