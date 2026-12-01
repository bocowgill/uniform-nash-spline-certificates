module

public import DeterministicGame.AuditHistories
public import DeterministicGame.AuditScores
public import DeterministicGame.AdaptiveRows

/-! # Physical decisions and audit distributions in the actual simulator -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

/-- Read a policy at a history with a specified current simulator state. -/
def policyAt (π : (E).Profile) (i : Option I) (k : (E).History)
    {s : State G} (hk : k.current = s) : PMF (Action G i s) :=
  Eq.mp (congrArg (fun u ↦ PMF (Action G i u)) hk) (π i k)

theorem policyAt_apply (π : (E).Profile) (i : Option I) (k : (E).History)
    {s : State G} (hk : k.current = s) (a : (E).JointAction s) :
    policyAt G K L M π i k hk (a i) = π i k ((hk.symm ▸ a) i) := by
  subst s
  rfl

/-- Read the physical move at the canonical simulator decision history. -/
def physicalProfile (π : (E).Profile) : G.Profile :=
  fun i h ↦
    let k := encodeHistory G K L M h
    policyAt G K L M π (some i) k.val k.property.1

abbrev zAt (h : G.History) (a : G.JointAction h.current) : G.Stage := ⟨h.current, a⟩

/-- The selector's action law before the audit reports or the draw are observed. -/
def selectorPolicy (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) :
    PMF (Successor G (zAt G h a)) :=
  let k := inspectHistory G K L M h a
  policyAt G K L M π none k.val k.property

def reportPolicy (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (i : I) : PMF (Report S) :=
  let k := inspectHistory G K L M h a
  policyAt G K L M π (some i) k.val k.property

/-- The law of joint reports is independent across physical players. -/
def reportLaw (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) :
    PMF (I → Report S) := by
  classical
  exact PMF.ofFintype (fun b ↦ ∏ i, reportPolicy G K L M π h a i (b i)) (by
    rw [← Fintype.prod_sum]
    have he (i : I) : ∑ b, reportPolicy G K L M π h a i b = 1 := by
      simpa only [tsum_fintype] using (reportPolicy G K L M π h a i).tsum_coe
    simp only [he, Finset.prod_const_one])

theorem reportLaw_apply (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (b : I → Report S) :
    reportLaw G K L M π h a b = ∏ i, reportPolicy G K L M π h a i (b i) := rfl

def selectedRow (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) : PMF S :=
  (selectorPolicy G K L M π h a).map Subtype.val

theorem selectedRow_zero (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (t : S) (ht : G.transition h.current a t = 0) : selectedRow G K L M π h a t = 0 := by
  classical
  by_contra hz
  have hmem := (PMF.mem_support_iff _ _).mpr hz
  obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  exact u.property ht

theorem selectedRow_apply (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (t : Successor G (zAt G h a)) :
    selectedRow G K L M π h a t = selectorPolicy G K L M π h a t := by
  classical
  rw [selectedRow, PMF.map_apply, tsum_eq_single t]
  · simp
  · intro u hu
    exact ite_eq_right fun eq ↦ hu (Subtype.ext eq.symm)

/-- Truthful selection is a policy on exactly the legal successor coordinates. -/
def truthfulLaw (z : G.Stage) : PMF (Successor G z) :=
  (G.transition z.1 z.2).bindOnSupport fun t ht ↦
    PMF.pure ⟨t, (PMF.mem_support_iff _ _).mp ht⟩

omit [Fintype I] [Fintype S] in
theorem truthfulLaw_apply (z : G.Stage) (t : Successor G z) :
    truthfulLaw G z t = G.transition z.1 z.2 t := by
  classical
  rw [truthfulLaw, PMF.bindOnSupport_apply, tsum_eq_single t.val]
  · rw [dite_eq_right t.property]
    simp
  · intro u hu
    split
    · simp
    · rename_i hp
      have hn : (⟨u, hp⟩ : Successor G z) ≠ t := fun e ↦ hu (congrArg Subtype.val e)
      rw [PMF.pure_apply, ite_eq_right (Ne.symm hn), mul_zero]

omit [Fintype I] [Fintype S] in
theorem truthfulLaw_map (z : G.Stage) :
    (truthfulLaw G z).map Subtype.val = G.transition z.1 z.2 := by
  classical
  ext t
  rw [PMF.map_apply]
  by_cases ht : G.transition z.1 z.2 t = 0
  · rw [ht]
    apply ENNReal.tsum_eq_zero.2
    intro u
    have hne : t ≠ u.val := fun e ↦ u.property (by rw [← e, ht])
    rw [ite_eq_right hne]
  · rw [tsum_eq_single (⟨t, ht⟩ : Successor G z)]
    · rw [ite_eq_left (show t = (⟨t, ht⟩ : Successor G z).val from rfl)]
      exact truthfulLaw_apply G z ⟨t, ht⟩
    · intro u hu
      exact ite_eq_right fun e ↦ hu (Subtype.ext e.symm)

/-- Correct all inadmissible rows, including rows off the honest path. -/
def correctedRows (θ : ℝ≥0∞) (π : (E).Profile) : RelativeRows G θ where
  row h a := repair θ (G.transition h.current a) (selectedRow G K L M π h a)
  lower h a t := (repair_admissible θ (G.transition h.current a)
    (selectedRow G K L M π h a) t).1
  upper h a t := (repair_admissible θ (G.transition h.current a)
    (selectedRow G K L M π h a) t).2

/-- Adding the forced selector action is a bijection at physical decisions. -/
def decisionEquiv (s : S) : G.JointAction s ≃ (E).JointAction (decide G s) where
  toFun := decisionAction G K L M s
  invFun a i := a (some i)
  left_inv _ := rfl
  right_inv := decisionAction_eta G K L M s

/-- A selector action and a report vector are exactly one audit action tuple. -/
def auditEquiv (z : G.Stage) :
    (Successor G z × (I → Report S)) ≃ (E).JointAction (inspect G z) where
  toFun x := auditAction G K L M z x.1 x.2
  invFun a := (a none, fun i ↦ a (some i))
  left_inv _ := rfl
  right_inv := auditAction_eta G K L M z

/-- Product probabilities are preserved when reading the physical decisions. -/
theorem decision_mass (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) :
    let k := encodeHistory G K L M h
    (E).jointPMF π k.val (k.property.1.symm ▸ decisionAction G K L M h.current a) =
      G.jointPMF (physicalProfile G K L M π) h a := by
  classical
  intro k
  rw [Game.jointPMF_apply, Game.jointPMF_apply, Fintype.prod_option]
  have hm (i : Option I) :=
    policyAt_apply G K L M π i k.val k.property.1 (decisionAction G K L M h.current a)
  simp_rw [← hm]
  have hnone : policyAt G K L M π none k.val k.property.1 () = 1 := by
    let q : PMF Unit := policyAt G K L M π none k.val k.property.1
    change q () = 1
    have hm := q.tsum_coe
    rw [tsum_eq_single () (fun u hu ↦ (hu (Subsingleton.elim u ())).elim)] at hm
    exact hm
  change policyAt G K L M π none k.val k.property.1 () *
    (∏ i, policyAt G K L M π (some i) k.val k.property.1 (a i)) = _
  rw [hnone, one_mul]
  rfl

/-- The law at an audit factors into the selector law and an independent
law of reports, at the same full public history. -/
theorem audit_mass (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (t : Successor G (zAt G h a)) (b : I → Report S) :
    let k := inspectHistory G K L M h a
    (E).jointPMF π k.val (k.property.symm ▸ auditAction G K L M (zAt G h a) t b) =
      selectorPolicy G K L M π h a t * reportLaw G K L M π h a b := by
  classical
  intro k
  rw [Game.jointPMF_apply, Fintype.prod_option, reportLaw_apply]
  have hm (i : Option I) :=
    policyAt_apply G K L M π i k.val k.property (auditAction G K L M (zAt G h a) t b)
  simp_rw [← hm]
  rfl

#print axioms selectedRow_apply
#print axioms truthfulLaw_map
#print axioms correctedRows
#print axioms decision_mass
#print axioms audit_mass

end

end DeterministicGame.TransitionSimulation
