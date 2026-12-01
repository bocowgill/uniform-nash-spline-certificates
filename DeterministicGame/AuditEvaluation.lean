module

public import DeterministicGame.AuditPolicies
public import DeterministicGame.AdaptiveEvaluation

/-! # Finite-horizon payoffs of the actual deterministic simulator -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

/-- Original flow at either date of a round. -/
def flow (i : Option I) (z : G.Stage) : ℝ :=
  match i with
  | none => 0
  | some j => G.reward j z.1 z.2

open scoped Classical in
/-- Per-date payoff after a report has triggered the absorbing outcome. -/
def receipt (i : Option I) (o : Outcome G) : ℝ :=
  match i with
  | none => -K * ∑ j, reportScore (G.transition o.1.1 o.1.2) o.2.1 (o.2.2 j)
  | some j =>
    if o.2.2 j = none then M
    else K * reportScore (G.transition o.1.1 o.1.2) o.2.1 (o.2.2 j) - L

/-- The true expected total payoff at the specified simulator history. -/
def total (π : (E).Profile) (i : Option I) (n : ℕ) (k : (E).History) : ℝ :=
  (RelativeRows.nominal E).historyTotal (by simp) π i n k

theorem average_eq_total (π : (E).Profile) (i : Option I) (n : ℕ) (s : State G) :
    (E).expectedAverage s π i n = (n : ℝ)⁻¹ * total G K L M π i n (Game.History.initial s) := by
  change (E).expectedAverageFrom (Game.History.initial s) π i n = _
  rw [← RelativeRows.nominal_expectedAverageFrom,
    RelativeRows.expectedAverage_eq_historyTotal]
  rfl

@[simp] theorem total_zero (π : (E).Profile) (i : Option I) (k : (E).History) :
    total G K L M π i 0 k = 0 :=
  RelativeRows.historyTotal_zero _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem total_succ (π : (E).Profile) (i : Option I) (n : ℕ) (k : (E).History) :
    total G K L M π i (n + 1) k =
      mean ((E).jointPMF π k) (fun a ↦
        (E).reward i k.current a + total G K L M π i n (extend G K L M k a)) := by
  classical
  rw [total, RelativeRows.historyTotal_succ]
  unfold mean
  refine Finset.sum_congr (by ext a; simp) ?_
  intro a _
  congr 2
  have hs : (E).transition k.current a = PMF.pure (next G k.current a) := rfl
  simp only [RelativeRows.nominal]
  rw [hs, Finset.sum_eq_single (next G k.current a)]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    unfold feasibleContinuation
    rw [dite_eq_left (by rw [hs, PMF.pure_apply_self]; exact one_ne_zero)]
    rfl
  · intro t _ ht
    simp [PMF.pure_apply, ht]
  · simp

theorem total_settled (π : (E).Profile) (i : Option I) (o : Outcome G)
    (n : ℕ) (k : (E).History) (hk : k.current = settle G o) :
    total G K L M π i n k = n * receipt G K L M i o := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [total_succ]
    have step (t : State G) (he : t = settle G o) (a : (E).JointAction t) :
        (E).reward i t a = receipt G K L M i o ∧ next G t a = settle G o := by
      subst t
      rcases o with ⟨z, t, b⟩
      cases i <;> exact ⟨rfl, rfl⟩
    have he (a : (E).JointAction k.current) :
        (E).reward i k.current a + total G K L M π i n (extend G K L M k a) =
          receipt G K L M i o + n * receipt G K L M i o := by
      rw [(step _ hk a).1, ih (extend G K L M k a) (step _ hk a).2]
    simp_rw [he, mean_const, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- At an arbitrary specified simulator state, transport the joint action type. -/
def actionTransport (k : (E).History) {s : State G} (hk : k.current = s) :
    (E).JointAction s ≃ (E).JointAction k.current :=
  Equiv.cast (congrArg (E).JointAction hk.symm)

theorem transport_apply (k : (E).History) {s : State G} (hk : k.current = s)
    (a : (E).JointAction s) :
    actionTransport G K L M k hk a = hk.symm ▸ a := by
  subst s
  rfl

open scoped Classical in
theorem decision_mean (π : (E).Profile) (h : G.History)
    (f : (E).JointAction (encodeHistory G K L M h).val.current → ℝ) :
    let k := encodeHistory G K L M h
    mean ((E).jointPMF π k.val) f =
      mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
        f (k.property.1.symm ▸ decisionAction G K L M h.current a)) := by
  classical
  intro k
  let e := (decisionEquiv G K L M h.current).trans (actionTransport G K L M k.val k.property.1)
  unfold mean
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  change ((E).jointPMF π k.val (actionTransport G K L M k.val k.property.1
    (decisionAction G K L M h.current a))).toReal *
      f (actionTransport G K L M k.val k.property.1 (decisionAction G K L M h.current a)) = _
  rw [transport_apply, decision_mass]

open scoped Classical in
theorem audit_mean (π : (E).Profile) (h : G.History) (a : G.JointAction h.current)
    (f : (E).JointAction (inspectHistory G K L M h a).val.current → ℝ) :
    let k := inspectHistory G K L M h a
    mean ((E).jointPMF π k.val) f =
      mean (reportLaw G K L M π h a) (fun b ↦
        mean (selectorPolicy G K L M π h a) (fun t ↦
          f (k.property.symm ▸ auditAction G K L M (zAt G h a) t b))) := by
  classical
  intro k
  let e := (auditEquiv G K L M (zAt G h a)).trans (actionTransport G K L M k.val k.property)
  unfold mean
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  change ((E).jointPMF π k.val (actionTransport G K L M k.val k.property
    (auditAction G K L M (zAt G h a) t b))).toReal *
      f (actionTransport G K L M k.val k.property (auditAction G K L M (zAt G h a) t b)) = _
  rw [transport_apply, audit_mass, ENNReal.toReal_mul]
  ring

open scoped Classical in
/-- At an audit the physical past is followed either by a canonical next
decision or by the absorbing receipt. -/
def auditContinuation (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) (t : Successor G (zAt G h a))
    (b : I → Report S) : ℝ :=
  if ∀ j, b j = none then
    total G K L M π i n (encodeHistory G K L M (h.extend a t t.property)).val
  else n * receipt G K L M i (zAt G h a, t, b)

open scoped Classical in
theorem audit_total_succ (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) :
    total G K L M π i (n + 1) (inspectHistory G K L M h a).val =
      flow G i (zAt G h a) + mean (reportLaw G K L M π h a) (fun b ↦
        mean (selectorPolicy G K L M π h a) (fun t ↦
          auditContinuation G K L M π i n h a t b)) := by
  classical
  rw [total_succ, audit_mean]
  let k := inspectHistory G K L M h a
  have hr (s : State G) (hs : s = inspect G (zAt G h a)) (x : (E).JointAction s) :
      (E).reward i s x = flow G i (zAt G h a) := by
    subst s
    cases i <;> rfl
  have hrr (b : I → Report S) (t : Successor G (zAt G h a)) :
      (E).reward i k.val.current (k.property.symm ▸ auditAction G K L M (zAt G h a) t b) =
        flow G i (zAt G h a) := hr _ k.property _
  change mean (reportLaw G K L M π h a) (fun b ↦
    mean (selectorPolicy G K L M π h a) (fun t ↦
      (E).reward i k.val.current (k.property.symm ▸ auditAction G K L M (zAt G h a) t b) +
      total G K L M π i n
        (extend G K L M k.val (k.property.symm ▸ auditAction G K L M (zAt G h a) t b)))) = _
  simp_rw [hrr, mean_add, mean_const]
  congr 1
  apply congrArg (mean (reportLaw G K L M π h a))
  funext b
  apply congrArg (mean (selectorPolicy G K L M π h a))
  funext t
  by_cases hb : ∀ j, b j = none
  · have he : b = fun _ ↦ none := funext hb
    rw [auditContinuation, ite_eq_left hb, he, encodeHistory_extend]
    rfl
  · rw [auditContinuation, ite_eq_right hb]
    apply total_settled
    have hn (s : State G) (hs : s = inspect G (zAt G h a)) :
        next G s (hs.symm ▸ auditAction G K L M (zAt G h a) t b) =
          settle G (zAt G h a, t, b) := by
      subst s
      exact next_auditAction_called G K L M _ _ _ hb
    exact hn _ k.property

open scoped Classical in
/-- Evaluate one complete round. It repeats the current physical payoff and
then integrates the continuation against independent audit actions. -/
theorem decision_total_succ_succ (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History) :
    total G K L M π i (n + 1 + 1) (encodeHistory G K L M h).val =
      mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
        2 * flow G i (zAt G h a) + mean (reportLaw G K L M π h a) (fun b ↦
          mean (selectorPolicy G K L M π h a) (fun t ↦
            auditContinuation G K L M π i n h a t b))) := by
  classical
  rw [total_succ, decision_mean]
  let k := encodeHistory G K L M h
  apply congrArg (mean (G.jointPMF (physicalProfile G K L M π) h))
  funext a
  have hr (s : State G) (hs : s = decide G h.current) :
      (E).reward i s (hs.symm ▸ decisionAction G K L M h.current a) =
        flow G i (zAt G h a) := by
    subst s
    cases i <;> rfl
  rw [hr _ k.property.1]
  change flow G i (zAt G h a) +
    total G K L M π i (n + 1) (inspectHistory G K L M h a).val = _
  rw [audit_total_succ]
  ring

#print axioms total_succ
#print axioms total_settled
#print axioms audit_mean
#print axioms decision_total_succ_succ

/-- Expected total in round units, counting the mean of each pair of dates. -/
def roundTotal (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History) : ℝ :=
  (2 : ℝ)⁻¹ * total G K L M π i (2 * n) (encodeHistory G K L M h).val

@[simp] theorem roundTotal_zero (π : (E).Profile) (i : Option I) (h : G.History) :
    roundTotal G K L M π i 0 h = 0 := by
  simp [roundTotal]

theorem even_average_eq_roundTotal (π : (E).Profile) (i : Option I) (n : ℕ) (s : S) :
    (E).expectedAverage (decide G s) π i (2 * n) =
      (n : ℝ)⁻¹ * roundTotal G K L M π i n (Game.History.initial s) := by
  rw [average_eq_total, roundTotal, encodeHistory_initial, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
  ring

open scoped Classical in
def roundContinuation (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) (t : Successor G (zAt G h a)) (b : I → Report S) : ℝ :=
  if ∀ j, b j = none then roundTotal G K L M π i n (h.extend a t t.property)
  else n * receipt G K L M i (zAt G h a, t, b)

open scoped Classical in
theorem roundTotal_succ (π : (E).Profile) (i : Option I) (n : ℕ) (h : G.History) :
    roundTotal G K L M π i (n + 1) h =
      mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
        flow G i (zAt G h a) +
        mean (reportLaw G K L M π h a) (fun b ↦
          mean (selectorPolicy G K L M π h a) (fun t ↦
            roundContinuation G K L M π i n h a t b))) := by
  classical
  rw [roundTotal, show 2 * (n+1) = 2*n+1+1 by omega, decision_total_succ_succ, ← mean_mul]
  apply congrArg (mean (G.jointPMF (physicalProfile G K L M π) h))
  funext a
  rw [mul_add, ← mean_mul, show (2 : ℝ)⁻¹ * (2 * flow G i (zAt G h a)) =
    flow G i (zAt G h a) by ring]
  congr 1
  apply congrArg (mean (reportLaw G K L M π h a))
  funext b
  rw [← mean_mul]
  apply congrArg (mean (selectorPolicy G K L M π h a))
  funext t
  by_cases hb : ∀ j, b j = none
  · rw [auditContinuation, roundContinuation, ite_eq_left hb, ite_eq_left hb]
    rfl
  · rw [auditContinuation, roundContinuation, ite_eq_right hb, ite_eq_right hb, Nat.cast_mul, Nat.cast_ofNat]
    ring

#print axioms even_average_eq_roundTotal
#print axioms roundTotal_succ

end

end DeterministicGame.TransitionSimulation
