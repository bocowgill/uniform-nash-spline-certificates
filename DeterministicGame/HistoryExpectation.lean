module

public import DeterministicGame.CanonicalTables

/-! # Expectations of physical continuations in the table game -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1)

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local notation "E" => tableGame G θ hθ

/-- A continuation on the actual feasible successor history. Its value at
impossible transitions is immaterial. -/
def feasibleContinuation {J S : Type} (G : Game J S) (h : G.History)
    (f : G.History → ℝ) (a : G.JointAction h.current) (t : S) : ℝ := by
  classical
  exact if ht : G.transition h.current a t ≠ 0 then f (h.extend a t ht) else 0

theorem feasibleContinuation_erase (hlt : θ < 1) (h : (E).History)
    (a : (E).JointAction h.current) (t : S) (f : G.History → ℝ) :
    feasibleContinuation (E) h (fun k ↦ f (physicalHistory G θ hθ hlt k)) a t =
      feasibleContinuation G (physicalHistory G θ hθ hlt h) f
        (physicalAction G θ hθ a) t := by
  classical
  have eq := table_transition_zero_iff G θ hθ hlt h.current t a
  by_cases hzero : (E).transition h.current a t = 0
  · simp [feasibleContinuation, hzero, eq.mp hzero]
  · have ht : G.transition h.current (physicalAction G θ hθ a) t ≠ 0 :=
      fun hzero' ↦ hzero (eq.mpr hzero')
    simp only [feasibleContinuation, dite_eq_left hzero]
    change f (physicalHistory G θ hθ hlt (h.extend a t hzero)) =
      (if ht' : G.transition h.current (physicalAction G θ hθ a) t ≠ 0 then
        f ((physicalHistory G θ hθ hlt h).extend (physicalAction G θ hθ a) t ht')
        else 0)
    rw [dite_eq_left ht]
    exact congrArg f (physicalHistory_extend G θ hθ hlt h a t hzero)

open scoped Classical in
/-- A mixture of the table actions gives the exact signed expected payoff of
any function of the physical move and successor. All current physical
marginals may depend on the full refined history. -/
theorem augmented_expected_row (hlt : θ < 1) (Q : RelativeRows G θ) (π : (E).Profile)
    (h : (E).History) (htable : π none h = tablePolicy G θ hθ hlt Q h)
    (v : G.JointAction h.current → S → ℝ) :
    (∑ b : (E).JointAction h.current, ((E).jointPMF π h b).toReal *
      ∑ t, ((E).transition h.current b t).toReal * v (physicalAction G θ hθ b) t) =
      ∑ a : G.JointAction h.current, (∏ i, π (some i) h (a i)).toReal *
        ∑ t, (Q.row (physicalHistory G θ hθ hlt h) a t).toReal * v a t := by
  classical
  let e := tableJointEquiv G θ hθ h.current
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have eq := congrArg ENNReal.toReal (joint_transition_projection G θ hθ hlt Q π h htable a t)
  rw [ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top
    (((E).jointPMF π h).apply_ne_top _)
    (((E).transition h.current (e (a, b))).apply_ne_top t))] at eq
  simp only [ENNReal.toReal_mul] at eq
  have eqAct (b : TableAction G θ hθ h.current) : physicalAction G θ hθ (e (a, b)) = a := rfl
  calc
    _ = (∑ b : TableAction G θ hθ h.current, ((E).jointPMF π h (e (a, b))).toReal *
        ((E).transition h.current (e (a, b)) t).toReal) * v a t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      change _ * (_ * v (physicalAction G θ hθ (e (a, b))) t) = _
      rw [eqAct, mul_assoc]
    _ = _ := by rw [eq, mul_assoc]

open scoped Classical in
/-- Exact one-step expectation of a function on physical histories, allowing
any augmented behavioral deviation whose rivals keep the table law fixed. -/
theorem augmented_expected_continuation (hlt : θ < 1) (Q : RelativeRows G θ)
    (π : (E).Profile) (h : (E).History) (htable : π none h = tablePolicy G θ hθ hlt Q h)
    (f : G.History → ℝ) :
    (∑ b : (E).JointAction h.current, ((E).jointPMF π h b).toReal *
      ∑ t, ((E).transition h.current b t).toReal *
        feasibleContinuation (E) h (fun k ↦ f (physicalHistory G θ hθ hlt k)) b t) =
      ∑ a : G.JointAction h.current, (∏ i, π (some i) h (a i)).toReal *
        ∑ t, (Q.row (physicalHistory G θ hθ hlt h) a t).toReal *
          feasibleContinuation G (physicalHistory G θ hθ hlt h) f a t := by
  simp_rw [feasibleContinuation_erase G θ hθ hlt]
  exact augmented_expected_row G θ hθ hlt Q π h htable
    (feasibleContinuation G (physicalHistory G θ hθ hlt h) f)

#print axioms feasibleContinuation_erase
#print axioms augmented_expected_row
#print axioms augmented_expected_continuation

end

end DeterministicGame
