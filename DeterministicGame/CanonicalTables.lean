module

public import DeterministicGame.AugmentedTable

/-! # Exact adaptive table policies in the augmented game -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

private theorem mixed_table_tsum {A S : Type} [Fintype A]
    (p : A → PMF S) (θ : ℝ≥0∞) (catalog : ∀ a, PMFCatalog (p a) θ)
    (q : A → PMF S)
    (hq : ∀ a t, (1 - θ) * p a t ≤ q a t ∧ q a t ≤ (1 + θ) * p a t) :
    ∃ w : PMF (∀ a, (catalog a).labels),
      ∀ a t, (∑' f, w f * (catalog a).entry (f a) t) = q a t := by
  classical
  obtain ⟨w, h⟩ := mixed_table p θ catalog q hq
  exact ⟨w, fun a t ↦ by simpa only [tsum_fintype] using h a t⟩

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1)

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- At every physical history there is a fresh table law that realizes the full
adaptive array. The infinite-sum identity uses finite tables and is independent
of the choice of finite-type enumeration. -/
theorem exists_canonicalTable (Q : RelativeRows G θ) (h : G.History) :
    ∃ w : PMF (TableAction G θ hθ h.current), ∀ a t,
      (∑' f, w f * (catalogs G θ hθ h.current a).entry (f a) t) = Q.row h a t :=
  mixed_table_tsum (G.transition h.current) θ (catalogs G θ hθ h.current) (Q.row h)
    (fun a t ↦ ⟨Q.lower h a t, Q.upper h a t⟩)

def canonicalTable (Q : RelativeRows G θ) (h : G.History) :
    PMF (TableAction G θ hθ h.current) :=
  Classical.choose (exists_canonicalTable G θ hθ Q h)

theorem canonicalTable_tsum (Q : RelativeRows G θ) (h : G.History)
    (a : G.JointAction h.current) (t : S) :
    (∑' f, canonicalTable G θ hθ Q h f * (catalogs G θ hθ h.current a).entry (f a) t) =
      Q.row h a t :=
  Classical.choose_spec (exists_canonicalTable G θ hθ Q h) a t

open scoped Classical in
theorem canonicalTable_sum (Q : RelativeRows G θ) (h : G.History)
    (a : G.JointAction h.current) (t : S) :
    (∑ f, canonicalTable G θ hθ Q h f * (catalogs G θ hθ h.current a).entry (f a) t) =
      Q.row h a t := by
  simpa only [tsum_fintype] using canonicalTable_tsum G θ hθ Q h a t

local notation "E" => tableGame G θ hθ

/-- The pure augmented action consists of one physical tuple and one table. -/
def tableJointEquiv (s : S) :
    (G.JointAction s × TableAction G θ hθ s) ≃ (E).JointAction s where
  toFun data
    | none => data.2
    | some i => data.1 i
  invFun x := (physicalAction G θ hθ x, x none)
  left_inv _ := rfl
  right_inv x := by
    funext i
    cases i <;> rfl

/-- Use the fresh canonical table at the projected public record. -/
def tablePolicy (hlt : θ < 1) (Q : RelativeRows G θ) (h : (E).History) :
    PMF ((E).Action none h.current) :=
  canonicalTable G θ hθ Q (physicalHistory G θ hθ hlt h)

open scoped Classical in
/-- Conditional on the full recorded history, the joint law of the next
physical move and state is the physical product law followed by the
adaptive row. This identity allows the original players' current actions to
depend on the full augmented record. -/
theorem joint_transition_projection (hlt : θ < 1) (Q : RelativeRows G θ)
    (π : (E).Profile) (h : (E).History)
    (htable : π none h = tablePolicy G θ hθ hlt Q h)
    (a : G.JointAction h.current) (t : S) :
    (∑ f : TableAction G θ hθ h.current,
      (E).jointPMF π h (tableJointEquiv G θ hθ h.current (a, f)) *
        (E).transition h.current (tableJointEquiv G θ hθ h.current (a, f)) t) =
      (∏ j, π (some j) h (a j)) * Q.row (physicalHistory G θ hθ hlt h) a t := by
  classical
  have mass (f : TableAction G θ hθ h.current) :
      (E).jointPMF π h (tableJointEquiv G θ hθ h.current (a, f)) =
        (canonicalTable G θ hθ Q (physicalHistory G θ hθ hlt h) f) *
          ∏ j, π (some j) h (a j) := by
    rw [Game.jointPMF_apply, Fintype.prod_option]
    simp only [tableJointEquiv, htable, tablePolicy]
    rfl
  simp_rw [mass]
  have each (f : TableAction G θ hθ h.current) :
      (canonicalTable G θ hθ Q (physicalHistory G θ hθ hlt h) f *
        ∏ j, π (some j) h (a j)) *
        (E).transition h.current (tableJointEquiv G θ hθ h.current (a, f)) t =
      (∏ j, π (some j) h (a j)) *
        (canonicalTable G θ hθ Q (physicalHistory G θ hθ hlt h) f *
          (catalogs G θ hθ h.current a).entry (f a) t) := by
    change _ * (catalogs G θ hθ h.current a).entry (f a) t = _
    ac_rfl
  simp_rw [each, ← Finset.mul_sum]
  congr 1
  exact canonicalTable_sum G θ hθ Q (physicalHistory G θ hθ hlt h) a t

#print axioms canonicalTable_sum
#print axioms joint_transition_projection

open scoped Classical in
/-- Once a one-step bound has been certified against all augmented tables, the
adaptive row can be inserted at any history without a further realization premise. -/
theorem canonical_offpath_test (Q : RelativeRows G θ) (h : G.History)
    {B : Type*} (mass : B → G.JointAction h.current → ℝ) (v : S → ℝ) (floor : ℝ)
    (bound : ∀ w : PMF (TableAction G θ hθ h.current), ∃ b : B,
      floor ≤ ∑ a, mass b a * ∑ f, (w f).toReal *
        ∑ t, ((catalogs G θ hθ h.current a).entry (f a) t).toReal * v t) :
    ∃ b : B, floor ≤ ∑ a, mass b a * ∑ t, (Q.row h a t).toReal * v t := by
  exact offpath_Bellman_transfer G θ hθ Q h (canonicalTable G θ hθ Q h)
    (canonicalTable_sum G θ hθ Q h) mass v floor (bound _)

#print axioms canonical_offpath_test

end

end DeterministicGame
