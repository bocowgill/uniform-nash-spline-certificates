module

public import DeterministicGame.AdaptiveCatalog

/-! # The augmented game with a public table action -/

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

/-- An admissible finite catalog for every pure physical joint action. -/
def catalogs (s : S) (a : G.JointAction s) : PMFCatalog (G.transition s a) θ :=
  choosePMFCatalog (G.transition s a) θ hθ

/-- Choosing a table is a separate action, made before the physical joint action is known. -/
abbrev TableAction (s : S) := ∀ a : G.JointAction s, (catalogs G θ hθ s a).labels

@[instance_reducible] def tableActionFintype (s : S) : Fintype (TableAction G θ hθ s) := by
  classical
  unfold TableAction
  infer_instance

theorem table_action_nonempty (s : S) : Nonempty (TableAction G θ hθ s) := by
  classical
  have hrow (a : G.JointAction s) (t : S) :
      (1 - θ) * G.transition s a t ≤ G.transition s a t ∧
      G.transition s a t ≤ (1 + θ) * G.transition s a t := by
    constructor
    · simpa only [one_mul] using
        (mul_le_mul' (tsub_le_self : 1 - θ ≤ 1) (le_rfl : G.transition s a t ≤ _))
    · simpa only [one_mul] using
        (mul_le_mul' (le_add_of_nonneg_right (zero_le : 0 ≤ θ) : 1 ≤ 1 + θ)
          (le_rfl : G.transition s a t ≤ _))
  obtain ⟨w, _⟩ := mixed_table (G.transition s) θ (catalogs G θ hθ s) (G.transition s) hrow
  obtain ⟨f, _⟩ := w.support_nonempty
  exact ⟨f⟩

def tableGameAction (i : Option I) (s : S) : Type :=
  match i with
  | none => TableAction G θ hθ s
  | some j => G.Action j s

/-- Only the extra player chooses table labels. Every physical reward and
every physical player's action set is inherited. -/
def tableGame : Game (Option I) S where
  Action := tableGameAction G θ hθ
  actionFintype := fun i s ↦ by
    cases i with
    | none => exact tableActionFintype G θ hθ s
    | some j => exact G.actionFintype j s
  actionNonempty := fun i s ↦ by
    cases i with
    | none => exact table_action_nonempty G θ hθ s
    | some j => exact G.actionNonempty j s
  transition := fun s f ↦
    (catalogs G θ hθ s (fun j ↦ f (some j))).entry (f none (fun j ↦ f (some j)))
  reward
    | none, _, _ => 0
    | some j, s, f => G.reward j s (fun k ↦ f (some k))

local notation "E" => tableGame G θ hθ

def physicalAction {s : S} (a : (E).JointAction s) : G.JointAction s :=
  fun j ↦ a (some j)

theorem table_transition_zero_iff (hlt : θ < 1) (s t : S) (a : (E).JointAction s) :
    (E).transition s a t = 0 ↔ G.transition s (physicalAction G θ hθ a) t = 0 := by
  have h := (catalogs G θ hθ s (physicalAction G θ hθ a)).bounds
    (a none (physicalAction G θ hθ a)) t
  change (1 - θ) * G.transition s (physicalAction G θ hθ a) t ≤ (E).transition s a t ∧
    (E).transition s a t ≤ (1 + θ) * G.transition s (physicalAction G θ hθ a) t at h
  constructor
  · intro hz
    have h₁ := h.1
    rw [hz, le_zero_iff] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (tsub_pos_of_lt hlt).ne'
  · intro hz
    have h₂ := h.2
    rwa [hz, mul_zero, le_zero_iff] at h₂

def physicalStage (x : (E).Stage) : G.Stage :=
  ⟨x.1, physicalAction G θ hθ x.2⟩

theorem projected_feasible (hlt : θ < 1) (xs : List (E).Stage) (s : S)
    (hx : Game.RawHistory.feasiblePast (E) xs s) :
    Game.RawHistory.feasiblePast G (xs.map (physicalStage G θ hθ)) s := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact ⟨fun hp ↦ hx.1 ((table_transition_zero_iff G θ hθ hlt x.1 s x.2).2 hp), trivial⟩
    | cons y ys =>
      exact ⟨fun hp ↦ hx.1 ((table_transition_zero_iff G θ hθ hlt x.1 y.1 x.2).2 hp),
        ih hx.2⟩

/-- At every feasible augmented history, erase just the past table choices. -/
def physicalHistory (hlt : θ < 1) (h : (E).History) : G.History :=
  ⟨⟨h.past.map (physicalStage G θ hθ), h.current⟩,
    projected_feasible G θ hθ hlt _ _ h.property⟩

@[simp] theorem physicalHistory_current (hlt : θ < 1) (h : (E).History) :
    (physicalHistory G θ hθ hlt h).current = h.current := rfl

theorem physicalHistory_extend (hlt : θ < 1) (h : (E).History) (a : (E).JointAction h.current)
    (t : S) (ht : (E).transition h.current a t ≠ 0) :
    physicalHistory G θ hθ hlt (h.extend a t ht) =
      (physicalHistory G θ hθ hlt h).extend (physicalAction G θ hθ a) t
        (fun hp ↦ ht ((table_transition_zero_iff G θ hθ hlt h.current t a).2 hp)) := by
  apply Subtype.ext
  change Game.RawHistory.mk (G := G) ((h.past ++ [(⟨h.current, a⟩ : (E).Stage)]).map
    (physicalStage G θ hθ)) t =
    Game.RawHistory.mk (G := G) (h.past.map (physicalStage G θ hθ) ++
      [⟨h.current, physicalAction G θ hθ a⟩]) t
  rw [List.map_append]
  rfl

#print axioms table_transition_zero_iff
#print axioms physicalHistory_extend

/-- The table chooser sees the public physical record. Each original player
uses its original independent behavioral randomization at that record. -/
def liftProfile (hlt : θ < 1)
    (tables : ∀ h : G.History, PMF (TableAction G θ hθ h.current))
    (σ : G.Profile) : (E).Profile
  | none => fun h ↦ tables (physicalHistory G θ hθ hlt h)
  | some i => fun h ↦ σ i (physicalHistory G θ hθ hlt h)

set_option backward.isDefEq.respectTransparency false in
theorem liftProfile_revise (hlt : θ < 1)
    (tables : ∀ h : G.History, PMF (TableAction G θ hθ h.current)) (σ : G.Profile)
    (i : I) (τ : G.Strategy i) :
    liftProfile G θ hθ hlt tables (G.revise σ i τ) =
      (E).revise (liftProfile G θ hθ hlt tables σ) (some i)
        (fun h ↦ τ (physicalHistory G θ hθ hlt h)) := by
  funext j
  cases j with
  | none =>
    rw [Game.revise_other _ _ _ (by simp : (none : Option I) ≠ some i)]
    rfl
  | some j =>
    by_cases he : j = i
    · subst j
      simp [liftProfile]
    · have hh : some j ≠ some i := fun eq ↦ he (Option.some.inj eq)
      simp [liftProfile, Game.revise_other _ _ _ he, Game.revise_other _ _ _ hh]

open scoped Classical in
/-- For signed continuation rewards, mixing the fresh table at a fixed history
gives the exact adaptive expectation of each physical pure action. -/
theorem adaptive_continuation_expectation (Q : RelativeRows G θ) (h : G.History)
    (w : PMF (TableAction G θ hθ h.current))
    (realizes : ∀ a t,
      (∑ f, w f * (catalogs G θ hθ h.current a).entry (f a) t) = Q.row h a t)
    (a : G.JointAction h.current) (v : S → ℝ) :
    (∑ f, (w f).toReal *
      ∑ t, ((catalogs G θ hθ h.current a).entry (f a) t).toReal * v t) =
      ∑ t, (Q.row h a t).toReal * v t := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  have eq := congrArg ENNReal.toReal (realizes a t)
  rw [ENNReal.toReal_sum (fun f _ ↦ ENNReal.mul_ne_top
    (w.apply_ne_top f)
    (((catalogs G θ hθ h.current a).entry (f a)).apply_ne_top t))] at eq
  simpa only [ENNReal.toReal_mul] using eq

open scoped Classical in
/-- The one-step lower comparison certified in the table game holds at every
physical history, including ones that the honest profile never reaches.
Here mass gives one distribution of physical joint actions for each tested
pure own action, holding the opponents' current marginals fixed. -/
theorem offpath_Bellman_transfer (Q : RelativeRows G θ) (h : G.History)
    (w : PMF (TableAction G θ hθ h.current))
    (realizes : ∀ a t,
      (∑ f, w f * (catalogs G θ hθ h.current a).entry (f a) t) = Q.row h a t)
    {B : Type*} (mass : B → G.JointAction h.current → ℝ) (v : S → ℝ) (floor : ℝ)
    (bound : ∃ b : B,
      floor ≤ ∑ a, mass b a * ∑ f, (w f).toReal *
        ∑ t, ((catalogs G θ hθ h.current a).entry (f a) t).toReal * v t) :
    ∃ b : B, floor ≤ ∑ a, mass b a * ∑ t, (Q.row h a t).toReal * v t := by
  obtain ⟨b, hb⟩ := bound
  refine ⟨b, ?_⟩
  simpa only [adaptive_continuation_expectation G θ hθ Q h w realizes] using hb

#print axioms liftProfile_revise
#print axioms offpath_Bellman_transfer

end

end DeterministicGame
