module

public import DeterministicGame.PrizeBlocks
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import FormalConjecturesForMathlib.GameTheory.StochasticGame.Equilibrium

/-! # A deterministic game that awards one prize per date

A decision publicly chooses the original joint action and the full prize block.
The intervening states give no player a choice. One extra, passive player
receives the unused shares.
-/

@[expose] public section

open StochasticGame
open scoped BigOperators

namespace DeterministicGame

variable {I S : Type} (G : Game I S)

/-- Deterministic games require a point mass at every state and action. -/
def HasDeterministicTransitions : Prop :=
  ∀ s a, ∃ t, G.transition s a = PMF.pure t

/-- Every action profile awards one unit to exactly one player. -/
noncomputable def HasUnitPrize : Prop := by
  classical
  exact ∀ s a, ∃ i, ∀ j, G.reward j s a = if j = i then 1 else 0

/-- Original decision states and the intervening dates of the most recent decision. -/
abbrev BlockState (d : ℕ) := S ⊕ (G.Stage × Fin d)

noncomputable instance blockStateFintype [Fintype I] [Fintype S] (d : ℕ) : Fintype (BlockState G d) := by
  classical
  unfold BlockState
  infer_instance

/-- At a decision state, live players have the original actions. All other actions
are forced, including every action of the passive residual claimant. -/
def BlockAction (d : ℕ) : Option I → BlockState G d → Type
  | some i, .inl s => G.Action i s
  | _, _ => Unit

instance blockActionFintype (d : ℕ) (i : Option I) (s : BlockState G d) :
    Fintype (BlockAction G d i s) := by
  cases i <;> cases s <;> unfold BlockAction <;> infer_instance

instance blockActionNonempty (d : ℕ) (i : Option I) (s : BlockState G d) :
    Nonempty (BlockAction G d i s) := by
  cases i <;> cases s <;> unfold BlockAction <;> infer_instance

/-- Recover the physical action at the decision date. -/
def extractAction {d : ℕ} {s : S}
    (a : ∀ i, BlockAction G d i (.inl s)) : G.Stage :=
  ⟨s, fun i ↦ a (some i)⟩

/-- The unique successor in the enlarged deterministic game. -/
def advance (next : G.Stage → S) (d : ℕ) (s : BlockState G d)
    (a : ∀ i, BlockAction G d i s) : BlockState G d :=
  match s with
  | .inl t =>
    let z := extractAction G (s := t) a
    if h : 0 < d then .inr (z, ⟨0, h⟩) else .inl (next z)
  | .inr (z, u) =>
    if h : u.val + 1 < d then .inr (z, ⟨u.val + 1, h⟩) else .inl (next z)

/-- The declared prize recipient on the current date. -/
def ofSchedule (d : ℕ) (schedule : G.Stage → Fin (d + 1) → Option I)
    (s : BlockState G d) (a : ∀ i, BlockAction G d i s) : Option I :=
  match s with
  | .inl t => schedule (extractAction G (s := t) a) 0
  | .inr (z, u) => schedule z ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩

/-- The actual finite-state construction from a prescribed schedule. -/
noncomputable def encoded
    (next : G.Stage → S) (d : ℕ) (schedule : G.Stage → Fin (d + 1) → Option I) :
    Game (Option I) (BlockState G d) where
  Action := BlockAction G d
  actionFintype := fun _ _ ↦ inferInstance
  actionNonempty := fun _ _ ↦ inferInstance
  transition := fun s a ↦ PMF.pure (advance G next d s a)
  reward := fun i s a ↦ prize i (ofSchedule G d schedule s a)
where
  prize (i recipient : Option I) : ℝ := by
    classical
    exact if recipient = i then 1 else 0

theorem encoded_deterministic (next : G.Stage → S) (d : ℕ)
    (schedule : G.Stage → Fin (d + 1) → Option I) :
    HasDeterministicTransitions (encoded G next d schedule) :=
  fun s a ↦ ⟨advance G next d s a, rfl⟩

theorem encoded_unit_prize (next : G.Stage → S) (d : ℕ)
    (schedule : G.Stage → Fin (d + 1) → Option I) :
    HasUnitPrize (encoded G next d schedule) := by
  classical
  intro s a
  refine ⟨ofSchedule G d schedule s a, fun i ↦ ?_⟩
  change (if ofSchedule G d schedule s a = i then (1 : ℝ) else 0) = _
  by_cases h : i = ofSchedule G d schedule s a
  · simp [h]
  · simp [h, Ne.symm h]

#print axioms encoded_deterministic
#print axioms encoded_unit_prize


section Frames

variable (next : G.Stage → S) (d : ℕ)

/-- The public state at each date of the encoded block.
Index d+1 is the next decision state. -/
def frame (z : G.Stage) : ℕ → BlockState G d
  | 0 => .inl z.1
  | k + 1 => if h : k < d then .inr (z, ⟨k, h⟩) else .inl (next z)

@[simp] theorem frame_zero (z : G.Stage) : frame G next d z 0 = .inl z.1 := rfl

@[simp] theorem frame_end (z : G.Stage) : frame G next d z (d + 1) = .inl (next z) := by
  simp [frame]

/-- The joint action at the decision date, and the forced actions in padding dates. -/
def frameAction (z : G.Stage) (n : ℕ) (hn : n ≤ d) :
    ∀ i, BlockAction G d i (frame G next d z n) := by
  intro i
  cases n with
  | zero =>
    cases i with
    | none => exact ()
    | some i => exact z.2 i
  | succ k =>
    have hk : k < d := hn
    simp only [frame, dite_eq_left hk]
    cases i <;> exact ()

theorem advance_frame (z : G.Stage) (n : ℕ) (hn : n ≤ d) :
    advance G next d (frame G next d z n) (frameAction G next d z n hn) =
      frame G next d z (n + 1) := by
  cases n with
  | zero =>
    have hz : extractAction G (d := d) (s := z.1) (frameAction G next d z 0 hn) = z := by
      cases z
      rfl
    simp only [frame, advance, hz]
  | succ k =>
    have hk : k < d := hn
    have hs : frame G next d z (k + 1) = .inr (z, ⟨k, hk⟩) := dite_eq_left hk
    generalize frameAction G next d z (k + 1) hn = a
    revert a
    rw [hs]
    intro a
    simp only [advance, frame]

theorem frame_prize (schedule : G.Stage → Fin (d + 1) → Option I)
    (z : G.Stage) (n : ℕ) (hn : n ≤ d) :
    ofSchedule G d schedule (frame G next d z n) (frameAction G next d z n hn) =
      schedule z ⟨n, Nat.lt_succ_of_le hn⟩ := by
  cases n with
  | zero =>
    cases z
    rfl
  | succ k =>
    have hk : k < d := hn
    have hs : frame G next d z (k + 1) = .inr (z, ⟨k, hk⟩) := dite_eq_left hk
    generalize frameAction G next d z (k + 1) hn = a
    revert a
    rw [hs]
    intro a
    rfl

end Frames

#print axioms advance_frame
#print axioms frame_prize

end DeterministicGame
