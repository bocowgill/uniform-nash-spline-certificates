module

public import DeterministicGame.UnitPrizeGame

/-! # Deterministic transition audit with one extra strategic player -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} (G : Game I S)

/-- No bet, a bet that the named state occurs, or a bet that it does not. -/
abbrev Report (S : Type) := Option (S ⊕ S)

/-- The absorbing outcome records the draw and each player's own report. -/
abbrev Outcome := G.Stage × S × (I → Report S)

/-- A physical decision, the subsequent audit, or an absorbing outcome. -/
abbrev State := S ⊕ (G.Stage ⊕ Outcome G)

abbrev decide (s : S) : State G := .inl s
abbrev inspect (z : G.Stage) : State G := .inr (.inl z)
abbrev settle (o : Outcome G) : State G := .inr (.inr o)

instance stateFintype [Fintype I] [Fintype S] : Fintype (State G) := by
  classical
  unfold State Outcome
  infer_instance

abbrev Successor (z : G.Stage) := {t : S // G.transition z.1 z.2 t ≠ 0}

/-- Physical decisions are followed by independent reports and a selector move.
Only successors in the nominal support are available to the selector. -/
def Action : Option I → State G → Type
  | some i, .inl s => G.Action i s
  | some _, .inr (.inl _) => Report S
  | none, .inr (.inl z) => Successor G z
  | _, _ => Unit

instance actionFintype [Fintype S] (i : Option I) (s : State G) : Fintype (Action G i s) := by
  classical
  cases i <;> cases s with
  | inl s => unfold Action; infer_instance
  | inr s => cases s <;> unfold Action <;> infer_instance

instance actionNonempty (i : Option I) (s : State G) : Nonempty (Action G i s) := by
  cases i with
  | none =>
    rcases s with s | z | o
    · exact ⟨()⟩
    · obtain ⟨t, ht⟩ := (G.transition z.1 z.2).support_nonempty
      exact ⟨⟨t, (PMF.mem_support_iff _ _).mp ht⟩⟩
    · exact ⟨()⟩
  | some i =>
    rcases s with s | z | o
    · exact G.actionNonempty i s
    · exact ⟨none⟩
    · exact ⟨()⟩

open scoped Classical in
/-- The signed centered score of a report. -/
def reportScore (p : PMF S) (t : S) : Report S → ℝ
  | none => 0
  | some (.inl k) => (if t = k then 1 else 0) - (p k).toReal
  | some (.inr k) => (p k).toReal - (if t = k then 1 else 0)

open scoped Classical in
def next (s : State G) (a : ∀ i, Action G i s) : State G :=
  match s with
  | .inl t => inspect G ⟨t, fun i ↦ a (some i)⟩
  | .inr (.inl z) =>
    if ∀ i : I, a (some i) = none then decide G (a none).val
    else settle G (z, (a none).val, fun i ↦ a (some i))
  | .inr (.inr o) => settle G o

variable [Fintype I]

open scoped Classical in
/-- The reward is the physical reward in both dates of a macro-stage.
After a test the score transfers cancel, with a fee paid by each caller. -/
def reward (K L M : ℝ) (i : Option I) (s : State G) (a : ∀ j, Action G j s) : ℝ :=
  match s, i with
  | .inl t, some j => G.reward j t (fun k ↦ a (some k))
  | .inr (.inl z), some j => G.reward j z.1 z.2
  | .inr (.inr (z, t, reports)), some j =>
      if reports j = none then M
      else K * reportScore (G.transition z.1 z.2) t (reports j) - L
  | .inr (.inr (z, t, reports)), none =>
      -K * ∑ j, reportScore (G.transition z.1 z.2) t (reports j)
  | _, none => 0

/-- The two-date simulator uses one selector in addition to the physical players. -/
def game [Fintype S] (K L M : ℝ) : Game (Option I) (State G) where
  Action := Action G
  actionFintype := fun _ _ ↦ inferInstance
  actionNonempty := fun _ _ ↦ inferInstance
  transition := fun s a ↦ PMF.pure (next G s a)
  reward := reward G K L M

theorem game_deterministic [Fintype S] (K L M : ℝ) :
    HasDeterministicTransitions (game G K L M) :=
  fun s a ↦ ⟨next G s a, rfl⟩

#print axioms game_deterministic

end

end DeterministicGame.TransitionSimulation
