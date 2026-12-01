/-
Game and history definitions adapted from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Order

/-! # Rational spline certificates for uniform Nash equilibrium payoffs

The first theorem treats failure of existence from an initial state. The
second treats failure at a specified payoff. Both use the same spline and
Bellman conditions. The root penalty in the second theorem is the sup
distance to the specified payoff.
-/

@[expose] public section

open scoped ENNReal

namespace StochasticGame

/-- A finite-state stochastic game. Each player has nonempty finite actions at each state. -/
structure Game (I S : Type) where
  Action : I → S → Type
  actionFintype : ∀ i s, Fintype (Action i s)
  actionNonempty : ∀ i s, Nonempty (Action i s)
  transition : ∀ s, (∀ i, Action i s) → PMF S
  reward : ∀ (_i : I) (s : S), (∀ j, Action j s) → ℝ

attribute [instance] Game.actionFintype Game.actionNonempty

variable {I S : Type}

namespace Game

variable (G : Game I S)

/-- A simultaneous action profile at a state. -/
abbrev JointAction (s : S) := ∀ i, G.Action i s

/-- A public state and the action profile chosen there. -/
abbrev Stage := Σ s : S, G.JointAction s

/-- A finite public pre-action record, before imposing transition feasibility. -/
structure RawHistory where
  past : List G.Stage
  current : S

namespace RawHistory

/-- The first public state, including histories of length zero. -/
def initialState (h : G.RawHistory) : S :=
  match h.past with
  | [] => h.current
  | x :: _ => x.1

/-- Transition feasibility of a public record; chosen actions are legal by their types. -/
def feasiblePast : List G.Stage → S → Prop
  | [], _ => True
  | x :: xs, s => G.transition x.1 x.2 (initialState G ⟨xs, s⟩) ≠ 0 ∧
      feasiblePast xs s

/-- Every recorded transition has positive probability in the game. -/
def Feasible (h : G.RawHistory) : Prop := feasiblePast G h.past h.current

@[simp]
lemma feasible_nil (s : S) : Feasible G ⟨[], s⟩ := trivial

lemma feasiblePast_append_singleton {xs : List G.Stage} {s s' : S}
    (h : feasiblePast G xs s) (a : G.JointAction s) (hp : G.transition s a s' ≠ 0) :
    feasiblePast G (xs ++ [⟨s, a⟩]) s' := by
  induction xs with
  | nil => exact ⟨hp, trivial⟩
  | cons x xs ih =>
    refine ⟨?_, ih h.2⟩
    cases xs <;> exact h.1

end RawHistory

/-- A feasible public pre-action history. No strategy-probability restriction is imposed. -/
abbrev History := {h : G.RawHistory // h.Feasible G}

namespace History

variable {G}

/-- The publicly observed current state. -/
def current (h : G.History) : S := h.1.current

/-- The completed public state-action stages. -/
def past (h : G.History) : List G.Stage := h.1.past

/-- The history before the first stage, starting at `s`. -/
def initial (s : S) : G.History := ⟨⟨[], s⟩, trivial⟩

/-- Append the realized actions and a possible next state. -/
def extend (h : G.History) (a : G.JointAction h.current) (s' : S)
    (hp : G.transition h.current a s' ≠ 0) : G.History :=
  ⟨{past := h.past ++ [Sigma.mk h.current a], current := s'}, by
    exact RawHistory.feasiblePast_append_singleton G h.2 a hp⟩

end History

/-- A behavioral strategy uses only the public pre-action history. -/
abbrev Strategy (i : I) := (h : G.History) → PMF (G.Action i h.current)

/-- Independent behavioral strategies, one for each player. -/
abbrev Profile := ∀ i, G.Strategy i

/-- Change exactly one player's strategy. Deviations may use arbitrary public histories. -/
noncomputable def revise (σ : G.Profile) (i : I) (τ : G.Strategy i) : G.Profile :=
  by classical exact Function.update σ i τ

variable [Fintype I] [Fintype S]

/-- The sum of absolute rewards is a common bound on all stage rewards. -/
noncomputable def rewardBound : ℝ := by
  classical
  exact ∑ i : I, ∑ x : G.Stage, ‖G.reward i x.1 x.2‖

end Game

end StochasticGame

namespace UniformNashCertificates

open StochasticGame Filter
open scoped ENNReal Topology

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- Expected total reward over the next `n` stages from a feasible public history.
The action law is the product of the players' behavioral distributions. -/
def total (G : Game I S) (σ : G.Profile) (i : I) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => by
      classical
      exact ∑ a : G.JointAction h.current,
        (∏ j, σ j h (a j)).toReal * (G.reward i h.current a +
          ∑ t, (G.transition h.current a t).toReal *
            if ht : G.transition h.current a t ≠ 0 then total G σ i n (h.extend a t ht) else 0)

/-- Expected average reward from the public initial state. -/
def average (G : Game I S) (s : S) (σ : G.Profile) (i : I) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * total G σ i n (Game.History.initial s)

/-- Uniform Nash at one initial state with one payoff fixed across all tolerances.
At each tolerance one profile and one threshold serve every larger horizon
and every unilateral behavioral deviation. -/
def UniformAtPayoff (G : Game I S) (s : S) (v : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧
    ∀ (i : I) (N : ℕ), H ≤ N →
      |average G s σ i N - v i| ≤ ε ∧
        ∀ τ : G.Strategy i, average G s (G.revise σ i τ) i N ≤
          average G s σ i N + ε

/-- Existence of a uniform Nash payoff at the given initial state. -/
def UniformAt (G : Game I S) (s : S) : Prop :=
  ∃ v : I → ℝ, UniformAtPayoff G s v

/-- The finite-horizon upper minmax for a player. Opponents choose
independent behavioral strategies to minimize the player's best response. -/
def finiteUpper (G : Game I S) (i : I) (N : ℕ) (s : S) : ℝ :=
  ⨅ σ : G.Profile, ⨆ τ : G.Strategy i, average G s (G.revise σ i τ) i N

/-- Each player's floor is the limit of their finite-horizon upper minmax
values as the horizon tends to infinity. -/
def IsUpperLimit (G : Game I S) (m : I → S → ℝ) : Prop :=
  ∀ i, Tendsto (finiteUpper G i) atTop (𝓝 (m i))

end

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame Set
open scoped ENNReal Topology

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- Choose the finite joint-action enumeration for the sums in the certificate. -/
@[instance_reducible]
def regionalJointActionFintype (G : Game I S) (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

attribute [local instance] regionalJointActionFintype

/-- A row of a finite transition table with coordinate bounds and total mass one. -/
def rowBox {A : Type*} [Fintype A] (lo hi : A → ℝ) : Set (A → ℝ) :=
  {x | (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ (∑ i, x i) = 1}

variable (G : Game I S)

/-- Coordinates for the individual action probabilities at a state. -/
abbrev WeightIndex (s : S) := Σ j, G.Action j s

/-- Individual nonnegative action weights sum to one for each player. -/
def LegalWeight (s : S) (w : WeightIndex G s → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ j : I, (∑ a : G.Action j s, w ⟨j, a⟩) = 1

/-- A local mode consists of product action weights and a table of successor rows. -/
abbrev LocalMode (s : S) := (WeightIndex G s → ℝ) × (G.JointAction s → S → ℝ)

/-- Admissible modes use independent action weights and successor rows within
the indicated relative tolerance. At tolerance zero the rows are physical. -/
def admissibleModes (s : S) (θ : ℝ) : Set (LocalMode G s) :=
  {w | LegalWeight G s w} ×ˢ Set.pi Set.univ (fun (a : G.JointAction s) ↦
    rowBox (fun t ↦ (1-θ) * (G.transition s a t).toReal)
      (fun t ↦ (1+θ) * (G.transition s a t).toReal))

/-- Probability of the joint action under the product weights. -/
def tupleWeight {s : S} (w : LocalMode G s) (a : G.JointAction s) : ℝ :=
  ∏ j, w.1 ⟨j,a j⟩

/-- Honest successor probability in a local mode. -/
def successor {s : S} (w : LocalMode G s) (t : S) : ℝ :=
  ∑ a, tupleWeight G w a * w.2 a t

/-- Honest stage reward in a local mode. -/
def reward {s : S} (w : LocalMode G s) (i : I) : ℝ :=
  ∑ a, tupleWeight G w a * G.reward i s a

open scoped Classical in
/-- Expected successor floor for player `i` under the pure action `b` and
the other players' prescribed independent action weights. -/
def cap {s : S} (w : LocalMode G s) (m : I → S → ℝ) (i : I)
    (b : G.Action i s) : ℝ :=
  ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, w.1 ⟨j,a j⟩) *
    ∑ t, w.2 a t * m i t

open scoped Classical in
/-- Probability of leaving a proposed continuation region under honest play. -/
def leakage {s : S} (w : LocalMode G s) (C : Finset S) : ℝ :=
  ∑ t ∈ Finset.univ \ C, successor G w t

open scoped Classical in
/-- A finite positive-weight occupation of local modes with zero leakage,
pure-action successor floors at most `d`, honest payoff `v`, and balanced
inflow and outflow at every state. -/
def HasBalancedModes (r : ℝ) (C : Finset S)
    (m : I → S → ℝ) (d v : I → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → S) (w : ∀ j, LocalMode G (s j)),
    (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
    (∀ j, w j ∈ admissibleModes G (s j) r ∧ s j ∈ C ∧ leakage G (w j) C = 0 ∧
      ∀ i (a : G.Action i (s j)), cap G (w j) m i a ≤ d i) ∧
    (∀ t, ∑ j, p j * ((if s j = t then 1 else 0) - successor G (w j) t) = 0) ∧
    (∀ i, ∑ j, p j * reward G (w j) i = v i)

/-- Both vectors lie in the payoff box and the second dominates the first. -/
def orderedBox (M : ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {z | ∀ i, -M ≤ z.1 i ∧ z.1 i ≤ z.2 i ∧ z.2 i ≤ M}

open scoped Classical in
/-- A represented regional option has a balanced occupation and a closed,
cap-respecting transition across every nontrivial cut of the region. -/
def represented (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) :=
  orderedBox M ∩ {z | HasBalancedModes G r C m z.2 z.1 ∧
    ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
      ∃ s ∈ A, ∃ w : LocalMode G s, w ∈ admissibleModes G s r ∧
        leakage G w C = 0 ∧ 0 < ∑ t ∈ C \ A, successor G w t ∧
        ∀ i b, cap G w m i b ≤ z.2 i}

/-- The closed set of attainable regional honest payoffs and deviation ceilings. -/
def regionalMenu (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) := closure (represented G r M C m)

end

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame
open scoped ContDiff

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- A payoff bound in the common box that dominates the upper minmax at this state. -/
def feasibleBound (M : ℚ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : Prop :=
  ∀ i, -(M : ℝ) ≤ w i ∧ m i s ≤ w i ∧ w i ≤ (M : ℝ)

/-- A single choice of independent mixed actions at the given state. -/
abbrev StateMix (G : Game I S) (s : S) := ∀ i, PMF (G.Action i s)

/-- Honest expectation of an outcome-dependent continuation bound. -/
def stepMean (G : Game I S) (s : S) (x : StateMix G s)
    (f : G.JointAction s × S → ℝ) : ℝ := by
  classical
  exact ∑ a : G.JointAction s, (∏ j, x j (a j)).toReal *
    ∑ t, (G.transition s a t).toReal * f (a,t)

/-- Expected continuation bound under a single pure action against the fixed rivals. -/
def stepPure (G : Game I S) (s : S) (x : StateMix G s)
    (f : G.JointAction s × S → ℝ) (i : I) (b : G.Action i s) : ℝ := by
  classical
  exact ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal) *
    ∑ t, (G.transition s a t).toReal * f (a,t)

/-- Agreement with rational polynomials on a finite rational box cover of
the common payoff box. Each piece agrees wherever both boxes contain the point. -/
def splinePieces (M : ℚ) (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (lo hi : P → I → ℚ) (poly : P → MvPolynomial I ℚ),
    (∀ w : I → ℝ, (∀ i, -(M : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) →
      ∃ j, ∀ i, (lo j i : ℝ) ≤ w i ∧ w i ≤ (hi j i : ℝ)) ∧
    (∀ j (w : I → ℝ), (∀ i, -(M : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) →
      (∀ i, (lo j i : ℝ) ≤ w i ∧ w i ≤ (hi j i : ℝ)) →
      f w = MvPolynomial.eval₂ (Rat.castHom ℝ) w (poly j))

/-- Rational spline prices satisfying the exact Bellman step and the two
leaf inequalities. The regional menu uses the physical transition law. -/
structure SplineCertificate (G : Game I S) (M : ℚ) (m : I → S → ℝ) where
  price : S → (I → ℝ) → ℝ
  smooth : ∀ s, ContDiff ℝ 2 (price s)
  pieces : ∀ s, splinePieces M (price s)
  timeout_le : ∀ s w, feasibleBound M m s w → price s w ≤ 1 + ∑ i, (w i - m i s)
  region_le : ∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 (M : ℝ) C m, ∀ w,
    feasibleBound M m s w → (∀ i, z.2 i ≤ w i) → price s w ≤ ∑ i, (w i - z.1 i)
  step : ∀ s w (x : StateMix G s) (Z : G.JointAction s × S → I → ℝ),
    feasibleBound M m s w → (∀ a, feasibleBound M m a.2 (Z a)) →
    (∀ i b, stepPure G s x (fun a ↦ Z a i) i b ≤ w i) →
    price s w ≤ (∑ i, (w i - stepMean G s x (fun a ↦ Z a i))) +
      stepMean G s x (fun a ↦ price a.2 (Z a))

/-- A strictly positive lower bound on the penalized root price.
The root penalty is zero for failure of existence and distance to the
target for failure of a specified payoff. -/
def HasCertificate (G : Game I S) (M : ℚ) (s : S) (penalty : (I → ℝ) → ℝ) : Prop :=
  ∃ m, IsUpperLimit G m ∧ ∃ c : SplineCertificate G M m,
    ∃ gap > (0 : ℝ), ∀ w, feasibleBound M m s w → gap ≤ c.price s w + penalty w

end
end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame

variable {I S : Type} [Fintype I] [Fintype S]

set_option warn.sorry false in
/-- A rational spline certificate with positive root margin exists exactly
when the game has no uniform Nash payoff from the chosen initial state. -/
theorem no_uniformAt_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAt G s ↔ HasCertificate G M s (fun _ ↦ 0) := by
  sorry

set_option warn.sorry false in
/-- A rational spline certificate with positive distance-adjusted margin
exists exactly when the specified payoff is unavailable as a uniform Nash payoff. -/
theorem no_uniformAtPayoff_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtPayoff G s v ↔ HasCertificate G M s (fun w ↦ dist w v) := by
  sorry

end UniformNashCertificates
