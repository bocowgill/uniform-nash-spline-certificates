module

public import DeterministicGame.UnitPrizeGame

/-! # Statements of the deterministic-game reduction

The payoff predicate comes from Formal Conjectures issue #7957. The witness
profile works across all sufficiently long finite horizons. All deviations
are unrestricted behavioral strategies on feasible public histories.
-/

@[expose] public section

open StochasticGame

namespace DeterministicGame

/-- The unrestricted universal existence question in Formal Conjectures #7957. -/
def UniversalFinite : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S),
    G.HasUniformPayoffs (fun _ _ ↦ True)

/-- The universal question with deterministic state transitions. -/
def UniversalDeterministic : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S),
    HasDeterministicTransitions G → G.HasUniformPayoffs (fun _ _ ↦ True)

/-- The universal question with deterministic transitions and one unit prize per date. -/
def UniversalUnitPrize : Prop :=
  ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S),
    HasDeterministicTransitions G → HasUnitPrize G → G.HasUniformPayoffs (fun _ _ ↦ True)

/-- The two equivalences targeted by this formalization. -/
def FullReduction : Prop :=
  (UniversalFinite ↔ UniversalDeterministic) ∧
    (UniversalDeterministic ↔ UniversalUnitPrize)

theorem finite_implies_deterministic (h : UniversalFinite) : UniversalDeterministic :=
  fun I S _ _ G _ ↦ h I S G

theorem deterministic_implies_unit_prize (h : UniversalDeterministic) : UniversalUnitPrize :=
  fun I S _ _ G hd _ ↦ h I S G hd

theorem encoded_uniform_of_universal
    {I S : Type} [Fintype I] [Fintype S] (G : Game I S)
    (next : G.Stage → S) (d : ℕ) (schedule : G.Stage → Fin (d + 1) → Option I)
    (h : UniversalUnitPrize) :
    (encoded G next d schedule).HasUniformPayoffs (fun _ _ ↦ True) := by
  exact h (Option I) (BlockState G d) (encoded G next d schedule)
    (encoded_deterministic G next d schedule) (encoded_unit_prize G next d schedule)

#print axioms encoded_uniform_of_universal
#print axioms finite_implies_deterministic
#print axioms deterministic_implies_unit_prize

end DeterministicGame
