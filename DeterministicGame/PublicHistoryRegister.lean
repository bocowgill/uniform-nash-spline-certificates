module

public import DeterministicGame.PublicTreePaste

/-! # Recursive public registers on all feasible histories -/

@[expose] public section

open StochasticGame

namespace DeterministicGame

noncomputable section

variable {I S : Type} {G : Game I S}

/-- The unique predecessor and public outcome of a noninitial record. -/
def PublicPredecessor (h : G.History) :=
  {p : (k : G.History) × PublicOutcome G k // p.2.history G = h}

private theorem PublicPredecessor.unique (h : G.History) : Subsingleton (PublicPredecessor h) := by
  constructor
  rintro ⟨⟨k,a⟩,ha⟩ ⟨⟨l,b⟩,hb⟩
  have e := Descends.predecessor_unique a b (ha.trans hb.symm)
  subst l
  have eq := Descends.outcome_injective k (ha.trans hb.symm)
  change a = b at eq
  subst b
  rfl

private theorem PublicPredecessor.shorten {h : G.History} (p : PublicPredecessor h) :
    p.1.1.length < h.length := by
  have e : h.length = p.1.1.length + 1 := (congrArg Game.History.length p.2).symm.trans
    (Game.History.length_extend ..)
  omega

open scoped Classical in
/-- This register reads an initial state and updates after each observed
joint move and successor. Its equation applies even at honest-null histories. -/
def publicRegister {R : Type*} (start : S → R)
    (step : (k : G.History) → PublicOutcome G k → R → R) (h : G.History) : R :=
  if e : Nonempty (PublicPredecessor h) then
    let p := Classical.choice e
    step p.1.1 p.1.2 (publicRegister start step p.1.1)
  else start h.current
termination_by h.length
decreasing_by exact PublicPredecessor.shorten p

theorem publicRegister_initial {R : Type*} (start : S → R)
    (step : (k : G.History) → PublicOutcome G k → R → R) (s : S) :
    publicRegister start step (Game.History.initial s) = start s := by
  classical
  rw [publicRegister]
  have none : ¬Nonempty (PublicPredecessor (Game.History.initial (G := G) s)) := by
    rintro ⟨p⟩
    exact Nat.not_lt_zero _ (PublicPredecessor.shorten p)
  rw [dite_eq_right none]
  rfl

theorem publicRegister_extend {R : Type*} (start : S → R)
    (step : (k : G.History) → PublicOutcome G k → R → R) (h : G.History)
    (o : PublicOutcome G h) :
    publicRegister start step (o.history G) = step h o (publicRegister start step h) := by
  classical
  rw [publicRegister]
  let p : PublicPredecessor (o.history G) := ⟨⟨h,o⟩,rfl⟩
  let e : Nonempty (PublicPredecessor (o.history G)) := ⟨p⟩
  rw [dite_eq_left e]
  have eq := (PublicPredecessor.unique (o.history G)).allEq (Classical.choice e) p
  exact congrArg (fun q : PublicPredecessor (o.history G) ↦
    step q.1.1 q.1.2 (publicRegister start step q.1.1)) eq

#print axioms publicRegister_initial
#print axioms publicRegister_extend

end
end DeterministicGame
