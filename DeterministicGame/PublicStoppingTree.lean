module

public import DeterministicGame.AdaptiveStoppingCost
public import DeterministicGame.FiniteTimeoutLabel

/-! # Finite stopping trees on feasible public histories -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

variable {I S : Type} (G : Game I S)

/-- A legal joint action together with a successor in the support of its row. -/
abbrev PublicOutcome (h : G.History) :=
  Σ a : G.JointAction h.current, {t : S // G.transition h.current a t ≠ 0}

def PublicOutcome.history {h : G.History} (o : PublicOutcome G h) : G.History :=
  h.extend o.1 o.2.1 o.2.2

/-- The tree includes every legal joint action and every feasible successor
at a branch. It stops independently of the strategy used to reach a node. -/
inductive PublicTree : G.History → Type
  | leaf (h : G.History) : PublicTree h
  | branch (h : G.History) (child : ∀ o : PublicOutcome G h, PublicTree (o.history G)) :
    PublicTree h

namespace PublicTree

variable {G}

def Leaf {h : G.History} (T : PublicTree G h) : Type :=
  match T with
  | .leaf _ => Unit
  | .branch _ child => Σ o, (child o).Leaf

def terminal {h : G.History} (T : PublicTree G h) : T.Leaf → G.History :=
  match T with
  | .leaf h => fun _ ↦ h
  | .branch _ child => fun l ↦ (child l.1).terminal l.2

/-- Prescriptions at internal nodes. A choice is indexed by a public outcome
at each branch, before the next decision is made. -/
def Policy {h : G.History} (T : PublicTree G h) (i : I) : Type :=
  match T with
  | .leaf _ => Unit
  | .branch h child => PMF (G.Action i h.current) × (∀ o, (child o).Policy i)

/-- A pure plan specifies one action at every internal node. -/
def Plan {h : G.History} (T : PublicTree G h) (i : I) : Type :=
  match T with
  | .leaf _ => Unit
  | .branch h child => G.Action i h.current × (∀ o, (child o).Plan i)

noncomputable def Plan.policy {h : G.History} (T : PublicTree G h) (i : I) : T.Plan i → T.Policy i :=
  match T with
  | .leaf _ => id
  | .branch _ child => fun p ↦ (PMF.pure p.1, fun o ↦ Plan.policy (child o) i (p.2 o))

def restrict {h : G.History} (T : PublicTree G h) (i : I) (τ : G.Strategy i) : T.Policy i :=
  match T with
  | .leaf _ => ()
  | .branch h child => (τ h, fun o ↦ (child o).restrict i τ)

abbrev Profile {h : G.History} (T : PublicTree G h) := ∀ i, T.Policy i

noncomputable section

variable [Fintype I] [Fintype S]

local instance outcomeFintype (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

instance leafFintype {h : G.History} (T : PublicTree G h) : Fintype T.Leaf := by
  classical
  induction T with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | branch h child ih =>
    letI (o : PublicOutcome G h) : Fintype ((child o).Leaf) := ih o
    exact inferInstanceAs (Fintype (Σ o, (child o).Leaf))

instance planFintype {h : G.History} (T : PublicTree G h) (i : I) : Fintype (T.Plan i) := by
  classical
  induction T with
  | leaf => exact inferInstanceAs (Fintype Unit)
  | branch h child ih =>
    letI (o : PublicOutcome G h) : Fintype ((child o).Plan i) := ih o
    exact inferInstanceAs (Fintype (G.Action i h.current × (∀ o, (child o).Plan i)))

instance planNonempty {h : G.History} (T : PublicTree G h) (i : I) : Nonempty (T.Plan i) := by
  induction T with
  | leaf => exact ⟨()⟩
  | branch h child ih =>
    exact ⟨Classical.choice (G.actionNonempty i h.current), fun o ↦ Classical.choice (ih o)⟩

/-- The actual joint action and physical successor weights, starting from
the current node. -/
def outcomeMass {h : G.History} (x : StateProduct G h.current) (o : PublicOutcome G h) : ℝ :=
  (∏ i, (x i (o.1 i)).toReal) * (G.transition h.current o.1 o.2).toReal

def leafMass {h : G.History} (T : PublicTree G h) : T.Profile → T.Leaf → ℝ :=
  match T with
  | .leaf _ => fun _ _ ↦ 1
  | .branch _ child => fun σ l ↦
    outcomeMass (fun j ↦ (σ j).1) l.1 *
      (child l.1).leafMass (fun j ↦ (σ j).2 l.1) l.2

omit [Fintype S] in
theorem outcomeMass_nonneg {h : G.History} (x : StateProduct G h.current) (o : PublicOutcome G h) :
    0 ≤ outcomeMass x o :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

omit [Fintype S] in
theorem leafMass_nonneg {h : G.History} (T : PublicTree G h) (σ : T.Profile) (l : T.Leaf) :
    0 ≤ T.leafMass σ l := by
  induction T with
  | leaf => exact zero_le_one
  | branch h child ih => exact mul_nonneg (outcomeMass_nonneg _ _) (ih _ _ _)

private theorem pmf_sum_real {A : Type} [Fintype A] (μ : PMF A) :
    (∑ a, (μ a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ μ.apply_ne_top a)]
  have h : ∑ a, μ a = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  rw [h, ENNReal.toReal_one]

open scoped Classical in
theorem sum_outcomeMass {h : G.History} (x : StateProduct G h.current) :
    (∑ o : PublicOutcome G h, outcomeMass x o) = 1 := by
  classical
  change (∑ o : Σ a : G.JointAction h.current, {t // G.transition h.current a t ≠ 0},
    (∏ i, (x i (o.1 i)).toReal) * (G.transition h.current o.1 o.2).toReal) = 1
  rw [Fintype.sum_sigma]
  have each (a : G.JointAction h.current) :
      (∑ t : {t // G.transition h.current a t ≠ 0}, (G.transition h.current a t.1).toReal) = 1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0))
      (by simp : ∀ t, t ∈ Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0) ↔
        G.transition h.current a t ≠ 0) (fun t ↦ (G.transition h.current a t).toReal),
      Finset.sum_filter]
    convert pmf_sum_real (G.transition h.current a) using 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : G.transition h.current a t = 0 <;> simp [ht]
  simp only [← Finset.mul_sum, each, mul_one]
  calc
    _ = ∏ i, ∑ a, (x i a).toReal :=
      (Fintype.prod_sum (fun i (a : G.Action i h.current) ↦ (x i a).toReal)).symm
    _ = 1 := by simp only [pmf_sum_real, Finset.prod_const_one]

open scoped Classical in
theorem sum_leafMass {h : G.History} (T : PublicTree G h) (σ : T.Profile) :
    (∑ l : T.Leaf, T.leafMass σ l) = 1 := by
  classical
  induction T with
  | leaf => change (∑ _ : Unit, (1 : ℝ)) = 1; simp
  | branch h child ih =>
    change (∑ l : Σ o, (child o).Leaf, outcomeMass (fun j ↦ (σ j).1) l.1 *
      (child l.1).leafMass (fun j ↦ (σ j).2 l.1) l.2) = 1
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, ih, mul_one, sum_outcomeMass]

end

end PublicTree
end DeterministicGame
