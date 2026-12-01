module

public import DeterministicGame.ProductGrid
public import DeterministicGame.FiniteControlRank

/-! # The finite control problem at one nominal price patch -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

open FiniteControl

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

structure PatchDecision (G : Game I S) where
  center : I → ℝ
  floor : I → S → ℝ
  radius : ℝ
  denom : S → ℕ
  denom_pos : ∀ s, 0 < denom s

namespace PatchDecision

variable (D : PatchDecision G)

def eligible (s : S) : Prop :=
  ∀ i, D.floor i s ≤ D.center i+4*D.radius

abbrev GridAction (s : S) :=
  {q : ProductGrid G s (D.denom s) // D.eligible s ∧
    ∀ i a, cap G q.mode D.floor i a ≤ D.center i+2*D.radius}

def Action : Option S → Type
  | none => Unit
  | some s => Option (D.GridAction s)

open scoped Classical in
instance (s : Option S) : Fintype (D.Action s) := by
  cases s with
  | none => exact inferInstanceAs (Fintype Unit)
  | some s => exact inferInstanceAs (Fintype (Option (D.GridAction s)))

instance (s : Option S) : Nonempty (D.Action s) := by
  cases s with
  | none => exact inferInstanceAs (Nonempty Unit)
  | some s => exact inferInstanceAs (Nonempty (Option (D.GridAction s)))

def kernel : ∀ s : Option S, D.Action s → Option S → ℝ
  | none, _, t => if t.isNone then 1 else 0
  | some _, none, t => if t.isNone then 1 else 0
  | some _, some _, none => 0
  | some _, some q, some t => successor G q.1.mode t

theorem kernel_nonneg (s : Option S) (a : D.Action s) (t : Option S) :
    0 ≤ D.kernel s a t := by
  cases s with
  | none => cases t <;> simp [kernel]
  | some s =>
    change Option (D.GridAction s) at a
    cases a with
    | none => cases t <;> simp [kernel]
    | some q =>
      cases t with
      | none => exact le_rfl
      | some t =>
        exact mode_successor_nonneg s q.1.mode zero_le_one (q.1.admissible (D.denom_pos s)) t

theorem kernel_mass (s : Option S) (a : D.Action s) :
    ∑ t, D.kernel s a t = 1 := by
  rw [Fintype.sum_option]
  cases s with
  | none => simp [kernel]
  | some s =>
    change Option (D.GridAction s) at a
    cases a with
    | none => simp [kernel]
    | some q =>
      change 0 + (∑ t, successor G q.1.mode t) = 1
      rw [zero_add]
      have hm := q.1.admissible (D.denom_pos s)
      unfold successor
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,fun a ↦ ((hm.2 a (Set.mem_univ a)).2),mul_one]
      exact nominalMode_sum_tupleWeight hm

open scoped Classical in
def cut (s t : S) : ℝ := if SameClass D.kernel (some s) (some t) then 0 else 1

theorem cut_zero_iff (s t : S) : D.cut s t = 0 ↔ SameClass D.kernel (some s) (some t) := by
  classical
  by_cases e : SameClass D.kernel (some s) (some t) <;> simp [cut,e]

theorem cut_binary (s t : S) : D.cut s t = 0 ∨ D.cut s t = 1 := by
  classical
  by_cases e : SameClass D.kernel (some s) (some t) <;> simp [cut,e]

theorem component_no_cemetery (C : Finset (Option S)) (comp : Component D.kernel C)
    (s : S) (hs : some s ∈ C) : none ∉ C := by
  classical
  intro hn
  have sub : ({none} : Finset (Option S)) ⊆ C := Finset.singleton_subset_iff.2 hn
  have prop : ({none} : Finset (Option S)) ≠ C := by
    intro e
    subst C
    simp at hs
  obtain ⟨k,hk,a,_,t,_,out,edge⟩ :=
    comp.2.2 {none} (Finset.singleton_nonempty _) sub prop
  obtain rfl := Finset.mem_singleton.1 hk
  cases t with
  | none => exact out (Finset.mem_singleton_self _)
  | some t => exact (lt_irrefl _ edge)

theorem component_internal_grid (C : Finset (Option S)) (comp : Component D.kernel C)
    (empty : none ∉ C) (s : S) (hs : some s ∈ C) :
    ∃ q : D.GridAction s, Internal D.kernel C (some s) (some q) := by
  obtain ⟨a,ha⟩ := comp.2.1 _ hs
  change Option (D.GridAction s) at a
  cases a with
  | none => exact (one_ne_zero (ha none empty)).elim
  | some q => exact ⟨q,ha⟩

/-- The nominal rows that have enough slack to appear in this patch are
averages of the allowed finite control rows. -/
theorem reproduce_allowed (s : S) (hs : D.eligible s)
    (x : WeightIndex G s → ℝ) (hx : LegalWeight G s x)
    (capBound : ∀ i a, cap G (nominalWeightMode x) D.floor i a ≤ D.center i+D.radius)
    (gridRadius : ∀ y : ProductGrid G s (D.denom s), (∀ a, |y.weights a-x a| ≤ (1:ℝ)/D.denom s) →
      ∀ i b, cap G y.mode D.floor i b ≤ cap G (nominalWeightMode x) D.floor i b+D.radius) :
    ∃ (L : Type) (_ : Fintype L) (a : L → D.GridAction s) (p : L → ℝ),
      (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
      ∀ t : S, (∑ j, p j*D.kernel (some s) (some (a j)) (some t)) =
        successor G (nominalWeightMode x) t := by
  obtain ⟨L,hL,y,p,hp,pm,near,law⟩ := product_grid_reproduction s (D.denom s) (D.denom_pos s) x hx
  let a (j : L) : D.GridAction s := ⟨y j,hs,fun i b ↦ by
    have e := gridRadius (y j) (near j) i b
    linarith only [e,capBound i b]⟩
  exact ⟨L,hL,a,p,hp,pm,law⟩

open scoped Classical in
/-- The abstract class rank descends to nominal rows represented by
the patch's finite allowed actions. -/
theorem rank_reproduction (W : Option S → ℝ)
    (drift : ∀ s a, cutCharge D.kernel s a + (∑ t, D.kernel s a t*W t) ≤ W s)
    (s : S) (hs : D.eligible s)
    (x : WeightIndex G s → ℝ) (hx : LegalWeight G s x)
    (capBound : ∀ i a, cap G (nominalWeightMode x) D.floor i a ≤ D.center i+D.radius)
    (gridRadius : ∀ y : ProductGrid G s (D.denom s), (∀ a, |y.weights a-x a| ≤ (1:ℝ)/D.denom s) →
      ∀ i b, cap G y.mode D.floor i b ≤ cap G (nominalWeightMode x) D.floor i b+D.radius) :
    (∑ t, successor G (nominalWeightMode x) t*D.cut s t) +
      (∑ t, successor G (nominalWeightMode x) t*W (some t)) ≤ W (some s) := by
  classical
  obtain ⟨L,hL,a,p,hp,pm,law⟩ := D.reproduce_allowed s hs x hx capBound gridRadius
  let _ : Fintype L := hL
  have row (j : L) :
      (∑ t : S, D.kernel (some s) (some (a j)) (some t)*(D.cut s t+W (some t))) ≤ W (some s) := by
    have h := drift (some s) (some (a j))
    simp only [cutCharge,Fintype.sum_option,show D.kernel (some s) (some (a j)) none = 0 from rfl,
      zero_mul,zero_add] at h
    simpa only [mul_add,Finset.sum_add_distrib,cut] using h
  have weighted := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
    mul_le_mul_of_nonneg_left (row j) (hp j).le)
  rw [← Finset.sum_mul,pm,one_mul] at weighted
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc] at weighted
  have e (f : S → ℝ) :
      (∑ j, ∑ t : S, (p j*D.kernel (some s) (some (a j)) (some t))*f t) =
        ∑ t, successor G (nominalWeightMode x) t*f t := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_mul,law]
  rwa [e,e] at weighted

#print axioms PatchDecision.rank_reproduction

end PatchDecision
end
end DeterministicGame.RegionalOccupation
