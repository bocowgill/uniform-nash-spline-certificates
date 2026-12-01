module

public import DeterministicGame.SimplexGridSlice
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Exact reproduction by nearby points of a finite simplex grid -/

@[expose] public section

open Set
open scoped NNReal

namespace DeterministicGame.FiniteControl

noncomputable section

variable {J : Type} [Fintype J]

/-- Integer tickets with a fixed total. -/
structure SimplexGrid (J : Type) [Fintype J] (N : ℕ) where
  tickets : J → Fin (N+1)
  total : ∑ j, (tickets j).val = N

open scoped Classical in
instance (N : ℕ) : Fintype (SimplexGrid J N) :=
  Fintype.ofEquiv {k : J → Fin (N+1) // ∑ j, (k j).val = N}
    ⟨fun x ↦ ⟨x.1,x.2⟩,fun x ↦ ⟨x.tickets,x.total⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩

def SimplexGrid.value {N : ℕ} (x : SimplexGrid J N) (j : J) : ℝ :=
  (x.tickets j).val / (N:ℝ)

theorem SimplexGrid.value_nonneg {N : ℕ} (x : SimplexGrid J N) (j : J) :
    0 ≤ x.value j := by unfold SimplexGrid.value; positivity

theorem SimplexGrid.value_mass {N : ℕ} (hN : 0 < N) (x : SimplexGrid J N) :
    ∑ j, x.value j = 1 := by
  unfold SimplexGrid.value
  rw [← Finset.sum_div,← Nat.cast_sum,x.total,div_self (Nat.cast_ne_zero.2 hN.ne')]

/-- A distribution on a finite action set is an exact convex combination
of grid distributions within one ticket of every original coordinate. -/
theorem simplex_grid_mixture (N : ℕ) (hN : 0 < N) (x : J → ℝ)
    (nonneg : ∀ j, 0 ≤ x j) (mass : ∑ j, x j = 1) :
    ∃ (L : Type) (_ : Fintype L) (p : L → ℝ) (z : L → SimplexGrid J N),
      (∀ l, 0 < p l) ∧ (∑ l, p l = 1) ∧
      (∀ l j, |(z l).value j-x j| ≤ (1:ℝ)/N) ∧
      ∀ j, ∑ l, p l*(z l).value j = x j := by
  classical
  let C : ℝ := N
  have Cp : 0 < C := Nat.cast_pos.2 hN
  let k (j : J) := ⌊C*x j⌋₊
  let f (j : J) := C*x j-(k j:ℝ)
  have low (j : J) : (k j:ℝ) ≤ C*x j := Nat.floor_le (mul_nonneg Cp.le (nonneg j))
  have box (j : J) : f j ∈ Icc 0 1 := by
    have up := Nat.lt_floor_add_one (C*x j)
    change C*x j < (k j:ℝ)+1 at up
    exact ⟨sub_nonneg.2 (low j),by dsimp [f]; linarith only [up]⟩
  have sf : ∑ j, f j = (N:ℝ) - ∑ j, (k j:ℝ) := by
    simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,mass,mul_one,C]
  have ksum : ∑ j, k j ≤ N := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ low j)
    simp only [← Finset.mul_sum,mass,mul_one,C,← Nat.cast_sum] at le
    exact_mod_cast le
  let d := N-∑ j, k j
  have fs : ∑ j, f j = d := by rw [sf,Nat.cast_sub ksum,Nat.cast_sum]
  obtain ⟨L,hL,y,p,mem,_,hp,pm,eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull (unitSlice_mem_convexHull d f box fs)
  let _ : Fintype L := hL
  have ym (l : L) := mem (Set.mem_range_self l)
  let b (l : L) (j : J) := if y l j = 1 then (1:ℕ) else 0
  have yb (l : L) (j : J) : (b l j : ℝ) = y l j := by
    have h := (ym l).1 j
    rcases h with e | e <;> simp [b,e]
  have ticketMass (l : L) : ∑ j, (k j+b l j) = N := by
    have q : ∑ j, b l j = d := by
      apply Nat.cast_injective (R := ℝ)
      rw [Nat.cast_sum]
      simpa only [yb] using (ym l).2
    rw [Finset.sum_add_distrib,q]
    exact Nat.add_sub_of_le ksum
  let z (l : L) : SimplexGrid J N :=
    { tickets := fun j ↦ ⟨k j+b l j, Nat.lt_succ_iff.2 ((Finset.single_le_sum
        (f := fun t ↦ k t+b l t) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq (ticketMass l))⟩
      total := ticketMass l }
  have val (l : L) (j : J) : (z l).value j = ((k j:ℝ)+y l j)/C := by
    simp only [SimplexGrid.value,z,Nat.cast_add,yb,C]
  refine ⟨L,hL,p,z,hp,pm,fun l j ↦ ?_,fun j ↦ ?_⟩
  · have dEq : (z l).value j-x j = (y l j-f j)/C := by
      rw [val]
      dsimp only [f]
      field_simp [Cp.ne']
      ring
    rw [dEq,abs_div,abs_of_pos Cp]
    apply div_le_div_of_nonneg_right _ Cp.le
    have byj := (ym l).1 j
    have yi : y l j ∈ Icc (0:ℝ) 1 := by rcases byj with e | e <;> simp [e]
    exact abs_le.2 ⟨by linarith only [yi.1,(box j).2],by linarith only [yi.2,(box j).1]⟩
  · have mean : (∑ l, p l*y l j) = f j := by
      have e := congrFun eq j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
    simp only [val,← mul_div_assoc,← Finset.sum_div,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,pm,one_mul,mean,f]
    rw [show (k j:ℝ)+(C*x j-(k j:ℝ)) = C*x j by ring]
    exact mul_div_cancel_left₀ _ Cp.ne'

#print axioms simplex_grid_mixture

end
end DeterministicGame.FiniteControl
