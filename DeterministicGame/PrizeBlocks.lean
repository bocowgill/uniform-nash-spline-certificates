module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

/-! # Fixed-duration prize blocks

A public action chooses the entire next block. A fresh prize is awarded to
exactly one player on every date, including the decision date. The other
dates of the block require no decisions.
-/

@[expose] public section

open scoped BigOperators

namespace DeterministicGame

section Schedule

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- List each player the number of times specified by its integer allocation. -/
noncomputable def recipients (count : I → ℕ) : List I :=
  (Finset.univ.toList : List I).flatMap fun i ↦ List.replicate (count i) i

omit [DecidableEq I] in
theorem recipients_length (count : I → ℕ) :
    (recipients count).length = ∑ i, count i := by
  simp [recipients, List.length_flatMap]

theorem recipients_count (count : I → ℕ) (i : I) :
    (recipients count).count i = count i := by
  simp only [recipients, List.count_flatMap, Function.comp_def,
    List.count_replicate, beq_iff_eq]
  simp

/-- The reward in a prize block is precisely the indicator of its current recipient. -/
def prize (i recipient : I) : ℝ := if recipient = i then 1 else 0

@[simp] theorem sum_prize (recipient : I) : (∑ i, prize i recipient) = 1 := by
  simp [prize]

omit [Fintype I] in
theorem prize_sum_eq_count (i : I) (block : List I) :
    (block.map (prize i)).sum = (block.count i : ℝ) := by
  induction block with
  | nil => simp
  | cons j block ih =>
      by_cases h : j = i
      · subst j
        simp [prize, ih, Nat.cast_add, add_comm]
      · simp [prize, h, ih]

/-- With the same duration for every action, exact block sums compose along every play. -/
theorem totals_of_blocks {A : Type*} (count : A → I → ℕ) (path : List A) (i : I) :
    (((path.flatMap fun a ↦ recipients (count a)).map (prize i)).sum : ℝ) =
      (path.map fun a ↦ (count a i : ℝ)).sum := by
  induction path with
  | nil => simp
  | cons a path ih =>
      simp [List.flatMap_cons, prize_sum_eq_count, recipients_count, ih]

omit [DecidableEq I] in
theorem duration_of_blocks {A : Type*} (count : A → I → ℕ) (D : ℕ)
    (hD : ∀ a, ∑ i, count a i = D) (path : List A) :
    (path.flatMap fun a ↦ recipients (count a)).length = path.length * D := by
  induction path with
  | nil => simp
  | cons a path ih => simp [recipients_length, hD, ih, Nat.succ_mul, Nat.add_comm]

/-- Fixed-duration schedule of a full integer prize allocation. -/
noncomputable def scheduleOf (count : I → ℕ) (D : ℕ) (hD : ∑ i, count i = D) :
    Fin D → I :=
  fun t ↦ (recipients count).get (t.cast ((recipients_length count).trans hD).symm)

theorem scheduleOf_sum (count : I → ℕ) (D : ℕ) (hD : ∑ i, count i = D) (i : I) :
    ∑ t, prize i (scheduleOf count D hD t) = (count i : ℝ) := by
  have list_get (xs : List I) (n : ℕ) (hn : n = xs.length) :
      List.ofFn (fun t : Fin n ↦ xs.get (t.cast hn)) = xs := by
    subst n
    exact List.ofFn_get xs
  have hp : List.ofFn (scheduleOf count D hD) = recipients count :=
    list_get _ _ ((recipients_length count).trans hD).symm
  rw [← List.sum_ofFn]
  change (List.ofFn (prize i ∘ scheduleOf count D hD)).sum = _
  rw [← List.map_ofFn, hp, prize_sum_eq_count, recipients_count]

end Schedule

section Residual

variable {I : Type*} [Fintype I]

/-- Give the unused tickets to a new player with a single available action. -/
def withResidual (D : ℕ) (count : I → ℕ) : Option I → ℕ
  | none => D - ∑ i, count i
  | some i => count i

theorem withResidual_total (D : ℕ) (count : I → ℕ) (h : ∑ i, count i ≤ D) :
    ∑ j, withResidual D count j = D := by
  rw [Fintype.sum_option]
  simp only [withResidual]
  omega

/-- Round each nonnegative normalized reward down to a whole number of tickets. -/
noncomputable def tickets (D : ℕ) (r : I → ℝ) (i : I) : ℕ := ⌊(D : ℝ) * r i⌋₊

theorem tickets_total_le (D : ℕ) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i ≤ 1) : ∑ i, tickets D r i ≤ D := by
  exact_mod_cast (show (∑ i, (tickets D r i : ℝ)) ≤ (D : ℝ) from
    calc
      _ ≤ ∑ i, (D : ℝ) * r i :=
        Finset.sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hr i))
      _ = (D : ℝ) * ∑ i, r i := (Finset.mul_sum ..).symm
      _ ≤ (D : ℝ) := by simpa using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg D))

omit [Fintype I] in
theorem ticket_precision {D : ℕ} (hD : 0 < D) (r : I → ℝ) (i : I) (hr : 0 ≤ r i) :
    0 ≤ r i - (tickets D r i : ℝ) / D ∧
      r i - (tickets D r i : ℝ) / D < 1 / D := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hl : (tickets D r i : ℝ) ≤ (D : ℝ) * r i :=
    Nat.floor_le (mul_nonneg hDr.le hr)
  have hu : (D : ℝ) * r i < (tickets D r i : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hDr).2 (by linarith only [hl])
  · apply (lt_div_iff₀ hDr).2
    rw [sub_mul, div_mul_cancel₀ _ hDr.ne']
    linarith only [hu]

end Residual

#print axioms recipients_count
#print axioms scheduleOf_sum
#print axioms totals_of_blocks
#print axioms duration_of_blocks
#print axioms withResidual_total
#print axioms tickets_total_le
#print axioms ticket_precision

end DeterministicGame
