module

public import CertificatePayoffs.RationalPiecewise
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval

/-! # A finite tensor partition by rational grid weights -/

@[expose] public section

open scoped BigOperators

namespace CertificatePayoffs.GridWeights

open Finset

noncomputable section

/-- The finitely many integer centers needed on a bounded interval. -/
def centers (a b : ℝ) : Finset ℤ := Icc ⌊a⌋ (⌊b⌋ + 1)

/-- Only the floor of the point and its successor can carry positive weight. -/
theorem line_partition (a b z : ℝ) (ha : a ≤ z) (hb : z ≤ b) :
    ∑ k ∈ centers a b, CardinalSpline.weight (z - (k : ℝ)) = 1 := by
  let n := ⌊z⌋
  have hn : (n : ℝ) ≤ z := Int.floor_le z
  have hn₁ : z < (n : ℝ) + 1 := Int.lt_floor_add_one z
  have han : ⌊a⌋ ≤ n := Int.floor_mono ha
  have hnb : n ≤ ⌊b⌋ := Int.floor_mono hb
  have subset : ({n, n + 1} : Finset ℤ) ⊆ centers a b := by
    intro k hk
    rw [mem_insert, mem_singleton] at hk
    rw [centers, mem_Icc]
    rcases hk with rfl | rfl <;> omega
  have zeroAt (k : ℤ) (hk : k ∉ ({n, n + 1} : Finset ℤ)) :
      CardinalSpline.weight (z - (k : ℝ)) = 0 := by
    simp only [mem_insert, mem_singleton, not_or] at hk
    have hsmall : k ≤ n - 1 ∨ n + 2 ≤ k := by omega
    rcases hsmall with hs | hs
    · have hs' : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hs
      exact CardinalSpline.weight_of_one_le (by linarith only [hn, hs'])
    · have hs' : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hs
      exact CardinalSpline.weight_of_le_neg_one (by linarith only [hn₁, hs'])
  rw [← sum_subset subset (fun k _ hk ↦ zeroAt k hk)]
  have hne : n ∉ ({n + 1} : Finset ℤ) := by
    rw [mem_singleton]
    omega
  rw [sum_insert hne, sum_singleton]
  rw [show z - ((n + 1 : ℤ) : ℝ) = (z - (n : ℝ)) - 1 by push_cast; ring]
  exact CardinalSpline.weight_adjacent (sub_nonneg.mpr hn) (by linarith only [hn₁])

variable {ι : Type*}

/-- The centers needed on coordinate i of B at rational mesh h. -/
abbrev axis (B : RationalBox ι) (h : ℚ) (i : ι) : Finset ℤ :=
  centers ((B.lower i : ℝ) / (h : ℝ)) ((B.upper i : ℝ) / (h : ℝ))

/-- A center on each coordinate of the finite grid. -/
abbrev GridPoint (B : RationalBox ι) (h : ℚ) :=
  ∀ i, ↥(axis B h i)

variable [Fintype ι]

/-- The tensor weight is the product of the weights in the normalized coordinates. -/
def tensorWeight (B : RationalBox ι) (h : ℚ) (k : GridPoint B h) (x : ι → ℝ) : ℝ :=
  ∏ i, CardinalSpline.weight (x i / (h : ℝ) - ((k i : ℤ) : ℝ))

theorem tensorWeight_nonneg (B : RationalBox ι) (h : ℚ)
    (k : GridPoint B h) (x : ι → ℝ) : 0 ≤ tensorWeight B h k x := by
  exact Finset.prod_nonneg fun _ _ ↦ CardinalSpline.weight_nonneg _

/-- At each point of the actual payoff box the finitely many tensor weights
sum to one. The grid is fixed before the point is chosen. -/
theorem tensor_partition [DecidableEq ι] (B : RationalBox ι) (h : ℚ) (hh : 0 < h)
    (x : ι → ℝ) (hx : x ∈ B.realSet) :
    ∑ k : GridPoint B h, tensorWeight B h k x = 1 := by
  classical
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let f (i : ι) (k : ↥(axis B h i)) :=
    CardinalSpline.weight (x i / (h : ℝ) - ((k : ℤ) : ℝ))
  calc
    _ = ∏ i, ∑ k : ↥(axis B h i), f i k := (Fintype.prod_sum f).symm
    _ = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      dsimp only [f]
      exact (Finset.sum_coe_sort (axis B h i)
        (fun k : ℤ ↦ CardinalSpline.weight (x i / (h : ℝ) - (k : ℝ)))).trans
        (line_partition _ _ _ (div_le_div_of_nonneg_right (hx i).1 hp.le)
          (div_le_div_of_nonneg_right (hx i).2 hp.le))

omit [Fintype ι] in
private theorem product_piecewise {J : Type*} (B : RationalBox ι) (s : Finset J)
    (f : J → (ι → ℝ) → ℝ) (hf : ∀ j ∈ s, RationalPiecewiseOn B.realSet (f j)) :
    RationalPiecewiseOn B.realSet (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, Rat.cast_one] using (RationalPiecewiseOn.const B 1)
  | insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hf j (mem_insert_self j s)).mul
        (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- A tensor weight has a finite rational representation on any rational box. -/
theorem tensorWeight_piecewise_on (B D : RationalBox ι) (h : ℚ) (hh : 0 < h)
    (k : GridPoint B h) :
    RationalPiecewiseOn D.realSet (tensorWeight B h k) := by
  unfold tensorWeight
  apply product_piecewise
  intro i _
  refine (RationalPiecewiseOn.affine_weight D i (h * ((k i : ℤ) : ℚ)) h hh).congr ?_
  intro x _
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hh
  change CardinalSpline.weight ((x i - ((h * ((k i : ℤ) : ℚ) : ℚ) : ℝ)) / (h : ℝ)) =
    CardinalSpline.weight (x i / (h : ℝ) - ((k i : ℤ) : ℝ))
  congr 1
  push_cast
  field_simp

/-- Every tensor weight itself has a finite rational box representation. -/
theorem tensorWeight_piecewise (B : RationalBox ι) (h : ℚ) (hh : 0 < h)
    (k : GridPoint B h) :
    RationalPiecewiseOn B.realSet (tensorWeight B h k) :=
  tensorWeight_piecewise_on B B h hh k

end

end CertificatePayoffs.GridWeights
