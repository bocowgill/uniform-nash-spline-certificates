module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A finite catalog for uniformly bounded transition rows -/

@[expose] public section

open Set

namespace DeterministicGame

section

variable {A : Type*} [Fintype A]

/-- Coordinate bounds on a finite real probability row. -/
def rowBox (lo hi : A → ℝ) : Set (A → ℝ) :=
  {x | (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ (∑ i, x i) = 1}

private theorem rowBox_convex (lo hi : A → ℝ) : Convex ℝ (rowBox lo hi) := by
  intro x hx y hy a b ha hb hab
  have hx' : (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ (∑ i, x i) = 1 := hx
  have hy' : (∀ i, lo i ≤ y i ∧ y i ≤ hi i) ∧ (∑ i, y i) = 1 := hy
  constructor
  · intro i
    change lo i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ hi i
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left (hx'.1 i).1 ha,
        mul_le_mul_of_nonneg_left (hy'.1 i).1 hb, congrArg (· * lo i) hab]
    · nlinarith only [mul_le_mul_of_nonneg_left (hx'.1 i).2 ha,
        mul_le_mul_of_nonneg_left (hy'.1 i).2 hb, congrArg (· * hi i) hab]
  · change ∑ i, (a * x i + b * y i) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx'.2, hy'.2, mul_one]
    exact hab

theorem rowBox_compact (lo hi : A → ℝ) : IsCompact (rowBox lo hi) := by
  have hp : IsCompact (Set.pi Set.univ fun i ↦ Set.Icc (lo i) (hi i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hc : IsClosed {x : A → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)) continuous_const
  have he : rowBox lo hi =
      (Set.pi Set.univ fun i ↦ Set.Icc (lo i) (hi i)) ∩ {x : A → ℝ | ∑ i, x i = 1} := by
    ext x
    simp [rowBox, Pi.le_def, forall_and]
  rw [he]
  exact hp.inter_right hc

/-- An extreme row cannot have two coordinates strictly between their bounds. -/
private theorem extreme_one_slack (lo hi : A → ℝ) {x : A → ℝ}
    (hx : x ∈ (rowBox lo hi).extremePoints ℝ)
    {i j : A} (hi₁ : lo i < x i ∧ x i < hi i)
    (hj₁ : lo j < x j ∧ x j < hi j) : i = j := by
  classical
  by_contra hne
  let δ := min (min (x i - lo i) (hi i - x i)) (min (x j - lo j) (hi j - x j))
  have hp : 0 < δ := by
    exact lt_min (lt_min (sub_pos.mpr hi₁.1) (sub_pos.mpr hi₁.2))
      (lt_min (sub_pos.mpr hj₁.1) (sub_pos.mpr hj₁.2))
  have h₁ : δ ≤ x i - lo i := (min_le_left ..).trans (min_le_left ..)
  have h₂ : δ ≤ hi i - x i := (min_le_left ..).trans (min_le_right ..)
  have h₃ : δ ≤ x j - lo j := (min_le_right ..).trans (min_le_left ..)
  have h₄ : δ ≤ hi j - x j := (min_le_right ..).trans (min_le_right ..)
  let v : A → ℝ := fun k ↦ (if k = i then δ else 0) - (if k = j then δ else 0)
  have hv : ∑ k, v k = 0 := by simp [v, Finset.sum_sub_distrib]
  have base : (∀ k, lo k ≤ x k ∧ x k ≤ hi k) ∧ (∑ k, x k) = 1 :=
    (show x ∈ rowBox lo hi from extremePoints_subset hx)
  have interval (k : A) : (lo k ≤ x k + v k ∧ x k + v k ≤ hi k) ∧
      (lo k ≤ x k - v k ∧ x k - v k ≤ hi k) := by
    by_cases hk : k = i
    · subst k
      simp [v, hne]
      constructor <;> constructor <;> linarith only [hi₁.1, hi₁.2, h₁, h₂, hp]
    by_cases hk' : k = j
    · subst k
      simp [v, hk]
      constructor <;> constructor <;> linarith only [hj₁.1, hj₁.2, h₃, h₄, hp]
    · simp only [v, ite_eq_right hk, ite_eq_right hk', sub_self, add_zero, sub_zero]
      exact ⟨base.1 k, base.1 k⟩
  have hplus : x + v ∈ rowBox lo hi := by
    refine ⟨fun k ↦ (interval k).1, ?_⟩
    change ∑ k, (x k + v k) = 1
    rw [Finset.sum_add_distrib, base.2, hv, add_zero]
  have hminus : x - v ∈ rowBox lo hi := by
    refine ⟨fun k ↦ (interval k).2, ?_⟩
    change ∑ k, (x k - v k) = 1
    rw [Finset.sum_sub_distrib, base.2, hv, sub_zero]
  have hseg : x ∈ openSegment ℝ (x + v) (x - v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext k
    change (1/2 : ℝ) * (x k + v k) + (1/2 : ℝ) * (x k - v k) = x k
    ring
  have he := (mem_extremePoints_iff_left.mp hx).2 (x + v) hplus (x - v) hminus hseg
  have hk := congrFun he i
  change x i + v i = x i at hk
  simp [v, hne] at hk
  linarith only [hk, hp]

/-- The intersection of a finite coordinate box with the row-sum hyperplane is
the convex hull of a finite set of admissible rows. -/
theorem rowBox_finite_catalog (lo hi : A → ℝ) :
    ∃ V : Set (A → ℝ), V.Finite ∧ V ⊆ rowBox lo hi ∧ convexHull ℝ V = rowBox lo hi := by
  classical
  let V := (rowBox lo hi).extremePoints ℝ
  let tag (x : A → ℝ) (i : A) : Fin 3 :=
    if x i = lo i then 0 else if x i = hi i then 1 else 2
  have endpoints (x : A → ℝ) (h : x ∈ V) (i : A) :
      tag x i ≠ 2 ∨ (lo i < x i ∧ x i < hi i) := by
    have bound : (∀ k, lo k ≤ x k ∧ x k ≤ hi k) ∧ (∑ k, x k) = 1 :=
      (show x ∈ rowBox lo hi from extremePoints_subset h)
    by_cases hL : x i = lo i
    · left
      simp [tag, hL]
    by_cases hU : x i = hi i
    · left
      simp [tag, ite_eq_right hL, ite_eq_left hU]
    · exact Or.inr ⟨lt_of_le_of_ne (bound.1 i).1 (Ne.symm hL), lt_of_le_of_ne (bound.1 i).2 hU⟩
  have eq_tag {x y : A → ℝ} {i : A} (he : tag x i = tag y i) (hn : tag x i ≠ 2) :
      x i = y i := by
    by_cases hx : x i = lo i <;> by_cases hy : y i = lo i <;>
      by_cases hx' : x i = hi i <;> by_cases hy' : y i = hi i <;>
      simp_all [tag]
  have inj : Set.InjOn tag V := by
    intro x hx y hy he
    by_contra hxy
    have hn : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact hxy (funext hall)
    obtain ⟨i, hi'⟩ := hn
    have hiTag : tag x i = 2 := Classical.byContradiction
      (fun ht ↦ hi' (eq_tag (congrFun he i) ht))
    have hin := (endpoints x hx i).resolve_left (not_ne_iff.mpr hiTag)
    have others (j : A) (hj : j ≠ i) : x j = y j := by
      apply eq_tag (congrFun he j)
      intro ht
      exact hj (extreme_one_slack lo hi hx
        ((endpoints x hx j).resolve_left (not_ne_iff.mpr ht)) hin)
    have hsx : (∑ j, x j) = 1 := (extremePoints_subset hx : x ∈ rowBox lo hi).2
    have hsy : (∑ j, y j) = 1 := (extremePoints_subset hy : y ∈ rowBox lo hi).2
    have hsum : ∑ j ∈ Finset.univ.erase i, x j = ∑ j ∈ Finset.univ.erase i, y j :=
      Finset.sum_congr rfl fun j hj ↦ others j (Finset.mem_erase.mp hj).1
    have h₁ := Finset.sum_erase_add Finset.univ x (Finset.mem_univ i)
    have h₂ := Finset.sum_erase_add Finset.univ y (Finset.mem_univ i)
    exact hi' (by linarith only [hsx, hsy, hsum, h₁, h₂])
  have hfin : V.Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  refine ⟨V, hfin, extremePoints_subset, ?_⟩
  rw [← (hfin.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints (rowBox_compact lo hi) (rowBox_convex lo hi)

/-- The catalog admits exact mixture weights for each admissible row. -/
theorem rowBox_finite_mixture (lo hi : A → ℝ) :
    ∃ V : Finset (A → ℝ), (∀ x ∈ V, x ∈ rowBox lo hi) ∧
      ∀ x ∈ rowBox lo hi, ∃ w : (A → ℝ) → ℝ,
        (∀ y ∈ V, 0 ≤ w y) ∧ (∑ y ∈ V, w y) = 1 ∧
          ∀ i, (∑ y ∈ V, w y * y i) = x i := by
  classical
  obtain ⟨V, hv, hsub, hconv⟩ := rowBox_finite_catalog lo hi
  refine ⟨hv.toFinset, fun x hx ↦ hsub (hv.mem_toFinset.mp hx), ?_⟩
  intro x hx
  have hmem : x ∈ convexHull ℝ (hv.toFinset : Set (A → ℝ)) := by
    rwa [hv.coe_toFinset, hconv]
  obtain ⟨w, hw, hsum, hvec⟩ := Finset.mem_convexHull'.mp hmem
  refine ⟨w, hw, hsum, fun i ↦ ?_⟩
  simpa [Finset.sum_apply] using congrFun hvec i

#print axioms rowBox_finite_mixture

#print axioms rowBox_finite_catalog

end

end DeterministicGame
