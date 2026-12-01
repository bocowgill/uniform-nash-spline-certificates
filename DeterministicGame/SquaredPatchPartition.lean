module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth local weights with controlled square roots -/

@[expose] public section

open Set Metric
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- A compact price set admits a finite partition by squares of globally
smooth functions. The support of each square lies in its patch. -/
structure SquaredPatchPartition (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (radius : ℝ) where
  Index : Type
  finiteIndex : Fintype Index
  center : Index → E
  weightRoot : Index → E → ℝ
  smooth : ∀ j, ContDiff ℝ 2 (weightRoot j)
  partition : ∀ x ∈ Q, ∑ j, weightRoot j x ^ 2 = 1
  localSupport : ∀ j x, weightRoot j x ≠ 0 → dist x (center j) < radius

theorem exists_squaredPatchPartition
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQ : IsCompact Q) {radius : ℝ} (hr : 0 < radius) :
    Nonempty (SquaredPatchPartition E Q radius) := by
  classical
  obtain ⟨cover, hc⟩ := hQ.elim_finite_subcover (fun c : E ↦ ball c (radius/2))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.2 ⟨x, mem_ball_self (by positivity)⟩)
  let b (j : cover) : ContDiffBump (j : E) := ⟨radius/2, radius, by positivity, by linarith⟩
  let fixZero : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let T (x : E) : ℝ := ∑ j : cover, b j x ^ 2
  let D (x : E) : ℝ := T x + fixZero (T x)
  have hT : ∀ x, 0 ≤ T x := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD (x : E) : 0 < D x := by
    rcases (hT x).eq_or_lt with hz | hp
    · have hf : fixZero (T x) = 1 :=
        fixZero.one_of_mem_closedBall (by rw [← hz]; simp [fixZero])
      change 0 < T x + fixZero (T x)
      rw [hf, ← hz]
      norm_num
    · exact add_pos_of_pos_of_nonneg hp fixZero.nonneg
  have Tdiff : ContDiff ℝ 2 T := by
    simpa only [Finset.sum_apply] using
      (ContDiff.sum (s := Finset.univ) (f := fun j : cover ↦ fun x ↦ b j x ^ 2)
        fun j _ ↦ (b j).contDiff.pow 2 : ContDiff ℝ 2 _)
  have Ddiff : ContDiff ℝ 2 D := Tdiff.add (fixZero.contDiff.comp Tdiff)
  refine ⟨⟨cover, inferInstance, Subtype.val, fun j x ↦ b j x / √(D x),
    fun j ↦ (b j).contDiff.div (Ddiff.sqrt fun x ↦ (hD x).ne')
      (fun x ↦ (Real.sqrt_pos.2 (hD x)).ne'), ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc hx)
    obtain ⟨hjc, hxj⟩ := mem_iUnion.1 hj
    have hb : b ⟨j,hjc⟩ x = 1 := (b ⟨j,hjc⟩).one_of_mem_closedBall
      (ball_subset_closedBall hxj)
    have hTx : 1 ≤ T x := by
      change 1 ≤ ∑ k : cover, b k x ^ 2
      calc
        1 = b ⟨j,hjc⟩ x ^ 2 := by rw [hb]; norm_num
        _ ≤ _ := Finset.single_le_sum (f := fun k : cover ↦ b k x ^ 2)
          (fun k _ ↦ sq_nonneg (b k x)) (Finset.mem_univ (⟨j,hjc⟩ : cover))
    have hz : fixZero (T x) = 0 := by
      by_contra hn
      have hs : T x ∈ Function.support fixZero := hn
      rw [fixZero.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hT x)] at hs
      change T x < 1 / 2 at hs
      linarith
    change ∑ k : cover, (b k x / √(D x)) ^ 2 = 1
    simp_rw [div_pow, Real.sq_sqrt (hD x).le]
    rw [← Finset.sum_div]
    change T x / (T x + fixZero (T x)) = 1
    rw [hz, add_zero, div_self (by linarith)]
  · intro j x hn
    have hb : x ∈ Function.support (b j) := by
      intro he
      exact hn (by rw [show b j x = 0 from he, zero_div])
    rwa [(b j).support_eq] at hb

#print axioms exists_squaredPatchPartition

end
end DeterministicGame.RegionalOccupation
