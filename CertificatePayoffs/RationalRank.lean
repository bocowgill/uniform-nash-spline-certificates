module

public import DeterministicGame.NominalPatchRank
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Rational rounding of finite patch ranks -/

@[expose] public section

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- Downward rounding preserves equality throughout each class of states. -/
def roundedRank (x : ℝ) : ℚ := (⌊8 * x⌋ : ℚ) / 8

theorem roundedRank_error (x : ℝ) :
    (roundedRank x : ℝ) ≤ x ∧ x ≤ (roundedRank x : ℝ) + 1/8 := by
  have hl := Int.floor_le (8 * x)
  have hu := Int.lt_floor_add_one (8 * x)
  simp only [roundedRank, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

theorem roundedRank_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ roundedRank x := by
  have h : 0 ≤ ⌊8 * x⌋ := Int.floor_nonneg.mpr (by positivity)
  exact div_nonneg (Int.cast_nonneg h) (by norm_num)

/-- A unit rank drift across classes remains at least seven eighths of a
unit after rounding, and moves within a class pay no rounding loss. -/
theorem roundedRank_preserves_drift {S : Type*} [Fintype S]
    (p rank jump : S → ℝ) (source : ℝ)
    (hp : ∀ t, 0 ≤ p t) (mass : ∑ t, p t = 1)
    (binary : ∀ t, jump t = 0 ∨ jump t = 1)
    (same : ∀ t, jump t = 0 → rank t = source)
    (drift : (∑ t, p t * jump t) + (∑ t, p t * rank t) ≤ source) :
    (7/8:ℝ) * (∑ t, p t * jump t) + (∑ t, p t * (roundedRank (rank t) : ℝ)) ≤
      (roundedRank source : ℝ) := by
  let d := (roundedRank source : ℝ) - source
  have each (t : S) :
      (roundedRank (rank t) : ℝ) ≤ rank t + d + jump t/8 := by
    rcases binary t with z | o
    · rw [same t z, z]
      dsimp only [d]
      ring_nf
      exact le_rfl
    · dsimp only [d]
      rw [o]
      linarith only [(roundedRank_error (rank t)).1, (roundedRank_error source).2]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ mul_le_mul_of_nonneg_left
    (each t) (hp t))
  have eq : (∑ t, p t * (rank t + d + jump t/8)) =
      (∑ t, p t * rank t) + d + (∑ t, p t * jump t)/8 := by
    have constant : (∑ t, p t * d) = d := by rw [← Finset.sum_mul, mass, one_mul]
    have cut : (∑ t, p t * (jump t/8)) = (∑ t, p t * jump t)/8 := by
      simp only [← mul_div_assoc, Finset.sum_div]
    simp only [mul_add, Finset.sum_add_distrib, constant, cut]
  rw [eq] at hsum
  dsimp only [d] at hsum
  linarith only [hsum, drift]

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.roundedRank_preserves_drift
