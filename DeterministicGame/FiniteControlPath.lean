module

public import DeterministicGame.FiniteControlClasses

/-! # A uniform affine bound along finite positive-probability paths -/

@[expose] public section

open Relation

namespace DeterministicGame.FiniteControl

noncomputable section

variable {S : Type*} [Fintype S] {A : S → Type*}
  (P : ∀ s, A s → S → ℝ)
  (ng : ∀ s a t, 0 ≤ P s a t) (mass : ∀ s a, ∑ t, P s a t = 1)

include ng mass in
/-- A positive support path controls the gap below any upper bound on a
one-step subsolution. The constants depend on the path but are independent
of the particular subsolution. -/
theorem policy_path_gap (a : ∀ s, A s) {s t : S} (path : PolicyReach P a s t) :
    ∃ c > (0:ℝ), ∃ L ≥ (0:ℝ), ∀ (W : S → ℝ) (M : ℝ),
      (∀ u, W u ≤ M) → (∀ u, W u ≤ 1 + ∑ v, P u (a u) v*W v) →
      c*(M-W t) ≤ M-W s+L := by
  classical
  induction path with
  | refl => exact ⟨1,zero_lt_one,0,le_rfl,fun W M _ _ ↦ by simp⟩
  | @tail u t _ edge ih =>
    obtain ⟨c,hc,L,hL,h⟩ := ih
    refine ⟨c*P u (a u) t,mul_pos hc edge,L+c,add_nonneg hL hc.le,fun W M upper sub ↦ ?_⟩
    have e : ∑ v, P u (a u) v*(M-W v) = M - ∑ v, P u (a u) v*W v := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul]
    have le := (Finset.single_le_sum (f := fun v ↦ P u (a u) v*(M-W v))
      (fun v _ ↦ mul_nonneg (ng u (a u) v) (sub_nonneg.2 (upper v))) (Finset.mem_univ t)).trans_eq e
    have one : P u (a u) t*(M-W t) ≤ M-W u+1 := by linarith only [le,sub u]
    have two := mul_le_mul_of_nonneg_left one hc.le
    linarith only [two,h W M upper sub]

open scoped Classical in
def cutCharge [DecidableEq S] (s : S) (a : A s) : ℝ :=
  ∑ t, P s a t*(if SameClass P s t then 0 else 1)


#print axioms policy_path_gap

end
end DeterministicGame.FiniteControl
