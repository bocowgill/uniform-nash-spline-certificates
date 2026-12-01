module

public import DeterministicGame.AuditScores
public import Mathlib.Logic.Equiv.Prod

/-! # Expectations under the two independent draws at an audit -/

@[expose] public section

open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

theorem mean_map {A B : Type} [Fintype A] [Fintype B] (p : PMF A) (g : A → B)
    (f : B → ℝ) : mean (p.map g) f = mean p (f ∘ g) := by
  classical
  have h (b : B) : ((p.map g) b).toReal = ∑ a, if b = g a then (p a).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases he : b = g a <;> simp [he]
    · intro a _
      by_cases he : b = g a <;> simp [he, p.apply_ne_top]
  simp only [mean, h, Finset.sum_mul, ite_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem mean_pure {A : Type} [Fintype A] (b : A) (f : A → ℝ) :
    mean (PMF.pure b) f = f b := by
  classical
  unfold mean
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ ha
    simp [PMF.pure_apply, ha]
  · simp

open scoped Classical in
private theorem mean_split {U A : Type} [Fintype U] [Fintype A]
    (q : PMF (U → A)) (μ : U → PMF A)
    (hq : ∀ x, q x = ∏ j, μ j (x j)) (i : U) (f : (U → A) → ℝ) :
    mean q f = ∑ w : {j : U // j ≠ i} → A,
      (∏ j : {j : U // j ≠ i}, (μ j (w j)).toReal) *
        mean (μ i) (fun b ↦ f ((Equiv.funSplitAt i A).symm (b, w))) := by
  classical
  let e := (Equiv.funSplitAt i A).symm
  simp only [mean]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change (q (e (b, w))).toReal * f (e (b, w)) =
    (∏ j : {j : U // j ≠ i}, (μ j (w j)).toReal) * ((μ i b).toReal * f (e (b,w)))
  rw [hq, ENNReal.toReal_prod, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hi : e (b,w) i = b := by simp [e]
  have hj (j : {j : U // j ≠ i}) : e (b,w) j = w j := by simp [e, j.property]
  rw [hi]
  simp only [hj]
  ring

open scoped Classical in
/-- Replacing one independent marginal by a pure action has exactly the
same expectation as overwriting that coordinate of the original draw. -/
theorem mean_update_pure {U A : Type} [Fintype U] [Fintype A]
    (p q : PMF (U → A)) (μ ν : U → PMF A)
    (hp : ∀ x, p x = ∏ j, μ j (x j))
    (hq : ∀ x, q x = ∏ j, ν j (x j)) (i : U) (b : A)
    (hi : ν i = PMF.pure b) (hother : ∀ j, j ≠ i → ν j = μ j)
    (f : (U → A) → ℝ) :
    mean q f = mean p (fun w ↦ f (Function.update w i b)) := by
  classical
  rw [mean_split q ν hq i, mean_split p μ hp i]
  apply Finset.sum_congr rfl
  intro w _
  have he (t : A) : Function.update ((Equiv.funSplitAt i A).symm (t,w)) i b =
      (Equiv.funSplitAt i A).symm (b,w) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  have hn (j : {j : U // j ≠ i}) : ν j = μ j := hother j j.property
  simp only [hi, hn, mean_pure, he, mean_const]

#print axioms mean_map
#print axioms mean_update_pure

end

end DeterministicGame.TransitionSimulation
