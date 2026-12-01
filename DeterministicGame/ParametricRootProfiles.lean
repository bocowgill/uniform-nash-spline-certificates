module

public import DeterministicGame.ParametricSturmChain

/-! # Finite tests for sign profiles on a parameter-dependent root set -/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace DeterministicGame.ParametricRemainder

/-- Specialize the coefficients while leaving the univariate indeterminate. -/
noncomputable def specializeAt {A : Type} (x : A → ℝ) (p : (MvPolynomial A ℝ)[X]) : ℝ[X] :=
  p.map (MvPolynomial.eval x)

open scoped Classical in
/-- A uniform finite collection controls all finite sign vectors on the
distinct roots of the specialized carrier. -/
theorem rootProfiles_determined (sound : ScalarSturmTarski)
    {A J : Type} [Fintype J] (C : (MvPolynomial A ℝ)[X]) (P : J → (MvPolynomial A ℝ)[X]) :
    ∃ tests : Finset (MvPolynomial A ℝ), ∀ (x y : A → ℝ),
      specializeAt x C ≠ 0 → specializeAt y C ≠ 0 →
      (∀ f ∈ tests, SignType.sign (MvPolynomial.eval x f) = SignType.sign (MvPolynomial.eval y f)) →
      ∀ want : J → SignType,
        (∃ t, (specializeAt x C).IsRoot t ∧
          ∀ j, SignType.sign ((specializeAt x (P j)).eval t) = want j) ↔
        (∃ t, (specializeAt y C).IsRoot t ∧
          ∀ j, SignType.sign ((specializeAt y (P j)).eval t) = want j) := by
  classical
  choose tests ht using fun e : J → Fin 3 ↦
    query_determined_by_finite_tests sound C (∏ j, P j ^ (e j : ℕ))
  refine ⟨Finset.univ.biUnion tests, ?_⟩
  intro x y hx hy agree want
  have hr := exists_signWitness_iff_of_queries_eq
    (specializeAt x C).roots.toFinset (specializeAt y C).roots.toFinset
    (fun j ↦ specializeAt x (P j)) (fun j ↦ specializeAt y (P j)) want (fun e ↦ by
      simpa only [specializeAt, Polynomial.map_prod, Polynomial.map_pow] using
        ht e x y hx hy (fun f hf ↦ agree f (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, hf⟩)))
  simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hx, Polynomial.mem_roots hy] using hr

#print axioms rootProfiles_determined

end DeterministicGame.ParametricRemainder
