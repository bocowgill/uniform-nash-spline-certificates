module

public import DeterministicGame.PolynomialRootWitness
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Recovering root sign counts from Tarski queries -/

@[expose] public section

open scoped Polynomial

namespace DeterministicGame

/-- Coefficients of the indicator polynomial for one of the three signs. -/
noncomputable def signIndicatorCoefficient (s : SignType) (e : Fin 3) : ℝ :=
  match s with
  | .zero => if e = 0 then 1 else if e = 1 then 0 else -1
  | .neg => if e = 0 then 0 else if e = 1 then -(1/2) else 1/2
  | .pos => if e = 0 then 0 else if e = 1 then 1/2 else 1/2

theorem signIndicator_eq_sum (s t : SignType) :
    (if t = s then 1 else 0 : ℝ) =
      ∑ e : Fin 3, signIndicatorCoefficient s e * (t : ℝ) ^ (e : ℕ) := by
  have h₀ : (2 : Fin 3) ≠ 0 := by decide
  have h₁ : (2 : Fin 3) ≠ 1 := by decide
  have hs : (0 : SignType) ≠ -1 := by decide
  cases s <;> cases t <;> norm_num [Fin.sum_univ_three, signIndicatorCoefficient,
    SignType.cast, h₀, h₁, hs]

/-- The signed sum over a finite root set, counted without multiplicity. -/
noncomputable def tarskiQuery (roots : Finset ℝ) (p : ℝ[X]) : ℝ :=
  ∑ x ∈ roots, (SignType.sign (p.eval x) : ℝ)

open scoped Classical in
/-- Finite sign determination reduces to queries of products whose factors
have exponents zero, one, or two. -/
theorem signCount_eq_tarskiQueries {J : Type} [Fintype J] (roots : Finset ℝ)
    (P : J → ℝ[X]) (want : J → SignType) :
    ((roots.filter (fun x ↦ ∀ j, SignType.sign ((P j).eval x) = want j)).card : ℝ) =
      ∑ e : J → Fin 3, (∏ j, signIndicatorCoefficient (want j) (e j)) *
        tarskiQuery roots (∏ j, P j ^ (e j : ℕ)) := by
  classical
  let signed : ℝ →*₀ ℝ := SignType.castHom.comp signHom
  have hprod (x : ℝ) (e : J → Fin 3) :
      signed ((∏ j, P j ^ (e j : ℕ)).eval x) =
        ∏ j, signed ((P j).eval x) ^ (e j : ℕ) := by
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, map_prod, map_pow]
  have hx (x : ℝ) : (if ∀ j, SignType.sign ((P j).eval x) = want j then 1 else 0 : ℝ) =
      ∑ e : J → Fin 3, (∏ j, signIndicatorCoefficient (want j) (e j)) *
        signed ((∏ j, P j ^ (e j : ℕ)).eval x) := by
    rw [← Fintype.prod_boole]
    simp only [signIndicator_eq_sum, Fintype.prod_sum, Finset.prod_mul_distrib, hprod]
    rfl
  rw [← Finset.sum_boole]
  simp only [tarskiQuery, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ ↦ hx x)

open scoped Classical in
/-- Equality of the finite table of Tarski queries preserves existence of
every specified sign vector, even when the two root sets are different. -/
theorem exists_signWitness_iff_of_queries_eq {J : Type} [Fintype J]
    (roots₁ roots₂ : Finset ℝ) (P Q : J → ℝ[X]) (want : J → SignType)
    (queries : ∀ e : J → Fin 3,
      tarskiQuery roots₁ (∏ j, P j ^ (e j : ℕ)) =
      tarskiQuery roots₂ (∏ j, Q j ^ (e j : ℕ))) :
    (∃ x ∈ roots₁, ∀ j, SignType.sign ((P j).eval x) = want j) ↔
    (∃ x ∈ roots₂, ∀ j, SignType.sign ((Q j).eval x) = want j) := by
  classical
  let A := roots₁.filter (fun x ↦ ∀ j, SignType.sign ((P j).eval x) = want j)
  let B := roots₂.filter (fun x ↦ ∀ j, SignType.sign ((Q j).eval x) = want j)
  have h : (A.card : ℝ) = (B.card : ℝ) := by
    rw [show (A.card : ℝ) = _ from signCount_eq_tarskiQueries roots₁ P want,
      show (B.card : ℝ) = _ from signCount_eq_tarskiQueries roots₂ Q want]
    simp only [queries]
  have h' : A.card = B.card := by exact_mod_cast h
  simpa only [Finset.card_pos, Finset.Nonempty, A, B, Finset.mem_filter, exists_prop,
    and_assoc] using (show 0 < A.card ↔ 0 < B.card by rw [h'])


#print axioms signCount_eq_tarskiQueries
#print axioms exists_signWitness_iff_of_queries_eq

end DeterministicGame
