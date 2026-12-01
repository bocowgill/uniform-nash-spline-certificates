module

public import DeterministicGame.PolynomialSignCounts
public import DeterministicGame.PolynomialConditions
public import Mathlib.Algebra.Polynomial.Div

/-! # Polynomial specialization of positive-scaled remainder steps -/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace DeterministicGame.ParametricRemainder

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Eliminate the coefficient at `d + n` by scaling with the square of the
proposed leading coefficient of the divisor. -/
noncomputable def step (p q : R[X]) (d n : ℕ) : R[X] :=
  C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff (d+n)) * (q * X^n)

/-- Perform a fixed number of elimination steps using polynomial arithmetic. -/
noncomputable def scaledRemainder (p q : R[X]) (d : ℕ) : ℕ → R[X]
  | 0 => p
  | n+1 => scaledRemainder (step p q d n) q d n

theorem map_step (f : R →+* S) (p q : R[X]) (d n : ℕ) :
    (step p q d n).map f = step (p.map f) (q.map f) d n := by
  simp only [step, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_pow,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.coeff_map, map_mul]

/-- A coefficient specialization commutes with the entire fixed-degree
branch, including steps in which the coefficient being eliminated is zero. -/
theorem map_scaledRemainder (f : R →+* S) (p q : R[X]) (d n : ℕ) :
    (scaledRemainder p q d n).map f = scaledRemainder (p.map f) (q.map f) d n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [scaledRemainder, ih, map_step]

theorem coeff_step_eq_zero (p q : R[X]) (d n k : ℕ) (hk : d+n ≤ k)
    (hp : ∀ i > d+n, p.coeff i = 0) (hq : ∀ i > d, q.coeff i = 0) :
    (step p q d n).coeff k = 0 := by
  rcases hk.eq_or_lt with rfl | hlt
  · simp only [step, coeff_sub, coeff_C_mul, coeff_mul_X_pow]
    ring
  · have hn : n ≤ k := by omega
    have hd : d < k-n := by omega
    simp only [step, coeff_sub, coeff_C_mul, coeff_mul_X_pow', ite_eq_left hn, hp _ hlt,
      hq _ hd, mul_zero, sub_self]

/-- The number of iterations follows a uniform input degree bound. -/
theorem coeff_scaledRemainder_eq_zero (p q : R[X]) (d n : ℕ)
    (hp : ∀ i ≥ d+n, p.coeff i = 0) (hq : ∀ i > d, q.coeff i = 0) :
    ∀ k ≥ d, (scaledRemainder p q d n).coeff k = 0 := by
  induction n generalizing p with
  | zero => simpa only [scaledRemainder, Nat.add_zero] using hp
  | succ n ih =>
    exact ih (step p q d n) (fun i hi ↦
      coeff_step_eq_zero p q d n i hi (fun j hj ↦ hp j (by omega)) hq)

theorem scaledRemainder_decomposition (p q : R[X]) (d n : ℕ) :
    ∃ h : R[X], scaledRemainder p q d n = C ((q.coeff d ^ 2)^n) * p + q * h := by
  induction n generalizing p with
  | zero => exact ⟨0, by simp [scaledRemainder]⟩
  | succ n ih =>
    obtain ⟨h, hr⟩ := ih (step p q d n)
    refine ⟨h - C ((q.coeff d ^ 2)^n) * C (q.coeff d * p.coeff (d+n)) * X^n, ?_⟩
    rw [scaledRemainder, hr, step, pow_succ, map_mul]
    simp only [map_mul, map_pow]
    ring

/-- On a branch of actual divisor degree `d`, specialization supplies a
remainder strictly below that degree and a strictly positive scale. -/
theorem specialize_scaledRemainder {A : Type}
    (P Q : (MvPolynomial A ℝ)[X]) (x : A → ℝ) (d n : ℕ)
    (hp : ∀ i ≥ d+n, MvPolynomial.eval x (P.coeff i) = 0)
    (hq : ∀ i > d, MvPolynomial.eval x (Q.coeff i) = 0)
    (hTop : MvPolynomial.eval x (Q.coeff d) ≠ 0) :
    let p := P.map (MvPolynomial.eval x)
    let q := Q.map (MvPolynomial.eval x)
    let r := (scaledRemainder P Q d n).map (MvPolynomial.eval x)
    r.degree < d ∧ ∃ a : ℝ, 0 < a ∧ ∃ h : ℝ[X], r = C a * p + q * h := by
  intro p q r
  have er : r = scaledRemainder p q d n := map_scaledRemainder (MvPolynomial.eval x) P Q d n
  have hz : q.coeff d ≠ 0 := by simpa only [q, Polynomial.coeff_map] using hTop
  refine ⟨(degree_lt_iff_coeff_zero r d).2 ?_, (q.coeff d ^ 2)^n, pow_pos (sq_pos_of_ne_zero hz) n, ?_⟩
  · rw [er]
    exact coeff_scaledRemainder_eq_zero p q d n
      (fun i hi ↦ by simpa only [p, Polynomial.coeff_map] using hp i hi)
      (fun i hi ↦ by simpa only [q, Polynomial.coeff_map] using hq i hi)
  · rw [er]
    exact scaledRemainder_decomposition p q d n

#print axioms map_scaledRemainder
#print axioms specialize_scaledRemainder

end DeterministicGame.ParametricRemainder
