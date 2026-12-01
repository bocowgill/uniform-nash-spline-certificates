module

public import DeterministicGame.PolynomialProjection
public import DeterministicGame.RegionalCertificates

/-! # Unary real quantifier elimination and its game-theoretic consequences -/

@[expose] public section

open Polynomial Set
open scoped Polynomial

namespace DeterministicGame

namespace UnarySignSet

private theorem congr {A B : Set ℝ} (h : UnarySignSet A) (he : ∀ x, x ∈ A ↔ x ∈ B) :
    UnarySignSet B := by
  rwa [← Set.ext he]

private theorem finiteAll {A : Type} (s : Finset A) (R : A → Set ℝ)
    (hR : ∀ a ∈ s, UnarySignSet (R a)) :
    UnarySignSet {x | ∀ a ∈ s, x ∈ R a} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (positive 1).congr (fun x ↦ by simp)
  | @insert a s ha ih =>
    refine ((hR a (Finset.mem_insert_self _ _)).intersect
      (ih fun b hb ↦ hR b (Finset.mem_insert_of_mem hb))).congr ?_
    intro x
    simp

private theorem finiteExists {A : Type} (s : Finset A) (R : A → Set ℝ)
    (hR : ∀ a ∈ s, UnarySignSet (R a)) :
    UnarySignSet {x | ∃ a ∈ s, x ∈ R a} :=
  (finiteAll s (fun a ↦ (R a)ᶜ) (fun a ha ↦ (hR a ha).complement)).complement.congr
    (fun x ↦ by simp)

private theorem polynomialSign (p : ℝ[X]) (k : SignType) :
    UnarySignSet {x | SignType.sign (p.eval x) = k} := by
  cases k
  · refine ((positive p).complement.intersect (positive (-p)).complement).congr ?_
    -- The zero sign excludes both strict signs.
    intro x
    change (¬ 0 < p.eval x) ∧ (¬ 0 < (-p).eval x) ↔ SignType.sign (p.eval x) = 0
    rw [sign_eq_zero_iff, Polynomial.eval_neg, neg_pos, not_lt, not_lt]
    exact le_antisymm_iff.symm
  · exact (positive (-p)).congr (fun _ ↦ by simp [sign_eq_neg_one_iff])
  · exact (positive p).congr (fun (x : ℝ) ↦ (sign_eq_one_iff (a := p.eval x)).symm)

end UnarySignSet

/-- A single free real variable suffices for the discounted regularity proof.
The quantified blocks may contain arbitrarily many finite real coordinates. -/
theorem unaryPolynomialElimination : UnaryPolynomialElimination := by
  classical
  intro T hT
  obtain ⟨tests, agree⟩ := signDetermined_of_polynomialCondition hT
  let p (j : tests) : ℝ[X] := MvPolynomial.uniqueAlgEquiv ℝ Unit j
  have he (j : tests) (t : ℝ) :
      (p j).eval t = MvPolynomial.eval (fun _ : Unit ↦ t) j := by
    exact MvPolynomial.eval₂_const_uniqueAlgEquiv
  let profile (t : ℝ) (j : tests) := SignType.sign ((p j).eval t)
  let good := (Finset.univ : Finset (tests → SignType)).filter (fun a ↦ ∃ x ∈ T, profile x = a)
  refine (UnarySignSet.finiteExists good (fun a ↦ {x | ∀ j, profile x j = a j})
    (fun a _ ↦ (UnarySignSet.finiteAll (Finset.univ : Finset tests)
      (fun j ↦ {x | profile x j = a j}) (fun j _ ↦ UnarySignSet.polynomialSign (p j) (a j))).congr
        (fun x ↦ by simp))).congr ?_
  intro x
  change (∃ a ∈ good, ∀ j, profile x j = a j) ↔ x ∈ T
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨y, hy, hey⟩ := (Finset.mem_filter.1 ha).2
    refine (agree (fun _ ↦ x) (fun _ ↦ y) (fun f hf ↦ ?_)).2 hy
    have h := (hx ⟨f, hf⟩).trans (congrFun hey ⟨f, hf⟩).symm
    simpa only [profile, he] using h
  · intro hx
    exact ⟨profile x, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩, fun _ ↦ rfl⟩

/-- The deterministic reduction follows from positive robust certificates for the
nominal games without a uniform equilibrium payoff. -/
theorem fullReduction_of_robust_certificates
    (certificates : ∀ (I S : Type) [Fintype I] [Fintype S] (G : StochasticGame.Game I S),
      RegionalOccupation.RobustCertificateExistence G) : FullReduction :=
  RegionalOccupation.fullReduction_of_elimination_and_robust_certificates
    unaryPolynomialElimination certificates

#print axioms unaryPolynomialElimination
#print axioms fullReduction_of_robust_certificates

end DeterministicGame
