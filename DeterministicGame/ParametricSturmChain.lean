module

public import DeterministicGame.ParametricRemainder
public import Mathlib.Data.List.Destutter

/-! # Finite sign tests for symbolic signed remainder chains -/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace DeterministicGame.ParametricRemainder

/-- Coefficients up through the chosen bound determine the two leading signs. -/
noncomputable def tailSigns (p : ℝ[X]) : SignType × SignType :=
  (((-1 : SignType) ^ p.natDegree) * SignType.sign p.leadingCoeff,
    SignType.sign p.leadingCoeff)

theorem same_degree_and_signs {p q : ℝ[X]} {B : ℕ}
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B)
    (agree : ∀ i ≤ B, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    (p = 0 ↔ q = 0) ∧ p.natDegree = q.natDegree ∧ tailSigns p = tailSigns q := by
  have hz (i : ℕ) : p.coeff i = 0 ↔ q.coeff i = 0 := by
    by_cases hi : i ≤ B
    · calc
        p.coeff i = 0 ↔ SignType.sign (p.coeff i) = 0 := sign_eq_zero_iff.symm
        _ ↔ SignType.sign (q.coeff i) = 0 := by rw [agree i hi]
        _ ↔ q.coeff i = 0 := sign_eq_zero_iff
    · have ht := lt_of_not_ge hi
      rw [(natDegree_le_iff_coeff_eq_zero.1 hp) i ht,
        (natDegree_le_iff_coeff_eq_zero.1 hq) i ht]
  have he : p.natDegree = q.natDegree := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.2 (fun i hi ↦ (hz i).2 (coeff_eq_zero_of_natDegree_lt hi))
    · exact natDegree_le_iff_coeff_eq_zero.2 (fun i hi ↦ (hz i).1 (coeff_eq_zero_of_natDegree_lt hi))
  refine ⟨⟨fun h ↦ Polynomial.ext (fun i ↦ (hz i).1 (by simp [h])),
      fun h ↦ Polynomial.ext (fun i ↦ (hz i).2 (by simp [h]))⟩, he, ?_⟩
  have hlead := agree p.natDegree hp
  rw [coeff_natDegree, he, coeff_natDegree] at hlead
  simp only [tailSigns, he, hlead]

open scoped Classical in
/-- Signs at the two tails of a signed pseudo-remainder chain. A zero
second entry terminates the chain before it adds any further signs. -/
noncomputable def chainSigns (B : ℕ) : ℕ → ℝ[X] → ℝ[X] → List (SignType × SignType)
  | 0, p, _ => [tailSigns p]
  | n+1, p, q =>
      if q = 0 then [tailSigns p] else
        tailSigns p :: chainSigns B n q
          (-scaledRemainder p q q.natDegree (B+1-q.natDegree))

open scoped Classical in
/-- Include the coefficients of the current inputs and of all branches
obtained by choosing a possible specialized degree for the second input. -/
noncomputable def chainTests {A : Type} (B : ℕ) :
    ℕ → (MvPolynomial A ℝ)[X] → (MvPolynomial A ℝ)[X] → Finset (MvPolynomial A ℝ)
  | 0, P, _ => (Finset.range (B+1)).image P.coeff
  | n+1, P, Q =>
      ((Finset.range (B+1)).image P.coeff ∪ (Finset.range (B+1)).image Q.coeff) ∪
        (Finset.range (B+1)).biUnion
          (fun d ↦ chainTests B n Q (-scaledRemainder P Q d (B+1-d)))

open scoped Classical in
private theorem next_degree_le (B : ℕ) {p q : ℝ[X]}
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B) :
    (-scaledRemainder p q q.natDegree (B+1-q.natDegree)).natDegree ≤ B := by
  rw [natDegree_neg]
  apply natDegree_le_iff_coeff_eq_zero.2
  intro k hk
  have he : q.natDegree + (B+1-q.natDegree) = B+1 := by omega
  exact coeff_scaledRemainder_eq_zero p q _ _
    (fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega))
    (fun i hi ↦ coeff_eq_zero_of_natDegree_lt hi) k (by omega)

/-- At arbitrary real parameter points, finitely many polynomial sign tests
determine the sign vectors of a signed remainder chain with a common bound. -/
theorem chainSigns_eq_of_tests {A : Type} (B fuel : ℕ)
    (P Q : (MvPolynomial A ℝ)[X]) (x y : A → ℝ)
    (hp : ∀ z ∈ ({x,y} : Set (A → ℝ)), (P.map (MvPolynomial.eval z)).natDegree ≤ B)
    (hq : ∀ z ∈ ({x,y} : Set (A → ℝ)), (Q.map (MvPolynomial.eval z)).natDegree ≤ B)
    (agree : ∀ f ∈ chainTests B fuel P Q,
      SignType.sign (MvPolynomial.eval x f) = SignType.sign (MvPolynomial.eval y f)) :
    chainSigns B fuel (P.map (MvPolynomial.eval x)) (Q.map (MvPolynomial.eval x)) =
      chainSigns B fuel (P.map (MvPolynomial.eval y)) (Q.map (MvPolynomial.eval y)) := by
  classical
  induction fuel generalizing P Q with
  | zero =>
    have h := same_degree_and_signs (hp x (by simp)) (hp y (by simp)) (fun i hi ↦ by
      simp only [Polynomial.coeff_map]
      exact agree _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩))
    exact congrArg (fun s ↦ [s]) h.2.2
  | succ n ih =>
    have hP (i : ℕ) (hi : i ≤ B) : P.coeff i ∈ (Finset.range (B+1)).image P.coeff :=
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    have hQ (i : ℕ) (hi : i ≤ B) : Q.coeff i ∈ (Finset.range (B+1)).image Q.coeff :=
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    have hpt := same_degree_and_signs (hp x (by simp)) (hp y (by simp)) (fun i hi ↦ by
      simp only [Polynomial.coeff_map]
      exact agree _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hP i hi))))
    have hqt := same_degree_and_signs (hq x (by simp)) (hq y (by simp)) (fun i hi ↦ by
      simp only [Polynomial.coeff_map]
      exact agree _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hQ i hi))))
    by_cases hz : Q.map (MvPolynomial.eval x) = 0
    · simp only [chainSigns, ite_eq_left hz, ite_eq_left (hqt.1.1 hz), hpt.2.2]
    · simp only [chainSigns, ite_eq_right hz, ite_eq_right (mt hqt.1.2 hz), hpt.2.2]
      congr 1
      let d := (Q.map (MvPolynomial.eval x)).natDegree
      let R := -scaledRemainder P Q d (B+1-d)
      have hd : d ≤ B := hq x (by simp)
      have hmem : d ∈ Finset.range (B+1) := Finset.mem_range.2 (by omega)
      have hd' : ∀ z ∈ ({x,y} : Set (A → ℝ)), (Q.map (MvPolynomial.eval z)).natDegree = d := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · rfl
        · exact hqt.2.1.symm
      have hspec (z : A → ℝ) (hz : z ∈ ({x,y} : Set (A → ℝ))) :
          R.map (MvPolynomial.eval z) = -scaledRemainder (P.map (MvPolynomial.eval z))
            (Q.map (MvPolynomial.eval z)) (Q.map (MvPolynomial.eval z)).natDegree
            (B+1-(Q.map (MvPolynomial.eval z)).natDegree) := by
        simp only [R, Polynomial.map_neg, map_scaledRemainder, hd' z hz]
      have hb (z : A → ℝ) (hz : z ∈ ({x,y} : Set (A → ℝ))) : (R.map (MvPolynomial.eval z)).natDegree ≤ B := by
        rw [hspec z hz]
        exact next_degree_le B (hp z hz) (hq z hz)
      rw [← hspec x (by simp), ← hspec y (by simp)]
      exact ih Q R hq hb (fun f hf ↦ agree f (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨d, hmem, hf⟩)))

/-- Count changes between successive nonzero signs. -/
def variation (sgns : List SignType) : ℕ :=
  ((sgns.filter (· ≠ 0)).destutter (· ≠ ·)).length - 1

/-- The scalar Sturm–Tarski identity needed by the parameter argument, for
the specific positively scaled chain used here. -/
def ScalarSturmTarski : Prop :=
  ∀ (p q : ℝ[X]) (B : ℕ), p ≠ 0 →
    p.natDegree ≤ B → (p.derivative * q).natDegree ≤ B →
    let signs := chainSigns B (B+2) p (p.derivative * q)
    tarskiQuery p.roots.toFinset q =
      (variation (signs.map Prod.fst) : ℝ) - (variation (signs.map Prod.snd) : ℝ)

open scoped Classical in
/-- The finite symbolic sign tests determine the query under the scalar
Sturm–Tarski identity. The test set is chosen before either parameter
value, and each specialization can have its own degrees at intermediate steps. -/
theorem query_determined_by_finite_tests (sound : ScalarSturmTarski) {A : Type}
    (P Q : (MvPolynomial A ℝ)[X]) :
    ∃ tests : Finset (MvPolynomial A ℝ), ∀ (x y : A → ℝ),
      (P.map (MvPolynomial.eval x)) ≠ 0 → (P.map (MvPolynomial.eval y)) ≠ 0 →
      (∀ f ∈ tests, SignType.sign (MvPolynomial.eval x f) = SignType.sign (MvPolynomial.eval y f)) →
      tarskiQuery (P.map (MvPolynomial.eval x)).roots.toFinset (Q.map (MvPolynomial.eval x)) =
        tarskiQuery (P.map (MvPolynomial.eval y)).roots.toFinset (Q.map (MvPolynomial.eval y)) := by
  classical
  let D := P.derivative * Q
  let B := max P.natDegree D.natDegree
  refine ⟨chainTests B (B+2) P D, ?_⟩
  intro x y hx hy agree
  have spec (z : A → ℝ) : D.map (MvPolynomial.eval z) =
      (P.map (MvPolynomial.eval z)).derivative * (Q.map (MvPolynomial.eval z)) := by
    simp only [D, Polynomial.map_mul, Polynomial.derivative_map]
  have hp (z : A → ℝ) : (P.map (MvPolynomial.eval z)).natDegree ≤ B :=
    natDegree_map_le.trans (le_max_left _ _)
  have hD (z : A → ℝ) : (D.map (MvPolynomial.eval z)).natDegree ≤ B :=
    natDegree_map_le.trans (le_max_right _ _)
  have hc := chainSigns_eq_of_tests B (B+2) P D x y
    (fun z _ ↦ hp z) (fun z _ ↦ hD z) agree
  rw [spec x, spec y] at hc
  rw [sound _ _ B hx (hp x) (spec x ▸ hD x), sound _ _ B hy (hp y) (spec y ▸ hD y), hc]


/-- A nonzero second polynomial gives the signed recurrence with a positive
multiplier and a strict degree decrease. -/
theorem signed_step (B : ℕ) (p q : ℝ[X]) (h0 : q ≠ 0)
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B) :
    let r := -scaledRemainder p q q.natDegree (B+1-q.natDegree)
    r.degree < q.degree ∧ ∃ a : ℝ, 0 < a ∧ ∃ h : ℝ[X], C a * p = q * h - r := by
  intro r
  let d := q.natDegree
  let k := B+1-d
  have hdk : d+k = B+1 := by dsimp [k]; omega
  have hcoef : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 h0
  have hl : (scaledRemainder p q d k).degree < d := by
    apply (degree_lt_iff_coeff_zero _ _).2
    exact coeff_scaledRemainder_eq_zero p q d k
      (fun i hi ↦ coeff_eq_zero_of_natDegree_lt (by omega))
      (fun i hi ↦ coeff_eq_zero_of_natDegree_lt hi)
  obtain ⟨h, hh⟩ := scaledRemainder_decomposition p q d k
  refine ⟨?_, (q.coeff d ^ 2)^k, pow_pos (sq_pos_of_ne_zero hcoef) k, -h, ?_⟩
  · simpa only [r, degree_neg, degree_eq_natDegree h0] using hl
  · change C ((q.coeff d ^ 2)^k) * p = q * -h - (-scaledRemainder p q d k)
    rw [hh]
    ring

private theorem chainSigns_zero_right (B n : ℕ) (p : ℝ[X]) :
    chainSigns B n p 0 = [tailSigns p] := by
  cases n with
  | zero => rfl
  | succ n => simp only [chainSigns, ite_true]

/-- Any fuel above the second degree gives the complete chain sign sequence. -/
theorem chainSigns_fuel_stable (B n m : ℕ) (p q : ℝ[X])
    (hp : p.natDegree ≤ B) (hq : q.natDegree ≤ B)
    (hn : q.natDegree < n) (hm : n ≤ m) :
    chainSigns B n p q = chainSigns B m p q := by
  induction n generalizing m p q with
  | zero => omega
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
    by_cases h0 : q = 0
    · simp only [h0, chainSigns_zero_right]
    simp only [chainSigns, ite_eq_right h0]
    congr 1
    let r := -scaledRemainder p q q.natDegree (B+1-q.natDegree)
    change chainSigns B n q r = chainSigns B m q r
    by_cases hr : r = 0
    · simp only [hr, chainSigns_zero_right]
    apply ih m q r hq (next_degree_le B hp hq) _ (by omega)
    have hd := (signed_step B p q h0 hp hq).1
    change r.degree < q.degree at hd
    have hlt : r.natDegree < q.natDegree := by
      rw [degree_eq_natDegree hr, degree_eq_natDegree h0] at hd
      exact WithBot.coe_lt_coe.1 hd
    omega


#print axioms chainSigns_eq_of_tests
#print axioms query_determined_by_finite_tests
#print axioms signed_step
#print axioms chainSigns_fuel_stable

end DeterministicGame.ParametricRemainder
