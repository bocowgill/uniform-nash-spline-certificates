module

public import DeterministicGame.ParametricSturmChain
public import SturmTarskiBackport.TauCeti.Algebra.Polynomial.Sturm.Infinity

/-! # The scalar Sturm–Tarski identity for the symbolic chain -/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace DeterministicGame.ParametricRemainder

noncomputable section

private def nextRemainder (B : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  -scaledRemainder p q q.natDegree (B+1-q.natDegree)

open scoped Classical in
private def chainPolynomials (B : ℕ) : ℕ → ℝ[X] → ℝ[X] → List ℝ[X]
  | 0, p, _ => [p]
  | n+1, p, q => if q = 0 then [p] else p :: chainPolynomials B n q (nextRemainder B p q)

private theorem signs_chainPolynomials (B n : ℕ) (p q : ℝ[X]) :
    (chainPolynomials B n p q).map tailSigns = chainSigns B n p q := by
  classical
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    by_cases hq : q = 0
    · simp only [chainPolynomials, chainSigns, ite_eq_left hq, List.map_cons, List.map_nil]
    · simp only [chainPolynomials, chainSigns, ite_eq_right hq, List.map_cons, ih, nextRemainder]

private theorem chain_has_head (B n : ℕ) (p q : ℝ[X]) :
    ∃ rest, chainPolynomials B n p q = p :: rest := by
  classical
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n =>
    by_cases hq : q = 0
    · exact ⟨[], by simp [chainPolynomials, hq]⟩
    · exact ⟨chainPolynomials B n q (nextRemainder B p q), by rw [chainPolynomials, ite_eq_right hq]⟩

private theorem chain_has_seed (B n : ℕ) (p q : ℝ[X]) (hn : 0 < n) :
    ∃ rest, chainPolynomials B n p q = p :: rest ∧ rest.head?.getD 0 = q := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    by_cases hq : q = 0
    · exact ⟨[], by simp [chainPolynomials, hq], hq.symm⟩
    · obtain ⟨tail, ht⟩ := chain_has_head B n q (nextRemainder B p q)
      exact ⟨q :: tail, by simp only [chainPolynomials, ite_eq_right hq, ht], rfl⟩

open TauCeti.Sturm in
private theorem chain_isSigned (B n : ℕ) (p q : ℝ[X]) (hp : p ≠ 0)
    (hpb : p.natDegree ≤ B) (hqb : q.natDegree ≤ B) (hn : q.natDegree < n) :
    IsSignedRemainderSeq (chainPolynomials B n p q) := by
  classical
  induction n generalizing p q with
  | zero => omega
  | succ n ih =>
    by_cases hq : q = 0
    · simpa only [chainPolynomials, ite_eq_left hq] using IsSignedRemainderSeq.singleton hp
    rw [chainPolynomials, ite_eq_right hq]
    let r := nextRemainder B p q
    change IsSignedRemainderSeq (p :: chainPolynomials B n q r)
    have hd : r.degree < q.degree := (signed_step B p q hq hpb hqb).1
    obtain ⟨a, ha, u, he⟩ := (signed_step B p q hq hpb hqb).2
    change C a * p = q * u - r at he
    by_cases hz : r = 0
    · have hc : chainPolynomials B n q 0 = [q] := by
        cases n <;> simp [chainPolynomials]
      rw [hz, hc]
      apply IsSignedRemainderSeq.pair hp
      have hmul : q ∣ C a * p := by
        rw [he, hz, sub_zero]
        exact dvd_mul_right _ _
      exact ((isUnit_C.2 (isUnit_iff_ne_zero.2 ha.ne')).dvd_mul_left).1 hmul
    · have hdeg := natDegree_lt_natDegree hz hd
      have hrn : r.natDegree < n := by omega
      have hsig := ih q r hq hqb (hdeg.le.trans hqb) hrn
      obtain ⟨rest, hrest, hs⟩ := chain_has_seed B n q r (by omega)
      cases rest with
      | nil => exact (hz hs.symm).elim
      | cons s rest =>
        change s = r at hs
        subst s
        rw [hrest] at hsig ⊢
        apply IsSignedRemainderSeq.cons hp _ hsig
        apply IsRemainder.of_identity a 1 u ha zero_lt_one
        simpa [mul_comm q u] using he

private theorem signsAtTop_eq (ps : List ℝ[X]) :
    (ps.map tailSigns).map Prod.snd = (ps.map Polynomial.leadingCoeff).map SignType.sign := by
  rw [List.map_map, List.map_map]
  rfl

private theorem signsAtBot_eq (ps : List ℝ[X]) :
    (ps.map tailSigns).map Prod.fst =
      (ps.map (fun p ↦ p.leadingCoeff * (-1) ^ p.natDegree)).map SignType.sign := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro p _
  change (-1 : SignType)^p.natDegree * SignType.sign p.leadingCoeff =
    SignType.sign (p.leadingCoeff * (-1) ^ p.natDegree)
  rw [sign_mul, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  exact mul_comm _ _

private theorem variation_eq (ss : List SignType) : variation ss = List.signVariations ss := by
  have hsign (s : SignType) : SignType.sign s = s := by cases s <;> decide
  have h : ss.map SignType.sign = ss := by
    induction ss with
    | nil => rfl
    | cons s t ih => simp only [List.map_cons, hsign, ih]
  rw [variation, List.signVariations, h]

open TauCeti.Sturm in
/-- Connecting the constructed chain to TauCeti discharges the scalar input. -/
theorem scalarSturmTarski : ScalarSturmTarski := by
  intro p q B hp hpb hqb
  let f := p.derivative * q
  let n := B+2
  have hn : f.natDegree < n := by dsimp [n, f]; omega
  obtain ⟨rest, he, hseed⟩ := chain_has_seed B n p f (by dsimp [n]; omega)
  have hchain := chain_isSigned B n p f hp hpb hqb hn
  rw [he] at hchain
  have hts : IsTarskiSeed p q (rest.head?.getD 0) := by
    rw [hseed, show f = q * p.derivative by exact mul_comm _ _]
    exact IsTarskiSeed.mul_derivative p q
  have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (sum_sign_univ hchain hts)
  have coeSign (s : SignType) : (((s : ℤ) : ℝ)) = (s : ℝ) := by
    cases s <;> norm_num [SignType.cast]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, coeSign] at h
  change tarskiQuery p.roots.toFinset q =
    (variation ((chainSigns B n p f).map Prod.fst) : ℝ) -
      (variation ((chainSigns B n p f).map Prod.snd) : ℝ)
  rw [← signs_chainPolynomials, signsAtBot_eq, signsAtTop_eq, he]
  simpa only [tarskiQuery, variation_eq, List.signVariations_map_sign, signVariationsAtBot_def,
    signVariationsAtTop_def] using h.symm

#print axioms scalarSturmTarski

end

end DeterministicGame.ParametricRemainder
