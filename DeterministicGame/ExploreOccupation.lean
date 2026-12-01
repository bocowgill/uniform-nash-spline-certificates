module

public import DeterministicGame.FiniteMarkovPotential

/-! # Adding a communicating flow to a balanced occupation -/

@[expose] public section

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {S J I : Type*} [Fintype S] [Fintype J]
  [Nonempty S] [Nonempty J]

/-- A small invariant exploration flow fills every state and mode with
positive weight. The resulting conditional weights have the same
communicating graph as the exploration kernel and nearly the initial
balanced reward. -/
theorem explore_balanced_occupation (P : S → J → S → ℝ) (g : S → J → I → ℝ)
    (v : S → J → ℝ) (nn : ∀ s j t, 0 ≤ P s j t) (rows : ∀ s j, ∑ t, P s j t = 1)
    (vpos : ∀ s j, 0 ≤ v s j) (vmass : ∑ s, ∑ j, v s j = 1)
    (flow : ∀ t, (∑ s, ∑ j, v s j*P s j t) = ∑ j, v t j)
    (cross : FiniteMarkov.CrossesCuts (fun s t ↦ ∑ j, P s j t))
    (R mix : ℝ) (hmix : 0 < mix) (hmix_le : mix ≤ 1) (hg : ∀ s j i, |g s j i| ≤ R) :
    ∃ (p : S → J → ℝ) (π : S → ℝ),
      (∀ s j, 0 < p s j) ∧ (∀ s, ∑ j, p s j = 1) ∧
      (∀ s, 0 < π s) ∧ (∑ s, π s = 1) ∧
      FiniteMarkov.CrossesCuts (fun s t ↦ ∑ j, p s j*P s j t) ∧
      (∀ t, (∑ s, π s*(∑ j, p s j*P s j t)) = π t) ∧
      ∀ i, |(∑ s, π s*(∑ j, p s j*g s j i)) -
        (∑ s, ∑ j, v s j*g s j i)| ≤ 2*R*mix := by
  let e := (Fintype.card J:ℝ)⁻¹
  have he : 0 < e := inv_pos.mpr (Nat.cast_pos.2 Fintype.card_pos)
  have em : ∑ _j : J, e = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.ne_of_gt Fintype.card_pos))
  let K (s t : S) := ∑ j, e*P s j t
  have kNN (s t : S) : 0 ≤ K s t := Finset.sum_nonneg fun j _ ↦ mul_nonneg he.le (nn s j t)
  have kMass (s : S) : ∑ t, K s t = 1 := by
    dsimp only [K]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum,rows,mul_one] using em
  have kCross : FiniteMarkov.CrossesCuts K := by
    intro A ha hs
    obtain ⟨s,hsa,t,ht, edge⟩ := cross A ha hs
    exact ⟨s,hsa,t,ht,by
      unfold K
      rw [← Finset.mul_sum]
      exact mul_pos he edge⟩
  obtain ⟨ν,hν,hμ,hflow⟩ := FiniteMarkov.exists_invariant K kNN kMass
  have νpos (s : S) := FiniteMarkov.invariant_strictlyPositive K ν kNN kCross
    (fun s ↦ (hν s).1) hμ hflow s
  let u (s : S) (_j : J) := ν s*e
  have uPos (s : S) (j : J) : 0 < u s j := mul_pos (νpos s) he
  have uMass (s : S) : ∑ j, u s j = ν s := by
    dsimp only [u]
    rw [← Finset.mul_sum,em,mul_one]
  have uFlow (t : S) : ∑ s, ∑ j, u s j*P s j t = ν t := by
    simpa only [u,K,Finset.mul_sum,mul_assoc] using hflow t
  let w (s : S) (j : J) := (1-mix)*v s j+mix*u s j
  have wPos (s : S) (j : J) : 0 < w s j := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 hmix_le) (vpos s j)) (mul_pos hmix (uPos s j))
  let π (s : S) := ∑ j, w s j
  have πPos (s : S) : 0 < π s := Finset.sum_pos (fun j _ ↦ wPos s j) Finset.univ_nonempty
  let p (s : S) (j : J) := w s j/π s
  have pPos (s : S) (j : J) : 0 < p s j := div_pos (wPos s j) (πPos s)
  have pMass (s : S) : ∑ j, p s j = 1 := by
    dsimp only [p]
    rw [← Finset.sum_div]
    exact div_self (πPos s).ne'
  have πMass : ∑ s, π s = 1 := by
    simp only [π,w,Finset.sum_add_distrib,← Finset.mul_sum,vmass,uMass,hμ,mul_one]
    ring
  have pCross : FiniteMarkov.CrossesCuts (fun s t ↦ ∑ j, p s j*P s j t) := by
    intro A ha hs
    obtain ⟨s,hsa,t,ht,edge⟩ := cross A ha hs
    obtain ⟨j,hj⟩ : ∃ j, 0 < P s j t := by
      by_contra! h
      exact edge.not_ge (Finset.sum_nonpos (fun j _ ↦ h j))
    exact ⟨s,hsa,t,ht,(mul_pos (pPos s j) hj).trans_le
      (Finset.single_le_sum (f := fun j ↦ p s j*P s j t)
        (fun j _ ↦ mul_nonneg (pPos s j).le (nn s j t)) (Finset.mem_univ j))⟩
  have combine (f : S → J → ℝ) : (∑ s, π s*(∑ j, p s j*f s j)) =
      (1-mix)*(∑ s, ∑ j, v s j*f s j)+mix*(∑ s, ∑ j, u s j*f s j) := by
    calc
      _ = ∑ s, ∑ j, w s j*f s j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro j _
        have e : π s*p s j = w s j := mul_div_cancel₀ _ (πPos s).ne'
        rw [← mul_assoc,e]
      _ = _ := by
        simp only [w,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  refine ⟨p,π,pPos,pMass,πPos,πMass,pCross,fun t ↦ ?_,fun i ↦ ?_⟩
  · rw [combine,flow,uFlow]
    simp only [π,w,Finset.sum_add_distrib,← Finset.mul_sum,uMass]
  · rw [combine]
    have norm (z : S → J → ℝ) (hpos : ∀ s j, 0 ≤ z s j) (hunit : ∑ s, ∑ j, z s j = 1) :
        |∑ s, ∑ j, z s j*g s j i| ≤ R := by
      calc
        _ ≤ ∑ s, |∑ j, z s j*g s j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, ∑ j, z s j*R := by
          apply Finset.sum_le_sum
          intro s _
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul,abs_of_nonneg (hpos s j)]
          exact mul_le_mul_of_nonneg_left (hg s j i) (hpos s j)
        _ = R := by simp only [← Finset.sum_mul,hunit,one_mul]
    have U := norm u (fun s j ↦ (uPos s j).le) (by simp only [uMass,hμ])
    have V := norm v vpos vmass
    rw [show (1-mix)*(∑ s, ∑ j, v s j*g s j i)+mix*(∑ s, ∑ j, u s j*g s j i) -
        (∑ s, ∑ j, v s j*g s j i) =
        mix*((∑ s, ∑ j, u s j*g s j i) - (∑ s, ∑ j, v s j*g s j i)) by ring,
      abs_mul,abs_of_pos hmix]
    have l := (abs_sub _ _).trans (add_le_add U V)
    have h := mul_le_mul_of_nonneg_left l hmix.le
    linarith only [h]

#print axioms explore_balanced_occupation

end
end DeterministicGame.RegionalOccupation
