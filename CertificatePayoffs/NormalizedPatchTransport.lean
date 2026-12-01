module

public import DeterministicGame.PatchTaylor

/-! # Transport of normalized approximation errors -/

@[expose] public section

namespace DeterministicGame.RegionalOccupation

/-- A perturbation bounded by one inside each patch can spend at most two
units of rank drift upon a class change. It spends zero within a class. -/
theorem perturbed_rank_drift {A : Type*} [Fintype A]
    (p K e cut : A → ℝ) (K₀ e₀ : ℝ) (hp : ∀ a, 0 ≤ p a) (mass : ∑ a, p a = 1)
    (bit : ∀ a, cut a = 0 ∨ cut a = 1) (bounded : ∀ a, |e a| ≤ 1) (bounded₀ : |e₀| ≤ 1)
    (same : ∀ a, cut a = 0 → e a = e₀)
    (drift : (7/8:ℝ)*(∑ a, p a*cut a) ≤ K₀ - ∑ a, p a*K a) :
    (1/2:ℝ)*(∑ a, p a*cut a) ≤
      16*K₀ - e₀ - ∑ a, p a*(16*K a - e a) := by
  have each (a : A) : e₀ - e a ≤ 2*cut a := by
    rcases bit a with h | h
    · simp [h, same a h]
    · rw [h]
      linarith only [(abs_le.1 bounded₀).2, (abs_le.1 (bounded a)).1]
  have sum_bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦
    mul_le_mul_of_nonneg_left (each a) (hp a))
  have eq₀ : (∑ a, p a*(e₀ - e a)) = e₀ - ∑ a, p a*e a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul]
  have eq₁ : (∑ a, p a*(2*cut a)) = 2*(∑ a, p a*cut a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have eq₂ : (∑ a, p a*(16*K a-e a)) = 16*(∑ a, p a*K a) - ∑ a, p a*e a := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have nonneg : 0 ≤ ∑ a, p a*cut a := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hp a) (by rcases bit a with h | h <;> simp [h])
  rw [eq₀,eq₁] at sum_bound
  rw [eq₂]
  linarith only [sum_bound, drift, nonneg]

/-- At nominal transition probabilities, the patch-rank Taylor estimate
gives the cost bound for a normalized perturbation. Multiplying by its
amplitude then makes the loss arbitrarily small. -/
theorem nominal_normalized_patch_transport {A P I : Type*} [Fintype A] [Fintype P] [Fintype I]
    (p D base step g : A → ℝ) (w pRank : P → ℝ) (rank cut : P → A → ℝ)
    (Δ : A → I → ℝ) (grad : I → ℝ) (C L η : ℝ)
    (hη : 0 ≤ η) (hp : ∀ a, 0 ≤ p a) (mass : ∑ a, p a = 1) (hw : ∀ c, 0 ≤ w c)
    (cuts : ∀ c a, cut c a = 0 ∨ cut c a = 1)
    (rankBound : ∀ c a, |rank c a-pRank c| ≤ C*cut c a)
    (rankDrift : ∀ c, 0 < w c →
      (1/2:ℝ)*(∑ a, p a*cut c a) ≤ pRank c-∑ a, p a*rank c a)
    (baseEq : ∀ a, base a = ∑ c, w c*rank c a)
    (disagree : ∀ a, |g a| ≤ C*(∑ c, Real.sqrt (w c)*cut c a)*|D a|)
    (taylor : ∀ a, step a-base a ≤ (∑ i, grad i*Δ a i) + g a + L*D a^2)
    (gradBound : ∀ i, |grad i| ≤ C)
    (slack : ∀ i, (∑ a, p a*Δ a i) ≤ 0) :
    η*((∑ a, p a*step a) - ∑ c, w c*pRank c) ≤
      η*(C*(∑ i, -(∑ a, p a*Δ a i)) +
        (L+4*C^2*(Fintype.card P:ℝ))*(∑ a, p a*D a^2)) := by
  have bound := patch_rank_taylor p (fun _ ↦ 1) D base step g w pRank rank cut Δ grad
    C L 0 (by norm_num) (by norm_num) hp mass (by simpa using mass)
    (by simp) hw cuts rankBound rankDrift baseEq disagree taylor gradBound (by simpa using slack)
  simp only [mul_one] at bound
  have nonneg : 0 ≤ ∑ a, p a*∑ c, w c*cut c a := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hp a) (Finset.sum_nonneg fun c _ ↦
      mul_nonneg (hw c) (by rcases cuts c a with h | h <;> simp [h]))
  apply mul_le_mul_of_nonneg_left _ hη
  linarith only [bound, nonneg]

end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.perturbed_rank_drift
#print axioms DeterministicGame.RegionalOccupation.nominal_normalized_patch_transport
