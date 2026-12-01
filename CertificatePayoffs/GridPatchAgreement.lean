module

public import CertificatePayoffs.GridWeights
public import CertificatePayoffs.SmoothEquivalence
public import DeterministicGame.NominalPatchRank

/-! # Exact state agreement on the rational grid patches -/

@[expose] public section

open scoped ContDiff

namespace CertificatePayoffs.GridWeights

noncomputable section

variable {I : Type*} [Fintype I]

/-- The real center of a rational grid cell. -/
def gridCenter (B : RationalBox I) (mesh : ℚ) (k : GridPoint B mesh) : I → ℝ :=
  fun i ↦ (mesh : ℝ) * ((k i : ℤ) : ℝ)

/-- A tensor weight is smooth through order two. -/
theorem tensorWeight_contDiff (B : RationalBox I) (mesh : ℚ) (k : GridPoint B mesh) :
    ContDiff ℝ 2 (tensorWeight B mesh k) := by
  classical
  unfold tensorWeight
  have one (i : I) :
      ContDiff ℝ 2 (fun x : I → ℝ ↦ CardinalSpline.weight
        (x i / (mesh : ℝ) - ((k i : ℤ) : ℝ))) := by
    apply CardinalSpline.weight_contDiff.comp
    fun_prop
  have finite (s : Finset I) : ContDiff ℝ 2 (fun x : I → ℝ ↦
      ∏ i ∈ s, CardinalSpline.weight (x i / (mesh : ℝ) - ((k i : ℤ) : ℝ))) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ 2 (fun _ : I → ℝ ↦ (1 : ℝ)))
    | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using (one i).mul ih
  exact finite Finset.univ

/-- Nonzero weight places each physical coordinate within one mesh of its center. -/
theorem tensorWeight_ne_zero_support (B : RationalBox I) (mesh : ℚ)
    (hm : 0 < mesh) (k : GridPoint B mesh) (x : I → ℝ)
    (nz : tensorWeight B mesh k x ≠ 0) :
    dist x (gridCenter B mesh k) ≤ (mesh : ℝ) := by
  have hp : 0 < (mesh : ℝ) := by exact_mod_cast hm
  apply (dist_pi_le_iff hp.le).2
  intro i
  have h₁ : CardinalSpline.weight (x i / (mesh : ℝ) - ((k i : ℤ) : ℝ)) ≠ 0 := by
    intro zero
    apply nz
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero
  have h₂ : |x i/(mesh : ℝ) - ((k i : ℤ) : ℝ)| ≤ 1 := by
    apply abs_le.2
    exact ⟨le_of_not_gt (fun h ↦ h₁ (CardinalSpline.weight_of_le_neg_one h.le)),
      le_of_not_gt (fun h ↦ h₁ (CardinalSpline.weight_of_one_le h.le))⟩
  rw [Real.dist_eq]
  change |x i - (mesh : ℝ)*((k i : ℤ) : ℝ)| ≤ (mesh : ℝ)
  rw [show x i - (mesh : ℝ)*((k i : ℤ) : ℝ) =
    (mesh : ℝ)*(x i/(mesh : ℝ) - ((k i : ℤ) : ℝ)) by field_simp,
    abs_mul, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le h₂

end
end CertificatePayoffs.GridWeights

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

/-- The class equality applies throughout a neighborhood of the patch
support, which permits using the same local approximating jets in a class. -/
theorem smoothed_nominal_equal_on_enlarged_patch
    {M η ρ : ℝ} {m : I → S → ℝ} {center : I → ℝ}
    (rank : NominalPatch G m center ρ)
    {U : S → (I → ℝ) → ℝ}
    (agree : ∀ s t w, (∀ a : I → ℝ, (∀ i, η ≤ a i ∧ a i ≤ 3*η) →
      w+a ∈ orthant m s ∧ w+a ∈ orthant m t ∧
      rightNominalPrice (G := G) M m s (w+a) =
        rightNominalPrice (G := G) M m t (w+a)) → U s w = U t w)
    (hr : 0 < ρ) (width : 6*ρ ≤ η) (s t : S)
    (zero : rank.jump s t = 0) (x : I → ℝ) (near : dist x center ≤ 2*ρ) :
    U s x = U t x := by
  by_cases eq : s = t
  · subst t; rfl
  apply agree s t x
  intro a ha
  apply rank.priceEq M s t eq zero
  intro i
  have hi := (dist_pi_le_iff (by positivity : 0 ≤ 2*ρ)).1 near i
  rw [Real.dist_eq] at hi
  change center i+4*ρ ≤ x i + a i
  linarith only [(abs_le.1 hi).1, (ha i).1, width]

end
end DeterministicGame.RegionalOccupation

#print axioms CertificatePayoffs.GridWeights.tensorWeight_contDiff
#print axioms DeterministicGame.RegionalOccupation.smoothed_nominal_equal_on_enlarged_patch
