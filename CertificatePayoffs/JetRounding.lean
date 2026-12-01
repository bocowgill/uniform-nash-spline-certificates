module

public import CertificatePayoffs.QuadraticJet
public import CertificatePayoffs.RationalPiecewise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Pi

/-! # Rational rounding of local Taylor polynomials -/

@[expose] public section

open Set MvPolynomial ContinuousLinearMap
open scoped ContDiff

namespace CertificatePayoffs

noncomputable section

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]

private def combination (a : J → ℝ) (g : J → E → F) (x : E) : F :=
  ∑ j, a j • g j x

private theorem fderiv_combination (a : J → ℝ) (g : J → E → F)
    (x : E) (hg : ∀ j, DifferentiableAt ℝ (g j) x) :
    fderiv ℝ (combination a g) x = combination a (fun j ↦ fderiv ℝ (g j)) x := by
  unfold combination
  calc
    _ = ∑ j, fderiv ℝ (fun z ↦ a j • g j z) x :=
      fderiv_fun_sum fun j _ ↦ (hg j).const_smul _
    _ = _ := Finset.sum_congr rfl fun j _ ↦ fderiv_fun_const_smul (hg j) _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem combination_sub_bound (a b B : J → ℝ) (g : J → E → F)
    (x : E) {δ : ℝ} (hδ : 0 ≤ δ)
    (coeff : ∀ j, ‖a j-b j‖ ≤ δ) (normBound : ∀ j, ‖g j x‖ ≤ B j) :
    ‖combination a g x - combination b g x‖ ≤ δ * (∑ j, B j) := by
  simp only [combination, ← Finset.sum_sub_distrib, ← sub_smul]
  calc
    _ ≤ ∑ j, ‖(a j-b j) • g j x‖ := norm_sum_le _ _
    _ ≤ ∑ j, δ * B j := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (coeff j) (normBound j) (norm_nonneg _) hδ
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The coefficients of a finite smooth family can be replaced by rational
numbers with simultaneous uniform control of the value and two derivatives. -/
private theorem exists_rational_combination (g : J → E → ℝ) (a : J → ℝ)
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (X : Set E) (hX : IsCompact X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : J → ℚ, let f := combination a g
      let q := combination (fun j ↦ (b j : ℝ)) g
      ContDiff ℝ 2 q ∧ ∀ x ∈ X, ‖q x-f x‖ ≤ ε ∧
        ‖fderiv ℝ q x-fderiv ℝ f x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ q) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  have smooth₁ (j : J) : ContDiff ℝ 1 (fderiv ℝ (g j)) := (hg j).fderiv_right (by norm_num)
  have per (j : J) : ∃ A ≥ (0:ℝ), ∀ x ∈ X, ‖g j x‖ ≤ A ∧
      ‖fderiv ℝ (g j) x‖ ≤ A ∧ ‖fderiv ℝ (fderiv ℝ (g j)) x‖ ≤ A := by
    obtain ⟨B₀,h₀⟩ := (hX.image (hg j).continuous.norm).bddAbove
    obtain ⟨B₁,h₁⟩ := (hX.image (smooth₁ j).continuous.norm).bddAbove
    obtain ⟨B₂,h₂⟩ := (hX.image ((smooth₁ j).continuous_fderiv (by norm_num)).norm).bddAbove
    exact ⟨max 0 (max B₀ (max B₁ B₂)), le_max_left _ _, fun x hx ↦
      ⟨(h₀ ⟨x,hx,rfl⟩).trans (le_max_of_le_right (le_max_left _ _)),
       (h₁ ⟨x,hx,rfl⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
       (h₂ ⟨x,hx,rfl⟩).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩⟩
  choose A hA bounds using per
  have sum_nonneg : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ ↦ hA j
  let δ := ε / (1 + ∑ j, A j)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have budget : δ * (∑ j, A j) ≤ ε := by
    have he : δ * (1 + ∑ j, A j) = ε := div_mul_cancel₀ _ (by linarith)
    linarith only [he, hδ.le, mul_add δ 1 (∑ j, A j), mul_one δ]
  have near (j : J) : ∃ b : ℚ, ‖(b : ℝ)-a j‖ ≤ δ := by
    obtain ⟨b,hl,hr⟩ := exists_rat_btwn (show a j-δ < a j+δ by linarith)
    exact ⟨b, by rw [Real.norm_eq_abs]; exact abs_le.2 ⟨by linarith,by linarith⟩⟩
  choose b hb using near
  have deriv (u : J → ℝ) : fderiv ℝ (combination u g) =
      combination u (fun j ↦ fderiv ℝ (g j)) := by
    ext1 x
    exact fderiv_combination u g x fun j ↦ (hg j).differentiable (by norm_num) x
  have deriv₂ (u : J → ℝ) : fderiv ℝ (fderiv ℝ (combination u g)) =
      combination u (fun j ↦ fderiv ℝ (fderiv ℝ (g j))) := by
    rw [deriv]
    ext1 x
    exact fderiv_combination u _ x fun j ↦ (smooth₁ j).differentiable (by norm_num) x
  refine ⟨b, ContDiff.sum (fun j _ ↦ (hg j).const_smul _), ?_⟩
  intro x hx
  simp only [deriv₂]
  simp only [deriv]
  exact ⟨(combination_sub_bound _ _ A g x hδ.le hb (fun j ↦ (bounds j x hx).1)).trans budget,
    (combination_sub_bound _ _ A _ x hδ.le hb (fun j ↦ (bounds j x hx).2.1)).trans budget,
    (combination_sub_bound _ _ A _ x hδ.le hb (fun j ↦ (bounds j x hx).2.2)).trans budget⟩

variable {I : Type*} [Fintype I]

open scoped Classical in
private def axis (i : I) : I → ℝ := Pi.single i 1

private theorem linear_expand (L : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    L x = ∑ i, L (axis i) * x i := by
  classical
  have coordinate (i : I) : x i • axis i = Pi.single i (x i) := by
    funext k
    by_cases h : k = i
    · subst k
      simp [axis]
    · simp [axis, Pi.single_eq_of_ne h]
  have eq : ∑ i, x i • axis i = x := by
    rw [Finset.sum_congr rfl (fun i _ ↦ coordinate i)]
    exact LinearMap.sum_single_apply (fun _ : I ↦ ℝ) x
  calc
    L x = L (∑ i, x i • axis i) := congrArg L eq.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem bilinear_expand (H : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (x z : I → ℝ) :
    H x z = ∑ ij : I × I, H (axis ij.1) (axis ij.2) * (x ij.1 * z ij.2) := by
  classical
  let L : (I → ℝ) →L[ℝ] ℝ := H.flip z
  rw [show H x z = L x from rfl, linear_expand L x, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  change H (axis i) z * x i = _
  rw [linear_expand (H (axis i)) z, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private abbrev BasisIndex (I : Type*) := Unit ⊕ (I ⊕ (I × I))

private def monomial : BasisIndex I → MvPolynomial I ℚ
  | .inl _ => C 1
  | .inr (.inl i) => X i
  | .inr (.inr (i,j)) => X i * X j

private theorem monomial_smooth (j : BasisIndex I) :
    ContDiff ℝ 2 (fun x ↦ evalAt x (monomial j)) := by
  rcases j with _ | (i | ⟨i,j⟩)
  · simpa [monomial] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : I → ℝ ↦ (1:ℝ)))
  · simpa [monomial] using
      (contDiff_apply ℝ (fun _ : I ↦ ℝ) i : ContDiff ℝ 2 (fun x : I → ℝ ↦ x i))
  · simpa [monomial] using
      ((contDiff_apply ℝ (fun _ : I ↦ ℝ) i).mul
        (contDiff_apply ℝ (fun _ : I ↦ ℝ) j) :
        ContDiff ℝ 2 (fun x : I → ℝ ↦ x i * x j))

private theorem quadraticJet_expansion (c : ℝ) (A : (I → ℝ) →L[ℝ] ℝ)
    (H : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (y : I → ℝ) :
    ∃ a : BasisIndex I → ℝ,
      quadraticJet c A H y = combination a (fun j x ↦ evalAt x (monomial j)) := by
  let L := A - (1/2:ℝ) • (H y + H.flip y)
  let K := (1/2:ℝ) • H
  let a : BasisIndex I → ℝ
    | .inl _ => c - A y + (1/2:ℝ) * H y y
    | .inr (.inl i) => L (axis i)
    | .inr (.inr (i,j)) => K (axis i) (axis j)
  refine ⟨a, funext fun x ↦ ?_⟩
  simp only [combination, Fintype.sum_sum_type, monomial, map_mul, evalAt_C, evalAt_X,
    a, Rat.cast_one, smul_eq_mul, Fintype.univ_unit, Finset.sum_singleton, mul_one]
  rw [← linear_expand L x, ← bilinear_expand K x x]
  simp only [quadraticJet, L, K, map_sub, sub_apply, add_apply, smul_apply,
    flip_apply, smul_eq_mul]
  ring

/-- A quadratic Taylor jet admits rational-polynomial approximations in value,
gradient and Hessian uniformly on any compact set. -/
theorem exists_rational_quadraticJet (c : ℝ) (A : (I → ℝ) →L[ℝ] ℝ)
    (H : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (y : I → ℝ)
    (X : Set (I → ℝ)) (hX : IsCompact X) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial I ℚ, let q := fun x ↦ evalAt x p
      ContDiff ℝ 2 q ∧ ∀ x ∈ X, ‖q x - quadraticJet c A H y x‖ ≤ ε ∧
        ‖fderiv ℝ q x - fderiv ℝ (quadraticJet c A H y) x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ (quadraticJet c A H y)) x‖ ≤ ε := by
  classical
  obtain ⟨a,ha⟩ := quadraticJet_expansion c A H y
  obtain ⟨b,hb⟩ := exists_rational_combination (fun j x ↦ evalAt x (monomial j)) a
    monomial_smooth X hX hε
  let p := ∑ j, C (b j) * monomial j
  have eval (x : I → ℝ) : evalAt x p =
      combination (fun j ↦ (b j : ℝ)) (fun j x ↦ evalAt x (monomial j)) x := by
    simp only [p, map_sum, map_mul, evalAt_C, combination, smul_eq_mul]
  exact ⟨p, by rw [funext eval, ha]; exact hb⟩

end

end CertificatePayoffs

#print axioms CertificatePayoffs.exists_rational_quadraticJet
