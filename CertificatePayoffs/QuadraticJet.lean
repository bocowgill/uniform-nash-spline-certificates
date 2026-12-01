module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Local quadratic approximation with a Hessian modulus -/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff

namespace CertificatePayoffs

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic Taylor polynomial evaluated at a displacement from its center. -/
def quadraticJet (c : ℝ) (A : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (y x : E) : ℝ :=
  c + A (x-y) + (1/2:ℝ) * B (x-y) (x-y)

theorem quadraticJet_hasFDerivAt (c : ℝ) (A : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (sym : ∀ u v, B u v = B v u) (y x : E) :
    HasFDerivAt (quadraticJet c A B y) (A + B (x-y)) x := by
  have shift : HasFDerivAt (fun z : E ↦ z-y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_sub_const_iff y).2 (hasFDerivAt_id x)
  have hb : HasFDerivAt (fun z : E ↦ B (z-y)) B x := by
    have h := B.hasFDerivAt.comp x shift
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have ha : HasFDerivAt (fun z : E ↦ A (z-y)) A x := by
    have h := A.hasFDerivAt.comp x shift
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h := ((hasFDerivAt_const c x).add ha).add ((hb.clm_apply shift).const_smul (1/2:ℝ))
  change HasFDerivAt (quadraticJet c A B y) _ x at h
  convert h using 1
  ext d
  simp only [zero_add, add_apply, smul_apply, smul_eq_mul, comp_apply, id_apply, flip_apply]
  rw [sym d (x-y)]
  ring

theorem quadraticJet_hasFDerivAt_fderiv (c : ℝ) (A : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (sym : ∀ u v, B u v = B v u) (y x : E) :
    HasFDerivAt (fderiv ℝ (quadraticJet c A B y)) B x := by
  have eq : fderiv ℝ (quadraticJet c A B y) = fun z ↦ A + B (z-y) :=
    funext fun z ↦ (quadraticJet_hasFDerivAt c A B sym y z).fderiv
  rw [eq]
  have shift : HasFDerivAt (fun z : E ↦ z-y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_sub_const_iff y).2 (hasFDerivAt_id x)
  have h := (B.hasFDerivAt.comp x shift).const_add A
  rw [ContinuousLinearMap.comp_id] at h
  exact h

/-- The Hessian modulus controls Taylor errors of orders zero, one and two
on a convex neighborhood of the jet center. -/
theorem quadraticJet_error {f : E → ℝ} {X : Set E} (cvX : Convex ℝ X) {y : E}
    (hy : y ∈ X) (hf : ContDiff ℝ 2 f) {r b : ℝ} (hb : 0 ≤ b)
    (dist_bound : ∀ x ∈ X, ‖x-y‖ ≤ r)
    (hessian_bound : ∀ x ∈ X, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ b) :
    let q := quadraticJet (f y) (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) y
    ∀ x ∈ X, ‖f x-q x‖ ≤ (b*r)*‖x-y‖ ∧
      ‖fderiv ℝ f x - fderiv ℝ q x‖ ≤ b*‖x-y‖ ∧
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ q) x‖ ≤ b := by
  intro q
  have sym : ∀ u v, fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ (fderiv ℝ f) y v u :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h₁ : ∀ x, HasFDerivAt f (fderiv ℝ f x) x := fun x ↦
    (hf.differentiable (by norm_num) x).hasFDerivAt
  have h₂ : ∀ x, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := fun x ↦
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have q₁ : ∀ x, HasFDerivAt q (fderiv ℝ f y + fderiv ℝ (fderiv ℝ f) y (x-y)) x :=
    fun x ↦ quadraticJet_hasFDerivAt _ _ _ sym y x
  have q₂ : ∀ x, HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ f) y) x := fun x ↦
    quadraticJet_hasFDerivAt_fderiv _ _ _ sym y x
  have eq₁ : fderiv ℝ f y - fderiv ℝ q y = 0 := by
    rw [(q₁ y).fderiv,sub_self,map_zero,add_zero,sub_self]
  have first (x : E) (hx : x ∈ X) :
      ‖fderiv ℝ f x - fderiv ℝ q x‖ ≤ b*‖x-y‖ := by
    have h := cvX.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ ((h₂ z).sub (q₂ z)).hasFDerivWithinAt) hessian_bound hy hx
    simpa only [Pi.sub_apply,eq₁,sub_zero] using h
  have eq₀ : f y-q y = 0 := by simp [q,quadraticJet]
  have zero (x : E) (hx : x ∈ X) : ‖f x-q x‖ ≤ (b*r)*‖x-y‖ := by
    have h := cvX.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ ((h₁ z).sub (q₁ z)).hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [← (q₁ z).fderiv]
        exact (first z hz).trans (mul_le_mul_of_nonneg_left (dist_bound z hz) hb)) hy hx
    simpa only [Pi.sub_apply,eq₀,sub_zero] using h
  exact fun x hx ↦ ⟨zero x hx,first x hx,by rw [(q₂ x).fderiv]; exact hessian_bound x hx⟩

end
end CertificatePayoffs

#print axioms CertificatePayoffs.quadraticJet_error
