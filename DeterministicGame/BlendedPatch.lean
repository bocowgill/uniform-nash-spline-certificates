module

public import DeterministicGame.TransportedRow
public import DeterministicGame.SquaredPatchPartition
public import DeterministicGame.PatchDifferential

/-! # Smooth finite blends of nominal patch ranks -/

@[expose] public section

open StochasticGame Set Metric ContinuousLinearMap
open scoped ContDiff

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

theorem uniform_abs_bound {E J : Type*} [TopologicalSpace E] [Fintype J]
    {Q : Set E} (hQ : IsCompact Q) (f : J → E → ℝ) (hf : ∀ j, Continuous (f j)) :
    ∃ C ≥ (0:ℝ), ∀ j x, x ∈ Q → |f j x| ≤ C := by
  have each (j : J) : ∃ C ≥ (0:ℝ), ∀ x ∈ Q, |f j x| ≤ C := by
    obtain ⟨C,hC⟩ := (hQ.image (hf j).abs).bddAbove
    exact ⟨max C 0,le_max_right _ _,fun x hx ↦ (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hc using each
  exact ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ hC j),
    fun j x hx ↦ (hc j x hx).trans (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ j))⟩

variable {Q : Set (I → ℝ)} {ρ : ℝ} (P : SquaredPatchPartition (I → ℝ) Q ρ)
    {m : I → S → ℝ} (K : ∀ j : P.Index, NominalPatch G m (P.center j) ρ)

local instance blendPatchIndex : Fintype P.Index := P.finiteIndex

def patchWeight (j : P.Index) (x : I → ℝ) : ℝ := P.weightRoot j x ^ 2

def blendRank (s : S) (x : I → ℝ) : ℝ :=
  ∑ j, patchWeight P j x * (K j).rank s

theorem blendRank_nonneg (s : S) (x : I → ℝ) : 0 ≤ blendRank P K s x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) ((K j).nonneg s)

theorem blendRank_smooth (s : S) : ContDiff ℝ 2 (blendRank P K s) := by
  change ContDiff ℝ 2 (fun x ↦ ∑ j, patchWeight P j x * (K j).rank s)
  simpa only [Finset.sum_apply] using
    (ContDiff.sum (s := Finset.univ)
      (f := fun j : P.Index ↦ fun x ↦ patchWeight P j x * (K j).rank s)
      fun j _ ↦ ((P.smooth j).pow 2).mul contDiff_const : ContDiff ℝ 2 _)

omit [Fintype S] in
theorem patchWeight_local {j : P.Index} {x : I → ℝ} (hr : 0 < ρ)
    (hp : 0 < patchWeight P j x) (i : I) :
    |x i - P.center j i| ≤ ρ := by
  have nz : P.weightRoot j x ≠ 0 := by
    intro hz
    simp [patchWeight,hz] at hp
  have h := (dist_pi_lt_iff hr).1 (P.localSupport j x nz) i
  rw [Real.dist_eq] at h
  exact h.le

theorem blendRank_gradient_difference (s t : S) (x d : I → ℝ) (C D : ℝ) (hC : 0 ≤ C)
    (rank : ∀ j, |(K j).rank t - (K j).rank s| ≤ C*(K j).jump s t)
    (root : ∀ j, ‖fderiv ℝ (P.weightRoot j) x‖ ≤ D) :
    |fderiv ℝ (blendRank P K t) x d - fderiv ℝ (blendRank P K s) x d| ≤
      (C*(2*D)) * (∑ j, √(patchWeight P j x)*(K j).jump s t) * ‖d‖ := by
  have diff (j : P.Index) : DifferentiableAt ℝ (patchWeight P j) x :=
    ((P.smooth j).pow 2).differentiable (by norm_num) x
  have repr (u : S) : fderiv ℝ (blendRank P K u) x d =
      ∑ j, fderiv ℝ (patchWeight P j) x d * (K j).rank u := by
    unfold blendRank
    rw [fderiv_fun_sum (fun j _ ↦ (diff j).mul_const _),sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [(diff j).hasFDerivAt.mul_const ((K j).rank u) |>.fderiv]
    simp only [smul_apply,smul_eq_mul,mul_comm]
  rw [repr,repr,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  simpa only [abs_of_nonneg (norm_nonneg d)] using patch_gradient_difference
    (fun j ↦ fderiv ℝ (patchWeight P j) x d) (fun j ↦ (K j).rank s)
    (fun j ↦ (K j).rank t) (fun j ↦ (K j).jump s t) (fun j ↦ patchWeight P j x)
    C (2*D) ‖d‖ hC (fun j ↦ (K j).binary s t) rank
    (fun j ↦ by
      unfold patchWeight
      simpa only [abs_of_nonneg (norm_nonneg d)] using
        (derivative_of_square_bound (P.weightRoot j) (d := d)
          ((P.smooth j).differentiable (by norm_num) x) D (root j)))

#print axioms blendRank_gradient_difference

end
end DeterministicGame.RegionalOccupation
