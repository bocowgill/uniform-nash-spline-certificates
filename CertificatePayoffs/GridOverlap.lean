module

public import CertificatePayoffs.GridPatchAgreement
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Overlap of the closed supports of a tensor grid -/

@[expose] public section

open Filter
open scoped Topology

namespace CertificatePayoffs.GridWeights

noncomputable section

variable {I : Type*} [Fintype I]

open scoped Classical in
/-- At most three centers on each axis can be within one mesh of a point.
Using closed supports counts all centers needed for derivative bounds. -/
theorem card_closed_support (B : RationalBox I) (h : ℚ) (hh : 0 < h) (x : I → ℝ) :
    Fintype.card {k : GridPoint B h // dist x (gridCenter B h k) ≤ (h : ℝ)} ≤
      3 ^ Fintype.card I := by
  classical
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let center (i : I) := ⌊x i / (h : ℝ)⌋ - 1
  let K := {k : GridPoint B h // dist x (gridCenter B h k) ≤ (h : ℝ)}
  have inside (k : K) (i : I) : center i ≤ (k.val i : ℤ) ∧ (k.val i : ℤ) < center i+3 := by
    have hi := (dist_pi_le_iff hp.le).1 k.property i
    rw [Real.dist_eq, abs_le] at hi
    change -(h : ℝ) ≤ x i - (h : ℝ) * ((k.val i : ℤ) : ℝ) ∧
      x i - (h : ℝ) * ((k.val i : ℤ) : ℝ) ≤ (h : ℝ) at hi
    have lo : x i/(h : ℝ) ≤ ((k.val i : ℤ) : ℝ)+1 := by
      apply (div_le_iff₀ hp).2
      linarith only [hi.2]
    have up : ((k.val i : ℤ) : ℝ)-1 ≤ x i/(h : ℝ) := by
      apply (le_div_iff₀ hp).2
      linarith only [hi.1]
    have hf₀ := Int.floor_le (x i/(h : ℝ))
    have hf₁ := Int.lt_floor_add_one (x i/(h : ℝ))
    dsimp only [center]
    constructor
    · exact_mod_cast
        (show ((⌊x i/(h : ℝ)⌋ : ℤ) : ℝ)-1 ≤ ((k.val i : ℤ) : ℝ) from by
          linarith only [hf₀,lo])
    · exact_mod_cast
        (show ((k.val i : ℤ) : ℝ) < ((⌊x i/(h : ℝ)⌋ : ℤ) : ℝ)-1+3 from by
          linarith only [hf₁,up])
  let code (k : K) (i : I) : Fin 3 :=
    ⟨((k.val i : ℤ)-center i).toNat, by have b := inside k i; omega⟩
  have injective : Function.Injective code := by
    intro k l he
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have e := congrArg Fin.val (congrFun he i)
    change ((k.val i : ℤ)-center i).toNat = ((l.val i : ℤ)-center i).toNat at e
    have hk := (inside k i).1
    have hl := (inside l i).1
    omega
  have count := Fintype.card_le_of_injective code injective
  simpa only [Fintype.card_fun, Fintype.card_fin] using count

/-- A tensor weight and all its derivatives vanish locally outside the
closed support box. -/
theorem tensorWeight_eventually_zero (B : RationalBox I) (h : ℚ) (hh : 0 < h)
    (k : GridPoint B h) {x : I → ℝ} (outside : (h : ℝ) < dist x (gridCenter B h k)) :
    tensorWeight B h k =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have neigh : ∀ᶠ y in 𝓝 x, (h : ℝ) < dist y (gridCenter B h k) :=
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds outside)
  filter_upwards [neigh] with y hy
  by_contra nz
  exact (not_lt_of_ge (tensorWeight_ne_zero_support B h hh k y nz)) hy

theorem tensorWeight_derivs_zero (B : RationalBox I) (h : ℚ) (hh : 0 < h)
    (k : GridPoint B h) {x : I → ℝ} (outside : (h : ℝ) < dist x (gridCenter B h k)) :
    tensorWeight B h k x = 0 ∧ fderiv ℝ (tensorWeight B h k) x = 0 ∧
      fderiv ℝ (fderiv ℝ (tensorWeight B h k)) x = 0 := by
  have he := tensorWeight_eventually_zero B h hh k outside
  refine ⟨he.eq_of_nhds, ?_, ?_⟩
  · rw [he.fderiv_eq]
    simp
  · rw [(he.fderiv).fderiv_eq]
    simp

end
end CertificatePayoffs.GridWeights

#print axioms CertificatePayoffs.GridWeights.card_closed_support
#print axioms CertificatePayoffs.GridWeights.tensorWeight_derivs_zero
