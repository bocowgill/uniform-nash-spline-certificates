module

public import DeterministicGame.ParametricRootProfiles
public import DeterministicGame.ScalarSturmTarski

/-! # Sign profiles realized on the entire specialized real line -/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace DeterministicGame.ParametricRemainder

private theorem sameSign_eq {a b : ℝ} (h : SameSign a b) :
    SignType.sign a = SignType.sign b := by
  simp only [sign_apply, h.1, h.2]

private theorem tailSigns_left (p : ℝ[X]) :
    (tailSigns p).1 = SignType.sign (p.comp (-X)).leadingCoeff := by
  rw [leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0)]
  simp only [tailSigns, leadingCoeff_neg, leadingCoeff_X]
  rw [sign_mul, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  exact mul_comm _ _

private theorem tail_right_exists {J : Type} [Fintype J] (f : J → ℝ[X]) :
    ∃ t : ℝ, ∀ j, SignType.sign ((f j).eval t) = (tailSigns (f j)).2 := by
  classical
  obtain ⟨B, hB⟩ := List.exists_signs_atTop ((Finset.univ : Finset J).toList.map f)
  obtain ⟨t, ht⟩ := exists_gt B
  exact ⟨t, fun j ↦ hB _ (List.mem_map.2 ⟨j, by simp, rfl⟩) t ht⟩

private theorem tail_left_exists {J : Type} [Fintype J] (f : J → ℝ[X]) :
    ∃ t : ℝ, ∀ j, SignType.sign ((f j).eval t) = (tailSigns (f j)).1 := by
  classical
  obtain ⟨B, hB⟩ := List.exists_signs_atBot ((Finset.univ : Finset J).toList.map f)
  obtain ⟨t, ht⟩ := exists_lt B
  refine ⟨t, fun j ↦ (hB _ (List.mem_map.2 ⟨j, by simp, rfl⟩) t ht).trans ?_⟩
  simp only [tailSigns]
  rw [sign_mul, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  exact mul_comm _ _

open scoped Classical in
/-- A finite family of parameter tests preserves every simultaneously
realizable sign vector on the full real line. -/
theorem profiles_determined {A J : Type} [Fintype J] (P : J → (MvPolynomial A ℝ)[X]) :
    ∃ tests : Finset (MvPolynomial A ℝ), ∀ (x y : A → ℝ),
      (∀ f ∈ tests, SignType.sign (MvPolynomial.eval x f) = SignType.sign (MvPolynomial.eval y f)) →
      ∀ t : ℝ, ∃ u : ℝ, ∀ j,
        SignType.sign ((specializeAt y (P j)).eval u) = SignType.sign ((specializeAt x (P j)).eval t) := by
  classical
  let C (U : Finset J) := ∏ j ∈ U, P j
  let shapes (j : J) := (Finset.range ((P j).natDegree+1)).image (P j).coeff
  choose roots hroots using fun U : Finset J ↦ rootProfiles_determined scalarSturmTarski (C U) P
  choose turns hturns using fun U : Finset J ↦ rootProfiles_determined scalarSturmTarski (C U).derivative P
  refine ⟨Finset.univ.biUnion shapes ∪
    (Finset.univ : Finset (Finset J)).biUnion (fun U ↦ roots U ∪ turns U), ?_⟩
  intro x y agree t
  let f := fun j ↦ specializeAt x (P j)
  let g := fun j ↦ specializeAt y (P j)
  have hshape (j : J) : (f j = 0 ↔ g j = 0) ∧
      (f j).natDegree = (g j).natDegree ∧ tailSigns (f j) = tailSigns (g j) := by
    exact same_degree_and_signs (p := f j) (q := g j) (B := (P j).natDegree)
      natDegree_map_le natDegree_map_le (fun i hi ↦ by
        simp only [f, g, specializeAt, Polynomial.coeff_map]
        exact agree _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
          ⟨j, Finset.mem_univ j, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩)))
  let U := Finset.univ.filter (fun j ↦ f j ≠ 0)
  let c := specializeAt x (C U)
  let d := specializeAt y (C U)
  have hfx : c = ∏ j ∈ U, f j := by simp only [c, C, specializeAt, f, Polynomial.map_prod]
  have hgy : d = ∏ j ∈ U, g j := by simp only [d, C, specializeAt, g, Polynomial.map_prod]
  have hc : c ≠ 0 := by
    rw [hfx]
    exact Finset.prod_ne_zero_iff.2 (fun j hj ↦ (Finset.mem_filter.1 hj).2)
  have hd : d ≠ 0 := by
    rw [hgy]
    exact Finset.prod_ne_zero_iff.2 (fun j hj ↦ mt (hshape j).1.2 (Finset.mem_filter.1 hj).2)
  have factor (j : J) (hj : f j ≠ 0) : f j ∣ c := by
    rw [hfx]
    exact Finset.dvd_prod_of_mem f (Finset.mem_filter.2 ⟨Finset.mem_univ j,hj⟩)
  have specD (z : A → ℝ) : specializeAt z (C U).derivative = (specializeAt z (C U)).derivative := by
    simp only [specializeAt, Polynomial.derivative_map]
  let want := fun j ↦ SignType.sign ((f j).eval t)
  have right (h : ∀ j, want j = (tailSigns (f j)).2) : ∃ u, ∀ j, SignType.sign ((g j).eval u) = want j := by
    obtain ⟨u, hu⟩ := tail_right_exists g
    exact ⟨u, fun j ↦ (hu j).trans ((hshape j).2.2.symm ▸ (h j).symm)⟩
  have left (h : ∀ j, want j = (tailSigns (f j)).1) : ∃ u, ∀ j, SignType.sign ((g j).eval u) = want j := by
    obtain ⟨u, hu⟩ := tail_left_exists g
    exact ⟨u, fun j ↦ (hu j).trans ((hshape j).2.2.symm ▸ (h j).symm)⟩
  rcases polynomial_sign_witness_nonzero f c hc factor t with ⟨z, hz, he⟩ | h | h
  · have hz' : ∀ j, SignType.sign ((f j).eval z) = want j := fun j ↦ (sameSign_eq (he j)).symm
    rcases hz with hz | ⟨hcd, hz⟩
    · obtain ⟨v, _, hv⟩ := (hroots U x y hc hd (fun f hf ↦
        agree f (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨U, Finset.mem_univ U, Finset.mem_union_left _ hf⟩)))) want |>.1 ⟨z,hz,hz'⟩
      exact ⟨v, hv⟩
    · have hdd : d.derivative ≠ 0 := by
        intro hey
        -- Every factor has matching degree, so the carrier's degree matches too.
        have hsum : c.natDegree = d.natDegree := by
          rw [hfx, hgy, natDegree_prod U f (fun j hj ↦ (Finset.mem_filter.1 hj).2),
            natDegree_prod U g (fun j hj ↦ mt (hshape j).1.2 (Finset.mem_filter.1 hj).2)]
          exact Finset.sum_congr rfl (fun j _ ↦ (hshape j).2.1)
        exact hcd (derivative_eq_zero.2 (hsum.trans (derivative_eq_zero.1 hey)))
      have cp : specializeAt x (C U).derivative ≠ 0 := specD x ▸ hcd
      have dp : specializeAt y (C U).derivative ≠ 0 := specD y ▸ hdd
      have htz : (specializeAt x (C U).derivative).IsRoot z := specD x ▸ hz
      obtain ⟨v, _, hv⟩ := (hturns U x y cp dp (fun f hf ↦
        agree f (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨U, Finset.mem_univ U, Finset.mem_union_right _ hf⟩)))) want |>.1 ⟨z,htz,hz'⟩
      exact ⟨v, hv⟩
  · exact right (fun j ↦ sameSign_eq (h j))
  · exact left (fun j ↦ (sameSign_eq (h j)).trans (tailSigns_left (f j)).symm)

#print axioms profiles_determined

end DeterministicGame.ParametricRemainder
