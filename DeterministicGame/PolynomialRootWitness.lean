module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.Polynomial

/-! # Root and tail witnesses for a finite family of polynomial signs -/

@[expose] public section

open Set Polynomial
open scoped Polynomial

namespace DeterministicGame

/-- Equality of signs without encoding them as integer values. -/
def SameSign (x y : ℝ) : Prop :=
  (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

private theorem sameSign_on_rootFree {T : Set ℝ} (ht : IsPreconnected T) (p : ℝ[X])
    {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T)
    (free : ∀ t ∈ T, ¬ p.IsRoot t) :
    SameSign (p.eval x) (p.eval y) := by
  have no_cross {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T)
      (hle : p.eval u ≤ 0) (hge : 0 ≤ p.eval v) : False := by
    have h := (ht.image p.eval p.continuous.continuousOn).ordConnected.out
      (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (show 0 ∈ Icc (p.eval u) (p.eval v) from ⟨hle, hge⟩)
    obtain ⟨t, ht', he⟩ := h
    exact free t ht' he
  exact ⟨⟨fun hp ↦ lt_of_not_ge (fun hn ↦ no_cross hy hx hn hp.le),
          fun hp ↦ lt_of_not_ge (fun hn ↦ no_cross hx hy hn hp.le)⟩,
         ⟨fun hn ↦ lt_of_not_ge (fun hp ↦ no_cross hx hy hn.le hp),
          fun hn ↦ lt_of_not_ge (fun hp ↦ no_cross hy hx hn.le hp)⟩⟩

private theorem right_sign (p : ℝ[X]) (x : ℝ)
    (h : ∀ t, p.IsRoot t → t < x) :
    SameSign (p.eval x) p.leadingCoeff := by
  have hn : p ≠ 0 := fun hp ↦ (lt_irrefl x) (h x (by simp [hp, Polynomial.IsRoot]))
  have hc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  rcases lt_or_gt_of_ne hc with hm | hp
  · have he := Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos h hm.le
    exact ⟨⟨fun hh ↦ False.elim (hh.not_gt he), fun hh ↦ False.elim (hh.not_gt hm)⟩,
      ⟨fun _ ↦ hm, fun _ ↦ he⟩⟩
  · have he := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg h hp.le
    exact ⟨⟨fun _ ↦ hp, fun _ ↦ he⟩,
      ⟨fun hh ↦ False.elim (hh.not_gt he), fun hh ↦ False.elim (hh.not_gt hp)⟩⟩

private theorem left_sign (p : ℝ[X]) (x : ℝ)
    (h : ∀ t, p.IsRoot t → x < t) :
    SameSign (p.eval x) (p.comp (-X)).leadingCoeff := by
  have hr (t : ℝ) (ht : (p.comp (-X)).IsRoot t) : t < -x := by
    have hr' : p.IsRoot (-t) := by
      simpa only [Polynomial.IsRoot, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] using ht
    linarith only [h _ hr']
  simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg] using
    right_sign (p.comp (-X)) (-x) hr

private theorem nonzero_roots_finite (p : ℝ[X]) (hp : p ≠ 0) : {x | p.IsRoot x}.Finite := by
  classical
  refine p.roots.toFinset.finite_toSet.subset (fun _ hx ↦ ?_)
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx)

/-- For a common nonzero multiple of the nonzero inputs, each realized
sign vector is represented at a carrier root, at a derivative root between
two carrier roots, or by a leading-coefficient sign vector at a tail. -/
theorem polynomial_sign_witness_nonzero {A : Type} (f : A → ℝ[X]) (p : ℝ[X]) (hp : p ≠ 0)
    (contains : ∀ j, f j ≠ 0 → f j ∣ p) (x : ℝ) :
    (∃ y, (p.IsRoot y ∨ (p.derivative ≠ 0 ∧ p.derivative.IsRoot y)) ∧
      ∀ j, SameSign ((f j).eval x) ((f j).eval y)) ∨
    (∀ j, SameSign ((f j).eval x) (f j).leadingCoeff) ∨
    (∀ j, SameSign ((f j).eval x) ((f j).comp (-X)).leadingCoeff) := by
  classical
  by_cases hx : p.IsRoot x
  · exact Or.inl ⟨x, Or.inl hx, fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
  have share (j : A) (hn : f j ≠ 0) (t : ℝ) (hz : (f j).IsRoot t) : p.IsRoot t :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (contains j hn) hz
  let left := {y | p.IsRoot y ∧ y < x}
  let right := {y | p.IsRoot y ∧ x < y}
  by_cases hl : left.Nonempty
  · by_cases hr : right.Nonempty
    · have hleft : left.Finite := (nonzero_roots_finite p hp).subset (fun _ hh ↦ hh.1)
      have hright : right.Finite := (nonzero_roots_finite p hp).subset (fun _ hh ↦ hh.1)
      obtain ⟨l, hll, hmax⟩ := Set.exists_max_image left id hleft hl
      obtain ⟨r, hrr, hmin⟩ := Set.exists_min_image right id hright hr
      have hxi : x ∈ Ioo l r := ⟨hll.2, hrr.2⟩
      have hfree (z : ℝ) (hz : z ∈ Ioo l r) (hrz : p.IsRoot z) : False := by
        rcases lt_trichotomy z x with h | he | h
        · exact hz.1.not_ge (hmax z ⟨hrz, h⟩)
        · exact hx (he ▸ hrz)
        · exact hz.2.not_ge (hmin z ⟨hrz, h⟩)
      have he : p.eval l = p.eval r := hll.1.trans hrr.1.symm
      obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_zero (hxi.1.trans hxi.2) p.continuous.continuousOn he
      rw [p.deriv] at hy'
      have hder : p.derivative ≠ 0 := by
        intro h
        have hc := eq_C_of_derivative_eq_zero h
        have hz := hll.1
        rw [IsRoot, hc, eval_C] at hz
        exact hp (hc.trans (by rw [hz, map_zero]))
      refine Or.inl ⟨y, Or.inr ⟨hder, hy'⟩, fun j ↦ ?_⟩
      by_cases h : f j = 0
      · simp [h, SameSign]
      · exact sameSign_on_rootFree isPreconnected_Ioo (f j) hxi hy
          (fun z hz hroot ↦ hfree z hz (share j h z hroot))
    · refine Or.inr (Or.inl fun j ↦ ?_)
      by_cases h : f j = 0
      · simp [h, SameSign]
      · exact right_sign (f j) x fun y hy ↦ lt_of_not_ge fun hyx ↦
          (hyx.eq_or_lt.elim (fun he ↦ hx (he ▸ share j h y hy))
            (fun hlt ↦ hr ⟨y, share j h y hy, hlt⟩))
  · refine Or.inr (Or.inr fun j ↦ ?_)
    by_cases h : f j = 0
    · simp [h, SameSign]
    · exact left_sign (f j) x fun y hy ↦ lt_of_not_ge fun hyx ↦
        (hyx.eq_or_lt.elim (fun he ↦ hx (he.symm ▸ share j h y hy))
          (fun hlt ↦ hl ⟨y, share j h y hy, hlt⟩))

/-- The root and tail witness theorem without the derivative nonzero witness. -/
theorem polynomial_sign_witness {A : Type} (f : A → ℝ[X]) (p : ℝ[X]) (hp : p ≠ 0)
    (contains : ∀ j, f j ≠ 0 → f j ∣ p) (x : ℝ) :
    (∃ y, (p.IsRoot y ∨ p.derivative.IsRoot y) ∧
      ∀ j, SameSign ((f j).eval x) ((f j).eval y)) ∨
    (∀ j, SameSign ((f j).eval x) (f j).leadingCoeff) ∨
    (∀ j, SameSign ((f j).eval x) ((f j).comp (-X)).leadingCoeff) := by
  rcases polynomial_sign_witness_nonzero f p hp contains x with ⟨y, hy, he⟩ | h
  · exact Or.inl ⟨y, hy.imp id And.right, he⟩
  · exact Or.inr h


#print axioms polynomial_sign_witness

end DeterministicGame
