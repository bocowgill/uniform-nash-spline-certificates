module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-! # Eventual monotonicity from a unary sign condition -/

@[expose] public section

open Filter Set
open scoped Topology Polynomial

namespace DeterministicGame

/-- At a right local minimum, the curve stays weakly above its current
value for a positive distance to the right. -/
def RightLocalMinimum (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d > 0, ∀ y ∈ Ioo x (x + d), f x ≤ f y

/-- A continuous curve with a common right-local-minimum test on an open
interval is monotone there. A small linear tilt handles flat maxima. -/
theorem monotoneOn_of_rightLocalMinimum {f : ℝ → ℝ} {l r : ℝ}
    (hc : ContinuousOn f (Ioo l r))
    (hf : ∀ x ∈ Ioo l r, RightLocalMinimum f x) :
    MonotoneOn f (Ioo l r) := by
  intro a ha b hb hab
  by_contra! h
  have hab' : a < b := lt_of_le_of_ne hab (fun h' ↦ by subst b; exact (lt_irrefl _) h)
  let k := (f a - f b) / (2 * (b - a))
  have hk : 0 < k := div_pos (sub_pos.mpr h) (mul_pos (by norm_num) (sub_pos.mpr hab'))
  let g (x : ℝ) := f x + k * x
  have hg : g b < g a := by
    have he : k * (2 * (b - a)) = f a - f b :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab'.ne'))
    dsimp only [g]
    nlinarith only [he, h]
  have hsub : Icc a b ⊆ Ioo l r := fun _ hy ↦ ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
  have hcg : ContinuousOn g (Icc a b) :=
    (hc.mono hsub).add (continuous_const.mul continuous_id).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩ hcg
  have hxb : x < b := hx.2.lt_of_ne (fun he ↦ hg.not_ge (he ▸ hmax ⟨le_rfl, hab⟩))
  obtain ⟨d, hd, hlocal⟩ := hf x (hsub hx)
  let y := (x + min b (x + d)) / 2
  have hxy : x < y := by dsimp [y]; linarith only [lt_min hxb (lt_add_of_pos_right _ hd)]
  have hymin : y < min b (x + d) := by
    dsimp [y]
    linarith only [lt_min hxb (lt_add_of_pos_right _ hd)]
  have hyb : y ∈ Icc a b := ⟨hx.1.trans hxy.le, (hymin.trans_le (min_le_left _ _)).le⟩
  have hy : f x ≤ f y := hlocal y ⟨hxy, hymin.trans_le (min_le_right _ _)⟩
  have hgy : g x < g y := add_lt_add_of_le_of_lt hy (mul_lt_mul_of_pos_left hxy hk)
  exact hgy.not_ge (hmax hyb)

/-- If every point of the interval fails the same test, an increase would
give an attained minimum before the right endpoint and hence a witness. -/
theorem antitoneOn_of_not_rightLocalMinimum {f : ℝ → ℝ} {l r : ℝ}
    (hc : ContinuousOn f (Ioo l r))
    (hf : ∀ x ∈ Ioo l r, ¬ RightLocalMinimum f x) :
    AntitoneOn f (Ioo l r) := by
  intro a ha b hb hab
  by_contra! h
  have hsub : Icc a b ⊆ Ioo l r := fun _ hy ↦ ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab⟩ (hc.mono hsub)
  have hxb : x < b := hx.2.lt_of_ne (fun he ↦ h.not_ge (he ▸ hmin ⟨le_rfl, hab⟩))
  apply hf x (hsub hx)
  refine ⟨b - x, sub_pos.mpr hxb, fun y hy ↦ hmin ⟨hx.1.trans hy.1.le, ?_⟩⟩
  linarith only [hy.2]

/-- A finite Boolean combination of strict positive polynomial tests in
one variable. Equality and non-strict tests can be expressed by negation. -/
inductive UnarySignSet : Set ℝ → Prop
  | positive (p : ℝ[X]) : UnarySignSet {x | 0 < p.eval x}
  | complement {A : Set ℝ} : UnarySignSet A → UnarySignSet Aᶜ
  | intersect {A B : Set ℝ} : UnarySignSet A → UnarySignSet B → UnarySignSet (A ∩ B)

/-- A set either contains or avoids an entire open interval immediately
to the right of zero. -/
def StabilizesAtZero (A : Set ℝ) : Prop :=
  ∃ d > 0, (Ioo 0 d ⊆ A) ∨ (Ioo 0 d ⊆ Aᶜ)

private theorem polynomial_sign_stabilizes (p : ℝ[X]) :
    StabilizesAtZero {x | 0 < p.eval x} := by
  classical
  by_cases hz : p = 0
  · refine ⟨1, zero_lt_one, Or.inr (fun x _ ↦ ?_)⟩
    simp [hz]
  let roots := {x : ℝ | 0 < x ∧ p.IsRoot x}
  have hfin : roots.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset ?_
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr hx.2)
  have h0 : (0 : ℝ) ∈ rootsᶜ := fun h ↦ (lt_irrefl 0) h.1
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hfin.isClosed.isOpen_compl 0 h0
  have hn (x : ℝ) (hx : x ∈ Ioo 0 d) : p.eval x ≠ 0 := by
    intro he
    apply hball (a := x) _ ⟨hx.1, he⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2
  let m := d / 2
  have hm : m ∈ Ioo 0 d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have huv (x y : ℝ) (hx : x ∈ Ioo 0 d) (hy : y ∈ Ioo 0 d)
      (hx' : p.eval x ≤ 0) (hy' : 0 ≤ p.eval y) : False := by
    have he : (0 : ℝ) ∈ p.eval '' Ioo 0 d :=
      (isPreconnected_Ioo.image p.eval p.continuous.continuousOn).ordConnected.out
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hx', hy'⟩
    obtain ⟨z, hz', he'⟩ := he
    exact hn z hz' he'
  refine ⟨d, hd, ?_⟩
  by_cases hp : 0 < p.eval m
  · exact Or.inl fun x hx ↦ lt_of_not_ge fun h ↦ huv x m hx hm h hp.le
  · exact Or.inr fun x hx h ↦ huv m x hm hx (le_of_not_gt hp) (le_of_lt h)

theorem UnarySignSet.stabilizes {A : Set ℝ} (h : UnarySignSet A) :
    StabilizesAtZero A := by
  induction h with
  | positive p => exact polynomial_sign_stabilizes p
  | complement _ ih =>
    obtain ⟨d, hd, hl | hr⟩ := ih
    · exact ⟨d, hd, Or.inr (by simpa using hl)⟩
    · exact ⟨d, hd, Or.inl hr⟩
  | intersect _ _ ih₁ ih₂ =>
    obtain ⟨d, hd, hl | hr⟩ := ih₁
    · obtain ⟨e, he, hu | hv⟩ := ih₂
      · exact ⟨min d e, lt_min hd he, Or.inl fun x hx ↦
          ⟨hl ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩,
            hu ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩⟩⟩
      · exact ⟨e, he, Or.inr fun x hx h ↦ hv hx h.2⟩
    · exact ⟨d, hd, Or.inr fun x hx h ↦ hr hx h.1⟩

/-- Only a unary sign description of the right-local-minimum set is
needed. The continuous curve itself may be given by an implicit graph. -/
theorem eventually_monotone_of_unary_rightMinimum {f : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn f (Ioo 0 r))
    (signs : UnarySignSet {x | RightLocalMinimum f x}) :
    ∃ d > 0, MonotoneOn f (Ioo 0 d) ∨ AntitoneOn f (Ioo 0 d) := by
  obtain ⟨d, hd, h⟩ := signs.stabilizes
  have hr' : Ioo 0 (min r d) ⊆ Ioo 0 r := Ioo_subset_Ioo_right (min_le_left _ _)
  have hd' : Ioo 0 (min r d) ⊆ Ioo 0 d := Ioo_subset_Ioo_right (min_le_right _ _)
  rcases h with h | h
  · exact ⟨min r d, lt_min hr hd, Or.inl
      (monotoneOn_of_rightLocalMinimum (hc.mono hr') (fun x hx ↦ h (hd' hx)))⟩
  · exact ⟨min r d, lt_min hr hd, Or.inr
      (antitoneOn_of_not_rightLocalMinimum (hc.mono hr') (fun x hx ↦ h (hd' hx)))⟩

#print axioms eventually_monotone_of_unary_rightMinimum

end DeterministicGame
