module

public import CertificatePayoffs.CardinalSpline
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Cast.Order

/-! # Finite rational piecewise-polynomial representations on payoff boxes -/

@[expose] public section

namespace CertificatePayoffs

open Set

noncomputable section

/-- Coordinate endpoints of a closed rational box. Reversed endpoints are
allowed, so the intersection operation also represents empty boxes. -/
structure RationalBox (ι : Type*) where
  lower : ι → ℚ
  upper : ι → ℚ

namespace RationalBox

variable {ι : Type*}

/-- The box in real payoff space. -/
def realSet (B : RationalBox ι) : Set (ι → ℝ) :=
  {x | ∀ i, (B.lower i : ℝ) ≤ x i ∧ x i ≤ (B.upper i : ℝ)}

/-- Take the coordinatewise intersection. -/
def inter (B D : RationalBox ι) : RationalBox ι where
  lower i := max (B.lower i) (D.lower i)
  upper i := min (B.upper i) (D.upper i)

@[simp] theorem mem_inter (B D : RationalBox ι) (x : ι → ℝ) :
    x ∈ (B.inter D).realSet ↔ x ∈ B.realSet ∧ x ∈ D.realSet := by
  change (∀ i, ((max (B.lower i) (D.lower i) : ℚ) : ℝ) ≤ x i ∧
    x i ≤ ((min (B.upper i) (D.upper i) : ℚ) : ℝ)) ↔ _
  simp only [Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ⟨(h i).1.2, (h i).2.2⟩⟩
  · rintro ⟨hB, hD⟩ i
    exact ⟨⟨(hB i).1, (hD i).1⟩, ⟨(hB i).2, (hD i).2⟩⟩

variable [DecidableEq ι]

/-- Retain the part below the given coordinate plane. -/
def below (B : RationalBox ι) (i : ι) (q : ℚ) : RationalBox ι where
  lower := B.lower
  upper := Function.update B.upper i (min (B.upper i) q)

/-- Retain the part above the given coordinate plane. -/
def above (B : RationalBox ι) (i : ι) (q : ℚ) : RationalBox ι where
  lower := Function.update B.lower i (max (B.lower i) q)
  upper := B.upper

@[simp] theorem mem_below (B : RationalBox ι) (i : ι) (q : ℚ) (x : ι → ℝ) :
    x ∈ (B.below i q).realSet ↔ x ∈ B.realSet ∧ x i ≤ (q : ℝ) := by
  constructor
  · intro h
    have hi := h i
    change (B.lower i : ℝ) ≤ x i ∧
      x i ≤ ((Function.update B.upper i (min (B.upper i) q) i : ℚ) : ℝ) at hi
    rw [Function.update_self, Rat.cast_min, le_min_iff] at hi
    refine ⟨fun j ↦ ?_, hi.2.2⟩
    by_cases hj : j = i
    · subst j
      exact ⟨hi.1, hi.2.1⟩
    · simpa only [below, Function.update_of_ne hj] using h j
  · rintro ⟨h, hq⟩ j
    by_cases hj : j = i
    · subst j
      simpa only [below, Function.update_self, Rat.cast_min, le_min_iff] using
        And.intro (h i).1 (And.intro (h i).2 hq)
    · simpa only [below, Function.update_of_ne hj] using h j

@[simp] theorem mem_above (B : RationalBox ι) (i : ι) (q : ℚ) (x : ι → ℝ) :
    x ∈ (B.above i q).realSet ↔ x ∈ B.realSet ∧ (q : ℝ) ≤ x i := by
  constructor
  · intro h
    have hi := h i
    change ((Function.update B.lower i (max (B.lower i) q) i : ℚ) : ℝ) ≤ x i ∧
      x i ≤ (B.upper i : ℝ) at hi
    rw [Function.update_self, Rat.cast_max, max_le_iff] at hi
    refine ⟨fun j ↦ ?_, hi.1.2⟩
    by_cases hj : j = i
    · subst j
      exact ⟨hi.1.1, hi.2⟩
    · simpa only [above, Function.update_of_ne hj] using h j
  · rintro ⟨h, hq⟩ j
    by_cases hj : j = i
    · subst j
      simpa only [above, Function.update_self, Rat.cast_max, max_le_iff] using
        And.intro (And.intro (h i).1 hq) (h i).2
    · simpa only [above, Function.update_of_ne hj] using h j

end RationalBox

variable {ι : Type*}

open MvPolynomial

/-- Evaluate a rational payoff polynomial at a real payoff vector. -/
abbrev evalAt (x : ι → ℝ) : MvPolynomial ι ℚ →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) x

@[simp] theorem evalAt_C (x : ι → ℝ) (q : ℚ) :
    evalAt x (C q) = (q : ℝ) :=
  MvPolynomial.eval₂_C _ _ q

@[simp] theorem evalAt_X (x : ι → ℝ) (i : ι) :
    evalAt x (X i) = x i :=
  MvPolynomial.eval₂_X _ _ i

/-- A finite cover by rational boxes and rational polynomials. Every listed
polynomial agrees with the function on its box intersected with the domain. -/
def RationalPiecewiseOn (K : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (box : P → RationalBox ι) (poly : P → MvPolynomial ι ℚ),
    (∀ x ∈ K, ∃ j, x ∈ (box j).realSet) ∧
    (∀ j x, x ∈ K → x ∈ (box j).realSet → f x = evalAt x (poly j))

namespace RationalPiecewiseOn

variable {K L : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}

theorem of_polynomial (B : RationalBox ι) (p : MvPolynomial ι ℚ) :
    RationalPiecewiseOn B.realSet (fun x ↦ evalAt x p) :=
  ⟨Unit, inferInstance, fun _ ↦ B, fun _ ↦ p, fun _ hx ↦ ⟨(), hx⟩,
    fun _ _ _ _ ↦ rfl⟩

theorem const (B : RationalBox ι) (q : ℚ) :
    RationalPiecewiseOn B.realSet (fun _ ↦ (q : ℝ)) := by
  simpa only [evalAt_C] using of_polynomial B (C q)

theorem coordinate (B : RationalBox ι) (i : ι) :
    RationalPiecewiseOn B.realSet (fun x ↦ x i) := by
  simpa only [evalAt_X] using of_polynomial B (X i)

theorem mono (hf : RationalPiecewiseOn K f) (hLK : L ⊆ K) : RationalPiecewiseOn L f := by
  obtain ⟨P, fin, box, poly, cover, repr⟩ := hf
  exact ⟨P, fin, box, poly, fun x hx ↦ cover x (hLK hx),
    fun j x hx hb ↦ repr j x (hLK hx) hb⟩

theorem congr (hf : RationalPiecewiseOn K f) (hfg : EqOn f g K) : RationalPiecewiseOn K g := by
  obtain ⟨P, fin, box, poly, cover, repr⟩ := hf
  exact ⟨P, fin, box, poly, cover, fun j x hx hb ↦ (hfg hx).symm.trans (repr j x hx hb)⟩

private theorem combine (hf : RationalPiecewiseOn K f) (hg : RationalPiecewiseOn K g)
    (h : ℝ → ℝ → ℝ) (op : MvPolynomial ι ℚ → MvPolynomial ι ℚ → MvPolynomial ι ℚ)
    (heval : ∀ x p q, evalAt x (op p q) = h (evalAt x p) (evalAt x q)) :
    RationalPiecewiseOn K (fun x ↦ h (f x) (g x)) := by
  obtain ⟨P, pFin, pBox, pPoly, pCover, pRepr⟩ := hf
  obtain ⟨Q, qFin, qBox, qPoly, qCover, qRepr⟩ := hg
  refine ⟨P × Q, inferInstance, fun j ↦ (pBox j.1).inter (qBox j.2),
    fun j ↦ op (pPoly j.1) (qPoly j.2), ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp⟩ := pCover x hx
    obtain ⟨q, hq⟩ := qCover x hx
    exact ⟨(p, q), (RationalBox.mem_inter _ _ _).2 ⟨hp, hq⟩⟩
  · intro j x hx hj
    obtain ⟨hp, hq⟩ := (RationalBox.mem_inter _ _ _).1 hj
    exact (congrArg₂ h (pRepr _ _ hx hp) (qRepr _ _ hx hq)).trans (heval _ _ _).symm

theorem add (hf : RationalPiecewiseOn K f) (hg : RationalPiecewiseOn K g) :
    RationalPiecewiseOn K (fun x ↦ f x + g x) :=
  combine hf hg (· + ·) (· + ·) fun x p q ↦ map_add (evalAt x) p q

theorem sub (hf : RationalPiecewiseOn K f) (hg : RationalPiecewiseOn K g) :
    RationalPiecewiseOn K (fun x ↦ f x - g x) :=
  combine hf hg (· - ·) (· - ·) fun x p q ↦ map_sub (evalAt x) p q

theorem mul (hf : RationalPiecewiseOn K f) (hg : RationalPiecewiseOn K g) :
    RationalPiecewiseOn K (fun x ↦ f x * g x) :=
  combine hf hg (· * ·) (· * ·) fun x p q ↦ map_mul (evalAt x) p q

private def stepPolynomial (p : MvPolynomial ι ℚ) : MvPolynomial ι ℚ :=
  C 10 * p ^ 3 - C 15 * p ^ 4 + C 6 * p ^ 5

private theorem eval_stepPolynomial (p : MvPolynomial ι ℚ) (x : ι → ℝ) :
    evalAt x (stepPolynomial p) = CardinalSpline.smoothstep (evalAt x p) := by
  simp [stepPolynomial, CardinalSpline.smoothstep]

/-- A grid weight after translation and a positive rational rescaling of
one coordinate has at most four rational polynomial pieces. -/
theorem affine_weight (B : RationalBox ι) (i : ι) (c h : ℚ) (hh : 0 < h) :
    RationalPiecewiseOn B.realSet
      (fun x ↦ CardinalSpline.weight ((x i - (c : ℝ)) / (h : ℝ))) := by
  classical
  let A : MvPolynomial ι ℚ := (X i - C c) * C h⁻¹
  let box : Fin 4 → RationalBox ι
    | 0 => B.below i (c - h)
    | 1 => (B.above i (c - h)).below i c
    | 2 => (B.above i c).below i (c + h)
    | _ => B.above i (c + h)
  let poly : Fin 4 → MvPolynomial ι ℚ
    | 0 => 0
    | 1 => stepPolynomial (A + 1)
    | 2 => 1 - stepPolynomial A
    | _ => 0
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have evalA (x : ι → ℝ) : evalAt x A = (x i - (c : ℝ)) / (h : ℝ) := by
    simp [A, div_eq_mul_inv]
  refine ⟨Fin 4, inferInstance, box, poly, ?_, ?_⟩
  · intro x hx
    by_cases h₀ : x i ≤ ((c - h : ℚ) : ℝ)
    · exact ⟨0, (RationalBox.mem_below _ _ _ _).2 ⟨hx, h₀⟩⟩
    by_cases h₁ : x i ≤ (c : ℝ)
    · exact ⟨1, (RationalBox.mem_below _ _ _ _).2
        ⟨(RationalBox.mem_above _ _ _ _).2 ⟨hx, le_of_lt (not_le.mp h₀)⟩, h₁⟩⟩
    by_cases h₂ : x i ≤ ((c + h : ℚ) : ℝ)
    · exact ⟨2, (RationalBox.mem_below _ _ _ _).2
        ⟨(RationalBox.mem_above _ _ _ _).2 ⟨hx, le_of_lt (not_le.mp h₁)⟩, h₂⟩⟩
    · exact ⟨3, (RationalBox.mem_above _ _ _ _).2 ⟨hx, le_of_lt (not_le.mp h₂)⟩⟩
  · intro j x _ hj
    change CardinalSpline.weight ((x i - (c : ℝ)) / (h : ℝ)) = evalAt x (poly j)
    fin_cases j
    · have hf := ((RationalBox.mem_below B i (c - h) x).1 hj).2
      push_cast at hf
      have hnorm : (x i - (c : ℝ)) / (h : ℝ) ≤ -1 :=
        (div_le_iff₀ hp).2 (by linarith only [hf])
      rw [CardinalSpline.weight_of_le_neg_one hnorm]
      exact (map_zero (evalAt x)).symm
    · obtain ⟨h₀, h₁⟩ := (RationalBox.mem_below (B.above i (c - h)) i c x).1 hj
      have h₂ := ((RationalBox.mem_above B i (c - h) x).1 h₀).2
      push_cast at h₂
      have hnorm₀ : -1 ≤ (x i - (c : ℝ)) / (h : ℝ) :=
        (le_div_iff₀ hp).2 (by linarith only [h₂])
      have hnorm₁ : (x i - (c : ℝ)) / (h : ℝ) ≤ 0 :=
        (div_le_iff₀ hp).2 (by linarith only [h₁])
      rw [CardinalSpline.weight_left hnorm₀ hnorm₁]
      change _ = evalAt x (stepPolynomial (A + 1))
      rw [eval_stepPolynomial, map_add, map_one, evalA]
    · obtain ⟨h₀, h₁⟩ := (RationalBox.mem_below (B.above i c) i (c + h) x).1 hj
      have h₂ := ((RationalBox.mem_above B i c x).1 h₀).2
      push_cast at h₁
      have hnorm₀ : 0 ≤ (x i - (c : ℝ)) / (h : ℝ) :=
        (le_div_iff₀ hp).2 (by linarith only [h₂])
      have hnorm₁ : (x i - (c : ℝ)) / (h : ℝ) ≤ 1 :=
        (div_le_iff₀ hp).2 (by linarith only [h₁])
      rw [CardinalSpline.weight_right hnorm₀ hnorm₁]
      change _ = evalAt x (1 - stepPolynomial A)
      rw [map_sub, map_one, eval_stepPolynomial, evalA]
    · have hf := ((RationalBox.mem_above B i (c + h) x).1 hj).2
      push_cast at hf
      have hnorm : 1 ≤ (x i - (c : ℝ)) / (h : ℝ) :=
        (le_div_iff₀ hp).2 (by linarith only [hf])
      rw [CardinalSpline.weight_of_one_le hnorm]
      exact (map_zero (evalAt x)).symm

end RationalPiecewiseOn

end

end CertificatePayoffs
