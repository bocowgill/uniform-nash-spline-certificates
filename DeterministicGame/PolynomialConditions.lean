module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Ordered-field conditions with finitely many real quantifiers -/

@[expose] public section

open Set

namespace DeterministicGame

/-- A real-valued expression represented by a multivariate polynomial. -/
def PolynomialExpression {A : Type} (f : (A → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial A ℝ, ∀ x, MvPolynomial.eval x p = f x

namespace PolynomialExpression

variable {A : Type} {f g : (A → ℝ) → ℝ}

theorem constant (c : ℝ) : PolynomialExpression (fun _ : A → ℝ ↦ c) :=
  ⟨MvPolynomial.C c, fun x ↦ MvPolynomial.eval_C (f := x) c⟩

theorem coordinate (a : A) : PolynomialExpression (fun x : A → ℝ ↦ x a) :=
  ⟨MvPolynomial.X a, fun x ↦ MvPolynomial.eval_X (f := x) a⟩

theorem reindex {B : Type} (hf : PolynomialExpression f) (r : A → B) :
    PolynomialExpression (fun x : B → ℝ ↦ f (fun a ↦ x (r a))) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨MvPolynomial.rename r p, fun x ↦ by rw [MvPolynomial.eval_rename]; exact hp _⟩

theorem add (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialExpression (fun x ↦ f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x ↦ by rw [map_add, hp, hq]⟩

theorem sub (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialExpression (fun x ↦ f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x ↦ by rw [map_sub, hp, hq]⟩

theorem mul (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialExpression (fun x ↦ f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x ↦ by rw [map_mul, hp, hq]⟩

theorem sum {B : Type} (s : Finset B) {f : B → (A → ℝ) → ℝ}
    (hf : ∀ b ∈ s, PolynomialExpression (f b)) :
    PolynomialExpression (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (A := A) 0
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

theorem prod {B : Type} (s : Finset B) {f : B → (A → ℝ) → ℝ}
    (hf : ∀ b ∈ s, PolynomialExpression (f b)) :
    PolynomialExpression (fun x ↦ ∏ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (A := A) 1
  | @insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self _ _)).mul
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

end PolynomialExpression

/-- A finite ordered-field formula interpreted on a real coordinate space.
Quantification is over finite blocks of scalar variables. -/
inductive PolynomialCondition : (A : Type) → Set (A → ℝ) → Prop
  | positive {A : Type} {f : (A → ℝ) → ℝ} (hf : PolynomialExpression f) :
      PolynomialCondition A {x | 0 < f x}
  | complement {A : Type} {T : Set (A → ℝ)} :
      PolynomialCondition A T → PolynomialCondition A Tᶜ
  | intersect {A : Type} {T U : Set (A → ℝ)} :
      PolynomialCondition A T → PolynomialCondition A U → PolynomialCondition A (T ∩ U)
  | forAll {A B : Type} [Finite B] {T : Set ((A ⊕ B) → ℝ)} :
      PolynomialCondition (A ⊕ B) T → PolynomialCondition A {x | ∀ y, Sum.elim x y ∈ T}

namespace PolynomialCondition

variable {A B : Type} {T U : Set (A → ℝ)} {f g : (A → ℝ) → ℝ}

theorem congr (hT : PolynomialCondition A T) (h : ∀ x, x ∈ T ↔ x ∈ U) :
    PolynomialCondition A U := by
  rwa [← Set.ext h]

theorem strict (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialCondition A {x | f x < g x} :=
  (positive (hg.sub hf)).congr fun x ↦ (show 0 < g x - f x ↔ f x < g x from sub_pos)

theorem weak (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialCondition A {x | f x ≤ g x} :=
  (strict hg hf).complement.congr fun x ↦ (show ¬g x < f x ↔ f x ≤ g x from not_lt)

theorem equal (hf : PolynomialExpression f) (hg : PolynomialExpression g) :
    PolynomialCondition A {x | f x = g x} :=
  ((weak hf hg).intersect (weak hg hf)).congr fun _ ↦
    ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

theorem deduct (hT : PolynomialCondition A T) (hU : PolynomialCondition A U) :
    PolynomialCondition A {x | x ∈ T → x ∈ U} :=
  (hT.intersect hU.complement).complement.congr fun _ ↦ by simp

theorem disjoin (hT : PolynomialCondition A T) (hU : PolynomialCondition A U) :
    PolynomialCondition A {x | x ∈ T ∨ x ∈ U} :=
  (hT.complement.intersect hU.complement).complement.congr fun x ↦ by
    classical
    by_cases hx : x ∈ T <;> simp [hx]

theorem existsBlock [Finite B] {R : Set ((A ⊕ B) → ℝ)}
    (hR : PolynomialCondition (A ⊕ B) R) :
    PolynomialCondition A {x | ∃ y, Sum.elim x y ∈ R} :=
  hR.complement.forAll.complement.congr fun _ ↦ by simp

theorem finiteAll (s : Finset B) {R : B → Set (A → ℝ)}
    (hR : ∀ b ∈ s, PolynomialCondition A (R b)) :
    PolynomialCondition A {x | ∀ b ∈ s, x ∈ R b} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (positive (PolynomialExpression.constant (A := A) 1)).congr
    intro x
    simp
  | @insert b s hb ih =>
    refine ((hR b (Finset.mem_insert_self _ _)).intersect
      (ih fun c hc ↦ hR c (Finset.mem_insert_of_mem hc))).congr ?_
    intro x
    simp

theorem allFinite [Fintype B] {R : B → Set (A → ℝ)}
    (hR : ∀ b, PolynomialCondition A (R b)) :
    PolynomialCondition A {x | ∀ b, x ∈ R b} :=
  (finiteAll Finset.univ fun b _ ↦ hR b).congr fun _ ↦ by simp

theorem existsFinite [Fintype B] {R : B → Set (A → ℝ)}
    (hR : ∀ b, PolynomialCondition A (R b)) :
    PolynomialCondition A {x | ∃ b, x ∈ R b} :=
  (allFinite fun b ↦ (hR b).complement).complement.congr fun _ ↦ by simp

end PolynomialCondition

end DeterministicGame
