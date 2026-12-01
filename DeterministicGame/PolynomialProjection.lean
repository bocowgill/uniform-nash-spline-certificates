module

public import DeterministicGame.ParametricProfiles
public import DeterministicGame.DiscountFormula
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Fintype.Option

/-! # Projection of polynomial sign conditions over finite real blocks -/

@[expose] public section

open Set

namespace DeterministicGame

/-- Membership is determined by finitely many polynomial signs. -/
def SignDetermined {A : Type} (S : Set (A → ℝ)) : Prop :=
  ∃ tests : Finset (MvPolynomial A ℝ), ∀ x y : A → ℝ,
    (∀ f ∈ tests, SignType.sign (MvPolynomial.eval x f) = SignType.sign (MvPolynomial.eval y f)) →
    (x ∈ S ↔ y ∈ S)

namespace SignDetermined

variable {A B : Type} {S T : Set (A → ℝ)}

theorem congr (h : SignDetermined S) (he : ∀ x, x ∈ S ↔ x ∈ T) : SignDetermined T := by
  rwa [← Set.ext he]

theorem complement (h : SignDetermined S) : SignDetermined Sᶜ := by
  obtain ⟨tests, hs⟩ := h
  exact ⟨tests, fun x y hxy ↦ not_congr (hs x y hxy)⟩

open scoped Classical in
theorem intersect (hS : SignDetermined S) (hT : SignDetermined T) :
    SignDetermined (S ∩ T) := by
  classical
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hT
  refine ⟨u ∪ v, fun x y hxy ↦ ?_⟩
  exact and_congr (hu x y (fun f hf ↦ hxy f (Finset.mem_union_left _ hf)))
    (hv x y (fun f hf ↦ hxy f (Finset.mem_union_right _ hf)))

open scoped Classical in
theorem precomp (h : SignDetermined S) (f : A → B) :
    SignDetermined {x : B → ℝ | x ∘ f ∈ S} := by
  classical
  obtain ⟨tests, hT⟩ := h
  refine ⟨tests.image (MvPolynomial.rename f), fun x y agree ↦ hT _ _ fun q hq ↦ ?_⟩
  have he := agree _ (Finset.mem_image.2 ⟨q,hq,rfl⟩)
  simpa only [MvPolynomial.eval_rename] using he

open scoped Classical in
/-- Eliminate a single scalar by preserving all realizable sign profiles. -/
theorem project_scalar {T : Set (Option A → ℝ)} (h : SignDetermined T) :
    SignDetermined {x : A → ℝ | ∃ t : ℝ, (fun o ↦ o.elim t x) ∈ T} := by
  classical
  obtain ⟨tests, hT⟩ := h
  let P (j : tests) := MvPolynomial.optionEquivLeft ℝ A (j : MvPolynomial (Option A) ℝ)
  obtain ⟨newTests, transfer⟩ := ParametricRemainder.profiles_determined P
  refine ⟨newTests, fun x y agree ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := transfer x y agree t
    refine ⟨u, (hT _ _ (fun f hf ↦ ?_)).1 ht⟩
    simpa only [MvPolynomial.optionEquivLeft_elim_eval, P, ParametricRemainder.specializeAt] using
      (hu ⟨f,hf⟩).symm
  · rintro ⟨u, hu⟩
    obtain ⟨t, ht⟩ := transfer y x (fun f hf ↦ (agree f hf).symm) u
    refine ⟨t, (hT _ _ (fun f hf ↦ ?_)).1 hu⟩
    simpa only [MvPolynomial.optionEquivLeft_elim_eval, P, ParametricRemainder.specializeAt] using
      (ht ⟨f,hf⟩).symm

private def splitLast : A ⊕ Option B → Option (A ⊕ B)
  | .inl a => some (.inl a)
  | .inr none => none
  | .inr (some b) => some (.inr b)

/-- Eliminate any finite block of real quantifiers, including the empty one. -/
theorem project_block [Finite B] {T : Set ((A ⊕ B) → ℝ)} (h : SignDetermined T) :
    SignDetermined {x : A → ℝ | ∃ y : B → ℝ, Sum.elim x y ∈ T} := by
  revert T
  have aux (B : Type) [Finite B] : ∀ T : Set ((A ⊕ B) → ℝ),
      SignDetermined T → SignDetermined {x : A → ℝ | ∃ y : B → ℝ, Sum.elim x y ∈ T} := by
    apply Finite.induction_empty_option (P := fun B ↦ ∀ T : Set ((A ⊕ B) → ℝ),
      SignDetermined T → SignDetermined {x : A → ℝ | ∃ y : B → ℝ, Sum.elim x y ∈ T}) _ _ _ B
    · intro B C e ih T hT
      let f : A ⊕ C → A ⊕ B := Sum.map id e.symm
      refine (ih _ (hT.precomp f)).congr fun x ↦ ?_
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y ∘ e.symm, ?_⟩
        change Sum.elim x y ∘ f ∈ T at hy
        have he : Sum.elim x y ∘ f = Sum.elim x (y ∘ e.symm) := by
          funext a
          cases a <;> rfl
        rwa [← he]
      · rintro ⟨z, hz⟩
        refine ⟨z ∘ e, ?_⟩
        have he : Sum.elim x (z ∘ e) ∘ f = Sum.elim x z := by
          funext a
          cases a <;> simp [f]
        change Sum.elim x (z ∘ e) ∘ f ∈ T
        rwa [he]
    · intro T hT
      let f : A ⊕ PEmpty → A := Sum.elim id PEmpty.elim
      refine (hT.precomp f).congr fun x ↦ ?_
      have he (v : PEmpty → ℝ) : x ∘ f = Sum.elim x v := by
        funext a
        rcases a with a | a
        · rfl
        · exact a.elim
      constructor
      · intro hx
        exact ⟨PEmpty.elim, he _ ▸ hx⟩
      · rintro ⟨v, hv⟩
        change x ∘ f ∈ T
        rwa [he v]
    · intro B _ ih T hT
      refine (ih _ ((hT.precomp splitLast).project_scalar)).congr fun x ↦ ?_
      constructor
      · rintro ⟨v,t,hv⟩
        refine ⟨fun o ↦ o.elim t v, ?_⟩
        change (fun o : Option (A ⊕ B) ↦ o.elim t (Sum.elim x v)) ∘ splitLast ∈ T at hv
        convert hv using 1
        funext s
        rcases s with a | (_ | b) <;> rfl
      · rintro ⟨u, hu⟩
        refine ⟨fun b ↦ u (some b), u none, ?_⟩
        change (fun o : Option (A ⊕ B) ↦ o.elim (u none) (Sum.elim x (fun b ↦ u (some b)))) ∘ splitLast ∈ T
        convert hu using 1
        funext s
        rcases s with a | (_ | b) <;> rfl
  exact fun {_} ↦ aux B _

end SignDetermined

open scoped Classical in
/-- Quantified polynomial conditions are determined by finitely many
quantifier-free polynomial tests. -/
theorem signDetermined_of_polynomialCondition {A : Type} {T : Set (A → ℝ)}
    (h : PolynomialCondition A T) : SignDetermined T := by
  classical
  induction h with
  | @positive A f hf =>
    obtain ⟨p, hp⟩ := hf
    refine ⟨{p}, fun x y agree ↦ ?_⟩
    change 0 < f x ↔ 0 < f y
    rw [← hp x, ← hp y, ← sign_eq_one_iff, ← sign_eq_one_iff]
    exact congrArg (fun s : SignType ↦ s = 1) (agree p (Finset.mem_singleton_self _)) ▸ Iff.rfl
  | complement _ ih => exact ih.complement
  | intersect _ _ ih₁ ih₂ => exact ih₁.intersect ih₂
  | @forAll A B _ T _ ih =>
    exact (ih.complement.project_block.complement).congr (fun x ↦ by simp)

#print axioms signDetermined_of_polynomialCondition

end DeterministicGame
