module

public import DeterministicGame.PatchPriceEquality

/-! # A finite patch rank and its nominal class equality -/

@[expose] public section

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

open FiniteControl

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

/-- The two properties of a finite patch used by transport. The rank
pays for crossing classes, and the price is constant inside a class. -/
structure NominalPatch (G : Game I S) (m : I → S → ℝ)
    (center : I → ℝ) (radius : ℝ) where
  rank : S → ℝ
  jump : S → S → ℝ
  nonneg : ∀ s, 0 ≤ rank s
  binary : ∀ s t, jump s t = 0 ∨ jump s t = 1
  rankEq : ∀ s t, jump s t = 0 → rank s = rank t
  priceEq : ∀ M s t, s ≠ t → jump s t = 0 →
    ∀ w : I → ℝ, (∀ i, center i+4*radius ≤ w i) →
      w ∈ orthant m s ∧ w ∈ orthant m t ∧
      rightNominalPrice (G := G) M m s w = rightNominalPrice (G := G) M m t w
  drift : ∀ s (x : WeightIndex G s → ℝ), LegalWeight G s x →
    (∀ i, m i s ≤ center i+4*radius) →
    (∀ i a, cap G (nominalWeightMode x) m i a ≤ center i+radius) →
    (∑ t, successor G (nominalWeightMode x) t*jump s t) +
    (∑ t, successor G (nominalWeightMode x) t*rank t) ≤ rank s

/-- Fix the finite grid and a single rank before any physical product
or continuation at this patch is selected. -/
theorem exists_nominalPatch (m : I → S → ℝ) (center : I → ℝ) (radius : ℝ) (hr : 0 < radius) :
    Nonempty (NominalPatch G m center radius) := by
  classical
  choose N hN grid using fun s : S ↦ exists_productGrid_cap_radius s m radius hr
  let D : PatchDecision G := ⟨center,m,radius,N,hN⟩
  obtain ⟨W,hn,rank⟩ := exists_class_rank D.kernel D.kernel_nonneg D.kernel_mass
  refine ⟨⟨fun s ↦ W (some s),D.cut,fun s ↦ hn (some s),D.cut_binary,?_,?_,?_⟩⟩
  · intro s t zero
    rcases (D.cut_zero_iff s t).1 zero with e | ⟨C,hC,hs,ht⟩
    · rw [e]
    · exact class_rank_constant D.kernel D.kernel_nonneg D.kernel_mass W rank C hC _ _ hs ht
  · exact fun M s t ne zero w h ↦ D.class_price_and_floor M hr.le s t ne zero w h
  · exact fun s x hx hs hcap ↦ D.rank_reproduction W rank s hs x hx hcap (grid s x hx)

#print axioms exists_nominalPatch

end
end DeterministicGame.RegionalOccupation
