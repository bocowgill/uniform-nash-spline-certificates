module

public import DeterministicGame.NormalizedBellman
public import DeterministicGame.FiniteControlPath

/-! # Discounted maximizing control on the finite patch rows -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.FiniteControl

noncomputable section

variable {S : Type} [Fintype S] {A : S → Type}
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
  (P : ∀ s, A s → S → ℝ)
  (nonneg : ∀ s a t, 0 ≤ P s a t) (mass : ∀ s a, ∑ t, P s a t = 1)

def controlGame (r : ∀ s, A s → ℝ) : Game Unit S where
  Action := fun _ s ↦ A s
  actionFintype := fun _ _ ↦ inferInstance
  actionNonempty := fun _ _ ↦ inferInstance
  transition := fun s a ↦ PMF.ofFintype (fun t ↦ ENNReal.ofReal (P s (a ()) t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ nonneg s (a ()) t),mass,ENNReal.ofReal_one])
  reward := fun _ s a ↦ r s (a ())

private theorem statePure_single (r : ∀ s, A s → ℝ) (s : S)
    (x : StateProduct (controlGame P nonneg mass r) s)
    (f : (controlGame P nonneg mass r).JointAction s → ℝ) (b : (controlGame P nonneg mass r).Action () s) :
    statePure (controlGame P nonneg mass r) () s x f b = f (fun _ ↦ b) := by
  classical
  unfold statePure
  simp only [Finset.univ_unique,Finset.erase_singleton,Finset.prod_empty,one_mul]
  rw [Finset.sum_eq_single (fun _ ↦ b)]
  · intro a ha ne
    have hb := (Finset.mem_filter.1 ha).2
    exact (ne (funext fun j ↦ by cases j; exact hb)).elim
  · simp

include nonneg mass in
theorem discounted_control_selector (r : ∀ s, A s → ℝ) (δ : ℝ)
    (hd : 0 < δ) (hd₁ : δ ≤ 1) :
    ∃ (V : S → ℝ) (a : ∀ s, A s),
      (∀ s b, r s b+(1-δ)*(∑ t, P s b t*V t) ≤ V s) ∧
      ∀ s, V s = r s (a s)+(1-δ)*(∑ t, P s (a s) t*V t) := by
  classical
  let G := controlGame P nonneg mass r
  let W := discountedBellman G () δ hd hd₁
  let V (s : S) := W s/δ
  let q (s : S) (b : A s) := δ*r s b+(1-δ)*(∑ t, P s b t*W t)
  have fixed (s : S) : W s = ⨆ b : A s, q s b := by
    have h := congrFun (discountedBellman_eq G () δ hd hd₁) s
    change W s = weightedStep G () δ W s at h
    let f (a : G.JointAction s) := δ*G.reward () s a+
      (1-δ)*(∑ t, (G.transition s a t).toReal*W t)
    change W s = (⨅ x : StateProduct G s, ⨆ b : G.Action () s, statePure G () s x f b) at h
    have each (x : StateProduct G s) (b : G.Action () s) : statePure G () s x f b = q s b := by
      refine (statePure_single P nonneg mass r s x f b).trans ?_
      change δ*r s b+(1-δ)*(∑ t, (ENNReal.ofReal (P s b t)).toReal*W t) = q s b
      simp only [q,ENNReal.toReal_ofReal (nonneg s b _)]
    simp_rw [each,ciInf_const] at h
    exact h
  have lower (s : S) (b : A s) : q s b ≤ W s := by
    rw [fixed]
    exact le_ciSup (Set.finite_range _).bddAbove b
  have max (s : S) : ∃ b : A s, W s = q s b := by
    obtain ⟨v,hv⟩ := (Set.finite_range (q s)).exists_maximal (Set.range_nonempty (q s))
    obtain ⟨b,hb⟩ := hv.1
    have upper (b' : A s) : q s b' ≤ v := by
      by_contra! h
      exact h.not_ge (hv.2 (Set.mem_range_self b') h.le)
    exact ⟨b,(le_antisymm (fixed s ▸ ciSup_le upper) (hb ▸ lower s b)).trans hb.symm⟩
  choose a ha using max
  have scaled (s : S) (b : A s) : q s b/δ = r s b+(1-δ)*(∑ t, P s b t*V t) := by
    unfold q
    have e : (∑ t, P s b t*V t) = (∑ t, P s b t*W t)/δ := by
      simp only [V,mul_div_assoc,Finset.sum_div]
    rw [e,add_div]
    field_simp
  refine ⟨V,a,fun s b ↦ ?_,fun s ↦ ?_⟩
  · rw [← scaled]
    exact div_le_div_of_nonneg_right (lower s b) hd.le
  · rw [← scaled]
    exact congrArg (fun x : ℝ ↦ x/δ) (ha s)

#print axioms discounted_control_selector

end
end DeterministicGame.FiniteControl
