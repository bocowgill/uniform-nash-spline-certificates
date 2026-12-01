module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial

/-! # Root-free polynomial sign constancy over the reals -/

@[expose] public section

open Set

namespace Polynomial

/-- The intermediate-value consequence used by the signed-remainder proof. -/
class SturmIVT (R : Type*) [Field R] [LinearOrder R] where
  rootFree : ∀ (p : R[X]) {a b : R}, a ≤ b →
    (∀ x ∈ Icc a b, p.eval x ≠ 0) → 0 < p.eval a * p.eval b

theorem eval_mul_pos_of_no_roots {R : Type*} [Field R] [LinearOrder R] [SturmIVT R]
    (p : R[X]) {a b : R} (hab : a ≤ b)
    (hz : ∀ x ∈ Icc a b, p.eval x ≠ 0) : 0 < p.eval a * p.eval b :=
  SturmIVT.rootFree p hab hz

instance : SturmIVT ℝ where
  rootFree p a b hab hz := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hcross {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
        (h₀ : p.eval u ≤ 0) (h₁ : 0 ≤ p.eval v) : False := by
      have h := (isPreconnected_Icc.image p.eval p.continuous.continuousOn).ordConnected.out
        (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
        (show 0 ∈ Icc (p.eval u) (p.eval v) from ⟨h₀, h₁⟩)
      obtain ⟨x, hx, hxe⟩ := h
      exact hz x hx hxe
    rcases lt_or_gt_of_ne (hz a ha) with h | h
    · exact mul_pos_of_neg_of_neg h (lt_of_not_ge fun hn ↦ hcross ha hb h.le hn)
    · exact mul_pos h (lt_of_not_ge fun hn ↦ hcross hb ha hn h.le)

end Polynomial
