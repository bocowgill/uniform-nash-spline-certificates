module

public import DeterministicGame.UnaryElimination

/-! # A slowly varying discount schedule with a bounded reserve -/

@[expose] public section

open Set Filter
open scoped Topology

namespace DeterministicGame

noncomputable section

/-- Each tick of the reserve pays the current discount times the buffer
quantum. Differences of rates and discounted values are controlled by
differences of this same reserve. -/
structure DiscountSchedule {S : Type} (v : ℝ → S → ℝ) (a κ d budget : ℝ) where
  rate : ℕ → ℝ
  paid : ℕ → ℝ
  rate_zero : rate 0 = a
  rate_pos : ∀ n, 0 < rate n
  rate_anti : Antitone rate
  paid_zero : paid 0 = 0
  paid_mem : ∀ n, paid n ∈ Icc 0 budget
  paid_step : ∀ n, paid (n+1) = paid n + d * rate n
  rate_control : ∀ ⦃n k⦄, n ≤ k → rate n - rate k ≤ κ / d * (paid k - paid n)
  value_control : ∀ ⦃n k⦄, n ≤ k → ∀ s, |v (rate n) s - v (rate k) s| ≤ κ / d * (paid k - paid n)

/-- Advance by exactly a fixed fraction of the current rate in cumulative
variation. Continuity produces the next rate within the current positive
discount interval. -/
theorem exists_discountSchedule {S : Type} (v : ℝ → S → ℝ) (C : ℝ → ℝ)
    {a κ d budget : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hκ₁ : κ < 1) (hd : 0 < d)
    (cont : ContinuousOn C (Ioc 0 a)) (nonneg : ∀ x ∈ Ioc 0 a, 0 ≤ C x)
    (strict : ∀ x ∈ Ioc 0 a, ∀ y ∈ Ioc 0 a, y ≤ x →
      x - y ≤ C x - C y ∧ ∀ s, |v x s - v y s| ≤ C x - C y)
    (small : d / κ * C a ≤ budget) :
    Nonempty (DiscountSchedule v a κ d budget) := by
  let R := Ioc (0 : ℝ) a
  have nxt (x : R) : ∃ y : R, y ≤ x ∧ C x - C y = κ * x := by
    let b := (1-κ)*(x : ℝ)
    have hb : 0 < b := mul_pos (sub_pos.2 hκ₁) x.2.1
    have hbx : b ≤ x := by
      dsimp only [b]
      nlinarith only [mul_nonneg hκ.le x.2.1.le]
    have hbR : b ∈ R := ⟨hb, hbx.trans x.2.2⟩
    have cxb := (strict x x.2 b hbR hbx).1
    have hc : ContinuousOn C (Icc b (x : ℝ)) :=
      cont.mono (fun y hy ↦ ⟨hb.trans_le hy.1, hy.2.trans x.2.2⟩)
    have htarget : C x - κ * x ∈ Icc (C b) (C x) := by
      constructor
      · dsimp only [b] at cxb
        linarith only [cxb]
      · exact sub_le_self _ (mul_nonneg hκ.le x.2.1.le)
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc hbx hc htarget
    exact ⟨⟨y, hb.trans_le hy.1, hy.2.trans x.2.2⟩, hy.2, by linarith only [he]⟩
  let next (x : R) := Classical.choose (nxt x)
  let seq : ℕ → R := Nat.rec ⟨a,ha,le_rfl⟩ (fun _ x ↦ next x)
  let rates (n : ℕ) := (seq n).1
  let H (n : ℕ) := d / κ * (C a - C (rates n))
  have root : rates 0 = a := rfl
  have r_anti : Antitone rates := antitone_nat_of_succ_le fun n ↦ (Classical.choose_spec (nxt (seq n))).1
  have small_eq (n k : ℕ) : κ / d * (H k - H n) = C (rates n) - C (rates k) := by
    dsimp only [H]
    field_simp
    ring
  refine ⟨⟨rates,H,root,fun n ↦ (seq n).2.1,r_anti,by simp [H,root],?_,?_,?_,?_⟩⟩
  · intro n
    have cn := nonneg (rates n) (seq n).2
    have hle : rates n ≤ a := (r_anti (Nat.zero_le n)).trans_eq root
    have hc := (strict a ⟨ha, le_rfl⟩ (rates n) (seq n).2 hle).1
    have nonnegRatio := div_nonneg hd.le hκ.le
    refine ⟨mul_nonneg nonnegRatio (by linarith only [hc, sub_nonneg.2 hle]), ?_⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ cn) nonnegRatio).trans small
  · intro n
    have hstep : C (rates n) - C (rates (n+1)) = κ * rates n := (Classical.choose_spec (nxt (seq n))).2
    have hf : d / κ * (κ * rates n) = d * rates n := by field_simp
    dsimp only [H]
    rw [← hf, ← hstep]
    ring
  · intro n k hnk
    rw [small_eq]
    exact (strict _ (seq n).2 _ (seq k).2 (r_anti hnk)).1
  · intro n k hnk s
    rw [small_eq]
    exact (strict _ (seq n).2 _ (seq k).2 (r_anti hnk)).2 s

#print axioms exists_discountSchedule

end

end DeterministicGame
