module

public import DeterministicGame.DiscountSchedule

/-! # Reserve and discounted-value changes across a bounded number of ticks -/

@[expose] public section

namespace DeterministicGame.DiscountSchedule

variable {S : Type} {v : ℝ → S → ℝ} {a κ d budget : ℝ}
variable (D : DiscountSchedule v a κ d budget)

theorem slope (hd : 0 ≤ d) {p q : ℕ} (hpq : p ≤ q) :
    d * ((q : ℝ) - p) * D.rate q ≤ D.paid q - D.paid p ∧
    D.paid q - D.paid p ≤ d * ((q : ℝ) - p) * D.rate p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have hdq : 0 ≤ d * ((q : ℝ) - p) := by
      exact mul_nonneg hd (sub_nonneg.2 (Nat.cast_le.2 hpq))
    have left := mul_le_mul_of_nonneg_left (D.rate_anti (Nat.le_succ q)) hdq
    have step := mul_le_mul_of_nonneg_left (D.rate_anti (Nat.le_succ q)) hd
    have right := mul_le_mul_of_nonneg_left (D.rate_anti hpq) hd
    rw [D.paid_step, Nat.cast_succ]
    constructor <;> nlinarith only [ih.1, ih.2, left, step, right]

private theorem forward (hd : 0 < d) (hκ : 0 ≤ κ) {p q : ℕ} (hpq : p ≤ q) :
    D.rate p - D.rate q ≤ κ * ((q : ℝ) - p) * D.rate p ∧
    ∀ s, |v (D.rate p) s - v (D.rate q) s| ≤ κ * ((q : ℝ)-p) * D.rate p := by
  have hs := mul_le_mul_of_nonneg_left (D.slope hd.le hpq).2 (div_nonneg hκ hd.le)
  have eq : κ / d * (d * ((q : ℝ) - p) * D.rate p) = κ * ((q : ℝ)-p) * D.rate p := by
    field_simp
  rw [eq] at hs
  exact ⟨(D.rate_control hpq).trans hs, fun s ↦ (D.value_control hpq s).trans hs⟩

/-- Crossing at most `K` ticks preserves relative comparability and
approximates the reserve change by the initial rate times the displacement. -/
theorem short (hd : 0 < d) (hκ : 0 ≤ κ) (K : ℕ) (small : κ * K ≤ 1/2)
    (p q : ℕ) (hp : p ≤ q+K) (hq : q ≤ p+K) :
    D.rate q ≤ 2*D.rate p ∧
    (∀ s, |v (D.rate q) s-v (D.rate p) s| ≤ 2*κ*K*D.rate p) ∧
    |D.paid q-D.paid p - (d*((q:ℝ)-p))*D.rate p| ≤ 2*d*κ*(K:ℝ)^2*D.rate p := by
  by_cases hpq : p ≤ q
  · let L := (q : ℝ) - p
    have hL : 0 ≤ L := sub_nonneg.2 (Nat.cast_le.2 hpq)
    have hLK : L ≤ K := by
      have h : (q:ℝ) ≤ (p:ℝ) + (K:ℝ) := by exact_mod_cast hq
      dsimp only [L]
      linarith only [h]
    have rate := D.rate_anti hpq
    have f := D.forward hd hκ hpq
    have up : κ*L*D.rate p ≤ κ*K*D.rate p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK hκ) (D.rate_pos p).le
    have hC : 0 ≤ κ*K*D.rate p := mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg K)) (D.rate_pos p).le
    refine ⟨by linarith only [rate, (D.rate_pos p).le], fun s ↦ ?_, ?_⟩
    · rw [abs_sub_comm]
      exact (f.2 s).trans (up.trans (by linarith only [hC]))
    · have hs := D.slope hd.le hpq
      change |D.paid q-D.paid p - (d*L)*D.rate p| ≤ _
      rw [abs_of_nonpos (sub_nonpos.2 hs.2)]
      have e := mul_le_mul_of_nonneg_left (f.1.trans up) (mul_nonneg hd.le hL)
      have ee := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK hd.le) hC
      have hnon : 0 ≤ d * K * (κ * K * D.rate p) := mul_nonneg (mul_nonneg hd.le (Nat.cast_nonneg K)) hC
      have hlow : d * L * D.rate q ≤ D.paid q - D.paid p := hs.1
      nlinarith only [hlow, e, ee, hnon]
  · have hqp : q ≤ p := (not_le.1 hpq).le
    let L := (p : ℝ) - q
    have hL : 0 ≤ L := sub_nonneg.2 (Nat.cast_le.2 hqp)
    have hLK : L ≤ K := by
      have h : (p:ℝ) ≤ (q:ℝ) + (K:ℝ) := by exact_mod_cast hp
      dsimp only [L]
      linarith only [h]
    have rate := D.rate_anti hqp
    have f := D.forward hd hκ hqp
    have up : κ*L*D.rate q ≤ κ*K*D.rate q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK hκ) (D.rate_pos q).le
    have half := mul_le_mul_of_nonneg_right small (D.rate_pos q).le
    have comp : D.rate q ≤ 2*D.rate p := by
      linarith only [f.1, up, half]
    have ch := mul_le_mul_of_nonneg_left comp (show 0 ≤ κ*K by positivity)
    have hC : 0 ≤ κ*K*D.rate q := mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg K)) (D.rate_pos q).le
    refine ⟨comp, fun s ↦ (f.2 s).trans (up.trans (by linarith only [ch])), ?_⟩
    have hs := D.slope hd.le hqp
    have flip : (q:ℝ) - p = -L := by dsimp only [L]; ring
    rw [flip, mul_neg, neg_mul]
    rw [abs_of_nonpos (by linarith only [hs.1])]
    have e := mul_le_mul_of_nonneg_left (f.1.trans up) (mul_nonneg hd.le hL)
    have ee := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLK hd.le) hC
    have ech := mul_le_mul_of_nonneg_left ch (show 0 ≤ d*K by positivity)
    have hu : D.paid p - D.paid q ≤ d * L * D.rate q := hs.2
    nlinarith only [hu, e, ee, ech]

#print axioms slope
#print axioms short

end DeterministicGame.DiscountSchedule
