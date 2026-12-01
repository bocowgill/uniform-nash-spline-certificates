module

public import DeterministicGame.DiscountScheduleBounds
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # A reflected buffer converts discounted comparisons into average comparisons -/

@[expose] public section

namespace DeterministicGame

noncomputable section

/-- Credits are rounded upward after reflection at zero. -/
def bufferNext (d : ℝ) (n : ℕ) (gain : ℝ) : ℕ :=
  ⌈max 0 (d*n+gain) / d⌉₊

theorem bufferNext_bounds {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) {K n : ℕ}
    (hK : 4 ≤ d*K) {x : ℝ} (hx : |x| ≤ 3) :
    let q := bufferNext d n x
    (n ≤ q+K ∧ q ≤ n+K) ∧
      x ≤ d*((q:ℝ)-n) ∧
      d*((q:ℝ)-n) ≤ x+d+(if q=0 then 3 else 0) := by
  intro q
  let raw := d*n+x
  let z := max 0 raw
  have hz : 0 ≤ z := le_max_left _ _
  have hb : 0 ≤ d*(n:ℝ) := by positivity
  have lo : z ≤ d*(q:ℝ) := by
    have h := (div_le_iff₀ hd).1 (Nat.le_ceil (z/d))
    simpa only [q, bufferNext, z, raw, mul_comm] using h
  have hi : d*(q:ℝ) < z+d := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hz hd.le)) hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at h
    simpa only [q, bufferNext, z, raw, mul_comm] using h
  have below : raw ≤ z := le_max_right _ _
  have above : z ≤ d*n+3 := max_le (by linarith only [hb]) (by
    dsimp only [raw]; linarith only [(abs_le.1 hx).2])
  have ht : x ≤ d*((q:ℝ)-n) := by dsimp only [raw] at below; linarith only [below,lo]
  have n₁ : d*(n:ℝ) ≤ d*((q:ℝ)+(K:ℝ)) := by
    linarith only [ht,(abs_le.1 hx).1,hK]
  have n₂ : d*(q:ℝ) ≤ d*((n:ℝ)+(K:ℝ)) := by linarith only [hi,above,hd₁,hK]
  refine ⟨⟨?_,?_⟩,ht,?_⟩
  · exact_mod_cast le_of_mul_le_mul_left n₁ hd
  · exact_mod_cast le_of_mul_le_mul_left n₂ hd
  by_cases hr : raw ≤ 0
  · have hq : q = 0 := by simp only [q,bufferNext,show max 0 (d*n+x) = 0 from max_eq_left hr,
      zero_div, Nat.ceil_zero]
    rw [ite_eq_left hq,hq,Nat.cast_zero,zero_sub]
    linarith only [(abs_le.1 hx).1,hb,hd.le]
  · have he : z = raw := max_eq_right (le_of_not_ge hr)
    rw [he] at hi
    dsimp only [raw] at hi
    split_ifs <;> linarith only [hi]

namespace DiscountSchedule

variable {S : Type} {v : ℝ → S → ℝ} {a κ d budget : ℝ}

def score (D : DiscountSchedule v a κ d budget) (n : ℕ) (s : S) : ℝ :=
  v (D.rate n) s + D.paid n

def amortization (a κ : ℝ) (K : ℕ) (η : ℝ) : ℝ := 2 * (6/a + 2*κ*K) / η

def capital (D : DiscountSchedule v a κ d budget) (K : ℕ) (η : ℝ) (n : ℕ) (s : S) : ℝ :=
  d*n - amortization a κ K η * D.score n s

private def finiteMean {A : Type} [Fintype A] (p : A → ℝ) : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x, p x * f x
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- A single conditional upper-minmax comparison, in negative payoff
units, supplies both a nonnegative score drift and an amortized reward
bound. Successor buffer indices can depend on the observed actions. -/
theorem step {A : Type} [Fintype A] (D : DiscountSchedule v a κ d budget)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hκ : 0 ≤ κ) (K : ℕ) (hK : 4 ≤ d*K)
    (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/2) (hκK : κ*K ≤ 1/2)
    (hcost : 2*κ*K + 2*d*κ*(K:ℝ)^2 ≤ η/2)
    (bound : ∀ n s, |v (D.rate n) s| ≤ 1)
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hmass : ∑ a, p a = 1)
    (n : ℕ) (s : S) (next : A → S) (r : A → ℝ) (hr : ∀ x, |r x| ≤ 1)
    (bellman : -η*D.rate n ≤ ∑ x, p x *
      (v (D.rate n) (next x) - v (D.rate n) s + D.rate n * (r x-v (D.rate n) (next x)))) :
    let index (x : A) := bufferNext d n (r x - v (D.rate n) (next x) + 2*η)
    D.score n s ≤ ∑ x, p x * D.score (index x) (next x) ∧
    D.score n s - (2*η+d+budget) +
      (∑ x, p x * D.capital K η (index x) (next x)) - D.capital K η n s ≤ ∑ x, p x * r x := by
  intro index
  let u (x : A) := v (D.rate n) (next x)
  let q (x : A) := D.score (index x) (next x)
  let E := finiteMean p
  have const (c : ℝ) : E (fun _ ↦ c) = c := by
    change (∑ x, p x * c) = c
    rw [← Finset.sum_mul, hmass, one_mul]
  have mono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
    Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hp x))
  have limits (x : A) :
      (n ≤ index x+K ∧ index x ≤ n+K) ∧
        r x-u x+2*η ≤ d*((index x:ℝ)-n) ∧
        d*((index x:ℝ)-n) ≤ r x-u x+2*η+d+(if index x=0 then 3 else 0) := by
    apply bufferNext_bounds hd hd₁ hK
    exact abs_le.2 ⟨by linarith only [(abs_le.1 (hr x)).1,(abs_le.1 (bound n (next x))).2,hη],
      by linarith only [(abs_le.1 (hr x)).2,(abs_le.1 (bound n (next x))).1,hη₁]⟩
  have close (x : A) := D.short hd hκ K hκK n (index x) (limits x).1.1 (limits x).1.2
  have ha : 0 < a := D.rate_zero ▸ D.rate_pos 0
  have reflecting (x : A) : (if index x=0 then (3:ℝ) else 0) ≤ (6/a)*D.rate n := by
    split_ifs with h
    · have le := (close x).1
      rw [h,D.rate_zero] at le
      have e : (6/a)*D.rate n = (6*D.rate n)/a := by ring
      rw [e]
      exact (le_div_iff₀ ha).2 (by linarith only [le])
    · exact mul_nonneg (by positivity) (D.rate_pos n).le
  have inc (x : A) : u x-v (D.rate n) s + D.rate n*(r x-u x) + (3*η/2)*D.rate n ≤
      q x-D.score n s := by
    have eqv := (abs_le.1 ((close x).2.1 (next x))).1
    have eqp := (abs_le.1 (close x).2.2).1
    have grow := mul_le_mul_of_nonneg_left (limits x).2.1 (D.rate_pos n).le
    have weak := mul_le_mul_of_nonneg_right hcost (D.rate_pos n).le
    dsimp only [q,score,u] at *
    linarith only [eqv,eqp,grow,weak]
  have eInc := mono inc
  change -η*D.rate n ≤ E (fun x ↦ u x-v (D.rate n) s+D.rate n*(r x-u x)) at bellman
  have eL : E (fun x ↦ u x-v (D.rate n) s+D.rate n*(r x-u x)+(3*η/2)*D.rate n) =
      E (fun x ↦ u x-v (D.rate n) s+D.rate n*(r x-u x))+(3*η/2)*D.rate n := by
    rw [show (fun x ↦ u x-v (D.rate n) s+D.rate n*(r x-u x)+(3*η/2)*D.rate n) =
      (fun x ↦ u x-v (D.rate n) s+D.rate n*(r x-u x)) + (fun _ ↦ (3*η/2)*D.rate n) from rfl,
      map_add, const]
  rw [eL, show (fun x ↦ q x-D.score n s) = q-(fun _ ↦ D.score n s) from rfl, map_sub, const] at eInc
  have drift : (η/2)*D.rate n ≤ E q-D.score n s := by linarith only [eInc,bellman]
  have scoreMono : D.score n s ≤ E q := by have h := mul_nonneg (by positivity : 0 ≤ η/2) (D.rate_pos n).le; linarith only [drift,h]
  refine ⟨scoreMono, ?_⟩
  let fee := 6/a+2*κ*K
  let loss := 2*η+d+budget
  let move (x : A) := d*((index x:ℝ)-n)
  have rewardBound (x : A) : move x+q x-loss-fee*D.rate n ≤ r x := by
    have oldVal := (abs_le.1 ((close x).2.1 (next x))).2
    have pay := (D.paid_mem (index x)).2
    have refl := reflecting x
    have upper := (limits x).2.2
    dsimp only [move,q,score,loss,fee,u] at *
    linarith only [oldVal,pay,refl,upper]
  have hard := mono rewardBound
  have eqR : (fun x ↦ move x+q x-loss-fee*D.rate n) =
      (move+q)-(fun _ ↦ loss)-(fun _ ↦ fee*D.rate n) := rfl
  rw [eqR,map_sub,map_sub,map_add,const,const] at hard
  have cost_nonneg : 0 ≤ amortization a κ K η := by unfold amortization; positivity
  have pay := mul_le_mul_of_nonneg_left drift cost_nonneg
  have eqFee : amortization a κ K η * ((η/2)*D.rate n) = fee*D.rate n := by
    dsimp only [amortization,fee]
    field_simp
  rw [eqFee] at pay
  have accounting : E move - amortization a κ K η * (E q-D.score n s) =
      E (fun x ↦ D.capital K η (index x) (next x)) - D.capital K η n s := by
    unfold capital
    have e₁ : E move = E (fun x ↦ d*(index x:ℝ)) - d*(n:ℝ) := by
      rw [show move = (fun x ↦ d*(index x:ℝ))-(fun _ ↦ d*(n:ℝ)) by
        funext x; simp only [move,Pi.sub_apply,mul_sub], map_sub,const]
    have e₂ : (fun x ↦ d*(index x:ℝ) - amortization a κ K η * D.score (index x) (next x)) =
        (fun x ↦ d*(index x:ℝ)) - amortization a κ K η • q := rfl
    rw [e₁,e₂,map_sub,map_smul,smul_eq_mul]
    ring
  change D.score n s - loss + E (fun x ↦ D.capital K η (index x) (next x)) -
    D.capital K η n s ≤ E r
  linarith only [hard,pay,accounting,scoreMono]

#print axioms bufferNext_bounds
#print axioms step

end DiscountSchedule
end
end DeterministicGame
