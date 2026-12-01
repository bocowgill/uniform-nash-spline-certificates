module

public import DeterministicGame.DiscountSchedule

/-! # Constructing the schedule from the actual discounted minmax values -/

@[expose] public section

open StochasticGame Set Filter
open scoped Topology

namespace DeterministicGame

noncomputable section

private theorem exists_schedule_from_monotone_samples {S : Type} [Fintype S]
    (v : ℝ → S → ℝ) (m : S → ℝ) (sample : ℕ → ℝ) {b κ d budget error : ℝ}
    (hb : 0 < b) (hκ : 0 < κ) (hκ₁ : κ < 1) (hd : 0 < d) (hbudget : 0 < budget)
    (he : 0 < error)
    (atZero : Tendsto sample atTop (𝓝 0))
    (pos : ∀ n, 0 < sample n) (limit : ∀ s, Tendsto (fun n ↦ v (sample n) s) atTop (𝓝 (m s)))
    (cont : ContinuousOn v (Ioo 0 b))
    (direction : ∀ s, MonotoneOn (fun t ↦ v t s) (Ioo 0 b) ∨
      AntitoneOn (fun t ↦ v t s) (Ioo 0 b)) :
    ∃ a ∈ Ioo 0 b, ∃ D : DiscountSchedule v a κ d budget, ∀ n s, |v (D.rate n) s - m s| ≤ error := by
  let C (t : ℝ) := t + ∑ s, |v t s - m s|
  have sampleMem : ∀ᶠ n in atTop, sample n ∈ Ioo 0 b :=
    ((tendsto_order.1 atZero).2 _ hb).mono fun n hn ↦ ⟨pos n, hn⟩
  have zeroProgress : Tendsto (fun n ↦ C (sample n)) atTop (𝓝 0) := by
    have each (s : S) : Tendsto (fun n ↦ |v (sample n) s - m s|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using ((limit s).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ m s) atTop (𝓝 (m s)))).abs
    have total := atZero.add (tendsto_finsetSum Finset.univ (fun s _ ↦ each s))
    simpa only [Finset.sum_const_zero, add_zero] using total
  have budgetSmall : 0 < min (budget * κ / d) error := lt_min (by positivity) he
  obtain ⟨n, hn, hs⟩ := (sampleMem.and ((tendsto_order.1 zeroProgress).2 _ budgetSmall)).exists
  let a := sample n
  have subDom : Ioc 0 a ⊆ Ioo 0 b := fun _ hu ↦ ⟨hu.1, hu.2.trans_lt hn.2⟩
  have major (x : ℝ) (hx : x ∈ Ioc 0 a) (y : ℝ) (hy : y ∈ Ioc 0 a) (hxy : y ≤ x) :
      x-y ≤ C x-C y ∧ ∀ s, |v x s-v y s| ≤ C x-C y := by
    have identity (s : S) : |v x s - m s| - |v y s - m s| = |v x s - v y s| := by
      have small : ∀ᶠ k in atTop, sample k ≤ y :=
        ((tendsto_order.1 atZero).2 _ hy.1).mono fun _ hk ↦ hk.le
      rcases direction s with dir | dir
      · have my : m s ≤ v y s := le_of_tendsto (limit s)
          ((sampleMem.and small).mono fun _ ⟨hk,hky⟩ ↦ dir hk (subDom hy) hky)
        have yx := dir (subDom hy) (subDom hx) hxy
        rw [abs_of_nonneg (sub_nonneg.2 my), abs_of_nonneg (sub_nonneg.2 (my.trans yx)),
          abs_of_nonneg (sub_nonneg.2 yx)]
        ring
      · have my : v y s ≤ m s := ge_of_tendsto (limit s)
          ((sampleMem.and small).mono fun _ ⟨hk,hky⟩ ↦ dir hk (subDom hy) hky)
        have yx := dir (subDom hy) (subDom hx) hxy
        rw [abs_of_nonpos (sub_nonpos.2 my), abs_of_nonpos (sub_nonpos.2 (yx.trans my)),
          abs_of_nonpos (sub_nonpos.2 yx)]
        ring
    have total : C x-C y = x-y + ∑ s, |v x s-v y s| := by
      dsimp only [C]
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ ↦ identity s)
      rw [Finset.sum_sub_distrib] at hsum
      linarith only [hsum]
    rw [total]
    exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ abs_nonneg _),
      fun s ↦ (Finset.single_le_sum (fun t _ ↦ abs_nonneg (v x t-v y t)) (Finset.mem_univ s)).trans
        (le_add_of_nonneg_left (sub_nonneg.2 hxy))⟩
  have contC : ContinuousOn C (Ioc 0 a) := by
    apply continuousOn_id.add
    exact continuousOn_finsetSum _ (fun s _ ↦
      (((continuous_apply s).comp_continuousOn (cont.mono subDom)).sub continuousOn_const).abs)
  have hx : d / κ * C a ≤ budget := by
    have le := mul_le_mul_of_nonneg_left (lt_min_iff.1 hs).1.le (div_nonneg hd.le hκ.le)
    exact le.trans_eq (show d / κ * (budget * κ / d) = budget by field_simp)
  obtain ⟨D⟩ := exists_discountSchedule v C hn.1 hκ hκ₁ hd contC
    (fun t ht ↦ add_nonneg ht.1.le (Finset.sum_nonneg fun s _ ↦ abs_nonneg _)) major hx
  refine ⟨a,hn,D,fun k s ↦ ?_⟩
  have dt : D.rate k ≤ a := (D.rate_anti (Nat.zero_le k)).trans_eq D.rate_zero
  have bound := (major a ⟨hn.1,le_rfl⟩ (D.rate k) ⟨D.rate_pos k,dt⟩ dt).1
  have elem := Finset.single_le_sum (fun t _ ↦ abs_nonneg (v (D.rate k) t - m t)) (Finset.mem_univ s)
  change C a < min (budget * κ / d) error at hs
  dsimp only [C] at bound
  linarith only [bound, elem, (lt_min_iff.1 hs).2, sub_nonneg.2 dt, (D.rate_pos k).le]

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- Scaling by this positive constant bounds the auxiliary rewards and values by one. -/
def punishmentScale : ℝ := G.rewardBound + 1

def punishmentValue (i : I) (δ : ℝ) (s : S) : ℝ :=
  -(discountCurve G i δ s) / punishmentScale G

theorem punishmentScale_pos : 0 < punishmentScale G := by
  unfold punishmentScale
  linarith only [G.rewardBound_nonneg]

theorem punishmentValue_bound (i : I) (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (s : S) :
    |punishmentValue G i δ s| ≤ 1 := by
  rw [punishmentValue, abs_div, abs_neg, abs_of_pos (punishmentScale_pos G),
    div_le_one (punishmentScale_pos G), discountCurve_eq G i δ hδ]
  exact (discountedBellman_bound G i δ hδ.1 hδ.2 s).trans (by
    unfold punishmentScale
    linarith)

open scoped Classical in
/-- The actual discounted upper minmax gives a slowly varying schedule.
Unary elimination is used on the continuous discount curve. -/
theorem exists_actual_discount_schedule [Nonempty S] (i : I) (m : S → ℝ)
    (lim : Tendsto (discountSample G i) atTop (𝓝 m))
    {κ d budget error : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) (hd : 0 < d)
    (hbudget : 0 < budget) (he : 0 < error) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ D : DiscountSchedule (punishmentValue G i) a κ d budget,
      ∀ n s, |punishmentValue G i (D.rate n) s - (-m s / punishmentScale G)| ≤ error := by
  classical
  let v (δ : ℝ) := discountCurve G i δ
  have cont : ContinuousOn v (Ioo 0 1) :=
    (discountCurve_continuousOn G i).mono (fun _ h ↦ ⟨h.1,h.2.le⟩)
  have modes (s : S) := eventually_monotone_of_unary_rightMinimum (by norm_num : (0:ℝ)<1)
    ((continuous_apply s).comp_continuousOn cont)
    (unaryPolynomialElimination _ (discountRightMinimum_polynomial G i s))
  choose d₀ hd₀ hmode using modes
  let b := min 1 ((Finset.univ : Finset S).inf' Finset.univ_nonempty d₀)
  have bpos : 0 < b := lt_min zero_lt_one ((Finset.lt_inf'_iff _).2 (fun s _ ↦ hd₀ s))
  have subOne : Ioo 0 b ⊆ Ioo 0 1 := fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have subMode (s : S) : Ioo 0 b ⊆ Ioo 0 (d₀ s) :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le d₀ (Finset.mem_univ s)))⟩
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have tpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have tv (s : S) : Tendsto (fun n ↦ punishmentValue G i (t n) s) atTop
      (𝓝 (-m s / punishmentScale G)) := by
    have eq (n : ℕ) : discountCurve G i (t n) s = discountSample G i n s := by
      have env : t n ∈ Ioc (0:ℝ) 1 := ⟨tpos n, by dsimp [t]; apply (div_le_one (by positivity)).2; linarith only [Nat.cast_nonneg (α := ℝ) n]⟩
      rw [discountCurve_eq G i _ env]
      simp only [discountSample, t, one_div]
    simpa only [punishmentValue, eq] using ((tendsto_pi_nhds.1 lim s).neg.div_const (punishmentScale G))
  have ownCont : ContinuousOn (punishmentValue G i) (Ioo 0 b) := by
    apply continuousOn_pi.2
    intro s
    exact (((continuous_apply s).comp_continuousOn (cont.mono subOne)).neg.div_const _)
  have ownMode (s : S) : MonotoneOn (fun p ↦ punishmentValue G i p s) (Ioo 0 b) ∨
      AntitoneOn (fun p ↦ punishmentValue G i p s) (Ioo 0 b) := by
    rcases hmode s with inc | dec
    · exact Or.inr (fun x hx y hy hxy ↦
        div_le_div_of_nonneg_right (neg_le_neg (inc (subMode s hx) (subMode s hy) hxy))
          (punishmentScale_pos G).le)
    · exact Or.inl (fun x hx y hy hxy ↦
        div_le_div_of_nonneg_right (neg_le_neg (dec (subMode s hx) (subMode s hy) hxy))
          (punishmentScale_pos G).le)
  obtain ⟨a,ha,D,hD⟩ := exists_schedule_from_monotone_samples (punishmentValue G i)
    (fun s ↦ -m s / punishmentScale G) t bpos hκ hκ₁ hd hbudget he
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) tpos tv ownCont ownMode
  exact ⟨a,subOne ha,D,hD⟩

#print axioms exists_actual_discount_schedule

end
end DeterministicGame
