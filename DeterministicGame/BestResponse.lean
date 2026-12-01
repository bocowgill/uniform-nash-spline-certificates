module

public import DeterministicGame.AdaptiveEvaluation

/-! # Backward induction against fixed behavioral rivals -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

omit [Fintype I] [Fintype S] in
theorem feasibleContinuation_mono (h : G.History) {f g : G.History → ℝ}
    (a : G.JointAction h.current) (t : S)
    (hle : ∀ (hp : G.transition h.current a t ≠ 0), f (h.extend a t hp) ≤ g (h.extend a t hp)) :
    feasibleContinuation G h f a t ≤ feasibleContinuation G h g a t := by
  unfold feasibleContinuation
  split_ifs with hp
  · exact hle hp
  · rfl

/-- Evaluate a pure current response against the original independent rivals. -/
def pureScore (σ : G.Profile) (i : I) (h : G.History)
    (f : G.JointAction h.current → ℝ) (b : G.Action i h.current) : ℝ := by
  classical
  exact ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, (σ j h (a j)).toReal) * f a

open scoped Classical in
omit [Fintype S] in
theorem mixedScore_eq (σ : G.Profile) (i : I) (h : G.History)
    (f : G.JointAction h.current → ℝ) (μ : PMF (G.Action i h.current)) :
    (∑ a, ((μ (a i)) : ℝ≥0∞).toReal *
      (∏ j ∈ Finset.univ.erase i, (σ j h (a j)).toReal) * f a) =
      ∑ b, (μ b).toReal * pureScore σ i h f b := by
  classical
  unfold pureScore
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (a i)]
  · simp [mul_assoc]
  · intro b _ hne
    simp [Ne.symm hne]
  · simp

omit [Fintype S] in
theorem responseScore_eq (σ : G.Profile) (i : I) (τ : G.Strategy i) (h : G.History)
    (f : G.JointAction h.current → ℝ) :
    (∑ a, (G.jointPMF (G.revise σ i τ) h a).toReal * f a) =
      ∑ b, (τ h b).toReal * pureScore σ i h f b := by
  classical
  rw [← mixedScore_eq]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Game.jointPMF_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Game.revise_same]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Game.revise_other _ _ _ (Finset.ne_of_mem_erase hj)]

variable (Q : RelativeRows G θ)

open scoped Classical in
/-- Optimal total payoff against fixed opponents on an adaptive physical game. -/
def bestTotal (σ : G.Profile) (i : I) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => sSup (Set.range (pureScore σ i h (fun a ↦ G.reward i h.current a +
      ∑ t, (Q.row h a t).toReal * feasibleContinuation G h (bestTotal σ i n) a t)))

open scoped Classical in
theorem bestTotal_achieved_step (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    ∃ b : G.Action i h.current, bestTotal Q σ i (n+1) h =
      pureScore σ i h (fun a ↦ G.reward i h.current a +
        ∑ t, (Q.row h a t).toReal * feasibleContinuation G h (bestTotal Q σ i n) a t) b := by
  classical
  rw [bestTotal]
  let f := pureScore σ i h (fun a ↦ G.reward i h.current a +
      ∑ t, (Q.row h a t).toReal * feasibleContinuation G h (bestTotal Q σ i n) a t)
  obtain ⟨m, hmax⟩ := (Set.finite_range f).exists_maximal (Set.range_nonempty f)
  obtain ⟨b, hb⟩ := hmax.1
  refine ⟨b, le_antisymm (csSup_le (Set.range_nonempty _) (fun x hx ↦ ?_))
    (le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self b))⟩
  by_contra! hn
  change f b < x at hn
  rw [hb] at hn
  exact hn.not_ge (hmax.2 hx hn.le)

open scoped Classical in
theorem mixedScore_le_bestTotal (σ : G.Profile) (i : I) (n : ℕ) (h : G.History)
    (μ : PMF (G.Action i h.current)) :
    (∑ b, (μ b).toReal * pureScore σ i h (fun a ↦ G.reward i h.current a +
      ∑ t, (Q.row h a t).toReal * feasibleContinuation G h (bestTotal Q σ i n) a t) b) ≤
      bestTotal Q σ i (n+1) h := by
  have hsum : ∑ b, (μ b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ μ.apply_ne_top b)]
    have h : ∑ b, μ b = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [h, ENNReal.toReal_one]
  calc
    _ ≤ ∑ b, (μ b).toReal * bestTotal Q σ i (n+1) h := by
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      rw [bestTotal]
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self _)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A maximizing action at the specified public history and remaining date. -/
def bestAction (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) : G.Action i h.current :=
  Classical.choose (bestTotal_achieved_step Q σ i n h)

/-- A single horizon-aware pure strategy attains the backward-induction
value at every history with the specified remaining horizon. -/
def bestResponse (σ : G.Profile) (i : I) (deadline : ℕ) : G.Strategy i :=
  fun h ↦ if h.length < deadline then
    PMF.pure (bestAction Q σ i (deadline - h.length - 1) h)
    else σ i h

theorem bestResponse_attains (hθ : θ < 1) (σ : G.Profile) (i : I) (deadline : ℕ)
    (n : ℕ) (h : G.History) (hn : h.length + n = deadline) :
    Q.historyTotal hθ (G.revise σ i (bestResponse Q σ i deadline)) i n h = bestTotal Q σ i n h := by
  classical
  induction n generalizing h with
  | zero => simp [bestTotal]
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ]
    have he (a : G.JointAction h.current) (t : S) :
        feasibleContinuation G h
          (Q.historyTotal hθ (G.revise σ i (bestResponse Q σ i deadline)) i n) a t =
          feasibleContinuation G h (bestTotal Q σ i n) a t := by
      unfold feasibleContinuation
      split_ifs with ht
      · apply ih
        rw [Game.History.length_extend]
        omega
      · rfl
    simp_rw [he]
    rw [responseScore_eq]
    have hd : h.length < deadline := by omega
    have hn' : deadline - h.length - 1 = n := by omega
    rw [bestResponse, ite_eq_left hd, hn']
    let b := bestAction Q σ i n h
    change (∑ a, ((PMF.pure b) a).toReal * _) = _
    rw [Finset.sum_eq_single b]
    · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      exact (Classical.choose_spec (bestTotal_achieved_step Q σ i n h)).symm
    · intro a _ hn
      rw [PMF.pure_apply_of_ne _ _ hn, ENNReal.toReal_zero, zero_mul]
    · simp

/-- Against fixed rivals, every behavioral response is bounded by the pure
backward-induction optimizer. -/
theorem adaptiveHistoryTotal_le_bestTotal (hθ : θ < 1) (σ : G.Profile) (i : I) (τ : G.Strategy i) (n : ℕ)
    (h : G.History) :
    Q.historyTotal hθ (G.revise σ i τ) i n h ≤
      bestTotal Q σ i n h := by
  classical
  induction n generalizing h with
  | zero => simp [bestTotal]
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ]
    calc
      _ ≤ ∑ a, (G.jointPMF (G.revise σ i τ) h a).toReal *
          (G.reward i h.current a + ∑ t, (Q.row h a t).toReal *
            feasibleContinuation G h (bestTotal Q σ i n) a t) := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact feasibleContinuation_mono h a t (fun ht ↦ ih (h.extend a t ht))
      _ ≤ _ := (responseScore_eq σ i τ h _).le.trans
        (mixedScore_le_bestTotal Q σ i n h (τ h))

#print axioms bestResponse_attains

end

end DeterministicGame
