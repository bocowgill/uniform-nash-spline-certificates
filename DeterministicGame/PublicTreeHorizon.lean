module

public import DeterministicGame.PublicTimeout

/-! # The actual average payoff at a fixed deadline after a finite prefix -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.PublicTree

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

def nominalTotal (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) : ℝ :=
  (RelativeRows.nominal G).historyTotal (by norm_num) σ i n h

theorem average_eq_nominalTotal (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    G.expectedAverageFrom h σ i n = (n : ℝ)⁻¹ * nominalTotal σ i n h := by
  rw [← RelativeRows.nominal_expectedAverageFrom, RelativeRows.expectedAverage_eq_historyTotal]
  rfl

theorem nominalTotal_succ_eq_outcomes (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    nominalTotal σ i (n+1) h =
      ∑ o : PublicOutcome G h, outcomeMass (fun j ↦ σ j h) o *
        (G.reward i h.current o.1 + nominalTotal σ i n (o.history G)) := by
  classical
  have reward_eq :
      (∑ o : PublicOutcome G h, outcomeMass (fun j ↦ σ j h) o * G.reward i h.current o.1) =
        ∑ a : G.JointAction h.current, (G.jointPMF σ h a).toReal * G.reward i h.current a := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    rw [Game.jointPMF_apply, ENNReal.toReal_prod]
    have row : ∑ t : {t // G.transition h.current a t ≠ 0},
        (G.transition h.current a t.1).toReal = 1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0))
        (by simp : ∀ t, t ∈ Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0) ↔
          G.transition h.current a t ≠ 0) (fun t ↦ (G.transition h.current a t).toReal),
        Finset.sum_filter]
      have each (t : S) : (if G.transition h.current a t ≠ 0 then
          (G.transition h.current a t).toReal else 0) = (G.transition h.current a t).toReal := by
        by_cases ht : G.transition h.current a t = 0 <;> simp [ht]
      simp only [each]
      rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition h.current a).apply_ne_top t)]
      have hm : ∑ t, G.transition h.current a t = 1 := by
        simpa only [tsum_fintype] using (G.transition h.current a).tsum_coe
      rw [hm, ENNReal.toReal_one]
    simp only [outcomeMass, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, row, one_mul]
  rw [show nominalTotal σ i (n+1) h = _ from
    RelativeRows.historyTotal_succ (RelativeRows.nominal G) (by norm_num) σ i n h]
  simp only [mul_add, Finset.sum_add_distrib, reward_eq, outcomeMean_eq_honestBellman]
  rfl

def depth {h : G.History} (T : PublicTree G h) : ℕ :=
  match T with
  | .leaf _ => 0
  | .branch _ child => 1 + Finset.univ.sup (fun o ↦ (child o).depth)

private theorem mean_bound {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    (f : T.Leaf → ℝ) (R : ℝ) (hf : ∀ l, |f l| ≤ R) :
    |T.mean σ f| ≤ R := by
  unfold mean
  calc
    _ ≤ ∑ l, |T.leafMass σ l * f l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, T.leafMass σ l * R := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_of_nonneg (T.leafMass_nonneg σ l)]
      exact mul_le_mul_of_nonneg_left (hf l) (T.leafMass_nonneg σ l)
    _ = R := by rw [← Finset.sum_mul, T.sum_leafMass, one_mul]

/-- The terminal value uses the actual remaining duration to a fixed
absolute deadline, which is allowed to differ across leaves. -/
def terminalAverage {h : G.History} (T : PublicTree G h) (σ : G.Profile) (i : I) (N : ℕ)
    (l : T.Leaf) : ℝ :=
  G.expectedAverageFrom (T.terminal l) σ i (N - (T.terminal l).length)

private theorem terminalAverage_bound {h : G.History} (T : PublicTree G h)
    (σ : G.Profile) (i : I) (N : ℕ) (l : T.Leaf) :
    |T.terminalAverage σ i N l| ≤ G.rewardBound := by
  unfold terminalAverage
  rw [← RelativeRows.nominal_expectedAverageFrom]
  simpa only [← Real.norm_eq_abs] using RelativeRows.norm_expectedAverage_le
    (RelativeRows.nominal G) (by norm_num) σ (T.terminal l) i (N - (T.terminal l).length)

/-- The initial tree's finite prefix changes the total comparison by at
most twice the reward bound per stage of maximum depth. -/
private theorem total_terminal_comparison {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (i : I) (N : ℕ) (hN : h.length + T.depth ≤ N) :
    |nominalTotal σ i (N - h.length) h -
        ((N - h.length : ℕ) : ℝ) * T.mean (T.restrictProfile σ) (T.terminalAverage σ i N)| ≤
      2 * G.rewardBound * T.depth := by
  classical
  induction T with
  | leaf h =>
    have eq : ((N - h.length : ℕ) : ℝ) * G.expectedAverageFrom h σ i (N-h.length) =
        nominalTotal σ i (N-h.length) h := by
      rw [average_eq_nominalTotal, ← mul_assoc]
      by_cases hn : N - h.length = 0
      · simp [hn, nominalTotal]
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul]
    have hm : (leaf h).mean ((leaf h).restrictProfile σ) ((leaf h).terminalAverage σ i N) =
        G.expectedAverageFrom h σ i (N - h.length) := by
      unfold mean
      rw [Finset.sum_eq_single (show (leaf h : PublicTree G h).Leaf from ())]
      · simp only [leafMass, one_mul, terminalAverage, terminal]
      · intro l _ hl
        apply (hl ?_).elim
        cases l
        rfl
      · intro hbad
        exact (hbad (Finset.mem_univ _)).elim
    simp only [hm, eq, sub_self, abs_zero, depth, Nat.cast_zero, mul_zero, le_refl]

  | branch h child ih =>
    have hpos : h.length < N := by
      change h.length + (1 + _) ≤ N at hN
      omega
    let n := N - h.length - 1
    have eqN : N - h.length = n + 1 := by dsimp [n]; omega
    have localN (o : PublicOutcome G h) : N - (o.history G).length = n := by
      simp only [n, PublicOutcome.history, Game.History.length_extend]
      omega
    have d_bound (o : PublicOutcome G h) :
        (child o).depth ≤ Finset.univ.sup (fun o ↦ (child o).depth) :=
      Finset.le_sup (f := fun o ↦ (child o).depth) (Finset.mem_univ o)
    let w (o : PublicOutcome G h) := outcomeMass (fun j ↦ σ j h) o
    let m (o : PublicOutcome G h) := (child o).mean ((child o).restrictProfile σ)
      ((child o).terminalAverage σ i N)
    let A (o : PublicOutcome G h) := nominalTotal σ i n (o.history G)
    have he (o : PublicOutcome G h) : |A o - (n : ℝ) * m o| ≤
        2 * G.rewardBound * (child o).depth := by
      have hdeadline : (o.history G).length + (child o).depth ≤ N := by
        rw [show (o.history G).length = h.length + 1 by simp [PublicOutcome.history]]
        exact (Nat.add_le_add_left (d_bound o) (h.length + 1)).trans (by
          simpa only [depth, Nat.add_assoc] using hN)
      simpa only [localN, A, m] using ih o hdeadline
    have hm (o : PublicOutcome G h) : |m o| ≤ G.rewardBound :=
      mean_bound _ _ _ _ (terminalAverage_bound _ σ i N)
    have hmean : (branch h child).mean ((branch h child).restrictProfile σ)
        ((branch h child).terminalAverage σ i N) = ∑ o, w o * m o := by
      rw [mean_branch]
      rfl
    rw [eqN, nominalTotal_succ_eq_outcomes, hmean, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ o : PublicOutcome G h, w o * (2 * G.rewardBound * (branch h child).depth) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro o _
        let r := G.reward i h.current o.1
        change |w o * (r + A o) - ((↑(n+1) : ℝ) * (w o * m o))| ≤ _
        have algebra : w o * (r + A o) - (↑(n+1) : ℝ) * (w o * m o) =
            w o * ((A o - (n : ℝ) * m o) + (r - m o)) := by push_cast; ring
        rw [algebra, abs_mul, abs_of_nonneg (outcomeMass_nonneg _ _)]
        apply mul_le_mul_of_nonneg_left _ (outcomeMass_nonneg _ _)
        have hR : |r| ≤ G.rewardBound := by
          rw [← Real.norm_eq_abs]
          exact G.norm_stageReward_le i (⟨h, o.1⟩ : G.Turn)
        have hc := (abs_add_le _ _).trans (add_le_add (he o) ((abs_sub _ _).trans (add_le_add hR (hm o))))
        refine hc.trans ?_
        have dcast := Nat.cast_le (α := ℝ).2 (d_bound o)
        change _ ≤ 2 * G.rewardBound * ↑(1 + Finset.univ.sup (fun o ↦ (child o).depth))
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left dcast G.rewardBound_nonneg]
      _ = _ := by rw [← Finset.sum_mul, show (∑ o, w o) = 1 from sum_outcomeMass _, one_mul]

/-- For a positive horizon, divide the prefix loss by that same horizon.
The profile and the tree are fixed before the deadline. -/
theorem average_terminal_comparison {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (i : I) (N : ℕ) (hN : h.length + T.depth ≤ N) (hpos : h.length < N) :
    |G.expectedAverageFrom h σ i (N - h.length) -
        T.mean (T.restrictProfile σ) (T.terminalAverage σ i N)| ≤
      (2 * G.rewardBound * T.depth) / ((N - h.length : ℕ) : ℝ) := by
  let r : ℝ := ((N - h.length : ℕ) : ℝ)
  have hr : 0 < r := Nat.cast_pos.2 (Nat.sub_pos_of_lt hpos)
  have he := T.total_terminal_comparison σ i N hN
  rw [average_eq_nominalTotal]
  change |r⁻¹ * nominalTotal σ i (N-h.length) h - _| ≤ _
  have eq : r⁻¹ * nominalTotal σ i (N - h.length) h -
      T.mean (T.restrictProfile σ) (T.terminalAverage σ i N) =
      r⁻¹ * (nominalTotal σ i (N - h.length) h -
      r * T.mean (T.restrictProfile σ) (T.terminalAverage σ i N)) := by
    rw [mul_sub, ← mul_assoc r⁻¹, inv_mul_cancel₀ hr.ne', one_mul]
  rw [eq, abs_mul, abs_of_nonneg (inv_nonneg.2 hr.le)]
  simpa only [r, div_eq_mul_inv, mul_comm (r⁻¹)] using mul_le_mul_of_nonneg_left he (inv_nonneg.2 hr.le)

#print axioms average_terminal_comparison

end

end DeterministicGame.PublicTree
