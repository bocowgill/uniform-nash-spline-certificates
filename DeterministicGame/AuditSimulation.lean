module

public import DeterministicGame.AuditTransfer
public import DeterministicGame.ReductionAssembly

/-! # From simulator equilibria to fixed adaptive witnesses -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

/-- The loss factor is independent of the strategy profile and of the horizon. -/
def regretFactor (K L M : ℝ) (players : ℕ) : ℝ :=
  let C := paymentBound K L M
  let D := C + M
  1 + D + D * (1 + C) * ((players : ℝ) + 1) / (L-M)

theorem regretFactor_pos (hK : 0 ≤ K) (hM : 0 ≤ M) (hLM : M < L) (players : ℕ) :
    0 < regretFactor K L M players := by
  have hden := sub_pos.mpr hLM
  unfold regretFactor paymentBound
  positivity

/-- The supplied simulator regret bound implies a corrected-game bound at
the same number of rounds, for every physical behavioral deviation. -/
theorem corrected_regret_total (θ : ℝ≥0∞) (hθ : θ < 1) (m : ℝ) (hm : MassFloor G m)
    (π : (E).Profile) (hM : G.rewardBound ≤ M) (hK : 0 ≤ K) (hLM : M < L)
    (hscale : M+1 ≤ K * (θ.toReal * m) - L)
    (n : ℕ) (h : G.History) (e : ℝ) (hr : RoundRegret G K L M π n h e)
    (i : I) (τ : G.Strategy i) :
    (correctedRows G K L M θ π).historyTotal hθ
      (G.revise (physicalProfile G K L M π) i τ) i n h ≤
      (correctedRows G K L M θ π).historyTotal hθ (physicalProfile G K L M π) i n h +
      regretFactor K L M (Fintype.card I) * (n * e) := by
  let C := paymentBound K L M
  let D := C + M
  let T := testWeight G K L M π n h
  let B := badWeight G K L M θ π n h
  let Q := correctedRows G K L M θ π
  let σ := physicalProfile G K L M π
  let u := Q.historyTotal hθ σ i n h
  have hM₀ := G.rewardBound_nonneg.trans hM
  have hC : 0 ≤ C := by unfold C paymentBound; positivity
  have hD : 0 ≤ D := add_nonneg hC hM₀
  have bound : physicalRewardBound G M := by
    intro j z
    have h := G.norm_stageReward_le j ⟨Game.History.initial z.1, z.2⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans hM
  have hT : T ≤ (Fintype.card I + 1 : ℝ) * (n * e) / (L-M) :=
    testWeight_le_of_regret G K L M π n h hM₀ hLM
      (fun j z ↦ (abs_le.mp (bound j z)).1) e hr
  have hB : B ≤ n * e + C * T :=
    badWeight_le_of_regret G K L M θ hθ m hm π i hK hM₀ bound hscale n h e hr
  have hg : roundTotal G K L M π (some i) n h - u ≤ D * (T+B) :=
    le_trans (le_abs_self _) (corrected_honest_error G K L M π hθ i hK hM bound n h)
  have hd := lifted_deviation_dominates G K L M hθ m hm π i τ hM hK hscale n h
  have hr' := hr (some i) (liftedDeviation G K L M hθ m hm π i τ)
  calc
    _ ≤ roundTotal G K L M π (some i) n h + n * e := hd.trans hr'
    _ ≤ u + (n * e + D * (T+B)) := by linarith only [hg]
    _ ≤ u + (n * e + D * (T + (n * e + C * T))) := by gcongr
    _ = u + ((1 + D) * (n * e) + D * (1+C) * T) := by ring
    _ ≤ u + ((1+D) * (n * e) + D * (1+C) *
        ((Fintype.card I + 1 : ℝ) * (n * e) / (L-M))) := by gcongr
    _ = _ := by unfold regretFactor D C; ring

theorem roundRegret_of_average (π : (E).Profile) (s : S) (n : ℕ) (hn : 0 < n) (e : ℝ)
    (hr : ∀ (j : Option I) (τ : (E).Strategy j),
      (E).expectedAverage (decide G s) ((E).revise π j τ) j (2*n) ≤
        (E).expectedAverage (decide G s) π j (2*n) + e) :
    RoundRegret G K L M π n (Game.History.initial s) e := by
  intro j τ
  have hh := hr j τ
  rw [even_average_eq_roundTotal, even_average_eq_roundTotal] at hh
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hscaled := mul_le_mul_of_nonneg_left hh hn'.le
  simpa only [mul_add, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul] using hscaled

#print axioms corrected_regret_total
#print axioms roundRegret_of_average

omit K L M in
/-- Uniform equilibria of the deterministic simulators supply the exact
adaptive witness predicate, with one selected row rule and profile before
all large horizons. The bounds in fact hold at every sufficiently large
number of physical rounds. -/
theorem adaptiveWitnesses_of_all_simulators
    (solved : ∀ K L M : ℝ, (game G K L M).HasUniformPayoffs (fun _ _ ↦ True))
    (s : S) : AdaptiveWitnesses G s := by
  intro θ hθpos hθsmall ε hε
  have hθ : θ < 1 := hθsmall.trans (by norm_num)
  have htop : θ ≠ ∞ := (hθ.trans ENNReal.one_lt_top).ne
  obtain ⟨m, hm, hfloor⟩ := exists_nominal_mass_floor G
  have hden : 0 < θ.toReal * m := mul_pos (ENNReal.toReal_pos hθpos.ne' htop) hm
  let M := G.rewardBound
  let L := M + 1
  let K := (M + 1 + L) / (θ.toReal * m)
  have hM : 0 ≤ M := G.rewardBound_nonneg
  have hLM : M < L := by dsimp [L]; linarith
  have hK : 0 ≤ K := by unfold K L; positivity
  have hscale : M + 1 ≤ K * (θ.toReal * m) - L := by
    have he : K * (θ.toReal * m) = M + 1 + L := by
      unfold K
      exact div_mul_cancel₀ _ hden.ne'
    linarith only [he]
  let F := regretFactor K L M (Fintype.card I)
  have hF : 0 < F := regretFactor_pos K L M hK hM hLM _
  let e := ε / F
  have he : 0 < e := div_pos hε hF
  have hef : F * e = ε := by unfold e; rw [mul_div_cancel₀ _ hF.ne']
  obtain ⟨v, hv⟩ := solved K L M
  obtain ⟨π, _, H₀, _, hw⟩ := hv e he
  refine ⟨correctedRows G K L M θ π, physicalProfile G K L M π, fun H ↦ ?_⟩
  let N := max H (max H₀ 1)
  have hn : 0 < N := (le_max_right H₀ 1).trans (le_max_right H _)
  have hh : H₀ ≤ 2*N := by
    have h := (le_max_left H₀ 1).trans (le_max_right H (max H₀ 1))
    omega
  have hr := roundRegret_of_average G K L M π s N hn e
    (fun j τ ↦ (hw (decide G s) j (2*N) hh).2 τ)
  refine ⟨N, le_max_left _ _, fun i τ ↦ ?_⟩
  rw [RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.expectedAverage_eq_historyTotal]
  have ht := corrected_regret_total G K L M θ hθ m hfloor π (le_refl M) hK hLM hscale
    N (Game.History.initial s) e hr i τ
  have hs := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
  have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hc : (N : ℝ)⁻¹ * (F * (N * e)) = ε := by
    calc
      _ = F * e := by field_simp
      _ = ε := hef
  dsimp only [F] at hc
  simpa only [mul_add, hc] using hs

omit K L M in
/-- Once adaptive extraction is available, a failing physical game yields
a failing simulator of that very game with precisely one added player. -/
theorem simulator_counterexample (extract : AdaptiveExtraction G)
    (fail : ¬ G.HasUniformPayoffs (fun _ _ ↦ True)) :
    ∃ K L M : ℝ, HasDeterministicTransitions (game G K L M) ∧
      ¬ (game G K L M).HasUniformPayoffs (fun _ _ ↦ True) := by
  by_contra! hall
  apply fail
  apply hasUniformPayoffs_of_uniformAt
  intro s
  exact extract s (adaptiveWitnesses_of_all_simulators G
    (fun K L M ↦ hall K L M (game_deterministic G K L M)) s)

omit K L M in
/-- The sole remaining theorem hypothesis for the full universal reduction
is the stated adaptive extraction assertion on the physical game. -/
theorem fullReduction_of_extraction
    (extract : ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S), AdaptiveExtraction G) :
    FullReduction := by
  apply fullReduction_of_adaptive _ extract
  intro h I S _ _ G s
  exact adaptiveWitnesses_of_all_simulators G (fun K L M ↦
    h (Option I) (State G) (game G K L M) (game_deterministic G K L M)) s

#print axioms adaptiveWitnesses_of_all_simulators
#print axioms simulator_counterexample
#print axioms fullReduction_of_extraction

end

end DeterministicGame.TransitionSimulation
