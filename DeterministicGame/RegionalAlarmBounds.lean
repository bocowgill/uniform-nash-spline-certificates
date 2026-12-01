module

public import DeterministicGame.RegionalAlarmPayoff
public import DeterministicGame.PublicTreeImplementation

/-! # Uniform bounds for the installed public monitor -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance alarmBoundsOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

omit [Nonempty I] in
theorem terminalMean_sum {J : Type*} [Fintype J] (σ : G.Profile)
    (a : J → G.History → ℝ) (n : ℕ) (h : G.History) :
    terminalMean σ (fun k ↦ ∑ j, a j k) n h = ∑ j, terminalMean σ (a j) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [terminalMean,ih,Finset.mul_sum]
    rw [Finset.sum_comm]

omit [Nonempty I] in
theorem nominalTotal_eq_mul_average (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    PublicTree.nominalTotal σ i n h = (n:ℝ)*G.expectedAverageFrom h σ i n := by
  by_cases hn : n = 0
  · subst n
    simp only [PublicTree.nominalTotal,RelativeRows.historyTotal_zero,Nat.cast_zero,zero_mul]
  · rw [PublicTree.average_eq_nominalTotal,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn),one_mul]

omit [Nonempty I] in
theorem nominalTotal_abs_le (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    |PublicTree.nominalTotal σ i n h| ≤ (n:ℝ)*G.rewardBound := by
  rw [nominalTotal_eq_mul_average,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← RelativeRows.nominal_expectedAverageFrom,← Real.norm_eq_abs]
  exact RelativeRows.norm_expectedAverage_le (RelativeRows.nominal G) (by norm_num) σ h i n

namespace RegionalMonitor

variable (R : RegionalMonitor G)

def wrong (i : I) (h : G.History) : Prop := ∃ j ≠ i, R.labeled j h

open scoped Classical in
theorem label_sum_bound (ρ : G.Profile) (J : Finset I) (α : ℝ)
    (s : S) (N : ℕ) (labels : ∀ j ∈ J, terminalMean ρ (fun h ↦ if R.labeled j h then 1 else 0)
      N (Game.History.initial s) ≤ α) :
    terminalMean ρ (fun h ↦ if ∃ j ∈ J, R.labeled j h then 1 else 0) N (Game.History.initial s) ≤
      (J.card:ℝ)*α := by
  classical
  let A := { j // j ∈ J }
  have point (h : G.History) : (if ∃ j ∈ J, R.labeled j h then (1:ℝ) else 0) ≤
      ∑ j : A, if R.labeled j.1 h then 1 else 0 := by
    split_ifs with ex
    · obtain ⟨j,hj,yes⟩ := ex
      let t : A := ⟨j,hj⟩
      have e : (if R.labeled t.1 h then (1:ℝ) else 0) = 1 := ite_eq_left yes
      exact e.symm.le.trans (Finset.single_le_sum (f := fun j : A ↦ if R.labeled j.1 h then (1:ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t))
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  refine (terminalMean_mono ρ point N (Game.History.initial s)).trans ?_
  rw [terminalMean_sum,← Fintype.card_coe J,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ ↦ labels j.1 j.2

open scoped Classical in
theorem alarm_mass_upper (σ : G.Profile) (s : S) (N : ℕ) (α : ℝ)
    (label : ∀ j, terminalMean σ (fun h ↦ if R.labeled j h then 1 else 0)
      N (Game.History.initial s) ≤ α) :
    terminalMean σ (fun h ↦ if R.active h then 0 else 1) N (Game.History.initial s) ≤
      (Fintype.card I:ℝ)*α := by
  classical
  have e (h : G.History) : (if R.active h then (0:ℝ) else 1) =
      (if ∃ j ∈ (Finset.univ : Finset I), R.labeled j h then 1 else 0) := by
    unfold active labeled
    cases eq : (R.memory h).mark with
    | none => simp
    | some q => rcases q with ⟨j,k⟩; simp
  simpa only [← e,Finset.card_univ] using R.label_sum_bound σ Finset.univ α s N (fun j _ ↦ label j)

open scoped Classical in
theorem wrong_mass_upper (ρ : G.Profile) (s : S) (N : ℕ) (i : I) (α : ℝ) (hα : 0 ≤ α)
    (label : ∀ j ≠ i, terminalMean ρ (fun h ↦ if R.labeled j h then 1 else 0)
      N (Game.History.initial s) ≤ α) :
    terminalMean ρ (fun h ↦ if R.wrong i h then 1 else 0) N (Game.History.initial s) ≤
      (Fintype.card I:ℝ)*α := by
  classical
  let J := Finset.univ.erase i
  have q := R.label_sum_bound ρ J α s N (fun j hj ↦ label j (Finset.ne_of_mem_erase hj))
  have cmp : terminalMean ρ (fun h ↦ if R.wrong i h then 1 else 0) N (Game.History.initial s) ≤
      terminalMean ρ (fun h ↦ if ∃ j ∈ J, R.labeled j h then 1 else 0) N (Game.History.initial s) := by
    apply terminalMean_mono
    intro h
    by_cases ha : R.wrong i h
    · obtain ⟨j,hji,hj⟩ := ha
      have one : R.wrong i h := ⟨j,hji,hj⟩
      have two : ∃ j ∈ J, R.labeled j h := ⟨j,Finset.mem_erase.2 ⟨hji,Finset.mem_univ _⟩,hj⟩
      rw [ite_eq_left one,ite_eq_left two]
    · rw [ite_eq_right ha]
      split_ifs <;> norm_num
  exact cmp.trans (q.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset _ _))) hα))

open scoped Classical in
theorem tail_after_bound (m : I → S → ℝ) (d : I → ℝ) (M η : ℝ) (H : ℕ)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M) (hη : 0 ≤ η)
    (punish : ∀ (j : I) (h : G.History) (n : ℕ), n ≥ H → ∀ τ : G.Strategy j,
      G.expectedAverageFrom h (G.revise (R.punishment j h) j τ) j n ≤ m j h.current+η)
    (i : I) (τ : G.Strategy i) (h : G.History) (dead : ¬R.active h) (n : ℕ) :
    PublicTree.nominalTotal (G.revise R.profile i τ) i n h ≤
      (n:ℝ)*(R.tailCap m d M i h+η)+2*M*H+(n:ℝ)*(2*M)*(if R.wrong i h then 1 else 0) := by
  classical
  have hM₀ := G.rewardBound_nonneg.trans hM
  have n₀ := Nat.cast_nonneg (α := ℝ) n
  have hb := (le_abs_self _).trans ((nominalTotal_abs_le (G.revise R.profile i τ) i n h).trans
    (mul_le_mul_of_nonneg_left hM n₀))
  have extra : 0 ≤ 2*M*(H:ℝ) := by positivity
  have scalar : 0 ≤ (n:ℝ)*(2*M)*(if R.wrong i h then 1 else 0) := by
    apply mul_nonneg (by positivity)
    split_ifs <;> norm_num
  cases e : (R.memory h).mark with
  | none => exact (dead e).elim
  | some q =>
    rcases q with ⟨j,k⟩
    by_cases eq : k = h
    · subst k
      have cap : R.tailCap m d M i h = m i h.current := by simp [tailCap,e]
      rw [cap]
      by_cases ji : j = i
      · subst j
        by_cases late : H ≤ n
        · have agr := installedAlarm_agrees R.C R.prescription R.potential R.offset R.slope
            R.punishment h (i,h) e
          have avg : G.expectedAverageFrom h (G.revise R.profile i τ) i n =
              G.expectedAverageFrom h (G.revise (R.punishment i h) i τ) i n := by
            apply PublicTree.average_congr_descends
            intro k hk j
            by_cases e : j = i
            · subst j; simp only [Game.revise_same]
            · simp only [Game.revise_other _ _ _ e]
              exact agr k hk j
          rw [nominalTotal_eq_mul_average,avg]
          have le := mul_le_mul_of_nonneg_left (punish i h n late τ) n₀
          linarith only [le,extra,scalar]
        · have nH : (n:ℝ) ≤ H := Nat.cast_le.2 (le_of_lt (lt_of_not_ge late))
          have nm := mul_le_mul_of_nonneg_left nH (show 0 ≤ 2*M by positivity)
          have cost := mul_le_mul_of_nonneg_left (show -M ≤ m i h.current+η by
            linarith only [(abs_le.1 (hm i h.current)).1,hη]) n₀
          linarith only [nm,cost,hb,scalar]
      · have wrong : R.wrong i h := ⟨j,ji,h,e⟩
        rw [ite_eq_left wrong,mul_one]
        have cost := mul_le_mul_of_nonneg_left (show -M ≤ m i h.current+η by
          linarith only [(abs_le.1 (hm i h.current)).1,hη]) n₀
        linarith only [hb,cost,extra]
    · have cap : R.tailCap m d M i h = M := by simp only [tailCap,e,ite_eq_right eq]
      rw [cap]
      have cost := mul_nonneg n₀ hη
      linarith only [hb,cost,extra,scalar]

open scoped Classical in
/-- Apply the conditional successor cap and pay the minmax transient and
any wrong label once at the deadline. -/
theorem tail_upper (closed : R.ClosedPrescription) (caps : R.OverrideCap m d)
    (floor : ∀ i t, t ∈ R.C → m i t ≤ d i) (M η : ℝ) (H : ℕ)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M) (hη : 0 ≤ η)
    (punish : ∀ (j : I) (h : G.History) (n : ℕ), n ≥ H → ∀ τ : G.Strategy j,
      G.expectedAverageFrom h (G.revise (R.punishment j h) j τ) j n ≤ m j h.current+η)
    (i : I) (τ : G.Strategy i) (s : S) (hs : s ∈ R.C) (N : ℕ) (β : ℝ)
    (wrongMass : terminalMean (G.revise R.profile i τ) (fun h ↦ if R.wrong i h then 1 else 0)
      N (Game.History.initial s) ≤ β) :
    let ρ := G.revise R.profile i τ
    let root := Game.History.initial (G := G) s
    stageTotal ρ (fun h o ↦ if R.active h then 0 else G.reward i h.current o.1) N root ≤
      (d i+η)*stageTotal ρ (fun h _ ↦ if R.active h then 0 else 1) N root +
        2*M*H+(N:ℝ)*(2*M)*β := by
  classical
  intro ρ root
  have hM₀ := G.rewardBound_nonneg.trans hM
  let cap := R.tailCap m d M i
  have alive : R.active root := R.active_initial s hs
  have capAlive (h : G.History) (hA : R.active h) : cap h = d i := by
    simp only [cap,tailCap,show (R.memory h).mark = none from hA]
  have freeze (h : G.History) (dead : ¬R.active h) (o : PublicOutcome G h) :
      ¬ R.active (o.history G) ∧ (R.wrong i (o.history G) ↔ R.wrong i h) := by
    simp only [active,wrong,labeled,R.freeze h o dead]
    exact ⟨dead,trivial⟩
  have bound := stoppedTail_upper ρ i R.active (R.wrong i) cap (d i) η (2*M*H) (2*M)
    (by positivity) (by positivity) capAlive
    (R.tailCap_drift closed m d M caps floor i τ) freeze
    (fun h hd n ↦ R.tail_after_bound m d M η H hM hm hη punish i τ h hd n) N root
  have one : terminalMean ρ (fun h ↦ if R.active h then 0 else 1) N root ≤ 1 := by
    have le := terminalMean_mono ρ (g := fun _ ↦ (1:ℝ))
      (fun h ↦ show (if R.active h then (0:ℝ) else 1) ≤ 1 from by split_ifs <;> norm_num) N root
    simpa only [terminalMean_const] using le
  have dr := mul_le_mul_of_nonneg_left one (show 0 ≤ 2*M*(H:ℝ) by positivity)
  have ee := mul_le_mul_of_nonneg_left wrongMass (show 0 ≤ (N:ℝ)*(2*M) by positivity)
  simp only [capAlive root alive,sub_self,mul_zero,add_zero] at bound
  linarith only [bound,dr,ee]

#print axioms RegionalMonitor.alarm_mass_upper
#print axioms RegionalMonitor.tail_upper

end RegionalMonitor
end
end DeterministicGame.RegionalOccupation
