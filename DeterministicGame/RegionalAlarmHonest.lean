module

public import DeterministicGame.RegionalAlarmBounds

/-! # Honest payoffs and simultaneous all-horizon bounds -/

@[expose] public section

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance alarmHonestOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

namespace RegionalMonitor

variable (R : RegionalMonitor G)

private theorem honest_drift (closed : R.ClosedPrescription) (b : I → ℝ)
    (center : R.Centered b) (i : I) (h : G.History) :
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ R.profile j h) o
    (∑ o, p o*R.headReward i h o) =
      b i*(∑ o, p o*R.headTime h o) +
        terminalMean R.profile (fun k ↦ -R.frozenPot i k) 1 h - (-R.frozenPot i h) := by
  classical
  intro p
  have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
  change (∑ o, p o*R.headReward i h o) = b i*(∑ o,p o*R.headTime h o) +
    (∑ o, p o*(-R.frozenPot i (o.history G)))-(-R.frozenPot i h)
  by_cases live : R.active h
  · have eq : (fun j ↦ R.profile j h) = fun j ↦ R.prescription j h := funext (R.active_eq h live)
    have cd := center i h (R.active_inside closed h live)
    rw [← eq] at cd
    change (∑ o, p o*(G.reward i h.current o.1+R.potential i (o.history G))) = _ at cd
    have now : R.frozenPot i h = R.potential i h := by
      simp only [frozenPot,show (R.memory h).mark = none from live]
    simp only [headReward,headTime,ite_eq_left live,now,(fun o ↦ (R.frozenPot_step h o live i).2),mul_neg,
      Finset.sum_neg_distrib,mul_one,mass]
    simp only [mul_add,Finset.sum_add_distrib] at cd
    linarith only [cd]
  · have same (o : PublicOutcome G h) : R.frozenPot i (o.history G) = R.frozenPot i h := by
      have e := R.freeze h o live
      unfold frozenPot
      rw [e]
      cases mk : (R.memory h).mark with
      | none => exact (live mk).elim
      | some q => rcases q with ⟨j,k⟩; rfl
    simp only [headReward,headTime,ite_eq_right live,mul_zero,Finset.sum_const_zero,zero_add,same,
      ← Finset.sum_mul,mass,one_mul,sub_self]

open scoped Classical in
theorem honest_total_bound (closed : R.ClosedPrescription) (b : I → ℝ)
    (center : R.Centered b) (M K : ℝ) (hM : G.rewardBound ≤ M)
    (bBound : ∀ i, |b i| ≤ M) (Fbound : ∀ i h, |R.potential i h| ≤ K)
    (i : I) (s : S) (N : ℕ) (β : ℝ)
    (alarmMass : terminalMean R.profile (fun h ↦ if R.active h then 0 else 1)
      N (Game.History.initial s) ≤ β) :
    |PublicTree.nominalTotal R.profile i N (Game.History.initial s)-(N:ℝ)*b i| ≤
      2*K+(N:ℝ)*(2*M)*β := by
  classical
  let h₀ := Game.History.initial (G := G) s
  let σ := R.profile
  let Q := stageTotal σ R.headTime N h₀
  let T := stageTotal σ (fun h _ ↦ if R.active h then (0:ℝ) else 1) N h₀
  let r := stageTotal σ (R.headReward i) N h₀
  let p (h : G.History) (o : PublicOutcome G h) := if R.active h then 0 else G.reward i h.current o.1
  let t := stageTotal σ p N h₀
  have dur : Q+T = N := by
    dsimp only [Q,T]
    rw [← stageTotal_add]
    have e : (fun (h : G.History) (o : PublicOutcome G h) ↦ R.headTime h o +
        (if R.active h then (0:ℝ) else 1)) = fun _ _ ↦ 1 := by
      funext h o
      simp only [headTime]
      split_ifs <;> norm_num
    rw [e,stageTotal_const,mul_one]
  have tot : r+t = PublicTree.nominalTotal σ i N h₀ := by
    dsimp only [r,t]
    rw [← stageTotal_add,nominalTotal_eq_stageTotal]
    congr 1
    funext h o
    simp only [headReward,p]
    split_ifs <;> simp
  have bef := stageTotal_account σ (R.headReward i) R.headTime (fun h ↦ -R.frozenPot i h) (b i)
    (R.honest_drift closed b center i) N h₀
  change r = b i*Q + terminalMean σ (fun h ↦ -R.frozenPot i h) N h₀ - (-R.frozenPot i h₀) at bef
  have potential := R.pot_bound K Fbound i
  have upper := terminalMean_mono σ (f := fun h ↦ -R.frozenPot i h) (g := fun _ ↦ K)
    (fun h ↦ by linarith only [(abs_le.1 (potential h)).1]) N h₀
  have lower := terminalMean_mono σ (f := fun _ ↦ -K) (g := fun h ↦ -R.frozenPot i h)
    (fun h ↦ by linarith only [(abs_le.1 (potential h)).2]) N h₀
  rw [terminalMean_const] at upper lower
  have rErr : |r-b i*Q| ≤ 2*K := abs_le.2
    ⟨by linarith only [bef,lower,(abs_le.1 (potential h₀)).1],
      by linarith only [bef,upper,(abs_le.1 (potential h₀)).2]⟩
  have mul (c : ℝ) (q : ∀ h, PublicOutcome G h → ℝ) (n : ℕ) (h : G.History) :
      stageTotal σ (fun k o ↦ c*q k o) n h = c*stageTotal σ q n h := by
    induction n generalizing h with
    | zero => simp [stageTotal]
    | succ n ih =>
      simp only [stageTotal,ih,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  let q (h : G.History) (_ : PublicOutcome G h) : ℝ := if R.active h then 0 else 1
  have point (h : G.History) (o : PublicOutcome G h) : -M*q h o ≤ p h o ∧ p h o ≤ M*q h o := by
    have bound : |G.reward i h.current o.1| ≤ M := by
      have re := G.norm_stageReward_le i (⟨h,o.1⟩ : G.Turn)
      exact (show |G.reward i h.current o.1| ≤ G.rewardBound from
        by simpa only [Game.stageReward,Real.norm_eq_abs] using re).trans hM
    dsimp only [p,q]
    split_ifs
    · simp only [mul_zero,le_refl,and_self]
    · simp only [mul_one]
      exact abs_le.1 bound
  have tp := stageTotal_mono σ (fun h o ↦ (point h o).2) N h₀
  have tl := stageTotal_mono σ (fun h o ↦ (point h o).1) N h₀
  rw [mul] at tp tl
  have tBound : |t| ≤ M*T := abs_le.2 ⟨by simpa only [neg_mul] using tl,tp⟩
  have posT : 0 ≤ T := by
    have lep := stageTotal_mono σ (r := fun _ _ ↦ 0) (q := q)
      (fun h _ ↦ by dsimp only [q]; split_ifs <;> norm_num) N h₀
    rw [stageTotal_const,mul_zero] at lep
    exact lep
  have tAlarm := alarmDuration_upper σ R.active (fun h hd o ↦ by
    unfold active at *
    rw [R.freeze h o hd]
    exact hd) N h₀
  have tLim : T ≤ (N:ℝ)*β :=
    tAlarm.trans (mul_le_mul_of_nonneg_left alarmMass (Nat.cast_nonneg _))
  have all : PublicTree.nominalTotal σ i N h₀ - (N:ℝ)*b i = (r-b i*Q)+(t-b i*T) := by
    rw [← tot,← dur]; ring
  rw [all]
  have bv : |b i*T| ≤ M*T := by
    rw [abs_mul,abs_of_nonneg posT]
    exact mul_le_mul_of_nonneg_right (bBound i) posT
  have main := (abs_add_le (r-b i*Q) (t-b i*T)).trans
    (add_le_add rErr ((abs_sub t (b i*T)).trans (add_le_add tBound bv)))
  have final := mul_le_mul_of_nonneg_left tLim (show 0 ≤ 2*M from mul_nonneg (by norm_num) (G.rewardBound_nonneg.trans hM))
  linarith only [main,final]

#print axioms RegionalMonitor.honest_total_bound

end RegionalMonitor
end
end DeterministicGame.RegionalOccupation
