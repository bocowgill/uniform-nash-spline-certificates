module

public import DeterministicGame.RegionalAlarmEvaluation

/-! # False alarms and bounded score overshoot -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance alarmMomentsOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

theorem pmf_real_mass {J : Type*} [Fintype J] (p : PMF J) : ∑ j, (p j).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun j _ ↦ p.apply_ne_top j)]
  simpa only [tsum_fintype,ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe

namespace RegionalMonitor

variable (R : RegionalMonitor G)

omit [Nonempty I] in
theorem increment_bound (K : ℝ) (hK : 0 ≤ K) (Fbound : ∀ i h, |R.potential i h| ≤ K)
    (i : I) (h : G.History) (a : G.Action i h.current) :
    |R.increment i h a| ≤ 2*(G.rewardBound+K) := by
  let B := G.rewardBound+K
  have b0 : 0 ≤ B := add_nonneg G.rewardBound_nonneg hK
  let f := adjustedReward R.potential i h
  have rowBound (b : G.JointAction h.current) : |f b| ≤ B := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · have re := G.norm_stageReward_le i (⟨h,b⟩ : G.Turn)
      simpa only [Real.norm_eq_abs,Game.stageReward] using re
    · calc
        _ ≤ ∑ t, |(G.transition h.current b t).toReal*feasibleContinuation G h (R.potential i) b t| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t, (G.transition h.current b t).toReal*K := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          unfold feasibleContinuation
          split_ifs
          · exact Fbound i _
          · simpa only [abs_zero] using hK
        _ = K := by rw [← Finset.sum_mul,pmf_real_mass,one_mul]
  have own (b : G.Action i h.current) : |pureScore R.prescription i h f b| ≤ B := by
    let x : StateProduct G h.current := fun j ↦ R.prescription j h
    have lo := statePure_mono G i h.current x (fun _ ↦ -B) f b (fun a ↦ (abs_le.1 (rowBound a)).1)
    have hi := statePure_mono G i h.current x f (fun _ ↦ B) b (fun a ↦ (abs_le.1 (rowBound a)).2)
    rw [statePure_const] at lo hi
    exact abs_le.2 ⟨lo,hi⟩
  have mean : |∑ b, (R.prescription i h b).toReal*pureScore R.prescription i h f b| ≤ B := by
    calc
      _ ≤ ∑ b, |(R.prescription i h b).toReal*pureScore R.prescription i h f b| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (R.prescription i h b).toReal*B := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (own b) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul,pmf_real_mass,one_mul]
  unfold increment ownScoreIncrement
  exact (abs_sub _ _).trans (by linarith only [own a,mean])

theorem rawScore_active_upper (hB : 0 ≤ R.offset) (hv : 0 ≤ R.slope)
    (i : I) (h : G.History) (live : R.active h) :
    R.rawScore i h ≤ R.slope*R.scale h := by
  induction h using Game.History.induction with
  | init s => simp only [R.rawScore_start,scale,R.mark_start,add_zero]; exact mul_nonneg hv hB
  | step k a t hk _ =>
    let o : PublicOutcome G k := ⟨a,⟨t,hk⟩⟩
    have before : R.active k := by
      by_contra e
      change (R.memory (o.history G)).mark = none at live
      rw [R.freeze k o e] at live
      exact e live
    exact (R.continues_only_supported k o before live i).2

theorem rawScore_upper (hB : 0 ≤ R.offset) (hv : 0 ≤ R.slope)
    (D : ℝ) (hD : 0 ≤ D) (incr : ∀ i h a, |R.increment i h a| ≤ D)
    (i : I) (h : G.History) : R.rawScore i h ≤ R.slope*R.scale h+D := by
  induction h using Game.History.induction with
  | init s =>
    simp only [R.rawScore_start,scale,R.mark_start,add_zero]
    exact add_nonneg (mul_nonneg hv hB) hD
  | step k a t hk ih =>
    let o : PublicOutcome G k := ⟨a,⟨t,hk⟩⟩
    change R.rawScore i (o.history G) ≤ R.slope*R.scale (o.history G)+D
    by_cases live : R.active k
    · have le := R.rawScore_active_upper hB hv i k live
      have bd := (abs_le.1 (incr i k (o.1 i))).2
      have step := R.active_step k o live
      rw [step.2 i,scale,step.1]
      have pos := mul_nonneg hv (show (0:ℝ) ≤ 1 by norm_num)
      change R.rawScore i k ≤ R.slope*(R.offset+R.elapsed k) at le
      linarith only [le,bd,pos]
    · simpa only [rawScore,scale,elapsed,R.freeze k o live] using ih

open scoped Classical in
/-- Each player's label has small probability whenever that player follows
the prescription through the alarm. An unsupported move can increase that
label's test statistic only on an outcome of conditional probability zero. -/
theorem label_probability (ρ : G.Profile) (i : I)
    (agree : ∀ h, R.active h → ρ i h = R.prescription i h)
    (hb : 1 < R.offset) (hv : 0 < R.slope) (D : ℝ) (hD : 0 ≤ D)
    (incr : ∀ h a, |R.increment i h a| ≤ D)
    (s : S) (hs : s ∈ R.C) (N : ℕ) :
    terminalMean ρ (fun h ↦ if R.labeled i h then 1 else 0) N (Game.History.initial s) ≤
      D^2/((R.offset-1)*R.slope^2) := by
  classical
  let root := Game.History.initial (G := G) s
  have liveRoot : R.active root := R.active_initial s hs
  have scaleRoot : R.scale root = R.offset := by simp only [scale,root,R.mark_start,add_zero]
  rw [← scaleRoot]
  apply falseAlarm_bound ρ root R.scale (R.testScore i) R.active (R.labeled i) D R.slope hv
  · intro h
    exact hb.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have no : ¬ R.labeled i root := fun yes ↦ R.labeled_not_active i root yes liveRoot
    simp only [testScore,ite_eq_right no,root,R.rawScore_start]
  · intro h live
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ ρ j h) o
    have elapsed (o : PublicOutcome G h) := (R.active_step h o live).1
    have no : ¬ R.labeled i h := fun yes ↦ R.labeled_not_active i h yes live
    have stat (o : PublicOutcome G h) (hp : p o ≠ 0) :
        R.testScore i (o.history G) - R.testScore i h = R.increment i h (o.1 i) := by
      have eq : R.testScore i (o.history G) = R.rawScore i (o.history G) := by
        unfold testScore
        split_ifs with yes
        · rcases R.mark_support_or_cross h o live i yes with flag | cross
          · have ok := (outcomeMass_ne_zero ρ h o).1 hp i
            rw [agree h live] at ok
            exact (ok flag).elim
          · exact max_eq_left cross.le
        · rfl
      rw [eq,testScore,ite_eq_right no,(R.active_step h o live).2 i]
      ring
    have eq (power : ℕ) : (∑ o, p o*(R.testScore i (o.history G)-R.testScore i h)^power) =
        ∑ o, p o*(R.increment i h (o.1 i))^power := by
      apply Finset.sum_congr rfl
      intro o _
      by_cases hp : p o = 0
      · simp only [hp,zero_mul]
      · rw [stat o hp]
    refine ⟨fun o ↦ by rw [scale,elapsed,scale,add_assoc],?_,?_⟩
    · have one := eq 1
      simp only [pow_one] at one
      change (∑ o, p o*(R.testScore i (o.history G)-R.testScore i h)) = 0
      rw [one]
      change (∑ o, PublicTree.outcomeMass (fun j ↦ ρ j h) o *
        ownScoreIncrement R.prescription h i (adjustedReward R.potential i h) (o.1 i)) = 0
      rw [ownAction_mean,agree h live]
      simp only [ownScoreIncrement,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pmf_real_mass,
        one_mul,sub_self]
    · change (∑ o, p o*(R.testScore i (o.history G)-R.testScore i h)^2) ≤ D^2
      rw [eq 2]
      calc
        _ ≤ ∑ o, p o*D^2 := by
          apply Finset.sum_le_sum
          intro o _
          apply mul_le_mul_of_nonneg_left _ (PublicTree.outcomeMass_nonneg _ _)
          have hu := incr h (o.1 i)
          nlinarith only [sq_abs (R.increment i h (o.1 i)),
            mul_nonneg (sub_nonneg.2 hu) (add_nonneg hD (abs_nonneg (R.increment i h (o.1 i))))]
        _ = _ := by rw [← Finset.sum_mul,show (∑ o, p o) = 1 from PublicTree.sum_outcomeMass _,one_mul]
  · intro h dead o
    have eq := R.freeze h o dead
    exact ⟨by simp only [scale,elapsed,eq],by simp [testScore,labeled,rawScore,scale,elapsed,eq]⟩
  · intro h yes
    simp only [testScore,ite_eq_left yes,le_max_right]

#print axioms RegionalMonitor.increment_bound
#print axioms RegionalMonitor.label_probability

end RegionalMonitor
end
end DeterministicGame.RegionalOccupation
