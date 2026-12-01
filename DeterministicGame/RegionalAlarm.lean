module

public import DeterministicGame.PublicHistoryRegister
public import DeterministicGame.MenuSchedulePotential

/-! # Monitoring a public visit schedule and recording its first alarm -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance regionalAlarmJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance regionalAlarmOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

/-- The statistic whose conditional deviation is recorded. The continuation
part averages over the successor before the successor is observed. -/
def adjustedReward (F : I → G.History → ℝ) (i : I) (h : G.History)
    (a : G.JointAction h.current) : ℝ :=
  G.reward i h.current a +
    ∑ t, (G.transition h.current a t).toReal * feasibleContinuation G h (F i) a t

theorem adjustedReward_mean (F : I → G.History → ℝ) (i : I) (h : G.History)
    (σ : G.Profile) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
      (G.reward i h.current o.1 + F i (o.history G))) =
    ∑ a : G.JointAction h.current, (G.jointPMF σ h a).toReal * adjustedReward F i h a := by
  classical
  let f (a : G.JointAction h.current) (t : S) :=
    G.reward i h.current a + feasibleContinuation G h (F i) a t
  have e (o : PublicOutcome G h) :
      f o.1 o.2.1 = G.reward i h.current o.1+F i (o.history G) := by
    simp only [f, feasibleContinuation,dite_eq_left o.2.2, PublicOutcome.history]
  simp_rw [← e]
  rw [nominal_outcomeMass_sum_eq G σ h f]
  apply Finset.sum_congr rfl
  intro a _
  have mass : ∑ t, (G.transition h.current a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition h.current a).apply_ne_top t)]
    simpa only [tsum_fintype,ENNReal.toReal_one] using congrArg ENNReal.toReal (G.transition h.current a).tsum_coe
  simp only [f,adjustedReward,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul]

variable (G) in
structure AlarmMemory where
  mark : Option (I × G.History)
  count : ℕ
  score : I → ℝ

open scoped Classical in
/-- Action support takes priority over a score alarm. The first label is
selected without looking at the successor. -/
def alarmLabel (σ : G.Profile) (h : G.History) (a : G.JointAction h.current)
    (crossed : I → Prop) : Option I :=
  if flag : ∃ i, σ i h (a i) = 0 then some (Classical.choose flag)
  else if test : ∃ i, crossed i then some (Classical.choose test) else none

omit [Fintype S] in
theorem alarmLabel_unsupported (σ : G.Profile) (h : G.History) (a : G.JointAction h.current)
    (crossed : I → Prop) (existence : ∃ i, σ i h (a i) = 0) :
    ∃ i, alarmLabel σ h a crossed = some i ∧ σ i h (a i) = 0 := by
  classical
  exact ⟨Classical.choose existence, by simp only [alarmLabel,dite_eq_left existence],
    Classical.choose_spec existence⟩

omit [Fintype S] in
theorem alarmLabel_sound (σ : G.Profile) (h : G.History) (a : G.JointAction h.current)
    (crossed : I → Prop) {i : I} (pick : alarmLabel σ h a crossed = some i) :
    σ i h (a i) = 0 ∨ crossed i := by
  classical
  unfold alarmLabel at pick
  split at pick
  · rename_i ex
    cases pick
    exact Or.inl (Classical.choose_spec ex)
  · split at pick
    · rename_i ex
      cases pick
      exact Or.inr (Classical.choose_spec ex)
    · simp at pick

omit [Fintype S] in
theorem alarmLabel_none (σ : G.Profile) (h : G.History) (a : G.JointAction h.current)
    (crossed : I → Prop) (pick : alarmLabel σ h a crossed = none) :
    ∀ i, σ i h (a i) ≠ 0 ∧ ¬crossed i := by
  classical
  intro i
  have h : ¬∃ j, σ j h (a j) = 0 := by
    rintro ⟨j,hj⟩
    obtain ⟨k,hk,_⟩ := alarmLabel_unsupported σ h a crossed ⟨j,hj⟩
    rw [pick] at hk
    simp at hk
  simp only [alarmLabel,dite_eq_right h] at pick
  have hb : ¬∃ j, crossed j := by
    intro e
    simp only [dite_eq_left e,reduceCtorEq] at pick
  exact ⟨fun e ↦ h ⟨i,e⟩,fun e ↦ hb ⟨i,e⟩⟩

variable [Nonempty I]

open scoped Classical in
def alarmStart (C : Finset S) (s : S) : AlarmMemory G :=
  ⟨if s ∈ C then none else some (Classical.choice ‹Nonempty I›, Game.History.initial s),
    0, fun _ ↦ 0⟩

def alarmAdvance (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (h : G.History) (o : PublicOutcome G h) (x : AlarmMemory G) : AlarmMemory G :=
  if x.mark.isSome then x else
  let score := fun i ↦ x.score i + ownScoreIncrement σ h i (adjustedReward F i h) (o.1 i)
  let mark := alarmLabel σ h o.1 (fun i ↦ v*(B+(x.count+1:ℕ)) < score i)
  ⟨mark.map (fun i ↦ (i,o.history G)),x.count+1,score⟩

def alarmRecord (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (h : G.History) : AlarmMemory G :=
  publicRegister (alarmStart C) (alarmAdvance σ F B v) h

theorem alarmRecord_initial (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (s : S) :
    alarmRecord C σ F B v (Game.History.initial s) = alarmStart C s :=
  publicRegister_initial _ _ _

theorem alarmRecord_step (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (h : G.History) (o : PublicOutcome G h) :
    alarmRecord C σ F B v (o.history G) = alarmAdvance σ F B v h o (alarmRecord C σ F B v h) :=
  publicRegister_extend _ _ _ _

theorem alarmRecord_frozen (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (h : G.History) (o : PublicOutcome G h) (q : I × G.History)
    (found : (alarmRecord C σ F B v h).mark = some q) :
    alarmRecord C σ F B v (o.history G) = alarmRecord C σ F B v h := by
  rw [alarmRecord_step]
  simp only [alarmAdvance,found,Option.isSome_some,ite_true]

/-- Install the continuation selected by the first public alarm. -/
def installedAlarm (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (π : I → G.History → G.Profile) : G.Profile := fun i h ↦
  match (alarmRecord C σ F B v h).mark with
  | none => σ i h
  | some (j,k) => π j k i h

theorem installedAlarm_agrees (C : Finset S) (σ : G.Profile) (F : I → G.History → ℝ) (B v : ℝ)
    (π : I → G.History → G.Profile) (h : G.History) (q : I × G.History)
    (found : (alarmRecord C σ F B v h).mark = some q) :
    ∀ k, Descends h k → ∀ j, installedAlarm C σ F B v π j k = π q.1 q.2 j k := by
  intro k hk
  have stay : (alarmRecord C σ F B v k).mark = some q := by
    induction hk with
    | self => exact found
    | @extend l _ o ih => rw [alarmRecord_frozen C σ F B v l o q ih]; exact ih
  intro j
  rcases q with ⟨nm,root⟩
  simp only [installedAlarm,stay]

#print axioms adjustedReward_mean
#print axioms alarmRecord_step
#print axioms installedAlarm_agrees

end
end DeterministicGame.RegionalOccupation
