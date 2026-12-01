module

public import DeterministicGame.RegionalAlarm

/-! # Change of profile and monitoring both sides of an alarm -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance alarmEvaluationJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance alarmEvaluationOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

variable (G) in
/-- All data for a monitored schedule are fixed before selecting a horizon
or a deviation. The continuation profile is a function of the first
public alarm. -/
structure RegionalMonitor where
  C : Finset S
  prescription : G.Profile
  potential : I → G.History → ℝ
  offset : ℝ
  slope : ℝ
  punishment : I → G.History → G.Profile

namespace RegionalMonitor

variable (R : RegionalMonitor G)

def memory := alarmRecord R.C R.prescription R.potential R.offset R.slope

def profile := installedAlarm R.C R.prescription R.potential R.offset R.slope R.punishment

def active (h : G.History) : Prop := (R.memory h).mark = none

def elapsed (h : G.History) : ℝ := (R.memory h).count

def scale (h : G.History) : ℝ := R.offset+R.elapsed h

def rawScore (i : I) (h : G.History) : ℝ := (R.memory h).score i

def increment (i : I) (h : G.History) (a : G.Action i h.current) : ℝ :=
  ownScoreIncrement R.prescription h i (adjustedReward R.potential i h) a

def labeled (i : I) (h : G.History) : Prop :=
  ∃ k, (R.memory h).mark = some (i,k)

def frozenPot (i : I) (h : G.History) : ℝ :=
  match (R.memory h).mark with
  | none => R.potential i h
  | some (_, k) => R.potential i k

open scoped Classical in
def testScore (i : I) (h : G.History) : ℝ :=
  if R.labeled i h then max (R.rawScore i h) (R.slope * R.scale h)
  else R.rawScore i h

theorem active_eq (h : G.History) (live : R.active h) (i : I) :
    R.profile i h = R.prescription i h := by
  unfold profile installedAlarm
  change R.active h at live
  rw [show (alarmRecord R.C R.prescription R.potential R.offset R.slope h).mark = none from live]

theorem memory_initial (s : S) : R.memory (Game.History.initial s) = alarmStart R.C s :=
  alarmRecord_initial ..

theorem active_initial (s : S) (hs : s ∈ R.C) : R.active (Game.History.initial s) := by
  classical
  simp [active,memory_initial,alarmStart,hs]

theorem mark_start (s : S) : R.elapsed (Game.History.initial s) = 0 := by
  simp only [elapsed,memory_initial,alarmStart,Nat.cast_zero]

theorem rawScore_start (s : S) (i : I) : R.rawScore i (Game.History.initial s) = 0 := by
  rw [rawScore,memory_initial]
  rfl

theorem labeled_not_active (i : I) (h : G.History) (l : R.labeled i h) : ¬R.active h := by
  obtain ⟨k,hk⟩ := l
  rw [active,hk]
  simp

theorem freeze (h : G.History) (o : PublicOutcome G h) (dead : ¬R.active h) :
    R.memory (o.history G) = R.memory h := by
  cases eq : (R.memory h).mark with
  | none => exact (dead eq).elim
  | some q => exact alarmRecord_frozen R.C R.prescription R.potential R.offset R.slope h o q eq

def candidate (h : G.History) (o : PublicOutcome G h) : Option I :=
  alarmLabel R.prescription h o.1 (fun i ↦
    R.slope*(R.offset+((R.memory h).count+1:ℕ)) < R.rawScore i h+R.increment i h (o.1 i))

theorem mark_step (h : G.History) (o : PublicOutcome G h) (live : R.active h) :
    (R.memory (o.history G)).mark =
      (R.candidate h o).map (fun i ↦ (i,o.history G)) := by
  have e := alarmRecord_step R.C R.prescription R.potential R.offset R.slope h o
  change R.memory (o.history G) = alarmAdvance R.prescription R.potential R.offset R.slope h o (R.memory h) at e
  rw [e]
  simp only [alarmAdvance,show (R.memory h).mark = none from live,Option.isSome_none,Bool.false_eq_true,ite_false]
  rfl

theorem active_step (h : G.History) (o : PublicOutcome G h) (live : R.active h) :
    R.elapsed (o.history G) = R.elapsed h+1 ∧
    ∀ i, R.rawScore i (o.history G) = R.rawScore i h+R.increment i h (o.1 i) := by
  have e := alarmRecord_step R.C R.prescription R.potential R.offset R.slope h o
  change R.memory (o.history G) = alarmAdvance R.prescription R.potential R.offset R.slope h o (R.memory h) at e
  simp only [elapsed,rawScore,increment,e,alarmAdvance,show (R.memory h).mark = none from live,
    Option.isSome_none,Bool.false_eq_true,ite_false,Nat.cast_succ]
  exact ⟨trivial,fun _ ↦ trivial⟩

theorem mark_here (h : G.History) (o : PublicOutcome G h) (live : R.active h)
    (i : I) (k : G.History) (label : (R.memory (o.history G)).mark = some (i,k)) :
    k = o.history G := by
  rw [R.mark_step h o live] at label
  cases a : R.candidate h o with
  | none => rw [a] at label; simp at label
  | some j => rw [a] at label; exact (congrArg Prod.snd (Option.some.inj label)).symm

theorem mark_support_or_cross (h : G.History) (o : PublicOutcome G h) (live : R.active h)
    (i : I) (l : R.labeled i (o.history G)) :
    R.prescription i h (o.1 i) = 0 ∨ R.slope*R.scale (o.history G) < R.rawScore i (o.history G) := by
  obtain ⟨k,hk⟩ := l
  have eq := R.mark_here h o live i k hk
  subst k
  rw [R.mark_step h o live] at hk
  have pick : alarmLabel R.prescription h o.1 (fun i ↦
      R.slope*(R.offset+((R.memory h).count+1:ℕ)) < R.rawScore i h+R.increment i h (o.1 i)) = some i := by
    change R.candidate h o = some i
    cases e : R.candidate h o with
    | none => rw [e] at hk; simp at hk
    | some j => rw [e] at hk; exact congrArg some (congrArg Prod.fst (Option.some.inj hk))
  rcases alarmLabel_sound _ _ _ _ pick with hs | hs
  · exact Or.inl hs
  · apply Or.inr
    rw [scale,(R.active_step h o live).1,(R.active_step h o live).2 i]
    simpa only [Nat.cast_succ,elapsed] using hs

theorem continues_only_supported (h : G.History) (o : PublicOutcome G h) (live : R.active h)
    (stays : R.active (o.history G)) :
    ∀ i, R.prescription i h (o.1 i) ≠ 0 ∧ R.rawScore i (o.history G) ≤ R.slope*R.scale (o.history G) := by
  have mk : (R.memory (o.history G)).mark = none := stays
  rw [R.mark_step h o live] at mk
  have pick : alarmLabel R.prescription h o.1 (fun i ↦
      R.slope*(R.offset+((R.memory h).count+1:ℕ)) < R.rawScore i h+R.increment i h (o.1 i)) = none := by
    change R.candidate h o = none
    cases eq : R.candidate h o with
    | none => rfl
    | some j => rw [eq] at mk; simp at mk
  intro i
  obtain ⟨hs,hn⟩ := alarmLabel_none _ _ _ _ pick i
  refine ⟨hs, ?_⟩
  rw [scale,(R.active_step h o live).1,(R.active_step h o live).2 i]
  exact le_of_not_gt (by simpa only [elapsed,Nat.cast_succ] using hn)

theorem frozenPot_step (h : G.History) (o : PublicOutcome G h) (live : R.active h) (i : I) :
    R.frozenPot i h = R.potential i h ∧ R.frozenPot i (o.history G) = R.potential i (o.history G) := by
  unfold frozenPot
  have here : (R.memory h).mark = none := live
  rw [here]
  refine ⟨rfl,?_⟩
  cases e : (R.memory (o.history G)).mark with
  | none => rfl
  | some q =>
    obtain ⟨j,k⟩ := q
    simp only [R.mark_here h o live j k e]

omit [Fintype S] [Nonempty I] in
/-- A strictly positive nominal tuple probability at a feasible outcome
is equivalent to all prescribed pure coordinates having positive mass. -/
theorem outcomeMass_ne_zero (σ : G.Profile) (h : G.History) (o : PublicOutcome G h) :
    PublicTree.outcomeMass (fun j ↦ σ j h) o ≠ 0 ↔ ∀ j, σ j h (o.1 j) ≠ 0 := by
  unfold PublicTree.outcomeMass
  have ht : (G.transition h.current o.1 o.2.1).toReal ≠ 0 :=
    (ENNReal.toReal_pos o.2.2 ((G.transition h.current o.1).apply_ne_top _)).ne'
  rw [mul_ne_zero_iff, and_iff_left ht, Finset.prod_ne_zero_iff]
  exact ⟨fun hh j hj ↦ hh j (Finset.mem_univ _) (by rw [hj,ENNReal.toReal_zero]),
    fun hh j _ ↦ (ENNReal.toReal_pos (hh j) ((σ j h).apply_ne_top _)).ne'⟩

theorem active_inside (closed : ∀ h, h.current ∈ R.C → ∀ o : PublicOutcome G h,
      o.2.1 ∉ R.C → PublicTree.outcomeMass (fun j ↦ R.prescription j h) o = 0)
    (h : G.History) (alive : R.active h) : h.current ∈ R.C := by
  classical
  induction h using Game.History.induction with
  | init s =>
    change (R.memory (Game.History.initial s)).mark = none at alive
    simpa [R.memory_initial,alarmStart] using alive
  | step k a t feas ih =>
    let o : PublicOutcome G k := ⟨a,⟨t,feas⟩⟩
    have here : R.active k := by
      by_contra hn
      apply hn
      change (R.memory (o.history G)).mark = none at alive
      rw [R.freeze k o hn] at alive
      exact alive
    by_contra hn
    have hz := closed k (ih here) o hn
    have supp := R.continues_only_supported k o here alive
    exact (outcomeMass_ne_zero R.prescription k o).2 (fun j ↦ (supp j).1) hz

#print axioms RegionalMonitor.mark_support_or_cross
#print axioms RegionalMonitor.active_inside

end RegionalMonitor
end
end DeterministicGame.RegionalOccupation
