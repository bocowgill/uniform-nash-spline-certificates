module

public import DeterministicGame.RegionalAlarmMoments

/-! # The actual alarm prefix and the conditional successor-minmax cap -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance alarmPayoffJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance alarmPayoffOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

namespace RegionalMonitor

variable (R : RegionalMonitor G)

def ClosedPrescription : Prop :=
  ∀ h, h.current ∈ R.C → ∀ o : PublicOutcome G h, o.2.1 ∉ R.C →
    PublicTree.outcomeMass (fun j ↦ R.prescription j h) o = 0

def Centered (b : I → ℝ) : Prop :=
  ∀ i h, h.current ∈ R.C →
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ R.prescription j h) o *
      (G.reward i h.current o.1+R.potential i (o.history G))) = b i+R.potential i h

def OverrideCap (m : I → S → ℝ) (d : I → ℝ) : Prop :=
  ∀ i h, h.current ∈ R.C → ∀ a : G.Action i h.current,
    pureScore R.prescription i h (fun a ↦ ∑ t, (G.transition h.current a t).toReal*m i t) a ≤ d i

theorem active_revise (i : I) (τ : G.Strategy i) (h : G.History) (live : R.active h) (j : I) :
    G.revise R.profile i τ j h = G.revise R.prescription i τ j h := by
  by_cases e : j = i
  · subst j
    simp only [Game.revise_same]
  · simp only [Game.revise_other _ _ _ e,R.active_eq h live j]

open scoped Classical in
def headTime (h : G.History) (_ : PublicOutcome G h) : ℝ := if R.active h then 1 else 0

open scoped Classical in
def headReward (i : I) (h : G.History) (o : PublicOutcome G h) : ℝ :=
  if R.active h then G.reward i h.current o.1 else 0

theorem pot_bound (K : ℝ) (Fbound : ∀ i h, |R.potential i h| ≤ K) (i : I) (h : G.History) :
    |R.frozenPot i h| ≤ K := by
  unfold frozenPot
  split
  · exact Fbound i h
  · exact Fbound i _

theorem elapsed_drift (ρ : G.Profile) (h : G.History) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ ρ j h) o * R.headTime h o) =
      terminalMean ρ R.elapsed 1 h - R.elapsed h := by
  classical
  let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ ρ j h) o
  have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
  change (∑ o, p o * R.headTime h o) = (∑ o, p o * R.elapsed (o.history G))-R.elapsed h
  by_cases live : R.active h
  · simp only [headTime,ite_eq_left live,(fun o ↦ (R.active_step h o live).1),mul_one,
      ← Finset.sum_mul,mass,one_mul,add_sub_cancel_left]
  · simp only [headTime,ite_eq_right live,elapsed,fun o ↦ R.freeze h o live,mul_zero,
      ← Finset.sum_mul,mass,one_mul,Finset.sum_const_zero,sub_self]

private theorem active_adjustment (closed : R.ClosedPrescription) (b : I → ℝ)
    (center : R.Centered b) (i : I) (τ : G.Strategy i) (h : G.History) (live : R.active h) :
    let ρ := G.revise R.profile i τ
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ ρ j h) o
    (∑ o, p o*R.increment i h (o.1 i)) =
      (∑ o, p o*(G.reward i h.current o.1+R.potential i (o.history G))) -
        (b i+R.potential i h) := by
  let E (ρ : G.Profile) :=
    ∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ ρ j h) o *
      (G.reward i h.current o.1+R.potential i (o.history G))
  have he := ownScoreIncrement_tracks R.prescription h i τ (adjustedReward R.potential i h)
    E (adjustedReward_mean R.potential i h)
  intro ρ p
  have eq : (fun j ↦ ρ j h) = fun j ↦ G.revise R.prescription i τ j h :=
    funext (R.active_revise i τ h live)
  change (∑ o, PublicTree.outcomeMass (fun j ↦ ρ j h) o*R.increment i h (o.1 i)) = E ρ - _
  have newE : E ρ = E (G.revise R.prescription i τ) := by
    dsimp only [E]
    rw [eq]
  rw [eq,newE]
  have actual := center i h (R.active_inside closed h live)
  change E R.prescription = b i+R.potential i h at actual
  rw [← actual]
  exact he

/-- The alarm stage is counted in the first part, even if a player's move
has zero probability in the reference prescription. -/
theorem head_drift (closed : R.ClosedPrescription) (b : I → ℝ)
    (center : R.Centered b) (i : I) (τ : G.Strategy i) (h : G.History) :
    let ρ := G.revise R.profile i τ
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ ρ j h) o
    (∑ o, p o*R.headReward i h o) =
      b i*(∑ o, p o*R.headTime h o) +
      terminalMean ρ (fun h ↦ R.rawScore i h-R.frozenPot i h) 1 h -
        (R.rawScore i h-R.frozenPot i h) := by
  classical
  intro ρ p
  let F (k : G.History) := R.rawScore i k-R.frozenPot i k
  have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
  change (∑ o, p o*R.headReward i h o) =
    b i*(∑ o, p o*R.headTime h o)+(∑ o, p o*F (o.history G))-F h
  by_cases live : R.active h
  · have drift := R.active_adjustment closed b center i τ h live
    change (∑ o, p o*R.increment i h (o.1 i)) =
      (∑ o, p o*(G.reward i h.current o.1+R.potential i (o.history G)))-(b i+R.potential i h) at drift
    have step (o : PublicOutcome G h) : F (o.history G) =
        R.rawScore i h+R.increment i h (o.1 i)-R.potential i (o.history G) := by
      simp only [F,(R.active_step h o live).2 i,(R.frozenPot_step h o live i).2]
    have same : F h = R.rawScore i h-R.potential i h := by
      simp only [F,frozenPot,show (R.memory h).mark = none from live]
    simp only [headReward,headTime,ite_eq_left live,mul_one,mass,step,same,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,one_mul] at *
    linarith only [drift]
  · have equal (o : PublicOutcome G h) : F (o.history G) = F h := by
      have e := R.freeze h o live
      cases eq : (R.memory h).mark with
      | none => exact (live eq).elim
      | some q =>
        rcases q with ⟨j,k⟩
        simp only [F,rawScore,frozenPot,e,eq]
    simp only [headReward,headTime,ite_eq_right live,mul_zero,Finset.sum_const_zero,
      zero_add,equal,← Finset.sum_mul,mass,one_mul,sub_self]

open scoped Classical in
/-- Only the first inactive history needs the genuine minmax ceiling.
At a later descendant the reward bound can be used in the tail induction. -/
def tailCap (m : I → S → ℝ) (d : I → ℝ) (M : ℝ) (i : I) (h : G.History) : ℝ :=
  match (R.memory h).mark with
  | none => d i
  | some (_, k) => if k = h then m i h.current else M

private theorem unsupported_label (h : G.History) (o : PublicOutcome G h) (live : R.active h)
    (flag : ∃ j, R.prescription j h (o.1 j) = 0) :
    ∃ j, (R.memory (o.history G)).mark = some (j,o.history G) ∧ R.prescription j h (o.1 j) = 0 := by
  obtain ⟨j,hj,mark⟩ := alarmLabel_unsupported R.prescription h o.1
    (fun i ↦ R.slope*(R.offset+((R.memory h).count+1:ℕ)) < R.rawScore i h+R.increment i h (o.1 i)) flag
  have eq : R.candidate h o = some j := hj
  exact ⟨j,by rw [R.mark_step h o live,eq]; rfl,mark⟩

/-- The cap is averaged conditional on the current pure deviation, before
any selection on the successor. For a supported move, closure bounds
the successor floor pointwise. -/
theorem tailCap_drift (closed : R.ClosedPrescription) (m : I → S → ℝ) (d : I → ℝ)
    (M : ℝ) (caps : R.OverrideCap m d) (floor : ∀ i t, t ∈ R.C → m i t ≤ d i)
    (i : I) (τ : G.Strategy i) (h : G.History) (live : R.active h) :
    terminalMean (G.revise R.profile i τ) (R.tailCap m d M i) 1 h ≤ d i := by
  classical
  let ρ := G.revise R.profile i τ
  let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ ρ j h) o
  let f (a : G.JointAction h.current) (t : S) :=
    if R.prescription i h (a i) = 0 then m i t else d i
  have inside := R.active_inside closed h live
  have paid (o : PublicOutcome G h) (pos : p o ≠ 0) :
      R.tailCap m d M i (o.history G) ≤ f o.1 o.2.1 := by
    by_cases hit : R.prescription i h (o.1 i) = 0
    · obtain ⟨j,hj,_⟩ := R.unsupported_label h o live ⟨i,hit⟩
      simp only [tailCap,hj,f,hit,ite_true]
      exact le_rfl
    · have supp (j : I) : R.prescription j h (o.1 j) ≠ 0 := by
        by_cases e : j = i
        · subst j
          exact hit
        · have he := (outcomeMass_ne_zero ρ h o).1 pos j
          change G.revise R.profile i τ j h (o.1 j) ≠ 0 at he
          rwa [Game.revise_other _ _ _ e,R.active_eq h live j] at he
      have stays : o.2.1 ∈ R.C := by
        by_contra outside
        exact (outcomeMass_ne_zero R.prescription h o).2 supp (closed h inside o outside)
      have hf := floor i o.2.1 stays
      unfold tailCap
      simp only [f,ite_eq_right hit]
      split
      · exact le_rfl
      · rename_i j k eq
        rw [ite_eq_left (R.mark_here h o live j k eq)]
        exact hf
  have comp : terminalMean ρ (R.tailCap m d M i) 1 h ≤ ∑ o : PublicOutcome G h, p o*f o.1 o.2.1 := by
    change (∑ o, p o * R.tailCap m d M i (o.history G)) ≤ _
    apply Finset.sum_le_sum
    intro o _
    by_cases e : p o = 0
    · simp only [e,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (paid o e) (PublicTree.outcomeMass_nonneg _ _)
  refine comp.trans ?_
  change (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ ρ j h) o*f o.1 o.2.1) ≤ _
  rw [nominal_outcomeMass_sum_eq G ρ h f]
  have localρ : (∑ a, (G.jointPMF ρ h a).toReal*(∑ t, (G.transition h.current a t).toReal*f a t)) =
      ∑ a, (G.jointPMF (G.revise R.prescription i τ) h a).toReal*(∑ t, (G.transition h.current a t).toReal*f a t) := by
    simp only [ρ,Game.jointPMF_apply,R.active_revise i τ h live]
  rw [localρ,responseScore_eq]
  have pureCap (a : G.Action i h.current) :
      pureScore R.prescription i h (fun b ↦ ∑ t, (G.transition h.current b t).toReal*f b t) a ≤ d i := by
    let g : G.JointAction h.current → ℝ := if R.prescription i h a = 0 then
      fun b ↦ ∑ t, (G.transition h.current b t).toReal*m i t else fun _ ↦ d i
    have eq : pureScore R.prescription i h (fun b ↦ ∑ t, (G.transition h.current b t).toReal*f b t) a =
        pureScore R.prescription i h g a := by
      unfold pureScore
      apply Finset.sum_congr rfl
      intro b hb
      have e := (Finset.mem_filter.1 hb).2
      by_cases ha : R.prescription i h a = 0
      · simp only [f,g,e,ha,ite_true]
      · simp only [f,g,e,ite_eq_right ha,← Finset.sum_mul,pmf_real_mass,one_mul]
    rw [eq]
    by_cases ha : R.prescription i h a = 0
    · simpa only [g,ha,ite_true] using caps i h inside a
    · simp only [g,ite_eq_right ha]
      exact (statePure_const G i h.current (fun j ↦ R.prescription j h) (d i) a).le
  calc
    _ ≤ ∑ a, (τ h a).toReal*d i := Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (pureCap a) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul,pmf_real_mass,one_mul]

#print axioms RegionalMonitor.head_drift
#print axioms RegionalMonitor.tailCap_drift

end RegionalMonitor
end
end DeterministicGame.RegionalOccupation
