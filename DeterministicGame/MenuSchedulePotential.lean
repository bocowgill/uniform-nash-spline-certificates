module

public import DeterministicGame.RegionalMenuSchedule
public import DeterministicGame.WeightedVisit

/-! # Accounting for the actual independent visit-scheduled strategy -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]
  {C : Finset S} {m : I → S → ℝ} {d : I → ℝ} (D : MenuSchedule G C m d)

local instance menuPotentialJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance menuPotentialOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

def MenuSchedule.label [DecidableEq D.Label] [DecidableEq S] (skip : ℕ)
    (h : G.History) (hs : h.current ∈ C) : D.Label :=
  visitMode (D.p ⟨h.current,hs⟩) (visits h skip h.current)

open scoped Classical in
def MenuSchedule.profile (skip : ℕ) : G.Profile := fun i h ↦
  if hs : h.current ∈ C then
    let w := D.mode ⟨h.current,hs⟩ (D.label skip h hs)
    productOfWeight G h.current w.1.1 w.2.1.1 i
  else PMF.pure (Classical.choice (G.actionNonempty i h.current))

open scoped Classical in
private theorem profile_weight (skip : ℕ) (h : G.History) (hs : h.current ∈ C)
    (a : WeightIndex G h.current) :
    ((D.profile skip a.1 h) a.2).toReal =
      (D.mode ⟨h.current,hs⟩ (D.label skip h hs)).1.1 a := by
  simp only [MenuSchedule.profile,dite_eq_left hs]
  exact congrFun (weightOfProduct_productOfWeight G _ _ _) a

open scoped Classical in
theorem MenuSchedule.profile_joint (skip : ℕ) (h : G.History) (hs : h.current ∈ C)
    (a : G.JointAction h.current) :
    (G.jointPMF (D.profile skip) h a).toReal =
      tupleWeight G (D.mode ⟨h.current,hs⟩ (D.label skip h hs)).1 a := by
  rw [Game.jointPMF_apply,ENNReal.toReal_prod,tupleWeight]
  exact Finset.prod_congr rfl (fun j _ ↦ profile_weight D skip h hs ⟨j,a j⟩)

open scoped Classical in
theorem MenuSchedule.profile_floor_cap (skip : ℕ) (h : G.History) (hs : h.current ∈ C)
    (i : I) (b : G.Action i h.current) :
    pureScore (D.profile skip) i h (fun a ↦ ∑ t, (G.transition h.current a t).toReal*m i t) b ≤ d i := by
  let w := D.mode ⟨h.current,hs⟩ (D.label skip h hs)
  have eq : pureScore (D.profile skip) i h (fun a ↦ ∑ t, (G.transition h.current a t).toReal*m i t) b =
      cap G w.1 m i b := by
    unfold pureScore cap
    apply Finset.sum_congr rfl
    intro a _
    have point (j : I) : ((D.profile skip j h) (a j)).toReal = w.1.1 ⟨j,a j⟩ :=
      profile_weight D skip h hs ⟨j,a j⟩
    simp only [point,nominalMode_row w.2.1]
  rw [eq]
  exact w.2.2.2 i b

open scoped Classical in
theorem MenuSchedule.profile_no_exit (skip : ℕ) (h : G.History) (hs : h.current ∈ C)
    (o : PublicOutcome G h) (ht : o.2.1 ∉ C) :
    PublicTree.outcomeMass (fun j ↦ D.profile skip j h) o = 0 := by
  let w := D.mode ⟨h.current,hs⟩ (D.label skip h hs)
  have le : tupleWeight G w.1 o.1*w.1.2 o.1 o.2.1 ≤ successor G w.1 o.2.1 :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun a ↦ tupleWeight G w.1 a*w.1.2 a o.2.1)
      (fun a _ ↦ mul_nonneg (tupleWeight_nonneg w.2.1 a)
        (nominalMode_row w.2.1 a o.2.1 ▸ ENNReal.toReal_nonneg)) (Finset.mem_univ o.1)
  rw [w.successor_zero _ ht,nominalMode_row w.2.1] at le
  have e : PublicTree.outcomeMass (fun j ↦ D.profile skip j h) o =
      tupleWeight G w.1 o.1*(G.transition h.current o.1 o.2.1).toReal := by
    unfold PublicTree.outcomeMass
    congr 1
    unfold tupleWeight
    exact Finset.prod_congr rfl (fun j _ ↦ profile_weight D skip h hs ⟨j,o.1 j⟩)
  exact (e.trans_le le).antisymm (PublicTree.outcomeMass_nonneg _ _)

open scoped Classical in
private theorem profile_adjusted_mean (skip : ℕ) (h : G.History) (hs : h.current ∈ C)
    (i : I) (φ : S → ℝ) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ D.profile skip j h) o *
      (G.reward i h.current o.1+φ o.2.1)) =
      let w := D.mode ⟨h.current,hs⟩ (D.label skip h hs)
      reward G w.1 i + ∑ t, successor G w.1 t*φ t := by
  classical
  let w := D.mode ⟨h.current,hs⟩ (D.label skip h hs)
  rw [nominal_outcomeMass_sum_eq G (D.profile skip) h (fun a t ↦ G.reward i h.current a+φ t)]
  have hm (a : G.JointAction h.current) : ∑ t, (G.transition h.current a t).toReal = 1 := by
    simp_rw [← nominalMode_row w.2.1]
    exact ((w.2.1.2 a (Set.mem_univ a)).2)
  simp only [MenuSchedule.profile_joint D skip h hs,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hm,one_mul]
  change _ = reward G w.1 i + ∑ t, successor G w.1 t*φ t
  unfold reward successor
  simp only [Finset.mul_sum,Finset.sum_mul,nominalMode_row w.2.1]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun t _ ↦ by ring))

/-- The exact conditional drift of honest play, with a bounded potential
defined also on off-path successors. There is no public draw of the
real weights in the menu: visits use a deterministic schedule. -/
theorem MenuSchedule.centered (skip : ℕ) (i : I) :
    ∃ (F : G.History → ℝ) (K : ℝ), (∀ h, |F h| ≤ K) ∧
      ∀ h : G.History, skip ≤ h.length → h.current ∈ C →
        (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ D.profile skip j h) o *
          (G.reward i h.current o.1+F (o.history G))) = D.value i+F h := by
  classical
  let P (s t : C) := ∑ j, D.p s j*successor G (D.mode s j).1 t.1
  let g (s : C) := ∑ j, D.p s j*reward G (D.mode s j).1 i
  let b := D.value i
  have hn (s t : C) : 0 ≤ P s t := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (D.pPos s j).le ((D.mode s j).successor_nonneg t.1)
  have hm (s : C) : ∑ t, P s t = 1 := by
    dsimp only [P]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ClosedNominalMode.successor_sum,mul_one,D.pMass]
  have hz : ∑ s : C, D.π s*(g s-b) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,D.πMass,one_mul]
    exact sub_self b
  obtain ⟨ψ,hψ⟩ := FiniteMarkov.exists_poisson P D.π (fun s ↦ g s-b)
    hn hm D.cross D.πMass D.invariant hz
  let φ (s : S) := if hs : s ∈ C then ψ ⟨s,hs⟩ else 0
  let u (s : C) (j : D.Label) := reward G (D.mode s j).1 i +
    (∑ t : C, successor G (D.mode s j).1 t.1*ψ t)-ψ s-b
  have uz (s : C) : ∑ j, D.p s j*u s j = 0 := by
    simp only [u,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.sum_mul,D.pMass,one_mul]
    have e : (∑ j, D.p s j * (∑ t : C, successor G (D.mode s j).1 t.1*ψ t)) =
        ∑ t, P s t*ψ t := by
      dsimp only [P]
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun t _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    rw [e]
    have hh := hψ s
    change ψ s - (∑ t, P s t*ψ t) = (∑ j, D.p s j*reward G (D.mode s j).1 i) - b at hh
    linarith only [hh]
  let W (h : G.History) := ∑ s : C, weightedCorrection (D.p s) (u s) (visits h skip s.1)
  let F (h : G.History) := φ h.current+W h
  let B := (∑ t : S, |φ t|) + ∑ s : C, (Fintype.card D.Label:ℝ)*∑ j, |u s j|
  refine ⟨F,B,fun h ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_),fun h hh hs ↦ ?_⟩
  · exact Finset.single_le_sum (f := fun t : S ↦ |φ t|) (fun t _ ↦ abs_nonneg (φ t)) (Finset.mem_univ h.current)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
      weightedCorrection_bound (D.p s) (u s) (D.pMass s) (fun j ↦ (D.pPos s j).le) _)
  let s : C := ⟨h.current,hs⟩
  let k := D.label skip h hs
  let w := D.mode s k
  have next (o : PublicOutcome G h) : W (o.history G)-W h = -u s k := by
    simp only [W,← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single s]
    · rw [show visits (o.history G) skip s.1 = visits h skip s.1 + 1 by
        simp [PublicOutcome.history,visits_extend h skip hh,s]]
      exact weightedCorrection_step (D.p s) (u s) (uz s) _
    · intro t _ ht
      have ne : t.1 ≠ h.current := fun e ↦ ht (Subtype.ext e)
      simp only [PublicOutcome.history,visits_extend h skip hh,ite_eq_right ne,add_zero,sub_self]
    · simp
  have fstep (o : PublicOutcome G h) : F (o.history G) = φ o.2.1+(W h-u s k) := by
    change φ o.2.1 + W (o.history G) = _
    linarith only [next o]
  have e : (∑ t, successor G w.1 t*φ t) = ∑ t : C, successor G w.1 t.1*ψ t := by
    calc
      _ = ∑ t ∈ C, successor G w.1 t*φ t := (Finset.sum_subset (Finset.subset_univ _)
        (fun t _ ht ↦ by simp only [w.successor_zero t ht,zero_mul])).symm
      _ = ∑ t : C, successor G w.1 t.1*φ t.1 :=
        Finset.sum_subtype C (by simp) (fun t ↦ successor G w.1 t*φ t)
      _ = _ := Finset.sum_congr rfl fun t _ ↦ by simp only [φ,dite_eq_left t.2]
  have total := profile_adjusted_mean D skip h hs i φ
  have φs : φ h.current = ψ s := by simp only [φ,dite_eq_left hs,s]
  let mass (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ D.profile skip j h) o
  have mp : ∑ o, mass o = 1 := PublicTree.sum_outcomeMass _
  change (∑ o : PublicOutcome G h, mass o*(G.reward i h.current o.1+F (o.history G))) = b+F h
  simp_rw [fstep,← add_assoc,mul_add,Finset.sum_add_distrib]
  have e' : (∑ o : PublicOutcome G h, mass o*G.reward i h.current o.1) +
      (∑ o : PublicOutcome G h, mass o*φ o.2.1) =
      reward G w.1 i + ∑ t : C, successor G w.1 t.1*ψ t := by
    rw [← e]
    simpa only [mul_add,Finset.sum_add_distrib] using total
  rw [← Finset.sum_mul,mp,one_mul,e']
  change _ = b+(φ h.current+W h)
  rw [φs]
  change reward G w.1 i + (∑ t : C, successor G w.1 t.1*ψ t) +
    (W h-(reward G w.1 i + (∑ t : C, successor G w.1 t.1*ψ t)-ψ s-b)) = _
  ring

#print axioms MenuSchedule.profile_floor_cap
#print axioms MenuSchedule.profile_no_exit
#print axioms MenuSchedule.centered

end
end DeterministicGame.RegionalOccupation
