module

public import DeterministicGame.PatchDecision
public import DeterministicGame.NominalClassEquality

/-! # Exact equality of the nominal price within a finite patch class -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

open FiniteControl

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance patchEqualityJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

namespace PatchDecision

variable (D : PatchDecision G)

open scoped Classical in
def physicalStates (C : Finset (Option S)) : Finset S :=
  Finset.univ.filter (fun t ↦ some t ∈ C)

theorem mem_physicalStates (C : Finset (Option S)) (s : S) :
    s ∈ physicalStates C ↔ some s ∈ C := by simp [physicalStates]

open scoped Classical in
private noncomputable def actionProfile {s : S} (q : D.GridAction s) : G.Profile := fun i h ↦
  if e : s = h.current then
    e ▸ productOfWeight G s q.1.weights (q.1.legal (D.denom_pos s)) i
  else PMF.pure (Classical.choice (G.actionNonempty i h.current))

private theorem actionProfile_weight (s : S) (q : D.GridAction s) (a : WeightIndex G s) :
    ((D.actionProfile q a.1 (Game.History.initial s)) a.2).toReal = q.1.weights a := by
  simp [actionProfile]
  exact congrFun (weightOfProduct_productOfWeight G s _ _) a

private theorem actionProfile_joint (s : S) (q : D.GridAction s) (a : G.JointAction s) :
    (G.jointPMF (D.actionProfile q) (Game.History.initial s) a).toReal = tupleWeight G q.1.mode a := by
  have eq := G.jointPMF_apply (D.actionProfile q) (Game.History.initial s)
    (show G.JointAction (Game.History.initial (G := G) s).current from a)
  have real := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_prod] at real
  exact real.trans (Finset.prod_congr rfl (fun i _ ↦ D.actionProfile_weight s q ⟨i,a i⟩))

open scoped Classical in
private theorem actionProfile_cap (s : S) (q : D.GridAction s) (i : I) :
    nominalTreeCeiling G s (D.actionProfile q) (fun e ↦ D.floor i e.2) i ≤ D.center i+2*D.radius := by
  apply ciSup_le
  intro b
  have e : statePure G i s (fun j ↦ D.actionProfile q j (Game.History.initial s))
      (fun a ↦ ∑ t, (G.transition s a t).toReal*D.floor i t) b = cap G q.1.mode D.floor i b := by
    unfold statePure cap
    apply Finset.sum_congr rfl
    intro a _
    have each (j : I) : ((D.actionProfile q j (Game.History.initial s)) (a j)).toReal =
        q.1.weights ⟨j,a j⟩ := D.actionProfile_weight s q ⟨j,a j⟩
    simp only [ProductGrid.mode,nominalWeightMode]
    congr 1
    exact Finset.prod_congr rfl (fun j _ ↦ each j)
  exact e.le.trans (q.2.2 i b)

private theorem action_row_price (M : ℝ) (C : Finset (Option S)) (w : I → ℝ)
    (s : S) (hs : some s ∈ C) (q : D.GridAction s)
    (keep : Internal D.kernel C (some s) (some q))
    (floor : ∀ t, some t ∈ C → w ∈ orthant D.floor t)
    (upper : ∀ i, D.center i+2*D.radius ≤ w i) :
    rightNominalPrice (G := G) M D.floor s w ≤
      ∑ t : S, D.kernel (some s) (some q) (some t)*rightNominalPrice (G := G) M D.floor t w := by
  classical
  let B := physicalStates C
  let s₀ : B := ⟨s,(mem_physicalStates C s).2 hs⟩
  let σ := D.actionProfile q
  have zero (t : S) (out : t ∉ B) : successor G q.1.mode t = 0 :=
    keep (some t) (fun ht ↦ out ((mem_physicalStates C t).2 ht))
  have close (a : G.JointAction s) (t : S)
      (ha : G.jointPMF σ (Game.History.initial s) a ≠ 0) (ht : t ∉ B) :
      G.transition s a t = 0 := by
    by_contra hp
    have hw : 0 < tupleWeight G q.1.mode a := by
      rw [← D.actionProfile_joint s q a]
      exact ENNReal.toReal_pos ha ((G.jointPMF σ (Game.History.initial s)).apply_ne_top _)
    have ph : 0 < (G.transition s a t).toReal := ENNReal.toReal_pos hp ((G.transition s a).apply_ne_top _)
    have le : tupleWeight G q.1.mode a*(G.transition s a t).toReal ≤ successor G q.1.mode t :=
      Finset.single_le_sum (f := fun a ↦ tupleWeight G q.1.mode a*(G.transition s a t).toReal)
        (fun a _ ↦ mul_nonneg (tupleWeight_nonneg (q.1.admissible (D.denom_pos s)) a) ENNReal.toReal_nonneg)
        (Finset.mem_univ a)
    rw [zero t ht] at le
    exact (mul_pos hw ph).not_ge le
  have step := (rightNominalPrice_class_step_at M D.floor B σ w
    (fun t ↦ floor t.1 ((mem_physicalStates C t.1).1 t.2)) s₀ close
    (fun i ↦ (D.actionProfile_cap s q i).trans (upper i))).2
  refine step.trans_eq ?_
  have row (t : B) : classKernel B σ s₀ t = successor G q.1.mode t.1 := by
    unfold classKernel successor
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (fun r : ℝ ↦ r*(G.transition s a t.1).toReal) (D.actionProfile_joint s q a)
  simp only [row]
  have A : (∑ t ∈ B, successor G q.1.mode t*rightNominalPrice (G := G) M D.floor t w) =
      ∑ t : B, successor G q.1.mode t.1*rightNominalPrice (G := G) M D.floor t.1 w :=
    Finset.sum_subtype B (by simp) _
  rw [← A]
  exact Finset.sum_subset (Finset.subset_univ B) (fun t _ ht ↦ by simp only [zero t ht,zero_mul])

open scoped Classical in
/-- Any two distinct physical states in the same patch class are feasible
throughout its upper price box and have exactly equal right-limit prices
there. The argument applies each closed grid row separately. -/
theorem class_price_and_floor (M : ℝ) (hRad : 0 ≤ D.radius) (s t : S) (hne : s ≠ t)
    (same : D.cut s t = 0) (w : I → ℝ) (hw : ∀ i, D.center i+4*D.radius ≤ w i) :
    w ∈ orthant D.floor s ∧ w ∈ orthant D.floor t ∧
      rightNominalPrice (G := G) M D.floor s w = rightNominalPrice (G := G) M D.floor t w := by
  classical
  rcases (D.cut_zero_iff s t).1 same with e | ⟨C,comp,hs,ht⟩
  · exact (hne (Option.some.inj e)).elim
  have cemetery : none ∉ C := D.component_no_cemetery C comp s hs
  have floor (u : S) (hu : some u ∈ C) : w ∈ orthant D.floor u := by
    obtain ⟨q,_⟩ := D.component_internal_grid C comp cemetery u hu
    exact fun i ↦ (q.2.1 i).trans (hw i)
  refine ⟨floor s hs,floor t ht,?_⟩
  let val (o : Option S) := o.elim 0 (fun z ↦ rightNominalPrice (G := G) M D.floor z w)
  obtain ⟨x,hx,top⟩ := Finset.exists_max_image C val comp.1
  let B := C.filter (fun z ↦ val z = val x)
  have all : B = C := by
    by_contra e
    obtain ⟨u,hu,a,keep,v,hv,out,edge⟩ :=
      comp.2.2 B ⟨x,Finset.mem_filter.2 ⟨hx,rfl⟩⟩ (Finset.filter_subset _ _) e
    have hcu := (Finset.mem_filter.1 hu).1
    have ueq : val u = val x := (Finset.mem_filter.1 hu).2
    have lt : val v < val x := (top v hv).lt_of_ne (fun e ↦ out (Finset.mem_filter.2 ⟨hv,e⟩))
    cases u with
    | none => exact cemetery hcu
    | some u =>
      change Option (D.GridAction u) at a
      cases a with
      | none => exact (one_ne_zero (keep none cemetery)).elim
      | some q =>
        have lower : val (some u) ≤ ∑ z, D.kernel (some u) (some q) z*val z := by
          rw [Fintype.sum_option]
          simp only [show D.kernel (some u) (some q) none = 0 from rfl,zero_mul,zero_add]
          exact D.action_row_price M C w u hcu q keep floor (fun i ↦ by linarith only [hw i,hRad])
        have hpos : 0 < ∑ z, D.kernel (some u) (some q) z*(val x-val z) := by
          refine (mul_pos edge (sub_pos.2 lt)).trans_le (Finset.single_le_sum
            (f := fun z ↦ D.kernel (some u) (some q) z*(val x-val z)) (fun z _ ↦ ?_) (Finset.mem_univ v))
          by_cases hz : z ∈ C
          · exact mul_nonneg (D.kernel_nonneg (some u) (some q) z) (sub_nonneg.2 (top z hz))
          · simp only [keep z hz,zero_mul,le_refl]
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at hpos
        rw [D.kernel_mass (some u) (some q),one_mul] at hpos
        linarith only [lower,hpos,ueq]
  have eq (z : Option S) (hz : z ∈ C) : val z = val x :=
    (Finset.mem_filter.1 (show z ∈ B from all ▸ hz)).2
  exact (eq _ hs).trans (eq _ ht).symm

#print axioms PatchDecision.class_price_and_floor

end PatchDecision
end
end DeterministicGame.RegionalOccupation
