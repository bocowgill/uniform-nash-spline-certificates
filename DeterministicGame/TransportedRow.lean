module

public import DeterministicGame.NominalPatchRank
public import DeterministicGame.RegionalAnalytic

/-! # Likelihood transport on the actual joint action and successor space -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance transportedRowActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

private theorem unitPMF {A : Type} [Fintype A] (p : PMF A) :
    ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe

/-- A profile with precisely the given product at every visit to its state.
Only its initial product is used in a nominal Bellman comparison. -/
def stateProductProfile {s : S} (x : StateProduct G s) : G.Profile := by
  classical
  exact fun i h ↦ if e : s = h.current then e ▸ x i
    else PMF.pure (Classical.choice (G.actionNonempty i h.current))

omit [Fintype I] [Fintype S] in
@[simp] theorem stateProductProfile_initial {s : S} (x : StateProduct G s) (i : I) :
    stateProductProfile x i (Game.History.initial s) = x i := by
  simp [stateProductProfile, Game.History.current_initial]

section

variable {θ : ℝ≥0∞} (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History)

def outcomeNominalMass (e : TreeOutcome G h.current) : ℝ :=
  (G.jointPMF σ h e.1).toReal * (G.transition h.current e.1 e.2).toReal

def rowRatio (e : TreeOutcome G h.current) : ℝ := by
  classical
  exact if G.transition h.current e.1 e.2 = 0 then 1
    else (Q.row h e.1 e.2).toReal / (G.transition h.current e.1 e.2).toReal

def adaptiveChild (Z : G.History → I → ℝ) (w : I → ℝ) (e : TreeOutcome G h.current) :
    I → ℝ := by
  classical
  exact if ht : G.transition h.current e.1 e.2 ≠ 0 then Z (h.extend e.1 e.2 ht) else w

omit [Fintype I] in
theorem rowRatio_close (hθ : θ < 1) (e : TreeOutcome G h.current) :
    |rowRatio Q h e - 1| ≤ θ.toReal := by
  classical
  by_cases he : G.transition h.current e.1 e.2 = 0
  · simp [rowRatio, he]
  · simpa only [rowRatio, ite_eq_right he] using relativeRow_ratio_bound Q hθ h e.1 e.2 he

omit [Fintype I] [Fintype S] in
theorem transition_mul_rowRatio (hθ : θ < 1) (e : TreeOutcome G h.current) :
    (G.transition h.current e.1 e.2).toReal * rowRatio Q h e = (Q.row h e.1 e.2).toReal := by
  classical
  by_cases he : G.transition h.current e.1 e.2 = 0
  · simp [he, (Q.row_eq_zero_iff hθ h e.1 e.2).2 he]
  · rw [rowRatio, ite_eq_right he, mul_comm, div_mul_cancel₀]
    exact (ENNReal.toReal_pos he ((G.transition h.current e.1).apply_ne_top e.2)).ne'

theorem outcomeNominalMass_sum : ∑ e : TreeOutcome G h.current, outcomeNominalMass σ h e = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [outcomeNominalMass, ← Finset.mul_sum, unitPMF, mul_one]

theorem transportedMass_sum (hθ : θ < 1) :
    ∑ e : TreeOutcome G h.current, outcomeNominalMass σ h e * rowRatio Q h e = 1 := by
  rw [Fintype.sum_prod_type]
  have eq (a : G.JointAction h.current) (t : S) :
      (G.transition h.current a t).toReal * rowRatio Q h (a,t) = (Q.row h a t).toReal :=
    transition_mul_rowRatio Q h hθ (a,t)
  simp only [outcomeNominalMass, mul_assoc, eq, ← Finset.mul_sum, unitPMF, mul_one]

theorem transportedMean_eq (hθ : θ < 1)
    (f : G.History → ℝ) (v : TreeOutcome G h.current → ℝ)
    (hv : ∀ a t (ht : G.transition h.current a t ≠ 0), v (a,t) = f (h.extend a t ht)) :
    ∑ e, outcomeNominalMass σ h e * rowRatio Q h e * v e = honestBellman Q σ h f := by
  classical
  rw [Fintype.sum_prod_type, honestBellman]
  apply Finset.sum_congr rfl
  intro a _
  simp only [outcomeNominalMass, mul_assoc, ← Finset.mul_sum, rowContinuation]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_assoc, show (G.transition h.current a t).toReal * rowRatio Q h (a,t) =
    (Q.row h a t).toReal from transition_mul_rowRatio Q h hθ (a,t)]
  by_cases ht : G.transition h.current a t ≠ 0
  · simp only [feasibleContinuation, dite_eq_left ht, hv a t ht]
  · simp [(Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp ht)]

theorem outcomeNominalMass_mean (f : TreeOutcome G h.current → ℝ) :
    ∑ e, outcomeNominalMass σ h e * f e =
      nominalTreeMean G h.current (stateProductProfile (fun j ↦ σ j h)) f := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [outcomeNominalMass, nominalTreeMean, mul_assoc, ← Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  calc
    _ = ∏ i, (stateProductProfile (fun j ↦ σ j h) i (Game.History.initial h.current)) (a i) :=
      Finset.prod_congr rfl (fun i _ ↦ congrFun (congrArg DFunLike.coe
        (stateProductProfile_initial (fun j ↦ σ j h) i).symm) (a i))
    _ = _ := (Game.jointPMF_apply G _ (Game.History.initial h.current) a).symm

theorem transportedRow_comparison (hθ : θ < 1)
    (w : I → ℝ) (δ : ℝ) (Z : G.History → I → ℝ) (i : I)
    (T : TreeOutcome G h.current → I → ℝ)
    (he : ∀ a t, G.transition h.current a t ≠ 0 →
      T (a,t) i = w i + δ + rowRatio Q h (a,t) * (adaptiveChild h Z w (a,t) i - w i)) :
    nominalTreeCeiling G h.current (stateProductProfile (fun j ↦ σ j h)) (fun e ↦ T e i) i =
      ceilingBellman Q σ i h (fun k ↦ Z k i) + δ := by
  classical
  let P (a : G.JointAction h.current) (t : S) := (G.transition h.current a t).toReal
  let R (a : G.JointAction h.current) (t : S) := (Q.row h a t).toReal
  have rowEq (a : G.JointAction h.current) :
      (∑ t, P a t * T (a,t) i) = rowContinuation Q h (fun k ↦ Z k i) a + δ := by
    calc
      _ = ∑ t, P a t * adjustedCeiling P R (w i) δ (fun b u ↦ adaptiveChild h Z w (b,u) i) a t := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : G.transition h.current a t ≠ 0
        · rw [he a t ht, rowRatio, ite_eq_right ht]
          rfl
        · simp [P, not_ne_iff.mp ht]
      _ = (∑ t, R a t * adaptiveChild h Z w (a,t) i) + δ :=
        row_comparison P R _ δ _ _ (unitPMF _) (unitPMF _) (fun t hz ↦ by
          have ht : G.transition h.current a t = 0 :=
            ((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right ((G.transition h.current a).apply_ne_top t)
          simp [R, (Q.row_eq_zero_iff hθ h a t).2 ht])
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : G.transition h.current a t ≠ 0
        · simp [R, feasibleContinuation, adaptiveChild, ht]
        · simp [R, (Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp ht)]
  simp only [nominalTreeCeiling, stateProductProfile_initial, ceilingBellman]
  change oneStepUpper G i h.current _ (fun a ↦ ∑ t, P a t * T (a,t) i) = _
  simp only [rowEq, oneStepUpper_add_const]

theorem outcomeNominalMass_rank_drift {m : I → S → ℝ} {c : I → ℝ} {ρ : ℝ}
    (K : NominalPatch G m c ρ) (T : TreeOutcome G h.current → I → ℝ) (W : I → ℝ)
    (hf : ∀ e, T e ∈ orthant m e.2) (hs : ∀ i, m i h.current ≤ c i+4*ρ)
    (hW : ∀ i, W i ≤ c i+ρ)
    (hc : ∀ i, nominalTreeCeiling G h.current (stateProductProfile (fun j ↦ σ j h))
      (fun e ↦ T e i) i ≤ W i) :
    ∑ e, outcomeNominalMass σ h e * K.jump h.current e.2 +
      ∑ e, outcomeNominalMass σ h e * K.rank e.2 ≤ K.rank h.current := by
  classical
  let x : StateProduct G h.current := fun j ↦ σ j h
  let y := weightOfProduct G h.current x
  have capBound (i : I) (b : G.Action i h.current) :
      cap G (nominalWeightMode y) m i b ≤ c i+ρ := by
    have hcap := hc i
    simp only [nominalTreeCeiling, stateProductProfile_initial] at hcap
    exact ((statePure_mono G i h.current x
      (fun a ↦ ∑ t, (G.transition h.current a t).toReal * m i t)
      (fun a ↦ ∑ t, (G.transition h.current a t).toReal * T (a,t) i) b
      (fun a ↦ Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hf (a,t) i)
        ENNReal.toReal_nonneg)).trans
      ((le_ciSup (Set.finite_range _).bddAbove b).trans hcap)).trans (hW i)
  have means (f : S → ℝ) :
      ∑ e, outcomeNominalMass σ h e * f e.2 = ∑ t, successor G (nominalWeightMode y) t * f t := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [successor, tupleWeight, nominalWeightMode, y, x, weightOfProduct, outcomeNominalMass,
      Game.jointPMF_apply, ENNReal.toReal_prod, Finset.sum_mul]
  rw [means, means]
  exact K.drift _ y (weightOfProduct_legal G _ _) hs capBound

#print axioms transportedMean_eq
#print axioms transportedRow_comparison
#print axioms outcomeNominalMass_rank_drift

end
end
end DeterministicGame.RegionalOccupation
