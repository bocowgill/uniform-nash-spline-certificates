module

public import DeterministicGame.ActualDiscountSchedule
public import DeterministicGame.PublicTreeHorizon

/-! # Discounted one-step opponents on the actual public outcome space -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

def negativeReward (i : I) (s : S) (a : G.JointAction s) : ℝ :=
  -(G.reward i s a) / punishmentScale G

theorem negativeReward_bound (i : I) (h : G.History) (a : G.JointAction h.current) :
    |negativeReward G i h.current a| ≤ 1 := by
  rw [negativeReward, abs_div, abs_neg, abs_of_pos (punishmentScale_pos G),
    div_le_one (punishmentScale_pos G), ← Real.norm_eq_abs]
  exact (G.norm_stageReward_le i (⟨h,a⟩ : G.Turn)).trans (le_add_of_nonneg_right zero_le_one)

private def discountedScore (i : I) (δ : ℝ) (s : S) (a : G.JointAction s) (t : S) : ℝ :=
  δ * G.reward i s a + (1-δ) * discountCurve G i δ t

private theorem discountedScore_average (i : I) (δ : ℝ) (s : S) (a : G.JointAction s) :
    (∑ t, (G.transition s a t).toReal * discountedScore G i δ s a t) =
      δ * G.reward i s a + (1-δ) * ∑ t, (G.transition s a t).toReal * discountCurve G i δ t := by
  have hm : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using
      congrArg ENNReal.toReal ((G.transition s a).tsum_coe)
  simp only [discountedScore,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hm,one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem nominal_outcomeMass_sum_eq (σ : G.Profile) (h : G.History) (f : G.JointAction h.current → S → ℝ) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o * f o.1 o.2.1) =
      ∑ a : G.JointAction h.current, (G.jointPMF σ h a).toReal *
        ∑ t, (G.transition h.current a t).toReal * f a t := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [Game.jointPMF_apply, ENNReal.toReal_prod]
  simp only [PublicTree.outcomeMass,mul_assoc,← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0))
    (by simp : ∀ t, t ∈ Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0) ↔
      G.transition h.current a t ≠ 0) (fun t ↦ (G.transition h.current a t).toReal * f a t),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : G.transition h.current a t = 0 <;> simp [ht]

/-- Choose an independent product for each rate and state before the
punished player makes any behavioral decisions. -/
theorem exists_punishment_actions (i : I) (δ : ℝ) (hδ : δ ∈ Set.Ioc 0 1)
    (η : ℝ) (hη : 0 < η) (s : S) :
    ∃ x : StateProduct G s, ∀ (σ : G.Profile) (τ : G.Strategy i) (h : G.History),
      ∀ hs : h.current = s, (∀ j, σ j h = hs ▸ x j) →
      -η*δ ≤ ∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ G.revise σ i τ j h) o *
        (punishmentValue G i δ o.2.1 - punishmentValue G i δ h.current +
          δ * (negativeReward G i h.current o.1-punishmentValue G i δ o.2.1)) := by
  classical
  let f (s : S) (a : G.JointAction s) := ∑ t, (G.transition s a t).toReal * discountedScore G i δ s a t
  have he : 0 < η*δ*punishmentScale G := mul_pos (mul_pos hη hδ.1) (punishmentScale_pos G)
  obtain ⟨x,hx⟩ := approximate_minmax G i s (f s) _ he
  refine ⟨x, fun σ τ h hs hx' ↦ ?_⟩
  subst s
  let v := discountCurve G i δ
  let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ G.revise σ i τ j h) o
  have fixed : oneStepMinmax G i h.current (f h.current) = v h.current := by
    simp_rw [f, discountedScore_average]
    change weightedStep G i δ v h.current = _
    simp only [v, discountCurve_eq G i δ hδ]
    exact congrFun (discountedBellman_eq G i δ hδ.1 hδ.2).symm h.current
  have each (b : G.Action i h.current) :
      pureScore σ i h (f h.current) b ≤ v h.current + η*δ*punishmentScale G := by
    have bound : statePure G i h.current x (f h.current) b ≤
        oneStepUpper G i h.current x (f h.current) :=
      le_ciSup (Set.finite_range _).bddAbove b
    rw [fixed] at hx
    have eq : pureScore σ i h (f h.current) b = statePure G i h.current x (f h.current) b := by
      simp only [pureScore,statePure,hx']
    exact eq.le.trans (bound.trans hx)
  have hsum : ∑ b, (τ h b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (τ h).apply_ne_top b)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (τ h).tsum_coe
  have upper : (∑ o, p o * discountedScore G i δ h.current o.1 o.2.1) ≤
      v h.current + η*δ*punishmentScale G := by
    rw [show (∑ o, p o * discountedScore G i δ h.current o.1 o.2.1) = _ from
      nominal_outcomeMass_sum_eq G (G.revise σ i τ) h (discountedScore G i δ h.current), responseScore_eq]
    calc
      _ ≤ ∑ b, (τ h b).toReal * (v h.current + η*δ*punishmentScale G) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (each b) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have eq (o : PublicOutcome G h) :
      punishmentValue G i δ o.2.1 - punishmentValue G i δ h.current +
        δ * (negativeReward G i h.current o.1-punishmentValue G i δ o.2.1) =
      (v h.current - discountedScore G i δ h.current o.1 o.2.1) / punishmentScale G := by
    simp only [punishmentValue,negativeReward,discountedScore,v]
    ring
  have transform :
      (∑ o : PublicOutcome G h, p o *
        (punishmentValue G i δ o.2.1 - punishmentValue G i δ h.current +
          δ * (negativeReward G i h.current o.1-punishmentValue G i δ o.2.1))) =
      ((∑ o, p o)*v h.current - ∑ o, p o * discountedScore G i δ h.current o.1 o.2.1) /
        punishmentScale G := by
    simp_rw [eq, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  change -η*δ ≤ ∑ o : PublicOutcome G h, p o * _
  rw [transform]
  rw [show (∑ o, p o) = 1 from PublicTree.sum_outcomeMass _,one_mul, le_div_iff₀ (punishmentScale_pos G)]
  linarith only [upper]

#print axioms exists_punishment_actions

end
end DeterministicGame
