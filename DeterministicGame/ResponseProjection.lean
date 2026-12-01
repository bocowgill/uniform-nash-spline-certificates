module

public import DeterministicGame.BestResponse

/-! # Finite-horizon response comparison in the augmented game -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1) (hlt : θ < 1)

local notation "E" => tableGame G θ hθ

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

private theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
  have h : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [h, ENNReal.toReal_one]

private theorem stage_and_continuation {α : Type*} [Fintype α] (p : PMF α)
    (r : ℝ) (v : α → ℝ) :
    (∑ t, (p t).toReal * (r + v t)) = r + ∑ t, (p t).toReal * v t := by
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

open scoped Classical in
private theorem augmented_score_eq (Q : RelativeRows G θ) (π : (E).Profile)
    (h : (E).History) (htable : π none h = tablePolicy G θ hθ hlt Q h)
    (i : I) (f : G.History → ℝ) :
    (∑ b : (E).JointAction h.current, ((E).jointPMF π h b).toReal *
      ((E).reward (some i) h.current b + ∑ t, ((E).transition h.current b t).toReal *
        feasibleContinuation (E) h (fun k ↦ f (physicalHistory G θ hθ hlt k)) b t)) =
      ∑ a : G.JointAction h.current, (∏ j, π (some j) h (a j)).toReal *
        (G.reward i h.current a + ∑ t, (Q.row (physicalHistory G θ hθ hlt h) a t).toReal *
          feasibleContinuation G (physicalHistory G θ hθ hlt h) f a t) := by
  have he := augmented_expected_row G θ hθ hlt Q π h htable (fun a t ↦
    G.reward i h.current a + feasibleContinuation G (physicalHistory G θ hθ hlt h) f a t)
  simp_rw [stage_and_continuation] at he
  simp_rw [feasibleContinuation_erase G θ hθ hlt]
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- Arbitrary augmented behavioral responses are bounded by the physical
backward-induction value, even if they depend on past table choices. -/
theorem augmentedTotal_le_bestTotal (Q : RelativeRows G θ) (σ : G.Profile)
    (i : I) (π : (E).Profile)
    (htable : ∀ h, π none h = tablePolicy G θ hθ hlt Q h)
    (hrival : ∀ j, j ≠ i → ∀ h, π (some j) h = σ j (physicalHistory G θ hθ hlt h))
    (N : ℕ) (h : (E).History) :
    (RelativeRows.nominal (E)).historyTotal (by simp) π (some i) N h ≤
      bestTotal Q σ i N (physicalHistory G θ hθ hlt h) := by
  classical
  induction N generalizing h with
  | zero => simp [bestTotal]
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ]
    let f := bestTotal Q σ i n
    let k := physicalHistory G θ hθ hlt h
    let v := fun a : G.JointAction h.current ↦ G.reward i h.current a +
      ∑ t, (Q.row k a t).toReal * feasibleContinuation G k f a t
    let response : G.Profile := fun j x ↦ if eq : x = k then eq.symm ▸ π (some j) h else σ j x
    have hmatch (a : G.JointAction h.current) :
        (∏ j, π (some j) h (a j)) =
          G.jointPMF (G.revise σ i (response i)) k a := by
      change _ = ∏ j, G.revise σ i (response i) j k (a j)
      apply Finset.prod_congr rfl
      intro j _
      apply congrArg (fun w : PMF (G.Action j h.current) ↦ w (a j))
      by_cases hj : j = i
      · subst j
        rw [Game.revise_same]
        simp [response]
      · rw [Game.revise_other _ _ _ hj, hrival j hj h]
    calc
      _ ≤ ∑ b : (E).JointAction h.current, ((E).jointPMF π h b).toReal *
          ((E).reward (some i) h.current b + ∑ t, ((E).transition h.current b t).toReal *
            feasibleContinuation (E) h (fun l ↦ f (physicalHistory G θ hθ hlt l)) b t) := by
        apply Finset.sum_le_sum
        intro b _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        apply add_le_add_right
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact feasibleContinuation_mono h b t (fun _ ↦ ih _)
      _ = ∑ a : G.JointAction h.current, (∏ j, π (some j) h (a j)).toReal * v a :=
        augmented_score_eq G θ hθ hlt Q π h (htable h) i f
      _ = ∑ a : G.JointAction h.current,
          (G.jointPMF (G.revise σ i (response i)) k a).toReal * v a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hmatch]
      _ ≤ _ := by
        exact (responseScore_eq σ i (response i) k v).le.trans
          (mixedScore_le_bestTotal Q σ i n k (response i k))

/-- The physical horizon-dependent best response dominates every augmented
behavioral deviation with the given physical rivals and fresh tables. -/
theorem augmentedAverage_le_physicalResponse
    (Q : RelativeRows G θ) (σ : G.Profile) (i : I) (π : (E).Profile)
    (htable : ∀ h, π none h = tablePolicy G θ hθ hlt Q h)
    (hrival : ∀ j, j ≠ i → ∀ h, π (some j) h = σ j (physicalHistory G θ hθ hlt h))
    (N : ℕ) (h : (E).History) :
    let k := physicalHistory G θ hθ hlt h
    (E).expectedAverageFrom h π (some i) N ≤
      Q.expectedAverageFrom hlt k (G.revise σ i (bestResponse Q σ i (k.length + N))) i N := by
  intro k
  rw [← RelativeRows.nominal_expectedAverageFrom, RelativeRows.expectedAverage_eq_historyTotal,
    RelativeRows.expectedAverage_eq_historyTotal, bestResponse_attains _ _ _ _ _ _ _ rfl]
  exact mul_le_mul_of_nonneg_left
    (augmentedTotal_le_bestTotal G θ hθ hlt Q σ i π htable hrival N h)
    (inv_nonneg.mpr (Nat.cast_nonneg N))

#print axioms augmentedTotal_le_bestTotal
#print axioms augmentedAverage_le_physicalResponse

end

end DeterministicGame
