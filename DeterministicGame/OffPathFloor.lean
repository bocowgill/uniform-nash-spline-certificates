module

public import DeterministicGame.ContinuationShift
public import DeterministicGame.MinmaxTransfer
public import DeterministicGame.ResponseProjection

/-! # Off-path minmax comparison for the actual adaptive trajectory -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1) (hlt : θ < 1)

local notation "E" => tableGame G θ hθ

/-- Finite-horizon upper minmax against independently randomized opponents.
The incumbent policy of the tested player has no effect after revision. -/
def finiteUpper (G : Game I S) (i : I) (N : ℕ) (s : S) : ℝ :=
  upperMinmax (fun (σ : G.Profile) (τ : G.Strategy i) ↦
    G.expectedAverage s (G.revise σ i τ) i N)

private theorem exists_augmented_profile (Q : RelativeRows G θ) (σ : G.Profile)
    (i : I) (h : G.History) (N : ℕ) :
    ∃ π : (E).Profile, ∀ d : (E).Strategy (some i),
      ∃ τ : G.Strategy i,
        (E).expectedAverage h.current ((E).revise π (some i) d) (some i) N ≤
          Q.expectedAverageFrom hlt h (G.revise σ i τ) i N := by
  let Q' := shiftRows Q h
  let σ' := shiftProfile σ h
  let π := liftProfile G θ hθ hlt (canonicalTable G θ hθ Q') σ'
  refine ⟨π, fun d ↦ ?_⟩
  have ht (k : (E).History) :
      (E).revise π (some i) d none k = tablePolicy G θ hθ hlt Q' k := by
    rw [Game.revise_other _ _ _ (by simp : (none : Option I) ≠ some i)]
    rfl
  have hr (j : I) (hj : j ≠ i) (k : (E).History) :
      (E).revise π (some i) d (some j) k = σ' j (physicalHistory G θ hθ hlt k) := by
    rw [Game.revise_other _ _ _ (fun eq ↦ hj (Option.some.inj eq))]
    rfl
  let k : (E).History := Game.History.initial h.current
  have he : physicalHistory G θ hθ hlt k = Game.History.initial h.current := rfl
  have bound := augmentedAverage_le_physicalResponse G θ hθ hlt Q' σ' i
    ((E).revise π (some i) d) ht hr N k
  dsimp only at bound
  rw [he, shift_response] at bound
  exact ⟨_, bound⟩

/-- At every finite horizon and every feasible physical history, the augmented
initial-state minmax is a lower bound on the physical best-response payoff.
The response may depend on the horizon, the history, the opponents, and the
adaptive row rule. -/
theorem finiteUpper_le_offpath (Q : RelativeRows G θ) (σ : G.Profile)
    (i : I) (h : G.History) (N : ℕ) :
    finiteUpper (E) (some i) N h.current ≤
      ⨆ τ : G.Strategy i, Q.expectedAverageFrom hlt h (G.revise σ i τ) i N := by
  let R := max G.rewardBound (E).rewardBound
  obtain ⟨π, hp⟩ := exists_augmented_profile G θ hθ hlt Q σ i h N
  refine upperMinmax_le_physical_response
    (fun (p : (E).Profile) (d : (E).Strategy (some i)) ↦
      (E).expectedAverage h.current ((E).revise p (some i) d) (some i) N)
    (fun (p : G.Profile) (d : G.Strategy i) ↦ Q.expectedAverageFrom hlt h (G.revise p i d) i N)
    R ?_ ?_ σ π hp
  · intro p d
    rw [← Real.norm_eq_abs]
    exact ((E).norm_expectedAverage_le _ _ _ _).trans (le_max_right _ _)
  · intro p d
    exact (le_abs_self _).trans ((by
      rw [← Real.norm_eq_abs]
      exact Q.norm_expectedAverage_le hlt _ _ _ _ : _ ≤ G.rewardBound).trans (le_max_left _ _))

/-- Given the augmented finite-horizon minmax limits and their comparison to a
nominal floor, one threshold works for all tested players, all feasible
histories, every relative row rule, and every fixed physical opponent profile. -/
theorem uniform_offpath_from_augmented_limits (nominal floor : I → S → ℝ) (err : ℝ)
    (convergence : ∀ i s, Tendsto (fun N ↦ finiteUpper (E) (some i) N s) atTop (𝓝 (floor i s)))
    (closeness : ∀ i s, nominal i s - err ≤ floor i s) :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ N ≥ H, ∀ i (Q : RelativeRows G θ)
      (h : G.History) (σ : G.Profile), ∃ τ : G.Strategy i,
        nominal i h.current - err - ε <
          Q.expectedAverageFrom hlt h (G.revise σ i τ) i N := by
  intro ε hε
  have he (i : I) (s : S) : ∀ᶠ N in atTop, floor i s - ε < finiteUpper (E) (some i) N s :=
    (tendsto_order.1 (convergence i s)).1 _ (sub_lt_self _ hε)
  obtain ⟨H, hH⟩ := eventually_atTop.1 (eventually_all.2 fun i ↦ eventually_all.2 (he i))
  refine ⟨max 1 H, le_max_left _ _, fun N hN i Q h σ ↦ ?_⟩
  have hf : nominal i h.current - err - ε < finiteUpper (E) (some i) N h.current :=
    (sub_le_sub_right (closeness i h.current) ε).trans_lt
      (hH N ((le_max_right _ _).trans hN) i h.current)
  by_contra! hn
  exact (hf.trans_le (finiteUpper_le_offpath G θ hθ hlt Q σ i h N)).not_ge
    (ciSup_le hn)

#print axioms finiteUpper_le_offpath
#print axioms uniform_offpath_from_augmented_limits

end

end DeterministicGame
