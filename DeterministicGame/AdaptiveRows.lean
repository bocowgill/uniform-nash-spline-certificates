module

public import DeterministicGame.FiniteTrajectory

/-! # Adaptive transition laws on the nominal public histories -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type}

/-- A history-dependent transition rule with uniform relative error.
The table at a history is a function of the entire joint action. It adds no signal. -/
structure RelativeRows (G : Game I S) (θ : ℝ≥0∞) where
  row : (h : G.History) → G.JointAction h.current → PMF S
  lower : ∀ h a s, (1 - θ) * G.transition h.current a s ≤ row h a s
  upper : ∀ h a s, row h a s ≤ (1 + θ) * G.transition h.current a s

namespace RelativeRows

variable {G : Game I S} {θ : ℝ≥0∞} (Q : RelativeRows G θ)

theorem row_eq_zero_iff (hθ : θ < 1) (h : G.History) (a : G.JointAction h.current)
    (s : S) : Q.row h a s = 0 ↔ G.transition h.current a s = 0 := by
  constructor
  · intro hq
    have hp := Q.lower h a s
    rw [hq, le_zero_iff] at hp
    exact (mul_eq_zero.mp hp).resolve_left (tsub_pos_of_lt hθ).ne'
  · intro hp
    have hq := Q.upper h a s
    rwa [hp, mul_zero, le_zero_iff] at hq

/-- The nominal transition kernel is an adaptive rule at error zero. -/
def nominal (G : Game I S) : RelativeRows G 0 where
  row := fun h a ↦ G.transition h.current a
  lower := by simp
  upper := by simp

variable [Fintype I]

/-- Sample the next state from the adaptive row and append it to the existing public record. -/
def nextTurn (hθ : θ < 1) (σ : G.Profile) (x : G.Turn) : PMF G.Turn :=
  (Q.row x.1 x.2).bindOnSupport fun s hs ↦
    G.initialTurn (x.1.extend x.2 s (fun hp ↦
      ((PMF.mem_support_iff _ _).mp hs) ((Q.row_eq_zero_iff hθ _ _ _).2 hp))) σ

@[simp] theorem nominal_nextTurn (σ : G.Profile) (x : G.Turn) :
    (nominal G).nextTurn (by simp) σ x = G.nextTurn σ x := by
  unfold nextTurn Game.nextTurn nominal
  rfl

variable [Fintype S]

def nextKernel (hθ : θ < 1) (σ : G.Profile) : Kernel G.Turn G.Turn where
  toFun x := (Q.nextTurn hθ σ x).toMeasure
  measurable' := measurable_of_countable _

instance nextKernel_markov (hθ : θ < 1) (σ : G.Profile) :
    IsMarkovKernel (Q.nextKernel hθ σ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Q.nextTurn hθ σ x).toMeasure
    infer_instance

def turnKernel (hθ : θ < 1) (σ : G.Profile) (n : ℕ) :
    Kernel (Finset.Iic n → G.Turn) G.Turn where
  toFun x := (Q.nextTurn hθ σ (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
  measurable' := measurable_of_countable _

instance turnKernel_markov (hθ : θ < 1) (σ : G.Profile) (n : ℕ) :
    IsMarkovKernel (Q.turnKernel hθ σ n) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Q.nextTurn hθ σ (x _)).toMeasure
    infer_instance

/-- A fresh start can occur at any nominal feasible history, even one that the
current strategy profile reaches with probability zero. -/
def lawFrom (hθ : θ < 1) (h : G.History) (σ : G.Profile) : Measure (ℕ → G.Turn) :=
  Kernel.trajMeasure (G.initialTurn h σ).toMeasure (Q.turnKernel hθ σ)

instance lawFrom_probability (hθ : θ < 1) (h : G.History) (σ : G.Profile) :
    IsProbabilityMeasure (Q.lawFrom hθ h σ) := by
  unfold lawFrom
  infer_instance

theorem nominal_lawFrom (h : G.History) (σ : G.Profile) :
    (nominal G).lawFrom (by simp) h σ = G.lawFrom h σ := by
  have H (n : ℕ) : (nominal G).turnKernel (by simp) σ n = G.turnKernel σ n := by
    apply Kernel.ext
    intro x
    change ((nominal G).nextTurn _ σ _).toMeasure = (G.nextTurn σ _).toMeasure
    rw [nominal_nextTurn]
  unfold lawFrom Game.lawFrom
  congr 1

/-- Expected average under the adaptive rows with all physical rewards unchanged. -/
def expectedAverageFrom (hθ : θ < 1) (h : G.History) (σ : G.Profile)
    (i : I) (N : ℕ) : ℝ :=
  (G.rewardProcess i).expectedAverage (Q.lawFrom hθ h σ) N

theorem nominal_expectedAverageFrom (h : G.History) (σ : G.Profile) (i : I) (N : ℕ) :
    (nominal G).expectedAverageFrom (by simp) h σ i N = G.expectedAverageFrom h σ i N := by
  unfold expectedAverageFrom Game.expectedAverageFrom
  rw [nominal_lawFrom]

end RelativeRows

variable (G : Game I S) [Fintype I] [Fintype S]

/-- The adaptive extraction hypothesis at a fixed physical initial state. The
row rule and profile are selected before the common unbounded horizon sequence. -/
def AdaptiveWitnesses (s : S) : Prop :=
  ∀ θ : ℝ≥0∞, 0 < θ → ∀ hθ : θ < 1 / 2, ∀ ε : ℝ, 0 < ε →
    ∃ (Q : RelativeRows G θ) (σ : G.Profile),
      let h := Game.History.initial (G := G) s
      let bound : θ < 1 := hθ.trans (by norm_num)
      ∀ H : ℕ, ∃ N : ℕ, H ≤ N ∧
        ∀ i (τ : G.Strategy i),
          Q.expectedAverageFrom bound h (G.revise σ i τ) i N ≤
            Q.expectedAverageFrom bound h σ i N + ε

/-- The statewise version of the nominal uniform payoff predicate. -/
def UniformAt (s : S) : Prop :=
  ∃ v : I → ℝ, ∀ ε : ℝ, 0 < ε → ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧
    ∀ (i : I) (N : ℕ), H ≤ N →
      |G.expectedAverage s σ i N - v i| ≤ ε ∧
        ∀ τ : G.Strategy i, G.expectedAverage s (G.revise σ i τ) i N ≤
          G.expectedAverage s σ i N + ε

/-- The outstanding adaptive transition extraction theorem. -/
def AdaptiveExtraction : Prop :=
  ∀ s : S, AdaptiveWitnesses G s → UniformAt G s

#print axioms RelativeRows.row_eq_zero_iff
#print axioms RelativeRows.nominal_expectedAverageFrom

end

end DeterministicGame
