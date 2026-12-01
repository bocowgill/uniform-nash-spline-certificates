module

public import DeterministicGame.AdaptiveEvaluation
public import DeterministicGame.Rounding

/-! # Statewise and universal assembly for the deterministic reduction -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

theorem RelativeRows.historyTotal_congr_initial {θ : ℝ≥0∞} (Q : RelativeRows G θ)
    (hθ : θ < 1) (σ π : G.Profile) (s : S)
    (he : ∀ (j : I) (h : G.History), h.initialState = s → σ j h = π j h)
    (i : I) (n : ℕ) (h : G.History) (hs : h.initialState = s) :
    Q.historyTotal hθ σ i n h = Q.historyTotal hθ π i n h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    classical
    rw [Q.historyTotal_succ hθ σ i n h, Q.historyTotal_succ hθ π i n h]
    apply Finset.sum_congr rfl
    intro a _
    have hj : G.jointPMF σ h a = G.jointPMF π h a := by
      simp only [Game.jointPMF_apply, fun j : I ↦ he j h hs]
    rw [hj]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    unfold feasibleContinuation
    split
    · rename_i ht
      rw [ih (h.extend a t ht) (by simpa only [Game.History.initialState_extend] using hs)]
    · rfl

theorem expectedAverage_congr_initial (σ π : G.Profile) (s : S)
    (he : ∀ (j : I) (h : G.History), h.initialState = s → σ j h = π j h)
    (i : I) (n : ℕ) :
    G.expectedAverage s σ i n = G.expectedAverage s π i n := by
  change G.expectedAverageFrom (Game.History.initial s) σ i n =
    G.expectedAverageFrom (Game.History.initial s) π i n
  rw [← RelativeRows.nominal_expectedAverageFrom, ← RelativeRows.nominal_expectedAverageFrom,
    RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.expectedAverage_eq_historyTotal]
  rw [RelativeRows.historyTotal_congr_initial _ _ σ π s he i n _ rfl]

/-- Public knowledge of the initial state glues statewise witnesses while
preserving every unilateral comparison and a single threshold. -/
theorem hasUniformPayoffs_of_uniformAt (statewise : ∀ s : S, UniformAt G s) :
    G.HasUniformPayoffs (fun _ _ ↦ True) := by
  classical
  choose v hv using statewise
  refine ⟨fun i s ↦ v s i, fun ε hε ↦ ?_⟩
  choose π H Hpos hw using fun s ↦ hv s ε hε
  let σ : G.Profile := fun i h ↦ π h.initialState i h
  refine ⟨σ, trivial, max 1 (Finset.univ.sup H), le_max_left _ _, ?_⟩
  intro s i n hn
  have hs : H s ≤ n :=
    (Finset.le_sup (f := H) (Finset.mem_univ s)).trans ((le_max_right _ _).trans hn)
  have he (j : I) (h : G.History) (hk : h.initialState = s) : σ j h = π s j h := by
    simp [σ, hk]
  rw [expectedAverage_congr_initial σ (π s) s he i n]
  refine ⟨(hw s i n hs).1, fun τ ↦ ?_⟩
  have hr (j : I) (h : G.History) (hk : h.initialState = s) :
      G.revise σ i τ j h = G.revise (π s) i τ j h := by
    by_cases hj : j = i
    · subst j
      simp only [Game.revise_same]
    · rw [Game.revise_other _ _ _ hj, Game.revise_other _ _ _ hj, he j h hk]
  rw [expectedAverage_congr_initial _ _ s hr i n]
  exact (hw s i n hs).2 τ

/-- These hypotheses isolate the two mathematical directions in the
stochastic-to-deterministic proof. The one-prize equivalence is unconditional. -/
theorem fullReduction_of_adaptive
    (simulate : UniversalDeterministic →
      ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S) (s : S), AdaptiveWitnesses G s)
    (extract : ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S), AdaptiveExtraction G) :
    FullReduction := by
  refine ⟨⟨finite_implies_deterministic, ?_⟩, deterministic_iff_unit_prize⟩
  intro h I S _ _ G
  exact hasUniformPayoffs_of_uniformAt (fun s ↦ extract I S G s (simulate h I S G s))

#print axioms hasUniformPayoffs_of_uniformAt
#print axioms fullReduction_of_adaptive

end

end DeterministicGame
