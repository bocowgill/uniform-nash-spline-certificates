module

public import CertificatePayoffs.SpecifiedPayoff
public import DeterministicGame.ContinuationShift

/-! # One uniform equilibrium witness for every initial state -/

@[expose] public section

open StochasticGame

namespace DeterministicGame

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

private theorem same_initial_average (σ π : G.Profile) (s : S)
    (agree : ∀ h : G.History, h.initialState = s → ∀ i, σ i h = π i h)
    (i : I) (N : ℕ) :
    G.expectedAverage s σ i N = G.expectedAverage s π i N := by
  change G.expectedAverageFrom (Game.History.initial s) σ i N =
    G.expectedAverageFrom (Game.History.initial s) π i N
  rw [← RelativeRows.nominal_expectedAverageFrom, ← RelativeRows.nominal_expectedAverageFrom,
    RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.expectedAverage_eq_historyTotal]
  rw [historyTotal_congr_initial _ _ σ π s agree i N _ rfl]

/-- Approximation of a fixed state-contingent payoff by one profile per
tolerance, with the threshold in `Game.UniformWitness` common to all states. -/
def UniformAtAllPayoffs (G : Game I S) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ σ : G.Profile, G.UniformWitness σ (fun i s ↦ v s i) ε

/-- Statewise witnesses at a fixed state-contingent payoff can be combined
using the public initial state. This preserves comparisons against every
unilateral behavioral deviation at every horizon above a single threshold. -/
theorem uniformAtAllPayoffs_iff (G : Game I S) (v : S → I → ℝ) :
    (∀ s : S, UniformAtPayoff G s (v s)) ↔ UniformAtAllPayoffs G v := by
  classical
  constructor
  · intro statewise ε hε
    choose π H hH witness using fun s ↦ statewise s ε hε
    let σ : G.Profile := fun i h ↦ π h.initialState i h
    refine ⟨σ, max 1 (Finset.univ.sup H), le_max_left _ _, ?_⟩
    intro s i N hN
    have horizon : H s ≤ N :=
      (Finset.le_sup (f := H) (Finset.mem_univ s)).trans ((le_max_right _ _).trans hN)
    have agree (h : G.History) (hs : h.initialState = s) (j : I) :
        σ j h = π s j h := by
      simp [σ, hs]
    rw [same_initial_average σ (π s) s agree i N]
    refine ⟨(witness s i N horizon).1, fun τ ↦ ?_⟩
    have revise_agree (h : G.History) (hs : h.initialState = s) (j : I) :
        G.revise σ i τ j h = G.revise (π s) i τ j h := by
      by_cases hj : j = i
      · subst j
        simp only [Game.revise_same]
      · rw [Game.revise_other _ _ _ hj, Game.revise_other _ _ _ hj, agree h hs j]
    rw [same_initial_average _ _ s revise_agree i N]
    exact (witness s i N horizon).2 τ
  · intro all s ε hε
    obtain ⟨σ,H,hH,witness⟩ := all ε hε
    exact ⟨σ,H,hH,witness s⟩

/-- The statewise existence question is equivalent to the unrestricted
all-initial-states payoff predicate used in Formal Conjectures. -/
theorem uniformAtAll_iff (G : Game I S) :
    (∀ s : S, UniformAt G s) ↔ G.HasUniformPayoffs (fun _ _ ↦ True) := by
  constructor
  · intro each
    choose v hv using fun s ↦ (uniformAt_iff_exists_payoff G s).mp (each s)
    have all := (uniformAtAllPayoffs_iff G v).mp hv
    refine ⟨fun i s ↦ v s i, fun ε hε ↦ ?_⟩
    obtain ⟨σ,witness⟩ := all ε hε
    exact ⟨σ,trivial,witness⟩
  · rintro ⟨v,hv⟩
    have all : UniformAtAllPayoffs G (fun s i ↦ v i s) := by
      intro ε hε
      obtain ⟨σ,_,witness⟩ := hv ε hε
      exact ⟨σ,witness⟩
    intro s
    exact (uniformAt_iff_exists_payoff G s).mpr
      ⟨fun i ↦ v i s, (uniformAtAllPayoffs_iff G _).mpr all s⟩

/-- In the absence of players all payoff and deviation comparisons are
vacuous, including for a prescribed payoff vector. -/
theorem uniformAtPayoff_of_isEmpty [IsEmpty I] (G : Game I S) (s : S) (v : I → ℝ) :
    UniformAtPayoff G s v := by
  intro ε hε
  exact ⟨fun i ↦ isEmptyElim i, 1, le_rfl, fun i ↦ isEmptyElim i⟩

end DeterministicGame

#print axioms DeterministicGame.uniformAtAllPayoffs_iff
#print axioms DeterministicGame.uniformAtAll_iff

#print axioms DeterministicGame.uniformAtPayoff_of_isEmpty
