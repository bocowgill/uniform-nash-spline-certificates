module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Tactic.Linarith

/-! # Transferring finite-horizon upper minmax lower bounds uniformly -/

@[expose] public section

open Filter Set
open scoped Topology

namespace DeterministicGame

noncomputable section

variable {A D O T : Type*}

/-- Upper minmax evaluates the largest deviation after the opponents' policies
have been fixed. The infimum ranges over feasible joint opponent policies. -/
def upperMinmax (payoff : A → D → ℝ) : ℝ :=
  ⨅ a, ⨆ d, payoff a d

/-- A payoff-preserving projection of responses transfers the lower bound
for any fixed opponents' policy. This does not require attainment of the
supremum or infimum. -/
theorem upperMinmax_le_physical_response [Nonempty D] [Nonempty T]
    (aug : A → D → ℝ) (physical : O → T → ℝ) (R : ℝ)
    (bounded : ∀ a d, |aug a d| ≤ R)
    (physBound : ∀ o t, physical o t ≤ R) (o : O) (a : A)
    (projection : ∀ d, ∃ t, aug a d ≤ physical o t) :
    upperMinmax aug ≤ ⨆ t, physical o t := by
  have augBound (a' : A) : BddAbove (range (aug a')) :=
    ⟨R, fun _ ⟨d, hd⟩ ↦ hd ▸ (abs_le.mp (bounded a' d)).2⟩
  have physBdd : BddAbove (range (physical o)) :=
    ⟨R, fun _ ⟨t, ht⟩ ↦ ht ▸ physBound o t⟩
  have augBelow : BddBelow (range (fun a' ↦ ⨆ d, aug a' d)) := by
    refine ⟨-R, ?_⟩
    rintro _ ⟨a', rfl⟩
    let d : D := Classical.choice inferInstance
    exact ((abs_le.mp (bounded a' d)).1).trans (le_ciSup (augBound a') d)
  unfold upperMinmax
  refine (ciInf_le augBelow a).trans (ciSup_le fun d ↦ ?_)
  obtain ⟨t, ht⟩ := projection d
  exact ht.trans (le_ciSup physBdd t)

/-- A statewise augmented minmax limit and a finite-horizon response projection
give one large-horizon threshold for all public histories and all fixed
physical opponents. The bound allows a uniform error in transferring the
augmented limiting minmax back to the nominal state value. -/
theorem offpath_uniform_from_projection
    {S H : Type*} [Finite S] [Nonempty D] [Nonempty T] (current : H → S)
    (aug : ℕ → S → A → D → ℝ) (physical : ℕ → H → O → T → ℝ)
    (R err : ℝ) (nominal floor : S → ℝ)
    (augBound : ∀ N s a d, |aug N s a d| ≤ R)
    (physBound : ∀ N h o t, physical N h o t ≤ R)
    (convergence : ∀ s, Tendsto (fun N ↦ upperMinmax (aug N s)) atTop (𝓝 (floor s)))
    (closeness : ∀ s, nominal s - err ≤ floor s)
    (projection : ∀ N h o, ∃ a, ∀ d, ∃ t, aug N (current h) a d ≤ physical N h o t) :
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ N ≥ H₀, ∀ h o,
      ∃ t, nominal (current h) - err - ε < physical N h o t := by
  intro ε hε
  have each (s : S) : ∀ᶠ N in atTop, floor s - ε < upperMinmax (aug N s) := by
    exact (tendsto_order.1 (convergence s)).1 _ (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 each)
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN h o ↦ ?_⟩
  obtain ⟨a, ha⟩ := projection N h o
  have hd := upperMinmax_le_physical_response (aug N (current h)) (physical N h) R
    (augBound N (current h)) (physBound N h) o a ha
  have ht : nominal (current h) - err - ε < ⨆ t, physical N h o t := by
    have hs := hN₀ N ((le_max_right _ _).trans hN) (current h)
    linarith [closeness (current h)]
  by_contra! hn
  exact (not_le_of_gt ht) (ciSup_le hn)

#print axioms upperMinmax_le_physical_response
#print axioms offpath_uniform_from_projection

end

end DeterministicGame
