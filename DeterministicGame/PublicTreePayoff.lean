module

public import DeterministicGame.PublicStoppingTree

/-! # Exact finite payoff and unilateral response on a public stopping tree -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.PublicTree

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

noncomputable section

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

def mean {h : G.History} (T : PublicTree G h) (σ : T.Profile) (f : T.Leaf → ℝ) : ℝ :=
  ∑ l, T.leafMass σ l * f l

theorem mean_branch {h : G.History} {child : ∀ o : PublicOutcome G h, PublicTree G (o.history G)}
    (σ : (branch h child).Profile) (f : (branch h child).Leaf → ℝ) :
    (branch h child).mean σ f =
      ∑ o, outcomeMass (fun j ↦ (σ j).1) o *
        (child o).mean (fun j ↦ (σ j).2 o) (fun l ↦ f ⟨o, l⟩) := by
  classical
  unfold mean
  change (∑ l : Σ o, (child o).Leaf,
    (outcomeMass (fun j ↦ (σ j).1) l.1 * (child l.1).leafMass (fun j ↦ (σ j).2 l.1) l.2) * f l) = _
  rw [Fintype.sum_sigma]
  simp only [mul_assoc, Finset.mul_sum]

/-- One branch has exactly the nominal game expectation at its actual
history, including when the history has zero probability from the start. -/
theorem outcomeMean_eq_honestBellman (h : G.History) (σ : G.Profile) (f : G.History → ℝ) :
    (∑ o : PublicOutcome G h, outcomeMass (fun j ↦ σ j h) o * f (o.history G)) =
      honestBellman (RelativeRows.nominal G) σ h f := by
  classical
  have he := Fintype.sum_sigma (f := fun o : PublicOutcome G h ↦
    outcomeMass (fun j ↦ σ j h) o * f (o.history G))
  rw [he]
  unfold honestBellman rowContinuation
  apply Finset.sum_congr rfl
  intro a _
  rw [Game.jointPMF_apply, ENNReal.toReal_prod]
  simp only [outcomeMass, mul_assoc, ← Finset.mul_sum]
  congr 1
  let w (t : S) : ℝ := (G.transition h.current a t).toReal * feasibleContinuation G h f a t
  have subeq (t : {t // G.transition h.current a t ≠ 0}) :
      (G.transition h.current a t.1).toReal * f (PublicOutcome.history G (h := h) ⟨a, t⟩) =
        w t.1 := by
    simp only [w, feasibleContinuation, dite_eq_left t.2, PublicOutcome.history]
  simp only [subeq]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0))
    (by simp : ∀ t, t ∈ Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0) ↔
      G.transition h.current a t ≠ 0) w, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : G.transition h.current a t ≠ 0
  · simp [ht, w, RelativeRows.nominal]
  · simp [not_ne_iff.mp ht, RelativeRows.nominal]

open scoped Classical in
omit [Fintype S] in
private theorem outcomeFactor {h : G.History} (o : PublicOutcome G h) (σ : StateProduct G h.current)
    {i j : I} (hi : PMF (G.Action i h.current)) (hj : PMF (G.Action j h.current)) (hne : i ≠ j) :
    outcomeMass (Function.update σ i hi) o * outcomeMass (Function.update σ j hj) o =
      outcomeMass σ o * outcomeMass (Function.update (Function.update σ i hi) j hj) o := by
  classical
  let p := Pi.map (fun k (μ : PMF (G.Action k h.current)) ↦ (μ (o.1 k)).toReal) σ
  let r := Function.update (Function.update p i (hi (o.1 i)).toReal) j (hj (o.1 j)).toReal
  have hrᵢ : r i = (hi (o.1 i)).toReal := by simp [r, Function.update_of_ne hne]
  have hrⱼ : r j = (hj (o.1 j)).toReal := by simp [r]
  have fact := independent_double_override_mass (G.transition h.current o.1 o.2).toReal p r hne
  rw [hrᵢ, hrⱼ] at fact
  unfold outcomeMass
  change ((∏ k, Pi.map (fun k (μ : PMF (G.Action k h.current)) ↦ (μ (o.1 k)).toReal)
    (Function.update σ i hi) k) * _) *
    ((∏ k, Pi.map (fun k (μ : PMF (G.Action k h.current)) ↦ (μ (o.1 k)).toReal)
    (Function.update σ j hj) k) * _) = _ *
    ((∏ k, Pi.map (fun k (μ : PMF (G.Action k h.current)) ↦ (μ (o.1 k)).toReal)
    (Function.update (Function.update σ i hi) j hj) k) * _)
  simp only [Pi.map_update]
  simpa only [p, Pi.map, mul_comm (G.transition h.current o.1 o.2).toReal] using fact

open scoped Classical in
omit [Fintype S] in
/-- The likelihood-product identity on actual finite histories. It holds
pointwise, including leaves that have zero honest probability. -/
theorem leafMass_factor {h : G.History} (T : PublicTree G h) (σ : T.Profile) (l : T.Leaf)
    {i j : I} (u : T.Policy i) (v : T.Policy j) (hne : i ≠ j) :
    T.leafMass (Function.update σ i u) l * T.leafMass (Function.update σ j v) l =
      T.leafMass σ l * T.leafMass (Function.update (Function.update σ i u) j v) l := by
  classical
  induction T with
  | leaf => rfl
  | branch h child ih =>
    let root (k : I) (x : (branch h child).Policy k) := x.1
    let rest (k : I) (x : (branch h child).Policy k) := x.2 l.1
    change (outcomeMass (Pi.map root (Function.update σ i u)) l.1 *
      (child l.1).leafMass (Pi.map rest (Function.update σ i u)) l.2) *
      (outcomeMass (Pi.map root (Function.update σ j v)) l.1 *
      (child l.1).leafMass (Pi.map rest (Function.update σ j v)) l.2) =
      (outcomeMass (Pi.map root σ) l.1 * (child l.1).leafMass (Pi.map rest σ) l.2) *
      (outcomeMass (Pi.map root (Function.update (Function.update σ i u) j v)) l.1 *
      (child l.1).leafMass (Pi.map rest (Function.update (Function.update σ i u) j v)) l.2)
    simp only [mul_mul_mul_comm, Pi.map_update, outcomeFactor _ _ _ _ hne,
      ih l.1 (Pi.map rest σ) l.2 (rest i u) (rest j v)]

#print axioms outcomeMean_eq_honestBellman
#print axioms leafMass_factor

end
end DeterministicGame.PublicTree
