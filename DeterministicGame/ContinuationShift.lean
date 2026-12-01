module

public import DeterministicGame.AdaptiveEvaluation

/-! # Starting an adaptive law at an arbitrary feasible history -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} {G : Game I S} {θ : ℝ≥0∞}

theorem feasible_concat (xs ys : List G.Stage) (s t : S)
    (hx : Game.RawHistory.feasiblePast G xs s)
    (hy : Game.RawHistory.feasiblePast G ys t)
    (he : Game.RawHistory.initialState G ⟨ys, t⟩ = s) :
    Game.RawHistory.feasiblePast G (xs ++ ys) t := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    refine ⟨?_, ih hx.2⟩
    cases xs with
    | nil => exact he.symm ▸ hx.1
    | cons _ _ => exact hx.1

/-- Prepend the past preceding the continuation's initial state. Histories
starting at other states are left as they are. -/
def prepend (h k : G.History) : G.History := by
  classical
  exact if hk : k.initialState = h.current then
    ⟨⟨h.past ++ k.past, k.current⟩, feasible_concat _ _ _ _ h.2 k.2 hk⟩
    else k

@[simp] theorem prepend_current (h k : G.History) :
    (prepend h k).current = k.current := by
  unfold prepend
  split_ifs <;> rfl

@[simp] theorem prepend_initial (h : G.History) :
    prepend h (Game.History.initial h.current) = h := by
  rcases h with ⟨⟨xs, s⟩, hf⟩
  simp [prepend, Game.History.current, Game.History.past, Game.History.initial, Game.History.initialState, Game.RawHistory.initialState]

def prependAction (h k : G.History) (a : G.JointAction k.current) :
    G.JointAction (prepend h k).current :=
  (prepend_current h k).symm ▸ a

theorem state_cast_apply {s t : S} (eq : s = t) (a : G.JointAction s)
    {R : Type*} (f : ∀ u, G.JointAction u → R) : f t (eq ▸ a) = f s a := by
  cases eq
  rfl

theorem transition_prependAction (h k : G.History) (a : G.JointAction k.current) :
    G.transition (prepend h k).current (prependAction h k a) = G.transition k.current a :=
  state_cast_apply (prepend_current h k).symm a G.transition

theorem prepend_extend (h k : G.History) (a : G.JointAction k.current) (t : S)
    (ht : G.transition k.current a t ≠ 0) :
    prepend h (k.extend a t ht) = (prepend h k).extend (prependAction h k a) t
      (fun hz ↦ ht (by rwa [transition_prependAction] at hz)) := by
  classical
  have hstage : (⟨(prepend h k).current, prependAction h k a⟩ : G.Stage) =
      ⟨k.current, a⟩ :=
    state_cast_apply (prepend_current h k).symm a (fun u b ↦ (⟨u, b⟩ : G.Stage))
  apply Subtype.ext
  by_cases hu : k.initialState = h.current
  · have huk : (k.extend a t ht).initialState = h.current := by simpa using hu
    conv_lhs => rw [prepend, dite_eq_left huk]
    change Game.RawHistory.mk (h.past ++ (k.past ++ [⟨k.current, a⟩])) t =
      Game.RawHistory.mk ((prepend h k).past ++
        [⟨(prepend h k).current, prependAction h k a⟩]) t
    rw [hstage]
    have hpast : (prepend h k).past = h.past ++ k.past := by rw [prepend, dite_eq_left hu]; rfl
    rw [hpast, List.append_assoc]
  · have huk : (k.extend a t ht).initialState ≠ h.current := by simpa using hu
    conv_lhs => rw [prepend, dite_eq_right huk]
    change Game.RawHistory.mk (k.past ++ [⟨k.current, a⟩]) t =
      Game.RawHistory.mk ((prepend h k).past ++
        [⟨(prepend h k).current, prependAction h k a⟩]) t
    rw [hstage, prepend, dite_eq_right hu]

/-- Re-root the adaptive row and strategies with a recorded feasible past. -/
def shiftRows (Q : RelativeRows G θ) (h : G.History) : RelativeRows G θ where
  row := fun k a ↦ Q.row (prepend h k) (prependAction h k a)
  lower := by
    intro k a t
    rw [← transition_prependAction h k a]
    exact Q.lower _ _ _
  upper := by
    intro k a t
    rw [← transition_prependAction h k a]
    exact Q.upper _ _ _

def shiftProfile (σ : G.Profile) (h : G.History) : G.Profile :=
  fun i k ↦ (prepend_current h k) ▸ σ i (prepend h k)

private theorem cast_pmf_apply {s t : S} (eq : s = t) (i : I)
    (a : G.JointAction s) (μ : PMF (G.Action i t)) :
    ((eq.symm ▸ μ : PMF (G.Action i s)) (a i)) = μ ((eq ▸ a : G.JointAction t) i) := by
  cases eq
  rfl

private theorem cast_jointAction {s t : S} (eq : s = t) (a : G.JointAction s) :
    Equiv.cast (congrArg G.JointAction eq) a = (eq ▸ a : G.JointAction t) := by
  cases eq
  rfl

variable [Fintype I]

open scoped Classical in
theorem shift_jointPMF (σ : G.Profile) (h k : G.History) (a : G.JointAction k.current) :
    G.jointPMF (shiftProfile σ h) k a = G.jointPMF σ (prepend h k) (prependAction h k a) := by
  rw [Game.jointPMF_apply, Game.jointPMF_apply]
  apply Finset.prod_congr rfl
  intro j _
  exact cast_pmf_apply (prepend_current h k).symm j a (σ j (prepend h k))

omit [Fintype I] in
theorem shift_reward (i : I) (h k : G.History) (a : G.JointAction k.current) :
    G.reward i k.current a = G.reward i (prepend h k).current (prependAction h k a) :=
  (state_cast_apply (prepend_current h k).symm a (G.reward i)).symm

variable [Fintype S]

open scoped Classical in
theorem shift_historyTotal (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (h : G.History) (N : ℕ) (k : G.History) :
    (shiftRows Q h).historyTotal hθ (shiftProfile σ h) i N k =
      Q.historyTotal hθ σ i N (prepend h k) := by
  induction N generalizing k with
  | zero => simp
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ, RelativeRows.historyTotal_succ]
    let e : G.JointAction k.current ≃ G.JointAction (prepend h k).current :=
      Equiv.cast (congrArg G.JointAction (prepend_current h k).symm)
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro a _
    have he : e a = prependAction h k a := cast_jointAction (prepend_current h k).symm a
    change _ = (G.jointPMF σ (prepend h k) (e a)).toReal * _
    rw [he, shift_jointPMF, shift_reward]
    apply congrArg (fun v : ℝ ↦ (G.jointPMF σ (prepend h k) (prependAction h k a)).toReal *
      (G.reward i (prepend h k).current (prependAction h k a) + v))
    apply Finset.sum_congr rfl
    intro t _
    have hrow : (shiftRows Q h).row k a t = Q.row (prepend h k) (prependAction h k a) t := rfl
    rw [hrow]
    congr 1
    unfold feasibleContinuation
    by_cases ht : G.transition k.current a t ≠ 0
    · have hu : G.transition (prepend h k).current (prependAction h k a) t ≠ 0 := by
        rwa [transition_prependAction]
      rw [dite_eq_left ht, dite_eq_left hu, ih, prepend_extend]
    · have hu : ¬ G.transition (prepend h k).current (prependAction h k a) t ≠ 0 := by
        rwa [transition_prependAction]
      rw [dite_eq_right ht, dite_eq_right hu]

theorem shift_expectedAverage (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (h : G.History) (N : ℕ) :
    (shiftRows Q h).expectedAverageFrom hθ (Game.History.initial h.current)
      (shiftProfile σ h) i N = Q.expectedAverageFrom hθ h σ i N := by
  rw [RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.expectedAverage_eq_historyTotal,
    shift_historyTotal, prepend_initial]


omit [Fintype I] [Fintype S] in
theorem prepend_injective_at (h k l : G.History)
    (hk : k.initialState = h.current) (hl : l.initialState = h.current)
    (he : prepend h k = prepend h l) : k = l := by
  have hcur : k.current = l.current := by
    simpa only [prepend_current] using congrArg Game.History.current he
  have hlist : h.past ++ k.past = h.past ++ l.past := by
    have hh := congrArg Game.History.past he
    rw [prepend, dite_eq_left hk, prepend, dite_eq_left hl] at hh
    exact hh
  have hp : k.past = l.past := List.append_cancel_left hlist
  apply Subtype.ext
  rcases k with ⟨⟨xs, s⟩, _⟩
  rcases l with ⟨⟨ys, t⟩, _⟩
  exact congrArg₂ Game.RawHistory.mk hp hcur

/-- Realize an arbitrary strategy on a continuation by stripping the fixed
initial segment. Outside that subtree the original prescription is retained. -/
def unshiftStrategy (σ : G.Profile) (i : I) (h : G.History) (τ : G.Strategy i) :
    G.Strategy i := by
  classical
  intro l
  exact if he : ∃ k : G.History, k.initialState = h.current ∧ prepend h k = l then
    ((prepend_current h _).symm.trans
      (congrArg Game.History.current (Classical.choose_spec he).2)) ▸ τ (Classical.choose he)
    else σ i l

omit [Fintype I] [Fintype S] in
private theorem unshiftStrategy_apply (σ : G.Profile) (i : I) (h k : G.History)
    (τ : G.Strategy i) (hk : k.initialState = h.current) :
    (prepend_current h k) ▸ unshiftStrategy σ i h τ (prepend h k) = τ k := by
  classical
  have he : ∃ l : G.History, l.initialState = h.current ∧ prepend h l = prepend h k :=
    ⟨k, hk, rfl⟩
  rw [unshiftStrategy, dite_eq_left he]
  let l := Classical.choose he
  have hl : l = k := prepend_injective_at h l k (Classical.choose_spec he).1 hk
    (Classical.choose_spec he).2
  have aux (z : G.History) (s : S) (e₁ : z.current = s) (e₂ : s = k.current) (hz : z = k) :
      (e₂ ▸ (e₁ ▸ τ z : PMF (G.Action i s)) : PMF (G.Action i k.current)) = τ k := by
    subst z
    subst s
    rfl
  exact aux l _ _ _ hl

omit [Fintype I] [Fintype S] in
/-- Pasting a strategy below a fixed observed history preserves its
prescription on every feasible extension of that history. -/
theorem unshiftStrategy_on_subtree (σ : G.Profile) (i : I) (h k : G.History)
    (τ : G.Strategy i) (hk : k.initialState = h.current) :
    (prepend_current h k) ▸ unshiftStrategy σ i h τ (prepend h k) = τ k :=
  unshiftStrategy_apply σ i h k τ hk

open scoped Classical in
theorem historyTotal_congr_initial (Q : RelativeRows G θ) (hθ : θ < 1)
    (σ π : G.Profile) (s : S) (he : ∀ k : G.History, k.initialState = s → ∀ j, σ j k = π j k)
    (i : I) (N : ℕ) (k : G.History) (hk : k.initialState = s) :
    Q.historyTotal hθ σ i N k = Q.historyTotal hθ π i N k := by
  induction N generalizing k with
  | zero => simp
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ, RelativeRows.historyTotal_succ]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Game.jointPMF_apply, he k hk]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    unfold feasibleContinuation
    split_ifs with ht
    · apply ih
      simpa using hk
    · rfl

theorem shift_response (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (i : I) (h : G.History) (τ : G.Strategy i) (N : ℕ) :
    (shiftRows Q h).expectedAverageFrom hθ (Game.History.initial h.current)
      (G.revise (shiftProfile σ h) i τ) i N =
      Q.expectedAverageFrom hθ h (G.revise σ i (unshiftStrategy σ i h τ)) i N := by
  rw [← shift_expectedAverage _ _ _ _ h, RelativeRows.expectedAverage_eq_historyTotal,
    RelativeRows.expectedAverage_eq_historyTotal]
  congr 1
  apply historyTotal_congr_initial _ _ _ _ h.current
  · intro k hk j
    by_cases hj : j = i
    · subst j
      rw [Game.revise_same]
      change τ k = ((prepend_current h k) ▸ (G.revise σ i (unshiftStrategy σ i h τ)) i
        (prepend h k))
      rw [Game.revise_same]
      exact (unshiftStrategy_apply σ i h k τ hk).symm
    · rw [Game.revise_other _ _ _ hj]
      change (shiftProfile σ h) j k =
        ((prepend_current h k) ▸ (G.revise σ i (unshiftStrategy σ i h τ)) j (prepend h k))
      rw [Game.revise_other _ _ _ hj]
      rfl
  · rfl

#print axioms shift_response
#print axioms shift_expectedAverage

end

end DeterministicGame
