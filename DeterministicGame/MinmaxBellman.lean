module

public import DeterministicGame.OffPathFloor

/-! # The independent-opponent upper minmax recursion -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] (G : Game I S)

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- The legal independent action distributions at a state. The tested
player's component is unused when evaluating a pure response. -/
abbrev StateProduct (s : S) := ∀ j, PMF (G.Action j s)

instance stateProduct_nonempty (s : S) : Nonempty (StateProduct G s) :=
  ⟨fun j ↦ PMF.pure (Classical.choice (G.actionNonempty j s))⟩

/-- The expectation under a pure action and independently mixed rivals. -/
def statePure (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) (b : G.Action i s) : ℝ := by
  classical
  exact ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal) * f a

theorem statePure_mono (i : I) (s : S) (x : StateProduct G s)
    (f g : G.JointAction s → ℝ) (b : G.Action i s) (he : ∀ a, f a ≤ g a) :
    statePure G i s x f b ≤ statePure G i s x g b := by
  classical
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (he a)
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private theorem statePure_one (i : I) (s : S)
    (x : StateProduct G s) (b : G.Action i s) :
    statePure G i s x (fun _ ↦ 1) b = 1 := by
  classical
  let y := Function.update x i (PMF.pure b)
  have total (j : I) : ∑ a, (y j a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ (y j).apply_ne_top a)]
    have h : ∑ a, y j a = 1 := by simpa only [tsum_fintype] using (y j).tsum_coe
    rw [h, ENNReal.toReal_one]
  have each (a : G.JointAction s) :
      (∏ j, (y j (a j)).toReal) =
        if a i = b then (∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal) else 0 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hr : (∏ j ∈ Finset.univ.erase i, (y j (a j)).toReal) =
        ∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [y, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hr]
    simp only [y, Function.update_self, PMF.pure_apply]
    by_cases he : a i = b
    · simp [he]
    · simp [he]
  calc
    _ = ∑ a : G.JointAction s, ∏ j, (y j (a j)).toReal := by
      simp only [each, statePure, mul_one, Finset.sum_filter]
    _ = ∏ j, ∑ a, (y j a).toReal := (Fintype.prod_sum (fun j a ↦ (y j a).toReal)).symm
    _ = _ := by simp only [total, Finset.prod_const_one]

theorem statePure_const (i : I) (s : S) (x : StateProduct G s) (r : ℝ)
    (b : G.Action i s) : statePure G i s x (fun _ ↦ r) b = r := by
  classical
  have hone := statePure_one G i s x b
  simp only [statePure, mul_one] at hone
  rw [statePure, ← Finset.sum_mul, hone, one_mul]

theorem statePure_add_const (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) (r : ℝ) (b : G.Action i s) :
    statePure G i s x (fun a ↦ f a + r) b = statePure G i s x f b + r := by
  classical
  simp only [statePure, mul_add, Finset.sum_add_distrib]
  have hone := statePure_one G i s x b
  simp only [statePure, mul_one] at hone
  rw [← Finset.sum_mul, hone, one_mul]

/-- Best pure response to the selected product at one state. -/
def oneStepUpper (i : I) (s : S) (x : StateProduct G s) (f : G.JointAction s → ℝ) : ℝ :=
  ⨆ b, statePure G i s x f b

theorem oneStepUpper_mono (i : I) (s : S) (x : StateProduct G s)
    (f g : G.JointAction s → ℝ) (he : ∀ a, f a ≤ g a) :
    oneStepUpper G i s x f ≤ oneStepUpper G i s x g :=
  ciSup_mono (Set.finite_range _).bddAbove (fun b ↦ statePure_mono G i s x f g b he)

private theorem oneStepUpper_bound (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) (lo hi : ℝ) (he : ∀ a, lo ≤ f a ∧ f a ≤ hi) :
    lo ≤ oneStepUpper G i s x f ∧ oneStepUpper G i s x f ≤ hi := by
  have eq (r : ℝ) : oneStepUpper G i s x (fun _ ↦ r) = r := by
    simp only [oneStepUpper, statePure_const, ciSup_const]
  constructor
  · rw [← eq lo]
    exact oneStepUpper_mono G i s x _ _ (fun a ↦ (he a).1)
  · rw [← eq hi]
    exact oneStepUpper_mono G i s x _ _ (fun a ↦ (he a).2)

theorem oneStepUpper_add_const (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) (r : ℝ) :
    oneStepUpper G i s x (fun a ↦ f a + r) = oneStepUpper G i s x f + r := by
  simp only [oneStepUpper, statePure_add_const]
  apply le_antisymm
  · apply ciSup_le
    intro b
    exact add_le_add_left (le_ciSup (Set.finite_range _).bddAbove b) r
  · apply (le_sub_iff_add_le).mp
    apply ciSup_le
    intro b
    exact (le_sub_iff_add_le).mpr (le_ciSup
      (Set.finite_range (fun j ↦ statePure G i s x f j + r)).bddAbove b)

/-- Optimize in the upper-minmax order at a public state. -/
def oneStepMinmax (i : I) (s : S) (f : G.JointAction s → ℝ) : ℝ :=
  ⨅ x : StateProduct G s, oneStepUpper G i s x f

theorem oneStepUpper_bounded (i : I) (s : S) (f : G.JointAction s → ℝ) :
    BddBelow (Set.range fun x : StateProduct G s ↦ oneStepUpper G i s x f) := by
  let lo : ℝ := sInf (Set.range f)
  let hi : ℝ := sSup (Set.range f)
  have h (a : G.JointAction s) : lo ≤ f a ∧ f a ≤ hi :=
    ⟨csInf_le (Set.finite_range f).bddBelow (Set.mem_range_self a),
      le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self a)⟩
  exact ⟨lo, fun _ ⟨x, hx⟩ ↦ hx ▸ (oneStepUpper_bound G i s x f lo hi h).1⟩

theorem oneStepMinmax_le (i : I) (s : S) (f : G.JointAction s → ℝ) (x : StateProduct G s) :
    oneStepMinmax G i s f ≤ oneStepUpper G i s x f :=
  ciInf_le (oneStepUpper_bounded G i s f) x

theorem approximate_minmax (i : I) (s : S) (f : G.JointAction s → ℝ) (ε : ℝ) (he : 0 < ε) :
    ∃ x : StateProduct G s, oneStepUpper G i s x f ≤ oneStepMinmax G i s f + ε := by
  by_contra! hn
  have := le_ciInf fun x ↦ (hn x).le
  change oneStepMinmax G i s f + ε ≤ oneStepMinmax G i s f at this
  linarith

variable [Fintype S]

/-- Continuation indexed by the nominal state rather than the public history. -/
def stateContinuation (i : I) (s : S) (u : S → ℝ) (a : G.JointAction s) : ℝ :=
  G.reward i s a + ∑ t, (G.transition s a t).toReal * u t

omit [Fintype I] in
theorem stateContinuation_add_const (i : I) (s : S) (u : S → ℝ) (r : ℝ)
    (a : G.JointAction s) :
    stateContinuation G i s (fun t ↦ u t + r) a = stateContinuation G i s u a + r := by
  have hs : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    have ht : ∑ t, G.transition s a t = 1 := by
      simpa only [tsum_fintype] using (G.transition s a).tsum_coe
    rw [ht, ENNReal.toReal_one]
  simp only [stateContinuation, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs,
    one_mul, add_assoc]

/-- The optimal upper-minmax total with a finite horizon and zero terminal value. -/
def minmaxTotal (i : I) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, s => oneStepMinmax G i s (stateContinuation G i s (minmaxTotal i n))

omit [Fintype I] in
private theorem sum_feasible_mono (h : G.History) (a : G.JointAction h.current)
    (f : G.History → ℝ) (u : S → ℝ)
    (bound : ∀ t (ht : G.transition h.current a t ≠ 0), u t ≤ f (h.extend a t ht)) :
    (∑ t, (G.transition h.current a t).toReal * u t) ≤
      ∑ t, (G.transition h.current a t).toReal * feasibleContinuation G h f a t := by
  classical
  apply Finset.sum_le_sum
  intro t _
  by_cases he : G.transition h.current a t = 0
  · simp only [he, ENNReal.toReal_zero, zero_mul, le_refl]
  · rw [feasibleContinuation, dite_eq_left he]
    exact mul_le_mul_of_nonneg_left (bound t he) ENNReal.toReal_nonneg

omit [Fintype I] in
private theorem sum_feasible_mono' (h : G.History) (a : G.JointAction h.current)
    (f : G.History → ℝ) (u : S → ℝ)
    (bound : ∀ t (ht : G.transition h.current a t ≠ 0), f (h.extend a t ht) ≤ u t) :
    (∑ t, (G.transition h.current a t).toReal * feasibleContinuation G h f a t) ≤
      ∑ t, (G.transition h.current a t).toReal * u t := by
  classical
  apply Finset.sum_le_sum
  intro t _
  by_cases he : G.transition h.current a t = 0
  · simp only [he, ENNReal.toReal_zero, zero_mul, le_refl]
  · rw [feasibleContinuation, dite_eq_left he]
    exact mul_le_mul_of_nonneg_left (bound t he) ENNReal.toReal_nonneg

theorem minmaxTotal_le_bestTotal (i : I) (σ : G.Profile) (n : ℕ) (h : G.History) :
    minmaxTotal G i n h.current ≤ bestTotal (RelativeRows.nominal G) σ i n h := by
  classical
  induction n generalizing h with
  | zero => simp [minmaxTotal, bestTotal]
  | succ n ih =>
    rw [minmaxTotal, bestTotal]
    refine (oneStepMinmax_le G i h.current _ (fun j ↦ σ j h)).trans ?_
    apply oneStepUpper_mono G i h.current
    intro a
    apply add_le_add_right
    exact sum_feasible_mono G h a _ _ (fun t ht ↦ ih (h.extend a t ht))

private theorem approx_bestTotal (i : I) (deadline : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ σ : G.Profile, ∀ (n : ℕ) (h : G.History), h.length + n = deadline →
      bestTotal (RelativeRows.nominal G) σ i n h ≤ minmaxTotal G i n h.current + n * ε := by
  classical
  let choice (n : ℕ) (s : S) :=
    Classical.choose (approximate_minmax G i s (stateContinuation G i s (minmaxTotal G i n)) ε he)
  let σ : G.Profile := fun j h ↦ choice (deadline - h.length - 1) h.current j
  refine ⟨σ, fun n ↦ ?_⟩
  induction n with
  | zero => simp [bestTotal, minmaxTotal]
  | succ n ih =>
    intro h hh
    have hn : deadline - h.length - 1 = n := by omega
    let f := fun a : G.JointAction h.current ↦ G.reward i h.current a +
      ∑ t, (G.transition h.current a t).toReal *
        feasibleContinuation G h (bestTotal (RelativeRows.nominal G) σ i n) a t
    have hmono (a : G.JointAction h.current) :
        f a ≤ stateContinuation G i h.current (minmaxTotal G i n) a + n * ε := by
      rw [← stateContinuation_add_const]
      apply add_le_add_right
      exact sum_feasible_mono' G h a _ _ (fun t ht ↦ ih (h.extend a t ht) (by
        rw [Game.History.length_extend]
        omega))
    change oneStepUpper G i h.current (fun j ↦ σ j h) f ≤ _
    have hσ : (fun j ↦ σ j h) = choice n h.current := by dsimp [σ]; rw [hn]
    rw [hσ]
    refine (oneStepUpper_mono G i h.current _ f _ hmono).trans ?_
    rw [oneStepUpper_add_const]
    have hc := Classical.choose_spec
      (approximate_minmax G i h.current (stateContinuation G i h.current (minmaxTotal G i n)) ε he)
    change oneStepUpper G i h.current (choice n h.current)
      (stateContinuation G i h.current (minmaxTotal G i n)) ≤ _ at hc
    rw [minmaxTotal, Nat.cast_succ]
    linarith only [hc]

/-- The normalized upper minmax of the actual public-history trajectory at
every horizon equals the state Bellman recursion. The opponents optimize
over independent mixed actions. -/
theorem finiteUpper_eq_minmaxTotal (i : I) (n : ℕ) (s : S) :
    finiteUpper G i n s = (n : ℝ)⁻¹ * minmaxTotal G i n s := by
  let h := Game.History.initial (G := G) s
  let Q := RelativeRows.nominal G
  have eval (σ : G.Profile) (τ : G.Strategy i) :
      G.expectedAverage s (G.revise σ i τ) i n =
        (n : ℝ)⁻¹ * Q.historyTotal (by simp) (G.revise σ i τ) i n h := by
    change G.expectedAverageFrom h _ _ _ = _
    rw [← RelativeRows.nominal_expectedAverageFrom, RelativeRows.expectedAverage_eq_historyTotal]
  have eq (σ : G.Profile) :
      (⨆ τ : G.Strategy i, G.expectedAverage s (G.revise σ i τ) i n) =
        (n : ℝ)⁻¹ * bestTotal Q σ i n h := by
    apply le_antisymm
    · apply ciSup_le
      intro τ
      rw [eval]
      exact mul_le_mul_of_nonneg_left (adaptiveHistoryTotal_le_bestTotal Q (by simp) σ i τ n h)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · let τ := bestResponse Q σ i (h.length + n)
      have hle : BddAbove (Set.range fun τ : G.Strategy i ↦
          G.expectedAverage s (G.revise σ i τ) i n) :=
        ⟨G.rewardBound, fun _ ⟨d, hd⟩ ↦ hd ▸ (le_abs_self _).trans
          (G.norm_expectedAverage_le _ _ _ _)⟩
      have ht := le_ciSup hle τ
      rw [eval, bestResponse_attains _ _ _ _ _ _ _ rfl] at ht
      exact ht
  simp only [finiteUpper, upperMinmax, eq]
  have low (σ : G.Profile) : (n : ℝ)⁻¹ * minmaxTotal G i n s ≤
      (n : ℝ)⁻¹ * bestTotal Q σ i n h :=
    mul_le_mul_of_nonneg_left (minmaxTotal_le_bestTotal G i σ n h)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine le_antisymm ?_ (le_ciInf low)
  by_contra! hc
  let ε := ((⨅ a : G.Profile, (n : ℝ)⁻¹ * bestTotal Q a i n h) -
    (n : ℝ)⁻¹ * minmaxTotal G i n s) / 2
  have he : 0 < ε := div_pos (sub_pos.mpr hc) (by norm_num)
  obtain ⟨σ, hσ⟩ := approx_bestTotal G i n ε he
  have hb : BddBelow (Set.range fun σ : G.Profile ↦ (n : ℝ)⁻¹ * bestTotal Q σ i n h) :=
    ⟨_, fun x ⟨a, ha⟩ ↦ by
      change (n : ℝ)⁻¹ * bestTotal Q a i n h = x at ha
      rw [← ha]
      exact low a⟩
  have hh := mul_le_mul_of_nonneg_left (hσ n h (Nat.zero_add n))
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hg := (ciInf_le hb σ).trans hh
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hc
  · rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul] at hg
    have hcurs : h.current = s := rfl
    rw [hcurs] at hg
    dsimp only [ε] at hg
    linarith only [hg, hc]

#print axioms finiteUpper_eq_minmaxTotal

end

end DeterministicGame
