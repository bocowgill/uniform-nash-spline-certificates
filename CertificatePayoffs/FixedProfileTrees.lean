module

public import DeterministicGame.AdaptiveSmallTrees
public import DeterministicGame.UnaryElimination

/-! # The finite endpoint comparison for a specified payoff

The nominal rows are the original physical transitions. The payoff to be
approximated is fixed before selecting the profile and the horizon threshold.
-/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

/-- At zero row tolerance, the augmented table game has the physical
discount and finite-horizon upper minmax limit. -/
theorem zero_table_common_limits (m : I → S → ℝ)
    (physical : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i))) :
    (∀ i, Tendsto (discountSample (tableGame G 0 (by simp)) (some i)) atTop (𝓝 (m i))) ∧
    (∀ i, Tendsto (finiteUpper (tableGame G 0 (by simp)) (some i)) atTop (𝓝 (m i))) := by
  let E := tableGame G 0 (by simp)
  choose u hu using fun i : I ↦ common_limit_of_variation E (some i)
    (discountSample_variation_of_elimination E unaryPolynomialElimination (some i))
  have eq : u = m := by
    funext i s
    have bound : |u i s - m i s| ≤ 0 := by
      simpa using table_limit_comparison G 0 (by simp) (by simp) i (m i) (u i)
        (physical i) (hu i).1 s
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))
  subst u
  exact ⟨fun i ↦ (hu i).1, fun i ↦ (hu i).2⟩

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

private theorem floor_le_nominal_ceiling (σ : G.Profile) (h : G.History) (i : I)
    (m : I → S → ℝ)
    (discount : Tendsto (discountSample (tableGame G 0 (by simp)) (some i))
      atTop (𝓝 (m i))) :
    m i h.current ≤ ceilingBellman (RelativeRows.nominal G) σ i h (fun k ↦ m i k.current) := by
  classical
  let Q := RelativeRows.nominal G
  obtain ⟨b, hb⟩ := table_floor_step G 0 (by simp) (by simp) Q σ (m i) i h discount
  have row_eq (a : G.JointAction h.current) :
      rowContinuation Q h (fun k ↦ m i k.current) a =
        ∑ t, (Q.row h a t).toReal * m i t := by
    unfold rowContinuation
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : G.transition h.current a t ≠ 0
    · rw [feasibleContinuation, dite_eq_left ht, Game.History.current_extend]
    · have hz := (Q.row_eq_zero_iff (by simp) h a t).2 (not_ne_iff.mp ht)
      simp [hz]
  change m i h.current ≤ ceilingBellman Q σ i h (fun k ↦ m i k.current)
  rw [ceilingBellman, funext row_eq]
  exact hb.trans (le_ciSup (Set.finite_range _).bddAbove b)

/-- At a fixed initial state, an approximate uniform witness for a specified
payoff gives a finite nominal endpoint assignment. The actual honest folded
receipt and the canonical unilateral ceiling are both close to that payoff. -/
theorem exists_nominal_fixed_profile_tree (s : S) (v : I → ℝ) (σ : G.Profile) (H : ℕ)
    (m : I → S → ℝ) (M e : ℝ) (he : 0 < e) (hM : G.rewardBound + 2 * e < M)
    (discount : ∀ i, Tendsto (discountSample (tableGame G 0 (by simp)) (some i))
      atTop (𝓝 (m i)))
    (finite : ∀ i, Tendsto (finiteUpper (tableGame G 0 (by simp)) (some i))
      atTop (𝓝 (m i)))
    (play : ∀ N ≥ H, ∀ i, |G.expectedAverage s σ i N - v i| ≤ e ∧
      ∀ τ, G.expectedAverage s (G.revise σ i τ) i N ≤ G.expectedAverage s σ i N + e) :
    ∃ (leaf : TerminalAssignment G (0 : ℝ≥0∞).toReal M m) (n : ℕ),
      let Q := RelativeRows.nominal G
      let root := Game.History.initial (G := G) s
      let q := truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n root
      let w (i : I) := truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.ceiling h i)
        (ceilingBellman Q σ i) n root
      let u (i : I) := truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.value h i)
        (honestBellman Q σ) n root
      q < e ∧ 0 ≤ adaptiveTreeCost Q σ leaf n s ∧
        adaptiveTreeCost Q σ leaf n s ≤ (1 + (Fintype.card I : ℝ) * (7 + 2 * G.rewardBound)) * e ∧
        ∀ i, |w i - v i| ≤ (5 + 2 * G.rewardBound) * e ∧
          |u i - v i| ≤ (5 + 2 * G.rewardBound) * e := by
  classical
  let Q := RelativeRows.nominal G
  let ht : (0 : ℝ≥0∞) < 1 := by simp
  let root := Game.History.initial (G := G) s
  let N (n : ℕ) := H + n
  have time : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ H + n from Nat.le_add_left n H) tendsto_id
  obtain ⟨L⟩ := exists_continuationLimits Q ht σ N
  have physical_average (π : G.Profile) (i : I) (n : ℕ) :
      Q.expectedAverageFrom ht root π i n = G.expectedAverage s π i n :=
    RelativeRows.nominal_expectedAverageFrom root π i n
  have distance (i : I) : |L.honest root i - v i| ≤ e := by
    apply le_of_tendsto' ((L.honest_tendsto root i).sub tendsto_const_nhds).abs
    intro k
    simp only [honestAccount, root, Game.History.length_initial, Nat.sub_zero]
    rw [physical_average]
    exact (play _ (Nat.le_add_right H _) i).1
  have regret (i : I) : L.reply root i ≤ L.honest root i + e := by
    apply ContinuationLimits.root_regret Q ht σ L s e
    intro k j τ
    rw [physical_average, physical_average]
    exact (play _ (Nat.le_add_right H _) j).2 τ
  have floor := continuation_reply_ge_augmented_limit Q ht σ L time m finite
  have bound (i : I) (t : S) : |m i t| ≤ G.rewardBound :=
    augmented_limit_abs_le ht i (m i) (discount i) t
  obtain ⟨leaf, n, hq, low, high, value⟩ :=
    exists_terminal_assignment Q ht σ L time s m floor discount bound M e e he he hM
  refine ⟨leaf, n, hq, adaptiveTreeCost_nonneg Q ht σ leaf n s, ?_, ?_⟩
  · have cost := ContinuationLimits.stopping_cost_le Q σ ht L time m discount (fun _ ↦ False)
      leaf.value leaf.ceiling leaf.timeout n root e (3 * e) (2 * G.rewardBound)
      regret low high value
    have reward_nonneg := G.rewardBound_nonneg
    have players_nonneg : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
    let q := truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n root
    change adaptiveTreeCost Q σ leaf n s ≤ q + (Fintype.card I : ℝ) *
      (e + 2 * (3 * e) + 2 * G.rewardBound * q) at cost
    have hq' : q ≤ e := hq.le
    calc
      _ ≤ q + (Fintype.card I : ℝ) *
          (e + 2 * (3 * e) + 2 * G.rewardBound * q) := cost
      _ ≤ e + (Fintype.card I : ℝ) * (e + 2 * (3 * e) + 2 * G.rewardBound * e) := by
        have mul_nonneg' : 0 ≤ 2 * G.rewardBound := by positivity
        apply add_le_add hq'
        exact mul_le_mul_of_nonneg_left (by
          linarith only [mul_le_mul_of_nonneg_left hq' mul_nonneg']) players_nonneg
      _ = (1 + (Fintype.card I : ℝ) * (7 + 2 * G.rewardBound)) * e := by ring
  · intro i
    let q := truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n root
    let w := truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.ceiling h i)
      (ceilingBellman Q σ i) n root
    let u := truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.value h i)
      (honestBellman Q σ) n root
    have honest_lower : L.honest root i - 3 * e - 2 * G.rewardBound * q ≤ u :=
      finite_honest_lower Q σ ht (fun _ ↦ False) (fun h ↦ leaf.value h i)
        (fun h ↦ L.honest h i) leaf.timeout (3 * e) (2 * G.rewardBound)
        (fun h ↦ (ContinuationLimits.honest_step Q ht σ L time h i).symm)
        (fun h ↦ value h i) n root
    have upper : w ≤ L.reply root i + 3 * e :=
      (finite_ceiling_sandwich Q σ ht i (fun _ ↦ False) (fun h ↦ leaf.ceiling h i)
        (fun h ↦ m i h.current) (fun h ↦ L.reply h i) (3 * e)
        (fun h ↦ floor_le_nominal_ceiling σ h i m (discount i))
        (fun h ↦ ciSup_le (ContinuationLimits.reply_step Q ht σ L time h i))
        (fun h ↦ low h i) (fun h ↦ high h i) n root).2
    have endpoint_le (h : G.History) : leaf.value h i ≤ leaf.ceiling h i := by
      rcases leaf.valid h with ⟨⟨_, hv⟩, hc⟩ | ⟨_, C, _, member⟩
      · rw [hv, hc]
      · exact (regionalMenu_subset_orderedBox _ _ _ _ member i).2.1
    have fold_le (j : ℕ) (h : G.History) :
        truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.value k i) (honestBellman Q σ) j h ≤
          truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.ceiling k i) (honestBellman Q σ) j h := by
      induction j generalizing h with
      | zero => exact endpoint_le h
      | succ j ih =>
        simp only [truncatedAccount, ite_false]
        exact honestBellman_mono Q σ h (ih)
    have uw : u ≤ w :=
      (fold_le n root).trans
        (finite_honest_le_ceiling Q σ i (fun _ ↦ False) (fun h ↦ leaf.ceiling h i) n root)
    have hdist := abs_le.mp (distance i)
    have hreg := regret i
    have reward_nonneg := G.rewardBound_nonneg
    have charge := mul_le_mul_of_nonneg_left (show q ≤ e from hq.le)
      (show 0 ≤ 2 * G.rewardBound by positivity)
    have slack : 0 ≤ 2 * G.rewardBound * e := by positivity
    change |w - v i| ≤ _ ∧ |u - v i| ≤ _
    constructor <;> apply abs_le.mpr
    · exact ⟨by linarith only [honest_lower, charge, hdist.1, uw, he],
        by linarith only [upper, hdist.2, hreg, slack]⟩
    · exact ⟨by linarith only [honest_lower, charge, hdist.1, he],
        by linarith only [upper, hdist.2, hreg, slack, uw]⟩

#print axioms exists_nominal_fixed_profile_tree
#print axioms zero_table_common_limits

end

end DeterministicGame.RegionalOccupation
