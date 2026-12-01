module

public import DeterministicGame.RegionalStopping

/-! # Adaptive witnesses give arbitrarily small relaxed finite-tree costs -/

@[expose] public section

open StochasticGame MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}

theorem augmented_limit_abs_le (hθ : θ < 1) (i : I) (v : S → ℝ)
    (limit : Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 v)) (s : S) :
    |v s| ≤ G.rewardBound := by
  classical
  let E := tableGame G θ hθ.le
  apply le_of_tendsto' ((tendsto_pi_nhds.1 limit s).abs)
  intro n
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  change |discountedBellman E (some i) δ hδ hδ' s| ≤ G.rewardBound
  rw [discountedBellman_eq_stationary, abs_le]
  let V (x : StationaryProduct E) (b : StationaryMove E (some i)) :=
    stationaryValue E (some i) δ hδ hδ' x b s
  have he (x b) : |V x b| ≤ G.rewardBound :=
    stationaryValue_bound_of_reward E (some i) δ hδ hδ' x b _ (fun t a ↦ by
      have h := G.norm_stageReward_le i ⟨Game.History.initial t, physicalAction G θ hθ.le a⟩
      exact Real.norm_eq_abs _ ▸ h) s
  have upper (x) : BddAbove (range (V x)) :=
    ⟨G.rewardBound, fun _ ⟨b, hb⟩ ↦ hb ▸ (abs_le.mp (he x b)).2⟩
  have lower (x) : -G.rewardBound ≤ ⨆ b, V x b := by
    let b : StationaryMove E (some i) := Classical.choice inferInstance
    exact (abs_le.mp (he x b)).1.trans (le_ciSup (upper x) b)
  have bounded : BddBelow (range (fun x ↦ ⨆ b, V x b)) :=
    ⟨-G.rewardBound, fun _ ⟨x, hx⟩ ↦ hx ▸ lower x⟩
  let x : StationaryProduct E := Classical.choice inferInstance
  exact ⟨le_ciInf lower, (ciInf_le bounded x).trans (ciSup_le fun b ↦ (abs_le.mp (he x b)).2)⟩

theorem continuation_reply_ge_augmented_limit
    (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ)
    (limits : ∀ i, Tendsto (finiteUpper (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (h : G.History) (i : I) : m i h.current ≤ L.reply h i := by
  have ht : Tendsto (fun k ↦ H (L.subsequence k) - h.length) atTop atTop :=
    (tendsto_sub_atTop_nat h.length).comp (time.comp L.increasing.tendsto_atTop)
  apply le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.1 (limits i) h.current).comp ht)
    (L.reply_tendsto h i)
  intro k
  apply (finiteUpper_le_offpath G θ hθ.le hθ Q σ i h _).trans
  exact ciSup_le (fun τ ↦ adaptiveAverage_le_replyAccount Q hθ σ _ h i τ)

/-- The expected timeout charge plus the total gap between the canonical
deviation ceilings and the honest comparison payoffs. -/
def adaptiveTreeCost (Q : RelativeRows G θ) (σ : G.Profile) {M : ℝ}
    {m : I → S → ℝ} (leaf : TerminalAssignment G θ.toReal M m) (n : ℕ) (s : S) : ℝ :=
  let root := Game.History.initial s
  truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n root +
    ∑ i, (truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.ceiling h i) (ceilingBellman Q σ i) n root -
      truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.value h i) (honestBellman Q σ) n root)

open scoped Classical in
theorem adaptiveTreeCost_nonneg (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile) {M : ℝ}
    {m : I → S → ℝ} (leaf : TerminalAssignment G θ.toReal M m) (n : ℕ) (s : S) :
    0 ≤ adaptiveTreeCost Q σ leaf n s := by
  classical
  have hτ (h : G.History) : 0 ≤ leaf.timeout h ∧ ‖leaf.timeout h‖ ≤ 1 := by
    rcases leaf.valid h with ⟨⟨he, _⟩, _⟩ | ⟨he, _⟩ <;> simp [he]
  dsimp only [adaptiveTreeCost]
  apply add_nonneg
  · rw [honest_fold_eq_integral Q hθ σ _ 1 (fun h ↦ (hτ h).2)]
    exact integral_nonneg fun ω ↦ (hτ (ω n).1).1
  · apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    apply le_trans _ (finite_honest_le_ceiling Q σ i _ (fun h ↦ leaf.ceiling h i) n _)
    have hle (h : G.History) : leaf.value h i ≤ leaf.ceiling h i := by
      rcases leaf.valid h with ⟨⟨_, u⟩, d⟩ | ⟨_, C, _, hz⟩
      · rw [u, d]
      · exact (regionalMenu_subset_orderedBox _ _ _ _ hz i).2.1
    have hfold (j : ℕ) (h : G.History) :
        truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.value h i) (honestBellman Q σ) j h ≤
          truncatedAccount (fun _ ↦ False) (fun h ↦ leaf.ceiling h i) (honestBellman Q σ) j h := by
      induction j generalizing h with
      | zero => exact hle _
      | succ j ih =>
        simp only [truncatedAccount, ite_false]
        exact honestBellman_mono Q σ h ih
    exact hfold n _

open scoped Classical in
/-- At each fixed tolerance, adaptive witnesses yield a finite relaxed tree
of arbitrarily small cost, conditional on common augmented minmax limits. -/
theorem exists_small_adaptive_tree (s : S) (witness : AdaptiveWitnesses G s)
    (hθ₀ : 0 < θ) (hθ : θ < 1/2) (m : I → S → ℝ) (M : ℝ) (hM : G.rewardBound < M)
    (discount : ∀ i, Tendsto (discountSample (tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le)
      (some i)) atTop (𝓝 (m i)))
    (finite : ∀ i, Tendsto (finiteUpper (tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le)
      (some i)) atTop (𝓝 (m i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Q : RelativeRows G θ) (σ : G.Profile) (leaf : TerminalAssignment G θ.toReal M m) (n : ℕ),
      0 ≤ adaptiveTreeCost Q σ leaf n s ∧ adaptiveTreeCost Q σ leaf n s < ε := by
  classical
  let c : ℝ := (Fintype.card I : ℝ)
  let R := G.rewardBound
  let K := 1 + c * (7 + 2 * R)
  have hR : 0 ≤ R := G.rewardBound_nonneg
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hK : 0 < K := by dsimp [K]; positivity
  let e := min ((M - R) / 4) (ε / (2 * K))
  have he : 0 < e := lt_min (by dsimp [R]; linarith) (div_pos hε (by positivity))
  have wide : R + 2*e < M := by
    have h := min_le_left ((M - R) / 4) (ε / (2 * K))
    have hM' : R < M := hM
    change e ≤ _ at h
    linarith only [h, hM']
  have hk : e * K ≤ ε / 2 := by
    have h : e ≤ ε / (2 * K) := min_le_right _ _
    have h' := (le_div_iff₀ (show 0 < 2*K by positivity)).1 h
    nlinarith only [h']
  let ht : θ < 1 := hθ.trans (by norm_num)
  obtain ⟨Q, σ, hw⟩ := witness θ hθ₀ hθ e he
  choose H hH hplay using hw
  have time : Tendsto H atTop atTop := tendsto_atTop_mono hH tendsto_id
  obtain ⟨L⟩ := exists_continuationLimits Q ht σ H
  have hf := continuation_reply_ge_augmented_limit Q ht σ L time m finite
  have hb (i : I) (t : S) : |m i t| ≤ R := augmented_limit_abs_le ht i (m i) (discount i) t
  obtain ⟨leaf, n, hq, low, high, value⟩ :=
    exists_terminal_assignment Q ht σ L time s m hf discount hb M e e he he wide
  have cost := ContinuationLimits.stopping_cost_le Q σ ht L time m discount (fun _ ↦ False) leaf.value leaf.ceiling
    leaf.timeout n (Game.History.initial s) e (3*e) (2*R)
    (fun i ↦ ContinuationLimits.root_regret Q ht σ L s e hplay i) low high value
  refine ⟨Q, σ, leaf, n, adaptiveTreeCost_nonneg Q ht σ leaf n s, ?_⟩
  let q := truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) n
    (Game.History.initial s)
  change adaptiveTreeCost Q σ leaf n s ≤ q + c * (e + 2 * (3*e) + 2*R*q) at cost
  refine cost.trans_lt ?_
  calc
    _ ≤ e + c * (e + 2 * (3*e) + 2*R*e) := by
      apply add_le_add hq.le
      apply mul_le_mul_of_nonneg_left _ hc
      linarith only [mul_le_mul_of_nonneg_left hq.le (show 0 ≤ 2*R by positivity)]
    _ = e * K := by dsimp [K]; ring
    _ < ε := hk.trans_lt (half_lt_self hε)

#print axioms augmented_limit_abs_le
#print axioms continuation_reply_ge_augmented_limit
#print axioms exists_small_adaptive_tree

end

end DeterministicGame.RegionalOccupation
