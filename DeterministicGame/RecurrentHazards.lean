module

public import DeterministicGame.AdaptivePreAction

/-! # Crossing hazards on the recurrent physical states -/

@[expose] public section

open StochasticGame MeasureTheory Filter Set
open scoped ENNReal

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype S]
variable {θ : ℝ≥0∞}

open scoped Classical in
/-- The physical states visited infinitely often by a turn path. -/
def recurrentStates (ω : ℕ → G.Turn) : Finset S :=
  Finset.univ.filter fun t ↦ ∃ᶠ n in atTop, (ω n).1.current = t

theorem mem_recurrentStates (ω : ℕ → G.Turn) (t : S) :
    t ∈ recurrentStates ω ↔ ∃ᶠ n in atTop, (ω n).1.current = t := by
  classical
  simp [recurrentStates]

theorem eventually_mem_recurrentStates (ω : ℕ → G.Turn) :
    ∀ᶠ n in atTop, (ω n).1.current ∈ recurrentStates ω := by
  have h (t : S) : ∀ᶠ n in atTop, (ω n).1.current = t → t ∈ recurrentStates ω := by
    by_cases ht : t ∈ recurrentStates ω
    · exact Eventually.of_forall (fun _ _ ↦ ht)
    · have hn := mt (mem_recurrentStates ω t).mpr ht
      exact (show ∀ᶠ n in atTop, (ω n).1.current ≠ t from not_frequently.mp hn).mono
        (fun _ hne he ↦ (hne he).elim)
  filter_upwards [eventually_all.mpr h] with n hn
  exact hn _ rfl

open scoped Classical in
private theorem recurrent_cut_frequently (ω : ℕ → G.Turn) (A : Finset S)
    (ha : A.Nonempty) (hc : (recurrentStates ω \ A).Nonempty)
    (hA : A ⊆ recurrentStates ω) :
    ∃ᶠ n in atTop, (ω n).1.current ∈ A ∧ (ω (n+1)).1.current ∈ recurrentStates ω \ A := by
  by_contra hn
  have hnone := not_frequently.mp hn
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hnone.and (eventually_mem_recurrentStates ω))
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hc
  obtain ⟨k, hmk, hk⟩ := frequently_atTop.mp ((mem_recurrentStates ω a).mp (hA ha)) m
  have hall (j : ℕ) : (ω (k+j)).1.current ∈ A := by
    induction j with
    | zero => simpa [hk] using ha
    | succ j ih =>
      have hj : m ≤ k+j := hmk.trans (Nat.le_add_right _ _)
      have hs : m ≤ k+j+1 := hj.trans (Nat.le_succ _)
      have hn := (hm (k+j) hj).1
      have hC := (hm (k+j+1) hs).2
      by_contra hna
      exact hn ⟨ih, Finset.mem_sdiff.mpr ⟨hC, hna⟩⟩
  obtain ⟨n, hkn, hn⟩ := frequently_atTop.mp
    ((mem_recurrentStates ω b).mp (Finset.mem_sdiff.mp hb).1) k
  have hh := hall (n-k)
  rw [Nat.add_sub_of_le hkn, hn] at hh
  exact (Finset.mem_sdiff.mp hb).2 hh

variable [Fintype I]

open scoped Classical in
/-- Pre-action probability of crossing from `A` into `B` at a turn path. -/
def stateCutHazard (Q : RelativeRows G θ) (σ : G.Profile) (ω : ℕ → G.Turn)
    (A B : Finset S) (n : ℕ) : ℝ :=
  if (ω n).1.current ∈ A then ∑ t ∈ B, ∑ a,
    (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal else 0

omit [Fintype S] in
theorem stateCutHazard_nonneg (Q : RelativeRows G θ) (σ : G.Profile) (ω : ℕ → G.Turn)
    (A B : Finset S) (n : ℕ) : 0 ≤ Q.stateCutHazard σ ω A B n := by
  classical
  unfold stateCutHazard
  split
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact le_rfl

open scoped Classical in
/-- Under the original path law, outward hazard from the recurrent set is
summable and every nontrivial internal cut has divergent cumulative hazard. -/
theorem ae_recurrent_hazards (Q : RelativeRows G θ) (hθ : θ < 1)
    (σ : G.Profile) (h : G.History) :
    ∀ᵐ ω ∂Q.lawFrom hθ h σ,
      let C := recurrentStates ω
      Summable (Q.stateCutHazard σ ω C (Finset.univ \ C)) ∧
      ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Q.stateCutHazard σ ω A (C \ A) n)
          atTop atTop := by
  classical
  have hcut (A B : Finset S) : ∀ᵐ ω ∂Q.lawFrom hθ h σ,
      (∃ᶠ n in atTop, (ω n).1.current ∈ A ∧ (ω (n+1)).1.current ∈ B) ↔
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Q.stateCutHazard σ ω A B n) atTop atTop := by
    filter_upwards [Q.ae_state_cut_iff_hazard hθ σ h A B] with ω hω
    simpa only [stateCutHazard, mem_ofPred_eq] using mem_limsup_iff_frequently_mem.symm.trans hω
  filter_upwards [ae_all_iff.mpr fun A ↦ ae_all_iff.mpr (hcut A)] with ω hw
  dsimp only
  constructor
  · apply (summable_iff_not_tendsto_nat_atTop_of_nonneg (Q.stateCutHazard_nonneg σ ω _ _)).2
    intro hd
    have hf := (hw _ _).2 hd
    obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_mem_recurrentStates ω)
    obtain ⟨n, hn, hc⟩ := frequently_atTop.mp hf m
    exact (Finset.mem_sdiff.mp hc.2).2 (hm (n+1) (hn.trans (Nat.le_succ n)))
  · intro A ha hc hA
    exact (hw A _).1 (recurrent_cut_frequently ω A ha hc hA)

#print axioms ae_recurrent_hazards

private theorem frequently_small_leakage_ratio (leak cut : ℕ → ℝ)
    (hl₀ : ∀ n, 0 ≤ leak n) (hc₀ : ∀ n, 0 ≤ cut n)
    (hl : Summable leak) (hc : ¬ Summable cut) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, 0 < cut n ∧ leak n / cut n < ε := by
  by_contra h
  apply hc
  obtain ⟨m, hm⟩ := eventually_atTop.mp (not_frequently.mp h)
  apply (summable_nat_add_iff m).1
  refine Summable.of_nonneg_of_le (fun n ↦ hc₀ (n+m)) ?_
    (((summable_nat_add_iff m).2 hl).div_const ε)
  intro n
  have hn : ¬ (0 < cut (n+m) ∧ leak (n+m) / cut (n+m) < ε) :=
    hm (n+m) (Nat.le_add_left _ _)
  by_cases hp : 0 < cut (n+m)
  · have hh := (le_div_iff₀ hp).1 (le_of_not_gt fun hlt ↦ hn ⟨hp, hlt⟩)
    exact (le_div_iff₀ hε).2 (by simpa only [mul_comm] using hh)
  · rw [le_antisymm (le_of_not_gt hp) (hc₀ (n+m))]
    exact div_nonneg (hl₀ (n+m)) hε.le

open scoped Classical in
/-- Every positive-slack ratio test is met at arbitrarily late dates with
positive conditional crossing probability. -/
theorem ae_frequently_small_recurrent_leakage_ratio
    (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile) (h : G.History) :
    ∀ᵐ ω ∂Q.lawFrom hθ h σ,
      let C := recurrentStates ω
      ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
        ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, 0 < Q.stateCutHazard σ ω A (C \ A) n ∧
          Q.stateCutHazard σ ω C (Finset.univ \ C) n /
            Q.stateCutHazard σ ω A (C \ A) n < ε := by
  filter_upwards [Q.ae_recurrent_hazards hθ σ h] with ω hω
  dsimp only
  intro A ha hb hA ε hε
  refine frequently_small_leakage_ratio _ _ (Q.stateCutHazard_nonneg σ ω _ _)
    (Q.stateCutHazard_nonneg σ ω _ _) hω.1 ?_ ε hε
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (Q.stateCutHazard_nonneg σ ω _ _)).2 (hω.2 A ha hb hA)

#print axioms ae_frequently_small_recurrent_leakage_ratio

end

end DeterministicGame.RelativeRows
