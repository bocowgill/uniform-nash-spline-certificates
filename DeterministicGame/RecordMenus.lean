module

public import DeterministicGame.RegionalMenus

/-! # Regional menu selection from the current public accounts -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

omit [Fintype I] in
theorem measurable_recurrentStates : Measurable
    (RelativeRows.recurrentStates : (ℕ → G.Turn) → Finset S) := by
  classical
  apply measurable_finset_iff.2
  intro t
  apply measurableSet_setOfPred.1
  have he : {ω : ℕ → G.Turn | t ∈ RelativeRows.recurrentStates ω} =
      ⋂ k : ℕ, ⋃ n : ℕ, ⋃ _ : k ≤ n, {ω : ℕ → G.Turn | (ω n).1.current = t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, RelativeRows.mem_recurrentStates,
      frequently_atTop, exists_prop]
  rw [he]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun (_ : k ≤ n) ↦ by
      change MeasurableSet ((fun f : ℕ → G.Turn ↦ f n) ⁻¹' {y | y.1.current = t})
      exact (measurable_pi_apply n) (by trivial)

/-- Countably many bin labels suffice to cover the possible bounded limits. -/
abbrev BinLabel (I S : Type) := Finset S × ((I → ℚ) × (I → ℚ))

def limitCell (U D : (ℕ → G.Turn) → I → ℝ) (η : ℝ) (j : BinLabel I S) :
    Set (ℕ → G.Turn) :=
  {ω | RelativeRows.recurrentStates ω = j.1 ∧
    ∀ i, |U ω i - (j.2.1 i : ℝ)| ≤ η ∧ |D ω i - (j.2.2 i : ℝ)| ≤ η}

theorem measurable_limitCell (U D : (ℕ → G.Turn) → I → ℝ) (η : ℝ)
    (j : BinLabel I S) (hU : ∀ i, Measurable (fun ω ↦ U ω i))
    (hD : ∀ i, Measurable (fun ω ↦ D ω i)) :
    MeasurableSet (limitCell U D η j) := by
  classical
  unfold limitCell
  refine ((measurable_recurrentStates (G := G)) (measurableSet_singleton j.1)).inter ?_
  have h : {ω | ∀ i, |U ω i - (j.2.1 i : ℝ)| ≤ η ∧ |D ω i - (j.2.2 i : ℝ)| ≤ η} =
      ⋂ i, {ω | |U ω i - (j.2.1 i : ℝ)| ≤ η} ∩ {ω | |D ω i - (j.2.2 i : ℝ)| ≤ η} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
  change MeasurableSet {ω | ∀ i, |U ω i - (j.2.1 i : ℝ)| ≤ η ∧ |D ω i - (j.2.2 i : ℝ)| ≤ η}
  rw [h]
  apply MeasurableSet.iInter
  intro i
  simp only [← Real.norm_eq_abs]
  exact (measurableSet_le (f := fun ω ↦ ‖U ω i - (j.2.1 i : ℝ)‖)
    ((hU i).sub measurable_const).norm measurable_const).inter
    (measurableSet_le (f := fun ω ↦ ‖D ω i - (j.2.2 i : ℝ)‖)
      ((hD i).sub measurable_const).norm measurable_const)

private theorem abs_le_of_account_limit {f : ℕ → ℝ} {x M : ℝ}
    (h : Tendsto f atTop (𝓝 x)) (bound : ∀ n, |f n| ≤ M) : |x| ≤ M :=
  le_of_tendsto' h.abs bound

private theorem ae_not_null_bin (μ : Measure (ℕ → G.Turn)) (U D : (ℕ → G.Turn) → I → ℝ)
    (η : ℝ) : ∀ᵐ ω ∂μ, ∀ j : BinLabel I S, ω ∈ limitCell U D η j → μ (limitCell U D η j) ≠ 0 := by
  classical
  apply ae_all_iff.2
  intro j
  by_cases h : μ (limitCell U D η j) = 0
  · filter_upwards [(measure_eq_zero_iff_ae_notMem.1 h : ∀ᵐ ω ∂μ, ω ∉ limitCell U D η j)] with ω hω
    exact fun hmem ↦ (hω hmem).elim
  · exact ae_of_all _ fun _ _ ↦ h

open scoped Classical in
/-- A positive bin supplies a menu option. The honest payoff is the
conditional mean in that bin and the reply cap is its upper edge. -/
theorem bin_mem_regionalMenu {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (U D : (ℕ → G.Turn) → I → ℝ) (hm : ∀ i,
      Measurable (fun ω ↦ U ω i) ∧ Measurable (fun ω ↦ D ω i))
    (lim : ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      ∀ i, Tendsto (fun n ↦ L.honest (ω n).1 i) atTop (𝓝 (U ω i)) ∧
        Tendsto (fun n ↦ L.reply (ω n).1 i) atTop (𝓝 (D ω i)) ∧ U ω i ≤ D ω i)
    (M η : ℝ) (hM : G.rewardBound ≤ M) (j : BinLabel I S)
    (up : ∀ i, (j.2.2 i : ℝ) + η < M)
    (mass : Q.lawFrom hθ (Game.History.initial s) σ (limitCell U D η j) ≠ 0) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    let b (i : I) := ∫ ω, U ω i ∂cond μ (limitCell U D η j)
    let d (i : I) := (j.2.2 i : ℝ) + η
    (b,d) ∈ regionalMenu G θ.toReal M j.1 m ∧
      ∀ i, |b i - (j.2.1 i : ℝ)| ≤ η := by
  classical
  intro μ b d
  let E := limitCell U D η j
  let ν := cond μ E
  have hE : MeasurableSet E := measurable_limitCell U D η j
    (fun i ↦ (hm i).1) (fun i ↦ (hm i).2)
  let _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure mass
  have hcell : ∀ᵐ ω ∂μ.restrict E, RelativeRows.recurrentStates ω = j.1 ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ L.reply (ω n).1 i) atTop (𝓝 c) := by
    filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae (s := E) lim] with ω hω hl
    refine ⟨hω.1, fun i ↦ ⟨D ω i, ?_, (hl i).2.1⟩⟩
    have hdi := (abs_le.mp (hω.2 i).2).2
    dsimp [d]
    linarith
  have hB (i : I) : ∀ᵐ ω ∂ν, |U ω i| ≤ G.rewardBound := by
    apply cond_absolutelyContinuous.ae_le
    filter_upwards [lim] with ω hl
    exact abs_le_of_account_limit (hl i).1 (fun n ↦ L.honest_bound (ω n).1 i)
  have hUi (i : I) : Integrable (fun ω ↦ U ω i) ν :=
    Integrable.of_bound (hm i).1.aestronglyMeasurable G.rewardBound
      (by simpa only [Real.norm_eq_abs] using hB i)
  have lo (i : I) : -M ≤ b i := by
    have he := integral_mono_ae (integrable_const (μ := ν) (-M)) (hUi i)
      (show (fun _ ↦ -M) ≤ᵐ[ν] (fun ω ↦ U ω i) from by
        filter_upwards [hB i] with ω hω
        exact (neg_le_neg hM).trans (abs_le.mp hω).1)
    simpa [b, ν] using he
  have bd (i : I) : b i ≤ d i := by
    have he := integral_mono_ae (hUi i) (integrable_const (μ := ν) (d i))
      (show (fun ω ↦ U ω i) ≤ᵐ[ν] (fun _ ↦ d i) from by
        filter_upwards [ae_cond_mem hE, cond_absolutelyContinuous.ae_le lim] with ω hω hl
        have hdi := (abs_le.mp (hω.2 i).2).2
        change U ω i ≤ (j.2.2 i : ℝ) + η
        have hu := (hl i).2.2
        linarith)
    simpa [b, ν] using he
  have hnear (i : I) : |b i - (j.2.1 i : ℝ)| ≤ η := by
    have lo := integral_mono_ae (integrable_const (μ := ν) ((j.2.1 i : ℝ) - η)) (hUi i)
      (show (fun _ ↦ (j.2.1 i : ℝ) - η) ≤ᵐ[ν] (fun ω ↦ U ω i) from by
        filter_upwards [ae_cond_mem (μ := μ) hE] with ω hω
        have he := (abs_le.mp (hω.2 i).1).1
        linarith)
    have hi := integral_mono_ae (hUi i) (integrable_const (μ := ν) ((j.2.1 i : ℝ) + η))
      (show (fun ω ↦ U ω i) ≤ᵐ[ν] (fun _ ↦ (j.2.1 i : ℝ) + η) from by
        filter_upwards [ae_cond_mem (μ := μ) hE] with ω hω
        have he := (abs_le.mp (hω.2 i).1).2
        linarith)
    have hlo : (j.2.1 i : ℝ) - η ≤ b i := by simpa [b, ν] using lo
    have hhi : b i ≤ (j.2.1 i : ℝ) + η := by simpa [b, ν] using hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have modes := cell_hasBalancedModes Q hθ σ L time m floor s j.1 d E hE U
    (fun i ↦ (hm i).1) (fun i ↦ lim.mono (fun ω hω ↦ (hω i).1)) hcell mass
  have cross := cell_hasClosedCrossings Q hθ σ L time m floor (Game.History.initial s)
    j.1 d E hcell mass
  exact ⟨mem_regionalMenu_of_balanced_crossing _ M j.1 m b d lo bd up modes cross, hnear⟩

#print axioms bin_mem_regionalMenu


/-- A history is good if a menu option at its current state is close to its
honest account and has a cap at most its reply account plus the tolerance. -/
def recordHasMenu {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H)
    (m : I → S → ℝ) (M e : ℝ) (h : G.History) : Prop :=
  ∃ C : Finset S, h.current ∈ C ∧ ∃ z ∈ regionalMenu G θ.toReal M C m,
    ∀ i, |L.honest h i - z.1 i| ≤ e ∧ z.2 i ≤ L.reply h i + e

open scoped Classical in
/-- Account convergence itself yields a good menu option at every late
public record on almost every path. The menu test uses only that record. -/
theorem ae_eventually_record_hasMenu {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (M η : ℝ) (hη : 0 < η) (hM : G.rewardBound + 2*η < M) :
    ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      ∀ᶠ n in atTop, recordHasMenu Q hθ σ L m M (3*η) (ω n).1 := by
  classical
  let μ := Q.lawFrom hθ (Game.History.initial s) σ
  obtain ⟨U, D, hm, lim⟩ := Q.honest_reply_accounts_converge hθ σ L time (Game.History.initial s)
  filter_upwards [lim, ae_not_null_bin μ U D η] with ω hl hmass
  have rational (x : ℝ) : ∃ q : ℚ, |x - (q : ℝ)| ≤ η := by
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show x - η < x by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose u hu using fun i ↦ rational (U ω i)
  choose d hd using fun i ↦ rational (D ω i)
  let j : BinLabel I S := (RelativeRows.recurrentStates ω, u,d)
  have hω : ω ∈ limitCell U D η j := ⟨rfl, fun i ↦ ⟨hu i, hd i⟩⟩
  have hcap (i : I) : (j.2.2 i : ℝ) + η < M := by
    have hh := (abs_le.mp (abs_le_of_account_limit (hl i).2.1
      (fun n ↦ L.reply_bound (ω n).1 i))).2
    have hdi := (abs_le.mp (hd i)).1
    change (d i : ℝ) + η < M
    linarith
  let b (i : I) := ∫ y, U y i ∂cond μ (limitCell U D η j)
  let v (i : I) := (d i : ℝ) + η
  have hb := bin_mem_regionalMenu Q hθ σ L time s m floor U D hm lim M η
    (by linarith : G.rewardBound ≤ M) j hcap (hmass j hω)
  have ha (i : I) : ∀ᶠ n in atTop,
      |L.honest (ω n).1 i - U ω i| < η ∧ |L.reply (ω n).1 i - D ω i| < η := by
    have hu' := Metric.tendsto_nhds.1 (hl i).1 η hη
    have hd' := Metric.tendsto_nhds.1 (hl i).2.1 η hη
    simpa only [Real.dist_eq] using hu'.and hd'
  filter_upwards [eventually_all.2 ha, RelativeRows.eventually_mem_recurrentStates ω] with n hn hc
  refine ⟨j.1,hc,⟨b,v⟩,hb.1,fun i ↦ ⟨?_, ?_⟩⟩
  · have h₁ := (hn i).1.le
    have h₂ := hu i
    have h₃ : |b i - (u i : ℝ)| ≤ η := hb.2 i
    rw [abs_le] at *
    constructor <;> linarith
  · have h₁ := (abs_lt.mp (hn i).2).1
    have h₂ := (abs_le.mp (hd i)).1
    change (d i : ℝ) + η ≤ L.reply (ω n).1 i + 3*η
    linarith

open scoped Classical in
/-- With a common date fixed, failure of the public menu test has honest
probability tending to zero as the date grows. -/
theorem tendsto_record_hasMenu_failure {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop) (s : S)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (M η : ℝ) (hη : 0 < η) (hM : G.rewardBound + 2*η < M) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    Tendsto (fun n ↦ μ.real {ω | ¬recordHasMenu Q hθ σ L m M (3*η) (ω n).1})
      atTop (𝓝 0) := by
  intro μ
  let B (n : ℕ) : Set (ℕ → G.Turn) := {ω | ¬recordHasMenu Q hθ σ L m M (3*η) (ω n).1}
  let f (n : ℕ) := (B n).indicator (1 : (ℕ → G.Turn) → ℝ)
  have hB (n : ℕ) : MeasurableSet (B n) :=
    ((measurable_of_countable (fun x : G.Turn ↦ x.1)).comp (measurable_pi_apply n))
      (show MeasurableSet {h : G.History | ¬recordHasMenu Q hθ σ L m M (3*η) h} by trivial)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (measurable_const.indicator (hB n)).aestronglyMeasurable
  have habs (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ 1 := by
    apply ae_of_all
    intro ω
    by_cases he : ω ∈ B n <;> simp [f, he]
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := by
    filter_upwards [ae_eventually_record_hasMenu Q hθ σ L time s m floor M η hη hM] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    exact (Set.indicator_of_notMem (show ω ∉ B n from fun he ↦ he hn) _).symm
  convert tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) hf (integrable_const 1) habs hlim using 1
  · funext n
    exact (integral_indicator_one (hB n)).symm
  · rw [integral_zero]

#print axioms ae_eventually_record_hasMenu
#print axioms tendsto_record_hasMenu_failure

end

end DeterministicGame.RegionalOccupation
