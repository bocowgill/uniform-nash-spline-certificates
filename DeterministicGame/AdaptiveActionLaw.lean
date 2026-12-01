module

public import DeterministicGame.AdaptiveConditionalRows

/-! # Decomposing an observed turn into its history and independent actions -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

/-- The current joint action is drawn from the actual independent product
at the recorded pre-action history. -/
def actionKernel : Kernel G.History G.Turn where
  toFun h := (G.initialTurn h σ).toMeasure
  measurable' := measurable_of_countable _

instance actionKernel_markov : IsMarkovKernel (actionKernel σ) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (G.initialTurn h σ).toMeasure
    infer_instance

/-- Sample just the next pre-action history, before the new product draw. -/
def nextHistory (x : G.Turn) : PMF G.History :=
  (Q.row x.1 x.2).bindOnSupport fun t ht ↦ PMF.pure
    (x.1.extend x.2 t (fun hn ↦ ((PMF.mem_support_iff _ _).mp ht)
      ((Q.row_eq_zero_iff hθ _ _ _).2 hn)))

def nextHistoryKernel : Kernel G.Turn G.History where
  toFun x := (Q.nextHistory hθ x).toMeasure
  measurable' := measurable_of_countable _

instance nextHistoryKernel_markov : IsMarkovKernel (Q.nextHistoryKernel hθ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (Q.nextHistory hθ x).toMeasure
    infer_instance

omit [Fintype S] in
private theorem nextTurn_bind (x : G.Turn) :
    Q.nextTurn hθ σ x = (Q.nextHistory hθ x).bind (fun h ↦ G.initialTurn h σ) := by
  rw [← PMF.bindOnSupport_eq_bind, nextHistory, PMF.bindOnSupport_bindOnSupport]
  unfold nextTurn
  congr 1
  funext t ht
  rw [PMF.bindOnSupport_eq_bind, PMF.pure_bind]

theorem nextKernel_comp_history :
    Q.nextKernel hθ σ = actionKernel σ ∘ₖ Q.nextHistoryKernel hθ := by
  apply Kernel.ext
  intro x
  ext W hW
  rw [Kernel.comp_apply' _ _ _ hW, lintegral_countable' _]
  change (Q.nextTurn hθ σ x).toMeasure W = ∑' h,
    (G.initialTurn h σ).toMeasure W * (Q.nextHistory hθ x).toMeasure {h}
  rw [nextTurn_bind, PMF.toMeasure_bind_apply _ _ _ hW]
  apply tsum_congr
  intro h
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton h), mul_comm]

private theorem actionKernel_map_history :
    (actionKernel σ).map (fun x : G.Turn ↦ x.1) = Kernel.id := by
  apply Kernel.ext
  intro h
  rw [Kernel.map_apply _ (measurable_of_countable _), Kernel.id_apply]
  change (G.initialTurn h σ).toMeasure.map (fun x : G.Turn ↦ x.1) = Measure.dirac h
  rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
  simp only [Game.initialTurn, PMF.map_comp]
  change ((G.jointPMF σ h).map (Function.const _ h)).toMeasure = Measure.dirac h
  rw [PMF.map_const, PMF.toMeasure_pure]

/-- At every date the actual turn marginal factors as the law of the
pre-action history followed by the independent simultaneous moves there. -/
theorem marginal_comp_action (h : G.History) (n : ℕ) :
    Q.marginal hθ σ h n =
      actionKernel σ ∘ₘ (Q.lawFrom hθ h σ).map (fun ω ↦ (ω n).1) := by
  let μ := Q.lawFrom hθ h σ
  have hf : Measurable (fun x : G.Turn ↦ x.1) := measurable_of_countable _
  have hmap : (Q.marginal hθ σ h n).map (fun x ↦ x.1) = μ.map (fun ω ↦ (ω n).1) := by
    have hn : Measurable (fun ω : ℕ → G.Turn ↦ ω n) := measurable_pi_apply n
    exact Measure.map_map hf hn
  rw [← hmap]
  suffices hex : ∃ ν : Measure G.History, Q.marginal hθ σ h n = actionKernel σ ∘ₘ ν by
    obtain ⟨ν, hν⟩ := hex
    rw [hν, Measure.map_comp ν (actionKernel σ) hf, actionKernel_map_history,
      Measure.id_comp]
  cases n with
  | zero =>
    refine ⟨Measure.dirac h, ?_⟩
    rw [Q.marginal_zero hθ σ h, Measure.dirac_bind (actionKernel σ).measurable]
    rfl
  | succ n =>
    exact ⟨Q.nextHistoryKernel hθ ∘ₘ Q.marginal hθ σ h n, by
      rw [Q.marginal_succ hθ σ h n, Q.nextKernel_comp_history hθ σ, Measure.comp_assoc]⟩

/-- The information conveyed by the recorded history before current actions. -/
abbrev recordedHistoryInfo (G : Game I S) (n : ℕ) : MeasurableSpace (ℕ → G.Turn) :=
  MeasurableSpace.comap (fun ω ↦ (ω n).1) inferInstance

theorem recordedHistoryInfo_le_turn (n : ℕ) :
    recordedHistoryInfo G n ≤ Filtration.piLE n := by
  rw [recordedHistoryInfo, Filtration.piLE_eq_comap_frestrictLe]
  intro s hs
  obtain ⟨A, hA, rfl⟩ := hs
  let t : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let ev (x : Finset.Iic n → G.Turn) := (x t).1
  have hev : Measurable ev := (measurable_of_countable (fun y : G.Turn ↦ y.1)).comp
    (measurable_pi_apply t)
  exact ⟨ev ⁻¹' A, hev hA, rfl⟩

/-- Drawing the independent current actions leaves the input record fixed. -/
theorem actionKernel_ae_history (k : G.History) :
    ∀ᵐ y ∂actionKernel σ k, y.1 = k := by
  have hf : Measurable (fun y : G.Turn ↦ y.1) := measurable_of_countable _
  have hmap : (actionKernel σ k).map (fun y : G.Turn ↦ y.1) = Measure.dirac k := by
    have h := congrArg (fun κ : Kernel G.History G.History ↦ κ k) (actionKernel_map_history σ)
    rwa [Kernel.map_apply _ hf, Kernel.id_apply] at h
  apply (ae_map_iff hf.aemeasurable (MeasurableSet.singleton k)).mp
  rw [hmap, ae_dirac_iff (MeasurableSet.singleton k)]
  rfl

/-- Conditioning on the recorded history averages any bounded current-turn
observable under the legal independent action law at that history. -/
theorem condExp_turn_given_record (h : G.History) (n : ℕ) (f : G.Turn → ℝ)
    (R : ℝ) (bound : ∀ y, ‖f y‖ ≤ R) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ f (ω n)) | recordedHistoryInfo G n] =ᵐ[μ]
      fun ω ↦ ∫ y, f y ∂actionKernel σ (ω n).1 := by
  intro μ
  let turn (ω : ℕ → G.Turn) := ω n
  let record (ω : ℕ → G.Turn) := (ω n).1
  let κ := actionKernel σ
  let g (k : G.History) := ∫ y, f y ∂κ k
  have ht : Measurable turn := measurable_pi_apply _
  have hfst : Measurable (fun y : G.Turn ↦ y.1) := measurable_of_countable _
  have hr : Measurable record := hfst.comp ht
  have hr' : @Measurable _ _ (recordedHistoryInfo G n) _ record :=
    fun A hA ↦ ⟨A, hA, rfl⟩
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  have hgbd (k : G.History) : ‖g k‖ ≤ R := by
    have hh := norm_integral_le_of_norm_le_const (ae_of_all (κ k) bound)
    rw [probReal_univ, mul_one] at hh
    exact hh
  have hfi : Integrable (f ∘ turn) μ :=
    Integrable.of_bound (hf.comp ht).aestronglyMeasurable _ (ae_of_all _ (fun x ↦ bound (turn x)))
  have hgi : Integrable (g ∘ record) μ :=
    Integrable.of_bound (hg.comp hr).aestronglyMeasurable _ (ae_of_all _ (fun x ↦ hgbd (record x)))
  have hsub : recordedHistoryInfo G n ≤ (inferInstance : MeasurableSpace (ℕ → G.Turn)) :=
    (recordedHistoryInfo_le_turn (G := G) n).trans (Filtration.piLE.le n)
  apply (ae_eq_condExp_of_forall_setIntegral_eq hsub hfi
    (fun _ _ _ ↦ hgi.integrableOn) ?_ (hg.comp hr').aestronglyMeasurable).symm
  intro A hA _
  obtain ⟨B, hB, rfl⟩ := hA
  change (∫ x in record ⁻¹' B, g (record x) ∂μ) = ∫ x in record ⁻¹' B, f (turn x) ∂μ
  rw [← setIntegral_map hB hg.aestronglyMeasurable hr.aemeasurable]
  let C : Set G.Turn := (fun y ↦ y.1) ⁻¹' B
  have hC : MeasurableSet C := hfst hB
  change _ = ∫ x in turn ⁻¹' C, f (turn x) ∂μ
  rw [← setIntegral_map hC hf.aestronglyMeasurable ht.aemeasurable]
  change _ = ∫ x in C, f x ∂Q.marginal hθ σ h n
  rw [Q.marginal_comp_action hθ σ h n, ← integral_indicator hC]
  let ν := μ.map record
  change (∫ x in B, g x ∂ν) = ∫ y, C.indicator f y ∂(κ ∘ₘ ν)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hi : Integrable (C.indicator f) (κ ∘ₘ ν) := by
    refine Integrable.of_bound (hf.indicator hC).aestronglyMeasurable R (ae_of_all _ fun y ↦ ?_)
    have hR := (norm_nonneg _).trans (bound y)
    by_cases hy : y ∈ C
    · rw [Set.indicator_of_mem hy]
      exact bound y
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact hR
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · rw [Kernel.const_apply, ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards with k
    by_cases hk : k ∈ B
    · rw [Set.indicator_of_mem hk]
      apply integral_congr_ae
      filter_upwards [actionKernel_ae_history σ k] with y hy
      have hy' : y ∈ C := by change y.1 ∈ B; rwa [hy]
      exact (indicator_of_mem hy' _).symm
    · rw [Set.indicator_of_notMem hk, ← integral_zero]
      apply integral_congr_ae
      filter_upwards [actionKernel_ae_history σ k] with y hy
      have hy' : y ∉ C := by change y.1 ∉ B; rwa [hy]
      exact (indicator_of_notMem hy' _).symm
  · rwa [← Measure.comp_eq_comp_const_apply]

open scoped Classical in
/-- The pre-action conditional successor state law is the average of the
adaptive rows under the independent current action distributions. -/
theorem condExp_next_state_given_record (h : G.History) (n : ℕ) (t : S) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ ({y : G.Turn | y.1.current = t} : Set G.Turn).indicator
      (1 : G.Turn → ℝ) (ω (n+1))) | recordedHistoryInfo G n] =ᵐ[μ]
      fun ω ↦ ∑ a, (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal := by
  intro μ
  let f (y : G.Turn) : ℝ := (Q.row y.1 y.2 t).toReal
  have hf (y : G.Turn) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((Q.row y.1 y.2).coe_le_one t)
  have h₁ := Q.condExp_next_state hθ σ h n t
  have h₂ := Q.condExp_turn_given_record hθ σ h n f 1 hf
  have htower := (condExp_condExp_of_le (μ := μ) (f := fun ω ↦
    ({y : G.Turn | y.1.current = t} : Set G.Turn).indicator
      (1 : G.Turn → ℝ) (ω (n+1))) (recordedHistoryInfo_le_turn (G := G) n)
    (Filtration.piLE.le n)).symm
  refine htower.trans ((condExp_congr_ae (m := recordedHistoryInfo G n) h₁).trans ?_)
  filter_upwards [h₂] with ω hω
  rw [hω]
  change (∫ y, f y ∂(G.initialTurn (ω n).1 σ).toMeasure) = _
  exact integral_initialTurn σ (ω n).1 f

/-- A coherent pair records the current joint move and its feasible
successor before the next move is drawn. -/
def CoherentTurn (x y : G.Turn) : Prop :=
  ∃ (t : S) (ht : G.transition x.1.current x.2 t ≠ 0), y.1 = x.1.extend x.2 t ht

omit [Fintype S] in
private theorem nextTurn_coherent (x y : G.Turn) (hy : y ∈ (Q.nextTurn hθ σ x).support) :
    CoherentTurn x y := by
  rw [nextTurn, PMF.mem_support_bindOnSupport_iff] at hy
  obtain ⟨t, ht, hy⟩ := hy
  rw [Game.initialTurn, PMF.mem_support_map_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy
  exact ⟨t, fun hp ↦ (PMF.mem_support_iff _ _).mp ht ((Q.row_eq_zero_iff hθ _ _ _).2 hp), rfl⟩

/-- Almost all paths generated by the adaptive law have coherent successive
history records at every date. -/
theorem ae_coherent_turns (h : G.History) :
    ∀ᵐ ω ∂Q.lawFrom hθ h σ, ∀ n : ℕ, CoherentTurn (ω n) (ω (n+1)) := by
  apply ae_all_iff.2
  intro n
  let μ := Q.lawFrom hθ h σ
  let π := Preorder.frestrictLe (π := fun _ : ℕ ↦ G.Turn) n
  let j : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let κ := Q.turnKernel hθ σ n
  let T : Set ((Finset.Iic n → G.Turn) × G.Turn) :=
    {z | ¬ CoherentTurn (z.1 j) z.2}
  have hm : MeasurableSet T := T.to_countable.measurableSet
  have hpair : μ.map π ⊗ₘ κ = μ.map (fun x ↦ (π x, x (n+1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ G.Turn) (κ := Q.turnKernel hθ σ)
      (μ₀ := (G.initialTurn h σ).toMeasure) (a := n)
  have hπ : Measurable π := by dsimp [π]; fun_prop
  change μ ((fun x ↦ (π x, x (n+1))) ⁻¹' T) = 0
  rw [← Measure.map_apply (hπ.prodMk (measurable_pi_apply _)) hm, ← hpair,
    Measure.compProd_apply hm]
  have hf (z : Finset.Iic n → G.Turn) : κ z (Prod.mk z ⁻¹' T) = 0 := by
    change (Q.nextTurn hθ σ (z j)).toMeasure (Prod.mk z ⁻¹' T) = 0
    apply (PMF.toMeasure_apply_eq_zero_iff _ (by trivial)).2
    refine Set.disjoint_left.2 fun y hy ht ↦ ?_
    exact ht (nextTurn_coherent Q hθ σ (z j) y hy)
  simp only [hf, lintegral_zero]

#print axioms marginal_comp_action
#print axioms condExp_turn_given_record
#print axioms condExp_next_state_given_record
#print axioms ae_coherent_turns

end

end DeterministicGame.RelativeRows
