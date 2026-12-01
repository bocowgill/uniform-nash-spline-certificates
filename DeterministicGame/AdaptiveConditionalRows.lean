module

public import DeterministicGame.AdaptiveEvaluation
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! # Conditional successor laws along the adaptive trajectory -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

omit [Fintype S] in
open scoped Classical in
private theorem initialTurn_state_event (h : G.History) (t : S) :
    (G.initialTurn h σ).toMeasure {y | y.1.current = t} = if h.current = t then 1 else 0 := by
  classical
  let : MeasurableSpace (G.JointAction h.current) := ⊤
  unfold Game.initialTurn
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _) (by trivial)]
  split_ifs with ht
  · have hset : (fun a : G.JointAction h.current ↦ (⟨h, a⟩ : G.Turn)) ⁻¹'
        {y | y.1.current = t} = Set.univ := by ext a; simp [ht]
    rw [hset, measure_univ]
  · have hset : (fun a : G.JointAction h.current ↦ (⟨h, a⟩ : G.Turn)) ⁻¹'
        {y | y.1.current = t} = ∅ := by ext a; simp [ht]
    rw [hset, measure_empty]

/-- Under the adaptive turn kernel the physical next state has precisely
the row associated with the current public history and joint action. -/
theorem nextKernel_state_event (x : G.Turn) (t : S) :
    Q.nextKernel hθ σ x {y | y.1.current = t} = Q.row x.1 x.2 t := by
  classical
  change (Q.nextTurn hθ σ x).toMeasure {y | y.1.current = t} = _
  rw [nextTurn, PMF.toMeasure_bindOnSupport_apply _ _ (by trivial), tsum_eq_single t]
  · by_cases hzero : Q.row x.1 x.2 t = 0
    · rw [dite_eq_left hzero, mul_zero]
      exact hzero.symm
    · rw [dite_eq_right hzero, initialTurn_state_event σ, Game.History.current_extend,
        ite_eq_left rfl, mul_one]
  · intro u hu
    by_cases hzero : Q.row x.1 x.2 u = 0
    · rw [dite_eq_left hzero, mul_zero]
    · rw [dite_eq_right hzero, initialTurn_state_event σ, Game.History.current_extend,
        ite_eq_right hu, mul_zero]

/-- The conditional probability of a measurable next-turn event equals
the actual adaptive kernel evaluated at the current observed turn. -/
theorem condExp_next_event (h : G.History) (n : ℕ)
    (W : Set G.Turn) (hW : MeasurableSet W) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ W.indicator (1 : G.Turn → ℝ) (ω (n + 1))) | Filtration.piLE n] =ᵐ[μ]
      fun ω ↦ (Q.nextKernel hθ σ (ω n)).real W := by
  intro μ
  let π := Preorder.frestrictLe (π := fun _ : ℕ ↦ G.Turn) n
  let κ := Q.turnKernel hθ σ n
  let f (x : ℕ → G.Turn) : ℝ := W.indicator 1 (x (n + 1))
  let g (x : ℕ → G.Turn) : ℝ := (κ (π x)).real W
  have hπ : Measurable π := by dsimp [π]; fun_prop
  have hπ' : @Measurable _ _ (Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n) _ π := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact fun U hU ↦ ⟨U, hU, rfl⟩
  have hk : Measurable (fun z ↦ κ z W) := κ.measurable_coe hW
  have hg : Measurable fun z ↦ (κ z).real W := hk.ennreal_toReal
  have hgp : @Measurable _ _ (Filtration.piLE (X := fun _ : ℕ ↦ G.Turn) n) _ g := hg.comp hπ'
  have hgr (z : Finset.Iic n → G.Turn) : |(κ z).real W| ≤ 1 := by
    have h₀ : 0 ≤ (κ z).real W := measureReal_nonneg
    rw [abs_of_nonneg h₀, measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
  have hf : Integrable f μ := by
    have hf : Measurable f := (measurable_const.indicator hW).comp (measurable_pi_apply (n+1))
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x (n+1) ∈ W <;> simp [f, hx]
  have hgi : Integrable g μ :=
    Integrable.of_bound (hg.comp hπ).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact hgr (π x))
  have hpair : μ.map π ⊗ₘ κ = μ.map (fun x ↦ (π x, x (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ G.Turn) (κ := Q.turnKernel hθ σ)
      (μ₀ := (G.initialTurn h σ).toMeasure) (a := n)
  have hpair_meas : Measurable (fun x : ℕ → G.Turn ↦ (π x, x (n + 1))) :=
    hπ.prodMk (measurable_pi_apply _)
  have hset (A : Set (Finset.Iic n → G.Turn)) (hA : MeasurableSet A) :
      (∫ x in π ⁻¹' A, g x ∂μ) = ∫ x in π ⁻¹' A, f x ∂μ := by
    let B := {x : ℕ → G.Turn | x (n+1) ∈ W}
    have hB : MeasurableSet B := hW.preimage (measurable_pi_apply _)
    have hf' : f = B.indicator (1 : (ℕ → G.Turn) → ℝ) := by
      funext x
      by_cases hx : x (n+1) ∈ W <;> simp [f, B, hx]
    rw [hf', integral_indicator_one hB]
    have ev_eq : (fun x : ℕ → G.Turn ↦ (π x, x (n+1))) ⁻¹' (A ×ˢ W) = B ∩ π ⁻¹' A := by
      ext x
      exact and_comm
    rw [Measure.real, Measure.restrict_apply hB]
    rw [← ev_eq, ← Measure.map_apply hpair_meas (hA.prod hW), ← hpair,
      Measure.compProd_apply_prod hA hW]
    rw [← setIntegral_map hA hg.aestronglyMeasurable hπ.aemeasurable]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ measureReal_nonneg)
      hg.aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro x
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  change μ[f | Filtration.piLE n] =ᵐ[μ] g
  apply (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le n) hf
    (fun _ _ _ ↦ hgi.integrableOn) ?_ hgp.aestronglyMeasurable).symm
  intro s hs _
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  exact hset A hA

/-- Conditional probabilities of physical state indicators are the
published row coordinates, even though the row adapts to the full history. -/
theorem condExp_next_state (h : G.History) (n : ℕ) (t : S) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ ({y : G.Turn | y.1.current = t} : Set G.Turn).indicator
      (1 : G.Turn → ℝ) (ω (n+1))) | Filtration.piLE n] =ᵐ[μ]
      fun ω ↦ (Q.row (ω n).1 (ω n).2 t).toReal := by
  have htest := Q.condExp_next_event hθ σ h n {y | y.1.current = t} (by trivial)
  filter_upwards [htest] with ω hω
  rw [hω, Measure.real, Q.nextKernel_state_event hθ σ]

open scoped Classical in
/-- The conditional crossing from a set of current turns to a set of
successor turns is the next-turn probability on the current event. -/
theorem condExp_crossing (h : G.History) (n : ℕ)
    (A B : Set G.Turn) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := Q.lawFrom hθ h σ
    let C := {ω : ℕ → G.Turn | ω n ∈ A ∧ ω (n+1) ∈ B}
    μ[C.indicator (1 : (ℕ → G.Turn) → ℝ) | Filtration.piLE n] =ᵐ[μ]
      fun ω ↦ if ω n ∈ A then (Q.nextKernel hθ σ (ω n)).real B else 0 := by
  classical
  intro μ C
  let D := {ω : ℕ → G.Turn | ω n ∈ A}
  let f (ω : ℕ → G.Turn) : ℝ := B.indicator 1 (ω (n+1))
  have hD : MeasurableSet[Filtration.piLE n] D := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact ⟨{z : Finset.Iic n → G.Turn | z ⟨n, Finset.mem_Iic.mpr le_rfl⟩ ∈ A},
      hA.preimage (measurable_pi_apply _), rfl⟩
  have hf : Integrable f μ := by
    have hm : Measurable f :=
      (measurable_const.indicator hB).comp (measurable_pi_apply (n+1))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases he : ω (n+1) ∈ B <;> simp [f, he]
  have hprod : C.indicator (1 : (ℕ → G.Turn) → ℝ) = D.indicator f := by
    funext ω
    by_cases ha : ω n ∈ A <;> by_cases hb : ω (n+1) ∈ B <;>
      simp [C, D, f, ha, hb]
  rw [hprod]
  refine (condExp_indicator hf hD).trans ?_
  filter_upwards [Q.condExp_next_event hθ σ h n B hB] with ω hω
  have hv : μ[f | Filtration.piLE n] ω = (Q.nextKernel hθ σ (ω n)).real B := hω
  by_cases ha : ω n ∈ A
  · rw [Set.indicator_of_mem (show ω ∈ D from ha), ite_eq_left ha]
    exact hv
  · simp [D, ha]

open scoped Classical in
/-- Along the actual adaptive trajectory, infinitely many crossings of a
public cut are equivalent almost surely to divergence of its accumulated
conditional hazard. -/
theorem ae_crossings_iff_divergent_hazard (h : G.History)
    (A B : Set G.Turn) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let μ := Q.lawFrom hθ h σ
    let crossing (n : ℕ) := {ω : ℕ → G.Turn | ω n ∈ A ∧ ω (n+1) ∈ B}
    ∀ᵐ ω ∂μ, ω ∈ Filter.limsup crossing atTop ↔ Tendsto (fun N ↦
      ∑ n ∈ Finset.range N, if ω n ∈ A then (Q.nextKernel hθ σ (ω n)).real B else 0)
      atTop atTop := by
  classical
  intro μ crossing
  let C : ℕ → Set (ℕ → G.Turn)
    | 0 => ∅
    | n + 1 => crossing n
  have hC (n : ℕ) : MeasurableSet[Filtration.piLE n] (C n) := by
    cases n with
    | zero => simp [C]
    | succ n =>
      rw [Filtration.piLE_eq_comap_frestrictLe]
      let t : Finset.Iic (n+1) := ⟨n, Finset.mem_Iic.mpr (Nat.le_succ _)⟩
      let t' : Finset.Iic (n+1) := ⟨n+1, Finset.mem_Iic.mpr le_rfl⟩
      exact ⟨{z : Finset.Iic (n+1) → G.Turn | z t ∈ A ∧ z t' ∈ B},
        (hA.preimage (measurable_pi_apply t)).inter (hB.preimage (measurable_pi_apply t')), rfl⟩
  have hb := ae_mem_limsup_atTop_iff (ℱ := Filtration.piLE (X := fun _ : ℕ ↦ G.Turn)) μ hC
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (μ[(C (n+1)).indicator (1 : (ℕ → G.Turn) → ℝ) | Filtration.piLE n]) ω =
        if ω n ∈ A then (Q.nextKernel hθ σ (ω n)).real B else 0 :=
    ae_all_iff.2 (fun n ↦ Q.condExp_crossing hθ σ h n A B hA hB)
  have eq : Filter.limsup crossing atTop = Filter.limsup C atTop := by
    convert (limsup_nat_add C 1) using 1
  filter_upwards [hb, hall] with ω hω hcond
  rw [eq, hω]
  simp only [hcond]

#print axioms condExp_next_state
#print axioms ae_crossings_iff_divergent_hazard

end

end DeterministicGame.RelativeRows
