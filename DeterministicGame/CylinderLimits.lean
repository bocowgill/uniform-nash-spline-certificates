module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Cylinder tests for bounded random frequencies on an infinite path space. -/

@[expose] public section

open Filter Set MeasureTheory MeasurableSpace
open scoped Topology ENNReal symmDiff

namespace DeterministicGame

/-- Pointwise convergence of contractions on dense tests extends to every test. -/
theorem tendsto_of_dense_contractions {X Y ι : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {l : Filter ι} {T : Set X} (dense : Dense T)
    (f : ι → X → Y) (g : X → Y)
    (hf : ∀ n x y, dist (f n x) (f n y) ≤ dist x y)
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y)
    (tests : ∀ x ∈ T, Tendsto (fun n ↦ f n x) l (𝓝 (g x))) (x : X) :
    Tendsto (fun n ↦ f n x) l (𝓝 (g x)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦
    let hthird : 0 < ε / 3 := by linarith
    let ⟨y, hyx, hyT⟩ := Metric.dense_iff.mp dense x (ε / 3) hthird
    have hy : dist y x < ε / 3 := hyx
    have hxy : dist x y < ε / 3 := by simpa only [dist_comm] using hy
    (Metric.tendsto_nhds.mp (tests y hyT) (ε / 3) hthird).mono fun n hn ↦
      calc dist (f n x) (g x)
            ≤ dist (f n x) (f n y) + dist (f n y) (g y) + dist (g y) (g x) :=
              le_trans (dist_triangle (f n x) (g y) (g x))
                (add_le_add_left (dist_triangle (f n x) (f n y) (g y)) _)
          _ < ε := by linarith [hf n x y, hg y x]

/-- A dominated finite measure is a contraction in the symmetric-difference metric. -/
theorem dominated_measure_contraction {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] (hν : ν ≤ μ) (s t : MeasuredSets μ) :
    dist (ν.real s) (ν.real t) ≤ dist s t :=
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν
  calc dist (ν.real s) (ν.real t) = |ν.real s - ν.real t| := Real.dist_eq _ _
       _ ≤ ν.real ((s : Set Ω) ∆ t) :=
         abs_measureReal_sub_le_measureReal_symmDiff s.2.nullMeasurableSet t.2.nullMeasurableSet
       _ ≤ μ.real ((s : Set Ω) ∆ t) := ENNReal.toReal_mono (measure_ne_top _ _) (hν _)
       _ = dist s t := rfl

/-- Real masses of commonly dominated measures converge on every measurable event
if they converge on a generating ring containing the whole space. -/
theorem tendsto_measureReal_of_ring {Ω ι : Type*} [m : MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] {νn : ι → Measure Ω} {l : Filter ι}
    {C : Set (Set Ω)} (ring : IsSetRing C) (whole : univ ∈ C)
    (generates : m = generateFrom C) (bound : ∀ n, νn n ≤ μ) (boundLimit : ν ≤ μ)
    (tests : ∀ s ∈ C, Tendsto (fun n ↦ (νn n).real s) l (𝓝 (ν.real s)))
    (s : Set Ω) (hs : MeasurableSet s) :
    Tendsto (fun n ↦ (νn n).real s) l (𝓝 (ν.real s)) :=
  have cover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr whole, by simp⟩
  tendsto_of_dense_contractions (dense_of_generateFrom_isSetRing ring cover generates)
    (fun n t ↦ (νn n).real t) (fun t ↦ ν.real t)
    (fun n ↦ dominated_measure_contraction (bound n))
    (dominated_measure_contraction boundLimit) (fun t ht ↦ tests t ht)
    (⟨s, hs⟩ : MeasuredSets μ)

#print axioms tendsto_of_dense_contractions
#print axioms dominated_measure_contraction
#print axioms tendsto_measureReal_of_ring

/-- The cylinder-ring version on the actual space of infinite coordinate paths. -/
theorem tendsto_measureReal_of_cylinders {I ι : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ]
    {νn : ι → Measure (∀ i, X i)} {l : Filter ι}
    (bound : ∀ n, νn n ≤ μ) (boundLimit : ν ≤ μ)
    (tests : ∀ s ∈ measurableCylinders X,
      Tendsto (fun n ↦ (νn n).real s) l (𝓝 (ν.real s)))
    (s : Set (∀ i, X i)) (hs : MeasurableSet s) :
    Tendsto (fun n ↦ (νn n).real s) l (𝓝 (ν.real s)) :=
  tendsto_measureReal_of_ring isSetRing_measurableCylinders (univ_mem_measurableCylinders X)
    generateFrom_measurableCylinders.symm bound boundLimit tests s hs

/-- A measurable [0,1]-valued frequency defines a measure dominated by the path law. -/
private theorem frequency_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : ∀ x, f x ≤ 1) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤ μ :=
  calc μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≤ μ.withDensity 1 :=
         withDensity_mono <| Eventually.of_forall fun x ↦ ENNReal.ofReal_le_one.mpr (hf x)
       _ = μ := withDensity_one

private theorem frequency_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (s : Set Ω) (hs : MeasurableSet s) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).real s = ∫ x in s, f x ∂μ := by
  simpa only [Measure.real, withDensity_apply _ hs] using
    (integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict s)
      (Eventually.of_forall hpos) hf.aestronglyMeasurable).symm

/-- Convergence of joint expectations of bounded empirical frequencies on all finite-coordinate
cylinders implies the corresponding convergence on every measurable trajectory event. -/
theorem tendsto_setIntegral_of_cylinders {I ι : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (∀ i, X i)} [IsFiniteMeasure μ]
    {l : Filter ι} (f : ι → (∀ i, X i) → ℝ) (g : (∀ i, X i) → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (tests : ∀ s ∈ measurableCylinders X,
      Tendsto (fun n ↦ ∫ x in s, f n x ∂μ) l (𝓝 (∫ x in s, g x ∂μ)))
    (E : Set (∀ i, X i)) (hE : MeasurableSet E) :
    Tendsto (fun n ↦ ∫ x in E, f n x ∂μ) l (𝓝 (∫ x in E, g x ∂μ)) :=
  let mk (v : (∀ i, X i) → ℝ) := μ.withDensity (fun x ↦ ENNReal.ofReal (v x))
  have testMass : ∀ s ∈ measurableCylinders X,
      Tendsto (fun n ↦ (mk (f n)).real s) l (𝓝 ((mk g).real s)) :=
    fun s hs ↦ by
      have hm : MeasurableSet s := .of_mem_measurableCylinders hs
      simpa only [mk, frequency_event μ _ (hf _) (fun x ↦ (hf01 _ x).1) _ hm,
        frequency_event μ _ hg (fun x ↦ (hg01 x).1) _ hm] using tests s hs
  have h := tendsto_measureReal_of_cylinders
    (fun n ↦ frequency_bound μ (f n) (fun x ↦ (hf01 n x).2))
    (frequency_bound μ g (fun x ↦ (hg01 x).2)) testMass E hE
  by simpa only [mk, frequency_event μ _ (hf _) (fun x ↦ (hf01 _ x).1) _ hE,
      frequency_event μ _ hg (fun x ↦ (hg01 x).1) _ hE] using h

#print axioms tendsto_measureReal_of_cylinders
#print axioms tendsto_setIntegral_of_cylinders

/-- Agreement on sufficiently late finite-history tests transfers to mean
agreement of empirical observations and predictions on any measurable event. -/
theorem tendsto_event_average_sub {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {μ : Measure (∀ n, X n)} [IsFiniteMeasure μ]
    (a b : ℕ → (∀ n, X n) → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (ab : ∀ n ω, a n ω ∈ Icc (0 : ℝ) 1) (bb : ∀ n ω, b n ω ∈ Icc (0 : ℝ) 1)
    (tests : ∀ s ∈ measurableCylinders X,
      ∀ᶠ n in atTop, (∫ ω in s, a n ω ∂μ) = ∫ ω in s, b n ω ∂μ)
    (E : Set (∀ n, X n)) (hE : MeasurableSet E) :
    Tendsto (fun N : ℕ ↦ ∫ ω in E, (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (a n ω - b n ω) ∂μ)
      atTop (𝓝 0) := by
  let u (n : ℕ) (ω : ∀ j, X j) : ℝ := (a n ω - b n ω + 1) / 2
  have ihu (n) : Measurable (u n) := ((ha n).sub (hb n) |>.add_const 1).div_const 2
  have hub (n ω) : u n ω ∈ Icc (0 : ℝ) 1 := by
    rcases ab n ω with ⟨a₀, a₁⟩
    rcases bb n ω with ⟨b₀, b₁⟩
    change 0 ≤ (a n ω - b n ω + 1) / 2 ∧ (a n ω - b n ω + 1) / 2 ≤ 1
    constructor <;> linarith
  have ib (s : Set (∀ n, X n)) (f : (∀ n, X n) → ℝ) (hm : Measurable f)
      (bound : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) : Integrable f (μ.restrict s) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (bound ω).1]
      exact (bound ω).2)
  have aff (s : Set (∀ n, X n)) (n : ℕ) :
      (∫ ω in s, u n ω ∂μ) =
        ((∫ ω in s, a n ω ∂μ) - (∫ ω in s, b n ω ∂μ) + ∫ _ in s, (1 : ℝ) ∂μ) / 2 := by
    have ia := ib s (a n) (ha n) (ab n)
    have ihb := ib s (b n) (hb n) (bb n)
    let c : (∀ n, X n) → ℝ := fun _ ↦ 1
    change (∫ ω in s, ((a n - b n) + c) ω / 2 ∂μ) = _
    rw [integral_div]
    congr 1
    calc
      (∫ ω in s, ((a n - b n) + c) ω ∂μ) =
          (∫ ω in s, (a n - b n) ω ∂μ) + ∫ ω in s, c ω ∂μ :=
        integral_add (ia.sub ihb) (integrable_const (1 : ℝ))
      _ = _ := congrArg (· + ∫ ω in s, c ω ∂μ) (integral_sub ia ihb)
  have eq (s : Set (∀ n, X n)) :
      (∫ _ in s, (1 : ℝ) ∂μ) / 2 = ∫ _ in s, (1 / 2 : ℝ) ∂μ :=
    (integral_div 2 (fun _ : (∀ n, X n) ↦ (1 : ℝ))).symm
  have h := tendsto_setIntegral_of_cylinders (μ := μ) u (fun _ ↦ 1 / 2) ihu measurable_const
    hub (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun s hs ↦ tendsto_const_nhds.congr' <|
      (tests s hs).mono fun n hn ↦ by
        change _ = ∫ ω in s, u n ω ∂μ
        rw [aff, hn, sub_self, zero_add, eq]) E hE
  have hd : Tendsto (fun n ↦ (∫ ω in E, a n ω ∂μ) - ∫ ω in E, b n ω ∂μ)
      atTop (𝓝 0) := by
    have hh := (h.const_mul 2).sub_const (∫ _ in E, (1 : ℝ) ∂μ)
    rw [← eq] at hh
    rw [show 2 * ((∫ _ in E, (1 : ℝ) ∂μ) / 2) - (∫ _ in E, (1 : ℝ) ∂μ) = 0 by
      ring] at hh
    refine hh.congr fun n ↦ ?_
    change 2 * (∫ ω in E, u n ω ∂μ) - (∫ _ in E, (1 : ℝ) ∂μ) = _
    rw [aff]
    ring
  convert hd.cesaro using 1
  funext N
  rw [integral_const_mul]
  congr 1
  refine (integral_finsetSum (f := fun n ω ↦ a n ω - b n ω) _ (fun n _ ↦
    (ib E (a n) (ha n) (ab n)).sub (ib E (b n) (hb n) (bb n)))).trans ?_
  apply Finset.sum_congr rfl
  intro n _
  exact integral_sub (ib E (a n) (ha n) (ab n)) (ib E (b n) (hb n) (bb n))

#print axioms tendsto_event_average_sub

/-- Cylinder tests identify the limiting integral on every event for
uniformly bounded real observables. -/
theorem tendsto_setIntegral_of_cylinders_of_bound {I ι : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (∀ i, X i)} [IsFiniteMeasure μ]
    {l : Filter ι} (f : ι → (∀ i, X i) → ℝ) (g : (∀ i, X i) → ℝ) (B : ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (bf : ∀ n x, |f n x| ≤ B) (bg : ∀ x, |g x| ≤ B)
    (tests : ∀ s ∈ measurableCylinders X,
      Tendsto (fun n ↦ ∫ x in s, f n x ∂μ) l (𝓝 (∫ x in s, g x ∂μ)))
    (E : Set (∀ i, X i)) (hE : MeasurableSet E) :
    Tendsto (fun n ↦ ∫ x in E, f n x ∂μ) l (𝓝 (∫ x in E, g x ∂μ)) := by
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hBC : B ≤ C := le_max_right _ _
  let u (r : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ := (r x + C) / (2*C)
  have hm (r : (∀ i, X i) → ℝ) (hr : Measurable r) : Measurable (u r) :=
    (hr.add_const _).div_const _
  have hu (r : (∀ i, X i) → ℝ) (br : ∀ x, |r x| ≤ B) (x : ∀ i, X i) :
      u r x ∈ Icc (0 : ℝ) 1 := by
    have hb := abs_le.mp ((br x).trans hBC)
    change 0 ≤ (r x + C) / (2*C) ∧ (r x + C) / (2*C) ≤ 1
    exact ⟨div_nonneg (by linarith only [hb.1]) (by positivity),
      (div_le_iff₀ (by positivity)).2 (by linarith only [hb.2])⟩
  have hi (s : Set (∀ i, X i)) (r : (∀ i, X i) → ℝ) (hr : Measurable r)
      (br : ∀ x, |r x| ≤ B) :
      (∫ x in s, u r x ∂μ) = ((∫ x in s, r x ∂μ) + ∫ _ in s, C ∂μ) / (2*C) := by
    unfold u
    rw [integral_div]
    congr 1
    exact integral_add
      (Integrable.of_bound hr.aestronglyMeasurable B (ae_of_all _ fun x ↦ br x))
      (integrable_const C)
  have ht := tendsto_setIntegral_of_cylinders (μ := μ) (fun n ↦ u (f n)) (u g)
    (fun n ↦ hm _ (hf n)) (hm _ hg) (fun n ↦ hu _ (bf n)) (hu _ bg)
    (fun s hs ↦ by
      simp only [hi _ _ (hf _) (bf _), hi _ _ hg bg]
      exact ((tests s hs).add_const _).div_const _) E hE
  have ht' := (ht.const_mul (2*C)).sub_const (∫ _ in E, C ∂μ)
  simp only [hi _ _ (hf _) (bf _), hi _ _ hg bg] at ht'
  have hc : 2*C ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ hc, add_sub_cancel_right] using ht'

#print axioms tendsto_setIntegral_of_cylinders_of_bound

end DeterministicGame
