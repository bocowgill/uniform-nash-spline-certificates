module

public import DeterministicGame.RegionalExcess
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # A balanced finite occupation at the conditional reward and cap prices -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

def cellTarget (v : I → ℝ) : Coordinate I S → ℝ
  | .inl _ => 0
  | .inr (.inl i) => v i
  | .inr (.inr _) => 0

open scoped Classical in
private theorem cellTarget_mem_featureHull {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ A.reply h i)
    (s : S) (C : Finset S) (d : I → ℝ) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E)
    (b : (ℕ → G.Turn) → I → ℝ) (mb : ∀ i, Measurable (fun ω ↦ b ω i))
    (lim : ∀ i, ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      Tendsto (fun n ↦ A.honest (ω n).1 i) atTop (𝓝 (b ω i)))
    (cell : ∀ᵐ ω ∂(Q.lawFrom hθ (Game.History.initial s) σ).restrict E,
      RelativeRows.recurrentStates ω = C ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 c))
    (mass : Q.lawFrom hθ (Game.History.initial s) σ E ≠ 0) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    let v (i : I) := ∫ ω, b ω i ∂cond μ E
    cellTarget (S := S) v ∈ convexHull ℝ (featureSet G C m d θ.toReal) := by
  classical
  intro μ v
  let ν := cond μ E
  have hν : IsProbabilityMeasure ν := cond_isProbabilityMeasure mass
  let h := Game.History.initial (G := G) s
  let R := featureSet G C m d θ.toReal
  have hR : IsCompact R := isCompact_featureSet G C m d θ.toReal
  let x (n : ℕ) (ω : ℕ → G.Turn) := recordFeature Q σ C m d (ω n).1
  have hx (n : ℕ) (ω : ℕ → G.Turn) : x n ω ∈ R :=
    recordFeature_mem Q hθ σ C m d (ω n).1
  have hm (n : ℕ) : StronglyMeasurable (x n) :=
    ((measurable_of_countable (fun y : G.Turn ↦ recordFeature Q σ C m d y.1)).comp
      (measurable_pi_apply n)).stronglyMeasurable
  let N (k : ℕ) := H (A.subsequence k)
  have hN : Tendsto N atTop atTop := time.comp A.increasing.tendsto_atTop
  let y (k : ℕ) := ∫ ω, empiricalVector x (N k) ω ∂ν
  have eval (k : ℕ) (j : Coordinate I S) :
      y k j = ((μ E)⁻¹).toReal * ∫ ω in E, (N k : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (N k), x n ω j ∂μ := by
    let e : (Coordinate I S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change e (∫ ω, empiricalVector x (N k) ω ∂ν) = _
    rw [← e.integral_comp_comm (integrable_empiricalVector hR x hx hm (N k))]
    simp only [ν, ProbabilityTheory.cond, integral_smul_measure, empiricalVector, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with ω
    change ((N k : ℝ)⁻¹ • ∑ n ∈ Finset.range (N k), x n ω) j = _
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hconv : Tendsto y atTop (𝓝 (cellTarget (S := S) v)) := by
    apply tendsto_pi_nhds.2
    intro j
    simp only [eval]
    rcases j with t | (i | _)
    · have he (k : G.History) : successor G (recordMode Q σ k) t =
          ∑ a, (G.jointPMF σ k a).toReal * (Q.row k a t).toReal := by
        simp only [successor, recordMode_tupleWeight]
        rfl
      have hf := (Q.tendsto_event_average_product_flow hθ σ h t E hE).comp hN
      have ht := hf.const_mul ((μ E)⁻¹.toReal)
      simpa only [Function.comp_apply, cellTarget, x, recordFeature, feature, he, mul_zero] using ht
    · have hf := Q.tendsto_event_empirical_product_reward hθ σ A time s i
        (fun ω ↦ b ω i) (mb i) (lim i) E hE
      have ht := hf.const_mul ((μ E)⁻¹.toReal)
      simpa only [cellTarget, v, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, x, recordFeature,
        feature, recordMode_reward, RelativeRows.empiricalProductReward] using ht
    · have hf := (tendsto_average_excess_on_cell Q hθ σ A time m floor h C d E cell).comp hN
      have ht := hf.const_mul ((μ E)⁻¹.toReal)
      simpa only [Function.comp_apply, cellTarget, x, recordFeature, feature, mul_zero] using ht
  apply (isCompact_real_convexHull hR).isClosed.mem_of_tendsto hconv
  filter_upwards [(tendsto_atTop.1 hN) 1] with k hk
  exact mean_empiricalVector_mem_convexHull hR x hx hm (N k) hk

open scoped Classical in
/-- A finite positive-weight occupation using only closed modes meeting
the specified successor-floor caps, with the given rewards and flow. -/
def HasBalancedModes (G : Game I S) (r : ℝ) (C : Finset S)
    (m : I → S → ℝ) (d v : I → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → S) (w : ∀ j, LocalMode G (s j)),
    (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
    (∀ j, w j ∈ admissibleModes G (s j) r ∧ s j ∈ C ∧ leakage G (w j) C = 0 ∧
      ∀ i (a : G.Action i (s j)), cap G (w j) m i a ≤ d i) ∧
    (∀ t, ∑ j, p j * ((if s j = t then 1 else 0) - successor G (w j) t) = 0) ∧
    (∀ i, ∑ j, p j * reward G (w j) i = v i)

open scoped Classical in
theorem hasBalancedModes_of_featureHull (r : ℝ) (hr : r ≤ 1) (C : Finset S)
    (m : I → S → ℝ) (d v : I → ℝ)
    (hv : cellTarget (S := S) v ∈ convexHull ℝ (featureSet G C m d r)) :
    HasBalancedModes G r C m d v := by
  classical
  let last : Coordinate I S := .inr (.inr ())
  let ev : (Coordinate I S → ℝ) →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.proj last : (Coordinate I S → ℝ) →L[ℝ] ℝ).toLinearMap
  have hn (x : Coordinate I S → ℝ) (hx : x ∈ featureSet G C m d r) : 0 ≤ ev x := by
    obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 hx
    exact mode_excess_nonneg s w hr hw C m d
  have hz := mem_convexHull_zero_excess hv ev hn (by rfl : ev (cellTarget (S := S) v) = 0)
  obtain ⟨J, hJ, z, p, mem, _, hp, total, eq⟩ := eq_pos_convex_span_of_mem_convexHull hz
  let _ : Fintype J := hJ
  have hd (j : J) : ∃ s : S, ∃ w : LocalMode G s, w ∈ admissibleModes G s r ∧
      feature G C m d s w = z j ∧ excess G w C m d = 0 := by
    have hzj := mem (Set.mem_range_self j)
    obtain ⟨s, w, hw, he⟩ := mem_iUnion.1 hzj.1
    exact ⟨s, w, hw, he, by
      change ev (feature G C m d s w) = 0
      rw [he]
      exact hzj.2⟩
  choose s w hw he hx using hd
  refine ⟨J, hJ, p, s, w, hp, total, fun j ↦
    ⟨hw j, mode_closure_caps_of_zero (s j) (w j) hr (hw j) C m d (hx j)⟩, ?_, ?_⟩
  · intro t
    have hh := congrFun eq (.inl t)
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, cellTarget, ← he, feature] at hh
    exact hh
  · intro i
    have hh := congrFun eq (.inr (.inl i))
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, cellTarget, ← he, feature] at hh
    exact hh

open scoped Classical in
/-- Every positive-probability recurrent cell with limiting reply prices
under the given caps has a balanced finite occupation at its conditional
honest reward. This uses the common subsequence of absolute horizons. -/
theorem cell_hasBalancedModes {H : ℕ → ℕ}
    (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ A.reply h i)
    (s : S) (C : Finset S) (d : I → ℝ) (E : Set (ℕ → G.Turn)) (hE : MeasurableSet E)
    (b : (ℕ → G.Turn) → I → ℝ) (mb : ∀ i, Measurable (fun ω ↦ b ω i))
    (lim : ∀ i, ∀ᵐ ω ∂Q.lawFrom hθ (Game.History.initial s) σ,
      Tendsto (fun n ↦ A.honest (ω n).1 i) atTop (𝓝 (b ω i)))
    (cell : ∀ᵐ ω ∂(Q.lawFrom hθ (Game.History.initial s) σ).restrict E,
      RelativeRows.recurrentStates ω = C ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ A.reply (ω n).1 i) atTop (𝓝 c))
    (mass : Q.lawFrom hθ (Game.History.initial s) σ E ≠ 0) :
    let μ := Q.lawFrom hθ (Game.History.initial s) σ
    HasBalancedModes G θ.toReal C m d (fun i ↦ ∫ ω, b ω i ∂cond μ E) :=
  hasBalancedModes_of_featureHull θ.toReal (admissible_tolerance_le_one hθ) C m d _
    (cellTarget_mem_featureHull Q hθ σ A time m floor s C d E hE b mb lim cell mass)

#print axioms hasBalancedModes_of_featureHull
#print axioms cell_hasBalancedModes

end

end DeterministicGame.RegionalOccupation
