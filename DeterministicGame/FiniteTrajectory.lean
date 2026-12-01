module

public import FormalConjecturesForMathlib.GameTheory.StochasticGame.Payoffs

/-! # Marginals of the public trajectory law

Each coordinate evolves by the actual turn kernel. The finite-horizon expected
average is the sum of the reward integrals against those marginals.
-/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- The distribution of the complete current turn at a given date. -/
def marginal (h : G.History) (σ : G.Profile) (n : ℕ) : Measure G.Turn :=
  (G.lawFrom h σ).map (fun ω ↦ ω n)

@[simp] theorem marginal_zero (h : G.History) (σ : G.Profile) :
    marginal G h σ 0 = (G.initialTurn h σ).toMeasure :=
  G.map_zero_lawFrom h σ

theorem marginal_succ (h : G.History) (σ : G.Profile) (n : ℕ) :
    marginal G h σ (n + 1) = G.nextKernel σ ∘ₘ marginal G h σ n := by
  let μ := G.lawFrom h σ
  let π := Preorder.frestrictLe (π := fun _ : ℕ ↦ G.Turn) n
  let ev := fun z : Finset.Iic n → G.Turn ↦ z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hπ : Measurable π := by dsimp [π]; fun_prop
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hpair : μ.map π ⊗ₘ G.turnKernel σ n = μ.map (fun ω ↦ (π ω, ω (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ G.Turn) (κ := G.turnKernel σ)
      (μ₀ := (G.initialTurn h σ).toMeasure) (a := n)
  have hk : G.turnKernel σ n = G.nextKernel σ ∘ₖ Kernel.deterministic ev hev := by
    rw [Kernel.comp_deterministic_eq_comap]
    apply Kernel.ext
    intro x
    rfl
  calc
    _ = (μ.map (fun ω ↦ (π ω, ω (n + 1)))).snd :=
      (Measure.map_map measurable_snd (hπ.prodMk (measurable_pi_apply _))).symm
    _ = G.turnKernel σ n ∘ₘ μ.map π := by rw [← hpair, Measure.snd_compProd]
    _ = G.nextKernel σ ∘ₘ (μ.map π).map ev := by
      rw [← Measure.deterministic_comp_eq_map hev, Measure.comp_assoc, ← hk]
    _ = _ := by rw [Measure.map_map hev hπ]; rfl

theorem expectedAverage_eq_marginals (h : G.History) (σ : G.Profile) (i : I) (N : ℕ) :
    G.expectedAverageFrom h σ i N =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x, G.stageReward i x ∂marginal G h σ n := by
  rw [Game.expectedAverageFrom, BoundedPayoffs.Process.expectedAverage_eq]
  apply congrArg ((N : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro n _
  change (∫ x, G.stageReward i (x n) ∂G.lawFrom h σ) =
    ∫ x, G.stageReward i x ∂((G.lawFrom h σ).map (fun ω ↦ ω n))
  exact (integral_map (measurable_pi_apply n).aemeasurable
    (G.measurable_stageReward i).aestronglyMeasurable).symm

omit [Fintype S] in
/-- A point-mass successor simply appends that successor to the public record
before the independently randomized next decision. -/
theorem nextTurn_of_pure (σ : G.Profile) (x : G.Turn) (t : S)
    (hp : G.transition x.1.current x.2 = PMF.pure t)
    (ht : G.transition x.1.current x.2 t ≠ 0) :
    G.nextTurn σ x = G.initialTurn (x.1.extend x.2 t ht) σ := by
  classical
  apply PMF.ext
  intro y
  rw [Game.nextTurn, PMF.bindOnSupport_apply, tsum_eq_single t]
  · rw [dite_eq_right ht]
    have he : G.transition x.1.current x.2 t = 1 := by rw [hp, PMF.pure_apply_self]
    rw [he, one_mul]
  · intro s hs
    have he : G.transition x.1.current x.2 s = 0 := by
      rw [hp, PMF.pure_apply]
      simp [hs]
    exact mul_eq_zero_of_left he _

#print axioms nextTurn_of_pure

#print axioms marginal_succ
#print axioms expectedAverage_eq_marginals

end

end DeterministicGame
