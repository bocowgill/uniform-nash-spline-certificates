module

public import DeterministicGame.BlockMarginals

/-! # Expected payoffs at complete-block horizons -/

@[expose] public section

open StochasticGame MeasureTheory

namespace DeterministicGame

noncomputable section

private theorem sum_full_blocks (f : ℕ → ℝ) (N D : ℕ) :
    ∑ t ∈ Finset.range (N * D), f t =
      ∑ k ∈ Finset.range N, ∑ n : Fin D, f (k * D + n.val) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    rw [Fin.sum_univ_eq_sum_range fun j ↦ f (N * D + j)]

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (next : G.Stage → S) (d : ℕ)
  (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))

instance marginalProbability (h : G.History) (σ : G.Profile) (k : ℕ) :
    IsProbabilityMeasure (marginal G h σ k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).2 inferInstance

open scoped Classical in
/-- Expected reward in the prize game agrees exactly with the source entitlement
at all complete-block horizons, for every independently randomized profile. -/
theorem complete_block_payoffs (count : G.Stage → Option I → ℕ)
    (hcount : ∀ z, ∑ i, count z i = d + 1) (s : S) (i : Option I) (N : ℕ) :
    let schedule (z : G.Stage) := scheduleOf (count z) (d + 1) (hcount z)
    let E := encoded G next d schedule
    ∀ π : E.Profile,
      E.expectedAverage (.inl s) π i (N * (d + 1)) =
        ((N * (d + 1) : ℕ) : ℝ)⁻¹ *
          ∑ k ∈ Finset.range N, ∫ x, (count x.stage i : ℝ)
            ∂marginal G (Game.History.initial s)
              (projectProfile G next d schedule hnext π) k := by
  classical
  dsimp only
  let schedule (z : G.Stage) := scheduleOf (count z) (d + 1) (hcount z)
  let E := encoded G next d schedule
  intro π
  let h := Game.History.initial (G := G) s
  let σ := projectProfile G next d schedule hnext π
  change E.expectedAverageFrom (Game.History.initial (.inl s)) π i _ = _
  rw [expectedAverage_eq_marginals, sum_full_blocks]
  apply congrArg (((N * (d + 1) : ℕ) : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro k _
  have laws (n : Fin (d + 1)) :
      marginal E (Game.History.initial (.inl s)) π (k * (d + 1) + n.val) =
        (marginal G h σ k).map (blockTurn G next d schedule hnext n) := by
    simpa only [h, encodeHistory_initial] using
      phase_marginal G next d schedule hnext π h k n
  have phase_sum :
      (∑ n : Fin (d + 1), ∫ x, E.stageReward i x
        ∂marginal E (Game.History.initial (.inl s)) π (k * (d + 1) + n.val)) =
      ∑ n : Fin (d + 1), ∫ x : G.Turn,
        (if schedule x.stage n = i then (1 : ℝ) else 0) ∂marginal G h σ k := by
    apply Finset.sum_congr rfl
    intro n _
    rw [laws n]
    exact integral_phase G next d schedule hnext n _ i
  refine phase_sum.trans ?_
  have ints (n : Fin (d + 1)) :
      Integrable (fun x : G.Turn ↦ if schedule x.stage n = i then (1 : ℝ) else 0)
        (marginal G h σ k) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hit : schedule x.stage n = i <;> simp [hit]
  rw [← integral_finsetSum _ (fun n _ ↦ ints n)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    scheduleOf_sum (count x.stage) (d + 1) (hcount x.stage) i)

#print axioms complete_block_payoffs

end

end DeterministicGame
