module

public import DeterministicGame.NominalTreeUniform
public import DeterministicGame.NominalPriceEnvelope

/-! # Implementing a nominal tree at a specified payoff -/

@[expose] public section

open StochasticGame Filter Set
open scoped Topology

namespace DeterministicGame

variable {I S : Type} [Fintype I] [Fintype S]

/-- Uniform Nash at one initial state with a payoff fixed before the tolerance.
The threshold and profile serve every larger horizon and every behavioral deviation. -/
def UniformAtPayoff (G : Game I S) (s : S) (v : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧
    ∀ (i : I) (N : ℕ), H ≤ N →
      |G.expectedAverage s σ i N - v i| ≤ ε ∧
        ∀ τ : G.Strategy i, G.expectedAverage s (G.revise σ i τ) i N ≤
          G.expectedAverage s σ i N + ε

theorem uniformAt_iff_exists_payoff (G : Game I S) (s : S) :
    UniformAt G s ↔ ∃ v, UniformAtPayoff G s v :=
  Iff.rfl

namespace RegionalOccupation

noncomputable section

variable {G : Game I S}

/-- A sequence of cheap trees whose root ceilings approach a given payoff
implements that payoff, with no compact subselection of the target. -/
theorem uniformAtPayoff_of_cheap_nominal_trees [Nonempty I]
    (M : ℝ) (m : I → S → ℝ) (s : S) (v : I → ℝ)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ w c, c + dist w v < ε ∧ NominalTreeCost G M m s w c) :
    UniformAtPayoff G s v := by
  intro ε hε
  let E (c : ℝ) := c + 2*M*c + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c)
  have lim : Tendsto E (𝓝 0) (𝓝 0) := by
    have cont : Continuous E := by unfold E; fun_prop
    simpa [E] using cont.tendsto 0
  obtain ⟨δ, hδ, control⟩ := Metric.tendsto_nhds_nhds.1 lim (ε/4) (by positivity)
  obtain ⟨w, c, hc, tree⟩ := cheap (min δ (ε/4)) (lt_min hδ (by positivity))
  have cnonneg : 0 ≤ c := tree.nonneg G
  have hcost : c < δ := lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg)
    (hc.trans_le (min_le_left _ _))
  have htarget : dist w v ≤ ε/4 := (le_add_of_nonneg_left cnonneg).trans
    (hc.le.trans (min_le_right _ _))
  have herror : E c ≤ ε/4 := by
    have h := control (show dist c 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg cnonneg]
      exact hcost)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  obtain ⟨T⟩ := tree.realizes (Game.History.initial s) rfl
  obtain ⟨u, σ, H, hmean, hH, imp⟩ :=
    T.implement_cost_with_mean hM hm floor region (ε/8) (ε/8)
      (by positivity) (by positivity)
  refine ⟨σ, H, hH, fun i N hn ↦ ?_⟩
  obtain ⟨pay, dev⟩ := imp N hn i
  have hwu := (dist_pi_le_iff cnonneg).1 hmean i
  have hwv := (dist_pi_le_iff (by positivity : 0 ≤ ε/4)).1 htarget i
  simp only [Real.dist_eq] at hwu hwv
  have err : |G.expectedAverage s σ i N - v i| ≤
      |G.expectedAverage s σ i N - u i| + |u i - w i| + |w i - v i| := by
    linarith only [abs_sub_le (G.expectedAverage s σ i N) (w i) (v i),
      abs_sub_le (G.expectedAverage s σ i N) (u i) (w i)]
  have Mnonneg := G.rewardBound_nonneg.trans hM
  have hs : 0 ≤ 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c) := by positivity
  dsimp only [E] at herror
  refine ⟨err.trans ?_, fun τ ↦ (dev τ).trans ?_⟩
  · linarith only [pay, hwu, hwv, herror, hs, hε]
  · linarith only [herror, hε]

/-- A positive root margin for a failed specified payoff includes that payoff's
distance from the nominal root ceiling. -/
theorem positive_nominal_price_of_payoff_failure [Nonempty I]
    (M : ℝ) (m : I → S → ℝ) (s : S) (v : I → ℝ)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (failure : ¬ UniformAtPayoff G s v) :
    ∃ e > (0 : ℝ), ∀ w ∈ orthant m s, e ≤ nominalTreePrice G M m s w + dist w v := by
  by_contra! h
  apply failure
  apply uniformAtPayoff_of_cheap_nominal_trees M m s v hM hm floor region
  intro ε hε
  obtain ⟨w, hw, hprice⟩ := h ε hε
  have costs : {c | NominalTreeCost G M m s w c}.Nonempty :=
    ⟨_, NominalTreeCost.timeout hw⟩
  obtain ⟨c, hcost, hc⟩ := exists_lt_of_csInf_lt costs
    (show nominalTreePrice G M m s w < ε - dist w v by linarith only [hprice])
  exact ⟨w, c, (lt_sub_iff_add_lt).1 hc, hcost⟩

end
end RegionalOccupation
end DeterministicGame

#print axioms DeterministicGame.RegionalOccupation.uniformAtPayoff_of_cheap_nominal_trees
#print axioms DeterministicGame.RegionalOccupation.positive_nominal_price_of_payoff_failure
