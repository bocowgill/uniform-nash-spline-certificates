/- Modified for the rational spline certificate formalization. -/
module

public import DeterministicGame.NominalTreeMeaning
public import DeterministicGame.UniformTransfer

/-! # Cheap nominal trees and a positive lower bound on their costs -/

@[expose] public section

open StochasticGame Set Filter
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

/-- The floor can be enforced at every feasible history by one independent
profile at each accuracy, uniformly over all future horizons. -/
def UniformFloorPunishments (G : Game I S) (m : I → S → ℝ) : Prop :=
  ∀ (h : G.History) (i : I) (ε : ℝ), 0 < ε →
    ∃ (π : G.Profile) (H : ℕ), ∀ n ≥ H, ∀ τ : G.Strategy i,
      G.expectedAverageFrom h (G.revise π i τ) i n ≤ m i h.current + ε

/-- Every nominal menu pair has a uniform continuation with its honest
payoff and its separate unilateral ceilings. -/
def UniformRegionalControllers (G : Game I S) (M : ℝ) (m : I → S → ℝ) : Prop :=
  ∀ (h : G.History) (C : Finset S) (b d : I → ℝ),
    h.current ∈ C → (b,d) ∈ regionalMenu G 0 M C m →
    ∀ ε : ℝ, 0 < ε → ∃ (π : G.Profile) (H : ℕ), ∀ n ≥ H, ∀ i,
      |G.expectedAverageFrom h π i n - b i| ≤ ε ∧
      ∀ τ : G.Strategy i, G.expectedAverageFrom h (G.revise π i τ) i n ≤ d i + ε

private theorem bounds {M : ℝ} {m : I → S → ℝ} {h : G.History} {w : I → ℝ} {c : ℝ}
    (T : NominalTreeMeaning G M m h w c) (hm : ∀ i s, |m i s| ≤ M) :
    ∀ l i, |T.value l i| ≤ M ∧ -M ≤ T.cap l i ∧ T.value l i ≤ T.cap l i := by
  intro l i
  by_cases hl : l ∈ T.bad
  · obtain ⟨hv, hd⟩ := T.timeout l hl
    rw [hv, hd]
    exact ⟨hm i _, (abs_le.1 (hm i _)).1, le_rfl⟩
  · obtain ⟨C, _, hC⟩ := T.good l hl
    have hb := regionalMenu_subset_orderedBox _ _ _ _ hC i
    exact ⟨abs_le.2 ⟨hb.1, hb.2.1.trans hb.2.2⟩, hb.1.trans hb.2.1, hb.2.1⟩

open scoped Classical in
/-- One fixed cheap tree, with installed endpoint controllers, attains a
uniform approximate payoff. The losses depend on cost, independently of
tree depth once the horizon has crossed the chosen threshold. -/
theorem NominalTreeMeaning.implement_cost_with_mean [Nonempty I]
    {M : ℝ} {m : I → S → ℝ} {s : S} {w : I → ℝ} {c : ℝ}
    (T : NominalTreeMeaning G M m (Game.History.initial s) w c)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ (u : I → ℝ) (σ : G.Profile) (H : ℕ), dist u w ≤ c ∧ 1 ≤ H ∧ ∀ N ≥ H, ∀ i,
      |G.expectedAverage s σ i N - u i| ≤ η + 2*M*c + ξ ∧
      ∀ τ : G.Strategy i,
        G.expectedAverage s (G.revise σ i τ) i N ≤
          G.expectedAverage s σ i N +
            (c + 2*(η+ξ) + 2*M*c + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c)) := by
  classical
  let pre := T.tree.restrictProfile T.prescription
  let q := ∑ l ∈ T.bad, T.tree.leafMass pre l
  let u (i : I) := T.tree.mean pre (fun l ↦ T.value l i)
  have qb : 0 ≤ q := Finset.sum_nonneg fun l _ ↦ T.tree.leafMass_nonneg pre l
  have ub (i : I) : u i ≤ w i := by
    have dev := T.deviation i (T.prescription i)
    rw [show G.revise T.prescription i (T.prescription i) = T.prescription from Function.update_eq_self ..] at dev
    exact (T.tree.mean_mono pre (fun l ↦ (bounds T hm l i).2.2)).trans dev
  have price : c = q + ∑ i, (w i - u i) := T.cost_eq
  have qc : q ≤ c := by rw [price]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (ub i))
  have wu (i : I) : w i - u i ≤ c := by
    have h := Finset.single_le_sum (f := fun j ↦ w j - u j)
      (fun j _ ↦ sub_nonneg.2 (ub j)) (Finset.mem_univ i)
    linarith only [h, qb, price]
  have hM₀ : 0 ≤ M := G.rewardBound_nonneg.trans hM
  have endpoints (l : T.tree.Leaf) (j : I) :
      ∃ (π : G.Profile) (H : ℕ), ∀ n ≥ H,
        (l ∉ T.bad → ∀ i, |G.expectedAverageFrom (T.tree.terminal l) π i n - T.value l i| ≤ η) ∧
        (∀ i, (l ∉ T.bad ∨ i = j) → ∀ τ : G.Strategy i,
          G.expectedAverageFrom (T.tree.terminal l) (G.revise π i τ) i n ≤ T.cap l i + η) := by
    by_cases hl : l ∈ T.bad
    · obtain ⟨π, H, hw⟩ := floor (T.tree.terminal l) j η hη
      refine ⟨π,H,fun n hn ↦ ⟨fun h ↦ (h hl).elim, ?_⟩⟩
      intro i hi τ
      rcases hi with hb | rfl
      · exact (hb hl).elim
      · rw [(T.timeout l hl).2]
        exact hw n hn τ
    · obtain ⟨C, hs, hz⟩ := T.good l hl
      obtain ⟨π,H,hw⟩ := region (T.tree.terminal l) C (T.value l) (T.cap l) hs hz η hη
      exact ⟨π,H,fun n hn ↦ ⟨fun _ i ↦ (hw n hn i).1, fun i _ ↦ (hw n hn i).2⟩⟩
  obtain ⟨σ,H,hH,himp⟩ := T.tree.implement T.prescription T.bad T.value T.cap M η ξ
    hM hη.le hξ (fun l i ↦ (bounds T hm l i).1) (fun l i ↦ (bounds T hm l i).2.1) endpoints
  have rootDistance : dist u w ≤ c := by
    apply (dist_pi_le_iff (qb.trans qc)).2
    intro i
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (ub i))]
    linarith only [wu i]
  refine ⟨u, σ, H, rootDistance,
    Nat.succ_le_of_lt (by simpa only [Game.History.length_initial] using hH), ?_⟩
  intro N hN i
  obtain ⟨honest, dev⟩ := himp N hN i
  simp only [Game.History.length_initial, Nat.sub_zero] at honest dev
  change |G.expectedAverage s σ i N - u i| ≤ η + 2*M*q + ξ at honest
  have close : |G.expectedAverage s σ i N - u i| ≤ η + 2*M*c + ξ :=
    honest.trans (by linarith only [mul_le_mul_of_nonneg_left qc (by positivity : 0 ≤ 2*M)])
  refine ⟨close, fun τ ↦ ?_⟩
  have hdev := dev τ
  change G.expectedAverage s (G.revise σ i τ) i N ≤
    T.tree.mean (T.tree.restrictProfile (G.revise T.prescription i τ)) (fun l ↦ T.cap l i) +
      η + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt q) + ξ at hdev
  have hcap := T.deviation i τ
  have sq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt qc)
    (by positivity : 0 ≤ 2*M*(2*(Fintype.card I : ℝ)^2))
  linarith only [hdev, hcap, wu i, (abs_le.1 close).1, sq]

/-- A cheap tree can be implemented with a fixed honest target for every sufficiently
large horizon. The comparative error depends on its cost. -/
theorem NominalTreeMeaning.implement_cost [Nonempty I]
    {M : ℝ} {m : I → S → ℝ} {s : S} {w : I → ℝ} {c : ℝ}
    (T : NominalTreeMeaning G M m (Game.History.initial s) w c)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (η ξ : ℝ) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ (u : I → ℝ) (σ : G.Profile) (H : ℕ), 1 ≤ H ∧ ∀ N ≥ H, ∀ i,
      |G.expectedAverage s σ i N - u i| ≤ η + 2*M*c + ξ ∧
      ∀ τ : G.Strategy i,
        G.expectedAverage s (G.revise σ i τ) i N ≤
          G.expectedAverage s σ i N +
            (c + 2*(η+ξ) + 2*M*c + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c)) := by
  obtain ⟨u, σ, H, _, h⟩ := T.implement_cost_with_mean hM hm floor region η ξ hη hξ
  exact ⟨u, σ, H, h⟩

/-- Arbitrarily low costs yield one target vector for every tolerance. -/
theorem uniformAt_of_cheap_nominal_trees [Nonempty I] (M : ℝ) (m : I → S → ℝ) (s : S)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ w c, c < ε ∧ NominalTreeCost G M m s w c) :
    UniformAt G s := by
  let γ (_ : Unit) := G.expectedAverage s
  have bound (j : Unit) (σ : G.Profile) (i : I) (N : ℕ) : |γ j σ i N| ≤ G.rewardBound := by
    simpa only [γ, Real.norm_eq_abs] using G.norm_expectedAverage_le s σ i N
  have approx (ε : ℝ) (hε : 0 < ε) : ∃ σ v, Uniform γ σ v ε := by
    let E (c : ℝ) := c + 2*M*c + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c)
    have cont : Continuous E := by unfold E; fun_prop
    have lim : Tendsto E (𝓝 0) (𝓝 0) := by simpa [E] using cont.tendsto 0
    obtain ⟨δ,hd,hδ⟩ := Metric.tendsto_nhds_nhds.1 lim (ε/2) (by positivity)
    obtain ⟨w,c,hc,tree⟩ := cheap δ hd
    have ec : E c ≤ ε/2 := by
      have h := hδ (show dist c 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (tree.nonneg G)]; exact hc)
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans h.le
    obtain ⟨T⟩ := tree.realizes (Game.History.initial s) rfl
    obtain ⟨u, σ,H,hH,imp⟩ :=
      T.implement_cost hM hm floor region (ε/8) (ε/8) (by positivity) (by positivity)
    refine ⟨σ,fun i (_ : Unit) ↦ u i,H,hH,fun _ i N hn ↦ ?_⟩
    obtain ⟨pay,dev⟩ := imp N hn i
    change |G.expectedAverage s σ i N - u i| ≤ ε ∧
      ∀ τ, G.expectedAverage s (G.revise σ i τ) i N ≤ G.expectedAverage s σ i N + ε
    have hM₀ := G.rewardBound_nonneg.trans hM
    have hc₀ := tree.nonneg G
    have es : 0 ≤ 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt c) := by positivity
    dsimp only [E] at ec
    exact ⟨pay.trans (by linarith only [ec, es, hc₀, hε]),
      fun τ ↦ (dev τ).trans (by linarith only [ec])⟩
  obtain ⟨v,hv⟩ := extract_target γ G.rewardBound bound approx
  refine ⟨fun i ↦ v i (), fun ε hε ↦ ?_⟩
  obtain ⟨σ,H,hH,hh⟩ := hv ε hε
  exact ⟨σ,H,hH,fun i N hn ↦ hh () i N hn⟩

/-- Failure of uniform payoff existence gives a strictly positive infimum
over all feasible nominal root ceilings, once the terminal controllers
are supplied. This is the margin required before smoothing. -/
theorem positive_nominal_price_of_failure [Nonempty I] (M : ℝ) (m : I → S → ℝ) (s : S)
    (hM : G.rewardBound ≤ M) (hm : ∀ i s, |m i s| ≤ M)
    (floor : UniformFloorPunishments G m) (region : UniformRegionalControllers G M m)
    (failure : ¬ UniformAt G s) :
    ∃ e > (0 : ℝ), ∀ w, (∀ i, m i s ≤ w i) → e ≤ nominalTreePrice G M m s w := by
  by_contra! h
  apply failure
  apply uniformAt_of_cheap_nominal_trees M m s hM hm floor region
  intro e he
  obtain ⟨w,hw,hl⟩ := h e he
  have costs : {v | NominalTreeCost G M m s w v}.Nonempty :=
    ⟨_, NominalTreeCost.timeout hw⟩
  obtain ⟨c,hcost,hc⟩ := exists_lt_of_csInf_lt costs hl
  exact ⟨w,c,hc,hcost⟩

#print axioms NominalTreeMeaning.implement_cost
#print axioms NominalTreeMeaning.implement_cost_with_mean
#print axioms uniformAt_of_cheap_nominal_trees
#print axioms positive_nominal_price_of_failure

end
end DeterministicGame.RegionalOccupation
