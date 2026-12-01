module

public import DeterministicGame.StationaryMinmax

/-! # Relative perturbations of the discounted upper minmax -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- Replace just the transition field. The state, player and action sets,
along with all reward entries, are identical in the two evaluations. -/
def withRows (P : ∀ s, G.JointAction s → PMF S) : Game I S :=
  { G with transition := P }

theorem rewardBound_withRows (P : ∀ s, G.JointAction s → PMF S) :
    (withRows G P).rewardBound = G.rewardBound := rfl

omit [Fintype S] in
private theorem stationaryRow_relative (P : ∀ s, G.JointAction s → PMF S) (ρ : ℝ)
    (bounds : ∀ s a t, RelFactor ρ (G.transition s a t).toReal (P s a t).toReal)
    (i : I) (x : StationaryProduct G) (b : StationaryMove G i) (s t : S) :
    RelFactor ρ (stationaryRow G i x b s t) (stationaryRow (withRows G P) i x b s t) := by
  classical
  unfold stationaryRow statePure
  apply RelFactor.sum
  intro a _
  have hprod : 0 ≤ ∏ j ∈ Finset.univ.erase i, (x s j (a j)).toReal :=
    Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hh := bounds s a t
  change RelFactor ρ (_ * (G.transition s a t).toReal) (_ * (P s a t).toReal)
  unfold RelFactor
  rw [mul_div_assoc, mul_left_comm ρ]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hprod, mul_le_mul_of_nonneg_left hh.2 hprod⟩

private theorem stationaryValue_relative (P : ∀ s, G.JointAction s → PMF S) (ρ : ℝ)
    (hρ : 1 ≤ ρ) (bounds : ∀ s a t, RelFactor ρ (G.transition s a t).toReal (P s a t).toReal)
    (i : I) (M : ℝ) (rewardBound : ∀ t a, |G.reward i t a| ≤ M)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) (s : S) :
    |stationaryValue (withRows G P) i δ hδ hδ' x b s -
      stationaryValue G i δ hδ hδ' x b s| ≤
      2 * M * (ρ ^ ExitSystem.perturbationExponent (Fintype.card S) - 1) := by
  have hg (t : S) : -M ≤ stationaryReward G i x b t := by
    unfold stationaryReward
    rw [← statePure_const G i t (x t) (-M) (b t)]
    apply statePure_mono
    intro a
    exact (abs_le.mp (rewardBound t a)).1
  exact discounted_solution_bound _ _ (stationaryReward G i x b)
    (stationaryValue G i δ hδ hδ' x b) (stationaryValue (withRows G P) i δ hδ hδ' x b)
    δ M ρ hδ hδ' hρ (stationaryRow_nonneg G i x b)
    (stationaryRow_nonneg (withRows G P) i x b) (stationaryRow_sum G i x b)
    (stationaryRow_sum (withRows G P) i x b) (stationaryRow_relative G P ρ bounds i x b)
    hg (stationaryValue_bound_of_reward G i δ hδ hδ' x b M rewardBound)
    (fun t ↦ (abs_le.mp (stationaryValue_bound_of_reward (withRows G P) i δ hδ hδ' x b M rewardBound t)).1)
    (fun t ↦ congrFun (stationaryValue_eq G i δ hδ hδ' x b) t)
    (fun t ↦ congrFun (stationaryValue_eq (withRows G P) i δ hδ hδ' x b) t) s

private theorem upperMinmax_close {A B : Type*} [Nonempty A] [Nonempty B]
    (f g : A → B → ℝ) (R e : ℝ) (hf : ∀ x b, |f x b| ≤ R) (hg : ∀ x b, |g x b| ≤ R)
    (h : ∀ x b, |g x b - f x b| ≤ e) :
    |upperMinmax g - upperMinmax f| ≤ e := by
  have bb (u : A → B → ℝ) (hu : ∀ x b, |u x b| ≤ R) (x : A) :
      BddAbove (Set.range (u x)) :=
    ⟨R, fun _ ⟨b, hb⟩ ↦ hb ▸ (abs_le.mp (hu x b)).2⟩
  have lb (u : A → B → ℝ) (hu : ∀ x b, |u x b| ≤ R) :
      BddBelow (Set.range fun x ↦ ⨆ b, u x b) := by
    refine ⟨-R, ?_⟩
    intro y ⟨x, hx⟩
    rw [← hx]
    let b : B := Classical.choice inferInstance
    exact (abs_le.mp (hu x b)).1.trans (le_ciSup (bb u hu x) b)
  have bound (u v : A → B → ℝ) (hu : ∀ x b, |u x b| ≤ R) (hv : ∀ x b, |v x b| ≤ R)
      (he : ∀ x b, u x b ≤ v x b + e) : upperMinmax u ≤ upperMinmax v + e := by
    change upperMinmax u ≤ (OrderIso.addRight e) (upperMinmax v)
    unfold upperMinmax
    rw [(OrderIso.addRight e).map_ciInf (lb v hv)]
    apply le_ciInf
    intro x
    refine (ciInf_le (lb u hu) x).trans (ciSup_le fun b ↦ ?_)
    exact (he x b).trans (add_le_add_left (le_ciSup (bb v hv x) b) e)
  have hgf := bound g f hg hf (fun x b ↦ by linarith [(abs_le.mp (h x b)).2])
  have hfg := bound f g hf hg (fun x b ↦ by linarith [(abs_le.mp (h x b)).1])
  rw [abs_sub_le_iff]
  exact ⟨by linarith only [hgf], by linarith only [hfg]⟩

/-- Transition perturbations with fixed support change the discounted
upper minmax by at most a state-count-dependent amount, uniformly in δ. -/
theorem discountedBellman_robust_rows
    (P : ∀ s, G.JointAction s → PMF S) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (bounds : ∀ s a t, RelFactor ρ (G.transition s a t).toReal (P s a t).toReal)
    (i : I) (M : ℝ) (rewardBound : ∀ t a, |G.reward i t a| ≤ M)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (s : S) :
    |discountedBellman (withRows G P) i δ hδ hδ' s - discountedBellman G i δ hδ hδ' s| ≤
      2 * M * (ρ ^ ExitSystem.perturbationExponent (Fintype.card S) - 1) := by
  rw [discountedBellman_eq_stationary, discountedBellman_eq_stationary]
  let f (x : StationaryProduct G) (b : StationaryMove G i) :=
    stationaryValue G i δ hδ hδ' x b s
  let g (x : StationaryProduct G) (b : StationaryMove G i) :=
    stationaryValue (withRows G P) i δ hδ hδ' x b s
  exact upperMinmax_close f g M _
    (fun x b ↦ stationaryValue_bound_of_reward G i δ hδ hδ' x b M rewardBound s)
    (fun x b ↦ stationaryValue_bound_of_reward (withRows G P) i δ hδ hδ' x b M rewardBound s)
    (fun x b ↦ stationaryValue_relative G P ρ hρ bounds i M rewardBound δ hδ hδ' x b s)

#print axioms discountedBellman_robust_rows

end

end DeterministicGame
