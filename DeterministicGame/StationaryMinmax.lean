module

public import DeterministicGame.NormalizedBellman
public import DeterministicGame.DiscountedRows

/-! # Stationary choices for the discounted upper minmax -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

abbrev StationaryProduct := ∀ s, StateProduct G s
abbrev StationaryMove (i : I) := ∀ s, G.Action i s

def stationaryReward (i : I) (x : StationaryProduct G) (b : StationaryMove G i) (s : S) : ℝ :=
  statePure G i s (x s) (G.reward i s) (b s)

def stationaryRow (i : I) (x : StationaryProduct G) (b : StationaryMove G i) (s t : S) : ℝ :=
  statePure G i s (x s) (fun a ↦ (G.transition s a t).toReal) (b s)

omit [Fintype S] in
private theorem statePure_add (i : I) (s : S) (x : StateProduct G s)
    (f g : G.JointAction s → ℝ) (b : G.Action i s) :
    statePure G i s x (fun a ↦ f a + g a) b = statePure G i s x f b + statePure G i s x g b := by
  simp only [statePure, mul_add, Finset.sum_add_distrib]

omit [Fintype S] in
private theorem statePure_mul (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) (b : G.Action i s) (c : ℝ) :
    statePure G i s x (fun a ↦ c * f a) b = c * statePure G i s x f b := by
  simp only [statePure, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private theorem statePure_sum (i : I) (s : S) (x : StateProduct G s)
    (f : S → G.JointAction s → ℝ) (b : G.Action i s) :
    statePure G i s x (fun a ↦ ∑ t, f t a) b = ∑ t, statePure G i s x (f t) b := by
  simp only [statePure, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype S] in
theorem stationaryRow_nonneg (i : I) (x : StationaryProduct G) (b : StationaryMove G i) (s t : S) :
    0 ≤ stationaryRow G i x b s t := by
  rw [← statePure_const G i s (x s) 0 (b s)]
  exact statePure_mono G i s _ _ _ _ (fun _ ↦ ENNReal.toReal_nonneg)

theorem stationaryRow_sum (i : I) (x : StationaryProduct G) (b : StationaryMove G i) (s : S) :
    ∑ t, stationaryRow G i x b s t = 1 := by
  simp only [stationaryRow, ← statePure_sum]
  have h (a : G.JointAction s) : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    have he : ∑ t, G.transition s a t = 1 := by
      simpa only [tsum_fintype] using (G.transition s a).tsum_coe
    rw [he, ENNReal.toReal_one]
  simp only [h, statePure_const]

/-- The normalized evaluation map under fixed independent opponents and a
stationary pure response. -/
def stationaryStep (i : I) (δ : ℝ) (x : StationaryProduct G) (b : StationaryMove G i)
    (u : S → ℝ) (s : S) : ℝ :=
  δ * stationaryReward G i x b s + (1 - δ) * ∑ t, stationaryRow G i x b s t * u t

theorem stationaryStep_eq (i : I) (δ : ℝ) (x : StationaryProduct G) (b : StationaryMove G i)
    (u : S → ℝ) (s : S) :
    stationaryStep G i δ x b u s = statePure G i s (x s) (fun a ↦
      δ * G.reward i s a + (1 - δ) * ∑ t, (G.transition s a t).toReal * u t) (b s) := by
  rw [statePure_add, statePure_mul, statePure_mul, statePure_sum]
  unfold stationaryStep stationaryReward stationaryRow
  congr 2
  exact Finset.sum_congr rfl fun t _ ↦ by simpa only [mul_comm _ (u t)] using
    (statePure_mul G i s (x s) (fun a ↦ (G.transition s a t).toReal) (b s) (u t)).symm

theorem stationaryStep_mono (i : I) (δ : ℝ) (hδ : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) :
    Monotone (stationaryStep G i δ x b) := by
  intro u v huv s
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hδ)
  exact Finset.sum_le_sum fun t _ ↦
    mul_le_mul_of_nonneg_left (huv t) (stationaryRow_nonneg G i x b s t)

theorem stationaryStep_add_const (i : I) (δ : ℝ) (x : StationaryProduct G)
    (b : StationaryMove G i) (u : S → ℝ) (c : ℝ) (s : S) :
    stationaryStep G i δ x b (fun t ↦ u t + c) s =
      stationaryStep G i δ x b u s + (1 - δ) * c := by
  simp only [stationaryStep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    stationaryRow_sum, one_mul, add_assoc]

theorem stationaryStep_contracting (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) :
    ContractingWith ⟨1 - δ, sub_nonneg.mpr hδ'⟩ (stationaryStep G i δ x b) := by
  refine ⟨by exact_mod_cast (sub_lt_self (1 : ℝ) hδ), LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  apply (dist_pi_le_iff (mul_nonneg (sub_nonneg.mpr hδ') dist_nonneg)).2
  intro s
  rw [Real.dist_eq, abs_sub_le_iff]
  have h (u v : S → ℝ) : stationaryStep G i δ x b u s ≤
      stationaryStep G i δ x b v s + (1 - δ) * dist u v := by
    have hb : u ≤ fun t ↦ v t + dist u v := by
      intro t
      have he := dist_le_pi_dist u v t
      rw [Real.dist_eq] at he
      linarith only [(le_abs_self (u t - v t)).trans he]
    exact (stationaryStep_mono G i δ hδ' x b hb s).trans_eq
      (stationaryStep_add_const G i δ x b v (dist u v) s)
  have he := h v u
  rw [dist_comm v u] at he
  exact ⟨by linarith only [h u v], by linarith only [he]⟩

def stationaryValue (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) : S → ℝ :=
  (stationaryStep_contracting G i δ hδ hδ' x b).fixedPoint (stationaryStep G i δ x b)

theorem stationaryValue_eq (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) :
    stationaryValue G i δ hδ hδ' x b =
      stationaryStep G i δ x b (stationaryValue G i δ hδ hδ' x b) :=
  (stationaryStep_contracting G i δ hδ hδ' x b).fixedPoint_isFixedPt.eq.symm

private theorem le_stationaryValue (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) (v : S → ℝ)
    (hv : v ≤ stationaryStep G i δ x b v) : v ≤ stationaryValue G i δ hδ hδ' x b := by
  have hc := stationaryStep_contracting G i δ hδ hδ' x b
  have hm := stationaryStep_mono G i δ hδ' x b
  have hu (n : ℕ) : v ≤ (stationaryStep G i δ x b)^[n] v := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hv.trans (hm ih)
  intro s
  exact ge_of_tendsto (tendsto_pi_nhds.1 (hc.tendsto_iterate_fixedPoint v) s)
    (.of_forall fun n ↦ hu n s)

private theorem stationaryValue_le (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) (v : S → ℝ)
    (hv : stationaryStep G i δ x b v ≤ v) : stationaryValue G i δ hδ hδ' x b ≤ v := by
  have hc := stationaryStep_contracting G i δ hδ hδ' x b
  have hm := stationaryStep_mono G i δ hδ' x b
  have hu (n : ℕ) : (stationaryStep G i δ x b)^[n] v ≤ v := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hm ih).trans hv
  intro s
  exact le_of_tendsto' (tendsto_pi_nhds.1 (hc.tendsto_iterate_fixedPoint v) s)
    (fun n ↦ hu n s)

/-- The stationary payoff lies within the bounds on the common reward
vector, uniformly in the discount. -/
theorem stationaryValue_bound_of_reward (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) (M : ℝ)
    (rewardBound : ∀ t a, |G.reward i t a| ≤ M) (s : S) :
    |stationaryValue G i δ hδ hδ' x b s| ≤ M := by
  have hb (t : S) : |stationaryReward G i x b t| ≤ M := by
    rw [abs_le]
    constructor
    · rw [← statePure_const G i t (x t) (-M) (b t)]
      exact statePure_mono G i t _ _ _ _ (fun a ↦ (abs_le.mp (rewardBound t a)).1)
    · rw [← statePure_const G i t (x t) M (b t)]
      exact statePure_mono G i t _ _ _ _ (fun a ↦ (abs_le.mp (rewardBound t a)).2)
  rw [abs_le]
  constructor
  · apply le_stationaryValue G i δ hδ hδ' x b (fun _ ↦ -M) _ s
    intro t
    simp only [stationaryStep, ← Finset.sum_mul, stationaryRow_sum, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hb t)).1 hδ.le]
  · apply stationaryValue_le G i δ hδ hδ' x b (fun _ ↦ M) _ s
    intro t
    simp only [stationaryStep, ← Finset.sum_mul, stationaryRow_sum, one_mul]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hb t)).2 hδ.le]

theorem stationaryValue_bound (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (x : StationaryProduct G) (b : StationaryMove G i) (s : S) :
    |stationaryValue G i δ hδ hδ' x b s| ≤ G.rewardBound :=
  stationaryValue_bound_of_reward G i δ hδ hδ' x b _ (fun t a ↦ by
    have h := G.norm_stageReward_le i ⟨Game.History.initial t, a⟩
    rw [Real.norm_eq_abs] at h
    exact h) s

omit [Fintype S] in
/-- A state-dependent pure best response attains the one-step supremum. -/
private theorem exists_maximizer (i : I) (s : S) (x : StateProduct G s)
    (f : G.JointAction s → ℝ) :
    ∃ b : G.Action i s, oneStepUpper G i s x f ≤ statePure G i s x f b := by
  let k := statePure G i s x f
  obtain ⟨a, ha⟩ := (Set.finite_range k).exists_maximal (Set.range_nonempty k)
  obtain ⟨b, hb⟩ := ha.1
  refine ⟨b, ciSup_le fun j ↦ ?_⟩
  change k j ≤ k b
  rw [hb]
  by_contra! hh
  exact hh.not_ge (ha.2 (Set.mem_range_self j) hh.le)

/-- A discounted upper Bellman value is the infimum over stationary
independent opponents of the supremum over stationary pure responses. -/
theorem discountedBellman_eq_stationary (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (s : S) :
    discountedBellman G i δ hδ hδ' s =
      ⨅ x : StationaryProduct G, ⨆ b : StationaryMove G i, stationaryValue G i δ hδ hδ' x b s := by
  classical
  let v := discountedBellman G i δ hδ hδ'
  let f (t : S) (a : G.JointAction t) :=
    δ * G.reward i t a + (1 - δ) * ∑ u, (G.transition t a u).toReal * v u
  have vf (t : S) : v t = oneStepMinmax G i t (f t) :=
    congrFun (discountedBellman_eq G i δ hδ hδ') t
  have bb (x : StationaryProduct G) : BddAbove (Set.range fun b : StationaryMove G i ↦
      stationaryValue G i δ hδ hδ' x b s) :=
    ⟨G.rewardBound, fun u ⟨b, hb⟩ ↦ by
      change stationaryValue G i δ hδ hδ' x b s = u at hb
      rw [← hb]
      exact (abs_le.mp (stationaryValue_bound G i δ hδ hδ' x b s)).2⟩
  have lo (x : StationaryProduct G) : v s ≤ ⨆ b : StationaryMove G i,
      stationaryValue G i δ hδ hδ' x b s := by
    let b : StationaryMove G i := fun t ↦ Classical.choose (exists_maximizer G i t (x t) (f t))
    have hle : v ≤ stationaryStep G i δ x b v := by
      intro t
      rw [vf t, stationaryStep_eq]
      exact (oneStepMinmax_le G i t (f t) (x t)).trans
        (Classical.choose_spec (exists_maximizer G i t (x t) (f t)))
    exact (le_stationaryValue G i δ hδ hδ' x b v hle s).trans (le_ciSup (bb x) b)
  refine le_antisymm (le_ciInf lo) ?_
  change _ ≤ v s
  by_contra! hn
  let err := ((⨅ x : StationaryProduct G, ⨆ b : StationaryMove G i,
    stationaryValue G i δ hδ hδ' x b s) - v s) / 2
  have he : 0 < err := div_pos (sub_pos.mpr hn) (by norm_num)
  let x : StationaryProduct G := fun t ↦ Classical.choose
    (approximate_minmax G i t (f t) (δ * err) (mul_pos hδ he))
  have hhi (b : StationaryMove G i) : stationaryValue G i δ hδ hδ' x b s ≤ v s + err := by
    apply stationaryValue_le G i δ hδ hδ' x b (fun t ↦ v t + err) _ s
    intro t
    have hb := le_ciSup (Set.finite_range (statePure G i t (x t) (f t))).bddAbove (b t)
    have happrox := Classical.choose_spec (approximate_minmax G i t (f t) (δ * err) (mul_pos hδ he))
    have hbound : stationaryStep G i δ x b v t ≤ v t + δ * err := by
      rw [stationaryStep_eq, vf t]
      exact hb.trans happrox
    rw [stationaryStep_add_const]
    linarith only [hbound]
  have lb : BddBelow (Set.range fun x : StationaryProduct G ↦ ⨆ b : StationaryMove G i,
      stationaryValue G i δ hδ hδ' x b s) :=
    ⟨v s, fun z ⟨y, hy⟩ ↦ by
      change (⨆ b : StationaryMove G i, stationaryValue G i δ hδ hδ' y b s) = z at hy
      rw [← hy]
      exact lo y⟩
  have h := (ciInf_le lb x).trans (ciSup_le hhi)
  dsimp only [err] at h
  linarith only [hn, h]

theorem discountedBellman_bound (i : I) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (s : S) :
    |discountedBellman G i δ hδ hδ' s| ≤ G.rewardBound := by
  rw [discountedBellman_eq_stationary, abs_le]
  let f (x : StationaryProduct G) (b : StationaryMove G i) :=
    stationaryValue G i δ hδ hδ' x b s
  have bb (x : StationaryProduct G) : BddAbove (Set.range (f x)) := by
    refine ⟨G.rewardBound, ?_⟩
    intro u ⟨b, hb⟩
    rw [← hb]
    exact (abs_le.mp (stationaryValue_bound G i δ hδ hδ' x b s)).2
  have low (x : StationaryProduct G) : -G.rewardBound ≤ ⨆ b, f x b := by
    let b : StationaryMove G i := Classical.choice inferInstance
    exact (abs_le.mp (stationaryValue_bound G i δ hδ hδ' x b s)).1.trans (le_ciSup (bb x) b)
  refine ⟨le_ciInf low, ?_⟩
  have lb : BddBelow (Set.range fun x ↦ ⨆ b, f x b) := by
    refine ⟨-G.rewardBound, ?_⟩
    intro u ⟨x, hx⟩
    rw [← hx]
    exact low x
  let x : StationaryProduct G := Classical.choice inferInstance
  exact (ciInf_le lb x).trans (ciSup_le fun b ↦
    (abs_le.mp (stationaryValue_bound G i δ hδ hδ' x b s)).2)

/-- The remaining regularity input for the sampled discounted curve can be
stated as eventual monotonicity of each coordinate. -/
theorem discountSample_variation_of_eventual_monotone (i : I)
    (eventual : ∀ s, ∃ k, Monotone (fun n ↦ discountSample G i (n + k) s) ∨
      Antitone (fun n ↦ discountSample G i (n + k) s)) :
    Summable (fun n ↦ dist (discountSample G i n) (discountSample G i (n+1))) :=
  summable_variation_of_eventual_monotone _ G.rewardBound
    (fun n s ↦ discountedBellman_bound G i ((n+1 : ℝ)⁻¹) _ _ s) eventual

#print axioms discountedBellman_eq_stationary
#print axioms discountSample_variation_of_eventual_monotone

end

end DeterministicGame
