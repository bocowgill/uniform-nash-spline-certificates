module

public import DeterministicGame.BestResponse
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Order.Field

/-! # Common continuation accounts for fixed adaptive rows and strategies -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

local instance adaptiveAccountsJointFintype (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- Continuation play through the same public deadline at every history. -/
def honestAccount (N : ℕ) (h : G.History) (i : I) : ℝ :=
  Q.expectedAverageFrom hθ h σ i (N - h.length)

/-- Optimal deviation through the same public deadline at every history. -/
def replyAccount (N : ℕ) (h : G.History) (i : I) : ℝ :=
  ((N - h.length : ℕ) : ℝ)⁻¹ * bestTotal Q σ i (N - h.length) h

theorem replyAccount_attains (N : ℕ) (h : G.History) (i : I) :
    let n := N - h.length
    replyAccount Q σ N h i =
      Q.expectedAverageFrom hθ h (G.revise σ i (bestResponse Q σ i (h.length + n))) i n := by
  intro n
  rw [RelativeRows.expectedAverage_eq_historyTotal, bestResponse_attains _ _ _ _ _ _ _ rfl]
  rfl

theorem adaptiveAverage_le_replyAccount (N : ℕ) (h : G.History) (i : I) (τ : G.Strategy i) :
    Q.expectedAverageFrom hθ h (G.revise σ i τ) i (N - h.length) ≤
      replyAccount Q σ N h i := by
  rw [RelativeRows.expectedAverage_eq_historyTotal]
  exact mul_le_mul_of_nonneg_left
    (adaptiveHistoryTotal_le_bestTotal Q hθ σ i τ (N - h.length) h)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem honestAccount_le_replyAccount (N : ℕ) (h : G.History) (i : I) :
    honestAccount Q hθ σ N h i ≤ replyAccount Q σ N h i := by
  have hr : G.revise σ i (σ i) = σ := by
    classical
    exact Function.update_eq_self i σ
  simpa only [honestAccount, hr] using adaptiveAverage_le_replyAccount Q hθ σ N h i (σ i)

theorem honestAccount_bound (N : ℕ) (h : G.History) (i : I) :
    |honestAccount Q hθ σ N h i| ≤ G.rewardBound := by
  rw [← Real.norm_eq_abs]
  exact Q.norm_expectedAverage_le hθ σ h i _

include hθ in
theorem replyAccount_bound (N : ℕ) (h : G.History) (i : I) :
    |replyAccount Q σ N h i| ≤ G.rewardBound := by
  rw [replyAccount_attains Q hθ σ, ← Real.norm_eq_abs]
  exact Q.norm_expectedAverage_le hθ _ h i _

/-- The joint subsequence of normalized honest and best-response accounts
for every feasible history, with coordinatewise convergence and uniform bounds. -/
structure ContinuationLimits (H : ℕ → ℕ) where
  honest : G.History → I → ℝ
  reply : G.History → I → ℝ
  subsequence : ℕ → ℕ
  increasing : StrictMono subsequence
  honest_tendsto : ∀ h i,
    Tendsto (fun k ↦ honestAccount Q hθ σ (H (subsequence k)) h i) atTop (𝓝 (honest h i))
  reply_tendsto : ∀ h i,
    Tendsto (fun k ↦ replyAccount Q σ (H (subsequence k)) h i) atTop (𝓝 (reply h i))
  honest_bound : ∀ h i, |honest h i| ≤ G.rewardBound
  reply_bound : ∀ h i, |reply h i| ≤ G.rewardBound

/-- Countably many honest and deviation accounts admit one common
subsequence. The indices include null but feasible public histories. -/
theorem exists_continuationLimits (H : ℕ → ℕ) :
    Nonempty (ContinuationLimits Q hθ σ H) := by
  classical
  let A := G.History × I × Bool
  let B := {u : A → ℝ | ∀ a, u a ∈ Icc (-G.rewardBound) G.rewardBound}
  let x (k : ℕ) (a : A) :=
    if a.2.2 then replyAccount Q σ (H k) a.1 a.2.1 else honestAccount Q hθ σ (H k) a.1 a.2.1
  have hcompact : IsCompact B :=
    isCompact_pi_infinite (s := fun _ : A ↦ Icc (-G.rewardBound) G.rewardBound)
      (fun _ ↦ isCompact_Icc)
  have hmem (k : ℕ) : x k ∈ B := by
    intro a
    apply abs_le.mp
    by_cases ha : a.2.2 = true
    · simp only [x, ha, ite_true]
      exact replyAccount_bound Q hθ σ _ _ _
    · simp only [x, ite_eq_right ha]
      exact honestAccount_bound Q hθ σ _ _ _
  obtain ⟨u, hu, φ, hm, hφ⟩ := hcompact.isSeqCompact hmem
  refine ⟨⟨fun h i ↦ u (h, i, false), fun h i ↦ u (h, i, true), φ, hm, ?_, ?_, ?_, ?_⟩⟩
  · intro h i
    exact tendsto_pi_nhds.1 hφ (h, i, false)
  · intro h i
    exact tendsto_pi_nhds.1 hφ (h, i, true)
  · intro h i
    exact abs_le.mpr (hu (h, i, false))
  · intro h i
    exact abs_le.mpr (hu (h, i, true))

theorem ContinuationLimits.honest_le_reply {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (h : G.History) (i : I) :
    L.honest h i ≤ L.reply h i :=
  le_of_tendsto_of_tendsto' (L.honest_tendsto h i) (L.reply_tendsto h i)
    (fun k ↦ honestAccount_le_replyAccount Q hθ σ (H (L.subsequence k)) h i)

/-- If regret was small on the chosen horizons, the limiting accounts at
the root retain that same bound against all finite-horizon deviations. -/
theorem ContinuationLimits.root_regret {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H)
    (s : S) (e : ℝ)
    (regret : ∀ k i (τ : G.Strategy i), Q.expectedAverageFrom hθ (Game.History.initial s)
      (G.revise σ i τ) i (H k) ≤ Q.expectedAverageFrom hθ (Game.History.initial s) σ i (H k) + e)
    (i : I) : L.reply (Game.History.initial s) i ≤ L.honest (Game.History.initial s) i + e := by
  apply le_of_tendsto_of_tendsto' (L.reply_tendsto _ i)
    ((L.honest_tendsto _ i).add tendsto_const_nhds)
  intro k
  rw [replyAccount_attains Q hθ σ, honestAccount, Game.History.length_initial, Nat.sub_zero]
  exact regret _ i _

/-- An eventual off-path response floor is inherited by the limiting
deviation account at every feasible public record. -/
theorem ContinuationLimits.reply_ge_floor {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H)
    (hH : Tendsto H atTop atTop) (floor : I → S → ℝ)
    (lower : ∀ e > 0, ∃ T : ℕ, ∀ n ≥ T, ∀ h i, ∃ τ : G.Strategy i,
      floor i h.current - e ≤ Q.expectedAverageFrom hθ h (G.revise σ i τ) i n)
    (h : G.History) (i : I) :
    floor i h.current ≤ L.reply h i := by
  have htime : Tendsto (fun k ↦ H (L.subsequence k) - h.length) atTop atTop :=
    (tendsto_sub_atTop_nat h.length).comp (hH.comp L.increasing.tendsto_atTop)
  by_contra! hbad
  have he : 0 < (floor i h.current - L.reply h i) / 2 := by linarith
  obtain ⟨T, hT⟩ := lower _ he
  have hfloor : floor i h.current - (floor i h.current - L.reply h i) / 2 ≤ L.reply h i := by
    apply ge_of_tendsto (L.reply_tendsto h i)
    filter_upwards [(tendsto_atTop.1 htime) T] with k hk
    obtain ⟨τ, hτ⟩ := hT _ hk h i
    exact hτ.trans (adaptiveAverage_le_replyAccount Q hθ σ _ _ _ τ)
  linarith only [hfloor, hbad]

/-- Expectation of a continuation over the adaptive successor row. -/
def rowContinuation (h : G.History) (f : G.History → ℝ)
    (a : G.JointAction h.current) : ℝ :=
  ∑ t, (Q.row h a t).toReal * feasibleContinuation G h f a t

omit [Fintype I] [Fintype S] in
private theorem continuation_shift (h : G.History) (n : ℕ)
    (total : ℕ → G.History → ℝ) (hz : ∀ h', total 0 h' = 0)
    (a : G.JointAction h.current) (t : S) :
    feasibleContinuation G h (total n) a t =
      n * feasibleContinuation G h
        (fun h' ↦ ((h.length + (n + 1) - h'.length : ℕ) : ℝ)⁻¹ *
          total (h.length + (n + 1) - h'.length) h') a t := by
  classical
  unfold feasibleContinuation
  split_ifs with he
  · dsimp only
    rw [Game.History.length_extend, show h.length + (n + 1) - (h.length + 1) = n by omega]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hz]
    · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  · rw [mul_zero]

omit [Fintype I] in
private theorem rowContinuation_shift (h : G.History) (n : ℕ)
    (total : ℕ → G.History → ℝ) (hz : ∀ h', total 0 h' = 0)
    (a : G.JointAction h.current) :
    rowContinuation Q h (total n) a = n * rowContinuation Q h
      (fun h' ↦ ((h.length + (n + 1) - h'.length : ℕ) : ℝ)⁻¹ *
        total (h.length + (n + 1) - h'.length) h') a := by
  unfold rowContinuation
  simp_rw [continuation_shift h n total hz]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private theorem normalize_stage (n : ℕ) (g v : ℝ) :
    ((n + 1 : ℝ)⁻¹) * (g + n * v) =
      (n + 1 : ℝ)⁻¹ * g + (1 - (n + 1 : ℝ)⁻¹) * v := by
  field_simp
  ring

open scoped Classical in
/-- Exact finite-deadline recursion for honest adaptive continuation payoffs. -/
theorem honestAccount_succ (n : ℕ) (h : G.History) (i : I) :
    let N := h.length + (n + 1)
    honestAccount Q hθ σ N h i =
      ∑ a, (G.jointPMF σ h a).toReal *
        (((n + 1 : ℝ)⁻¹) * G.reward i h.current a +
          (1 - (n + 1 : ℝ)⁻¹) * rowContinuation Q h (fun h' ↦ honestAccount Q hθ σ N h' i) a) := by
  dsimp only
  rw [honestAccount, show h.length + (n + 1) - h.length = n + 1 by omega,
    RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.historyTotal_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_succ, mul_left_comm]
  change _ * ((n + 1 : ℝ)⁻¹ * (G.reward i h.current a +
    rowContinuation Q h (Q.historyTotal hθ σ i n) a)) = _
  rw [rowContinuation_shift Q h n (Q.historyTotal hθ σ i)
    (Q.historyTotal_zero hθ σ i) a, normalize_stage]
  simp only [honestAccount, RelativeRows.expectedAverage_eq_historyTotal]

/-- Each pure current override gives a lower bound on the optimal
finite-deadline deviation account. -/
theorem replyAccount_succ_ge (n : ℕ) (h : G.History) (i : I) (b : G.Action i h.current) :
    let N := h.length + (n + 1)
    pureScore σ i h (fun a ↦
      ((n + 1 : ℝ)⁻¹) * G.reward i h.current a +
        (1 - (n + 1 : ℝ)⁻¹) * rowContinuation Q h (fun h' ↦ replyAccount Q σ N h' i) a) b ≤
      replyAccount Q σ N h i := by
  classical
  dsimp only
  let f (a : G.JointAction h.current) :=
    G.reward i h.current a + rowContinuation Q h (bestTotal Q σ i n) a
  have hm : pureScore σ i h f b ≤ bestTotal Q σ i (n + 1) h := by
    rw [bestTotal]
    exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self b)
  have eq (a : G.JointAction h.current) :
      ((n + 1 : ℝ)⁻¹) * f a =
      ((n + 1 : ℝ)⁻¹) * G.reward i h.current a +
        (1 - (n + 1 : ℝ)⁻¹) * rowContinuation Q h
          (fun h' ↦ replyAccount Q σ (h.length + (n + 1)) h' i) a := by
    dsimp only [f]
    rw [rowContinuation_shift Q h n (bestTotal Q σ i) (fun _ ↦ rfl) a, normalize_stage]
    rfl
  have lifted := mul_le_mul_of_nonneg_left hm (show 0 ≤ ((n + 1 : ℝ)⁻¹) by positivity)
  rw [replyAccount, show h.length + (n + 1) - h.length = n + 1 by omega, Nat.cast_succ]
  refine le_trans (le_of_eq ?_) lifted
  unfold pureScore
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ ↦ by rw [mul_left_comm, eq])

omit [Fintype I] in
private theorem rowContinuation_tendsto {f : ℕ → G.History → ℝ} (v : G.History → ℝ)
    (hf : ∀ h, Tendsto (fun n ↦ f n h) atTop (𝓝 (v h))) (h : G.History)
    (a : G.JointAction h.current) :
    Tendsto (fun n ↦ rowContinuation Q h (f n) a) atTop (𝓝 (rowContinuation Q h v a)) := by
  unfold rowContinuation
  apply tendsto_finsetSum
  intro t _
  apply Tendsto.const_mul
  unfold feasibleContinuation
  split_ifs with ht
  · exact hf _
  · exact tendsto_const_nhds

private theorem discountCoeff_vanishes (H : ℕ → ℕ) (time : Tendsto H atTop atTop) (k₀ : ℕ) :
    Tendsto (fun k ↦ ((H k - k₀ : ℕ) + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact hh.comp ((tendsto_sub_atTop_nat k₀).comp time)

open scoped Classical in
/-- The honest account is harmonic over the full feasible public-history tree. -/
theorem ContinuationLimits.honest_step {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H)
    (time : Tendsto H atTop atTop) (h : G.History) (i : I) :
    L.honest h i = ∑ a, (G.jointPMF σ h a).toReal *
      rowContinuation Q h (fun h' ↦ L.honest h' i) a := by
  let N (k : ℕ) := H (L.subsequence k)
  let n (k : ℕ) := N k - (h.length + 1)
  let δ (k : ℕ) := ((n k : ℝ) + 1)⁻¹
  have htime : Tendsto N atTop atTop := time.comp L.increasing.tendsto_atTop
  have hd : Tendsto δ atTop (𝓝 0) := discountCoeff_vanishes N htime (h.length + 1)
  have hone : Tendsto (fun k ↦ 1 - δ k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  let s (k : ℕ) (a : G.JointAction h.current) :=
    δ k * G.reward i h.current a + (1 - δ k) *
      rowContinuation Q h (fun h' ↦ honestAccount Q hθ σ (N k) h' i) a
  have hs (a : G.JointAction h.current) : Tendsto (fun k ↦ s k a) atTop
      (𝓝 (rowContinuation Q h (fun h' ↦ L.honest h' i) a)) := by
    simpa only [zero_mul, one_mul, zero_add] using (hd.mul_const (G.reward i h.current a)).add
      (hone.mul (rowContinuation_tendsto Q _ (fun h' ↦ L.honest_tendsto h' i) h a))
  have hsum : Tendsto (fun k ↦ ∑ a, (G.jointPMF σ h a).toReal * s k a) atTop (𝓝 _) :=
    tendsto_finsetSum _ fun a _ ↦ (hs a).const_mul _
  have he : (fun k ↦ honestAccount Q hθ σ (N k) h i) =ᶠ[atTop]
      (fun k ↦ ∑ a, (G.jointPMF σ h a).toReal * s k a) := by
    filter_upwards [(tendsto_atTop.1 htime) (h.length + 1)] with k hk
    have eq : h.length + (n k + 1) = N k := by dsimp [n]; omega
    have hstep := honestAccount_succ Q hθ σ (n k) h i
    dsimp only at hstep
    rw [eq] at hstep
    exact hstep
  exact tendsto_nhds_unique (L.honest_tendsto h i) (hsum.congr' he.symm)

/-- A pure unilateral override followed by the reply account cannot
exceed the reply account at the parent. This is the Bellman inequality
used to bound the finite stopping-tree ceilings. -/
theorem ContinuationLimits.reply_step {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H)
    (time : Tendsto H atTop atTop) (h : G.History) (i : I) (b : G.Action i h.current) :
    pureScore σ i h (fun a ↦ rowContinuation Q h (fun h' ↦ L.reply h' i) a) b ≤ L.reply h i := by
  classical
  let N (k : ℕ) := H (L.subsequence k)
  let n (k : ℕ) := N k - (h.length + 1)
  let δ (k : ℕ) := ((n k : ℝ) + 1)⁻¹
  have htime : Tendsto N atTop atTop := time.comp L.increasing.tendsto_atTop
  have hd : Tendsto δ atTop (𝓝 0) := discountCoeff_vanishes N htime (h.length + 1)
  have hone : Tendsto (fun k ↦ 1 - δ k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  let s (k : ℕ) (a : G.JointAction h.current) :=
    δ k * G.reward i h.current a + (1 - δ k) *
      rowContinuation Q h (fun h' ↦ replyAccount Q σ (N k) h' i) a
  have hs (a : G.JointAction h.current) : Tendsto (fun k ↦ s k a) atTop
      (𝓝 (rowContinuation Q h (fun h' ↦ L.reply h' i) a)) := by
    simpa only [zero_mul, one_mul, zero_add] using (hd.mul_const (G.reward i h.current a)).add
      (hone.mul (rowContinuation_tendsto Q _ (fun h' ↦ L.reply_tendsto h' i) h a))
  have hsum : Tendsto (fun k ↦ pureScore σ i h (s k) b) atTop
      (𝓝 (pureScore σ i h (fun a ↦ rowContinuation Q h (fun h' ↦ L.reply h' i) a) b)) := by
    unfold pureScore
    exact tendsto_finsetSum _ fun a _ ↦ (hs a).const_mul _
  apply le_of_tendsto_of_tendsto hsum (L.reply_tendsto h i)
  filter_upwards [(tendsto_atTop.1 htime) (h.length + 1)] with k hk
  have eq : h.length + (n k + 1) = N k := by dsimp [n]; omega
  have hstep := replyAccount_succ_ge Q σ (n k) h i b
  dsimp only at hstep
  rw [eq] at hstep
  exact hstep

/-- The exact adaptive witness supplies simultaneous continuation limits,
with small root regret. A single row rule and profile are fixed before the
horizon sequence and its common subsequence are selected. -/
theorem adaptiveWitnesses_has_accounts (s : S) (witnesses : AdaptiveWitnesses G s)
    (θ : ℝ≥0∞) (positive : 0 < θ) (small : θ < 1 / 2) (e : ℝ) (he : 0 < e) :
    let hθ : θ < 1 := small.trans (by norm_num)
    ∃ (Q : RelativeRows G θ) (σ : G.Profile) (H : ℕ → ℕ)
      (L : ContinuationLimits Q hθ σ H), Tendsto H atTop atTop ∧
        ∀ i, L.reply (Game.History.initial s) i ≤ L.honest (Game.History.initial s) i + e := by
  obtain ⟨Q, σ, hex⟩ := witnesses θ positive small e he
  choose H hH hregret using hex
  have htime : Tendsto H atTop atTop :=
    tendsto_atTop.2 (fun N ↦ (eventually_ge_atTop N).mono fun k hk ↦ hk.trans (hH k))
  let hθ : θ < 1 := small.trans (by norm_num)
  obtain ⟨L⟩ := exists_continuationLimits Q hθ σ H
  exact ⟨Q, σ, H, L, htime, ContinuationLimits.root_regret Q hθ σ L s e hregret⟩

#print axioms exists_continuationLimits
#print axioms ContinuationLimits.root_regret
#print axioms ContinuationLimits.reply_ge_floor
#print axioms ContinuationLimits.honest_step
#print axioms ContinuationLimits.reply_step
#print axioms adaptiveWitnesses_has_accounts

end

end DeterministicGame
