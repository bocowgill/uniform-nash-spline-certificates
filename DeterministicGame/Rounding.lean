module

public import DeterministicGame.BlockPayoffs
public import DeterministicGame.Target
public import DeterministicGame.UniformTransfer

/-! # Removing the integer reward approximation -/

@[expose] public section

open StochasticGame MeasureTheory Set

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

/-- Expected finite average of a bounded stage observable under the same dynamics. -/
def observableAverage (s : S) (σ : G.Profile) (N : ℕ) (f : G.Turn → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ x, f x ∂marginal G (Game.History.initial s) σ k

private theorem observable_affine (s : S) (σ : G.Profile) (N : ℕ) (hN : 0 < N)
    (f : G.Turn → ℝ) (C B R : ℝ) (bounded : ∀ x, ‖f x‖ ≤ R) :
    observableAverage G s σ N (fun x ↦ C * f x - B) =
      C * observableAverage G s σ N f - B := by
  have eq (k : ℕ) :
      (∫ x, C * f x - B ∂marginal G (Game.History.initial s) σ k) =
        C * (∫ x, f x ∂marginal G (Game.History.initial s) σ k) - B := by
    have hi : Integrable f (marginal G (Game.History.initial s) σ k) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable R
        (Filter.Eventually.of_forall bounded)
    rw [integral_sub (hi.const_mul C) (integrable_const B), integral_const_mul]
    simp
  unfold observableAverage
  simp_rw [eq]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

private theorem observable_error (s : S) (σ : G.Profile) (N : ℕ) (hN : 0 < N)
    (f g : G.Turn → ℝ) (R δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ R)
    (hfg : ∀ x, |f x - g x| ≤ δ) :
    |observableAverage G s σ N f - observableAverage G s σ N g| ≤ δ := by
  have one (k : ℕ) :
      |(∫ x, f x ∂marginal G (Game.History.initial s) σ k) -
        (∫ x, g x ∂marginal G (Game.History.initial s) σ k)| ≤ δ := by
    let μ := marginal G (Game.History.initial s) σ k
    have hif : Integrable f μ :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable R
        (Filter.Eventually.of_forall hf)
    have hig : Integrable g μ := by
      apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (R + δ)
      apply Filter.Eventually.of_forall
      intro x
      have ht := abs_sub_le (g x) (f x) (0 : ℝ)
      simp only [sub_zero] at ht
      rw [abs_sub_comm (g x) (f x)] at ht
      have hh := hf x
      rw [Real.norm_eq_abs] at hh ⊢
      linarith only [ht, hh, hfg x]
    rw [← integral_sub hif hig, abs_le]
    constructor
    · have hb := integral_mono (μ := μ) (integrable_const (-δ)) (hif.sub hig)
        (fun x ↦ (abs_le.mp (hfg x)).1)
      simpa using hb
    · have hb := integral_mono (μ := μ) (hif.sub hig) (integrable_const δ)
        (fun x ↦ (abs_le.mp (hfg x)).2)
      simpa using hb
  unfold observableAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, δ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ ↦ one k)
    _ = δ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]

variable (next : G.Stage → S)
  (hnext : ∀ z : G.Stage, G.transition z.1 z.2 = PMF.pure (next z))

private def normalScale : ℝ := (2 * G.rewardBound + 1) * ((Fintype.card I : ℝ) + 1)

private def normalReward (z : G.Stage) (i : I) : ℝ :=
  (G.reward i z.1 z.2 + G.rewardBound) / normalScale G

private theorem normalScale_pos : 0 < normalScale G := by
  unfold normalScale
  have := G.rewardBound_nonneg
  positivity

private theorem normal_nonneg (z : G.Stage) (i : I) : 0 ≤ normalReward G z i := by
  apply div_nonneg _ (normalScale_pos G).le
  have hb := G.norm_stageReward_le i (⟨Game.History.initial z.1, z.2⟩ : G.Turn)
  rw [Real.norm_eq_abs] at hb
  change |G.reward i z.1 z.2| ≤ G.rewardBound at hb
  linarith only [(abs_le.mp hb).1]

private theorem normal_total (z : G.Stage) : ∑ i, normalReward G z i ≤ 1 := by
  unfold normalReward
  rw [← Finset.sum_div]
  apply (div_le_one (normalScale_pos G)).2
  have hB := G.rewardBound_nonneg
  have h (i : I) : G.reward i z.1 z.2 + G.rewardBound ≤ 2 * G.rewardBound + 1 := by
    have hb := G.norm_stageReward_le i (⟨Game.History.initial z.1, z.2⟩ : G.Turn)
    rw [Real.norm_eq_abs] at hb
    change |G.reward i z.1 z.2| ≤ G.rewardBound at hb
    linarith only [(abs_le.mp hb).2]
  calc
    _ ≤ ∑ _i : I, (2 * G.rewardBound + 1) := Finset.sum_le_sum fun i _ ↦ h i
    _ ≤ normalScale G := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, normalScale]
      nlinarith only [hB]

/-- The prize game's scaled complete-block average is uniformly close to the
original expected average, for every encoded profile and positive source horizon. -/
private theorem prize_approximation (d : ℕ) (s : S) (i : I) (N : ℕ) (hN : 0 < N) :
    let count (z : G.Stage) := withResidual (d + 1) (tickets (d + 1) (normalReward G z))
    let hc (z : G.Stage) := withResidual_total (d + 1) _ (tickets_total_le _ _
      (normal_nonneg G z) (normal_total G z))
    let schedule (z : G.Stage) := scheduleOf (count z) (d + 1) (hc z)
    let E := encoded G next d schedule
    ∀ π : E.Profile,
      |G.expectedAverage s (projectProfile G next d schedule hnext π) i N -
        (normalScale G * E.expectedAverage (.inl s) π (some i) (N * (d + 1)) -
          G.rewardBound)| ≤ normalScale G / (d + 1 : ℕ) := by
  classical
  dsimp only
  let count (z : G.Stage) := withResidual (d + 1) (tickets (d + 1) (normalReward G z))
  let hc (z : G.Stage) := withResidual_total (d + 1) _ (tickets_total_le _ _
    (normal_nonneg G z) (normal_total G z))
  let schedule (z : G.Stage) := scheduleOf (count z) (d + 1) (hc z)
  let E := encoded G next d schedule
  intro π
  let σ := projectProfile G next d schedule hnext π
  let f (x : G.Turn) := (count x.stage (some i) : ℝ) / (d + 1 : ℕ)
  have hrpos := normalScale_pos G
  have hdpos : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  have approx (x : G.Turn) : 0 ≤ normalReward G x.stage i - f x ∧
      normalReward G x.stage i - f x < 1 / (d + 1 : ℕ) :=
    ticket_precision (Nat.succ_pos d) _ _ (normal_nonneg G _ _)
  have fbound (x : G.Turn) : ‖f x‖ ≤ 1 := by
    have hf : 0 ≤ f x := by dsimp [f]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf]
    apply le_trans (sub_nonneg.mp (approx x).1)
    have hsum := normal_total G x.stage
    exact (Finset.single_le_sum (fun j _ ↦ normal_nonneg G x.stage j)
      (Finset.mem_univ i)).trans hsum
  have enc_avg : E.expectedAverage (.inl s) π (some i) (N * (d + 1)) =
      observableAverage G s σ N f := by
    have he := complete_block_payoffs G next d hnext count hc s (some i) N π
    change E.expectedAverage _ _ _ _ = _ at he
    rw [he]
    unfold observableAverage
    simp only [f, integral_div, ← Finset.sum_div, Nat.cast_mul]
    field_simp
    rfl
  rw [enc_avg, ← observable_affine G s σ N hN f (normalScale G) G.rewardBound 1 fbound]
  change |G.expectedAverageFrom _ σ i N - _| ≤ _
  rw [expectedAverage_eq_marginals]
  change |observableAverage G s σ N (G.stageReward i) -
    observableAverage G s σ N (fun x ↦ normalScale G * f x - G.rewardBound)| ≤ _
  apply observable_error _ _ _ _ hN _ _ G.rewardBound _ (G.norm_stageReward_le i)
  intro x
  have eq : G.stageReward i x - (normalScale G * f x - G.rewardBound) =
      normalScale G * (normalReward G x.stage i - f x) := by
    unfold normalReward
    change _ = normalScale G * ((G.stageReward i x + G.rewardBound) / normalScale G - f x)
    field_simp [hrpos.ne']
    ring
  rw [eq, abs_of_nonneg (mul_nonneg hrpos.le (approx x).1)]
  exact (mul_le_mul_of_nonneg_left (approx x).2.le hrpos.le).trans_eq (by ring)

#print axioms prize_approximation

set_option maxHeartbeats 1000000 in
/-- The unit-prize restriction is equivalent to deterministic-transition existence. -/
theorem unit_prize_implies_deterministic (hunit : UniversalUnitPrize) :
    UniversalDeterministic := by
  classical
  intro I S _ _ G hdet
  choose next hnext using fun z : G.Stage ↦ hdet z.1 z.2
  have local_witness (ε : ℝ) (hε : 0 < ε) :
      ∃ (σ : G.Profile) (v : I → S → ℝ), Uniform G.expectedAverage σ v ε := by
    let C := normalScale G
    let B := G.rewardBound
    have hp : 0 < C := normalScale_pos G
    obtain ⟨d, hd⟩ := exists_nat_gt (4 * C / ε)
    have hD : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
    have hδ : C / (d + 1 : ℕ) < ε / 4 := by
      have h := (div_lt_iff₀ hε).1 hd
      apply (div_lt_iff₀ hD).2
      push_cast
      nlinarith only [h, hε]
    let count (z : G.Stage) := withResidual (d + 1) (tickets (d + 1) (normalReward G z))
    let hc (z : G.Stage) := withResidual_total (d + 1) _ (tickets_total_le _ _
      (normal_nonneg G z) (normal_total G z))
    let schedule (z : G.Stage) := scheduleOf (count z) (d + 1) (hc z)
    let E := encoded G next d schedule
    let proj := projectProfile G next d schedule hnext
    let η := ε / (4 * C)
    have hη : 0 < η := by dsimp [η]; positivity
    have hCη : C * η = ε / 4 := by
      dsimp [η]
      field_simp
    obtain ⟨u, hu⟩ := encoded_uniform_of_universal G next d schedule hunit
    obtain ⟨π, _, H, hH, hw⟩ := hu η hη
    refine ⟨proj π, fun i s ↦ C * u (some i) (.inl s) - B,
      H, hH, fun s i N hHN ↦ ?_⟩
    have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (hH.trans hHN)
    have hND : H ≤ N * (d + 1) := hHN.trans (by
      simpa using Nat.mul_le_mul_left N (Nat.succ_le_succ (Nat.zero_le d)))
    obtain ⟨mean, dev⟩ := hw (.inl s) (some i) (N * (d + 1)) hND
    have error (ρ : E.Profile) :
        |G.expectedAverage s (proj ρ) i N -
          (C * E.expectedAverage (.inl s) ρ (some i) (N * (d + 1)) - B)| ≤
          C / (d + 1 : ℕ) :=
      prize_approximation G next hnext d s i N hN ρ
    constructor
    · have shift : |(C * E.expectedAverage (.inl s) π (some i) (N * (d + 1)) - B) -
          (C * u (some i) (.inl s) - B)| ≤ ε / 4 := by
        rw [show (C * E.expectedAverage (.inl s) π (some i) (N * (d + 1)) - B) -
            (C * u (some i) (.inl s) - B) =
            C * (E.expectedAverage (.inl s) π (some i) (N * (d + 1)) -
              u (some i) (.inl s)) by ring, abs_mul, abs_of_pos hp, ← hCη]
        exact mul_le_mul_of_nonneg_left mean hp.le
      have ht := abs_sub_le (G.expectedAverage s (proj π) i N)
        (C * E.expectedAverage (.inl s) π (some i) (N * (d + 1)) - B)
        (C * u (some i) (.inl s) - B)
      linarith only [ht, error π, shift, hδ, hε]
    · intro τ
      let τ' := liftPolicy G next d schedule hnext i (π (some i)) τ
      have hproject : proj (E.revise π (some i) τ') = revise (proj π) i τ :=
        project_revise G next d schedule hnext π i τ
      have herr := error (E.revise π (some i) τ')
      rw [hproject] at herr
      have hs := mul_le_mul_of_nonneg_left (dev τ') hp.le
      linarith only [(abs_le.mp herr).2, (abs_le.mp (error π)).1, hs, hδ, hCη, hε]
  have bounded (s : S) (σ : G.Profile) (i : I) (N : ℕ) :
      |G.expectedAverage s σ i N| ≤ G.rewardBound := by
    simpa only [Real.norm_eq_abs] using G.norm_expectedAverage_le s σ i N
  obtain ⟨v, hv⟩ := extract_target G.expectedAverage G.rewardBound bounded local_witness
  exact ⟨v, fun ε hε ↦
    let ⟨σ, hσ⟩ := hv ε hε
    ⟨σ, trivial, hσ⟩⟩

theorem deterministic_iff_unit_prize : UniversalDeterministic ↔ UniversalUnitPrize :=
  ⟨deterministic_implies_unit_prize, unit_prize_implies_deterministic⟩

#print axioms deterministic_iff_unit_prize

end

end DeterministicGame
