module

public import CertificatePayoffs.FixedProfileTrees
public import CertificatePayoffs.SpecifiedPayoff
public import DeterministicGame.NominalRegionalController
public import DeterministicGame.SmoothNominalPrice
public import DeterministicGame.TransportedRow

/-! # Soundness and smooth existence of nominal Bellman certificates -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal ContDiff Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- A lower Bellman certificate on bounded continuation payoffs in the original game.
The successors of every pure joint action are part of the comparison. -/
structure NominalLowerCertificate (G : Game I S) (M : ℝ) (m : I → S → ℝ) where
  price : S → (I → ℝ) → ℝ
  timeout_le : ∀ s w, feasibleCeiling M m s w →
    price s w ≤ 1 + ∑ i, (w i - m i s)
  good_le : ∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
    feasibleCeiling M m s w → (∀ i, z.2 i ≤ w i) → price s w ≤ ∑ i, (w i - z.1 i)
  step : ∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
    feasibleCeiling M m s w → (∀ a, feasibleCeiling M m a.2 (Z a)) →
    (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
    price s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
      nominalTreeMean G s σ (fun a ↦ price a.2 (Z a))

omit [Fintype I] [Fintype S] in
private theorem zero_row (Q : RelativeRows G 0)
    (h : G.History) (a : G.JointAction h.current) (t : S) :
    Q.row h a t = G.transition h.current a t := by
  apply le_antisymm
  · simpa only [add_zero, one_mul] using Q.upper h a t
  · simpa only [tsub_zero, one_mul] using Q.lower h a t

/-- At zero tolerance, a statewise comparison induces the historywise comparison
needed for the finite actual tree. Impossible outcomes are assigned the floor. -/
def NominalLowerCertificate.toRegional {M : ℝ} {m : I → S → ℝ}
    (cert : NominalLowerCertificate G M m) (hm : ∀ i t, |m i t| ≤ M) :
    RegionalLowerCertificate G 0 M m where
  price := cert.price
  timeout_le := cert.timeout_le
  good_le := by
    simpa only [ENNReal.toReal_zero] using cert.good_le
  step := by
    classical
    intro Q σ h w Z hw hZ cap
    let σ₀ := stateProductProfile (fun j ↦ σ j h)
    let child (a : TreeOutcome G h.current) : I → ℝ :=
      if ha : G.transition h.current a.1 a.2 ≠ 0 then Z (h.extend a.1 a.2 ha)
      else fun i ↦ m i a.2
    have child_mem (a : TreeOutcome G h.current) : feasibleCeiling M m a.2 (child a) := by
      by_cases ha : G.transition h.current a.1 a.2 ≠ 0
      · simp only [child, dite_eq_left ha]
        exact hZ (h.extend a.1 a.2 ha)
      · simp only [child, dite_eq_right ha]
        exact fun i ↦ ⟨(abs_le.1 (hm i a.2)).1, le_rfl, (abs_le.1 (hm i a.2)).2⟩
    have row (f : G.History → ℝ) (b : TreeOutcome G h.current → ℝ)
        (agree : ∀ a t (ht : G.transition h.current a t ≠ 0),
          b (a,t) = f (h.extend a t ht)) (a : G.JointAction h.current) :
        (∑ t, (G.transition h.current a t).toReal * b (a,t)) = rowContinuation Q h f a := by
      unfold rowContinuation
      apply Finset.sum_congr rfl
      intro t _
      rw [zero_row Q]
      by_cases ht : G.transition h.current a t ≠ 0
      · rw [agree a t ht, feasibleContinuation, dite_eq_left ht]
      · simp [not_ne_iff.mp ht]
    have mean (f : G.History → ℝ) (b : TreeOutcome G h.current → ℝ)
        (agree : ∀ a t (ht : G.transition h.current a t ≠ 0),
          b (a,t) = f (h.extend a t ht)) :
        nominalTreeMean G h.current σ₀ b = honestBellman Q σ h f := by
      have ratio (a : TreeOutcome G h.current) : rowRatio Q h a = 1 := by
        by_cases ht : G.transition h.current a.1 a.2 = 0
        · simp [rowRatio, ht]
        · rw [rowRatio, ite_eq_right ht, zero_row Q, div_self]
          exact (ENNReal.toReal_pos ht ((G.transition h.current a.1).apply_ne_top a.2)).ne'
      rw [← outcomeNominalMass_mean σ h b]
      simpa only [ratio, mul_one] using transportedMean_eq Q σ h (by simp) f b agree
    have agree (a t) (ht : G.transition h.current a t ≠ 0) :
        child (a,t) = Z (h.extend a t ht) := by
      simp only [child, dite_eq_left ht]
    have own (i : I) :
        nominalTreeCeiling G h.current σ₀ (fun a ↦ child a i) i ≤ w i := by
      unfold nominalTreeCeiling
      simp only [σ₀, stateProductProfile_initial, row (fun k ↦ Z k i)
        (fun a ↦ child a i) (fun a t ht ↦ congrFun (agree a t ht) i)]
      exact cap i
    have comp := cert.step h.current w σ₀ child hw child_mem own
    have meanChild (i : I) :
        nominalTreeMean G h.current σ₀ (fun a ↦ child a i) =
          honestBellman Q σ h (fun k ↦ Z k i) :=
      mean _ _ (fun a t ht ↦ congrFun (agree a t ht) i)
    have meanPrice :
        nominalTreeMean G h.current σ₀ (fun a ↦ cert.price a.2 (child a)) =
          honestBellman Q σ h (fun k ↦ cert.price k.current (Z k)) :=
      mean _ _ (fun a t ht ↦ by rw [agree a t ht, Game.History.current_extend])
    simp only [meanChild, meanPrice] at comp
    exact comp

/-- A positive bounded certificate rules out the specified payoff against
the full class of unilateral behavioral deviations. -/
theorem no_uniformAtPayoff_of_positive_nominal_certificate
    {M : ℝ} {m : I → S → ℝ} (s : S) (v : I → ℝ)
    (hM : G.rewardBound < M)
    (physical : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)))
    (cert : NominalLowerCertificate G M m) (gap : ℝ) (gap_pos : 0 < gap)
    (positive : ∀ w, feasibleCeiling M m s w → gap ≤ cert.price s w + dist w v) :
    ¬ UniformAtPayoff G s v := by
  intro witness
  obtain ⟨discount, finite⟩ := zero_table_common_limits m physical
  have hm (i : I) (t : S) : |m i t| ≤ M :=
    (augmented_limit_abs_le (by simp : (0 : ℝ≥0∞) < 1) i (m i) (discount i) t).trans hM.le
  let C := 1 + (Fintype.card I : ℝ) * (7 + 2 * G.rewardBound)
  let D := 5 + 2 * G.rewardBound
  have R := G.rewardBound_nonneg
  have CD : 0 < C + D := by dsimp [C, D]; positivity
  obtain ⟨e, he, hsmall⟩ :=
    exists_between (lt_min (show 0 < (M - G.rewardBound) / 2 by linarith only [hM])
      (div_pos gap_pos CD))
  have hreward : G.rewardBound + 2 * e < M := by linarith only [hsmall.trans_le (min_le_left _ _)]
  have hgap : (C + D) * e < gap := by
    calc
      (C+D)*e < (C+D)*(gap/(C+D)) :=
        mul_lt_mul_of_pos_left (hsmall.trans_le (min_le_right _ _)) CD
      _ = gap := by field_simp
  obtain ⟨σ, H, _, play⟩ := witness e he
  obtain ⟨leaf, n, _, _, cost, close⟩ := exists_nominal_fixed_profile_tree s v σ H m M e he
    hreward discount finite (fun N hN i ↦ play i N hN)
  let Q := RelativeRows.nominal G
  let w (i : I) := truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.ceiling k i)
    (ceilingBellman Q σ i) n (Game.History.initial s)
  obtain ⟨hw, lower⟩ := certificate_le_adaptiveTreeCost_at_canonical Q (by simp) σ M m
    hM.le discount leaf (cert.toRegional hm) n s
  have distance : dist w v ≤ D * e := by
    apply (dist_pi_le_iff (by dsimp [D]; positivity)).2
    intro i
    rw [Real.dist_eq]
    exact (close i).1
  have hp := positive w hw
  change cert.price s w ≤ adaptiveTreeCost Q σ leaf n s at lower
  change adaptiveTreeCost Q σ leaf n s ≤ C * e at cost
  nlinarith only [hp, lower, cost, distance, hgap]

/-- The unpenalized positive margin excludes all uniform payoffs from the root. -/
theorem no_uniformAt_of_positive_nominal_certificate
    {M : ℝ} {m : I → S → ℝ} (s : S) (hM : G.rewardBound < M)
    (physical : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)))
    (cert : NominalLowerCertificate G M m) (gap : ℝ) (gap_pos : 0 < gap)
    (positive : ∀ w, feasibleCeiling M m s w → gap ≤ cert.price s w) :
    ¬ UniformAt G s := by
  rintro ⟨v, hv⟩
  exact no_uniformAtPayoff_of_positive_nominal_certificate s v hM physical cert gap gap_pos
    (fun w h ↦ (positive w h).trans (le_add_of_nonneg_right dist_nonneg)) hv

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.no_uniformAtPayoff_of_positive_nominal_certificate
#print axioms DeterministicGame.RegionalOccupation.no_uniformAt_of_positive_nominal_certificate
