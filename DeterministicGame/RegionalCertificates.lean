/- Modified for the rational spline certificate formalization. -/
module

public import DeterministicGame.AdaptiveSmallTrees
public import DeterministicGame.RegionalStability
public import DeterministicGame.AuditSimulation
public import DeterministicGame.AdaptiveCertificate

/-! # A regional lower certificate bounds the actual adaptive stopping cost -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

open scoped Classical in
def honestLinear (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History) :
    (G.History → ℝ) →ₗ[ℝ] ℝ where
  toFun := honestBellman Q σ h
  map_add' f g := by
    have he (a : G.JointAction h.current) (t : S) :
        feasibleContinuation G h (f+g) a t =
          feasibleContinuation G h f a t + feasibleContinuation G h g a t := by
      unfold feasibleContinuation
      split_ifs <;> simp only [Pi.add_apply, add_zero]
    simp only [honestBellman, rowContinuation, he, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    have he (a : G.JointAction h.current) (t : S) :
        feasibleContinuation G h (c • f) a t = c * feasibleContinuation G h f a t := by
      unfold feasibleContinuation
      split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_zero]
    simp only [honestBellman, rowContinuation, he, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

open scoped Classical in
private theorem ceilingBellman_const (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (h : G.History) (i : I) (v : ℝ) : ceilingBellman Q σ i h (fun _ ↦ v) = v := by
  have hz : ceilingBellman Q σ i h (fun _ ↦ 0) = 0 := by
    have hr (a : G.JointAction h.current) : rowContinuation Q h (fun _ ↦ 0) a = 0 := by
      unfold rowContinuation
      have he (t : S) : feasibleContinuation G h (fun _ ↦ 0) a t = 0 := by
        unfold feasibleContinuation
        split_ifs <;> rfl
      simp only [he, mul_zero, Finset.sum_const_zero]
    rw [ceilingBellman, funext hr]
    simp only [oneStepUpper, statePure_const, ciSup_const]
  simpa only [zero_add, hz] using ceilingBellman_add_const Q σ hθ i h (fun _ ↦ 0) v

open scoped Classical in
private theorem tableFloor_le_ceilingBellman (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (h : G.History) (i : I) (m : I → S → ℝ)
    (limit : Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i))) :
    m i h.current ≤ ceilingBellman Q σ i h (fun k ↦ m i k.current) := by
  obtain ⟨b, hb⟩ := table_floor_step G θ hθ.le hθ Q σ (m i) i h limit
  have he (a : G.JointAction h.current) :
      rowContinuation Q h (fun k ↦ m i k.current) a = ∑ t, (Q.row h a t).toReal * m i t := by
    unfold rowContinuation
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : G.transition h.current a t ≠ 0
    · rw [feasibleContinuation, dite_eq_left ht, Game.History.current_extend]
    · have hz := (Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp ht)
      simp [hz]
  rw [ceilingBellman, funext he]
  exact hb.trans (le_ciSup (Set.finite_range _).bddAbove b)

/-- The canonical ceilings lie in the box above the floor. -/
def feasibleCeiling (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : Prop :=
  ∀ i, -M ≤ w i ∧ m i s ≤ w i ∧ w i ≤ M

/-- A lower certificate for the relaxed menu. Its step applies to every
history-dependent rule and every set of child ceilings satisfying the
simultaneous pure deviation comparisons. -/
structure RegionalLowerCertificate (G : Game I S) (θ : ℝ≥0∞) (M : ℝ) (m : I → S → ℝ) where
  price : S → (I → ℝ) → ℝ
  timeout_le : ∀ s w, feasibleCeiling M m s w → price s w ≤ 1 + ∑ i, (w i - m i s)
  good_le : ∀ s C, s ∈ C → ∀ z ∈ regionalMenu G θ.toReal M C m, ∀ w,
    feasibleCeiling M m s w → (∀ i, z.2 i ≤ w i) → price s w ≤ ∑ i, (w i - z.1 i)
  step : ∀ (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History)
    (w : I → ℝ) (Z : G.History → I → ℝ),
    feasibleCeiling M m h.current w →
    (∀ k, feasibleCeiling M m k.current (Z k)) →
    (∀ i, ceilingBellman Q σ i h (fun k ↦ Z k i) ≤ w i) →
    price h.current w ≤
      (∑ i, (w i - honestBellman Q σ h (fun k ↦ Z k i))) +
      honestBellman Q σ h (fun k ↦ price k.current (Z k))

open scoped Classical in
theorem certificate_le_adaptiveTreeCost_at_canonical
    (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (M : ℝ) (m : I → S → ℝ) (hM : G.rewardBound ≤ M)
    (limits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (leaf : TerminalAssignment G θ.toReal M m) (cert : RegionalLowerCertificate G θ M m)
    (n : ℕ) (s : S) :
    let root := Game.History.initial (G := G) s
    let w (i : I) := truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.ceiling k i)
      (ceilingBellman Q σ i) n root
    feasibleCeiling M m s w ∧ cert.price s w ≤ adaptiveTreeCost Q σ leaf n s := by
  classical
  let w (j : ℕ) (h : G.History) (i : I) :=
    truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.ceiling k i) (ceilingBellman Q σ i) j h
  let v (j : ℕ) (h : G.History) (i : I) :=
    truncatedAccount (fun _ ↦ False) (fun k ↦ leaf.value k i) (honestBellman Q σ) j h
  let q (j : ℕ) (h : G.History) :=
    truncatedAccount (fun _ ↦ False) leaf.timeout (honestBellman Q σ) j h
  let cost (j : ℕ) (h : G.History) := q j h + ∑ i, (w j h i - v j h i)
  have mlo (h : G.History) (i : I) : -M ≤ m i h.current :=
    (neg_le_neg hM).trans (abs_le.mp (augmented_limit_abs_le hθ i (m i) (limits i) _)).1
  have mhi (h : G.History) (i : I) : m i h.current ≤ M :=
    (abs_le.mp (augmented_limit_abs_le hθ i (m i) (limits i) _)).2.trans hM
  have hw (j : ℕ) (h : G.History) : feasibleCeiling M m h.current (w j h) := by
    induction j generalizing h with
    | zero =>
      intro i
      change -M ≤ leaf.ceiling h i ∧ m i h.current ≤ leaf.ceiling h i ∧ leaf.ceiling h i ≤ M
      rcases leaf.valid h with ⟨_, he⟩ | ⟨_, C, hC, hz⟩
      · rw [he]
        exact ⟨mlo h i, le_rfl, mhi h i⟩
      · have he := regionalMenu_subset_orderedBox _ _ _ _ hz i
        exact ⟨he.1.trans he.2.1, regionalMenu_floor_le_cap hθ M C m limits _ hz _ hC i, he.2.2⟩
    | succ j ih =>
      intro i
      simp only [w, truncatedAccount, ite_false]
      have lo := (tableFloor_le_ceilingBellman Q hθ σ h i m (limits i)).trans
        (ceilingBellman_mono Q σ i h (fun k ↦ (ih k i).2.1))
      have hi := ceilingBellman_mono Q σ i h (fun k ↦ (ih k i).2.2)
      rw [ceilingBellman_const Q hθ σ h i M] at hi
      exact ⟨(mlo h i).trans lo, lo, hi⟩
  have heq (j : ℕ) (h : G.History) :
      cost (j+1) h = (∑ i, (w (j+1) h i - honestBellman Q σ h (fun k ↦ w j k i))) +
        honestBellman Q σ h (cost j) := by
    let E := honestLinear Q σ h
    change q (j+1) h + (∑ i, (w (j+1) h i - v (j+1) h i)) =
      (∑ i, (w (j+1) h i - E (fun k ↦ w j k i))) + E (cost j)
    have hc : cost j = q j + ∑ i, ((fun k ↦ w j k i) - (fun k ↦ v j k i)) := by
      funext k
      simp only [cost, Pi.add_apply, Finset.sum_apply, Pi.sub_apply]
    rw [hc, map_add, map_sum]
    simp only [map_sub, Finset.sum_sub_distrib]
    have hq : q (j+1) h = E (q j) := by simp only [q, truncatedAccount, ite_false]; rfl
    have hv (i : I) : v (j+1) h i = E (fun k ↦ v j k i) := by
      simp only [v, truncatedAccount, ite_false]
      rfl
    rw [hq, funext hv]
    ring
  have hbound (j : ℕ) (h : G.History) : cert.price h.current (w j h) ≤ cost j h := by
    induction j generalizing h with
    | zero =>
      change cert.price h.current (leaf.ceiling h) ≤ leaf.timeout h +
        ∑ i, (leaf.ceiling h i - leaf.value h i)
      rcases leaf.valid h with ⟨⟨ht,hv⟩,he⟩ | ⟨ht,C,hC,hz⟩
      · rw [ht, hv]
        exact cert.timeout_le h.current (leaf.ceiling h) (hw 0 h)
      · rw [ht, zero_add]
        exact cert.good_le h.current C hC _ hz _ (hw 0 h) (fun _ ↦ le_rfl)
    | succ j ih =>
      rw [heq]
      have hs := cert.step Q σ h (w (j+1) h) (w j) (hw (j+1) h) (hw j) (fun i ↦ by
        simp only [w, truncatedAccount, ite_false]
        exact le_rfl)
      exact hs.trans (add_le_add_right (honestBellman_mono Q σ h ih) _)
  exact ⟨hw n (Game.History.initial s), hbound n (Game.History.initial s)⟩

/-- A lower certificate bounds the adaptive tree cost at some feasible root
ceiling. The canonical version also identifies the root ceiling. -/
theorem certificate_le_adaptiveTreeCost (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (M : ℝ) (m : I → S → ℝ) (hM : G.rewardBound ≤ M)
    (limits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (leaf : TerminalAssignment G θ.toReal M m) (cert : RegionalLowerCertificate G θ M m)
    (n : ℕ) (s : S) :
    ∃ w : I → ℝ, feasibleCeiling M m s w ∧ cert.price s w ≤ adaptiveTreeCost Q σ leaf n s :=
  ⟨_, certificate_le_adaptiveTreeCost_at_canonical Q hθ σ M m hM limits leaf cert n s⟩

#print axioms certificate_le_adaptiveTreeCost
#print axioms certificate_le_adaptiveTreeCost_at_canonical


open scoped Classical in
/-- A uniform positive certificate at a single fixed row tolerance
contradicts adaptive witnesses when the augmented minmax limits agree. -/
theorem no_witness_of_positive_certificate (s : S) (hθ₀ : 0 < θ) (hθ : θ < 1/2)
    (M : ℝ) (m : I → S → ℝ) (hM : G.rewardBound < M)
    (discount : ∀ i, Tendsto (discountSample (tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le)
      (some i)) atTop (𝓝 (m i)))
    (finite : ∀ i, Tendsto (finiteUpper (tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le)
      (some i)) atTop (𝓝 (m i)))
    (cert : RegionalLowerCertificate G θ M m)
    (e : ℝ) (he : 0 < e) (positive : ∀ w, feasibleCeiling M m s w → e ≤ cert.price s w) :
    ¬ AdaptiveWitnesses G s := by
  intro hw
  obtain ⟨Q, σ, leaf, n, _, hlt⟩ := exists_small_adaptive_tree s hw hθ₀ hθ m M hM discount finite e he
  obtain ⟨w, hw, hcert⟩ := certificate_le_adaptiveTreeCost Q (hθ.trans (by norm_num)) σ
    M m hM.le discount leaf cert n s
  exact (not_lt_of_ge ((positive w hw).trans hcert)) hlt

open scoped Classical in
/-- Apply the common algebraic correction to local adaptive estimates. -/
def regionalCertificate_of_local_transport
    (hθ : θ < 1) (M : ℝ) (m : I → S → ℝ)
    (U rank quad : S → (I → ℝ) → ℝ) {a b k c C κ : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (he : 0 ≤ C * θ.toReal) (hcut : C * θ.toReal ≤ b * κ)
    (hvariance : C * θ.toReal + b * C ≤ k) (hslack : b * C + 2 * M * k ≤ a)
    (polarity : ∀ s w, feasibleCeiling M m s w → 0 ≤ rank s w ∧ quad s w ≤ 0)
    (timeout : ∀ s w, feasibleCeiling M m s w → U s w ≤ 1 + ∑ i, (w i - m i s) + c)
    (good : ∀ s D, s ∈ D → ∀ z ∈ regionalMenu G θ.toReal M D m, ∀ w,
      feasibleCeiling M m s w → (∀ i, z.2 i ≤ w i) → U s w ≤ (∑ i, (w i - z.1 i)) + c)
    (localEstimates : ∀ (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History)
      (w : I → ℝ) (Z : G.History → I → ℝ),
      feasibleCeiling M m h.current w →
      (∀ y, feasibleCeiling M m y.current (Z y)) →
      (∀ i, ceilingBellman Q σ i h (fun y ↦ Z y i) ≤ w i) →
      let l := ∑ i, (w i - honestBellman Q σ h (fun y ↦ Z y i))
      ∃ H B : ℝ, 0 ≤ H ∧ 0 ≤ B ∧
        U h.current w - honestBellman Q σ h (fun y ↦ U y.current (Z y)) ≤
          l + C * θ.toReal * (H + B) ∧
        κ * H - C * (l + B) ≤ rank h.current w - honestBellman Q σ h (fun y ↦ rank y.current (Z y)) ∧
        quad h.current w - honestBellman Q σ h (fun y ↦ quad y.current (Z y)) ≤ 2 * M * l - B) :
    RegionalLowerCertificate G θ M m := by
  classical
  let price (s : S) (w : I → ℝ) := correctedPrice a b k c (U s w) (rank s w) (quad s w)
  refine ⟨price, ?_, ?_, ?_⟩
  · intro s w hw
    have ht : 0 ≤ 1 + ∑ i, (w i - m i s) := add_nonneg zero_le_one
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 (hw i).2.1)
    exact correctedPrice_leaf ha ha1 hb hk hc (polarity s w hw).1 (polarity s w hw).2 ht (timeout s w hw)
  · intro s D hs z hz w hw hzw
    have hbox := regionalMenu_subset_orderedBox _ _ _ _ hz
    have hg : 0 ≤ ∑ i, (w i - z.1 i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.2 ((hbox i).2.1.trans (hzw i))
    exact correctedPrice_leaf ha ha1 hb hk hc (polarity s w hw).1 (polarity s w hw).2 hg
      (good s D hs z hz w hw hzw)
  · intro Q σ h w Z hw hZ hstep
    obtain ⟨H,B,hH,hB,hU,hK,hQ⟩ := localEstimates Q σ h w Z hw hZ hstep
    let l := ∑ i, (w i - honestBellman Q σ h (fun y ↦ Z y i))
    have hl : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ sub_nonneg.2
      ((honestBellman_le_ceilingBellman Q σ i h _).trans (hstep i))
    have hcorr := correctedPrice_step ha ha1 hb hk he hl hH hB hU hK hQ hcut hvariance hslack
    -- Subtracting the constant at the parent and all children cancels it.
    let E := honestLinear Q σ h
    let F (y : G.History) := (1-a) * U y.current (Z y) - b * rank y.current (Z y) + k * quad y.current (Z y)
    have hconst : honestBellman Q σ h (fun y ↦ price y.current (Z y)) = E F - c := by
      change honestBellman Q σ h (fun y ↦ F y - c) = honestBellman Q σ h F - c
      simpa only [sub_eq_add_neg] using honestBellman_add_const Q σ hθ h F (-c)
    rw [hconst]
    have hEF : E F =
        (1-a) * E (fun y ↦ U y.current (Z y)) - b * E (fun y ↦ rank y.current (Z y)) +
          k * E (fun y ↦ quad y.current (Z y)) := by
      change E ((1-a) • (fun y ↦ U y.current (Z y)) - b • (fun y ↦ rank y.current (Z y)) +
        k • (fun y ↦ quad y.current (Z y))) = _
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
    rw [hEF]
    change (1-a) * (U h.current w - E (fun y ↦ U y.current (Z y))) -
      b * (rank h.current w - E (fun y ↦ rank y.current (Z y))) +
      k * (quad h.current w - E (fun y ↦ quad y.current (Z y))) ≤ l at hcorr
    dsimp only [price, correctedPrice]
    linarith only [hcorr]

#print axioms no_witness_of_positive_certificate
#print axioms regionalCertificate_of_local_transport


/-- From a failure of uniform equilibrium, obtain a positive lower
certificate at one strictly positive row tolerance. The floor in the
certificate must be the genuine common augmented minmax limit. -/
def RobustCertificateExistence (G : Game I S) : Prop :=
  ∀ s : S, ¬ UniformAt G s →
    ∃ (θ : ℝ≥0∞), 0 < θ ∧ ∃ hθ : θ < 1/2, ∃ M > G.rewardBound,
      ∀ (m : I → S → ℝ),
        (∀ i, Tendsto (discountSample (tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le)
          (some i)) atTop (𝓝 (m i))) →
        ∃ (cert : RegionalLowerCertificate G θ M m) (e : ℝ),
          0 < e ∧ ∀ w, feasibleCeiling M m s w → e ≤ cert.price s w

theorem adaptiveExtraction_of_robust_certificates (eliminate : UnaryPolynomialElimination)
    (certificates : RobustCertificateExistence G) : AdaptiveExtraction G := by
  intro s witness
  by_contra failure
  obtain ⟨θ,hθ₀,hθ,M,hM,positive⟩ := certificates s failure
  let E := tableGame G θ (hθ.trans (by norm_num : (1/2 : ℝ≥0∞) < 1)).le
  choose m discount finite using fun i : I ↦ common_limit_of_variation E (some i)
    (discountSample_variation_of_elimination E eliminate (some i))
  obtain ⟨cert,e,he,hpos⟩ := positive m discount
  exact (no_witness_of_positive_certificate s hθ₀ hθ M m hM discount finite cert e he hpos) witness

theorem fullReduction_of_elimination_and_robust_certificates (eliminate : UnaryPolynomialElimination)
    (certificates : ∀ (I S : Type) [Fintype I] [Fintype S] (G : Game I S),
      RobustCertificateExistence G) :
    FullReduction :=
  TransitionSimulation.fullReduction_of_extraction
    (fun I S _ _ G ↦ adaptiveExtraction_of_robust_certificates eliminate (certificates I S G))

#print axioms adaptiveExtraction_of_robust_certificates
#print axioms fullReduction_of_elimination_and_robust_certificates

end

end DeterministicGame.RegionalOccupation
