module

public import DeterministicGame.DiscountFormula
public import DeterministicGame.ConditionalOccupation
public import DeterministicGame.RecurrentHazards
public import DeterministicGame.FiniteOccupation

/-! # Compact local modes and the features needed for regional occupation -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- The real product weights and the simultaneous table of successor rows. -/
abbrev LocalMode (s : S) := (WeightIndex G s → ℝ) × (G.JointAction s → S → ℝ)

def admissibleModes (s : S) (θ : ℝ) : Set (LocalMode G s) :=
  {w | LegalWeight G s w} ×ˢ Set.pi Set.univ (fun (a : G.JointAction s) ↦
    rowBox (fun t ↦ (1-θ) * (G.transition s a t).toReal)
      (fun t ↦ (1+θ) * (G.transition s a t).toReal))

omit [Fintype I] [Fintype S] in
theorem isCompact_legalWeights (s : S) : IsCompact {w | LegalWeight G s w} := by
  classical
  let B := Set.pi Set.univ (fun _ : WeightIndex G s ↦ Icc (0 : ℝ) 1)
  let D := ⋂ i : I, {w : WeightIndex G s → ℝ | ∑ a : G.Action i s, w ⟨i,a⟩ = 1}
  have hc : IsCompact B := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hd : IsClosed D := isClosed_iInter (fun i ↦
    isClosed_eq (continuous_finsetSum _ (fun a _ ↦ continuous_apply (⟨i,a⟩ : WeightIndex G s)))
      continuous_const)
  suffices he : {w | LegalWeight G s w} = B ∩ D from he ▸ hc.inter_right hd
  ext w
  constructor
  · intro hw
    refine ⟨?_, mem_iInter.2 hw.2⟩
    intro a _
    refine ⟨hw.1 a, ?_⟩
    exact (Finset.single_le_sum (s := Finset.univ) (fun b _ ↦ hw.1 ⟨a.1,b⟩)
      (Finset.mem_univ a.2)).trans_eq (hw.2 a.1)
  · intro hw
    exact ⟨fun a ↦ (hw.1 a (Set.mem_univ _)).1, fun i ↦ mem_iInter.1 hw.2 i⟩

omit [Fintype I] in
theorem isCompact_admissibleModes (s : S) (θ : ℝ) : IsCompact (admissibleModes G s θ) :=
  (isCompact_legalWeights G s).prod (isCompact_univ_pi (fun _ ↦ rowBox_compact _ _))

def tupleWeight {s : S} (w : LocalMode G s) (a : G.JointAction s) : ℝ :=
  ∏ j, w.1 ⟨j,a j⟩

def successor {s : S} (w : LocalMode G s) (t : S) : ℝ :=
  ∑ a, tupleWeight G w a * w.2 a t

def reward {s : S} (w : LocalMode G s) (i : I) : ℝ :=
  ∑ a, tupleWeight G w a * G.reward i s a

open scoped Classical in
def cap {s : S} (w : LocalMode G s) (m : I → S → ℝ) (i : I)
    (b : G.Action i s) : ℝ :=
  ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, w.1 ⟨j,a j⟩) *
    ∑ t, w.2 a t * m i t

open scoped Classical in
def leakage {s : S} (w : LocalMode G s) (C : Finset S) : ℝ :=
  ∑ t ∈ Finset.univ \ C, successor G w t

open scoped Classical in
def excess {s : S} (w : LocalMode G s) (C : Finset S)
    (m : I → S → ℝ) (d : I → ℝ) : ℝ :=
  (if s ∈ C then 0 else 1) + leakage G w C +
    ∑ i, ∑ b : G.Action i s, max 0 (cap G w m i b - d i)

/-- The finite vector records flow imbalances, rewards and a scalar excess. -/
abbrev Coordinate (I S : Type) := S ⊕ (I ⊕ Unit)

open scoped Classical in
def feature (C : Finset S) (m : I → S → ℝ) (d : I → ℝ)
    (s : S) (w : LocalMode G s) : Coordinate I S → ℝ
  | .inl t => (if s = t then 1 else 0) - successor G w t
  | .inr (.inl i) => reward G w i
  | .inr (.inr _) => excess G w C m d

open scoped Classical in
theorem continuous_feature (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) (s : S) :
    Continuous (feature G C m d s) := by
  classical
  have hw (a : WeightIndex G s) : Continuous (fun z : LocalMode G s ↦ z.1 a) :=
    (continuous_apply a).comp continuous_fst
  have hq (a : G.JointAction s) (t : S) : Continuous (fun z : LocalMode G s ↦ z.2 a t) :=
    (continuous_apply t).comp ((continuous_apply a).comp continuous_snd)
  have hp (a : G.JointAction s) : Continuous (fun z ↦ tupleWeight G z a) :=
    continuous_finsetProd _ (fun j _ ↦ hw ⟨j,a j⟩)
  have hs (t : S) : Continuous (fun z : LocalMode G s ↦ successor G z t) :=
    continuous_finsetSum _ (fun a _ ↦ (hp a).mul (hq a t))
  have hc (i : I) (b : G.Action i s) : Continuous (fun z ↦ cap G z m i b) :=
    continuous_finsetSum _ (fun a _ ↦
      (continuous_finsetProd _ (fun j _ ↦ hw ⟨j,a j⟩)).mul
        (continuous_finsetSum _ (fun t _ ↦ (hq a t).mul continuous_const)))
  apply continuous_pi
  rintro (t | (i | _))
  · exact continuous_const.sub (hs t)
  · exact continuous_finsetSum _ (fun a _ ↦ (hp a).mul continuous_const)
  · exact (continuous_const.add (continuous_finsetSum _ (fun t _ ↦ hs t))).add
      (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun b _ ↦
        continuous_const.max ((hc i b).sub continuous_const))))

def featureSet (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) (θ : ℝ) :
    Set (Coordinate I S → ℝ) :=
  ⋃ s : S, feature G C m d s '' admissibleModes G s θ

theorem isCompact_featureSet (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) (θ : ℝ) :
    IsCompact (featureSet G C m d θ) :=
  isCompact_iUnion fun s ↦ (isCompact_admissibleModes G s θ).image (continuous_feature G C m d s)

variable {G} {θ : ℝ≥0∞}

def recordMode (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History) :
    LocalMode G h.current :=
  (weightOfProduct G h.current (fun j ↦ σ j h), fun a t ↦ (Q.row h a t).toReal)

omit [Fintype I] in
theorem recordMode_admissible (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (h : G.History) : recordMode Q σ h ∈ admissibleModes G h.current θ.toReal := by
  have htop : θ ≠ ∞ := (hθ.trans ENNReal.one_lt_top).ne
  have hsub : (1-θ).toReal = 1 - θ.toReal := by
    rw [ENNReal.toReal_sub_of_le hθ.le ENNReal.one_ne_top, ENNReal.toReal_one]
  have hadd : (1+θ).toReal = 1 + θ.toReal := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top htop, ENNReal.toReal_one]
  have hw : LegalWeight G h.current (weightOfProduct G h.current (fun j ↦ σ j h)) :=
    weightOfProduct_legal G h.current _
  refine ⟨hw, fun a _ ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · have h₁ := ENNReal.toReal_mono ((Q.row h a).apply_ne_top t) (Q.lower h a t)
    have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, htop⟩) ((G.transition h.current a).apply_ne_top t))
      (Q.upper h a t)
    rw [ENNReal.toReal_mul, hsub] at h₁
    rw [ENNReal.toReal_mul, hadd] at h₂
    exact ⟨h₁, h₂⟩
  · change ∑ t, (Q.row h a t).toReal = 1
    rw [← ENNReal.toReal_sum (fun t _ ↦ (Q.row h a).apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (Q.row h a).tsum_coe

omit [Fintype S] in
theorem recordMode_tupleWeight (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History)
    (a : G.JointAction h.current) :
    tupleWeight G (recordMode Q σ h) a = (G.jointPMF σ h a).toReal := by
  rw [Game.jointPMF_apply, ENNReal.toReal_prod]
  rfl

theorem recordMode_reward (Q : RelativeRows G θ) (σ : G.Profile) (h : G.History) (i : I) :
    reward G (recordMode Q σ h) i = RelativeRows.actionMean σ (G.stageReward i) h := by
  rw [RelativeRows.actionMean_eq_sum]
  simp only [reward, recordMode_tupleWeight]
  rfl

theorem recordMode_cap_le_reply (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    {H : ℕ → ℕ} (A : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (hm : ∀ h i, m i h.current ≤ A.reply h i)
    (h : G.History) (i : I) (b : G.Action i h.current) :
    cap G (recordMode Q σ h) m i b ≤ A.reply h i := by
  classical
  have hrow (a : G.JointAction h.current) :
      ∑ t, (Q.row h a t).toReal * m i t ≤ rowContinuation Q h (fun k ↦ A.reply k i) a := by
    apply Finset.sum_le_sum
    intro t _
    by_cases hp : G.transition h.current a t ≠ 0
    · rw [feasibleContinuation, dite_eq_left hp]
      exact mul_le_mul_of_nonneg_left (hm (h.extend a t hp) i) ENNReal.toReal_nonneg
    · have hzero := (Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp hp)
      simp [hzero]
  apply le_trans _ (ContinuationLimits.reply_step Q hθ σ A time h i b)
  unfold cap pureScore recordMode weightOfProduct
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hrow a) (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

#print axioms isCompact_featureSet
#print axioms recordMode_cap_le_reply

theorem mode_successor_nonneg (s : S) (w : LocalMode G s) {r : ℝ} (hr : r ≤ 1)
    (hw : w ∈ admissibleModes G s r) (t : S) :
    0 ≤ successor G w t := by
  have hp : LegalWeight G s w.1 := hw.1
  have hq (a : G.JointAction s) : 0 ≤ w.2 a t :=
    (mul_nonneg (sub_nonneg.mpr hr) ENNReal.toReal_nonneg).trans
      ((hw.2 a (Set.mem_univ a)).1 t).1
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ hp.1 ⟨j,a j⟩) (hq a)

open scoped Classical in
theorem mode_excess_nonneg (s : S) (w : LocalMode G s) {r : ℝ} (hr : r ≤ 1)
    (hw : w ∈ admissibleModes G s r) (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) :
    0 ≤ excess G w C m d := by
  classical
  unfold excess leakage
  exact add_nonneg
    (add_nonneg (by split <;> positivity)
      (Finset.sum_nonneg fun t _ ↦ mode_successor_nonneg s w hr hw t))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)

open scoped Classical in
/-- Zero excess forces membership in the region, exact closure, and every
pure unilateral successor-floor comparison. -/
theorem mode_closure_caps_of_zero (s : S) (w : LocalMode G s) {r : ℝ} (hr : r ≤ 1)
    (hw : w ∈ admissibleModes G s r) (C : Finset S) (m : I → S → ℝ) (d : I → ℝ)
    (hz : excess G w C m d = 0) :
    s ∈ C ∧ leakage G w C = 0 ∧ ∀ i (b : G.Action i s), cap G w m i b ≤ d i := by
  classical
  have hl : 0 ≤ leakage G w C :=
    Finset.sum_nonneg fun _ _ ↦ mode_successor_nonneg s w hr hw _
  let D (i : I) : ℝ := ∑ b : G.Action i s, max 0 (cap G w m i b - d i)
  have hd (i : I) : 0 ≤ D i :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ ↦ hd i
  change (if s ∈ C then 0 else 1) + leakage G w C + ∑ i, D i = 0 at hz
  have hs : s ∈ C := by
    by_contra hs
    rw [ite_eq_right hs] at hz
    linarith only [hz, hl, hsum]
  rw [ite_eq_left hs, zero_add] at hz
  refine ⟨hs, by linarith only [hl, hsum, hz], fun i b ↦ ?_⟩
  have hcap : max 0 (cap G w m i b - d i) ≤ D i :=
    Finset.single_le_sum (f := fun a ↦ max 0 (cap G w m i a - d i))
      (fun _ (_ : _ ∈ Finset.univ) ↦ le_max_left _ _) (Finset.mem_univ b)
  have hDi : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hd j) (Finset.mem_univ i)
  have hi := le_max_right 0 (cap G w m i b - d i)
  linarith only [hcap, hDi, hi, hz, hl]

open scoped Classical in
def recordFeature (Q : RelativeRows G θ) (σ : G.Profile)
    (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) (h : G.History) : Coordinate I S → ℝ :=
  feature G C m d h.current (recordMode Q σ h)

theorem recordFeature_mem (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) (h : G.History) :
    recordFeature Q σ C m d h ∈ featureSet G C m d θ.toReal :=
  mem_iUnion.2 ⟨h.current, recordMode Q σ h, recordMode_admissible Q hθ σ h, rfl⟩

#print axioms mode_closure_caps_of_zero

end

end DeterministicGame.RegionalOccupation
