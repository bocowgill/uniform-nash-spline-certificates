module

public import DeterministicGame.RegionalCertificates
public import DeterministicGame.LikelihoodTransport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue

/-! # The quadratic drift and radial Taylor remainder in row transport -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- A radial secant error is proportional to the displacement of the row
ratio from one. The derivative Lipschitz bound is the squared continuation
displacement times the smooth potential's local derivative bound. -/
theorem radial_transport_bound (f : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, DifferentiableAt ℝ f t) {L r : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2,
      |deriv f x - deriv f y| ≤ L * |x-y|)
    (hr : r ∈ Icc (0 : ℝ) 2) :
    |f r - (r * f 1 + (1-r) * f 0)| ≤ (2*L) * |r-1| := by
  have r1 : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  have sub : Icc (0 : ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc_right (by norm_num)
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (by norm_num : (0 : ℝ) < 1)
    (fun x hx ↦ (hf x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (sub (Ioo_subset_Icc_self hx))).differentiableWithinAt)
  have hs : deriv f t = f 1 - f 0 := by simpa only [sub_zero, div_one] using he
  let g (t : ℝ) := f t - (t * (f 1 - f 0) + f 0)
  have hg (u : ℝ) (hu : u ∈ Icc 0 2) :
      HasDerivWithinAt g (deriv f u - (f 1 - f 0)) (Icc 0 2) u := by
    have h := (hf u hu).hasDerivAt.sub
      (((hasDerivAt_id u).mul_const (f 1 - f 0)).add_const (f 0))
    simp only [id_eq, one_mul] at h
    exact h.hasDerivWithinAt
  have hd (u : ℝ) (hu : u ∈ Icc 0 2) : ‖deriv f u - (f 1 - f 0)‖ ≤ 2*L := by
    have ht' := sub (Ioo_subset_Icc_self ht)
    have hdist : |u-t| ≤ 2 := abs_le.2 ⟨by linarith [hu.1, ht'.2], by linarith [hu.2, ht'.1]⟩
    rw [Real.norm_eq_abs, ← hs]
    exact (hLip u hu t ht').trans (by linarith only [mul_le_mul_of_nonneg_left hdist hL])
  have bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hd (convex_Icc 0 2) r1 hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at bound
  convert bound using 2
  dsimp [g]
  ring

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}

def quadPotential (M : ℝ) (w : I → ℝ) : ℝ := ∑ i, (w i ^ 2 - M ^ 2)

omit [Fintype S] in
theorem quadPotential_nonpos (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ)
    (hw : feasibleCeiling M m s w) : quadPotential M w ≤ 0 := by
  unfold quadPotential
  apply Finset.sum_nonpos
  intro i _
  have h := (abs_le.2 ⟨(hw i).1, (hw i).2.2⟩ : |w i| ≤ M)
  nlinarith only [sq_abs (w i), mul_nonneg (sub_nonneg.2 h)
    (add_nonneg ((abs_nonneg _).trans h) (abs_nonneg (w i)))]

open scoped Classical in
/-- Exact quadratic drift. Here the variance term uses the honest adaptive
successor law, and all coordinate losses are nonnegative by the pure-action
incentive inequalities. -/
theorem adaptive_quad_drift (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)
    (M : ℝ) (h : G.History) (w : I → ℝ) (Z : G.History → I → ℝ)
    (hw : ∀ i, w i ≤ M) (hdev : ∀ i, ceilingBellman Q σ i h (fun y ↦ Z y i) ≤ w i) :
    let l := ∑ i, (w i - honestBellman Q σ h (fun y ↦ Z y i))
    let B := honestBellman Q σ h (fun y ↦ ∑ i, (Z y i - w i)^2)
    0 ≤ B ∧ quadPotential M w - honestBellman Q σ h (fun y ↦ quadPotential M (Z y)) ≤
      2*M*l - B := by
  classical
  intro l B
  let E := honestLinear Q σ h
  have eval (c : ℝ) : E (fun _ ↦ c) = c := by
    have h0 : honestBellman Q σ h (fun _ ↦ 0) = 0 := E.map_zero
    change honestBellman Q σ h (fun _ ↦ c) = c
    simpa only [zero_add, h0] using honestBellman_add_const Q σ hθ h (fun _ ↦ 0) c
  have hB : 0 ≤ B := by
    have he := honestBellman_mono Q σ h (g := fun y ↦ ∑ i, (Z y i - w i)^2)
      (f := fun _ ↦ 0) (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change E (fun _ ↦ 0) ≤ B at he
    rwa [eval] at he
  refine ⟨hB, ?_⟩
  have hcalc (i : I) : w i ^ 2 - M ^ 2 - E (fun y ↦ Z y i ^ 2 - M ^ 2) =
      2*w i*(w i - E (fun y ↦ Z y i)) - E (fun y ↦ (Z y i - w i)^2) := by
    have he : (fun y ↦ (Z y i - w i)^2) =
        (fun y ↦ Z y i ^ 2) - (2*w i) • (fun y ↦ Z y i) + (fun _ ↦ w i ^ 2) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, map_add, map_sub, map_smul, smul_eq_mul, eval]
    have hd : (fun y ↦ Z y i ^ 2 - M ^ 2) =
        (fun y ↦ Z y i ^ 2) - (fun _ ↦ M ^ 2) := rfl
    rw [hd, map_sub, eval]
    ring
  have hv : (fun y ↦ quadPotential M (Z y)) = ∑ i, (fun y ↦ Z y i ^ 2 - M ^ 2) := by
    funext y
    simp only [quadPotential, Finset.sum_apply]
  have hb : (fun y ↦ ∑ i, (Z y i - w i)^2) = ∑ i, (fun y ↦ (Z y i - w i)^2) := by
    funext y
    simp only [Finset.sum_apply]
  change quadPotential M w - E (fun y ↦ quadPotential M (Z y)) ≤
    2*M*(∑ i, (w i - E (fun y ↦ Z y i))) - E (fun y ↦ ∑ i, (Z y i - w i)^2)
  rw [hv, hb, map_sum, map_sum]
  simp only [quadPotential, ← Finset.sum_sub_distrib, hcalc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ w i - E (fun y ↦ Z y i) := sub_nonneg.2
    ((honestBellman_le_ceilingBellman Q σ i h _).trans (hdev i))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [hw i]) hn) _

#print axioms radial_transport_bound
#print axioms quadPotential_nonpos
#print axioms adaptive_quad_drift


/-- Perturbing a rank at a fixed ceiling changes its mean only on the cut
where child ranks can differ from the parent's rank. -/
theorem transported_rank_at_base {A : Type*} [Fintype A]
    (p ratio child cut : A → ℝ) (parent C e : ℝ)
    (hp : ∀ j, 0 ≤ p j) (mass : ∑ j, p j * ratio j = 1)
    (oldMass : ∑ j, p j = 1)
    (hRatio : ∀ j, |ratio j - 1| ≤ e)
    (hcut : ∀ j, |child j - parent| ≤ C * cut j)
    (rank : (1/2 : ℝ) * (∑ j, p j * cut j) ≤ parent - ∑ j, p j * child j) :
    (1/2 - C*e) * (∑ j, p j * cut j) ≤ parent - ∑ j, p j * ratio j * child j := by
  have he : (∑ j, p j * ratio j * child j) - ∑ j, p j * child j =
      ∑ j, p j * ((ratio j - 1) * (child j - parent)) := by
    have hz : ∑ j, p j * (ratio j - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mass, oldMass, sub_self]
    rw [← Finset.sum_sub_distrib]
    have heq (j : A) : p j * ratio j * child j - p j * child j =
        p j * ((ratio j - 1) * (child j - parent)) + (p j * (ratio j - 1)) * parent := by ring
    simp only [heq, Finset.sum_add_distrib, ← Finset.sum_mul, hz, zero_mul, add_zero]
  have hb (j : A) : (ratio j - 1) * (child j - parent) ≤ C*e*cut j := by
    calc
      _ ≤ |(ratio j - 1) * (child j - parent)| := le_abs_self _
      _ = |ratio j - 1| * |child j - parent| := abs_mul _ _
      _ ≤ e * (C * cut j) := mul_le_mul (hRatio j) (hcut j) (abs_nonneg _)
        ((abs_nonneg _).trans (hRatio j))
      _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ mul_le_mul_of_nonneg_left (hb j) (hp j))
  have ht : ∑ j, p j * (C*e*cut j) = C*e*(∑ j, p j * cut j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ht, ← he] at hs
  rw [sub_mul]
  linarith only [hs,rank]

open scoped Classical in
/-- Uniform payoff-menu and floor approximations suffice for both transported
leaf inequalities. A good leaf retains its separate payoff and cap. -/
theorem transported_regional_leaf_bounds (M M' ε δ : ℝ) (m m₀ : I → S → ℝ)
    (old : RegionalLowerCertificate G 0 M' m₀)
    (hM : M ≤ M') (hupper : M + δ ≤ M') (hε : 0 ≤ ε) (hδ : ε ≤ δ)
    (hfloor : ∀ i t, |m i t - m₀ i t| ≤ ε)
    (hmenu : ∀ C : Finset S, ∀ z ∈ regionalMenu G θ.toReal M C m,
      ∃ z' ∈ regionalMenu G 0 M' C m₀,
        ∀ i, |z.1 i - z'.1 i| ≤ ε ∧ |z.2 i - z'.2 i| ≤ ε) :
    let U (s : S) (w : I → ℝ) := old.price s (fun i ↦ w i + δ)
    let err := (Fintype.card I : ℝ) * (δ+ε)
    (∀ s w, feasibleCeiling M m s w → U s w ≤ 1 + ∑ i, (w i - m i s) + err) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G θ.toReal M C m, ∀ w,
      feasibleCeiling M m s w → (∀ i, z.2 i ≤ w i) →
      U s w ≤ (∑ i, (w i - z.1 i)) + err) := by
  classical
  intro U err
  have goodw (s : S) (w : I → ℝ) (hw : feasibleCeiling M m s w) :
      feasibleCeiling M' m₀ s (fun i ↦ w i + δ) := by
    intro i
    obtain ⟨lo,floor,hi⟩ := hw i
    have h := (abs_le.mp (hfloor i s)).1
    exact ⟨by linarith, by linarith, by linarith⟩
  have charge (w b b₀ : I → ℝ) (h : ∀ i, |b i - b₀ i| ≤ ε) :
      ∑ i, (w i + δ - b₀ i) ≤ (∑ i, (w i - b i)) + err := by
    calc
      _ ≤ ∑ i, ((w i - b i) + (δ+ε)) :=
        Finset.sum_le_sum fun i _ ↦ by linarith only [(abs_le.mp (h i)).2]
      _ = _ := by simp [Finset.sum_add_distrib, err, nsmul_eq_mul, mul_add]
  constructor
  · intro s w hw
    exact (old.timeout_le s _ (goodw s w hw)).trans (by
      have he := charge w (fun i ↦ m i s) (fun i ↦ m₀ i s) (fun i ↦ hfloor i s)
      linarith only [he])
  · intro s C hs z hz w hw cap
    obtain ⟨z', hz', h⟩ := hmenu C z hz
    apply (old.good_le s C hs z' (by simpa only [ENNReal.toReal_zero] using hz')
      _ (goodw s w hw) (fun i ↦ ?_)).trans
      (charge w z.1 z'.1 (fun i ↦ (h i).1))
    have he := (abs_le.mp (h i).2).1
    linarith only [he, cap i, hδ]

#print axioms transported_rank_at_base
#print axioms transported_regional_leaf_bounds


omit [Fintype I] in
/-- At a legal successor, relative row error bounds the ratio even when the
nominal probability is arbitrarily small. -/
theorem relativeRow_ratio_bound (Q : RelativeRows G θ) (hθ : θ < 1)
    (h : G.History) (a : G.JointAction h.current) (t : S)
    (support : G.transition h.current a t ≠ 0) :
    |(Q.row h a t).toReal / (G.transition h.current a t).toReal - 1| ≤ θ.toReal := by
  have low := ((recordMode_admissible Q hθ (fun i h ↦
    PMF.pure (Classical.choice (G.actionNonempty i h.current))) h).2 a (mem_univ a)).1 t
  let p := (G.transition h.current a t).toReal
  let q := (Q.row h a t).toReal
  have hp : 0 < p := ENNReal.toReal_pos support ((G.transition h.current a).apply_ne_top t)
  change (1-θ.toReal)*p ≤ q ∧ q ≤ (1+θ.toReal)*p at low
  change |q/p - 1| ≤ θ.toReal
  have hlo := (le_div_iff₀ hp).2 low.1
  have hhi := (div_le_iff₀ hp).2 low.2
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [Fintype I] in
/-- The likelihood-ratio adjusted continuation lies in the enlarged nominal
price box and remains above the nominal successor floor. -/
theorem legal_transported_ceiling
    (Q : RelativeRows G θ) (hθ : θ < 1) (h : G.History)
    (a : G.JointAction h.current) (t : S) (support : G.transition h.current a t ≠ 0)
    (M M' η δ oldFloor newFloor w z : ℝ)
    (hw : -M ≤ w ∧ w ≤ M) (hz : -M ≤ z ∧ z ≤ M)
    (hfloor : newFloor ≤ z) (hf : oldFloor ≤ newFloor + η)
    (hη : 0 ≤ η) (hδ : η + 2*M*θ.toReal ≤ δ) (hb : M + δ + 2*M*θ.toReal ≤ M') :
    let P (b : G.JointAction h.current) (u : S) := (G.transition h.current b u).toReal
    let R (b : G.JointAction h.current) (u : S) := (Q.row h b u).toReal
    let w' := adjustedCeiling P R w δ (fun _ _ ↦ z) a t;
    -M' ≤ w' ∧ oldFloor ≤ w' ∧ w' ≤ M' := by
  intro P R w'
  let r := R a t / P a t
  have hr : |r-1| ≤ θ.toReal := relativeRow_ratio_bound Q hθ h a t support
  have hdiff : |z-w| ≤ 2*M := abs_le.2 ⟨by linarith [hw.2,hz.1], by linarith [hw.1,hz.2]⟩
  have he : |(r-1)*(z-w)| ≤ 2*M*θ.toReal := by
    rw [abs_mul, mul_comm (2*M)]
    exact mul_le_mul hr hdiff (abs_nonneg _) ENNReal.toReal_nonneg
  have g : w' = z + δ + (r-1)*(z-w) := by
    dsimp [w', adjustedCeiling, r]
    ring
  rw [g]
  have hlo := (abs_le.mp he).1
  have hhi := (abs_le.mp he).2
  have hM : 0 ≤ M := by linarith only [hw.1,hw.2]
  have hθr : 0 ≤ θ.toReal := ENNReal.toReal_nonneg
  have hproduct : 0 ≤ 2*M*θ.toReal := by positivity
  exact ⟨by linarith [hz.1], by linarith, by linarith [hz.2]⟩

#print axioms relativeRow_ratio_bound
#print axioms legal_transported_ceiling

end

end DeterministicGame.RegionalOccupation
