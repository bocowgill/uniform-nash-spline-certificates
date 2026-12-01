module

public import CertificatePayoffs.GridDerivativeBounds
public import CertificatePayoffs.JetRounding
public import CertificatePayoffs.SplineCalculus
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Approximation through order two by rational splines -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace CertificatePayoffs

noncomputable section

variable {I : Type*} [Fintype I]

private def pad (B : RationalBox I) (h : ℚ) : RationalBox I :=
  ⟨fun i ↦ B.lower i-h, fun i ↦ B.upper i+h⟩

private theorem mem_pad_of_dist_le (B : RationalBox I) (h : ℚ) (hh : 0 ≤ h)
    {x y : I → ℝ} (hx : x ∈ B.realSet) (hd : dist y x ≤ (h : ℝ)) :
    y ∈ (pad B h).realSet := by
  have nonneg : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  intro i
  have hi := (dist_pi_le_iff nonneg).1 hd i
  rw [Real.dist_eq, abs_le] at hi
  change ((B.lower i-h : ℚ) : ℝ) ≤ y i ∧ y i ≤ ((B.upper i+h : ℚ) : ℝ)
  push_cast
  exact ⟨by linarith only [hi.1,(hx i).1], by linarith only [hi.2,(hx i).2]⟩

omit [Fintype I] in
private theorem box_compact (B : RationalBox I) : IsCompact B.realSet := by
  have eq : B.realSet = Icc (fun i ↦ (B.lower i : ℝ)) (fun i ↦ (B.upper i : ℝ)) := by
    ext x
    exact forall_and
  rw [eq]
  exact isCompact_Icc

omit [Fintype I] in
private theorem piecewise_sum {J : Type*} (D : RationalBox I) (s : Finset J)
    (f : J → (I → ℝ) → ℝ) (pieces : ∀ k ∈ s, RationalPiecewiseOn D.realSet (f k)) :
    RationalPiecewiseOn D.realSet (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Rat.cast_zero] using RationalPiecewiseOn.const D 0
  | insert j s not_mem ih =>
    simpa only [Finset.sum_insert not_mem] using
      (pieces j (Finset.mem_insert_self j s)).add
        (ih (fun k hk ↦ pieces k (Finset.mem_insert_of_mem hk)))

private theorem sparse_sum_norm {J E : Type*} [Fintype J] [SeminormedAddCommGroup E]
    (active : J → Prop) [DecidablePred active] (u : J → E) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (num : Fintype.card {k // active k} ≤ N) (near : ∀ k, active k → ‖u k‖ ≤ a)
    (zero : ∀ k, ¬active k → u k = 0) :
    ‖∑ k, u k‖ ≤ (N : ℝ)*a := by
  let S := Finset.univ.filter active
  have remove : (∑ k, u k) = ∑ k ∈ S, u k := by
    change _ = ∑ k ∈ Finset.univ.filter active, u k
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : active k
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, zero k h]
  rw [remove]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, a := Finset.sum_le_sum fun k hk ↦ near k ((Finset.mem_filter.1 hk).2)
    _ = (S.card : ℝ)*a := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ ha
      exact_mod_cast (Fintype.card_subtype active ▸ num)

private theorem bound_product_errors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w e : E → ℝ} (hw : ContDiff ℝ 2 w) (he : ContDiff ℝ 2 e) (x : E)
    (C b h : ℝ) (hC : 0 ≤ C) (hb : 0 ≤ b) (hp : 0 < h) (hsmall : h ≤ 1)
    (v : ‖w x‖ ≤ 1) (d : ‖fderiv ℝ w x‖ ≤ C/h)
    (dd : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ C/h^2)
    (ev : ‖e x‖ ≤ 2*b*h^2) (ed : ‖fderiv ℝ e x‖ ≤ 2*b*h)
    (edd : ‖fderiv ℝ (fderiv ℝ e) x‖ ≤ 2*b) :
    ‖w x*e x‖ ≤ (6*C+2)*b ∧
      ‖fderiv ℝ (fun y ↦ w y*e y) x‖ ≤ (6*C+2)*b ∧
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ w y*e y)) x‖ ≤ (6*C+2)*b := by
  have hn := ne_of_gt hp
  have vfactor : 2*b*h^2 ≤ (6*C+2)*b := by
    have hs : h^2 ≤ 1 := pow_le_one₀ hp.le hsmall
    nlinarith only [mul_nonneg hC hb, mul_le_mul_of_nonneg_left hs hb]
  have dfactor : (C/h)*(2*b*h^2) + 1*(2*b*h) ≤ (6*C+2)*b := by
    have eq : (C/h)*(2*b*h^2) + 1*(2*b*h) = (2*C+2)*b*h := by
      field_simp [hn]
    rw [eq]
    exact (mul_le_of_le_one_right (by positivity) hsmall).trans (by nlinarith only [mul_nonneg hC hb])
  have ddfactor : (C/h^2)*(2*b*h^2) + 2*(C/h)*(2*b*h) + 1*(2*b) = (6*C+2)*b := by
    field_simp [hn]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul v ev (norm_nonneg _) (by norm_num)).trans (by simpa using vfactor)
  · refine (norm_fderiv_mul_le hw he x).trans ?_
    exact (add_le_add
      (mul_le_mul d ev (norm_nonneg _) (by positivity))
      (mul_le_mul v ed (norm_nonneg _) (by norm_num))).trans dfactor
  · refine (norm_fderiv2_mul_le hw he x).trans ?_
    rw [← ddfactor]
    exact add_le_add (add_le_add
      (mul_le_mul dd ev (norm_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left d (by norm_num)) ed (norm_nonneg _) (by positivity)))
      (mul_le_mul v edd (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))

private theorem compact_norm_modulus {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {X : Set E} (hX : IsCompact X)
    (H : E → F) (cont : Continuous H) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, dist x y < δ → ‖H x-H y‖ < b := by
  have uniform : UniformContinuousOn H X := hX.uniformContinuousOn_of_continuous cont.continuousOn
  obtain ⟨δ, hδ, uc⟩ := (Metric.uniformContinuousOn_iff (f := H) (s := X)).1 uniform b hb
  exact ⟨δ,hδ,fun x hx y hy hd ↦ by simpa only [dist_eq_norm] using uc x hx y hy hd⟩

/-- On a compact rational box, a twice continuously differentiable
function is approximable through order two by a rational spline. The
approximant has a finite rational representation on any prescribed box. -/
theorem exists_rationalSpline_near_C2
    (B D : RationalBox I) (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, ContDiff ℝ 2 q ∧ RationalPiecewiseOn D.realSet q ∧
      ∀ x ∈ B.realSet, ‖q x-f x‖ ≤ ε ∧
        ‖fderiv ℝ q x-fderiv ℝ f x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ q) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ ε := by
  classical
  obtain ⟨C,hC,weightBounds⟩ := GridWeights.tensorWeight_rescaled_fderiv_bounds (I := I)
  let N := 3 ^ Fintype.card I
  let b := ε / (((N : ℝ)+1)*(6*C+2))
  have hb : 0 < b := by dsimp only [b]; positivity
  let H := fderiv ℝ (fderiv ℝ f)
  let big := pad B 2
  have cont : Continuous H :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨δ, hδ, uc⟩ := compact_norm_modulus (box_compact big) H cont hb
  obtain ⟨h,hzero,hsmall⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 δ from lt_min zero_lt_one hδ)
  have hp : (0 : ℝ) < (h : ℝ) := hzero
  have hq : (0 : ℚ) < h := by exact_mod_cast hp
  have h₁ := (lt_min_iff.1 hsmall).1.le
  have hδ₁ := (lt_min_iff.1 hsmall).2
  let grid := pad B 1
  let K := GridWeights.GridPoint grid h
  let w (k : K) := GridWeights.tensorWeight grid h k
  let center (k : K) := GridWeights.gridCenter grid h k
  let jet (k : K) := quadraticJet (f (center k)) (fderiv ℝ f (center k)) (H (center k)) (center k)
  have rounding (k : K) := exists_rational_quadraticJet (f (center k)) (fderiv ℝ f (center k))
    (H (center k)) (center k) big.realSet (box_compact big) (by positivity : 0 < b*(h : ℝ)^2)
  choose poly pSmooth pClose using rounding
  let p (k : K) (x : I → ℝ) := evalAt x (poly k)
  let q (x : I → ℝ) := ∑ k, w k x * p k x
  have ws (k : K) : ContDiff ℝ 2 (w k) := GridWeights.tensorWeight_contDiff grid h k
  have ps (k : K) : ContDiff ℝ 2 (p k) := pSmooth k
  have qs : ContDiff ℝ 2 q := ContDiff.sum (fun k _ ↦ (ws k).mul (ps k))
  have pp : ∀ k, RationalPiecewiseOn D.realSet (p k) :=
    fun k ↦ RationalPiecewiseOn.of_polynomial D (poly k)
  refine ⟨q,qs,piecewise_sum D Finset.univ _ (fun k _ ↦
    (GridWeights.tensorWeight_piecewise_on grid D h hq k).mul (pp k)),?_⟩
  intro x hx
  let active (k : K) := dist x (center k) ≤ (h : ℝ)
  have locally : ∀ᶠ y in 𝓝 x, y ∈ grid.realSet := by
    have nh : Metric.ball x (1 : ℝ) ∈ 𝓝 x := Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [nh] with y hy
    exact mem_pad_of_dist_le B 1 (by norm_num) hx (by push_cast; exact (Metric.mem_ball.1 hy).le)
  have partition : ∀ᶠ y in 𝓝 x, (∑ k, w k y) = 1 := by
    filter_upwards [locally] with y hy
    exact GridWeights.tensor_partition grid h hq y hy
  let e (k : K) (y : I → ℝ) := p k y - f y
  let u (k : K) (y : I → ℝ) := w k y * e k y
  have eq : (fun y ↦ q y-f y) =ᶠ[𝓝 x] (fun y ↦ ∑ k, u k y) := by
    filter_upwards [partition] with y hy
    simp only [q,u,e,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hy,one_mul]
  have us (k : K) : ContDiff ℝ 2 (u k) := (ws k).mul ((ps k).sub hf)
  have out (k : K) (hk : ¬active k) : u k =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    have hz := GridWeights.tensorWeight_eventually_zero grid h hq k (lt_of_not_ge hk)
    filter_upwards [hz] with y hy
    change w k y = 0 at hy
    simp [u,hy]
  have boxx : x ∈ big.realSet :=
    mem_pad_of_dist_le B 2 (by norm_num) hx (by simp)
  have each (k : K) (hk : active k) :
      ‖u k x‖ ≤ (6*C+2)*b ∧ ‖fderiv ℝ (u k) x‖ ≤ (6*C+2)*b ∧
      ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ (6*C+2)*b := by
    have support : ∀ y ∈ Metric.closedBall (center k) (h : ℝ), y ∈ big.realSet := by
      intro y hy
      apply mem_pad_of_dist_le B 2 (by norm_num) hx
      have htri := dist_triangle y (center k) x
      have hy' := Metric.mem_closedBall.1 hy
      have hk' : dist (center k) x ≤ (h : ℝ) := by rw [dist_comm]; exact hk
      push_cast
      linarith only [htri,hy',hk',h₁]
    have cc : center k ∈ Metric.closedBall (center k) (h : ℝ) := Metric.mem_closedBall_self hp.le
    have jeterr := quadraticJet_error (convex_closedBall (center k) (h : ℝ))
      cc hf hb.le
      (fun y hy ↦ by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy)
      (fun y hy ↦ by
        have changeH := uc y (support y hy) (center k) (support (center k) cc)
          ((Metric.mem_closedBall.1 hy).trans_lt hδ₁)
        exact changeH.le)
      x hk
    change ‖f x-jet k x‖ ≤ (b*(h : ℝ))*‖x-center k‖ ∧
      ‖fderiv ℝ f x-fderiv ℝ (jet k) x‖ ≤ b*‖x-center k‖ ∧
      ‖H x-fderiv ℝ (fderiv ℝ (jet k)) x‖ ≤ b at jeterr
    have hdist : ‖x-center k‖ ≤ (h : ℝ) := by rwa [← dist_eq_norm]
    have round := pClose k x boxx
    change ‖p k x-jet k x‖ ≤ b*(h : ℝ)^2 ∧
      ‖fderiv ℝ (p k) x-fderiv ℝ (jet k) x‖ ≤ b*(h : ℝ)^2 ∧
      ‖fderiv ℝ (fderiv ℝ (p k)) x-fderiv ℝ (fderiv ℝ (jet k)) x‖ ≤ b*(h : ℝ)^2 at round
    have value : ‖e k x‖ ≤ 2*b*(h : ℝ)^2 := by
      change ‖p k x-f x‖ ≤ _
      refine (norm_sub_le_norm_sub_add_norm_sub _ (jet k x) _).trans ?_
      rw [norm_sub_rev (jet k x)]
      have jt := jeterr.1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      linarith only [round.1,jt,show b*(h : ℝ)*(h : ℝ) = b*(h : ℝ)^2 by ring]
    have dh₂ : (h : ℝ)^2 ≤ (h : ℝ) := by
      simpa only [pow_two] using mul_le_of_le_one_right hp.le h₁
    have grad : ‖fderiv ℝ (e k) x‖ ≤ 2*b*(h : ℝ) := by
      rw [spline_fderiv_sub (ps k) hf]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (jet k) x) _).trans ?_
      rw [norm_sub_rev (fderiv ℝ (jet k) x)]
      have dj := jeterr.2.1.trans (mul_le_mul_of_nonneg_left hdist hb.le)
      have dr := round.2.1.trans (mul_le_mul_of_nonneg_left dh₂ hb.le)
      linarith only [dj,dr]
    have hess : ‖fderiv ℝ (fderiv ℝ (e k)) x‖ ≤ 2*b := by
      rw [spline_fderiv2_sub (ps k) hf]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fderiv ℝ (jet k)) x) _).trans ?_
      rw [norm_sub_rev (fderiv ℝ (fderiv ℝ (jet k)) x)]
      have dr := round.2.2.trans (mul_le_mul_of_nonneg_left (dh₂.trans h₁) hb.le)
      linarith only [dr,jeterr.2.2,show b*1=b by ring]
    have w_nonneg (l : K) : 0 ≤ w l x := GridWeights.tensorWeight_nonneg grid h l x
    have w₀ : ‖w k x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (w_nonneg k),← partition.self_of_nhds]
      exact Finset.single_le_sum (fun l _ ↦ w_nonneg l) (Finset.mem_univ k)
    obtain ⟨d,dd⟩ := weightBounds grid h hq k x
    exact bound_product_errors (ws k) ((ps k).sub hf) x C b (h : ℝ)
      hC hb.le hp h₁ w₀ d dd value grad hess
  have count : Fintype.card {k // active k} ≤ N := GridWeights.card_closed_support grid h hq x
  have finalBound : (N : ℝ)*((6*C+2)*b) ≤ ε := by
    have eqb : ((N : ℝ)+1)*((6*C+2)*b) = ε := by
      dsimp only [b]
      have hA : ((N : ℝ)+1)*(6*C+2) ≠ 0 := by positivity
      field_simp
    rw [← eqb]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have v := sparse_sum_norm active (fun k ↦ u k x) N _ (by positivity) count
    (fun k hk ↦ (each k hk).1) (fun k hk ↦ (out k hk).eq_of_nhds)
  have d := sparse_sum_norm active (fun k ↦ fderiv ℝ (u k) x) N _ (by positivity) count
    (fun k hk ↦ (each k hk).2.1) (fun k hk ↦ by rw [(out k hk).fderiv_eq]; simp)
  have dd := sparse_sum_norm active (fun k ↦ fderiv ℝ (fderiv ℝ (u k)) x) N _ (by positivity) count
    (fun k hk ↦ (each k hk).2.2) (fun k hk ↦ by rw [(out k hk).fderiv.fderiv_eq]; simp)
  refine ⟨?_,?_,?_⟩
  · rw [eq.eq_of_nhds]
    exact v.trans finalBound
  · rw [← spline_fderiv_sub qs hf, eq.fderiv_eq, spline_fderiv_sum Finset.univ u (fun k _ ↦ us k)]
    exact d.trans finalBound
  · rw [← spline_fderiv2_sub qs hf, eq.fderiv.fderiv_eq,
      spline_fderiv2_sum Finset.univ u (fun k _ ↦ us k)]
    exact dd.trans finalBound

end
end CertificatePayoffs

#print axioms CertificatePayoffs.exists_rationalSpline_near_C2
