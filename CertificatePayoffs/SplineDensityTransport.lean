module

public import CertificatePayoffs.SplineEquivalence
public import CertificatePayoffs.GridOverlap
public import CertificatePayoffs.NormalizedPatchTransport
public import CertificatePayoffs.RationalRank
public import CertificatePayoffs.SplineCalculus

/-! # Local rational approximation and global Bellman transport -/

@[expose] public section

open StochasticGame Set Filter CertificatePayoffs CertificatePayoffs.GridWeights
open scoped ContDiff Topology ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance localTransportActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- A local approximation is smooth and has rational polynomial pieces
on a separately specified box. -/
def RationalSplineDensityOnBoxes (I : Type) [Fintype I] : Prop :=
  ∀ (B D : RationalBox I) (f : (I → ℝ) → ℝ), ContDiff ℝ 2 f →
    ∀ {ε : ℝ}, 0 < ε → ∃ q, ContDiff ℝ 2 q ∧ RationalPiecewiseOn D.realSet q ∧
      ∀ x ∈ B.realSet, ‖q x-f x‖ ≤ ε ∧ ‖fderiv ℝ q x-fderiv ℝ f x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ q) x-fderiv ℝ (fderiv ℝ f) x‖ ≤ ε

/-- The derivative of a nonnegative weight is controlled by its square root. -/
def TensorWeightSqrtBound (I : Type) [Fintype I] : Prop :=
  ∀ (B : RationalBox I) (h : ℚ), 0 < h →
    ∃ C ≥ (0 : ℝ), ∀ k x, x ∈ B.realSet →
      ‖fderiv ℝ (tensorWeight B h k) x‖ ≤ C * √(tensorWeight B h k x)

omit [Fintype I] in
private theorem transport_box_eq (B : RationalBox I) :
    B.realSet = Icc (fun i ↦ (B.lower i : ℝ)) (fun i ↦ (B.upper i : ℝ)) := by
  ext
  exact forall_and

private def enlargedGridBox (B : RationalBox I) (h : ℚ) (k : GridPoint B h) :
    RationalBox I :=
  ⟨fun i ↦ h * ((k i : ℤ) : ℚ) - 2*h,
   fun i ↦ h * ((k i : ℤ) : ℚ) + 2*h⟩

private theorem enlargedGridBox_iff {B : RationalBox I} {h : ℚ} (hh : 0 < h)
    (k : GridPoint B h) (x : I → ℝ) :
    x ∈ (enlargedGridBox B h k).realSet ↔ dist x (gridCenter B h k) ≤ 2*(h : ℝ) := by
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [dist_pi_le_iff (by positivity : 0 ≤ 2*(h : ℝ))]
  change (∀ i, ((h * ((k i : ℤ) : ℚ) - 2*h : ℚ) : ℝ) ≤ x i ∧
      x i ≤ ((h * ((k i : ℤ) : ℚ) + 2*h : ℚ) : ℝ)) ↔ _
  simp only [Real.dist_eq, abs_le, gridCenter, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
  constructor <;> intro hx i <;> obtain ⟨hl, hu⟩ := hx i <;> constructor <;> linarith only [hl,hu]

private theorem eventually_enlargedGridBox {B : RationalBox I} {h : ℚ} (hh : 0 < h)
    (k : GridPoint B h) {x : I → ℝ}
    (hx : dist x (gridCenter B h k) ≤ (h : ℝ)) :
    ∀ᶠ y in 𝓝 x, y ∈ (enlargedGridBox B h k).realSet := by
  have hp : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hnear : dist x (gridCenter B h k) < 2*(h : ℝ) := by linarith only [hx,hp]
  have hn : ∀ᶠ y in 𝓝 x, dist y (gridCenter B h k) < 2*(h : ℝ) :=
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hnear
  exact hn.mono fun y hy ↦ (enlargedGridBox_iff hh k y).2 hy.le

omit [Fintype S] in
/-- Choose a single spline per equality class of restrictions to the
enlarged patch. The bounds are therefore valid also for derivative
differences on the smaller closed support. -/
private theorem local_splines_on_patches (dense : RationalSplineDensityOnBoxes I)
    (B : RationalBox I) (h : ℚ) (hh : 0 < h)
    (U : S → (I → ℝ) → ℝ) (smooth : ∀ s, ContDiff ℝ 2 (U s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : GridPoint B h → S → (I → ℝ) → ℝ,
      (∀ k s, ContDiff ℝ 2 (q k s)) ∧
      (∀ k s, RationalPiecewiseOn B.realSet (q k s)) ∧
      (∀ k s x, dist x (gridCenter B h k) ≤ (h : ℝ) →
        ‖q k s x-U s x‖ ≤ ε ∧ ‖fderiv ℝ (q k s) x-fderiv ℝ (U s) x‖ ≤ ε ∧
        ‖fderiv ℝ (fderiv ℝ (q k s)) x-fderiv ℝ (fderiv ℝ (U s)) x‖ ≤ ε) ∧
      (∀ k s t, EqOn (U s) (U t) (enlargedGridBox B h k).realSet → q k s = q k t) := by
  classical
  let restrict (k : GridPoint B h) (s : S) (x : (enlargedGridBox B h k).realSet) := U s x
  let idx (k : GridPoint B h) (s : S) : range (restrict k) := ⟨restrict k s, ⟨s,rfl⟩⟩
  let rep (k : GridPoint B h) (r : range (restrict k)) : S := Classical.choose r.2
  have repr (k : GridPoint B h) (s : S) (x : I → ℝ)
      (hx : x ∈ (enlargedGridBox B h k).realSet) :
      U (rep k (idx k s)) x = U s x := by
    exact congrFun (Classical.choose_spec (idx k s).2) ⟨x,hx⟩
  choose q hs hp hc using fun k (r : range (restrict k)) ↦
    dense (enlargedGridBox B h k) B (U (rep k r)) (smooth _) hε
  refine ⟨fun k s ↦ q k (idx k s), fun k s ↦ hs k _, fun k s ↦ hp k _, ?_, ?_⟩
  · intro k s x hx
    have agree : U (rep k (idx k s)) =ᶠ[𝓝 x] U s :=
      (eventually_enlargedGridBox hh k hx).mono fun y hy ↦ repr k s y hy
    simpa only [agree.eq_of_nhds, agree.fderiv_eq, agree.fderiv.fderiv_eq] using
      hc k (idx k s) x (eventually_enlargedGridBox hh k hx).self_of_nhds
  · intro k s t heq
    apply congrArg (q k)
    apply Subtype.ext
    exact funext fun x ↦ heq x.property

omit [Fintype I] [Fintype S] in
private theorem piecewise_finset_sum {K : Type*} (B : RationalBox I) (u : Finset K)
    (f : K → (I → ℝ) → ℝ) (hf : ∀ k ∈ u, RationalPiecewiseOn B.realSet (f k)) :
    RationalPiecewiseOn B.realSet (fun x ↦ ∑ k ∈ u, f k x) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Rat.cast_zero] using RationalPiecewiseOn.const B 0
  | insert k u hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k u)).add
      (ih (fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)))

private theorem normalized_local_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a k : ℝ) (ha : 0 < a) (q u : E → ℝ) (hq : ContDiff ℝ 2 q) (hu : ContDiff ℝ 2 u)
    (x : E) (near : ‖q x-u x‖ ≤ a) (near' : ‖fderiv ℝ q x - fderiv ℝ u x‖ ≤ a)
    (near'' : ‖fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ u) x‖ ≤ a) :
    let R := fun x ↦ k-a⁻¹*(q x-u x)
    ‖R x‖ ≤ |k|+1 ∧ ‖fderiv ℝ R x‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ 1 := by
  intro R
  have hdiff : Differentiable ℝ (fun x ↦ q x-u x) :=
    (hq.sub hu).differentiable (by norm_num)
  have hDq : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have diffDq := hDq.differentiable (by norm_num)
  have diffDu := hDu.differentiable (by norm_num)
  have inv_eq : a⁻¹*a = 1 := inv_mul_cancel₀ ha.ne'
  have dR : fderiv ℝ R = fun y ↦ -(a⁻¹ • (fderiv ℝ q y-fderiv ℝ u y)) := by
    funext y
    dsimp only [R]
    rw [fderiv_const_sub, fderiv_const_mul (hdiff y),
      fderiv_fun_sub (hq.differentiable (by norm_num) y) (hu.differentiable (by norm_num) y)]
  have ddR : fderiv ℝ (fderiv ℝ R) x =
      -(a⁻¹ • (fderiv ℝ (fderiv ℝ q) x-fderiv ℝ (fderiv ℝ u) x)) := by
    rw [dR]
    have h := ((diffDq x).hasFDerivAt.sub (diffDu x).hasFDerivAt).const_smul a⁻¹
    exact h.neg.fderiv
  have scale {t : ℝ} (ht : t ≤ a) : a⁻¹*t ≤ 1 := by
    rw [← inv_eq]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)
  refine ⟨(norm_sub_le _ _).trans ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs k, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact add_le_add_right (scale near) _
  · rw [dR, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact scale near'
  · rw [ddR, ContinuousLinearMap.opNorm_neg]
    apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact scale near''

set_option maxHeartbeats 1200000 in
/-- The positive drift of the state-class ranks pays for a local spline
approximation whose errors and first two derivatives can all be made small. -/
theorem controlledSplineDensity_of_local_density {M : ℚ} {m : I → S → ℝ}
    (dense : RationalSplineDensityOnBoxes I) (sqrtBound : TensorWeightSqrtBound I) :
    ControlledSplineDensity G M m := by
  classical
  intro base smooth patchAgreement e he
  obtain ⟨η, ηpos, agree⟩ := patchAgreement
  obtain ⟨h, hpos, hsmall⟩ := exists_rat_btwn (show (0 : ℝ) < η/6 by positivity)
  have hp : 0 < h := by exact_mod_cast hpos
  have width : 6*(h : ℝ) ≤ η := by linarith only [hsmall]
  let B := rationalPriceBox (I := I) M
  let X := B.realSet
  have xcompact : IsCompact X := by dsimp only [X]; rw [transport_box_eq]; exact isCompact_Icc
  have xconvex : Convex ℝ X := by dsimp only [X]; rw [transport_box_eq]; exact convex_Icc _ _
  let K := GridPoint B h
  let χ := tensorWeight B h
  let center := gridCenter B h
  let R (k : K) : NominalPatch G m (center k) (h : ℝ) :=
    Classical.choice (exists_nominalPatch m (center k) _ hpos)
  let rankQ (k : K) (s : S) := 16 * roundedRank ((R k).rank s)
  let A₀ := ∑ k : K, ∑ s : S, |((rankQ k s : ℚ) : ℝ)|
  let T := A₀+1
  have hA₀ : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have rankBound (k : K) (s : S) : |((rankQ k s : ℚ) : ℝ)| ≤ A₀ :=
    (Finset.single_le_sum (fun s _ ↦ abs_nonneg ((rankQ k s : ℚ) : ℝ)) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg ((rankQ k s : ℚ) : ℝ))
        (Finset.mem_univ k))
  have rankAgree (k : K) (s t : S) (hz : (R k).jump s t = 0) : rankQ k s = rankQ k t := by
    unfold rankQ
    rw [(R k).rankEq s t hz]
  have hχ (k : K) (x : I → ℝ) : 0 ≤ χ k x := tensorWeight_nonneg B h k x
  have χsum (x : I → ℝ) (hx : x ∈ X) : ∑ k, χ k x = 1 := tensor_partition B h hp x hx
  have χone (k : K) (x : I → ℝ) (hx : x ∈ X) : χ k x ≤ 1 := by
    rw [← χsum x hx]
    exact Finset.single_le_sum (fun k _ ↦ hχ k x) (Finset.mem_univ k)
  have χsqrt (k : K) (x : I → ℝ) (hx : x ∈ X) : χ k x ≤ √(χ k x) := by
    have hs : √(χ k x) ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (χone k x hx)
    have h := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (χ k x))
    rw [one_mul, ← pow_two, Real.sq_sqrt (hχ k x)] at h
    exact h
  have χsmooth (k : K) : ContDiff ℝ 2 (χ k) := tensorWeight_contDiff B h k
  have χnear (k : K) (x : I → ℝ) (hn : χ k x ≠ 0) : dist x (center k) ≤ (h : ℝ) :=
    tensorWeight_ne_zero_support B h hp k x hn
  obtain ⟨Cw, hCw, χgradient⟩ := sqrtBound B h hp
  have derivCompact (k : K) : ∃ J ≥ (0 : ℝ), ∀ x ∈ X,
      ‖fderiv ℝ (χ k) x‖ ≤ J ∧ ‖fderiv ℝ (fderiv ℝ (χ k)) x‖ ≤ J := by
    have hs : ContDiff ℝ 1 (fderiv ℝ (χ k)) := (χsmooth k).fderiv_right (by norm_num)
    obtain ⟨p, bdp⟩ := (xcompact.image hs.continuous.norm).bddAbove
    obtain ⟨q, bdq⟩ := (xcompact.image (hs.continuous_fderiv (by norm_num)).norm).bddAbove
    refine ⟨max 0 (max p q), le_max_left _ _, fun x hx ↦ ⟨?_,?_⟩⟩
    · exact (bdp ⟨x,hx,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (bdq ⟨x,hx,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  choose J hJ χbd using derivCompact
  let D := ∑ k, J k
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ hJ k
  have d1 (k : K) (x : I → ℝ) (hx : x ∈ X) : ‖fderiv ℝ (χ k) x‖ ≤ D :=
    (χbd k x hx).1.trans (Finset.single_le_sum (fun k _ ↦ hJ k) (Finset.mem_univ k))
  have d2 (k : K) (x : I → ℝ) (hx : x ∈ X) : ‖fderiv ℝ (fderiv ℝ (χ k)) x‖ ≤ D :=
    (χbd k x hx).2.trans (Finset.single_le_sum (fun k _ ↦ hJ k) (Finset.mem_univ k))
  let F := (Fintype.card K : ℝ)*(D*T+1)
  let L := (Fintype.card K : ℝ)*(D*T+2*D+1)
  let C := 1+2*T+F+(2*Cw*T+2)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have CF : F ≤ C := by dsimp only [C]; linarith only [hT, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCw) hT]
  have CT : 2*T ≤ C := by dsimp only [C]; linarith only [hF, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCw) hT]
  have CX : 2*Cw*T+2 ≤ C := by dsimp only [C]; linarith only [hF,hT]
  let scale := 1+T+C+L+4*C^2*(Fintype.card K : ℝ)
  have hscale : 0 < scale := by dsimp only [scale]; positivity
  have he' : (0:ℝ) < (e : ℝ) := by exact_mod_cast he
  obtain ⟨a, ha, asmall⟩ := exists_rat_btwn (show (0:ℝ) < (e : ℝ)/scale by positivity)
  have asc : (a : ℝ)*scale ≤ (e : ℝ) := (le_div_iff₀ hscale).1 asmall.le
  have aT : (a : ℝ)*T ≤ (e : ℝ) := (mul_le_mul_of_nonneg_left
    (show T ≤ scale by dsimp only [scale]; linarith only [hT,hC,hL,
      show 0 ≤ 4*C^2*(Fintype.card K : ℝ) by positivity]) ha.le).trans asc
  have aC : (a : ℝ)*C ≤ (e : ℝ) := (mul_le_mul_of_nonneg_left
    (show C ≤ scale by dsimp only [scale]; linarith only [hT,hC,hL,
      show 0 ≤ 4*C^2*(Fintype.card K : ℝ) by positivity]) ha.le).trans asc
  have aL : (a : ℝ)*(L+4*C^2*(Fintype.card K : ℝ)) ≤ (e : ℝ) :=
    (mul_le_mul_of_nonneg_left (show L+4*C^2*(Fintype.card K : ℝ) ≤ scale by
      dsimp only [scale]; linarith only [hT,hC]) ha.le).trans asc
  obtain ⟨q, qs, qp, qnear, qsame⟩ := local_splines_on_patches dense B h hp base.price smooth ha
  let H (k : K) (s : S) (x : I → ℝ) : ℝ :=
    (rankQ k s : ℚ) - (a : ℝ)⁻¹*(q k s x-base.price s x)
  let W (k : K) (s : S) (x : I → ℝ) := χ k x * H k s x
  let E₀ (s : S) (x : I → ℝ) := ∑ k, W k s x
  let P (s : S) (x : I → ℝ) :=
    ∑ k, χ k x * (q k s x - ((a*rankQ k s : ℚ) : ℝ))
  have Hsmooth (k : K) (s : S) : ContDiff ℝ 2 (H k s) :=
    contDiff_const.sub (contDiff_const.mul ((qs k s).sub (smooth s)))
  have Wsmooth (k : K) (s : S) : ContDiff ℝ 2 (W k s) := (χsmooth k).mul (Hsmooth k s)
  have Esmooth (s : S) : ContDiff ℝ 2 (E₀ s) := by
    simpa only [E₀, Finset.sum_apply] using
      (ContDiff.sum (s := Finset.univ) (f := fun k : K ↦ W k s) (fun k _ ↦ Wsmooth k s))
  have Hnorm (k : K) (s : S) (x : I → ℝ) (hx : dist x (center k) ≤ (h : ℝ)) :
      ‖H k s x‖ ≤ T ∧ ‖fderiv ℝ (H k s) x‖ ≤ 1 ∧
        ‖fderiv ℝ (fderiv ℝ (H k s)) x‖ ≤ 1 := by
    obtain ⟨n₀,n₁,n₂⟩ := qnear k s x hx
    obtain ⟨b₀,b₁,b₂⟩ := normalized_local_error (a : ℝ) (rankQ k s : ℚ) ha
      (q k s) (base.price s) (qs k s) (smooth s) x n₀ n₁ n₂
    exact ⟨b₀.trans (add_le_add_left (rankBound k s) 1), b₁, b₂⟩
  have samePrice (k : K) (s t : S) (hz : (R k).jump s t = 0) :
      EqOn (base.price s) (base.price t) (enlargedGridBox B h k).realSet :=
    fun x hx ↦ smoothed_nominal_equal_on_enlarged_patch (R k) agree hpos width s t hz x
      ((enlargedGridBox_iff hp k x).1 hx)
  have Hsame (k : K) (s t : S) (hz : (R k).jump s t = 0)
      (x : I → ℝ) (hx : dist x (center k) ≤ (h : ℝ)) :
      H k s =ᶠ[𝓝 x] H k t := by
    have hq := qsame k s t (samePrice k s t hz)
    filter_upwards [eventually_enlargedGridBox hp k hx] with y hy
    simp only [H, hq, rankAgree k s t hz, samePrice k s t hz hy]
  have Woutside (k : K) (s : S) (x : I → ℝ) (hx : (h : ℝ) < dist x (center k)) :
      W k s =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [tensorWeight_eventually_zero B h hp k hx] with y hy
    simp only [W, χ, hy, zero_mul]
  have Wabs (k : K) (s : S) (x : I → ℝ) : ‖W k s x‖ ≤ χ k x*T := by
    by_cases hx : dist x (center k) ≤ (h : ℝ)
    · simp only [W, norm_mul, Real.norm_of_nonneg (hχ k x)]
      exact mul_le_mul_of_nonneg_left (Hnorm k s x hx).1 (hχ k x)
    · simp only [(Woutside k s x (lt_of_not_ge hx)).eq_of_nhds, norm_zero]
      exact mul_nonneg (hχ k x) hT
  have Enorm (s : S) (x : I → ℝ) (hx : x ∈ X) : ‖E₀ s x‖ ≤ T := by
    unfold E₀
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ Wabs k s x).trans_eq
      (by rw [← Finset.sum_mul, χsum x hx, one_mul]))
  have Wderiv (k : K) (s : S) (x : I → ℝ) (hx : x ∈ X) :
      ‖fderiv ℝ (W k s) x‖ ≤ D*T+1 ∧
        ‖fderiv ℝ (fderiv ℝ (W k s)) x‖ ≤ D*T+2*D+1 := by
    by_cases hn : dist x (center k) ≤ (h : ℝ)
    · have hlocal := Hnorm k s x hn
      have hw' : ‖χ k x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hχ k x)]
        exact χone k x hx
      refine ⟨(norm_fderiv_mul_le (χsmooth k) (Hsmooth k s) x).trans ?_,
        (norm_fderiv2_mul_le (χsmooth k) (Hsmooth k s) x).trans ?_⟩
      · simpa only [one_mul] using add_le_add
          (mul_le_mul (d1 k x hx) hlocal.1 (norm_nonneg _) hD)
          (mul_le_mul hw' hlocal.2.1 (norm_nonneg _) zero_le_one)
      · simpa only [one_mul, mul_one] using add_le_add
          (add_le_add (mul_le_mul (d2 k x hx) hlocal.1 (norm_nonneg _) hD)
            (mul_le_mul (mul_le_mul_of_nonneg_left (d1 k x hx) (by norm_num)) hlocal.2.1
              (norm_nonneg _) (by positivity : 0 ≤ 2*D)))
          (mul_le_mul hw' hlocal.2.2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one)
    · have hz := Woutside k s x (lt_of_not_ge hn)
      have h₁ : fderiv ℝ (W k s) x = 0 := hz.fderiv_eq.trans (fderiv_const_apply 0)
      have h₂ : fderiv ℝ (fderiv ℝ (W k s)) x = 0 := by
        rw [hz.fderiv.fderiv_eq, fderiv_fun_const]
        exact congrFun (fderiv_zero : fderiv ℝ (0 : (I → ℝ) → (I → ℝ) →L[ℝ] ℝ) = 0) x
      simp only [h₁,h₂,ContinuousLinearMap.opNorm_zero]
      constructor <;> positivity
  have Ederiv (s : S) (x : I → ℝ) (hx : x ∈ X) :
      ‖fderiv ℝ (E₀ s) x‖ ≤ F ∧ ‖fderiv ℝ (fderiv ℝ (E₀ s)) x‖ ≤ L := by
    dsimp only [E₀]
    rw [spline_fderiv_sum _ _ (fun k _ ↦ Wsmooth k s),
      spline_fderiv2_sum _ _ (fun k _ ↦ Wsmooth k s)]
    have sumF : (∑ _ : K, (D*T+1)) = F := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, F]
    have sumL : (∑ _ : K, (D*T+2*D+1)) = L := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L]
    constructor
    · refine (norm_sum_le (Finset.univ : Finset K) (fun k ↦ fderiv ℝ (W k s) x)).trans ?_
      rw [← sumF]
      exact Finset.sum_le_sum fun k _ ↦ (Wderiv k s x hx).1
    · apply ContinuousLinearMap.opNorm_le_bound _ hL
      intro v
      rw [sum_apply]
      refine (norm_sum_le (Finset.univ : Finset K)
        (fun k ↦ fderiv ℝ (fderiv ℝ (W k s)) x v)).trans ?_
      calc
        _ ≤ ∑ _ : K, (D*T+2*D+1)*‖v‖ :=
          Finset.sum_le_sum fun k _ ↦ (ContinuousLinearMap.le_opNorm
            (fderiv ℝ (fderiv ℝ (W k s)) x) v).trans
              (mul_le_mul_of_nonneg_right (Wderiv k s x hx).2 (norm_nonneg v))
        _ = L*‖v‖ := by rw [← Finset.sum_mul, sumL]
  have Elip (s : S) (x : I → ℝ) (hx : x ∈ X) (y : I → ℝ) (hy : y ∈ X) :
      ‖fderiv ℝ (E₀ s) x - fderiv ℝ (E₀ s) y‖ ≤ L*‖x-y‖ :=
    xconvex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ ((Esmooth s).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (Ederiv s z hz).2) hy hx
  have Wjump (k : K) (s t : S) (x : I → ℝ) (hx : x ∈ X) :
      ‖fderiv ℝ (W k t) x-fderiv ℝ (W k s) x‖ ≤ C*(√(χ k x)*(R k).jump s t) := by
    rcases (R k).binary s t with same | diff
    · rw [same, mul_zero, mul_zero]
      by_cases hn : dist x (center k) ≤ (h : ℝ)
      · have eq := (Hsame k s t same x hn).mono
          (fun y hy ↦ congrArg (χ k y * ·) hy)
        change W k s =ᶠ[𝓝 x] W k t at eq
        simp only [eq.fderiv_eq, sub_self, norm_zero, le_refl]
      · simp only [(Woutside k s x (lt_of_not_ge hn)).fderiv_eq,
          (Woutside k t x (lt_of_not_ge hn)).fderiv_eq, sub_self, norm_zero, le_refl]
    · rw [diff, mul_one]
      by_cases hn : dist x (center k) ≤ (h : ℝ)
      · have eq : (fun y ↦ W k t y - W k s y) = fun y ↦ χ k y * (H k t y - H k s y) := by
          funext y
          dsimp only [W]
          ring
        rw [← spline_fderiv_sub (Wsmooth k t) (Wsmooth k s), eq]
        have local₀ := Hnorm k s x hn
        have local₁ := Hnorm k t x hn
        have val : ‖H k t x - H k s x‖ ≤ 2*T :=
          (norm_sub_le _ _).trans (by linarith only [local₀.1,local₁.1])
        have dv : ‖fderiv ℝ (fun y ↦ H k t y-H k s y) x‖ ≤ 2 := by
          rw [spline_fderiv_sub (Hsmooth k t) (Hsmooth k s)]
          exact (norm_sub_le _ _).trans (by linarith only [local₀.2.1,local₁.2.1])
        apply (norm_fderiv_mul_le (χsmooth k) ((Hsmooth k t).sub (Hsmooth k s)) x).trans
        rw [Real.norm_of_nonneg (hχ k x)]
        have h₁ := mul_le_mul (χgradient k x hx) val (norm_nonneg _) (by positivity)
        have h₂ := mul_le_mul (χsqrt k x hx) dv (norm_nonneg _) (Real.sqrt_nonneg _)
        exact (add_le_add h₁ h₂).trans ((le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right CX (Real.sqrt_nonneg _)))
      · simp only [(Woutside k s x (lt_of_not_ge hn)).fderiv_eq,
          (Woutside k t x (lt_of_not_ge hn)).fderiv_eq, sub_self, norm_zero]
        positivity
  have Ejump (s t : S) (x d : I → ℝ) (hx : x ∈ X) :
      |fderiv ℝ (E₀ t) x d-fderiv ℝ (E₀ s) x d| ≤
        C*(∑ k, √(χ k x)*(R k).jump s t)*‖d‖ := by
    rw [← sub_apply, ← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [E₀]
    rw [spline_fderiv_sum _ _ (fun k _ ↦ Wsmooth k t),
      spline_fderiv_sum _ _ (fun k _ ↦ Wsmooth k s), ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ Wjump k s t x hx)
  have difference (s : S) (x : I → ℝ) (hx : x ∈ X) :
      P s x-base.price s x = -(a : ℝ)*E₀ s x := by
    have hm : ∑ k, χ k x * base.price s x = base.price s x := by
      rw [← Finset.sum_mul, χsum x hx, one_mul]
    calc
      _ = (∑ k, χ k x * (q k s x - ((a*rankQ k s : ℚ) : ℝ))) -
          ∑ k, χ k x*base.price s x := by rw [hm]
      _ = _ := by
        dsimp only [E₀, W, H]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        field_simp
        ring
  refine ⟨P,⟨?_,?_,?_,?_⟩⟩
  · intro s
    simpa only [P, Finset.sum_apply] using (ContDiff.sum (s := Finset.univ)
      (f := fun k : K ↦ fun x ↦ χ k x * (q k s x-((a*rankQ k s : ℚ) : ℝ)))
      (fun k _ ↦ (χsmooth k).mul ((qs k s).sub contDiff_const)))
  · intro s
    exact piecewise_finset_sum B Finset.univ _ fun k _ ↦
      (tensorWeight_piecewise B h hp k).mul ((qp k s).sub (RationalPiecewiseOn.const B (a*rankQ k s)))
  · intro s x hx
    have hx' := feasibleCeiling_mem_rationalPriceBox hx
    rw [difference s x hx', abs_mul, abs_neg, abs_of_pos ha, ← Real.norm_eq_abs (E₀ s x)]
    exact (mul_le_mul_of_nonneg_left (Enorm s x hx') ha.le).trans aT
  · intro s w σ Z hw hZ cap E l V
    let A := TreeOutcome G s
    let hist := Game.History.initial (G := G) s
    let p : A → ℝ := outcomeNominalMass σ hist
    let Δ (z : A) := Z z-w
    let d (z : A) := √(∑ i, (Δ z i)^2)
    let grad (i : I) := fderiv ℝ (E₀ s) w (Pi.single i 1)
    let g (z : A) := fderiv ℝ (E₀ z.2) w (Δ z) - fderiv ℝ (E₀ s) w (Δ z)
    let cut (k : K) (z : A) := (R k).jump s z.2
    let r (k : K) (t : S) := if dist w (center k) ≤ (h : ℝ) then H k t w else 0
    have hp' (z : A) : 0 ≤ p z := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have mass : ∑ z, p z = 1 := outcomeNominalMass_sum σ hist
    have avg (f : A → ℝ) : E f = ∑ z, p z * f z := by
      change nominalTreeMean G s σ f = _
      rw [Fintype.sum_prod_type]
      change (∑ b : G.JointAction s, (G.jointPMF σ hist b).toReal *
          ∑ t, (G.transition s b t).toReal * f (b,t)) =
        ∑ b : G.JointAction s, ∑ t, ((G.jointPMF σ hist b).toReal *
          (G.transition s b t).toReal) * f (b,t)
      simp only [mul_assoc, ← Finset.mul_sum]
    have wx := feasibleCeiling_mem_rationalPriceBox hw
    have zx (z : A) := feasibleCeiling_mem_rationalPriceBox (hZ z)
    have deltaAvg (i : I) : (∑ z, p z*Δ z i) = E (fun z ↦ Z z i)-w i := by
      simp only [Δ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← avg (fun z ↦ Z z i), ← Finset.sum_mul, mass, one_mul]
    have slack (i : I) : (∑ z, p z*Δ z i) ≤ 0 := by
      have hm := (nominalTreeMean_le_ceiling G s σ (fun z ↦ Z z i) i).trans (cap i)
      change E (fun z ↦ Z z i) ≤ _ at hm
      rw [deltaAvg]
      exact sub_nonpos.mpr hm
    have rank_diff (k : K) (z : A) : |r k z.2-r k s| ≤ C*cut k z := by
      by_cases near : dist w (center k) ≤ (h : ℝ)
      · rcases (R k).binary s z.2 with hs | hs
        · dsimp only [r, cut]
          rw [ite_eq_left near, ite_eq_left near, (Hsame k s z.2 hs w near).eq_of_nhds, hs]
          simp
        · simp only [r, ite_eq_left near, cut, hs, mul_one]
          have ht := (abs_sub _ _).trans (add_le_add
            (by simpa only [Real.norm_eq_abs] using (Hnorm k z.2 w near).1)
            (by simpa only [Real.norm_eq_abs] using (Hnorm k s w near).1))
          exact ht.trans (by linarith only [CT])
      · have hcut : 0 ≤ cut k z := by
          change 0 ≤ (R k).jump s z.2
          rcases (R k).binary s z.2 with hs | hs <;> simp [hs]
        simpa only [r, ite_eq_right near, sub_self, abs_zero] using mul_nonneg hC hcut
    have cut_drift (k : K) (hactive : 0 < χ k w) :
        (1/2:ℝ)*(∑ z, p z*cut k z) ≤ r k s-∑ z, p z*r k z.2 := by
      have near := χnear k w hactive.ne'
      have hm (i : I) := (dist_pi_le_iff hpos.le).1 near i
      simp only [Real.dist_eq, abs_le] at hm
      have drift : (∑ z, p z*cut k z) + (∑ z, p z*(R k).rank z.2) ≤ (R k).rank s := by
        apply outcomeNominalMass_rank_drift σ hist (R k) Z w (fun z i ↦ (hZ z i).2.1)
        · intro i
          change m i s ≤ center k i+4*(h : ℝ)
          linarith only [(hw i).2.1,(hm i).2,hpos]
        · intro i
          linarith only [(hm i).2]
        · intro i
          let x : StateProduct G s := fun j ↦ σ j (Game.History.initial s)
          change nominalTreeCeiling G s (stateProductProfile x) (fun z ↦ Z z i) i ≤ w i
          have hprofile : (fun j ↦ stateProductProfile x j (Game.History.initial s)) = x :=
            funext (stateProductProfile_initial x)
          unfold nominalTreeCeiling
          rw [hprofile]
          exact cap i
      have rounded := roundedRank_preserves_drift p (fun z ↦ (R k).rank z.2) (cut k)
        ((R k).rank s) hp' mass (fun z ↦ (R k).binary s z.2)
        (fun z hz ↦ ((R k).rankEq s z.2 hz).symm) drift
      let err (t : S) := (a : ℝ)⁻¹*(q k t w-base.price t w)
      have errsmall (t : S) : |err t| ≤ 1 := by
        have he := (qnear k t w near).1
        rw [Real.norm_eq_abs] at he
        simp only [err, abs_mul, abs_of_pos (inv_pos.mpr ha)]
        exact (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
      dsimp only [r]
      simp only [ite_eq_left near, H, rankQ, Rat.cast_mul, Rat.cast_ofNat]
      exact perturbed_rank_drift p (fun z ↦ (roundedRank ((R k).rank z.2) : ℝ))
        (fun z ↦ err z.2) (cut k) (roundedRank ((R k).rank s)) (err s) hp' mass
        (fun z ↦ (R k).binary s z.2) (fun z ↦ errsmall z.2) (errsmall s)
        (fun z zero ↦ by simp only [err, qsame k s z.2 (samePrice k s z.2 zero),
          samePrice k s z.2 zero ((enlargedGridBox_iff hp k w).2 (by linarith only [near,hpos]))])
        (by linarith only [rounded])
    have repr (t : S) : E₀ t w = ∑ k, χ k w*r k t := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hn : dist w (center k) ≤ (h : ℝ)
      · simp only [W, r, ite_eq_left hn]
      · have hz : χ k w = 0 := by
          by_contra nz
          exact hn (χnear k w nz)
        simp only [W, hz, zero_mul]
    have gradBound (i : I) : |grad i| ≤ C := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ (E₀ s) w) (Pi.single i (1:ℝ))
      rw [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] at h
      exact (h.trans (Ederiv s w wx).1).trans CF
    have dnorm (z : A) : ‖Δ z‖ ≤ d z := supNorm_le_square_sum _
    have d2norm (z : A) : ‖Δ z‖^2 ≤ d z^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (dnorm z) _
    have dg (z : A) : |g z| ≤ C*(∑ k, √(χ k w)*cut k z)*|d z| := by
      apply (Ejump s z.2 w (Δ z) wx).trans
      apply mul_le_mul_of_nonneg_left ((dnorm z).trans (le_abs_self _))
      apply mul_nonneg hC
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (by change 0 ≤ (R k).jump s z.2
            rcases (R k).binary s z.2 with hs | hs <;> simp [hs])
    have taylor (z : A) : E₀ z.2 (Z z)-E₀ z.2 w ≤
        (∑ i, grad i*Δ z i) + g z + L*d z^2 := by
      have ht := smooth_first_order_bound (E₀ z.2) ((Esmooth z.2).differentiable (by norm_num))
        X L hL (Elip z.2) w (Δ z) (fun t ht ↦ by
          have hm := xconvex wx (zx z) (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
          convert hm using 1
          funext i
          simp only [Δ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring)
      rw [show w+Δ z=Z z by dsimp only [Δ]; abel] at ht
      have heq : (∑ i, grad i*Δ z i) = fderiv ℝ (E₀ s) w (Δ z) :=
        (directional_eq_sum _ _).symm
      rw [heq]
      dsimp only [g]
      linarith only [ht, mul_le_mul_of_nonneg_left (d2norm z) hL]
    have result := nominal_normalized_patch_transport p d (fun z ↦ E₀ z.2 w)
      (fun z ↦ E₀ z.2 (Z z)) g (fun k ↦ χ k w) (fun k ↦ r k s) (fun k z ↦ r k z.2) cut
      Δ grad C L (a : ℝ) ha.le hp' mass (fun k ↦ hχ k w)
      (fun k z ↦ (R k).binary s z.2) rank_diff cut_drift (fun z ↦ repr z.2)
      dg taylor gradBound slack
    have meanΔ (i : I) : -(∑ z, p z*Δ z i) = w i - E (fun z ↦ Z z i) := by
      rw [deltaAvg, neg_sub]
    have meanV : (∑ z, p z*d z^2) = V := by
      simp only [d, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      change (∑ z, p z*(∑ i, (Z z i-w i)^2)) = E (fun z ↦ ∑ i, (Z z i-w i)^2)
      exact (avg _).symm
    rw [← repr s, ← avg (fun z ↦ E₀ z.2 (Z z)), meanV] at result
    simp_rw [meanΔ] at result
    change (a : ℝ)*(E (fun z ↦ E₀ z.2 (Z z))-E₀ s w) ≤
      (a : ℝ)*(C*l+(L+4*C^2*(Fintype.card K : ℝ))*V) at result
    have lhs :
        (P s w-E (fun z ↦ P z.2 (Z z))) - (base.price s w-E (fun z ↦ base.price z.2 (Z z))) =
        (a : ℝ)*(E (fun z ↦ E₀ z.2 (Z z))-E₀ s w) := by
      have funEq : (fun z ↦ P z.2 (Z z)) - (fun z ↦ base.price z.2 (Z z)) =
          (-(a : ℝ)) • (fun z ↦ E₀ z.2 (Z z)) :=
        funext fun z ↦ difference z.2 (Z z) (zx z)
      have ex := congrArg E funEq
      rw [map_sub, map_smul, smul_eq_mul] at ex
      linarith only [ex, difference s w wx]
    have hl : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ by rw [← meanΔ]; exact neg_nonneg.mpr (slack i)
    have hv : 0 ≤ V := by rw [← meanV]; exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (hp' z) (sq_nonneg _)
    rw [lhs]
    apply result.trans
    calc
      _ = ((a : ℝ)*C)*l + ((a : ℝ)*(L+4*C^2*(Fintype.card K : ℝ)))*V := by ring
      _ ≤ (e : ℝ)*l + (e : ℝ)*V :=
        add_le_add (mul_le_mul_of_nonneg_right aC hl) (mul_le_mul_of_nonneg_right aL hv)
      _ = _ := by ring

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.controlledSplineDensity_of_local_density
