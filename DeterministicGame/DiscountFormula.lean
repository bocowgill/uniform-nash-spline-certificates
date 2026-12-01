module

public import DeterministicGame.DiscountRegularity
public import DeterministicGame.PolynomialConditions
public import DeterministicGame.TableDiscount

/-! # The exact ordered-field conditions for discounted Bellman values -/

@[expose] public section

open StochasticGame Set Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

private instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

abbrev WeightIndex (s : S) := Σ j, G.Action j s

/-- A real coordinate vector in the product of individual action simplices. -/
def LegalWeight (s : S) (w : WeightIndex G s → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ j : I, (∑ a : G.Action j s, w ⟨j, a⟩) = 1

def weightOfProduct (s : S) (x : StateProduct G s) : WeightIndex G s → ℝ :=
  fun a ↦ (x a.1 a.2).toReal

omit [Fintype I] [Fintype S] in
theorem weightOfProduct_legal (s : S) (x : StateProduct G s) :
    LegalWeight G s (weightOfProduct G s x) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, fun j ↦ ?_⟩
  change (∑ a, (x j a).toReal) = 1
  rw [← ENNReal.toReal_sum (fun a _ ↦ (x j).apply_ne_top a)]
  have hh : ∑ a, x j a = 1 := by simpa only [tsum_fintype] using (x j).tsum_coe
  rw [hh, ENNReal.toReal_one]

def productOfWeight (s : S) (w : WeightIndex G s → ℝ) (h : LegalWeight G s w) :
    StateProduct G s := fun j ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal (w ⟨j, a⟩)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ h.1 ⟨j, a⟩), h.2 j, ENNReal.ofReal_one])

omit [Fintype I] [Fintype S] in
theorem weightOfProduct_productOfWeight (s : S) (w : WeightIndex G s → ℝ)
    (h : LegalWeight G s w) : weightOfProduct G s (productOfWeight G s w h) = w := by
  funext a
  simp only [weightOfProduct, productOfWeight, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h.1 a)]

/-- The one-step score is polynomial in the discount, continuation vector
and rival weights. Only the prescribed pure response enters the action filter. -/
def polynomialScore (i : I) (s : S) (b : G.Action i s) (δ : ℝ)
    (v : S → ℝ) (w : WeightIndex G s → ℝ) : ℝ := by
  classical
  exact ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, w ⟨j, a j⟩) *
    (δ * G.reward i s a + (1 - δ) * ∑ t, (G.transition s a t).toReal * v t)

private theorem score_at_product (i : I) (s : S) (b : G.Action i s)
    (δ : ℝ) (v : S → ℝ) (x : StateProduct G s) :
    polynomialScore G i s b δ v (weightOfProduct G s x) =
      statePure G i s x (fun a ↦
        δ * G.reward i s a + (1 - δ) * ∑ t, (G.transition s a t).toReal * v t) b := by
  classical
  unfold polynomialScore statePure weightOfProduct
  congr 4

private theorem ciSup_finite_lt_iff {A : Type} [Fintype A] [Nonempty A]
    (a : A → ℝ) (c : ℝ) : (⨆ b, a b) < c ↔ ∀ b, a b < c := by
  constructor
  · intro h b
    exact (le_ciSup (Set.finite_range _).bddAbove b).trans_lt h
  · intro h
    obtain ⟨z, hz⟩ := (Set.finite_range a).exists_maximal (Set.range_nonempty a)
    obtain ⟨b, hb⟩ := hz.1
    have hsup : (⨆ j, a j) ≤ z := by
      apply ciSup_le
      intro j
      by_contra! hbad
      exact hbad.not_ge (hz.2 (Set.mem_range_self j) hbad.le)
    exact hsup.trans_lt (hb ▸ h b)

/-- The strict upper cut of the Bellman coordinate is exactly one
existential test over the product simplex, with finitely many pure replies. -/
theorem weightedStep_lt_iff (i : I) (s : S) (δ : ℝ) (v : S → ℝ) (c : ℝ) :
    weightedStep G i δ v s < c ↔
      ∃ w : WeightIndex G s → ℝ, LegalWeight G s w ∧
        ∀ b, polynomialScore G i s b δ v w < c := by
  let f (a : G.JointAction s) := δ * G.reward i s a +
    (1 - δ) * ∑ t, (G.transition s a t).toReal * v t
  change oneStepMinmax G i s f < c ↔ _
  constructor
  · intro h
    obtain ⟨x, hx⟩ := approximate_minmax G i s f
      ((c - oneStepMinmax G i s f) / 2) (by linarith)
    refine ⟨weightOfProduct G s x, weightOfProduct_legal G s x, fun b ↦ ?_⟩
    rw [score_at_product]
    exact (ciSup_finite_lt_iff (statePure G i s x f) c).1 (by
      dsimp [oneStepUpper] at hx
      linarith only [hx, h]) b
  · rintro ⟨w, hw, hs⟩
    let x := productOfWeight G s w hw
    have hh : ∀ b, statePure G i s x f b < c := by
      intro b
      have he := score_at_product G i s b δ v x
      change polynomialScore G i s b δ v (weightOfProduct G s (productOfWeight G s w hw)) = _ at he
      rw [weightOfProduct_productOfWeight] at he
      exact he ▸ hs b
    exact (oneStepMinmax_le G i s f x).trans_lt ((ciSup_finite_lt_iff _ c).2 hh)

omit [Fintype S] in
theorem legalWeight_polynomial {A : Type} (s : S) (w : WeightIndex G s → (A → ℝ) → ℝ)
    (hw : ∀ a, PolynomialExpression (w a)) :
    PolynomialCondition A {x | LegalWeight G s (fun a ↦ w a x)} := by
  refine ((PolynomialCondition.allFinite fun a ↦
    PolynomialCondition.weak (PolynomialExpression.constant 0) (hw a)).intersect
      (PolynomialCondition.allFinite fun j : I ↦
        PolynomialCondition.equal (PolynomialExpression.sum Finset.univ
          (fun a _ ↦ hw ⟨j, a⟩)) (PolynomialExpression.constant 1))).congr ?_
  intro x
  rfl

theorem polynomialScore_expression {A : Type} (i : I) (s : S) (b : G.Action i s)
    (d : (A → ℝ) → ℝ) (v : S → (A → ℝ) → ℝ) (w : WeightIndex G s → (A → ℝ) → ℝ)
    (hd : PolynomialExpression d) (hv : ∀ t, PolynomialExpression (v t))
    (hw : ∀ a, PolynomialExpression (w a)) :
    PolynomialExpression (fun x ↦ polynomialScore G i s b (d x)
      (fun t ↦ v t x) (fun a ↦ w a x)) := by
  classical
  unfold polynomialScore
  apply PolynomialExpression.sum
  intro a _
  exact (PolynomialExpression.prod _ fun j _ ↦ hw ⟨j, a j⟩).mul
    ((hd.mul (PolynomialExpression.constant _)).add
      (((PolynomialExpression.constant 1).sub hd).mul (PolynomialExpression.sum _
        fun t _ ↦ (PolynomialExpression.constant _).mul (hv t))))

/-- A weighted Bellman strict upper cut is an ordered-field condition in the
discount, continuation and threshold. -/
theorem weightedStep_lt_polynomial {A : Type} (i : I) (s : S)
    (d : (A → ℝ) → ℝ) (v : S → (A → ℝ) → ℝ) (c : (A → ℝ) → ℝ)
    (hd : PolynomialExpression d) (hv : ∀ t, PolynomialExpression (v t))
    (hc : PolynomialExpression c) :
    PolynomialCondition A {x | weightedStep G i (d x) (fun t ↦ v t x) s < c x} := by
  let B := WeightIndex G s
  let D := A ⊕ B
  let dl (x : D → ℝ) := d (fun a ↦ x (Sum.inl a))
  let vl (t : S) (x : D → ℝ) := v t (fun a ↦ x (Sum.inl a))
  let cl (x : D → ℝ) := c (fun a ↦ x (Sum.inl a))
  let wr (b : B) (x : D → ℝ) := x (Sum.inr b)
  have wpoly (b : B) : PolynomialExpression (wr b) := PolynomialExpression.coordinate _
  have hweights := legalWeight_polynomial G s wr wpoly
  have htests := PolynomialCondition.allFinite fun b : G.Action i s ↦
    PolynomialCondition.strict
      (polynomialScore_expression G i s b dl vl wr (hd.reindex Sum.inl) (fun t ↦ (hv t).reindex Sum.inl) wpoly)
      (hc.reindex Sum.inl)
  refine (hweights.intersect htests).existsBlock.congr ?_
  intro x
  exact (weightedStep_lt_iff G i s (d x) (fun t ↦ v t x) (c x)).symm

private theorem eq_of_same_strict_cuts {x y : ℝ} (h : ∀ c : ℝ, x < c ↔ y < c) :
    x = y := by
  apply le_antisymm
  · exact le_of_not_gt fun hbad ↦ (lt_irrefl x) ((h x).mpr hbad)
  · exact le_of_not_gt fun hbad ↦ (lt_irrefl y) ((h y).mp hbad)

/-- The Bellman fixed point equation has an ordered-field formula via
equality of strict upper cuts. -/
theorem weightedFixed_polynomial {A : Type} (i : I)
    (d : (A → ℝ) → ℝ) (v : S → (A → ℝ) → ℝ)
    (hd : PolynomialExpression d) (hv : ∀ t, PolynomialExpression (v t)) :
    PolynomialCondition A {x | weightedStep G i (d x) (fun t ↦ v t x) = fun t ↦ v t x} := by
  let D := A ⊕ Unit
  let c (x : D → ℝ) := x (Sum.inr ())
  let dl (x : D → ℝ) := d (fun a ↦ x (Sum.inl a))
  let vl (s : S) (x : D → ℝ) := v s (fun a ↦ x (Sum.inl a))
  have hc : PolynomialExpression c := PolynomialExpression.coordinate _
  have hl (s : S) := weightedStep_lt_polynomial G i s dl vl c
    (hd.reindex Sum.inl) (fun t ↦ (hv t).reindex Sum.inl) hc
  have hr (s : S) := PolynomialCondition.strict ((hv s).reindex (B := D) Sum.inl) hc
  refine (PolynomialCondition.allFinite fun s ↦
    ((hl s).deduct (hr s) |>.intersect ((hr s).deduct (hl s))).forAll).congr ?_
  intro x
  change (∀ s (y : Unit → ℝ),
    (weightedStep G i (d x) (fun t ↦ v t x) s < y () → v s x < y ()) ∧
    (v s x < y () → weightedStep G i (d x) (fun t ↦ v t x) s < y ())) ↔
      weightedStep G i (d x) (fun t ↦ v t x) = fun t ↦ v t x
  constructor
  · intro h
    funext s
    apply eq_of_same_strict_cuts
    intro t
    exact ⟨(h s (fun _ ↦ t)).1, (h s (fun _ ↦ t)).2⟩
  · intro h s y
    have he := congrFun h s
    rw [he]
    exact ⟨id, id⟩

/-- Over the positive discount interval the curve is the unique fixed point.
The zero extension outside the interval also has a polynomial description. -/
theorem discountCurve_graph_polynomial {A : Type} (i : I)
    (d : (A → ℝ) → ℝ) (v : S → (A → ℝ) → ℝ)
    (hd : PolynomialExpression d) (hv : ∀ t, PolynomialExpression (v t)) :
    PolynomialCondition A {x | discountCurve G i (d x) = fun t ↦ v t x} := by
  have domain := (PolynomialCondition.strict (PolynomialExpression.constant 0) hd).intersect
    (PolynomialCondition.weak hd (PolynomialExpression.constant 1))
  have fixed := weightedFixed_polynomial G i d v hd hv
  have outside := PolynomialCondition.allFinite fun t ↦
    PolynomialCondition.equal (hv t) (PolynomialExpression.constant 0)
  refine ((domain.intersect fixed).disjoin (domain.complement.intersect outside)).congr ?_
  intro x
  change (((d x ∈ Ioc 0 1) ∧ weightedStep G i (d x) (fun t ↦ v t x) = fun t ↦ v t x) ∨
    (d x ∉ Ioc 0 1 ∧ ∀ t, v t x = 0)) ↔ discountCurve G i (d x) = fun t ↦ v t x
  by_cases h : d x ∈ Ioc (0 : ℝ) 1
  · rw [show discountCurve G i (d x) = _ from discountCurve_eq G i _ h]
    simp only [h, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro he
      exact ((weightedStep_contracting G i (d x) h.1 h.2).fixedPoint_unique he).symm
    · intro he
      rw [← he]
      exact (discountedBellman_eq G i _ h.1 h.2).symm
  · rw [discountCurve, dite_eq_right h]
    simp only [h, false_and, not_false_eq_true, true_and, false_or]
    exact ⟨fun he ↦ by ext t; exact (he t).symm, fun he t ↦ (congrFun he t).symm⟩

/-- The exact unary condition needed by the local monotonicity proof.
The bound block contains the right-hand point and both candidate value vectors. -/
theorem discountRightMinimum_polynomial (i : I) (s : S) :
    PolynomialCondition Unit {x | RightLocalMinimum (fun d ↦ discountCurve G i d s) (x ())} := by
  let A := Unit ⊕ Unit
  let B := Unit ⊕ (S ⊕ S)
  let D := A ⊕ B
  let d (x : D → ℝ) := x (Sum.inl (Sum.inl ()))
  let r (x : A → ℝ) := x (Sum.inr ())
  let rightPoint (x : D → ℝ) := x (Sum.inr (Sum.inl ()))
  let v₀ (t : S) (x : D → ℝ) := x (Sum.inr (Sum.inr (Sum.inl t)))
  let v₁ (t : S) (x : D → ℝ) := x (Sum.inr (Sum.inr (Sum.inr t)))
  have hd : PolynomialExpression d := PolynomialExpression.coordinate _
  have hr : PolynomialExpression r := PolynomialExpression.coordinate _
  have hy : PolynomialExpression rightPoint := PolynomialExpression.coordinate _
  have hv₀ (t : S) : PolynomialExpression (v₀ t) := PolynomialExpression.coordinate _
  have hv₁ (t : S) : PolynomialExpression (v₁ t) := PolynomialExpression.coordinate _
  have hm₀ := discountCurve_graph_polynomial G i d v₀ hd hv₀
  have hm₁ := discountCurve_graph_polynomial G i rightPoint v₁ hy hv₁
  have segment := (PolynomialCondition.strict hd hy).intersect
    (PolynomialCondition.strict hy (hd.add (hr.reindex (B := D) Sum.inl)))
  have comparison := ((segment.intersect hm₀).intersect hm₁).deduct
    (PolynomialCondition.weak (hv₀ s) (hv₁ s))
  have radius := PolynomialCondition.strict (PolynomialExpression.constant 0) hr
  refine (radius.intersect comparison.forAll).existsBlock.congr ?_
  intro x
  change (∃ w : Unit → ℝ, 0 < w () ∧ ∀ z : B → ℝ,
    (((x () < z (Sum.inl ()) ∧ z (Sum.inl ()) < x () + w ()) ∧
      discountCurve G i (x ()) = (fun t ↦ z (Sum.inr (Sum.inl t)))) ∧
      discountCurve G i (z (Sum.inl ())) = (fun t ↦ z (Sum.inr (Sum.inr t)))) →
      z (Sum.inr (Sum.inl s)) ≤ z (Sum.inr (Sum.inr s))) ↔
    RightLocalMinimum (fun d ↦ discountCurve G i d s) (x ())
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w (), hw, fun y hy ↦ ?_⟩
    let z : B → ℝ := Sum.elim (fun _ ↦ y)
      (Sum.elim (discountCurve G i (x ())) (discountCurve G i y))
    exact h z ⟨⟨hy, rfl⟩, rfl⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨fun _ ↦ a, ha, fun z hz ↦ ?_⟩
    have h₀ := congrFun hz.1.2 s
    have h₁ := congrFun hz.2 s
    rw [← h₀, ← h₁]
    exact h _ hz.1.1

/-- The one-free-real-variable consequence of real quantifier elimination.
This is the precise external algebraic obligation for the monotonicity route. -/
def UnaryPolynomialElimination : Prop :=
  ∀ T : Set ℝ, PolynomialCondition Unit {x | x () ∈ T} → UnarySignSet T

theorem discountSample_eventually_monotone_of_elimination
    (eliminate : UnaryPolynomialElimination) (i : I) (s : S) :
    ∃ k, Monotone (fun n ↦ discountSample G i (n + k) s) ∨
      Antitone (fun n ↦ discountSample G i (n + k) s) :=
  discountSample_eventually_monotone_of_signs G i s
    (eliminate _ (discountRightMinimum_polynomial G i s))

theorem discountSample_variation_of_elimination
    (eliminate : UnaryPolynomialElimination) (i : I) :
    Summable (fun n ↦ dist (discountSample G i n) (discountSample G i (n + 1))) :=
  discountSample_variation_of_eventual_monotone G i
    (discountSample_eventually_monotone_of_elimination G eliminate i)

/-- Unary real elimination supplies both summable-variation conditions in
the table-game proof and yields a single threshold for every adaptive rule. -/
theorem robust_offpath_of_elimination (eliminate : UnaryPolynomialElimination)
    (θ : ℝ≥0∞) (hθ : θ < 1) :
    ∃ m : I → S → ℝ, (∀ i, Tendsto (finiteUpper G i) atTop (𝓝 (m i))) ∧
      let err := 2 * G.rewardBound *
        ((1 / (1 - θ.toReal)) ^ ExitSystem.perturbationExponent (Fintype.card S) - 1)
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∀ N ≥ H, ∀ i (Q : RelativeRows G θ)
        (h : G.History) (σ : G.Profile), ∃ τ : G.Strategy i,
          m i h.current - err - ε < Q.expectedAverageFrom hθ h (G.revise σ i τ) i N :=
  robust_offpath_of_variation G θ hθ.le hθ
    (discountSample_variation_of_elimination G eliminate)
    (fun i ↦ discountSample_variation_of_elimination (tableGame G θ hθ.le) eliminate (some i))

#print axioms weightedStep_lt_iff
#print axioms weightedStep_lt_polynomial
#print axioms discountCurve_graph_polynomial
#print axioms discountRightMinimum_polynomial
#print axioms discountSample_eventually_monotone_of_elimination
#print axioms robust_offpath_of_elimination

end

end DeterministicGame
