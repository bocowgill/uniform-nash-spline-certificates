module

public import DeterministicGame.NominalPriceEnvelope
public import DeterministicGame.FiniteMarkovPotential

/-! # Constancy of the nominal price on closed communicating classes -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance nominalClassJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

def classKernel (C : Finset S) (σ : G.Profile) (s t : C) : ℝ :=
  ∑ a : G.JointAction s.1, (G.jointPMF σ (Game.History.initial s.1) a).toReal *
    (G.transition s.1 a t.1).toReal

/-- Supported moves carry the common price. Any unilateral move outside
the moving player's support sees the successor floor. The nominal Bellman
inequality therefore makes the price subharmonic inside a closed class. -/
theorem rightNominalPrice_class_step_at (M : ℝ) (m : I → S → ℝ) (C : Finset S)
    (σ : G.Profile) (w : I → ℝ)
    (hw : ∀ s : C, w ∈ orthant m s.1)
    (s : C)
    (close : ∀ (a : G.JointAction s.1) (t : S),
      G.jointPMF σ (Game.History.initial s.1) a ≠ 0 → t ∉ C → G.transition s.1 a t = 0)
    (cap : ∀ i, nominalTreeCeiling G s.1 σ (fun a ↦ m i a.2) i ≤ w i) :
    (∑ t : C, classKernel C σ s t = 1) ∧
    rightNominalPrice (G := G) M m s.1 w ≤
      ∑ t : C, classKernel C σ s t * rightNominalPrice (G := G) M m t.1 w := by
  classical
  let U (s : S) (z : I → ℝ) := rightNominalPrice (G := G) M m s z
  let K := classKernel C σ
  have row {s : S} (a : G.JointAction s) : ∑ t, (G.transition s a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    simpa only [tsum_fintype,ENNReal.toReal_one] using congrArg ENNReal.toReal (G.transition s a).tsum_coe
  have qmass (s : S) : ∑ a : G.JointAction s, (G.jointPMF σ (Game.History.initial s) a).toReal = 1 := by
    let q : PMF (G.JointAction s) := G.jointPMF σ (Game.History.initial s)
    change (∑ a, (q a).toReal) = 1
    rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a)]
    simpa only [tsum_fintype,ENNReal.toReal_one] using congrArg ENNReal.toReal q.tsum_coe
  have meanEq (V : S → ℝ) :
      nominalTreeMean G s.1 σ (fun a ↦ V a.2) = ∑ t : C, K s t * V t.1 := by
    dsimp only [nominalTreeMean,K,classKernel]
    simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_subtype C (by simp : ∀ t, t ∈ C ↔ t ∈ C)
      (fun t ↦ ((G.jointPMF σ (Game.History.initial s.1)) a).toReal *
          (((G.transition s.1 a) t).toReal * V t))]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    by_cases ha : G.jointPMF σ (Game.History.initial s.1) a = 0
    · have he := congrArg ENNReal.toReal ha
      rw [ENNReal.toReal_zero] at he
      exact (show (G.jointPMF σ (Game.History.initial s.1) a).toReal *
        ((G.transition s.1 a t).toReal*V t) = 0 from by
          simp only [he,zero_mul])
    · simp [close a t ha ht]
  have mass : ∑ t : C, K s t = 1 := by
    have e := meanEq (fun _ ↦ 1)
    simp only [nominalTreeMean,mul_one, row] at e
    exact e.symm.trans (qmass _)
  have drift : U s.1 w ≤ ∑ t : C, K s t * U t.1 w := by
    let h := Game.History.initial (G := G) s.1
    let q := G.jointPMF σ h
    let Z (a : TreeOutcome G s.1) : I → ℝ :=
      if q a.1 ≠ 0 ∧ a.2 ∈ C then w else fun i ↦ m i a.2
    have zfloor (a : TreeOutcome G s.1) : Z a ∈ orthant m a.2 := by
      dsimp only [Z]
      split_ifs with ha
      · exact hw ⟨a.2,ha.2⟩
      · exact fun _ ↦ le_rfl
    have matchMean (f : TreeOutcome G s.1 → (I → ℝ) → ℝ) :
        nominalTreeMean G s.1 σ (fun a ↦ f a (Z a)) =
        nominalTreeMean G s.1 σ (fun a ↦ f a w) := by
      unfold nominalTreeMean
      apply Finset.sum_congr rfl
      intro a _
      change (q a).toReal * _ = (q a).toReal * _
      by_cases ha : q a = 0
      · simp [ha]
      · congr 1
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t ∈ C
        · simp only [Z,ite_eq_left (show q a ≠ 0 ∧ t ∈ C from ⟨ha,ht⟩)]
        · simp only [close a t ha ht,ENNReal.toReal_zero,zero_mul]
    have rowEq (a : G.JointAction s.1) (ha : q a ≠ 0) (i : I) :
        ∑ t, (G.transition s.1 a t).toReal * Z (a,t) i = w i := by
      rw [← one_mul (w i),← row a,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ∈ C
      · simp only [Z,ite_eq_left (show q a ≠ 0 ∧ t ∈ C from ⟨ha,ht⟩)]
      · simp only [close a t ha ht,ENNReal.toReal_zero,zero_mul]
    have branchCap (i : I) :
        nominalTreeCeiling G s.1 σ (fun a ↦ Z a i) i ≤ w i := by
      apply ciSup_le
      intro b
      let f (a : G.JointAction s.1) := ∑ t, (G.transition s.1 a t).toReal * Z (a,t) i
      let x : StateProduct G s.1 := fun j ↦ σ j h
      change statePure G i s.1 x f b ≤ _
      have splitQ (a : G.JointAction s.1) :
          q a = (σ i h (a i)) * ∏ j ∈ Finset.univ.erase i, σ j h (a j) := by
        have e := G.jointPMF_apply σ h (show G.JointAction h.current from a)
        change q a = _ at e
        rw [e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      by_cases hb : σ i h b = 0
      · have eq : statePure G i s.1 x f b =
            statePure G i s.1 x (fun a ↦ ∑ t, (G.transition s.1 a t).toReal * m i t) b := by
          unfold statePure
          apply Finset.sum_congr rfl
          intro a ha
          have same := (Finset.mem_filter.1 ha).2
          have zero : q a = 0 := by rw [splitQ,same,hb,zero_mul]
          simp only [f,Z,zero,ne_self_iff_false,false_and,ite_false]
        rw [eq]
        exact (le_ciSup (Set.finite_range _).bddAbove b :
          _ ≤ nominalTreeCeiling G s.1 σ (fun a ↦ m i a.2) i).trans (cap i)
      · have eq : statePure G i s.1 x f b = statePure G i s.1 x (fun _ ↦ w i) b := by
          unfold statePure
          apply Finset.sum_congr rfl
          intro a ha
          let W := ∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal
          change W * f a = W * w i
          by_cases hz : W = 0
          · simp [hz]
          have hprod : (∏ j ∈ Finset.univ.erase i, σ j h (a j)) ≠ 0 := by
            intro hz'
            apply hz
            dsimp only [W,x]
            rw [← ENNReal.toReal_prod]
            exact congrArg ENNReal.toReal hz'
          have pos : q a ≠ 0 := by
            rw [splitQ,(Finset.mem_filter.1 ha).2]
            exact mul_ne_zero hb hprod
          rw [show f a = w i from rowEq a pos i]
        rw [eq,statePure_const]
    have loss (i : I) : nominalTreeMean G s.1 σ (fun a ↦ Z a i) = w i := by
      rw [matchMean (fun _ z ↦ z i)]
      simp only [nominalTreeMean,← Finset.sum_mul,row,one_mul]
      exact (congrArg (fun v : ℝ ↦ v*w i) (qmass s.1)).trans (one_mul _)
    have step := (rightNominalPrice_certificate (G := G) M m).2.2 s.1 w σ Z (hw s) zfloor branchCap
    change U s.1 w ≤ _ at step
    simp only [loss,sub_self,Finset.sum_const_zero,zero_add] at step
    rw [matchMean (fun a z ↦ U a.2 z),meanEq (fun t ↦ U t w)] at step
    exact step
  exact ⟨mass,drift⟩

theorem rightNominalPrice_class_step (M : ℝ) (m : I → S → ℝ) (C : Finset S)
    (σ : G.Profile) (w : I → ℝ)
    (hw : ∀ s : C, w ∈ orthant m s.1)
    (close : ∀ (s : C) (a : G.JointAction s.1) (t : S),
      G.jointPMF σ (Game.History.initial s.1) a ≠ 0 → t ∉ C → G.transition s.1 a t = 0)
    (cap : ∀ (s : C) i,
      nominalTreeCeiling G s.1 σ (fun a ↦ m i a.2) i ≤ w i)
    (s₀ : C) :
    (∑ t : C, classKernel C σ s₀ t = 1) ∧
    rightNominalPrice (G := G) M m s₀.1 w ≤
      ∑ t : C, classKernel C σ s₀ t * rightNominalPrice (G := G) M m t.1 w :=
  rightNominalPrice_class_step_at M m C σ w hw s₀ (close s₀) (cap s₀)

/-- The irreducible kernel used in the proof may mix closed products.
Each product has already supplied its own exact Bellman inequality.
The virtual mixture is used only in the maximum principle. -/
theorem rightNominalPrice_const_on_class {J : Type} [Fintype J]
    (M : ℝ) (m : I → S → ℝ) (C : Finset S) (σ : J → G.Profile)
    (w : I → ℝ) (p : C → J → ℝ) (hp : ∀ s j, 0 ≤ p s j) (mass : ∀ s, ∑ j, p s j = 1)
    (hw : ∀ s : C, w ∈ orthant m s.1)
    (close : ∀ j (s : C) (a : G.JointAction s.1) (t : S),
      G.jointPMF (σ j) (Game.History.initial s.1) a ≠ 0 → t ∉ C → G.transition s.1 a t = 0)
    (cap : ∀ j (s : C) i, nominalTreeCeiling G s.1 (σ j) (fun a ↦ m i a.2) i ≤ w i)
    (cross : FiniteMarkov.CrossesCuts (fun s t ↦ ∑ j, p s j*classKernel C (σ j) s t))
    (s₀ s₁ : C) :
    rightNominalPrice (G := G) M m s₀.1 w = rightNominalPrice (G := G) M m s₁.1 w := by
  let U (s : C) := rightNominalPrice (G := G) M m s.1 w
  let K (s t : C) := ∑ j, p s j*classKernel C (σ j) s t
  have one (s : C) (j : J) := rightNominalPrice_class_step M m C (σ j) w hw (close j) (cap j) s
  have nonneg (s t : C) : 0 ≤ K s t :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp s j)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have kernMass (s : C) : ∑ t, K s t = 1 := by
    dsimp only [K]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,fun j ↦ (one s j).1,mul_one,mass]
  have harmonic (s : C) : (∑ t, K s t*(-U t)) ≤ -U s := by
    simp only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff]
    have le := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦
      mul_le_mul_of_nonneg_left (show U s ≤ ∑ t : C, classKernel C (σ j) s t*U t from
        (one s j).2) (hp s j))
    rw [← Finset.sum_mul,mass,one_mul] at le
    refine le.trans_eq ?_
    simp only [K,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun t _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
  exact neg_injective (FiniteMarkov.superharmonic_const K nonneg kernMass cross (fun s ↦ -U s)
    harmonic s₀ s₁)

#print axioms rightNominalPrice_class_step
#print axioms rightNominalPrice_const_on_class

end
end DeterministicGame.RegionalOccupation
