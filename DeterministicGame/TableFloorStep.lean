module

public import DeterministicGame.DiscountFormula

/-! # One-step guarantees for a limiting augmented minmax -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

open scoped Classical in
theorem pureScore_from_pure_product {I S : Type} [Fintype I] {G : Game I S}
    (σ : G.Profile) (h : G.History) (i : I) (τ : G.Strategy i)
    (b : G.Action i h.current) (hb : τ h = PMF.pure b)
    (f : G.JointAction h.current → ℝ) :
    (∑ a, (G.jointPMF (G.revise σ i τ) h a).toReal * f a) = pureScore σ i h f b := by
  rw [responseScore_eq, hb, Finset.sum_eq_single b]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro a _ ha
    rw [PMF.pure_apply_of_ne _ _ ha, ENNReal.toReal_zero, zero_mul]
  · simp

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (θ : ℝ≥0∞) (hθ : θ ≤ 1) (hlt : θ < 1)

local notation "E" => tableGame G θ hθ

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

private theorem reviseWithFixedMove {J S : Type} (K : Game J S)
    (σ : K.Profile) (h : K.History) (i : J) (b : K.Action i h.current) :
    ∃ τ : K.Strategy i, τ h = PMF.pure b := by
  classical
  refine ⟨fun k ↦ if eq : k = h then eq.symm ▸ PMF.pure b else σ i k, ?_⟩
  simp

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem augmented_pure_floor_identity (Q : RelativeRows G θ) (σ : G.Profile)
    (k : (E).History) (i : I) (b : G.Action i k.current) (v : S → ℝ) :
    let h := physicalHistory G θ hθ hlt k
    let π := liftProfile G θ hθ hlt (canonicalTable G θ hθ Q) σ
    pureScore π (some i) k (fun a ↦ ∑ t, ((E).transition k.current a t).toReal * v t) b =
      pureScore σ i h (fun a ↦ ∑ t, (Q.row h a t).toReal * v t) b := by
  classical
  intro h π
  obtain ⟨τ, ht⟩ := reviseWithFixedMove (E) π k (some i) b
  obtain ⟨η, he⟩ := reviseWithFixedMove G σ h i b
  have hτ : (E).revise π (some i) τ none k = tablePolicy G θ hθ hlt Q k := by
    rw [Game.revise_other _ _ _ (by simp : (none : Option I) ≠ some i)]
    rfl
  have hprod (a : G.JointAction h.current) :
      (∏ j, (E).revise π (some i) τ (some j) k (a j)) =
        G.jointPMF (G.revise σ i η) h a := by
    change _ = ∏ j, G.revise σ i η j h (a j)
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg (fun p : PMF (G.Action j h.current) ↦ p (a j))
    by_cases hj : j = i
    · subst j
      rw [Game.revise_same, Game.revise_same, ht, he]
    · rw [Game.revise_other _ _ _ (fun eq ↦ hj (Option.some.inj eq)),
        Game.revise_other _ _ _ hj]
      rfl
  have hrow := augmented_expected_row G θ hθ hlt Q ((E).revise π (some i) τ) k hτ (fun _ ↦ v)
  simp_rw [hprod] at hrow
  calc
    _ = ∑ a, ((E).jointPMF ((E).revise π (some i) τ) k a).toReal *
          ∑ t, ((E).transition k.current a t).toReal * v t :=
      (pureScore_from_pure_product π k (some i) τ b ht _).symm
    _ = ∑ a, (G.jointPMF (G.revise σ i η) h a).toReal *
          ∑ t, (Q.row h a t).toReal * v t := hrow
    _ = _ := pureScore_from_pure_product σ h i η b he _

omit [Fintype I] [Fintype S] in
private theorem prepend_root_profile (σ : G.Profile) (h : G.History) (j : I) :
    shiftProfile σ h j (Game.History.initial h.current) = σ j h := by
  unfold shiftProfile
  have aux (z : G.History) (e : z.current = h.current) (hz : z = h) :
      (e ▸ σ j z : PMF (G.Action j h.current)) = σ j h := by subst z; rfl
  exact aux _ _ (prepend_initial h)

omit [Fintype I] [Fintype S] in
private theorem prepend_root_row (Q : RelativeRows G θ) (h : G.History)
    (a : G.JointAction h.current) :
    (shiftRows Q h).row (Game.History.initial h.current) a = Q.row h a := by
  unfold shiftRows prependAction
  have aux (k : G.History) (e : h.current = k.current) (hk : k = h) :
      Q.row k (e ▸ a) = Q.row h a := by subst k; rfl
  exact aux _ _ (prepend_initial h)

include hlt in
set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- A limit of the augmented discounted values is a valid one-step floor
at every feasible physical history, for every admissible row rule. -/
theorem table_floor_step (Q : RelativeRows G θ) (σ : G.Profile)
    (v : S → ℝ) (i : I) (h : G.History)
    (lim : Tendsto (discountSample (E) (some i)) atTop (𝓝 v)) :
    ∃ b : G.Action i h.current,
      v h.current ≤ pureScore σ i h (fun a ↦ ∑ t, (Q.row h a t).toReal * v t) b := by
  classical
  let k : (E).History := Game.History.initial h.current
  let Q' := shiftRows Q h
  let σ' := shiftProfile σ h
  let π := liftProfile G θ hθ hlt (canonicalTable G θ hθ Q') σ'
  let f (a : (E).JointAction k.current) := ∑ t, ((E).transition k.current a t).toReal * v t
  have hm : v h.current ≤ oneStepUpper (E) (some i) k.current (fun j ↦ π j k) f := by
    have hfix := congrFun (zeroWeightedStep_of_discountLimit (E) (some i) v lim) h.current
    have hh : v h.current = oneStepMinmax (E) (some i) k.current f := by
      rw [← hfix]
      simp only [weightedStep, zero_mul, sub_zero, one_mul, zero_add, f]
      rfl
    rw [hh]
    exact oneStepMinmax_le (E) (some i) k.current f (fun j ↦ π j k)
  let g := fun b : G.Action i h.current ↦ pureScore π (some i) k f b
  obtain ⟨y, hy⟩ := (Set.finite_range g).exists_maximal (Set.range_nonempty g)
  obtain ⟨b, hb⟩ := hy.1
  have hy' : (⨆ c, g c) ≤ y := by
    apply ciSup_le
    intro c
    by_contra! hn
    exact hn.not_ge (hy.2 (Set.mem_range_self c) hn.le)
  have hpay : v h.current ≤ g b := hm.trans (hy'.trans_eq hb.symm)
  have id := augmented_pure_floor_identity G θ hθ hlt Q' σ' k i b v
  dsimp only at id
  change g b = _ at id
  rw [id] at hpay
  refine ⟨b, ?_⟩
  have hp : pureScore σ' i (physicalHistory G θ hθ hlt k)
        (fun a ↦ ∑ t, (Q'.row (physicalHistory G θ hθ hlt k) a t).toReal * v t) b =
      pureScore σ i h (fun a ↦ ∑ t, (Q.row h a t).toReal * v t) b := by
    change pureScore σ' i (Game.History.initial h.current)
      (fun a ↦ ∑ t, ((shiftRows Q h).row (Game.History.initial h.current) a t).toReal * v t) b = _
    simp only [prepend_root_row, pureScore, σ', prepend_root_profile]
    congr 4
  exact hpay.trans_eq hp

#print axioms table_floor_step

end

end DeterministicGame
