module

public import CertificatePayoffs.RationalCertificates

/-! # Repairing the polynomial approximation in the Bellman comparison -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- Nominal one-step expectation as a linear map. -/
def nominalExpectation (s : S) (σ : G.Profile) : (TreeOutcome G s → ℝ) →ₗ[ℝ] ℝ where
  toFun := nominalTreeMean G s σ
  map_add' f g := by
    simp only [nominalTreeMean, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [nominalTreeMean, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem nominalExpectation_const (s : S) (σ : G.Profile) (c : ℝ) :
    nominalExpectation (G := G) s σ (fun _ ↦ c) = c := by
  have mass {A : Type} [Fintype A] (p : PMF A) : ∑ a, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal p.tsum_coe
  have hout : ∑ a : G.JointAction s,
      (G.jointPMF σ (Game.History.initial s) a).toReal = 1 :=
    mass (G.jointPMF σ (Game.History.initial s))
  change nominalTreeMean G s σ (fun _ ↦ c) = c
  simp only [nominalTreeMean, ← Finset.sum_mul, mass, hout, one_mul]

private theorem nominal_quad_drift (M : ℝ) (s : S) (w : I → ℝ)
    (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ)
    (hw : ∀ i, w i ≤ M)
    (cap : ∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) :
    let E := nominalExpectation (G := G) s σ
    let l := ∑ i, (w i - E (fun a ↦ Z a i))
    let B := E (fun a ↦ ∑ i, (Z a i - w i)^2)
    (0 ≤ l ∧ 0 ≤ B) ∧ quadPotential M w - E (fun a ↦ quadPotential M (Z a)) ≤ 2*M*l-B := by
  intro E l B
  have ec (c : ℝ) : E (fun _ ↦ c) = c := nominalExpectation_const s σ c
  have slack (i : I) : 0 ≤ w i - E (fun a ↦ Z a i) :=
    sub_nonneg.2 ((nominalTreeMean_le_ceiling G s σ (fun a ↦ Z a i) i).trans (cap i))
  have hl : 0 ≤ l := Finset.sum_nonneg fun i _ ↦ slack i
  have hB : 0 ≤ B := by
    have comparison := nominalTreeMean_mono G s σ (f := fun _ ↦ 0)
      (g := fun a ↦ ∑ i, (Z a i - w i)^2)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change E (fun _ ↦ 0) ≤ B at comparison
    simpa only [ec] using comparison
  refine ⟨⟨hl,hB⟩,?_⟩
  have identity (i : I) :
      (w i)^2 - M^2 - E (fun a ↦ (Z a i)^2 - M^2) =
        2*w i*(w i - E (fun a ↦ Z a i)) - E (fun a ↦ (Z a i - w i)^2) := by
    have sq : (fun a ↦ (Z a i - w i)^2) =
        (fun a ↦ (Z a i)^2) - (2*w i) • (fun a ↦ Z a i) + (fun _ ↦ (w i)^2) := by
      funext a
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [sq, map_add, map_sub, map_smul, smul_eq_mul, ec]
    rw [show (fun a ↦ (Z a i)^2 - M^2) = (fun a ↦ (Z a i)^2) - (fun _ ↦ M^2) from rfl,
      map_sub, ec]
    ring
  have fold (f : I → TreeOutcome G s → ℝ) :
      E (fun a ↦ ∑ i, f i a) = ∑ i, E (f i) := by
    rw [← map_sum]
    congr 1
    funext a
    exact (Finset.sum_apply a _ f).symm
  unfold quadPotential
  rw [fold, ← Finset.sum_sub_distrib]
  simp_rw [identity]
  rw [Finset.sum_sub_distrib, ← fold]
  change (∑ i, 2*w i*(w i - E (fun a ↦ Z a i))) - B ≤ 2*M*l-B
  apply sub_le_sub_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw i) (by norm_num)) (slack i)

/-- A bounded approximation with local errors charged to the incentive
slack and the squared displacement can be corrected using a quadratic price.
The error premise must hold for every feasible simultaneous step. -/
theorem corrected_nominal_step {M : ℝ} {m : I → S → ℝ}
    (base : NominalLowerCertificate G M m) (P : S → (I → ℝ) → ℝ)
    (e : ℝ) (he : 0 ≤ e) (hM : 0 ≤ M) (hs : e*(1+2*M) ≤ 1)
    (s : S) (w : I → ℝ) (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ)
    (hw : feasibleCeiling M m s w)
    (hZ : ∀ a, feasibleCeiling M m a.2 (Z a))
    (cap : ∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i)
    (residual : let E := nominalExpectation (G := G) s σ
      let l := ∑ i, (w i - E (fun a ↦ Z a i))
      let B := E (fun a ↦ ∑ i, (Z a i - w i)^2)
      (P s w - E (fun a ↦ P a.2 (Z a))) -
        (base.price s w - E (fun a ↦ base.price a.2 (Z a))) ≤ e*(l+B)) :
    let E := nominalExpectation (G := G) s σ
    let l := ∑ i, (w i - E (fun a ↦ Z a i))
    let price := fun t v ↦ (1-e*(1+2*M))*P t v + e*quadPotential M v - e
    price s w ≤ l + E (fun a ↦ price a.2 (Z a)) := by
  intro E l price
  let B := E (fun a ↦ ∑ i, (Z a i - w i)^2)
  have ec (c : ℝ) : E (fun _ ↦ c) = c := nominalExpectation_const s σ c
  have quad := nominal_quad_drift M s w σ Z (fun i ↦ (hw i).2.2) cap
  change (0 ≤ l ∧ 0 ≤ B) ∧
    quadPotential M w - E (fun a ↦ quadPotential M (Z a)) ≤ 2*M*l-B at quad
  have localTest := base.step s w σ Z hw hZ cap
  change base.price s w ≤ l + E (fun a ↦ base.price a.2 (Z a)) at localTest
  have approx : P s w - E (fun a ↦ P a.2 (Z a)) ≤ l + e*(l+B) := by
    change _ - (base.price s w - E (fun a ↦ base.price a.2 (Z a))) ≤ e*(l+B) at residual
    linarith only [localTest, residual]
  let a := e*(1+2*M)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have term := mul_le_mul_of_nonneg_left approx (sub_nonneg.2 hs)
  have curv := mul_le_mul_of_nonneg_left quad.2 he
  have remaining : (1-a)*(l+e*(l+B)) + e*(2*M*l-B) ≤ l := by
    have bad : 0 ≤ a*e*(l+B) := mul_nonneg (mul_nonneg ha he) (add_nonneg quad.1.1 quad.1.2)
    dsimp only [a] at bad ⊢
    nlinarith only [bad]
  have shape : (fun u ↦ price u.2 (Z u)) =
      (1-a) • (fun u ↦ P u.2 (Z u)) +
        e • (fun u ↦ quadPotential M (Z u)) - (fun _ ↦ e) := by
    funext u
    rfl
  rw [shape, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ec]
  change (1-a)*P s w + e*quadPotential M w - e ≤ l +
    ((1-a)*E (fun u ↦ P u.2 (Z u)) + e*E (fun u ↦ quadPotential M (Z u)) - e)
  linarith only [term,curv,remaining]

end
end DeterministicGame.RegionalOccupation

#print axioms DeterministicGame.RegionalOccupation.corrected_nominal_step
