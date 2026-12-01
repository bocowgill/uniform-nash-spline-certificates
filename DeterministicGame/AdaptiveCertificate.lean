module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Depth-independent correction and telescoping for adaptive certificates -/

@[expose] public section

namespace DeterministicGame

/-- The transport error sees only continuation displacement and differences
between the potential at the parent state and at the reached state. The
common potential cancels because both rows have total mass one. -/
theorem transported_mean_bound {A : Type*} [Fintype A]
    (p ratio old base moved charge : A → ℝ) {parent C θ l : ℝ}
    (hp : ∀ j, 0 ≤ p j) (psum : ∑ j, p j = 1) (qsum : ∑ j, p j * ratio j = 1)
    (hr : ∀ j, |1 - ratio j| ≤ θ)
    (baseGap : ∀ j, |base j - parent| ≤ C * charge j)
    (variance : A → ℝ)
    (taylor : ∀ j, moved j - (ratio j * old j + (1 - ratio j) * base j) ≤
      C * θ * variance j)
    (bellman : parent - ∑ j, p j * moved j ≤ l) :
    parent - ∑ j, p j * ratio j * old j ≤
      l + C * θ * ∑ j, p j * (charge j + variance j) := by
  have cancel : ∑ j, p j * (1 - ratio j) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, psum, qsum, sub_self]
  have diff (j : A) : (1 - ratio j) * (base j - parent) ≤ C * θ * charge j := by
    calc
      _ ≤ |(1 - ratio j) * (base j - parent)| := le_abs_self _
      _ = |1 - ratio j| * |base j - parent| := abs_mul _ _
      _ ≤ θ * (C * charge j) := mul_le_mul (hr j) (baseGap j) (abs_nonneg _)
        ((abs_nonneg _).trans (hr j))
      _ = _ := by ring
  have resid (j : A) : moved j ≤ ratio j * old j + (1 - ratio j) * parent +
      C * θ * (charge j + variance j) := by
    nlinarith only [taylor j, diff j]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (resid j) (hp j))
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, cancel,
    zero_mul, add_zero] at hsum
  have hsum' : (∑ j, p j * C * θ * charge j) + (∑ j, p j * C * θ * variance j) =
      (C * θ) * ∑ j, p j * (charge j + variance j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [hsum'] at hsum
  linarith only [bellman, hsum]

/-- The correction uses the old potential, a rank, a quadratic potential,
and a constant leaf adjustment. -/
def correctedPrice (a b k c U K Q : ℝ) : ℝ :=
  (1 - a) * U - b * K + k * Q - c

/-- Absorb the transport residual using the cut rank and quadratic drift.
The hypotheses are local and can be supplied with different rows at
different nodes. -/
theorem correctedPrice_step
    {a b k C M κ θ l H B u r q : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (he : 0 ≤ C * θ) (hl : 0 ≤ l) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hu : u ≤ l + C * θ * (H + B))
    (hr : κ * H - C * (l + B) ≤ r)
    (hq : q ≤ 2 * M * l - B)
    (hcut : C * θ ≤ b * κ)
    (hvariance : C * θ + b * C ≤ k)
    (hslack : b * C + 2 * M * k ≤ a) :
    (1 - a) * u - b * r + k * q ≤ l := by
  have he' : (1 - a) * (C * θ * (H + B)) ≤ C * θ * (H + B) :=
    mul_le_of_le_one_left (mul_nonneg he (add_nonneg hH hB)) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha1),
    mul_le_mul_of_nonneg_left hr hb, mul_le_mul_of_nonneg_left hq hk, he',
    mul_le_mul_of_nonneg_right hcut hH, mul_le_mul_of_nonneg_right hvariance hB,
    mul_le_mul_of_nonneg_right hslack hl]

/-- Choose coefficients linearly in a common upper bound on the row error.
The allowable upper bound depends on the certificate constants alone. -/
theorem correction_coefficients {C M κ e : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hκ : 0 < κ) (he : 0 ≤ e) :
    let β := C / κ
    let ν := C + β * C
    let α := β * C + 2 * M * ν
    e * α ≤ 1 →
    let b := e * β
    let k := e * ν
    let a := e * α
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ 0 ≤ k ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ e →
        C * θ ≤ b * κ ∧ C * θ + b * C ≤ k ∧ b * C + 2 * M * k ≤ a) := by
  dsimp only
  intro hsmall
  have hβ := div_nonneg hC hκ.le
  have hν := add_nonneg hC (mul_nonneg hβ hC)
  have hα := add_nonneg (mul_nonneg hβ hC) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hν)
  refine ⟨mul_nonneg he hα, hsmall, mul_nonneg he hβ, mul_nonneg he hν, ?_⟩
  intro θ _ hθ
  have h := mul_le_mul_of_nonneg_left hθ hC
  have hβκ := div_mul_cancel₀ C hκ.ne'
  constructor
  · rw [mul_assoc, hβκ, mul_comm e]
    exact h
  constructor
  · nlinarith only [h]
  · ring_nf
    exact le_rfl

/-- The common constant correction applies to any nonnegative terminal cost.
With both corrections nonpositive throughout the box, a uniform excess in
the old leaf bound is removed by subtracting a single constant. -/
theorem correctedPrice_leaf
    {a b k c U K Q cost : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (hK : 0 ≤ K) (hQ : Q ≤ 0) (ht : 0 ≤ cost)
    (hU : U ≤ cost + c) :
    correctedPrice a b k c U K Q ≤ cost := by
  unfold correctedPrice
  nlinarith only [mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr ha1),
    mul_nonneg ha (add_nonneg ht hc), mul_nonneg hb hK, mul_nonpos_of_nonneg_of_nonpos hk hQ]

/-- A finite honest stopping tree. Every node has its own probability law
and local charge, and every leaf has its own terminal cost. -/
inductive CertificateTree (X : Type*) where
  | leaf (x : X) (cost : ℝ)
  | node {d : ℕ} (x : X) (charge : ℝ) (weight : Fin d → ℝ)
      (nonneg : ∀ j, 0 ≤ weight j) (total : ∑ j, weight j = 1)
      (child : Fin d → CertificateTree X)

namespace CertificateTree

variable {X : Type*}

def root : CertificateTree X → X
  | .leaf x _ => x
  | .node x _ _ _ _ _ => x

def cost : CertificateTree X → ℝ
  | .leaf _ c => c
  | .node _ l p _ _ t => l + ∑ j, p j * (t j).cost

/-- Every internal comparison uses its own conditional row. -/
def Certified (price : X → ℝ) : CertificateTree X → Prop
  | .leaf x c => price x ≤ c
  | .node x l p _ _ t => price x ≤ l + ∑ j, p j * price (t j).root ∧
      ∀ j, (t j).Certified price

theorem price_le_cost (price : X → ℝ) (t : CertificateTree X)
    (h : t.Certified price) : price t.root ≤ t.cost := by
  induction t with
  | leaf _ _ => exact h
  | node x l p hp _ t ih =>
    exact h.1.trans (add_le_add_right (Finset.sum_le_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (ih j (h.2 j)) (hp j))) l)

/-- Input estimates for a tree of relative row perturbations. Every node
can choose a different perturbation and a different branching law. -/
def HasResiduals (U K Q : X → ℝ) (C M κ e c : ℝ) : CertificateTree X → Prop
  | .leaf x cost => 0 ≤ cost ∧ U x ≤ cost + c ∧ 0 ≤ K x ∧ Q x ≤ 0
  | .node x l p _ _ t =>
    (0 ≤ l ∧ ∃ θ H B : ℝ, 0 ≤ θ ∧ θ ≤ e ∧ 0 ≤ H ∧ 0 ≤ B ∧
      U x - (∑ j, p j * U (t j).root) ≤ l + C * θ * (H + B) ∧
      κ * H - C * (l + B) ≤ K x - (∑ j, p j * K (t j).root) ∧
      Q x - (∑ j, p j * Q (t j).root) ≤ 2 * M * l - B) ∧
    ∀ j, (t j).HasResiduals U K Q C M κ e c

/-- The common correction turns local residual estimates into a root bound
on the entire finite stopping cost, independently of its depth. -/
theorem corrected_root_le_cost (U K Q : X → ℝ) (C M κ e c : ℝ)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hκ : 0 < κ) (he : 0 ≤ e) (hc : 0 ≤ c)
    (t : CertificateTree X)
    (residuals : t.HasResiduals U K Q C M κ e c) :
    let β := C / κ
    let ν := C + β * C
    let α := β * C + 2 * M * ν
    e * α ≤ 1 →
      correctedPrice (e * α) (e * β) (e * ν) c (U t.root) (K t.root) (Q t.root) ≤ t.cost := by
  dsimp only
  intro hsmall
  let b := e * (C / κ)
  let k := e * (C + C / κ * C)
  let a := e * (C / κ * C + 2 * M * (C + C / κ * C))
  obtain ⟨ha, ha1, hb, hk, hcoeff⟩ := correction_coefficients hC hM hκ he hsmall
  let price (x : X) := correctedPrice a b k c (U x) (K x) (Q x)
  apply price_le_cost price t
  induction t with
  | leaf x cost =>
    exact correctedPrice_leaf ha ha1 hb hk hc residuals.2.2.1 residuals.2.2.2
      residuals.1 residuals.2.1
  | node x l p hp hsum child ih =>
    obtain ⟨⟨hl, θ, H, B, hθ, hθe, hH, hB, hU, hK, hQ⟩, hchild⟩ := residuals
    refine ⟨?_, fun j ↦ ih j (hchild j)⟩
    obtain ⟨hcut, hvariance, hslack⟩ := hcoeff θ hθ hθe
    have hstep := correctedPrice_step ha ha1 hb hk (mul_nonneg hC hθ) hl hH hB
      hU hK hQ hcut hvariance hslack
    change price x ≤ l + ∑ j, p j * price (child j).root
    have hmean : (∑ j, p j * price (child j).root) =
        correctedPrice a b k c (∑ j, p j * U (child j).root)
          (∑ j, p j * K (child j).root) (∑ j, p j * Q (child j).root) := by
      dsimp [price, correctedPrice]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        hsum, one_mul, Finset.mul_sum]
      congr 4 <;> ext j <;> ring
    rw [hmean]
    unfold price correctedPrice
    linarith only [hstep]

end CertificateTree

#print axioms transported_mean_bound
#print axioms correctedPrice_step
#print axioms correction_coefficients
#print axioms correctedPrice_leaf
#print axioms CertificateTree.price_le_cost
#print axioms CertificateTree.corrected_root_le_cost

end DeterministicGame
