module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sion

/-! # Statistical decision rules against a finite adversary -/

@[expose] public section

namespace DeterministicGame

/-- The standard simplex in the space of real functions on a finite set. -/
def probabilitySimplex (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

private theorem single_mem_probabilitySimplex {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    Pi.single a (1 : ℝ) ∈ probabilitySimplex A :=
  ⟨fun i ↦ by by_cases h : i = a <;> simp [h], by simp⟩

private theorem convex_probabilitySimplex (A : Type*) [Fintype A] :
    Convex ℝ (probabilitySimplex A) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp_rw [Pi.add_apply, Pi.smul_apply]
  rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hp.2, hq.2,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]

private theorem isCompact_probabilitySimplex (A : Type*) [Fintype A] :
    IsCompact (probabilitySimplex A) := by
  have hclosed : IsClosed (probabilitySimplex A) := by
    have heq : probabilitySimplex A =
        (⋂ a : A, {p | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
      ext p
      simp [probabilitySimplex]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a) continuous_const)
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  intro p hp
  refine ⟨hp.1, fun a ↦ ?_⟩
  change p a ≤ 1
  calc
    p a ≤ ∑ i, p i := Finset.single_le_sum (fun i _ ↦ hp.1 i) (Finset.mem_univ a)
    _ = 1 := hp.2

/-- If every mixture of adversary choices has a pure decision with small
error, a single mixed decision has small error against every adversary
choice. This instantiates Sion's theorem on the two finite simplices. -/
theorem finite_decision_minimax {D J : Type*} [Fintype D] [Nonempty D] [Fintype J] [Nonempty J]
    (error : D → J → ℝ) (bound : ℝ)
    (reply : ∀ q ∈ probabilitySimplex J, ∃ d, (∑ j, q j * error d j) ≤ bound) :
    ∃ p ∈ probabilitySimplex D, ∀ j, (∑ d, p d * error d j) ≤ bound := by
  classical
  let X := probabilitySimplex D
  let Y := probabilitySimplex J
  let f (p : D → ℝ) (q : J → ℝ) := ∑ d, p d * ∑ j, q j * error d j
  have xne : X.Nonempty := ⟨_, single_mem_probabilitySimplex (Classical.choice inferInstance)⟩
  have yne : Y.Nonempty := ⟨_, single_mem_probabilitySimplex (Classical.choice inferInstance)⟩
  have cx : Convex ℝ X := convex_probabilitySimplex D
  have cy : Convex ℝ Y := convex_probabilitySimplex J
  have contL (q : J → ℝ) : Continuous (fun p ↦ f p q) := by
    dsimp only [f]
    fun_prop
  have contR (p : D → ℝ) : Continuous (f p) := by
    dsimp only [f]
    fun_prop
  have cvx (q : J → ℝ) : ConvexOn ℝ X (fun p ↦ f p q) := by
    refine ⟨cx, fun p _ r _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  have ccv (p : D → ℝ) : ConcaveOn ℝ Y (f p) := by
    refine ⟨cy, fun q _ r _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨p, hp, q, hq, hs⟩ := Sion.exists_isSaddlePointOn
    (f := f) xne cx (isCompact_probabilitySimplex D)
    (fun q _ ↦ (contL q).lowerSemicontinuous.lowerSemicontinuousOn X)
    (fun q _ ↦ (cvx q).quasiconvexOn)
    cy yne (isCompact_probabilitySimplex J)
    (fun p _ ↦ (contR p).upperSemicontinuous.upperSemicontinuousOn Y)
    (fun p _ ↦ (ccv p).quasiconcaveOn)
  obtain ⟨d, hd⟩ := reply q hq
  refine ⟨p, hp, fun j ↦ ?_⟩
  have he := hs (Pi.single d 1) (single_mem_probabilitySimplex d)
    (Pi.single j 1) (single_mem_probabilitySimplex j)
  simpa only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using he.trans (by simpa [f, Pi.single_apply, Finset.sum_ite_eq'] using hd)

#print axioms finite_decision_minimax

end DeterministicGame
