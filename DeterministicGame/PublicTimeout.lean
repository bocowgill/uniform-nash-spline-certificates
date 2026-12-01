module

public import DeterministicGame.PublicTreePayoff

/-! # A deterministic timeout label for arbitrary behavioral deviations -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.PublicTree

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

noncomputable section

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

open scoped Classical in
omit [Fintype S] in
private theorem outcomeMass_mix {h : G.History} (x : StateProduct G h.current) (o : PublicOutcome G h)
    (i : I) (μ : PMF (G.Action i h.current)) :
    outcomeMass (Function.update x i μ) o =
      ∑ b, (μ b).toReal * outcomeMass (Function.update x i (PMF.pure b)) o := by
  classical
  rw [Finset.sum_eq_single (o.1 i)]
  · have expand (ν : PMF (G.Action i h.current)) :
        outcomeMass (Function.update x i ν) o =
          (ν (o.1 i)).toReal *
            ((∏ j ∈ Finset.univ.erase i, (x j (o.1 j)).toReal) * (G.transition h.current o.1 o.2).toReal) := by
      unfold outcomeMass
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [expand μ, expand (PMF.pure (o.1 i)), PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  · intro b _ hb
    have hz : outcomeMass (Function.update x i (PMF.pure b)) o = 0 := by
      unfold outcomeMass
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
        PMF.pure_apply_of_ne _ _ hb.symm, ENNReal.toReal_zero, zero_mul, zero_mul]
    rw [hz, mul_zero]
  · simp

open scoped Classical in
/-- Backward induction for a bounded finite stopping tree. A pure plan
achieves at least the leaf payoff of any given behavioral response. -/
theorem pure_plan_dominates {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    (i : I) (u : T.Policy i) (f : T.Leaf → ℝ) :
    ∃ p : T.Plan i, T.mean (Function.update σ i u) f ≤
      T.mean (Function.update σ i (Plan.policy T i p)) f := by
  classical
  induction T with
  | leaf => exact ⟨(), le_rfl⟩
  | branch h child ih =>
    let root (j : I) (z : (branch h child).Policy j) := z.1
    let rest (o : PublicOutcome G h) (j : I) (z : (branch h child).Policy j) := z.2 o
    let x := Pi.map root σ
    choose p hp using fun o ↦ ih o (Pi.map (rest o) σ) (rest o i u) (fun l ↦ f ⟨o,l⟩)
    let v (o : PublicOutcome G h) := (child o).mean
      (Function.update (Pi.map (rest o) σ) i (Plan.policy (child o) i (p o))) (fun l ↦ f ⟨o,l⟩)
    let score (b : G.Action i h.current) :=
      ∑ o, outcomeMass (Function.update x i (PMF.pure b)) o * v o
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (G.Action i h.current))
      score Finset.univ_nonempty
    refine ⟨(b, p), ?_⟩
    rw [mean_branch, mean_branch]
    change (∑ o : PublicOutcome G h, outcomeMass (Pi.map root (Function.update σ i u)) o *
        (child o).mean (Pi.map (rest o) (Function.update σ i u)) (fun l ↦ f ⟨o,l⟩)) ≤
      ∑ o : PublicOutcome G h, outcomeMass
        (Pi.map root (Function.update σ i (Plan.policy (branch h child) i (b, p)))) o *
        (child o).mean (Pi.map (rest o) (Function.update σ i
          (Plan.policy (branch h child) i (b, p)))) (fun l ↦ f ⟨o,l⟩)
    simp only [Pi.map_update]
    change _ ≤ score b
    calc
      _ ≤ ∑ o : PublicOutcome G h, outcomeMass (Function.update x i u.1) o * v o := by
        exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hp o) (outcomeMass_nonneg _ _)
      _ = ∑ a, (u.1 a).toReal * score a := by
        have step (o : PublicOutcome G h) := outcomeMass_mix x o i u.1
        simp only [step, score, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ a, (u.1 a).toReal * score b :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hb a (Finset.mem_univ a)) ENNReal.toReal_nonneg
      _ = score b := by
        have h : ∑ a, u.1 a = 1 := by simpa only [tsum_fintype] using u.1.tsum_coe
        rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun a _ ↦ u.1.apply_ne_top a),
          h, ENNReal.toReal_one, one_mul]

abbrev restrictProfile {h : G.History} (T : PublicTree G h) (σ : G.Profile) : T.Profile :=
  fun i ↦ T.restrict i (σ i)

open scoped Classical in
omit [Fintype I] [Fintype S] in
theorem restrict_revise {h : G.History} (T : PublicTree G h) (σ : G.Profile) (i : I)
    (τ : G.Strategy i) :
    T.restrictProfile (G.revise σ i τ) = Function.update (T.restrictProfile σ) i (T.restrict i τ) := by
  classical
  exact Pi.map_update (f := T.restrict) σ i τ

open scoped Classical in
/-- A single deterministic label on the timeout leaves works simultaneously
for all actual unilateral behavioral deviations in the original game. -/
theorem timeout_label [Nonempty I] {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (bad : Finset T.Leaf) :
    ∃ d : T.Leaf → I, ∀ i (τ : G.Strategy i),
      (∑ l ∈ bad, T.leafMass (T.restrictProfile (G.revise σ i τ)) l * if d l ≠ i then 1 else 0) ≤
        2 * (Fintype.card I : ℝ)^2 * Real.sqrt (∑ l ∈ bad, T.leafMass (T.restrictProfile σ) l) := by
  classical
  let x := T.restrictProfile σ
  let J := Σ i, T.Plan i
  let i₀ : I := Classical.choice inferInstance
  let : Nonempty J := ⟨⟨i₀, Classical.choice (T.planNonempty i₀)⟩⟩
  let law (a : J) := T.leafMass (Function.update x a.1 (Plan.policy T a.1 a.2))
  let both (a b : J) :=
    T.leafMass (Function.update (Function.update x a.1 (Plan.policy T a.1 a.2)) b.1 (Plan.policy T b.1 b.2))
  obtain ⟨d, hd⟩ := finite_timeout_label_of_path_masses bad (Sigma.fst : J → I)
    law (T.leafMass x) both (fun _ _ ↦ leafMass_nonneg ..) (fun _ ↦ leafMass_nonneg ..)
    (fun _ _ _ ↦ leafMass_nonneg ..) (fun a b _ ↦ by
      dsimp only [both]
      rw [← sum_leafMass T (Function.update (Function.update x a.1 (Plan.policy T a.1 a.2))
        b.1 (Plan.policy T b.1 b.2))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ leafMass_nonneg ..))
    (fun a b hab l _ ↦ T.leafMass_factor x l (Plan.policy T a.1 a.2) (Plan.policy T b.1 b.2) hab)
  refine ⟨d, fun i τ ↦ ?_⟩
  let f (l : T.Leaf) : ℝ := if l ∈ bad ∧ d l ≠ i then 1 else 0
  have identity (π : T.Profile) :
      T.mean π f = ∑ l ∈ bad, T.leafMass π l * if d l ≠ i then 1 else 0 := by
    calc
      _ = ∑ l : T.Leaf, if l ∈ bad then T.leafMass π l * (if d l ≠ i then 1 else 0) else 0 := by
        unfold mean
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l ∈ bad <;> simp [hl, f]
      _ = _ := by rw [← Finset.sum_filter]; simp

  obtain ⟨p, hp⟩ := T.pure_plan_dominates x i (T.restrict i τ) f
  rw [identity, identity] at hp
  rw [restrict_revise]
  exact hp.trans (hd ⟨i,p⟩)

#print axioms pure_plan_dominates
#print axioms timeout_label

end
end DeterministicGame.PublicTree
