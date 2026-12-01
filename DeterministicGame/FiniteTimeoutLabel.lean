module

public import DeterministicGame.FiniteDecisionMinimax
public import DeterministicGame.TimeoutOverlap

/-! # Deterministic timeout labels from pairwise mass comparisons -/

@[expose] public section

namespace DeterministicGame

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J]

open scoped Classical in
/-- Subdistribution of observations whose adversary has label `i`. -/
noncomputable def labelMass (label : J → I) (law : J → A → ℝ) (q : J → ℝ) (i : I) (a : A) : ℝ :=
  ∑ j with label j = i, q j * law j a

open scoped Classical in
/-- The unconditional mass of incorrect labels on the designated event. -/
noncomputable def timeoutError (bad : Finset A) (label : J → I) (law : J → A → ℝ)
    (d : A → I) (j : J) : ℝ :=
  ∑ a ∈ bad, law j a * if d a ≠ label j then 1 else 0

open scoped Classical in
omit [Fintype A] in
private theorem adversary_error_reindex (bad : Finset A) (label : J → I) (law : J → A → ℝ)
    (d : A → I) (q : J → ℝ) :
    (∑ j, q j * timeoutError bad label law d j) =
      ∑ a ∈ bad, ∑ i with i ≠ d a, labelMass label law q i a := by
  classical
  simp only [timeoutError, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_fiberwise (Finset.univ : Finset J) label
    (fun j ↦ q j * (law j a * if d a ≠ label j then 1 else 0))]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i = d a
  · subst i
    simp only [ne_eq, not_true_eq_false, ite_false]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : label j = d a <;> simp [hj]
  · rw [ite_eq_left he]
    rw [labelMass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : label j = i
    · simp [hj, Ne.symm he]
    · simp [hj]

open scoped Classical in
omit [Fintype A] in
private theorem mixed_label_rule (bad : Finset A) (label : J → I) (law : J → A → ℝ) (q : J → ℝ)
    [Nonempty I] (hMass : ∀ i a, 0 ≤ labelMass label law q i a) (B : ℝ) (hB : 0 ≤ B)
    (pair : ∀ i j, i ≠ j → (∑ a ∈ bad, min (labelMass label law q i a) (labelMass label law q j a)) ≤ B) :
    ∃ d, (∑ j, q j * timeoutError bad label law d j) ≤ (Fintype.card I : ℝ)^2 * B := by
  classical
  choose d hd using fun a : A ↦ Finset.exists_max_image (Finset.univ : Finset I)
    (fun i ↦ labelMass label law q i a) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_const] at hd
  refine ⟨d, ?_⟩
  rw [adversary_error_reindex]
  let m := labelMass label law q
  calc
    _ ≤ ∑ a ∈ bad, ∑ i, ∑ j with i ≠ j, min (m i a) (m j a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      by_cases he : i ≠ d a
      · rw [ite_eq_left he, ← min_eq_left (hd a _)]
        exact Finset.single_le_sum (fun j _ ↦ le_min (hMass i a) (hMass j a))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
      · rw [ite_eq_right he]
        exact Finset.sum_nonneg (fun j _ ↦ le_min (hMass i a) (hMass j a))
    _ = ∑ i, ∑ j with i ≠ j, ∑ a ∈ bad, min (m i a) (m j a) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ ≤ ∑ _ : I, ∑ _ : I, B := by
      gcongr with i _
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun j _ ↦ by
        split_ifs with h
        · exact pair i j h
        · exact hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

open scoped Classical in
/-- A bound on each overlap of mixed label masses yields one deterministic
labeling that controls all of the original adversary choices. -/
theorem finite_timeout_label [Nonempty I] [Nonempty J]
    (bad : Finset A) (label : J → I) (law : J → A → ℝ) (hLaw : ∀ j a, 0 ≤ law j a)
    (B : ℝ) (hB : 0 ≤ B)
    (pair : ∀ q ∈ probabilitySimplex J, ∀ i j, i ≠ j →
      (∑ a ∈ bad, min (labelMass label law q i a) (labelMass label law q j a)) ≤ B) :
    ∃ d : A → I, ∀ j, timeoutError bad label law d j ≤ 2 * (Fintype.card I : ℝ)^2 * B := by
  classical
  obtain ⟨p, hp, herr⟩ := finite_decision_minimax (timeoutError bad label law)
    ((Fintype.card I : ℝ)^2 * B)
    (fun q hq ↦ mixed_label_rule bad label law q
      (fun i a ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq.1 j) (hLaw j a))
      B hB (pair q hq))
  let score (a : A) (i : I) := ∑ d : A → I with d a = i, p d
  have hscore (a : A) : ∑ i, score a i = 1 := by
    unfold score
    rw [Finset.sum_fiberwise (Finset.univ : Finset (A → I)) (fun d ↦ d a) p]
    exact hp.2
  choose d hd using fun a : A ↦ Finset.exists_max_image (Finset.univ : Finset I)
    (score a) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_const] at hd
  refine ⟨d, fun j ↦ ?_⟩
  have rest (a : A) : 1 - score a (label j) = ∑ d : A → I, p d * if d a ≠ label j then 1 else 0 := by
    dsimp only [score]
    nth_rw 1 [← hp.2]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : d a = label j <;> simp [h]
  calc
    _ ≤ ∑ a ∈ bad, law j a * (2 * (1 - score a (label j))) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (timeout_round_label (score a)
        (fun i ↦ Finset.sum_nonneg fun e _ ↦ hp.1 e) (hscore a) (hd a _)) (hLaw j a)
    _ = 2 * ∑ e, p e * timeoutError bad label law e j := by
      simp only [rest, timeoutError, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ _ := by linarith only [herr j]

open scoped Classical in
/-- From genuine single- and double-override leaf laws, obtain one
deterministic timeout label for all adversary choices at once. -/
theorem finite_timeout_label_of_path_masses [Nonempty I] [Nonempty J]
    (bad : Finset A) (label : J → I) (law : J → A → ℝ)
    (honest : A → ℝ) (both : J → J → A → ℝ)
    (hLaw : ∀ j a, 0 ≤ law j a) (hHonest : ∀ a, 0 ≤ honest a)
    (hBoth : ∀ j k a, 0 ≤ both j k a)
    (mass : ∀ j k, label j ≠ label k → (∑ a ∈ bad, both j k a) ≤ 1)
    (factor : ∀ j k, label j ≠ label k → ∀ a ∈ bad, law j a * law k a = honest a * both j k a) :
    ∃ d : A → I, ∀ j, timeoutError bad label law d j ≤
      2 * (Fintype.card I : ℝ)^2 * Real.sqrt (∑ a ∈ bad, honest a) := by
  classical
  apply finite_timeout_label bad label law hLaw _ (Real.sqrt_nonneg _)
  intro q hq i j hij
  let Bi (a : A) := ∑ d with label d = i, ∑ e with label e = j, q d * q e * both d e a
  have ne {d e : J} (hd : d ∈ Finset.univ.filter (fun k ↦ label k = i))
      (he : e ∈ Finset.univ.filter (fun k ↦ label k = j)) : label d ≠ label e := by
    rw [(Finset.mem_filter.1 hd).2, (Finset.mem_filter.1 he).2]
    exact hij
  have fact (a : A) (ha : a ∈ bad) :
      labelMass label law q i a * labelMass label law q j a = honest a * Bi a := by
    simp only [labelMass, Bi, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    calc
      _ = q d * q e * (law d a * law e a) := by ring
      _ = _ := by rw [factor d e (ne hd he) a ha]; ring
  have massBi : (∑ a ∈ bad, Bi a) ≤ 1 := by
    have swap : (∑ a ∈ bad, Bi a) =
        ∑ d with label d = i, ∑ e with label e = j, (q d * q e) * ∑ a ∈ bad, both d e a := by
      simp only [Bi, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    rw [swap]
    calc
      _ ≤ ∑ d with label d = i, ∑ e with label e = j, q d * q e := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (mass d e (ne hd he))
          (mul_nonneg (hq.1 d) (hq.1 e))
      _ ≤ ∑ d with label d = i, ∑ e, q d * q e := by
        apply Finset.sum_le_sum
        intro d _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun e _ _ ↦ mul_nonneg (hq.1 d) (hq.1 e))
      _ ≤ ∑ d, ∑ e, q d * q e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (hq.1 d) (hq.1 e))
      _ = 1 := by simp only [← Finset.mul_sum, hq.2, mul_one]
  have nonneg (i : I) (a : A) : 0 ≤ labelMass label law q i a :=
    Finset.sum_nonneg fun d _ ↦ mul_nonneg (hq.1 d) (hLaw d a)
  have hBi (a : A) : 0 ≤ Bi a := Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun e _ ↦
    mul_nonneg (mul_nonneg (hq.1 d) (hq.1 e)) (hBoth d e a)
  have hq₀ : 0 ≤ ∑ a ∈ bad, honest a := Finset.sum_nonneg fun a _ ↦ hHonest a
  have hsq := timeout_overlap bad honest (labelMass label law q i) (labelMass label law q j) Bi
    hHonest (nonneg i) (nonneg j) hBi fact
  have hq₂ := hsq.trans (mul_le_of_le_one_right hq₀ massBi)
  rw [← Real.sq_sqrt hq₀] at hq₂
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Finset.sum_nonneg fun a _ ↦ le_min (nonneg i a) (nonneg j a))]
    using sq_le_sq.mp hq₂

#print axioms finite_timeout_label
#print axioms finite_timeout_label_of_path_masses

end DeterministicGame
