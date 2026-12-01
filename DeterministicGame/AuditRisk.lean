module

public import DeterministicGame.AuditChallenge

/-! # Finite-horizon weight of the first inadmissible row -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

def physicalRewardBound (M : ℝ) : Prop :=
  ∀ (i : I) (z : G.Stage), |G.reward i z.1 z.2| ≤ M

def paymentBound (K L M : ℝ) : ℝ := K + |L| + M

omit [Fintype S] in
theorem abs_receipt_le (i : I) (o : Outcome G) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    |receipt G K L M (some i) o| ≤ paymentBound K L M := by
  classical
  simp only [receipt, paymentBound]
  split
  · rw [abs_of_nonneg hM]
    linarith only [abs_nonneg L, hK]
  · rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg hK]
    have hs := mul_le_mul_of_nonneg_left
      (score_abs_le_one (G.transition o.1.1 o.1.2) o.2.1 (o.2.2 i)) hK
    linarith only [hs, hM]

theorem mean_le_const {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : mean p f ≤ c :=
  (mean_mono p h).trans_eq (mean_const p c)

theorem const_le_mean {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (c : ℝ)
    (h : ∀ a, c ≤ f a) : c ≤ mean p f :=
  (mean_const p c).symm.le.trans (mean_mono p h)

open scoped Classical in
def auditTestWeight (π : (E).Profile) (n : ℕ) (h : G.History) (a : G.JointAction h.current) : ℝ :=
  mean (reportLaw G K L M π h a) (fun b ↦
    mean (selectorPolicy G K L M π h a) (fun t ↦
      if ∀ j, b j = none then testWeight G K L M π n (h.extend a t t.property) else n))

open scoped Classical in
theorem testWeight_succ_audit (π : (E).Profile) (n : ℕ) (h : G.History) :
    testWeight G K L M π (n+1) h =
      mean (G.jointPMF (physicalProfile G K L M π) h) (auditTestWeight G K L M π n h) := rfl

open scoped Classical in
theorem auditTestWeight_nonneg (π : (E).Profile) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) : 0 ≤ auditTestWeight G K L M π n h a := by
  classical
  unfold auditTestWeight
  apply const_le_mean
  intro b
  apply const_le_mean
  intro t
  split
  · exact testWeight_nonneg G K L M π n _
  · positivity

open scoped Classical in
/-- Only a bad row reached before or at the first report is charged. -/
def badWeight (θ : ℝ≥0∞) (π : (E).Profile) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
    if Admissible θ (G.transition h.current a) (selectedRow G K L M π h a) then
      mean (reportLaw G K L M π h a) (fun b ↦
        mean (selectorPolicy G K L M π h a) (fun t ↦
          if ∀ j, b j = none then badWeight θ π n (h.extend a t t.property) else 0))
    else n)

theorem badWeight_nonneg (θ : ℝ≥0∞) (π : (E).Profile) (n : ℕ) (h : G.History) :
    0 ≤ badWeight G K L M θ π n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    classical
    rw [badWeight]
    apply const_le_mean
    intro a
    split
    · apply const_le_mean
      intro b
      apply const_le_mean
      intro t
      split
      · exact ih _
      · rfl
    · positivity

theorem abs_mean_le {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) (C : ℝ)
    (h : ∀ a, |f a| ≤ C) : |mean p f| ≤ C :=
  abs_le.mpr ⟨const_le_mean p f (-C) (fun a ↦ (abs_le.mp (h a)).1),
    mean_le_const p f C (fun a ↦ (abs_le.mp (h a)).2)⟩

private theorem auditPayoff_penalty_bound (π : (E).Profile) (i : I)
    (n : ℕ) (h : G.History) (a : G.JointAction h.current) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ih : ∀ k, roundTotal G K L M π (some i) n k -
      paymentBound K L M * testWeight G K L M π n k ≤ n * M) :
    auditPayoff G K L M π (some i) n h a -
      paymentBound K L M * auditTestWeight G K L M π n h a ≤ n * M := by
  classical
  rw [auditPayoff, auditTestWeight, ← mean_mul, ← mean_sub]
  apply mean_le_const
  intro b
  rw [← mean_mul, ← mean_sub]
  apply mean_le_const
  intro t
  by_cases hb : ∀ j, b j = none
  · simpa only [roundContinuation, ite_eq_left hb] using ih (h.extend a t t.property)
  · simp only [roundContinuation, ite_eq_right hb]
    have hu := (abs_le.mp (abs_receipt_le G K L M i (zAt G h a, t, b) hK hM)).2
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM
    nlinarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n), hn]

/-- Subtracting the weighted first-report charge leaves at most the physical
upper reward in every remaining round. -/
theorem roundTotal_penalty_bound (π : (E).Profile) (i : I) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) (n : ℕ) (h : G.History) :
    roundTotal G K L M π (some i) n h -
      paymentBound K L M * testWeight G K L M π n h ≤ n * M := by
  induction n generalizing h with
  | zero => simp [testWeight]
  | succ n ih =>
    classical
    rw [roundTotal_succ_audit, testWeight_succ_audit, ← mean_mul, ← mean_sub]
    apply mean_le_const
    intro a
    change G.reward i h.current a + auditPayoff G K L M π (some i) n h a -
      paymentBound K L M * auditTestWeight G K L M π n h a ≤ (↑(n+1) : ℝ) * M
    push_cast
    linarith only [auditPayoff_penalty_bound G K L M π i n h a hK hM ih,
      (abs_le.mp (bound i (zAt G h a))).2]

theorem auditPayoff_penalty_le (π : (E).Profile) (i : I)
    (n : ℕ) (h : G.History) (a : G.JointAction h.current) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) :
    auditPayoff G K L M π (some i) n h a -
      paymentBound K L M * auditTestWeight G K L M π n h a ≤ n * M :=
  auditPayoff_penalty_bound G K L M π i n h a hK hM
    (roundTotal_penalty_bound G K L M π i hK hM bound n)

theorem roundTotal_abs_le (π : (E).Profile) (i : I) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (bound : physicalRewardBound G M) (n : ℕ) (h : G.History) :
    |roundTotal G K L M π (some i) n h| ≤ n * paymentBound K L M := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    classical
    rw [roundTotal_succ_audit]
    apply abs_mean_le
    intro a
    have ha : |auditPayoff G K L M π (some i) n h a| ≤ n * paymentBound K L M := by
      unfold auditPayoff
      apply abs_mean_le
      intro b
      apply abs_mean_le
      intro t
      unfold roundContinuation
      split
      · exact ih _
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_receipt_le G K L M i _ hK hM)
          (Nat.cast_nonneg _)
    change |G.reward i h.current a + auditPayoff G K L M π (some i) n h a| ≤
      (↑(n+1) : ℝ) * paymentBound K L M
    refine (abs_add_le _ _).trans ?_
    have hB : M ≤ paymentBound K L M := by
      unfold paymentBound
      linarith only [hK, abs_nonneg L]
    push_cast
    linarith only [ha, bound i (zAt G h a), hB]

end

end DeterministicGame.TransitionSimulation
