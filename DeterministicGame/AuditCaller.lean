module

public import DeterministicGame.AuditEvaluation
public import DeterministicGame.AuditAverages
public import DeterministicGame.AuditDeviations

/-! # Weighted audit incidence at a finite horizon -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

open scoped Classical in
/-- Remaining rounds at the first report, averaged under the honest law. -/
def testWeight (π : (E).Profile) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n + 1, h => mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
      mean (reportLaw G K L M π h a) (fun b ↦
        mean (selectorPolicy G K L M π h a) (fun t ↦
          if ∀ j, b j = none then testWeight π n (h.extend a t t.property)
          else n)))

theorem testWeight_nonneg (π : (E).Profile) (n : ℕ) (h : G.History) :
    0 ≤ testWeight G K L M π n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    classical
    rw [testWeight, ← mean_const (G.jointPMF (physicalProfile G K L M π) h) 0]
    apply mean_mono
    intro a
    rw [← mean_const (reportLaw G K L M π h a) 0]
    apply mean_mono
    intro b
    rw [← mean_const (selectorPolicy G K L M π h a) 0]
    apply mean_mono
    intro t
    split
    · exact ih _
    · exact Nat.cast_nonneg _

open scoped Classical in
/-- Overwriting a pure reporting marginal couples report vectors on the
original joint draw, with the selector's law unchanged. -/
theorem roundTotal_succ_pureReport (π : (E).Profile) (i : I) (ω : (E).Strategy (some i))
    (n : ℕ) (h : G.History) (r : G.JointAction h.current → Report S)
    (hp : ∀ a, reportPolicy G K L M ((E).revise π (some i) ω) h a i = PMF.pure (r a)) :
    roundTotal G K L M ((E).revise π (some i) ω) (some i) (n+1) h =
      mean (G.jointPMF (physicalProfile G K L M ((E).revise π (some i) ω)) h) (fun a ↦
        G.reward i h.current a + mean (reportLaw G K L M π h a) (fun b ↦
          mean (selectorPolicy G K L M π h a) (fun t ↦
            roundContinuation G K L M ((E).revise π (some i) ω) (some i) n h a t
              (Function.update b i (r a))))) := by
  classical
  rw [roundTotal_succ]
  apply congrArg (mean (G.jointPMF (physicalProfile G K L M ((E).revise π (some i) ω)) h))
  funext a
  rw [selectorPolicy_revise_physical]
  congr 1
  exact mean_update_pure _ _ (reportPolicy G K L M π h a)
    (reportPolicy G K L M ((E).revise π (some i) ω) h a)
    (reportLaw_apply G K L M π h a) (reportLaw_apply G K L M _ h a)
    i (r a) (hp a) (fun j hj ↦ reportPolicy_revise_other G K L M π i j ω h a hj) _

def abstainingStrategy (π : (E).Profile) (i : I) : (E).Strategy (some i) :=
  auditOverride G K L M π (some i) (fun _ _ _ ↦ PMF.pure none)

abbrev abstaining (π : (E).Profile) (i : I) :=
  (E).revise π (some i) (abstainingStrategy G K L M π i)

theorem abstaining_report (π : (E).Profile) (i : I) (h : G.History)
    (a : G.JointAction h.current) :
    reportPolicy G K L M (abstaining G K L M π i) h a i = PMF.pure none :=
  policyAt_auditOverride G K L M π (some i) _ _ _ (inspectHistory G K L M h a).property

open scoped Classical in
theorem abstaining_succ (π : (E).Profile) (i : I) (n : ℕ) (h : G.History) :
    roundTotal G K L M (abstaining G K L M π i) (some i) (n+1) h =
      mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
        G.reward i h.current a + mean (reportLaw G K L M π h a) (fun b ↦
          mean (selectorPolicy G K L M π h a) (fun t ↦
            roundContinuation G K L M (abstaining G K L M π i) (some i) n h a t
              (Function.update b i none)))) := by
  rw [roundTotal_succ_pureReport G K L M π i _ n h (fun _ ↦ none)
    (abstaining_report G K L M π i h)]
  have hphys : physicalProfile G K L M (abstaining G K L M π i) =
      physicalProfile G K L M π :=
    physicalProfile_auditOverride G K L M π (some i) _
  rw [hphys]

theorem abstaining_lower (π : (E).Profile) (i : I)
    (hM : 0 ≤ M) (lower : ∀ z : G.Stage, -M ≤ G.reward i z.1 z.2)
    (n : ℕ) (h : G.History) :
    -(n : ℝ) * M ≤ roundTotal G K L M (abstaining G K L M π i) (some i) n h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    classical
    rw [abstaining_succ, ← mean_const (G.jointPMF (physicalProfile G K L M π) h)
      (-((n+1 : ℕ) : ℝ) * M)]
    apply mean_mono
    intro a
    have hc (t : Successor G (zAt G h a)) (b : I → Report S) :
        -(n : ℝ) * M ≤ roundContinuation G K L M (abstaining G K L M π i) (some i) n h a t
          (Function.update b i none) := by
      unfold roundContinuation
      split
      · exact ih _
      · simp only [receipt, Function.update_self, ite_true]
        nlinarith only [hM, Nat.cast_nonneg (α := ℝ) n]
    have hm (b : I → Report S) : -(n : ℝ) * M ≤
        mean (selectorPolicy G K L M π h a) (fun t ↦
          roundContinuation G K L M (abstaining G K L M π i) (some i) n h a t
            (Function.update b i none)) := by
      rw [← mean_const (selectorPolicy G K L M π h a) (-(n : ℝ) * M)]
      exact mean_mono _ (fun t ↦ hc t b)
    have hmean := mean_mono (reportLaw G K L M π h a) hm
    rw [mean_const] at hmean
    push_cast
    linarith only [hmean, lower (zAt G h a)]

theorem truthful_selector_zero (π : (E).Profile) (n : ℕ) (h : G.History) :
    roundTotal G K L M ((E).revise π none (truthfulStrategy G K L M π)) none n h = 0 := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    classical
    rw [roundTotal_succ]
    simp only [flow, zero_add, truthfulStrategy_selects]
    let p := G.jointPMF (physicalProfile G K L M
      ((E).revise π none (truthfulStrategy G K L M π))) h
    have hp : mean p (fun _ ↦ 0) = 0 := mean_const p 0
    apply Eq.trans _ hp
    apply congrArg (mean _)
    funext a
    let q := reportLaw G K L M ((E).revise π none (truthfulStrategy G K L M π)) h a
    apply Eq.trans _ (mean_const q 0)
    apply congrArg (mean _)
    funext b
    by_cases hb : ∀ j, b j = none
    · simp only [roundContinuation, ite_eq_left hb, ih, mean_const]
    · simp only [roundContinuation, ite_eq_right hb, receipt, mean_mul, mean_sum]
      have hs (j : I) :
          mean (truthfulLaw G (zAt G h a))
            (fun t ↦ reportScore (G.transition h.current a) t (b j)) = 0 := by
        change mean (truthfulLaw G (zAt G h a))
          ((fun t ↦ reportScore (G.transition h.current a) t (b j)) ∘ Subtype.val) = 0
        rw [← mean_map, truthfulLaw_map]
        exact truthful_score _ _
      simp only [hs, Finset.sum_const_zero, mul_zero]

#print axioms roundTotal_succ_pureReport
#print axioms abstaining_lower
#print axioms truthful_selector_zero

def suppressionSurplus (π : (E).Profile) (n : ℕ) (h : G.History) : ℝ :=
  (∑ i, (roundTotal G K L M (abstaining G K L M π i) (some i) n h -
    roundTotal G K L M π (some i) n h)) - roundTotal G K L M π none n h

open scoped Classical in
private theorem suppressionSurplus_succ (π : (E).Profile) (n : ℕ) (h : G.History) :
    suppressionSurplus G K L M π (n+1) h =
      mean (G.jointPMF (physicalProfile G K L M π) h) (fun a ↦
        mean (reportLaw G K L M π h a) (fun b ↦
          mean (selectorPolicy G K L M π h a) (fun t ↦
            (∑ i, (roundContinuation G K L M (abstaining G K L M π i) (some i)
              n h a t (Function.update b i none) -
              roundContinuation G K L M π (some i) n h a t b)) -
            roundContinuation G K L M π none n h a t b))) := by
  classical
  unfold suppressionSurplus
  simp_rw [abstaining_succ G K L M π]
  simp only [roundTotal_succ G K L M π, flow, zero_add]
  simp_rw [mean_sub, mean_sum, mean_add, add_sub_add_left_eq_sub]
  simp_rw [mean_sub]

open scoped Classical in
private theorem suppression_at_call (π : (E).Profile) (n : ℕ) (h : G.History)
    (a : G.JointAction h.current) (b : I → Report S) (t : Successor G (zAt G h a))
    (hb : ¬ ∀ j, b j = none) (hM : 0 ≤ M) (hLM : M ≤ L)
    (lower : ∀ (i : I) (z : G.Stage), -M ≤ G.reward i z.1 z.2) :
    (L-M) * n ≤
      (∑ i, (roundContinuation G K L M (abstaining G K L M π i) (some i)
        n h a t (Function.update b i none) -
        roundContinuation G K L M π (some i) n h a t b)) -
      roundContinuation G K L M π none n h a t b := by
  classical
  let score (i : I) := reportScore (G.transition h.current a) t (b i)
  let ind (i : I) : ℝ := if b i = none then 0 else 1
  have hcount : 1 ≤ ∑ i, ind i := by
    obtain ⟨i, hi⟩ := not_forall.mp hb
    have hp (j : I) : 0 ≤ ind j := by
      unfold ind
      split <;> positivity
    simpa only [ind, ite_eq_right hi] using
      (Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ hp j) (Finset.mem_univ i))
  have hg (i : I) :
      (n : ℝ) * ((L-M) * ind i - K * score i) ≤
        roundContinuation G K L M (abstaining G K L M π i) (some i)
          n h a t (Function.update b i none) -
        roundContinuation G K L M π (some i) n h a t b := by
    unfold roundContinuation
    by_cases hi : b i = none
    · have hself : Function.update b i none = b := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [hi]
        · simp [hj]
      rw [hself, ite_eq_right hb, ite_eq_right hb]
      simp [ind, score, hi, reportScore]
    · rw [ite_eq_right hb]
      simp only [ind, score, ite_eq_right hi, receipt, mul_one]
      split
      · have hl := abstaining_lower G K L M π i hM (lower i) n
          (h.extend a t t.property)
        linarith only [hl]
      · simp only [Function.update_self, ite_true]
        nlinarith only [Nat.cast_nonneg (α := ℝ) n, hM]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hg i)
  have hh := mul_le_mul_of_nonneg_left hcount
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hLM))
  rw [mul_one] at hh
  rw [roundContinuation, ite_eq_right hb, receipt]
  change _ ≤ _ - (n : ℝ) * (-K * ∑ j, score j)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib]
  nlinarith only [hsum, hh]

theorem testWeight_mul_le_surplus (π : (E).Profile) (n : ℕ) (h : G.History)
    (hM : 0 ≤ M) (hLM : M ≤ L)
    (lower : ∀ (i : I) (z : G.Stage), -M ≤ G.reward i z.1 z.2) :
    (L-M) * testWeight G K L M π n h ≤ suppressionSurplus G K L M π n h := by
  induction n generalizing h with
  | zero => simp [testWeight, suppressionSurplus]
  | succ n ih =>
    classical
    rw [testWeight, suppressionSurplus_succ]
    simp_rw [← mean_mul]
    apply mean_mono
    intro a
    apply mean_mono
    intro b
    apply mean_mono
    intro t
    by_cases hb : ∀ j, b j = none
    · have hpass (i : I) : Function.update b i none = b := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [hb i]
        · simp [hj]
      simpa only [ite_eq_left hb, hpass, roundContinuation, suppressionSurplus] using
        ih (h.extend a t t.property)
    · rw [ite_eq_right hb]
      exact suppression_at_call G K L M π n h a b t hb hM hLM lower

/-- A bound on the gain, in total round units, at this horizon and root. -/
def RoundRegret (π : (E).Profile) (n : ℕ) (h : G.History) (e : ℝ) : Prop :=
  ∀ (j : Option I) (τ : (E).Strategy j),
    roundTotal G K L M ((E).revise π j τ) j n h ≤
      roundTotal G K L M π j n h + n * e

theorem testWeight_le_of_regret (π : (E).Profile) (n : ℕ) (h : G.History)
    (hM : 0 ≤ M) (hLM : M < L)
    (lower : ∀ (i : I) (z : G.Stage), -M ≤ G.reward i z.1 z.2)
    (e : ℝ) (hr : RoundRegret G K L M π n h e) :
    testWeight G K L M π n h ≤ (Fintype.card I + 1 : ℝ) * (n * e) / (L-M) := by
  have hs := testWeight_mul_le_surplus G K L M π n h hM hLM.le lower
  have hi (i : I) : roundTotal G K L M (abstaining G K L M π i) (some i) n h -
      roundTotal G K L M π (some i) n h ≤ n * e :=
    sub_le_iff_le_add'.2 (hr (some i) (abstainingStrategy G K L M π i))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hi i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hsel := hr none (truthfulStrategy G K L M π)
  rw [truthful_selector_zero] at hsel
  apply (le_div_iff₀ (sub_pos.mpr hLM)).2
  rw [mul_comm]
  unfold suppressionSurplus at hs
  linarith only [hs, hsum, hsel]

#print axioms testWeight_le_of_regret

end

end DeterministicGame.TransitionSimulation
