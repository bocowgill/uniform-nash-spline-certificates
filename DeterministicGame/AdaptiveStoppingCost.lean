module

public import DeterministicGame.AdaptiveAccounts
public import DeterministicGame.TableFloorStep

/-! # Finite stopping costs from continuation accounts -/

@[expose] public section

open StochasticGame Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (σ : G.Profile)

local instance adaptiveStoppingJointFintype (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

omit [Fintype I] in
private theorem rowContinuation_mono (h : G.History) {f g : G.History → ℝ}
    (hle : ∀ h', f h' ≤ g h') (a : G.JointAction h.current) :
    rowContinuation Q h f a ≤ rowContinuation Q h g a :=
  Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
    (feasibleContinuation_mono h a t (fun _ ↦ hle _)) ENNReal.toReal_nonneg

omit [Fintype I] in
private theorem rowContinuation_add_const (hθ : θ < 1) (h : G.History)
    (f : G.History → ℝ) (c : ℝ) (a : G.JointAction h.current) :
    rowContinuation Q h (fun k ↦ f k + c) a = rowContinuation Q h f a + c := by
  classical
  have mass : ∑ t, (Q.row h a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (Q.row h a).apply_ne_top t)]
    have hmass : ∑ t, Q.row h a t = 1 := by
      simpa only [tsum_fintype] using (Q.row h a).tsum_coe
    rw [hmass, ENNReal.toReal_one]
  have eq (t : S) : (Q.row h a t).toReal * feasibleContinuation G h (fun k ↦ f k + c) a t =
      (Q.row h a t).toReal * feasibleContinuation G h f a t + (Q.row h a t).toReal * c := by
    by_cases ht : G.transition h.current a t ≠ 0
    · simp only [feasibleContinuation, dite_eq_left ht, mul_add]
    · have hzero := (Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp ht)
      simp [hzero]
  simp only [rowContinuation, eq, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]

/-- Honest continuation at the next decision, with no immediate reward. -/
def honestBellman (h : G.History) (f : G.History → ℝ) : ℝ :=
  ∑ a, (G.jointPMF σ h a).toReal * rowContinuation Q h f a

/-- Upper continuation bound over all pure unilateral current moves. -/
def ceilingBellman (i : I) (h : G.History) (f : G.History → ℝ) : ℝ :=
  oneStepUpper G i h.current (fun j ↦ σ j h) (rowContinuation Q h f)

theorem honestBellman_mono (h : G.History) {f g : G.History → ℝ}
    (hle : ∀ h', f h' ≤ g h') :
    honestBellman Q σ h f ≤ honestBellman Q σ h g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (rowContinuation_mono Q h hle a) ENNReal.toReal_nonneg

theorem ceilingBellman_mono (i : I) (h : G.History) {f g : G.History → ℝ}
    (hle : ∀ h', f h' ≤ g h') :
    ceilingBellman Q σ i h f ≤ ceilingBellman Q σ i h g :=
  oneStepUpper_mono G i h.current (fun j ↦ σ j h) _ _ (rowContinuation_mono Q h hle)

theorem honestBellman_add_const (hθ : θ < 1) (h : G.History) (f : G.History → ℝ) (c : ℝ) :
    honestBellman Q σ h (fun k ↦ f k + c) = honestBellman Q σ h f + c := by
  have hm : ∑ a : G.JointAction h.current, (G.jointPMF σ h a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ (G.jointPMF σ h).apply_ne_top a)]
    have he : ∑ a : G.JointAction h.current, G.jointPMF σ h a = 1 := by
      simpa only [tsum_fintype] using (G.jointPMF σ h).tsum_coe
    rw [he, ENNReal.toReal_one]
  simp only [honestBellman, rowContinuation_add_const Q hθ, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul]

theorem ceilingBellman_add_const (hθ : θ < 1) (i : I) (h : G.History)
    (f : G.History → ℝ) (c : ℝ) :
    ceilingBellman Q σ i h (fun k ↦ f k + c) = ceilingBellman Q σ i h f + c := by
  unfold ceilingBellman
  have hh : rowContinuation Q h (fun k ↦ f k + c) =
      fun a ↦ rowContinuation Q h f a + c :=
    funext (rowContinuation_add_const Q hθ h f c)
  rw [hh]
  exact oneStepUpper_add_const G i h.current (fun j ↦ σ j h) _ c

/-- The honest conditional expectation is a convex combination of the
pure override expectations against the actual independent opponents. -/
theorem honestBellman_le_ceilingBellman (i : I) (h : G.History) (f : G.History → ℝ) :
    honestBellman Q σ h f ≤ ceilingBellman Q σ i h f := by
  classical
  let g := rowContinuation Q h f
  let a := ceilingBellman Q σ i h f
  have hr : G.revise σ i (σ i) = σ := Function.update_eq_self i σ
  have hs := responseScore_eq σ i (σ i) h g
  rw [hr] at hs
  change (∑ b, (G.jointPMF σ h b).toReal * g b) = _ at hs
  unfold honestBellman
  rw [hs]
  have hp (b : G.Action i h.current) : pureScore σ i h g b ≤ a :=
    le_ciSup (Set.finite_range (statePure G i h.current (fun j ↦ σ j h) g)).bddAbove b
  have hsum : ∑ b, (σ i h b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (σ i h).apply_ne_top b)]
    have hm : ∑ b, σ i h b = 1 := by simpa only [tsum_fintype] using (σ i h).tsum_coe
    rw [hm, ENNReal.toReal_one]
  calc
    _ ≤ ∑ b, (σ i h b).toReal * a := Finset.sum_le_sum fun b _ ↦
      mul_le_mul_of_nonneg_left (hp b) ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Fold a continuation operator through the public tree up to a finite
depth, or until the designated stop is reached. -/
def truncatedAccount (stop : G.History → Prop) (leaf : G.History → ℝ)
    (step : G.History → (G.History → ℝ) → ℝ) : ℕ → G.History → ℝ
  | 0, h => leaf h
  | n + 1, h => by
    classical
    exact if stop h then leaf h else step h (truncatedAccount stop leaf step n)

omit [Fintype I] [Fintype S] in
private theorem truncatedAccount_lower
    {stop : G.History → Prop} {leaf f : G.History → ℝ}
    {step : G.History → (G.History → ℝ) → ℝ}
    (mono : ∀ h {g g'}, (∀ k, g k ≤ g' k) → step h g ≤ step h g')
    (hl : ∀ h, f h ≤ leaf h) (hs : ∀ h, f h ≤ step h f) :
    ∀ n h, f h ≤ truncatedAccount stop leaf step n h := by
  intro n
  induction n with
  | zero => exact hl
  | succ n ih =>
    intro h
    rw [truncatedAccount]
    split_ifs
    · exact hl h
    · exact (hs h).trans (mono h ih)

omit [Fintype I] [Fintype S] in
private theorem truncatedAccount_upper
    {stop : G.History → Prop} {leaf f : G.History → ℝ}
    {step : G.History → (G.History → ℝ) → ℝ}
    (mono : ∀ h {g g'}, (∀ k, g k ≤ g' k) → step h g ≤ step h g')
    (hl : ∀ h, leaf h ≤ f h) (hs : ∀ h, step h f ≤ f h) :
    ∀ n h, truncatedAccount stop leaf step n h ≤ f h := by
  intro n
  induction n with
  | zero => exact hl
  | succ n ih =>
    intro h
    rw [truncatedAccount]
    split_ifs
    · exact hl h
    · exact (mono h ih).trans (hs h)

/-- A feasible floor and an upper account bound the canonical finite-tree
ceilings. A single terminal slack is sufficient at every depth. -/
theorem finite_ceiling_sandwich (hθ : θ < 1) (i : I) (stop : G.History → Prop)
    (leaf floor reply : G.History → ℝ) (e : ℝ)
    (floorStep : ∀ h, floor h ≤ ceilingBellman Q σ i h floor)
    (replyStep : ∀ h, ceilingBellman Q σ i h reply ≤ reply h)
    (leaf_lower : ∀ h, floor h ≤ leaf h)
    (leaf_upper : ∀ h, leaf h ≤ reply h + e) (n : ℕ) (h : G.History) :
    floor h ≤ truncatedAccount stop leaf (ceilingBellman Q σ i) n h ∧
      truncatedAccount stop leaf (ceilingBellman Q σ i) n h ≤ reply h + e := by
  refine ⟨truncatedAccount_lower (ceilingBellman_mono Q σ i) leaf_lower floorStep n h,
    truncatedAccount_upper (ceilingBellman_mono Q σ i) leaf_upper ?_ n h⟩
  intro k
  rw [ceilingBellman_add_const Q σ hθ]
  exact add_le_add_left (replyStep k) e

/-- Terminal choices with a common slack and a timeout penalty need that
slack only once in the honest payoff bound. -/
theorem finite_honest_lower (hθ : θ < 1) (stop : G.History → Prop)
    (leaf f τ : G.History → ℝ) (e C : ℝ)
    (hs : ∀ h, honestBellman Q σ h f = f h)
    (hl : ∀ h, f h - e - C * τ h ≤ leaf h) (n : ℕ) (h : G.History) :
    f h - e - C * truncatedAccount stop τ (honestBellman Q σ) n h ≤
      truncatedAccount stop leaf (honestBellman Q σ) n h := by
  have linear (g v : G.History → ℝ) (k : G.History) :
      honestBellman Q σ k (fun h' ↦ g h' - C * v h') =
        honestBellman Q σ k g - C * honestBellman Q σ k v := by
    have term (a : G.JointAction k.current) (t : S) :
        feasibleContinuation G k (fun h' ↦ g h' - C * v h') a t =
          feasibleContinuation G k g a t - C * feasibleContinuation G k v a t := by
      unfold feasibleContinuation
      split_ifs
      · rfl
      · simp
    simp only [honestBellman, rowContinuation, term, mul_sub, ← mul_assoc,
      Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  induction n generalizing h with
  | zero => exact hl h
  | succ n ih =>
    rw [truncatedAccount, truncatedAccount]
    split_ifs with hh
    · exact hl h
    · have hle := honestBellman_mono Q σ h ih
      let g (h' : G.History) := f h' - e
      let v := truncatedAccount stop τ (honestBellman Q σ) n
      change honestBellman Q σ h (fun h' ↦ g h' - C * v h') ≤ _ at hle
      rw [linear, show g = (fun h' ↦ f h' + -e) by funext h'; simp [g, sub_eq_add_neg],
        honestBellman_add_const Q σ hθ, hs h] at hle
      simpa only [← sub_eq_add_neg] using hle

/-- The honest value of any finite stopping tree is bounded by its
canonical deviation ceiling for the same leaf values. -/
theorem finite_honest_le_ceiling (i : I) (stop : G.History → Prop)
    (leaf : G.History → ℝ) (n : ℕ) (h : G.History) :
    truncatedAccount stop leaf (honestBellman Q σ) n h ≤
      truncatedAccount stop leaf (ceilingBellman Q σ i) n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [truncatedAccount, truncatedAccount]
    split_ifs
    · rfl
    · exact (honestBellman_mono Q σ h ih).trans (honestBellman_le_ceilingBellman Q σ i h _)

variable (hθ : θ < 1)

open scoped Classical in
/-- The continuation-account proof bounds the cost of a finite adaptive
stopping tree once its good endpoints and timeout penalty are supplied.
The honest payoff and ceiling can differ at a good endpoint. -/
theorem ContinuationLimits.stopping_cost_le {H : ℕ → ℕ}
    (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (u : I → S → ℝ)
    (limits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (u i)))
    (stop : G.History → Prop) (payoff cap : G.History → I → ℝ) (timeout : G.History → ℝ)
    (n : ℕ) (root : G.History) (regret e C : ℝ)
    (hregret : ∀ i, L.reply root i ≤ L.honest root i + regret)
    (hlow : ∀ h i, u i h.current ≤ cap h i)
    (hhigh : ∀ h i, cap h i ≤ L.reply h i + e)
    (hvalue : ∀ h i, L.honest h i - e - C * timeout h ≤ payoff h i) :
    let q := truncatedAccount stop timeout (honestBellman Q σ) n root
    q + ∑ i, (truncatedAccount stop (fun h ↦ cap h i) (ceilingBellman Q σ i) n root -
      truncatedAccount stop (fun h ↦ payoff h i) (honestBellman Q σ) n root) ≤
      q + (Fintype.card I : ℝ) * (regret + 2 * e + C * q) := by
  intro q
  have htotal (i : I) :
      truncatedAccount stop (fun h ↦ cap h i) (ceilingBellman Q σ i) n root -
      truncatedAccount stop (fun h ↦ payoff h i) (honestBellman Q σ) n root ≤
        regret + 2 * e + C * q := by
    have lo (h : G.History) :
        u i h.current ≤ ceilingBellman Q σ i h (fun k ↦ u i k.current) := by
      obtain ⟨b, hb⟩ := table_floor_step G θ hθ.le hθ Q σ (u i) i h (limits i)
      have he (a : G.JointAction h.current) :
          rowContinuation Q h (fun k ↦ u i k.current) a = ∑ t, (Q.row h a t).toReal * u i t := by
        unfold rowContinuation
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : G.transition h.current a t ≠ 0
        · rw [feasibleContinuation, dite_eq_left ht, Game.History.current_extend]
        · have hz := (Q.row_eq_zero_iff hθ h a t).2 (not_ne_iff.mp ht)
          simp [hz]
      let f (a : G.JointAction h.current) := ∑ t, (Q.row h a t).toReal * u i t
      have hs : u i h.current ≤ pureScore σ i h (rowContinuation Q h (fun k ↦ u i k.current)) b := by
        rw [funext he]
        exact hb
      exact hs.trans (le_ciSup (Set.finite_range _).bddAbove b)
    have hi (h : G.History) :
        ceilingBellman Q σ i h (fun k ↦ L.reply k i) ≤ L.reply h i :=
      ciSup_le (ContinuationLimits.reply_step Q hθ σ L time h i)
    have hcap := (finite_ceiling_sandwich Q σ hθ i stop (fun h ↦ cap h i)
      (fun h ↦ u i h.current) (fun h ↦ L.reply h i) e lo hi
      (fun h ↦ hlow h i) (fun h ↦ hhigh h i) n root).2
    have honest := finite_honest_lower Q σ hθ stop (fun h ↦ payoff h i)
      (fun h ↦ L.honest h i) timeout e C
      (fun h ↦ (ContinuationLimits.honest_step Q hθ σ L time h i).symm) (fun h ↦ hvalue h i) n root
    change L.honest root i - e - C * q ≤ _ at honest
    linarith only [hcap, honest, hregret i]
  apply add_le_add_right
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ htotal i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using he

#print axioms finite_ceiling_sandwich
#print axioms finite_honest_lower
#print axioms ContinuationLimits.stopping_cost_le

end

end DeterministicGame
