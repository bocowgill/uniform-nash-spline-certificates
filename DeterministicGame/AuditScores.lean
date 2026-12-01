module

public import DeterministicGame.AuditGame
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Expected audit receipts and the minimum detectable row bias -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type}

/-- The expectation of a real quantity under a finite probability mass function. -/
def mean {A : Type} [Fintype A] (q : PMF A) (f : A → ℝ) : ℝ :=
  ∑ a, (q a).toReal * f a

theorem mass_sum {A : Type} [Fintype A] (q : PMF A) : ∑ a, (q a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a)]
  simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal q.tsum_coe

theorem mean_const {A : Type} [Fintype A] (q : PMF A) (c : ℝ) :
    mean q (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, mass_sum, one_mul]

theorem mean_add {A : Type} [Fintype A] (q : PMF A) (f g : A → ℝ) :
    mean q (fun a ↦ f a + g a) = mean q f + mean q g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub {A : Type} [Fintype A] (q : PMF A) (f g : A → ℝ) :
    mean q (fun a ↦ f a - g a) = mean q f - mean q g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul {A : Type} [Fintype A] (q : PMF A) (c : ℝ) (f : A → ℝ) :
    mean q (fun a ↦ c * f a) = c * mean q f := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_mono {A : Type} [Fintype A] (q : PMF A) {f g : A → ℝ}
    (h : ∀ a, f a ≤ g a) : mean q f ≤ mean q g :=
  Finset.sum_le_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)

theorem mean_sum {A B : Type} [Fintype A] [Fintype B] (q : PMF A) (f : B → A → ℝ) :
    mean q (fun a ↦ ∑ i, f i a) = ∑ i, mean q (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

open scoped Classical in
theorem mean_indicator {A : Type} [Fintype A] (q : PMF A) (t : A) :
    mean q (fun a ↦ if a = t then 1 else 0) = (q t).toReal := by
  classical
  simp [mean, mul_ite]

variable [Fintype S]

omit [Fintype S] in
theorem score_abs_le_one (p : PMF S) (t : S) (b : Report S) :
    |reportScore p t b| ≤ 1 := by
  classical
  have hp (k : S) : (p k).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)
  rcases b with _ | (k | k)
  · norm_num [reportScore]
  all_goals
    have hnon := ENNReal.toReal_nonneg (a := p k)
    by_cases h : t = k
    all_goals
      apply abs_le.mpr
      simp only [reportScore, h, ite_true, ite_false]
      constructor <;> linarith [hp k]

/-- A truthful selector has zero mean score for each fixed report. -/
theorem truthful_score (p : PMF S) (b : Report S) :
    mean p (fun t ↦ reportScore p t b) = 0 := by
  classical
  rcases b with _ | (k | k)
  · exact mean_const p 0
  all_goals simp only [reportScore, mean_sub, mean_indicator, mean_const, sub_self]

/-- Relative admissibility is tested against the entire row. -/
def Admissible (θ : ℝ≥0∞) (p q : PMF S) : Prop :=
  ∀ t, (1 - θ) * p t ≤ q t ∧ q t ≤ (1 + θ) * p t

omit [Fintype S] in
theorem admissible_self {θ : ℝ≥0∞} (p : PMF S) : Admissible θ p p := by
  intro t
  constructor
  · simpa only [mul_one, mul_comm, one_mul] using
      mul_le_mul_right (tsub_le_self : (1 - θ) ≤ 1) (p t)
  · simpa only [mul_one, mul_comm, one_mul] using
      mul_le_mul_right (le_self_add (a := (1 : ℝ≥0∞)) (b := θ)) (p t)

open scoped Classical in
/-- Replace an inadmissible selector distribution with the nominal row. -/
def repair (θ : ℝ≥0∞) (p q : PMF S) : PMF S :=
  if Admissible θ p q then q else p

omit [Fintype S] in
theorem repair_admissible (θ : ℝ≥0∞) (p q : PMF S) : Admissible θ p (repair θ p q) := by
  classical
  by_cases ha : Admissible θ p q
  · rwa [repair, ite_eq_left ha]
  · rw [repair, ite_eq_right ha]
    exact admissible_self p

/-- A bad relative row on the nominal support has a profitable signed report.
The expected score is at least the tolerance times the smallest positive
nominal coordinate. -/
theorem bad_row_challenge {θ : ℝ≥0∞} (hθ : θ < 1) (p q : PMF S)
    (support : ∀ t, p t = 0 → q t = 0) (m : ℝ) (hmin : ∀ t, p t ≠ 0 → m ≤ (p t).toReal)
    (bad : ¬ Admissible θ p q) :
    ∃ b : Report S, b ≠ none ∧ θ.toReal * m ≤ mean q (fun t ↦ reportScore p t b) := by
  classical
  have htop : θ ≠ ∞ := (hθ.trans ENNReal.one_lt_top).ne
  have subReal : (1 - θ).toReal = 1 - θ.toReal := by
    rw [ENNReal.toReal_sub_of_le hθ.le ENNReal.one_ne_top, ENNReal.toReal_one]
  have addReal : (1 + θ).toReal = 1 + θ.toReal := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top htop, ENNReal.toReal_one]
  obtain ⟨t, ht⟩ := not_forall.mp bad
  have hp : p t ≠ 0 := by
    intro hz
    apply ht
    simp [hz, support t hz]
  have hm := mul_le_mul_of_nonneg_left (hmin t hp) (ENNReal.toReal_nonneg (a := θ))
  by_cases hl : (1 - θ) * p t ≤ q t
  · have hu : (1 + θ) * p t < q t := lt_of_not_ge (fun h ↦ ht ⟨hl, h⟩)
    have hr := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, htop⟩)
        (p.apply_ne_top t)) (q.apply_ne_top t)).mpr hu
    rw [ENNReal.toReal_mul, addReal] at hr
    refine ⟨some (.inl t), by simp, ?_⟩
    simp only [reportScore, mean_sub, mean_indicator, mean_const]
    nlinarith only [hm, hr]
  · have lowerTop : (1 - θ) * p t ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (p.apply_ne_top t)
    have hr := (ENNReal.toReal_lt_toReal (q.apply_ne_top t) lowerTop).mpr (lt_of_not_ge hl)
    rw [ENNReal.toReal_mul, subReal] at hr
    refine ⟨some (.inr t), by simp, ?_⟩
    simp only [reportScore, mean_sub, mean_indicator, mean_const]
    nlinarith only [hm, hr]

variable [Fintype I]

/-- An entire finite game has a common positive lower bound on its supported
nominal transition probabilities. The convention covers an empty state type. -/
theorem exists_nominal_mass_floor (G : Game I S) :
    ∃ m : ℝ, 0 < m ∧ ∀ (z : G.Stage) (t : S),
      G.transition z.1 z.2 t ≠ 0 → m ≤ (G.transition z.1 z.2 t).toReal := by
  classical
  let A := Σ z : G.Stage, Successor G z
  let f (a : A) := (G.transition a.1.1 a.1.2 a.2).toReal
  have hpos (a : A) : 0 < f a := ENNReal.toReal_pos a.2.property
    ((G.transition a.1.1 a.1.2).apply_ne_top _)
  by_cases hn : Nonempty A
  · obtain ⟨m, hmin⟩ := (Set.finite_range f).exists_minimal (Set.range_nonempty f)
    obtain ⟨a, ha⟩ := hmin.1
    refine ⟨m, ha ▸ hpos a, fun z t ht ↦ ?_⟩
    by_contra! hc
    exact hc.not_ge (hmin.2 (Set.mem_range_self (⟨z, ⟨t, ht⟩⟩ : A)) hc.le)
  · exact ⟨1, zero_lt_one, fun z t ht ↦ (hn ⟨⟨z, ⟨t, ht⟩⟩⟩).elim⟩

#print axioms truthful_score
#print axioms bad_row_challenge
#print axioms exists_nominal_mass_floor

end

end DeterministicGame.TransitionSimulation
