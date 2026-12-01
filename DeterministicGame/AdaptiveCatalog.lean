module

public import DeterministicGame.AdaptiveRows
public import DeterministicGame.RowCatalog

/-! # Exact finite randomization of an admissible transition row -/

@[expose] public section

open scoped ENNReal

namespace DeterministicGame

noncomputable section

variable {S : Type} [Fintype S]

private theorem mass_sum_real (p : PMF S) : ∑ s, (p s).toReal = 1 := by
  have hp : (∑ s, p s) = 1 := by simpa using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun s _ ↦ p.apply_ne_top s), hp, ENNReal.toReal_one]

/-- The same finite catalog serves every admissible adaptive row above a fixed
nominal row. All selected table entries are admissible probability measures. -/
theorem pmf_row_catalog (p : PMF S) (θ : ℝ≥0∞) (hθ : θ ≤ 1) :
    ∃ (V : Finset (S → ℝ)) (entry : V → PMF S),
      (∀ j s, (1 - θ) * p s ≤ entry j s ∧ entry j s ≤ (1 + θ) * p s) ∧
      ∀ q : PMF S, (∀ s, (1 - θ) * p s ≤ q s ∧ q s ≤ (1 + θ) * p s) →
        ∃ w : PMF V, ∀ s, ∑ j, w j * entry j s = q s := by
  classical
  let lo (s : S) := ((1 - θ) * p s).toReal
  let hi (s : S) := ((1 + θ) * p s).toReal
  have hlo (s : S) : (1 - θ) * p s ≠ ∞ := ENNReal.mul_ne_top
    ((tsub_le_self : 1 - θ ≤ 1).trans_lt ENNReal.one_lt_top).ne (p.apply_ne_top s)
  have hhi (s : S) : (1 + θ) * p s ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (hθ.trans_lt ENNReal.one_lt_top).ne⟩)
    (p.apply_ne_top s)
  obtain ⟨V, inside, mix⟩ := rowBox_finite_mixture lo hi
  have norm (v : V) : (∀ s, lo s ≤ v.val s ∧ v.val s ≤ hi s) ∧ (∑ s, v.val s) = 1 :=
    inside v v.property
  have nonneg (v : V) (s : S) : 0 ≤ v.val s :=
    ENNReal.toReal_nonneg.trans ((norm v).1 s).1
  let entry (v : V) : PMF S :=
    PMF.ofFintype (fun s ↦ ENNReal.ofReal (v.val s)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ nonneg v s), (norm v).2, ENNReal.ofReal_one])
  refine ⟨V, entry, ?_, ?_⟩
  · intro j s
    have bound := (norm j).1 s
    constructor
    · change _ ≤ ENNReal.ofReal (j.val s)
      simpa only [lo, ENNReal.ofReal_toReal (hlo s)] using ENNReal.ofReal_le_ofReal bound.1
    · change ENNReal.ofReal (j.val s) ≤ _
      simpa only [hi, ENNReal.ofReal_toReal (hhi s)] using ENNReal.ofReal_le_ofReal bound.2
  · intro q hq
    have hmem : (fun s ↦ (q s).toReal) ∈ rowBox lo hi :=
      ⟨fun s ↦ ⟨ENNReal.toReal_mono (q.apply_ne_top s) (hq s).1,
        ENNReal.toReal_mono (hhi s) (hq s).2⟩, mass_sum_real q⟩
    obtain ⟨w, hw, hsum, he⟩ := mix _ hmem
    have weights (j : V) : 0 ≤ w j.val := hw j j.property
    let α : PMF V := PMF.ofFintype (fun j ↦ ENNReal.ofReal (w j.val)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ weights j)]
      rw [Finset.sum_coe_sort, hsum, ENNReal.ofReal_one])
    refine ⟨α, fun s ↦ ?_⟩
    change (∑ j : V, ENNReal.ofReal (w j.val) * ENNReal.ofReal (j.val s)) = q s
    simp_rw [← ENNReal.ofReal_mul (weights _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (weights j) (nonneg j s)),
      ENNReal.ofReal_toReal (q.apply_ne_top s) |> Eq.symm]
    congr 1
    exact (Finset.sum_coe_sort V (fun y ↦ w y * y s)).trans (he s)

#print axioms pmf_row_catalog

section Tables

variable {A : Type} [Fintype A] (V : A → Type) [∀ a, Fintype (V a)]

/-- Independent choices at all action rows give a single distribution on finite tables. -/
def productTable (w : ∀ a, PMF (V a)) : PMF (∀ a, V a) := by
  classical
  exact PMF.ofFintype (fun t ↦ ∏ a, w a (t a)) (by
    rw [← Fintype.prod_sum]
    have h (a : A) : ∑ j, w a j = 1 := by simpa using (w a).tsum_coe
    simp only [h, Finset.prod_const_one])

open scoped Classical in
/-- In expectation, reading any chosen table entry uses exactly the
corresponding row distribution, irrespective of the other coordinates. -/
theorem productTable_expectation (w : ∀ a, PMF (V a)) (a₀ : A)
    (f : V a₀ → ℝ≥0∞) :
    (∑ t, productTable V w t * f (t a₀)) = ∑ j, w a₀ j * f j := by
  classical
  let factor (a : A) (j : V a) : ℝ≥0∞ :=
    if h : a = a₀ then f (h ▸ j) else 1
  have select (t : ∀ a, V a) : ∏ a, factor a (t a) = f (t a₀) := by
    rw [Fintype.prod_eq_single a₀]
    · simp [factor]
    · intro a ha
      simp [factor, ha]
  have oneRow (a : A) (ha : a ≠ a₀) : ∑ j, w a j * factor a j = 1 := by
    simpa [factor, ha] using (w a).tsum_coe
  calc
    _ = ∑ t : (∀ a, V a), ∏ a, (w a (t a) * factor a (t a)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.prod_mul_distrib, select t]
      rfl
    _ = ∏ a, ∑ j, w a j * factor a j := by rw [Fintype.prod_sum]
    _ = ∑ j, w a₀ j * factor a₀ j := Fintype.prod_eq_single a₀ oneRow
    _ = _ := by simp [factor]

#print axioms productTable_expectation

end Tables

section StateTables

open StochasticGame

/-- A catalog for one nominal row. Its finite labels are reused in table actions. -/
structure PMFCatalog (p : PMF S) (θ : ℝ≥0∞) where
  labels : Finset (S → ℝ)
  entry : labels → PMF S
  bounds : ∀ j t, (1 - θ) * p t ≤ entry j t ∧ entry j t ≤ (1 + θ) * p t
  realize : ∀ q : PMF S, (∀ t, (1 - θ) * p t ≤ q t ∧ q t ≤ (1 + θ) * p t) →
    ∃ w : PMF labels, ∀ t, ∑ j, w j * entry j t = q t

/-- Construct the catalog with exact mixture witnesses for every admissible row. -/
def choosePMFCatalog (p : PMF S) (θ : ℝ≥0∞) (hθ : θ ≤ 1) : PMFCatalog p θ :=
  Classical.choice (by
    obtain ⟨V, entry, bounds, realize⟩ := pmf_row_catalog p θ hθ
    exact ⟨⟨V, entry, bounds, realize⟩⟩)

variable {A : Type} [Fintype A]

omit [Fintype S] in
open scoped Classical in
/-- The action choosing an entire table can be randomized before the physical
joint action. Each possible row has the intended conditional distribution. -/
theorem mixed_table (p : A → PMF S) (θ : ℝ≥0∞)
    (catalog : ∀ a, PMFCatalog (p a) θ) (q : A → PMF S)
    (hq : ∀ a t, (1 - θ) * p a t ≤ q a t ∧ q a t ≤ (1 + θ) * p a t) :
    ∃ w : PMF (∀ a, (catalog a).labels),
      ∀ a t, ∑ f, w f * (catalog a).entry (f a) t = q a t := by
  classical
  let types : A → Type := fun a ↦ (catalog a).labels
  have witness (a : A) : ∃ w : PMF (types a),
      ∀ t, ∑ j, w j * (catalog a).entry j t = q a t :=
    (catalog a).realize (q a) (hq a)
  let w : ∀ a, PMF (types a) := fun a ↦ Classical.choose (witness a)
  have h (a : A) := Classical.choose_spec (witness a)
  refine ⟨productTable types w, fun a t ↦ ?_⟩
  exact (productTable_expectation types w a (fun j ↦ (catalog a).entry j t)).trans (h a t)

#print axioms mixed_table

end StateTables

end

end DeterministicGame
