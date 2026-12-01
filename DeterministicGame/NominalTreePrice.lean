module

public import DeterministicGame.RegionalCertificates

/-! # The Bellman lower price of a finite nominal tree -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- The finite successor index includes null outcomes. Their contributions
vanish, and they can always be assigned a timeout continuation. -/
abbrev TreeOutcome (s : S) := G.JointAction s × S

/-- Expectation over the original joint action and state transition. -/
def nominalTreeMean (s : S) (σ : G.Profile) (f : TreeOutcome G s → ℝ) : ℝ :=
  ∑ a : G.JointAction s, (G.jointPMF σ (Game.History.initial s) a).toReal *
    ∑ t, (G.transition s a t).toReal * f (a, t)

/-- The maximum pure-override expectation of the assigned continuation. -/
def nominalTreeCeiling (s : S) (σ : G.Profile) (f : TreeOutcome G s → ℝ) (i : I) : ℝ :=
  oneStepUpper G i s (fun j ↦ σ j (Game.History.initial s))
    (fun a ↦ ∑ t, (G.transition s a t).toReal * f (a, t))

theorem nominalTreeMean_le_ceiling (s : S) (σ : G.Profile) (f : TreeOutcome G s → ℝ) (i : I) :
    nominalTreeMean G s σ f ≤ nominalTreeCeiling G s σ f i := by
  classical
  let h := Game.History.initial (G := G) s
  let g := fun a : G.JointAction s ↦ ∑ t, (G.transition s a t).toReal * f (a, t)
  have hs := responseScore_eq σ i (σ i) h g
  rw [show G.revise σ i (σ i) = σ from Function.update_eq_self i σ] at hs
  change (∑ a, (G.jointPMF σ h a).toReal * g a) = _ at hs
  change (∑ a, (G.jointPMF σ h a).toReal * g a) ≤ _
  rw [hs]
  have hm : ∑ b, (σ i h b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (σ i h).apply_ne_top b)]
    have he : ∑ b, σ i h b = 1 := by
      simpa only [tsum_fintype] using (σ i h).tsum_coe
    rw [he, ENNReal.toReal_one]
  calc
    _ ≤ ∑ b, (σ i h b).toReal * nominalTreeCeiling G s σ f i := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left
        (le_ciSup (Set.finite_range (statePure G i s (fun j ↦ σ j h) g)).bddAbove b)
        ENNReal.toReal_nonneg
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

theorem nominalTreeMean_mono (s : S) (σ : G.Profile) {f g : TreeOutcome G s → ℝ}
    (h : ∀ e, f e ≤ g e) : nominalTreeMean G s σ f ≤ nominalTreeMean G s σ g :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (h _) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

private theorem nominalTreeMean_const_add (s : S) (σ : G.Profile) (f : TreeOutcome G s → ℝ) (e : ℝ) :
    nominalTreeMean G s σ (fun a ↦ f a + e) = nominalTreeMean G s σ f + e := by
  classical
  have mass {A : Type} [Fintype A] (p : PMF A) : ∑ a, (p a).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
    have h : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [h, ENNReal.toReal_one]
  have hout : ∑ a : G.JointAction s, (G.jointPMF σ (Game.History.initial s) a).toReal = 1 :=
    mass (G.jointPMF σ (Game.History.initial s))
  simp only [nominalTreeMean, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, mass, hout, one_mul]

private theorem nominalTreeCeiling_const_add (s : S) (σ : G.Profile)
    (f : TreeOutcome G s → ℝ) (i : I) (e : ℝ) :
    nominalTreeCeiling G s σ (fun a ↦ f a + e) i =
      nominalTreeCeiling G s σ f i + e := by
  have inner (a : G.JointAction s) :
      (∑ t, (G.transition s a t).toReal * (f (a, t) + e)) =
        (∑ t, (G.transition s a t).toReal * f (a, t)) + e := by
    have mass : ∑ t, (G.transition s a t).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
      have ht : ∑ t, G.transition s a t = 1 := by
        simpa only [tsum_fintype] using (G.transition s a).tsum_coe
      rw [ht, ENNReal.toReal_one]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mass, one_mul]
  simp only [nominalTreeCeiling, inner]
  exact oneStepUpper_add_const G i s _ _ e

/-- A finite nominal stopping tree, evaluated by its running and terminal
charges. Prices range over the upper orthants so they can be translated by
a common vector without an artificial upper boundary. -/
inductive NominalTreeCost (M : ℝ) (m : I → S → ℝ) :
    S → (I → ℝ) → ℝ → Prop
  | timeout {s w} (hw : ∀ i, m i s ≤ w i) :
    NominalTreeCost M m s w (1 + ∑ i, (w i - m i s))
  | good {s w} {C : Finset S} {z : (I → ℝ) × (I → ℝ)}
      (hs : s ∈ C) (hz : z ∈ regionalMenu G 0 M C m)
      (hw : ∀ i, m i s ≤ w i) (cap : ∀ i, z.2 i ≤ w i) :
    NominalTreeCost M m s w (∑ i, (w i - z.1 i))
  | branch {s w} (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ)
      (v : TreeOutcome G s → ℝ) (hw : ∀ i, m i s ≤ w i)
      (cap : ∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i)
      (child : ∀ a, NominalTreeCost M m a.2 (Z a) (v a)) :
    NominalTreeCost M m s w
      ((∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) + nominalTreeMean G s σ v)

theorem NominalTreeCost.nonneg {M : ℝ} {m : I → S → ℝ} {s w v}
    (h : NominalTreeCost G M m s w v) : 0 ≤ v := by
  induction h with
  | timeout hw =>
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hw i))
  | good _ hz _ cap =>
    exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
      (((regionalMenu_subset_orderedBox _ _ _ _ hz i).2.1).trans (cap i))
  | @branch s w σ Z v _ cap _ ih =>
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
        ((nominalTreeMean_le_ceiling G _ σ (fun a ↦ Z a i) i).trans (cap i))
    · have h0 : nominalTreeMean G s σ (fun _ ↦ 0) = 0 := by
        simp only [nominalTreeMean, mul_zero, Finset.sum_const_zero]
      rw [← h0]
      exact nominalTreeMean_mono G _ σ ih

/-- The infimum of the charges attainable by finite nominal trees. -/
def nominalTreePrice (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : ℝ :=
  sInf {v | NominalTreeCost G M m s w v}

private theorem nominalCosts_bdd (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ) :
    BddBelow {v | NominalTreeCost G M m s w v} :=
  ⟨0, fun _ hv ↦ NominalTreeCost.nonneg G hv⟩

theorem nominalTreePrice_le_cost {M : ℝ} {m : I → S → ℝ} {s w v}
    (h : NominalTreeCost G M m s w v) : nominalTreePrice G M m s w ≤ v :=
  csInf_le (nominalCosts_bdd G M m s w) h

/-- Concatenate finite child approximants. The loss is paid once, regardless
of the depths of the chosen child trees. -/
theorem nominalTreePrice_step (M : ℝ) (m : I → S → ℝ) (s : S) (w : I → ℝ)
    (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ)
    (hw : ∀ i, m i s ≤ w i) (hZ : ∀ a i, m i a.2 ≤ Z a i)
    (cap : ∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) :
    nominalTreePrice G M m s w ≤
      (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ nominalTreePrice G M m a.2 (Z a)) := by
  apply le_of_forall_pos_le_add
  intro e he
  have approx (a : TreeOutcome G s) :
      ∃ v, NominalTreeCost G M m a.2 (Z a) v ∧
        v < nominalTreePrice G M m a.2 (Z a) + e := by
    have nonempty : {v | NominalTreeCost G M m a.2 (Z a) v}.Nonempty :=
      ⟨_, NominalTreeCost.timeout (hZ a)⟩
    exact exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right _ he)
  choose v hv hve using approx
  have hb := nominalTreePrice_le_cost G (NominalTreeCost.branch σ Z v hw cap hv)
  have hmean := nominalTreeMean_mono G s σ (fun a ↦ (hve a).le)
  rw [nominalTreeMean_const_add] at hmean
  linarith only [hb, hmean]

/-- Common upward translations commute with all pure-override comparisons.
After subtracting the total shift, the translated price retains all three
nominal inequalities. -/
theorem translated_nominalTreePrice (M : ℝ) (m : I → S → ℝ) (y : I → ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    let U (s : S) (w : I → ℝ) := nominalTreePrice G M m s (w + y) - ∑ i, y i
    (∀ s w, (∀ i, m i s ≤ w i) → U s w ≤ 1 + ∑ i, (w i - m i s)) ∧
    (∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 M C m, ∀ w,
      (∀ i, m i s ≤ w i) → (∀ i, z.2 i ≤ w i) → U s w ≤ ∑ i, (w i - z.1 i)) ∧
    (∀ s w (σ : G.Profile) (Z : TreeOutcome G s → I → ℝ),
      (∀ i, m i s ≤ w i) → (∀ a i, m i a.2 ≤ Z a i) →
      (∀ i, nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i) →
      U s w ≤ (∑ i, (w i - nominalTreeMean G s σ (fun a ↦ Z a i))) +
        nominalTreeMean G s σ (fun a ↦ U a.2 (Z a))) := by
  intro U
  have enlarge {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : ∀ i, f i ≤ (g + y) i :=
    fun i ↦ (h i).trans (le_add_of_nonneg_right (hy i))
  have move_sum (w f : I → ℝ) :
      (∑ i, ((w + y) i - f i)) = (∑ i, (w i - f i)) + ∑ i, y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ by simp only [Pi.add_apply]; ring)
  refine ⟨?_, ?_, ?_⟩
  · intro s w hw
    have h := nominalTreePrice_le_cost G
      (M := M) (NominalTreeCost.timeout (s := s) (enlarge hw))
    rw [move_sum] at h
    dsimp only [U]
    linarith only [h]
  · intro s C hs z hz w hw cap
    have h := nominalTreePrice_le_cost G
      (NominalTreeCost.good hs hz (enlarge hw) (enlarge cap))
    rw [move_sum] at h
    dsimp only [U]
    linarith only [h]
  · intro s w σ Z hw hZ cap
    have lifted (i : I) : nominalTreeCeiling G s σ (fun a ↦ (Z a + y) i) i ≤ (w + y) i := by
      simp only [Pi.add_apply, nominalTreeCeiling_const_add]
      exact add_le_add_left (cap i) _
    have h := nominalTreePrice_step G M m s (w + y) σ (fun a ↦ Z a + y)
      (enlarge hw) (fun a ↦ enlarge (hZ a)) lifted
    simp only [Pi.add_apply, nominalTreeMean_const_add, add_sub_add_right_eq_sub] at h
    have hU : nominalTreeMean G s σ (fun a ↦ U a.2 (Z a)) =
        nominalTreeMean G s σ (fun a ↦ nominalTreePrice G M m a.2 (Z a + y)) - ∑ i, y i := by
      simpa only [U, sub_eq_add_neg] using nominalTreeMean_const_add G s σ
        (fun a ↦ nominalTreePrice G M m a.2 (Z a + y)) (-(∑ i, y i))
    rw [hU]
    dsimp only [U]
    linarith only [h]

#print axioms nominalTreePrice_step
#print axioms translated_nominalTreePrice

end

end DeterministicGame.RegionalOccupation
