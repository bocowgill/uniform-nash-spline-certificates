module

public import DeterministicGame.RegionalMenus
public import DeterministicGame.TableFloorStep

/-! # The augmented minmax floor on regional menu options -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S} {θ : ℝ≥0∞}

private theorem sum_ofReal_eq_one {A : Type} [Fintype A] {f : A → ℝ}
    (hn : ∀ a, 0 ≤ f a) (hs : ∑ a, f a = 1) :
    ∑ a, ENNReal.ofReal (f a) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hn a), hs, ENNReal.ofReal_one]

private theorem ENNReal_ofReal_relative_lower (hθ : θ < 1) (x : ℝ≥0∞) (hx : x ≠ ∞) :
    ENNReal.ofReal ((1 - θ.toReal) * x.toReal) = (1 - θ) * x := by
  have h : (1-θ).toReal = 1 - θ.toReal := by
    rw [ENNReal.toReal_sub_of_le hθ.le ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [← h, ← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hx)]

private theorem ENNReal_ofReal_relative_upper (hθ : θ < 1) (x : ℝ≥0∞) (hx : x ≠ ∞) :
    ENNReal.ofReal ((1 + θ.toReal) * x.toReal) = (1 + θ) * x := by
  have hθ' : θ ≠ ∞ := (hθ.trans ENNReal.one_lt_top).ne
  have h : (1+θ).toReal = 1 + θ.toReal := by
    rw [ENNReal.toReal_add ENNReal.one_ne_top hθ', ENNReal.toReal_one]
  rw [← h, ← ENNReal.toReal_mul,
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hθ'⟩) hx)]

omit [Fintype I] in
private theorem recordMode_realizes {s : S} (hθ : θ < 1) (w : LocalMode G s)
    (hw : w ∈ admissibleModes G s θ.toReal) :
    ∃ (Q : RelativeRows G θ) (σ : G.Profile), recordMode Q σ (Game.History.initial s) = w := by
  classical
  let k := Game.History.initial (G := G) s
  let v (t : S) : LocalMode G t :=
    if e : s = t then e ▸ w else
      (weightOfProduct G t (fun i ↦ PMF.pure (Classical.choice (G.actionNonempty i t))),
        fun a u ↦ (G.transition t a u).toReal)
  have hv (t : S) : v t ∈ admissibleModes G t θ.toReal := by
    by_cases he : s = t
    · subst t
      simpa only [v, dite_eq_left rfl] using hw
    · simp only [v, dite_eq_right he]
      refine ⟨?_, fun a _ ↦ ⟨fun u ↦ ?_, ?_⟩⟩
      · exact weightOfProduct_legal G t
          (fun i ↦ PMF.pure (Classical.choice (G.actionNonempty i t)))
      · have hnonneg := ENNReal.toReal_nonneg (a := G.transition t a u)
        have hr := ENNReal.toReal_nonneg (a := θ)
        constructor <;> nlinarith
      · rw [← ENNReal.toReal_sum (fun u _ ↦ (G.transition t a).apply_ne_top u)]
        simpa only [tsum_fintype, ENNReal.toReal_one] using
          congrArg ENNReal.toReal (G.transition t a).tsum_coe
  have hw_nonneg (t : S) (a : G.JointAction t) (u : S) : 0 ≤ (v t).2 a u :=
    (mul_nonneg (sub_nonneg.mpr (admissible_tolerance_le_one hθ)) ENNReal.toReal_nonneg).trans
      (((hv t).2 a (Set.mem_univ a)).1 u).1
  let rows : RelativeRows G θ :=
    { row := fun h a ↦ PMF.ofFintype (fun u ↦ ENNReal.ofReal ((v h.current).2 a u))
        (sum_ofReal_eq_one (hw_nonneg h.current a) ((hv h.current).2 a (Set.mem_univ a)).2)
      lower := fun h a u ↦ by
        rw [PMF.ofFintype_apply, ← ENNReal_ofReal_relative_lower hθ _ ((G.transition h.current a).apply_ne_top u)]
        exact ENNReal.ofReal_le_ofReal (((hv h.current).2 a (Set.mem_univ a)).1 u).1
      upper := fun h a u ↦ by
        rw [PMF.ofFintype_apply, ← ENNReal_ofReal_relative_upper hθ _ ((G.transition h.current a).apply_ne_top u)]
        exact ENNReal.ofReal_le_ofReal (((hv h.current).2 a (Set.mem_univ a)).1 u).2 }
  let σ : G.Profile := fun i h ↦ PMF.ofFintype (fun a ↦ ENNReal.ofReal ((v h.current).1 ⟨i,a⟩))
    (sum_ofReal_eq_one (fun a ↦ (hv h.current).1.1 ⟨i,a⟩) ((hv h.current).1.2 i))
  refine ⟨rows, σ, ?_⟩
  have he : v k.current = w := by simp [k, v]
  rw [← he]
  apply Prod.ext
  · funext x
    change (σ x.1 k x.2).toReal = (v k.current).1 x
    rw [show σ x.1 k x.2 = ENNReal.ofReal ((v k.current).1 x) from rfl]
    exact ENNReal.toReal_ofReal ((hv k.current).1.1 x)
  · funext a u
    change (rows.row k a u).toReal = (v k.current).2 a u
    rw [show rows.row k a u = ENNReal.ofReal ((v k.current).2 a u) from rfl]
    exact ENNReal.toReal_ofReal (hw_nonneg k.current a u)

open scoped Classical in
theorem mode_floor_comparison {s : S} (hθ : θ < 1)
    (w : LocalMode G s) (hw : w ∈ admissibleModes G s θ.toReal)
    (m : I → S → ℝ) (i : I)
    (limit : Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i))) :
    ∃ b : G.Action i s, m i s ≤ cap G w m i b := by
  classical
  obtain ⟨Q, σ, he⟩ := recordMode_realizes hθ w hw
  obtain ⟨b, hb⟩ := table_floor_step G θ hθ.le hθ Q σ (m i) i (Game.History.initial s) limit
  refine ⟨b, ?_⟩
  rw [← he]
  exact hb

open scoped Classical in
theorem represented_floor_le_cap (hθ : θ < 1) (M : ℝ) (C : Finset S) (m : I → S → ℝ)
    (limits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (z : (I → ℝ) × (I → ℝ)) (hz : z ∈ represented G θ.toReal M C m)
    (s : S) (hs : s ∈ C) (i : I) : m i s ≤ z.2 i := by
  classical
  have hc : ∃ w : LocalMode G s, w ∈ admissibleModes G s θ.toReal ∧
      ∀ b, cap G w m i b ≤ z.2 i := by
    by_cases h : (C \ {s}).Nonempty
    · obtain ⟨t, ht, w, hw, _, _, hcap⟩ := hz.2.2 {s} (Finset.singleton_nonempty _) h
        (Finset.singleton_subset_iff.2 hs)
      obtain rfl := Finset.mem_singleton.1 ht
      exact ⟨w, hw, hcap i⟩
    · have he : C = {s} := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.not_nonempty_iff_eq_empty.1 h))
        (Finset.singleton_subset_iff.2 hs)
      obtain ⟨J,hJ,p,t,w,_,hp,hm,_,_⟩ := hz.2.1
      let _ : Fintype J := hJ
      have hJne : Nonempty J := by
        by_contra hn
        have _ : IsEmpty J := not_nonempty_iff.mp hn
        simp at hp
      obtain ⟨j⟩ := hJne
      have ht : t j = s := Finset.mem_singleton.1 (he ▸ (hm j).2.1)
      cases ht
      exact ⟨w j, (hm j).1, (hm j).2.2.2 i⟩
  obtain ⟨w, hw, hcap⟩ := hc
  obtain ⟨b, hb⟩ := mode_floor_comparison hθ w hw m i (limits i)
  exact hb.trans (hcap b)

theorem regionalMenu_floor_le_cap (hθ : θ < 1) (M : ℝ) (C : Finset S) (m : I → S → ℝ)
    (limits : ∀ i, Tendsto (discountSample (tableGame G θ hθ.le) (some i)) atTop (𝓝 (m i)))
    (z : (I → ℝ) × (I → ℝ)) (hz : z ∈ regionalMenu G θ.toReal M C m)
    (s : S) (hs : s ∈ C) (i : I) : m i s ≤ z.2 i := by
  let R : Set ((I → ℝ) × (I → ℝ)) := {w | m i s ≤ w.2 i}
  have hR : IsClosed R :=
    isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
  exact closure_minimal (fun w hw ↦ represented_floor_le_cap hθ M C m limits w hw s hs i) hR hz

#print axioms mode_floor_comparison
#print axioms regionalMenu_floor_le_cap

end

end DeterministicGame.RegionalOccupation
