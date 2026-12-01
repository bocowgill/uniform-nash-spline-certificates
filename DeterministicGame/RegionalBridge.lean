module

public import DeterministicGame.CellOccupation

/-! # Closing a recurrent cut bridge by enlarging an independent support -/

@[expose] public section

open StochasticGame MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}
variable {s : S}

local instance (t : S) : Fintype (G.JointAction t) := by
  classical
  infer_instance

def rowMass (w : LocalMode G s) (a : G.JointAction s) (B : Finset S) : ℝ :=
  ∑ t ∈ B, w.2 a t

def nominalMass (a : G.JointAction s) (B : Finset S) : ℝ :=
  ∑ t ∈ B, (G.transition s a t).toReal

omit [Fintype I] [Fintype S] in
theorem nominalMass_nonneg (a : G.JointAction s) (B : Finset S) :
    0 ≤ nominalMass a B := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

omit [Fintype I] in
theorem rowMass_bounds {r : ℝ} {w : LocalMode G s} (hw : w ∈ admissibleModes G s r)
    (a : G.JointAction s) (B : Finset S) :
    (1-r) * nominalMass a B ≤ rowMass w a B ∧
      rowMass w a B ≤ (1+r) * nominalMass a B := by
  unfold nominalMass rowMass
  simp only [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun t _ ↦ ((hw.2 a (Set.mem_univ a)).1 t).1,
    Finset.sum_le_sum fun t _ ↦ ((hw.2 a (Set.mem_univ a)).1 t).2⟩

omit [Fintype I] in
theorem rowMass_nonneg {r : ℝ} (hr : r ≤ 1) {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) (a : G.JointAction s) (B : Finset S) :
    0 ≤ rowMass w a B :=
  (mul_nonneg (sub_nonneg.mpr hr) (nominalMass_nonneg a B)).trans (rowMass_bounds hw a B).1

theorem tupleWeight_nonneg {r : ℝ} {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) (a : G.JointAction s) :
    0 ≤ tupleWeight G w a := by
  have hp : LegalWeight G s w.1 := hw.1
  exact Finset.prod_nonneg fun i _ ↦ hp.1 ⟨i,a i⟩

omit [Fintype I] in
theorem weight_le_one {r : ℝ} {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) (i : I) (b : G.Action i s) :
    w.1 ⟨i,b⟩ ≤ 1 := by
  have hp : LegalWeight G s w.1 := hw.1
  exact (Finset.single_le_sum (f := fun a ↦ w.1 ⟨i,a⟩) (fun a _ ↦ hp.1 ⟨i,a⟩)
    (Finset.mem_univ b)).trans_eq (hp.2 i)

open scoped Classical in
theorem leakage_eq_sum (w : LocalMode G s) (C : Finset S) :
    leakage G w C = ∑ a, tupleWeight G w a * rowMass w a (Finset.univ \ C) := by
  classical
  unfold leakage successor rowMass
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

open scoped Classical in
/-- An almost closed sequence with appreciable weight on the same crossing
tuple closes the rectangle spanned by that tuple and the limiting supports. -/
theorem support_rectangle_closed (r : ℝ) (hr : r < 1) (C : Finset S)
    (w : ℕ → LocalMode G s) (v : LocalMode G s)
    (hw : ∀ n, w n ∈ admissibleModes G s r) (hv : Tendsto w atTop (𝓝 v))
    (a : G.JointAction s) (wa : ∀ n, 0 < tupleWeight G (w n) a)
    (ratio : Tendsto (fun n ↦ leakage G (w n) C / tupleWeight G (w n) a) atTop (𝓝 0))
    (b : G.JointAction s) (hb : ∀ i, b i = a i ∨ 0 < v.1 ⟨i,b i⟩) :
    nominalMass b (Finset.univ \ C) = 0 := by
  classical
  let c (i : I) : ℝ := if b i = a i then 1 else v.1 ⟨i,b i⟩ / 2
  have hc (i : I) : 0 < c i := by
    by_cases he : b i = a i
    · simp [c, he]
    · simpa [c, he] using half_pos ((hb i).resolve_left he)
  have hcoord (i : I) : ∀ᶠ n in atTop, c i * (w n).1 ⟨i,a i⟩ ≤ (w n).1 ⟨i,b i⟩ := by
    by_cases he : b i = a i
    · simp [c, he]
    · have hl : Tendsto (fun n ↦ (w n).1 ⟨i,b i⟩) atTop (𝓝 (v.1 ⟨i,b i⟩)) :=
        ((continuous_apply _).comp continuous_fst).continuousAt.tendsto.comp hv
      have hh := hl.eventually_const_lt (half_lt_self ((hb i).resolve_left he))
      exact hh.mono (fun n hn ↦ (mul_le_of_le_one_right (hc i).le
        (weight_le_one (hw n) i (a i))).trans (by simpa [c, he] using hn.le))
  let B : Finset S := Finset.univ \ C
  let k : ℝ := (∏ i, c i) * (1-r)
  have hk : 0 < k := mul_pos (Finset.prod_pos fun i _ ↦ hc i) (sub_pos.mpr hr)
  have hlow : ∀ᶠ n in atTop, nominalMass b B * k ≤
      leakage G (w n) C / tupleWeight G (w n) a := by
    filter_upwards [eventually_all.mpr hcoord] with n hn
    apply (le_div_iff₀ (wa n)).2
    have hp : (∏ i, c i) * tupleWeight G (w n) a ≤ tupleWeight G (w n) b := by
      unfold tupleWeight
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hc i).le ((hw n).1.1 ⟨i,a i⟩)) (fun i _ ↦ hn i)
    have hq := (rowMass_bounds (hw n) b B).1
    calc
      _ = ((∏ i, c i) * tupleWeight G (w n) a) * ((1-r) * nominalMass b B) := by
        unfold k
        ring
      _ ≤ tupleWeight G (w n) b * rowMass (w n) b B :=
        mul_le_mul hp hq (mul_nonneg (sub_nonneg.mpr hr.le) (nominalMass_nonneg b B))
          (tupleWeight_nonneg (hw n) b)
      _ ≤ leakage G (w n) C := by
        rw [leakage_eq_sum]
        exact Finset.single_le_sum (f := fun z ↦ tupleWeight G (w n) z * rowMass (w n) z B)
          (fun z _ ↦ mul_nonneg (tupleWeight_nonneg (hw n) z) (rowMass_nonneg hr.le (hw n) z B))
          (Finset.mem_univ b)
  have hz := ge_of_tendsto ratio hlow
  exact (nonpos_of_mul_nonpos_left hz hk).antisymm (nominalMass_nonneg b B)

#print axioms support_rectangle_closed

open scoped Classical in
def mixIntoMode (v : LocalMode G s) (a : G.JointAction s) (l : ℝ) : LocalMode G s :=
  (fun b ↦ (1-l) * v.1 b + l * (if a b.1 = b.2 then 1 else 0), v.2)

omit [Fintype I] in
theorem mixIntoMode_admissible {r : ℝ} {v : LocalMode G s}
    (hv : v ∈ admissibleModes G s r) (a : G.JointAction s) (l : ℝ)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) : mixIntoMode v a l ∈ admissibleModes G s r := by
  classical
  have hlegal : LegalWeight G s v.1 := hv.1
  refine ⟨⟨fun b ↦ ?_, fun i ↦ ?_⟩, hv.2⟩
  · unfold mixIntoMode
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl₁) (hlegal.1 b))
      (mul_nonneg hl₀ (by split <;> positivity))
  · change (∑ b : G.Action i s, ((1-l) * v.1 ⟨i,b⟩ +
      l * (if a i = b then 1 else 0))) = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hlegal.2 i, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one]
    ring

omit [Fintype I] [Fintype S] in
theorem continuous_mixIntoMode (v : LocalMode G s) (a : G.JointAction s) :
    Continuous (mixIntoMode v a) := by
  classical
  apply Continuous.prodMk _ continuous_const
  apply continuous_pi
  intro b
  exact (continuous_const.sub continuous_id |>.mul continuous_const).add
    (continuous_id.mul continuous_const)

omit [Fintype I] [Fintype S] in
theorem mixIntoMode_zero (v : LocalMode G s) (a : G.JointAction s) : mixIntoMode v a 0 = v := by
  simp [mixIntoMode]

open scoped Classical in
theorem continuous_cap (m : I → S → ℝ) (i : I) (b : G.Action i s) :
    Continuous (fun v : LocalMode G s ↦ cap G v m i b) := by
  classical
  unfold cap
  exact continuous_finsetSum _ fun a _ ↦
    (continuous_finsetProd (Finset.univ.erase i) (fun j _ ↦
      (continuous_apply (⟨j, a j⟩ : WeightIndex G s)).comp continuous_fst)).mul
      (continuous_finsetSum _ fun t _ ↦
        by
          have h : Continuous (fun v : LocalMode G s ↦ v.2 a t) :=
            (continuous_apply t).comp ((continuous_apply a).comp continuous_snd)
          exact h.mul continuous_const)

open scoped Classical in
theorem mixIntoMode_closed_crossing {r : ℝ} (hr : r < 1)
    (C B : Finset S) {v : LocalMode G s} (hv : v ∈ admissibleModes G s r)
    (a : G.JointAction s) (cross : 0 < nominalMass a B)
    (rect : ∀ b : G.JointAction s, (∀ i, b i = a i ∨ 0 < v.1 ⟨i,b i⟩) →
      nominalMass b (Finset.univ \ C) = 0) (l : ℝ) (hl : 0 < l) (hl₁ : l ≤ 1) :
    let w := mixIntoMode v a l
    leakage G w C = 0 ∧ 0 < ∑ t ∈ B, successor G w t := by
  classical
  intro w
  have hw : w ∈ admissibleModes G s r := mixIntoMode_admissible hv a l hl.le hl₁
  have hw' : LegalWeight G s w.1 := hw.1
  have hv' : LegalWeight G s v.1 := hv.1
  constructor
  · rw [leakage_eq_sum]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : tupleWeight G w b = 0
    · rw [hb, zero_mul]
    · have hcoords (i : I) : w.1 ⟨i,b i⟩ ≠ 0 := by
        exact fun he ↦ hb (Finset.prod_eq_zero (Finset.mem_univ i) he)
      have hs (i : I) : b i = a i ∨ 0 < v.1 ⟨i,b i⟩ := by
        by_cases hh : b i = a i
        · exact Or.inl hh
        · right
          refine lt_of_le_of_ne (hv'.1 _) (fun he ↦ hcoords i ?_)
          simp [w, mixIntoMode, Ne.symm hh, ← he]
      have hrow := (rowMass_bounds hw b (Finset.univ \ C)).2
      rw [rect b hs, mul_zero] at hrow
      rw [hrow.antisymm (rowMass_nonneg hr.le hw b _), mul_zero]
  · have ha : 0 < tupleWeight G w a := by
      apply Finset.prod_pos
      intro i _
      have hu := mul_nonneg (sub_nonneg.mpr hl₁) (hv'.1 ⟨i,a i⟩)
      change 0 < (1-l) * v.1 ⟨i,a i⟩ + l * (if a i = a i then 1 else 0)
      simp only [ite_true, mul_one]
      linarith only [hu, hl]
    have hrow : 0 < rowMass w a B :=
      (mul_pos (sub_pos.mpr hr) cross).trans_le (rowMass_bounds hw a B).1
    have hsum : (∑ t ∈ B, successor G w t) =
        ∑ b, tupleWeight G w b * rowMass w b B := by
      unfold successor rowMass
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    exact (mul_pos ha hrow).trans_le (Finset.single_le_sum
      (f := fun b ↦ tupleWeight G w b * rowMass w b B)
      (fun b _ ↦ mul_nonneg (tupleWeight_nonneg hw b) (rowMass_nonneg hr.le hw b B))
      (Finset.mem_univ a))

#print axioms mixIntoMode_closed_crossing


open scoped Classical in
/-- A recurrent cut yields an exactly closed local crossing with arbitrarily small cap slack. -/
theorem exists_closed_crossing_of_sequence {r : ℝ} (hr : r < 1) (C B : Finset S)
    (m : I → S → ℝ) (d : I → ℝ) (a : G.JointAction s) (cross : 0 < nominalMass a B)
    (w : ℕ → LocalMode G s) (hw : ∀ n, w n ∈ admissibleModes G s r)
    (wa : ∀ n, 0 < tupleWeight G (w n) a)
    (ratio : Tendsto (fun n ↦ leakage G (w n) C / tupleWeight G (w n) a) atTop (𝓝 0))
    (price : ℕ → I → ℝ) (limit : I → ℝ)
    (hprice : ∀ i, Tendsto (fun n ↦ price n i) atTop (𝓝 (limit i)))
    (hlimit : ∀ i, limit i ≤ d i)
    (hcap : ∀ n i b, cap G (w n) m i b ≤ price n i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ admissibleModes G s r, leakage G v C = 0 ∧
      0 < ∑ t ∈ B, successor G v t ∧ ∀ i b, cap G v m i b ≤ d i + ε := by
  classical
  obtain ⟨v, hv, φ, hφ, hconv⟩ := (isCompact_admissibleModes G s r).isSeqCompact hw
  have rect (b : G.JointAction s) (hb : ∀ i, b i = a i ∨ 0 < v.1 ⟨i,b i⟩) :
      nominalMass b (Finset.univ \ C) = 0 :=
    support_rectangle_closed r hr C (w ∘ φ) v (fun n ↦ hw (φ n)) hconv a
      (fun n ↦ wa (φ n)) (ratio.comp hφ.tendsto_atTop) b hb
  have hvCap (i : I) (b : G.Action i s) : cap G v m i b ≤ d i :=
    (le_of_tendsto_of_tendsto'
      ((continuous_cap m i b).continuousAt.tendsto.comp hconv)
      ((hprice i).comp hφ.tendsto_atTop)
      (fun n ↦ hcap (φ n) i b)).trans (hlimit i)
  let l (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hl : Tendsto l atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ltcap (i : I) (b : G.Action i s) : ∀ᶠ n in atTop,
      cap G (mixIntoMode v a (l n)) m i b ≤ d i + ε := by
    have hc := ((continuous_cap m i b).comp (continuous_mixIntoMode v a)).continuousAt.tendsto.comp hl
    have hlε : cap G (mixIntoMode v a 0) m i b < d i + ε := by
      rw [mixIntoMode_zero]
      exact (hvCap i b).trans_lt (lt_add_of_pos_right _ hε)
    exact (hc.eventually_lt_const hlε).mono (fun _ hn ↦ hn.le)
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i ↦ eventually_all.2 (ltcap i)).exists
  have hlpos : 0 < l n := by dsimp [l]; positivity
  have hle : l n ≤ 1 := by
    dsimp [l]
    apply (div_le_one (by positivity)).2
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have hc := mixIntoMode_closed_crossing hr C B hv a cross rect (l n) hlpos hle
  exact ⟨_, mixIntoMode_admissible hv a (l n) hlpos.le hle, hc.1, hc.2, hn⟩

#print axioms exists_closed_crossing_of_sequence


open scoped Classical in
omit [Fintype S] in
theorem successorMass_eq_sum (w : LocalMode G s) (B : Finset S) :
    (∑ t ∈ B, successor G w t) = ∑ a, tupleWeight G w a * rowMass w a B := by
  unfold successor rowMass
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype I] in
private theorem rowMass_le_one {r : ℝ} (hr : r ≤ 1) {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) (a : G.JointAction s) (B : Finset S) :
    rowMass w a B ≤ 1 := by
  have hq (t : S) : 0 ≤ w.2 a t :=
    (mul_nonneg (sub_nonneg.mpr hr) ENNReal.toReal_nonneg).trans
      ((hw.2 a (Set.mem_univ a)).1 t).1
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun t _ _ ↦ hq t)).trans_eq (hw.2 a (Set.mem_univ a)).2

open scoped Classical in
theorem exists_crossing_tuple {r : ℝ} (hr : r ≤ 1) (hplus : 0 ≤ 1+r)
    {w : LocalMode G s} (hw : w ∈ admissibleModes G s r) (B : Finset S)
    (cross : 0 < ∑ t ∈ B, successor G w t) :
    ∃ a : G.JointAction s, 0 < tupleWeight G w a ∧ 0 < nominalMass a B ∧
      (∑ t ∈ B, successor G w t) ≤
        (Fintype.card (G.JointAction s) : ℝ) * tupleWeight G w a := by
  classical
  let f (a : G.JointAction s) := tupleWeight G w a * rowMass w a B
  have hsum : (∑ a, f a) = ∑ t ∈ B, successor G w t := (successorMass_eq_sum w B).symm
  have hn : (Finset.univ : Finset (G.JointAction s)).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.1 h
    rw [← hsum, he, Finset.sum_empty] at cross
    exact (lt_irrefl 0) cross
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image _ f hn
  have hpos : 0 < f a := by
    by_contra hn
    have hnone : ∑ b, f b ≤ 0 := Finset.sum_nonpos fun b hb ↦ (ha b hb).trans (le_of_not_gt hn)
    exact (not_lt_of_ge hnone) (by rwa [hsum])
  have hp : 0 < tupleWeight G w a := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn)
      (rowMass_nonneg hr hw a B))) hpos
  have hnom : 0 < nominalMass a B := by
    by_contra hn
    have hrow : rowMass w a B ≤ 0 := (rowMass_bounds hw a B).2.trans
      (mul_nonpos_of_nonneg_of_nonpos hplus (le_of_not_gt hn))
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hrow)) hpos
  refine ⟨a, hp, hnom, ?_⟩
  rw [← hsum]
  calc
    _ ≤ ∑ _ : G.JointAction s, f a := Finset.sum_le_sum ha
    _ = (Fintype.card (G.JointAction s) : ℝ) * f a := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (rowMass_le_one hr hw a B))
      (Nat.cast_nonneg _)

open scoped Classical in
omit [Fintype S] in
private theorem recordSuccessorMass_eq_hazard {θ : ℝ≥0∞} (Q : RelativeRows G θ)
    (σ : G.Profile) (A B : Finset S) (ω : ℕ → G.Turn) (n : ℕ)
    (hin : (ω n).1.current ∈ A) :
    (∑ t ∈ B, successor G (recordMode Q σ (ω n).1) t) = Q.stateCutHazard σ ω A B n := by
  classical
  rw [RelativeRows.stateCutHazard, ite_eq_left hin]
  simp only [successor, recordMode_tupleWeight]
  rfl

open scoped Classical in
theorem path_hasClosedCrossing {θ : ℝ≥0∞} (Q : RelativeRows G θ) (hθ : θ < 1)
    (σ : G.Profile) {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (ω : ℕ → G.Turn) (C A : Finset S) (hA : A ⊆ C)
    (d : I → ℝ) (reply : ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ L.reply (ω n).1 i) atTop (𝓝 c))
    (ratios : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop,
      0 < Q.stateCutHazard σ ω A (C \ A) n ∧ Q.stateCutHazard σ ω C (Finset.univ \ C) n /
        Q.stateCutHazard σ ω A (C \ A) n < ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ A, ∃ w : LocalMode G s, w ∈ admissibleModes G s θ.toReal ∧
      leakage G w C = 0 ∧ 0 < ∑ t ∈ C \ A, successor G w t ∧
      ∀ i b, cap G w m i b ≤ d i + ε := by
  classical
  let B := C \ A
  let δ (k : ℕ) := (1 : ℝ) / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  let Good (j : G.Stage) (k : ℕ) := j.1 ∈ A ∧ 0 < nominalMass j.2 B ∧
    ∃ n, k ≤ n ∧ ∃ w : LocalMode G j.1, w ∈ admissibleModes G j.1 θ.toReal ∧
      0 < tupleWeight G w j.2 ∧
      leakage G w C / tupleWeight G w j.2 ≤ (Fintype.card (G.JointAction j.1) : ℝ) * δ k ∧
      ∀ i b, cap G w m i b ≤ L.reply (ω n).1 i
  have goodAll (k : ℕ) : ∃ j, Good j k := by
    obtain ⟨n, hn, hcross, hratio⟩ := frequently_atTop.mp (ratios (δ k) (hδ k)) k
    have hins : (ω n).1.current ∈ A := by
      by_contra h
      simp [RelativeRows.stateCutHazard, h] at hcross
    let w := recordMode Q σ (ω n).1
    have hw := recordMode_admissible Q hθ σ (ω n).1
    have he := recordSuccessorMass_eq_hazard Q σ A B ω n hins
    obtain ⟨a, ha, hnom, hweight⟩ := exists_crossing_tuple (admissible_tolerance_le_one hθ)
      (by positivity) hw B (he ▸ hcross)
    refine ⟨⟨(ω n).1.current, a⟩, hins, hnom, n, hn, w, hw, ha, ?_,
      recordMode_cap_le_reply Q hθ σ L time m floor (ω n).1⟩
    rw [recordLeakage_eq_hazard Q σ C ω n (hA hins)]
    apply (div_le_iff₀ ha).2
    calc
      _ ≤ δ k * Q.stateCutHazard σ ω A B n := le_of_lt ((div_lt_iff₀ hcross).1 hratio)
      _ ≤ δ k * ((Fintype.card (G.JointAction (ω n).1.current) : ℝ) * tupleWeight G w a) :=
        mul_le_mul_of_nonneg_left (he ▸ hweight) (hδ k).le
      _ = _ := by ring
  let _ : Finite G.Stage := by infer_instance
  have hg : ∃ j, ∃ᶠ k in atTop, Good j k :=
    frequently_exists.1 (Eventually.of_forall goodAll).frequently
  obtain ⟨⟨s, a⟩, hfreq⟩ := hg
  obtain ⟨φ, hφ, hgood⟩ := extraction_of_frequently_atTop hfreq
  have hs := (hgood 0).1
  have hnom := (hgood 0).2.1
  choose n hn w hw wa wr wcap using fun k ↦ (hgood k).2.2
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn hφ.tendsto_atTop
  have hr : θ.toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_lt_toReal (ne_of_lt (hθ.trans ENNReal.one_lt_top)) ENNReal.one_ne_top |>.2 hθ
  have hz : Tendsto (fun k ↦ leakage G (w k) C / tupleWeight G (w k) a) atTop (𝓝 0) := by
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hupper : Tendsto (fun k ↦ (Fintype.card (G.JointAction s) : ℝ) * δ (φ k))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (hδlim.comp hφ.tendsto_atTop).const_mul (Fintype.card (G.JointAction s) : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper _ wr
    intro k
    exact div_nonneg (Finset.sum_nonneg fun t _ ↦
      mode_successor_nonneg s (w k) hr.le (hw k) t) (wa k).le
  choose c hc hconv using reply
  obtain ⟨v, hv, cl, cr, caps⟩ := exists_closed_crossing_of_sequence hr C B m d a hnom
    w hw wa hz (fun k i ↦ L.reply (ω (n k)).1 i) c
    (fun i ↦ (hconv i).comp ht) hc wcap ε hε
  exact ⟨s, hs, v, hv, cl, cr, caps⟩

#print axioms path_hasClosedCrossing


open scoped Classical in
/-- All proper internal cuts have a genuinely crossing, exactly closed mode,
with one common cap slack. -/
def HasClosedCrossings (G : Game I S) (r : ℝ) (C : Finset S) (m : I → S → ℝ)
    (d : I → ℝ) : Prop :=
  ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
    ∀ ε : ℝ, 0 < ε → ∃ s ∈ A, ∃ w : LocalMode G s, w ∈ admissibleModes G s r ∧
      leakage G w C = 0 ∧ 0 < ∑ t ∈ C \ A, successor G w t ∧
      ∀ i b, cap G w m i b ≤ d i + ε

open scoped Classical in
theorem cell_hasClosedCrossings {θ : ℝ≥0∞} (Q : RelativeRows G θ) (hθ : θ < 1)
    (σ : G.Profile) {H : ℕ → ℕ} (L : ContinuationLimits Q hθ σ H) (time : Tendsto H atTop atTop)
    (m : I → S → ℝ) (floor : ∀ h i, m i h.current ≤ L.reply h i)
    (h : G.History) (C : Finset S) (d : I → ℝ) (E : Set (ℕ → G.Turn))
    (cell : ∀ᵐ ω ∂(Q.lawFrom hθ h σ).restrict E, RelativeRows.recurrentStates ω = C ∧
      ∀ i, ∃ c ≤ d i, Tendsto (fun n ↦ L.reply (ω n).1 i) atTop (𝓝 c))
    (mass : Q.lawFrom hθ h σ E ≠ 0) :
    HasClosedCrossings G θ.toReal C m d := by
  classical
  let μ := Q.lawFrom hθ h σ
  have hne : μ.restrict E ≠ 0 := by
    intro he
    apply mass
    have hu := congrArg (fun ν : Measure (ℕ → G.Turn) ↦ ν Set.univ) he
    simpa [μ, Measure.restrict_apply_univ] using hu
  let _ : (ae (μ.restrict E)).NeBot := ae_neBot.2 hne
  have hr := ae_restrict_of_ae (s := E) (Q.ae_frequently_small_recurrent_leakage_ratio hθ σ h)
  obtain ⟨ω, ⟨hC, hd⟩, hcut⟩ := (cell.and hr).exists
  intro A hA hCA hsub ε hε
  apply path_hasClosedCrossing Q hθ σ L time m floor ω C A hsub d hd _ ε hε
  dsimp only at hcut
  rw [hC] at hcut
  exact hcut A hA hCA hsub

#print axioms cell_hasClosedCrossings

end

end DeterministicGame.RegionalOccupation
