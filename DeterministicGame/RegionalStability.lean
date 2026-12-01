module

public import DeterministicGame.RegionalMinmax

/-! # Stability of finite balanced modes under vanishing row perturbations -/

@[expose] public section

open StochasticGame Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

omit [Fintype I] in
theorem admissibleModes_mono (s : S) {r r' : ℝ} (h : r ≤ r') :
    admissibleModes G s r ⊆ admissibleModes G s r' := by
  intro w hw
  refine ⟨hw.1, fun a ha ↦ ⟨fun t ↦ ?_, (hw.2 a ha).2⟩⟩
  have hn : 0 ≤ (G.transition s a t).toReal := ENNReal.toReal_nonneg
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) hn).trans ((hw.2 a ha).1 t).1,
    ((hw.2 a ha).1 t).2.trans (mul_le_mul_of_nonneg_right (add_le_add_right h 1) hn)⟩

omit [Fintype I] in
theorem admissibleModes_nominal_of_tendsto (s : S)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (w : ℕ → LocalMode G s) (v : LocalMode G s) (conv : Tendsto w atTop (𝓝 v))
    (hw : ∀ n, w n ∈ admissibleModes G s (r n)) : v ∈ admissibleModes G s 0 := by
  refine ⟨(isCompact_legalWeights G s).isClosed.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp conv) (Eventually.of_forall fun n ↦ (hw n).1),
    fun a ha ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · let p := (G.transition s a t).toReal
    have he : Continuous (fun z : LocalMode G s ↦ z.2 a t) :=
      (continuous_apply t).comp ((continuous_apply a).comp continuous_snd)
    have hc : Tendsto (fun n ↦ (w n).2 a t) atTop (𝓝 (v.2 a t)) :=
      he.continuousAt.tendsto.comp conv
    have lo : Tendsto (fun n ↦ (1-r n)*p) atTop (𝓝 p) := by
      have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [sub_zero, one_mul] using (h1.sub hr).mul_const p
    have hi : Tendsto (fun n ↦ (1+r n)*p) atTop (𝓝 p) := by
      simpa only [add_zero, one_mul] using (hr.const_add 1).mul_const p
    simpa only [sub_zero, add_zero, one_mul] using
      ⟨le_of_tendsto_of_tendsto' lo hc (fun n ↦ ((hw n).2 a ha).1 t |>.1),
        le_of_tendsto_of_tendsto' hc hi (fun n ↦ ((hw n).2 a ha).1 t |>.2)⟩
  · have hc : Continuous (fun z : LocalMode G s ↦ ∑ t, z.2 a t) :=
      continuous_finsetSum _ fun t _ ↦
        (continuous_apply t).comp ((continuous_apply a).comp continuous_snd)
    exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp conv)
      (tendsto_const_nhds.congr fun n ↦ ((hw n).2 a ha).2.symm)

open scoped Classical in
theorem continuous_feature_varying_prices (s : S) (C : Finset S) :
    Continuous (fun p : ((I → S → ℝ) × (I → ℝ)) × LocalMode G s ↦
      feature G C p.1.1 p.1.2 s p.2) := by
  classical
  let W := ((I → S → ℝ) × (I → ℝ)) × LocalMode G s
  have hw (a : WeightIndex G s) : Continuous (fun z : W ↦ z.2.1 a) :=
    (continuous_apply a).comp (continuous_fst.comp continuous_snd)
  have hq (a : G.JointAction s) (t : S) : Continuous (fun z : W ↦ z.2.2 a t) :=
    (continuous_apply t).comp ((continuous_apply a).comp (continuous_snd.comp continuous_snd))
  have hm (i : I) (t : S) : Continuous (fun z : W ↦ z.1.1 i t) :=
    (continuous_apply t).comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
  have hd (i : I) : Continuous (fun z : W ↦ z.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hp (a : G.JointAction s) : Continuous (fun z : W ↦ tupleWeight G z.2 a) :=
    continuous_finsetProd _ (fun j _ ↦ hw ⟨j,a j⟩)
  have hs (t : S) : Continuous (fun z : W ↦ successor G z.2 t) :=
    continuous_finsetSum _ (fun a _ ↦ (hp a).mul (hq a t))
  have hc (i : I) (b : G.Action i s) : Continuous (fun z : W ↦ cap G z.2 z.1.1 i b) :=
    continuous_finsetSum _ (fun a _ ↦
      (continuous_finsetProd _ (fun j _ ↦ hw ⟨j,a j⟩)).mul
        (continuous_finsetSum _ (fun t _ ↦ (hq a t).mul (hm i t))))
  apply continuous_pi
  rintro (t | (i | _))
  · exact continuous_const.sub (hs t)
  · exact continuous_finsetSum _ (fun a _ ↦ (hp a).mul continuous_const)
  · exact (continuous_const.add (continuous_finsetSum _ (fun t _ ↦ hs t))).add
      (continuous_finsetSum _ (fun i _ ↦ continuous_finsetSum _ (fun b _ ↦
        continuous_const.max ((hc i b).sub (hd i)))))

open scoped Classical in
theorem cellTarget_mem_featureHull_of_balancedModes (r : ℝ) (C : Finset S)
    (m : I → S → ℝ) (d b : I → ℝ) (modes : HasBalancedModes G r C m d b) :
    cellTarget (S := S) b ∈ convexHull ℝ (featureSet G C m d r) := by
  classical
  obtain ⟨J,hJ,p,s,w,hp,hs,hm,hflow,hreward⟩ := modes
  let _ : Fintype J := hJ
  let z (j : J) := feature G C m d (s j) (w j)
  refine mem_convexHull_of_exists_fintype p z (fun j ↦ (hp j).le) hs
    (fun j ↦ mem_iUnion.2 ⟨s j, w j, (hm j).1, rfl⟩) ?_
  have he (j : J) : excess G (w j) C m d = 0 := by
    have hcap (i : I) (a : G.Action i (s j)) : max (0 : ℝ) (cap G (w j) m i a - d i) = 0 :=
      max_eq_left (sub_nonpos.2 ((hm j).2.2.2 i a))
    simp only [excess, ite_eq_left (hm j).2.1, (hm j).2.2.1, hcap, Finset.sum_const_zero, add_zero]
  funext x
  rcases x with t | (i | _)
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, feature, cellTarget] using hflow t
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, feature, cellTarget] using hreward i
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z, feature, cellTarget,
      he, mul_zero, Finset.sum_const_zero]

open scoped Classical in
/-- A converging sequence of balanced occupations admits a finite balanced
nominal occupation at its limiting payoff and cap. -/
theorem balancedModes_nominal_of_tendsto (C : Finset S)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hle : ∀ n, r n ≤ 1)
    (m : ℕ → I → S → ℝ) (d b : ℕ → I → ℝ)
    (m₀ : I → S → ℝ) (d₀ b₀ : I → ℝ)
    (hm : Tendsto m atTop (𝓝 m₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hb : Tendsto b atTop (𝓝 b₀))
    (modes : ∀ n, HasBalancedModes G (r n) C (m n) (d n) (b n)) :
    HasBalancedModes G 0 C m₀ d₀ b₀ := by
  classical
  let p (n : ℕ) := (m n, d n)
  let p₀ := (m₀,d₀)
  have hp : Tendsto p atTop (𝓝 p₀) := hm.prodMk_nhds hd
  let U := insert p₀ (range p)
  have hU : IsCompact U := hp.isCompact_insert_range
  let Cn (n : ℕ) := featureSet G C (m n) (d n) (r n)
  let D := featureSet G C m₀ d₀ 0
  let K := ⋃ s : S, (fun x : ((I → S → ℝ) × (I → ℝ)) × LocalMode G s ↦
    feature G C x.1.1 x.1.2 s x.2) '' (U ×ˢ admissibleModes G s 1)
  have hK : IsCompact K := isCompact_iUnion fun s ↦
    (hU.prod (isCompact_admissibleModes G s 1)).image (continuous_feature_varying_prices s C)
  have sub (n : ℕ) : Cn n ⊆ K := by
    intro z hz
    obtain ⟨s, w, hw, rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨s, (p n,w), ⟨Or.inr (mem_range_self n),
      admissibleModes_mono s (hle n) hw⟩, rfl⟩
  have atom (φ : ℕ → ℕ) (z : ℕ → Coordinate I S → ℝ) (v : Coordinate I S → ℝ)
      (hφ : StrictMono φ) (hz : ∀ n, z n ∈ Cn (φ n)) (conv : Tendsto z atTop (𝓝 v)) :
      v ∈ D := by
    have he (n : ℕ) : ∃ s : S, ∃ w ∈ admissibleModes G s (r (φ n)),
        feature G C (m (φ n)) (d (φ n)) s w = z n := mem_iUnion.1 (hz n)
    obtain ⟨s, hs⟩ := frequently_exists.mp ((Eventually.of_forall he).frequently (f := atTop))
    obtain ⟨ψ, hψ, he⟩ := extraction_of_frequently_atTop hs
    choose w hw hwz using he
    have hb (n : ℕ) : w n ∈ admissibleModes G s 1 := admissibleModes_mono s (hle _) (hw n)
    obtain ⟨w₀,_,χ,hχ,hwlim⟩ := (isCompact_admissibleModes G s 1).isSeqCompact hb
    have htime : Tendsto (φ ∘ ψ ∘ χ) atTop atTop := (hφ.comp (hψ.comp hχ)).tendsto_atTop
    have hn := admissibleModes_nominal_of_tendsto s (r ∘ φ ∘ ψ ∘ χ) (hr.comp htime)
      (w ∘ χ) w₀ hwlim (fun n ↦ hw (χ n))
    have hu := (hp.comp htime).prodMk_nhds hwlim
    have hfeature := (continuous_feature_varying_prices (G := G) s C).continuousAt.tendsto.comp hu
    have hv := (conv.comp (hψ.comp hχ).tendsto_atTop).congr (fun n ↦ (hwz (χ n)).symm)
    exact mem_iUnion.2 ⟨s,w₀,hn,tendsto_nhds_unique hfeature hv⟩
  apply hasBalancedModes_of_featureHull 0 (by norm_num) C m₀ d₀ b₀
  apply mem_convexHull_of_compact_atom_limits hK Cn D sub atom (fun n ↦ cellTarget (S := S) (b n))
  · intro n
    exact cellTarget_mem_featureHull_of_balancedModes (r n) C (m n) (d n) (b n) (modes n)
  · apply tendsto_pi_nhds.2
    rintro (t | (i | _))
    · exact tendsto_const_nhds
    · exact tendsto_pi_nhds.1 hb i
    · exact tendsto_const_nhds

#print axioms balancedModes_nominal_of_tendsto


/-- Replace the row table by the nominal rows while retaining the same
independent product. -/
def nominalizeMode {s : S} (w : LocalMode G s) : LocalMode G s :=
  (w.1, fun a t ↦ (G.transition s a t).toReal)

omit [Fintype I] [Fintype S] in
theorem continuous_nominalizeMode (s : S) :
    Continuous (nominalizeMode (G := G) (s := s)) :=
  continuous_fst.prodMk continuous_const

omit [Fintype I] in
theorem nominalizeMode_admissible {s : S} {r : ℝ} {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) : nominalizeMode w ∈ admissibleModes G s 0 := by
  refine ⟨hw.1, fun a _ ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · simp [nominalizeMode]
  · change ∑ t, (G.transition s a t).toReal = 1
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition s a).apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (G.transition s a).tsum_coe

omit [Fintype I] in
theorem nominalizeMode_eq {s : S} {w : LocalMode G s} (hw : w ∈ admissibleModes G s 0) :
    nominalizeMode w = w := by
  refine Prod.ext rfl ?_
  funext a t
  have h := ((hw.2 a (Set.mem_univ a)).1 t)
  simp only [sub_zero, add_zero, one_mul] at h
  exact h.1.antisymm h.2

open scoped Classical in
private theorem successorMass_relative {s : S} {r : ℝ} {w : LocalMode G s}
    (hw : w ∈ admissibleModes G s r) (B : Finset S) :
    (1-r) * (∑ t ∈ B, successor G (nominalizeMode w) t) ≤ (∑ t ∈ B, successor G w t) ∧
      (∑ t ∈ B, successor G w t) ≤ (1+r) * (∑ t ∈ B, successor G (nominalizeMode w) t) := by
  rw [successorMass_eq_sum, successorMass_eq_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rowMass_bounds hw a B).1 (tupleWeight_nonneg hw a)
  · apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rowMass_bounds hw a B).2 (tupleWeight_nonneg hw a)

open scoped Classical in
theorem nominalizeMode_closed_crossing {s : S} {r : ℝ} (hr : r < 1) (h₀ : 0 ≤ r)
    {w : LocalMode G s} (hw : w ∈ admissibleModes G s r) (C B : Finset S)
    (closed : leakage G w C = 0) (cross : 0 < ∑ t ∈ B, successor G w t) :
    leakage G (nominalizeMode w) C = 0 ∧ 0 < ∑ t ∈ B, successor G (nominalizeMode w) t := by
  have hc := (successorMass_relative hw (Finset.univ \ C)).1
  change (1-r) * leakage G (nominalizeMode w) C ≤ leakage G w C at hc
  rw [closed] at hc
  have hl : 0 ≤ leakage G (nominalizeMode w) C :=
    Finset.sum_nonneg fun t _ ↦
      mode_successor_nonneg s _ (by norm_num) (nominalizeMode_admissible hw) t
  refine ⟨(nonpos_of_mul_nonpos_right hc (sub_pos.mpr hr)).antisymm hl, ?_⟩
  have hz := cross.trans_le (successorMass_relative hw B).2
  exact pos_of_mul_pos_right hz (by positivity : 0 ≤ 1+r)

open scoped Classical in
private theorem continuous_cap_varying_floor {s : S} (i : I) (b : G.Action i s) :
    Continuous (fun z : (I → S → ℝ) × LocalMode G s ↦ cap G z.2 z.1 i b) := by
  classical
  let W := (I → S → ℝ) × LocalMode G s
  have hw (a : WeightIndex G s) : Continuous (fun z : W ↦ z.2.1 a) :=
    (continuous_apply a).comp (continuous_fst.comp continuous_snd)
  have hq (a : G.JointAction s) (t : S) : Continuous (fun z : W ↦ z.2.2 a t) :=
    (continuous_apply t).comp ((continuous_apply a).comp (continuous_snd.comp continuous_snd))
  have hm (t : S) : Continuous (fun z : W ↦ z.1 i t) :=
    (continuous_apply t).comp ((continuous_apply i).comp continuous_fst)
  exact continuous_finsetSum _ (fun a _ ↦
    (continuous_finsetProd _ (fun j _ ↦ hw ⟨j,a j⟩)).mul
      (continuous_finsetSum _ (fun t _ ↦ (hq a t).mul (hm t))))

open scoped Classical in
/-- The cut witnesses are transferred at late finite indices. Their crossing
probabilities may tend to zero. -/
theorem closedCrossings_nominal_of_tendsto (C : Finset S)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 ≤ r n) (h₁ : ∀ n, r n < 1)
    (m : ℕ → I → S → ℝ) (d : ℕ → I → ℝ) (m₀ : I → S → ℝ) (d₀ : I → ℝ)
    (hm : Tendsto m atTop (𝓝 m₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (cross : ∀ n, HasClosedCrossings G (r n) C (m n) (d n)) :
    HasClosedCrossings G 0 C m₀ d₀ := by
  classical
  intro A hA hCA hsub ε hε
  let δ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) := cross n A hA hCA hsub (δ n) (hδ n)
  obtain ⟨s, hs⟩ := frequently_exists.mp ((Eventually.of_forall he).frequently (f := atTop))
  obtain ⟨φ,hφ,hφp⟩ := extraction_of_frequently_atTop hs
  have hsA := (hφp 0).1
  choose w hw hcl hcr hc using fun k ↦ (hφp k).2
  have ha (n : ℕ) : w n ∈ admissibleModes G s 1 := admissibleModes_mono s (h₁ _).le (hw n)
  obtain ⟨v, _, ψ, hψ, hlim⟩ := (isCompact_admissibleModes G s 1).isSeqCompact ha
  have ht : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hnom := admissibleModes_nominal_of_tendsto s (r ∘ φ ∘ ψ) (hr.comp ht) (w ∘ ψ) v hlim
    (fun n ↦ hw (ψ n))
  have hv (i : I) (b : G.Action i s) : cap G v m₀ i b ≤ d₀ i := by
    have hac := (continuous_cap_varying_floor i b).continuousAt.tendsto.comp
      ((hm.comp ht).prodMk_nhds hlim)
    have hprice : Tendsto (fun n ↦ d ((φ ∘ ψ) n) i + δ ((φ ∘ ψ) n)) atTop (𝓝 (d₀ i)) := by
      simpa only [add_zero, Function.comp_apply] using (((tendsto_pi_nhds.1 hd i).comp ht).add (hδlim.comp ht))
    exact le_of_tendsto_of_tendsto' hac hprice (fun n ↦ hc (ψ n) i b)
  have hnomlim : Tendsto (fun n ↦ nominalizeMode (w (ψ n))) atTop (𝓝 v) := by
    rw [← nominalizeMode_eq hnom]
    exact (continuous_nominalizeMode s).continuousAt.tendsto.comp hlim
  have hsmall (i : I) (b : G.Action i s) : ∀ᶠ n in atTop,
      cap G (nominalizeMode (w (ψ n))) m₀ i b ≤ d₀ i + ε := by
    have ht := (continuous_cap m₀ i b).continuousAt.tendsto.comp hnomlim
    exact (ht.eventually_lt_const ((hv i b).trans_lt (lt_add_of_pos_right _ hε))).mono
      (fun _ hh ↦ hh.le)
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i ↦ eventually_all.2 (hsmall i)).exists
  obtain ⟨hclosed, hcross⟩ := nominalizeMode_closed_crossing (h₁ _) (h₀ _) (hw (ψ n))
    C (C \ A) (hcl (ψ n)) (hcr (ψ n))
  exact ⟨s, hsA, nominalizeMode (w (ψ n)), nominalizeMode_admissible (hw (ψ n)),
    hclosed, hcross, hn⟩

#print axioms closedCrossings_nominal_of_tendsto


open scoped Classical in
/-- The regional menus have an upper limit in the nominal menu. A strictly
larger nominal box provides room to approximate boundary caps by slack. -/
theorem regionalMenu_nominal_of_tendsto (C : Finset S) (M M' : ℝ) (hM : M < M')
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 ≤ r n) (h₁ : ∀ n, r n < 1)
    (m : ℕ → I → S → ℝ) (m₀ : I → S → ℝ) (hm : Tendsto m atTop (𝓝 m₀))
    (z : ℕ → (I → ℝ) × (I → ℝ)) (z₀ : (I → ℝ) × (I → ℝ))
    (hz : ∀ n, z n ∈ regionalMenu G (r n) M C (m n)) (hconv : Tendsto z atTop (𝓝 z₀)) :
    z₀ ∈ regionalMenu G 0 M' C m₀ := by
  classical
  let δ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hy hdist using fun n ↦ Metric.mem_closure_iff.1 (hz n) (δ n) (hδ n)
  have hclose : Tendsto (fun n ↦ dist (z n) (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδlim
      (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
  have hyconv : Tendsto y atTop (𝓝 z₀) := hconv.congr_dist hclose
  have hbox : z₀ ∈ orderedBox M :=
    (isClosed_orderedBox M).mem_of_tendsto hyconv (Eventually.of_forall (fun n ↦ (hy n).1))
  have bm := balancedModes_nominal_of_tendsto C r hr (fun n ↦ (h₁ n).le)
    m (fun n ↦ (y n).2) (fun n ↦ (y n).1) m₀ z₀.2 z₀.1 hm
    (continuous_snd.continuousAt.tendsto.comp hyconv)
    (continuous_fst.continuousAt.tendsto.comp hyconv) (fun n ↦ (hy n).2.1)
  have cm := closedCrossings_nominal_of_tendsto C r hr h₀ h₁ m (fun n ↦ (y n).2)
    m₀ z₀.2 hm (continuous_snd.continuousAt.tendsto.comp hyconv) (fun n A ha hb hsub ε hε ↦ by
      obtain ⟨s,hs,w,hw,hcl,hcr,hcap⟩ := (hy n).2.2 A ha hb hsub
      exact ⟨s,hs,w,hw,hcl,hcr,fun i a ↦ (hcap i a).trans (le_add_of_nonneg_right hε.le)⟩)
  exact mem_regionalMenu_of_balanced_crossing 0 M' C m₀ z₀.1 z₀.2
    (fun i ↦ (neg_le_neg hM.le).trans (hbox i).1) (fun i ↦ (hbox i).2.1)
    (fun i ↦ (hbox i).2.2.trans_lt hM) bm cm

#print axioms regionalMenu_nominal_of_tendsto


open scoped Classical in
/-- For any prescribed slack, all nearby regional options are eventually
close to a nominal option, with one index for all regions. -/
theorem regionalMenu_eventually_close_nominal (M M' : ℝ) (hM : M < M')
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (h₀ : ∀ n, 0 ≤ r n) (h₁ : ∀ n, r n < 1)
    (m : ℕ → I → S → ℝ) (m₀ : I → S → ℝ) (hm : Tendsto m atTop (𝓝 m₀))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ C : Finset S, ∀ z ∈ regionalMenu G (r n) M C (m n),
      ∃ z' ∈ regionalMenu G 0 M' C m₀, dist z z' < ε := by
  classical
  by_contra h
  have hfreq : ∃ᶠ n in atTop, ∃ C : Finset S, ∃ z ∈ regionalMenu G (r n) M C (m n),
      ∀ z' ∈ regionalMenu G 0 M' C m₀, ε ≤ dist z z' := by
    apply (not_eventually.mp h).mono
    intro n hn
    push Not at hn
    exact hn
  obtain ⟨C, hc⟩ := frequently_exists.mp hfreq
  obtain ⟨φ,hφ,hz⟩ := extraction_of_frequently_atTop hc
  choose z hmz hbad using hz
  have hbox (n : ℕ) : z n ∈ orderedBox M := regionalMenu_subset_orderedBox _ _ _ _ (hmz n)
  obtain ⟨v,_,ψ,hψ,hconv⟩ := (isCompact_orderedBox M).isSeqCompact hbox
  let χ := φ ∘ ψ
  have hχ : Tendsto χ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hv := regionalMenu_nominal_of_tendsto C M M' hM (r ∘ χ) (hr.comp hχ)
    (fun n ↦ h₀ (χ n)) (fun n ↦ h₁ (χ n)) (m ∘ χ) m₀ (hm.comp hχ) (z ∘ ψ) v
    (fun n ↦ hmz (ψ n)) hconv
  have hf := Metric.tendsto_nhds.1 hconv ε hε
  obtain ⟨n, hn⟩ := hf.exists
  exact (not_lt_of_ge (hbad (ψ n) v hv)) hn

#print axioms regionalMenu_eventually_close_nominal

end

end DeterministicGame.RegionalOccupation
