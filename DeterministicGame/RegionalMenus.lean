module

public import DeterministicGame.RegionalBridge

/-! # Regional continuations with distinct honest payoffs and deviation ceilings -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

/-- Coordinates lie in the common box and the ceiling dominates the honest payoff. -/
def orderedBox (M : ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {z | ∀ i, -M ≤ z.1 i ∧ z.1 i ≤ z.2 i ∧ z.2 i ≤ M}

open scoped Classical in
/-- A represented regional option has a balanced occupation and one exact-cap
crossing for every nontrivial cut of its closed state set. -/
def represented (G : Game I S) (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) :=
  orderedBox M ∩ {z | HasBalancedModes G r C m z.2 z.1 ∧
    ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
      ∃ s ∈ A, ∃ w : LocalMode G s, w ∈ admissibleModes G s r ∧
        leakage G w C = 0 ∧ 0 < ∑ t ∈ C \ A, successor G w t ∧
        ∀ i b, cap G w m i b ≤ z.2 i}

def regionalMenu (G : Game I S) (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) := closure (represented G r M C m)

omit [Fintype I] in
theorem isClosed_orderedBox (M : ℝ) :
    IsClosed (orderedBox (I := I) M) := by
  classical
  let U (i : I) : Set ((I → ℝ) × (I → ℝ)) :=
    {z | -M ≤ z.1 i} ∩ {z | z.1 i ≤ z.2 i} ∩ {z | z.2 i ≤ M}
  have h : orderedBox (I := I) M = ⋂ i, U i := by
    ext z
    simp only [orderedBox, Set.mem_ofPred_eq, mem_iInter, U, mem_inter_iff]
    exact forall_congr' fun _ ↦ and_assoc.symm
  rw [h]
  apply isClosed_iInter
  intro i
  have c₁ : Continuous (fun z : (I → ℝ) × (I → ℝ) ↦ z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have c₂ : Continuous (fun z : (I → ℝ) × (I → ℝ) ↦ z.2 i) :=
    (continuous_apply i).comp continuous_snd
  exact ((isClosed_le continuous_const c₁).inter (isClosed_le c₁ c₂)).inter
    (isClosed_le c₂ continuous_const)

omit [Fintype I] in
theorem isCompact_orderedBox (M : ℝ) : IsCompact (orderedBox (I := I) M) := by
  let B : Set (I → ℝ) := Set.pi Set.univ fun _ ↦ Icc (-M) M
  have h : (B ×ˢ B) ∩ orderedBox (I := I) M = orderedBox (I := I) M := by
    apply inter_eq_right.2
    intro z hz
    exact ⟨fun i _ ↦ ⟨(hz i).1, (hz i).2.1.trans (hz i).2.2⟩,
      fun i _ ↦ ⟨(hz i).1.trans (hz i).2.1, (hz i).2.2⟩⟩
  have hc : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [← h]
  exact (hc.prod hc).inter_right (isClosed_orderedBox M)

theorem regionalMenu_subset_orderedBox (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    regionalMenu G r M C m ⊆ orderedBox M :=
  closure_minimal inter_subset_left (isClosed_orderedBox M)

theorem isCompact_regionalMenu (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    IsCompact (regionalMenu G r M C m) :=
  (isCompact_orderedBox M).of_isClosed_subset isClosed_closure
    (regionalMenu_subset_orderedBox r M C m)

open scoped Classical in
theorem mem_regionalMenu_of_balanced_crossing (r M : ℝ) (C : Finset S)
    (m : I → S → ℝ) (b d : I → ℝ)
    (hb : ∀ i, -M ≤ b i) (hbd : ∀ i, b i ≤ d i) (hd : ∀ i, d i < M)
    (modes : HasBalancedModes G r C m d b) (cross : HasClosedCrossings G r C m d) :
    (b,d) ∈ regionalMenu G r M C m := by
  classical
  obtain ⟨J,hJ,p,s,w,hp,hsum,hm,hflow,hr⟩ := modes
  let _ : Fintype J := hJ
  let δ (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let d' (n : ℕ) (i : I) := d i + δ n
  have hlim (i : I) : Tendsto (fun n ↦ d' n i) atTop (𝓝 (d i)) := by
    simpa only [add_zero] using hδ.const_add (d i)
  have hconv : Tendsto (fun n ↦ (b, d' n)) atTop (𝓝 (b,d)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 hlim)
  apply isClosed_closure.mem_of_tendsto hconv
  have hM (i : I) : ∀ᶠ n in atTop, d' n i < M := (hlim i).eventually_lt_const (hd i)
  filter_upwards [eventually_all.2 hM] with n hM
  apply subset_closure
  have hδpos : 0 < δ n := by dsimp [δ]; positivity
  refine ⟨fun i ↦ ⟨hb i, (hbd i).trans (le_add_of_nonneg_right hδpos.le), (hM i).le⟩, ?_, ?_⟩
  · refine ⟨J,hJ,p,s,w,hp,hsum,fun j ↦ ?_,hflow,hr⟩
    exact ⟨(hm j).1, (hm j).2.1, (hm j).2.2.1, fun i a ↦
      ((hm j).2.2.2 i a).trans (le_add_of_nonneg_right hδpos.le)⟩
  · exact fun A ha hb hsub ↦ cross A ha hb hsub (δ n) hδpos

#print axioms mem_regionalMenu_of_balanced_crossing
#print axioms isCompact_regionalMenu

end

end DeterministicGame.RegionalOccupation
