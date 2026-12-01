module

public import DeterministicGame.FiniteMarkovPotential

/-! # Controlled communicating classes in a finite decision process -/

@[expose] public section

open Relation Set

namespace DeterministicGame.FiniteControl

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] {A : S → Type*}
  (P : ∀ s, A s → S → ℝ)

def Internal (C : Finset S) (s : S) (a : A s) : Prop :=
  ∀ t ∉ C, P s a t = 0

/-- An end component has a closed action at every state and a closed
action crossing each nontrivial internal cut. -/
def Component (C : Finset S) : Prop :=
  C.Nonempty ∧ (∀ s ∈ C, ∃ a, Internal P C s a) ∧
    ∀ B : Finset S, B.Nonempty → B ⊆ C → B ≠ C →
      ∃ s ∈ B, ∃ a : A s, Internal P C s a ∧ ∃ t ∈ C, t ∉ B ∧ 0 < P s a t

omit [Fintype S] in
theorem Component.union {C D : Finset S} (hc : Component P C) (hd : Component P D)
    (z : S) (zc : z ∈ C) (zd : z ∈ D) : Component P (C ∪ D) := by
  classical
  have embed {B : Finset S} (h : B ⊆ C ∪ D) {s : S} {a : A s} (ha : Internal P B s a) :
      Internal P (C ∪ D) s a := fun t ht ↦ ha t (fun tb ↦ ht (h tb))
  refine ⟨⟨z,Finset.mem_union_left _ zc⟩,?_,?_⟩
  · intro s hs
    rcases Finset.mem_union.1 hs with h | h
    · obtain ⟨a,ha⟩ := hc.2.1 s h
      exact ⟨a,embed Finset.subset_union_left ha⟩
    · obtain ⟨a,ha⟩ := hd.2.1 s h
      exact ⟨a,embed Finset.subset_union_right ha⟩
  · intro B hB sub proper
    have test {U : Finset S} (hu : Component P U) (subU : U ⊆ C∪D)
        (meet : (B ∩ U).Nonempty) (apart : B ∩ U ≠ U) :
        ∃ s ∈ B, ∃ a : A s, Internal P (C∪D) s a ∧ ∃ t ∈ C∪D, t ∉ B ∧ 0 < P s a t := by
      obtain ⟨s,hs,a,ha,t,htu,htb,edge⟩ := hu.2.2 (B∩U) meet Finset.inter_subset_right apart
      exact ⟨s,(Finset.mem_inter.1 hs).1,a,embed subU ha,t,subU htu,
        fun ht ↦ htb (Finset.mem_inter.2 ⟨ht,htu⟩),edge⟩
    by_cases cx : (B ∩ C).Nonempty ∧ B ∩ C ≠ C
    · exact test hc Finset.subset_union_left cx.1 cx.2
    by_cases dx : (B ∩ D).Nonempty ∧ B ∩ D ≠ D
    · exact test hd Finset.subset_union_right dx.1 dx.2
    exfalso
    by_cases zb : z ∈ B
    · have eqC : B∩C = C := by
        by_contra ce
        exact cx ⟨⟨z,Finset.mem_inter.2 ⟨zb,zc⟩⟩,ce⟩
      have eqD : B∩D = D := by
        by_contra de
        exact dx ⟨⟨z,Finset.mem_inter.2 ⟨zb,zd⟩⟩,de⟩
      apply proper (Finset.Subset.antisymm sub _)
      intro t ht
      rcases Finset.mem_union.1 ht with ht | ht
      · exact (Finset.mem_inter.1 (eqC ▸ ht)).1
      · exact (Finset.mem_inter.1 (eqD ▸ ht)).1
    · obtain ⟨t,ht⟩ := hB
      rcases Finset.mem_union.1 (sub ht) with tc | td
      · apply cx
        refine ⟨⟨t,Finset.mem_inter.2 ⟨ht,tc⟩⟩,fun e ↦ zb ?_⟩
        exact (Finset.mem_inter.1 (e ▸ zc)).1
      · apply dx
        refine ⟨⟨t,Finset.mem_inter.2 ⟨ht,td⟩⟩,fun e ↦ zb ?_⟩
        exact (Finset.mem_inter.1 (e ▸ zd)).1

def SameClass (s t : S) : Prop :=
  s = t ∨ ∃ C : Finset S, Component P C ∧ s ∈ C ∧ t ∈ C

omit [Fintype S] [DecidableEq S] in
theorem sameClass_refl (s : S) : SameClass P s s := Or.inl rfl

omit [Fintype S] [DecidableEq S] in
theorem sameClass_symm {s t : S} (h : SameClass P s t) : SameClass P t s := by
  rcases h with e | ⟨C,hC,hs,ht⟩
  · exact .inl e.symm
  · exact .inr ⟨C,hC,ht,hs⟩

omit [Fintype S] in
theorem sameClass_trans {s t u : S} (h : SameClass P s t) (h' : SameClass P t u) :
    SameClass P s u := by
  rcases h with e | ⟨C,hC,hs,ht⟩
  · exact e ▸ h'
  rcases h' with e | ⟨D,hD,ht',hu⟩
  · exact e ▸ Or.inr ⟨C,hC,hs,ht⟩
  exact .inr ⟨C∪D,hC.union P hD t ht ht',Finset.mem_union_left _ hs,Finset.mem_union_right _ hu⟩

/-- The support reachability relation under a fixed stationary pure policy. -/
abbrev PolicyReach (a : ∀ s, A s) := ReflTransGen (fun s t ↦ 0 < P s (a s) t)

def PolicySink (a : ∀ s, A s) (s : S) : Prop :=
  ∀ t, PolicyReach P a s t → PolicyReach P a t s

omit [Fintype S] [DecidableEq S] in
theorem policySink_stable (a : ∀ s, A s) (s t : S) (sink : PolicySink P a s) (edge : PolicyReach P a s t) :
    PolicySink P a t :=
  fun u hu ↦ (sink u (edge.trans hu)).trans edge

omit [DecidableEq S] in
/-- Choose a reachable state with a smallest reachable set. Any successor
reaches back, since otherwise its reachable set is strictly smaller. -/
theorem policy_reaches_sink (a : ∀ s, A s) (s : S) :
    ∃ t, PolicyReach P a s t ∧ PolicySink P a t := by
  classical
  let reach (z : S) := Finset.univ.filter (PolicyReach P a z)
  have mem (u w : S) : w ∈ reach u ↔ PolicyReach P a u w := by simp [reach]
  have nonempty : (reach s).Nonempty := ⟨s,(mem s s).2 .refl⟩
  obtain ⟨t,ht,minim⟩ := Finset.exists_min_image (reach s) (fun t ↦ (reach t).card) nonempty
  refine ⟨t,(mem s t).1 ht,fun u hu ↦ ?_⟩
  by_contra bad
  have sub : reach u ⊆ reach t := fun w hw ↦ (mem t w).2 (hu.trans ((mem u w).1 hw))
  have strict : reach u ⊂ reach t := Finset.ssubset_iff_subset_ne.2 ⟨sub,fun he ↦
    bad ((mem u t).1 (he ▸ (mem t t).2 .refl))⟩
  exact (Finset.card_lt_card strict).not_ge (minim u ((mem s u).2 (((mem s t).1 ht).trans hu)))

theorem policy_sink_component (a : ∀ s, A s) (z : S) (sink : PolicySink P a z)
    (nonneg : ∀ s a t, 0 ≤ P s a t) :
    ∃ C : Finset S, Component P C ∧ ∀ t, t ∈ C ↔ PolicyReach P a z t := by
  classical
  let C := Finset.univ.filter (PolicyReach P a z)
  have mem (u : S) : u ∈ C ↔ PolicyReach P a z u := by simp [C]
  refine ⟨C,⟨⟨z,(mem z).2 .refl⟩,?_,?_⟩,mem⟩
  · intro s hs
    refine ⟨a s,fun t ht ↦ le_antisymm ?_ (nonneg s (a s) t)⟩
    by_contra! step
    exact ht ((mem t).2 (((mem s).1 hs).tail step))
  · intro B hB sub proper
    obtain ⟨s,hs⟩ := hB
    have ex : ∃ t ∈ C, t ∉ B := by
      by_contra! e
      exact proper (Finset.Subset.antisymm sub e)
    obtain ⟨t,ht,out⟩ := ex
    have reachable : PolicyReach P a s t :=
      (sink s ((mem s).1 (sub hs))).trans ((mem t).1 ht)
    have step : ∃ u ∈ B, ∃ v ∉ B, 0 < P u (a u) v := by
      by_contra! none
      have keep : ∀ x y, PolicyReach P a x y → x ∈ B → y ∈ B := by
        intro x y path
        induction path with
        | refl => exact id
        | @tail u v _ edge ih =>
          intro hx
          by_contra out
          exact (none u (ih hx) v out).not_gt edge
      exact out (keep s t reachable hs)
    obtain ⟨u,hu,v,hv,edge⟩ := step
    refine ⟨u,hu,a u,?_,v,(mem v).2 (((mem u).1 (sub hu)).tail edge),hv,edge⟩
    intro t ht
    apply le_antisymm _ (nonneg _ _ _)
    by_contra! pos
    exact ht ((mem t).2 (((mem u).1 (sub hu)).tail pos))

theorem policy_sink_no_cut (a : ∀ s, A s) (z t : S) (sink : PolicySink P a z)
    (nonneg : ∀ s a t, 0 ≤ P s a t) (edge : 0 < P z (a z) t) : SameClass P z t := by
  obtain ⟨C,hC,mem⟩ := policy_sink_component P a z sink nonneg
  exact Or.inr ⟨C,hC,(mem z).2 .refl,(mem t).2 (ReflTransGen.single edge)⟩

#print axioms Component.union
#print axioms sameClass_trans
#print axioms policy_reaches_sink
#print axioms policy_sink_component

end
end DeterministicGame.FiniteControl
