module

public import DeterministicGame.RegionalMinmax
public import DeterministicGame.ExploreOccupation

/-! # Finite capped prescriptions from the nominal menu witnesses -/

@[expose] public section

open StochasticGame Set
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance menuScheduleJoint (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

/-- A nominal mode with no honest leakage and a cap for every pure override. -/
abbrev ClosedNominalMode (G : Game I S) (C : Finset S) (m : I → S → ℝ)
    (d : I → ℝ) (s : S) :=
  {w : LocalMode G s // w ∈ admissibleModes G s 0 ∧ leakage G w C = 0 ∧
    ∀ i a, cap G w m i a ≤ d i}

omit [Fintype I] in
theorem nominalMode_row {s : S} {w : LocalMode G s} (hw : w ∈ admissibleModes G s 0)
    (a : G.JointAction s) (t : S) : w.2 a t = (G.transition s a t).toReal := by
  have e := ((hw.2 a (mem_univ a)).1 t)
  simp only [sub_zero,add_zero,one_mul] at e
  exact e.2.antisymm e.1

theorem ClosedNominalMode.successor_nonneg {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    {s : S} (w : ClosedNominalMode G C m d s) (t : S) :
    0 ≤ successor G w.1 t := mode_successor_nonneg s w.1 zero_le_one w.2.1 t

theorem ClosedNominalMode.successor_zero {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    {s : S} (w : ClosedNominalMode G C m d s) (t : S) (ht : t ∉ C) :
    successor G w.1 t = 0 := by
  classical
  have le := Finset.single_le_sum (f := successor G w.1)
    (fun t _ ↦ w.successor_nonneg t) (Finset.mem_sdiff.2 ⟨Finset.mem_univ t,ht⟩)
  exact (le.trans_eq w.2.2.1).antisymm (w.successor_nonneg t)

theorem nominalMode_sum_tupleWeight {s : S} {w : LocalMode G s} (hw : w ∈ admissibleModes G s 0) :
    ∑ a, tupleWeight G w a = 1 := by
  classical
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun j (a : G.Action j s) ↦ w.1 ⟨j,a⟩)]
  simp only [hw.1.2,Finset.prod_const_one]

theorem ClosedNominalMode.successor_sum {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    {s : S} (w : ClosedNominalMode G C m d s) : ∑ t : C, successor G w.1 t.1 = 1 := by
  classical
  rw [← Finset.sum_subtype C (by simp : ∀ t, t ∈ C ↔ t ∈ C) (successor G w.1),
    Finset.sum_subset (Finset.subset_univ C) (fun t _ ht ↦ w.successor_zero t ht)]
  unfold successor
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,fun a ↦ ((w.2.1.2 a (mem_univ a)).2),mul_one]
  exact nominalMode_sum_tupleWeight w.2.1

theorem ClosedNominalMode.reward_bound {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    {s : S} (w : ClosedNominalMode G C m d s) (i : I) :
    |reward G w.1 i| ≤ G.rewardBound := by
  unfold reward
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, tupleWeight G w.1 a*G.rewardBound := by
      apply Finset.sum_le_sum
      intro a _
      have hb := G.norm_stageReward_le i (⟨Game.History.initial s,a⟩ : G.Turn)
      rw [abs_mul,abs_of_nonneg (tupleWeight_nonneg w.2.1 a)]
      apply mul_le_mul_of_nonneg_left _ (tupleWeight_nonneg w.2.1 a)
      exact (by simpa only [Game.stageReward, Real.norm_eq_abs] using hb : |G.reward i (Game.History.initial s).current a| ≤ G.rewardBound)
    _ = _ := by rw [← Finset.sum_mul,nominalMode_sum_tupleWeight w.2.1,one_mul]

variable (G) in
/-- Finite closed modes with conditional weights and an invariant state law.
The weights are used to set deterministic visit frequencies. -/
structure MenuSchedule (C : Finset S) (m : I → S → ℝ) (d : I → ℝ) where
  Label : Type
  [fintypeLabel : Fintype Label]
  [nonemptyLabel : Nonempty Label]
  mode : ∀ s : C, Label → ClosedNominalMode G C m d s.1
  p : C → Label → ℝ
  π : C → ℝ
  pPos : ∀ s j, 0 < p s j
  pMass : ∀ s, ∑ j, p s j = 1
  πPos : ∀ s, 0 < π s
  πMass : ∑ s, π s = 1
  cross : FiniteMarkov.CrossesCuts (fun s t ↦ ∑ j, p s j*successor G (mode s j).1 t.1)
  invariant : ∀ t : C, (∑ s, π s*(∑ j, p s j*successor G (mode s j).1 t.1)) = π t

attribute [instance] MenuSchedule.fintypeLabel MenuSchedule.nonemptyLabel

def MenuSchedule.value {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    (D : MenuSchedule G C m d) (i : I) : ℝ :=
  ∑ s, D.π s*(∑ j, D.p s j*reward G (D.mode s j).1 i)

/-- Turn the finite balanced modes and the cut witnesses into a single
finite set of prescriptions. Add a small invariant exploration flow
to approximate the desired nominal honest reward. -/
theorem represented_menu_schedule (M : ℝ) (C : Finset S) (m : I → S → ℝ)
    (b d : I → ℝ) (hC : C.Nonempty) (mem : (b,d) ∈ represented G 0 M C m)
    (ε : ℝ) (he : 0 < ε) :
    ∃ D : MenuSchedule G C m d, ∀ i, |D.value i-b i| ≤ ε := by
  classical
  obtain ⟨J,hJ,p,s,w,hp,pm,wm,flow,pay⟩ := mem.2.1
  let _ : Fintype J := hJ
  have nJ : Nonempty J := by
    by_contra h
    let _ : IsEmpty J := not_nonempty_iff.mp h
    simp at pm
  let _ : Nonempty J := nJ
  obtain ⟨z,hz⟩ := hC
  let _ : Nonempty C := ⟨⟨z,hz⟩⟩
  let origin (j : J) : C := ⟨s j,(wm j).2.1⟩
  let base (j : J) : ClosedNominalMode G C m d (origin j).1 :=
    ⟨w j,(wm j).1,(wm j).2.2⟩
  let Cut := {A : Finset C // A.Nonempty ∧ A ≠ Finset.univ}
  have crossData (A : Cut) : ∃ x : C, x ∈ A.1 ∧
      ∃ y : C, y ∉ A.1 ∧ ∃ w : ClosedNominalMode G C m d x.1, 0 < successor G w.1 y.1 := by
    let B := A.1.image (fun x : C ↦ x.1)
    have hB : B ⊆ C := by
      intro t ht
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 ht
      exact v.2
    have hBne : B.Nonempty := A.2.1.image _
    have out : (C \ B).Nonempty := by
      have ex : ∃ y : C, y ∉ A.1 := by
        by_contra! h
        exact A.2.2 (Finset.eq_univ_of_forall h)
      obtain ⟨y,hy⟩ := ex
      refine ⟨y.1,Finset.mem_sdiff.2 ⟨y.2,fun h ↦ ?_⟩⟩
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.1 h
      exact hy ((Subtype.ext eq) ▸ hv)
    obtain ⟨t,ht,u,hu,leak,edge,hcap⟩ := mem.2.2 B hBne out hB
    obtain ⟨x,hx,hxt⟩ := Finset.mem_image.1 ht
    subst t
    have one : ∃ y ∈ C \ B, 0 < successor G u y := by
      by_contra! h
      exact edge.not_ge (Finset.sum_nonpos h)
    obtain ⟨y,hy,ey⟩ := one
    refine ⟨x,hx,⟨y,(Finset.mem_sdiff.1 hy).1⟩,fun hm ↦ ?_,⟨u,hu,leak,hcap⟩,ey⟩
    exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_image.2 ⟨_,hm,rfl⟩)
  choose depart before arrive after bridge edge using crossData
  have default (x : C) : Nonempty (ClosedNominalMode G C m d x.1) := by
    by_cases hx : ({x} : Finset C) = Finset.univ
    · let j := Classical.choice nJ
      have e : origin j = x := Finset.mem_singleton.1 (hx ▸ Finset.mem_univ _)
      exact ⟨e ▸ base j⟩
    · let A : Cut := ⟨{x},Finset.singleton_nonempty x,hx⟩
      have eq : depart A = x := Finset.mem_singleton.1 (before A)
      exact ⟨eq ▸ bridge A⟩
  let idx : J ⊕ Cut → C := Sum.elim origin depart
  let modes (l : J ⊕ Cut) : ClosedNominalMode G C m d (idx l).1 :=
    match l with
    | .inl j => base j
    | .inr c => bridge c
  let select (x : C) (l : J ⊕ Cut) : ClosedNominalMode G C m d x.1 :=
    if eq : idx l = x then eq ▸ modes l else Classical.choice (default x)
  have own (l : J ⊕ Cut) : select (idx l) l = modes l := by simp only [select,dite_eq_left rfl]
  let k (x : C) (l : J ⊕ Cut) (t : C) := successor G (select x l).1 t.1
  let r (x : C) (l : J ⊕ Cut) (i : I) := reward G (select x l).1 i
  let v (x : C) (l : J ⊕ Cut) : ℝ := match l with
    | .inl j => if origin j = x then p j else 0
    | .inr _ => 0
  have vp (x : C) (l : J ⊕ Cut) : 0 ≤ v x l := by
    cases l with
    | inl j => simp only [v]; split_ifs <;> first | exact (hp j).le | exact le_rfl
    | inr _ => exact le_rfl
  have initial (f : C → J ⊕ Cut → ℝ) :
      (∑ x, ∑ l, v x l*f x l) = ∑ j, p j*f (origin j) (.inl j) := by
    simp only [Fintype.sum_sum_type,v,zero_mul,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have vm : ∑ x, ∑ l, v x l = 1 := by
    simpa only [mul_one] using (initial (fun _ _ ↦ 1)).trans (by simpa only [mul_one] using pm)
  have vFlow (t : C) : (∑ x, ∑ l, v x l*k x l t) = ∑ l, v t l := by
    rw [initial (fun x l ↦ k x l t)]
    have left : (∑ j, p j*k (origin j) (.inl j) t) = ∑ j, p j*successor G (w j) t.1 := by
      apply Finset.sum_congr rfl
      intro j _
      change p j*successor G (select (idx (.inl j)) (.inl j)).1 t.1 = _
      rw [own]
      rfl
    rw [left]
    have eq := flow t.1
    simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero] at eq
    simp only [Fintype.sum_sum_type,v,Finset.sum_const_zero,add_zero]
    rw [← eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : origin j = t
    · have e : s j = t.1 := congrArg Subtype.val h
      simp [h,e]
    · have e : s j ≠ t.1 := fun e ↦ h (Subtype.ext e)
      simp only [ite_eq_right h,ite_eq_right e,mul_zero]
  have graph : FiniteMarkov.CrossesCuts (fun x t ↦ ∑ l, k x l t) := by
    intro A ha hA
    let cut : Cut := ⟨A,ha,hA⟩
    refine ⟨depart cut,before cut,arrive cut,after cut,?_⟩
    have e : k (depart cut) (.inr cut) (arrive cut) = successor G (bridge cut).1 (arrive cut).1 := by
      unfold k
      change successor G (select (idx (.inr cut)) (.inr cut)).1 _ = _
      rw [own]
      rfl
    exact ((edge cut).trans_eq e.symm).trans_le
      (Finset.single_le_sum (f := fun l ↦ k (depart cut) l (arrive cut))
        (fun l _ ↦ (select _ l).successor_nonneg _) (Finset.mem_univ (Sum.inr cut : J ⊕ Cut)))
  let mix := min 1 (ε/(2*(G.rewardBound+1)))
  have hR : 0 ≤ G.rewardBound := G.rewardBound_nonneg
  have mpos : 0 < mix := lt_min zero_lt_one (div_pos he (by positivity))
  obtain ⟨q,π,hq,hqm,hπ,hπm,cross,inv,close⟩ :=
    explore_balanced_occupation k r v (fun x l t ↦ (select x l).successor_nonneg t.1)
      (fun x l ↦ (select x l).successor_sum) vp vm vFlow graph G.rewardBound mix mpos
      (min_le_left _ _) (fun x l i ↦ (select x l).reward_bound i)
  let D : MenuSchedule G C m d :=
    { Label := J ⊕ Cut, mode := select, p := q, π := π, pPos := hq, pMass := hqm,
      πPos := hπ, πMass := hπm, cross := cross, invariant := inv }
  refine ⟨D,fun i ↦ ?_⟩
  have eq : (∑ x, ∑ l, v x l*r x l i) = b i := by
    rw [initial]
    refine (Finset.sum_congr rfl (fun j _ ↦ ?_)).trans (pay i)
    change p j*reward G (select (idx (.inl j)) (.inl j)).1 i = _
    rw [own]
    rfl
  have bound := close i
  rw [eq] at bound
  have small : 2*G.rewardBound*mix ≤ ε := by
    have ed := (le_div_iff₀ (show 0 < 2*(G.rewardBound+1) by positivity)).1
      (min_le_right (1:ℝ) (ε/(2*(G.rewardBound+1))))
    change mix*(2*(G.rewardBound+1)) ≤ ε at ed
    linarith only [ed,mpos.le]
  exact bound.trans small

#print axioms represented_menu_schedule

end
end DeterministicGame.RegionalOccupation
