module

public import DeterministicGame.AdaptiveActionLaw

/-! # The growing pre-action filtration of the adaptive game -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace DeterministicGame.RelativeRows

noncomputable section

variable {I S : Type} {G : Game I S}

private theorem predecessor_unique (h k : G.History)
    (a : G.JointAction h.current) (b : G.JointAction k.current)
    (t u : S) (ht : G.transition h.current a t ≠ 0) (hu : G.transition k.current b u ≠ 0)
    (eq : h.extend a t ht = k.extend b u hu) : h = k := by
  have hp := congrArg Game.History.past eq
  rw [Game.History.past_extend, Game.History.past_extend] at hp
  obtain ⟨hpre, hlast⟩ := List.append_inj' hp (by rfl : [Sigma.mk h.current a].length =
    [Sigma.mk k.current b].length)
  have hcur : h.current = k.current :=
    congrArg Sigma.fst (List.singleton_inj.mp hlast)
  apply Subtype.ext
  rcases h with ⟨⟨xs,s⟩,_⟩
  rcases k with ⟨⟨ys,t⟩,_⟩
  exact congrArg₂ Game.RawHistory.mk hpre hcur

/-- Recover the predecessor from an extended public record. At a root
record use the record itself. -/
def previousRecord (h : G.History) : G.History := by
  classical
  exact if ex : ∃ k : G.History, ∃ (b : G.JointAction k.current) (u : S)
    (hu : G.transition k.current b u ≠ 0), k.extend b u hu = h then Classical.choose ex
    else h

theorem previousRecord_extend (k : G.History) (b : G.JointAction k.current) (u : S)
    (hu : G.transition k.current b u ≠ 0) :
    previousRecord (k.extend b u hu) = k := by
  classical
  have he : ∃ h : G.History, ∃ (a : G.JointAction h.current) (t : S)
      (ht : G.transition h.current a t ≠ 0), h.extend a t ht = k.extend b u hu :=
    ⟨k, b, u, hu, rfl⟩
  rw [previousRecord, dite_eq_left he]
  obtain ⟨a,t,ht,he'⟩ := Classical.choose_spec he
  exact predecessor_unique _ k a b t u ht hu he'

private theorem earlier_record_of_coherent (ω : ℕ → G.Turn)
    (consistent : ∀ n, CoherentTurn (ω n) (ω (n+1))) :
    ∀ (n j : ℕ), j ≤ n → previousRecord^[n-j] (ω n).1 = (ω j).1 := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl
  | succ n ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · rw [Nat.sub_self, Function.iterate_zero_apply]
    · have hle : j ≤ n := Nat.lt_succ_iff.1 hj'
      obtain ⟨t, ht, he⟩ := consistent n
      have hh : previousRecord (ω (n+1)).1 = (ω n).1 := by
        rw [he, previousRecord_extend]
      rw [show n+1-j = (n-j)+1 by omega, Function.iterate_succ_apply, hh]
      exact ih j hle

variable [Fintype I] [Fintype S] (G)

/-- The sequence of public pre-action records. -/
def preActionPath (ω : ℕ → G.Turn) : ℕ → G.History := fun n ↦ (ω n).1

/-- The filtration revealing these records in order, before each current move. -/
def preActionFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → G.Turn)) where
  seq n := (Filtration.piLE (X := fun _ : ℕ ↦ G.History) n).comap (preActionPath G)
  mono' _ _ h := MeasurableSpace.comap_mono (Filtration.piLE.mono h)
  le' n := (MeasurableSpace.comap_mono (Filtration.piLE.le n)).trans
    ((Measurable.of_eval (f := preActionPath G) (fun n ↦
      (measurable_of_countable (fun t : G.Turn ↦ t.1)).comp (measurable_pi_apply n))).comap_le)

theorem preActionFiltration_eq (n : ℕ) :
    preActionFiltration G n = MeasurableSpace.comap
      (fun ω : ℕ → G.Turn ↦ fun t : Finset.Iic n ↦ (ω t).1) inferInstance := by
  change (Filtration.piLE (X := fun _ : ℕ ↦ G.History) n).comap (preActionPath G) = _
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.comap_comp]
  rfl

theorem recordedHistoryInfo_le_preAction (n : ℕ) :
    recordedHistoryInfo G n ≤ preActionFiltration G n := by
  rw [preActionFiltration_eq]
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hA
  let t : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  exact ⟨(fun z : Finset.Iic n → G.History ↦ z t) ⁻¹' B,
    (measurable_pi_apply t) hB, rfl⟩

variable {G} {θ : ℝ≥0∞}
variable (Q : RelativeRows G θ) (hθ : θ < 1) (σ : G.Profile)

/-- For the adaptive law, conditioning on the growing collection of
pre-action records agrees with conditioning on the latest full record. -/
theorem condExp_preAction_eq_record (h : G.History) (n : ℕ)
    (f : (ℕ → G.Turn) → ℝ) (hf : Integrable f (Q.lawFrom hθ h σ)) :
    let μ := Q.lawFrom hθ h σ
    μ[f | preActionFiltration G n] =ᵐ[μ] μ[f | recordedHistoryInfo G n] := by
  intro μ
  let record (ω : ℕ → G.Turn) := (ω n).1
  let recover (k : G.History) (j : Finset.Iic n) := previousRecord^[n - j] k
  have hrecover : Measurable recover := measurable_of_countable _
  have hpref : (fun ω : ℕ → G.Turn ↦ fun j : Finset.Iic n ↦ (ω j).1) =ᵐ[μ]
      fun ω ↦ recover (record ω) := by
    filter_upwards [Q.ae_coherent_turns hθ σ h] with ω hω
    funext j
    exact (earlier_record_of_coherent ω hω n j (Finset.mem_Iic.mp j.2)).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((preActionFiltration G).le n) hf
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono (recordedHistoryInfo_le_preAction G n)).aestronglyMeasurable)).symm
  intro A hA _
  rw [preActionFiltration_eq] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let A' := record ⁻¹' (recover ⁻¹' B)
  have hA' : MeasurableSet[recordedHistoryInfo G n] A' :=
    ⟨_, hrecover hB, rfl⟩
  have he : ((fun ω : ℕ → G.Turn ↦ fun j : Finset.Iic n ↦ (ω j).1) ⁻¹' B) =ᵐ[μ] A' := by
    filter_upwards [hpref] with ω hω
    change ((fun j : Finset.Iic n ↦ (ω j).1) ∈ B) = (recover (record ω) ∈ B)
    rw [hω]
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact setIntegral_condExp ((recordedHistoryInfo_le_preAction G n).trans
    ((preActionFiltration G).le n)) hf hA'

open scoped Classical in
/-- Predicting the physical successor in the actual growing public
pre-action filtration averages over the independent current moves. -/
theorem condExp_next_state_preAction (h : G.History) (n : ℕ) (t : S) :
    let μ := Q.lawFrom hθ h σ
    μ[(fun ω ↦ ({y : G.Turn | y.1.current = t} : Set G.Turn).indicator
      (1 : G.Turn → ℝ) (ω (n+1))) | preActionFiltration G n] =ᵐ[μ]
      fun ω ↦ ∑ a, (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal := by
  intro μ
  let f (ω : ℕ → G.Turn) := ({y : G.Turn | y.1.current = t} : Set G.Turn).indicator
    (1 : G.Turn → ℝ) (ω (n+1))
  have hf : Integrable f μ := by
    have hm : Measurable f :=
      (measurable_const.indicator (by trivial)).comp (measurable_pi_apply (n+1))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases hd : (ω (n+1)).1.current = t <;> simp [f, hd]
  exact (Q.condExp_preAction_eq_record hθ σ h n f hf).trans
    (Q.condExp_next_state_given_record hθ σ h n t)

private theorem measurable_state_in (A : Finset S) {j n : ℕ} (hjn : j ≤ n) :
    MeasurableSet[preActionFiltration G n] {ω : ℕ → G.Turn | (ω j).1.current ∈ A} := by
  rw [preActionFiltration_eq]
  let t : Finset.Iic n := ⟨j, Finset.mem_Iic.mpr hjn⟩
  let B : Set (Finset.Iic n → G.History) := {z | (z t).current ∈ A}
  have hh : MeasurableSet {k : G.History | k.current ∈ A} := by trivial
  have heval : Measurable (fun z : Finset.Iic n → G.History ↦ z t) :=
    measurable_pi_apply t
  have hB : MeasurableSet B := heval hh
  exact ⟨B, hB, rfl⟩

set_option maxHeartbeats 800000 in
open scoped Classical in
/-- Lévy's crossing criterion in the actual pre-action filtration.
The conditional hazard integrates over the current independent product. -/
theorem ae_state_cut_iff_hazard (h : G.History) (A B : Finset S) :
    let μ := Q.lawFrom hθ h σ
    let crossing (n : ℕ) :=
      {ω : ℕ → G.Turn | (ω n).1.current ∈ A ∧ (ω (n+1)).1.current ∈ B}
    ∀ᵐ ω ∂μ, ω ∈ Filter.limsup crossing atTop ↔
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        if (ω n).1.current ∈ A then ∑ t ∈ B, ∑ a,
          (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal else 0)
        atTop atTop := by
  classical
  intro μ crossing
  let C : ℕ → Set (ℕ → G.Turn)
    | 0 => ∅
    | n + 1 => crossing n
  have hC (n : ℕ) : MeasurableSet[preActionFiltration G n] (C n) := by
    cases n with
    | zero => simp [C]
    | succ n =>
      exact (measurable_state_in (G := G) A (Nat.le_succ n)).inter
        (measurable_state_in (G := G) B (le_rfl : n+1 ≤ n+1))
  have hpred (n : ℕ) :
      μ[(C (n+1)).indicator (1 : (ℕ → G.Turn) → ℝ) | preActionFiltration G n] =ᵐ[μ]
      fun ω ↦ if (ω n).1.current ∈ A then ∑ t ∈ B, ∑ a,
        (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal else 0 := by
    let f (t : S) (ω : ℕ → G.Turn) :=
      ({w : G.Turn | w.1.current = t} : Set G.Turn).indicator (1 : G.Turn → ℝ) (ω (n+1))
    let D := {ω : ℕ → G.Turn | (ω n).1.current ∈ A}
    have hf (t : S) : Integrable (f t) μ := by
      have hm : Measurable (f t) :=
        (measurable_const.indicator (by trivial)).comp (measurable_pi_apply (n+1))
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      by_cases hd : (ω (n+1)).1.current = t <;> simp [f, hd]
    have hfun : (∑ t ∈ B, f t) = fun ω ↦ ∑ t ∈ B, f t ω := by
      funext ω
      exact Finset.sum_apply ω B f
    have hg : Integrable (∑ t ∈ B, f t) μ := by
      rw [hfun]
      exact integrable_finsetSum B (fun t _ ↦ hf t)
    have hD : MeasurableSet[preActionFiltration G n] D := measurable_state_in A le_rfl
    have eq : (C (n+1)).indicator (1 : (ℕ → G.Turn) → ℝ) =
        D.indicator (∑ t ∈ B, f t) := by
      funext ω
      have hsum : (∑ t ∈ B, f t ω) = if (ω (n+1)).1.current ∈ B then 1 else 0 := by
        have hh (t : S) : f t ω = if (ω (n+1)).1.current = t then 1 else 0 := by
          by_cases he : (ω (n+1)).1.current = t <;> simp [f, he]
        simp only [hh, Finset.sum_ite_eq]
      by_cases ha : (ω n).1.current ∈ A <;>
        by_cases hb : (ω (n+1)).1.current ∈ B <;> simp [C, crossing, D, ha, hb, hfun, hsum]
    rw [eq]
    refine (condExp_indicator hg hD).trans ?_
    have hs := condExp_finsetSum (μ := μ) (m := preActionFiltration G n) (s := B)
      (fun t _ ↦ hf t)
    have hall : ∀ᵐ ω ∂μ, ∀ t,
        (μ[f t | preActionFiltration G n]) ω = ∑ a,
          (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal :=
      ae_all_iff.2 (fun t ↦ Q.condExp_next_state_preAction hθ σ h n t)
    filter_upwards [hs, hall] with ω hω hvals
    by_cases ha : (ω n).1.current ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ D from ha), ite_eq_left ha, hω, Finset.sum_apply]
      exact Finset.sum_congr rfl (fun t _ ↦ hvals t)
    · rw [Set.indicator_of_notMem (show ω ∉ D from ha), ite_eq_right ha]
  have hc := ae_mem_limsup_atTop_iff (ℱ := preActionFiltration G) μ hC
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (μ[(C (n+1)).indicator (1 : (ℕ → G.Turn) → ℝ) | preActionFiltration G n]) ω =
      if (ω n).1.current ∈ A then ∑ t ∈ B, ∑ a,
        (G.jointPMF σ (ω n).1 a).toReal * (Q.row (ω n).1 a t).toReal else 0 :=
    ae_all_iff.2 hpred
  have hlim : Filter.limsup crossing atTop = Filter.limsup C atTop := by
    convert (limsup_nat_add C 1) using 1
  filter_upwards [hc, hall] with ω hcω hpω
  rw [hlim, hcω]
  simp only [hpω]

#print axioms condExp_preAction_eq_record
#print axioms condExp_next_state_preAction
#print axioms ae_state_cut_iff_hazard

end

end DeterministicGame.RelativeRows
