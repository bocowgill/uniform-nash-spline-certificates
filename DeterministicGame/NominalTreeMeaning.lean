module

public import DeterministicGame.NominalTreePrice
public import DeterministicGame.PublicTreeImplementation

/-! # Realizing nominal tree costs on feasible public histories -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

/-- The terminal meaning of a finite nominal tree derivation. -/
structure NominalTreeMeaning (G : Game I S) (M : ℝ) (m : I → S → ℝ) (h : G.History)
    (w : I → ℝ) (cost : ℝ) where
  tree : PublicTree G h
  prescription : G.Profile
  bad : Finset tree.Leaf
  value : tree.Leaf → I → ℝ
  cap : tree.Leaf → I → ℝ
  timeout : ∀ l ∈ bad,
    value l = (fun i ↦ m i (tree.terminal l).current) ∧
    cap l = (fun i ↦ m i (tree.terminal l).current)
  good : ∀ l ∉ bad, ∃ C : Finset S, (tree.terminal l).current ∈ C ∧
    (value l, cap l) ∈ regionalMenu G 0 M C m
  cost_eq : cost = (∑ l ∈ bad, tree.leafMass (tree.restrictProfile prescription) l) +
    ∑ i, (w i - tree.mean (tree.restrictProfile prescription) (fun l ↦ value l i))
  deviation : ∀ i (τ : G.Strategy i),
    tree.mean (tree.restrictProfile (G.revise prescription i τ)) (fun l ↦ cap l i) ≤ w i

private def fullOutcome {h : G.History} (o : PublicOutcome G h) : TreeOutcome G h.current :=
  (o.1,o.2.1)

open scoped Classical in
private theorem outcome_mean {h : G.History} (σ : G.Profile)
    (x : StateProduct G h.current) (agree : ∀ i, x i = σ i (Game.History.initial h.current))
    (f : TreeOutcome G h.current → ℝ) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass x o * f (fullOutcome o)) =
      nominalTreeMean G h.current σ f := by
  classical
  rw [Fintype.sum_sigma]
  unfold nominalTreeMean
  apply Finset.sum_congr rfl
  intro a _
  change _ = (∏ j, σ j (Game.History.initial h.current) (a j)).toReal *
    (∑ t, (G.transition h.current a t).toReal * f (a,t))
  rw [ENNReal.toReal_prod]
  simp only [PublicTree.outcomeMass, fullOutcome, agree, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0))
    (by simp : ∀ t, t ∈ Finset.univ.filter (fun t ↦ G.transition h.current a t ≠ 0) ↔
      G.transition h.current a t ≠ 0) (fun t ↦ (G.transition h.current a t).toReal * f (a,t))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : G.transition h.current a t = 0 <;> simp [ht]

open scoped Classical in
private theorem nominal_ceiling_ignores_own (s : S) (σ : G.Profile) (i : I)
    (τ : G.Strategy i) (f : TreeOutcome G s → ℝ) :
    nominalTreeCeiling G s (G.revise σ i τ) f i = nominalTreeCeiling G s σ f i := by
  classical
  unfold nominalTreeCeiling oneStepUpper statePure
  congr 1
  funext b
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact congrArg (fun r : G.Strategy j ↦ (r (Game.History.initial s) (a j)).toReal)
    (Game.revise_other G σ τ (i := i) (j := j) (Finset.ne_of_mem_erase hj))

private def setMove (i : I) (h : G.History) (x : PMF (G.Action i h.current)) (τ : G.Strategy i) :
    G.Strategy i := by
  classical
  exact fun k ↦ if e : h = k then e ▸ x else τ k

omit [Fintype I] [Fintype S] in
private theorem setMove_here (i : I) (h : G.History) (x : PMF (G.Action i h.current)) (τ : G.Strategy i) :
    setMove i h x τ h = x := by
  simp [setMove]

open scoped Classical in
private theorem mean_bad {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    (bad : Finset T.Leaf) :
    T.mean σ (fun l ↦ if l ∈ bad then 1 else 0) = ∑ l ∈ bad, T.leafMass σ l := by
  classical
  have filter : (Finset.univ : Finset T.Leaf).filter (fun l ↦ l ∈ bad) = bad := by ext l; simp
  simp only [PublicTree.mean, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, filter]

/-- Every derivation of a nominal tree cost represents a public finite
strategy prefix with the same accounting cost and all unilateral ceilings. -/
theorem NominalTreeCost.realizes {M : ℝ} {m : I → S → ℝ} {s w cost}
    (derivation : NominalTreeCost G M m s w cost) :
    ∀ h : G.History, h.current = s → Nonempty (NominalTreeMeaning G M m h w cost) := by
  classical
  induction derivation with
  | @timeout s w hw =>
    intro h hh
    let T := PublicTree.leaf (G := G) h
    let σ : G.Profile := Classical.choice inferInstance
    refine ⟨⟨T, σ, Finset.univ, (fun _ i ↦ m i s), (fun _ i ↦ m i s),
      ?_, ?_, ?_, ?_⟩⟩
    · intro l _
      exact ⟨by cases hh; rfl, by cases hh; rfl⟩
    · intro l hl
      exact (hl (Finset.mem_univ l)).elim
    · simp only [PublicTree.sum_leafMass, PublicTree.mean_const]
    · intro i τ
      rw [PublicTree.mean_const]
      exact hw i
  | @good s w C z hs hz hw cap =>
    intro h hh
    let T := PublicTree.leaf (G := G) h
    let σ : G.Profile := Classical.choice inferInstance
    refine ⟨⟨T, σ, ∅, (fun _ ↦ z.1), (fun _ ↦ z.2), ?_, ?_, ?_, ?_⟩⟩
    · simp
    · intro l _
      exact ⟨C, hh.symm ▸ hs, hz⟩
    · simp only [Finset.sum_empty, zero_add, PublicTree.mean_const]
    · intro i τ
      rw [PublicTree.mean_const]
      exact cap i
  | @branch s w σ Z v hw cap child ih =>
    intro h hh
    subst s
    let R (o : PublicOutcome G h) := Classical.choice
      (ih (fullOutcome o) (o.history G) rfl)
    let T := PublicTree.branch h (fun o ↦ (R o).tree)
    let near (i : I) := setMove i h (σ i (Game.History.initial h.current)) (σ i)
    let shim := PublicTree.branch h (fun o ↦ PublicTree.leaf (o.history G))
    let pref := shim.paste near (fun l ↦ (R l.1).prescription)
    let bad := (Finset.univ : Finset T.Leaf).filter (fun l ↦ l.2 ∈ (R l.1).bad)
    let b (l : T.Leaf) := (R l.1).value l.2
    let d (l : T.Leaf) := (R l.1).cap l.2
    have rootEq (j : I) : pref j h = σ j (Game.History.initial h.current) := by
      dsimp only [pref, shim]
      rw [PublicTree.paste_branch_here]
      exact setMove_here ..
    have childEq (o : PublicOutcome G h) (k : G.History) (hk : Descends (o.history G) k) (j : I) :
        pref j k = (R o).prescription j k := by
      dsimp only [pref, shim]
      rw [PublicTree.paste_branch_child _ _ _ _ o hk]
      rfl
    have prefixBranch (o : PublicOutcome G h) :
        (R o).tree.restrictProfile pref = (R o).tree.restrictProfile (R o).prescription :=
      funext (fun j ↦ (R o).tree.restrict_congr_descends j _ _ (fun k hk ↦ childEq o k hk j))
    refine ⟨⟨T, pref, bad, b, d, ?_, ?_, ?_, ?_⟩⟩
    · intro l hl
      exact (R l.1).timeout l.2 (Finset.mem_filter.1 hl).2
    · intro l hl
      exact (R l.1).good l.2 (fun he ↦ hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩))
    · let x := fun j ↦ pref j h
      let q (o : PublicOutcome G h) :=
        ∑ l ∈ (R o).bad, (R o).tree.leafMass ((R o).tree.restrictProfile (R o).prescription) l
      let u (o : PublicOutcome G h) (i : I) :=
        (R o).tree.mean ((R o).tree.restrictProfile (R o).prescription) (fun l ↦ (R o).value l i)
      have bmean (i : I) : T.mean (T.restrictProfile pref) (fun l ↦ b l i) =
          ∑ o, PublicTree.outcomeMass x o * u o i := by
        dsimp only [T]
        rw [PublicTree.mean_branch]
        change (∑ o, PublicTree.outcomeMass x o *
          (R o).tree.mean ((R o).tree.restrictProfile pref) (fun l ↦ (R o).value l i)) = _
        simp only [prefixBranch, u]
      have qmean : (∑ l ∈ bad, T.leafMass (T.restrictProfile pref) l) =
          ∑ o, PublicTree.outcomeMass x o * q o := by
        rw [← mean_bad]
        dsimp only [T]
        rw [PublicTree.mean_branch]
        apply Finset.sum_congr rfl
        intro o _
        congr 1
        have he : (fun j ↦ ((PublicTree.branch h (fun o ↦ (R o).tree)).restrictProfile pref j).2 o)
            = (R o).tree.restrictProfile (R o).prescription := prefixBranch o
        rw [he]
        dsimp only [q]
        rw [← mean_bad]
        congr 1
        funext l
        have hm : (⟨o,l⟩ : T.Leaf) ∈ bad ↔ l ∈ (R o).bad :=
          ⟨fun h ↦ (Finset.mem_filter.1 h).2,
            fun h ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact (h₂ (hm.mp h₁)).elim
        · exact (h₁ (hm.mpr h₂)).elim
        · rfl

      rw [qmean]
      simp only [bmean]
      have eqV (o : PublicOutcome G h) : v (fullOutcome o) = q o +
          ∑ i, (Z (fullOutcome o) i - u o i) := (R o).cost_eq
      have normWt : (∑ o, PublicTree.outcomeMass x o) = 1 := PublicTree.sum_outcomeMass x
      have eq (f : TreeOutcome G h.current → ℝ) := outcome_mean σ x rootEq f
      simp only [← eq, eqV, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (PublicOutcome G h))) (t := (Finset.univ : Finset I))
        (f := fun o i ↦ PublicTree.outcomeMass x o * Z (fullOutcome o) i),
        Finset.sum_comm (s := (Finset.univ : Finset (PublicOutcome G h))) (t := (Finset.univ : Finset I))
        (f := fun o i ↦ PublicTree.outcomeMass x o * u o i)]
      ring
    · intro i τ
      let revised := G.revise pref i τ
      let τ₀ := setMove i (Game.History.initial h.current) (τ h) τ
      let x := fun j ↦ revised j h
      have revRoot (j : I) : x j = (G.revise σ i τ₀) j (Game.History.initial h.current) := by
        by_cases hj : j = i
        · subst j
          dsimp only [x, revised]
          rw [Game.revise_same, Game.revise_same]
          exact (setMove_here i (Game.History.initial h.current) (τ h) τ).symm
        · dsimp only [x, revised]
          rw [Game.revise_other _ _ _ hj, Game.revise_other _ _ _ hj]
          exact rootEq j
      have devEq (o : PublicOutcome G h) :
          (R o).tree.restrictProfile revised =
            (R o).tree.restrictProfile (G.revise (R o).prescription i τ) := by
        funext j
        apply (R o).tree.restrict_congr_descends
        intro k hk
        by_cases hj : j = i
        · subst j
          simp only [revised, Game.revise_same]
        · simp only [revised, Game.revise_other _ _ _ hj]
          exact childEq o k hk j
      change T.mean (T.restrictProfile revised) (fun l ↦ d l i) ≤ _
      dsimp only [T]
      rw [PublicTree.mean_branch]
      change (∑ o, PublicTree.outcomeMass x o * (R o).tree.mean
        ((R o).tree.restrictProfile revised) (fun l ↦ (R o).cap l i)) ≤ _
      calc
        _ ≤ ∑ o, PublicTree.outcomeMass x o * Z (fullOutcome o) i := by
          apply Finset.sum_le_sum
          intro o _
          rw [devEq]
          exact mul_le_mul_of_nonneg_left ((R o).deviation i τ) (PublicTree.outcomeMass_nonneg x o)
        _ = nominalTreeMean G h.current (G.revise σ i τ₀) (fun a ↦ Z a i) := outcome_mean _ x revRoot (fun a ↦ Z a i)
        _ ≤ nominalTreeCeiling G h.current (G.revise σ i τ₀) (fun a ↦ Z a i) i :=
          nominalTreeMean_le_ceiling G _ _ _ _
        _ ≤ w i := by rw [nominal_ceiling_ignores_own]; exact cap i

#print axioms NominalTreeCost.realizes

end
end DeterministicGame.RegionalOccupation
