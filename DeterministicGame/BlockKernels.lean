module

public import DeterministicGame.BlockTurns

/-! # Decision and padding kernels for the prize encoding -/

@[expose] public section

open StochasticGame MeasureTheory

namespace DeterministicGame

noncomputable section

variable {I S : Type}
variable (G : Game I S) (next : G.Stage → S) (d : ℕ)
  (schedule : G.Stage → Fin (d + 1) → Option I)
  (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))

local notation "E" => encoded G next d schedule
local notation "proj" => projectProfile G next d schedule hnext
local notation "enc" => encodeHistory G next d schedule hnext
local notation "turn" => blockTurn G next d schedule hnext
local notation "prefix" => blockPrefix G next d schedule

/-- The choice at an encoded decision is equivalent to the source choice. -/
def mappedActions (h : G.History) :
    G.JointAction h.current ≃ (E).JointAction (enc h).val.current := by
  let k := enc h
  change _ ≃ (E).JointAction k.val.current
  exact k.property.1.symm ▸ decisionActions G next d schedule h.current

theorem mappedActions_apply (h : G.History) (a : G.JointAction h.current) :
    mappedActions G next d schedule hnext h a =
      (enc h).property.1.symm ▸ decisionActions G next d schedule h.current a := by
  let k := enc h
  have cast_apply (q : BlockState G d) (hq : q = .inl h.current) :
      (hq.symm ▸ decisionActions G next d schedule h.current :
          G.JointAction h.current ≃ (E).JointAction q) a =
        (hq.symm ▸ decisionActions G next d schedule h.current a) := by
    subst q
    rfl
  exact cast_apply k.val.current k.property.1

theorem blockTurn_zero (h : G.History) (a : G.JointAction h.current) :
    turn 0 ⟨h, a⟩ = ⟨(enc h).val, mappedActions G next d schedule hnext h a⟩ := by
  have hf : frameAction G next d ⟨h.current, a⟩ 0 (Nat.zero_le d) =
      decisionActions G next d schedule h.current a := by
    funext i
    cases i <;> rfl
  rw [mappedActions_apply]
  change (⟨(enc h).val, _⟩ : (E).Turn) = ⟨(enc h).val, _⟩
  apply congrArg (Sigma.mk (enc h).val)
  exact congrArg (fun u : (E).JointAction (.inl h.current) ↦
    (enc h).property.1.symm ▸ u) hf

/-- The next state within a committed block is fixed by the current turn. -/
theorem block_transition (n : Fin (d + 1)) (x : G.Turn) :
    (E).transition (turn n x).1.current (turn n x).2 =
      PMF.pure (frame G next d x.stage (n.val + 1)) := by
  let k := prefix x.stage (enc x.1).val (enc x.1).property.1 n.val (by omega)
  change (E).transition k.val.current (k.property.symm ▸ frameAction
    G next d x.stage n.val (Nat.lt_succ_iff.mp n.isLt)) = _
  apply congrArg PMF.pure
  have h (s : BlockState G d) (hs : s = frame G next d x.stage n.val) :
      advance G next d s (hs.symm ▸ frameAction G next d x.stage n.val
        (Nat.lt_succ_iff.mp n.isLt)) = frame G next d x.stage (n.val + 1) := by
    subst s
    exact advance_frame G next d x.stage n.val (Nat.lt_succ_iff.mp n.isLt)
  exact h k.val.current k.property

theorem block_transition_ne_zero (n : Fin (d + 1)) (x : G.Turn) :
    (E).transition (turn n x).1.current (turn n x).2
      (frame G next d x.stage (n.val + 1)) ≠ 0 := by
  rw [block_transition G next d schedule hnext n x, PMF.pure_apply_self]
  exact one_ne_zero

theorem block_next_history (n : Fin (d + 1)) (x : G.Turn) :
    (turn n x).1.extend (turn n x).2 (frame G next d x.stage (n.val + 1))
      (block_transition_ne_zero G next d schedule hnext n x) =
    (prefix x.stage (enc x.1).val (enc x.1).property.1
      (n.val + 1) (Nat.lt_succ_iff.mp n.isLt |> Nat.succ_le_succ)).val := by
  rfl


variable [Fintype I]

theorem encoded_initialTurn (π : (E).Profile) (h : G.History) :
    (E).initialTurn (enc h).val π = (G.initialTurn h (proj π)).map (turn 0) := by
  classical
  let e := mappedActions G next d schedule hnext h
  have hmass (a : G.JointAction h.current) :
      (E).jointPMF π (enc h).val (e a) = G.jointPMF (proj π) h a := by
    dsimp only [e]
    rw [mappedActions_apply]
    exact decision_mass G next d schedule hnext π h a
  have hmap : (E).jointPMF π (enc h).val = (G.jointPMF (proj π) h).map e := by
    apply PMF.ext
    intro y
    obtain ⟨a, rfl⟩ := e.surjective y
    rw [hmass, PMF.map_apply]
    simp only [e.injective.eq_iff, tsum_ite_eq']
  rw [Game.initialTurn, Game.initialTurn, hmap, PMF.map_comp, PMF.map_comp]
  congr 1
  funext a
  exact (blockTurn_zero G next d schedule hnext h a).symm

#print axioms blockTurn_zero
#print axioms encoded_initialTurn

/-- Padding has a single joint action, so its distribution is a point mass. -/
theorem padding_initialTurn (π : (E).Profile) (h : (E).History)
    (z : G.Stage) (u : Fin d) (hc : h.current = .inr (z, u))
    (a : (E).JointAction h.current) :
    (E).initialTurn h π = PMF.pure ⟨h, a⟩ := by
  classical
  have subs : Subsingleton ((E).JointAction h.current) := by
    have action_subs (s : BlockState G d) (hs : s = .inr (z,u)) :
        Subsingleton ((E).JointAction s) := by
      subst s
      refine ⟨fun f g ↦ ?_⟩
      funext i
      cases i <;> exact (Subsingleton.elim (α := Unit) _ _)
    exact action_subs _ hc
  have hmass : (E).jointPMF π h = PMF.pure a := by
    apply PMF.ext
    intro b
    have hb : b = a := subs.allEq b a
    subst b
    rw [PMF.pure_apply_self]
    have hs := ((E).jointPMF π h).tsum_coe
    rw [tsum_eq_single a (fun b hb ↦ (hb (subs.allEq b a)).elim)] at hs
    exact hs
  rw [Game.initialTurn, hmass, PMF.pure_map]

theorem nextTurn_padding (π : (E).Profile) (n : Fin (d + 1)) (hn : n.val < d)
    (x : G.Turn) :
    (E).nextTurn π (turn n x) =
      PMF.pure (turn ⟨n.val + 1, Nat.succ_lt_succ hn⟩ x) := by
  rw [nextTurn_of_pure (E) π (turn n x) _ (block_transition G next d schedule hnext n x)
    (block_transition_ne_zero G next d schedule hnext n x)]
  let m : Fin (d + 1) := ⟨n.val + 1, Nat.succ_lt_succ hn⟩
  have hh : (turn n x).1.extend (turn n x).2 (frame G next d x.stage (n.val + 1))
      (block_transition_ne_zero G next d schedule hnext n x) = (turn m x).1 :=
    block_next_history G next d schedule hnext n x
  rw [hh]
  apply padding_initialTurn G next d schedule π _ x.stage ⟨n.val, hn⟩
  let k := prefix x.stage (enc x.1).val (enc x.1).property.1
    (n.val + 1) (by omega)
  change k.val.current = _
  exact k.property.trans (dite_eq_left hn)

theorem nextTurn_end (π : (E).Profile) (x : G.Turn) :
    (E).nextTurn π (turn (Fin.last d) x) =
      (G.nextTurn (proj π) x).map (turn 0) := by
  let n := Fin.last d
  have hp : G.transition x.1.current x.2 = PMF.pure (next x.stage) := hnext x.stage
  have ht : G.transition x.1.current x.2 (next x.stage) ≠ 0 := by
    rw [hp, PMF.pure_apply_self]
    exact one_ne_zero
  rw [nextTurn_of_pure (E) π (turn n x) _
    (block_transition G next d schedule hnext n x)
    (block_transition_ne_zero G next d schedule hnext n x)]
  rw [block_next_history G next d schedule hnext n x]
  rw [nextTurn_of_pure G (proj π) x _ hp ht]
  rw [← encoded_initialTurn G next d schedule hnext π]
  congr 1
  exact (encodeHistory_extend G next d schedule hnext x.1 x.2 (next x.stage) ht).symm

#print axioms nextTurn_padding
#print axioms nextTurn_end

end

end DeterministicGame
