module

public import DeterministicGame.UnitPrizeGame

/-! # Public histories of the one-prize game

Every source decision determines a full public block in the new game.
Its padding contains no new strategic observations.
-/

@[expose] public section

open StochasticGame

namespace DeterministicGame

variable {I S : Type} (G : Game I S) (next : G.Stage → S) (d : ℕ)
  (schedule : G.Stage → Fin (d + 1) → Option I)

local notation "E" => encoded G next d schedule

/-- Forget intervening dates when reading the simulated public history. -/
def decodeStage (t : (E).Stage) : Option G.Stage :=
  match t with
  | ⟨.inl s, a⟩ => some (extractAction G (s := s) a)
  | ⟨.inr _, _⟩ => none

theorem decode_frame_stage (z : G.Stage) (n : ℕ) (hn : n ≤ d) :
    decodeStage G next d schedule
      ⟨frame G next d z n, frameAction G next d z n hn⟩ =
      if n = 0 then some z else none := by
  cases n with
  | zero => cases z; rfl
  | succ k =>
    have hk : k < d := hn
    have hs : frame G next d z (k + 1) = .inr (z, ⟨k, hk⟩) := dite_eq_left hk
    generalize frameAction G next d z (k + 1) hn = a
    revert a
    rw [hs]
    intro a
    rfl

/-- After observing the selected source action, append the designated prefix
of the prize block, including all the publicly determined padding. -/
noncomputable def blockPrefix (z : G.Stage) (h : (E).History)
    (hs : h.current = .inl z.1) :
    (n : ℕ) → n ≤ d + 1 → {k : (E).History // k.current = frame G next d z n}
  | 0, _ => ⟨h, hs⟩
  | n + 1, hn =>
    let k := blockPrefix z h hs n (by omega)
    let a : (E).JointAction k.val.current := k.property.symm ▸
      frameAction G next d z n (by omega)
    let t := frame G next d z (n + 1)
    ⟨k.val.extend a t (by
      have ht : (E).transition k.val.current a = PMF.pure t := by
        change PMF.pure (advance G next d k.val.current a) = PMF.pure t
        apply congrArg PMF.pure
        have move (q : BlockState G d) (hq : q = frame G next d z n) :
            advance G next d q (hq.symm ▸ frameAction G next d z n (by omega)) = t := by
          subst q
          exact advance_frame G next d z n (by omega)
        exact move k.val.current k.property
      rw [ht, PMF.pure_apply_self]
      exact one_ne_zero), rfl⟩

theorem blockPrefix_length (z : G.Stage) (h : (E).History) (hs : h.current = .inl z.1)
    (n : ℕ) (hn : n ≤ d + 1) :
    (blockPrefix G next d schedule z h hs n hn).val.length = h.length + n := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih =>
    simp only [blockPrefix, Game.History.length_extend]
    rw [ih (by omega)]
    omega

#print axioms decode_frame_stage
#print axioms blockPrefix_length

/-- On a complete block, decoding appends exactly one source action. -/
theorem blockPrefix_decode (z : G.Stage) (h : (E).History) (hs : h.current = .inl z.1)
    (n : ℕ) (hn : n ≤ d + 1) :
    (blockPrefix G next d schedule z h hs n hn).val.past.filterMap
        (decodeStage G next d schedule) =
      h.past.filterMap (decodeStage G next d schedule) ++ if n = 0 then [] else [z] := by
  induction n with
  | zero => simp [blockPrefix]
  | succ n ih =>
    let k := blockPrefix G next d schedule z h hs n (by omega)
    have hd (q : BlockState G d) (hq : q = frame G next d z n) :
        decodeStage G next d schedule
          ⟨q, hq.symm ▸ frameAction G next d z n (by omega)⟩ =
          if n = 0 then some z else none := by
      subst q
      exact decode_frame_stage G next d schedule z n (by omega)
    have hdec := hd k.val.current k.property
    simp only [blockPrefix, Game.History.past_extend, List.filterMap_append]
    change k.val.past.filterMap (decodeStage G next d schedule) ++
      List.filterMap (decodeStage G next d schedule)
        [⟨k.val.current, k.property.symm ▸ frameAction G next d z n (by omega)⟩] = _
    rw [show k.val.past.filterMap (decodeStage G next d schedule) = _ from ih (by omega)]
    cases n <;> simp_all

/-- The full source history embeds into the prize game, with its current
decision state and its entire decoded record preserved. -/
abbrev EncodedHistory (h : G.History) :=
  {k : (E).History // k.current = .inl h.current ∧
    k.past.filterMap (decodeStage G next d schedule) = h.past}

noncomputable def encodeHistory
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (h : G.History) : EncodedHistory G next d schedule h := by
  rcases h with ⟨⟨xs, s⟩, hf⟩
  induction xs using List.reverseRecOn generalizing s with
  | nil => exact ⟨Game.History.initial (.inl s), rfl, rfl⟩
  | append_singleton xs z ih =>
    have parts := (Game.RawHistory.feasiblePast_append_singleton_iff G xs z s).mp hf
    have hprev := parts.1
    have hs := parts.2
    let k := ih z.1 hprev
    have hsucc : next z = s := by
      classical
      change G.transition z.1 z.2 s ≠ 0 at hs
      rw [hnext z] at hs
      by_contra hneq
      apply hs
      simp [PMF.pure_apply, Ne.symm hneq]
    let p := blockPrefix G next d schedule z k.val k.property.1 (d + 1) le_rfl
    refine ⟨p.val, ?_, ?_⟩
    · change p.val.current = .inl s
      simpa [hsucc] using p.property
    · change p.val.past.filterMap (decodeStage G next d schedule) = xs ++ [z]
      have hp := blockPrefix_decode G next d schedule z k.val k.property.1 (d + 1) le_rfl
      have hk : k.val.past.filterMap (decodeStage G next d schedule) = xs := k.property.2
      refine hp.trans ?_
      simpa only [ite_eq_right (Nat.succ_ne_zero d)] using congrArg (· ++ [z]) hk

theorem encodeHistory_injective
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z)) :
    Function.Injective (fun h ↦ (encodeHistory G next d schedule hnext h).val) := by
  intro h k eq
  have he : (.inl h.current : BlockState G d) = .inl k.current :=
    (encodeHistory G next d schedule hnext h).property.1.symm.trans
      ((congrArg Game.History.current eq).trans
        (encodeHistory G next d schedule hnext k).property.1)
  have hp : h.past = k.past :=
    (encodeHistory G next d schedule hnext h).property.2.symm.trans
      ((congrArg (fun p ↦ p.past.filterMap (decodeStage G next d schedule)) eq).trans
        (encodeHistory G next d schedule hnext k).property.2)
  obtain ⟨⟨hpast, hcur⟩, _⟩ := h
  obtain ⟨⟨kpast, kcur⟩, _⟩ := k
  change hpast = kpast at hp
  injection he with hc
  change hcur = kcur at hc
  subst kpast
  subst kcur
  rfl

#print axioms blockPrefix_decode
#print axioms encodeHistory_injective

/-- Read a prize-game policy at the encoded decision histories. -/
noncomputable def projectPolicy
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (i : I) (π : (E).Strategy (some i)) : G.Strategy i :=
  fun h ↦
    let k := encodeHistory G next d schedule hnext h
    Eq.mp (congrArg (fun s ↦ PMF (BlockAction G d (some i) s)) k.property.1) (π k.val)

/-- A source deviation acts at each encoded decision history. The prize-game
policy at histories outside that image is unrestricted. -/
noncomputable def liftPolicy
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (i : I) (π : (E).Strategy (some i)) (τ : G.Strategy i) :
    (E).Strategy (some i) := by
  classical
  intro k
  by_cases h : ∃ p, (encodeHistory G next d schedule hnext p).val = k
  · let p := Classical.choose h
    have hp := Classical.choose_spec h
    have hc : k.current = .inl p.current :=
      (congrArg Game.History.current hp).symm.trans
        (encodeHistory G next d schedule hnext p).property.1
    exact Eq.mp (congrArg (fun s ↦ PMF (BlockAction G d (some i) s)) hc.symm) (τ p)
  · exact π k

theorem project_liftPolicy
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (i : I) (π : (E).Strategy (some i)) (τ : G.Strategy i) :
    projectPolicy G next d schedule hnext i (liftPolicy G next d schedule hnext i π τ) = τ := by
  classical
  funext h
  let k := encodeHistory G next d schedule hnext h
  have hex : ∃ p, (encodeHistory G next d schedule hnext p).val = k.val := ⟨h, rfl⟩
  have hc : Classical.choose hex = h :=
    encodeHistory_injective G next d schedule hnext (Classical.choose_spec hex)
  let F := fun s ↦ PMF (BlockAction G d (some i) s)
  have roundtrip (p : G.History) (eq : p = h) (he : k.val.current = .inl p.current) :
      Eq.mp (congrArg F k.property.1) (Eq.mp (congrArg F he.symm) (τ p)) = τ h := by
    subst p
    have he' : he = k.property.1 := Subsingleton.elim _ _
    rw [he']
    exact cast_cast _ _ _
  let hp := Classical.choose_spec hex
  have hs : k.val.current = .inl (Classical.choose hex).current :=
    (congrArg Game.History.current hp).symm.trans
      (encodeHistory G next d schedule hnext (Classical.choose hex)).property.1
  unfold projectPolicy
  change Eq.mp (congrArg F k.property.1) (liftPolicy G next d schedule hnext i π τ k.val) = _
  rw [liftPolicy, dite_eq_left hex]
  exact roundtrip (Classical.choose hex) hc hs

#print axioms project_liftPolicy

/-- Project a full independently randomized profile to all source players. -/
noncomputable def projectProfile
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (π : (E).Profile) : G.Profile :=
  fun i ↦ projectPolicy G next d schedule hnext i (π (some i))

theorem project_revise
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (π : (E).Profile) (i : I) (τ : G.Strategy i) :
    projectProfile G next d schedule hnext
        ((E).revise π (some i) (liftPolicy G next d schedule hnext i (π (some i)) τ)) =
      G.revise (projectProfile G next d schedule hnext π) i τ := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [projectProfile, Game.revise_same]
    exact project_liftPolicy G next d schedule hnext i (π (some i)) τ
  · have hh : some j ≠ some i := fun eq ↦ h (Option.some.inj eq)
    simp only [projectProfile, Game.revise_other _ _ _ h, Game.revise_other _ _ _ hh]

#print axioms project_revise

theorem encodeHistory_initial
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (s : S) :
    (encodeHistory G next d schedule hnext (Game.History.initial s)).val =
      Game.History.initial (.inl s) := by
  simp [encodeHistory, Game.History.initial]

set_option backward.isDefEq.respectTransparency false in
theorem encodeHistory_extend
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (h : G.History) (a : G.JointAction h.current) (s : S)
    (hs : G.transition h.current a s ≠ 0) :
    (encodeHistory G next d schedule hnext (h.extend a s hs)).val =
      (blockPrefix G next d schedule ⟨h.current, a⟩
        (encodeHistory G next d schedule hnext h).val
        (encodeHistory G next d schedule hnext h).property.1 (d + 1) le_rfl).val := by
  rcases h with ⟨⟨xs, t⟩, hf⟩
  change G.JointAction t at a
  simp only [encodeHistory, Game.History.extend, Game.History.current, Game.History.past]
  rw [List.reverseRecOn_concat]

#print axioms encodeHistory_initial
#print axioms encodeHistory_extend

section JointLaws

variable [Fintype I]

/-- Adding the passive player's unique action gives a bijection on decisions. -/
def decisionActions (s : S) :
    G.JointAction s ≃ (E).JointAction (.inl s) where
  toFun a i := match i with
    | none => ()
    | some j => a j
  invFun a j := a (some j)
  left_inv _ := rfl
  right_inv a := by
    funext i
    cases i with
    | none =>
      change (() : Unit) = _
      exact Subsingleton.elim _ _
    | some _ => rfl

/-- Product masses at a decision are unchanged by adding the passive claimant. -/
theorem decision_mass
    (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))
    (π : (E).Profile) (h : G.History) (a : G.JointAction h.current) :
    let k := encodeHistory G next d schedule hnext h
    let b : (E).JointAction k.val.current :=
      k.property.1.symm ▸ decisionActions G next d schedule h.current a
    (E).jointPMF π k.val b =
      G.jointPMF (projectProfile G next d schedule hnext π) h a := by
  classical
  let k := encodeHistory G next d schedule hnext h
  suffices mass : ∀ (u : (E).History) (hu : u.current = .inl h.current),
      (E).jointPMF π u (hu.symm ▸ decisionActions G next d schedule h.current a) =
        ∏ i, (Eq.mp (congrArg (fun s ↦ PMF (BlockAction G d (some i) s)) hu)
          (π (some i) u)) (a i) by
    rw [Game.jointPMF_apply]
    exact mass k.val k.property.1
  intro u hu
  rw [Game.jointPMF_apply, Fintype.prod_option]
  have eq_some (j : I) :
      π (some j) u ((hu.symm ▸ decisionActions G next d schedule h.current a) (some j)) =
        (Eq.mp (congrArg (fun s ↦ PMF (BlockAction G d (some j) s)) hu)
          (π (some j) u)) (a j) := by
    have claim (w : BlockState G d) (hw : w = .inl h.current)
        (q : PMF (BlockAction G d (some j) w)) :
        q ((hw.symm ▸ decisionActions G next d schedule h.current a) (some j)) =
          (Eq.mp (congrArg (fun s ↦ PMF (BlockAction G d (some j) s)) hw) q) (a j) := by
      subst w
      rfl
    exact claim u.current hu (π (some j) u)
  have eq_none :
      π none u ((hu.symm ▸ decisionActions G next d schedule h.current a) none) = 1 := by
    have subs (t : BlockState G d) : Subsingleton (BlockAction G d none t) := by
      cases t <;> exact inferInstanceAs (Subsingleton Unit)
    let b : (E).Action none u.current :=
      (hu.symm ▸ decisionActions G next d schedule h.current a) none
    have hmass := (π none u).tsum_coe
    rw [tsum_eq_single b (fun y hy ↦ (hy ((subs u.current).allEq y b)).elim)] at hmass
    exact hmass
  rw [eq_none, one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ eq_some j

#print axioms decision_mass

end JointLaws

end DeterministicGame
