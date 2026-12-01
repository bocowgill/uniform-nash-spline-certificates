module

public import DeterministicGame.AuditGame

/-! # Canonical public histories of the two-date transition simulator -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.TransitionSimulation

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S) (K L M : ℝ)
local notation "E" => game G K L M

def decisionAction (s : S) (a : G.JointAction s) : (E).JointAction (decide G s)
  | none => ()
  | some i => a i

def auditAction (z : G.Stage) (t : Successor G z) (b : I → Report S) :
    (E).JointAction (inspect G z)
  | none => t
  | some i => b i

theorem decisionAction_eta (s : S) (a : (E).JointAction (decide G s)) :
    decisionAction G K L M s (fun i ↦ a (some i)) = a := by
  funext i
  cases i <;> rfl

theorem auditAction_eta (z : G.Stage) (a : (E).JointAction (inspect G z)) :
    auditAction G K L M z (a none) (fun i ↦ a (some i)) = a := by
  funext i
  cases i <;> rfl

theorem next_decisionAction (s : S) (a : G.JointAction s) :
    next G (decide G s) (decisionAction G K L M s a) = inspect G ⟨s, a⟩ := rfl

theorem next_auditAction (z : G.Stage) (t : Successor G z) (b : I → Report S)
    (hb : ∀ i, b i = none) :
    next G (inspect G z) (auditAction G K L M z t b) = decide G t := by
  unfold next
  exact ite_eq_left hb

theorem next_auditAction_called (z : G.Stage) (t : Successor G z) (b : I → Report S)
    (hb : ¬ ∀ i, b i = none) :
    next G (inspect G z) (auditAction G K L M z t b) = settle G (z, t, b) := by
  unfold next
  exact ite_eq_right hb

/-- Only a decision date records a physical action. -/
def decodeStage (x : (E).Stage) : Option G.Stage :=
  match x with
  | ⟨.inl s, a⟩ => some ⟨s, fun i ↦ a (some i)⟩
  | ⟨.inr _, _⟩ => none

/-- Append a simulator action and its unique successor to a public record. -/
def extend (h : (E).History) (a : (E).JointAction h.current) : (E).History :=
  h.extend a (next G h.current a) (by
    change PMF.pure (next G h.current a) (next G h.current a) ≠ 0
    rw [PMF.pure_apply_self]
    exact one_ne_zero)

theorem extend_length (h : (E).History) (a : (E).JointAction h.current) :
    (extend G K L M h a).length = h.length + 1 :=
  Game.History.length_extend _ _ _ _

/-- The simulator history just after one physical action has been observed. -/
def appendDecision (s : S) (a : G.JointAction s) (h : (E).History)
    (hs : h.current = decide G s) :
    {k : (E).History // k.current = inspect G ⟨s, a⟩} :=
  ⟨extend G K L M h (hs.symm ▸ decisionAction G K L M s a), by
    change next G h.current (hs.symm ▸ decisionAction G K L M s a) = _
    generalize h.current = t at hs ⊢
    subst t
    rfl⟩

theorem appendDecision_decode (s : S) (a : G.JointAction s) (h : (E).History)
    (hs : h.current = decide G s) :
    (appendDecision G K L M s a h hs).val.past.filterMap (decodeStage G K L M) =
      h.past.filterMap (decodeStage G K L M) ++ [⟨s, a⟩] := by
  simp only [appendDecision, extend, Game.History.past_extend, List.filterMap_append]
  have hd (t : State G) (ht : t = decide G s) :
      (decodeStage G K L M) ⟨t, ht.symm ▸ decisionAction G K L M s a⟩ =
        some ⟨s, a⟩ := by
    subst t
    rfl
  rw [List.filterMap_cons, hd h.current hs]
  rfl

/-- Append an audit at which every player passes. -/
def appendPass (z : G.Stage) (t : Successor G z) (h : (E).History)
    (hs : h.current = inspect G z) : {k : (E).History // k.current = decide G t} :=
  ⟨extend G K L M h (hs.symm ▸ auditAction G K L M z t (fun _ ↦ none)), by
    change next G h.current (hs.symm ▸ auditAction G K L M z t (fun _ ↦ none)) = _
    generalize h.current = u at hs ⊢
    subst u
    exact next_auditAction G K L M z t _ (fun _ ↦ rfl)⟩

theorem appendPass_decode (z : G.Stage) (t : Successor G z) (h : (E).History)
    (hs : h.current = inspect G z) :
    (appendPass G K L M z t h hs).val.past.filterMap (decodeStage G K L M) =
      h.past.filterMap (decodeStage G K L M) := by
  simp only [appendPass, extend, Game.History.past_extend, List.filterMap_append]
  have hn : (decodeStage G K L M) ⟨h.current,
      hs.symm ▸ auditAction G K L M z t (fun _ ↦ none)⟩ = none := by
    generalize h.current = u at hs ⊢
    subst u
    rfl
  simp [hn]

/-- Canonical simulator histories contain only audits with no bet. -/
abbrev DecisionHistory (h : G.History) :=
  {k : (E).History // k.current = decide G h.current ∧
    k.past.filterMap (decodeStage G K L M) = h.past}

/-- Each feasible physical history embeds, including a history that a
particular strategy profile assigns probability zero. -/
def encodeHistory (h : G.History) : DecisionHistory G K L M h := by
  rcases h with ⟨⟨xs, s⟩, hf⟩
  induction xs using List.reverseRecOn generalizing s with
  | nil => exact ⟨Game.History.initial (decide G s), rfl, rfl⟩
  | append_singleton xs z ih =>
    have parts := (Game.RawHistory.feasiblePast_append_singleton_iff G xs z s).mp hf
    let k := ih z.1 parts.1
    let a := appendDecision G K L M z.1 z.2 k.val k.property.1
    let p := appendPass G K L M z ⟨s, parts.2⟩ a.val a.property
    refine ⟨p.val, p.property, ?_⟩
    change p.val.past.filterMap (decodeStage G K L M) = xs ++ [z]
    rw [appendPass_decode]
    exact (appendDecision_decode G K L M z.1 z.2 k.val k.property.1).trans
      (congrArg (· ++ [z]) k.property.2)

theorem encodeHistory_injective :
    Function.Injective (fun h ↦ (encodeHistory G K L M h).val) := by
  intro h k he
  have hp : h.past = k.past :=
    (encodeHistory G K L M h).property.2.symm.trans
      ((congrArg (fun r ↦ r.past.filterMap (decodeStage G K L M)) he).trans
        (encodeHistory G K L M k).property.2)
  have hs : h.current = k.current := Sum.inl.inj
    ((encodeHistory G K L M h).property.1.symm.trans
      ((congrArg Game.History.current he).trans (encodeHistory G K L M k).property.1))
  rcases h with ⟨⟨xs, s⟩, hf⟩
  rcases k with ⟨⟨ys, t⟩, hg⟩
  change xs = ys at hp
  change s = t at hs
  subst ys
  subst t
  rfl

theorem encodeHistory_initial (s : S) :
    (encodeHistory G K L M (Game.History.initial s)).val =
      Game.History.initial (decide G s) := by
  simp [encodeHistory, Game.History.initial]

/-- The audit after the specified physical action at a canonical history. -/
def inspectHistory (h : G.History) (a : G.JointAction h.current) :
    {k : (E).History // k.current = inspect G ⟨h.current, a⟩} :=
  let k := encodeHistory G K L M h
  appendDecision G K L M h.current a k.val k.property.1

set_option backward.isDefEq.respectTransparency false in
theorem encodeHistory_extend (h : G.History) (a : G.JointAction h.current) (t : S)
    (ht : G.transition h.current a t ≠ 0) :
    (encodeHistory G K L M (h.extend a t ht)).val =
      (appendPass G K L M ⟨h.current, a⟩ ⟨t, ht⟩
        (inspectHistory G K L M h a).val (inspectHistory G K L M h a).property).val := by
  rcases h with ⟨⟨xs, s⟩, hf⟩
  change G.JointAction s at a
  simp only [inspectHistory, encodeHistory, Game.History.extend, Game.History.current,
    Game.History.past]
  rw [List.reverseRecOn_concat]

#print axioms encodeHistory_injective
#print axioms encodeHistory_extend
#print axioms next_auditAction_called

end

end DeterministicGame.TransitionSimulation
