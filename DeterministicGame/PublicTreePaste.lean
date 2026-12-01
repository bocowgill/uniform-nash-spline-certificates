module

public import DeterministicGame.PublicTimeout
public import DeterministicGame.ContinuationShift

/-! # Pasting actual continuation strategies on public stopping trees -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame

variable {I S : Type} {G : Game I S}

/-- Feasible extensions of a history, including that history itself. -/
inductive Descends (h : G.History) : G.History → Prop
  | self : Descends h h
  | extend {k : G.History} (hk : Descends h k) (o : PublicOutcome G k) :
      Descends h (o.history G)

namespace Descends

theorem length_le {h k : G.History} (hk : Descends h k) : h.length ≤ k.length := by
  induction hk with
  | self => exact le_rfl
  | extend _ _ ih => exact ih.trans (by simp [PublicOutcome.history])

theorem trans {h k l : G.History} (hk : Descends h k) (kl : Descends k l) : Descends h l := by
  induction kl with
  | self => exact hk
  | extend _ o ih => exact ih.extend o

private theorem history_ext {h k : G.History} (hp : h.past = k.past) (hc : h.current = k.current) :
    h = k := by
  apply Subtype.ext
  rcases h with ⟨⟨_, _⟩, _⟩
  rcases k with ⟨⟨_, _⟩, _⟩
  exact congrArg₂ Game.RawHistory.mk hp hc

/-- The final transition determines its predecessor, even at histories of
zero probability under the profile. -/
theorem predecessor_unique {h k : G.History} (a : PublicOutcome G h) (b : PublicOutcome G k)
    (e : a.history G = b.history G) : h = k := by
  have p := congrArg Game.History.past e
  change h.past ++ [⟨h.current, a.1⟩] = k.past ++ [⟨k.current, b.1⟩] at p
  obtain ⟨hp, hs⟩ := List.append_singleton_inj.mp p
  exact history_ext hp (congrArg Sigma.fst hs)

private theorem last {h l : G.History} (p : Descends h l) :
    h = l ∨ ∃ (k : G.History) (o : PublicOutcome G k), Descends h k ∧ o.history G = l := by
  cases p with
  | self => exact Or.inl rfl
  | extend p o => exact Or.inr ⟨_, o, p, rfl⟩

theorem same_depth {h k l : G.History} (hl : Descends h l) (kl : Descends k l)
    (depth : h.length = k.length) : h = k := by
  induction hl with
  | self =>
    rcases last kl with he | ⟨u, o, kk, he⟩
    · exact he.symm
    · have le := kk.length_le
      rw [← he] at depth
      simp only [PublicOutcome.history, Game.History.length_extend] at depth
      omega
  | @extend l hl o ih =>
    rcases last kl with he | ⟨u, p, kk, he⟩
    · have le := hl.length_le
      rw [he] at depth
      simp only [PublicOutcome.history, Game.History.length_extend] at depth
      omega
    · have e := predecessor_unique o p he.symm
      exact ih (e.symm ▸ kk)

theorem outcome_injective (h : G.History) : Function.Injective (PublicOutcome.history G (h := h)) := by
  intro a b e
  have hp := congrArg Game.History.past e
  have hs : (⟨h.current, a.1⟩ : G.Stage) = ⟨h.current, b.1⟩ :=
    (List.append_singleton_inj.mp hp).2
  have ha : a.1 = b.1 := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  rcases a with ⟨a, t⟩
  rcases b with ⟨b, u⟩
  change a = b at ha
  subst b
  have ht : t = u := Subtype.ext (congrArg Game.History.current e)
  subst u
  rfl

theorem unique_child {h k : G.History} {a b : PublicOutcome G h}
    (ak : Descends (a.history G) k) (bk : Descends (b.history G) k) : a = b :=
  outcome_injective h (same_depth ak bk (by simp [PublicOutcome.history]))

end Descends

namespace PublicTree

noncomputable section

/-- At a branch prescribe the original move, then select the child using
the recorded public outcome. At a leaf use its designated continuation. -/
def paste {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (π : T.Leaf → G.Profile) : G.Profile :=
  match T with
  | .leaf _ => π ()
  | .branch h child => by
    classical
    exact fun i k ↦ if e : ∃ o : PublicOutcome G h, Descends (o.history G) k then
      (child (Classical.choose e)).paste σ (fun l ↦ π ⟨Classical.choose e, l⟩) i k
      else σ i k

theorem paste_branch_here {h : G.History} (child : ∀ o : PublicOutcome G h, PublicTree G (o.history G))
    (σ : G.Profile) (π : (branch h child).Leaf → G.Profile) (i : I) :
    (branch h child).paste σ π i h = σ i h := by
  classical
  have hn : ¬∃ o : PublicOutcome G h, Descends (o.history G) h := by
    rintro ⟨o, ho⟩
    have he := ho.length_le
    simp [PublicOutcome.history] at he
  simp only [paste, dite_eq_right hn]

theorem paste_branch_child {h k : G.History}
    (child : ∀ o : PublicOutcome G h, PublicTree G (o.history G))
    (σ : G.Profile) (π : (branch h child).Leaf → G.Profile) (i : I)
    (o : PublicOutcome G h) (hk : Descends (o.history G) k) :
    (branch h child).paste σ π i k = (child o).paste σ (fun l ↦ π ⟨o,l⟩) i k := by
  classical
  let existsO : ∃ o : PublicOutcome G h, Descends (o.history G) k := ⟨o, hk⟩
  have he : Classical.choose existsO = o := Descends.unique_child (Classical.choose_spec existsO) hk
  simp only [paste, dite_eq_left existsO]
  exact congrArg (fun u ↦ (child u).paste σ (fun l ↦ π ⟨u,l⟩) i k) he

theorem terminal_descends {h : G.History} (T : PublicTree G h) (l : T.Leaf) :
    Descends h (T.terminal l) := by
  induction T with
  | leaf => exact Descends.self
  | branch h child ih =>
    exact (Descends.self.extend l.1).trans (ih l.1 l.2)

theorem paste_terminal {h k : G.History} (T : PublicTree G h) (σ : G.Profile)
    (π : T.Leaf → G.Profile) (l : T.Leaf) (hk : Descends (T.terminal l) k) (i : I) :
    T.paste σ π i k = π l i k := by
  induction T with
  | leaf => cases l; rfl
  | branch h child ih =>
    change Descends ((child l.1).terminal l.2) k at hk
    rw [paste_branch_child child σ π i l.1 (((child l.1).terminal_descends l.2).trans hk)]
    exact ih l.1 (fun L ↦ π ⟨l.1,L⟩) l.2 hk

theorem restrict_congr_descends {h : G.History} (T : PublicTree G h) (i : I)
    (π σ : G.Strategy i) (agree : ∀ k, Descends h k → π k = σ k) :
    T.restrict i π = T.restrict i σ := by
  induction T with
  | leaf => rfl
  | branch h child ih =>
    change (π h, fun o ↦ (child o).restrict i π) = (σ h, fun o ↦ (child o).restrict i σ)
    congr 1
    · exact agree h Descends.self
    · funext o
      exact ih o (fun k hk ↦ agree k ((Descends.self.extend o).trans hk))

theorem restrict_paste {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (π : T.Leaf → G.Profile) (i : I) :
    T.restrict i (T.paste σ π i) = T.restrict i (σ i) := by
  induction T with
  | leaf => rfl
  | branch h child ih =>
    change ((branch h child).paste σ π i h,
      fun o ↦ (child o).restrict i ((branch h child).paste σ π i)) =
      (σ i h, fun o ↦ (child o).restrict i (σ i))
    congr 1
    · exact paste_branch_here child σ π i
    · funext o
      exact ((child o).restrict_congr_descends i _ _ (fun k hk ↦ paste_branch_child child σ π i o hk)).trans
        (ih o (fun l ↦ π ⟨o,l⟩))

end

end PublicTree
end DeterministicGame
