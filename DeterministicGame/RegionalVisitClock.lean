module

public import DeterministicGame.RegionalTailAccounting

/-! # Bounded corrections for deterministic schedules at state visits -/

@[expose] public section

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- The mean-zero discrepancy is summed only over the residual part of a
period. This is a bounded public account. -/
def visitCorrection (L : ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  -(∑ k ∈ Finset.range (n%L), u k)

theorem visitCorrection_step (L : ℕ) (hL : 0 < L) (u : ℕ → ℝ)
    (zero : ∑ k ∈ Finset.range L, u k = 0) (n : ℕ) :
    visitCorrection L u (n+1) - visitCorrection L u n = -u (n%L) := by
  have bound := Nat.mod_lt n hL
  have eq : (n+1)%L = (n%L+1)%L := by
    rw [Nat.add_mod n 1, Nat.add_mod (n%L) 1, Nat.mod_mod]
  unfold visitCorrection
  rw [eq]
  by_cases short : n%L+1 < L
  · rw [Nat.mod_eq_of_lt short,Finset.sum_range_succ]
    ring
  · have last : n%L+1 = L := by omega
    rw [last,Nat.mod_self,Finset.range_zero,Finset.sum_empty,neg_zero,zero_sub]
    rw [← last,Finset.sum_range_succ] at zero
    linarith only [zero]

theorem visitCorrection_bound (L : ℕ) (hL : 0 < L) (u : ℕ → ℝ) (n : ℕ) :
    |visitCorrection L u n| ≤ ∑ k ∈ Finset.range L, |u k| := by
  rw [visitCorrection,abs_neg]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mod_lt n hL).le)
      (fun k _ _ ↦ abs_nonneg (u k)))

variable {I S : Type} {G : Game I S}

/-- A visit counter reads completed public stages only. The update is
deterministic, even off the support of the prescribed strategy. -/
def visits [DecidableEq S] (h : G.History) (skip : ℕ) (s : S) : ℕ :=
  ((h.past.drop skip).map Sigma.fst).count s

theorem visits_extend [DecidableEq S] (h : G.History) (skip : ℕ) (hs : skip ≤ h.length)
    (a : G.JointAction h.current) (t : S) (ok : G.transition h.current a t ≠ 0) (s : S) :
    visits (h.extend a t ok) skip s = visits h skip s + (if s = h.current then 1 else 0) := by
  simp only [visits,Game.History.past_extend,List.drop_append_of_le_length hs,List.map_append,
    List.map_cons,List.map_nil,List.count_append,List.count_cons,List.count_nil,zero_add,
    beq_iff_eq]
  by_cases e : s = h.current <;> simp [e, eq_comm]

variable [Fintype S]

/-- The summed local corrections change only at the state played at this
date. This removes the scheduling discrepancy pathwise, including at an
unsupported action that triggers an alarm. -/
theorem visitPot_step [DecidableEq S] (L : S → ℕ) (hL : ∀ s, 0 < L s)
    (u : S → ℕ → ℝ) (zero : ∀ s, ∑ k ∈ Finset.range (L s), u s k = 0)
    (h : G.History) (skip : ℕ) (hs : skip ≤ h.length)
    (a : G.JointAction h.current) (t : S) (ok : G.transition h.current a t ≠ 0) :
    (∑ s, visitCorrection (L s) (u s) (visits (h.extend a t ok) skip s)) -
      (∑ s, visitCorrection (L s) (u s) (visits h skip s)) =
        -u h.current (visits h skip h.current % L h.current) := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single h.current]
  · rw [visits_extend h skip hs a t ok,ite_eq_left rfl]
    exact visitCorrection_step _ (hL _) _ (zero _) _
  · intro s _ neq
    rw [visits_extend h skip hs a t ok,ite_eq_right neq,add_zero,sub_self]
  · simp

theorem visitPot_bound [DecidableEq S] (L : S → ℕ) (hL : ∀ s, 0 < L s)
    (u : S → ℕ → ℝ) (h : G.History) (skip : ℕ) :
    |∑ s, visitCorrection (L s) (u s) (visits h skip s)| ≤
      ∑ s, ∑ k ∈ Finset.range (L s), |u s k| :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ ↦ visitCorrection_bound (L s) (hL s) (u s) _)

#print axioms visitCorrection_step
#print axioms visitPot_step
#print axioms visitPot_bound

end
end DeterministicGame.RegionalOccupation
