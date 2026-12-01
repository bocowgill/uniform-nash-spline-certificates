module

public import DeterministicGame.RegionalVisitClock

/-! # Deterministic visit scheduling for arbitrary real simplex weights -/

@[expose] public section

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def nextVisit (p : J → ℝ) (n : ℕ) (c : J → ℕ) : J :=
  if e : ∃ j, (c j : ℝ) < ((n:ℝ)+1)*p j then Classical.choose e
  else Classical.choice ‹Nonempty J›

/-- Counts in a deterministic schedule. A visit advances a mode whose
count is below its target for the next visit. -/
def visitCounts (p : J → ℝ) : ℕ → J → ℕ
  | 0 => fun _ ↦ 0
  | n+1 => fun j ↦ visitCounts p n j + if j = nextVisit p n (visitCounts p n) then 1 else 0

def visitMode (p : J → ℝ) (n : ℕ) : J := nextVisit p n (visitCounts p n)

theorem visitCounts_succ (p : J → ℝ) (n : ℕ) (j : J) :
    visitCounts p (n+1) j = visitCounts p n j + (if j = visitMode p n then 1 else 0) := rfl

theorem sum_visitCounts (p : J → ℝ) (n : ℕ) : ∑ j, visitCounts p n j = n := by
  induction n with
  | zero => simp [visitCounts]
  | succ n ih => simp [visitCounts_succ,Finset.sum_add_distrib,ih]

private theorem visitMode_deficit (p : J → ℝ) (mass : ∑ j, p j = 1) (n : ℕ) :
    (visitCounts p n (visitMode p n) : ℝ) < ((n:ℝ)+1)*p (visitMode p n) := by
  have ex : ∃ j, (visitCounts p n j : ℝ) < ((n:ℝ)+1)*p j := by
    by_contra! contrary
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ contrary j)
    simp only [← Finset.mul_sum,mass,mul_one,← Nat.cast_sum,sum_visitCounts] at h
    linarith only [h]
  simpa only [visitMode,nextVisit,dite_eq_left ex] using Classical.choose_spec ex

/-- The discrepancy for every label is bounded for all visit counts.
The bound is independent of the arithmetic of the desired weights. -/
theorem visitCounts_discrepancy (p : J → ℝ) (mass : ∑ j, p j = 1)
    (nonneg : ∀ j, 0 ≤ p j) (n : ℕ) (j : J) :
    |(visitCounts p n j : ℝ)-(n:ℝ)*p j| ≤ Fintype.card J := by
  let D (n : ℕ) (j : J) := (visitCounts p n j : ℝ)-(n:ℝ)*p j
  have above (n : ℕ) : ∀ j, D n j ≤ 1 := by
    induction n with
    | zero => intro j; simp [D,visitCounts]
    | succ n ih =>
      intro j
      dsimp only [D]
      rw [Nat.cast_succ,visitCounts_succ,Nat.cast_add]
      by_cases e : j = visitMode p n
      · rw [ite_eq_left e,Nat.cast_one,e]
        linarith only [visitMode_deficit p mass n]
      · rw [ite_eq_right e,Nat.cast_zero,add_zero]
        have h := ih j
        dsimp only [D] at h
        linarith only [h,nonneg j]
  have sumZero : ∑ k, D n k = 0 := by
    simp only [D,Finset.sum_sub_distrib,← Nat.cast_sum,sum_visitCounts,← Finset.mul_sum,mass,mul_one,sub_self]
  have below : - (Fintype.card J:ℝ) ≤ D n j := by
    have h := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ ↦ above n k)
    have e := Finset.add_sum_erase (s := Finset.univ) (D n) (Finset.mem_univ j)
    rw [sumZero] at e
    have card : ((Finset.univ.erase j).card:ℝ) ≤ Fintype.card J :=
      Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset _ _))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    linarith only [e,h,card]
  have atLeast : (1:ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_pos (α := J)
  exact abs_le.2 ⟨below,(above n j).trans atLeast⟩

/-- A bounded correction for a sequence of centered mode rewards. -/
def weightedCorrection (p u : J → ℝ) (n : ℕ) : ℝ :=
  ∑ j, ((n:ℝ)*p j-(visitCounts p n j : ℝ))*u j

theorem weightedCorrection_step (p u : J → ℝ) (zero : ∑ j, p j*u j = 0) (n : ℕ) :
    weightedCorrection p u (n+1) - weightedCorrection p u n = -u (visitMode p n) := by
  unfold weightedCorrection
  rw [← Finset.sum_sub_distrib]
  have term (j : J) :
      (((↑(n+1):ℝ)*p j-(visitCounts p (n+1) j : ℝ))*u j -
        ((n:ℝ)*p j-(visitCounts p n j : ℝ))*u j) =
        p j*u j - (if j = visitMode p n then u j else 0) := by
    rw [Nat.cast_succ,visitCounts_succ,Nat.cast_add]
    split_ifs <;> push_cast <;> ring
  simp only [term,Finset.sum_sub_distrib,zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_sub]

theorem weightedCorrection_bound (p u : J → ℝ) (mass : ∑ j, p j = 1)
    (nonneg : ∀ j, 0 ≤ p j) (n : ℕ) :
    |weightedCorrection p u n| ≤ (Fintype.card J:ℝ) * ∑ j, |u j| := by
  unfold weightedCorrection
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (visitCounts_discrepancy p mass nonneg n j) (abs_nonneg _)

#print axioms visitCounts_discrepancy
#print axioms weightedCorrection_step
#print axioms weightedCorrection_bound

end
end DeterministicGame.RegionalOccupation
