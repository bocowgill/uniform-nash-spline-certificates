module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Tactic

/-! # Exact convex decomposition in an integer slice of a cube -/

@[expose] public section

open Set Finset

namespace DeterministicGame.FiniteControl

noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The vertices of a unit cube with prescribed integer coordinate sum. -/
def binarySlice (n : ℕ) : Set (J → ℝ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ ∑ j, x j = n}

open scoped Classical in
def fractional (f : J → ℝ) : Finset J := Finset.univ.filter (fun j ↦ f j ∈ Set.Ioo 0 1)

omit [DecidableEq J] in
private theorem nonfractional_binary (f : J → ℝ) (box : ∀ j, f j ∈ Set.Icc 0 1)
    (j : J) (h : j ∉ fractional f) : f j = 0 ∨ f j = 1 := by
  have e : ¬ (0 < f j ∧ f j < 1) := by simpa only [fractional,mem_filter,Finset.mem_univ,true_and,Set.mem_Ioo] using h
  rcases not_and_or.1 e with h₀ | h₁
  · exact .inl ((le_of_not_gt h₀).antisymm (box j).1)
  · exact .inr ((box j).2.antisymm (le_of_not_gt h₁))

private theorem two_fractional (f : J → ℝ) (n : ℕ) (box : ∀ j, f j ∈ Set.Icc 0 1)
    (sum : ∑ j, f j = n) (i : J) (hi : i ∈ fractional f) :
    ∃ j, j ≠ i ∧ j ∈ fractional f := by
  classical
  by_contra! h
  let A := (Finset.univ.erase i).filter (fun j ↦ f j = 1)
  have e : (∑ j ∈ Finset.univ.erase i, f j) = (A.card:ℝ) := by
    have elem (j : J) (hj : j ∈ Finset.univ.erase i) : f j = if f j = 1 then 1 else 0 := by
      have z := nonfractional_binary f box j (h j (ne_of_mem_erase hj))
      rcases z with z | z <;> simp [z]
    rw [sum_congr rfl elem]
    simp only [A,← sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have lin := Finset.add_sum_erase (s := Finset.univ) f (Finset.mem_univ i)
  rw [sum,e] at lin
  have fi : 0 < f i ∧ f i < 1 := (Finset.mem_filter.1 hi).2
  have low : (A.card:ℝ) < n := by linarith only [lin,fi.1]
  have high : (n:ℝ) < (A.card:ℝ)+1 := by linarith only [lin,fi.2]
  have lo : A.card < n := by exact_mod_cast low
  have hi' : n < A.card+1 := by exact_mod_cast high
  omega

def simplexTransfer (f : J → ℝ) (i j : J) (v : ℝ) : J → ℝ :=
  fun k ↦ f k + (if k = i then v else 0) - (if k = j then v else 0)

private theorem simplexTransfer_sum (f : J → ℝ) (i j : J) (v : ℝ) :
    ∑ k, simplexTransfer f i j v k = ∑ k, f k := by
  simp only [simplexTransfer,sum_sub_distrib,sum_add_distrib,sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel_right]

private theorem transfer_limit (f : J → ℝ) (box : ∀ j, f j ∈ Set.Icc 0 1)
    (i j : J) (e : i ≠ j) (hi : i ∈ fractional f) (hj : j ∈ fractional f) :
    let v := min (1-f i) (f j)
    0 < v ∧
      (∀ k, simplexTransfer f i j v k ∈ Set.Icc 0 1) ∧
      (fractional (simplexTransfer f i j v)).card < (fractional f).card := by
  classical
  intro v
  have fi : 0 < f i ∧ f i < 1 := (mem_filter.1 hi).2
  have fj : 0 < f j ∧ f j < 1 := (mem_filter.1 hj).2
  have vpos : 0 < v := lt_min (sub_pos.2 fi.2) fj.1
  have vupper : v ≤ 1-f i := min_le_left _ _
  have vupper' : v ≤ f j := min_le_right _ _
  have newBox (k : J) : simplexTransfer f i j v k ∈ Set.Icc 0 1 := by
    by_cases h : k = i
    · subst k
      simp only [simplexTransfer,ite_true,ite_eq_right e,sub_zero,Set.mem_Icc]
      exact ⟨add_nonneg fi.1.le vpos.le,by linarith only [vupper]⟩
    by_cases h' : k = j
    · subst k
      simp only [simplexTransfer,ite_eq_right e.symm,ite_true,add_zero,Set.mem_Icc]
      exact ⟨sub_nonneg.2 vupper',by linarith only [fj.2,vpos.le]⟩
    simpa only [simplexTransfer,ite_eq_right h,ite_eq_right h',add_zero,sub_zero] using box k
  refine ⟨vpos,newBox,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_,?_⟩)⟩
  · intro k hk
    by_cases ki : k = i
    · exact ki.symm ▸ hi
    by_cases kj : k = j
    · exact kj.symm ▸ hj
    have hh := (Finset.mem_filter.1 hk).2
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_univ k, by simpa only [simplexTransfer,ite_eq_right ki,ite_eq_right kj,add_zero,sub_zero] using hh⟩
  · intro eq
    have ih : i ∈ fractional (simplexTransfer f i j v) := eq.symm ▸ hi
    have jh : j ∈ fractional (simplexTransfer f i j v) := eq.symm ▸ hj
    dsimp only [v] at ih jh
    rcases le_total (1-f i) (f j) with h | h
    · have hz : simplexTransfer f i j (min (1-f i) (f j)) i = 1 := by
        simp only [min_eq_left h,simplexTransfer,ite_true,ite_eq_right e,sub_zero]
        ring
      have hh := (Finset.mem_filter.1 ih).2
      rw [hz] at hh
      exact (lt_irrefl _ hh.2)
    · have hz : simplexTransfer f i j (min (1-f i) (f j)) j = 0 := by
        simp only [min_eq_right h,simplexTransfer,ite_eq_right e.symm,ite_true,add_zero,sub_self]
      have hh := (Finset.mem_filter.1 jh).2
      rw [hz] at hh
      exact (lt_irrefl _ hh.1)

/-- Greedy pair transfers suffice for exact convex reproduction. This
gives the local grid decomposition without an imported triangulation. -/
theorem unitSlice_mem_convexHull (n : ℕ) (f : J → ℝ)
    (box : ∀ j, f j ∈ Set.Icc 0 1) (sum : ∑ j, f j = n) :
    f ∈ convexHull ℝ (binarySlice n) := by
  classical
  generalize e : (fractional f).card = k
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    by_cases h : (fractional f).Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,ji,hj⟩ := two_fractional f n box sum i hi
      let u := min (1-f i) (f j)
      let v := min (1-f j) (f i)
      obtain ⟨pu,bu,su⟩ := transfer_limit f box i j ji.symm hi hj
      obtain ⟨pv,bv,sv⟩ := transfer_limit f box j i ji hj hi
      rw [e] at su sv
      let x := simplexTransfer f i j u
      let y := simplexTransfer f j i v
      have hx := ih _ su x bu ((simplexTransfer_sum f i j u).trans sum) rfl
      have hy := ih _ sv y bv ((simplexTransfer_sum f j i v).trans sum) rfl
      have den : 0 < u+v := add_pos pu pv
      have c₁ : 0 ≤ v/(u+v) := div_nonneg pv.le den.le
      have c₂ : 0 ≤ u/(u+v) := div_nonneg pu.le den.le
      have csum : v/(u+v)+u/(u+v)=1 := by rw [← add_div,add_comm v u,div_self den.ne']
      have mix := (convex_convexHull ℝ (binarySlice n)) hx hy c₁ c₂ csum
      have ex : (v/(u+v)) • x+(u/(u+v)) • y = f := by
        funext l
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x,y,simplexTransfer]
        by_cases li : l = i
        · subst l
          simp only [ite_true,ite_eq_right ji.symm,add_zero,sub_zero]
          field_simp
          ring
        by_cases lj : l = j
        · subst l
          simp only [ite_true,ite_eq_right ji,add_zero,sub_zero]
          field_simp
          ring
        simp only [ite_eq_right li,ite_eq_right lj,add_zero,sub_zero]
        rw [← add_mul,csum,one_mul]
      rwa [ex] at mix
    · exact subset_convexHull ℝ _ ⟨fun j ↦ nonfractional_binary f box j (fun hj ↦ h ⟨j,hj⟩),sum⟩

#print axioms unitSlice_mem_convexHull

end
end DeterministicGame.FiniteControl
