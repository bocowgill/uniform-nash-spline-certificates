module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! # The finite-state maximum principle and a Poisson potential -/

@[expose] public section

open Set Filter
open scoped Topology

namespace DeterministicGame.FiniteMarkov

noncomputable section

variable {S : Type*} [Fintype S]

/-- Every nontrivial cut has a positive transition leaving it. -/
def CrossesCuts (P : S → S → ℝ) : Prop :=
  ∀ A : Finset S, A.Nonempty → A ≠ Finset.univ →
    ∃ s ∈ A, ∃ t ∉ A, 0 < P s t

/-- The maximum principle applied to the minimum set. It applies to the
class rank as well as to the kernel of the Poisson equation. -/
theorem superharmonic_const (P : S → S → ℝ) (nonneg : ∀ s t, 0 ≤ P s t)
    (mass : ∀ s, ∑ t, P s t = 1) (cross : CrossesCuts P)
    (v : S → ℝ) (super : ∀ s, (∑ t, P s t*v t) ≤ v s) (x y : S) :
    v x = v y := by
  classical
  let _ : Nonempty S := ⟨x⟩
  obtain ⟨b,_,minim⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let A := Finset.univ.filter (fun s ↦ v s = v b)
  have nonempty : A.Nonempty := ⟨b,Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have all : A = Finset.univ := by
    by_contra h
    obtain ⟨s,hs,t,ht,edge⟩ := cross A nonempty h
    have eq : v s = v b := (Finset.mem_filter.1 hs).2
    have ne : v b ≠ v t := fun e ↦ ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩)
    have lt := (minim t (Finset.mem_univ t)).lt_of_ne ne
    have hsum : 0 < ∑ t, P s t*(v t-v b) := by
      have pos := mul_pos edge (sub_pos.2 lt)
      exact pos.trans_le (Finset.single_le_sum
        (f := fun t ↦ P s t*(v t-v b))
        (fun t ht ↦ mul_nonneg (nonneg _ _) (sub_nonneg.2 (minim t ht))) (Finset.mem_univ t))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul,sub_pos] at hsum
    exact hsum.not_ge ((super s).trans_eq eq)
  have eq (t : S) : v t = v b := (Finset.mem_filter.1
    (show t ∈ A from all ▸ Finset.mem_univ t)).2
  rw [eq x,eq y]

private def stateLaw [DecidableEq S] (P : S → S → ℝ) (b : S) : ℕ → S → ℝ
  | 0, s => if s=b then 1 else 0
  | n+1, t => ∑ s, stateLaw P b n s*P s t

/-- Average the successive state laws and take a convergent subsequence. -/
theorem exists_invariant [Nonempty S] (P : S → S → ℝ)
    (nonneg : ∀ s t, 0 ≤ P s t) (mass : ∀ s, ∑ t, P s t = 1) :
    ∃ π : S → ℝ, (∀ s, π s ∈ Icc 0 1) ∧ (∑ s, π s = 1) ∧
      ∀ t, ∑ s, π s*P s t = π t := by
  classical
  let b : S := Classical.choice ‹Nonempty S›
  let μ := stateLaw P b
  have hm (n : ℕ) : (∀ s, 0 ≤ μ n s) ∧ ∑ s, μ n s = 1 := by
    induction n with
    | zero =>
      simp only [μ,stateLaw]
      refine ⟨fun s ↦ by split_ifs <;> norm_num,by simp⟩
    | succ n ih =>
      refine ⟨fun t ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg (ih.1 s) (nonneg s t),?_⟩
      change ∑ t, ∑ s, μ n s*P s t = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,mass,mul_one,ih.2]
  let U (n : ℕ) (s : S) := (∑ k ∈ Finset.range (n+1), μ k s)/(n+1:ℝ)
  have hn (n : ℕ) : 0 < (n+1:ℝ) := by positivity
  have um (n : ℕ) : ∑ s, U n s = 1 := by
    dsimp only [U]
    rw [← Finset.sum_div,Finset.sum_comm]
    simp only [(hm _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ,mul_one,
      div_self (hn n).ne']
  let K : Set (S → ℝ) := Set.pi Set.univ (fun _ ↦ Icc 0 1)
  have loc (n : ℕ) : U n ∈ K := by
    intro t _
    have z (s : S) : 0 ≤ U n s := div_nonneg (Finset.sum_nonneg fun k _ ↦ (hm k).1 s) (hn n).le
    exact ⟨z t, (Finset.single_le_sum (fun s _ ↦ z s) (Finset.mem_univ t)).trans_eq (um n)⟩
  obtain ⟨π,hπ,φ,hφ,lim⟩ := (isCompact_univ_pi (fun _ : S ↦ isCompact_Icc (a:= (0:ℝ)) (b:=1))).isSeqCompact loc
  have lc (s : S) := tendsto_pi_nhds.1 lim s
  have sumLim := tendsto_finsetSum Finset.univ (fun s _ ↦ lc s)
  have massπ : ∑ s, π s = 1 := by
    simp only [Function.comp_apply,um] at sumLim
    exact tendsto_nhds_unique sumLim tendsto_const_nhds
  refine ⟨π,fun s ↦ hπ s (Set.mem_univ s),massπ,fun t ↦ ?_⟩
  have err (n : ℕ) :
      (∑ s, U n s*P s t) - U n t = (μ (n+1) t-μ 0 t)/(n+1:ℝ) := by
    have e : (∑ s, U n s*P s t) = (∑ k ∈ Finset.range (n+1), μ (k+1) t)/(n+1:ℝ) := by
      simp only [U,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul]
      rw [Finset.sum_comm]
      rfl
    rw [e]
    change _ - (∑ k ∈ Finset.range (n+1), μ k t)/(n+1:ℝ) = _
    rw [← sub_div,Finset.sum_range_succ (f := fun k ↦ μ (k+1) t),
      Finset.sum_range_succ' (f := fun k ↦ μ k t)]
    ring
  have hμ (n : ℕ) (s : S) : μ n s ≤ 1 :=
    (Finset.single_le_sum (fun t _ ↦ (hm n).1 t) (Finset.mem_univ s)).trans_eq (hm n).2
  have bounded (n : ℕ) : |(∑ s, U n s*P s t)-U n t| ≤ 1/(n+1:ℝ) := by
    rw [err,abs_div,abs_of_pos (hn n)]
    apply div_le_div_of_nonneg_right _ (hn n).le
    exact abs_le.2 ⟨by linarith only [(hm (n+1)).1 t,hμ 0 t],by linarith only [(hm 0).1 t,hμ (n+1) t]⟩
  have limdiff : Tendsto (fun n ↦ |(∑ s, U (φ n) s*P s t)-U (φ n) t|)
      atTop (𝓝 |(∑ s, π s*P s t)-π t|) :=
    ((tendsto_finsetSum Finset.univ (fun s _ ↦ (lc s).mul_const (P s t))).sub (lc t)).abs
  have atzero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hφ.tendsto_atTop
  have lower : |(∑ s, π s*P s t)-π t| ≤ 0 :=
    le_of_tendsto_of_tendsto' limdiff atzero (fun n ↦ bounded (φ n))
  exact sub_eq_zero.1 (abs_eq_zero.1 (lower.antisymm (abs_nonneg _)))

theorem invariant_strictlyPositive (P : S → S → ℝ) (π : S → ℝ)
    (nonneg : ∀ s t, 0 ≤ P s t) (cross : CrossesCuts P)
    (hπ : ∀ s, 0 ≤ π s) (mass : ∑ s, π s = 1)
    (inv : ∀ t, ∑ s, π s*P s t = π t) (t : S) : 0 < π t := by
  classical
  let A := Finset.univ.filter (fun s ↦ 0 < π s)
  have nonempty : A.Nonempty := by
    by_contra h
    have zero (s : S) : π s = 0 := (le_of_not_gt (fun hs ↦ h ⟨s,Finset.mem_filter.2 ⟨Finset.mem_univ s,hs⟩⟩)).antisymm (hπ s)
    simp only [zero,Finset.sum_const_zero,zero_ne_one] at mass
  have all : A = Finset.univ := by
    by_contra h
    obtain ⟨x,hx,y,hy,edge⟩ := cross A nonempty h
    have pos : 0 < π x := (Finset.mem_filter.1 hx).2
    have le : 0 < π y := (mul_pos pos edge).trans_le
      ((Finset.single_le_sum (f := fun s ↦ π s*P s y) (fun s _ ↦ mul_nonneg (hπ s) (nonneg s y))
        (Finset.mem_univ x)).trans_eq (inv y))
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ y,le⟩)
  exact (Finset.mem_filter.1 (show t ∈ A from all ▸ Finset.mem_univ t)).2

private def stationaryWork (P : S → S → ℝ) (π : S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x s := x s - (∑ t, P s t*x t) + ∑ t, π t*x t
  map_add' x y := by
    funext s
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext s
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    have e (f : S → ℝ) : (∑ t, f t*(c*x t)) = c*(∑ t, f t*x t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [e,e]
    ring

/-- A finite irreducible kernel has a bounded potential for any centered
reward. The linear system is made invertible by adding the invariant
mean as a constant function. -/
theorem exists_poisson (P : S → S → ℝ) (π f : S → ℝ)
    (nonneg : ∀ s t, 0 ≤ P s t) (mass : ∀ s, ∑ t, P s t = 1)
    (cross : CrossesCuts P) (massπ : ∑ s, π s = 1)
    (inv : ∀ t, ∑ s, π s*P s t = π t)
    (centered : ∑ s, π s*f s = 0) :
    ∃ x : S → ℝ, ∀ s, x s - ∑ t, P s t*x t = f s := by
  let L := stationaryWork P π
  have stationary (x : S → ℝ) : (∑ s, π s*(∑ t, P s t*x t)) = ∑ t, π t*x t := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,inv]
  have center (x : S → ℝ) : ∑ s, π s*(L x s) = ∑ s, π s*x s := by
    change (∑ s, π s*(x s - (∑ t, P s t*x t) + ∑ t, π t*x t)) = _
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,stationary,
      sub_self,zero_add,← Finset.sum_mul,massπ,one_mul]
  have inj : Function.Injective L := LinearMap.ker_eq_bot.1 (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hL := LinearMap.mem_ker.1 hx
    have zeroMean : ∑ s, π s*x s = 0 := by
      rw [← center,hL]
      simp
    have harm (s : S) : ∑ t, P s t*x t = x s := by
      have atS := congrFun hL s
      change x s - (∑ t, P s t*x t) + (∑ t, π t*x t) = 0 at atS
      linarith only [atS,zeroMean]
    funext s
    have eq (t : S) : x t = x s := superharmonic_const P nonneg mass cross x
      (fun u ↦ (harm u).le) t s
    simpa only [Pi.zero_apply,eq,← Finset.sum_mul,massπ,one_mul] using zeroMean)
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj f
  have norm : ∑ s, π s*x s = 0 := by rw [← center,hx,centered]
  refine ⟨x,fun s ↦ ?_⟩
  have eq := congrFun hx s
  change x s - (∑ t, P s t*x t) + (∑ t, π t*x t) = f s at eq
  simpa only [norm,add_zero] using eq

#print axioms superharmonic_const
#print axioms exists_invariant
#print axioms invariant_strictlyPositive
#print axioms exists_poisson

end
end DeterministicGame.FiniteMarkov
