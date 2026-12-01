module

public import DeterministicGame.FiniteControlDiscount

/-! # A finite rank paying for every transition between controlled classes -/

@[expose] public section

open Relation Set Filter
open scoped Topology

namespace DeterministicGame.FiniteControl

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] {A : S → Type}
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]
  (P : ∀ s, A s → S → ℝ)
  (ng : ∀ s a t, 0 ≤ P s a t) (mass : ∀ s a, ∑ t, P s a t = 1)

include ng mass in
omit [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
private theorem cutCharge_bounds (s : S) (a : A s) : 0 ≤ cutCharge P s a ∧ cutCharge P s a ≤ 1 := by
  unfold cutCharge
  refine ⟨Finset.sum_nonneg (fun t _ ↦ mul_nonneg (ng s a t) (by split_ifs <;> norm_num)),?_⟩
  conv_rhs => rw [← mass s a]
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · simpa only [mul_zero] using ng s a t
  · exact (mul_one (P s a t)).le

omit [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
include ng in
private theorem cutCharge_sink (a : ∀ s, A s) (s : S) (sink : PolicySink P a s) :
    cutCharge P s (a s) = 0 := by
  unfold cutCharge
  apply Finset.sum_eq_zero
  intro t _
  by_cases e : 0 < P s (a s) t
  · simp only [ite_eq_left (policy_sink_no_cut P a s t sink ng e),mul_zero]
  · simp only [le_antisymm (le_of_not_gt e) (ng s (a s) t),zero_mul]

omit [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
include ng mass in
private theorem selected_value_nonneg (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (W : S → ℝ) (a : ∀ s, A s)
    (eq : ∀ s, W s = cutCharge P s (a s)+(1-δ)*∑ t, P s (a s) t*W t) :
    ∀ s, 0 ≤ W s := by
  obtain ⟨s,_,least⟩ := Finset.exists_min_image Finset.univ W Finset.univ_nonempty
  have comp : W s ≤ ∑ t, P s (a s) t*W t := by
    have le := Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ mul_le_mul_of_nonneg_left
      (least t (Finset.mem_univ t)) (ng s (a s) t))
    rwa [← Finset.sum_mul,mass,one_mul] at le
  have le := mul_le_mul_of_nonneg_left comp (sub_nonneg.2 hδ₁)
  have gain : 0 ≤ δ*W s := by
    linarith only [le,eq s,(cutCharge_bounds P ng mass s (a s)).1]
  exact fun t ↦ (nonneg_of_mul_nonneg_right gain hδ).trans (least t (Finset.mem_univ t))

omit [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
include ng mass in
private theorem selected_value_sink (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (W : S → ℝ) (a : ∀ s, A s)
    (eq : ∀ s, W s = cutCharge P s (a s)+(1-δ)*∑ t, P s (a s) t*W t)
    (u : S) (sink : PolicySink P a u) : W u = 0 := by
  classical
  let C := Finset.univ.filter (PolicySink P a)
  have hu : u ∈ C := by simp [C,sink]
  obtain ⟨s,hs,top⟩ := Finset.exists_max_image C W ⟨u,hu⟩
  have ss : PolicySink P a s := (Finset.mem_filter.1 hs).2
  have comp : (∑ t, P s (a s) t*W t) ≤ W s := by
    have le := Finset.sum_le_sum (s := Finset.univ) (f := fun t ↦ P s (a s) t*W t)
      (g := fun t ↦ P s (a s) t*W s) (fun t _ ↦ by
        by_cases p : 0 < P s (a s) t
        · have sy := policySink_stable P a s t ss (ReflTransGen.single p)
          exact mul_le_mul_of_nonneg_left (top t (by simp [C,sy])) p.le
        · rw [le_antisymm (le_of_not_gt p) (ng s (a s) t),zero_mul,zero_mul])
    rwa [← Finset.sum_mul,mass,one_mul] at le
  have le := mul_le_mul_of_nonneg_left comp (sub_nonneg.2 hδ₁)
  have b : δ*W s ≤ 0 := by linarith only [le,eq s,cutCharge_sink P ng a s ss]
  exact ((top u hu).trans (nonpos_of_mul_nonpos_right b hδ)).antisymm
    (selected_value_nonneg P ng mass δ hδ hδ₁ W a eq u)

include ng mass in
omit [∀ s, Nonempty (A s)] in
private theorem uniform_cut_value_bound :
    ∃ B ≥ (0:ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (W : S → ℝ) (a : ∀ s, A s),
        (∀ s, W s = cutCharge P s (a s)+(1-δ)*∑ t, P s (a s) t*W t) →
        ∀ s, W s ∈ Icc 0 B := by
  classical
  choose sink path sinkAt using fun (a : ∀ s, A s) (s : S) ↦ policy_reaches_sink P a s
  choose c cp L Lp finite using fun a s ↦ policy_path_gap P ng mass a (path a s)
  let B := ∑ a : (∀ s, A s), ∑ s, L a s/c a s
  have nn (a : ∀ s, A s) (s : S) : 0 ≤ L a s/c a s := div_nonneg (Lp a s) (cp a s).le
  refine ⟨B,Finset.sum_nonneg (fun a _ ↦ Finset.sum_nonneg fun s _ ↦ nn a s),fun δ hδ hδ₁ W a eq s ↦ ?_⟩
  have Wpos := selected_value_nonneg P ng mass δ hδ hδ₁ W a eq
  refine ⟨Wpos s,?_⟩
  obtain ⟨t,_,top⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have one (s : S) : W s ≤ 1+∑ u, P s (a s) u*W u := by
    have sum := Finset.sum_nonneg (s := Finset.univ) (fun u _ ↦ mul_nonneg (ng s (a s) u) (Wpos u))
    have le := mul_le_mul_of_nonneg_right (show 1-δ ≤ 1 by linarith only [hδ]) sum
    linarith only [eq s,(cutCharge_bounds P ng mass s (a s)).2,le]
  have endZero := selected_value_sink P ng mass δ hδ hδ₁ W a eq _ (sinkAt a t)
  have e := finite a t W (W t) (fun u ↦ top u (Finset.mem_univ u)) one
  rw [endZero,sub_zero,sub_self,zero_add] at e
  have wt : W t ≤ L a t/c a t := (le_div_iff₀ (cp a t)).2 (by linarith only [e])
  exact ((top s (Finset.mem_univ s)).trans wt).trans
    ((Finset.single_le_sum (fun u _ ↦ nn a u) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (fun p _ ↦ Finset.sum_nonneg fun u _ ↦ nn p u) (Finset.mem_univ a)))

include ng mass in
/-- Every finite controlled graph has a nonnegative rank with drift
at least the probability of changing its end-component class. -/
theorem exists_class_rank :
    ∃ W : S → ℝ, (∀ s, 0 ≤ W s) ∧
      ∀ s a, cutCharge P s a + (∑ t, P s a t*W t) ≤ W s := by
  let δ (n : ℕ) := (1 : ℝ)/((n:ℝ)+2)
  have δp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have δone (n : ℕ) : δ n ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have lim : Tendsto δ atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext n
    simp only [δ, Function.comp_apply,Nat.cast_add,Nat.cast_one]
    ring_nf
  choose W a sup selected using fun n ↦ discounted_control_selector P ng mass (cutCharge P)
    (δ n) (δp n) (δone n)
  obtain ⟨B,_,ub⟩ := uniform_cut_value_bound P ng mass
  let K : Set (S → ℝ) := Set.pi Set.univ (fun _ ↦ Icc (0:ℝ) B)
  have hc : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have mem (n : ℕ) : W n ∈ K :=
    fun s _ ↦ ub (δ n) (δp n) (δone n) (W n) (a n) (selected n) s
  obtain ⟨V,hV,φ,hφ,hlim⟩ := hc.isSeqCompact mem
  refine ⟨V,fun s ↦ (hV s (Set.mem_univ s)).1,fun s b ↦ ?_⟩
  have z := lim.comp hφ.tendsto_atTop
  have unit : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have l := (unit.sub z).mul (tendsto_finsetSum Finset.univ
    (fun t _ ↦ (tendsto_pi_nhds.1 hlim t).const_mul (P s b t)))
  have ll := l.const_add (cutCharge P s b)
  have transfer := le_of_tendsto_of_tendsto' ll (tendsto_pi_nhds.1 hlim s) (fun n ↦ sup (φ n) s b)
  simpa only [sub_zero,one_mul] using transfer

omit [Nonempty S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
include ng mass in
theorem class_rank_constant (W : S → ℝ)
    (drift : ∀ s a, cutCharge P s a + (∑ t, P s a t*W t) ≤ W s)
    (C : Finset S) (comp : Component P C) (x y : S) (hx : x ∈ C) (hy : y ∈ C) :
    W x = W y := by
  classical
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image C W comp.1
  let B := C.filter (fun s ↦ W s = W z)
  have all : B = C := by
    by_contra e
    obtain ⟨s,hs,a,stay,t,ht,htb,cross⟩ :=
      comp.2.2 B ⟨z,Finset.mem_filter.2 ⟨hz,rfl⟩⟩ (Finset.filter_subset _ _) e
    have sm : W s = W z := (Finset.mem_filter.1 hs).2
    have pos : 0 < W t-W z := sub_pos.2 ((least t ht).lt_of_ne
      (fun h ↦ htb (Finset.mem_filter.2 ⟨ht,h.symm⟩)))
    have positive : 0 < ∑ u, P s a u*(W u-W z) := by
      refine (mul_pos cross pos).trans_le (Finset.single_le_sum (f := fun u ↦ P s a u*(W u-W z)) (fun u _ ↦ ?_) (Finset.mem_univ t))
      by_cases h : u ∈ C
      · exact mul_nonneg (ng s a u) (sub_nonneg.2 (least u h))
      · simp only [stay u h,zero_mul,le_refl]
    have rank := drift s a
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul] at positive
    linarith only [positive,rank,sm,(cutCharge_bounds P ng mass s a).1]
  have eq (u : S) (hu : u ∈ C) : W u = W z := (Finset.mem_filter.1
    (show u ∈ B from all ▸ hu)).2
  rw [eq x hx,eq y hy]

#print axioms exists_class_rank
#print axioms class_rank_constant

end
end DeterministicGame.FiniteControl
