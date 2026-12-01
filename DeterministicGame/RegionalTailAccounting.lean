module

public import DeterministicGame.RegionalFiniteAccounting

/-! # Residual horizon and successor caps after a public alarm -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance regionalTailAccountingOutcomes (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

theorem stageTotal_const (σ : G.Profile) (b : ℝ) (n : ℕ) (h : G.History) :
    stageTotal σ (fun _ _ ↦ b) n h = (n:ℝ)*b := by
  induction n generalizing h with
  | zero => simp [stageTotal]
  | succ n ih =>
    simp only [stageTotal,ih,← Finset.sum_mul,PublicTree.sum_outcomeMass,one_mul,Nat.cast_succ]
    ring

theorem stageTotal_add (σ : G.Profile) (r q : ∀ h, PublicOutcome G h → ℝ)
    (n : ℕ) (h : G.History) :
    stageTotal σ (fun h o ↦ r h o + q h o) n h =
      stageTotal σ r n h + stageTotal σ q n h := by
  induction n generalizing h with
  | zero => simp [stageTotal]
  | succ n ih =>
    simp only [stageTotal,ih,add_add_add_comm,mul_add,Finset.sum_add_distrib]

theorem stageTotal_mono (σ : G.Profile) {r q : ∀ h, PublicOutcome G h → ℝ}
    (le : ∀ h o, r h o ≤ q h o) (n : ℕ) (h : G.History) :
    stageTotal σ r n h ≤ stageTotal σ q n h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add (le h o) (ih (o.history G))) (PublicTree.outcomeMass_nonneg _ _)

theorem nominalTotal_eq_stageTotal (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    PublicTree.nominalTotal σ i n h =
      stageTotal σ (fun h o ↦ G.reward i h.current o.1) n h := by
  induction n generalizing h with
  | zero => exact RelativeRows.historyTotal_zero ..
  | succ n ih => simp only [PublicTree.nominalTotal_succ_eq_outcomes,stageTotal,ih]

/-- When an alarm names the responding player, the tail becomes bounded by
the recorded minmax. The cap is compared before inspecting the successor,
with the same remaining horizon at every successor of the current date.
The wrong-label term measures the probability of eventual misattribution
by the stipulated deadline. -/
theorem stoppedTail_upper (σ : G.Profile) (i : I) (active bad : G.History → Prop)
    [DecidablePred active] [DecidablePred bad] (cap : G.History → ℝ) (d η K E : ℝ)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (capActive : ∀ h, active h → cap h = d)
    (capOne : ∀ h, active h → terminalMean σ cap 1 h ≤ d)
    (freeze : ∀ h, ¬ active h → ∀ o : PublicOutcome G h, ¬ active (o.history G) ∧
      (bad (o.history G) ↔ bad h))
    (after : ∀ h, ¬ active h → ∀ n : ℕ,
      PublicTree.nominalTotal σ i n h ≤ (n:ℝ)*(cap h+η) + K +
        (n:ℝ)*E*(if bad h then 1 else 0))
    (n : ℕ) (h : G.History) :
    let q (h : G.History) (_ : PublicOutcome G h) : ℝ := if active h then 0 else 1
    let r (h : G.History) (o : PublicOutcome G h) := if active h then 0 else G.reward i h.current o.1
    stageTotal σ r n h ≤
      (d+η)*stageTotal σ q n h + (n:ℝ)*(cap h-d) +
        K*terminalMean σ (fun h ↦ if active h then 0 else 1) n h +
        (n:ℝ)*E*terminalMean σ (fun h ↦ if bad h then 1 else 0) n h := by
  classical
  intro q r
  let X (h : G.History) : ℝ := if active h then 0 else 1
  let Y (h : G.History) : ℝ := if bad h then 1 else 0
  have nonneg (n : ℕ) (h : G.History) : 0 ≤ terminalMean σ Y n h := by
    have le := terminalMean_mono σ (f := fun _ ↦ 0) (g := Y) (fun k ↦ by dsimp only [Y]; split_ifs <;> norm_num) n h
    rwa [terminalMean_const] at le
  have hx (n : ℕ) (h : G.History) (ha : ¬active h) :
      terminalMean σ X n h = 1 ∧ terminalMean σ Y n h = Y h ∧
        stageTotal σ q n h = n ∧ stageTotal σ r n h = PublicTree.nominalTotal σ i n h := by
    induction n generalizing h with
    | zero => simp [terminalMean,stageTotal,X,ha,PublicTree.nominalTotal]
    | succ n ih =>
      have one (o : PublicOutcome G h) := ih (o.history G) (freeze h ha o).1
      have eqY (o : PublicOutcome G h) : Y (o.history G) = Y h := by
        dsimp only [Y]
        simp only [(freeze h ha o).2]
      simp only [terminalMean,stageTotal,fun o ↦ (one o).1,fun o ↦ (one o).2.1,fun o ↦ (one o).2.2.1,
        fun o ↦ (one o).2.2.2,eqY,q,r,ite_eq_right ha,← Finset.sum_mul,
        PublicTree.sum_outcomeMass,one_mul,Nat.cast_succ,add_comm (1:ℝ),PublicTree.nominalTotal_succ_eq_outcomes,and_self]
  induction n generalizing h with
  | zero =>
    simp only [stageTotal,terminalMean,Nat.cast_zero,mul_zero,zero_add,zero_mul]
    have hx₀ : 0 ≤ X h := by dsimp only [X]; split_ifs <;> norm_num
    simpa only [add_zero] using mul_nonneg hK hx₀
  | succ n ih =>
    by_cases ha : active h
    · let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
      have hm : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
      have hs (o : PublicOutcome G h) := ih (o.history G)
      have summed : (∑ o, p o*stageTotal σ r n (o.history G)) ≤
           ∑ o, p o*((d+η)*stageTotal σ q n (o.history G) +
             (n:ℝ)*(cap (o.history G)-d) + K*terminalMean σ X n (o.history G) +
             (n:ℝ)*E*terminalMean σ Y n (o.history G)) :=
        Finset.sum_le_sum
          (fun o _ ↦ mul_le_mul_of_nonneg_left (hs o) (PublicTree.outcomeMass_nonneg (fun j ↦ σ j h) o))
      have capDrop : (∑ o, p o*(cap (o.history G)-d)) ≤ 0 := by
        have one := capOne h ha
        change ∑ o, p o*cap (o.history G) ≤ d at one
        simpa only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul,sub_nonpos] using one
      have dr := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) capDrop
      have rest : (∑ o, p o*((d+η)*stageTotal σ q n (o.history G) +
          (n:ℝ)*(cap (o.history G)-d) + K*terminalMean σ X n (o.history G) +
          (n:ℝ)*E*terminalMean σ Y n (o.history G))) =
        (d+η)*(∑ o, p o*stageTotal σ q n (o.history G)) +
          (n:ℝ)*(∑ o, p o*(cap (o.history G)-d)) +
          K*terminalMean σ X (n+1) h + (n:ℝ)*E*terminalMean σ Y (n+1) h := by
        change _ = (d+η)*(∑ o, p o*stageTotal σ q n (o.history G)) +
          (n:ℝ)*(∑ o, p o*(cap (o.history G)-d)) +
          K*(∑ o, p o*terminalMean σ X n (o.history G)) +
          (n:ℝ)*E*(∑ o, p o*terminalMean σ Y n (o.history G))
        have pull (x : ℝ) (f : PublicOutcome G h → ℝ) :
            (∑ o, p o*(x*f o)) = x*(∑ o, p o*f o) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
        simp only [mul_add,Finset.sum_add_distrib,pull]
      have duration : stageTotal σ q (n+1) h = ∑ o, p o*stageTotal σ q n (o.history G) := by
        simp only [stageTotal,q,ite_eq_left ha,zero_add,p]
      have rTotal : stageTotal σ r (n+1) h = ∑ o, p o*stageTotal σ r n (o.history G) := by
        simp only [stageTotal,r,ite_eq_left ha,zero_add,p]
      change stageTotal σ r (n+1) h ≤ (d+η)*stageTotal σ q (n+1) h +
        ((n+1:ℕ):ℝ)*(cap h-d) + K*terminalMean σ X (n+1) h +
        ((n+1:ℕ):ℝ)*E*terminalMean σ Y (n+1) h
      rw [rTotal,duration,capActive h ha,Nat.cast_succ,sub_self,mul_zero,add_zero]
      have err := mul_nonneg hE (nonneg (n+1) h)
      have estate : (n:ℝ)*E*terminalMean σ Y (n+1) h ≤
          ((n:ℝ)+1)*E*terminalMean σ Y (n+1) h := by linarith only [err]
      rw [rest] at summed
      exact summed.trans (by linarith only [dr,estate])
    · obtain ⟨x,y,t,rw'⟩ := hx (n+1) h ha
      change stageTotal σ r (n+1) h ≤
        (d+η)*stageTotal σ q (n+1) h + _ + K*terminalMean σ X (n+1) h + _ * terminalMean σ Y (n+1) h
      rw [x,y,t,rw']
      linarith only [after h ha (n+1)]

/-- A persistent alarm can affect at most the whole horizon on paths on
which it occurs. Its expected duration is bounded by the deadline times
the probability of an alarm by that deadline. -/
theorem alarmDuration_upper (σ : G.Profile) (active : G.History → Prop)
    [DecidablePred active]
    (freeze : ∀ h, ¬active h → ∀ o : PublicOutcome G h, ¬active (o.history G))
    (n : ℕ) (h : G.History) :
    stageTotal σ (fun h _ ↦ if active h then 0 else 1) n h ≤
      (n:ℝ)*terminalMean σ (fun h ↦ if active h then 0 else 1) n h := by
  let X (h : G.History) : ℝ := if active h then 0 else 1
  let q (h : G.History) (_ : PublicOutcome G h) := X h
  change stageTotal σ q n h ≤ (n:ℝ)*terminalMean σ X n h
  have ge (n : ℕ) (h : G.History) : X h ≤ terminalMean σ X n h := by
    induction n generalizing h with
    | zero => exact le_rfl
    | succ n ih =>
      let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
      have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
      have local_le (o : PublicOutcome G h) : X h ≤ X (o.history G) := by
        by_cases ha : active h
        · simp only [X,ite_eq_left ha]
          split_ifs <;> norm_num
        · simp only [X,ite_eq_right ha,ite_eq_right (freeze h ha o),le_refl]
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun o _ ↦
        mul_le_mul_of_nonneg_left ((local_le o).trans (ih (o.history G))) (PublicTree.outcomeMass_nonneg (fun j ↦ σ j h) o))
      change (∑ o, p o*X h) ≤ terminalMean σ X (n+1) h at hs
      rwa [← Finset.sum_mul,mass,one_mul] at hs
  induction n generalizing h with
  | zero => simp [stageTotal]
  | succ n ih =>
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
    have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
    have hs : (∑ o, p o * stageTotal σ q n (o.history G)) ≤
        ∑ o, p o*((n:ℝ)*terminalMean σ X n (o.history G)) :=
      Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (ih (o.history G)) (PublicTree.outcomeMass_nonneg _ _)
    have eq : (∑ o, p o*((n:ℝ)*terminalMean σ X n (o.history G))) =
        (n:ℝ)*terminalMean σ X (n+1) h := by
      change _ = (n:ℝ)*(∑ o, p o*terminalMean σ X n (o.history G))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [eq] at hs
    change (∑ o, p o*(X h + stageTotal σ q n (o.history G))) ≤ _
    rw [Nat.cast_succ]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul]
    linarith only [hs,ge (n+1) h]

/-- The payoff up to the alarm and the payoff afterwards are combined
using their complementary expected durations. -/
theorem regional_total_upper (σ : G.Profile) (i : I) (active : G.History → Prop)
    [DecidablePred active] (A B E₁ E₂ : ℝ) (n : ℕ) (h : G.History) :
    let headTime := stageTotal σ (fun h _ ↦ if active h then 1 else 0) n h
    let tailTime := stageTotal σ (fun h _ ↦ if active h then 0 else 1) n h
    let headPay := stageTotal σ (fun h o ↦ if active h then G.reward i h.current o.1 else 0) n h
    let tailPay := stageTotal σ (fun h o ↦ if active h then 0 else G.reward i h.current o.1) n h
    headPay ≤ A*headTime+E₁ → tailPay ≤ B*tailTime+E₂ →
    PublicTree.nominalTotal σ i n h ≤ (n:ℝ)*max A B+E₁+E₂ := by
  intro headTime tailTime headPay tailPay first last
  have ht : 0 ≤ headTime := by
    have le := stageTotal_mono σ (r := fun _ _ ↦ 0)
      (q := fun h _ ↦ if active h then 1 else 0)
      (fun k _ ↦ by split_ifs <;> norm_num) n h
    simpa only [stageTotal_const,mul_zero] using le
  have tt : 0 ≤ tailTime := by
    have le := stageTotal_mono σ (r := fun _ _ ↦ 0)
      (q := fun h _ ↦ if active h then 0 else 1)
      (fun k _ ↦ by split_ifs <;> norm_num) n h
    simpa only [stageTotal_const,mul_zero] using le
  have duration : headTime+tailTime = n := by
    dsimp only [headTime,tailTime]
    rw [← stageTotal_add]
    have eq : (fun (h : G.History) (_ : PublicOutcome G h) ↦
        (if active h then (1:ℝ) else 0)+(if active h then 0 else 1)) = fun _ _ ↦ 1 := by
      funext k o
      split_ifs <;> norm_num
    rw [eq,stageTotal_const,mul_one]
  have pay : headPay+tailPay = PublicTree.nominalTotal σ i n h := by
    dsimp only [headPay,tailPay]
    rw [← stageTotal_add,nominalTotal_eq_stageTotal]
    congr 1
    funext k o
    split_ifs <;> simp
  have e₁ := mul_le_mul_of_nonneg_right (le_max_left A B) ht
  have e₂ := mul_le_mul_of_nonneg_right (le_max_right A B) tt
  rw [← duration, add_mul]
  linarith only [first,last,pay,e₁,e₂]

#print axioms nominalTotal_eq_stageTotal
#print axioms stoppedTail_upper
#print axioms alarmDuration_upper
#print axioms regional_total_upper

end
end DeterministicGame.RegionalOccupation
