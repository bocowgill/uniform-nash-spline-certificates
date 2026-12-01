module

public import DeterministicGame.PunishmentBellman

/-! # A uniform false-alarm bound from conditional second moments -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- The square of a running score divided by its linear time scale, with
a reserve covering all remaining conditional second moments. -/
def scoreEnergy (D t z : ℝ) : ℝ := (z/t)^2 + D^2/(t-1)

theorem scoreEnergy_nonneg (D : ℝ) {t : ℝ} (ht : 1 ≤ t) (z : ℝ) :
    0 ≤ scoreEnergy D t z := by
  unfold scoreEnergy
  exact add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (sub_nonneg.2 ht))

theorem scoreEnergy_crossing (D : ℝ) {t v z : ℝ} (ht : 1 < t) (hv : 0 ≤ v) (hz : v*t ≤ z) :
    v^2 ≤ scoreEnergy D t z := by
  have pos : 0 < t := zero_lt_one.trans ht
  have hz' := (le_div_iff₀ pos).2 hz
  have sq := pow_le_pow_left₀ hv hz' 2
  exact sq.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_pos.2 ht).le))

/-- One step of an honest score need only have conditional mean zero
and a bound on its second moment. The scale increases by one. -/
theorem scoreEnergy_step {A : Type*} [Fintype A] (p dx : A → ℝ) (D z : ℝ) {t : ℝ}
    (ht : 1 < t) (mass : ∑ a, p a = 1) (mean : ∑ a, p a * dx a = 0)
    (second : ∑ a, p a * (dx a)^2 ≤ D^2) :
    ∑ a, p a * scoreEnergy D (t+1) (z + dx a) ≤ scoreEnergy D t z := by
  have tpos : 0 < t := zero_lt_one.trans ht
  have uppos : 0 < t+1 := by positivity
  have hk : t^2 ≤ (t+1)^2 := pow_le_pow_left₀ tpos.le (by linarith) 2
  have hsq : z^2 / (t+1)^2 ≤ z^2 / t^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos tpos _) hk
  have hbudget : D^2 / (t+1)^2 + D^2 / t ≤ D^2 / (t-1) := by
    have pd : 0 ≤ D^2 := sq_nonneg _
    have pl := sub_pos.2 ht
    have unit : 1 / (t+1)^2 + 1 / t ≤ 1 / (t-1) := by
      apply (le_div_iff₀ pl).2
      have u : (1 / (t+1)^2 + 1/t) * (t-1) ≤ (1/t^2 + 1/t)*(t-1) :=
        mul_le_mul_of_nonneg_right (add_le_add_left
          (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one) (pow_pos tpos _) hk) _) pl.le
      refine u.trans ?_
      have invsq : (0:ℝ) ≤ 1/t^2 := div_nonneg zero_le_one (sq_nonneg t)
      have eq : (1/t^2+1/t)*(t-1) = 1-1/t^2 := by field_simp; ring
      rw [eq]
      linarith only [invsq]
    have le := mul_le_mul_of_nonneg_left unit pd
    calc
      _ = D^2 * (1/(t+1)^2+1/t) := by ring
      _ ≤ D^2 * (1/(t-1)) := le
      _ = _ := by ring
  have hy : (∑ a, p a * (z+dx a)^2) ≤ z^2 + D^2 := by
    have e (a : A) : p a*(z+dx a)^2 =
        p a*z^2 + (2*z)*(p a*dx a) + p a*(dx a)^2 := by ring
    simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,mass,mean,
      one_mul,mul_zero,add_zero]
    exact add_le_add_right second _
  have total :
      (∑ a, p a * scoreEnergy D (t+1) (z+dx a)) =
        (∑ a, p a*(z+dx a)^2)/(t+1)^2 + D^2/t := by
    simp only [scoreEnergy,div_pow,add_sub_cancel_right,mul_add,← mul_div_assoc,
      Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,mass,one_mul]
  rw [total]
  have h := div_le_div_of_nonneg_right hy (pow_nonneg uppos.le 2)
  rw [add_div] at h
  unfold scoreEnergy
  rw [div_pow]
  linarith only [h,hsq,hbudget]

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

local instance regionalMonitorActions (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

local instance regionalMonitorOutcomes (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

/-- The finite terminal expectation on actual feasible histories. -/
def terminalMean (σ : G.Profile) (f : G.History → ℝ) : ℕ → G.History → ℝ
  | 0, h => f h
  | N+1, h => ∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
      terminalMean σ f N (o.history G)

theorem terminalMean_mono (σ : G.Profile) {f g : G.History → ℝ} (le : ∀ h, f h ≤ g h) :
    ∀ (N : ℕ) (h : G.History), terminalMean σ f N h ≤ terminalMean σ g N h := by
  intro N
  induction N with
  | zero => exact le
  | succ N ih =>
    intro h
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (ih (o.history G))
      (PublicTree.outcomeMass_nonneg _ o)

theorem terminalMean_le_of_drift (σ : G.Profile) (E : G.History → ℝ)
    (drift : ∀ h, terminalMean σ E 1 h ≤ E h) :
    ∀ (N : ℕ) (h : G.History), terminalMean σ E N h ≤ E h := by
  intro N
  induction N with
  | zero => exact fun _ ↦ le_rfl
  | succ N ih =>
    intro h
    apply le_trans _ (drift h)
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (ih (o.history G))
      (PublicTree.outcomeMass_nonneg _ o)

theorem terminalMean_mul (σ : G.Profile) (a : ℝ) (f : G.History → ℝ) :
    ∀ (N : ℕ) (h : G.History), terminalMean σ (fun h ↦ a*f h) N h = a*terminalMean σ f N h := by
  intro N
  induction N with
  | zero => exact fun _ ↦ rfl
  | succ N ih =>
    intro h
    simp only [terminalMean,ih,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

/-- The score is frozen after the first alarm, whether or not this
particular score triggered it. If it triggered the alarm, its last
value exceeds its linear boundary. This bounds a false alarm by
`D² / ((t₀-1)*v²)` at every deadline. -/
theorem falseAlarm_bound (σ : G.Profile) (start : G.History)
    (t z : G.History → ℝ) (active bad : G.History → Prop)
    [DecidablePred bad] (D v : ℝ) (hv : 0 < v) (ht : ∀ h, 1 < t h) (hz : z start = 0)
    (run : ∀ (h : G.History), active h →
      (∀ o : PublicOutcome G h, t (o.history G) = t h + 1) ∧
      (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
        (z (o.history G)-z h)) = 0 ∧
      (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
        (z (o.history G)-z h)^2) ≤ D^2)
    (freeze : ∀ (h : G.History), ¬ active h →
      ∀ o : PublicOutcome G h, t (o.history G) = t h ∧ z (o.history G) = z h)
    (trigger : ∀ h, bad h → v*t h ≤ z h) (N : ℕ) :
    terminalMean σ (fun h ↦ if bad h then 1 else 0) N start ≤ D^2 / ((t start-1)*v^2) := by
  classical
  let E (h : G.History) := scoreEnergy D (t h) (z h)
  have drift (h : G.History) : terminalMean σ E 1 h ≤ E h := by
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
    have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
    change (∑ o, p o * E (o.history G)) ≤ E h
    by_cases ha : active h
    · obtain ⟨clock,mean,variance⟩ := run h ha
      have one := scoreEnergy_step p (fun o ↦ z (o.history G)-z h) D (z h) (ht h) mass mean variance
      simpa only [E,clock,add_sub_cancel] using one
    · have const (o : PublicOutcome G h) : E (o.history G) = E h := by
        simp only [E,(freeze h ha o).1,(freeze h ha o).2]
      rw [show (∑ o, p o * E (o.history G)) = ∑ o, p o * E h by simp only [const],
        ← Finset.sum_mul,mass,one_mul]
  have dominates (h : G.History) : v^2 * (if bad h then 1 else 0) ≤ E h := by
    split_ifs with hb
    · simpa only [mul_one] using scoreEnergy_crossing D (ht h) hv.le (trigger h hb)
    · simpa only [mul_zero] using scoreEnergy_nonneg D (ht h).le (z h)
  have bound := (terminalMean_mono σ dominates N start).trans
    (terminalMean_le_of_drift σ E drift N start)
  rw [terminalMean_mul] at bound
  have hv₂ := sq_pos_of_pos hv
  rw [← div_div,le_div_iff₀ hv₂,mul_comm]
  simpa only [E,scoreEnergy,hz,zero_div,zero_pow (by decide : 2 ≠ 0),zero_add] using bound

/-- A statistic of one player's current action has that player's prescribed
mean, even if all of the other current marginals have changed. -/
theorem ownAction_mean (σ : G.Profile) (h : G.History) (i : I)
    (f : G.Action i h.current → ℝ) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o * f (o.1 i)) =
      ∑ b, (σ i h b).toReal * f b := by
  classical
  rw [nominal_outcomeMass_sum_eq G σ h (fun a _ ↦ f (a i))]
  have row (a : G.JointAction h.current) : ∑ t, (G.transition h.current a t).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun t _ ↦ (G.transition h.current a).apply_ne_top t)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using
      congrArg ENNReal.toReal ((G.transition h.current a).tsum_coe)
  simp only [← Finset.sum_mul, row, one_mul]
  have revise : G.revise σ i (σ i) = σ := Function.update_eq_self ..
  conv_lhs => rw [← revise]
  rw [responseScore_eq]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  have e : pureScore σ i h (fun a ↦ f (a i)) b =
      pureScore σ i h (fun _ ↦ f b) b := by
    unfold pureScore
    apply Finset.sum_congr rfl
    intro a ha
    simp only [(Finset.mem_filter.1 ha).2]
  rw [e]
  exact statePure_const G i h.current (fun j ↦ σ j h) (f b) b

/-- Conditional variation in the potential-adjusted reward can be monitored
with one score per player. The increment depends on that player's current
move. It subtracts its prescribed mean and prices the move against the
prescribed independent rivals. -/
def ownScoreIncrement (σ : G.Profile) (h : G.History) (i : I)
    (f : G.JointAction h.current → ℝ) (b : G.Action i h.current) : ℝ :=
  pureScore σ i h f b - ∑ b', (σ i h b').toReal * pureScore σ i h f b'

theorem ownScoreIncrement_mean (σ : G.Profile) (h : G.History) (i : I)
    (τ : G.Strategy i) (f : G.JointAction h.current → ℝ) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ G.revise σ i τ j h) o *
      ownScoreIncrement σ h i f (o.1 i)) =
      (∑ b, (τ h b).toReal * pureScore σ i h f b) -
        ∑ b, (σ i h b).toReal * pureScore σ i h f b := by
  rw [ownAction_mean]
  have hsum : ∑ b, (τ h b).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ ↦ (τ h).apply_ne_top b)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (τ h).tsum_coe
  simp only [Game.revise_same,ownScoreIncrement,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul]

/-- Against the prescribed opponents, the score tracks the entire change
in the mean of a current joint-action statistic under a unilateral move. -/
theorem ownScoreIncrement_tracks (σ : G.Profile) (h : G.History) (i : I)
    (τ : G.Strategy i) (f : G.JointAction h.current → ℝ)
    (E : G.Profile → ℝ)
    (hE : ∀ ρ, E ρ = ∑ a, (G.jointPMF ρ h a).toReal * f a) :
    (∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ G.revise σ i τ j h) o *
      ownScoreIncrement σ h i f (o.1 i)) =
        E (G.revise σ i τ) - E σ := by
  classical
  rw [ownScoreIncrement_mean,hE,hE,responseScore_eq]
  have eq : E (G.revise σ i (σ i)) = E σ := congrArg E (Function.update_eq_self ..)
  rw [hE,responseScore_eq,hE] at eq
  rw [eq]

#print axioms scoreEnergy_step
#print axioms falseAlarm_bound
#print axioms ownAction_mean
#print axioms ownScoreIncrement_tracks

end
end DeterministicGame.RegionalOccupation
