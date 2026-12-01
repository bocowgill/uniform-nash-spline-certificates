module

public import DeterministicGame.RegionalAlarmHonest

/-! # A single monitored strategy at every sufficiently large horizon -/

@[expose] public section

open StochasticGame

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S] [Nonempty I]

local instance regionalControllerOutcome (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

/-- This is the threshold needed when an alarm can occur at an unbounded
public date. The profile may be initialized separately at each alarm. -/
def CommonPunishmentThreshold (G : Game I S) (m : I → S → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (H : ℕ) (π : I → G.History → G.Profile),
    ∀ (i : I) (h : G.History) (n : ℕ), H ≤ n → ∀ τ : G.Strategy i,
      G.expectedAverageFrom h (G.revise (π i h) i τ) i n ≤ m i h.current+η

omit [Nonempty I] in
theorem MenuSchedule.valueBound {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    (D : MenuSchedule G C m d) (i : I) :
    |D.value i| ≤ G.rewardBound := by
  unfold MenuSchedule.value
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s, D.π s*G.rewardBound := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul,abs_of_nonneg (D.πPos s).le]
      apply mul_le_mul_of_nonneg_left _ (D.πPos s).le
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, D.p s j*G.rewardBound := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul,abs_of_nonneg (D.pPos s j).le]
          exact mul_le_mul_of_nonneg_left ((D.mode s j).reward_bound i) (D.pPos s j).le
        _ = _ := by rw [← Finset.sum_mul,D.pMass,one_mul]
    _ = _ := by rw [← Finset.sum_mul,D.πMass,one_mul]

open scoped Classical in
/-- The public controller implements a given closed visit schedule.
The cutoff and strategy are chosen before both the horizon and the
unrestricted unilateral deviation. -/
theorem MenuSchedule.implement {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    (D : MenuSchedule G C m d) (s : S) (hs : s ∈ C) (M : ℝ)
    (hM : G.rewardBound ≤ M) (hm : ∀ i t, |m i t| ≤ M)
    (floor : ∀ i t, t ∈ C → m i t ≤ d i)
    (punishments : CommonPunishmentThreshold G m) (ε : ℝ) (he : 0 < ε) :
    ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧ ∀ n ≥ H, ∀ i,
      |G.expectedAverageFrom (Game.History.initial s) σ i n-D.value i| ≤ ε ∧
      ∀ τ : G.Strategy i,
        G.expectedAverageFrom (Game.History.initial s) (G.revise σ i τ) i n ≤ max (D.value i) (d i)+ε := by
  classical
  choose F K bounded centered using D.centered 0
  let K₀ := ∑ i, K i
  have kNonneg (i : I) : 0 ≤ K i := (abs_nonneg _).trans (bounded i (Game.History.initial s))
  have k₀ : 0 ≤ K₀ := Finset.sum_nonneg fun i _ ↦ kNonneg i
  have kBound (i : I) (h : G.History) : |F i h| ≤ K₀ :=
    (bounded i h).trans (Finset.single_le_sum (fun j _ ↦ kNonneg j) (Finset.mem_univ i))
  let η := ε/4
  have hη : 0 < η := by positivity
  obtain ⟨Hₚ,π,punish⟩ := punishments η hη
  have m₀ : 0 ≤ M := G.rewardBound_nonneg.trans hM
  let v := ε/4
  have hv : 0 < v := by positivity
  let α := ε/(16*(M+1)*((Fintype.card I:ℝ)+1))
  have αp : 0 < α := by dsimp only [α]; positivity
  let Δ := 2*(G.rewardBound+K₀)
  have Δn : 0 ≤ Δ := mul_nonneg (by norm_num) (add_nonneg G.rewardBound_nonneg k₀)
  let B := 2 + Δ^2/(α*v^2)
  have Bp : 1 < B := by
    have h : 0 ≤ Δ^2/(α*v^2) := by positivity
    change 1 < 2 + Δ^2/(α*v^2)
    linarith only [h]
  let R : RegionalMonitor G := ⟨C,D.profile 0,F,B,v,π⟩
  have closed : R.ClosedPrescription := D.profile_no_exit 0
  have center : R.Centered D.value := fun i h hs ↦ centered i h (Nat.zero_le _) hs
  have caps : R.OverrideCap m d := fun i h hs ↦ D.profile_floor_cap 0 h hs i
  have bound : ∀ i h a, |R.increment i h a| ≤ Δ := fun i h a ↦ R.increment_bound K₀ k₀ kBound i h a
  have sharedLabel : Δ^2/((B-1)*v^2) ≤ α := by
    have den : 0 < (B-1)*v^2 := mul_pos (sub_pos.2 Bp) (sq_pos_of_pos hv)
    apply (div_le_iff₀ den).2
    have prod : (Δ^2/(α*v^2))*(α*v^2) = Δ^2 := div_mul_cancel₀ _ (by positivity)
    have pos : 0 ≤ α*v^2 := by positivity
    change Δ^2 ≤ α*((2 + Δ^2/(α*v^2)-1)*v^2)
    linarith only [prod,pos]
  let β := (Fintype.card I:ℝ)*α
  have probSmall : 2*M*β ≤ ε/4 := by
    have exactα : α*(16*(M+1)*((Fintype.card I:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
    have card := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
    have b₁ := mul_nonneg αp.le (mul_nonneg m₀ card)
    have b₂ := mul_nonneg αp.le (add_nonneg (add_nonneg m₀ card) (show (0:ℝ) ≤ 1 by norm_num))
    dsimp only [β]
    linarith only [exactα,b₁,b₂]
  let A := v*B+Δ+2*K₀+2*M*Hₚ
  have tNonneg : 0 ≤ v*B+Δ+2*M*Hₚ := by positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (max 1 (4*A/ε))
  have nz : 1 ≤ H := by exact_mod_cast (le_max_left _ _).trans hH.le
  refine ⟨R.profile,H,nz,fun N hN i ↦ ?_⟩
  have npos : 0 < (N:ℝ) := Nat.cast_pos.2 (nz.trans hN)
  have nerr : A ≤ (N:ℝ)*(ε/4) := by
    have hp := (div_lt_iff₀ he).1 ((le_max_right _ _).trans_lt (hH.trans_le (Nat.cast_le.2 hN)))
    linarith only [hp]
  have etotal : 0 ≤ (N:ℝ)*ε := mul_nonneg npos.le he.le
  have normN := mul_le_mul_of_nonneg_left probSmall npos.le
  let root := Game.History.initial (G := G) s
  have allLabels (ρ : G.Profile) (j : I)
      (agr : ∀ h, R.active h → ρ j h = R.prescription j h) :
      terminalMean ρ (fun h ↦ if R.labeled j h then 1 else 0) N root ≤ α :=
    (R.label_probability ρ j agr Bp hv Δ Δn (bound j) s hs N).trans sharedLabel
  constructor
  · have am := R.alarm_mass_upper R.profile s N α
      (fun j ↦ allLabels R.profile j (fun h live ↦ R.active_eq h live j))
    have honest := R.honest_total_bound closed D.value center M K₀ hM
      (fun i ↦ (D.valueBound i).trans hM) kBound i s N β am
    rw [nominalTotal_eq_mul_average,← mul_sub,abs_mul,abs_of_pos npos] at honest
    change (N:ℝ)*|G.expectedAverageFrom root R.profile i N-D.value i| ≤ _ at honest
    have cost : 2*K₀ ≤ A := by dsimp only [A]; linarith only [tNonneg]
    exact (le_of_mul_le_mul_left (by linarith only [honest,cost,nerr,normN,etotal]) npos :
      |G.expectedAverageFrom root R.profile i N-D.value i| ≤ ε)
  · intro τ
    let ρ := G.revise R.profile i τ
    have wrong := R.wrong_mass_upper ρ s N i α αp.le (fun j hj ↦ allLabels ρ j
      (fun h live ↦ by
        change G.revise R.profile i τ j h = R.prescription j h
        rw [Game.revise_other _ _ _ hj,R.active_eq h live j]))
    have tail := R.tail_upper closed caps floor M η Hₚ hM hm hη.le punish i τ s hs N β wrong
    have head := stoppedPrefix_upper ρ (R.headReward i) R.headTime (R.frozenPot i) (R.rawScore i)
      R.elapsed (D.value i) K₀ (v*B+Δ) v root (R.pot_bound K₀ kBound i)
      (fun h ↦ by
        have sc := R.rawScore_upper (zero_le_one.trans Bp.le) hv.le Δ Δn bound i h
        change R.rawScore i h ≤ v*(B+R.elapsed h)+Δ at sc
        linarith only [sc])
      ⟨R.rawScore_start s i,R.mark_start s⟩
      (R.elapsed_drift ρ) (R.head_drift closed D.value center i τ) N
    have total := regional_total_upper ρ i R.active (D.value i+v) (d i+η)
      (v*B+Δ+2*K₀) (2*M*Hₚ+(N:ℝ)*(2*M)*β) N root head (by simpa only [← add_assoc] using tail)
    have rMax : max (D.value i+v) (d i+η) ≤ max (D.value i) (d i)+ε/4 := by
      apply max_le
      · exact add_le_add_left (le_max_left _ _) _
      · exact add_le_add_left (le_max_right _ _) _
    have c := mul_le_mul_of_nonneg_left rMax npos.le
    rw [nominalTotal_eq_mul_average] at total
    exact (le_of_mul_le_mul_left (by dsimp only [A] at nerr; linarith only [total,c,nerr,normN,etotal]) npos :
      G.expectedAverageFrom root ρ i N ≤ max (D.value i) (d i)+ε)

#print axioms MenuSchedule.implement

end
end DeterministicGame.RegionalOccupation
