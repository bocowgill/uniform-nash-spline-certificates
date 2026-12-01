module

public import DeterministicGame.BlockHistories
public import DeterministicGame.FiniteTrajectory

/-! # Turn maps at each date of a prize block -/

@[expose] public section

open StochasticGame MeasureTheory

namespace DeterministicGame

variable {I S : Type} (G : Game I S) (next : G.Stage → S) (d : ℕ)
  (schedule : G.Stage → Fin (d + 1) → Option I)
  (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))

local notation "E" => encoded G next d schedule

/-- Map a source turn to any date of the full prize block that it determines. -/
noncomputable def blockTurn (n : Fin (d + 1)) (x : G.Turn) : (E).Turn :=
  let h := encodeHistory G next d schedule hnext x.1
  let k := blockPrefix G next d schedule x.stage h.val h.property.1 n.val
    (by omega)
  ⟨k.val, k.property.symm ▸ frameAction G next d x.stage n.val (Nat.lt_succ_iff.mp n.isLt)⟩

open scoped Classical in
theorem blockTurn_reward (n : Fin (d + 1)) (x : G.Turn) (i : Option I) :
    (E).stageReward i (blockTurn G next d schedule hnext n x) =
      if schedule x.stage n = i then 1 else 0 := by
  classical
  let h := encodeHistory G next d schedule hnext x.1
  let k := blockPrefix G next d schedule x.stage h.val h.property.1 n.val (by omega)
  have claim (s : BlockState G d) (hs : s = frame G next d x.stage n.val) :
      ofSchedule G d schedule s
        (hs.symm ▸ frameAction G next d x.stage n.val (Nat.lt_succ_iff.mp n.isLt)) =
      schedule x.stage n := by
    subst s
    exact frame_prize G next d schedule x.stage n.val (Nat.lt_succ_iff.mp n.isLt)
  change (if ofSchedule G d schedule k.val.current
      (k.property.symm ▸ frameAction G next d x.stage n.val (Nat.lt_succ_iff.mp n.isLt)) = i
    then (1 : ℝ) else 0) = _
  exact congrArg (fun recipient ↦ if recipient = i then (1 : ℝ) else 0)
    (claim k.val.current k.property)

section Expected

variable [Fintype I] [Fintype S]

open scoped Classical in
/-- A phase marginal that is a pushforward of the source turn marginal pays the
corresponding scheduled indicator in expectation. -/
theorem integral_phase (n : Fin (d + 1)) (μ : Measure G.Turn) (i : Option I) :
    ∫ y, (E).stageReward i y ∂(μ.map (blockTurn G next d schedule hnext n)) =
      ∫ x, (if schedule x.stage n = i then (1 : ℝ) else 0) ∂μ := by
  classical
  rw [integral_map (measurable_of_countable _).aemeasurable
    ((E).measurable_stageReward i).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall
    fun x ↦ blockTurn_reward G next d schedule hnext n x i)

end Expected

#print axioms blockTurn_reward
#print axioms integral_phase

open scoped Classical in
/-- The encoded prize stream pays exactly the integer entitlement over the block. -/
theorem realized_ticket_total [Fintype I]
    (count : G.Stage → Option I → ℕ) (hcount : ∀ z, ∑ i, count z i = d + 1)
    (x : G.Turn) (i : Option I) :
    let sched (z : G.Stage) := scheduleOf (count z) (d + 1) (hcount z)
    ∑ n : Fin (d + 1),
      (encoded G next d sched).stageReward i (blockTurn G next d sched hnext n x) =
      (count x.stage i : ℝ) := by
  dsimp
  classical
  simp_rw [blockTurn_reward]
  exact scheduleOf_sum (count x.stage) (d + 1) (hcount x.stage) i

#print axioms realized_ticket_total

end DeterministicGame
