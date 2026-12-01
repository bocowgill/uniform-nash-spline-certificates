module

public import DeterministicGame.BlockKernels

/-! # Marginal law of the encoded prize game -/

@[expose] public section

open StochasticGame MeasureTheory ProbabilityTheory

namespace DeterministicGame

open scoped ENNReal

private theorem commute_law {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (K : Kernel A B) (L : Kernel C D) {f : A → C} {g : B → D}
    (hf : Measurable f) (hg : Measurable g)
    (hw : ∀ a, L (f a) = (K a).map g) :
    L ∘ₘ μ.map f = (K ∘ₘ μ).map g := by
  ext s hs
  rw [Measure.bind_apply hs L.measurable.aemeasurable, Measure.map_apply hg hs,
    Measure.bind_apply (hg hs) K.measurable.aemeasurable]
  rw [lintegral_map (L.measurable_coe hs) hf]
  apply lintegral_congr
  intro a
  rw [hw a, Measure.map_apply hg hs]

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]
variable (G : Game I S) (next : G.Stage → S) (d : ℕ)
  (schedule : G.Stage → Fin (d + 1) → Option I)
  (hnext : ∀ (z : G.Stage), G.transition z.1 z.2 = PMF.pure (next z))

local notation "E" => encoded G next d schedule
local notation "proj" => projectProfile G next d schedule hnext
local notation "enc" => encodeHistory G next d schedule hnext
local notation "turn" => blockTurn G next d schedule hnext

theorem marginal_padding_step (π : (E).Profile) (μ : Measure G.Turn)
    (n : Fin (d + 1)) (hn : n.val < d) :
    (E).nextKernel π ∘ₘ μ.map (turn n) =
      μ.map (turn ⟨n.val + 1, Nat.succ_lt_succ hn⟩) := by
  let g := turn ⟨n.val + 1, Nat.succ_lt_succ hn⟩
  calc
    _ = (Kernel.id ∘ₘ μ).map g := by
      apply commute_law μ Kernel.id ((E).nextKernel π)
        (measurable_of_countable _) (measurable_of_countable _)
      intro a
      change ((E).nextTurn π (turn n a)).toMeasure = _
      rw [nextTurn_padding G next d schedule hnext π n hn a, PMF.toMeasure_pure,
        Kernel.id_apply, Measure.map_dirac' (measurable_of_countable _)]
    _ = _ := by rw [Measure.id_comp]

theorem marginal_end_step (π : (E).Profile) (μ : Measure G.Turn) :
    (E).nextKernel π ∘ₘ μ.map (turn (Fin.last d)) =
      (G.nextKernel (proj π) ∘ₘ μ).map (turn 0) := by
  apply commute_law μ (G.nextKernel (proj π)) ((E).nextKernel π)
    (measurable_of_countable _) (measurable_of_countable _)
  intro a
  change ((E).nextTurn π (turn (Fin.last d) a)).toMeasure =
    ((G.nextTurn (proj π) a).toMeasure.map (turn 0))
  rw [nextTurn_end G next d schedule hnext π a, PMF.toMeasure_map _ _
    (measurable_of_countable _)]

/-- The law from an encoded starting history agrees at every phase of every block. -/
theorem phase_marginal (π : (E).Profile) (h : G.History) (k : ℕ) (n : Fin (d + 1)) :
    marginal (E) (enc h).val π (k * (d + 1) + n.val) =
      (marginal G h (proj π) k).map (turn n) := by
  have advance (k : ℕ) (hz :
      marginal (E) (enc h).val π (k * (d + 1)) =
        (marginal G h (proj π) k).map (turn 0)) :
      ∀ m : ℕ, ∀ hm : m < d + 1,
      marginal (E) (enc h).val π (k * (d + 1) + m) =
        (marginal G h (proj π) k).map (turn ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      rw [Nat.add_zero]
      exact hz
    | succ m ih =>
      intro hm
      have hmd : m < d := by omega
      rw [← Nat.add_assoc, marginal_succ, ih (by omega)]
      exact marginal_padding_step G next d schedule hnext π _ ⟨m, by omega⟩ hmd
  have starts (k : ℕ) : marginal (E) (enc h).val π (k * (d + 1)) =
      (marginal G h (proj π) k).map (turn 0) := by
    induction k with
    | zero =>
      simp only [Nat.zero_mul, marginal_zero, encoded_initialTurn G next d schedule hnext π h]
      exact (PMF.toMeasure_map _ _ (measurable_of_countable _)).symm
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, marginal_succ,
        advance k ih d (Nat.lt_succ_self d), marginal_succ]
      exact marginal_end_step G next d schedule hnext π _
  exact advance k (starts k) n.val n.isLt

#print axioms phase_marginal

end

end DeterministicGame
