module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Uniform payoff transfer

These lemmas separate the horizon and payoff-vector quantifiers from the
concrete simulation of a public game. An evaluation takes a public start,
a profile of behavioral policies, a player, and the number of stages.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace DeterministicGame

/-- A unilateral change of a single behavioral policy. -/
noncomputable def revise {I : Type*} {B : I → Type*}
    (σ : ∀ i, B i) (i : I) (τ : B i) : ∀ j, B j := by
  classical
  exact Function.update σ i τ

section Uniform

variable {I S : Type*} {B : I → Type*}

/-- One profile meets both payoff and deviation bounds at every sufficiently long horizon. -/
def Uniform (γ : S → (∀ i, B i) → I → ℕ → ℝ)
    (σ : ∀ i, B i) (v : I → S → ℝ) (ε : ℝ) : Prop :=
  ∃ H : ℕ, 1 ≤ H ∧ ∀ s i N, H ≤ N →
    |γ s σ i N - v i s| ≤ ε ∧
      ∀ τ : B i, γ s (revise σ i τ) i N ≤ γ s σ i N + ε

/-- A single payoff vector is shared across all accuracy levels. -/
def ExistsUniform (γ : S → (∀ i, B i) → I → ℕ → ℝ) : Prop :=
  ∃ v : I → S → ℝ, ∀ ε : ℝ, 0 < ε → ∃ σ : ∀ i, B i, Uniform γ σ v ε

theorem uniform_of_error (γ γ' : S → (∀ i, B i) → I → ℕ → ℝ)
    (σ : ∀ i, B i) (v : I → S → ℝ) (ε η : ℝ) (hη : 0 ≤ η)
    (close : ∀ s π i N, |γ s π i N - γ' s π i N| ≤ η)
    (h : Uniform γ' σ v ε) : Uniform γ σ v (ε + 2 * η) := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨H, hH, fun s i N hN ↦ ?_⟩
  obtain ⟨honest, regret⟩ := h s i N hN
  constructor
  · have ht := abs_sub_le (γ s σ i N) (γ' s σ i N) (v i s)
    linarith only [ht, close s σ i N, honest, hη]
  · intro τ
    have h₁ := (abs_le.mp (close s (revise σ i τ) i N)).2
    have h₂ := (abs_le.mp (close s σ i N)).1
    linarith only [h₁, h₂, regret τ]

/-- Bounded targets at each accuracy yield a single target for all accuracies. -/
theorem extract_target [Finite I] [Finite S]
    (γ : S → (∀ i, B i) → I → ℕ → ℝ) (R : ℝ)
    (bound : ∀ s σ i N, |γ s σ i N| ≤ R)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (σ : ∀ i, B i) (v : I → S → ℝ), Uniform γ σ v ε) :
    ExistsUniform γ := by
  let δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ' (n : ℕ) : δ n ≤ 1 := by
    apply (div_le_one (by positivity)).2
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  choose σ v hv using fun n ↦ h (δ n) (hδ n)
  have hb (n : ℕ) (i : I) (s : S) : v n i s ∈ Icc (-R - 1) (R + 1) := by
    obtain ⟨H, _, hw⟩ := hv n
    have hh := abs_le.mp (hw s i H le_rfl).1
    have hR := abs_le.mp (bound s (σ n) i H)
    exact ⟨by linarith [hh.1, hR.1, hδ' n], by linarith [hh.2, hR.2, hδ' n]⟩
  let u (n : ℕ) : I → S → Icc (-R - 1) (R + 1) := fun i s ↦ ⟨v n i s, hb n i s⟩
  obtain ⟨w, _, φ, hφ, hconv⟩ :=
    isCompact_univ.tendsto_subseq (fun n ↦ Set.mem_univ (u n))
  refine ⟨fun i s ↦ w i s, ?_⟩
  intro ε hε
  have hlim : Tendsto (δ ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hsmall := (tendsto_order.1 hlim).2 (ε / 2) (by linarith)
  have hclose (i : I) (s : S) : ∀ᶠ n in atTop, |v (φ n) i s - (w i s : ℝ)| < ε / 2 := by
    have hc : Tendsto (fun n ↦ v (φ n) i s) atTop (𝓝 (w i s : ℝ)) :=
      (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hconv i) s)
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.1 hc (ε / 2) (by linarith))
  obtain ⟨n, hn, hnear⟩ :=
    (hsmall.and (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 (hclose i))).exists
  change δ (φ n) < ε / 2 at hn
  obtain ⟨H, hH, hw⟩ := hv (φ n)
  refine ⟨σ (φ n), H, hH, fun s i N hN ↦ ?_⟩
  obtain ⟨honest, regret⟩ := hw s i N hN
  constructor
  · exact (abs_sub_le _ (v (φ n) i s) _).trans (by linarith [hnear i s])
  · intro τ
    linarith only [regret τ, hn, hε]

end Uniform

section Blocks

variable {I S J T : Type*} {B : I → Type*} {C : J → Type*}

/-- Fixed-length padding preserves the horizon order if both payoff comparisons hold
at complete blocks. The deviation comparison may use a different destination policy
for each source deviation, and may depend on the public initial state. -/
theorem transfer_complete_blocks
    (γ : S → (∀ i, B i) → I → ℕ → ℝ) (Γ : T → (∀ j, C j) → J → ℕ → ℝ)
    (start : S → T) (actor : I → J) (project : (∀ j, C j) → (∀ i, B i))
    (D : ℕ) (hD : 0 < D)
    (honest : ∀ π s i N, γ s (project π) i N = Γ (start s) π (actor i) (N * D))
    (override : ∀ π s i (τ : B i) N, ∃ τ' : C (actor i),
      γ s (revise (project π) i τ) i N ≤
        Γ (start s) (revise π (actor i) τ') (actor i) (N * D))
    (h : ExistsUniform Γ) : ExistsUniform γ := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun i s ↦ v (actor i) (start s), fun ε hε ↦ ?_⟩
  obtain ⟨π, H, hH, hw⟩ := hv ε hε
  refine ⟨project π, H, hH, fun s i N hN ↦ ?_⟩
  have hND : H ≤ N * D := hN.trans (by
    simpa using Nat.mul_le_mul_left N (Nat.succ_le_of_lt hD))
  obtain ⟨pay, regret⟩ := hw (start s) (actor i) (N * D) hND
  rw [honest]
  refine ⟨pay, fun τ ↦ ?_⟩
  obtain ⟨τ', hτ'⟩ := override π s i τ N
  exact hτ'.trans (regret τ')

end Blocks

#print axioms uniform_of_error
#print axioms extract_target
#print axioms transfer_complete_blocks

end DeterministicGame
