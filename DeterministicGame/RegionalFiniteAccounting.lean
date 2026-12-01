module

public import DeterministicGame.RegionalMonitor

/-! # Expected rewards up to a public alarm, including the alarm stage -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.RegionalOccupation

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance regionalFiniteAccountingOutcomes (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

/-- Expected sum of a public one-stage quantity for exactly the given
number of dates. The increment may depend on the realized successor. -/
def stageTotal (σ : G.Profile) (r : ∀ h, PublicOutcome G h → ℝ) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => ∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o *
      (r h o + stageTotal σ r n (o.history G))

theorem terminalMean_const (σ : G.Profile) (c : ℝ) (n : ℕ) (h : G.History) :
    terminalMean σ (fun _ ↦ c) n h = c := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [terminalMean,ih,← Finset.sum_mul,PublicTree.sum_outcomeMass,one_mul]

theorem terminalMean_add (σ : G.Profile) (f g : G.History → ℝ) (n : ℕ) (h : G.History) :
    terminalMean σ (fun h ↦ f h+g h) n h = terminalMean σ f n h + terminalMean σ g n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [terminalMean,ih,mul_add,Finset.sum_add_distrib]

theorem terminalMean_sub (σ : G.Profile) (f g : G.History → ℝ) (n : ℕ) (h : G.History) :
    terminalMean σ (fun h ↦ f h-g h) n h = terminalMean σ f n h - terminalMean σ g n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [terminalMean,ih,mul_sub,Finset.sum_sub_distrib]

/-- A conditional drift identity gives an exact sum for every deadline. -/
theorem stageTotal_account (σ : G.Profile) (r q : ∀ h, PublicOutcome G h → ℝ)
    (F : G.History → ℝ) (b : ℝ)
    (drift : ∀ h : G.History,
      (∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o * r h o) =
        b*(∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o * q h o)
        + terminalMean σ F 1 h - F h) (n : ℕ) (h : G.History) :
    stageTotal σ r n h = b*stageTotal σ q n h + terminalMean σ F n h - F h := by
  induction n generalizing h with
  | zero => simp [stageTotal,terminalMean]
  | succ n ih =>
    let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
    change (∑ o, p o*(r h o+stageTotal σ r n (o.history G))) =
      b*(∑ o, p o*(q h o+stageTotal σ q n (o.history G)))+terminalMean σ F (n+1) h-F h
    simp only [ih,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have d := drift h
    change (∑ o, p o*r h o) = b*(∑ o, p o*q h o)+(∑ o, p o*F (o.history G))-F h at d
    rw [d]
    have weighted : (∑ o, p o*(b*stageTotal σ q n (o.history G))) =
        b*(∑ o, p o*stageTotal σ q n (o.history G)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    rw [weighted]
    change _ = b*(∑ o, p o*q h o)+b*(∑ o, p o*stageTotal σ q n (o.history G)) +
      (∑ o, p o*terminalMean σ F n (o.history G))-F h
    ring

/-- Stop at the first alarm and include its stage. A bounded potential
and a score bounded by a linear time rule give a uniform Cesàro error.
Here `q` is the indicator of an active stage, so this uses expected
active duration before the deadline, including a random alarm date. -/
theorem stoppedPrefix_upper (σ : G.Profile) (r q : ∀ h, PublicOutcome G h → ℝ)
    (pot score clock : G.History → ℝ) (b K B v : ℝ) (h₀ : G.History)
    (potBound : ∀ h, |pot h| ≤ K) (scoreBound : ∀ h, score h ≤ B+v*clock h)
    (start : score h₀ = 0 ∧ clock h₀ = 0)
    (clockStep : ∀ h : G.History,
      (∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o * q h o) =
        terminalMean σ clock 1 h - clock h)
    (drift : ∀ h : G.History,
      (∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o * r h o) =
        b*(∑ o, PublicTree.outcomeMass (fun j ↦ σ j h) o * q h o)
        + terminalMean σ (fun h ↦ score h-pot h) 1 h - (score h-pot h))
    (N : ℕ) :
    stageTotal σ r N h₀ ≤ (b+v)*stageTotal σ q N h₀ + (B+2*K) := by
  have clockEq := stageTotal_account σ q q clock 0 (fun h ↦ by simpa only [zero_mul,zero_add] using clockStep h) N h₀
  rw [zero_mul,zero_add,start.2,sub_zero] at clockEq
  have total := stageTotal_account σ r q (fun h ↦ score h-pot h) b drift N h₀
  rw [terminalMean_sub,start.1,zero_sub] at total
  have upper := terminalMean_mono σ scoreBound N h₀
  rw [terminalMean_add,terminalMean_const,terminalMean_mul,← clockEq] at upper
  have lower := terminalMean_mono σ (fun h ↦ (abs_le.1 (potBound h)).1) N h₀
  rw [terminalMean_const] at lower
  linarith only [total,upper,lower,(abs_le.1 (potBound h₀)).2]

#print axioms stageTotal_account
#print axioms stoppedPrefix_upper

end
end DeterministicGame.RegionalOccupation
