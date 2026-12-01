module

public import DeterministicGame.RegionalScheduleController
public import DeterministicGame.NominalPunishment

/-! # Uniform realizations of every closed nominal regional menu pair -/

@[expose] public section

open StochasticGame Set Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

omit [Fintype I] [Fintype S] in
theorem shiftRows_nominal (h : G.History) : shiftRows (RelativeRows.nominal G) h = RelativeRows.nominal G := by
  have eq : (shiftRows (RelativeRows.nominal G) h).row = (RelativeRows.nominal G).row := by
    funext k a
    exact transition_prependAction h k a
  have ext (a b : RelativeRows G 0) (he : a.row = b.row) : a = b := by
    cases a
    cases b
    cases he
    rfl
  exact ext _ _ eq

/-- Move a controller from an initial state to a specified actual prefix.
An arbitrary deviation in the pasted profile induces an unrestricted
behavioral deviation in the original controller. -/
theorem lift_nominal_controller (h : G.History) (σ : G.Profile) :
    ∃ π : G.Profile,
      (∀ i n, G.expectedAverageFrom h π i n =
        G.expectedAverageFrom (Game.History.initial h.current) σ i n) ∧
      ∀ (i : I) (τ : G.Strategy i), ∃ τ' : G.Strategy i, ∀ n,
        G.expectedAverageFrom h (G.revise π i τ) i n =
        G.expectedAverageFrom (Game.History.initial h.current) (G.revise σ i τ') i n := by
  let Q := RelativeRows.nominal G
  have q0 : (0:ℝ≥0∞) < 1 := by norm_num
  let π : G.Profile := fun j ↦ unshiftStrategy σ j h (σ j)
  have shift (k : G.History) (hk : k.initialState = h.current) (j : I) :
      shiftProfile π h j k = σ j k := unshiftStrategy_on_subtree σ j h k (σ j) hk
  have compare (σ₁ σ₂ : G.Profile)
      (agree : ∀ k : G.History, k.initialState = h.current → ∀ j, shiftProfile σ₁ h j k = σ₂ j k)
      (i : I) (n : ℕ) :
      G.expectedAverageFrom h σ₁ i n =
        G.expectedAverageFrom (Game.History.initial h.current) σ₂ i n := by
    rw [← RelativeRows.nominal_expectedAverageFrom, ← RelativeRows.nominal_expectedAverageFrom,
      ← shift_expectedAverage Q q0, show shiftRows Q h = Q from shiftRows_nominal h]
    rw [RelativeRows.expectedAverage_eq_historyTotal,RelativeRows.expectedAverage_eq_historyTotal]
    congr 1
    exact historyTotal_congr_initial Q q0 _ _ h.current agree i n _ rfl
  refine ⟨π,compare π σ shift,fun i τ ↦ ?_⟩
  let τ' : G.Strategy i := shiftProfile (G.revise π i τ) h i
  refine ⟨τ',fun n ↦ compare _ _ (fun k hk j ↦ ?_) i n⟩
  by_cases e : j = i
  · subst j
    rw [Game.revise_same]
  · rw [Game.revise_other _ _ _ e]
    change (prepend_current h k) ▸ (G.revise π i τ j (prepend h k)) = σ j k
    rw [Game.revise_other _ _ _ e]
    exact shift k hk j

namespace RegionalOccupation

private theorem schedule_floor {C : Finset S} {m : I → S → ℝ} {d : I → ℝ}
    (D : MenuSchedule G C m d)
    (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)))
    (i : I) (s : S) (hs : s ∈ C) : m i s ≤ d i := by
  let h := Game.History.initial (G := G) s
  let f (a : G.JointAction s) := ∑ t, (G.transition s a t).toReal*m i t
  let x : StateProduct G s := fun j ↦ D.profile 0 j h
  have fix := congrFun (zeroWeightedStep_of_discountLimit G i (m i) (lim i)) s
  have eq : oneStepMinmax G i s f = m i s := by
    have e : weightedStep G i 0 (m i) s = oneStepMinmax G i s f := by
      simp only [weightedStep,zero_mul,sub_zero,one_mul,zero_add,f]
    exact e.symm.trans fix
  rw [← eq]
  apply (oneStepMinmax_le G i s f x).trans
  apply ciSup_le
  intro a
  exact D.profile_floor_cap 0 h hs i a

open scoped Classical in
theorem uniform_regionalControllers_of_common_punishments (M : ℝ) (m : I → S → ℝ)
    (hM : G.rewardBound ≤ M) (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)))
    (punish : CommonPunishmentThreshold G m) :
    UniformRegionalControllers G M m := by
  classical
  intro h C b d hs menu ε he
  by_cases hI : IsEmpty I
  · exact ⟨Classical.choice (Game.profileNonempty (G := G)),1,fun _ _ i ↦ (hI.false i).elim⟩
  let _ : Nonempty I := not_isEmpty_iff.1 hI
  let η := ε/4
  have hp : 0 < η := by positivity
  obtain ⟨z,zmem,close⟩ := Metric.mem_closure_iff.1 menu η hp
  rw [dist_comm,Prod.dist_eq] at close
  have cmp (i : I) : |z.1 i-b i| ≤ η ∧ |z.2 i-d i| ≤ η := by
    have e₁ : dist z.1 b ≤ η := (le_max_left _ _).trans close.le
    have e₂ : dist z.2 d ≤ η := (le_max_right _ _).trans close.le
    have l₁ := (dist_pi_le_iff hp.le).1 e₁ i
    have l₂ := (dist_pi_le_iff hp.le).1 e₂ i
    simpa only [Real.dist_eq] using And.intro l₁ l₂
  obtain ⟨D,approx⟩ := represented_menu_schedule M C m z.1 z.2 ⟨h.current,hs⟩ zmem η hp
  have bound (i : I) (s : S) : |m i s| ≤ M := by
    apply le_of_tendsto (tendsto_pi_nhds.1 (lim i) s).abs
    apply Eventually.of_forall
    intro n
    exact (discountedBellman_bound G i _ _ _ s).trans hM
  obtain ⟨σ,H,_,ok⟩ := D.implement h.current hs M hM bound (schedule_floor D lim) punish η hp
  obtain ⟨π,physical,deviate⟩ := lift_nominal_controller h σ
  refine ⟨π,H,fun n hn i ↦ ?_⟩
  obtain ⟨honest,response⟩ := ok n hn i
  constructor
  · rw [physical]
    have eq : G.expectedAverageFrom (Game.History.initial h.current) σ i n-b i =
        (G.expectedAverageFrom (Game.History.initial h.current) σ i n-D.value i) +
          (D.value i-z.1 i)+(z.1 i-b i) := by ring
    rw [eq]
    have h := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add honest (approx i))) (cmp i).1)
    dsimp only [η] at h
    linarith only [h,he]
  · intro τ
    obtain ⟨τ',equal⟩ := deviate i τ
    rw [equal n]
    have cap := (zmem.1 i).2.1
    have ceiling : max (D.value i) (z.2 i) ≤ d i+2*η := by
      apply max_le
      · linarith only [cap,(abs_le.1 (approx i)).2,(abs_le.1 (cmp i).2).2]
      · linarith only [(abs_le.1 (cmp i).2).2,hp]
    have resp := response τ'
    dsimp only [η] at ceiling resp
    linarith only [ceiling,resp,he]

theorem commonPunishmentThreshold_of_sample_limits (m : I → S → ℝ)
    (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i))) :
    CommonPunishmentThreshold G m := by
  intro η hη
  choose H _ π good using fun i ↦ uniform_punishment_threshold G i (m i) (lim i) η hη
  refine ⟨Finset.univ.sup H,π,fun i h n hn τ ↦ ?_⟩
  exact good i h n ((Finset.le_sup (f := H) (Finset.mem_univ i)).trans hn) τ

/-- Every closed nominal regional menu pair has a uniform behavioral
implementation at the genuine minmax floor, without public randomization. -/
theorem uniform_regionalControllers_of_sample_limits (M : ℝ) (m : I → S → ℝ)
    (hM : G.rewardBound ≤ M) (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i))) :
    UniformRegionalControllers G M m :=
  uniform_regionalControllers_of_common_punishments M m hM lim (commonPunishmentThreshold_of_sample_limits m lim)

#print axioms uniform_regionalControllers_of_sample_limits

end RegionalOccupation
end
end DeterministicGame
