module

public import DeterministicGame.PublicTreeHorizon
public import DeterministicGame.PublicTreePaste

/-! # Implementing a finite terminal comparison with one uniform profile -/

@[expose] public section

open StochasticGame
open scoped ENNReal

namespace DeterministicGame.PublicTree

noncomputable section

variable {I S : Type} {G : Game I S} [Fintype I] [Fintype S]

local instance (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

theorem average_congr_descends (σ π : G.Profile) (i : I) (n : ℕ) (h : G.History)
    (agree : ∀ k, Descends h k → ∀ j, σ j k = π j k) :
    G.expectedAverageFrom h σ i n = G.expectedAverageFrom h π i n := by
  classical
  let Q := RelativeRows.nominal G
  have h0 : (0 : ℝ≥0∞) < 1 := by norm_num
  rw [← RelativeRows.nominal_expectedAverageFrom, ← RelativeRows.nominal_expectedAverageFrom,
    RelativeRows.expectedAverage_eq_historyTotal, RelativeRows.expectedAverage_eq_historyTotal]
  congr 1
  change Q.historyTotal h0 σ i n h = Q.historyTotal h0 π i n h
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [RelativeRows.historyTotal_succ, RelativeRows.historyTotal_succ]
    apply Finset.sum_congr rfl
    intro a _
    have he : G.jointPMF σ h a = G.jointPMF π h a := by
      simp only [Game.jointPMF_apply, agree h Descends.self]
    rw [he]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    unfold feasibleContinuation
    split_ifs with ht
    · exact ih _ (fun k hk ↦ agree k ((Descends.self.extend (⟨a,⟨t,ht⟩⟩ : PublicOutcome G h)).trans hk))
    · rfl

private theorem abs_nominalAverage_le (σ : G.Profile) (i : I) (n : ℕ) (h : G.History) :
    |G.expectedAverageFrom h σ i n| ≤ G.rewardBound := by
  rw [← RelativeRows.nominal_expectedAverageFrom, ← Real.norm_eq_abs]
  exact RelativeRows.norm_expectedAverage_le (RelativeRows.nominal G) (by norm_num) σ h i n

theorem mean_mono {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    {f g : T.Leaf → ℝ} (hle : ∀ l, f l ≤ g l) :
    T.mean σ f ≤ T.mean σ g :=
  Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hle l) (T.leafMass_nonneg σ l)

theorem mean_add {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    (f g : T.Leaf → ℝ) :
    T.mean σ (fun l ↦ f l + g l) = T.mean σ f + T.mean σ g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const {h : G.History} (T : PublicTree G h) (σ : T.Profile) (c : ℝ) :
    T.mean σ (fun _ ↦ c) = c := by
  rw [mean, ← Finset.sum_mul, T.sum_leafMass, one_mul]

open scoped Classical in
private theorem mean_error {h : G.History} (T : PublicTree G h) (σ : T.Profile)
    (f g : T.Leaf → ℝ) (bad : Finset T.Leaf) (e C : ℝ)
    (he : ∀ l, f l ≤ g l + e + (if l ∈ bad then C else 0)) :
    T.mean σ f ≤ T.mean σ g + e + C * ∑ l ∈ bad, T.leafMass σ l := by
  classical
  have tail : T.mean σ (fun l ↦ if l ∈ bad then C else 0) = C * ∑ l ∈ bad, T.leafMass σ l := by
    unfold mean
    have eq (l : T.Leaf) : T.leafMass σ l * (if l ∈ bad then C else 0) =
        if l ∈ bad then T.leafMass σ l * C else 0 := by split_ifs <;> simp
    have filter : (Finset.univ : Finset T.Leaf).filter (fun l ↦ l ∈ bad) = bad := by ext l; simp
    simp only [eq, ← Finset.sum_filter, filter, ← Finset.sum_mul, mul_comm C]
  calc
    _ ≤ T.mean σ (fun l ↦ g l + e + (if l ∈ bad then C else 0)) := T.mean_mono σ he
    _ = _ := by rw [mean_add, mean_add, mean_const, tail]

open scoped Classical in
/-- Implement every supplied terminal controller at the actual public
history. The profile and one common threshold are fixed before the deadline
and before any unilateral behavioral deviation is chosen. -/
theorem implement [Nonempty I] {h : G.History} (T : PublicTree G h) (σ : G.Profile)
    (bad : Finset T.Leaf) (b d : T.Leaf → I → ℝ) (M η ξ : ℝ)
    (hM : G.rewardBound ≤ M) (hη : 0 ≤ η) (hξ : 0 < ξ)
    (hb : ∀ l i, |b l i| ≤ M) (hd : ∀ l i, -M ≤ d l i)
    (endpoints : ∀ l (suspect : I), ∃ (π : G.Profile) (H : ℕ), ∀ n ≥ H,
      (l ∉ bad → ∀ i, |G.expectedAverageFrom (T.terminal l) π i n - b l i| ≤ η) ∧
      (∀ i, (l ∉ bad ∨ i = suspect) → ∀ τ : G.Strategy i,
        G.expectedAverageFrom (T.terminal l) (G.revise π i τ) i n ≤ d l i + η)) :
    let q := ∑ l ∈ bad, T.leafMass (T.restrictProfile σ) l
    ∃ (installed : G.Profile) (H : ℕ), h.length < H ∧ ∀ N ≥ H, ∀ i,
      |G.expectedAverageFrom h installed i (N-h.length) -
        T.mean (T.restrictProfile σ) (fun l ↦ b l i)| ≤ η + 2*M*q + ξ ∧
      ∀ τ : G.Strategy i,
        G.expectedAverageFrom h (G.revise installed i τ) i (N-h.length) ≤
          T.mean (T.restrictProfile (G.revise σ i τ)) (fun l ↦ d l i) +
            η + 2*M*(2*(Fintype.card I : ℝ)^2*Real.sqrt q) + ξ := by
  classical
  intro q
  obtain ⟨label, hlabel⟩ := T.timeout_label σ bad
  choose π H hπ using fun l ↦ endpoints l (label l)
  let installed := T.paste σ π
  obtain ⟨A : ℕ, hA⟩ := exists_nat_gt (2 * G.rewardBound * T.depth / ξ)
  let P := max T.depth (max 1 A)
  let L := (Finset.univ : Finset T.Leaf).sup (fun l ↦ (T.terminal l).length + H l)
  let K := max (h.length + P) L
  have hlength : h.length < K := by
    have h := le_max_left (h.length + P) L
    have hP : 1 ≤ P := (le_max_left 1 A).trans (le_max_right _ _)
    dsimp only [K]
    omega
  refine ⟨installed, K, hlength, fun N hN i ↦ ?_⟩
  have hpos : h.length < N := hlength.trans_le hN
  have hP : P ≤ N-h.length := Nat.le_sub_of_add_le (by
    simpa only [Nat.add_comm] using (le_max_left (h.length+P) L).trans hN)
  have depthN : h.length + T.depth ≤ N :=
    (Nat.add_le_add_left (le_max_left T.depth (max 1 A)) _).trans ((le_max_left _ L).trans hN)
  have hrem (l : T.Leaf) : H l ≤ N - (T.terminal l).length := by
    have le : (T.terminal l).length + H l ≤ L := Finset.le_sup
      (f := fun l ↦ (T.terminal l).length + H l) (Finset.mem_univ l)
    refine Nat.le_sub_of_add_le ?_
    rw [Nat.add_comm]
    exact le.trans ((le_max_right (h.length+P) L).trans hN)
  have herr : (2 * G.rewardBound * T.depth) / ((N-h.length : ℕ) : ℝ) ≤ ξ := by
    have hr : 0 < ((N-h.length : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hpos)
    have ha : (A : ℝ) ≤ ((N-h.length : ℕ) : ℝ) :=
      Nat.cast_le.2 (((le_max_right 1 A).trans (le_max_right T.depth _)).trans hP)
    exact (div_le_iff₀ hr).2 (by linarith only [(div_lt_iff₀ hξ).1 (hA.trans_le ha)])
  have hpref : T.restrictProfile installed = T.restrictProfile σ :=
    funext (T.restrict_paste σ π)
  have hdevpref (τ : G.Strategy i) :
      T.restrictProfile (G.revise installed i τ) = T.restrictProfile (G.revise σ i τ) := by
    rw [restrict_revise, restrict_revise, hpref]
  have hhon (l : T.Leaf) :
      T.terminalAverage installed i N l = T.terminalAverage (π l) i N l :=
    average_congr_descends _ _ _ _ _ (fun k hk j ↦ T.paste_terminal σ π l hk j)
  have hdev (l : T.Leaf) (τ : G.Strategy i) :
      T.terminalAverage (G.revise installed i τ) i N l =
        T.terminalAverage (G.revise (π l) i τ) i N l := by
    apply average_congr_descends
    intro k hk j
    by_cases he : j = i
    · subst j
      rw [Game.revise_same, Game.revise_same]
    · rw [Game.revise_other _ _ _ he, Game.revise_other _ _ _ he]
      exact T.paste_terminal σ π l hk j
  constructor
  · have leafBound (l : T.Leaf) : |T.terminalAverage installed i N l - b l i| ≤
        η + (if l ∈ bad then 2*M else 0) := by
      rw [hhon, terminalAverage]
      by_cases ht : l ∈ bad
      · rw [ite_eq_left ht]
        linarith only [(abs_sub _ _).trans (add_le_add
          ((abs_nominalAverage_le (π l) i (N - (T.terminal l).length) (T.terminal l)).trans hM) (hb l i)), hη]
      · simpa only [ite_eq_right ht, add_zero] using (hπ l _ (hrem l)).1 ht i
    have upper := mean_error T (T.restrictProfile σ) (T.terminalAverage installed i N) (fun l ↦ b l i)
      bad η (2*M) (fun l ↦ by linarith only [(abs_le.1 (leafBound l)).2])
    have lower := mean_error T (T.restrictProfile σ) (fun l ↦ b l i) (T.terminalAverage installed i N)
      bad η (2*M) (fun l ↦ by linarith only [(abs_le.1 (leafBound l)).1])
    have post : |T.mean (T.restrictProfile σ) (T.terminalAverage installed i N) -
        T.mean (T.restrictProfile σ) (fun l ↦ b l i)| ≤ η + 2*M*q := by
      dsimp only [q]
      exact abs_le.2 ⟨by linarith only [lower], by linarith only [upper]⟩
    have pre := (T.average_terminal_comparison installed i N depthN hpos).trans herr
    rw [hpref] at pre
    exact (abs_sub_le _ _ _).trans (by linarith only [pre, post])
  · intro τ
    let wrongly := bad.filter (fun l ↦ label l ≠ i)
    have leafBound (l : T.Leaf) : T.terminalAverage (G.revise installed i τ) i N l ≤
        d l i + η + (if l ∈ wrongly then 2*M else 0) := by
      rw [hdev, terminalAverage]
      by_cases ht : l ∈ wrongly
      · rw [ite_eq_left ht]
        linarith only [(abs_le.1 (abs_nominalAverage_le (G.revise (π l) i τ) i (N - (T.terminal l).length) (T.terminal l))).2, hd l i, hM, hη]
      · rw [ite_eq_right ht, add_zero]
        have he : l ∉ bad ∨ i = label l := by
          by_cases hm : l ∈ bad
          · exact Or.inr (Classical.not_not.mp (fun hn ↦ ht (Finset.mem_filter.2 ⟨hm, Ne.symm hn⟩)))
          · exact Or.inl hm
        exact (hπ l _ (hrem l)).2 i he τ
    have err :=
      mean_error T (T.restrictProfile (G.revise σ i τ))
        (T.terminalAverage (G.revise installed i τ) i N) (fun l ↦ d l i)
        wrongly η (2*M) leafBound
    have errorMass : (∑ l ∈ wrongly, T.leafMass (T.restrictProfile (G.revise σ i τ)) l) ≤
        2*(Fintype.card I : ℝ)^2*Real.sqrt q := by
      simpa only [wrongly, Finset.sum_filter, mul_ite, mul_one, mul_zero, q] using hlabel i τ
    have scale := mul_le_mul_of_nonneg_left errorMass
      (mul_nonneg (by norm_num) (G.rewardBound_nonneg.trans hM) : 0 ≤ 2*M)
    have pre := (T.average_terminal_comparison (G.revise installed i τ) i N depthN hpos).trans herr
    rw [hdevpref τ] at pre
    linarith only [(abs_le.1 pre).2, err, scale]

#print axioms implement

end
end DeterministicGame.PublicTree
