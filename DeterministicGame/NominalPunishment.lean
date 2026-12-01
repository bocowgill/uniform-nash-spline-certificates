module

public import DeterministicGame.PunishmentBellman
public import DeterministicGame.DiscountBuffer
public import DeterministicGame.NominalTreeUniform

/-! # One punishment strategy for all sufficiently long horizons -/

@[expose] public section

open StochasticGame Set Filter
open scoped ENNReal Topology

namespace DeterministicGame

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] (G : Game I S)

local instance (h : G.History) : Fintype (PublicOutcome G h) := by
  classical
  unfold PublicOutcome
  infer_instance

omit [Fintype I] [Fintype S] in
private def foldBuffer (step : ℕ → G.Stage → S → ℕ) (n : ℕ) : List G.Stage → S → ℕ
  | [], _ => n
  | x :: xs, s => foldBuffer step (step n x (Game.RawHistory.initialState G ⟨xs,s⟩)) xs s

omit [Fintype I] [Fintype S] in
private theorem foldBuffer_append (step : ℕ → G.Stage → S → ℕ) (n : ℕ)
    (xs : List G.Stage) (x : G.Stage) (t : S) :
    foldBuffer G step n (xs ++ [x]) t =
      step (foldBuffer G step n xs x.1) x t := by
  induction xs generalizing n with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append, foldBuffer, foldBuffer]
    rw [show Game.RawHistory.initialState G ⟨ys ++ [x],t⟩ =
        Game.RawHistory.initialState G ⟨ys,x.1⟩ by cases ys <;> rfl]
    exact ih _

private theorem nominalPunishment_bound (root : G.History) (i : I)
    {a κ η : ℝ} (ha : a ∈ Ioo 0 1) (hη : 0 < η) (hη₁ : η ≤ 1/2) (hκ : 0 ≤ κ)
    (K : ℕ) (hK : 4 ≤ η*K) (hκK : κ*K ≤ 1/2)
    (hcost : 2*κ*K + 2*η*κ*(K:ℝ)^2 ≤ η/2)
    (D : DiscountSchedule (punishmentValue G i) a κ η η) :
    ∃ π : G.Profile, ∀ (N : ℕ) (τ : G.Strategy i),
      (N:ℝ)*(punishmentValue G i a root.current-4*η) -
        DiscountSchedule.amortization a κ K η*(2+η) ≤
        -PublicTree.nominalTotal (G.revise π i τ) i N root / punishmentScale G := by
  classical
  have rateMem (n : ℕ) : D.rate n ∈ Ioc 0 1 :=
    ⟨D.rate_pos n, ((D.rate_anti (Nat.zero_le n)).trans_eq D.rate_zero).trans ha.2.le⟩
  choose x hx using fun n (s : S) ↦
    exists_punishment_actions G i (D.rate n) (rateMem n) η hη s
  let step (n : ℕ) (y : G.Stage) (t : S) :=
    bufferNext η n (negativeReward G i y.1 y.2 - punishmentValue G i (D.rate n) t + 2*η)
  let credit (h : G.History) := foldBuffer G step 0 (h.past.drop root.length) h.current
  have creditRoot : credit root = 0 := by
    simp only [credit, Game.History.length, List.drop_length,foldBuffer]
  have creditNext (h : G.History) (hroot : root.length ≤ h.length) (o : PublicOutcome G h) :
      credit (o.history G) = step (credit h) ⟨h.current,o.1⟩ o.2.1 := by
    simp only [credit, PublicOutcome.history, Game.History.past_extend, Game.History.current_extend]
    rw [List.drop_append_of_le_length hroot, foldBuffer_append]
  let π : G.Profile := fun j h ↦ x (credit h) h.current j
  refine ⟨π, fun N τ ↦ ?_⟩
  let σ := G.revise π i τ
  let Y (h : G.History) := D.score (credit h) h.current
  let F (h : G.History) := D.capital K η (credit h) h.current
  let A := DiscountSchedule.amortization a κ K η
  have hA : 0 ≤ A := by
    have := ha.1
    dsimp only [A,DiscountSchedule.amortization]
    positivity
  have upperY (h : G.History) : Y h ≤ 1+η := add_le_add
    (abs_le.1 (punishmentValue_bound G i _ (rateMem _) h.current)).2
    (D.paid_mem (credit h)).2
  have lowerY (h : G.History) : -1 ≤ Y h := by
    have le := add_le_add (abs_le.1 (punishmentValue_bound G i _ (rateMem (credit h)) h.current)).1
      (D.paid_mem (credit h)).1
    simpa only [add_zero,Y,DiscountSchedule.score] using le
  have lowerF (h : G.History) : -(A*(1+η)) ≤ F h := by
    have e := mul_le_mul_of_nonneg_left (upperY h) hA
    have pos : 0 ≤ η*(credit h:ℝ) := by positivity
    change -(A*(1+η)) ≤ η*(credit h:ℝ)-A*Y h
    linarith only [e,pos]
  have oneStep (h : G.History) (hh : root.length ≤ h.length) :
      let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
      Y h ≤ ∑ o, p o * Y (o.history G) ∧
        Y h - 4*η + (∑ o, p o * F (o.history G)) - F h ≤
          ∑ o, p o * negativeReward G i h.current o.1 := by
    intro p
    have one := D.step hη (hη₁.trans (by norm_num)) hκ K hK η hη hη₁ hκK hcost
      (fun n s ↦ punishmentValue_bound G i _ (rateMem n) s)
      p (fun o ↦ PublicTree.outcomeMass_nonneg _ o) (PublicTree.sum_outcomeMass _)
      (credit h) h.current (fun o ↦ o.2.1) (fun o ↦ negativeReward G i h.current o.1)
      (fun o ↦ negativeReward_bound G i h o.1)
      (hx (credit h) h.current π τ h rfl (fun _ ↦ rfl))
    change D.score (credit h) h.current ≤ ∑ o : PublicOutcome G h, p o * D.score
      (step (credit h) ⟨h.current,o.1⟩ o.2.1) o.2.1 ∧ _ at one
    have stateNext (o : PublicOutcome G h) : (o.history G).current = o.2.1 := rfl
    simpa only [Y,F,creditNext h hh,stateNext,show 2*η+η+η = 4*η by ring] using one
  let T (n : ℕ) (h : G.History) := -PublicTree.nominalTotal σ i n h / punishmentScale G
  have totalStep (n : ℕ) (h : G.History) :
      T (n+1) h = ∑ o : PublicOutcome G h, PublicTree.outcomeMass (fun j ↦ σ j h) o *
        (negativeReward G i h.current o.1 + T n (o.history G)) := by
    simp only [T, PublicTree.nominalTotal_succ_eq_outcomes, ← Finset.sum_neg_distrib,
      Finset.sum_div, negativeReward]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have bound (n : ℕ) (h : G.History) (hh : root.length ≤ h.length) :
      (n:ℝ)*(Y h-4*η) - F h - A*(1+η) ≤ T n h := by
    induction n generalizing h with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,T,PublicTree.nominalTotal,RelativeRows.historyTotal_zero,neg_zero,zero_div]
      linarith only [lowerF h]
    | succ n ih =>
      let p (o : PublicOutcome G h) := PublicTree.outcomeMass (fun j ↦ σ j h) o
      have mass : ∑ o, p o = 1 := PublicTree.sum_outcomeMass _
      have succLen (o : PublicOutcome G h) : root.length ≤ (o.history G).length :=
        hh.trans (by simp [PublicOutcome.history])
      have summed : (∑ o : PublicOutcome G h, p o *
          ((n:ℝ)*(Y (o.history G)-4*η)-F (o.history G)-A*(1+η))) ≤
          ∑ o, p o*T n (o.history G) :=
        Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
          (ih (o.history G) (succLen o)) (PublicTree.outcomeMass_nonneg _ _)
      have eq : (∑ o : PublicOutcome G h, p o *
          ((n:ℝ)*(Y (o.history G)-4*η)-F (o.history G)-A*(1+η))) =
          (n:ℝ)*((∑ o, p o*Y (o.history G))-4*η) -
            (∑ o, p o*F (o.history G)) - A*(1+η) := by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass,one_mul]
        congr 3
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      rw [eq] at summed
      have os := oneStep h hh
      have move := mul_le_mul_of_nonneg_left os.1 (Nat.cast_nonneg (α := ℝ) n)
      have rt : T (n+1) h = (∑ o, p o*negativeReward G i h.current o.1) +
          ∑ o, p o*T n (o.history G) := by
        rw [totalStep]
        simp only [p,mul_add,Finset.sum_add_distrib]
      rw [rt,Nat.cast_succ]
      linarith only [summed,os.2,move]
  have yEq : Y root = punishmentValue G i a root.current := by
    simp only [Y,creditRoot,DiscountSchedule.score,D.rate_zero,D.paid_zero,add_zero]
  have fEq : F root = -A*Y root := by
    simp only [F,DiscountSchedule.capital,creditRoot,Nat.cast_zero,mul_zero,zero_sub,neg_mul]
    rw [show Y root = D.score 0 root.current by simp only [Y,creditRoot]]
  have err := mul_le_mul_of_nonneg_left (lowerY root) hA
  have result := bound N root le_rfl
  rw [fEq,yEq] at result
  rw [yEq] at err
  change (N:ℝ)*(punishmentValue G i a root.current-4*η) - A*(2+η) ≤ T N root
  linarith only [result,err]

/-- The same punishment threshold works after every feasible public
history. The strategy may be initialized at that history. -/
theorem uniform_punishment_threshold (i : I) (m : S → ℝ)
    (lim : Tendsto (discountSample G i) atTop (𝓝 m)) (ε : ℝ) (he : 0 < ε) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ h : G.History,
      ∃ π : G.Profile, ∀ N ≥ H, ∀ τ : G.Strategy i,
        G.expectedAverageFrom h (G.revise π i τ) i N ≤ m h.current + ε := by
  by_cases hs : IsEmpty S
  · exact ⟨1,le_rfl,fun h ↦ (hs.false h.current).elim⟩
  let _ : Nonempty S := not_isEmpty_iff.mp hs
  let B := punishmentScale G
  have hB : 0 < B := punishmentScale_pos G
  let η := min (1/8 : ℝ) (ε/(10*B))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have small : 5*η*B ≤ ε/2 := by
    have le := (le_div_iff₀ (show 0 < 10*B by positivity)).1 (min_le_right (1/8 : ℝ) (ε/(10*B)))
    change η*(10*B) ≤ ε at le
    linarith only [le]
  obtain ⟨K,hK⟩ := exists_nat_gt (4/η)
  have hk : 4 ≤ η*K := by
    have := (div_lt_iff₀ hη).1 hK
    linarith
  let κ := η/(16*((K:ℝ)+1)^2)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have mass : κ*((K:ℝ)+1)^2 = η/16 := by
    have pos : 0 < (K:ℝ)+1 := by positivity
    dsimp only [κ]
    field_simp
  have hn := Nat.cast_nonneg (α := ℝ) K
  have hk₁ : κ*((K:ℝ)+1) ≤ η/16 := by
    rw [← mass]
    apply mul_le_mul_of_nonneg_left _ hκ.le
    nlinarith only [hn, sq_nonneg (K:ℝ)]
  have hκ₁ : κ < 1 := by
    nlinarith only [hk₁,hη₁,mul_nonneg hκ.le hn]
  have hκK : κ*K ≤ 1/2 := by linarith only [hk₁,hη₁,hκ.le]
  have cost : 2*κ*K + 2*η*κ*(K:ℝ)^2 ≤ η/2 := by
    have hsq := mul_le_mul_of_nonneg_left (show (K:ℝ)+(K:ℝ)^2 ≤ ((K:ℝ)+1)^2 by nlinarith only [hn]) hκ.le
    have hscale := mul_le_mul_of_nonneg_right (show η ≤ 1 from hη₁.trans (by norm_num))
      (mul_nonneg hκ.le (sq_nonneg (K:ℝ)))
    linarith only [hsq,hscale,mass,hη.le]
  obtain ⟨a,ha,D,close⟩ := exists_actual_discount_schedule G i m lim
    hκ hκ₁ hη hη hη
  let A := DiscountSchedule.amortization a κ K η
  obtain ⟨H,hH⟩ := exists_nat_gt (max 1 (2*B*A*(2+η)/ε))
  have hpos : 1 ≤ H := by
    exact_mod_cast (le_max_left 1 _).trans hH.le
  refine ⟨H,hpos, fun h ↦ ?_⟩
  obtain ⟨π,hπ⟩ := nominalPunishment_bound G h i ha hη hη₁ hκ.le K hk hκK cost D
  refine ⟨π,fun N hN τ ↦ ?_⟩
  have nh := Nat.cast_le (α := ℝ).2 hN
  have npos : 0 < (N:ℝ) := (zero_lt_one.trans_le (le_max_left _ _)).trans (hH.trans_le nh)
  have tail : B*A*(2+η) ≤ (N:ℝ)*(ε/2) := by
    have h := (div_lt_iff₀ he).1 ((le_max_right _ _).trans_lt (hH.trans_le nh))
    linarith only [h]
  have close₀ := close 0 h.current
  rw [D.rate_zero] at close₀
  have initial : -m h.current/B-η ≤ punishmentValue G i a h.current := by
    have cmp := (abs_le.1 close₀).1
    change -η ≤ punishmentValue G i a h.current - (-m h.current / B) at cmp
    linarith only [cmp]
  have accumulated : (N:ℝ)*(-m h.current/B-5*η)-A*(2+η) ≤
      -PublicTree.nominalTotal (G.revise π i τ) i N h / B := by
    have near := mul_le_mul_of_nonneg_left initial npos.le
    have cmp := hπ N τ
    change (N:ℝ)*(punishmentValue G i a h.current-4*η)-A*(2+η) ≤
      -PublicTree.nominalTotal (G.revise π i τ) i N h / B at cmp
    linarith only [near,cmp]
  have undo := (le_div_iff₀ hB).1 accumulated
  have eq : (N:ℝ)*(-m h.current/B)*B = -(N:ℝ)*m h.current := by field_simp
  have extra := mul_le_mul_of_nonneg_left small npos.le
  rw [PublicTree.average_eq_nominalTotal]
  rw [inv_mul_eq_div,div_le_iff₀ npos]
  linarith only [undo,eq,extra,tail]

/-- The nominal minmax limit is an attainable upper bound against every
behavioral deviation, from any feasible public history. -/
theorem uniform_floorPunishments_of_sample_limits (m : I → S → ℝ)
    (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i))) :
    RegionalOccupation.UniformFloorPunishments G m := by
  intro h i ε he
  obtain ⟨H,_,hH⟩ := uniform_punishment_threshold G i (m i) (lim i) ε he
  obtain ⟨π,hπ⟩ := hH h
  exact ⟨π,H,hπ⟩

/-- The common sampled-discounted and finite-horizon floor admits uniform
punishments at every feasible history of the nominal game. -/
theorem exists_uniform_floorPunishments :
    ∃ m : I → S → ℝ,
      (∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)) ∧
        Tendsto (finiteUpper G i) atTop (𝓝 (m i))) ∧
      RegionalOccupation.UniformFloorPunishments G m := by
  choose m hm using fun i ↦ common_limit_of_variation G i
    (discountSample_variation_of_elimination G unaryPolynomialElimination i)
  exact ⟨m,hm,uniform_floorPunishments_of_sample_limits G m (fun i ↦ (hm i).1)⟩

/-- Uniform punishments at the genuine floor discharge the nominal
tree theorem's punishment premise. The remaining controller premise
concerns only the closed regional menu. -/
theorem positive_nominal_price_of_sample_limits [Nonempty I]
    (M : ℝ) (m : I → S → ℝ) (s : S) (hM : G.rewardBound ≤ M)
    (lim : ∀ i, Tendsto (discountSample G i) atTop (𝓝 (m i)))
    (region : RegionalOccupation.UniformRegionalControllers G M m)
    (failure : ¬ UniformAt G s) :
    ∃ e > (0 : ℝ), ∀ w, (∀ i, m i s ≤ w i) →
      e ≤ RegionalOccupation.nominalTreePrice G M m s w := by
  have floor := uniform_floorPunishments_of_sample_limits G m lim
  have bounded (i : I) (t : S) : |m i t| ≤ M := by
    apply le_of_tendsto (tendsto_pi_nhds.1 (lim i) t).abs
    apply Eventually.of_forall
    intro n
    exact (discountedBellman_bound G i _ _ _ t).trans hM
  exact RegionalOccupation.positive_nominal_price_of_failure M m s hM bounded floor region failure

#print axioms nominalPunishment_bound
#print axioms uniform_punishment_threshold
#print axioms uniform_floorPunishments_of_sample_limits
#print axioms exists_uniform_floorPunishments
#print axioms positive_nominal_price_of_sample_limits

end
end DeterministicGame
