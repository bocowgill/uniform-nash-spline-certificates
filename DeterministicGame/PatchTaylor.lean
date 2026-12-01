module

public import DeterministicGame.RegionalAnalytic

/-! # Uniform finite-outcome rank and price estimates across a row band -/

@[expose] public section

namespace DeterministicGame.RegionalOccupation

noncomputable section

/-- A bounded likelihood change charges the radial error to the squared
displacement and the base-price change only to the weighted class cuts. -/
theorem patch_price_transport {A P : Type*} [Fintype A] [Fintype P]
    (p r D u₀ u₁ uᵣ : A → ℝ) (w : P → ℝ) (cut : P → A → ℝ)
    (U L C e : ℝ) (he : 0 ≤ e) (he₁ : e ≤ 1/2)
    (hL : 0 ≤ L) (hp : ∀ a, 0 ≤ p a)
    (oldMass : ∑ a, p a = 1) (newMass : ∑ a, p a * r a = 1)
    (ratio : ∀ a, |r a-1| ≤ e)
    (diff : ∀ a, |u₀ a-U| ≤ C * ∑ c, w c * cut c a)
    (radial : ∀ a, |uᵣ a - (r a*u₁ a + (1-r a)*u₀ a)| ≤ L * |r a-1| * D a^2) :
    let H := ∑ a, p a * ∑ c, w c * cut c a
    let B := ∑ a, (p a*r a) * D a^2
    (∑ a, p a*uᵣ a) - (∑ a, (p a*r a)*u₁ a) ≤ e*(C*H + 2*L*B) := by
  intro H B
  have cancel : ∑ a, p a*(1-r a) = 0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,oldMass,newMass,sub_self]
  have center : (∑ a, p a*(uᵣ a-r a*u₁ a)) =
      ∑ a, p a*((uᵣ a - (r a*u₁ a+(1-r a)*u₀ a))+(1-r a)*(u₀ a-U)) := by
    have e (a : A) : p a*(uᵣ a-r a*u₁ a) =
        p a*((uᵣ a - (r a*u₁ a+(1-r a)*u₀ a))+(1-r a)*(u₀ a-U)) + p a*(1-r a)*U := by ring
    simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,cancel,zero_mul,add_zero]
  have each (a : A) : (uᵣ a - (r a*u₁ a+(1-r a)*u₀ a))+(1-r a)*(u₀ a-U) ≤
      e*(C*(∑ c, w c*cut c a)+2*L*r a*D a^2) := by
    have band := abs_le.1 (ratio a)
    have low : (1/2 : ℝ) ≤ r a := by linarith only [band.1,he₁]
    have gain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ratio a) hL) (sq_nonneg (D a))
    have scale := mul_le_mul_of_nonneg_right (show 1 ≤ 2*r a by linarith only [low])
      (mul_nonneg (mul_nonneg hL he) (sq_nonneg (D a)))
    have mix : (1-r a)*(u₀ a-U) ≤ e*(C * ∑ c, w c*cut c a) := calc
      _ ≤ |(1-r a)*(u₀ a-U)| := le_abs_self _
      _ = |r a-1| * |u₀ a-U| := by rw [abs_mul,abs_sub_comm (1:ℝ)]
      _ ≤ _ := mul_le_mul (ratio a) (diff a) (abs_nonneg _) he
    linarith only [gain,scale,mix,le_abs_self (uᵣ a - (r a*u₁ a+(1-r a)*u₀ a)),radial a]
  have summed := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ ↦ mul_le_mul_of_nonneg_left (each a) (hp a))
  rw [← center] at summed
  have hR : (∑ a, p a * (e*(C*(∑ c, w c*cut c a)+2*L*r a*D a^2))) =
      e*(C*H+2*L*B) := by
    dsimp only [H,B]
    rw [mul_add]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mul_add,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    · ring
  have hLhs : (∑ a, p a*(uᵣ a-r a*u₁ a)) = (∑ a, p a*uᵣ a)-(∑ a, p a*r a*u₁ a) := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc]
  rwa [hR,hLhs] at summed

private theorem cut_young (C D w : ℝ) (hw : 0 ≤ w) :
    C * Real.sqrt w * |D| ≤ w/16 + 4*C^2*D^2 := by
  have sq := sq_nonneg (Real.sqrt w/4 - 2*C*|D|)
  nlinarith only [sq,Real.sq_sqrt hw,sq_abs D]

/-- A common-gradient term costs only the one-step incentive charge.
Derivative differences cost a quarter of the nominal cut drift and
a fixed multiple of the variance. This estimate is uniform in the
relative row errors within the stated band. -/
theorem patch_rank_taylor {A P I : Type*} [Fintype A] [Fintype P] [Fintype I]
    (p r D base step g : A → ℝ) (w pRank : P → ℝ) (rank cut : P → A → ℝ)
    (Δ : A → I → ℝ) (grad : I → ℝ) (C L e : ℝ)
    (he₁ : e ≤ 1/2) (small : C*e ≤ 1/8)
    (hp : ∀ a, 0 ≤ p a) (oldMass : ∑ a, p a = 1) (newMass : ∑ a, p a*r a = 1)
    (ratio : ∀ a, |r a-1| ≤ e) (hw : ∀ c, 0 ≤ w c)
    (cuts : ∀ c a, cut c a = 0 ∨ cut c a = 1)
    (rankBound : ∀ c a, |rank c a-pRank c| ≤ C*cut c a)
    (rankDrift : ∀ c, 0 < w c →
      (1/2:ℝ)*(∑ a, p a*cut c a) ≤ pRank c-∑ a, p a*rank c a)
    (baseEq : ∀ a, base a = ∑ c, w c*rank c a)
    (disagree : ∀ a, |g a| ≤ C * (∑ c, Real.sqrt (w c) * cut c a) * |D a|)
    (taylor : ∀ a, step a - base a ≤ (∑ i, grad i*Δ a i) + g a + L*D a^2)
    (gradBound : ∀ i, |grad i| ≤ C)
    (slack : ∀ i, (∑ a, p a*r a*Δ a i) ≤ 0) :
    let H := ∑ a, p a * ∑ c, w c*cut c a
    let B := ∑ a, p a*r a*D a^2
    let l := ∑ i, -(∑ a, p a*r a*Δ a i)
    (1/4:ℝ)*H - C*l - (L+4*C^2*(Fintype.card P:ℝ))*B ≤
      (∑ c, w c*pRank c) - ∑ a, p a*r a*step a := by
  intro H B l
  let q (a : A) := p a*r a
  have band (a : A) : 0 ≤ r a ∧ r a ≤ 2 :=
    ⟨by linarith only [(abs_le.1 (ratio a)).1,he₁],
     by linarith only [(abs_le.1 (ratio a)).2,he₁]⟩
  have hq (a : A) : 0 ≤ q a := mul_nonneg (hp a) (band a).1
  have hq₂ (a : A) : q a ≤ 2*p a := by
    simpa only [q,mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left (band a).2 (hp a)
  have cutpos (c : P) (a : A) : 0 ≤ cut c a := by
    rcases cuts c a with h | h <;> simp [h]
  have baseCut : (3/8:ℝ)*H ≤ (∑ c, w c*pRank c) - ∑ a, q a*base a := by
    have each (c : P) (active : 0 < w c) :
        (3/8:ℝ)*(∑ a, p a*cut c a) ≤ pRank c-∑ a, q a*rank c a := by
      have nonneg : 0 ≤ ∑ a, p a*cut c a :=
        Finset.sum_nonneg fun a _ ↦ mul_nonneg (hp a) (cutpos c a)
      exact (mul_le_mul_of_nonneg_right (by linarith only [small]) nonneg).trans
        (transported_rank_at_base p r (rank c) (cut c) (pRank c) C e hp newMass oldMass
          ratio (rankBound c) (rankDrift c active))
    have weighted := Finset.sum_le_sum (s := Finset.univ)
      (fun c _ ↦ show w c*((3/8:ℝ)*(∑ a, p a*cut c a)) ≤ w c*(pRank c-∑ a, q a*rank c a) by
        rcases (hw c).eq_or_lt with hz | hp
        · simp only [← hz, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (each c hp) hp.le)
    have e₁ : (∑ c, w c*((3/8:ℝ)*(∑ a, p a*cut c a))) = (3/8:ℝ)*H := by
      dsimp only [H]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun c _ ↦ by ring))
    have e₂ : (∑ c, w c*(pRank c-∑ a, q a*rank c a)) =
        (∑ c, w c*pRank c)-∑ a, q a*base a := by
      simp only [baseEq,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ ↦ Finset.sum_congr rfl (fun c _ ↦ by ring))
    rwa [e₁,e₂] at weighted
  have qcuts : (∑ a, q a * ∑ c, w c*cut c a) ≤ 2*H := by
    dsimp only [H]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by
      simpa only [mul_assoc, q] using mul_le_mul_of_nonneg_right (hq₂ a)
        (Finset.sum_nonneg (s := Finset.univ) fun c _ ↦ mul_nonneg (hw c) (cutpos c a))
  have gbound (a : A) : g a ≤ ((∑ c, w c*cut c a)/16) + 4*C^2*(Fintype.card P:ℝ)*D a^2 := by
    have eq : C*(∑ c, Real.sqrt (w c)*cut c a)*|D a| = ∑ c, cut c a*(C*Real.sqrt (w c)*|D a|) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun c _ ↦ by ring)
    apply ((le_abs_self _).trans (disagree a)).trans
    rw [eq]
    calc
      _ ≤ ∑ c, (w c*cut c a/16 + 4*C^2*D a^2) := by
        apply Finset.sum_le_sum
        intro c _
        rcases cuts c a with h | h
        · simp only [h,mul_zero,zero_mul,zero_div,zero_add]
          positivity
        · simpa only [h,mul_one,one_mul] using cut_young C (D a) (w c) (hw c)
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring
  have sg := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (gbound a) (hq a))
  have eg : (∑ a, q a*(((∑ c, w c*cut c a)/16) + 4*C^2*(Fintype.card P:ℝ)*D a^2)) =
      (∑ a, q a*(∑ c, w c*cut c a))/16 + 4*C^2*(Fintype.card P:ℝ)*B := by
    simp only [mul_add,Finset.sum_add_distrib,← mul_div_assoc,Finset.sum_div,Finset.mul_sum,B,q]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun _ _ ↦ by ring))
  rw [eg] at sg
  have common : (∑ a, q a*(∑ i, grad i*Δ a i)) ≤ C*l := by
    have eq : (∑ a, q a*(∑ i, grad i*Δ a i)) = ∑ i, grad i*(∑ a, q a*Δ a i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ by ring))
    rw [eq]
    dsimp only [l]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonpos_right (abs_le.1 (gradBound i)).1 (slack i)).trans_eq (by ring)
  have avg := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ mul_le_mul_of_nonneg_left (taylor a) (hq a))
  have eq : (∑ a, q a*((∑ i, grad i*Δ a i)+g a+L*D a^2)) =
      (∑ a, q a*(∑ i, grad i*Δ a i)) + (∑ a, q a*g a) + L*B := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,B,q]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  simp only [mul_sub,Finset.sum_sub_distrib,eq] at avg
  change _ ≤ (∑ c, w c*pRank c)-∑ a, q a*step a
  have hfinal : (∑ a, q a*g a) ≤ H/8 + (4*C^2*(Fintype.card P:ℝ))*B := by
    linarith only [sg,qcuts]
  linarith only [baseCut,hfinal,common,avg,
    show (L+4*C^2*(Fintype.card P:ℝ))*B = L*B+(4*C^2*(Fintype.card P:ℝ))*B by ring]

/-- The class equality is used before averaging over the patches. A
patch whose weight is zero incurs no price error. -/
theorem patch_value_difference {P : Type*} [Fintype P] (χ cut : P → ℝ)
    (u v C : ℝ) (nonneg : ∀ c, 0 ≤ χ c) (mass : ∑ c, χ c = 1)
    (difference : ∀ c, 0 < χ c → |u-v| ≤ C*cut c) :
    |u-v| ≤ C*∑ c, χ c*cut c := by
  have each (c : P) : χ c*|u-v| ≤ C*(χ c*cut c) := by
    rcases (nonneg c).eq_or_lt with zero | pos
    · rw [← zero,zero_mul,zero_mul,mul_zero]
    · calc
        _ ≤ χ c*(C*cut c) := mul_le_mul_of_nonneg_left (difference c pos) (nonneg c)
        _ = _ := by ring
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ each c)
  rwa [← Finset.sum_mul,mass,one_mul,← Finset.mul_sum] at hs

/-- Directional derivative disagreement cancels on any same-class patch.
On a cut it is scaled by the square root of the patch weight. -/
theorem patch_gradient_difference {P : Type*} [Fintype P] (dχ K₀ K₁ cut χ : P → ℝ)
    (C₁ C₂ D : ℝ) (h₁ : 0 ≤ C₁)
    (bit : ∀ c, cut c = 0 ∨ cut c = 1)
    (rank : ∀ c, |K₁ c-K₀ c| ≤ C₁*cut c)
    (derivBound : ∀ c, |dχ c| ≤ C₂*Real.sqrt (χ c)*|D|) :
    |∑ c, dχ c*(K₁ c-K₀ c)| ≤ C₁*C₂*(∑ c, Real.sqrt (χ c)*cut c)*|D| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have calcR : C₁*C₂*(∑ c, Real.sqrt (χ c)*cut c)*|D| =
      ∑ c, C₁*cut c*(C₂*Real.sqrt (χ c)*|D|) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [calcR]
  apply Finset.sum_le_sum
  intro c _
  rw [abs_mul,mul_comm (|dχ c|)]
  have hcut : 0 ≤ cut c := by rcases bit c with h | h <;> simp [h]
  exact mul_le_mul (rank c) (derivBound c) (abs_nonneg _) (mul_nonneg h₁ hcut)

/-- Choose one positive tolerance after the rank bound is fixed. The
Taylor estimate applies throughout this band, to independently varied
physical rows at every public history. -/
theorem exists_fixed_rank_band (C : ℝ) (hC : 0 ≤ C) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ C*e ≤ 1/8 := by
  let e := min (1/4 : ℝ) (1/(8*(C+1)))
  have den : 0 < 8*(C+1) := by positivity
  refine ⟨e,lt_min (by norm_num) (one_div_pos.mpr den),
    (min_le_left _ _).trans (by norm_num),?_⟩
  have ce := (le_div_iff₀ den).1 (min_le_right (1/4 : ℝ) (1/(8*(C+1))))
  have e₀ : 0 ≤ e := (lt_min (by norm_num) (one_div_pos.mpr den)).le
  change e*(8*(C+1)) ≤ 1 at ce
  nlinarith only [ce,e₀]

#print axioms patch_price_transport
#print axioms patch_rank_taylor
#print axioms patch_value_difference
#print axioms patch_gradient_difference
#print axioms exists_fixed_rank_band

end
end DeterministicGame.RegionalOccupation
