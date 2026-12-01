module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Relative perturbations of discounted values by state elimination -/

@[expose] public section

namespace DeterministicGame

noncomputable section

/-- A symmetric relative comparison for nonnegative quantities. -/
def RelFactor (ρ x y : ℝ) : Prop := x / ρ ≤ y ∧ y ≤ ρ * x

namespace RelFactor

theorem self (ρ x : ℝ) (hρ : 1 ≤ ρ) (hx : 0 ≤ x) : RelFactor ρ x x := by
  exact ⟨div_le_self hx hρ, le_mul_of_one_le_left hx hρ⟩

theorem widen {ρ η x y : ℝ} (hρ : 0 < ρ) (he : ρ ≤ η) (hx : 0 ≤ x)
    (h : RelFactor ρ x y) : RelFactor η x y :=
  ⟨(div_le_div_of_nonneg_left hx hρ he).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right he hx)⟩

theorem add {ρ x y u v : ℝ} (h : RelFactor ρ x y) (k : RelFactor ρ u v) :
    RelFactor ρ (x + u) (y + v) := by
  unfold RelFactor
  rw [add_div, mul_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem sum {S : Type*} (F : Finset S) {ρ : ℝ} {x y : S → ℝ}
    (h : ∀ s ∈ F, RelFactor ρ (x s) (y s)) :
    RelFactor ρ (∑ s ∈ F, x s) (∑ s ∈ F, y s) := by
  unfold RelFactor
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun s hs ↦ by simpa only [div_eq_mul_inv] using (h s hs).1),
    Finset.sum_le_sum (fun s hs ↦ (h s hs).2)⟩

theorem mul {ρ η x y u v : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (h : RelFactor ρ x y) (k : RelFactor η u v) :
    RelFactor (ρ * η) (x * u) (y * v) := by
  unfold RelFactor
  constructor
  · rw [mul_div_mul_comm]
    exact mul_le_mul h.1 k.1 (div_nonneg hu hη.le) ((div_nonneg hx hρ.le).trans h.1)
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h.2 k.2 ((div_nonneg hu hη.le).trans k.1) (mul_nonneg hρ.le hx)

theorem div {ρ η x y d e : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hx : 0 ≤ x) (hd : 0 < d) (h : RelFactor ρ x y) (k : RelFactor η d e) :
    RelFactor (ρ * η) (x / d) (y / e) := by
  have he : 0 < e := (div_pos hd hη).trans_le k.1
  unfold RelFactor
  constructor
  · calc
      x / d / (ρ * η) = (x / ρ) / (η * d) := by ring
      _ ≤ (x / ρ) / e :=
        div_le_div_of_nonneg_left (div_nonneg hx hρ.le) he k.2
      _ ≤ y / e := div_le_div_of_nonneg_right h.1 he.le
  · calc
      y / e ≤ (ρ * x) / e := div_le_div_of_nonneg_right h.2 he.le
      _ ≤ (ρ * x) / (d / η) :=
        div_le_div_of_nonneg_left (mul_nonneg hρ.le hx) (div_pos hd hη) k.1
      _ = ρ * η * (x / d) := by
        field_simp

end RelFactor

/-- A stopped finite chain and its nonnegative expected terminal payoff. The
strict exit bound ensures the elimination denominator is positive. -/
structure ExitSystem {S : Type*} (F : Finset S) where
  kernel : S → S → ℝ
  exit : S → ℝ
  reward : S → ℝ
  value : S → ℝ
  kernel_nonneg : ∀ i ∈ F, ∀ j ∈ F, 0 ≤ kernel i j
  exit_pos : ∀ i ∈ F, 0 < exit i
  reward_nonneg : ∀ i ∈ F, 0 ≤ reward i
  value_nonneg : ∀ i ∈ F, 0 ≤ value i
  mass : ∀ i ∈ F, exit i + ∑ j ∈ F, kernel i j = 1
  solve : ∀ i ∈ F, value i = reward i + ∑ j ∈ F, kernel i j * value j

namespace ExitSystem

variable {S : Type*} [DecidableEq S] {F : Finset S} {r : S}
variable (X : ExitSystem (insert r F))

def denominator : ℝ := X.exit r + ∑ j ∈ F, X.kernel r j

theorem denominator_pos : 0 < X.denominator :=
  add_pos_of_pos_of_nonneg (X.exit_pos _ (Finset.mem_insert_self _ _))
    (Finset.sum_nonneg fun j hj ↦ X.kernel_nonneg _ (Finset.mem_insert_self _ _)
      j (Finset.mem_insert_of_mem hj))

theorem reconstruct (hr : r ∉ F) :
    X.value r = (X.reward r + ∑ j ∈ F, X.kernel r j * X.value j) / X.denominator := by
  have hm := X.mass _ (Finset.mem_insert_self _ _)
  have hs := X.solve _ (Finset.mem_insert_self _ _)
  rw [Finset.sum_insert hr] at hm hs
  apply (eq_div_iff X.denominator_pos.ne').2
  unfold denominator
  nlinarith only [hs, congrArg (fun x ↦ x * X.value r) hm]

/-- Remove one state by summing its self-loops and redirecting the rows that
enter it. Each new term is a nonnegative product divided by the exit from
the removed state's self-loop. -/
def eliminate (hr : r ∉ F) : ExitSystem F where
  kernel i j := X.kernel i j + X.kernel i r * X.kernel r j / X.denominator
  exit i := X.exit i + X.kernel i r * X.exit r / X.denominator
  reward i := X.reward i + X.kernel i r * X.reward r / X.denominator
  value := X.value
  kernel_nonneg i hi j hj :=
    add_nonneg (X.kernel_nonneg i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (div_nonneg (mul_nonneg (X.kernel_nonneg i (Finset.mem_insert_of_mem hi) r
        (Finset.mem_insert_self _ _)) (X.kernel_nonneg r (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj))) X.denominator_pos.le)
  exit_pos i hi := add_pos_of_pos_of_nonneg (X.exit_pos i (Finset.mem_insert_of_mem hi))
    (div_nonneg (mul_nonneg (X.kernel_nonneg i (Finset.mem_insert_of_mem hi) r
      (Finset.mem_insert_self _ _)) (X.exit_pos r (Finset.mem_insert_self _ _)).le)
      X.denominator_pos.le)
  reward_nonneg i hi := add_nonneg (X.reward_nonneg i (Finset.mem_insert_of_mem hi))
    (div_nonneg (mul_nonneg (X.kernel_nonneg i (Finset.mem_insert_of_mem hi) r
      (Finset.mem_insert_self _ _)) (X.reward_nonneg r (Finset.mem_insert_self _ _)))
      X.denominator_pos.le)
  value_nonneg i hi := X.value_nonneg i (Finset.mem_insert_of_mem hi)
  mass i hi := by
    have hm := X.mass i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hr] at hm
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    calc
      _ = X.exit i + (∑ j ∈ F, X.kernel i j) +
          X.kernel i r * (X.exit r + ∑ j ∈ F, X.kernel r j) / X.denominator := by ring
      _ = 1 := by
        change _ + _ * X.denominator / X.denominator = _
        rw [mul_div_cancel_right₀ _ X.denominator_pos.ne']
        linarith only [hm]
  solve i hi := by
    have hs := X.solve i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hr, X.reconstruct hr] at hs
    calc
      X.value i = X.reward i + (∑ j ∈ F, X.kernel i j * X.value j) +
          X.kernel i r * ((X.reward r + ∑ j ∈ F, X.kernel r j * X.value j) / X.denominator) := by
        linarith only [hs]
      _ = _ := by
        simp only [add_mul, Finset.sum_add_distrib, div_eq_mul_inv, mul_assoc,
          ← Finset.mul_sum]
        have hsum : (∑ j ∈ F, X.kernel r j * (X.denominator⁻¹ * X.value j)) =
            X.denominator⁻¹ * ∑ j ∈ F, X.kernel r j * X.value j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ ↦ by ring)
        rw [hsum]
        ring

/-- Pointwise relative control of the transition masses, exit masses, and
nonnegative reward numerators. -/
def Close {F : Finset S} (ρ : ℝ) (X Y : ExitSystem F) : Prop :=
  (∀ i ∈ F, ∀ j ∈ F, RelFactor ρ (X.kernel i j) (Y.kernel i j)) ∧
  (∀ i ∈ F, RelFactor ρ (X.exit i) (Y.exit i)) ∧
  (∀ i ∈ F, RelFactor ρ (X.reward i) (Y.reward i))

private theorem eliminate_factor (Y : ExitSystem (insert r F)) {ρ : ℝ}
    (hρ : 1 ≤ ρ) (h : Close ρ X Y) (hr : r ∉ F) :
    Close (ρ ^ 3) (X.eliminate hr) (Y.eliminate hr) := by
  have hp : 0 < ρ := zero_lt_one.trans_le hρ
  have hden : RelFactor ρ X.denominator Y.denominator :=
    (h.2.1 r (Finset.mem_insert_self _ _)).add
      (RelFactor.sum F fun j hj ↦ h.1 r (Finset.mem_insert_self _ _)
        j (Finset.mem_insert_of_mem hj))
  have combine (i : S) (hi : i ∈ F) {a a' b b' : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : RelFactor ρ a a') (hB : RelFactor ρ b b') :
      RelFactor (ρ ^ 3) (a + X.kernel i r * b / X.denominator)
        (a' + Y.kernel i r * b' / Y.denominator) := by
    have hi' := Finset.mem_insert_of_mem (b := r) hi
    have hr' := Finset.mem_insert_self r F
    have hprod := RelFactor.mul hp hp (X.kernel_nonneg i hi' r hr') hb
      (h.1 i hi' r hr') hB
    have hratio := RelFactor.div (mul_pos hp hp) hp
      (mul_nonneg (X.kernel_nonneg i hi' r hr') hb) X.denominator_pos hprod hden
    have hp3 : ρ ≤ ρ ^ 3 := by
      calc
        ρ = ρ * 1 := by ring
        _ ≤ ρ * ρ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ) hp.le
        _ = ρ ^ 3 := by ring
    have hA' := hA.widen hp hp3 ha
    exact hA'.add (by simpa only [pow_succ, pow_zero, one_mul] using hratio)
  refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · exact combine i hi
      (X.kernel_nonneg i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (X.kernel_nonneg r (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj))
      (h.1 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (h.1 r (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj))
  · exact combine i hi (X.exit_pos i (Finset.mem_insert_of_mem hi)).le
      (X.exit_pos r (Finset.mem_insert_self _ _)).le (h.2.1 i (Finset.mem_insert_of_mem hi))
      (h.2.1 r (Finset.mem_insert_self _ _))
  · exact combine i hi (X.reward_nonneg i (Finset.mem_insert_of_mem hi))
      (X.reward_nonneg r (Finset.mem_insert_self _ _)) (h.2.2 i (Finset.mem_insert_of_mem hi))
      (h.2.2 r (Finset.mem_insert_self _ _))

/-- The exponent depends only on the number of states. -/
def perturbationExponent : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * perturbationExponent n + 2

/-- A relative perturbation of a stopped chain controls its value by a factor
depending only on the cardinality, uniformly as the exit rate tends to zero. -/
theorem value_factor {F : Finset S} (X Y : ExitSystem F) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h : Close ρ X Y) (i : S) (hi : i ∈ F) :
    RelFactor (ρ ^ perturbationExponent F.card) (X.value i) (Y.value i) := by
  induction F using Finset.induction_on generalizing ρ i with
  | empty => simp at hi
  | @insert r F hr ih =>
    have hp : 0 < ρ := zero_lt_one.trans_le hρ
    have hrs := Finset.mem_insert_self r F
    let e := perturbationExponent F.card
    have he (j : S) (hj : j ∈ F) : RelFactor (ρ ^ (3 * e)) (X.value j) (Y.value j) := by
      have hh := ih (X.eliminate hr) (Y.eliminate hr) (one_le_pow₀ hρ)
        (eliminate_factor X Y hρ h hr) j hj
      simpa only [e, pow_mul, eliminate] using hh
    rw [Finset.card_insert_of_notMem hr, perturbationExponent]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [X.reconstruct hr, Y.reconstruct hr]
      have hden : RelFactor ρ X.denominator Y.denominator :=
        (h.2.1 i hrs).add (RelFactor.sum F fun j hj ↦ h.1 i hrs j (Finset.mem_insert_of_mem hj))
      have hn : RelFactor (ρ ^ (3 * e + 1))
          (X.reward i + ∑ j ∈ F, X.kernel i j * X.value j)
          (Y.reward i + ∑ j ∈ F, Y.kernel i j * Y.value j) := by
        apply RelFactor.add
        · refine (h.2.2 i hrs).widen hp ?_ (X.reward_nonneg i hrs)
          rw [pow_succ, mul_comm]
          exact le_mul_of_one_le_right hp.le (one_le_pow₀ hρ)
        · apply RelFactor.sum
          intro j hj
          have hj' := Finset.mem_insert_of_mem (b := i) hj
          simpa only [pow_succ, mul_comm ρ] using
            RelFactor.mul hp (pow_pos hp _) (X.kernel_nonneg i hrs j hj')
              (X.value_nonneg j hj') (h.1 i hrs j hj') (he j hj)
      have hnonneg := add_nonneg (X.reward_nonneg i hrs) (Finset.sum_nonneg (s := F)
        fun j hj ↦ mul_nonneg (X.kernel_nonneg i hrs j (Finset.mem_insert_of_mem hj))
          (X.value_nonneg j (Finset.mem_insert_of_mem hj)))
      simpa only [e, pow_succ] using
        RelFactor.div (pow_pos hp _) hp hnonneg X.denominator_pos hn hden
    · exact (he i hi').widen (pow_pos hp _) (pow_le_pow_right₀ hρ (Nat.le_add_right _ _))
        (X.value_nonneg i hi)

end ExitSystem

open scoped Classical in
/-- A finite stochastic matrix with constant exit probability. Its payoffs
solve the normalized discounted equations. -/
def discountedExitSystem {S : Type*} [Fintype S] (P : S → S → ℝ) (g u : S → ℝ)
    (δ M : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hP : ∀ s t, 0 ≤ P s t) (hSum : ∀ s, ∑ t, P s t = 1)
    (hg : ∀ s, -M ≤ g s) (hu : ∀ s, -M ≤ u s)
    (solve : ∀ s, u s = δ * g s + (1 - δ) * ∑ t, P s t * u t) :
    ExitSystem (Finset.univ : Finset S) where
  kernel s t := (1 - δ) * P s t
  exit _ := δ
  reward s := δ * (g s + M)
  value s := u s + M
  kernel_nonneg s _ t _ := mul_nonneg (sub_nonneg.mpr hδ') (hP s t)
  exit_pos _ _ := hδ
  reward_nonneg s _ := mul_nonneg hδ.le (by linarith [hg s])
  value_nonneg s _ := by linarith [hu s]
  mass s _ := by rw [← Finset.mul_sum, hSum s]; ring
  solve s _ := by
    simp only [mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSum s]
    linarith only [solve s]

open scoped Classical in
/-- Perturbing the transition probabilities has a vanishing effect on the
normalized discounted payoff uniformly over all discount weights. This
statement applies to any fixed stationary choices yielding these matrices. -/
theorem discounted_solution_bound {S : Type*} [Fintype S] (P Q : S → S → ℝ)
    (g u v : S → ℝ) (δ M ρ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hρ : 1 ≤ ρ)
    (hP : ∀ s t, 0 ≤ P s t) (hQ : ∀ s t, 0 ≤ Q s t)
    (sumP : ∀ s, ∑ t, P s t = 1) (sumQ : ∀ s, ∑ t, Q s t = 1)
    (hPQ : ∀ s t, RelFactor ρ (P s t) (Q s t))
    (hg : ∀ s, -M ≤ g s) (hu : ∀ s, |u s| ≤ M) (hv : ∀ s, -M ≤ v s)
    (solveU : ∀ s, u s = δ * g s + (1 - δ) * ∑ t, P s t * u t)
    (solveV : ∀ s, v s = δ * g s + (1 - δ) * ∑ t, Q s t * v t) (s : S) :
    |v s - u s| ≤ 2 * M * (ρ ^ ExitSystem.perturbationExponent (Fintype.card S) - 1) := by
  let X := discountedExitSystem P g u δ M hδ hδ' hP sumP hg
    (fun s ↦ (abs_le.mp (hu s)).1) solveU
  let Y := discountedExitSystem Q g v δ M hδ hδ' hQ sumQ hg hv solveV
  have hc : ExitSystem.Close ρ X Y := by
    refine ⟨fun i _ j _ ↦ ?_, fun i _ ↦ ?_, fun i hi ↦ ?_⟩
    · have hh := hPQ i j
      change RelFactor ρ ((1 - δ) * P i j) ((1 - δ) * Q i j)
      unfold RelFactor
      rw [mul_div_assoc, mul_left_comm ρ]
      exact ⟨mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hδ'),
        mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hδ')⟩
    · exact RelFactor.self ρ δ hρ hδ.le
    · exact RelFactor.self ρ (X.reward i) hρ (X.reward_nonneg i hi)
  have h := ExitSystem.value_factor X Y hρ hc s (Finset.mem_univ s)
  let K := ρ ^ ExitSystem.perturbationExponent (Fintype.card S)
  have hK : 1 ≤ K := one_le_pow₀ hρ
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hx : 0 ≤ u s + M := X.value_nonneg s (Finset.mem_univ s)
  have hu' : u s + M ≤ 2 * M := by linarith [(abs_le.mp (hu s)).2]
  have he : u s + M ≤ K * (v s + M) := by
    rw [mul_comm K]
    apply (div_le_iff₀ hK').mp
    simpa only [X, Y, K, Finset.card_univ, discountedExitSystem] using h.1
  have hf : v s + M ≤ K * (u s + M) := by
    simpa only [X, Y, K, Finset.card_univ, discountedExitSystem] using h.2
  have hmain : (K - 1) * (u s + M) ≤ 2 * M * (K - 1) := by
    rw [mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hK)
  rw [abs_le]
  constructor
  · by_cases hh : u s ≤ v s
    · have hn : 0 ≤ 2 * M * (K - 1) :=
        mul_nonneg (hx.trans hu') (sub_nonneg.mpr hK)
      linarith only [hh, hn]
    · have hc' : (K - 1) * (v s + M) ≤ (K - 1) * (u s + M) :=
        mul_le_mul_of_nonneg_left (by linarith only [le_of_not_ge hh]) (sub_nonneg.mpr hK)
      nlinarith only [he, hmain, hc']
  · nlinarith only [hf, hmain]

#print axioms ExitSystem.value_factor
#print axioms discounted_solution_bound

end

end DeterministicGame
