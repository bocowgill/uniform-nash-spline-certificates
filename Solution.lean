module

public import CertificatePayoffs.FinalEquivalence

/-! # Connecting the standalone certificate statements to the verified proof -/

@[expose] public section

namespace UniformNashCertificates

open StochasticGame Filter
open scoped ENNReal Topology

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- Expected total reward over the next `n` stages from a feasible public history.
The action law is the product of the players' behavioral distributions. -/
def total (G : Game I S) (σ : G.Profile) (i : I) : ℕ → G.History → ℝ
  | 0, _ => 0
  | n+1, h => by
      classical
      exact ∑ a : G.JointAction h.current,
        (∏ j, σ j h (a j)).toReal * (G.reward i h.current a +
          ∑ t, (G.transition h.current a t).toReal *
            if ht : G.transition h.current a t ≠ 0 then total G σ i n (h.extend a t ht) else 0)

/-- Expected average reward from the public initial state. -/
def average (G : Game I S) (s : S) (σ : G.Profile) (i : I) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * total G σ i n (Game.History.initial s)

/-- Uniform Nash at one initial state with one payoff fixed across all tolerances.
At each tolerance one profile and one threshold serve every larger horizon
and every unilateral behavioral deviation. -/
def UniformAtPayoff (G : Game I S) (s : S) (v : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : G.Profile) (H : ℕ), 1 ≤ H ∧
    ∀ (i : I) (N : ℕ), H ≤ N →
      |average G s σ i N - v i| ≤ ε ∧
        ∀ τ : G.Strategy i, average G s (G.revise σ i τ) i N ≤
          average G s σ i N + ε

/-- Existence of a uniform Nash payoff at the given initial state. -/
def UniformAt (G : Game I S) (s : S) : Prop :=
  ∃ v : I → ℝ, UniformAtPayoff G s v

/-- The finite-horizon upper minmax for a player. Opponents choose
independent behavioral strategies to minimize the player's best response. -/
def finiteUpper (G : Game I S) (i : I) (N : ℕ) (s : S) : ℝ :=
  ⨅ σ : G.Profile, ⨆ τ : G.Strategy i, average G s (G.revise σ i τ) i N

/-- Each player's floor is the limit of their finite-horizon upper minmax
values as the horizon tends to infinity. -/
def IsUpperLimit (G : Game I S) (m : I → S → ℝ) : Prop :=
  ∀ i, Tendsto (finiteUpper G i) atTop (𝓝 (m i))

end

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame Set
open scoped ENNReal Topology

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- Choose the finite joint-action enumeration for the sums in the certificate. -/
@[instance_reducible]
def regionalJointActionFintype (G : Game I S) (s : S) : Fintype (G.JointAction s) := by
  classical
  infer_instance

attribute [local instance] regionalJointActionFintype

/-- A row of a finite transition table with coordinate bounds and total mass one. -/
def rowBox {A : Type*} [Fintype A] (lo hi : A → ℝ) : Set (A → ℝ) :=
  {x | (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ (∑ i, x i) = 1}

variable (G : Game I S)

/-- Coordinates for the individual action probabilities at a state. -/
abbrev WeightIndex (s : S) := Σ j, G.Action j s

/-- Individual nonnegative action weights sum to one for each player. -/
def LegalWeight (s : S) (w : WeightIndex G s → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ j : I, (∑ a : G.Action j s, w ⟨j, a⟩) = 1

/-- A local mode consists of product action weights and a table of successor rows. -/
abbrev LocalMode (s : S) := (WeightIndex G s → ℝ) × (G.JointAction s → S → ℝ)

/-- Admissible modes use independent action weights and successor rows within
the indicated relative tolerance. At tolerance zero the rows are physical. -/
def admissibleModes (s : S) (θ : ℝ) : Set (LocalMode G s) :=
  {w | LegalWeight G s w} ×ˢ Set.pi Set.univ (fun (a : G.JointAction s) ↦
    rowBox (fun t ↦ (1-θ) * (G.transition s a t).toReal)
      (fun t ↦ (1+θ) * (G.transition s a t).toReal))

/-- Probability of the joint action under the product weights. -/
def tupleWeight {s : S} (w : LocalMode G s) (a : G.JointAction s) : ℝ :=
  ∏ j, w.1 ⟨j,a j⟩

/-- Honest successor probability in a local mode. -/
def successor {s : S} (w : LocalMode G s) (t : S) : ℝ :=
  ∑ a, tupleWeight G w a * w.2 a t

/-- Honest stage reward in a local mode. -/
def reward {s : S} (w : LocalMode G s) (i : I) : ℝ :=
  ∑ a, tupleWeight G w a * G.reward i s a

open scoped Classical in
/-- Expected successor floor for player `i` under the pure action `b` and
the other players' prescribed independent action weights. -/
def cap {s : S} (w : LocalMode G s) (m : I → S → ℝ) (i : I)
    (b : G.Action i s) : ℝ :=
  ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, w.1 ⟨j,a j⟩) *
    ∑ t, w.2 a t * m i t

open scoped Classical in
/-- Probability of leaving a proposed continuation region under honest play. -/
def leakage {s : S} (w : LocalMode G s) (C : Finset S) : ℝ :=
  ∑ t ∈ Finset.univ \ C, successor G w t

open scoped Classical in
/-- A finite positive-weight occupation of local modes with zero leakage,
pure-action successor floors at most `d`, honest payoff `v`, and balanced
inflow and outflow at every state. -/
def HasBalancedModes (r : ℝ) (C : Finset S)
    (m : I → S → ℝ) (d v : I → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → ℝ) (s : J → S) (w : ∀ j, LocalMode G (s j)),
    (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
    (∀ j, w j ∈ admissibleModes G (s j) r ∧ s j ∈ C ∧ leakage G (w j) C = 0 ∧
      ∀ i (a : G.Action i (s j)), cap G (w j) m i a ≤ d i) ∧
    (∀ t, ∑ j, p j * ((if s j = t then 1 else 0) - successor G (w j) t) = 0) ∧
    (∀ i, ∑ j, p j * reward G (w j) i = v i)

/-- Both vectors lie in the payoff box and the second dominates the first. -/
def orderedBox (M : ℝ) : Set ((I → ℝ) × (I → ℝ)) :=
  {z | ∀ i, -M ≤ z.1 i ∧ z.1 i ≤ z.2 i ∧ z.2 i ≤ M}

open scoped Classical in
/-- A represented regional option has a balanced occupation and a closed,
cap-respecting transition across every nontrivial cut of the region. -/
def represented (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) :=
  orderedBox M ∩ {z | HasBalancedModes G r C m z.2 z.1 ∧
    ∀ A : Finset S, A.Nonempty → (C \ A).Nonempty → A ⊆ C →
      ∃ s ∈ A, ∃ w : LocalMode G s, w ∈ admissibleModes G s r ∧
        leakage G w C = 0 ∧ 0 < ∑ t ∈ C \ A, successor G w t ∧
        ∀ i b, cap G w m i b ≤ z.2 i}

/-- The closed set of attainable regional honest payoffs and deviation ceilings. -/
def regionalMenu (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    Set ((I → ℝ) × (I → ℝ)) := closure (represented G r M C m)

end

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame
open scoped ContDiff

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

/-- A payoff bound in the common box that dominates the upper minmax at this state. -/
def feasibleBound (M : ℚ) (m : I → S → ℝ) (s : S) (w : I → ℝ) : Prop :=
  ∀ i, -(M : ℝ) ≤ w i ∧ m i s ≤ w i ∧ w i ≤ (M : ℝ)

/-- A single choice of independent mixed actions at the given state. -/
abbrev StateMix (G : Game I S) (s : S) := ∀ i, PMF (G.Action i s)

/-- Honest expectation of an outcome-dependent continuation bound. -/
def stepMean (G : Game I S) (s : S) (x : StateMix G s)
    (f : G.JointAction s × S → ℝ) : ℝ := by
  classical
  exact ∑ a : G.JointAction s, (∏ j, x j (a j)).toReal *
    ∑ t, (G.transition s a t).toReal * f (a,t)

/-- Expected continuation bound under a single pure action against the fixed rivals. -/
def stepPure (G : Game I S) (s : S) (x : StateMix G s)
    (f : G.JointAction s × S → ℝ) (i : I) (b : G.Action i s) : ℝ := by
  classical
  exact ∑ a with a i = b, (∏ j ∈ Finset.univ.erase i, (x j (a j)).toReal) *
    ∑ t, (G.transition s a t).toReal * f (a,t)

/-- Agreement with rational polynomials on a finite rational box cover of
the common payoff box. Each piece agrees wherever both boxes contain the point. -/
def splinePieces (M : ℚ) (f : (I → ℝ) → ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (lo hi : P → I → ℚ) (poly : P → MvPolynomial I ℚ),
    (∀ w : I → ℝ, (∀ i, -(M : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) →
      ∃ j, ∀ i, (lo j i : ℝ) ≤ w i ∧ w i ≤ (hi j i : ℝ)) ∧
    (∀ j (w : I → ℝ), (∀ i, -(M : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) →
      (∀ i, (lo j i : ℝ) ≤ w i ∧ w i ≤ (hi j i : ℝ)) →
      f w = MvPolynomial.eval₂ (Rat.castHom ℝ) w (poly j))

/-- Rational spline prices satisfying the exact Bellman step and the two
leaf inequalities. The regional menu uses the physical transition law. -/
structure SplineCertificate (G : Game I S) (M : ℚ) (m : I → S → ℝ) where
  price : S → (I → ℝ) → ℝ
  smooth : ∀ s, ContDiff ℝ 2 (price s)
  pieces : ∀ s, splinePieces M (price s)
  timeout_le : ∀ s w, feasibleBound M m s w → price s w ≤ 1 + ∑ i, (w i - m i s)
  region_le : ∀ s C, s ∈ C → ∀ z ∈ regionalMenu G 0 (M : ℝ) C m, ∀ w,
    feasibleBound M m s w → (∀ i, z.2 i ≤ w i) → price s w ≤ ∑ i, (w i - z.1 i)
  step : ∀ s w (x : StateMix G s) (Z : G.JointAction s × S → I → ℝ),
    feasibleBound M m s w → (∀ a, feasibleBound M m a.2 (Z a)) →
    (∀ i b, stepPure G s x (fun a ↦ Z a i) i b ≤ w i) →
    price s w ≤ (∑ i, (w i - stepMean G s x (fun a ↦ Z a i))) +
      stepMean G s x (fun a ↦ price a.2 (Z a))

/-- A strictly positive lower bound on the penalized root price.
The root penalty is zero for failure of existence and distance to the
target for failure of a specified payoff. -/
def HasCertificate (G : Game I S) (M : ℚ) (s : S) (penalty : (I → ℝ) → ℝ) : Prop :=
  ∃ m, IsUpperLimit G m ∧ ∃ c : SplineCertificate G M m,
    ∃ gap > (0 : ℝ), ∀ w, feasibleBound M m s w → gap ≤ c.price s w + penalty w

end
end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame Filter
open scoped ENNReal Topology

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S]

private theorem total_eq (G : Game I S) (σ : G.Profile) (i : I)
    (n : ℕ) (h : G.History) :
    total G σ i n h =
      (DeterministicGame.RelativeRows.nominal G).historyTotal (by simp) σ i n h := by
  induction n generalizing h with
  | zero => simp [total]
  | succ n ih =>
    rw [DeterministicGame.RelativeRows.historyTotal_succ]
    simp only [total, DeterministicGame.RelativeRows.nominal, Game.jointPMF_apply,
      DeterministicGame.feasibleContinuation, ih]

private theorem average_eq (G : Game I S) (s : S) (σ : G.Profile) (i : I) (n : ℕ) :
    average G s σ i n = G.expectedAverage s σ i n := by
  rw [average, total_eq, Game.expectedAverage,
    ← DeterministicGame.RelativeRows.nominal_expectedAverageFrom,
    DeterministicGame.RelativeRows.expectedAverage_eq_historyTotal]

private theorem uniformAtPayoff_iff (G : Game I S) (s : S) (v : I → ℝ) :
    UniformAtPayoff G s v ↔ DeterministicGame.UniformAtPayoff G s v := by
  simp only [UniformAtPayoff, DeterministicGame.UniformAtPayoff, average_eq]

private theorem uniformAt_iff (G : Game I S) (s : S) :
    UniformAt G s ↔ DeterministicGame.UniformAt G s := by
  rw [DeterministicGame.uniformAt_iff_exists_payoff]
  simp only [UniformAt, uniformAtPayoff_iff]

private theorem finiteUpper_eq (G : Game I S) (i : I) :
    finiteUpper G i = DeterministicGame.finiteUpper G i := by
  funext N s
  simp only [finiteUpper, DeterministicGame.finiteUpper, DeterministicGame.upperMinmax, average_eq]

private theorem upperLimit_iff (G : Game I S) (m : I → S → ℝ) :
    IsUpperLimit G m ↔ m = DeterministicGame.RegionalOccupation.uniformUpperMinmax G := by
  have limit (i : I) := ((DeterministicGame.RegionalOccupation.uniformUpperMinmax_limits G).1 i).2
  constructor
  · intro h
    funext i
    exact tendsto_nhds_unique ((finiteUpper_eq G i) ▸ h i) (limit i)
  · intro h
    subst m
    intro i
    rw [finiteUpper_eq]
    exact limit i

end

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame

variable {I S : Type} [Fintype I] [Fintype S]

/-- The public regional menu is the menu used in the verified certificate. -/
theorem regionalMenu_eq (G : Game I S) (r M : ℝ) (C : Finset S) (m : I → S → ℝ) :
    regionalMenu G r M C m = DeterministicGame.RegionalOccupation.regionalMenu G r M C m :=
  rfl

end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame
open DeterministicGame.RegionalOccupation (nominalTreeMean nominalTreeCeiling
  stateProductProfile stateProductProfile_initial)
open scoped ContDiff

noncomputable section

variable {I S : Type} [Fintype I] [Fintype S] {G : Game I S}

omit [Fintype I] [Fintype S] in
private theorem feasibleBound_iff {M : ℚ} {m : I → S → ℝ} {s : S} {w : I → ℝ} :
    feasibleBound M m s w ↔
      DeterministicGame.RegionalOccupation.feasibleCeiling (M : ℝ) m s w :=
  Iff.rfl

omit [Fintype I] [Fintype S] in
private theorem splinePieces_iff (M : ℚ) (f : (I → ℝ) → ℝ) :
    splinePieces M f ↔ CertificatePayoffs.RationalPiecewiseOn
      (DeterministicGame.RegionalOccupation.rationalPriceBox (I := I) M).realSet f := by
  have box (w : I → ℝ) :
      w ∈ (DeterministicGame.RegionalOccupation.rationalPriceBox (I := I) M).realSet ↔
        (∀ i, -(M : ℝ) ≤ w i ∧ w i ≤ (M : ℝ)) := by
    simp only [CertificatePayoffs.RationalBox.realSet,
      DeterministicGame.RegionalOccupation.rationalPriceBox, Set.mem_ofPred_eq, Rat.cast_neg]
  constructor
  · rintro ⟨P, fin, lo, hi, poly, cover, repr⟩
    exact ⟨P, fin, fun j ↦ ⟨lo j, hi j⟩, poly,
      fun w hw ↦ cover w ((box w).1 hw),
      fun j w hw hj ↦ repr j w ((box w).1 hw) hj⟩
  · rintro ⟨P, fin, boxes, poly, cover, repr⟩
    exact ⟨P, fin, fun j ↦ (boxes j).lower, fun j ↦ (boxes j).upper, poly,
      fun w hw ↦ cover w ((box w).2 hw),
      fun j w hw hj ↦ repr j w ((box w).2 hw) hj⟩

private theorem nominalTreeMean_eq (s : S) (σ : G.Profile) (f : G.JointAction s × S → ℝ) :
    nominalTreeMean G s σ f = stepMean G s (fun j ↦ σ j (Game.History.initial s)) f := by
  classical
  unfold nominalTreeMean stepMean
  apply Finset.sum_congr rfl
  intro a _
  rw [G.jointPMF_apply σ (Game.History.initial s) a]
  rfl

private theorem nominalTreeCeiling_le_iff (s : S) (σ : G.Profile)
    (f : G.JointAction s × S → ℝ) (i : I) (z : ℝ) :
    nominalTreeCeiling G s σ f i ≤ z ↔
      ∀ b, stepPure G s (fun j ↦ σ j (Game.History.initial s)) f i b ≤ z := by
  let g (b : G.Action i s) :=
    stepPure G s (fun j ↦ σ j (Game.History.initial s)) f i b
  change (⨆ b, g b) ≤ z ↔ ∀ b, g b ≤ z
  exact ⟨fun h b ↦ (le_ciSup (Set.finite_range g).bddAbove b).trans h, ciSup_le⟩

private def fromVerified {M : ℚ} {m : I → S → ℝ}
    (c : DeterministicGame.RegionalOccupation.RationalSplineCertificate G M m) :
    SplineCertificate G M m where
  price := c.price
  smooth := c.smooth
  pieces s := (splinePieces_iff M _).2 (c.polynomial s)
  timeout_le s w hw := c.timeout_le s w (feasibleBound_iff.1 hw)
  region_le s C hs z hz w hw cap :=
    c.good_le s C hs z (regionalMenu_eq G 0 (M : ℝ) C m ▸ hz) w (feasibleBound_iff.1 hw) cap
  step := by
    intro s w x Z hw hz hp
    let σ := stateProductProfile x
    have initialMix : (fun i ↦ σ i (Game.History.initial s)) = x :=
      funext (stateProductProfile_initial x)
    have hceil i : nominalTreeCeiling G s σ (fun a ↦ Z a i) i ≤ w i :=
      (nominalTreeCeiling_le_iff s σ _ i (w i)).2 (by simpa only [initialMix] using hp i)
    simpa only [nominalTreeMean_eq, initialMix] using
      c.step s w σ Z (feasibleBound_iff.1 hw) (fun a ↦ feasibleBound_iff.1 (hz a)) hceil

private def toVerified {M : ℚ} {m : I → S → ℝ} (c : SplineCertificate G M m) :
    DeterministicGame.RegionalOccupation.RationalSplineCertificate G M m where
  price := c.price
  smooth := c.smooth
  polynomial s := (splinePieces_iff M _).1 (c.pieces s)
  timeout_le s w hw := c.timeout_le s w (feasibleBound_iff.2 hw)
  good_le s C hs z hz w hw cap :=
    c.region_le s C hs z ((regionalMenu_eq G 0 (M : ℝ) C m).symm ▸ hz) w
      (feasibleBound_iff.2 hw) cap
  step := by
    intro s w σ Z hw hz hceil
    simpa only [nominalTreeMean_eq] using
      c.step s w (fun i ↦ σ i (Game.History.initial s)) Z (feasibleBound_iff.2 hw)
        (fun a ↦ feasibleBound_iff.2 (hz a))
        (fun i ↦ (nominalTreeCeiling_le_iff s σ _ i (w i)).1 (hceil i))

private theorem hasCertificate_iff (M : ℚ) (s : S) (penalty : (I → ℝ) → ℝ) :
    HasCertificate G M s penalty ↔
      ∃ c : DeterministicGame.RegionalOccupation.RationalSplineCertificate G M
        (DeterministicGame.RegionalOccupation.uniformUpperMinmax G),
        ∃ gap > (0 : ℝ), ∀ w,
          DeterministicGame.RegionalOccupation.feasibleCeiling (M : ℝ)
            (DeterministicGame.RegionalOccupation.uniformUpperMinmax G) s w →
          gap ≤ c.price s w + penalty w := by
  constructor
  · rintro ⟨m, lim, c, gap, pos, margin⟩
    obtain rfl := (upperLimit_iff G m).1 lim
    exact ⟨toVerified c, gap, pos, fun w hw ↦ margin w (feasibleBound_iff.2 hw)⟩
  · rintro ⟨c, gap, pos, margin⟩
    exact ⟨_, (upperLimit_iff G _).2 rfl, fromVerified c, gap, pos,
      fun w hw ↦ margin w (feasibleBound_iff.1 hw)⟩

end
end UniformNashCertificates

namespace UniformNashCertificates

open StochasticGame

variable {I S : Type} [Fintype I] [Fintype S]

/-- A rational spline certificate with positive root margin exists exactly
when the game has no uniform Nash payoff from the chosen initial state. -/
theorem no_uniformAt_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAt G s ↔ HasCertificate G M s (fun _ ↦ 0) := by
  rw [uniformAt_iff, hasCertificate_iff]
  simpa only [DeterministicGame.RegionalOccupation.PositiveFreeMargin, add_zero] using
    DeterministicGame.RegionalOccupation.no_uniformAt_iff_rationalSpline (G := G) M s hM

/-- A rational spline certificate with positive distance-adjusted margin
exists exactly when the specified payoff is unavailable as a uniform Nash payoff. -/
theorem no_uniformAtPayoff_iff_rationalSpline (G : Game I S)
    (M : ℚ) (s : S) (v : I → ℝ) (hM : G.rewardBound < (M : ℝ)) :
    ¬ UniformAtPayoff G s v ↔ HasCertificate G M s (fun w ↦ dist w v) := by
  rw [uniformAtPayoff_iff, hasCertificate_iff]
  exact DeterministicGame.RegionalOccupation.no_uniformAtPayoff_iff_rationalSpline
    (G := G) M s v hM

end UniformNashCertificates

#print axioms UniformNashCertificates.no_uniformAt_iff_rationalSpline
#print axioms UniformNashCertificates.no_uniformAtPayoff_iff_rationalSpline
