# Proof of the rational spline certificate equivalences

Fix a finite stochastic game and a public initial state $`s_0`$. All payoffs and transition probabilities can be real. Choose a rational $`M`$ larger than the sum of the absolute values of the stage-reward entries, which is the reward bound in Lean. Write $`K=[-M,M]^I`$ and $`K_s=\{w\in K:w_i\ge m_i(s)\text{ for every }i\}`$. Here $`m_i(s)`$ is the physical uniform upper minmax value, the common limit of the finite-horizon and sampled discounted upper values when the other players minimize player $`i`$'s payoff with independent randomization conditional on the public history. [Reward bound](FormalConjecturesForMathlib/GameTheory/StochasticGame/Basic.lean) · [Uniform minmax](CertificatePayoffs/SmoothEquivalence.lean)

## Why the upper minmax limit exists

For discount weights $`0<δ≤1`$, the upper value vector is the unique discounted Bellman fixed point. Its graph has a polynomial description with quantifiers over mixed-action weights, payoff thresholds, and continuation values. Signed Sturm–Tarski queries recover the joint sign patterns at roots of the product of the nonzero test polynomials and at roots of its derivative. Together with the signs on the two tails, these determine the patterns realized on the real line. This eliminates one quantified variable at a time and expresses the right-local-minimum test for each value coordinate using finitely many polynomial signs in the discount alone. [Sign determination](DeterministicGame/ParametricProfiles.lean) · [Unary elimination](DeterministicGame/UnaryElimination.lean) · [Discounted Bellman formula](DeterministicGame/DiscountFormula.lean)

The signs stabilize near zero. The right-local-minimum test is then constant there, which makes each continuous coordinate nondecreasing or nonincreasing on a sufficiently small one-sided interval. Its samples at $`\delta_n=1/(n+1)`$ are eventually monotone. They are bounded by the reward bound, so the absolute increments on each tail telescope. Since there are finitely many states, the sum of the coordinate variations bounds the total variation in the sup norm, and the sampled vectors converge. [Monotonicity and variation](DeterministicGame/RightLocalMonotonicity.lean) · [Summable variation](DeterministicGame/HorizonLimits.lean)

The normalized finite-horizon recursion at step $`n+1`$ uses the same Bellman operator whose fixed point is the sample at $`\delta_n`$. Its contraction factor is $`n/(n+1)`$. The summable variation of the moving fixed points lets the finite-horizon values track them and converge to the same $`m_i`$. This limit supplies the uniform punishments, and the same argument in the zero-tolerance auxiliary table game gives the limits used to extract finite stopping trees in both equivalences. [Common limit](DeterministicGame/NormalizedBellman.lean) · [Uniform punishments](DeterministicGame/NominalPunishment.lean) · [Tree extraction](CertificatePayoffs/FixedProfileTrees.lean)

## Certificate inequalities

A feasible step at $`(s,w)`$, with $`w\in K_s`$, consists of a product action distribution and a next bound $`Z(a,t)\in K_t`$ for each joint action $`a`$ and successor state $`t`$. For every player $`i`$ and pure action available to that player, the expected $`Z_i`$ under that unilateral action is at most $`w_i`$. Let $`E`$ denote expectation under the prescribed product distribution and the physical transition row. Put

```math
l=\sum_i \bigl(w_i-EZ_i\bigr),\qquad
B=E\sum_i \bigl(Z_i-w_i\bigr)^2.
```

The unilateral comparisons imply $`l\ge0`$. A certificate assigns a price function $`p_s`$ to each state. Each $`p_s`$ is twice continuously differentiable and agrees with rational polynomials on a finite rational cover of $`K`$. At every feasible step,

```math
p_s(w)\le l + E p_t(Z).
```

A timeout at $`(s,w)`$ has price at most $`1+\sum_i(w_i-m_i(s))`$. A regional option with honest payoff $`b`$ and deviation cap $`d\le w`$ has price at most $`\sum_i(w_i-b_i)`$. The regional menu is the closure of the balanced occupation pairs with exact-cap crossings within the closed region. These option constraints include menus supported on a single state. [Feasible steps and leaf inequalities](CertificatePayoffs/NominalCertificates.lean) · [Regional menus](DeterministicGame/RegionalMenus.lean) · [Rational representation](CertificatePayoffs/RationalPiecewise.lean)

A certificate of failure of existence has $`p_{s_0}(w)\ge\delta`$ throughout $`K_{s_0}`$ for some $`\delta>0`$. For failure at a specified payoff $`v`$, the root test is $`p_{s_0}(w)+\lVert w-v\rVert_\infty\ge\delta`$ throughout the same set. The Bellman and leaf inequalities are shared by both versions. [Root margins](CertificatePayoffs/RationalCertificates.lean)

## Finite stopping trees

The one-step and leaf inequalities imply a price comparison for every finite public stopping tree by induction from its leaves. The internal charge is the slack between the current continuation bound and the honest mean of successor bounds. The terminal charge is the corresponding slack at a regional continuation, with an additional unit charge for a timeout. The game model keeps every feasible public history. Outcomes that are reached only by a unilateral deviation still enter the comparison for that deviation.

A uniform behavioral witness gives arbitrarily cheap such trees. In the specified-payoff version the canonical root ceilings also approach $`v`$. Conversely, a cheap tree can be implemented with uniform minmax punishments and regional continuations. The time cutoff, punishment accuracy, and control of payoff differences give one profile and one threshold that work for every longer horizon. The specified-payoff argument uses tree cost plus distance to $`v`$, so the target is fixed across all tolerances. These facts give the certificate soundness directions and ensure a positive stopping-cost gap under the corresponding failure. [Tree extraction](CertificatePayoffs/FixedProfileTrees.lean) · [Certificate comparison](CertificatePayoffs/NominalCertificates.lean) · [Specified-payoff implementation](CertificatePayoffs/SpecifiedPayoff.lean)

## Smooth prices and state classes

A positive cost gap yields smooth lower prices $`U_s`$ by applying a common small positive translation and smoothing the nominal stopping values. The one-step and leaf inequalities survive, as does a positive root margin. The specified-payoff distance changes under translation by at most the size of the translation.

Cover the payoff box with a finite tensor-product partition of unity of rational quintic splines. Write $`\chi_c`$ for a patch weight. For each patch, a finite decision process based on local minmax comparisons defines classes of states and a finite rank for leaving those classes. Common positive shifts make the smooth prices coincide for states in the same class on a neighborhood of the patch. Rational rounding preserves the rank equality within a class and retains a strictly positive expected decrease per unit probability of changing class. Both properties apply to the physical product distribution at a feasible step. [Smooth prices](CertificatePayoffs/SmoothEquivalence.lean) · [Patch classes and ranks](DeterministicGame/NominalPatchRank.lean) · [Local agreement](CertificatePayoffs/GridPatchAgreement.lean) · [Rank rounding](CertificatePayoffs/RationalRank.lean)

## Rational approximation and exact correction

Approximate the common smooth price on each patch class by a rational spline. A finer rational tensor grid assigns each fine patch a quadratic Taylor polynomial. Uniform continuity of the Hessian controls the Taylor errors at derivative orders zero, one, and two. Round the finitely many quadratic coefficients and combine the jets with the fine-grid weights. The fine-grid derivative bounds and the bounded number of overlapping supports yield simultaneous approximation of the price, gradient, and Hessian. Use one approximant per coarse-patch class. [Quadratic Taylor estimate](CertificatePayoffs/QuadraticJet.lean) · [Rational rounding](CertificatePayoffs/JetRounding.lean) · [Fine-grid overlap](CertificatePayoffs/GridOverlap.lean) · [Approximation theorem](CertificatePayoffs/SplineFineGrid.lean)

Blend the coarse-patch approximants and subtract a small multiple of the blended rational rank. Write $`P_s`$ for the resulting rational spline and $`R_s=P_s-U_s`$ on the payoff box. For any rational $`e>0`$, the construction can make $`|R_s(w)|\le e`$ and ensure

```math
R_s(w)-E R_t(Z)\le e(l+B)
```

at every feasible step. To obtain this estimate, first compare $`R_s(w)`$ and $`R_t(w)`$ at the same price. The local errors cancel within a class. Across classes, their accumulated contribution is paid by the expected rank decrease. For the comparison between $`w`$ and $`Z`$, Taylor expansion gives a common gradient term bounded by a multiple of $`l`$ and a Hessian term bounded by a multiple of $`B`$. Gradient differences across classes are proportional to the square root of the weight of the corresponding patch. Young's inequality absorbs these differences into part of the rank decrease and a further multiple of $`B`$. All constants are fixed before making the approximation sufficiently accurate. [Weighted rank and Taylor estimates](CertificatePayoffs/NormalizedPatchTransport.lean) · [Residual bound](CertificatePayoffs/SplineDensityTransport.lean)

Write $`D(w)=\sum_i(w_i^2-M^2)`$. On the payoff box $`D(w)\le0`$. At a feasible step,

```math
D(w)-E D(Z)=2\sum_i w_i(w_i-EZ_i)-B\le 2Ml-B.
```

For sufficiently small rational $`e`$, set $`a=e(1+2M)`$ and

```math
p_s=(1-a)P_s+eD-e .
```

Since $`P_s(w)-E P_t(Z)\le l+e(l+B)`$, this correction gives $`p_s(w)-E p_t(Z)\le l`$. The terminal right-hand sides are nonnegative. The uniform error bound $`P_s-U_s\le e`$, the nonpositive quadratic term, and the constant $`-e`$ then give the exact terminal inequalities. The corrected price converges uniformly to the smooth price as $`e`$ tends to zero. A strictly positive root margin therefore survives, including when the root price is augmented by the fixed distance to $`v`$. [Quadratic drift](CertificatePayoffs/RationalCorrection.lean) · [Exact certificate assembly](CertificatePayoffs/SplineAssembly.lean) · [Final equivalences](CertificatePayoffs/FinalEquivalence.lean)

## All initial states

A public history determines its initial state. When statewise witnesses exist, define the overall profile by choosing the statewise profile using that observed initial state. At each tolerance the maximum of the statewise thresholds gives a single threshold. This preserves the law from each initial state under both the proposed profile and every unilateral behavioral deviation. The same argument works with a specified payoff vector for each state. Consequently failure of either all-state assertion has a rational certificate at some initial state. Lean gives these implications in `no_uniformAtAll_iff_exists_rationalSpline` and `no_uniformAtAllPayoffs_iff_exists_rationalSpline`. [All-state theorems](CertificatePayoffs/FinalEquivalence.lean)

## Standalone Challenge and proof correspondence

The Challenge computes the expected average payoff by a finite recursion on feasible public histories. The Solution proves equality with the expected average in the underlying game library. It also identifies the limit of the finite-horizon upper minmax values with the floor used in the certificate proof. [Challenge definitions](Challenge.lean) · [Payoff and minmax correspondence](Solution.lean)

For the Bellman condition the Challenge quantifies over one product of mixed actions at a state and compares each player's pure actions. The Solution proves these comparisons are exactly the library's one-step ceiling conditions. It also checks equality of the regional menus and converts rational box covers and certificates in both directions, preserving the root price and its penalty. [Certificate correspondence](Solution.lean)
