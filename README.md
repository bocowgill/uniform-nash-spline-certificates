# Rational spline certificates for uniform Nash equilibrium payoffs in finite stochastic games

We characterize failure of uniform Nash equilibrium payoff existence in finite stochastic games with simultaneous moves and public monitoring. From a given initial state, failure of existence is equivalent to the existence of a finite rational piecewise-polynomial certificate. A second equivalence characterizes failure to attain a prescribed payoff vector. Both certificates use exact Bellman inequalities to bound the cost of every finite public stopping tree, with a positive lower bound at the root. [Proof notes](PROOF.md) · [Neyman (2026), §3.6](https://arxiv.org/html/2611.01151v1#S3.SS6) · [Formal Conjectures #7957](https://github.com/google-deepmind/formal-conjectures/issues/7957)

**Working paper forthcoming.** OpenAI Codex helped formalize the result in Lean.

## Model and solution concept

At each stage, finitely many players observe the current state and simultaneously choose from finite action sets. The state and joint action determine stage payoffs and a distribution over next states. Realized states and actions are public. Each player can condition their behavior on the entire feasible public history and randomizes independently conditional on that history.

Fix a public initial state $`s_0`$. For a profile $`\sigma`$, write $`\gamma_i^N(s_0,\sigma)`$ for player $`i`$'s expected average payoff over the first $`N`$ stages. A vector $`v`$ is a **uniform Nash equilibrium payoff** at $`s_0`$ if, for every $`\varepsilon>0`$, one behavioral profile $`\sigma^\varepsilon`$ and one threshold $`H\ge1`$ satisfy, for every $`N\ge H`$, player $`i`$, and unilateral behavioral deviation $`\tau_i`$,

```math
\left|\gamma_i^N(s_0,\sigma^\varepsilon)-v_i\right|\le\varepsilon,
\qquad
\gamma_i^N(s_0,\tau_i,\sigma_{-i}^\varepsilon)
\le \gamma_i^N(s_0,\sigma^\varepsilon)+\varepsilon.
```

Public observation of the initial state also lets one combine statewise witnesses. At each tolerance, use the profile for the observed initial state and take the maximum of the finitely many thresholds. Thus failure of the all-initial-state existence assertion is equivalent to failure at some initial state. The same combination applies to a specified payoff vector at each state. [Payoff definition](CertificatePayoffs/SpecifiedPayoff.lean) · [Initial-state combination](CertificatePayoffs/AllInitialStates.lean) · [All-state certificate equivalences](CertificatePayoffs/FinalEquivalence.lean)

## Certificate theorem

Take a rational $`M`$ larger than the sum of the absolute stage-reward entries and use payoff box $`[-M,M]^I`$. A certificate assigns each state a twice continuously differentiable price in the continuation payoff bound. Each price is polynomial with rational coefficients on every box of a finite rational cover. The prices satisfy an exact Bellman inequality at every feasible step and upper bounds at timeout and continuation leaves.

- **Failure of existence.** There is no uniform Nash equilibrium payoff at $`s_0`$ if and only if some certificate has a strictly positive lower bound on its root price over feasible initial payoff bounds.
- **Failure at a specified payoff.** A vector $`v`$ is unavailable as a uniform Nash equilibrium payoff at $`s_0`$ if and only if some certificate has a strictly positive lower bound on its root price plus $`\lVert w-v\rVert_\infty`$, where $`w`$ ranges over the same feasible initial bounds.

The same profile must handle every sufficiently long horizon in both statements. The game may have arbitrary real transition probabilities and stage payoffs. Rationality is a property of the certificate pieces and boxes. [Certificate definition](CertificatePayoffs/RationalCertificates.lean) · [Bellman and leaf inequalities](CertificatePayoffs/NominalCertificates.lean) · [Theorems](CertificatePayoffs/FinalEquivalence.lean)

## Proof outline

1. Relate uniform Nash play to the cost of finite public stopping trees. Exact Bellman and leaf inequalities bound each such tree's cost from below. A positive gap in these costs yields smooth lower prices. [Tree extraction](CertificatePayoffs/FixedProfileTrees.lean) · [Smooth equivalences](CertificatePayoffs/SmoothEquivalence.lean)
2. Use local classes of states where the smooth prices agree and a rank that decreases in expectation when the play moves between classes. Approximate the common price separately on each patch by blending rational quadratic Taylor jets. Shared approximants preserve exact agreement within each class. [State agreement](CertificatePayoffs/GridPatchAgreement.lean) · [Rational spline approximation](CertificatePayoffs/SplineFineGrid.lean)
3. Use the rank to pay for differences between classes and a quadratic correction to pay for variation in the next payoff bound. This preserves every Bellman inequality and both types of root margin. [Bellman comparison](CertificatePayoffs/SplineDensityTransport.lean) · [Exact correction](CertificatePayoffs/SplineAssembly.lean)

## Lean verification

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. With Elan installed, run the following commands from the project root.

```sh
lake exe cache get
lake --wfail build Solution Challenge
```

The Mathlib-only Challenge defines the public-history game, the finite-horizon upper minmax limit, and the rational spline certificate. The Solution proves that these definitions agree with the corresponding objects in the proof library. The Comparator configuration selects both payoff equivalences. Lean 4.35.0 reports only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms for either proof. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml)

The imported Formal Conjectures definitions and the Sturm–Tarski backport retain their Apache-2.0 notices. [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/commit/326cddb8eee07ae19c82d4adee81af8288eac55b) · [Imported license](FormalConjecturesForMathlib/LICENSE) · [Sturm–Tarski provenance](SturmTarskiBackport/README.md)

This repository reuses portions of the proof library for the deterministic-transition reduction at commit `e9a0f5e69cf0c16140c53b5ef0776ae6935b7f11`. The imported modules retain their Apache-2.0 license. The following imported modules were extended for this result. [Imported proof library license](DeterministicGame/LICENSE)

- [NominalTreeUniform](DeterministicGame/NominalTreeUniform.lean)
- [RegionalCertificates](DeterministicGame/RegionalCertificates.lean)
- [SmoothNominalPrice](DeterministicGame/SmoothNominalPrice.lean)

The repository is released under Apache-2.0. [License](LICENSE)
