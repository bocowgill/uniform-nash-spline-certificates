# Sturm–Tarski source backport

This library carries the local import dependencies of TauCeti's whole-line
signed Sturm–Tarski theorem. The source is pinned to TauCeti commit
`1c497c347f615b3087cb605f8cf743e591376105`. The two modules under
`Mathlib/` are from Mathlib commit
`6b7abb3c7686292736be2955bd3eb9ebf63b456a`. Original copyright headers
and the Apache-2.0 license accompany the source.
[TauCeti theorem](https://github.com/TauCetiProject/TauCeti/blob/1c497c347f615b3087cb605f8cf743e591376105/TauCeti/Algebra/Polynomial/Sturm/Infinity.lean#L180) ·
[Mathlib source commit](https://github.com/leanprover-community/mathlib4/tree/6b7abb3c7686292736be2955bd3eb9ebf63b456a)

The backport changes local import paths and adapts several lemmas to the
project's Lean 4.35.0 and Mathlib API. The release uses Mathlib's
`Polynomial.neg_mod` directly. In the scalar proof, the
real-closed-field dependency is replaced by the particular intermediate
value property needed for constant sign on root-free intervals. The
real instance of that property is proved from polynomial continuity.
The project adapter proves that the specialized pseudo-remainder chain
meets the upstream theorem's hypotheses.
[Real intermediate value property](TauCeti/FieldTheory/RealClosure/IVT.lean) ·
[Chain adapter](../DeterministicGame/ScalarSturmTarski.lean)
