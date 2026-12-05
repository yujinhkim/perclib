# Positive-cutoff Laplace identity for the stable source — PARTIAL

## What is proved

`LevyAnalysis/I530/SourcePositive/Basic` proves, at the literal arbitrary source
source-model Lévy measure `sourceModelPiOne`:

- almost-sure support in the source-radius unit ball, with an ambient norm bound;
- no atom at zero, and finite Euclidean second moment;
- the arbitrary-source Laplace-`cosh` integrability needed for stopped-law real
  exponential moments;
- convergence of compound-geometric truncations of compactly supported exponents.

The cutoff uses the actual source radius; the Euclidean space is only the
coordinate carrier, not an inserted Euclidean or ellipsoidal ball.

`LevyAnalysis/I530/SourcePositive/Main` proves a general compactly supported
Lévy-measure Laplace identity on the real `levyCoshPsi < 1` domain. It uses finite
compound-geometric approximations, exact characteristic-exponent limits, and an
explicitly constructed wider-stretch exponent to dominate truncated exponential
moments. It specializes this to the actual `sourceStableDisplacementLaw` and to
the ordinary Lebesgue integral against its RN displacement density.

## Verification and scope

The coordinator rebuilt both modules under the required strict Lean options and
added ten axiom reports covering source support, second moment, general
cosh/truncation results, the generic MGF theorem, and both source specializations.
All reports contain only the standard foundational axioms. No `sorry`, `admit`,
`native_decide`, custom axiom or model replacement occurs.

This is not the positive-cutoff derivative `α(κ * 1_B * κ)`, common iterated-tree
integrability, or an all-tree stable recurrence. Layer-cake/Euler differentiation
and the actual stable source-tree domination therefore remain open. This was an
unsubmitted member's checked helper direction and does not promote I.5.30.
