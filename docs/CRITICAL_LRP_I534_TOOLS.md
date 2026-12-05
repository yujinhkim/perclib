# Conditional tools for Lemma I.5.34

`LevyAnalysis/I534/{TestMoment,TailMoment,FactorialCore,Determinacy}.lean`
contains the independently reviewed `.ultramath/smx6qbmks/m5` analytic-tools
packet. These are reductions, not a proof of I.5.34.

- `TestMoment.lemma_I_5_34_of_compact_moment_bound` transports an explicit
  compact-set estimate `N[μ(Λ)^p] ≤ C(Λ)^p p!` to every compactly supported
  continuous φ, with `C(φ) = ‖φ‖ C(tsupport φ)`. Genuine finiteness of compact
  masses is retained, so no `toReal ⊤ = 0` inference is used.
- `LinMoment.lintegral_pow_le_of_exp_tail` proves the matching exponential-tail
  factorial-moment bound by layer cake and Gamma integrals; the Markov
  comparison goes in the opposite direction.
- `FactorialBound.factorial_moment_of_conv_recursion` gives the binomial
  factorial recursion, and the other comparison lemmas absorb `(Kp)^p` or an
  exponential prefactor into the source's factorial shape.
- `FactorialDeterminacy.Measure.eq_of_forall_moment_eq_of_factorial_bound`
  gives scalar finite-measure determinacy through the existing moment/MGF
  machinery. Multivariate determinacy is a separate later-application issue,
  **not** a premise to the estimate stated in Lemma I.5.34 itself.

Still missing are the genuine canonical-moment or diagrammatic compact-set
estimate, the precise per-tree Green-function contribution and their actual
excursion-measure carrier. A separately named `C(φ)` or compact-mass bound is
not discharged by these reductions. The row stays PARTIAL.

All four modules passed strict focused rebuilds with warning-as-error enabled.
Their printed axiom lists use only `propext`, `Classical.choice` and
`Quot.sound`.

## Additional primitive tree/decay infrastructure

`LevyAnalysis/I534/Primitive` adds an explicit finite binary-tree prefix code,
Riesz-ball identities, decay-weight integrability, and subtree/root bounds
under an **explicit `hconv` premise**. Its source-comment claims of additional
`diagramSum_le`, `diagramMoment_le` and companion convolution results were
removed during integration because those results are not proved. `convConst`
is unused and is not a convolution theorem. See
`docs/CRITICAL_LRP_I534_PRIMITIVE.md`. This does not change the PARTIAL status.
