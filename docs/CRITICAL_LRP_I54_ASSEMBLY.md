# Corrected Corollary I.5.4: HD assembly and exact remaining boundary clause

## Status

**New compiled PARTIAL support, not a FULL numbered-row promotion.**  The three
`HD` alternatives are now covered by the corrected two-sided statement (with
Theorem I.2.13 retained as its named upper predecessor).  The fourth HD+
alternative still needs its genuine all-pairwise-distinct spatial four-point
limit.  No source coverage is inferred from the number of declarations.

The source file is
`PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Assembly.lean`, with strict
output in `logs/Assembly.strict.log`.

## Literal source display and correction

The supplied source (`paper-tex.txt`, Corollary I.5.4, lines 1578–1597) prints

$$r^{-2}\sum_{x\in B_r}\mathbb P_{\beta_c}(0\leftrightarrow x)
  \asymp r^{-d+\alpha},\qquad \alpha<2.$$

Its own proof instead uses

* Theorem I.2.13: $\sum_{x\in B_r}\tau(0,x)\le C r^\alpha$; and
* cutoff mass concentration followed by cutoff domination and the first-moment
  lower bound: $\sum_{x\in B_{Cr}}\tau(0,x)\succeq r^\alpha$.

After monotonicity/dilation and uniformly treating bounded radii, these give

$$r^{-d}\sum_{x\in B_r}\tau(0,x)\asymp r^{-d+\alpha}.$$

They do not prove the displayed `r^-2` normalization.  Production theorem
`I54.not_literal_squaredSourceBallAverage_upper` independently refutes that
literal upper comparison when `d-α>2`: the diagonal term `τ(0)=1` forces the
left side to be at least `r^-2`, whereas the proposed bound decays strictly
faster.  The correction is not a renaming of that false display, and this
packet makes no literal FULL claim.

For the exponent gloss, the usual spatially averaged `Θ` formulation is
`r^-d sum_Br τ Θ r^(-d+2-η)`.  The repaired comparison gives `η=2-α`.
Equivalently the unnormalised source-ball mass is `Θ(r^(2-η))=Θ(r^α)`.  This
is not a claim of regular variation or ratio-one asymptotics.

## What is newly proved

1. `threeAlpha_lt_of_hd_of_alpha_lt` performs the complete source-regime
   reduction at `α<2`: alternative 1 is strict already; alternative 2 has
   `d>6>3α`; alternative 3 forces `α=2` and is impossible.
2. `strict_or_boundary_of_hdplus_of_alpha_lt` leaves exactly
   `d=3α<6` with `Hydro M` outside strict Case 1.
3. `exists_hd_normalizedSourceBallAverage_lower` and
   `exists_hd_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage`
   cover the complete `HD M` source domain.  The lower side uses the completed
   actual uncut Case-1 mass concentration.  The upper side takes exactly
   `M2I215.SpatialTwoPointAverage M`, the named I.2.13 conclusion.
4. `exists_hd_spatiallyAveragedEta_two_sub_alpha_of_spatialTwoPointAverage`
   and `exists_hd_sourceBallMass_eta_two_sub_alpha_of_spatialTwoPointAverage`
   express the same repaired comparison in the two standard exponent forms.
5. `exists_hdplus_normalizedSourceBallAverage_comparison_of_spatialTwoPointAverage`
   assembles all four alternatives, but its boundary hypothesis is the actual
   coordinate-basis `DistinctSecondWindowLimit`, scoped to the boundary case.
   This is an exact reduction and is deliberately not advertised as FULL.

All probability sums are at the actual uncut critical source law.  There is no
finite-window substitute, `cutoffPiFamily`, totalized-`⊤` cancellation,
pointwise-bound substitution, or new scalar `hDistinct`/`d=dtarget` premise.

## Exact remaining gap for corrected FULL I.5.4

Under the project's permitted named external predecessors, the only unclosed
spatial clause is:

> for every `i : Fin M.d`, in the regime `d=3α<6`, `Hydro M`, `α<2`,
> `DistinctSecondWindowLimit M (Pi.single i 1)`.

Its numerator is the genuine normalized cutoff weighted four-point sum over
`0,y,z,x` with all six pair inequalities.  Its denominator is exactly
`r^(4α) * max(F_i(r), r^2 χ(r))`.  The established diagonal decomposition,
mixed-window ODE, radial gyration, mass concentration, and uncut lower-bound
transport already handle every later step.  Theorem I.2.13 remains explicit
on the upper side, as permitted for a genuine predecessor.

An attempted retained-E/F shortcut was checked and rejected.  Applying
three-point Gladkov to both retained triples and weighted Hölder in the global
spatial variable leaves an external two-point diagram proportional to

$$\sum_{y,z\in B_r}\tau(0y)^{1/2}\tau(0z)^{1/4}\tau(yz)^{1/4}.$$

Ordinary source-scale power counting gives only `O(r^(4α))`, not the required
little-`o`; discarding distinctness or claiming hydro decay here would be
unjustified.  No compiled or mathematical completion is claimed from that
calculation.  This is consistent with the existing retained-K4 obstruction to
pointwise E absorption.

## Validation and axioms

Run `./validate.sh` from this member directory.  It invokes the production
Lake environment read-only with the required

`lake env lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`

focused check, own `-R`, and import-matched outputs
`.buildlib/PercLib/CriticalLRP/Analysis/GyrationMoments/I54/Assembly.{olean,ilean}`.
It performs no package-wide build.

The checked log reports, for every substantial export, only `propext`,
`Classical.choice`, and `Quot.sound`; in particular no `sorryAx`.  The source
contains no `sorry`, `admit`, `native_decide`, or custom axiom.
