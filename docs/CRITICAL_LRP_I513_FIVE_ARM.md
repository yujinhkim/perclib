# First five-arm error of Lemma I.5.13

## Exact analytic source estimate

`Analysis/GyrationMoments/I513/FirstFiveArm/Basic.lean` proves the first
squared-displacement error bound in the source's exact order. For arbitrary
normalized loop-safe `SourceModelData`, the theorem
`exists_firstFiveArm_sourceOrder_error_bound` gives a positive `C` and eventual

$$D_r \le C r^{d+3α}(\log r)^{-2},$$

where
$$D_r = \sum_{x,z,a,b}\sum_{y\in B_r}
 τ_r(0,a)τ_r(a,x)τ_r(a,b)τ_r(b,y)τ_r(b,z)‖y‖_2^2.$$

All probabilities are from the genuine infinite-volume loop-safe cutoff law;
only `y` is restricted to the source ball. `τ_r` is represented by the existing
`M.cutTwoPointE` extended-real probability, and the source weight is converted
with `ofReal sqEuclid` because it is nonnegative. No finite-window law,
canonical exact-power-law replacement, or expectation-identity assumption
occurs. The written sum is explicitly permuted from the computational order
using nonnegative Tonelli; no informal reorder step is inserted.

Inputs are the literal `M.Case2HD ∨ M.Case3HD`, `M.SubcriticalFiniteMean` and
uncut critical-mean divergence. The first-moment asymptotic required by I.5.12
is established from them by `tendsto_cutMassReal_ratio_of_HD23`; no extra hP
or HD+ handoff is added.

## Proof content

* The two free rows are evaluated exactly with source translation invariance,
  leaving $\chi_r^2$ times the core
  $\sum_{y,a,b} 1_{y\in B_r}τ(0,a)τ(a,b)τ(b,y)‖y‖_2^2$.
* The three-variable inequality uses the coordinatewise identity
  `y = a + (b-a) + (y-b)` and proves
  $‖y‖_2^2 \le 3(‖a‖_2^2+‖b-a‖_2^2+‖y-b‖_2^2)$ by elementary squares.
* The last term is reversed precisely to `weightedTriangleX M r (-y)` using
  the source-law translation/symmetry identities; the other two terms are the
  ordinary and shifted I.5.12 weighted triangles. Negation preserves the
  reflection-invariant source ball, so all endpoint estimates are on-domain.
* The resulting weighted-ball estimate is combined with the exact finite-ball
  count and $\chi_r^2$ bound, with constants kept explicit enough to avoid any
  accidental infinities. The factor `C = 9 K A² B` captures the three-way
  displacement split and the final product of constants; it need not be the
  source's optimal constant.
* All four I.5.12 regimes are calibrated to the **inverse** square of the
  logarithm. The `d=7`, `d=8` and larger regimes use eventual
  $(\log r)^2 \le r^{α/2}$ and $(\log r)^3 \le r^α$ from Mathlib, while the
  marginal remaining branch has the exact same form. The PDF layout was
  consulted because raw text can obscure the negative exponent.

## Remaining mathematical work

This bound on the first analytic diagram initially preceded the expectation
factorization. The integrated
`Analysis/GyrationMoments/I513/ExpectationGaps/{Basic,Main,Audit}` packet now
supplies the genuine I.4.12 `apartSet` comparison for the first **two** leading
terms, with explicit literal five-arm sums and correct weights. It transfers
this first diagram analytically to a finite-real first expectation-gap bound.
Its exact second expectation inequality is proved in `ℝ≥0∞`; its real form
retains finiteness of the second diagram. See
`docs/CRITICAL_LRP_I513_EXPECTATION_GAPS.md` for the checked scope.

The companion
`Analysis/GyrationMoments/I513/SecondFiveArm/{Basic,Main,Audit}` now proves the
second analytic diagram weighted by $‖x‖²$ and its attendant
triangle/spatial-moment remainder; see
`docs/CRITICAL_LRP_I513_SECOND_FIVE_ARM.md`. It bounds the actual diagram by
the radial second cluster moment times $O(r^{d+\alpha}(\log r)^{-2})$, through
the exact $‖a‖²+\|x-a\|²$ split and proved uncut triangle-shell/lower-gyration
estimates. Combining it with the second real expectation gap still requires the
source-finite-moment penetration rather than setting an infinite radial moment
to zero. The integrated `I513/CrossTerms/{Basic,Main,Audit}` now supplies those
separate genuine I.4.12 mixed estimates, including the exact H-graph
translation/reflection of the relative arm; see
`docs/CRITICAL_LRP_I513_CROSS_TERMS.md`. This closes the control of both actual
signed cross sums but is not the normalized assembly. It also proves radial
finiteness from exact coordinate directional moments, ready for the remaining
second leading-gap wrapper. `I513/SecondExpectation` now supplies that complete
second real bound, and `I513/NormalizedAssembly` supplies the full analytic
five-arm remainder and both raw-coefficient ratio-one statements. Neither ratio
alone provides the remaining $O((\log r)^{-2})$ coefficient replacement error;
that replacement and final normalized ODE assembly remain open. See
`docs/CRITICAL_LRP_I513_NORMALIZATION.md`. The generic I.5.8 signed parity cancellations and
all-connected sharp error bounds remain useful infrastructure but are not the
new mixed estimates themselves. Likewise, the completed
I.5.8 compact-AC derivative and separate `LatticeBallRiemannAsymptotic` do not
by themselves finish I.5.13. No final I.5.13 (or I.5.18) asymptotic or small-$o$
error assembly is claimed. I.5.13 therefore stays **PARTIAL**, with no FULL
promotion.


## Verification

The independent build generated `Basic.olean`, then `Audit.olean` imported and
re-checked both source declaration shape and axioms. All ten reports use only
`propext`, `Classical.choice` and `Quot.sound` under the required strict flags.
The migrated production module and audit pass too. The `smx6xroh2` swarm is
closed with two accepted Case-3/I.5.13 analytic contributions, both reviewed
at PARTIAL scope and neither counted as a new FULL row.
