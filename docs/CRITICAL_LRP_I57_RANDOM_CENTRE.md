# Hydro mixed window: accepted random-centre volume half

## Accepted PARTIAL scope

`smx9dmjtx/m7` supplies the configuration-level random-centre decomposition and
its normalized volume term. It is independently rebuilt and integrated at
`Analysis/GyrationMoments/I57RandomCentre/Volume.lean`. All seven audited theorem
exports use only `propext`, `Classical.choice`, `Quot.sound`.

**This is not hSecond, not a repaired I.5.7, and not a new FULL row.** The ledger
remains **49 FULL / 21 PARTIAL / 5 NOT FORMALIZED**, with target **74 FULL**
from the user's new instruction of 25 additional statements. Production build
and import-closure now include **2,118 modules**.

## Exact configuration-level decomposition

Let `N = |K ∩ B_r|`, `K = |K|`, `S = Σ_{x∈K}〈x,u〉²`, and
`S_y = Σ_{x∈K}〈x-y,u〉²`. Given the usual nonnegative constant `C` with
`〈v,u〉² ≤ Cρ(v)²`, a pointwise squared-linear-form expansion gives

`q_u(x) ≤ 2q_u(x-y) + 2C r²` whenever `y ∈ B_r`.

Summing over the window with its cluster intersection indicator supplies,
without dividing by `N`,

$$N^2 S \le 2N\sum_{y\in K\cap B_r} S_y + 2C r^2 N^2 K.$$

This is `windowSecond_le_shifted_add_volume`. The global spatial index `x` is
not assumed to lie in the ball, the overlap uses the actual finite ball's
`clusterVolIn`, and spatial moments are genuine `spatialMomentENN` expressions
at the cutoff—not freely translated synthetic windows. No `toReal` or `top`
conversion is used in this integral-form inequality.

Letting `V = E[N²K]`, `N≤K` gives `V≤connMass`, proved in
`windowSq_mul_cluster_le_connMass`.

## Normalized volume estimate

`connMass_toReal_le_of_ne_top` and `connMass_ne_top_of_ne_top` reformulate the
existing fourth-moment/Cauchy–Schwarz/universal-tightness bound using just a
finite first cutoff moment, rather than hiding the sharpness input. At
`d=3α`, this provides
`connMass/(r^(4α)χ) → 0` from only hP and Hydro, in
`connMass_div_fourAlpha_chi_tendsto_zero`:
the normalization is helped by both `χ^3` and Hydro’s median decay squared to
the `3/2`, rather than inferred from I.4.20.

Consequently
`windowSq_mul_cluster_div_fourAlpha_chi_tendsto_zero` proves the same normalized
result for the volume integral `V`, and
`rpow_two_mul_windowSq_mul_cluster_div_mixedDenom_tendsto_zero` proves the
actual required estimate
`r² V / (r^(4α)max(F_u,r²χ)) → 0`.

This **closes the volume half** of the recentering method, not the critically
weighted retained spatial piece.

## Exact remaining obligation

It remains to prove, for every fixed direction under only the real source
inputs,
`W / (r^(4α)max(F_u,r²χ)) → 0`, where

$$W = E\left[N\sum_{y\in K\cap B_r}\sum_{x\in K}\langle x-y,u\rangle^2\right].$$

Equivalently, in an ordered four-point presentation, this is the shift-weighted
joint connectivity sum with `w_u(x-y)`. The document does **not** supply this
as a named theorem or rename it as an already applicable input. Merely knowing
that each fixed-y shifted spatial moment equals the original does not control
the correlated random-centre expectation. That is precisely the remaining
problem in any attempted proof of the ordinary `hSecond`.

Existing bare double Gladkov or pointwise absorption still cannot fill this:
exact K4 computations reject a blanket retained-by-missing estimate, and the
borderline |B|χ window diagrams do not provide an automatic median factor.
No cutoff-family counterexample meeting every one of hP, d=3α, and Hydro was
found or claimed.

## Verification

Independent original focused compilation and seven standard-only axiom reports:
`.scratch/ongoing-validation/i57-random-centre-volume-review.log`.
Migrated focused build:
`.scratch/ongoing-validation/i57-random-centre-integrated-focused.log`.
Full parent build and import closure (2,118 modules):
`.scratch/ongoing-validation/i57-random-centre-parent-build.log`.
No dashboard/FULL claim, final release, commit, push or CI action is implied.
