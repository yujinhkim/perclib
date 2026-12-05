# Proposition I.4.20: the Case-1 branch

`VolumeMoments/HigherMoments/I420/CaseOne/{Defs,Order,Decorrelation,Main,Sharpness}.lean`
completes the **Case-1 branch** of Proposition I.4.20 on an arbitrary normalized
`SourceModelData`, for every natural $p\ge 1$.

## Principal statement

`CaseOne.propositionI420_caseOne_of_sharpness` takes $3\alpha<d$ and only the
named phase-transition inputs `SubcriticalFiniteMean` and uncut critical-mean
divergence. It proves

$$
\frac{\mathbb E_{\beta_c,r}|K|^p}
{(2p-3)!!\,(\mathbb E_{\beta_c,r}|K|^2/\mathbb E_{\beta_c,r}|K|)^{p-1}
 \mathbb E_{\beta_c,r}|K|}\longrightarrow 1
$$

and regular variation of $\mathbb E_{\beta_c,r}|K|^p$ of index $(2p-1)\alpha$.
`PropositionI42Source.caseOne` supplies both the normalized first-moment limit
and `IsLogErrorFunction M.p2H`; the latter supplies the logarithmic integrability
without an extra consequence-shaped hypothesis. Those two named phase-transition
inputs are not asserted to have been proved here.

`CaseOne.propositionI420_caseOne` retains the equivalent development-level
interface when the normalized first-moment limit and `LogarithmicallyIntegrable
M.p2H` are available separately. It derives the Case-1 second-moment asymptotic
of Proposition I.4.15, rather than assuming it.

## Mathematical assembly

- The ordinary atlas bound and the exact first-/second-moment asymptotics give
  the upper and lower orders $\mathbb E|K|^m\asymp_m r^{(2m-1)\alpha}$.
  The lower order uses Lyapunov's divided form
  $(\mathbb E|K|^2)^n\le\mathbb E|K|^{n+1}(\mathbb E|K|)^{n-1}$.
- BK and Harris–FKG on the actual infinite cutoff law give both halves of
  Case-1 decorrelation. The exclusion defect is at most an ordinary
  $(p+2)$-moment. Ball growth and $(2p+3)\alpha<d+2p\alpha$ give the squeeze.
- The arbitrary-$p$ Russo core provides measurability, compact absolute
  continuity and the exact a.e. binomial derivative. Mass transport identifies
  the endpoint term, the scalar normalization tends to $\alpha$, and the
  completed second induction gives all $p$ including the $p=1,2$ bases.
- The source ball is the actual normalized-source ball, and the moment family
  is the genuine cutoff moment at $\beta_c$, not a finite-window law. No
  `SubcriticalFiniteMean`-free proof, no finite-moment deduction at $\top$, and
  no cutoff-family shortcut is used.

The independently reviewed scratch origin was `.ultramath/smx6qbmks/m8/Case1`.
Its temporary note that Case-1 `p2H` log-integrability was not available is
superseded by the integrated `I42/Cases12` producer used in `Sharpness.lean`.

## Boundary and validation

This completes **Case 1 only**. It does not close Cases 2 or 3 of Proposition
I.4.20, the three-alternative Proposition I.4.15, or Proposition I.1.6. The
ledger therefore stays PARTIAL for all three rows.

Each of the five modules was rebuilt with

```bash
lake env lean -DwarningAsError=true -DautoImplicit=false \
  -Dweak.linter.mathlibStandardSet=true <file>
```

The five submitted capstones and the sharpness consumer print only `propext`,
`Classical.choice` and `Quot.sound`. No count of modules or build jobs is used
as evidence for a ledger promotion.
