# Corner-safe even-spatial-moment induction

`Analysis/GyrationMoments/LaplaceAE/{EvenMomentInduction,DrivenODEAE,FactorialBound}.lean`
integrates the corrected `.ultramath/smx6stqzi/m6` moment packet.

## Correct analytic interface

`driven_ode_ae` assumes compact absolute continuity on every finite interval
and the differential equation **only almost everywhere**. The proof constructs
$$E(r)=c+\int_{r_0}^r h(s)s^{-a-1}\,ds-f(r)r^{-a},$$
shows $E'=0$ almost everywhere, uses absolute continuity to make $E$ constant,
and obtains $f(r)=r^a(c+A(r))$ after $E(r_0)=0$. Karamata's primitive theorem
with locally bounded driver yields $f\sim h/(b-a)$ when $b>a>0$.
There is no `HasDerivAt` at every attained radius and no corner has to be
ignored in the statement. `RegularlyVaryingAtTop.mul_one_add` preserves the
index under an error factor tending to one.

`evenMoment_laplace_induction_ae` and its cutoff instantiation
`source_evenMoment_laplace_induction_ae` prove, for each $p\ge 1$,
the asymptotic
$$\mathbb E[\sum_{x\in K}\langle x,u\rangle^{2p}]
 \sim \frac{(2p)!}{2^p}(F_1/G)^pG,$$
with all of the following assumptions explicitly retained:
* the genuine a.e. version of the spatial ODE (I.5.22);
* compact absolute continuity of each real spatial moment;
* regular variation of $G$ of index $\alpha$ and of $F_1$ of index $2\alpha$;
* eventual positivity of $F_1$ and $G$, and local boundedness of the ODE driver.
  Their monotonicity/measurability in the cutoff radius is proved from the
  production monotone moment APIs.

The earlier all-radii statements are labelled generic all-radii work rather
than used to claim that I.5.14 has only two inputs. `dispCoeff_recurrence`
and `i527_constant` prove the exact coefficient recurrence and the factorial
constant required by the final arithmetic.

## Stable branch extension

`LaplaceAE/StableMoment/Basic.lean` now defines the exact α<2 trinomial
coefficient recurrence and proves positivity, the finite-sum/driver asymptotics,
and the corresponding corner-safe induction through `driven_ode_ae`. At stage
`p` the solver index gap is `2p−α`. Its source wrappers use the genuine
arbitrary normalized `higherMoment`, `higherODERhs`, `higherTrinomialSum`,
`cutMoment` and `sourceBallPow`. Compact absolute continuity supplies the local
driver bound; nonzero directions supply source-ball positivity through the
already proved `sourceBallPow_pos`. This is substantive additional induction
work, not a complete percolation lemma. The exact spatial ODE, first-moment
regular variation/normalization and I.5.18 remain inputs, and the EGF identity is
not proved. See `CRITICAL_LRP_STABLE_MOMENT_AE.md`.

## Scope

The actual spatial ODE and its estimation prerequisites, the two regularity
inputs and the local driver bounds remain open analytic work. The $\alpha<2$
MGF-normalised branch is outside this packet. Nothing substitutes a conditional
ODE for the genuine source statement, and the formalization of I.5.14 remains
PARTIAL. The proof is not promoted to I.5.21, I.5.22, I.5.27 or I.5.30 merely
because its induction and arithmetic are established.

All three modules passed fresh independent strict elaboration; the reported
five capstone checks use only the standard foundational axioms `propext`,
`Classical.choice` and `Quot.sound`.
