# Conditional assembly from moment asymptotics to Theorem I.1.6

`Analysis/ClusterVolumeTail/I16Assembly/{Defs,Main,Restoration,Capstone}.lean`
integrates the independently rebuilt `.ultramath/smx6qbmks/m7` packet.

## Derived downstream content

Given the normalized first-moment limit, the size-biased second-moment limit
`E|K|²/E|K| ~ A r^(2α)` with `A>0`, and all higher-moment limits of
Proposition I.4.20, `SmxM7.theorem_I_1_6_of_moment_propositions` derives both
halves of Theorem I.1.6 under `β_c>0`, `SubcriticalFiniteMean` and almost-sure
finiteness of the critical cluster. It produces the real $n^{-1/2}$
volume-tail display with the source factor
`(α/β_c)√(2/(πA))` and the frozen-anchor ENNReal moment form.

The volume-law/Bochner moment bridge, moment finiteness from sharpness,
constant normalisation, all-order weak convergence and the I.1.7/χ² limit
mechanics are discharged internally. `Restoration.exists_restoration_I35`
uses the completed arbitrary-source I.3.1 ghost restoration coupling; the
estimate (I.3.5) is not added as a hypothesis of the top-level assembly.
The printed second-moment constant is correctly converted to the size-biased
constant: distinct local meanings of `A` are normalization bookkeeping, not
by themselves a source contradiction.

## Boundary

The moment propositions and almost-sure critical-cluster finiteness remain
visible. Case 3 of I.4.2, all alternatives of I.4.15 and I.4.20, and
`θ(β_c)=0` are not proved by this assembly. No finite-window cutoff law,
`toReal ⊤ = 0` step or named target result is used to evade them. The
Case-1 and Case-2 producers of I.4.2 do not by themselves close the
three-alternative hypothesis. The I.1.6 ledger row therefore stays PARTIAL.

`Defs`, `Main`, `Restoration` and `Capstone` passed independent ordered strict
builds. Their reported declaration axioms are `propext`, `Classical.choice`
and `Quot.sound`.
