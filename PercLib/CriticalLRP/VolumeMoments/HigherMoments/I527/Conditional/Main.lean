module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Capstone

/-! # Audit entry point for the conditional I.5.27 assembly

The capstones are conditional on the explicitly displayed single-direction
I.5.14 upper estimate.  No axiom, `sorry`, `admit`, or native decision shortcut
is introduced by this packet.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I527.i527Scale_nonneg
#print axioms PercLib.CriticalLRP.I527.i527NormalizedBound_nonneg
#print axioms PercLib.CriticalLRP.I527.volume_factorial_le_four_pow
#print axioms PercLib.CriticalLRP.I527.eventually_le_of_tendsto_div_one
#print axioms PercLib.CriticalLRP.I527.source_monomial_asymptotic_of_three_alternatives_degree_zero
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_of_three_alternatives_degree_zero
#print axioms PercLib.CriticalLRP.I527.source_monomial_asymptotic_hdplus_degree_zero
#print axioms PercLib.CriticalLRP.I527.prod_abs_eval_le_flat
#print axioms PercLib.CriticalLRP.I527.source_monomial_lintegral_le_flat
#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_flat_le
#print axioms PercLib.CriticalLRP.I527.lintegral_clusterSpatialSum_abs_rpow_sq_eq
#print axioms PercLib.CriticalLRP.I527.source_monomial_amgm_cs_flat_displacement_le
#print axioms PercLib.CriticalLRP.I527.source_monomial_toReal_le_flat
#print axioms PercLib.CriticalLRP.I527.source_spatial_moments_ne_top_of_subcritical
#print axioms PercLib.CriticalLRP.I527.volume_moment_ratio_nat
#print axioms PercLib.CriticalLRP.I527.sqrt_volume_spatial_scales
#print axioms PercLib.CriticalLRP.I527.sqrt_volume_spatial_factorial_le
#print axioms PercLib.CriticalLRP.I527.two_mul_factorial_le_absorbed
#print axioms PercLib.CriticalLRP.I527.cutMoment_ne_top_for_i527
#print axioms PercLib.CriticalLRP.I527.source_monomial_positive_eventually_le_of_I514
#print axioms PercLib.CriticalLRP.I527.i420_phase_of_HDplus
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_of_I514
#print axioms PercLib.CriticalLRP.I527.source_monomial_eventually_le_hdplus_of_I514
