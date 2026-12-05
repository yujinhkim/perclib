module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroVolume.Zero

/-! # Axiom audit for the Hydro volume-window remainder -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.I57HydroVolume.i57FirstVolumeWindowError_tendsto_zero_of_hydro
#print axioms PercLib.CriticalLRP.I57HydroVolume.i57FirstVolumeWindowError_tendsto_zero_of_sharpness
#print axioms PercLib.CriticalLRP.I57HydroVolume.hydroODEError_tendsto_zero
#print axioms
  PercLib.CriticalLRP.I57HydroVolume.SourceModelData.exists_hydro_normalized_secondDisplacementMoment_ode
#print axioms
  PercLib.CriticalLRP.I57HydroVolume.SourceModelData.exists_normalized_secondDisplacementMoment_ode_zero
