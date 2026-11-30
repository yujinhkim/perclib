/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ultramath swarm `smx2j9yfk`, member `m4`, direction (A): axiom audit of the whole package.

Every declaration below is proved in this directory; the audit prints the axioms each one uses and
must show a subset of `{propext, Classical.choice, Quot.sound}`.  There is no `sorry`, no `admit`,
no `native_decide` and no local axiom anywhere in the package.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptiveCheck

/-!
# Axiom audit
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

/-! ## The exact finite-prefix identity (`PrefixIdentity.lean`) -/

#check @LRP.ClusterReplay.AdaptiveSequence.seq_eq_none_iff
#check @LRP.ClusterReplay.AdaptiveSequence.transcript_succ_eq_append
#check @LRP.ClusterReplay.AdaptiveSequence.transcript_eq_of_seq_eq
#check @LRP.ClusterReplay.AdaptiveSequence.transcript_eq_iff_seq_eq
#check @LRP.ClusterReplay.AdaptiveSequence.transcript_length_eq_min
#check @LRP.ClusterReplay.AdaptiveSequence.transcript_map_snd_eq
#check @LRP.ClusterReplay.AdaptiveSequence.seq_eq_snd_getElem?

#print axioms LRP.ClusterReplay.AdaptiveSequence.seq_eq_none_iff
#print axioms LRP.ClusterReplay.AdaptiveSequence.seq_eq_some_iff
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_succ_eq_append
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_eq_of_seq_eq
#print axioms LRP.ClusterReplay.AdaptiveSequence.seq_eq_of_transcript_eq
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_eq_iff_seq_eq
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_length_eq_min
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_eq_take
#print axioms LRP.ClusterReplay.AdaptiveSequence.seq_eq_snd_getElem?
#print axioms LRP.ClusterReplay.AdaptiveSequence.transcript_map_snd_eq

/-! ## The prefix law of the answer stream (`PrefixLaw.lean`) -/

#check @LRP.ClusterReplay.lawfulFrom_append
#check @LRP.ClusterReplay.lawfulFrom_step_take
#check @LRP.ClusterReplay.transcript_eq_take_of_lawful
#check @LRP.ClusterReplay.transcript_eq_of_lawful_of_seq
#check @LRP.ClusterReplay.seq_event_eq_transcript_event
#check @LRP.ClusterReplay.edgeMeasure_seq_of_lawful
#check @LRP.ClusterReplay.longRangeMeasure_seq_of_lawful

#print axioms LRP.ClusterReplay.lawfulFrom_append
#print axioms LRP.ClusterReplay.lawfulFrom_step_take
#print axioms LRP.ClusterReplay.transcript_eq_take_of_lawful
#print axioms LRP.ClusterReplay.bit_eq_of_seq_of_lawful
#print axioms LRP.ClusterReplay.transcript_eq_of_lawful_of_seq
#print axioms LRP.ClusterReplay.seq_event_eq_transcript_event
#print axioms LRP.ClusterReplay.edgeMeasure_seq_of_lawful
#print axioms LRP.ClusterReplay.longRangeMeasure_seq_of_lawful

/-! ## The infinite adaptive transcript (`AdaptiveStream.lean`) -/

#check @LRP.ClusterReplay.AdaptiveStream.seq_adapt_some
#check @LRP.ClusterReplay.AdaptiveStream.seq_adapt_total
#check @LRP.ClusterReplay.AdaptiveStream.transcript_adapt_eq
#check @LRP.ClusterReplay.AdaptiveStream.adaptHist_lawful
#check @LRP.ClusterReplay.AdaptiveStream.adaptHist_nodup
#check @LRP.ClusterReplay.AdaptiveStream.seq_prefix_event_adapt
#check @LRP.ClusterReplay.AdaptiveStream.edgeMeasure_seq_adapt
#check @LRP.ClusterReplay.AdaptiveStream.longRangeMeasure_seq_adapt

#print axioms LRP.ClusterReplay.AdaptiveStream.seq_adapt_some
#print axioms LRP.ClusterReplay.AdaptiveStream.seq_adapt_total
#print axioms LRP.ClusterReplay.AdaptiveStream.answerStream_spec
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_length
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_congr
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_getElem?
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_bits
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_lawful
#print axioms LRP.ClusterReplay.AdaptiveStream.adaptHist_nodup
#print axioms LRP.ClusterReplay.AdaptiveStream.transcript_adapt_eq
#print axioms LRP.ClusterReplay.AdaptiveStream.seq_prefix_event_adapt
#print axioms LRP.ClusterReplay.AdaptiveStream.edgeMeasure_seq_adapt
#print axioms LRP.ClusterReplay.AdaptiveStream.longRangeMeasure_seq_adapt

/-! ## The non-vacuity check (`AdaptiveCheck.lean`) -/

#check @LRP.ClusterReplay.AdaptiveStream.tsum_edgeMeasure_seq_adapt
#check @LRP.ClusterReplay.AdaptiveStream.sum_edgeMeasure_seq_adapt_eq_prod
#check @LRP.ClusterReplay.AdaptiveStream.edgeMeasure_seq_adapt_first

#print axioms LRP.ClusterReplay.AdaptiveStream.measurableSet_wordSet
#print axioms LRP.ClusterReplay.AdaptiveStream.pairwiseDisjoint_wordSet
#print axioms LRP.ClusterReplay.AdaptiveStream.iUnion_wordSet
#print axioms LRP.ClusterReplay.AdaptiveStream.tsum_edgeMeasure_seq_adapt
#print axioms LRP.ClusterReplay.AdaptiveStream.sum_edgeMeasure_seq_adapt_eq_prod
#print axioms LRP.ClusterReplay.AdaptiveStream.edgeMeasure_seq_adapt_first
