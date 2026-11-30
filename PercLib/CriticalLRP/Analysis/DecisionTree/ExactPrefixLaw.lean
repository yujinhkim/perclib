module

public import PercLib.CriticalLRP.Analysis.DecisionTree.ExactInterface

/-!
# The finite-depth law of the adaptive answer stream, from the canonical product prefix theorem

The canonical product prefix theorem `LRP.Window.longRangeMeasure_transcript_of_lawful` gives the
exact mass of the cylinder

`{ω | transcript T (bitOf ω) x.length = x} = ∏_{q ∈ x} bem J β q.1 q.2`

for a lawful finite history `x` with distinct queried edges.  This file pushes the finite-prefix
identity of `Interface` through that theorem: the same product is the exact mass of the event that
the *answer stream* `seq T (bitOf ω)` shows the answers of `x` up to `x.length`.

Two ingredients are proved here.

* `transcript_eq_of_answers`: the canonical history is *determined* by the answer stream.  If `x` is
  lawful and every one of its answers is shown, then the tree's transcript of length `x.length` is
  exactly `x`.  (The converse direction is `seq_reads_history`.)
* `setOf_answers_eq_transcript`: consequently the answer-prefix event and the canonical history
  event are the *same set*, so the product prefix theorem applies verbatim.

Nothing here uses a halting assumption: `x` lawful is all that is assumed, and a history that the
tree halts on is simply the length at which the answer stream starts returning `none`.  No claim is
made about the joint law at unbounded depth, the comparison between intensities, or any tail.
-/

set_option autoImplicit false
@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence
namespace ExactPrefix

open LRP.Tree LRP.Window

open scoped ENNReal NNReal

variable {V : Type*} [Countable V]

/-! ## Determinacy of the canonical history from the answers -/

omit [Countable V] in
/-- **The canonical history is determined by the answer stream.**  If `x` is lawful and the stream
shows every answer of `x` at its own position, then running `x.length` steps of `T` produces
exactly `x`. -/
theorem transcript_eq_of_answers {T : DecisionTree (Sym2 V)} {u : Sym2 V → Bool}
    {x : List (Sym2 V × Bool)} (hx : Lawful T x)
    (hb : ∀ i, i < x.length → seq T u i = (x[i]?).map Prod.snd) :
    transcript T u x.length = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton y q ih =>
      obtain ⟨hy, hstep⟩ := (lawfulFrom_append_one T [] y q).1 hx
      have hstep' : T.step y = some q.1 := by simpa using hstep
      have hby : ∀ i, i < y.length → seq T u i = (y[i]?).map Prod.snd := by
        intro i hi
        rw [hb i (by simp; omega), List.getElem?_append_left hi]
      have htr : transcript T u y.length = y := ih hy hby
      have hstep'' : T.step (transcript T u y.length) = some q.1 := by
        rw [htr]
        exact hstep'
      have h1 : seq T u y.length = some (u q.1) := seq_of_step_some T u hstep''
      have hbq : seq T u y.length = some q.2 := by
        rw [hb y.length (by simp), List.getElem?_concat_length]
        rfl
      have huq : u q.1 = q.2 := by
        rw [h1] at hbq
        exact Option.some.inj hbq
      have hlen : (y ++ [q]).length = y.length + 1 := by simp
      rw [hlen, transcript_succ_some T u y.length q.1 hstep'', htr, huq]

/-! ## The answer-prefix event is the canonical history event -/

omit [Countable V] in
/-- **The finite-prefix identity at the level of events.**  Showing the answers of a lawful history
`x` is the same event as producing that history. -/
theorem setOf_answers_eq_transcript (T : DecisionTree (Sym2 V)) {x : List (Sym2 V × Bool)}
    (hx : Lawful T x) :
    {ω : PercLib.CriticalLRP.Config V |
        ∀ i, i < x.length → seq T (bitOf ω) i = (x[i]?).map Prod.snd}
      = {ω : PercLib.CriticalLRP.Config V | transcript T (bitOf ω) x.length = x} := by
  ext ω
  constructor
  · intro hω
    exact transcript_eq_of_answers hx hω
  · intro hω i hi
    have h := seq_reads_history T (bitOf ω) (k := x.length) (i := i) (by rw [hω]; exact hi)
    rwa [hω] at h

omit [Countable V] in
/-- The answer-prefix event is measurable, being a canonical transcript event. -/
theorem measurableSet_answers (T : DecisionTree (Sym2 V)) {x : List (Sym2 V × Bool)}
    (hx : Lawful T x) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
        ∀ i, i < x.length → seq T (bitOf ω) i = (x[i]?).map Prod.snd} := by
  rw [setOf_answers_eq_transcript T hx]
  exact measurableSet_transcript T x.length x

/-- **The exact finite-depth law of the adaptive answer stream, in the canonical weights.**  For a
lawful history `x` with distinct queried edges, the event that the answer stream shows the answers
of `x` has mass the product of the per-edge Bernoulli weights `bem` along `x`. -/
theorem longRangeMeasure_answers (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (hx : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          ∀ i, i < x.length → seq T (bitOf ω) i = (x[i]?).map Prod.snd} =
      (x.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [setOf_answers_eq_transcript T hx]
  exact longRangeMeasure_transcript_of_lawful J hJ β hx hnd

/-- The same finite-depth law for an arbitrary edge probability `π`, with weights `propWeight`. -/
theorem edgeMeasure_answers (π : Sym2 V → unitInterval)
    {T : DecisionTree (Sym2 V)} {x : List (Sym2 V × Bool)} (hx : Lawful T x)
    (hnd : (x.map Prod.fst).Nodup) :
    PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          ∀ i, i < x.length → seq T (bitOf ω) i = (x[i]?).map Prod.snd} =
      (x.map fun q => propWeight (π q.1) (q.2 = true)).prod := by
  rw [setOf_answers_eq_transcript T hx]
  exact edgeMeasure_transcript_of_lawful π hx hnd

end ExactPrefix
end LRP.ClusterReplay.AdaptiveSequence

/-! ## Axiom audit -/

open LRP.ClusterReplay.AdaptiveSequence.ExactPrefix

set_option linter.hashCommand false in
#print axioms transcript_eq_of_answers
set_option linter.hashCommand false in
#print axioms setOf_answers_eq_transcript
set_option linter.hashCommand false in
#print axioms measurableSet_answers
set_option linter.hashCommand false in
#print axioms longRangeMeasure_answers
set_option linter.hashCommand false in
#print axioms edgeMeasure_answers
