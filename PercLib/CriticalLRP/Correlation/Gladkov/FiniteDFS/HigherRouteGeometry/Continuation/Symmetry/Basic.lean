/-
Source-faithful copy-exchange interface for the stopped higher DFS.
Original formalization in Ultramath smx5gfhw9, member m1, direction d6.
No production files are modified.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Snapshot.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.Adapter
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.VDBK.FiniteTree.Basic

/-!
# Higher-DFS copy exchange

The first part compiles the concrete multi-terminal stopping rule to the
same finite four-way decision-tree syntax as the original DFS.  The second
part identifies the built set with the concrete revealed set and proves that
flipping the two copies off that set preserves the stopped run.  Consequently
the copy exchange is a global involution with the exact `copy false` and
`evalFirst` identities used by the source symmetry argument.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open PercLib.GladkovAmalgam

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Compile a suffix of the concrete higher DFS, stopping precisely when all
retained terminals have been found, the old run has halted, or the stack is
empty.  Fresh queries depend only on the first-copy answer. -/
def higherCompileFrom (G : SimpleGraph V) (A : Finset V) (missing : V)
    (cls : State V → Sym2 V → Bool) : ℕ → State V →
      PercLib.GladkovAmalgam.FiniteTree (Sym2 V)
  | 0, _ => .stop
  | fuel + 1, st =>
      if retainedFound A missing st ∨ st.halted ∨ st.stack = [] then .stop else
        match st.stack with
        | [] => .stop
        | fr :: _rest =>
            match fr.remaining with
            | [] => higherCompileFrom G A missing cls fuel
                (step G (bitConfig false) ∅ st)
            | w :: _ws =>
                let e := s(fr.vertex, w)
                if e ∈ st.revealed then
                  higherCompileFrom G A missing cls fuel
                    (step G (bitConfig false) ∅ st)
                else
                  .node e (cls st e) (fun b₁ _ =>
                    higherCompileFrom G A missing cls fuel
                      (step G (bitConfig b₁) ∅ st))

/-- The all-`S` tree for a suffix of the higher DFS. -/
def higherQueryTreeFrom (G : SimpleGraph V) (A : Finset V) (missing : V) :
    ℕ → State V → PercLib.GladkovAmalgam.FiniteTree (Sym2 V) :=
  higherCompileFrom G A missing (fun _ _ => true)

/-- The actual finite decision tree of the stopped higher DFS. -/
def higherDfsTree (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V) :
    PercLib.GladkovAmalgam.FiniteTree (Sym2 V) :=
  higherQueryTreeFrom G A missing (work (initial G root ∅) + 1) (initial G root ∅)

/-- Revealment is monotone under one concrete DFS transition. -/
theorem revealed_subset_step (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) :
    st.revealed ⊆ (step G ω targets st).revealed := by
  classical
  by_cases hh : st.halted
  · simp [step, hh]
  by_cases hs : st.stack = []
  · simp [step, hh, hs]
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil => simp [step, hh, hstack]
  | cons w ws =>
      by_cases he : s(v, w) ∈ st.revealed
      · simp [step, hh, hstack, he]
      · simp only [step, hh, ↓reduceIte, hstack, he]
        split_ifs <;> simp

/-- Revealment is monotone along the stopped higher run. -/
theorem revealed_subset_higherRun (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing : V) (fuel : ℕ) (st : State V) :
    st.revealed ⊆ (higherRun G ω A missing fuel st).revealed := by
  induction fuel generalizing st with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherRun, ht]
      · simp only [higherRun, ht, ↓reduceIte]
        exact (revealed_subset_step G ω ∅ st).trans (ih _)

/-- A higher run is determined by its answers on its own final revealed set.
This is a deterministic self-support statement, not a measurability premise. -/
theorem higherRun_eq_of_agree_on_revealed (G : SimpleGraph V) (σ τ : Config V)
    (A : Finset V) (missing : V) :
    ∀ (fuel : ℕ) (st : State V),
      (∀ e ∈ (higherRun G σ A missing fuel st).revealed, (e ∈ σ ↔ e ∈ τ)) →
        higherRun G σ A missing fuel st = higherRun G τ A missing fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st _; rfl
  | succ fuel ih =>
      intro st h
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherRun, ht]
      · have hh : ¬st.halted := fun hstop => ht (Or.inr (Or.inl hstop))
        have hs : st.stack ≠ [] := fun hstop => ht (Or.inr (Or.inr hstop))
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstep : step G σ ∅ st = step G τ ∅ st :=
              (step_eq_bitConfig_of_backtrack G σ ∅ st v rest hh hstack).trans
                (step_eq_bitConfig_of_backtrack G τ ∅ st v rest hh hstack).symm
            simp only [higherRun, ht, ↓reduceIte] at h ⊢
            rw [← hstep]
            exact ih _ h
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstep : step G σ ∅ st = step G τ ∅ st :=
                (step_eq_bitConfig_of_revealed G σ ∅ st v w ws rest hh
                  hstack he).trans
                  (step_eq_bitConfig_of_revealed G τ ∅ st v w ws rest hh
                    hstack he).symm
              simp only [higherRun, ht, ↓reduceIte] at h ⊢
              rw [← hstep]
              exact ih _ h
            · simp only [higherRun, ht, ↓reduceIte] at h
              have hestep : s(v, w) ∈ (step G σ ∅ st).revealed := by
                have hbit : s(v, w) ∈ σ ↔ decide (s(v, w) ∈ σ) = true := by simp
                rw [step_eq_bitConfig_of_fresh G σ ∅ st v w ws rest _ hh
                  hstack he hbit]
                rw [revealed_step_of_fresh G (bitConfig (decide (s(v, w) ∈ σ)))
                  ∅ st v w ws rest hh hstack he]
                exact Finset.mem_insert_self _ _
              have hefinal : s(v, w) ∈
                  (higherRun G σ A missing fuel (step G σ ∅ st)).revealed :=
                revealed_subset_higherRun G σ A missing fuel _ hestep
              have hστ : s(v, w) ∈ σ ↔ s(v, w) ∈ τ := h _ hefinal
              let b : Bool := decide (s(v, w) ∈ σ)
              have hbitσ : s(v, w) ∈ σ ↔ b = true := by simp [b]
              have hbitτ : s(v, w) ∈ τ ↔ b = true := hστ.symm.trans hbitσ
              have hstep : step G σ ∅ st = step G τ ∅ st :=
                (step_eq_bitConfig_of_fresh G σ ∅ st v w ws rest b hh
                  hstack he hbitσ).trans
                  (step_eq_bitConfig_of_fresh G τ ∅ st v w ws rest b hh
                    hstack he hbitτ).symm
              simp only [higherRun, ht, ↓reduceIte]
              rw [← hstep]
              exact ih _ h


/-- The compiled higher suffix and concrete higher run reveal exactly the
same new edges. -/
theorem evalSet_higherQueryTreeFrom_union (G : SimpleGraph V) (A : Finset V)
    (missing : V) (fuel : ℕ) (st : State V) (ν : Set (Sym2 V × Bool)) :
    (st.revealed : Set (Sym2 V)) ∪
        FiniteTree.evalSet (higherQueryTreeFrom G A missing fuel st) ν =
      ((higherRun G (copy false ν) A missing fuel st).revealed : Set (Sym2 V)) := by
  induction fuel generalizing st with
  | zero =>
      simp [higherQueryTreeFrom, higherCompileFrom, higherRun, FiniteTree.evalSet]
  | succ fuel ih =>
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherQueryTreeFrom, higherCompileFrom, higherRun, ht,
          FiniteTree.evalSet]
      · have hf : ¬retainedFound A missing st := fun h => ht (Or.inl h)
        have hh : ¬st.halted := fun h => ht (Or.inr (Or.inl h))
        have hs : st.stack ≠ [] := fun h => ht (Or.inr (Or.inr h))
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstep := step_eq_bitConfig_of_backtrack G (copy false ν) ∅ st
              v rest hh hstack
            have hrec := ih (step G (bitConfig false) ∅ st)
            rw [revealed_step_of_backtrack G (bitConfig false) ∅ st v rest
              hh hstack] at hrec
            simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
              ↓reduceIte, hstep]
            simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf] using hrec
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstep := step_eq_bitConfig_of_revealed G (copy false ν) ∅ st
                v w ws rest hh hstack he
              have hrec := ih (step G (bitConfig false) ∅ st)
              rw [revealed_step_of_revealed G (bitConfig false) ∅ st v w ws
                rest hh hstack he] at hrec
              simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
                ↓reduceIte, hstep]
              simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf, he] using hrec
            · let b := bit ν (s(v, w), false)
              have hbit : s(v, w) ∈ copy false ν ↔ b = true := by
                simp [b, copy, bit_eq_true]
              have hstep := step_eq_bitConfig_of_fresh G (copy false ν) ∅ st
                v w ws rest b hh hstack he hbit
              have hrec := ih (step G (bitConfig b) ∅ st)
              rw [revealed_step_of_fresh G (bitConfig b) ∅ st v w ws rest hh
                hstack he] at hrec
              simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
                ↓reduceIte, hstep, higherQueryTreeFrom, higherCompileFrom, he,
                FiniteTree.evalSet]
              rw [← hrec]
              ext e
              simp [b, higherQueryTreeFrom, or_comm, or_left_comm, or_assoc]

/-- Every syntax branch of the higher compiler is fresh. -/
theorem fresh_higherCompileFrom (G : SimpleGraph V) (A : Finset V) (missing : V)
    (cls : State V → Sym2 V → Bool) (fuel : ℕ) :
    ∀ (st : State V) (seen : List (Sym2 V)), Fresh st →
      (∀ e ∈ seen, e ∈ st.revealed) →
        FiniteTree.Fresh seen (higherCompileFrom G A missing cls fuel st) := by
  induction fuel with
  | zero => intro st seen _ _; exact trivial
  | succ fuel ih =>
      intro st seen hF hseen
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherCompileFrom, ht, FiniteTree.Fresh]
      · have hf : ¬retainedFound A missing st := fun h => ht (Or.inl h)
        have hh : ¬st.halted := fun h => ht (Or.inr (Or.inl h))
        have hs : st.stack ≠ [] := fun h => ht (Or.inr (Or.inr h))
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstep : st.revealed =
                (step G (bitConfig false) ∅ st).revealed :=
              (revealed_step_of_backtrack G (bitConfig false) ∅ st v rest
                hh hstack).symm
            simp only [higherCompileFrom, hstack, hh, hf, List.cons_ne_nil, or_false,
              ↓reduceIte]
            exact ih _ seen (fresh_step G (bitConfig false) ∅ st hF hh hs)
              (by simpa only [hstep] using hseen)
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstep : st.revealed =
                  (step G (bitConfig false) ∅ st).revealed :=
                (revealed_step_of_revealed G (bitConfig false) ∅ st v w ws
                  rest hh hstack he).symm
              simp only [higherCompileFrom, hstack, hh, hf, List.cons_ne_nil, or_false,
                ↓reduceIte, he]
              exact ih _ seen (fresh_step G (bitConfig false) ∅ st hF hh hs)
                (by simpa only [hstep] using hseen)
            · simp only [higherCompileFrom, hstack, hh, hf, List.cons_ne_nil, or_false,
                ↓reduceIte, he, FiniteTree.Fresh]
              refine ⟨?_, ?_⟩
              · intro hmem
                exact he (hseen _ hmem)
              · intro b₁ b₂
                apply ih
                · exact fresh_step G (bitConfig b₁) ∅ st hF hh hs
                · intro e hemem
                  rw [List.mem_cons] at hemem
                  rw [revealed_step_of_fresh G (bitConfig b₁) ∅ st v w ws
                    rest hh hstack he]
                  rcases hemem with rfl | hemem
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hseen e hemem)

/-- The actual higher DFS tree is well formed. -/
theorem higherDfsTree_wellFormed (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) :
    FiniteTree.WellFormed (higherDfsTree G root A missing) := by
  unfold FiniteTree.WellFormed higherDfsTree higherQueryTreeFrom
  exact fresh_higherCompileFrom G A missing (fun _ _ => true) _ _ []
    (fresh_initial G root ∅) (by simp)

/-- Every compiled higher-DFS node is assigned to `S`. -/
theorem allS_higherQueryTreeFrom (G : SimpleGraph V) (A : Finset V) (missing : V) :
    ∀ (fuel : ℕ) (st : State V),
      FiniteTree.GladkovCS.AllS (higherQueryTreeFrom G A missing fuel st) := by
  intro fuel
  induction fuel with
  | zero => intro st; exact trivial
  | succ fuel ih =>
      intro st
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherQueryTreeFrom, higherCompileFrom, ht,
          FiniteTree.GladkovCS.AllS]
      · have hf : ¬retainedFound A missing st := fun h => ht (Or.inl h)
        have hh : ¬st.halted := fun h => ht (Or.inr (Or.inl h))
        have hs : st.stack ≠ [] := fun h => ht (Or.inr (Or.inr h))
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf] using
              ih (step G (bitConfig false) ∅ st)
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf, he] using
                ih (step G (bitConfig false) ∅ st)
            · simp only [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf,
                List.cons_ne_nil, or_false, ↓reduceIte, he,
                FiniteTree.GladkovCS.AllS]
              exact ⟨trivial, fun b₁ b₂ => ih _⟩

/-- The built set is literally the revealed set of the concrete higher DFS. -/
theorem evalSet_higherDfsTree (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (higherDfsTree G root A missing) ν =
      ((higherDfs G root A missing (copy false ν)).revealed : Set (Sym2 V)) := by
  have h := evalSet_higherQueryTreeFrom_union G A missing
    (work (initial G root ∅) + 1) (initial G root ∅) ν
  simpa [higherDfsTree, higherDfs, initial] using h


/-- Agreement on the final revealed coordinates determines the whole stopped
higher-DFS state. -/
theorem higherDfs_eq_of_agree_on_revealed (G : SimpleGraph V) (σ τ : Config V)
    (root missing : V) (A : Finset V)
    (h : ∀ e ∈ (higherDfs G root A missing σ).revealed, (e ∈ σ ↔ e ∈ τ)) :
    higherDfs G root A missing σ = higherDfs G root A missing τ := by
  exact higherRun_eq_of_agree_on_revealed G σ τ A missing _ _ h

/-- The native-coordinate continuation of the actual higher-DFS tree. -/
def nativeHigherDfsContinuation (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) : FiniteTree (Sym2 V) :=
  FiniteTree.continuation Finset.univ.toList (higherDfsTree G root A missing)

/-- The preliminary higher tree continues to its native completion. -/
theorem higherDfsTree_continues_nativeHigherDfsContinuation
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V) :
    FiniteTree.GladkovCS.Continues (higherDfsTree G root A missing)
      (nativeHigherDfsContinuation G root A missing) :=
  FiniteTree.GladkovCS.continues_continuation _ _

/-- The native higher continuation is well formed. -/
theorem nativeHigherDfsContinuation_wellFormed (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) :
    FiniteTree.WellFormed (nativeHigherDfsContinuation G root A missing) :=
  FiniteTree.wellFormed_continuation _ (higherDfsTree_wellFormed G root A missing)

/-- The native continuation reveals every native bond coordinate. -/
theorem evalRevealed_nativeHigherDfsContinuation (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalRevealed (nativeHigherDfsContinuation G root A missing) ν =
      Set.univ :=
  FiniteTree.evalRevealed_continuation_univ _ _

/-- The native higher continuation preserves the old `S` part exactly. -/
theorem evalSet_nativeHigherDfsContinuation (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (nativeHigherDfsContinuation G root A missing) ν =
      ((higherDfs G root A missing (copy false ν)).revealed : Set (Sym2 V)) := by
  rw [nativeHigherDfsContinuation, FiniteTree.evalSet_continuation,
    evalSet_higherDfsTree]

/-- Flipping off the higher run's own revealed set leaves the run unchanged. -/
theorem higherDfs_flipConfig_revealed (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    higherDfs G root A missing (copy false (flipConfig
      ((higherDfs G root A missing (copy false ν)).revealed : Set (Sym2 V)) ν)) =
    higherDfs G root A missing (copy false ν) := by
  symm
  apply higherDfs_eq_of_agree_on_revealed
  intro e he
  change ((e, false) ∈ ν ↔ (e, false) ∈ flipConfig
    ((higherDfs G root A missing (copy false ν)).revealed : Set (Sym2 V)) ν)
  simp [flipConfig, flipIdx, he]

/-- The built higher `S` set is invariant under its own copy flip. -/
theorem evalSet_higherDfsTree_flipConfig (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (higherDfsTree G root A missing)
      (flipConfig (FiniteTree.evalSet (higherDfsTree G root A missing) ν) ν) =
      FiniteTree.evalSet (higherDfsTree G root A missing) ν := by
  simp only [evalSet_higherDfsTree, higherDfs_flipConfig_revealed]

/-- Exchange the two continuations off the actual old revealed set. -/
def higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    Set (Sym2 V × Bool) :=
  flipConfig (FiniteTree.evalSet (nativeHigherDfsContinuation G root A missing) ν) ν

/-- The higher copy exchange preserves the built `S` set. -/
theorem evalSet_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (nativeHigherDfsContinuation G root A missing)
      (higherCopyExchange G root A missing ν) =
      FiniteTree.evalSet (nativeHigherDfsContinuation G root A missing) ν := by
  simp only [evalSet_nativeHigherDfsContinuation, higherCopyExchange,
    higherDfs_flipConfig_revealed]

/-- The higher copy exchange is a global involution, with the adaptive set
allowed to vary from configuration to configuration. -/
theorem higherCopyExchange_involutive (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) :
    Function.Involutive (higherCopyExchange G root A missing) := by
  intro ν
  change flipConfig (FiniteTree.evalSet
    (nativeHigherDfsContinuation G root A missing)
      (higherCopyExchange G root A missing ν))
    (flipConfig (FiniteTree.evalSet
      (nativeHigherDfsContinuation G root A missing) ν) ν) = ν
  rw [evalSet_higherCopyExchange]
  exact flipConfig_involutive _ _

omit [Fintype V] [DecidableEq V] in
/-- Flipping off a fixed set turns the plain false copy into the first
amalgamation over that set. -/
theorem copy_false_flipConfig_eq_amalFirst (S : Set (Sym2 V))
    (ν : Set (Sym2 V × Bool)) :
    copy false (flipConfig S ν) = amalFirst S ν := by
  ext e
  by_cases he : e ∈ S <;> simp [copy, flipConfig, flipIdx, amalFirst, he]

/-- On the false side, the higher copy exchange gives the old adaptive copy. -/
theorem copy_false_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    copy false (higherCopyExchange G root A missing ν) =
      FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν := by
  exact copy_false_flipConfig_eq_amalFirst _ _

/-- On the adaptive side, the higher copy exchange gives the old false copy. -/
theorem evalFirst_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing)
      (higherCopyExchange G root A missing ν) = copy false ν := by
  change amalFirst (FiniteTree.evalSet
    (nativeHigherDfsContinuation G root A missing)
      (higherCopyExchange G root A missing ν))
    (higherCopyExchange G root A missing ν) = copy false ν
  rw [evalSet_higherCopyExchange]
  exact amalFirst_flipConfig _ _


omit [Fintype V] [DecidableEq V] in
/-- A fixed off-set copy flip preserves every singleton's Bernoulli mass. -/
theorem prodBernoulli_singleton_flipConfig [Finite V] (q : Sym2 V → unitInterval)
    (S : Set (Sym2 V)) (ν : Set (Sym2 V × Bool)) :
    prodBernoulli (twoProfile q) {flipConfig S ν} =
      prodBernoulli (twoProfile q) {ν} := by
  have hm := Measure.map_apply (μ := prodBernoulli (twoProfile q))
    (measurable_flipConfig S) (MeasurableSet.singleton ν)
  rw [flipConfig_map] at hm
  have hpre : flipConfig S ⁻¹' {ν} = {flipConfig S ν} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      calc
        η = flipConfig S (flipConfig S η) := (flipConfig_involutive S η).symm
        _ = flipConfig S ν := congrArg (flipConfig S) h
    · rintro rfl
      exact flipConfig_involutive S ν
  rw [hpre] at hm
  exact hm.symm

/-- The adaptive higher exchange also preserves every singleton's mass. -/
theorem prodBernoulli_singleton_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (q : Sym2 V → unitInterval)
    (ν : Set (Sym2 V × Bool)) :
    prodBernoulli (twoProfile q) {higherCopyExchange G root A missing ν} =
      prodBernoulli (twoProfile q) {ν} :=
  prodBernoulli_singleton_flipConfig q _ _

omit [Fintype V] [DecidableEq V] in
/-- Any involution preserving singleton masses preserves the measure of its
image of every event.  The finite native configuration space makes all the
required measurability explicit and automatic. -/
theorem prodBernoulli_image_of_involutive [Finite V] (q : Sym2 V → unitInterval)
    (f : Set (Sym2 V × Bool) → Set (Sym2 V × Bool))
    (hf : Function.Involutive f) (hmeas : Measurable f)
    (hsingleton : ∀ ν, prodBernoulli (twoProfile q) {f ν} =
      prodBernoulli (twoProfile q) {ν})
    (E : Set (Set (Sym2 V × Bool))) :
    prodBernoulli (twoProfile q) (f '' E) = prodBernoulli (twoProfile q) E := by
  have hpre (ν : Set (Sym2 V × Bool)) : f ⁻¹' {ν} = {f ν} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      calc
        η = f (f η) := (hf η).symm
        _ = f ν := congrArg f h
    · rintro rfl
      exact hf ν
  have hmap : (prodBernoulli (twoProfile q)).map f = prodBernoulli (twoProfile q) := by
    apply Measure.ext_of_singleton
    intro ν
    rw [Measure.map_apply hmeas (MeasurableSet.singleton ν), hpre, hsingleton]
  have himage : f '' E = f ⁻¹' E := by
    ext ν
    constructor
    · rintro ⟨η, hη, rfl⟩
      change f (f η) ∈ E
      rwa [hf]
    · intro hν
      exact ⟨f ν, hν, hf ν⟩
  rw [himage]
  have hm := Measure.map_apply (μ := prodBernoulli (twoProfile q)) hmeas
    (MeasurableSet.of_discrete : MeasurableSet E)
  rw [hmap] at hm
  exact hm.symm

/-- The adaptive higher exchange preserves the measure of an image event. -/
theorem prodBernoulli_image_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (q : Sym2 V → unitInterval)
    (E : Set (Set (Sym2 V × Bool))) :
    prodBernoulli (twoProfile q) (higherCopyExchange G root A missing '' E) =
      prodBernoulli (twoProfile q) E := by
  exact prodBernoulli_image_of_involutive q _ (higherCopyExchange_involutive G root A missing)
    Measurable.of_discrete (prodBernoulli_singleton_higherCopyExchange G root A missing q) E

omit [Fintype V] [DecidableEq V] in
/-- **Exact exchange numerator replacement.**  If the joint event is covered
by a good event and its exchanged image, its mass is at most twice the good
mass.  Unlike a pointwise fixed-split `hreal`, this permits the good event to
range over source terminal partitions and geometric realizations. -/
theorem prodBernoulli_le_two_mul_good_of_exchange_cover [Finite V] (q : Sym2 V → unitInterval)
    (f : Set (Sym2 V × Bool) → Set (Sym2 V × Bool))
    (hf : Function.Involutive f) (hmeas : Measurable f)
    (hsingleton : ∀ ν, prodBernoulli (twoProfile q) {f ν} =
      prodBernoulli (twoProfile q) {ν})
    (E Gd : Set (Set (Sym2 V × Bool)))
    (hcover : E ⊆ Gd ∪ f '' Gd) :
    prodBernoulli (twoProfile q) E ≤ 2 * prodBernoulli (twoProfile q) Gd := by
  calc
    prodBernoulli (twoProfile q) E ≤
        prodBernoulli (twoProfile q) (Gd ∪ f '' Gd) := measure_mono hcover
    _ ≤ prodBernoulli (twoProfile q) Gd +
        prodBernoulli (twoProfile q) (f '' Gd) := measure_union_le _ _
    _ = 2 * prodBernoulli (twoProfile q) Gd := by
      rw [prodBernoulli_image_of_involutive q f hf hmeas hsingleton]
      ring

/-- The exchange numerator replacement instantiated by the actual native
higher-DFS continuation. -/
theorem prodBernoulli_higherJoint_le_two_mul_good (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (q : Sym2 V → unitInterval)
    (B : Set (Config V)) (Gd : Set (Set (Sym2 V × Bool)))
    (hcover : FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B ⊆
      Gd ∪ higherCopyExchange G root A missing '' Gd) :
    prodBernoulli (twoProfile q)
        (FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B) ≤
      2 * prodBernoulli (twoProfile q) Gd := by
  exact prodBernoulli_le_two_mul_good_of_exchange_cover q _
    (higherCopyExchange_involutive G root A missing) Measurable.of_discrete
    (prodBernoulli_singleton_higherCopyExchange G root A missing q) _ _ hcover


/-- Complete answer paths determine the entire concrete higher run. -/
theorem higherRun_eq_of_follows_higherQueryTreeFrom (G : SimpleGraph V)
    (A : Finset V) (missing : V) :
    ∀ (fuel : ℕ) (st : State V) (p : List (Bool × Bool))
      (ν η : Set (Sym2 V × Bool)),
      FiniteTree.Follows (higherQueryTreeFrom G A missing fuel st) p ν →
      FiniteTree.Follows (higherQueryTreeFrom G A missing fuel st) p η →
      FiniteTree.subtree (higherQueryTreeFrom G A missing fuel st) p = .stop →
      higherRun G (copy false ν) A missing fuel st =
        higherRun G (copy false η) A missing fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st p ν η _ _ _; rfl
  | succ fuel ih =>
      intro st p ν η hν hη hs
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp [higherRun, ht]
      · have hf : ¬retainedFound A missing st := fun h => ht (Or.inl h)
        have hh : ¬st.halted := fun h => ht (Or.inr (Or.inl h))
        have hsstack : st.stack ≠ [] := fun h => ht (Or.inr (Or.inr h))
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hsstack
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstepν := step_eq_bitConfig_of_backtrack G (copy false ν) ∅ st
              v rest hh hstack
            have hstepη := step_eq_bitConfig_of_backtrack G (copy false η) ∅ st
              v rest hh hstack
            simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
              ↓reduceIte, hstepν, hstepη]
            apply ih _ _ _ _
            · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf] using hν
            · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf] using hη
            · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf] using hs
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstepν := step_eq_bitConfig_of_revealed G (copy false ν) ∅ st
                v w ws rest hh hstack he
              have hstepη := step_eq_bitConfig_of_revealed G (copy false η) ∅ st
                v w ws rest hh hstack he
              simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
                ↓reduceIte, hstepν, hstepη]
              apply ih _ _ _ _
              · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf,
                  he] using hν
              · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf,
                  he] using hη
              · simpa [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf,
                  he] using hs
            · cases p with
              | nil =>
                  simp [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf, he,
                    FiniteTree.subtree] at hs
              | cons a p =>
                  obtain ⟨b₁, b₂⟩ := a
                  simp only [higherQueryTreeFrom, higherCompileFrom, hstack, hh, hf,
                    List.cons_ne_nil, or_false, ↓reduceIte, he,
                    FiniteTree.Follows, FiniteTree.subtree] at hν hη hs
                  rcases hν with ⟨hν1, hν2, hν⟩
                  rcases hη with ⟨hη1, hη2, hη⟩
                  subst b₁
                  have hbit : s(v, w) ∈ copy false ν ↔
                      bit ν (s(v, w), false) = true := by
                    simp [copy, bit_eq_true]
                  have hbit' : s(v, w) ∈ copy false η ↔
                      bit ν (s(v, w), false) = true := by
                    change (s(v, w), false) ∈ η ↔
                      bit ν (s(v, w), false) = true
                    rw [← bit_eq_true, hη1]
                  have hstepν := step_eq_bitConfig_of_fresh G (copy false ν) ∅ st
                    v w ws rest (bit ν (s(v, w), false)) hh hstack he hbit
                  have hstepη := step_eq_bitConfig_of_fresh G (copy false η) ∅ st
                    v w ws rest (bit ν (s(v, w), false)) hh hstack he hbit'
                  simp only [higherRun, hstack, hh, hf, List.cons_ne_nil, or_false,
                    ↓reduceIte, hstepν, hstepη]
                  exact ih _ _ _ _ hν hη hs

/-- Complete paths through the actual higher tree determine `higherDfs`. -/
theorem higherDfs_eq_of_follows_higherDfsTree (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) {p : List (Bool × Bool)}
    {ν η : Set (Sym2 V × Bool)}
    (hν : FiniteTree.Follows (higherDfsTree G root A missing) p ν)
    (hη : FiniteTree.Follows (higherDfsTree G root A missing) p η)
    (hs : FiniteTree.subtree (higherDfsTree G root A missing) p = .stop) :
    higherDfs G root A missing (copy false ν) =
      higherDfs G root A missing (copy false η) :=
  higherRun_eq_of_follows_higherQueryTreeFrom G A missing _ _ _ _ _ hν hη hs

/-- The old higher tree decides the literal missing-terminal route event. -/
theorem higherDfsTree_gladkovCS_decides_higherRouteAt (G : SimpleGraph V)
    (root : V) (A : Finset V) (missing : V) :
    FiniteTree.GladkovCS.Decides (higherDfsTree G root A missing)
      (higherRouteAt G root A missing) := by
  intro ν p hν η hη
  have hd := higherDfs_eq_of_follows_higherDfsTree G root A missing hν.1 hη.1 hν.2
  change (missing ∈ A.erase root ∧
      retainedFound A missing (higherDfs G root A missing (copy false ν)) ∧
      missing ∉ (higherDfs G root A missing (copy false ν)).visited) ↔
    (missing ∈ A.erase root ∧
      retainedFound A missing (higherDfs G root A missing (copy false η)) ∧
      missing ∉ (higherDfs G root A missing (copy false η)).visited)
  rw [hd]

/-- Every node of the preliminary higher tree is an old `S` node. -/
theorem higherDfsTree_allS (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) :
    FiniteTree.GladkovCS.AllS (higherDfsTree G root A missing) :=
  allS_higherQueryTreeFrom G A missing _ _

/-- The exact native higher-DFS continuation/HK lower bound for a four-point
refinement of a missing-terminal route. -/
theorem prodBernoulli_nativeHigherDfsContinuation_route_sq
    (G : SimpleGraph V) (root y z w missing : V) (A : Finset V)
    (q : Sym2 V → unitInterval) :
    let route := higherRouteAt G root A missing
    let B := fourPointRefinement route root y z w
    prodBernoulli q B ^ 2 ≤ prodBernoulli q route *
      prodBernoulli (twoProfile q)
        (FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B) := by
  intro route B
  exact FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet q _ _
    (higherDfsTree_continues_nativeHigherDfsContinuation G root A missing)
    (higherDfsTree_allS G root A missing)
    (higherDfsTree_wellFormed G root A missing)
    (nativeHigherDfsContinuation_wellFormed G root A missing)
    (higherDfsTree_gladkovCS_decides_higherRouteAt G root A missing)
    (FiniteTree.GladkovCS.gladkovCS_decides_of_evalRevealed_eq_univ
      (evalRevealed_nativeHigherDfsContinuation G root A missing) B)
    rfl (isUpperSet_jointConn _)

/-- **Per-route source numerator with the exact factor two.**  The only
remaining geometric premise is the cover by a good event and its actual
higher-copy exchange.  No fixed-terminal-split `hreal` is assumed. -/
theorem fourPointRefinement_sq_le_two_mul_route_mul_higherGood
    (G : SimpleGraph V) (root y z w missing : V) (A : Finset V)
    (q : Sym2 V → unitInterval) (Gd : Set (Set (Sym2 V × Bool)))
    (hcover : FiniteTree.joint (nativeHigherDfsContinuation G root A missing)
      (fourPointRefinement (higherRouteAt G root A missing) root y z w)
      (fourPointRefinement (higherRouteAt G root A missing) root y z w) ⊆
        Gd ∪ higherCopyExchange G root A missing '' Gd) :
    prodBernoulli q
        (fourPointRefinement (higherRouteAt G root A missing) root y z w) ^ 2 ≤
      2 * prodBernoulli q (higherRouteAt G root A missing) *
        prodBernoulli (twoProfile q) Gd := by
  let route := higherRouteAt G root A missing
  let B := fourPointRefinement route root y z w
  let J := FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B
  have hlower : prodBernoulli q B ^ 2 ≤ prodBernoulli q route *
      prodBernoulli (twoProfile q) J := by
    exact prodBernoulli_nativeHigherDfsContinuation_route_sq G root y z w missing A q
  have hupper : prodBernoulli (twoProfile q) J ≤
      2 * prodBernoulli (twoProfile q) Gd := by
    exact prodBernoulli_higherJoint_le_two_mul_good G root A missing q B Gd hcover
  change prodBernoulli q B ^ 2 ≤
    2 * prodBernoulli q route * prodBernoulli (twoProfile q) Gd
  calc
    prodBernoulli q B ^ 2 ≤ prodBernoulli q route *
        prodBernoulli (twoProfile q) J := hlower
    _ ≤ prodBernoulli q route * (2 * prodBernoulli (twoProfile q) Gd) := by
      gcongr
    _ = 2 * prodBernoulli q route * prodBernoulli (twoProfile q) Gd := by ring


/-- The actual higher exchange preserves the diagonal adaptive joint event. -/
theorem mem_joint_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (B : Set (Config V))
    {ν : Set (Sym2 V × Bool)}
    (hν : ν ∈ FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B) :
    higherCopyExchange G root A missing ν ∈
      FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B := by
  change copy false (higherCopyExchange G root A missing ν) ∈ B ∧
    FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing)
      (higherCopyExchange G root A missing ν) ∈ B
  rw [copy_false_higherCopyExchange, evalFirst_higherCopyExchange]
  exact ⟨hν.2, hν.1⟩

/-- A pointwise good/opposite-orientation dichotomy gives the image cover used
by the measure numerator, using only involutivity. -/
theorem higherJoint_subset_good_union_exchange_image_of_orientations
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (B : Set (Config V)) (Gd : Set (Set (Sym2 V × Bool)))
    (horientation : ∀ ν ∈
      FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B,
      ν ∈ Gd ∨ higherCopyExchange G root A missing ν ∈ Gd) :
    FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B ⊆
      Gd ∪ higherCopyExchange G root A missing '' Gd := by
  intro ν hν
  rcases horientation ν hν with hgood | hgood
  · exact Set.mem_union_left _ hgood
  · apply Set.mem_union_right
    exact ⟨higherCopyExchange G root A missing ν, hgood,
      higherCopyExchange_involutive G root A missing ν⟩

/-- Orientation form of the per-route source numerator.  The residual says
exactly that every joint realization is good as given or after the actual copy
exchange; the measure factor two is proved separately. -/
theorem fourPointRefinement_sq_le_two_mul_route_mul_higherGood_of_orientations
    (G : SimpleGraph V) (root y z w missing : V) (A : Finset V)
    (q : Sym2 V → unitInterval) (Gd : Set (Set (Sym2 V × Bool)))
    (horientation : ∀ ν ∈ FiniteTree.joint
      (nativeHigherDfsContinuation G root A missing)
      (fourPointRefinement (higherRouteAt G root A missing) root y z w)
      (fourPointRefinement (higherRouteAt G root A missing) root y z w),
      ν ∈ Gd ∨ higherCopyExchange G root A missing ν ∈ Gd) :
    prodBernoulli q
        (fourPointRefinement (higherRouteAt G root A missing) root y z w) ^ 2 ≤
      2 * prodBernoulli q (higherRouteAt G root A missing) *
        prodBernoulli (twoProfile q) Gd := by
  apply fourPointRefinement_sq_le_two_mul_route_mul_higherGood
  exact higherJoint_subset_good_union_exchange_image_of_orientations
    G root A missing _ Gd horientation

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms higherDfsTree_wellFormed
#print axioms evalSet_higherDfsTree
#print axioms higherDfsTree_gladkovCS_decides_higherRouteAt
#print axioms evalSet_higherCopyExchange
#print axioms higherCopyExchange_involutive
#print axioms copy_false_higherCopyExchange
#print axioms evalFirst_higherCopyExchange
#print axioms prodBernoulli_image_higherCopyExchange
#print axioms prodBernoulli_higherJoint_le_two_mul_good
#print axioms prodBernoulli_nativeHigherDfsContinuation_route_sq
#print axioms fourPointRefinement_sq_le_two_mul_route_mul_higherGood
#print axioms mem_joint_higherCopyExchange
#print axioms fourPointRefinement_sq_le_two_mul_route_mul_higherGood_of_orientations

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
