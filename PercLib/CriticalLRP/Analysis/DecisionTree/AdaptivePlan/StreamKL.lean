/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# The finite-depth adaptive conditional-KL chain of the canonical answer stream

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, the proof of Theorem 3.1: the observed answer
stream of an adaptive decision tree is compared at two intensities, and the relative entropy of
the depth-`n` answer law satisfies the conditional chain rule with the expectation taken over the
**lower** intensity `β₁`.

Contents:

* `patSnoc`, `patEquiv` -- the pattern type `Fin n → Option Bool` split into a prefix and a last
  symbol (the three-letter alphabet `{open, closed, halted}`);
* `kl_chain` -- **the exact finite-depth adaptive conditional-KL chain** for an arbitrary pair of
  adapted answer laws `p₁`, `p₂` with conditionals `a₁`, `a₂`.  It is *not* a product formula:
  the conditional at a node may be any law on the three-letter alphabet, and halting is the
  degenerate conditional `δ_none`;
* `runL`, `runExtra`, `xOf` -- the run of the canonical decision tree along a pattern;
* `mass`, `mass_snoc` -- the canonical depth-`n` answer law of `LRP.Window.longRangeMeasure`
  obeys the one-step recursion with the *conditional* weight of the next symbol, with honest
  `none` semantics: after the tree halts the conditional is `δ_none` and the depth-`n` mass stops
  changing;
* `mass_eq_zero_iff`, `klStream`, `klStream_eq_chain` -- the chain rule for the canonical law;
* `klStream_le` -- the source's per-edge estimate `bkl_openProb_le_min`, summed over the depths.

Everything is a finite sum over the `3^n` answer patterns of a single depth; no `k → ∞` passage,
no revealment budget identity and no cluster-tail estimate is claimed here.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw

/-! # Conditional relative entropy of the adaptive answer stream

The finite-depth canonical answer law supports a conditional KL chain on the three symbols
`open`, `closed` and `halted`. Nothing here computes revealment normalization, takes the limit
as depth tends to infinity, or proves the cluster-critical comparison.
-/


set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Patterns: appending one symbol -/

/-- Append one symbol to a pattern of length `n`. -/
def patSnoc {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) : Fin (n + 1) → Option Bool :=
  Fin.snoc y c

@[simp] theorem patSnoc_castSucc {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool)
    (i : Fin n) : patSnoc y c i.castSucc = y i := by
  simp [patSnoc]

@[simp] theorem patSnoc_last {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) :
    patSnoc y c (Fin.last n) = c := by
  simp [patSnoc]

theorem patSnoc_injective (n : ℕ) :
    Function.Injective fun p : (Fin n → Option Bool) × Option Bool => patSnoc p.1 p.2 := by
  rintro ⟨y, c⟩ ⟨y', c'⟩ h
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · funext i
    simpa [patSnoc] using congrFun h i.castSucc
  · simpa [patSnoc] using congrFun h (Fin.last n)

/-- Splitting a pattern of length `n + 1` into its first `n` symbols and its last. -/
def patEquiv (n : ℕ) : ((Fin n → Option Bool) × Option Bool) ≃ (Fin (n + 1) → Option Bool) where
  toFun p := patSnoc p.1 p.2
  invFun z := (fun i => z i.castSucc, z (Fin.last n))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · simp
  right_inv z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

/-- The conditional relative entropy at one node. -/
noncomputable def stepDiv (a₁ a₂ : Option Bool → ℝ) : ℝ :=
  ∑ c : Option Bool, a₁ c * Real.log (a₁ c / a₂ c)

/-! ## The adaptive conditional-KL chain (pure algebra) -/

/-- **The exact finite-depth adaptive conditional-KL chain.**

For adapted answer laws `p₁`, `p₂` on `Fin n → Option Bool` given by one-symbol conditionals
`a₁`, `a₂`, the relative entropy `∑ p₁ log (p₁/p₂)` of the depth-`n` law equals the sum over the
depths `i < n` of the *expected* one-step conditional divergence, the expectation taken over the
`β₁`-law of the depth-`i` prefix.  The weight of the second law is used only through its support
(the hypotheses `hSupp`, `haSupp` are exactly absolute continuity `p₁ ≪ p₂` at every node,
`a₁ ≪ a₂` at every node); the per-node law is arbitrary on the three-letter alphabet, so a halted
node (conditional `δ_none`) simply contributes `0`.

The orientation is `D(p₁ ‖ p₂)` with the outer weight `p₁`, i.e. the lower intensity is the one
that is revealed and averaged over. -/
theorem kl_chain (a₁ a₂ : (n : ℕ) → (Fin n → Option Bool) → Option Bool → ℝ)
    (p₁ p₂ : (n : ℕ) → (Fin n → Option Bool) → ℝ)
    (h₀ : ∑ y : Fin 0 → Option Bool, p₁ 0 y * Real.log (p₁ 0 y / p₂ 0 y) = 0)
    (hrec₁ : ∀ (n : ℕ) (y : Fin n → Option Bool) (c : Option Bool),
      p₁ (n + 1) (patSnoc y c) = p₁ n y * a₁ n y c)
    (hrec₂ : ∀ (n : ℕ) (y : Fin n → Option Bool) (c : Option Bool),
      p₂ (n + 1) (patSnoc y c) = p₂ n y * a₂ n y c)
    (hSupp : ∀ (n : ℕ) (y : Fin n → Option Bool), p₂ n y = 0 → p₁ n y = 0)
    (haSupp : ∀ (n : ℕ) (y : Fin n → Option Bool) (c : Option Bool), a₂ n y c = 0 → a₁ n y c = 0)
    (hsum₁ : ∀ (n : ℕ) (y : Fin n → Option Bool), p₁ n y ≠ 0 →
      ∑ c : Option Bool, a₁ n y c = 1)
    (n : ℕ) :
    (∑ y : Fin n → Option Bool, p₁ n y * Real.log (p₁ n y / p₂ n y))
      = ∑ i ∈ Finset.range n, ∑ y : Fin i → Option Bool, p₁ i y * stepDiv (a₁ i y) (a₂ i y) := by
  induction n with
  | zero =>
    simpa using h₀
  | succ n ih =>
    have hsplit : (∑ z : Fin (n + 1) → Option Bool,
          p₁ (n + 1) z * Real.log (p₁ (n + 1) z / p₂ (n + 1) z))
        = ∑ y : Fin n → Option Bool, ∑ c : Option Bool,
            p₁ n y * a₁ n y c * Real.log ((p₁ n y * a₁ n y c) / (p₂ n y * a₂ n y c)) := by
      rw [← Fintype.sum_prod_type (f := fun p : (Fin n → Option Bool) × Option Bool =>
        p₁ n p.1 * a₁ n p.1 p.2 *
          Real.log ((p₁ n p.1 * a₁ n p.1 p.2) / (p₂ n p.1 * a₂ n p.1 p.2)))]
      exact (Fintype.sum_equiv (patEquiv n)
        (f := fun p : (Fin n → Option Bool) × Option Bool =>
          p₁ n p.1 * a₁ n p.1 p.2 *
            Real.log ((p₁ n p.1 * a₁ n p.1 p.2) / (p₂ n p.1 * a₂ n p.1 p.2)))
        (g := fun z : Fin (n + 1) → Option Bool =>
          p₁ (n + 1) z * Real.log (p₁ (n + 1) z / p₂ (n + 1) z))
        (fun p => by
          change p₁ n p.1 * a₁ n p.1 p.2 *
              Real.log ((p₁ n p.1 * a₁ n p.1 p.2) / (p₂ n p.1 * a₂ n p.1 p.2))
            = p₁ (n + 1) (patSnoc p.1 p.2) *
                Real.log (p₁ (n + 1) (patSnoc p.1 p.2) / p₂ (n + 1) (patSnoc p.1 p.2))
          rw [hrec₁ n p.1 p.2, hrec₂ n p.1 p.2])).symm
    have hstep : ∀ y : Fin n → Option Bool,
        (∑ c : Option Bool,
            p₁ n y * a₁ n y c * Real.log ((p₁ n y * a₁ n y c) / (p₂ n y * a₂ n y c)))
          = p₁ n y * Real.log (p₁ n y / p₂ n y) + p₁ n y * stepDiv (a₁ n y) (a₂ n y) := by
      intro y
      rcases eq_or_ne (p₂ n y) 0 with h₂ | h₂
      · have h₁ : p₁ n y = 0 := hSupp n y h₂
        simp [h₁]
      · by_cases hp₁ : p₁ n y = 0
        · simp [hp₁]
        · have hsum := hsum₁ n y hp₁
          have hterm : ∀ c : Option Bool,
              p₁ n y * a₁ n y c * Real.log ((p₁ n y * a₁ n y c) / (p₂ n y * a₂ n y c))
                = p₁ n y * a₁ n y c * Real.log (p₁ n y / p₂ n y)
                  + p₁ n y * (a₁ n y c * Real.log (a₁ n y c / a₂ n y c)) := by
            intro c
            rcases eq_or_ne (a₂ n y c) 0 with ha₂ | ha₂
            · have ha₁ : a₁ n y c = 0 := haSupp n y c ha₂
              simp [ha₁]
            · rcases eq_or_ne (a₁ n y c) 0 with ha₁ | ha₁
              · simp [ha₁]
              · have hdiv : (p₁ n y * a₁ n y c) / (p₂ n y * a₂ n y c)
                    = (p₁ n y / p₂ n y) * (a₁ n y c / a₂ n y c) := by
                  rw [div_mul_div_comm]
                rw [hdiv, Real.log_mul (div_ne_zero hp₁ h₂) (div_ne_zero ha₁ ha₂)]
                ring
          rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_add_distrib, stepDiv]
          congr 1
          · rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
          · rw [← Finset.mul_sum]
    rw [hsplit, Finset.sum_congr rfl fun y _ => hstep y, Finset.sum_add_distrib, ih,
      Finset.sum_range_succ]

/-! ## The run of the canonical decision tree along an answer pattern

`runL T L cs` is the exploration of the tree that starts from the history `L` and reads the
observed symbols `cs`: the tree names the next edge, an answer `some b` appends `(e, b)` to the
history, an answer `none` (or a halt) stops the run.  This is the *only* way the canonical depth-`n`
answer event can be described, and it never assumes that the tree halts. -/

section Canonical

open LRP.Tree

variable {V : Type*}

/-- The state of the exploration along an observed symbol.  `none` is the dead state (the
observation contradicts the tree), `some L` is a live history; a halted tree absorbs every later
symbol, while a `none` symbol at a node where the tree queries kills the run. -/
noncomputable def stepState (T : DecisionTree (Sym2 V))
    (s : Option (List (Sym2 V × Bool))) (c : Option Bool) : Option (List (Sym2 V × Bool)) :=
  match s with
  | none => none
  | some L =>
      match T.step L with
      | none => some L
      | some e =>
          match c with
          | none => none
          | some b => some (L ++ [(e, b)])

/-- Reading a list of observed symbols from a state. -/
noncomputable def runSt (T : DecisionTree (Sym2 V)) (s : Option (List (Sym2 V × Bool)))
    (cs : List (Option Bool)) : Option (List (Sym2 V × Bool)) :=
  cs.foldl (stepState T) s

theorem runSt_nil (T : DecisionTree (Sym2 V)) (s : Option (List (Sym2 V × Bool))) :
    runSt T s [] = s := rfl

theorem runSt_singleton (T : DecisionTree (Sym2 V)) (s : Option (List (Sym2 V × Bool)))
    (c : Option Bool) : runSt T s [c] = stepState T s c := rfl

theorem runSt_append (T : DecisionTree (Sym2 V)) (s : Option (List (Sym2 V × Bool)))
    (cs₁ cs₂ : List (Option Bool)) :
    runSt T s (cs₁ ++ cs₂) = runSt T (runSt T s cs₁) cs₂ :=
  List.foldl_append

theorem runSt_none (T : DecisionTree (Sym2 V)) (cs : List (Option Bool)) :
    runSt T (none : Option (List (Sym2 V × Bool))) cs = none := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [runSt, List.foldl_cons]; exact ih

theorem stepState_some_halt (T : DecisionTree (Sym2 V)) {L : List (Sym2 V × Bool)}
    (h : T.step L = none) (c : Option Bool) : stepState T (some L) c = some L := by
  simp only [stepState, h]

theorem stepState_some_none (T : DecisionTree (Sym2 V)) {L : List (Sym2 V × Bool)} {e : Sym2 V}
    (h : T.step L = some e) : stepState T (some L) none = none := by
  simp only [stepState, h]

theorem stepState_some_some (T : DecisionTree (Sym2 V)) {L : List (Sym2 V × Bool)} {e : Sym2 V}
    (h : T.step L = some e) (b : Bool) :
    stepState T (some L) (some b) = some (L ++ [(e, b)]) := by
  simp only [stepState, h]

/-- A halt is absorbing. -/
theorem runSt_of_halt (T : DecisionTree (Sym2 V)) {L : List (Sym2 V × Bool)}
    (h : T.step L = none) (cs : List (Option Bool)) : runSt T (some L) cs = some L := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [runSt, List.foldl_cons, stepState_some_halt T h]
    exact ih

theorem drop_append_singleton_drop {α : Type*} (L : List α) (q : α) (l : List α)
    (h : l.take (L.length + 1) = L ++ [q]) :
    l.drop L.length = q :: l.drop (L.length + 1) := by
  have hsplit : (L ++ [q]) ++ l.drop (L.length + 1) = l := by
    nth_rewrite 1 [← h]
    rw [List.take_append_drop]
  conv_lhs => rw [← hsplit]
  rw [List.append_assoc, List.drop_append_of_le_length (le_refl L.length), List.drop_length,
    List.nil_append, List.singleton_append]

/-- **The structure of a run.**  From the live history `L`, reading the symbols `cs` either kills
the run or produces a history `L'` that extends `L` and whose extra entries are exactly the
leading `some` symbols of `cs`. -/
theorem runSt_spec (T : DecisionTree (Sym2 V)) (L : List (Sym2 V × Bool))
    (cs : List (Option Bool)) :
    ∀ L', runSt T (some L) cs = some L' →
      (L'.take L.length = L ∧
        (L'.drop L.length).map (fun q => some q.2) = cs.take (L'.drop L.length).length) := by
  induction cs generalizing L with
  | nil =>
    intro L' h
    rw [runSt, List.foldl_nil] at h
    obtain rfl : L' = L := (Option.some.inj h).symm
    exact ⟨List.take_length, by simp⟩
  | cons c cs ih =>
    intro L' h
    rw [runSt, List.foldl_cons] at h
    cases hs : T.step L with
    | none =>
      rw [stepState_some_halt T hs] at h
      have h2 : List.foldl (stepState T) (some L) cs = some L := runSt_of_halt T hs cs
      rw [h2] at h
      obtain rfl : L' = L := (Option.some.inj h).symm
      simp
    | some e =>
      cases c with
      | none =>
        rw [stepState_some_none T hs] at h
        have h0 : List.foldl (stepState T) (none : Option (List (Sym2 V × Bool))) cs = none :=
          runSt_none T cs
        rw [h0] at h
        exact absurd h (by simp)
      | some b =>
        rw [stepState_some_some T hs] at h
        obtain ⟨h1, h2⟩ := ih (L ++ [(e, b)]) L' h
        have hlen : (L ++ [(e, b)]).length = L.length + 1 := by simp
        rw [hlen] at h1 h2
        have hdrop : L'.drop L.length = (e, b) :: L'.drop (L.length + 1) :=
          drop_append_singleton_drop L (e, b) L' h1
        refine ⟨?_, ?_⟩
        · have h3 : L'.take L.length = (L'.take (L.length + 1)).take L.length := by
            rw [List.take_take, Nat.min_eq_left (Nat.le_succ L.length)]
          rw [h3, h1, List.take_left]
        · rw [hdrop, List.map_cons, List.length_cons, h2, List.take_succ_cons]

/-- The history recorded by the answer pattern `y`. -/
noncomputable def xOf (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    Option (List (Sym2 V × Bool)) :=
  runSt T (some []) (List.ofFn y)

theorem ofFn_patSnoc {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) :
    List.ofFn (patSnoc y c) = List.ofFn y ++ [c] := by
  rw [List.ofFn_succ', List.concat_eq_append, patSnoc_last]
  simp only [patSnoc_castSucc]

theorem patSnoc_init {n : ℕ} (y : Fin (n + 1) → Option Bool) :
    patSnoc (fun i => y i.castSucc) (y (Fin.last n)) = y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- One more observed symbol updates the recorded history by one state step. -/
theorem xOf_snoc (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    (c : Option Bool) : xOf T (patSnoc y c) = stepState T (xOf T y) c := by
  rw [xOf, ofFn_patSnoc, xOf, runSt_append, runSt_singleton]

/-- The recorded history consists of the leading `some` symbols of the pattern. -/
theorem xOf_spec (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) :
    L.map (fun q => some q.2) = (List.ofFn y).take L.length := by
  simpa [xOf] using (runSt_spec T [] (List.ofFn y) L (by simpa [xOf] using h)).2

theorem xOf_length_le (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) : L.length ≤ n := by
  have h1 := xOf_spec T y h
  have h2 := congrArg List.length h1
  rw [List.length_map, List.length_take, List.length_ofFn] at h2
  omega

/-- The recorded history is lawful. -/
theorem xOf_lawful (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    ∀ {L : List (Sym2 V × Bool)}, xOf T y = some L → Lawful T L := by
  induction n with
  | zero =>
    intro L h
    have hL : L = [] := by
      have h1 : xOf T y = some [] := by
        simp [xOf, runSt, List.ofFn_zero]
      rw [h1] at h
      exact (Option.some.inj h).symm
    rw [hL]
    exact lawfulFrom_nil T []
  | succ n ih =>
    intro L h
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    cases hx : xOf T (fun i => y i.castSucc) with
    | none => rw [hx, stepState] at h; exact absurd h (by simp)
    | some L₀ =>
      rw [hx] at h
      cases hs : T.step L₀ with
      | none =>
        rw [stepState_some_halt T hs] at h
        have hL : L = L₀ := (Option.some.inj h).symm
        rw [hL]
        exact ih (fun i => y i.castSucc) hx
      | some e =>
        cases hc : y (Fin.last n) with
        | none =>
          rw [hc] at h
          rw [stepState_some_none T hs] at h
          exact absurd h (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          have hL : L = L₀ ++ [(e, b)] := (Option.some.inj h).symm
          rw [hL]
          exact (lawfulFrom_append_one T [] L₀ (e, b)).2 ⟨ih (fun i => y i.castSucc) hx, hs⟩

/-- **The tree never repeats an edge along a history it actually records.**  This is the honest
freshness hypothesis: it constrains `T` only on the finitely many histories that arise from answer
patterns, not on arbitrary lists. -/
def FreshAlong (T : DecisionTree (Sym2 V)) : Prop :=
  ∀ (n : ℕ) (y : Fin n → Option Bool) {L : List (Sym2 V × Bool)} {e : Sym2 V},
    xOf T y = some L → T.step L = some e → e ∉ L.map Prod.fst

/-- At a recorded history where the tree queries `e`, the edge `e` has not been queried before,
for a tree that is non-repeating in the production sense. -/
theorem xOf_fresh_of_nonRepeating (T : DecisionTree (Sym2 V)) (hT : NonRepeating T) {n : ℕ}
    (y : Fin n → Option Bool) {L : List (Sym2 V × Bool)} (h : xOf T y = some L)
    {e : Sym2 V} (he : T.step L = some e) : e ∉ L.map Prod.fst := by
  have hlaw : Lawful T (L ++ [(e, true)]) :=
    (lawfulFrom_append_one T [] L (e, true)).2 ⟨xOf_lawful T y h, he⟩
  have hnd := (lawfulFrom_nodup T hT [] (L ++ [(e, true)]) hlaw).1
  rw [List.map_append, List.map_cons, List.map_nil] at hnd
  intro hmem
  exact (List.nodup_append.1 hnd).2.2 e hmem e (List.mem_singleton_self e) rfl

/-- A non-repeating tree in the production sense is fresh along its recorded histories. -/
theorem freshAlong_of_nonRepeating {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) :
    FreshAlong T :=
  fun n y L e h hstep => xOf_fresh_of_nonRepeating T hT y h hstep

/-- At a recorded history where the tree queries `e`, the edge `e` is fresh. -/
theorem xOf_fresh (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) {n : ℕ}
    (y : Fin n → Option Bool) {L : List (Sym2 V × Bool)} (h : xOf T y = some L)
    {e : Sym2 V} (he : T.step L = some e) : e ∉ L.map Prod.fst :=
  hF n y h he

/-- **The recorded history has distinct edges**, under freshness along recorded histories only. -/
theorem xOf_nodup (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) {n : ℕ}
    (y : Fin n → Option Bool) : ∀ {L : List (Sym2 V × Bool)}, xOf T y = some L →
      (L.map Prod.fst).Nodup := by
  induction n with
  | zero =>
    intro L h
    have h1 : xOf T y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    have hL : L = [] := (Option.some.inj h).symm
    rw [hL]
    exact List.nodup_nil
  | succ n ih =>
    intro L h
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    cases hx0 : xOf T (fun i => y i.castSucc) with
    | none => rw [hx0] at h; exact absurd h (by simp [stepState])
    | some L₀ =>
      rw [hx0] at h
      cases hs : T.step L₀ with
      | none =>
        rw [stepState_some_halt T hs] at h
        have hL : L = L₀ := (Option.some.inj h).symm
        rw [hL]
        exact ih (fun i => y i.castSucc) hx0
      | some e =>
        cases hc : y (Fin.last n) with
        | none => rw [hc] at h; rw [stepState_some_none T hs] at h; exact absurd h (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          have hL : L = L₀ ++ [(e, b)] := (Option.some.inj h).symm
          rw [hL]
          exact nodup_map_append_singleton (f := Prod.fst) (a := (e, b))
            (ih (fun i => y i.castSucc) hx0)
            (hF n (fun i => y i.castSucc) (e := e) hx0 hs)

end Canonical

/-! ## The depth-`n` answer-prefix event and the recorded history

The canonical depth-`n` answer law is concentrated on the histories recorded by `xOf`: an answer
pattern with no consistent history has an empty event, and otherwise the event is exactly the
transcript prefix event of the recorded history.  This is where the `none` semantics of a halted
tree is kept: the recorded history can be shorter than `n`, and then the remaining symbols must
all be `none`. -/

section Fibre

open LRP.Tree

variable {V : Type*} [Countable V]

/-- The depth-`n` answer-prefix event of the pattern `y`. -/
def fibre (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool) :
    Set (PercLib.CriticalLRP.Config V) :=
  {ω | ∀ i : Fin n, seq T (LRP.Window.bitOf ω) i = y i}

theorem fibre_succ (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    (c : Option Bool) :
    fibre T (n + 1) (patSnoc y c) =
      fibre T n y ∩ {ω : PercLib.CriticalLRP.Config V | seq T (LRP.Window.bitOf ω) n = c} := by
  ext ω
  simp only [fibre, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h2
    · simpa using h1 j

/-- Once the history of length `n` is exhausted, every later answer is `none`. -/
theorem seq_eq_none_of_length_le (T : DecisionTree (Sym2 V)) (u : Sym2 V → Bool) {k n : ℕ}
    (hk : (transcript T u n).length ≤ k) (hkn : k < n) : seq T u k = none := by
  rw [StreamLaw.seq_eq_none_iff]
  have hmono : (transcript T u (k + 1)).length ≤ (transcript T u n).length :=
    transcript_length_mono T u (Nat.succ_le_of_lt hkn)
  omega

/-- The symbol recorded at position `i` of the history is the `i`-th observed answer. -/
theorem xOf_bit (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) {i : ℕ} (hi : i < L.length) :
    (List.ofFn y)[i]? = (L[i]?).map (fun q => some q.2) := by
  have h2 := congrArg (fun l => l[i]?) (xOf_spec T y h)
  rw [List.getElem?_map, List.getElem?_take, ite_eq_left (by omega)] at h2
  exact h2.symm

/-- The `i`-th answer of a pattern is the second component of the `i`-th entry of its recorded
history. -/
theorem xOf_symbol (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) {i : ℕ} (hi : i < L.length) :
    Option.map Prod.snd (L[i]?) = y ⟨i, lt_of_lt_of_le hi (xOf_length_le T y h)⟩ := by
  have h3 : (Option.map Prod.snd (L[i]?)).map (fun b => some b)
      = (L[i]?).map (fun q => some q.2) := by
    rw [Option.map_map]
    rfl
  have h2 : some (y ⟨i, lt_of_lt_of_le hi (xOf_length_le T y h)⟩)
      = (Option.map Prod.snd (L[i]?)).map (fun b => some b) := by
    rw [h3, ← xOf_bit T y h hi, List.getElem?_ofFn,
      dite_eq_left (lt_of_lt_of_le hi (xOf_length_le T y h))]
  obtain ⟨a, ha, hb⟩ := Option.map_eq_some_iff.1 h2.symm
  rw [ha]
  exact hb

/-- **The recorded history of a pattern in its own fibre.**  If the pattern has a recorded history
at all, then the depth-`n` history of every configuration in the fibre is that history. -/
theorem fibre_transcript (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    ∀ {L : List (Sym2 V × Bool)}, xOf T y = some L → ∀ ω ∈ fibre T n y,
      transcript T (LRP.Window.bitOf ω) n = L := by
  induction n with
  | zero =>
    intro L h ω _
    have h1 : xOf T y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    have hL : L = [] := (Option.some.inj h).symm
    rw [hL]
    rfl
  | succ n ih =>
    intro L h ω hω
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy] at hω h
    rw [fibre_succ] at hω
    obtain ⟨hω1, hω2⟩ := hω
    rw [xOf_snoc] at h
    cases hx0 : xOf T (fun i => y i.castSucc) with
    | none =>
      rw [hx0] at h
      exact absurd h (by simp [stepState])
    | some L₀ =>
      rw [hx0] at h
      have htr := ih (fun i => y i.castSucc) hx0 ω hω1
      cases hs : T.step L₀ with
      | none =>
        rw [stepState_some_halt T hs] at h
        have hL : L = L₀ := (Option.some.inj h).symm
        rw [hL, ← htr]
        exact transcript_succ_of_step_none T (LRP.Window.bitOf ω) (by rw [htr]; exact hs)
      | some e =>
        cases hc : y (Fin.last n) with
        | none =>
          rw [hc] at h
          rw [stepState_some_none T hs] at h
          exact absurd h (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          have hL : L = L₀ ++ [(e, b)] := (Option.some.inj h).symm
          rw [hL, ← htr]
          have hstep : T.step (transcript T (LRP.Window.bitOf ω) n) = some e := by
            rw [htr]; exact hs
          have hseq := seq_of_step_some T (LRP.Window.bitOf ω) hstep
          have hbit : LRP.Window.bitOf ω e = b := by
            have h1 : seq T (LRP.Window.bitOf ω) n = y (Fin.last n) := by
              simpa using hω2
            rw [hc, hseq] at h1
            exact Option.some.inj h1
          rw [transcript_succ_of_step_some T (LRP.Window.bitOf ω) hstep, hbit]

/-- The tail condition of a recorded history: every symbol beyond the recorded length is `none`. -/
def tailOK {n : ℕ} (L : List (Sym2 V × Bool)) (y : Fin n → Option Bool) : Prop :=
  ∀ (i : Fin n), L.length ≤ (i : ℕ) → y i = none

/-- **The depth-`n` answer event of a pattern with a recorded history and a consistent tail.** -/
theorem fibre_eq_of_tailOK (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) (ht : tailOK L y) :
    fibre T n y = {ω : PercLib.CriticalLRP.Config V |
      transcript T (LRP.Window.bitOf ω) n = L} := by
  ext ω
  refine ⟨fun hω => fibre_transcript T y h ω hω, fun hω i => ?_⟩
  by_cases hi : (i : ℕ) < L.length
  · have h1 : seq T (LRP.Window.bitOf ω) (i : ℕ)
        = Option.map Prod.snd (transcript T (LRP.Window.bitOf ω) n)[(i : ℕ)]? :=
      seq_eq_snd_getElem? T _ (by rw [hω]; exact hi)
    rw [h1, hω]
    exact xOf_symbol T y h hi
  · have hlen : (transcript T (LRP.Window.bitOf ω) n).length = L.length := by rw [hω]
    have hnone : seq T (LRP.Window.bitOf ω) i = none :=
      seq_eq_none_of_length_le T _ (by rw [hlen]; omega) i.isLt
    rw [hnone]
    exact (ht i (by omega)).symm

/-- **A pattern whose tail is not consistent has empty depth-`n` answer event.** -/
theorem fibre_eq_of_not_tailOK (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) (ht : ¬ tailOK L y) :
    fibre T n y = ∅ := by
  ext ω
  constructor
  · intro hω
    refine absurd ?_ ht
    intro i hi
    have htr := fibre_transcript T y h ω hω
    have hlen : (transcript T (LRP.Window.bitOf ω) n).length = L.length := by rw [htr]
    have h1 := hω i
    rw [seq_eq_none_of_length_le T _ (by rw [hlen]; omega) i.isLt] at h1
    exact h1.symm
  · intro hω
    exact absurd hω (by simp)

/-- **A recorded history never stops before the end of the observation unless the tree halts.** -/
theorem xOf_active_length (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    ∀ {L : List (Sym2 V × Bool)}, xOf T y = some L → ∀ {e : Sym2 V}, T.step L = some e →
      L.length = n := by
  induction n with
  | zero =>
    intro L h e he
    have h1 : xOf T y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    have hL : L = [] := (Option.some.inj h).symm
    rw [hL]
    rfl
  | succ n ih =>
    intro L h e he
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    cases hx0 : xOf T (fun i => y i.castSucc) with
    | none => rw [hx0] at h; exact absurd h (by simp [stepState])
    | some L₀ =>
      rw [hx0] at h
      cases hs : T.step L₀ with
      | none =>
        rw [stepState_some_halt T hs] at h
        have hL : L = L₀ := (Option.some.inj h).symm
        rw [hL, hs] at he
        exact absurd he (by simp)
      | some e₀ =>
        cases hc : y (Fin.last n) with
        | none => rw [hc] at h; rw [stepState_some_none T hs] at h; exact absurd h (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          have hL : L = L₀ ++ [(e₀, b)] := (Option.some.inj h).symm
          rw [hL, List.length_append, List.length_singleton]
          rw [ih (fun i => y i.castSucc) hx0 hs]

/-- The mass of a transcript prefix event at depth `n`, when the recorded history is the full
history of that depth or the tree has halted at it. -/
theorem transcript_mass_eq_prod (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} {L : List (Sym2 V × Bool)}
    (hlaw : Lawful T L) (hnd : (L.map Prod.fst).Nodup) (hlen : L.length ≤ n)
    (hfull : L.length = n ∨ T.step L = none) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V | transcript T (LRP.Window.bitOf ω) n = L}
      = (L.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rcases hfull with hfull | hhalt
  · rw [← hfull]
    exact LRP.Window.longRangeMeasure_transcript_of_lawful J hJ β hlaw hnd
  · have hset : {ω : PercLib.CriticalLRP.Config V |
          transcript T (LRP.Window.bitOf ω) n = L}
        = {ω : PercLib.CriticalLRP.Config V |
            transcript T (LRP.Window.bitOf ω) L.length = L} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h1
        have h2 : (transcript T (LRP.Window.bitOf ω) L.length).length
            = min L.length (transcript T (LRP.Window.bitOf ω) n).length :=
          transcript_length_eq_min T _ hlen
        rw [h1] at h2
        rw [Nat.min_self] at h2
        rw [transcript_eq_take T _ hlen, h1, h2, List.take_length]
      · intro h1
        have hstep : T.step (transcript T (LRP.Window.bitOf ω) L.length) = none := by
          rw [h1]; exact hhalt
        have h2 : transcript T (LRP.Window.bitOf ω) n
            = transcript T (LRP.Window.bitOf ω) L.length :=
          transcript_halted T _ hstep hlen
        rw [h2]
        exact h1
    rw [hset]
    exact LRP.Window.longRangeMeasure_transcript_of_lawful J hJ β hlaw hnd

/-- **A dead pattern has no configurations.** -/
theorem fibre_eq_empty_of_none (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    (h : xOf T y = none) : fibre T n y = ∅ := by
  induction n with
  | zero =>
    have h1 : xOf T y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    exact absurd h (by simp)
  | succ n ih =>
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    rw [hy, fibre_succ]
    cases hx0 : xOf T (fun i => y i.castSucc) with
    | none =>
      rw [ih (fun i => y i.castSucc) hx0]
      simp
    | some L₀ =>
      rw [hx0] at h
      cases hs : T.step L₀ with
      | none => rw [stepState_some_halt T hs] at h; exact absurd h (by simp)
      | some e =>
        cases hc : y (Fin.last n) with
        | none =>
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          rintro hω hseq
          have htr := fibre_transcript T (fun i => y i.castSucc) hx0 ω hω
          have hstep : T.step (transcript T (LRP.Window.bitOf ω) n) = some e := by
            rw [htr]; exact hs
          have hsome := seq_of_step_some T (LRP.Window.bitOf ω) hstep
          rw [hseq] at hsome
          exact absurd hsome (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          exact absurd h (by simp)

/-- **The recorded history is either of full length or the tree has halted at it.** -/
theorem xOf_halt_or_length (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    ∀ {L : List (Sym2 V × Bool)}, xOf T y = some L → L.length = n ∨ T.step L = none := by
  induction n with
  | zero =>
    intro L h
    have h1 : xOf T y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    left
    rw [(Option.some.inj h).symm]
    rfl
  | succ n ih =>
    intro L h
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    cases hx0 : xOf T (fun i => y i.castSucc) with
    | none => rw [hx0] at h; exact absurd h (by simp [stepState])
    | some L₀ =>
      rw [hx0] at h
      cases hs : T.step L₀ with
      | none =>
        rw [stepState_some_halt T hs] at h
        right
        rw [(Option.some.inj h).symm]
        exact hs
      | some e =>
        cases hc : y (Fin.last n) with
        | none => rw [hc] at h; rw [stepState_some_none T hs] at h; exact absurd h (by simp)
        | some b =>
          rw [hc] at h
          rw [stepState_some_some T hs] at h
          left
          have hL : L = L₀ ++ [(e, b)] := (Option.some.inj h).symm
          rw [hL, List.length_append, List.length_singleton]
          rcases ih (fun i => y i.castSucc) hx0 with h' | h'
          · rw [h']
          · rw [hs] at h'
            exact absurd h' (by simp)

end Fibre

/-! ## The canonical depth-`n` answer law and its one-step recursion -/

section Mass

open LRP.Tree

variable {V : Type*} [Countable V]

/-- The canonical depth-`n` answer law of a decision tree at intensity `β`. -/
noncomputable def mass (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) : ℝ≥0∞ :=
  PercLib.CriticalLRP.longRangeMeasure J hJ β (fibre T n y)

theorem mass_zero (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (y : Fin 0 → Option Bool) : mass T J hJ β y = 1 := by
  rw [mass, show fibre T 0 y = univ from ?_, measure_univ]
  ext ω
  simp [fibre]

/-- **The depth-`n` mass of a consistent pattern is the product of the per-edge weights of its
recorded history.** -/
theorem mass_eq_of_tailOK (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} {y : Fin n → Option Bool}
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) (ht : tailOK L y) :
    mass T J hJ β y
      = (L.map fun q => ENNReal.ofReal (LRP.bem J (β : ℝ) q.1 q.2)).prod := by
  rw [mass, fibre_eq_of_tailOK T y h ht]
  exact transcript_mass_eq_prod T J hJ β (xOf_lawful T y h) (xOf_nodup T hF y h)
    (xOf_length_le T y h) (xOf_halt_or_length T y h)

/-- A pattern with a recorded history but an inconsistent tail has mass zero. -/
theorem mass_eq_zero_of_not_tailOK (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} {y : Fin n → Option Bool}
    {L : List (Sym2 V × Bool)} (h : xOf T y = some L) (ht : ¬ tailOK L y) :
    mass T J hJ β y = 0 := by
  rw [mass, fibre_eq_of_not_tailOK T y h ht, measure_empty]

/-- A dead pattern has mass zero. -/
theorem mass_eq_zero_of_none (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} {y : Fin n → Option Bool}
    (h : xOf T y = none) : mass T J hJ β y = 0 := by
  rw [mass, fibre_eq_empty_of_none T y h, measure_empty]

/-- The conditional weight of the next observed symbol from a state. -/
noncomputable def condW (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    (X : Option (List (Sym2 V × Bool))) (c : Option Bool) : ℝ≥0∞ :=
  match X with
  | none => 0
  | some L =>
      match T.step L with
      | none => if c = none then 1 else 0
      | some e =>
          match c with
          | none => 0
          | some b => ENNReal.ofReal (LRP.bem J (β : ℝ) e b)

theorem condW_of_none (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    (c : Option Bool) : condW T J β none c = 0 := rfl

theorem condW_of_halt (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    {L : List (Sym2 V × Bool)} (h : T.step L = none) (c : Option Bool) :
    condW T J β (some L) c = if c = none then 1 else 0 := by
  simp only [condW, h]

theorem condW_of_some_none (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    {L : List (Sym2 V × Bool)} {e : Sym2 V} (h : T.step L = some e) :
    condW T J β (some L) none = 0 := by
  simp only [condW, h]

theorem condW_of_some_some (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    {L : List (Sym2 V × Bool)} {e : Sym2 V} (h : T.step L = some e) (b : Bool) :
    condW T J β (some L) (some b) = ENNReal.ofReal (LRP.bem J (β : ℝ) e b) := by
  simp only [condW, h]

theorem patSnoc_apply_castSucc {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) (j : ℕ)
    (hj : j < n) : patSnoc y c ⟨j, Nat.lt_succ_of_lt hj⟩ = y ⟨j, hj⟩ := by
  have h : (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
  rw [h, patSnoc_castSucc]

theorem patSnoc_apply_last {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool)
    (h : n < n + 1) : patSnoc y c ⟨n, h⟩ = c := by
  have h2 : (⟨n, h⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [h2, patSnoc_last]

theorem tailOK_of_length_eq {n : ℕ} {L : List (Sym2 V × Bool)} {y : Fin n → Option Bool}
    (h : L.length = n) : tailOK L y := by
  intro i hi
  omega

theorem not_tailOK_snoc_some {n : ℕ} {L : List (Sym2 V × Bool)} {y : Fin n → Option Bool}
    (hL : L.length ≤ n) (b : Bool) : ¬ tailOK L (patSnoc y (some b)) := by
  intro h
  have h1 := h (Fin.last n) (by simpa using hL)
  rw [patSnoc_last] at h1
  exact absurd h1 (by simp)

theorem tailOK_snoc_none {n : ℕ} {L : List (Sym2 V × Bool)} {y : Fin n → Option Bool}
    (hL : L.length ≤ n) : tailOK L (patSnoc y none) ↔ tailOK L y := by
  constructor
  · intro h i hi
    have h1 := h i.castSucc (by simpa using hi)
    rw [patSnoc_castSucc] at h1
    exact h1
  · intro h i hi
    rcases Nat.lt_or_ge (i : ℕ) n with hi' | hi'
    · have h2 : i = Fin.castSucc ⟨(i : ℕ), hi'⟩ := rfl
      rw [h2, patSnoc_castSucc]
      exact h ⟨(i : ℕ), hi'⟩ hi
    · have h2 : i = Fin.last n := by
        apply Fin.ext
        have h3 : ((Fin.last n : Fin (n + 1)) : ℕ) = n := rfl
        omega
      rw [h2, patSnoc_last]

theorem sum_option_bool (f : Option Bool → ℝ≥0∞) :
    ∑ c : Option Bool, f c = f none + f (some false) + f (some true) := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by decide]
  simp [Finset.sum_insert, add_assoc]

/-- The one-step conditional law on the three-letter alphabet is a probability law whenever the
state is alive. -/
theorem condW_sum (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    (hJ : ∀ e, 0 ≤ J e) (hβ : 0 ≤ (β : ℝ)) {X : Option (List (Sym2 V × Bool))}
    (hX : X ≠ none) : ∑ c : Option Bool, condW T J β X c = 1 := by
  rcases X with _ | L
  · exact absurd rfl hX
  rw [sum_option_bool]
  cases hs : T.step L with
  | none => simp [condW, hs]
  | some e =>
    have h1 : 0 ≤ LRP.bem J (β : ℝ) e false := LRP.Window.bem_nonneg J (β : ℝ) hJ hβ e false
    have h2 : 0 ≤ LRP.bem J (β : ℝ) e true := LRP.Window.bem_nonneg J (β : ℝ) hJ hβ e true
    have h3 : LRP.bem J (β : ℝ) e false + LRP.bem J (β : ℝ) e true = 1 := by
      rw [add_comm]
      exact LRP.bem_true_add_false J (β : ℝ) e
    rw [condW_of_some_none T J β hs, condW_of_some_some T J β hs false,
      condW_of_some_some T J β hs true, zero_add, ← ENNReal.ofReal_add h1 h2, h3,
      ENNReal.ofReal_one]

/-- **The one-step recursion of the canonical depth-`n` answer law.**  The mass of a pattern grows
by the conditional weight of its last symbol at the recorded history of its prefix; a halted tree
absorbs the symbol (`δ_none`), and an inconsistent observation kills the run. -/
theorem mass_snoc (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) :
    mass T J hJ β (patSnoc y c) = mass T J hJ β y * condW T J β (xOf T y) c := by
  cases hx : xOf T (n := n) y with
  | none =>
    rw [mass_eq_zero_of_none T J hJ β hx]
    have h1 : xOf T (patSnoc y c) = none := by rw [xOf_snoc, hx]; rfl
    rw [mass_eq_zero_of_none T J hJ β (n := n + 1) h1]
    simp
  | some L =>
    have hlen := xOf_length_le T y hx
    cases hs : T.step L with
    | none =>
      cases c with
      | none =>
        rw [condW_of_halt T J β hs]
        by_cases ht : tailOK L y
        · have ht' : tailOK L (patSnoc y none) := (tailOK_snoc_none hlen).2 ht
          rw [mass_eq_of_tailOK T hF J hJ β (y := patSnoc y none) (L := L)
              (by rw [xOf_snoc, hx, stepState_some_halt T hs]) ht',
            mass_eq_of_tailOK T hF J hJ β hx ht]
          simp
        · have ht' : ¬ tailOK L (patSnoc y none) := fun h => ht ((tailOK_snoc_none hlen).1 h)
          rw [mass_eq_zero_of_not_tailOK T J hJ β (y := patSnoc y none) (L := L)
              (by rw [xOf_snoc, hx, stepState_some_halt T hs]) ht',
            mass_eq_zero_of_not_tailOK T J hJ β hx ht]
          simp
      | some b =>
        have h0 : condW T J β (some L) (some b) = 0 := by
          rw [condW_of_halt T J β hs]
          simp
        rw [h0, mul_zero,
          mass_eq_zero_of_not_tailOK T J hJ β (y := patSnoc y (some b)) (L := L)
            (by rw [xOf_snoc, hx, stepState_some_halt T hs]) (not_tailOK_snoc_some hlen b)]
    | some e =>
      cases c with
      | none =>
        rw [condW_of_some_none T J β hs, mul_zero,
          mass_eq_zero_of_none T J hJ β (n := n + 1)
            (by rw [xOf_snoc, hx, stepState_some_none T hs])]
      | some b =>
        rw [condW_of_some_some T J β hs b]
        have hLn : L.length = n := xOf_active_length T y hx hs
        have hfull : tailOK L y := tailOK_of_length_eq hLn
        have hx' : xOf T (patSnoc y (some b)) = some (L ++ [(e, b)]) := by
          rw [xOf_snoc, hx, stepState_some_some T hs]
        have ht' : tailOK (L ++ [(e, b)]) (patSnoc y (some b)) := by
          refine tailOK_of_length_eq ?_
          rw [List.length_append, List.length_singleton, hLn]
        rw [mass_eq_of_tailOK T hF J hJ β (n := n + 1) hx' ht',
          mass_eq_of_tailOK T hF J hJ β hx hfull, List.map_append, List.prod_append]
        simp

end Mass

/-! ## The canonical depth-`n` answer law as a real-valued adapted law -/

section Main

open LRP.Tree

variable {V : Type*} [Countable V]

/-- The depth-`n` answer law of the canonical model at intensity `β`, as a real mass. -/
noncomputable def pMass (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (n : ℕ) (y : Fin n → Option Bool) : ℝ :=
  (mass T J hJ β y).toReal

/-- The conditional law of the next observed symbol at the recorded history of `y`. -/
noncomputable def aCond (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    (n : ℕ) (y : Fin n → Option Bool) (c : Option Bool) : ℝ :=
  (condW T J β (xOf T (n := n) y) c).toReal

theorem pMass_base (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (y : Fin 0 → Option Bool) : pMass T J hJ β 0 y = 1 := by
  rw [pMass, mass_zero, ENNReal.toReal_one]

theorem pMass_rec (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) (c : Option Bool) :
    pMass T J hJ β (n + 1) (patSnoc y c) = pMass T J hJ β n y * aCond T J β n y c := by
  rw [pMass, pMass, aCond, mass_snoc T hF J hJ β y c, ENNReal.toReal_mul]

theorem sum_option_bool_real (f : Option Bool → ℝ) :
    ∑ c : Option Bool, f c = f none + f (some false) + f (some true) := by
  rw [show (Finset.univ : Finset (Option Bool)) = {none, some false, some true} from by decide]
  simp [Finset.sum_insert, add_assoc]

theorem condW_ne_top (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β : ℝ≥0)
    (X : Option (List (Sym2 V × Bool))) (c : Option Bool) : condW T J β X c ≠ ⊤ := by
  rcases X with _ | L
  · rw [condW_of_none]
    exact ENNReal.zero_ne_top
  · cases hs : T.step L with
    | none =>
      rw [condW_of_halt T J β hs]
      split_ifs <;> simp
    | some e =>
      cases c with
      | none => rw [condW_of_some_none T J β hs]; exact ENNReal.zero_ne_top
      | some b => rw [condW_of_some_some T J β hs b]; exact ENNReal.ofReal_ne_top

/-- The zero pattern of a conditional weight does not depend on the intensity. -/
theorem condW_eq_zero_iff (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 < J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ))
    (X : Option (List (Sym2 V × Bool))) (c : Option Bool) :
    condW T J β₁ X c = 0 ↔ condW T J β₂ X c = 0 := by
  rcases X with _ | L
  · rw [condW_of_none, condW_of_none]
  · cases hs : T.step L with
    | none => rw [condW_of_halt T J β₁ hs, condW_of_halt T J β₂ hs]
    | some e =>
      cases c with
      | none => rw [condW_of_some_none T J β₁ hs, condW_of_some_none T J β₂ hs]
      | some b =>
        rw [condW_of_some_some T J β₁ hs b, condW_of_some_some T J β₂ hs b]
        simp [ENNReal.ofReal_eq_zero, (LRP.bem_pos hJ hβ₁ e b).not_ge,
          (LRP.bem_pos hJ hβ₂ e b).not_ge]

/-- **A pattern has mass zero at one intensity exactly when it has mass zero at another.** -/
theorem pMass_eq_zero_iff (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) {n : ℕ} (y : Fin n → Option Bool) :
    pMass T J hJ β₁ n y = 0 ↔ pMass T J hJ β₂ n y = 0 := by
  induction n with
  | zero =>
    rw [pMass_base, pMass_base]
  | succ n ih =>
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, pMass_rec T hF J hJ β₁, pMass_rec T hF J hJ β₂, mul_eq_zero, mul_eq_zero,
      ih (fun i => y i.castSucc)]
    simp only [aCond, ENNReal.toReal_eq_zero_iff, condW_ne_top T J β₁, condW_ne_top T J β₂,
      or_false, condW_eq_zero_iff T J hJpos hβ₁ hβ₂ (xOf T (n := n) _) (y (Fin.last n))]

/-- The conditional law at a live state is a probability law. -/
theorem aCond_sum (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) (hp : pMass T J hJ β n y ≠ 0) :
    ∑ c : Option Bool, aCond T J β n y c = 1 := by
  have hx : xOf T (n := n) y ≠ none := by
    intro h
    exact hp (by rw [pMass, mass_eq_zero_of_none T J hJ β h, ENNReal.toReal_zero])
  have hne : ∀ c ∈ (Finset.univ : Finset (Option Bool)),
      condW T J β (xOf T (n := n) y) c ≠ ⊤ := fun c _ => condW_ne_top T J β _ c
  have hsum := condW_sum T J β hJ β.coe_nonneg hx
  simp only [aCond]
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- **The conditional divergence at one node of the canonical tree.**  At a live node it is the
binary divergence of the two intensities' open probabilities at the queried edge (the source's
`bkl`, orientation `β₁` first); at a halted or dead node it is `0`. -/
theorem stepDiv_aCond (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β₁ β₂ : ℝ≥0) (X : Option (List (Sym2 V × Bool))) :
    stepDiv (fun c => (condW T J β₁ X c).toReal) (fun c => (condW T J β₂ X c).toReal)
      = match X with
        | none => 0
        | some L =>
            match T.step L with
            | none => 0
            | some e => LRP.bkl (LRP.openProb J (β₁ : ℝ) e) (LRP.openProb J (β₂ : ℝ) e) := by
  rcases X with _ | L
  · simp only [stepDiv, condW_of_none, ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero]
  · cases hs : T.step L with
    | none =>
      simp [stepDiv, condW_of_halt T J β₁ hs, condW_of_halt T J β₂ hs, hs]
    | some e =>
      have h1 : (condW T J β₁ (some L) (some false)).toReal = LRP.bem J (β₁ : ℝ) e false := by
        rw [condW_of_some_some T J β₁ hs false,
          ENNReal.toReal_ofReal (LRP.Window.bem_nonneg J (β₁ : ℝ) hJ β₁.coe_nonneg e false)]
      have h2 : (condW T J β₁ (some L) (some true)).toReal = LRP.bem J (β₁ : ℝ) e true := by
        rw [condW_of_some_some T J β₁ hs true,
          ENNReal.toReal_ofReal (LRP.Window.bem_nonneg J (β₁ : ℝ) hJ β₁.coe_nonneg e true)]
      have h3 : (condW T J β₂ (some L) (some false)).toReal = LRP.bem J (β₂ : ℝ) e false := by
        rw [condW_of_some_some T J β₂ hs false,
          ENNReal.toReal_ofReal (LRP.Window.bem_nonneg J (β₂ : ℝ) hJ β₂.coe_nonneg e false)]
      have h4 : (condW T J β₂ (some L) (some true)).toReal = LRP.bem J (β₂ : ℝ) e true := by
        rw [condW_of_some_some T J β₂ hs true,
          ENNReal.toReal_ofReal (LRP.Window.bem_nonneg J (β₂ : ℝ) hJ β₂.coe_nonneg e true)]
      rw [stepDiv, sum_option_bool_real, condW_of_some_none T J β₁ hs,
        condW_of_some_none T J β₂ hs, h1, h2, h3, h4, ENNReal.toReal_zero]
      simp only [LRP.bkl, LRP.bem, LRP.openProb, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, hs]
      ring

/-- The relative entropy `D(P_{β₁} ‖ P_{β₂})` of the depth-`n` answer law, in the source
orientation: the lower intensity `β₁` is the outer weight. -/
noncomputable def klStream (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β₁ β₂ : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ y : Fin n → Option Bool,
    pMass T J hJ β₁ n y * Real.log (pMass T J hJ β₁ n y / pMass T J hJ β₂ n y)

/-- The per-step divergence of the two intensities at one node. -/
noncomputable def stepKL (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (β₁ β₂ : ℝ≥0)
    (i : ℕ) (y : Fin i → Option Bool) : ℝ :=
  match xOf T (n := i) y with
  | none => 0
  | some L =>
      match T.step L with
      | none => 0
      | some e => LRP.bkl (LRP.openProb J (β₁ : ℝ) e) (LRP.openProb J (β₂ : ℝ) e)

/-- The expected total `J`-weight of the edges queried by depth `n`, summed over the `β₁`-law of
the recorded histories. -/
noncomputable def budget (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ y : Fin i → Option Bool, pMass T J hJ β i y *
    (match xOf T (n := i) y with
     | none => 0
     | some L =>
         match T.step L with
         | none => 0
         | some e => J e)

/-- **The exact finite-depth adaptive conditional-KL chain of the canonical answer stream.**

The relative entropy of the depth-`n` answer law `D(P_{β₁} ‖ P_{β₂})` equals the sum over the
depths `i < n` of the conditional divergence at the node reached by each recorded history, each
weighted by its `β₁`-mass — the expectation over histories of the source's display (3.5).  A
halted node contributes `0` (its conditional law is `δ_none` under both intensities), so no
padding term appears and no global halting hypothesis is used. -/
theorem klStream_eq_chain (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ))
    (hβ₂ : 0 < (β₂ : ℝ)) (n : ℕ) :
    klStream T J hJ β₁ β₂ n
      = ∑ i ∈ Finset.range n,
          ∑ y : Fin i → Option Bool, pMass T J hJ β₁ i y * stepKL T J β₁ β₂ i y := by
  have h₀ : (∑ y : Fin 0 → Option Bool,
      pMass T J hJ β₁ 0 y * Real.log (pMass T J hJ β₁ 0 y / pMass T J hJ β₂ 0 y)) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [pMass_base T J hJ β₁ y, pMass_base T J hJ β₂ y]
    norm_num
  have hrec₁ : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      pMass T J hJ β₁ (m + 1) (patSnoc y c) = pMass T J hJ β₁ m y * aCond T J β₁ m y c :=
    fun m y c => pMass_rec T hF J hJ β₁ y c
  have hrec₂ : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      pMass T J hJ β₂ (m + 1) (patSnoc y c) = pMass T J hJ β₂ m y * aCond T J β₂ m y c :=
    fun m y c => pMass_rec T hF J hJ β₂ y c
  have hSupp : ∀ (m : ℕ) (y : Fin m → Option Bool), pMass T J hJ β₂ m y = 0 →
      pMass T J hJ β₁ m y = 0 := by
    intro m y h
    exact (pMass_eq_zero_iff T hF J hJ hJpos hβ₁ hβ₂ y).2 h
  have haSupp : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      aCond T J β₂ m y c = 0 → aCond T J β₁ m y c = 0 := by
    intro m y c h
    simp only [aCond, ENNReal.toReal_eq_zero_iff, condW_ne_top T J β₁, condW_ne_top T J β₂,
      or_false] at h ⊢
    exact (condW_eq_zero_iff T J hJpos hβ₁ hβ₂ (xOf T (n := m) y) c).2 h
  have hsum₁ : ∀ (m : ℕ) (y : Fin m → Option Bool), pMass T J hJ β₁ m y ≠ 0 →
      ∑ c : Option Bool, aCond T J β₁ m y c = 1 :=
    fun m y hp => aCond_sum T J hJ β₁ y hp
  have hmain := kl_chain (fun m y c => aCond T J β₁ m y c) (fun m y c => aCond T J β₂ m y c)
    (fun m y => pMass T J hJ β₁ m y) (fun m y => pMass T J hJ β₂ m y)
    h₀ hrec₁ hrec₂ hSupp haSupp hsum₁ n
  rw [klStream, hmain]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [aCond]
  rw [stepDiv_aCond T J hJ β₁ β₂ (xOf T (n := i) y)]
  simp only [stepKL]

/-- **The source's per-edge estimate, summed over the depths.**  For `0 < β₁ ≤ β₂` the depth-`n`
relative entropy is at most `(β₂-β₁)²/(2β₁)` times the expected total `J`-weight of the queried
edges, with no padding term and no halting hypothesis. -/
theorem klStream_le_budget (T : DecisionTree (Sym2 V)) (hF : FreshAlong T) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ))
    (hβ : β₁ ≤ β₂) (n : ℕ) :
    klStream T J hJ β₁ β₂ n
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * budget T J hJ β₁ n := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  have hβ12 : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  rw [klStream_eq_chain T hF J hJ hJpos hβ₁ hβ₂ n, budget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp : 0 ≤ pMass T J hJ β₁ i y := ENNReal.toReal_nonneg
  rcases hx : xOf T (n := i) y with _ | L
  · simp [stepKL, hx]
  · cases hs : T.step L with
    | none => simp [stepKL, hx, hs]
    | some e =>
      simp only [stepKL, hx, hs]
      have h1 := LRP.Window.bkl_openProb_le_min (J := J) (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ))
        (e := e) (hJpos e) hβ₁ hβ12
      have h2 : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * J e / (2 * (β₁ : ℝ))
          = ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * J e := by
        field_simp
      rw [h2] at h1
      nlinarith [h1, hp]

end Main

/-! ## A non-vacuity witness: the enumeration tree on the infinite edge set `Sym2 ℕ`

Nothing above assumes that the edge set is finite or that the tree halts.  To show that the
hypotheses are satisfied by a genuinely infinite-edge, never-halting tree, we instantiate the
whole chain on the tree that queries the `n`-th edge of the production injection
`LRP.Window.Adaptive.natEdge (·, true)` at step `n`. -/

section Witness

open LRP.Tree

/-- The never-halting tree on the infinite edge set `Sym2 ℕ` that queries the `n`-th edge of the
production injection `natEdge (·, true)` at step `n`. -/
noncomputable def enumTree : DecisionTree (Sym2 ℕ) :=
  ⟨fun L => some (LRP.Window.Adaptive.natEdge (L.length, true))⟩

theorem enumTree_step (L : List (Sym2 ℕ × Bool)) :
    enumTree.step L = some (LRP.Window.Adaptive.natEdge (L.length, true)) := rfl

/-- **Every entry of a recorded history of the enumeration tree is the edge of its own index.** -/
theorem enumTree_xOf_spec {n : ℕ} (y : Fin n → Option Bool) :
    ∀ {L : List (Sym2 ℕ × Bool)}, xOf enumTree y = some L →
      ∀ (j : ℕ) (hj : j < L.length), ∃ b : Bool,
        L[j]? = some (LRP.Window.Adaptive.natEdge (j, true), b) := by
  induction n with
  | zero =>
    intro L h j hj
    have h1 : xOf enumTree y = some [] := by simp [xOf, runSt, List.ofFn_zero]
    rw [h1] at h
    have hL : L = [] := (Option.some.inj h).symm
    rw [hL] at hj
    exact absurd hj (by simp)
  | succ n ih =>
    intro L h j hj
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, xOf_snoc] at h
    cases hx0 : xOf enumTree (fun i => y i.castSucc) with
    | none => rw [hx0] at h; exact absurd h (by simp [stepState])
    | some L₀ =>
      rw [hx0] at h
      cases hc : y (Fin.last n) with
      | none =>
        rw [hc] at h
        rw [stepState, enumTree_step] at h
        exact absurd h (by simp)
      | some b =>
        rw [hc] at h
        rw [stepState, enumTree_step] at h
        have hL : L = L₀ ++ [(LRP.Window.Adaptive.natEdge (L₀.length, true), b)] :=
          (Option.some.inj h).symm
        rw [hL, List.length_append, List.length_singleton] at hj
        rcases Nat.lt_or_ge j L₀.length with hj' | hj'
        · obtain ⟨b', hb'⟩ := ih (fun i => y i.castSucc) hx0 j hj'
          exact ⟨b', by rw [hL, List.getElem?_append_left hj']; exact hb'⟩
        · have hje : j = L₀.length := by omega
          subst hje
          exact ⟨b, by rw [hL, List.getElem?_append_right (le_refl _)]; simp⟩

/-- **The enumeration tree is fresh along its recorded histories.** -/
theorem enumTree_fresh : FreshAlong enumTree := by
  intro n y L e h hstep
  have he : e = LRP.Window.Adaptive.natEdge (L.length, true) := by
    rw [enumTree_step] at hstep
    exact (Option.some.inj hstep).symm
  rw [he]
  intro hmem
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hq
  rw [← hqj] at hqe
  obtain ⟨b, hb⟩ := enumTree_xOf_spec y h j hj
  rw [List.getElem?_eq_getElem hj] at hb
  rw [Option.some.injEq] at hb
  rw [hb] at hqe
  have h3 : (j, true) = (L.length, true) := LRP.Window.Adaptive.natEdge_injective hqe
  have h4 : j = L.length := (Prod.mk.inj h3).1
  omega

/-- **The chain rule and the source's estimate hold on the infinite, never-halting example.** -/
theorem enumTree_klStream_le (J : Sym2 ℕ → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (n : ℕ) :
    klStream enumTree J hJ β₁ β₂ n
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) *
          budget enumTree J hJ β₁ n :=
  klStream_le_budget enumTree enumTree_fresh J hJ hJpos hβ₁ hβ n

end Witness

end LRP.ClusterReplay.AdaptiveSequence.StreamKL

/-! ## Axiom audit for the witness -/

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.enumTree_fresh

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.enumTree_klStream_le

/-! ## Axiom audit -/

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.kl_chain

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.xOf_spec

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.fibre_transcript

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.fibre_eq_of_tailOK

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass_eq_of_tailOK

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.mass_snoc

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.condW_sum

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.pMass_eq_zero_iff

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.stepDiv_aCond

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_eq_chain

set_option linter.hashCommand false in
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_le_budget
