module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.Defs.Basic

/-! # Exact ordered-splitting and trinomial algebra for I.5.28 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators
open Finset

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I59

variable {d : ℕ} {V : Type*}
variable (ell : (Fin d → ℝ) → V → ℝ)

/-- Ordered and unordered evaluation of the original monomial agree. -/
theorem orderedEval_eq_multisetEval (P : SourceMonomial d) (x : V) :
    orderedEval ell P x = multisetEval ell (factorMultiset P) x := by
  simp [orderedEval, multisetEval, factorMultiset, Finset.prod_eq_multiset_prod,
    Multiset.map_map, Function.comp_def]

/-- Evaluation of one coloured factor is the corresponding filtered product. -/
theorem eval_splitFactor (P : SourceMonomial d) (c : Colouring P) (k : Fin 3) (x : V) :
    multisetEval ell (splitFactor P c k) x =
      ∏ j ∈ Finset.univ.filter fun j => c j = k, ell (P.direction j) x := by
  simp [multisetEval, splitFactor, Finset.prod_eq_multiset_prod,
    Multiset.map_map, Function.comp_def]

/-- The three factors of a splitting reconstruct the original multiset. -/
theorem splitFactor_add_add_add {d : ℕ} (P : SourceMonomial d) (c : Colouring P) :
    splitFactor P c 0 + splitFactor P c 1 + splitFactor P c 2 = factorMultiset P := by
  classical
  have hs (s : Finset (Fin P.degree)) :
      (∑ j ∈ s, ({P.direction j} : Multiset (Fin d → ℝ))) = s.val.map P.direction := by
    simp only [Finset.sum_eq_multiset_sum]
    change (s.val.map ((fun a : Fin d → ℝ => ({a} : Multiset (Fin d → ℝ))) ∘
      P.direction)).sum = _
    rw [← Multiset.map_map]
    exact Multiset.sum_map_singleton _
  have h := Finset.sum_fiberwise
    (s := (Finset.univ : Finset (Fin P.degree))) (g := c)
    (f := fun j => ({P.direction j} : Multiset (Fin d → ℝ)))
  rw [Fin.sum_univ_three] at h
  simpa only [hs, splitFactor, factorMultiset] using h

/-- A coloured trinomial term is the product of its three factor evaluations. -/
theorem splitDisplacementEval_splitFactor (P : SourceMonomial d) (c : Colouring P)
    (a b x : V) :
    splitDisplacementEval ell (splitFactor P c) a b x =
      ∏ j, ell (P.direction j) (![a, b, x] (c j)) := by
  classical
  let f : Fin P.degree → ℝ := fun j => ell (P.direction j) (![a, b, x] (c j))
  calc
    splitDisplacementEval ell (splitFactor P c) a b x =
        ∏ k, ∏ j ∈ Finset.univ.filter fun j => c j = k,
          ell (P.direction j) (![a, b, x] k) := by
      rw [Fin.prod_univ_three]
      simp [splitDisplacementEval, eval_splitFactor]
    _ = ∏ k, ∏ j ∈ Finset.univ.filter fun j => c j = k, f j := by
      apply Finset.prod_congr rfl
      intro k _
      apply Finset.prod_congr rfl
      intro j hj
      change ell (P.direction j) (![a, b, x] k) =
        ell (P.direction j) (![a, b, x] (c j))
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∏ j, f j := by
      exact Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin P.degree)))
        (g := c) (f := f)
    _ = ∏ j, ell (P.direction j) (![a, b, x] (c j)) := rfl

/-- Grouping colourings by their splitting inserts exactly `N(S)`. -/
theorem sum_colourings_eq_sum_splitting {d : ℕ} (P : SourceMonomial d)
    {R : Type*} [CommSemiring R] (F : (Fin 3 → Multiset (Fin d → ℝ)) → R) :
    (∑ c : Colouring P, F (splitFactor P c)) =
      ∑ S ∈ splittingSet P, (multiplicity P S : R) * F S := by
  classical
  symm
  calc
    (∑ S ∈ splittingSet P, (multiplicity P S : R) * F S) =
        ∑ S ∈ splittingSet P,
          ∑ c ∈ Finset.univ.filter fun c : Colouring P => splitFactor P c = S, F S := by
      apply Finset.sum_congr rfl
      intro S _
      simp [multiplicity]
    _ = ∑ c : Colouring P, F (splitFactor P c) := by
      exact Finset.sum_fiberwise_of_maps_to'
        (s := (Finset.univ : Finset (Colouring P))) (t := splittingSet P)
        (g := splitFactor P)
        (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c)) F

/-- Every listed splitting is a genuine factorization of the original monomial. -/
theorem split_add_add_add_of_mem_splittingSet {d : ℕ} (P : SourceMonomial d)
    {S : Fin 3 → Multiset (Fin d → ℝ)} (hS : S ∈ splittingSet P) :
    S 0 + S 1 + S 2 = factorMultiset P := by
  classical
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hS
  exact splitFactor_add_add_add P c

/-- Listed splittings are precisely those with positive factorization multiplicity. -/
theorem multiplicity_pos_iff {d : ℕ} (P : SourceMonomial d)
    {S : Fin 3 → Multiset (Fin d → ℝ)} :
    0 < multiplicity P S ↔ S ∈ splittingSet P := by
  classical
  rw [multiplicity, Finset.card_pos, splittingSet, Finset.mem_image]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩

/-- The multiplicities account for every one of the `3 ^ degree` colourings. -/
theorem sum_multiplicity {d : ℕ} (P : SourceMonomial d) :
    ∑ S ∈ splittingSet P, multiplicity P S = 3 ^ P.degree := by
  classical
  have h := sum_colourings_eq_sum_splitting P (R := ℕ) (fun _ => 1)
  simpa using h.symm

/-- The full product-of-trinomials expansion, grouped by distinct splittings. -/
theorem orderedEval_trinomial [AddCommGroup V]
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : SourceMonomial d) (a b x : V) :
    orderedEval ell P (a + b + x) =
      ∑ S ∈ splittingSet P, (multiplicity P S : ℝ) * splitDisplacementEval ell S a b x := by
  classical
  calc
    orderedEval ell P (a + b + x) =
        ∏ j, (ell (P.direction j) a + ell (P.direction j) b + ell (P.direction j) x) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [hadd, hadd]
    _ = ∑ c : Colouring P, ∏ j, ell (P.direction j) (![a, b, x] (c j)) := by
      simpa [Fin.sum_univ_three] using
        (Fintype.prod_sum (ι := Fin P.degree) (κ := fun _ => Fin 3)
          (fun j k => ell (P.direction j) (![a, b, x] k)))
    _ = ∑ c : Colouring P, splitDisplacementEval ell (splitFactor P c) a b x := by
      apply Finset.sum_congr rfl
      intro c _
      exact (splitDisplacementEval_splitFactor ell P c a b x).symm
    _ = ∑ S ∈ splittingSet P, (multiplicity P S : ℝ) * splitDisplacementEval ell S a b x :=
      sum_colourings_eq_sum_splitting P (fun S => splitDisplacementEval ell S a b x)

/-- The displacement identity in precisely the order used in the paper. -/
theorem displacement_identity [AddCommGroup V] (z x y : V) :
    (z - y) + (y - x) + x = z := by
  abel

/-- **General restored-point monomial expansion.** The addition is commuted
before expansion so that colours `0,1,2` are respectively the attachment,
new-cluster, and bridge factors. Every ordered splitting and its exact
multiplicity is retained. -/
theorem orderedEval_displacement [AddCommGroup V]
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : SourceMonomial d) (z x y : V) :
    orderedEval ell P z =
      ∑ S ∈ splittingSet P,
        (multiplicity P S : ℝ) * splitDisplacementEval ell S x (z - y) (y - x) := by
  classical
  have hxyz : x + (z - y) + (y - x) = z := by abel
  calc
    orderedEval ell P z = orderedEval ell P (x + (z - y) + (y - x)) := by rw [hxyz]
    _ = ∑ S ∈ splittingSet P,
        (multiplicity P S : ℝ) * splitDisplacementEval ell S x (z - y) (y - x) :=
      orderedEval_trinomial ell hadd P x (z - y) (y - x)

/-- At the actual source lattice evaluation, `orderedEval` is the existing
`I527.SourceMonomial.eval`. -/
theorem orderedEval_latticeDot {d : ℕ} (P : SourceMonomial d) (x : Fin d → ℤ) :
    orderedEval (fun u x => latticeDot x u) P x = P.eval x := rfl

/-- Additivity input for the actual source lattice directions. -/
theorem latticeDot_add_input {d : ℕ} (u : Fin d → ℝ) (a b : Fin d → ℤ) :
    latticeDot (a + b) u = latticeDot a u + latticeDot b u :=
  latticeDot_add a b u

end PercLib.CriticalLRP.I528

