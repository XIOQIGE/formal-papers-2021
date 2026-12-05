module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2107_04253.StepKernel

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Wasteful Colouring Next State, Invariants, Locality, and Expectations (`arXiv:2107.04253v1`)

Formalizes the post-iteration partial coloring state (`nextColor`, `nextLists`, `nextState`),
the auxiliary conflict parameter (`tPrimeParam`, `tPrimeTotal`), deterministic preservation of
`IsPartialConflictColoring`, two-hop locality lemmas, and the expected list size and auxiliary
conflict bounds (``) for Aliaj and Molloy (`arXiv:2107.04253v1`).

## Main declarations

- **Next colouring state, invariants & locality**: `isActivated`, `tentativeColor`, `retainsColor`,
  `nextColor`, `nextLists`, `nextState`, `tPrimeParam`, `tPrimeTotal`, `nextColor_eq_none_iff`,
  `card_nextLists_eq_card_filter`, `tPrimeParam_eq_card_filter`, `nextLists_congr`,
  `tPrimeTotal_congr`, `isPartialConflictColoring_nextState`, `nextLists_subset_lists`,
  `tParam_nextState_le_tPrimeParam`, `tTotal_nextState_le_tPrimeTotal`.
- **Expectation bounds**: `integral_card_nextLists`, `integral_tPrimeTotal_le`.

## Source correspondence

- `arXiv:2107.04253v1`, Wasteful Colouring Procedure & invariants (``,
  ``): `isActivated`, `tentativeColor`, `retainsColor`, `nextColor`,
  `nextLists`, `nextState`, `tPrimeParam`, `tPrimeTotal`, `isPartialConflictColoring_nextState`,
  `tTotal_nextState_le_tPrimeTotal`.
- `arXiv:2107.04253v1`, ``, ``, ``,
  ``: `integral_card_nextLists`, `integral_tPrimeTotal_le`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory
open scoped Graph ENNReal

/-! ### 1. Next Coloring State, Auxiliary Parameter `tPrime`, Invariants, and Locality -/

section NextStateAndTPrime

variable {α β : Type*} {G : Graph α β}

private lemma log_nat_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

/-- Activation indicator `(ω (.inl u)).1 = true` at vertex `u`. -/
@[expose] def isActivated {V : Type*} {m : ℕ}
    (ω : ∀ idx : TrialIdx V m, TrialCoord m idx) (u : V) : Prop :=
  (ω (.inl u)).1 = true

lemma isActivated_def {V : Type*} {m : ℕ} (ω : ∀ idx : TrialIdx V m, TrialCoord m idx) (u : V) :
    isActivated ω u = ((ω (.inl u)).1 = true) := rfl

@[simp, grind =]
theorem isActivated_iff {V : Type*} {m : ℕ} {ω : ∀ idx : TrialIdx V m, TrialCoord m idx} {u : V} :
    isActivated ω u ↔ (ω (.inl u)).1 = true := .rfl

/-- Locality of `isActivated` at `.inl u`. -/
theorem isActivated_congr {V : Type*} {m : ℕ} {ω₁ ω₂ : ∀ idx : TrialIdx V m, TrialCoord m idx}
    {u : V} (h : ω₁ (.inl u) = ω₂ (.inl u)) :
    isActivated ω₁ u ↔ isActivated ω₂ u := by
  simp [isActivated_iff, h]

/-- Tentative color `slotColor ε Δ i S u (ω (.inl u)).2` sampled for vertex `u`. -/
@[expose] def tentativeColor {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    (ω : ∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) (u : V) : ℕ :=
  slotColor ε Δ i S u (ω (.inl u)).2

lemma tentativeColor_def {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    (ω : ∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) (u : V) :
    tentativeColor ε Δ i S ω u = slotColor ε Δ i S u (ω (.inl u)).2 := rfl

/-- `tentativeColor` belongs to `truncLists` when `u` is uncolored with sufficient list size. -/
theorem tentativeColor_mem_truncLists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    (ω : ∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {u : V} (hu : S.color u = none) (hcard : truncSize ε Δ i ≤ (S.lists u).card) :
    tentativeColor ε Δ i S ω u ∈ truncLists ε Δ i S u :=
  slotColor_mem_truncLists ε Δ i S hu hcard _

/-- `tentativeColor` belongs to `S.lists u` when `u` is uncolored with sufficient list size. -/
theorem tentativeColor_mem_lists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    (ω : ∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {u : V} (hu : S.color u = none) (hcard : truncSize ε Δ i ≤ (S.lists u).card) :
    tentativeColor ε Δ i S ω u ∈ S.lists u :=
  slotColor_mem_lists ε Δ i S hu hcard _

/-- Locality of `tentativeColor` at `.inl u`. -/
theorem tentativeColor_congr {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    {ω₁ ω₂ : ∀ idx : TrialIdx V (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {u : V} (h : ω₁ (.inl u) = ω₂ (.inl u)) :
    tentativeColor ε Δ i S ω₁ u = tentativeColor ε Δ i S ω₂ u := by
  rw [tentativeColor_def, tentativeColor_def, h]

/-- Predicate that an uncolored vertex `u` activates and retains its tentative color without
conflicting with any activated uncolored neighbor. -/
@[expose] def retainsColor [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) : Prop :=
  S.color u = none ∧ isActivated ω u ∧
    ∀ w ∈ uncolNeighbors G S u,
      ¬ (isActivated ω w ∧
        hasConstraint o τ u w (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω w))

lemma retainsColor_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (u : V(G)) :
    retainsColor ε Δ i S o τ ω u =
      (S.color u = none ∧ isActivated ω u ∧
        ∀ w ∈ uncolNeighbors G S u,
          ¬ (isActivated ω w ∧
            hasConstraint o τ u w (tentativeColor ε Δ i S ω u)
              (tentativeColor ε Δ i S ω w))) := rfl

@[simp, grind =]
theorem retainsColor_iff [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {S : PartialListColoring V(G)}
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx} {u : V(G)} :
    retainsColor ε Δ i S o τ ω u ↔
      S.color u = none ∧ isActivated ω u ∧
        ∀ w ∈ uncolNeighbors G S u,
          ¬ (isActivated ω w ∧
            hasConstraint o τ u w (tentativeColor ε Δ i S ω u)
              (tentativeColor ε Δ i S ω w)) := .rfl

/-- Locality of `retainsColor` on `.inl u` and `.inl w` for `w ∈ uncolNeighbors G S u`. -/
theorem retainsColor_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    {ω₁ ω₂ : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {u : V(G)} (hu : ω₁ (.inl u) = ω₂ (.inl u))
    (hw : ∀ w ∈ uncolNeighbors G S u, ω₁ (.inl w) = ω₂ (.inl w)) :
    retainsColor ε Δ i S o τ ω₁ u ↔ retainsColor ε Δ i S o τ ω₂ u := by
  simp only [retainsColor_iff, isActivated_congr hu, tentativeColor_congr ε Δ i S hu]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun w hwm ↦ ?_
  rw [isActivated_congr (hw w hwm), tentativeColor_congr ε Δ i S (hw w hwm)]

/-- Updated vertex coloring after step 5 of iteration `i + 1`. -/
@[expose] def nextColor [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) : Option ℕ :=
  if S.color v ≠ none then S.color v
  else @ite _ (retainsColor ε Δ i S o τ ω v) (Classical.propDecidable _)
    (some (tentativeColor ε Δ i S ω v)) none

lemma nextColor_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) :
    nextColor ε Δ i S o τ ω v =
      if S.color v ≠ none then S.color v
      else @ite _ (retainsColor ε Δ i S o τ ω v) (Classical.propDecidable _)
        (some (tentativeColor ε Δ i S ω v)) none := rfl

@[simp, grind =]
theorem nextColor_of_color_ne_none [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {v : V(G)} (hv : S.color v ≠ none) :
    nextColor ε Δ i S o τ ω v = S.color v := by
  simp [nextColor_def, hv]

/-- If `nextColor` is `none`, then `v` was already uncolored in `S`. -/
theorem color_eq_none_of_nextColor_eq_none [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx} {v : V(G)}
    (h : nextColor ε Δ i S o τ ω v = none) :
    S.color v = none := by
  by_contra hne
  rw [nextColor_of_color_ne_none ε Δ i S o τ ω hne] at h
  exact hne h

/-- Characterization of `nextColor ε Δ i S o τ ω v = some c`. -/
theorem nextColor_eq_some_iff [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v : V(G)} {c : ℕ} :
    nextColor ε Δ i S o τ ω v = some c ↔
      S.color v = some c ∨ (retainsColor ε Δ i S o τ ω v ∧ tentativeColor ε Δ i S ω v = c) := by
  classical
  rw [nextColor_def]
  by_cases hv : S.color v = none
  · simp [hv]
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, retainsColor_iff, false_and, or_false]

/-- Characterization of when an uncolored vertex `u` remains uncolored after the step. -/
theorem nextColor_eq_none_iff [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {u : V(G)} (hu : S.color u = none) :
    nextColor ε Δ i S o τ ω u = none ↔
      ¬ isActivated ω u ∨
        ∃ w ∈ uncolNeighbors G S u,
          isActivated ω w ∧
            hasConstraint o τ u w (tentativeColor ε Δ i S ω u) (tentativeColor ε Δ i S ω w) := by
  classical
  rw [nextColor_def]
  simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte, ite_eq_right_iff, reduceCtorEq, imp_false,
    retainsColor_iff, true_and]
  push Not
  tauto

/-- Locality of `nextColor` on `.inl u` and `.inl w` for `w ∈ uncolNeighbors G S u`. -/
theorem nextColor_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    {ω₁ ω₂ : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {u : V(G)} (hu : ω₁ (.inl u) = ω₂ (.inl u))
    (hw : ∀ w ∈ uncolNeighbors G S u, ω₁ (.inl w) = ω₂ (.inl w)) :
    nextColor ε Δ i S o τ ω₁ u = nextColor ε Δ i S o τ ω₂ u := by
  classical
  simp only [nextColor_def, retainsColor_congr ε Δ i S o τ hu hw]
  split_ifs with h1 h2
  · rfl
  · exact congrArg some (tentativeColor_congr ε Δ i S hu)
  · rfl

/-- Updated candidate color list at `v` after conflict removals and equalizing coin flips. -/
@[expose] def nextLists [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) : Finset ℕ :=
  if S.color v ≠ none then S.lists v
  else if truncSize ε Δ i ≤ (S.lists v).card then
    (@Finset.filter (Fin (truncSize ε Δ i))
      (fun k ↦ ω (.inr (v, k)) = true ∧
        ∀ w ∈ uncolNeighbors G S v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).image (slotColor ε Δ i S v)
  else ∅

lemma nextLists_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) :
    nextLists ε Δ i S o τ ω v =
      if S.color v ≠ none then S.lists v
      else if truncSize ε Δ i ≤ (S.lists v).card then
        (@Finset.filter (Fin (truncSize ε Δ i))
          (fun k ↦ ω (.inr (v, k)) = true ∧
            ∀ w ∈ uncolNeighbors G S v,
              ¬ (isActivated ω w ∧
                hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w)))
          (fun _ ↦ Classical.propDecidable _) Finset.univ).image (slotColor ε Δ i S v)
      else ∅ := rfl

@[simp, grind =]
theorem nextLists_of_color_ne_none [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {v : V(G)} (hv : S.color v ≠ none) :
    nextLists ε Δ i S o τ ω v = S.lists v := by
  simp [nextLists_def, hv]

/-- `nextLists` is always a subset of `truncLists`. -/
theorem nextLists_subset_truncLists [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) :
    nextLists ε Δ i S o τ ω v ⊆ truncLists ε Δ i S v := by
  rw [nextLists_def]
  split_ifs with hv hcard
  · rw [truncLists_of_color_ne_none ε Δ i S hv]
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    exact slotColor_mem_truncLists ε Δ i S (not_not.mp hv) hcard k
  · exact Finset.empty_subset _

/-- `nextLists` is always a subset of `S.lists`. -/
theorem nextLists_subset_lists [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) :
    nextLists ε Δ i S o τ ω v ⊆ S.lists v :=
  (nextLists_subset_truncLists ε Δ i S o τ ω v).trans (truncLists_subset ε Δ i S v)

/-- Cardinality of `nextLists` never exceeds `(S.lists v).card`. -/
theorem card_nextLists_le [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) :
    (nextLists ε Δ i S o τ ω v).card ≤ (S.lists v).card :=
  Finset.card_le_card (nextLists_subset_lists ε Δ i S o τ ω v)

/-- Membership in `nextLists` for an uncolored vertex with `truncSize ε Δ i ≤ (S.lists v).card`. -/
theorem mem_nextLists_iff [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v : V(G)} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card) {c : ℕ} :
    c ∈ nextLists ε Δ i S o τ ω v ↔
      ∃ k : Fin (truncSize ε Δ i), slotColor ε Δ i S v k = c ∧
        ω (.inr (v, k)) = true ∧
        ∀ w ∈ uncolNeighbors G S v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w)) := by
  classical
  rw [nextLists_def]
  simp [hv, hcard, Finset.mem_image, Finset.mem_filter, and_comm, and_left_comm]

/-- Exact filter-cardinality formula for `(nextLists ε Δ i S o τ ω v).card` when `v` is uncolored
and `truncSize ε Δ i ≤ (S.lists v).card`. -/
theorem card_nextLists_eq_card_filter [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {v : V(G)} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card)
    [DecidablePred fun k : Fin (truncSize ε Δ i) ↦
      ω (.inr (v, k)) = true ∧
        ∀ w ∈ uncolNeighbors G S v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w))] :
    (nextLists ε Δ i S o τ ω v).card =
      ((Finset.univ : Finset (Fin (truncSize ε Δ i))).filter fun k ↦
        ω (.inr (v, k)) = true ∧
          ∀ w ∈ uncolNeighbors G S v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ v w (slotColor ε Δ i S v k)
                (tentativeColor ε Δ i S ω w))).card := by
  rw [nextLists_def]
  simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte, hcard,
    Finset.card_image_of_injective _ (slotColor_injective ε Δ i S hv hcard)]
  congr 1; ext k; simp

/-- Locality of `nextLists` on `.inl u` (`u ∈ uncolNeighbors G S v`) and `.inr (v, k)`. -/
theorem nextLists_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    {ω₁ ω₂ : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v : V(G)} (hu : ∀ u ∈ uncolNeighbors G S v, ω₁ (.inl u) = ω₂ (.inl u))
    (hk : ∀ k : Fin (truncSize ε Δ i), ω₁ (.inr (v, k)) = ω₂ (.inr (v, k))) :
    nextLists ε Δ i S o τ ω₁ v = nextLists ε Δ i S o τ ω₂ v := by
  rw [nextLists_def, nextLists_def]
  split_ifs with hv hcard
  · rfl
  · congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk k]
    refine and_congr_right fun _ ↦ forall₂_congr fun w hwm ↦ ?_
    rw [isActivated_congr (hu w hwm), tentativeColor_congr ε Δ i S (hu w hwm)]
  · rfl

/-- Bundled partial coloring state after one iteration of the Wasteful Colouring Procedure. -/
@[expose] def nextState [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    PartialListColoring V(G) where
  color := nextColor ε Δ i S o τ ω
  lists := nextLists ε Δ i S o τ ω

lemma nextState_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    nextState ε Δ i S o τ ω = ⟨nextColor ε Δ i S o τ ω, nextLists ε Δ i S o τ ω⟩ := rfl

@[simp, grind =]
theorem nextState_color [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) (v : V(G)) :
    (nextState ε Δ i S o τ ω).color v = nextColor ε Δ i S o τ ω v := rfl

@[simp, grind =]
theorem nextState_lists [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) (v : V(G)) :
    (nextState ε Δ i S o τ ω).lists v = nextLists ε Δ i S o τ ω v := rfl

/-- Deterministic preservation of `IsPartialConflictColoring` by `nextState` for every outcome
`ω`. -/
theorem isPartialConflictColoring_nextState [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} {Linit : V(G) → Finset ℕ}
    {S : PartialListColoring V(G)} (hS : IsPartialConflictColoring o τ Linit S)
    (hcard : ∀ v : V(G), S.color v = none → truncSize ε Δ i ≤ (S.lists v).card)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :
    IsPartialConflictColoring o τ Linit (nextState ε Δ i S o τ ω) := by
  rw [isPartialConflictColoring_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v c hc
    rcases nextColor_eq_some_iff.mp hc with hcol | ⟨hret, rfl⟩
    · exact hS.mem_of_color_eq_some hcol
    · exact hS.lists_subset_of_color_eq_none hret.1
        (tentativeColor_mem_lists ε Δ i S ω hret.1 (hcard v hret.1))
  · intro v hv
    have hvS := color_eq_none_of_nextColor_eq_none hv
    exact (nextLists_subset_lists ε Δ i S o τ ω v).trans (hS.lists_subset_of_color_eq_none hvS)
  · intro e c₁ c₂ h₁ h₂ hτ
    rcases nextColor_eq_some_iff.mp h₁ with hc₁ | ⟨hr₁, rfl⟩ <;>
      rcases nextColor_eq_some_iff.mp h₂ with hc₂ | ⟨hr₂, rfl⟩
    · exact hS.ne_of_color_some_some e hc₁ hc₂ hτ
    · exact hS.ne_of_color_some_none e hc₁ hr₂.1
        (tentativeColor_mem_lists ε Δ i S ω hr₂.1 (hcard _ hr₂.1)) hτ
    · exact hS.ne_of_color_none_some e hr₁.1 hc₂
        (tentativeColor_mem_lists ε Δ i S ω hr₁.1 (hcard _ hr₁.1)) hτ
    · have hw : o.head e ∈ uncolNeighbors G S (o.tail e) :=
        mem_uncolNeighbors.mpr ⟨(o.isLink e).adj, hr₂.1⟩
      exact hr₁.2.2 (o.head e) hw ⟨hr₂.2.1, ⟨e, .inl ⟨rfl, rfl, hτ⟩⟩⟩
  · intro e c₁ c₂ h₁ h₂ hc₂ hτ
    have hu₂ := color_eq_none_of_nextColor_eq_none h₂
    have hc₂L := nextLists_subset_lists ε Δ i S o τ ω (o.head e) hc₂
    rcases nextColor_eq_some_iff.mp h₁ with hc₁ | ⟨hr₁, rfl⟩
    · exact hS.ne_of_color_some_none e hc₁ hu₂ hc₂L hτ
    · obtain ⟨k, rfl, _, hk⟩ := (mem_nextLists_iff hu₂ (hcard _ hu₂)).mp hc₂
      have hw : o.tail e ∈ uncolNeighbors G S (o.head e) :=
        mem_uncolNeighbors.mpr ⟨(o.isLink e).symm.adj, hr₁.1⟩
      exact hk (o.tail e) hw ⟨hr₁.2.1, ⟨e, .inr ⟨rfl, rfl, hτ⟩⟩⟩
  · intro e c₁ c₂ h₁ h₂ hc₁ hτ
    have hu₁ := color_eq_none_of_nextColor_eq_none h₁
    have hc₁L := nextLists_subset_lists ε Δ i S o τ ω (o.tail e) hc₁
    rcases nextColor_eq_some_iff.mp h₂ with hc₂ | ⟨hr₂, rfl⟩
    · exact hS.ne_of_color_none_some e hu₁ hc₂ hc₁L hτ
    · obtain ⟨k, rfl, _, hk⟩ := (mem_nextLists_iff hu₁ (hcard _ hu₁)).mp hc₁
      have hw : o.head e ∈ uncolNeighbors G S (o.tail e) :=
        mem_uncolNeighbors.mpr ⟨(o.isLink e).adj, hr₂.1⟩
      exact hk (o.head e) hw ⟨hr₂.2.1, ⟨e, .inl ⟨rfl, rfl, hτ⟩⟩⟩

/-- Auxiliary pair-conflict count $t'_{i+1}(v, u, c)$ ignoring color removals at $u$ caused by
$v$. -/
@[expose] def tPrimeParam [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v u : V(G)) (c : ℕ) : ℕ :=
  @ite ℕ (u ∈ uncolNeighbors G S v) (Classical.propDecidable _)
    (@Finset.filter (Fin (truncSize ε Δ i))
      (fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
        nextColor ε Δ i S o τ ω u = none ∧
        ω (.inr (u, k')) = true ∧
        ∀ w ∈ @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w)))
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card
    0

lemma tPrimeParam_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v u : V(G)) (c : ℕ) :
    tPrimeParam ε Δ i S o τ ω v u c =
      @ite ℕ (u ∈ uncolNeighbors G S v) (Classical.propDecidable _)
        (@Finset.filter (Fin (truncSize ε Δ i))
          (fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
            nextColor ε Δ i S o τ ω u = none ∧
            ω (.inr (u, k')) = true ∧
            ∀ w ∈ @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v,
              ¬ (isActivated ω w ∧
                hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w)))
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card
        0 := rfl

/-- `tPrimeParam` vanishes when `u ∉ uncolNeighbors G S v`. -/
theorem tPrimeParam_eq_zero_of_not_mem [Finite V(G)] {ε : ℝ} {Δ i : ℕ}
    {S : PartialListColoring V(G)} {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v u : V(G)} (hu : u ∉ uncolNeighbors G S v) (c : ℕ) :
    tPrimeParam ε Δ i S o τ ω v u c = 0 := by
  classical rw [tPrimeParam_def]; simp [hu]

/-- Explicit filter-cardinality formula for `tPrimeParam` when `u ∈ uncolNeighbors G S v`. -/
theorem tPrimeParam_eq_card_filter [Finite V(G)] [DecidableEq V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    {v u : V(G)} (hu : u ∈ uncolNeighbors G S v) (c : ℕ)
    [DecidablePred fun k' : Fin (truncSize ε Δ i) ↦
      hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
        nextColor ε Δ i S o τ ω u = none ∧
        ω (.inr (u, k')) = true ∧
        ∀ w ∈ (uncolNeighbors G S u).erase v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w))] :
    tPrimeParam ε Δ i S o τ ω v u c =
      ((Finset.univ : Finset (Fin (truncSize ε Δ i))).filter fun k' ↦
        hasConstraint o τ v u c (slotColor ε Δ i S u k') ∧
          nextColor ε Δ i S o τ ω u = none ∧
          ω (.inr (u, k')) = true ∧
          ∀ w ∈ (uncolNeighbors G S u).erase v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ u w (slotColor ε Δ i S u k')
                (tentativeColor ε Δ i S ω w))).card := by
  simp only [tPrimeParam_def, hu, ↓reduceIte]
  congr 1; ext k'; simp

/-- Auxiliary total conflict count $t'_{i+1}(v, c) = \sum_{u \in N(v)} t'_{i+1}(v, u, c)$. -/
@[expose] def tPrimeTotal [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) (c : ℕ) : ℕ :=
  ∑ u ∈ neighborFinset G v, tPrimeParam ε Δ i S o τ ω v u c

lemma tPrimeTotal_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) (c : ℕ) :
    tPrimeTotal ε Δ i S o τ ω v c =
      ∑ u ∈ neighborFinset G v, tPrimeParam ε Δ i S o τ ω v u c := rfl

/-- `tPrimeTotal` equals the sum of `tPrimeParam` over `uncolNeighbors G S v`. -/
theorem tPrimeTotal_eq_sum_uncolNeighbors [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) (c : ℕ) :
    tPrimeTotal ε Δ i S o τ ω v c =
      ∑ u ∈ uncolNeighbors G S v, tPrimeParam ε Δ i S o τ ω v u c := by
  rw [tPrimeTotal_def, ← Finset.sum_subset (uncolNeighbors_subset_neighborFinset S v)]
  intro u _ hn
  exact tPrimeParam_eq_zero_of_not_mem hn c

/-- Pointwise bound `tParam (nextState ...) ≤ tPrimeParam` for every outcome `ω`. -/
theorem tParam_nextState_le_tPrimeParam [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v u : V(G)) (c : ℕ) :
    tParam (nextState ε Δ i S o τ ω) o τ v u c ≤ tPrimeParam ε Δ i S o τ ω v u c := by
  classical
  by_cases h : G.Adj v.1 u.1 ∧ nextColor ε Δ i S o τ ω u = none
  · obtain ⟨hadj, hnu⟩ := h
    have huS := color_eq_none_of_nextColor_eq_none hnu
    have hu_mem : u ∈ uncolNeighbors G S v := mem_uncolNeighbors.mpr ⟨hadj, huS⟩
    rw [tParam_eq_card_filter (nextState ε Δ i S o τ ω) o τ v u c hadj hnu, nextState_lists,
      tPrimeParam_eq_card_filter ε Δ i S o τ ω hu_mem c, nextLists_def]
    simp only [huS, ne_eq, not_true_eq_false, ↓reduceIte]
    split_ifs with hcard
    · rw [Finset.filter_image]
      refine Finset.card_image_le.trans (Finset.card_le_card fun k' hk' ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact ⟨hk'.2, hnu, hk'.1.1, fun w hw ↦ hk'.1.2 w (Finset.mem_of_mem_erase hw)⟩
    · simp
  · rw [tParam_eq_zero_of_not h]; exact Nat.zero_le _

/-- Pointwise bound `tTotal (nextState ...) ≤ tPrimeTotal` for every outcome `ω`. -/
theorem tTotal_nextState_le_tPrimeTotal [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx)
    (v : V(G)) (c : ℕ) :
    tTotal (nextState ε Δ i S o τ ω) o τ v c ≤ tPrimeTotal ε Δ i S o τ ω v c := by
  rw [tTotal_def, tPrimeTotal_def]
  exact Finset.sum_le_sum fun u _ ↦ tParam_nextState_le_tPrimeParam ε Δ i S o τ ω v u c

/-- Locality of `tPrimeParam` on `.inl u`, `.inr (u, k)`, and `.inl w` for
`w ∈ uncolNeighbors G S u`. -/
theorem tPrimeParam_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    {ω₁ ω₂ : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v u : V(G)} {c : ℕ}
    (hu_inl : u ∈ uncolNeighbors G S v → ω₁ (.inl u) = ω₂ (.inl u))
    (hu_inr : u ∈ uncolNeighbors G S v →
      ∀ k : Fin (truncSize ε Δ i), ω₁ (.inr (u, k)) = ω₂ (.inr (u, k)))
    (hw_inl : u ∈ uncolNeighbors G S v →
      ∀ w ∈ uncolNeighbors G S u, ω₁ (.inl w) = ω₂ (.inl w)) :
    tPrimeParam ε Δ i S o τ ω₁ v u c = tPrimeParam ε Δ i S o τ ω₂ v u c := by
  classical
  by_cases hu : u ∈ uncolNeighbors G S v
  · rw [tPrimeParam_eq_card_filter ε Δ i S o τ ω₁ hu c,
      tPrimeParam_eq_card_filter ε Δ i S o τ ω₂ hu c]
    congr 1; ext k'
    have hnc := nextColor_congr ε Δ i S o τ (hu_inl hu) (hw_inl hu)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnc, hu_inr hu k']
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun w hwm ↦ ?_
    have hw := hw_inl hu w (Finset.mem_of_mem_erase hwm)
    rw [isActivated_congr hw, tentativeColor_congr ε Δ i S hw]
  · simp [tPrimeParam_eq_zero_of_not_mem hu]

/-- Two-ball locality of `tPrimeTotal`: depends only on `.inl u`, `.inr (u, k)`, and `.inl w`
for `u ∈ uncolNeighbors G S v` and `w ∈ uncolNeighbors G S u`. -/
theorem tPrimeTotal_congr [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    {ω₁ ω₂ : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx}
    {v : V(G)} {c : ℕ}
    (hu_inl : ∀ u ∈ uncolNeighbors G S v, ω₁ (.inl u) = ω₂ (.inl u))
    (hu_inr : ∀ u ∈ uncolNeighbors G S v,
      ∀ k : Fin (truncSize ε Δ i), ω₁ (.inr (u, k)) = ω₂ (.inr (u, k)))
    (hw_inl : ∀ u ∈ uncolNeighbors G S v,
      ∀ w ∈ uncolNeighbors G S u, ω₁ (.inl w) = ω₂ (.inl w)) :
    tPrimeTotal ε Δ i S o τ ω₁ v c = tPrimeTotal ε Δ i S o τ ω₂ v c := by
  rw [tPrimeTotal_eq_sum_uncolNeighbors, tPrimeTotal_eq_sum_uncolNeighbors]
  exact Finset.sum_congr rfl fun u hu ↦
    tPrimeParam_congr ε Δ i S o τ (fun _ ↦ hu_inl u hu) (fun _ ↦ hu_inr u hu)
      (fun _ ↦ hw_inl u hu)

end NextStateAndTPrime

/-! ### 2. Expected List Size and Expected `tPrimeTotal` Bounds -/

section ExpectationBounds

variable {α β : Type*} {G : Graph α β}

private lemma integral_card_filter_eq_sum_measureReal {Ω ι : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (P : ι → Ω → Prop) [∀ a ω, Decidable (P a ω)] :
    (∫ ω, (((s.filter fun a ↦ P a ω).card : ℝ)) ∂μ) =
      ∑ a ∈ s, μ.real {ω | P a ω} := by
  have hfun : (fun ω : Ω ↦ (((s.filter fun a ↦ P a ω).card : ℝ))) =
      fun ω ↦ ∑ a ∈ s, ({ω' : Ω | P a ω'}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    simp [Finset.sum_boole, Set.indicator_apply]
  rw [hfun, MeasureTheory.integral_finsetSum _ fun a _ ↦
    (integrable_const (1 : ℝ)).indicator .of_discrete]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one]

/-- Expected list size after one iteration equals `LSeq ε Δ i * keepSeq ε Δ i` at every uncolored
vertex `v`. -/
theorem integral_card_nextLists [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) :
    ∫ ω, (((nextState ε Δ i S o τ ω).lists v).card : ℝ) ∂(stepMeasure ε Δ i S o τ) =
      LSeq ε Δ i * keepSeq ε Δ i := by
  classical
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hcard := truncSize_le_card_lists_of_propertyP hP hLpos hv
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  have hpoint : ∀ ω, (((nextState ε Δ i S o τ ω).lists v).card : ℝ) =
      (((Finset.univ : Finset (Fin (truncSize ε Δ i))).filter fun k ↦
        ω (.inr (v, k)) = true ∧
          ∀ w ∈ uncolNeighbors G S v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ v w (slotColor ε Δ i S v k)
                (tentativeColor ε Δ i S ω w))).card : ℝ) :=
    fun ω ↦ by exact_mod_cast card_nextLists_eq_card_filter ε Δ i S o τ ω hv hcard
  simp_rw [hpoint]
  rw [integral_card_filter_eq_sum_measureReal]
  have hslot : ∀ k : Fin (truncSize ε Δ i),
      (stepMeasure ε Δ i S o τ).real {ω | ω (.inr (v, k)) = true ∧
        ∀ w ∈ uncolNeighbors G S v,
          ¬ (isActivated ω w ∧
            hasConstraint o τ v w (slotColor ε Δ i S v k) (tentativeColor ε Δ i S ω w))} =
      (LSeq ε Δ i / (truncSize ε Δ i : ℝ)) * keepSeq ε Δ i := by
    intro k
    set c := slotColor ε Δ i S v k
    let J : Finset (TrialIdx V(G) (truncSize ε Δ i)) :=
      insert (.inr (v, k)) ((uncolNeighbors G S v).image Sum.inl)
    let A : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), Set (TrialCoord (truncSize ε Δ i) idx) :=
      fun idx ↦ match idx with
      | .inl w => {x | ¬ (x.1 = true ∧ hasConstraint o τ v w c (slotColor ε Δ i S w x.2))}
      | .inr _ => {true}
    have hset : {ω : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx |
        ω (.inr (v, k)) = true ∧
          ∀ w ∈ uncolNeighbors G S v,
            ¬ (isActivated ω w ∧ hasConstraint o τ v w c (tentativeColor ε Δ i S ω w))} =
        (J : Set _).pi A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, J, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨hcoin, hw⟩ idx hidx
        rcases hidx with rfl | ⟨w, hwm, rfl⟩
        · exact hcoin
        · simpa [A, isActivated_iff, tentativeColor_def] using hw w hwm
      · intro hpi
        refine ⟨hpi (.inr (v, k)) (.inl rfl), fun w hwm ↦ ?_⟩
        simpa [A, isActivated_iff, tentativeColor_def] using hpi (.inl w) (.inr ⟨w, hwm, rfl⟩)
    have hnot_mem : (.inr (v, k) : TrialIdx V(G) (truncSize ε Δ i)) ∉
        (uncolNeighbors G S v).image Sum.inl := by simp
    rw [hset, stepMeasure_real_pi_finset, Finset.prod_insert hnot_mem,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    have heq_inr : (stepCoordMeasure ε Δ i S o τ (.inr (v, k))).real (A (.inr (v, k))) =
        eqKeepProb ε Δ i S o τ v c := stepCoordMeasure_inr_real_singleton_true ε Δ i S o τ v k
    have heq_prod : ∏ w ∈ uncolNeighbors G S v,
          (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A (.inl w)) =
        survProb ε Δ i S o τ v c := by
      rw [survProb_def]
      refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwu := mem_uncolNeighbors.mp hw
      have hcw := truncSize_le_card_lists_of_propertyP hP hLpos hwu.2
      dsimp [A]
      rw [stepCoordMeasure_inl_real_not_fst_true_and ε Δ i S o τ w
        (fun s ↦ hasConstraint o τ v w c (slotColor ε Δ i S w s)),
        ← tParam_truncState_eq_card_filter ε Δ i S o τ v w c hwu.1 hwu.2 hcw]
    rw [heq_inr, heq_prod, mul_comm,
      survProb_mul_eqKeepProb hε hΔ hD hP hL hv (slotColor_mem_lists ε Δ i S hv hcard k)]
  simp_rw [hslot]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm0 : (truncSize ε Δ i : ℝ) ≠ 0 := by exact_mod_cast (truncSize_pos ε Δ i).ne'
  field_simp [hm0]

private lemma prob_tPrime_slot_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) {v u : V(G)} (hv : S.color v = none)
    (hu : u ∈ uncolNeighbors G S v) (k' : Fin (truncSize ε Δ i)) :
    (stepMeasure ε Δ i S o τ).real {ω |
      nextColor ε Δ i S o τ ω u = none ∧
      ω (.inr (u, k')) = true ∧
      ∀ w ∈ @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v,
        ¬ (isActivated ω w ∧
          hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w))} ≤
      (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
        LSeq ε Δ i ^ (-1 / 3 : ℝ) := by
  classical
  let m := truncSize ε Δ i
  let μ := stepMeasure ε Δ i S o τ
  let _ : Fintype (TrialIdx V(G) m) := Fintype.ofFinite _
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast truncSize_pos ε Δ i
  have hm_ge := LSeq_le_truncSize ε Δ i
  obtain ⟨hadj_vu, hu_col⟩ := mem_uncolNeighbors.mp hu
  have hadj_uv : G.Adj u.1 v.1 := (G.adj_comm v.1 u.1).1 hadj_vu
  have hv_mem_u : v ∈ uncolNeighbors G S u := mem_uncolNeighbors.mpr ⟨hadj_uv, hv⟩
  have huv_ne : u ≠ v := fun heq ↦ G.not_adj_self u.1 (heq ▸ hadj_uv)
  have hu_not_mem : u ∉ uncolNeighbors G S u :=
    fun h ↦ not_mem_neighborFinset_self u (uncolNeighbors_subset_neighborFinset S u h)
  have hcu := truncSize_le_card_lists_of_propertyP hP hLpos hu_col
  set c' := slotColor ε Δ i S u k'
  have hc'_mem := slotColor_mem_lists ε Δ i S hu_col hcu k'
  set W := (uncolNeighbors G S u).erase v
  have hu_not_W : u ∉ W := fun h ↦ hu_not_mem (Finset.mem_of_mem_erase h)
  have hv_not_W : v ∉ W := Finset.notMem_erase v _
  -- Common single-neighbor survival bound & Case-1 product bound
  let dFactor : V(G) → ℕ → ℝ := fun w γ ↦
    1 - pAct ε Δ * (tParam (truncState ε Δ i S) o τ u w γ : ℝ) / (m : ℝ)
  have hd_eq : ∀ w ∈ uncolNeighbors G S u, ∀ γ : ℕ,
      (stepCoordMeasure ε Δ i S o τ (.inl w)).real
        {x | ¬ (x.1 = true ∧ hasConstraint o τ u w γ (slotColor ε Δ i S w x.2))} =
      dFactor w γ := by
    intro w hw γ
    obtain ⟨hadj_uw, hw_col⟩ := mem_uncolNeighbors.mp hw
    have hcw := truncSize_le_card_lists_of_propertyP hP hLpos hw_col
    rw [stepCoordMeasure_inl_real_not_fst_true_and ε Δ i S o τ w
      (fun s ↦ hasConstraint o τ u w γ (slotColor ε Δ i S w s)),
      ← tParam_truncState_eq_card_filter ε Δ i S o τ u w γ hadj_uw hw_col hcw]
  have hqv_le : pAct ε Δ * (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ) ≤
      LSeq ε Δ i ^ (-1 / 2 : ℝ) := by
    rw [pAct_eq_of_deltaThreshold_lt hε hΔ]
    have hK0 : 0 ≤ constK ε / Real.log (Δ : ℝ) :=
      div_nonneg (constK_pos hε).le (log_nat_pos h2).le
    have ht_le : (tParam (truncState ε Δ i S) o τ u v c' : ℝ) ≤ (tParam S o τ u v c' : ℝ) := by
      exact_mod_cast tParam_truncState_le ε Δ i S o τ u v c'
    have hdiv : (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ) ≤
        (tParam S o τ u v c' : ℝ) / LSeq ε Δ i :=
      div_le_div₀ (Nat.cast_nonneg _) ht_le hLpos hm_ge
    have htL := tParam_le_rpow_half_sub_beta hε h2 hD S u v c' hL
    have hy := (keepClaim_and_inv_bounds hε hΔ hL (Nat.cast_nonneg _) htL).2.1
    have hmul : (constK ε / Real.log (Δ : ℝ)) *
        ((tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ)) ≤
        (constK ε / Real.log (Δ : ℝ)) * ((tParam S o τ u v c' : ℝ) / LSeq ε Δ i) :=
      mul_le_mul_of_nonneg_left hdiv hK0
    calc constK ε / Real.log (Δ : ℝ) * (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ)
        = (constK ε / Real.log (Δ : ℝ)) *
            ((tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ)) := by ring
      _ ≤ LSeq ε Δ i ^ (-1 / 2 : ℝ) := hmul.trans hy
  have hprod_W_le : eqKeepProb ε Δ i S o τ u c' * (∏ w ∈ W, dFactor w c') ≤
      keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ) := by
    have hsurv_split : survProb ε Δ i S o τ u c' =
        dFactor v c' * ∏ w ∈ W, dFactor w c' := by
      rw [survProb_def, ← Finset.mul_prod_erase _ _ hv_mem_u]
    have hmul_eq := survProb_mul_eqKeepProb hε hΔ hD hP hL hu_col hc'_mem
    rw [hsurv_split] at hmul_eq
    set eP := eqKeepProb ε Δ i S o τ u c'
    set PW := ∏ w ∈ W, dFactor w c'
    set qv := pAct ε Δ * (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ)
    have hPW_nn : 0 ≤ PW := Finset.prod_nonneg fun w hw ↦ by
      rw [← hd_eq w (Finset.mem_of_mem_erase hw) c']
      exact ENNReal.toReal_nonneg
    have hPW_le1 : PW ≤ 1 := Finset.prod_le_one₀
      (fun w hw ↦ by
        rw [← hd_eq w (Finset.mem_of_mem_erase hw) c']
        exact ENNReal.toReal_nonneg)
      (fun w _ ↦ by
        have : 0 ≤ pAct ε Δ * (tParam (truncState ε Δ i S) o τ u w c' : ℝ) / (m : ℝ) := by
          have := pAct_nonneg ε Δ; positivity
        linarith)
    have hid : eP * PW = ((1 - qv) * PW) * eP + eP * PW * qv := by ring
    have heP1 := eqKeepProb_le_one ε Δ i S o τ u c'
    have heP0 := eqKeepProb_nonneg ε Δ i S o τ u c'
    have hqv0 : 0 ≤ qv := by dsimp [qv]; have := pAct_nonneg ε Δ; positivity
    have hLm1 : LSeq ε Δ i / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 hm_ge
    have heP_PW_le1 : eP * PW ≤ 1 :=
      (mul_le_mul heP1 hPW_le1 hPW_nn zero_le_one).trans_eq (one_mul 1)
    have hprod_le_qv : eP * PW * qv ≤ qv :=
      mul_le_of_le_one_left hqv0 heP_PW_le1
    have h1_le : (LSeq ε Δ i / (m : ℝ)) * keepSeq ε Δ i ≤ keepSeq ε Δ i :=
      mul_le_of_le_one_left (keepSeq_nonneg ε Δ i) hLm1
    dsimp [dFactor] at hmul_eq
    linarith
  -- Event E and decomposition on ω (.inl u)
  let E : Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) := {ω |
    nextColor ε Δ i S o τ ω u = none ∧
    ω (.inr (u, k')) = true ∧
    ∀ w ∈ W, ¬ (isActivated ω w ∧ hasConstraint o τ u w c' (tentativeColor ε Δ i S ω w))}
  let B₁ : Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) := {ω | (ω (.inl u)).1 = false}
  let B₂k : Fin m → Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) :=
    fun k ↦ {ω | ω (.inl u) = (true, k)}
  have hcover : E ⊆ (E ∩ B₁) ∪ (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k) ∪
      (E ∩ B₂k k') := by
    intro ω hω
    rcases hx : ω (.inl u) with ⟨b, k⟩
    cases b with
    | false => exact .inl (.inl ⟨hω, by simp [B₁, hx]⟩)
    | true =>
      by_cases hk : k = k'
      · exact .inr ⟨hω, by simp [B₂k, hx, hk]⟩
      · exact .inl (.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩,
          ⟨hω, by simp [B₂k, hx]⟩⟩))
  -- Bound 1: Case 1 (u not activated)
  have hB1 : μ.real (E ∩ B₁) ≤ (1 - pAct ε Δ) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) := by
    let J₁ : Finset (TrialIdx V(G) m) :=
      insert (.inl u) (insert (.inr (u, k')) (W.image Sum.inl))
    let A₁ : ∀ idx : TrialIdx V(G) m, Set (TrialCoord m idx) := fun idx ↦ match idx with
      | .inl x => if x = u then {y | y.1 = false}
          else {y | ¬ (y.1 = true ∧ hasConstraint o τ u x c' (slotColor ε Δ i S x y.2))}
      | .inr _ => {true}
    have hset1 : E ∩ B₁ = (J₁ : Set _).pi A₁ := by
      ext ω
      simp only [E, B₁, J₁, A₁, Set.mem_inter_iff, Set.mem_ofPred_eq,
        nextColor_eq_none_iff hu_col, isActivated_iff, tentativeColor_def, Set.mem_pi,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hcoin, hw⟩, hfalse⟩ idx hidx
        rcases hidx with rfl | rfl | ⟨w, hwW, rfl⟩
        · simp [hfalse]
        · exact hcoin
        · have hwu : w ≠ u := fun he ↦ hu_not_W (he ▸ hwW)
          simp only [hwu, ↓reduceIte, Set.mem_ofPred_eq]
          exact hw w hwW
      · intro hpi
        have hfalse : (ω (.inl u)).1 = false := by
          have := hpi (.inl u) (.inl rfl)
          simpa using this
        have hcoin : ω (.inr (u, k')) = true :=
          hpi (.inr (u, k')) (.inr (.inl rfl))
        refine ⟨⟨.inl (by simp [hfalse]), hcoin, fun w hwW ↦ ?_⟩, hfalse⟩
        have hw := hpi (.inl w) (.inr (.inr ⟨w, hwW, rfl⟩))
        have hwu : w ≠ u := fun he ↦ hu_not_W (he ▸ hwW)
        simpa [hwu] using hw
    have hnu1 : (.inl u : TrialIdx V(G) m) ∉ insert (.inr (u, k')) (W.image Sum.inl) := by
      simp [hu_not_W]
    have hnu2 : (.inr (u, k') : TrialIdx V(G) m) ∉ W.image Sum.inl := by simp
    rw [hset1, stepMeasure_real_pi_finset, Finset.prod_insert hnu1, Finset.prod_insert hnu2,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
    have h1 : (stepCoordMeasure ε Δ i S o τ (.inl u)).real (A₁ (.inl u)) = 1 - pAct ε Δ := by
      simp only [A₁, ↓reduceIte]
      exact stepCoordMeasure_inl_real_fst_false ε Δ i S o τ u
    have h2' : (stepCoordMeasure ε Δ i S o τ (.inr (u, k'))).real (A₁ (.inr (u, k'))) =
        eqKeepProb ε Δ i S o τ u c' := stepCoordMeasure_inr_real_singleton_true ε Δ i S o τ u k'
    have h3 : ∏ w ∈ W, (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A₁ (.inl w)) =
        ∏ w ∈ W, dFactor w c' := by
      refine Finset.prod_congr rfl fun w hwW ↦ ?_
      have hne : w ≠ u := fun he ↦ hu_not_W (he ▸ hwW)
      dsimp [A₁]; simp only [hne, ↓reduceIte]
      exact hd_eq w (Finset.mem_of_mem_erase hwW) c'
    rw [h1, h2', h3]
    exact mul_le_mul_of_nonneg_left hprod_W_le (sub_nonneg.2 (pAct_le_one ε Δ))
  -- Bound 2: Case 2 (u activated with k ≠ k')
  have hB2 : ∀ k ∈ (Finset.univ : Finset (Fin m)).erase k',
      μ.real (E ∩ B₂k k) ≤
        (pAct ε Δ / (m : ℝ)) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) *
          (1 - keepSeq ε Δ i) := by
    intro k _
    set γ := slotColor ε Δ i S u k
    have hγ_mem := slotColor_mem_lists ε Δ i S hu_col hcu k
    let J₂ : Finset (TrialIdx V(G) m) :=
      insert (.inl u) (insert (.inr (u, k')) ((uncolNeighbors G S u).image Sum.inl))
    let A₂₁ : ∀ idx : TrialIdx V(G) m, Set (TrialCoord m idx) := fun idx ↦ match idx with
      | .inl x => if x = u then {(true, k)}
          else if x = v then Set.univ
          else {y | ¬ (y.1 = true ∧ hasConstraint o τ u x c' (slotColor ε Δ i S x y.2))}
      | .inr _ => {true}
    let A₂₂ : ∀ idx : TrialIdx V(G) m, Set (TrialCoord m idx) := fun idx ↦ match idx with
      | .inl x => if x = u then {(true, k)}
          else if x = v then
            {y | ¬ (y.1 = true ∧ hasConstraint o τ u v γ (slotColor ε Δ i S v y.2))}
          else {y | ¬ (y.1 = true ∧ hasConstraint o τ u x c' (slotColor ε Δ i S x y.2)) ∧
                    ¬ (y.1 = true ∧ hasConstraint o τ u x γ (slotColor ε Δ i S x y.2))}
      | .inr _ => {true}
    let C₁ : Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) := (J₂ : Set _).pi A₂₁
    let C₂ : Set (∀ idx : TrialIdx V(G) m, TrialCoord m idx) := (J₂ : Set _).pi A₂₂
    have hC2_sub : C₂ ⊆ C₁ := Set.pi_mono fun idx _ ↦ by
      cases idx with
      | inl x =>
        dsimp [A₂₁, A₂₂]
        split_ifs with hxu hxv
        · exact Set.Subset.rfl
        · exact Set.subset_univ _
        · exact fun _ hy ↦ hy.1
      | inr _ => exact Set.Subset.rfl
    have hEB2_eq : E ∩ B₂k k = C₁ \ C₂ := by
      ext ω
      simp only [E, B₂k, C₁, C₂, J₂, A₂₁, A₂₂, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_ofPred_eq, nextColor_eq_none_iff hu_col, isActivated_iff, tentativeColor_def,
        Set.mem_pi, Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨⟨hnc, hcoin, hwW⟩, htruek⟩
        have hact : (ω (.inl u)).1 = true := by simp [htruek]
        have hslot : (ω (.inl u)).2 = k := by simp [htruek]
        rcases hnc with hnact | ⟨w₀, hw₀_mem, hw₀_act, hw₀_con⟩
        · exact False.elim (hnact hact)
        · refine ⟨fun idx hidx ↦ ?_, fun hpi2 ↦ ?_⟩
          · rcases hidx with rfl | rfl | ⟨w, hw_mem, rfl⟩
            · simp [htruek]
            · exact hcoin
            · have hwu : w ≠ u := fun he ↦ hu_not_mem (he ▸ hw_mem)
              by_cases hwv : w = v
              · subst hwv; simp [hwu]
              · simp only [hwu, hwv, ↓reduceIte, Set.mem_ofPred_eq]
                exact hwW w (Finset.mem_erase.mpr ⟨hwv, hw_mem⟩)
          · have hw₀ := hpi2 (.inl w₀) (.inr (.inr ⟨w₀, hw₀_mem, rfl⟩))
            have hw₀u : w₀ ≠ u := fun he ↦ hu_not_mem (he ▸ hw₀_mem)
            rw [hslot] at hw₀_con
            dsimp [A₂₂] at hw₀
            by_cases hw₀v : w₀ = v
            · subst hw₀v
              simp only [hw₀u, ↓reduceIte, Set.mem_ofPred_eq] at hw₀
              exact hw₀ ⟨hw₀_act, hw₀_con⟩
            · simp only [hw₀u, hw₀v, ↓reduceIte, Set.mem_ofPred_eq] at hw₀
              exact hw₀.2 ⟨hw₀_act, hw₀_con⟩
      · rintro ⟨hpi1, hnpi2⟩
        have htruek : ω (.inl u) = (true, k) := by
          simpa using hpi1 (.inl u) (.inl rfl)
        have hcoin : ω (.inr (u, k')) = true :=
          hpi1 (.inr (u, k')) (.inr (.inl rfl))
        have hwW : ∀ w ∈ W, ¬ ((ω (.inl w)).1 = true ∧
            hasConstraint o τ u w c' (slotColor ε Δ i S w (ω (.inl w)).2)) := by
          intro w hw
          obtain ⟨hwv, hw_mem⟩ := Finset.mem_erase.mp hw
          have hwu : w ≠ u := fun he ↦ hu_not_mem (he ▸ hw_mem)
          have h1 := hpi1 (.inl w) (.inr (.inr ⟨w, hw_mem, rfl⟩))
          simpa [hwu, hwv] using h1
        have hex : ∃ w ∈ uncolNeighbors G S u, (ω (.inl w)).1 = true ∧
            hasConstraint o τ u w (slotColor ε Δ i S u (ω (.inl u)).2)
              (slotColor ε Δ i S w (ω (.inl w)).2) := by
          by_contra hno; push Not at hno
          apply hnpi2; intro idx hidx
          rcases hidx with rfl | rfl | ⟨w, hw_mem, rfl⟩
          · simp [htruek]
          · exact hcoin
          · have hwu : w ≠ u := fun he ↦ hu_not_mem (he ▸ hw_mem)
            have hnw := hno w hw_mem
            simp only [htruek] at hnw
            by_cases hwv : w = v
            · subst hwv
              simp only [hwu, ↓reduceIte, Set.mem_ofPred_eq]
              exact fun h ↦ hnw h.1 h.2
            · simp only [hwu, hwv, ↓reduceIte, Set.mem_ofPred_eq]
              exact ⟨hwW w (Finset.mem_erase.mpr ⟨hwv, hw_mem⟩), fun h ↦ hnw h.1 h.2⟩
        exact ⟨⟨.inr hex, hcoin, hwW⟩, htruek⟩
    have hnu1 : (.inl u : TrialIdx V(G) m) ∉
        insert (.inr (u, k')) ((uncolNeighbors G S u).image Sum.inl) := by
      intro h
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Sum.inl.injEq,
        exists_eq_right, false_or] at h
      exact hu_not_mem h
    have hnu2 : (.inr (u, k') : TrialIdx V(G) m) ∉ (uncolNeighbors G S u).image Sum.inl := by simp
    -- Evaluate μ.real C₁
    have hC1_val : μ.real C₁ = (pAct ε Δ / (m : ℝ)) * eqKeepProb ε Δ i S o τ u c' *
        ∏ w ∈ W, dFactor w c' := by
      rw [stepMeasure_real_pi_finset, Finset.prod_insert hnu1, Finset.prod_insert hnu2,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        ← Finset.mul_prod_erase _ _ hv_mem_u]
      have h1 : (stepCoordMeasure ε Δ i S o τ (.inl u)).real (A₂₁ (.inl u)) =
          pAct ε Δ / (m : ℝ) := by
        simp only [A₂₁, ↓reduceIte]
        exact stepCoordMeasure_inl_real_singleton_true ε Δ i S o τ u k
      have h2' : (stepCoordMeasure ε Δ i S o τ (.inr (u, k'))).real (A₂₁ (.inr (u, k'))) =
          eqKeepProb ε Δ i S o τ u c' := stepCoordMeasure_inr_real_singleton_true ε Δ i S o τ u k'
      have hv1 : (stepCoordMeasure ε Δ i S o τ (.inl v)).real (A₂₁ (.inl v)) = 1 := by
        have _ := isProbabilityMeasure_stepCoordMeasure ε Δ i S o τ (.inl v)
        dsimp [A₂₁]; simp only [huv_ne.symm, ↓reduceIte]; exact probReal_univ
      have hw1 : ∏ w ∈ W, (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A₂₁ (.inl w)) =
          ∏ w ∈ W, dFactor w c' := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        obtain ⟨hwv, hw_mem⟩ := Finset.mem_erase.mp hw
        have hwu : w ≠ u := fun he ↦ hu_not_mem (he ▸ hw_mem)
        dsimp [A₂₁]; simp only [hwu, hwv, ↓reduceIte]
        exact hd_eq w hw_mem c'
      rw [h1, h2', hv1, hw1]; ring
    -- Lower bound μ.real C₂ ≥ μ.real C₁ * keepSeq ε Δ i
    set uε := ε * Real.exp (-ε)
    let f40 : V(G) → ℝ := fun w ↦
      1 - constK ε * (1 + uε / 40) * (tParam S o τ u w γ : ℝ) /
        (LSeq ε Δ i * Real.log (Δ : ℝ))
    have hf40_nn : ∀ w ∈ uncolNeighbors G S u, 0 ≤ f40 w := by
      intro w _
      have htL := tParam_le_rpow_half_sub_beta hε h2 hD S u w γ hL
      have h40 := keepClaim_forty_bound hε hΔ hL (Nat.cast_nonneg _) htL
      have hvld := keepStep_valid_of_thresh_le hε hΔ hL
      exact (Real.rpow_nonneg (by linarith [hvld.2]) _).trans h40
    have hprod_f40_ge : keepSeq ε Δ i ≤ ∏ w ∈ uncolNeighbors G S u, f40 w := by
      have hvld := keepStep_valid_of_thresh_le hε hΔ hL
      set a := constK ε * (1 + uε / 30) / (LSeq ε Δ i * Real.log (Δ : ℝ))
      have ha10 : a ≤ 1 / 10 := hvld.2
      have ha_nn : 0 ≤ a := div_nonneg (mul_nonneg (constK_pos hε).le (by positivity))
        (mul_nonneg hLpos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))))
      have hsum : (1 - a) ^ (∑ w ∈ uncolNeighbors G S u, (tParam S o τ u w γ : ℝ)) =
          ∏ w ∈ uncolNeighbors G S u, (1 - a) ^ (tParam S o τ u w γ : ℝ) := by
        induction (uncolNeighbors G S u) using Finset.cons_induction with
        | empty => simp
        | cons x s hxs ih =>
          rw [Finset.sum_cons, Real.rpow_add (by linarith), Finset.prod_cons, ih]
      have ht_tot : (tTotal S o τ u γ : ℝ) =
          ∑ w ∈ uncolNeighbors G S u, (tParam S o τ u w γ : ℝ) := by
        rw [tTotal_eq_sum_uncolNeighbors, Nat.cast_sum]
      have h1 : keepSeq ε Δ i ≤ (1 - a) ^ (tTotal S o τ u γ : ℝ) := by
        rw [keepSeq_eq_of_nonneg ε Δ i (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith)
          (hP.tTotal_le hu_col hγ_mem)
      refine h1.trans ((ht_tot ▸ hsum).trans_le (Finset.prod_le_prod₀
        (fun w _ ↦ Real.rpow_nonneg (by linarith) _) (fun w _ ↦ ?_)))
      exact keepClaim_forty_bound hε hΔ hL (Nat.cast_nonneg _)
        (tParam_le_rpow_half_sub_beta hε h2 hD S u w γ hL)
    have hC2_ge : μ.real C₁ * keepSeq ε Δ i ≤ μ.real C₂ := by
      rw [show μ.real C₂ = ∏ idx ∈ J₂, (stepCoordMeasure ε Δ i S o τ idx).real (A₂₂ idx) from
        stepMeasure_real_pi_finset ε Δ i S o τ J₂ A₂₂,
        Finset.prod_insert hnu1, Finset.prod_insert hnu2,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        ← Finset.mul_prod_erase _ _ hv_mem_u]
      have h1 : (stepCoordMeasure ε Δ i S o τ (.inl u)).real (A₂₂ (.inl u)) =
          pAct ε Δ / (m : ℝ) := by
        simp only [A₂₂, ↓reduceIte]
        exact stepCoordMeasure_inl_real_singleton_true ε Δ i S o τ u k
      have h2' : (stepCoordMeasure ε Δ i S o τ (.inr (u, k'))).real (A₂₂ (.inr (u, k'))) =
          eqKeepProb ε Δ i S o τ u c' := stepCoordMeasure_inr_real_singleton_true ε Δ i S o τ u k'
      have hv_ge : f40 v ≤ (stepCoordMeasure ε Δ i S o τ (.inl v)).real (A₂₂ (.inl v)) := by
        dsimp [A₂₂]
        simp only [huv_ne.symm, ↓reduceIte]
        rw [hd_eq v hv_mem_u γ]
        dsimp [dFactor, f40]; rw [pAct_eq_of_deltaThreshold_lt hε hΔ]
        have hK0 : 0 ≤ constK ε / Real.log (Δ : ℝ) :=
          div_nonneg (constK_pos hε).le (log_nat_pos h2).le
        have ht_le : (tParam (truncState ε Δ i S) o τ u v γ : ℝ) ≤ (tParam S o τ u v γ : ℝ) := by
          exact_mod_cast tParam_truncState_le ε Δ i S o τ u v γ
        have hdiv : (tParam (truncState ε Δ i S) o τ u v γ : ℝ) / (m : ℝ) ≤
            (tParam S o τ u v γ : ℝ) / LSeq ε Δ i :=
          div_le_div₀ (Nat.cast_nonneg _) ht_le hLpos hm_ge
        have hu0 : 0 ≤ uε := mul_nonneg hε.le (Real.exp_pos _).le
        have hmul1 : (constK ε / Real.log (Δ : ℝ)) *
            ((tParam (truncState ε Δ i S) o τ u v γ : ℝ) / (m : ℝ)) ≤
            (constK ε / Real.log (Δ : ℝ)) * (1 + uε / 40) *
              ((tParam S o τ u v γ : ℝ) / LSeq ε Δ i) := by
          calc _ ≤ (constK ε / Real.log (Δ : ℝ)) * ((tParam S o τ u v γ : ℝ) / LSeq ε Δ i) :=
                mul_le_mul_of_nonneg_left hdiv hK0
            _ ≤ _ := by
                have hnn : 0 ≤ (constK ε / Real.log (Δ : ℝ)) *
                    ((tParam S o τ u v γ : ℝ) / LSeq ε Δ i) := by positivity
                nlinarith
        have hid1 : constK ε / Real.log (Δ : ℝ) *
            (tParam (truncState ε Δ i S) o τ u v γ : ℝ) / (m : ℝ) =
            (constK ε / Real.log (Δ : ℝ)) *
              ((tParam (truncState ε Δ i S) o τ u v γ : ℝ) / (m : ℝ)) := by ring
        have hid2 : constK ε * (1 + uε / 40) * (tParam S o τ u v γ : ℝ) /
            (LSeq ε Δ i * Real.log (Δ : ℝ)) =
            (constK ε / Real.log (Δ : ℝ)) * (1 + uε / 40) *
              ((tParam S o τ u v γ : ℝ) / LSeq ε Δ i) := by ring
        linarith
      have hw_ge : ∀ w ∈ W, dFactor w c' * f40 w ≤
          (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A₂₂ (.inl w)) := by
        intro w hw
        obtain ⟨hwv, hw_mem⟩ := Finset.mem_erase.mp hw
        have hwu : w ≠ u := fun he ↦ hu_not_mem (he ▸ hw_mem)
        obtain ⟨hadj_uw, hw_col⟩ := mem_uncolNeighbors.mp hw_mem
        have hcw := truncSize_le_card_lists_of_propertyP hP hLpos hw_col
        dsimp [A₂₂]; simp only [hwu, hwv, ↓reduceIte]
        have _ := isProbabilityMeasure_stepCoordMeasure ε Δ i S o τ (.inl w)
        set μw := stepCoordMeasure ε Δ i S o τ (.inl w)
        let Dw : Set (Bool × Fin m) :=
          {y | ¬ (y.1 = true ∧ hasConstraint o τ u w c' (slotColor ε Δ i S w y.2))}
        let Bw : Set (Bool × Fin m) :=
          {y | y.1 = true ∧ hasConstraint o τ u w γ (slotColor ε Δ i S w y.2)}
        have hsub_union : Dw ⊆ {y : Bool × Fin m |
            ¬ (y.1 = true ∧ hasConstraint o τ u w c' (slotColor ε Δ i S w y.2)) ∧
              ¬ (y.1 = true ∧ hasConstraint o τ u w γ (slotColor ε Δ i S w y.2))} ∪ Bw := by
          intro y hy
          by_cases hb : y ∈ Bw
          · exact .inr hb
          · exact .inl ⟨hy, hb⟩
        have hmeas_diff : μw.real Dw - μw.real Bw ≤ μw.real {y : Bool × Fin m |
            ¬ (y.1 = true ∧ hasConstraint o τ u w c' (slotColor ε Δ i S w y.2)) ∧
              ¬ (y.1 = true ∧ hasConstraint o τ u w γ (slotColor ε Δ i S w y.2))} := by
          have hle := (measureReal_mono hsub_union (measure_ne_top μw _)).trans
            (measureReal_union_le _ _)
          linarith
        have hDw : μw.real Dw = dFactor w c' := hd_eq w hw_mem c'
        have hBw : μw.real Bw =
            pAct ε Δ * (tParam (truncState ε Δ i S) o τ u w γ : ℝ) / (m : ℝ) := by
          dsimp [Bw, μw]
          rw [stepCoordMeasure_inl_real_fst_true_and ε Δ i S o τ w
            (fun s ↦ hasConstraint o τ u w γ (slotColor ε Δ i S w s)),
            ← tParam_truncState_eq_card_filter ε Δ i S o τ u w γ hadj_uw hw_col hcw]
        -- Show dFactor w c' * f40 w ≤ dFactor w c' - μw.real Bw
        have hK0 : 0 ≤ constK ε / Real.log (Δ : ℝ) :=
          div_nonneg (constK_pos hε).le (log_nat_pos h2).le
        have ht_γ : (tParam (truncState ε Δ i S) o τ u w γ : ℝ) ≤ (tParam S o τ u w γ : ℝ) := by
          exact_mod_cast tParam_truncState_le ε Δ i S o τ u w γ
        have ht_c' : (tParam (truncState ε Δ i S) o τ u w c' : ℝ) ≤ (tParam S o τ u w c' : ℝ) := by
          exact_mod_cast tParam_truncState_le ε Δ i S o τ u w c'
        have hdiv_γ : pAct ε Δ * (tParam (truncState ε Δ i S) o τ u w γ : ℝ) / (m : ℝ) ≤
            (constK ε / Real.log (Δ : ℝ)) * ((tParam S o τ u w γ : ℝ) / LSeq ε Δ i) := by
          rw [pAct_eq_of_deltaThreshold_lt hε hΔ, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div₀ (Nat.cast_nonneg _) ht_γ hLpos hm_ge) hK0
        have hinv_c' := (keepClaim_and_inv_bounds hε hΔ hL (Nat.cast_nonneg _)
          (tParam_le_rpow_half_sub_beta hε h2 hD S u w c' hL)).2.2
        have hy_lt1 : constK ε / Real.log (Δ : ℝ) *
            ((tParam S o τ u w c' : ℝ) / LSeq ε Δ i) < 1 := by
          have hy := (keepClaim_and_inv_bounds hε hΔ hL (Nat.cast_nonneg _)
            (tParam_le_rpow_half_sub_beta hε h2 hD S u w c' hL)).2.1
          have hth := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
          have hrp : LSeq ε Δ i ^ (-1 / 2 : ℝ) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
          linarith
        have hd_ge : 1 - constK ε / Real.log (Δ : ℝ) *
            ((tParam S o τ u w c' : ℝ) / LSeq ε Δ i) ≤ dFactor w c' := by
          dsimp [dFactor]; rw [pAct_eq_of_deltaThreshold_lt hε hΔ, mul_div_assoc]
          linarith [mul_le_mul_of_nonneg_left
            (div_le_div₀ (Nat.cast_nonneg _) ht_c' hLpos hm_ge) hK0]
        have hd_pos : 0 < dFactor w c' := lt_of_lt_of_le (sub_pos.2 hy_lt1) hd_ge
        have hd_inv : 1 ≤ dFactor w c' * (1 + uε / 40) := by
          have h1 : 1 ≤ (1 - constK ε / Real.log (Δ : ℝ) *
              ((tParam S o τ u w c' : ℝ) / LSeq ε Δ i)) * (1 + uε / 40) := by
            have hpos : 0 < 1 - constK ε / Real.log (Δ : ℝ) *
                ((tParam S o τ u w c' : ℝ) / LSeq ε Δ i) := sub_pos.2 hy_lt1
            have := (div_le_iff₀ hpos).1 hinv_c'
            linarith
          have hu0 : 0 ≤ uε := mul_nonneg hε.le (Real.exp_pos _).le
          exact h1.trans (mul_le_mul_of_nonneg_right hd_ge (by positivity))
        have hstep : μw.real Bw ≤ dFactor w c' * (1 - f40 w) := by
          rw [hBw]
          have h1f : 1 - f40 w = (1 + uε / 40) *
              ((constK ε / Real.log (Δ : ℝ)) * ((tParam S o τ u w γ : ℝ) / LSeq ε Δ i)) := by
            dsimp [f40]; ring
          rw [h1f, ← mul_assoc]
          exact hdiv_γ.trans (le_mul_of_one_le_left (by positivity) hd_inv)
        linarith [hDw]
      have hdW_nn : 0 ≤ ∏ w ∈ W, dFactor w c' := Finset.prod_nonneg fun w hw ↦ by
        rw [← hd_eq w (Finset.mem_of_mem_erase hw) c']
        exact ENNReal.toReal_nonneg
      have hprod_W_ge : (∏ w ∈ W, dFactor w c') * (∏ w ∈ W, f40 w) ≤
          ∏ w ∈ W, (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A₂₂ (.inl w)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun w hw ↦ mul_nonneg (by
          rw [← hd_eq w (Finset.mem_of_mem_erase hw) c']
          exact ENNReal.toReal_nonneg) (hf40_nn w (Finset.mem_of_mem_erase hw))) hw_ge
      have h12_nn : 0 ≤ (pAct ε Δ / (m : ℝ)) * eqKeepProb ε Δ i S o τ u c' :=
        mul_nonneg (div_nonneg (pAct_nonneg ε Δ) hm_pos.le) (eqKeepProb_nonneg ε Δ i S o τ u c')
      rw [h1, h2', ← mul_assoc]
      calc μ.real C₁ * keepSeq ε Δ i
          ≤ μ.real C₁ * ∏ w ∈ uncolNeighbors G S u, f40 w :=
            mul_le_mul_of_nonneg_left hprod_f40_ge measureReal_nonneg
        _ = (pAct ε Δ / (m : ℝ)) * eqKeepProb ε Δ i S o τ u c' *
              (f40 v * ((∏ w ∈ W, dFactor w c') * (∏ w ∈ W, f40 w))) := by
            rw [hC1_val, ← Finset.mul_prod_erase _ _ hv_mem_u]; ring
        _ ≤ (pAct ε Δ / (m : ℝ)) * eqKeepProb ε Δ i S o τ u c' *
              ((stepCoordMeasure ε Δ i S o τ (.inl v)).real (A₂₂ (.inl v)) *
                ∏ w ∈ W, (stepCoordMeasure ε Δ i S o τ (.inl w)).real (A₂₂ (.inl w))) := by
            refine mul_le_mul_of_nonneg_left ?_ h12_nn
            exact mul_le_mul hv_ge hprod_W_ge
              (mul_nonneg hdW_nn (Finset.prod_nonneg fun w hw ↦
                hf40_nn w (Finset.mem_of_mem_erase hw)))
              measureReal_nonneg
    have hdiff : μ.real (E ∩ B₂k k) = μ.real C₁ - μ.real C₂ := by
      rw [hEB2_eq, measureReal_sdiff hC2_sub .of_discrete]
    have hC1_ub : μ.real C₁ ≤ (pAct ε Δ / (m : ℝ)) *
        (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) := by
      rw [hC1_val, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_W_le (div_nonneg (pAct_nonneg ε Δ) hm_pos.le)
    have hk_le1 : keepSeq ε Δ i ≤ 1 :=
      (keepSeq_le_keepProbVC hε hΔ hD hP hL hu_col hc'_mem).1.trans
        (keepSeq_le_keepProbVC hε hΔ hD hP hL hu_col hc'_mem).2
    calc μ.real (E ∩ B₂k k) = μ.real C₁ - μ.real C₂ := hdiff
      _ ≤ μ.real C₁ * (1 - keepSeq ε Δ i) := by linarith [hC2_ge]
      _ ≤ (pAct ε Δ / (m : ℝ)) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) *
            (1 - keepSeq ε Δ i) :=
          mul_le_mul_of_nonneg_right hC1_ub (sub_nonneg.2 hk_le1)
  -- Bound 3: Case 3 (u activated with k')
  have hB3 : μ.real (E ∩ B₂k k') ≤ LSeq ε Δ i ^ (-1 / 2 : ℝ) := by
    let J₃ : Finset (TrialIdx V(G) m) := {Sum.inl u, Sum.inl v}
    let A₃ : ∀ idx : TrialIdx V(G) m, Set (TrialCoord m idx) := fun idx ↦ match idx with
      | .inl x => if x = u then {(true, k')}
          else {y | y.1 = true ∧ hasConstraint o τ u x c' (slotColor ε Δ i S x y.2)}
      | .inr _ => Set.univ
    have hsub3 : E ∩ B₂k k' ⊆ (J₃ : Set _).pi A₃ := by
      rintro ω ⟨⟨hnc, _, hwW⟩, htruek'⟩ idx hidx
      simp only [J₃, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hidx
      rcases hidx with rfl | rfl
      · simp only [A₃, ↓reduceIte, Set.mem_singleton_iff]
        exact htruek'
      · rw [nextColor_eq_none_iff hu_col] at hnc
        rcases hnc with hnact | ⟨w, hw_mem, hw_act, hw_con⟩
        · rw [isActivated_iff, htruek'] at hnact; simp at hnact
        · by_cases hwv : w = v
          · subst hwv
            simp only [A₃, huv_ne.symm, ↓reduceIte, Set.mem_ofPred_eq]
            have hc_eq : tentativeColor ε Δ i S ω u = c' := by
              rw [tentativeColor_def, htruek']
            rw [hc_eq] at hw_con
            exact ⟨hw_act, hw_con⟩
          · have hc_eq : tentativeColor ε Δ i S ω u = c' := by
              rw [tentativeColor_def, htruek']
            rw [hc_eq] at hw_con
            exact False.elim (hwW w (Finset.mem_erase.mpr ⟨hwv, hw_mem⟩) ⟨hw_act, hw_con⟩)
    have hnu_uv : (.inl u : TrialIdx V(G) m) ∉ ({Sum.inl v} : Finset (TrialIdx V(G) m)) := by
      simp [huv_ne]
    calc μ.real (E ∩ B₂k k')
        ≤ μ.real ((J₃ : Set _).pi A₃) := measureReal_mono hsub3
      _ = (pAct ε Δ / (m : ℝ)) *
            (pAct ε Δ * (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ)) := by
          rw [stepMeasure_real_pi_finset, Finset.prod_insert hnu_uv, Finset.prod_singleton]
          have h1 : (stepCoordMeasure ε Δ i S o τ (.inl u)).real (A₃ (.inl u)) =
              pAct ε Δ / (m : ℝ) := by
            simp only [A₃, ↓reduceIte]
            exact stepCoordMeasure_inl_real_singleton_true ε Δ i S o τ u k'
          have hcv := truncSize_le_card_lists_of_propertyP hP hLpos hv
          have h2' : (stepCoordMeasure ε Δ i S o τ (.inl v)).real (A₃ (.inl v)) =
              pAct ε Δ * (tParam (truncState ε Δ i S) o τ u v c' : ℝ) / (m : ℝ) := by
            dsimp [A₃]
            simp only [huv_ne.symm, ↓reduceIte]
            rw [stepCoordMeasure_inl_real_fst_true_and ε Δ i S o τ v
              (fun s ↦ hasConstraint o τ u v c' (slotColor ε Δ i S v s)),
              ← tParam_truncState_eq_card_filter ε Δ i S o τ u v c' hadj_uv hv hcv]
          rw [h1, h2']
      _ ≤ 1 * LSeq ε Δ i ^ (-1 / 2 : ℝ) := by
          have hp_le1 : pAct ε Δ / (m : ℝ) ≤ 1 := by
            rw [div_le_one hm_pos]
            exact (pAct_le_one ε Δ).trans (by exact_mod_cast one_le_truncSize ε Δ i)
          exact mul_le_mul hp_le1 hqv_le
            (by have := pAct_nonneg ε Δ; positivity) zero_le_one
      _ = LSeq ε Δ i ^ (-1 / 2 : ℝ) := one_mul _
  -- Combine B1 + sum B2 + B3
  have hsum_B2 : μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k) ≤
      pAct ε Δ * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) * (1 - keepSeq ε Δ i) := by
    have hk_le1 : keepSeq ε Δ i ≤ 1 :=
      (keepSeq_le_keepProbVC hε hΔ hD hP hL hu_col hc'_mem).1.trans
        (keepSeq_le_keepProbVC hε hΔ hD hP hL hu_col hc'_mem).2
    calc μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k)
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)).erase k', μ.real (E ∩ B₂k k) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin m)).erase k',
            (pAct ε Δ / (m : ℝ)) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) *
              (1 - keepSeq ε Δ i) := Finset.sum_le_sum hB2
      _ = (((Finset.univ : Finset (Fin m)).erase k').card : ℝ) *
            ((pAct ε Δ / (m : ℝ)) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) *
              (1 - keepSeq ε Δ i)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * ((pAct ε Δ / (m : ℝ)) * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) *
            (1 - keepSeq ε Δ i)) := by
          have hcard_le : (((Finset.univ : Finset (Fin m)).erase k').card : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin m))
          refine mul_le_mul_of_nonneg_right hcard_le ?_
          exact mul_nonneg (mul_nonneg (div_nonneg (pAct_nonneg ε Δ) hm_pos.le)
            (add_nonneg (keepSeq_nonneg ε Δ i) (Real.rpow_nonneg hLpos.le _)))
            (sub_nonneg.2 hk_le1)
      _ = pAct ε Δ * (keepSeq ε Δ i + LSeq ε Δ i ^ (-1 / 2 : ℝ)) * (1 - keepSeq ε Δ i) := by
          field_simp [hm_pos.ne']
  have htotal : μ.real E ≤
      (1 - pAct ε Δ * keepSeq ε Δ i) * keepSeq ε Δ i + 3 * LSeq ε Δ i ^ (-1 / 2 : ℝ) := by
    have hu1 : μ.real E ≤ μ.real (E ∩ B₁) +
        μ.real (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k) +
        μ.real (E ∩ B₂k k') := by
      have hu2 := measureReal_union_le (μ := μ) (E ∩ B₁)
        (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k)
      calc μ.real E ≤ μ.real ((E ∩ B₁) ∪
              (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k) ∪ (E ∩ B₂k k')) :=
            measureReal_mono (μ := μ) hcover (measure_ne_top μ _)
        _ ≤ μ.real ((E ∩ B₁) ∪ (⋃ k ∈ (Finset.univ : Finset (Fin m)).erase k', E ∩ B₂k k)) +
              μ.real (E ∩ B₂k k') := measureReal_union_le (μ := μ) _ _
        _ ≤ _ := by linarith
    have hp0 := pAct_nonneg ε Δ; have hk0 := keepSeq_nonneg ε Δ i
    have hrp0 : 0 ≤ LSeq ε Δ i ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hpkr0 : 0 ≤ pAct ε Δ * keepSeq ε Δ i * LSeq ε Δ i ^ (-1 / 2 : ℝ) := by positivity
    nlinarith
  rw [pAct_eq_of_deltaThreshold_lt hε hΔ] at htotal
  have hE_eq : (stepMeasure ε Δ i S o τ).real {ω |
      nextColor ε Δ i S o τ ω u = none ∧
      ω (.inr (u, k')) = true ∧
      ∀ w ∈ @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v,
        ¬ (isActivated ω w ∧
          hasConstraint o τ u w (slotColor ε Δ i S u k') (tentativeColor ε Δ i S ω w))} =
      μ.real E := by
    dsimp [μ, E, W, c']
    congr 2; ext ω; simp
  rw [hE_eq]
  linarith [(thresh_downstream_bounds hε hΔ hL).1]

/-- Upper bound on the expected auxiliary conflict total `tPrimeTotal` after one iteration. -/
theorem integral_tPrimeTotal_le [G.Loopless] [Finite V(G)] [Finite E(G)]
    {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    {o : G.Orientation} {τ : E(G) → ℕ × ℕ} (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ)
    {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : thresh ε Δ ≤ LSeq ε Δ i) (hT : thresh ε Δ ≤ TSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    ∫ ω, (tPrimeTotal ε Δ i S o τ ω v c : ℝ) ∂(stepMeasure ε Δ i S o τ) ≤
      (tTotal S o τ v c : ℝ) * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) *
        keepSeq ε Δ i + TSeq ε Δ i ^ (3 / 4 : ℝ) := by
  classical
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hTpos : 0 < TSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hT
  have hfun : (fun ω ↦ (tPrimeTotal ε Δ i S o τ ω v c : ℝ)) =
      fun ω ↦ ∑ u ∈ uncolNeighbors G S v, (tPrimeParam ε Δ i S o τ ω v u c : ℝ) := by
    ext ω; rw [tPrimeTotal_eq_sum_uncolNeighbors, Nat.cast_sum]
  rw [hfun, MeasureTheory.integral_finsetSum _ fun u _ ↦ Integrable.of_finite]
  have hu_le : ∀ u ∈ uncolNeighbors G S v,
      (∫ ω, (tPrimeParam ε Δ i S o τ ω v u c : ℝ) ∂(stepMeasure ε Δ i S o τ)) ≤
        (tParam S o τ v u c : ℝ) *
          ((1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
            LSeq ε Δ i ^ (-1 / 3 : ℝ)) := by
    intro u hu
    obtain ⟨hadj, hu_col⟩ := mem_uncolNeighbors.mp hu
    have hcu := truncSize_le_card_lists_of_propertyP hP hLpos hu_col
    let CSlots : Finset (Fin (truncSize ε Δ i)) :=
      Finset.univ.filter fun k' ↦ hasConstraint o τ v u c (slotColor ε Δ i S u k')
    have hpt : ∀ ω, (tPrimeParam ε Δ i S o τ ω v u c : ℝ) =
        ((CSlots.filter fun k' ↦
          nextColor ε Δ i S o τ ω u = none ∧
          ω (.inr (u, k')) = true ∧
          ∀ w ∈ @Finset.erase _ (Classical.decEq V(G)) (uncolNeighbors G S u) v,
            ¬ (isActivated ω w ∧
              hasConstraint o τ u w (slotColor ε Δ i S u k')
                (tentativeColor ε Δ i S ω w))).card : ℝ) := by
      intro ω
      rw [tPrimeParam_eq_card_filter ε Δ i S o τ ω hu c]
      congr 2; ext k'; simp [CSlots]
    simp_rw [hpt]
    rw [integral_card_filter_eq_sum_measureReal]
    have hcard_CSlots : (CSlots.card : ℝ) ≤ (tParam S o τ v u c : ℝ) := by
      have heq := tParam_truncState_eq_card_filter ε Δ i S o τ v u c hadj hu_col hcu
      exact_mod_cast heq.symm.trans_le (tParam_truncState_le ε Δ i S o τ v u c)
    have hfac_nn : 0 ≤ (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
        LSeq ε Δ i ^ (-1 / 3 : ℝ) := by
      have hK := constK_div_log_le_of_deltaThreshold_lt hε hΔ
      have hk1 : keepSeq ε Δ i ≤ 1 :=
        (keepSeq_le_keepProbVC hε hΔ hD hP hL hv hc).1.trans
          (keepSeq_le_keepProbVC hε hΔ hD hP hL hv hc).2
      have hk0 := keepSeq_nonneg ε Δ i
      have h1 : 0 ≤ 1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i := by nlinarith
      positivity [Real.rpow_nonneg hLpos.le (-1 / 3 : ℝ)]
    calc ∑ k' ∈ CSlots, (stepMeasure ε Δ i S o τ).real _
        ≤ ∑ _k' ∈ CSlots, ((1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
            LSeq ε Δ i ^ (-1 / 3 : ℝ)) :=
          Finset.sum_le_sum fun k' _ ↦ prob_tPrime_slot_le hε hΔ hD hP hL hv hu k'
      _ = (CSlots.card : ℝ) *
            ((1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
              LSeq ε Δ i ^ (-1 / 3 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard_CSlots hfac_nn
  have hsum_le : (∑ u ∈ uncolNeighbors G S v,
      ∫ ω, (tPrimeParam ε Δ i S o τ ω v u c : ℝ) ∂(stepMeasure ε Δ i S o τ)) ≤
      (tTotal S o τ v c : ℝ) * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) *
        keepSeq ε Δ i + (tTotal S o τ v c : ℝ) * LSeq ε Δ i ^ (-1 / 3 : ℝ) := by
    calc _ ≤ ∑ u ∈ uncolNeighbors G S v, (tParam S o τ v u c : ℝ) *
              ((1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
                LSeq ε Δ i ^ (-1 / 3 : ℝ)) := Finset.sum_le_sum hu_le
      _ = (∑ u ∈ uncolNeighbors G S v, (tParam S o τ v u c : ℝ)) *
            ((1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ i) * keepSeq ε Δ i +
              LSeq ε Δ i ^ (-1 / 3 : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [← Nat.cast_sum, ← tTotal_eq_sum_uncolNeighbors]; ring
  have htail : (tTotal S o τ v c : ℝ) * LSeq ε Δ i ^ (-1 / 3 : ℝ) ≤
      TSeq ε Δ i ^ (3 / 4 : ℝ) := by
    have ht_le := hP.tTotal_le hv hc
    have hrat := (TSeq_div_LSeq_lt_log_of_thresh_le hε hΔ hL).le
    calc (tTotal S o τ v c : ℝ) * LSeq ε Δ i ^ (-1 / 3 : ℝ)
        ≤ TSeq ε Δ i * LSeq ε Δ i ^ (-1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le (Real.rpow_nonneg hLpos.le _)
      _ = TSeq ε Δ i ^ (2 / 3 : ℝ) * (TSeq ε Δ i / LSeq ε Δ i) ^ (1 / 3 : ℝ) := by
          have hneg : (-1 / 3 : ℝ) = -(1 / 3 : ℝ) := by norm_num
          rw [hneg, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
            Real.div_rpow hTpos.le hLpos.le, ← mul_div_assoc, ← Real.rpow_add hTpos,
            show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      _ ≤ TSeq ε Δ i ^ (2 / 3 : ℝ) * Real.log (Δ : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hTpos.le hLpos.le) hrat (by norm_num))
            (Real.rpow_nonneg hTpos.le _)
      _ ≤ TSeq ε Δ i ^ (3 / 4 : ℝ) := (thresh_downstream_bounds hε hΔ hT).2.1
  linarith

end ExpectationBounds

end Papers.arxiv_2107_04253
