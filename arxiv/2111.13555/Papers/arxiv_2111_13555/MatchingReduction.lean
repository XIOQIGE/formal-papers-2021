module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Complexity Reduction for Matching on $(3, 1)$-Hypergraphs

This module formalizes the polynomial-time gadget reduction from the graph independent set problem
to the 3D axis-parallel point-line matching problem on $(3, 1)$-hypergraphs from Oksana Firman and
Joachim Spoerhase, *Hypergraph Representation via Axis-Aligned Point-Subspace Cover*
(`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`, Section 4.1).

Given a simple graph $G$ on $n \ge 2$ vertices with $m$ edges and a threshold $\ell$, we construct
an explicit finite set of integer points in $\mathbb{N}^3$ (along with its embedding into
$\mathbb{R}^3$) consisting of vertex-path gadgets of size $(n - 1) + (n - 2)$ for each vertex and
$4$-point inner edge gadgets for each edge, such that this point set admits an axis-parallel point
matching of cardinality at least $n^2 - 2n + \ell + 2m$ if and only if $G$ admits an independent
set of cardinality at least $\ell$.

## Main declarations

- `ShareAxisLine`, `IsAxisPointMatching`: sharing a 3D axis-parallel line and forming an
  axis-parallel point matching.
- `natPtToReal`: coordinatewise cast from $\mathbb{N}^3$ to $\mathbb{R}^3$, preserving axis-line
  sharing and axis-parallel point matchings.
- `slot`, `ptA`, `ptB`, `setA`, `setB`, `vertexPath`: the vertex gadget point sets $A(w)$, $B(w)$,
  and $P(w) = A(w) \cup B(w)$ with uniqueness of the maximum matching $A(w)$
  (`inter_vertexPath_eq_setA_of_card`).
- `orderedEdges`, `ptI1`, `ptI2`, `ptI3`, `ptI4`, `edgeInner`: oriented edges and the $4$ inner
  points of each edge gadget, together with cardinality bounds $\le 2$ and $\le 1$ when both
  endpoints are matched.
- `reductionPoints`, `reductionPointsReal`: the full 3D point-line matching instance in
  $\mathbb{N}^3$ and $\mathbb{R}^3$, with exact cardinality and coordinate bounds.
- `exists_isAxisPointMatching_reductionPoints_iff`,
  `exists_isAxisPointMatching_reductionPointsReal_iff`,
  `exists_isAxisPointMatching_reductionPoints_sq_iff`,
  `exists_isAxisPointMatching_reductionPointsReal_sq_iff`: main iff equivalence between
  axis-parallel point matchings of size at least $n^2 - 2n + \ell + 2m$ and independent sets of
  size at least $\ell$ in $G$.

## Source correspondence

- `dmtcs-poin-line-covering.tex`, Section 4.1 ("Complexity of
  Matching on $(3,1)$-Hypergraphs"):
  - 3D axis-parallel point-line matching formulation: `ShareAxisLine`,
    `IsAxisPointMatching`, `natPtToReal`, `exists_isAxisPointMatching_image_natPtToReal_iff`.
  - Vertex path gadget $P(w) = A(w) \cup B(w)$ and unique maximum matching $A(w)$
    (`\label{fig:3dm-vertex-gadget}`): `ptA`, `ptB`, `setA`, `setB`, `vertexPath`,
    `card_vertexPath`, `isAxisPointMatching_setA`, `isAxisPointMatching_setB`,
    `card_inter_vertexPath_le`, `inter_vertexPath_eq_setA_of_card`.
  - Edge gadget inner points and endpoint conflict bounds (`\label{fig:3dm-edge-gadget}`):
    `slot`, `orderedEdges`, `card_orderedEdges_eq_edgeFinset`, `ptI1`, `ptI2`, `ptI3`, `ptI4`,
    `edgeInner`, `card_edgeInner`, `card_inter_edgeInner_le`,
    `card_inter_edgeInner_le_one_of_endpoints_mem`.
  - Reduction equivalence between $(3, 1)$-hypergraph matching and independent set:
    `reductionPoints`, `reductionPointsReal`, `card_reductionPoints`,
    `exists_isAxisPointMatching_reductionPoints_iff`,
    `exists_isAxisPointMatching_reductionPointsReal_iff`,
    `exists_isAxisPointMatching_reductionPoints_sq_iff`,
    `exists_isAxisPointMatching_reductionPointsReal_sq_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2111_13555

/-! ### 1. 3D Axis-Parallel Point-Line Matching -/

section AxisMatching

/-- Two points $p, q \in \alpha^3$ share an axis-parallel line if they agree on all coordinates
outside at most one coordinate axis $i \in \{0, 1, 2\}$. -/
def ShareAxisLine {α : Type*} (p q : Fin 3 → α) : Prop :=
  ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → p j = q j

lemma shareAxisLine_def {α : Type*} (p q : Fin 3 → α) :
    ShareAxisLine p q = ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → p j = q j := rfl

/-- Every point in $\alpha^3$ shares an axis-parallel line with itself. -/
theorem shareAxisLine_refl {α : Type*} (p : Fin 3 → α) : ShareAxisLine p p := ⟨0, fun _ _ ↦ rfl⟩

/-- Sharing an axis-parallel line in $\alpha^3$ is symmetric. -/
theorem shareAxisLine_symm {α : Type*} {p q : Fin 3 → α} (h : ShareAxisLine p q) :
    ShareAxisLine q p := let ⟨i, hi⟩ := h; ⟨i, fun j hj ↦ (hi j hj).symm⟩

/-- Two points in $\alpha^3$ share an axis-parallel line if and only if they agree on at least two
of the three coordinates $0, 1, 2$. -/
theorem shareAxisLine_iff {α : Type*} {p q : Fin 3 → α} :
    ShareAxisLine p q ↔
      (p 1 = q 1 ∧ p 2 = q 2) ∨ (p 0 = q 0 ∧ p 2 = q 2) ∨ (p 0 = q 0 ∧ p 1 = q 1) := by
  rw [shareAxisLine_def]; refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i
    · exact Or.inl ⟨hi 1 (by decide), hi 2 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hi 0 (by decide), hi 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hi 0 (by decide), hi 1 (by decide)⟩)
  · rintro (⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩)
    · exact ⟨0, fun j hj ↦ by fin_cases j; exacts [False.elim (hj rfl), h1, h2]⟩
    · exact ⟨1, fun j hj ↦ by fin_cases j; exacts [h0, False.elim (hj rfl), h2]⟩
    · exact ⟨2, fun j hj ↦ by fin_cases j; exacts [h0, h1, False.elim (hj rfl)]⟩

/-- A finite subset $M \subseteq P$ of $\alpha^3$ is an axis-parallel point matching in $P$ if no
two distinct points of $M$ lie on a common axis-parallel line. -/
def IsAxisPointMatching {α : Type*} (P M : Finset (Fin 3 → α)) : Prop :=
  M ⊆ P ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ShareAxisLine p q
lemma isAxisPointMatching_def {α : Type*} (P M : Finset (Fin 3 → α)) :
    IsAxisPointMatching P M = (M ⊆ P ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ShareAxisLine p q) := rfl
@[simp, grind =] lemma isAxisPointMatching_iff {α : Type*} {P M : Finset (Fin 3 → α)} :
    IsAxisPointMatching P M ↔ M ⊆ P ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → ¬ShareAxisLine p q := Iff.rfl

/-- An axis-parallel point matching $M$ in $P$ remains an axis-parallel point matching when
restricted to any subset $M' \subseteq M$. -/
theorem IsAxisPointMatching.subset {α : Type*} {P M M' : Finset (Fin 3 → α)}
    (hM : IsAxisPointMatching P M) (hM' : M' ⊆ M) : IsAxisPointMatching P M' :=
  ⟨hM'.trans hM.1, fun p hp q hq hne ↦ hM.2 p (hM' hp) q (hM' hq) hne⟩

/-- Every axis-parallel point matching $M$ in $P$ is contained in $P$. -/
lemma IsAxisPointMatching.subset_ground {α : Type*} {P M : Finset (Fin 3 → α)}
    (hM : IsAxisPointMatching P M) : M ⊆ P := hM.1

/-- An axis-parallel point matching in $P$ remains an axis-parallel point matching in any superset
$P' \supseteq P$. -/
theorem IsAxisPointMatching.mono {α : Type*} {P P' M : Finset (Fin 3 → α)}
    (hM : IsAxisPointMatching P M) (hPP' : P ⊆ P') : IsAxisPointMatching P' M :=
  ⟨hM.1.trans hPP', hM.2⟩

/-- Coordinatewise inclusion of integer grid points $\mathbb{N}^3$ into $\mathbb{R}^3$. -/
def natPtToReal (p : Fin 3 → ℕ) : Fin 3 → ℝ := fun i ↦ (p i : ℝ)
lemma natPtToReal_def (p : Fin 3 → ℕ) : natPtToReal p = fun i ↦ (p i : ℝ) := rfl
@[simp, grind =] lemma natPtToReal_apply (p : Fin 3 → ℕ) (i : Fin 3) :
    natPtToReal p i = (p i : ℝ) := rfl

/-- The coordinatewise cast `natPtToReal` from $\mathbb{N}^3$ to $\mathbb{R}^3$ is injective. -/
theorem natPtToReal_injective : Function.Injective natPtToReal :=
  fun _ _ hpq ↦ funext fun i ↦ Nat.cast_injective (congr_fun hpq i)

/-- Two points in $\mathbb{N}^3$ share an axis-parallel line after casting to $\mathbb{R}^3$ if and
only if they share an axis-parallel line in $\mathbb{N}^3$. -/
@[simp, grind =] theorem shareAxisLine_natPtToReal_iff {p q : Fin 3 → ℕ} :
    ShareAxisLine (natPtToReal p) (natPtToReal q) ↔ ShareAxisLine p q := by simp [shareAxisLine_iff]

/-- For a subset $M \subseteq P$ in $\mathbb{N}^3$, its image under `natPtToReal` is an
axis-parallel point matching in $P.\mathrm{image}(\mathrm{natPtToReal})$ if and only if $M$ is an
axis-parallel point matching in $P$. -/
theorem isAxisPointMatching_image_natPtToReal_iff [DecidableEq (Fin 3 → ℝ)]
    {P M : Finset (Fin 3 → ℕ)} :
    IsAxisPointMatching (P.image natPtToReal) (M.image natPtToReal) ↔ IsAxisPointMatching P M := by
  rw [isAxisPointMatching_iff, isAxisPointMatching_iff,
    Finset.image_subset_image_iff natPtToReal_injective]
  refine and_congr_right' ⟨fun h p hp q hq hne hs ↦ ?_, fun h p' hp' q' hq' hne hs ↦ ?_⟩
  · exact h _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
      (fun heq ↦ hne (natPtToReal_injective heq)) (shareAxisLine_natPtToReal_iff.mpr hs)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    exact h p hp q hq (fun heq ↦ hne (congrArg natPtToReal heq))
      (shareAxisLine_natPtToReal_iff.mp hs)

/-- Existence of an axis-parallel point matching of size at least $t$ in the real image
$P.\mathrm{image}(\mathrm{natPtToReal})$ is equivalent to existence of an axis-parallel point
matching of size at least $t$ in $P$. -/
theorem exists_isAxisPointMatching_image_natPtToReal_iff [DecidableEq (Fin 3 → ℝ)]
    {P : Finset (Fin 3 → ℕ)} {t : ℕ} :
    (∃ M' : Finset (Fin 3 → ℝ), IsAxisPointMatching (P.image natPtToReal) M' ∧ t ≤ M'.card) ↔
      (∃ M : Finset (Fin 3 → ℕ), IsAxisPointMatching P M ∧ t ≤ M.card) := by
  refine ⟨fun ⟨M', hM', ht⟩ ↦ ?_, fun ⟨M, hM, ht⟩ ↦ ?_⟩
  · obtain ⟨M, _, rfl⟩ := Finset.subset_image_iff.mp hM'.1
    exact ⟨M, isAxisPointMatching_image_natPtToReal_iff.mp hM', by
      rwa [Finset.card_image_of_injective _ natPtToReal_injective] at ht⟩
  · exact ⟨M.image natPtToReal, isAxisPointMatching_image_natPtToReal_iff.mpr hM, by
      rwa [Finset.card_image_of_injective _ natPtToReal_injective]⟩

end AxisMatching

/-! ### 2. Explicit 3D Gadget Construction -/

section Gadgets

/-- Index slot in $\{0, \dots, n - 2\}$ assigned at vertex $w$ to another vertex `other ≠ w`. -/
def slot {n : ℕ} (w other : Fin n) : ℕ := if other.1 < w.1 then other.1 else other.1 - 1
lemma slot_def {n : ℕ} (w other : Fin n) :
    slot w other = if other.1 < w.1 then other.1 else other.1 - 1 := rfl

/-- For any two distinct vertices `other ≠ w` in `Fin n`, `slot w other < n - 1`. -/
theorem slot_lt {n : ℕ} {w other : Fin n} (hne : other ≠ w) : slot w other < n - 1 := by
  have hne_val : other.1 ≠ w.1 := Fin.val_ne_of_ne hne
  rw [slot_def]; split_ifs <;> omega

/-- At any fixed vertex $w$, `slot w` is injective on vertices distinct from $w$. -/
theorem slot_injective {n : ℕ} {w other₁ other₂ : Fin n}
    (h1 : other₁ ≠ w) (h2 : other₂ ≠ w) (heq : slot w other₁ = slot w other₂) :
    other₁ = other₂ := by
  have h1v : other₁.1 ≠ w.1 := Fin.val_ne_of_ne h1
  have h2v : other₂.1 ≠ w.1 := Fin.val_ne_of_ne h2
  rw [slot_def, slot_def] at heq; apply Fin.ext; split_ifs at heq <;> omega

/-- Type-A point $i$ on the vertex path gadget of $w \in \mathrm{Fin}\, n$. -/
def ptA (n : ℕ) (w : Fin n) (i : ℕ) : Fin 3 → ℕ := ![w.1 * n + i, w.1 * n + i, w.1]
lemma ptA_def (n : ℕ) (w : Fin n) (i : ℕ) : ptA n w i = ![w.1 * n + i, w.1 * n + i, w.1] := rfl
@[simp, grind =] lemma ptA_zero (n : ℕ) (w : Fin n) (i : ℕ) : ptA n w i 0 = w.1 * n + i := rfl
@[simp, grind =] lemma ptA_one (n : ℕ) (w : Fin n) (i : ℕ) : ptA n w i 1 = w.1 * n + i := rfl
@[simp, grind =] lemma ptA_two (n : ℕ) (w : Fin n) (i : ℕ) : ptA n w i 2 = w.1 := rfl

/-- Type-B point $j$ on the vertex path gadget of $w \in \mathrm{Fin}\, n$. -/
def ptB (n : ℕ) (w : Fin n) (j : ℕ) : Fin 3 → ℕ := ![w.1 * n + j, w.1 * n + j + 1, w.1]
lemma ptB_def (n : ℕ) (w : Fin n) (j : ℕ) :
    ptB n w j = ![w.1 * n + j, w.1 * n + j + 1, w.1] := rfl
@[simp, grind =] lemma ptB_zero (n : ℕ) (w : Fin n) (j : ℕ) : ptB n w j 0 = w.1 * n + j := rfl
@[simp, grind =] lemma ptB_one (n : ℕ) (w : Fin n) (j : ℕ) : ptB n w j 1 = w.1 * n + j + 1 := rfl
@[simp, grind =] lemma ptB_two (n : ℕ) (w : Fin n) (j : ℕ) : ptB n w j 2 = w.1 := rfl

private lemma ptA_injective (n : ℕ) (w : Fin n) : Function.Injective (ptA n w) :=
  fun _ _ h ↦ Nat.add_left_cancel (congr_fun h 0)
private lemma ptB_injective (n : ℕ) (w : Fin n) : Function.Injective (ptB n w) :=
  fun _ _ h ↦ Nat.add_left_cancel (congr_fun h 0)
private lemma ptA_ne_ptB (n : ℕ) (w : Fin n) (i j : ℕ) : ptA n w i ≠ ptB n w j := fun h ↦ by
  have h0 : w.1 * n + i = w.1 * n + j := congr_fun h 0
  have h1 : w.1 * n + i = w.1 * n + j + 1 := congr_fun h 1; omega

/-- The set $A(w)$ of $n - 1$ type-A points of vertex $w \in \mathrm{Fin}\, n$. -/
def setA (n : ℕ) (w : Fin n) : Finset (Fin 3 → ℕ) := (Finset.range (n - 1)).image (ptA n w)
lemma setA_def (n : ℕ) (w : Fin n) : setA n w = (Finset.range (n - 1)).image (ptA n w) := rfl
@[simp, grind =] lemma mem_setA_iff {n : ℕ} {w : Fin n} {p : Fin 3 → ℕ} :
    p ∈ setA n w ↔ ∃ i < n - 1, ptA n w i = p := by simp [setA_def]

/-- The set $B(w)$ of $n - 2$ type-B points of vertex $w \in \mathrm{Fin}\, n$. -/
def setB (n : ℕ) (w : Fin n) : Finset (Fin 3 → ℕ) := (Finset.range (n - 2)).image (ptB n w)
lemma setB_def (n : ℕ) (w : Fin n) : setB n w = (Finset.range (n - 2)).image (ptB n w) := rfl
@[simp, grind =] lemma mem_setB_iff {n : ℕ} {w : Fin n} {p : Fin 3 → ℕ} :
    p ∈ setB n w ↔ ∃ j < n - 2, ptB n w j = p := by simp [setB_def]

/-- The vertex path point set $P(w) = A(w) \cup B(w)$ of vertex $w \in \mathrm{Fin}\, n$. -/
def vertexPath (n : ℕ) (w : Fin n) : Finset (Fin 3 → ℕ) := setA n w ∪ setB n w
lemma vertexPath_def (n : ℕ) (w : Fin n) : vertexPath n w = setA n w ∪ setB n w := rfl
@[simp, grind =] lemma mem_vertexPath_iff {n : ℕ} {w : Fin n} {p : Fin 3 → ℕ} :
    p ∈ vertexPath n w ↔ p ∈ setA n w ∨ p ∈ setB n w := by rw [vertexPath_def, Finset.mem_union]

/-- The set $A(w)$ has cardinality $n - 1$. -/
@[simp] theorem card_setA (n : ℕ) (w : Fin n) : (setA n w).card = n - 1 := by
  rw [setA_def, Finset.card_image_of_injective _ (ptA_injective n w), Finset.card_range]

/-- The set $B(w)$ has cardinality $n - 2$. -/
@[simp] theorem card_setB (n : ℕ) (w : Fin n) : (setB n w).card = n - 2 := by
  rw [setB_def, Finset.card_image_of_injective _ (ptB_injective n w), Finset.card_range]

/-- For every vertex $w$, the sets $A(w)$ and $B(w)$ are disjoint. -/
theorem disjoint_setA_setB (n : ℕ) (w : Fin n) : Disjoint (setA n w) (setB n w) := by
  rw [Finset.disjoint_left]; rintro p hpA hpB
  obtain ⟨i, -, rfl⟩ := mem_setA_iff.mp hpA; obtain ⟨j, -, hj⟩ := mem_setB_iff.mp hpB
  exact ptA_ne_ptB n w i j hj.symm

/-- The vertex path $P(w)$ has cardinality $(n - 1) + (n - 2)$. -/
@[simp] theorem card_vertexPath (n : ℕ) (w : Fin n) : (vertexPath n w).card = (n - 1) + (n - 2) :=
  by rw [vertexPath_def, Finset.card_union_of_disjoint (disjoint_setA_setB n w), card_setA,
    card_setB]

/-- The set $A(w)$ forms an axis-parallel point matching in $P(w)$. -/
theorem isAxisPointMatching_setA (n : ℕ) (w : Fin n) :
    IsAxisPointMatching (vertexPath n w) (setA n w) := by
  rw [isAxisPointMatching_iff, vertexPath_def]
  refine ⟨Finset.subset_union_left, fun p hp q hq hne hshare ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_setA_iff.mp hp; obtain ⟨j, -, rfl⟩ := mem_setA_iff.mp hq
  have hij : i ≠ j := fun h ↦ hne (congrArg (ptA n w) h)
  rw [shareAxisLine_iff] at hshare; simp only [ptA_zero, ptA_one, ptA_two] at hshare; omega

/-- The set $B(w)$ forms an axis-parallel point matching in $P(w)$. -/
theorem isAxisPointMatching_setB (n : ℕ) (w : Fin n) :
    IsAxisPointMatching (vertexPath n w) (setB n w) := by
  rw [isAxisPointMatching_iff, vertexPath_def]
  refine ⟨Finset.subset_union_right, fun p hp q hq hne hshare ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_setB_iff.mp hp; obtain ⟨j, -, rfl⟩ := mem_setB_iff.mp hq
  have hij : i ≠ j := fun h ↦ hne (congrArg (ptB n w) h)
  rw [shareAxisLine_iff] at hshare; simp only [ptB_zero, ptB_one, ptB_two] at hshare; omega

private def slice (n : ℕ) (w : Fin n) (i : ℕ) : Finset (Fin 3 → ℕ) :=
  if i < n - 2 then {ptA n w i, ptB n w i} else {ptA n w i}

private lemma mem_slice_coords {n : ℕ} {w : Fin n} {i : ℕ} {p : Fin 3 → ℕ}
    (hp : p ∈ slice n w i) : p 0 = w.1 * n + i ∧ p 2 = w.1 := by
  dsimp only [slice] at hp; split_ifs at hp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> simp
  · rw [Finset.mem_singleton.mp hp]; simp

private lemma pairwiseDisjoint_inter_slice (M : Finset (Fin 3 → ℕ)) (n : ℕ) (w : Fin n) :
    (Finset.range (n - 1) : Set ℕ).PairwiseDisjoint (fun i ↦ M ∩ slice n w i) := by
  intro i _ j _ hij; change Disjoint (M ∩ slice n w i) (M ∩ slice n w j)
  rw [Finset.disjoint_left]; intro p hpi hpj
  have hi := (mem_slice_coords (Finset.mem_inter.mp hpi).2).1
  have hj := (mem_slice_coords (Finset.mem_inter.mp hpj).2).1; omega

private lemma biUnion_slice_eq_vertexPath (n : ℕ) (w : Fin n) :
    (Finset.range (n - 1)).biUnion (slice n w) = vertexPath n w := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_range, mem_vertexPath_iff, mem_setA_iff,
    mem_setB_iff]
  refine ⟨fun ⟨i, hi, hp⟩ ↦ ?_, ?_⟩
  · dsimp only [slice] at hp; split_ifs at hp with hi2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl; exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi2, rfl⟩]
    · exact Or.inl ⟨i, hi, (Finset.mem_singleton.mp hp).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨i, hi, ?_⟩; dsimp only [slice]; split_ifs <;> simp
    · refine ⟨j, by omega, ?_⟩
      dsimp only [slice]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)]; simp

private lemma card_inter_pair_le_one {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) {a b : Fin 3 → ℕ} (hshare : ShareAxisLine a b) :
    (M ∩ {a, b}).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro p q hp hq; by_contra hne
  rw [Finset.mem_inter] at hp hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp.2 with rfl | rfl <;> rcases hq.2 with rfl | rfl
  · exact hne rfl
  · exact hM.2 _ hp.1 _ hq.1 hne hshare
  · exact hM.2 _ hp.1 _ hq.1 hne (shareAxisLine_symm hshare)
  · exact hne rfl

private lemma card_inter_slice_le_one {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) (n : ℕ) (w : Fin n) (i : ℕ) : (M ∩ slice n w i).card ≤ 1 := by
  rw [Finset.card_le_one_iff]; intro p q hp hq; by_contra hne; rw [Finset.mem_inter] at hp hq
  have hp0 := mem_slice_coords hp.2; have hq0 := mem_slice_coords hq.2
  exact hM.2 p hp.1 q hq.1 hne
    (shareAxisLine_iff.mpr (Or.inr (Or.inl ⟨hp0.1.trans hq0.1.symm, hp0.2.trans hq0.2.symm⟩)))

/-- Any axis-parallel point matching $M$ intersects the vertex path $P(w)$ in at most $n - 1$
points. -/
theorem card_inter_vertexPath_le {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) (n : ℕ) (w : Fin n) : (M ∩ vertexPath n w).card ≤ n - 1 := by
  rw [← biUnion_slice_eq_vertexPath, Finset.inter_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_inter_slice M n w)]
  exact (Finset.sum_le_sum fun i _ ↦ card_inter_slice_le_one hM n w i).trans_eq (by simp)

/-- If an axis-parallel point matching $M$ intersects $P(w)$ in $n - 1$ points, then
$M \cap P(w) = A(w)$: $A(w)$ is the unique maximum matching of $P(w)$. -/
theorem inter_vertexPath_eq_setA_of_card {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) {n : ℕ} {w : Fin n}
    (hcard : (M ∩ vertexPath n w).card = n - 1) : M ∩ vertexPath n w = setA n w := by
  have hsum : ∑ i ∈ Finset.range (n - 1), (M ∩ slice n w i).card =
      ∑ _i ∈ Finset.range (n - 1), 1 := by
    rw [← Finset.card_biUnion (pairwiseDisjoint_inter_slice M n w), ← Finset.inter_biUnion,
      biUnion_slice_eq_vertexPath, hcard]; simp
  have hone : ∀ i < n - 1, (M ∩ slice n w i).card = 1 := fun i hi ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ card_inter_slice_le_one hM n w j).mp hsum i
      (Finset.mem_range.mpr hi)
  have hptA_mem : ∀ k ≤ n - 1, ∀ i < n - 1, n - 1 - k ≤ i → ptA n w i ∈ M := by
    intro k; induction k with
    | zero => intro _ i hi hge; omega
    | succ k ih =>
      intro hk i hi hge; by_cases hgt : n - 1 - k ≤ i
      · exact ih (by omega) i hi hgt
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hone i hi)
        have hp_mem : p ∈ M ∩ slice n w i := hp ▸ Finset.mem_singleton_self p
        rw [Finset.mem_inter] at hp_mem; dsimp only [slice] at hp_mem; split_ifs at hp_mem with hi2
        · have hsucc_mem : ptA n w (i + 1) ∈ M := ih (by omega) (i + 1) (by omega) (by omega)
          have hp_cases := hp_mem.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_cases
          rcases hp_cases with rfl | rfl
          · exact hp_mem.1
          · exact False.elim (hM.2 (ptB n w i) hp_mem.1 (ptA n w (i + 1)) hsucc_mem
              (ptA_ne_ptB n w (i + 1) i).symm
              (shareAxisLine_iff.mpr (Or.inl ⟨by simp [Nat.add_assoc], by simp⟩)))
        · exact (Finset.mem_singleton.mp hp_mem.2) ▸ hp_mem.1
  have hsub : setA n w ⊆ M ∩ vertexPath n w := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := mem_setA_iff.mp hp
    exact Finset.mem_inter.mpr ⟨hptA_mem (n - 1) le_rfl i hi (by omega),
      mem_vertexPath_iff.mpr (Or.inl hp)⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_setA])).symm

/-! ### 3. Edge Gadget Inner Points -/

/-- The oriented edges $(u, v)$ of $G$ satisfying $u < v$. -/
def orderedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)

lemma orderedEdges_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    orderedEdges G = Finset.univ.filter (fun p ↦ p.1.1 < p.2.1 ∧ G.Adj p.1 p.2) := rfl
@[simp, grind =] lemma mem_orderedEdges_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : Fin n × Fin n} : p ∈ orderedEdges G ↔ p.1.1 < p.2.1 ∧ G.Adj p.1 p.2 := by
  simp [orderedEdges_def]

/-- The number of oriented edges in `orderedEdges G` equals `G.edgeFinset.card`. -/
@[simp] theorem card_orderedEdges_eq_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (orderedEdges G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ G.mem_edgeFinset.mpr (mem_orderedEdges_iff.mp hp).2) ?_ ?_
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    have h1 : u₁.1 < v₁.1 := (mem_orderedEdges_iff.mp hp₁).1
    have h2 : u₂.1 < v₂.1 := (mem_orderedEdges_iff.mp hp₂).1
    rcases Sym2.eq_iff.mp (show s(u₁, v₁) = s(u₂, v₂) from heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · omega
  · intro e he; refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hadj : G.Adj u v := G.mem_edgeFinset.mp huv
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hgt
    · exact ⟨(u, v), mem_orderedEdges_iff.mpr ⟨hlt, hadj⟩, rfl⟩
    · exact ⟨(v, u), mem_orderedEdges_iff.mpr ⟨hgt, hadj.symm⟩, Sym2.eq_swap⟩

/-- First inner point of the edge gadget for $(u, v)$, sharing a $z$-parallel line with
`ptA n u (slot u v)`. -/
def ptI1 (n : ℕ) (u v : Fin n) : Fin 3 → ℕ :=
  ![u.1 * n + slot u v, u.1 * n + slot u v, n + (u.1 * n + v.1)]
lemma ptI1_def (n : ℕ) (u v : Fin n) :
    ptI1 n u v = ![u.1 * n + slot u v, u.1 * n + slot u v, n + (u.1 * n + v.1)] := rfl
@[simp, grind =] lemma ptI1_zero (n : ℕ) (u v : Fin n) : ptI1 n u v 0 = u.1 * n + slot u v := rfl
@[simp, grind =] lemma ptI1_one (n : ℕ) (u v : Fin n) : ptI1 n u v 1 = u.1 * n + slot u v := rfl
@[simp, grind =] lemma ptI1_two (n : ℕ) (u v : Fin n) : ptI1 n u v 2 = n + (u.1 * n + v.1) := rfl

/-- Second inner point of the edge gadget for $(u, v)$, sharing an $x$-parallel line with
`ptI1 n u v` and a $y$-parallel line with `ptI3 n u v`. -/
def ptI2 (n : ℕ) (u v : Fin n) : Fin 3 → ℕ :=
  ![n * n + (u.1 * n + v.1), u.1 * n + slot u v, n + (u.1 * n + v.1)]
lemma ptI2_def (n : ℕ) (u v : Fin n) :
    ptI2 n u v = ![n * n + (u.1 * n + v.1), u.1 * n + slot u v, n + (u.1 * n + v.1)] := rfl
@[simp, grind =] lemma ptI2_zero (n : ℕ) (u v : Fin n) :
    ptI2 n u v 0 = n * n + (u.1 * n + v.1) := rfl
@[simp, grind =] lemma ptI2_one (n : ℕ) (u v : Fin n) : ptI2 n u v 1 = u.1 * n + slot u v := rfl
@[simp, grind =] lemma ptI2_two (n : ℕ) (u v : Fin n) : ptI2 n u v 2 = n + (u.1 * n + v.1) := rfl

/-- Third inner point of the edge gadget for $(u, v)$, sharing a $y$-parallel line with
`ptI2 n u v` and an $x$-parallel line with `ptI4 n u v`. -/
def ptI3 (n : ℕ) (u v : Fin n) : Fin 3 → ℕ :=
  ![n * n + (u.1 * n + v.1), v.1 * n + slot v u, n + (u.1 * n + v.1)]
lemma ptI3_def (n : ℕ) (u v : Fin n) :
    ptI3 n u v = ![n * n + (u.1 * n + v.1), v.1 * n + slot v u, n + (u.1 * n + v.1)] := rfl
@[simp, grind =] lemma ptI3_zero (n : ℕ) (u v : Fin n) :
    ptI3 n u v 0 = n * n + (u.1 * n + v.1) := rfl
@[simp, grind =] lemma ptI3_one (n : ℕ) (u v : Fin n) : ptI3 n u v 1 = v.1 * n + slot v u := rfl
@[simp, grind =] lemma ptI3_two (n : ℕ) (u v : Fin n) : ptI3 n u v 2 = n + (u.1 * n + v.1) := rfl

/-- Fourth inner point of the edge gadget for $(u, v)$, sharing a $z$-parallel line with
`ptA n v (slot v u)`. -/
def ptI4 (n : ℕ) (u v : Fin n) : Fin 3 → ℕ :=
  ![v.1 * n + slot v u, v.1 * n + slot v u, n + (u.1 * n + v.1)]
lemma ptI4_def (n : ℕ) (u v : Fin n) :
    ptI4 n u v = ![v.1 * n + slot v u, v.1 * n + slot v u, n + (u.1 * n + v.1)] := rfl
@[simp, grind =] lemma ptI4_zero (n : ℕ) (u v : Fin n) : ptI4 n u v 0 = v.1 * n + slot v u := rfl
@[simp, grind =] lemma ptI4_one (n : ℕ) (u v : Fin n) : ptI4 n u v 1 = v.1 * n + slot v u := rfl
@[simp, grind =] lemma ptI4_two (n : ℕ) (u v : Fin n) : ptI4 n u v 2 = n + (u.1 * n + v.1) := rfl

/-- The $4$-element set of inner points of the edge gadget for $(u, v)$. -/
def edgeInner (n : ℕ) (u v : Fin n) : Finset (Fin 3 → ℕ) :=
  {ptI1 n u v, ptI2 n u v, ptI3 n u v, ptI4 n u v}
lemma edgeInner_def (n : ℕ) (u v : Fin n) :
    edgeInner n u v = {ptI1 n u v, ptI2 n u v, ptI3 n u v, ptI4 n u v} := rfl
@[simp, grind =] lemma mem_edgeInner_iff {n : ℕ} {u v : Fin n} {p : Fin 3 → ℕ} :
    p ∈ edgeInner n u v ↔
      p = ptI1 n u v ∨ p = ptI2 n u v ∨ p = ptI3 n u v ∨ p = ptI4 n u v := by simp [edgeInner_def]

private lemma fin_mul_add_lt_sq {n : ℕ} (w : Fin n) {i : ℕ} (hi : i < n) : w.1 * n + i < n * n := by
  have hexp : w.1 * n + n ≤ n * n := by simpa [Nat.add_mul] using Nat.mul_le_mul_right n w.2
  omega

private lemma slot_coord_injective {n : ℕ} {w₁ w₂ : Fin n} {i₁ i₂ : ℕ}
    (hi₁ : i₁ < n) (hi₂ : i₂ < n) (h : w₁.1 * n + i₁ = w₂.1 * n + i₂) : w₁ = w₂ ∧ i₁ = i₂ := by
  have hw_eq : w₁.1 = w₂.1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hexp : w₁.1 * n + n ≤ w₂.1 * n := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right n hlt
      omega
    · have hexp : w₂.1 * n + n ≤ w₁.1 * n := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right n hgt
      omega
  rw [hw_eq] at h; exact ⟨Fin.ext hw_eq, Nat.add_left_cancel h⟩

private lemma prod_index_injective {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (h : u₁.1 * n + v₁.1 = u₂.1 * n + v₂.1) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨hu, hv⟩ := slot_coord_injective v₁.2 v₂.2 h; exact ⟨hu, Fin.ext hv⟩

private lemma slot_coord_lt_sq {n : ℕ} {w other : Fin n} (hne : other ≠ w) :
    w.1 * n + slot w other < n * n := fin_mul_add_lt_sq w ((slot_lt hne).trans_le (Nat.sub_le n 1))

private lemma slot_coord_ne_of_ne {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    u.1 * n + slot u v ≠ v.1 * n + slot v u :=
  fun h ↦ huv (slot_coord_injective ((slot_lt huv.symm).trans_le (Nat.sub_le n 1))
    ((slot_lt huv).trans_le (Nat.sub_le n 1)) h).1

/-- For $u < v$, the inner points `ptI1 n u v` and `ptI2 n u v` are distinct. -/
theorem ptI1_ne_ptI2 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI1 n u v ≠ ptI2 n u v := fun h ↦
  ne_of_lt ((slot_coord_lt_sq (Fin.ne_of_gt huv)).trans_le (Nat.le_add_right _ _)) (congr_fun h 0)
/-- For $u < v$, the inner points `ptI1 n u v` and `ptI3 n u v` are distinct. -/
theorem ptI1_ne_ptI3 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI1 n u v ≠ ptI3 n u v := fun h ↦
  ne_of_lt ((slot_coord_lt_sq (Fin.ne_of_gt huv)).trans_le (Nat.le_add_right _ _)) (congr_fun h 0)
/-- For $u < v$, the inner points `ptI1 n u v` and `ptI4 n u v` are distinct. -/
theorem ptI1_ne_ptI4 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI1 n u v ≠ ptI4 n u v := fun h ↦
  slot_coord_ne_of_ne (Fin.ne_of_lt huv) (congr_fun h 0)
/-- For $u < v$, the inner points `ptI2 n u v` and `ptI3 n u v` are distinct. -/
theorem ptI2_ne_ptI3 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI2 n u v ≠ ptI3 n u v := fun h ↦
  slot_coord_ne_of_ne (Fin.ne_of_lt huv) (congr_fun h 1)
/-- For $u < v$, the inner points `ptI2 n u v` and `ptI4 n u v` are distinct. -/
theorem ptI2_ne_ptI4 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI2 n u v ≠ ptI4 n u v := fun h ↦
  ne_of_gt ((slot_coord_lt_sq (Fin.ne_of_lt huv)).trans_le (Nat.le_add_right _ _)) (congr_fun h 0)
/-- For $u < v$, the inner points `ptI3 n u v` and `ptI4 n u v` are distinct. -/
theorem ptI3_ne_ptI4 {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : ptI3 n u v ≠ ptI4 n u v := fun h ↦
  ne_of_gt ((slot_coord_lt_sq (Fin.ne_of_lt huv)).trans_le (Nat.le_add_right _ _)) (congr_fun h 0)

/-- For $u < v$, the inner edge gadget `edgeInner n u v` has cardinality $4$. -/
theorem card_edgeInner {n : ℕ} {u v : Fin n} (huv : u.1 < v.1) : (edgeInner n u v).card = 4 := by
  rw [edgeInner_def]
  have h1 : ptI1 n u v ∉ ({ptI2 n u v, ptI3 n u v, ptI4 n u v} : Finset (Fin 3 → ℕ)) := by
    simp [ptI1_ne_ptI2 huv, ptI1_ne_ptI3 huv, ptI1_ne_ptI4 huv]
  have h2 : ptI2 n u v ∉ ({ptI3 n u v, ptI4 n u v} : Finset (Fin 3 → ℕ)) := by
    simp [ptI2_ne_ptI3 huv, ptI2_ne_ptI4 huv]
  have h3 : ptI3 n u v ∉ ({ptI4 n u v} : Finset (Fin 3 → ℕ)) := by simp [ptI3_ne_ptI4 huv]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

/-- Any axis-parallel point matching $M$ contains at most $2$ inner points of any edge gadget. -/
theorem card_inter_edgeInner_le {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) (n : ℕ) (u v : Fin n) : (M ∩ edgeInner n u v).card ≤ 2 := by
  have hunion : edgeInner n u v = {ptI1 n u v, ptI2 n u v} ∪ {ptI3 n u v, ptI4 n u v} := by
    ext p; simp only [mem_edgeInner_iff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hunion, Finset.inter_union_distrib_left]
  have h12 : ShareAxisLine (ptI1 n u v) (ptI2 n u v) := shareAxisLine_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have h34 : ShareAxisLine (ptI3 n u v) (ptI4 n u v) := shareAxisLine_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (card_inter_pair_le_one hM h12) (card_inter_pair_le_one hM h34))

private lemma notMem_of_ptA_mem {P M : Finset (Fin 3 → ℕ)} (hM : IsAxisPointMatching P M)
    {n : ℕ} {w : Fin n} {i : ℕ} {q : Fin 3 → ℕ}
    (hw : ptA n w i ∈ M) (hq0 : q 0 = w.1 * n + i) (hq1 : q 1 = w.1 * n + i) (hq2 : n ≤ q 2) :
    q ∉ M := fun hq ↦
  hM.2 q hq (ptA n w i) hw (fun heq ↦ ne_of_gt (w.2.trans_le hq2) (by simpa using congr_fun heq 2))
    (shareAxisLine_iff.mpr (Or.inr (Or.inr ⟨hq0, hq1⟩)))

/-- If both endpoint type-A points `ptA n u (slot u v)` and `ptA n v (slot v u)` belong to an
axis-parallel point matching $M$, then $M$ contains at most $1$ inner point of `edgeInner n u v`. -/
theorem card_inter_edgeInner_le_one_of_endpoints_mem {P M : Finset (Fin 3 → ℕ)}
    (hM : IsAxisPointMatching P M) {n : ℕ} {u v : Fin n}
    (hu : ptA n u (slot u v) ∈ M) (hv : ptA n v (slot v u) ∈ M) :
    (M ∩ edgeInner n u v).card ≤ 1 := by
  have hnot1 : ptI1 n u v ∉ M := notMem_of_ptA_mem hM hu rfl rfl (Nat.le_add_right _ _)
  have hnot4 : ptI4 n u v ∉ M := notMem_of_ptA_mem hM hv rfl rfl (Nat.le_add_right _ _)
  have hsub : M ∩ edgeInner n u v ⊆ M ∩ {ptI2 n u v, ptI3 n u v} := fun p hp ↦ by
    rw [Finset.mem_inter] at hp ⊢; refine ⟨hp.1, ?_⟩
    rcases mem_edgeInner_iff.mp hp.2 with rfl | rfl | rfl | rfl
    · exact False.elim (hnot1 hp.1)
    · simp
    · simp
    · exact False.elim (hnot4 hp.1)
  have h23 : ShareAxisLine (ptI2 n u v) (ptI3 n u v) :=
    shareAxisLine_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  exact (Finset.card_le_card hsub).trans (card_inter_pair_le_one hM h23)

/-! ### 4. Full Point Set, Disjointness, Coordinate Bounds, and Main Equivalence -/

/-- The full 3D integer point set $P(G) \subseteq \mathbb{N}^3$ constructed from a simple graph
$G$ on $\mathrm{Fin}\, n$ by taking the union of all vertex path gadgets and all inner edge
gadgets. -/
def reductionPoints {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin 3 → ℕ) :=
  (Finset.univ.biUnion (vertexPath n)) ∪ ((orderedEdges G).biUnion fun e ↦ edgeInner n e.1 e.2)
lemma reductionPoints_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    reductionPoints G = (Finset.univ.biUnion (vertexPath n)) ∪
      ((orderedEdges G).biUnion fun e ↦ edgeInner n e.1 e.2) := rfl
@[simp, grind =] lemma mem_reductionPoints_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {p : Fin 3 → ℕ} : p ∈ reductionPoints G ↔
      (∃ w : Fin n, p ∈ vertexPath n w) ∨ ∃ e ∈ orderedEdges G, p ∈ edgeInner n e.1 e.2 := by
  simp [reductionPoints_def]

/-- The full 3D real point set $P_{\mathbb{R}}(G) \subseteq \mathbb{R}^3$ obtained by casting
`reductionPoints G` into $\mathbb{R}^3$. -/
noncomputable def reductionPointsReal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin 3 → ℝ) := by classical exact (reductionPoints G).image natPtToReal
lemma reductionPointsReal_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableEq (Fin 3 → ℝ)] :
    reductionPointsReal G = (reductionPoints G).image natPtToReal := by
  rw [reductionPointsReal]; convert rfl

private lemma mem_vertexPath_two {n : ℕ} {w : Fin n} {p : Fin 3 → ℕ}
    (hp : p ∈ vertexPath n w) : p 2 = w.1 := by
  rcases mem_vertexPath_iff.mp hp with hpA | hpB
  · obtain ⟨_, -, rfl⟩ := mem_setA_iff.mp hpA; rfl
  · obtain ⟨_, -, rfl⟩ := mem_setB_iff.mp hpB; rfl
private lemma mem_edgeInner_two {n : ℕ} {u v : Fin n} {p : Fin 3 → ℕ}
    (hp : p ∈ edgeInner n u v) : p 2 = n + (u.1 * n + v.1) := by
  rcases mem_edgeInner_iff.mp hp with rfl | rfl | rfl | rfl <;> rfl
/-- Distinct vertices $w_1 \ne w_2$ have disjoint vertex path gadgets. -/
theorem disjoint_vertexPath {n : ℕ} {w₁ w₂ : Fin n} (hne : w₁ ≠ w₂) :
    Disjoint (vertexPath n w₁) (vertexPath n w₂) :=
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne (Fin.ext ((mem_vertexPath_two hp₁).symm.trans (mem_vertexPath_two hp₂)))
/-- The family of vertex path gadgets `vertexPath n` is pairwise disjoint across `Fin n`. -/
theorem pairwiseDisjoint_vertexPath (n : ℕ) :
    ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (vertexPath n) :=
  fun _ _ _ _ hne ↦ disjoint_vertexPath hne
/-- Distinct oriented edges $(u_1, v_1) \ne (u_2, v_2)$ have disjoint inner edge gadgets. -/
theorem disjoint_edgeInner {n : ℕ} {e₁ e₂ : Fin n × Fin n} (hne : e₁ ≠ e₂) :
    Disjoint (edgeInner n e₁.1 e₁.2) (edgeInner n e₂.1 e₂.2) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  obtain ⟨hu, hv⟩ := prod_index_injective
    (Nat.add_left_cancel ((mem_edgeInner_two hp₁).symm.trans (mem_edgeInner_two hp₂)))
  exact hne (Prod.ext hu hv)
/-- The family of inner edge gadgets is pairwise disjoint across `orderedEdges G`. -/
theorem pairwiseDisjoint_edgeInner {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (orderedEdges G : Set (Fin n × Fin n)).PairwiseDisjoint (fun e ↦ edgeInner n e.1 e.2) :=
  fun _ _ _ _ hne ↦ disjoint_edgeInner hne
/-- Every vertex path gadget is disjoint from every inner edge gadget. -/
theorem disjoint_vertexPath_edgeInner (n : ℕ) (w u v : Fin n) :
    Disjoint (vertexPath n w) (edgeInner n u v) :=
  Finset.disjoint_left.mpr fun _ hpw hpe ↦ ne_of_lt (w.2.trans_le (Nat.le_add_right _ _))
    ((mem_vertexPath_two hpw).symm.trans (mem_edgeInner_two hpe))

/-- Coordinate bounds for every point $p \in \mathrm{reductionPoints}(G)$:
$p_0 < 2 n^2$, $p_1 < n^2$, and $p_2 < n + n^2$. -/
theorem reductionPoints_coord_lt {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p : Fin 3 → ℕ} (hp : p ∈ reductionPoints G) :
    p 0 < 2 * n * n ∧ p 1 < n * n ∧ p 2 < n + n * n := by
  have h2sq : 2 * n * n = n * n + n * n := by rw [Nat.two_mul, Nat.add_mul]
  rw [h2sq]; rcases mem_reductionPoints_iff.mp hp with ⟨w, hpw⟩ | ⟨⟨u, v⟩, he, hpe⟩
  · have hw_lt := w.2; rcases mem_vertexPath_iff.mp hpw with hpA | hpB
    · obtain ⟨i, hi, rfl⟩ := mem_setA_iff.mp hpA
      have hlt := fin_mul_add_lt_sq w (hi.trans_le (Nat.sub_le n 1))
      exact ⟨hlt.trans_le (Nat.le_add_right _ _), hlt, hw_lt.trans_le (Nat.le_add_right _ _)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_setB_iff.mp hpB
      have hlt := fin_mul_add_lt_sq w (by omega : j + 1 < n)
      exact ⟨(Nat.lt_succ_self _).trans (hlt.trans_le (Nat.le_add_right _ _)), hlt,
        hw_lt.trans_le (Nat.le_add_right _ _)⟩
  · have huv : u.1 < v.1 := (mem_orderedEdges_iff.mp he).1
    have hu_sl := slot_coord_lt_sq (Fin.ne_of_gt huv)
    have hv_sl := slot_coord_lt_sq (Fin.ne_of_lt huv); have hprod := fin_mul_add_lt_sq u v.2
    rcases mem_edgeInner_iff.mp hpe with rfl | rfl | rfl | rfl
    · exact ⟨hu_sl.trans_le (Nat.le_add_right _ _), hu_sl, Nat.add_lt_add_left hprod n⟩
    · exact ⟨Nat.add_lt_add_left hprod _, hu_sl, Nat.add_lt_add_left hprod n⟩
    · exact ⟨Nat.add_lt_add_left hprod _, hv_sl, Nat.add_lt_add_left hprod n⟩
    · exact ⟨hv_sl.trans_le (Nat.le_add_right _ _), hv_sl, Nat.add_lt_add_left hprod n⟩

private lemma card_biUnion_vertex_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (fv : Fin n → Finset (Fin 3 → ℕ)) (fe : Fin n × Fin n → Finset (Fin 3 → ℕ))
    (hv : ∀ w, fv w ⊆ vertexPath n w) (he : ∀ e, fe e ⊆ edgeInner n e.1 e.2) :
    (Finset.univ.biUnion fv ∪ (orderedEdges G).biUnion fe).card =
      (∑ w : Fin n, (fv w).card) + ∑ e ∈ orderedEdges G, (fe e).card := by
  have hve : Disjoint (Finset.univ.biUnion fv) ((orderedEdges G).biUnion fe) :=
    (Finset.disjoint_biUnion_left _ _ _).mpr fun w _ ↦
      (Finset.disjoint_biUnion_right _ _ _).mpr fun e _ ↦
        (disjoint_vertexPath_edgeInner n w e.1 e.2).mono (hv w) (he e)
  have hdv : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fv :=
    fun w₁ _ w₂ _ hne ↦ (disjoint_vertexPath hne).mono (hv w₁) (hv w₂)
  have hde : (orderedEdges G : Set (Fin n × Fin n)).PairwiseDisjoint fe :=
    fun e₁ _ e₂ _ hne ↦ (disjoint_edgeInner hne).mono (he e₁) (he e₂)
  rw [Finset.card_union_of_disjoint hve, Finset.card_biUnion hdv, Finset.card_biUnion hde]

/-- The total number of points in `reductionPoints G` is $n ((n - 1) + (n - 2)) + 4 |E(G)|$. -/
@[simp] theorem card_reductionPoints {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (reductionPoints G).card = n * ((n - 1) + (n - 2)) + 4 * G.edgeFinset.card := by
  rw [reductionPoints_def, card_biUnion_vertex_edge G _ _ (fun _ ↦ Finset.Subset.rfl)
    (fun _ ↦ Finset.Subset.rfl)]
  have he_sum : ∑ e ∈ orderedEdges G, (edgeInner n e.1 e.2).card = 4 * G.edgeFinset.card := by
    rw [Finset.sum_congr rfl fun e he ↦ card_edgeInner (mem_orderedEdges_iff.mp he).1]
    simp [Nat.mul_comm]
  simp [he_sum]

private def vertexChoice (n : ℕ) (I : Finset (Fin n)) (w : Fin n) : Finset (Fin 3 → ℕ) :=
  if w ∈ I then setA n w else setB n w
private def edgeChoice (n : ℕ) (I : Finset (Fin n)) (e : Fin n × Fin n) : Finset (Fin 3 → ℕ) :=
  if e.2 ∈ I then {ptI1 n e.1 e.2, ptI3 n e.1 e.2} else {ptI2 n e.1 e.2, ptI4 n e.1 e.2}
private def matchingOfIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (I : Finset (Fin n)) : Finset (Fin 3 → ℕ) :=
  (Finset.univ.biUnion (vertexChoice n I)) ∪ ((orderedEdges G).biUnion (edgeChoice n I))
private lemma vertexChoice_subset (n : ℕ) (I : Finset (Fin n)) (w : Fin n) :
    vertexChoice n I w ⊆ vertexPath n w := by
  dsimp only [vertexChoice]; rw [vertexPath_def]
  split_ifs; exacts [Finset.subset_union_left, Finset.subset_union_right]
private lemma edgeChoice_subset (n : ℕ) (I : Finset (Fin n)) (e : Fin n × Fin n) :
    edgeChoice n I e ⊆ edgeInner n e.1 e.2 := by
  dsimp only [edgeChoice]; split_ifs <;>
  · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp
private lemma isAxisPointMatching_vertexChoice (n : ℕ) (I : Finset (Fin n)) (w : Fin n) :
    IsAxisPointMatching (vertexPath n w) (vertexChoice n I w) := by
  dsimp only [vertexChoice]; split_ifs
  exacts [isAxisPointMatching_setA n w, isAxisPointMatching_setB n w]

private lemma isAxisPointMatching_edgeChoice {n : ℕ} (I : Finset (Fin n)) {e : Fin n × Fin n}
    (huv : e.1.1 < e.2.1) : IsAxisPointMatching (edgeInner n e.1 e.2) (edgeChoice n I e) := by
  rcases e with ⟨u, v⟩; have hne_uv : u ≠ v := Fin.ne_of_lt huv
  have hpair : ∀ {a b : Fin 3 → ℕ}, a 0 ≠ b 0 → a 1 ≠ b 1 → ¬ShareAxisLine a b := by
    intro a b h0 h1; rw [shareAxisLine_iff]; tauto
  have h13 : ¬ShareAxisLine (ptI1 n u v) (ptI3 n u v) :=
    hpair (ne_of_lt ((slot_coord_lt_sq hne_uv.symm).trans_le (Nat.le_add_right _ _)))
      (slot_coord_ne_of_ne hne_uv)
  have h24 : ¬ShareAxisLine (ptI2 n u v) (ptI4 n u v) :=
    hpair (ne_of_gt ((slot_coord_lt_sq hne_uv).trans_le (Nat.le_add_right _ _)))
      (slot_coord_ne_of_ne hne_uv)
  refine isAxisPointMatching_iff.mpr ⟨edgeChoice_subset n I (u, v), fun p hp q hq hne hs ↦ ?_⟩
  dsimp only [edgeChoice] at hp hq; split_ifs at hp hq <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hne rfl
    · first | exact h13 hs | exact h24 hs
    · first | exact h13 (shareAxisLine_symm hs) | exact h24 (shareAxisLine_symm hs)
    · exact hne rfl

private lemma mem_vertexPath_coord_zero {n : ℕ} {w : Fin n} {p : Fin 3 → ℕ}
    (hp : p ∈ vertexPath n w) : ∃ i < n, p 0 = w.1 * n + i := by
  rcases mem_vertexPath_iff.mp hp with hpA | hpB
  · obtain ⟨i, hi, rfl⟩ := mem_setA_iff.mp hpA; exact ⟨i, hi.trans_le (Nat.sub_le n 1), rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_setB_iff.mp hpB; exact ⟨j, hj.trans_le (Nat.sub_le n 2), rfl⟩

private lemma not_shareAxisLine_vertexPath_of_ne {n : ℕ} {w₁ w₂ : Fin n} (hne : w₁ ≠ w₂)
    {p q : Fin 3 → ℕ} (hp : p ∈ vertexPath n w₁) (hq : q ∈ vertexPath n w₂) :
    ¬ShareAxisLine p q := by
  intro hshare
  have hz : p 2 ≠ q 2 := by
    rw [mem_vertexPath_two hp, mem_vertexPath_two hq]; exact Fin.val_ne_of_ne hne
  obtain ⟨i, hi, hp0_eq⟩ := mem_vertexPath_coord_zero hp
  obtain ⟨j, hj, hq0_eq⟩ := mem_vertexPath_coord_zero hq
  have hx : p 0 ≠ q 0 := fun h0 ↦
    hne (slot_coord_injective hi hj (hp0_eq.symm.trans (h0.trans hq0_eq))).1
  rw [shareAxisLine_iff] at hshare; tauto

private lemma not_shareAxisLine_vertexChoice_edgeChoice {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n)))
    {w : Fin n} {e : Fin n × Fin n} (he : e ∈ orderedEdges G)
    {p q : Fin 3 → ℕ} (hp : p ∈ vertexChoice n I w) (hq : q ∈ edgeChoice n I e) :
    ¬ShareAxisLine p q := by
  rcases e with ⟨u, v⟩; obtain ⟨-, hadj⟩ := mem_orderedEdges_iff.mp he
  have hne_uv : u ≠ v := hadj.ne
  intro hshare
  have hz : p 2 ≠ q 2 := by
    rw [mem_vertexPath_two (vertexChoice_subset n I w hp),
      mem_edgeInner_two (edgeChoice_subset n I (u, v) hq)]
    exact ne_of_lt (w.2.trans_le (Nat.le_add_right _ _))
  rw [shareAxisLine_iff] at hshare; obtain ⟨hx, hy⟩ : p 0 = q 0 ∧ p 1 = q 1 := by tauto
  have hp_eq : p 0 = p 1 → w ∈ I ∧ ∃ i < n, p = ptA n w i := fun h01 ↦ by
    dsimp only [vertexChoice] at hp; split_ifs at hp with hwI
    · obtain ⟨i, hi, rfl⟩ := mem_setA_iff.mp hp; exact ⟨hwI, i, hi.trans_le (Nat.sub_le n 1), rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_setB_iff.mp hp; exact False.elim (Nat.succ_ne_self _ h01.symm)
  obtain ⟨i₀, hi₀, hp0_eq⟩ := mem_vertexPath_coord_zero (vertexChoice_subset n I w hp)
  have hp0_lt : p 0 < n * n := hp0_eq ▸ fin_mul_add_lt_sq w hi₀
  dsimp only [edgeChoice] at hq; split_ifs at hq with hvI
  · have huI : u ∉ I := fun huI ↦ hI huI hvI hne_uv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
    · obtain ⟨hwI, i, hi, rfl⟩ := hp_eq (hx.trans hy.symm)
      exact huI ((slot_coord_injective hi ((slot_lt hne_uv.symm).trans_le (Nat.sub_le n 1))
        hx).1 ▸ hwI)
    · exact absurd hx (ne_of_lt (hp0_lt.trans_le (Nat.le_add_right _ _)))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl
    · exact absurd hx (ne_of_lt (hp0_lt.trans_le (Nat.le_add_right _ _)))
    · obtain ⟨hwI, i, hi, rfl⟩ := hp_eq (hx.trans hy.symm)
      exact hvI ((slot_coord_injective hi ((slot_lt hne_uv).trans_le (Nat.sub_le n 1)) hx).1 ▸ hwI)

private lemma edgeInner_coord_zero_cases {n : ℕ} {u v : Fin n} (huv : u.1 < v.1)
    {p : Fin 3 → ℕ} (hp : p ∈ edgeInner n u v) :
    (∃ w o : Fin n, o ≠ w ∧ (w = u ∧ o = v ∨ w = v ∧ o = u) ∧ p 0 = w.1 * n + slot w o) ∨
      p 0 = n * n + (u.1 * n + v.1) := by
  have hne : u ≠ v := Fin.ne_of_lt huv
  rcases mem_edgeInner_iff.mp hp with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨u, v, hne.symm, Or.inl ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨v, u, hne, Or.inr ⟨rfl, rfl⟩, rfl⟩

private lemma not_shareAxisLine_edgeInner_of_ne {n : ℕ} {e₁ e₂ : Fin n × Fin n}
    (h1 : e₁.1.1 < e₁.2.1) (h2 : e₂.1.1 < e₂.2.1) (hne : e₁ ≠ e₂)
    {p q : Fin 3 → ℕ} (hp : p ∈ edgeInner n e₁.1 e₁.2) (hq : q ∈ edgeInner n e₂.1 e₂.2) :
    ¬ShareAxisLine p q := by
  rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
  have h1' : u₁.1 < v₁.1 := h1; have h2' : u₂.1 < v₂.1 := h2
  intro hshare
  have hz : p 2 ≠ q 2 := by
    rw [mem_edgeInner_two hp, mem_edgeInner_two hq]; intro heq
    obtain ⟨hu, hv⟩ := prod_index_injective (Nat.add_left_cancel heq); exact hne (Prod.ext hu hv)
  rw [shareAxisLine_iff] at hshare; obtain ⟨hx, -⟩ : p 0 = q 0 ∧ p 1 = q 1 := by tauto
  rcases edgeInner_coord_zero_cases h1' hp with ⟨w₁, o₁, ho₁, hor₁, hp0⟩ | hp0 <;>
    rcases edgeInner_coord_zero_cases h2' hq with ⟨w₂, o₂, ho₂, hor₂, hq0⟩ | hq0
  · obtain ⟨hw, hsl⟩ := slot_coord_injective ((slot_lt ho₁).trans_le (Nat.sub_le n 1))
      ((slot_lt ho₂).trans_le (Nat.sub_le n 1)) (hp0.symm.trans (hx.trans hq0))
    subst hw; have ho : o₁ = o₂ := slot_injective ho₁ ho₂ hsl; subst ho
    rcases hor₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact Nat.lt_asymm h1' h2'
    · exact Nat.lt_asymm h1' h2'
    · exact hne rfl
  · exact ne_of_lt ((slot_coord_lt_sq ho₁).trans_le (Nat.le_add_right _ _))
      (hp0.symm.trans (hx.trans hq0))
  · exact ne_of_gt ((slot_coord_lt_sq ho₂).trans_le (Nat.le_add_right _ _))
      (hp0.symm.trans (hx.trans hq0))
  · obtain ⟨rfl, rfl⟩ := prod_index_injective (Nat.add_left_cancel (hp0.symm.trans (hx.trans hq0)))
    exact hne rfl

private lemma isAxisPointMatching_matchingOfIndepSet {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    IsAxisPointMatching (reductionPoints G) (matchingOfIndepSet G I) := by
  refine isAxisPointMatching_iff.mpr ⟨?_, fun p hp q hq hne ↦ ?_⟩
  · dsimp only [matchingOfIndepSet]; rw [reductionPoints_def]
    exact Finset.union_subset_union (Finset.biUnion_mono fun w _ ↦ vertexChoice_subset n I w)
      (Finset.biUnion_mono fun e _ ↦ edgeChoice_subset n I e)
  · dsimp only [matchingOfIndepSet] at hp hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨w₁, hp⟩ | ⟨e₁, he₁, hp⟩ <;> rcases hq with ⟨w₂, hq⟩ | ⟨e₂, he₂, hq⟩
    · by_cases hw : w₁ = w₂
      · subst hw; exact (isAxisPointMatching_vertexChoice n I w₁).2 p hp q hq hne
      · exact not_shareAxisLine_vertexPath_of_ne hw
          (vertexChoice_subset n I w₁ hp) (vertexChoice_subset n I w₂ hq)
    · exact not_shareAxisLine_vertexChoice_edgeChoice hI he₂ hp hq
    · exact fun hs ↦ not_shareAxisLine_vertexChoice_edgeChoice hI he₁ hq hp (shareAxisLine_symm hs)
    · by_cases he : e₁ = e₂
      · subst he
        exact (isAxisPointMatching_edgeChoice I (mem_orderedEdges_iff.mp he₁).1).2 p hp q hq hne
      · exact not_shareAxisLine_edgeInner_of_ne
          (mem_orderedEdges_iff.mp he₁).1 (mem_orderedEdges_iff.mp he₂).1 he
          (edgeChoice_subset n I e₁ hp) (edgeChoice_subset n I e₂ hq)

private lemma card_matchingOfIndepSet {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (I : Finset (Fin n)) :
    (matchingOfIndepSet G I).card = n * (n - 2) + I.card + 2 * G.edgeFinset.card := by
  dsimp only [matchingOfIndepSet]
  rw [card_biUnion_vertex_edge G _ _ (vertexChoice_subset n I) (edgeChoice_subset n I)]
  have hv_card : ∀ w : Fin n,
      (vertexChoice n I w).card = (n - 2) + if w ∈ I then 1 else 0 := fun w ↦ by
    dsimp only [vertexChoice]; split_ifs
    · simp; omega
    · simp
  have he_card : ∀ e ∈ orderedEdges G, (edgeChoice n I e).card = 2 := fun e he ↦ by
    have huv := (mem_orderedEdges_iff.mp he).1; dsimp only [edgeChoice]; split_ifs
    · exact Finset.card_pair (ptI1_ne_ptI3 huv)
    · exact Finset.card_pair (ptI2_ne_ptI4 huv)
  rw [Finset.sum_congr rfl fun w _ ↦ hv_card w, Finset.sum_congr rfl he_card]
  simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- **Main Reduction Theorem**: For $n \ge 2$, a simple graph $G$ on $\mathrm{Fin}\, n$, and
$\ell \in \mathbb{N}$, the 3D integer point set `reductionPoints G` admits an axis-parallel point
matching of cardinality at least $n (n - 2) + \ell + 2 |E(G)|$ if and only if $G$ admits an
independent set of cardinality at least $\ell$. -/
theorem exists_isAxisPointMatching_reductionPoints_iff {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) :
    (∃ M, IsAxisPointMatching (reductionPoints G) M ∧
        n * (n - 2) + ℓ + 2 * G.edgeFinset.card ≤ M.card) ↔
      (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ℓ ≤ I.card) := by
  refine ⟨?_, fun ⟨I, hI, hcardI⟩ ↦ ⟨matchingOfIndepSet G I,
    isAxisPointMatching_matchingOfIndepSet hI, by rw [card_matchingOfIndepSet hn G I]; omega⟩⟩
  rintro ⟨M, hM, hcardM⟩
  let S : Finset (Fin n) := Finset.univ.filter fun w ↦ (M ∩ vertexPath n w).card = n - 1
  let bad : Finset (Fin n × Fin n) := (orderedEdges G).filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ S
  let I : Finset (Fin n) := S \ bad.image Prod.fst
  have hI_indep : G.IsIndepSet (I : Set (Fin n)) := by
    intro u hu v hv hne hadj
    obtain ⟨huS, hu_nbad⟩ := Finset.mem_sdiff.mp (show u ∈ I from hu)
    obtain ⟨hvS, hv_nbad⟩ := Finset.mem_sdiff.mp (show v ∈ I from hv)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hu_nbad (Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨mem_orderedEdges_iff.mpr ⟨hlt, hadj⟩, huS, hvS⟩, rfl⟩)
    · exact hv_nbad (Finset.mem_image.mpr ⟨(v, u),
        Finset.mem_filter.mpr ⟨mem_orderedEdges_iff.mpr ⟨hgt, hadj.symm⟩, hvS, huS⟩, rfl⟩)
  have hM_card_split : M.card = (∑ w : Fin n, (M ∩ vertexPath n w).card) +
      ∑ e ∈ orderedEdges G, (M ∩ edgeInner n e.1 e.2).card := by
    have hM_eq : M = (Finset.univ.biUnion fun w ↦ M ∩ vertexPath n w) ∪
        ((orderedEdges G).biUnion fun e ↦ M ∩ edgeInner n e.1 e.2) := by
      rw [← Finset.inter_biUnion, ← Finset.inter_biUnion, ← Finset.inter_union_distrib_left,
        ← reductionPoints_def, Finset.inter_eq_left.mpr hM.1]
    conv_lhs => rw [hM_eq]
    exact card_biUnion_vertex_edge G _ _ (fun _ ↦ Finset.inter_subset_right)
      (fun _ ↦ Finset.inter_subset_right)
  have hv_le : ∀ w : Fin n, (M ∩ vertexPath n w).card ≤ (n - 2) + if w ∈ S then 1 else 0 := by
    intro w; have hle := card_inter_vertexPath_le hM n w; by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte]; omega
    · have hne_card : (M ∩ vertexPath n w).card ≠ n - 1 := by simpa [S] using hwS
      simp only [hwS, ↓reduceIte]; omega
  have hv_sum_le : ∑ w : Fin n, (M ∩ vertexPath n w).card ≤ n * (n - 2) + S.card :=
    (Finset.sum_le_sum fun w _ ↦ hv_le w).trans_eq (by simp [Finset.sum_add_distrib])
  have he_le : ∀ e ∈ orderedEdges G,
      (M ∩ edgeInner n e.1 e.2).card ≤ if e ∈ bad then 1 else 2 := by
    intro e he; by_cases hbad : e ∈ bad
    · simp only [hbad, ↓reduceIte]; obtain ⟨-, he1S, he2S⟩ := Finset.mem_filter.mp hbad
      have hA1 := inter_vertexPath_eq_setA_of_card hM (Finset.mem_filter.mp he1S).2
      have hA2 := inter_vertexPath_eq_setA_of_card hM (Finset.mem_filter.mp he2S).2
      have hne_uv : e.1 ≠ e.2 := Fin.ne_of_lt (mem_orderedEdges_iff.mp he).1
      exact card_inter_edgeInner_le_one_of_endpoints_mem hM
        (Finset.mem_inter.mp (hA1.symm ▸ mem_setA_iff.mpr ⟨_, slot_lt hne_uv.symm, rfl⟩)).1
        (Finset.mem_inter.mp (hA2.symm ▸ mem_setA_iff.mpr ⟨_, slot_lt hne_uv, rfl⟩)).1
    · simp only [hbad, ↓reduceIte]; exact card_inter_edgeInner_le hM n e.1 e.2
  have he_sum_le : ∑ e ∈ orderedEdges G, (M ∩ edgeInner n e.1 e.2).card + bad.card ≤
      2 * G.edgeFinset.card := by
    have h1 := Finset.sum_le_sum he_le
    have h2 : (∑ e ∈ orderedEdges G, if e ∈ bad then 1 else 2) +
        (∑ e ∈ orderedEdges G, if e ∈ bad then 1 else 0) = 2 * G.edgeFinset.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl]
      simp [Nat.mul_comm]
    have h3 : (∑ e ∈ orderedEdges G, if e ∈ bad then 1 else 0) = bad.card := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    omega
  have hS_le : S.card ≤ I.card + bad.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_left Finset.card_image_le _)
  exact ⟨I, hI_indep, by omega⟩

/-- Real-coordinate version of `exists_isAxisPointMatching_reductionPoints_iff`:
`reductionPointsReal G` admits an axis-parallel point matching of size at least
$n (n - 2) + \ell + 2 |E(G)|$ if and only if $G$ admits an independent set of size at least
$\ell$. -/
theorem exists_isAxisPointMatching_reductionPointsReal_iff {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) :
    (∃ M : Finset (Fin 3 → ℝ), IsAxisPointMatching (reductionPointsReal G) M ∧
        n * (n - 2) + ℓ + 2 * G.edgeFinset.card ≤ M.card) ↔
      (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ℓ ≤ I.card) := by
  classical
  rw [reductionPointsReal_def, exists_isAxisPointMatching_image_natPtToReal_iff,
    exists_isAxisPointMatching_reductionPoints_iff hn G ℓ]

private lemma sq_sub_two_mul_eq (n : ℕ) : n ^ 2 - 2 * n = n * (n - 2) := by
  rw [sq, Nat.mul_sub_left_distrib, Nat.mul_comm n 2]

/-- Paper-formula version of `exists_isAxisPointMatching_reductionPoints_iff` with threshold
$n^2 - 2n + \ell + 2 |E(G)|$ in $\mathbb{N}^3$. -/
theorem exists_isAxisPointMatching_reductionPoints_sq_iff {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) :
    (∃ M, IsAxisPointMatching (reductionPoints G) M ∧
        n ^ 2 - 2 * n + ℓ + 2 * G.edgeFinset.card ≤ M.card) ↔
      (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ℓ ≤ I.card) := by
  rw [sq_sub_two_mul_eq]; exact exists_isAxisPointMatching_reductionPoints_iff hn G ℓ

/-- Paper-formula version of `exists_isAxisPointMatching_reductionPointsReal_iff` with threshold
$n^2 - 2n + \ell + 2 |E(G)|$ in $\mathbb{R}^3$. -/
theorem exists_isAxisPointMatching_reductionPointsReal_sq_iff {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) :
    (∃ M : Finset (Fin 3 → ℝ), IsAxisPointMatching (reductionPointsReal G) M ∧
        n ^ 2 - 2 * n + ℓ + 2 * G.edgeFinset.card ≤ M.card) ↔
      (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ℓ ≤ I.card) := by
  rw [sq_sub_two_mul_eq]; exact exists_isAxisPointMatching_reductionPointsReal_iff hn G ℓ

end Gadgets

end Papers.arxiv_2111_13555
