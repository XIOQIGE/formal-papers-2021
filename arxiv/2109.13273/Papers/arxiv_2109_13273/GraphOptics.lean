module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Graph-Based Representation for Quantum Optical Experiments

Formalizes Section 2 (`main.tex:74-103`) and the GHZ target state (`main.tex:326`) of
Cervera-Lierta, Krenn, and Aspuru-Guzik, *"Design of quantum optical experiments with logic
artificial intelligence"* (`arXiv:2109.13273`).

## Main definitions

* `BichromaticEdge`, `MonochromaticEdge`, `VertexColoring`: bi-chromatic and monochromatic
  edge-colored complete-graph carriers on `n` photon paths with `d` modes (`main.tex:83-85`).
* `BichromaticWeight`, `MonochromaticWeight`, `bichromaticMatchingEdges`, `monoMatchingEdges`,
  `matchingWeight`, `coloringWeight`, `monoMatchingWeight`, `monoColoringWeight`: perfect matching
  weights and vertex-coloring amplitudes (Eqs. (1)-(3), `main.tex:86-94`).
* `GeneratesState`, `MonoGeneratesState`: exact quantum state generation by a weighted graph.
* `ghzState`: normalized `n`-party, `d`-dimensional GHZ state (`main.tex:326`).

## Main results

* `card_bichromaticEdge`, `card_monochromaticEdge`, `card_vertexColoring`: exact parameter and
  equation counts `n(n - 1)/2 * d^2` and `d^n` (`main.tex:100`).
* `card_perfectMatching_fin`, `doubleFactorial_odd_eq_factorial_div`,
  `card_coloredPerfectMatching`: exact perfect matching counts `(2m - 1)‼` and `d^(2m)(2m - 1)‼`
  on `2m` vertices via `TauCeti.card_perfectMatching`, together with counterexamples
  `literal_pm_count_formula_false` and `literal_colored_pm_count_formula_false` to the
  mismatched `n` vs `2n` expressions written in `main.tex:91`.
* `card_monoMatchings_eq_zero_of_odd`, `card_monoMatchings_eq_prod_doubleFactorial`, and the
  `n = 6` Figure 1 counts (`15`, `3`, `1`) and worked Section 2 cancellation examples
  (`main.tex:68, 89, 95`).
* `ghzState_ne_zero_iff`, `ghzState_norm_sq_eq_one`: support and normalization of `|GHZ_{n,d}⟩`.
-/

public section

open scoped Nat BigOperators
open TauCeti

namespace Papers.arxiv_2109_13273

/-! ### 1. Edge-Colored Graph Carriers and Counts -/

/-- A bi-chromatic undirected edge `e_{ij}^{αβ}` (`i < j`) delivering color `srcColor` to vertex
`src` and color `dstColor` to vertex `dst` (`main.tex:83-85`). -/
@[ext]
structure BichromaticEdge (n d : ℕ) where
  /-- Smaller endpoint vertex index. -/
  src : Fin n
  /-- Larger endpoint vertex index. -/
  dst : Fin n
  /-- Canonical ordering `src < dst` of the undirected edge endpoints. -/
  lt : src < dst
  /-- Color delivered to `src`. -/
  srcColor : Fin d
  /-- Color delivered to `dst`. -/
  dstColor : Fin d
  deriving DecidableEq

/-- A monochromatic undirected edge `e_{ij}^{αα}` (`i < j`) delivering the same color `color` to
both endpoints `src` and `dst` (`main.tex:97, 190`). -/
@[ext]
structure MonochromaticEdge (n d : ℕ) where
  /-- Smaller endpoint vertex index. -/
  src : Fin n
  /-- Larger endpoint vertex index. -/
  dst : Fin n
  /-- Canonical ordering `src < dst` of the undirected edge endpoints. -/
  lt : src < dst
  /-- Common color delivered to both endpoints. -/
  color : Fin d
  deriving DecidableEq

/-- A vertex coloring `c : Fin n → Fin d` representing a computational basis state
`|c(0) c(1) ⋯ c(n - 1)⟩` (`main.tex:89-97`). -/
abbrev VertexColoring (n d : ℕ) : Type := Fin n → Fin d

/-- Complex edge-weight assignment on all bi-chromatic edges (`main.tex:84`). -/
abbrev BichromaticWeight (n d : ℕ) : Type := BichromaticEdge n d → ℂ

/-- Complex edge-weight assignment on all monochromatic edges (`main.tex:190`). -/
abbrev MonochromaticWeight (n d : ℕ) : Type := MonochromaticEdge n d → ℂ

/-- Canonical equivalence between bi-chromatic edges and ordered vertex pairs times color pairs. -/
def bichromaticEdgeEquiv (n d : ℕ) :
    BichromaticEdge n d ≃ { p : Fin n × Fin n // p.1 < p.2 } × (Fin d × Fin d) where
  toFun e := (⟨(e.src, e.dst), e.lt⟩, (e.srcColor, e.dstColor))
  invFun x := ⟨x.1.1.1, x.1.1.2, x.1.2, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical equivalence between monochromatic edges and ordered vertex pairs times colors. -/
def monochromaticEdgeEquiv (n d : ℕ) :
    MonochromaticEdge n d ≃ { p : Fin n × Fin n // p.1 < p.2 } × Fin d where
  toFun e := (⟨(e.src, e.dst), e.lt⟩, e.color)
  invFun x := ⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBichromaticEdge (n d : ℕ) : Fintype (BichromaticEdge n d) :=
  Fintype.ofEquiv _ (bichromaticEdgeEquiv n d).symm

instance instFintypeMonochromaticEdge (n d : ℕ) : Fintype (MonochromaticEdge n d) :=
  Fintype.ofEquiv _ (monochromaticEdgeEquiv n d).symm

/-- Canonical embedding of monochromatic edges into bi-chromatic edges with equal endpoint
colors. -/
def MonochromaticEdge.toBichromatic {n d : ℕ} (e : MonochromaticEdge n d) :
    BichromaticEdge n d :=
  ⟨e.src, e.dst, e.lt, e.color, e.color⟩

@[simp]
theorem MonochromaticEdge.toBichromatic_src {n d : ℕ} (e : MonochromaticEdge n d) :
    e.toBichromatic.src = e.src := by rfl

@[simp]
theorem MonochromaticEdge.toBichromatic_dst {n d : ℕ} (e : MonochromaticEdge n d) :
    e.toBichromatic.dst = e.dst := by rfl

@[simp]
theorem MonochromaticEdge.toBichromatic_srcColor {n d : ℕ} (e : MonochromaticEdge n d) :
    e.toBichromatic.srcColor = e.color := by rfl

@[simp]
theorem MonochromaticEdge.toBichromatic_dstColor {n d : ℕ} (e : MonochromaticEdge n d) :
    e.toBichromatic.dstColor = e.color := by rfl

/-- The embedding `MonochromaticEdge.toBichromatic` is injective. -/
theorem MonochromaticEdge.toBichromatic_injective (n d : ℕ) :
    Function.Injective (MonochromaticEdge.toBichromatic (n := n) (d := d)) := by
  intro e₁ e₂ h
  cases e₁; cases e₂
  simp only [toBichromatic, BichromaticEdge.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  rfl

/-- Lift a monochromatic complex weight assignment to a bi-chromatic one, setting all
heterochromatic edge weights to `0`. -/
def MonochromaticWeight.toBichromatic {n d : ℕ} (w : MonochromaticWeight n d) :
    BichromaticWeight n d :=
  fun e ↦ if e.srcColor = e.dstColor then w ⟨e.src, e.dst, e.lt, e.srcColor⟩ else 0

@[simp]
theorem MonochromaticWeight.toBichromatic_apply_mono {n d : ℕ} (w : MonochromaticWeight n d)
    (e : MonochromaticEdge n d) :
    w.toBichromatic e.toBichromatic = w e := by
  simp [toBichromatic, MonochromaticEdge.toBichromatic]

theorem MonochromaticWeight.toBichromatic_apply_of_ne {n d : ℕ} (w : MonochromaticWeight n d)
    {e : BichromaticEdge n d} (h : e.srcColor ≠ e.dstColor) :
    w.toBichromatic e = 0 := by
  simp [toBichromatic, h]

private theorem card_ordered_pairs_fin (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  have hcard : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hsum : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ∑ j : Fin n, j.val := by
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) =
        Finset.univ.biUnion fun j : Fin n ↦
          (Finset.univ.filter fun i : Fin n ↦ i < j).map
            ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      exact ⟨fun h ↦ ⟨j, i, h, rfl⟩,
        fun ⟨_, _, h, heq⟩ ↦ (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2 ▸ h⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_map]
      have hfin : (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.val := by
        have hlt : Finset.univ.filter (fun i : Fin n ↦ i < j) =
            (Finset.range j.val).attach.map
              ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.1 x.2) j.isLt⟩,
               fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach]
          constructor
          · intro hi
            exact ⟨⟨i.val, Finset.mem_range.2 hi⟩, rfl⟩
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact Finset.mem_range.1 hx
        rw [hlt, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hfin
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      exact hne (Prod.mk.inj h).2.symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

/-- There are `n * (n - 1) / 2 * d ^ 2` complex edge-weight variables in a bi-chromatic complete
graph on `n` vertices with `d` colors (`main.tex:100`). -/
theorem card_bichromaticEdge (n d : ℕ) :
    Fintype.card (BichromaticEdge n d) = n * (n - 1) / 2 * d ^ 2 := by
  rw [Fintype.card_congr (bichromaticEdgeEquiv n d), Fintype.card_prod, Fintype.card_prod,
    card_ordered_pairs_fin, Fintype.card_fin, sq]

/-- There are `n * (n - 1) / 2 * d` complex edge-weight variables in a monochromatic complete graph
on `n` vertices with `d` colors. -/
theorem card_monochromaticEdge (n d : ℕ) :
    Fintype.card (MonochromaticEdge n d) = n * (n - 1) / 2 * d := by
  rw [Fintype.card_congr (monochromaticEdgeEquiv n d), Fintype.card_prod, card_ordered_pairs_fin,
    Fintype.card_fin]

/-- There are `d ^ n` vertex colorings (nonlinear amplitude equations) for `n` vertices and `d`
colors (`main.tex:100`). -/
theorem card_vertexColoring (n d : ℕ) :
    Fintype.card (VertexColoring n d) = d ^ n := by
  simp

/-! ### 2. Perfect Matching Weights and Vertex-Coloring Amplitudes -/

/-- The `Finset` of bi-chromatic edges realizing the perfect matching `P` with inherited vertex
coloring `c` (Eq. (1), `main.tex:86`). -/
def bichromaticMatchingEdges {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    Finset (BichromaticEdge n d) :=
  Finset.univ.filter fun e ↦ P.val e.src = e.dst ∧ e.srcColor = c e.src ∧ e.dstColor = c e.dst

/-- Membership characterization for `bichromaticMatchingEdges`. -/
theorem mem_bichromaticMatchingEdges_iff {n d : ℕ} (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) (e : BichromaticEdge n d) :
    e ∈ bichromaticMatchingEdges P c ↔
      P.val e.src = e.dst ∧ e.srcColor = c e.src ∧ e.dstColor = c e.dst := by
  simp [bichromaticMatchingEdges]

/-- The weight `w_P(c)` of a bi-chromatic perfect matching `P` with vertex coloring `c`
(Eq. (2), `main.tex:87`). -/
def matchingWeight {n d : ℕ} (w : BichromaticWeight n d) (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) : ℂ :=
  ∏ e ∈ bichromaticMatchingEdges P c, w e

/-- Product expansion of `matchingWeight`. -/
theorem matchingWeight_eq_prod {n d : ℕ} (w : BichromaticWeight n d) (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) :
    matchingWeight w P c = ∏ e ∈ bichromaticMatchingEdges P c, w e := by rfl

/-- The total weight `W(c)` of a vertex coloring `c`, obtained by summing the weights of all
perfect matchings realizing `c` (Eq. (3), `main.tex:93`). -/
def coloringWeight {n d : ℕ} (w : BichromaticWeight n d) (c : VertexColoring n d) : ℂ :=
  ∑ P : PerfectMatching (Fin n), matchingWeight w P c

/-- Sum expansion of `coloringWeight`. -/
theorem coloringWeight_eq_sum {n d : ℕ} (w : BichromaticWeight n d) (c : VertexColoring n d) :
    coloringWeight w c = ∑ P : PerfectMatching (Fin n), matchingWeight w P c := by rfl

/-- A perfect matching `P` is compatible with a vertex coloring `c` under monochromatic edges iff
every matched pair receives the same color (`main.tex:97, 190`). -/
def IsMonoCompatible {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) : Prop :=
  ∀ i : Fin n, c (P.val i) = c i

/-- Pointwise characterization of `IsMonoCompatible`. -/
theorem isMonoCompatible_iff {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    IsMonoCompatible P c ↔ ∀ i : Fin n, c (P.val i) = c i := by rfl

instance instDecidableIsMonoCompatible {n d : ℕ} (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) : Decidable (IsMonoCompatible P c) :=
  inferInstanceAs (Decidable (∀ i : Fin n, c (P.val i) = c i))

/-- The `Finset` of monochromatic perfect matchings compatible with vertex coloring `c`. -/
def monoMatchings {n d : ℕ} (c : VertexColoring n d) : Finset (PerfectMatching (Fin n)) :=
  Finset.univ.filter fun P ↦ IsMonoCompatible P c

/-- Membership characterization for `monoMatchings`. -/
theorem mem_monoMatchings_iff {n d : ℕ} (c : VertexColoring n d) (P : PerfectMatching (Fin n)) :
    P ∈ monoMatchings c ↔ IsMonoCompatible P c := by
  simp [monoMatchings]

/-- The `Finset` of monochromatic edges realizing a compatible perfect matching `P` under vertex
coloring `c`. -/
def monoMatchingEdges {n d : ℕ} (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    Finset (MonochromaticEdge n d) :=
  Finset.univ.filter fun e ↦ P.val e.src = e.dst ∧ e.color = c e.src ∧ e.color = c e.dst

/-- Membership characterization for `monoMatchingEdges`. -/
theorem mem_monoMatchingEdges_iff {n d : ℕ} (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) (e : MonochromaticEdge n d) :
    e ∈ monoMatchingEdges P c ↔
      P.val e.src = e.dst ∧ e.color = c e.src ∧ e.color = c e.dst := by
  simp [monoMatchingEdges]

/-- The weight of a monochromatic perfect matching `P` under coloring `c`. -/
def monoMatchingWeight {n d : ℕ} (w : MonochromaticWeight n d) (P : PerfectMatching (Fin n))
    (c : VertexColoring n d) : ℂ :=
  ∏ e ∈ monoMatchingEdges P c, w e

/-- Product expansion of `monoMatchingWeight`. -/
theorem monoMatchingWeight_eq_prod {n d : ℕ} (w : MonochromaticWeight n d)
    (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    monoMatchingWeight w P c = ∏ e ∈ monoMatchingEdges P c, w e := by rfl

/-- The total weight `W(c)` of a vertex coloring `c` in a monochromatic edge-weighted graph. -/
def monoColoringWeight {n d : ℕ} (w : MonochromaticWeight n d) (c : VertexColoring n d) : ℂ :=
  ∑ P ∈ monoMatchings c, monoMatchingWeight w P c

/-- Sum expansion of `monoColoringWeight`. -/
theorem monoColoringWeight_eq_sum {n d : ℕ} (w : MonochromaticWeight n d)
    (c : VertexColoring n d) :
    monoColoringWeight w c = ∑ P ∈ monoMatchings c, monoMatchingWeight w P c := by rfl

/-- A bi-chromatic matching weight is nonzero iff every edge in the matching has nonzero weight. -/
theorem matchingWeight_ne_zero_iff {n d : ℕ} (w : BichromaticWeight n d)
    (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    matchingWeight w P c ≠ 0 ↔ ∀ e ∈ bichromaticMatchingEdges P c, w e ≠ 0 := by
  simp [matchingWeight, Finset.prod_ne_zero_iff]

/-- A monochromatic matching weight is nonzero iff every edge in the matching has nonzero weight. -/
theorem monoMatchingWeight_ne_zero_iff {n d : ℕ} (w : MonochromaticWeight n d)
    (P : PerfectMatching (Fin n)) (c : VertexColoring n d) :
    monoMatchingWeight w P c ≠ 0 ↔ ∀ e ∈ monoMatchingEdges P c, w e ≠ 0 := by
  simp [monoMatchingWeight, Finset.prod_ne_zero_iff]

/-- Lifting a monochromatic weight to a bi-chromatic weight vanishes on incompatible matchings. -/
theorem matchingWeight_toBichromatic_of_not_monoCompatible {n d : ℕ} (w : MonochromaticWeight n d)
    {P : PerfectMatching (Fin n)} {c : VertexColoring n d} (h : ¬ IsMonoCompatible P c) :
    matchingWeight w.toBichromatic P c = 0 := by
  simp only [IsMonoCompatible, not_forall] at h
  obtain ⟨i, hi⟩ := h
  have hne : P.val i ≠ i := P.apply_ne i
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let e : BichromaticEdge n d := ⟨P.val i, i, hlt, c (P.val i), c i⟩
    have he : e ∈ bichromaticMatchingEdges P c := by
      simp [e, mem_bichromaticMatchingEdges_iff]
    exact Finset.prod_eq_zero he (w.toBichromatic_apply_of_ne hi)
  · let e : BichromaticEdge n d := ⟨i, P.val i, hgt, c i, c (P.val i)⟩
    have he : e ∈ bichromaticMatchingEdges P c := by
      simp [e, mem_bichromaticMatchingEdges_iff]
    exact Finset.prod_eq_zero he (w.toBichromatic_apply_of_ne (Ne.symm hi))

/-- Lifting a monochromatic weight preserves the matching weight on compatible matchings. -/
theorem matchingWeight_toBichromatic_of_monoCompatible {n d : ℕ} (w : MonochromaticWeight n d)
    {P : PerfectMatching (Fin n)} {c : VertexColoring n d} (h : IsMonoCompatible P c) :
    matchingWeight w.toBichromatic P c = monoMatchingWeight w P c := by
  unfold matchingWeight monoMatchingWeight
  refine (Finset.prod_bij (fun e _ ↦ e.toBichromatic) ?_ ?_ ?_ ?_).symm
  · intro e he
    rw [mem_monoMatchingEdges_iff] at he
    rw [mem_bichromaticMatchingEdges_iff]
    exact ⟨he.1, he.2.1, he.2.2⟩
  · intro e₁ _ e₂ _ heq
    exact MonochromaticEdge.toBichromatic_injective n d heq
  · intro e he
    rw [mem_bichromaticMatchingEdges_iff] at he
    have hcol : e.srcColor = e.dstColor := by
      rw [he.2.1, he.2.2, ← he.1, h e.src]
    refine ⟨⟨e.src, e.dst, e.lt, e.srcColor⟩, ?_, ?_⟩
    · rw [mem_monoMatchingEdges_iff]
      exact ⟨he.1, he.2.1, hcol.trans he.2.2⟩
    · ext <;> simp [MonochromaticEdge.toBichromatic, hcol]
  · intro e _
    exact (w.toBichromatic_apply_mono e).symm

/-- Bi-chromatic coloring weight of a lifted monochromatic weight equals the monochromatic coloring
weight. -/
theorem coloringWeight_toBichromatic {n d : ℕ} (w : MonochromaticWeight n d)
    (c : VertexColoring n d) :
    coloringWeight w.toBichromatic c = monoColoringWeight w c := by
  unfold coloringWeight monoColoringWeight
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun P ↦ IsMonoCompatible P c)]
  have hzero : ∑ P ∈ Finset.univ.filter (fun P ↦ ¬ IsMonoCompatible P c),
      matchingWeight w.toBichromatic P c = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    exact matchingWeight_toBichromatic_of_not_monoCompatible w (Finset.mem_filter.1 hP).2
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  exact matchingWeight_toBichromatic_of_monoCompatible w (Finset.mem_filter.1 hP).2

/-- A bi-chromatic edge-weighted graph generates a target state `ψ` iff its vertex-coloring
amplitudes equal `ψ(c)` for every vertex coloring `c` (`main.tex:97`). -/
def GeneratesState {n d : ℕ} (w : BichromaticWeight n d) (ψ : VertexColoring n d → ℂ) : Prop :=
  ∀ c : VertexColoring n d, coloringWeight w c = ψ c

/-- Pointwise characterization of `GeneratesState`. -/
theorem generatesState_iff {n d : ℕ} (w : BichromaticWeight n d) (ψ : VertexColoring n d → ℂ) :
    GeneratesState w ψ ↔ ∀ c : VertexColoring n d, coloringWeight w c = ψ c := by rfl

/-- A monochromatic edge-weighted graph generates a target state `ψ` iff its monochromatic
vertex-coloring amplitudes equal `ψ(c)` for every vertex coloring `c`. -/
def MonoGeneratesState {n d : ℕ} (w : MonochromaticWeight n d)
    (ψ : VertexColoring n d → ℂ) : Prop :=
  ∀ c : VertexColoring n d, monoColoringWeight w c = ψ c

/-- Pointwise characterization of `MonoGeneratesState`. -/
theorem monoGeneratesState_iff {n d : ℕ} (w : MonochromaticWeight n d)
    (ψ : VertexColoring n d → ℂ) :
    MonoGeneratesState w ψ ↔ ∀ c : VertexColoring n d, monoColoringWeight w c = ψ c := by rfl

/-- A monochromatic weight generates `ψ` iff its bi-chromatic lift generates `ψ`. -/
theorem generatesState_toBichromatic_iff {n d : ℕ} (w : MonochromaticWeight n d)
    (ψ : VertexColoring n d → ℂ) :
    GeneratesState w.toBichromatic ψ ↔ MonoGeneratesState w ψ := by
  simp [GeneratesState, MonoGeneratesState, coloringWeight_toBichromatic]

/-! ### 3. Exact Perfect Matching Counts and `main.tex:91` Discrepancy -/

/-- A complete graph on `2 * m` vertices has `(2 * m - 1)‼` perfect matchings (`main.tex:91`,
reusing `TauCeti.card_perfectMatching`). -/
theorem card_perfectMatching_fin (m : ℕ) :
    Fintype.card (PerfectMatching (Fin (2 * m))) = (2 * m - 1)‼ :=
  TauCeti.card_perfectMatching (Fin (2 * m)) (Fintype.card_fin (2 * m))

/-- Factorial closed form `(2m - 1)‼ = (2m - 1)! / (2^(m - 1) * (m - 1)!)` for `m ≥ 1`
(`main.tex:91`). -/
theorem doubleFactorial_odd_eq_factorial_div {m : ℕ} (hm : 1 ≤ m) :
    (2 * m - 1)‼ = (2 * m - 1)! / (2 ^ (m - 1) * (m - 1)!) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
  have h2 : 1 + k - 1 = k := by omega
  rw [h1, h2, Nat.factorial_eq_mul_doubleFactorial (2 * k), Nat.doubleFactorial_two_mul k]
  exact (Nat.mul_div_cancel _ (by positivity)).symm

/-- A bi-chromatic complete graph on `2 * m` vertices with `d` colors has `d^(2m) * (2m - 1)‼`
colored perfect matchings in total (`(2m - 1)‼` for each of the `d^(2m)` vertex colorings). -/
theorem card_coloredPerfectMatching (m d : ℕ) :
    Fintype.card (PerfectMatching (Fin (2 * m)) × VertexColoring (2 * m) d) =
      d ^ (2 * m) * (2 * m - 1)‼ := by
  rw [Fintype.card_prod, card_perfectMatching_fin, card_vertexColoring, mul_comm]

/-- Disproof of the literal `n`-vertex formula `(2n - 1)‼` in `main.tex:91`: for `n = 4`
vertices, `K₄` has `3 = (4 - 1)‼` perfect matchings rather than `(2 * 4 - 1)‼ = 105`. -/
theorem literal_pm_count_formula_false :
    Fintype.card (PerfectMatching (Fin 4)) ≠ (2 * 4 - 1)‼ := by
  have h4 : Fintype.card (PerfectMatching (Fin 4)) = 3 := by
    simpa using card_perfectMatching_fin 2
  rw [h4]
  decide

/-- Disproof of the literal `d^n * (2n - 1)‼` formula in `main.tex:91`: for `n = 4` vertices
(`m = 2` pairs) and `d = 2` colors, there are `48 = 2^4 * 3‼` bi-chromatic colored perfect
matchings, differing from both `2^4 * (2 * 4 - 1)‼ = 1680` and `2^2 * (2 * 2 - 1)‼ = 12`. -/
theorem literal_colored_pm_count_formula_false :
    Fintype.card (PerfectMatching (Fin 4) × VertexColoring 4 2) ≠ 2 ^ 4 * (2 * 4 - 1)‼ ∧
      Fintype.card (PerfectMatching (Fin 4) × VertexColoring 4 2) ≠ 2 ^ 2 * (2 * 2 - 1)‼ := by
  have h48 : Fintype.card (PerfectMatching (Fin 4) × VertexColoring 4 2) = 48 := by
    simpa using card_coloredPerfectMatching 2 2
  rw [h48]
  decide

/-- If any color class of `c` has odd cardinality, then `c` admits no monochromatic perfect
matching. -/
theorem card_monoMatchings_eq_zero_of_odd {n d : ℕ} (c : VertexColoring n d) {α : Fin d}
    (hodd : Odd (Finset.univ.filter fun i : Fin n ↦ c i = α).card) :
    (monoMatchings c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_monoMatchings_iff] at hP
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ c i = α
  have hmaps : ∀ i ∈ S, P.val i ∈ S := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hP i, hi]
  have heven : Even S.card := P.prop.even_card_of_mapsTo hmaps
  exact (Nat.not_even_iff_odd.2 hodd) heven

/-- Exact equivalence between monochromatic perfect matchings compatible with `c` and tuples of
perfect matchings on each color class `{i // c i = α}`. -/
def monoMatchingsEquiv {n d : ℕ} (c : VertexColoring n d) :
    { P : PerfectMatching (Fin n) // IsMonoCompatible P c } ≃
      ∀ α : Fin d, PerfectMatching { i : Fin n // c i = α } where
  toFun P α :=
    PerfectMatching.mk
      (P.1.val.subtypePerm fun i ↦
        ⟨fun hi ↦ (P.2 i).symm.trans hi, fun hi ↦ (P.2 i).trans hi⟩)
      (fun x ↦ Subtype.ext (P.1.apply_apply x.1))
      (fun x h ↦ P.1.apply_ne x.1 (congrArg Subtype.val h))
  invFun f :=
    let g : Fin n → Fin n := fun i ↦ ((f (c i)).val ⟨i, rfl⟩).1
    have haux : ∀ (α : Fin d) (x : { i : Fin n // c i = α }),
        g x.1 = ((f α).val x).1 := fun α x ↦ by
      rcases x with ⟨i, rfl⟩
      rfl
    have hinv : Function.Involutive g := fun i ↦ by
      rw [haux (c i) ((f (c i)).val ⟨i, rfl⟩), (f (c i)).apply_apply]
    have hne : ∀ i : Fin n, g i ≠ i := fun i h ↦
      (f (c i)).apply_ne ⟨i, rfl⟩ (Subtype.ext h)
    ⟨PerfectMatching.ofInvolutive hinv hne, fun i ↦ by
      rw [PerfectMatching.ofInvolutive_apply]
      exact ((f (c i)).val ⟨i, rfl⟩).2⟩
  left_inv P := by
    apply Subtype.ext
    apply PerfectMatching.ext
    intro i
    exact (PerfectMatching.ofInvolutive_apply _ _ i).trans (by
      simp [PerfectMatching.val_mk])
  right_inv f := by
    funext α
    apply PerfectMatching.ext
    rintro ⟨i, rfl⟩
    apply Subtype.ext
    dsimp only
    rw [PerfectMatching.val_mk]
    exact PerfectMatching.ofInvolutive_apply _ _ i

/-- Product formula for the number of monochromatic perfect matchings realizing a vertex coloring
`c` whose color classes all have even size `2 * r α`: `(monoMatchings c).card = ∏ α, (2 * r α - 1)‼`
(`main.tex:68, 190`). -/
theorem card_monoMatchings_eq_prod_doubleFactorial {n d : ℕ} (c : VertexColoring n d)
    (r : Fin d → ℕ)
    (hcard : ∀ α : Fin d, (Finset.univ.filter fun i : Fin n ↦ c i = α).card = 2 * r α) :
    (monoMatchings c).card = ∏ α : Fin d, (2 * r α - 1)‼ := by
  have h1 : (monoMatchings c).card =
      Fintype.card { P : PerfectMatching (Fin n) // IsMonoCompatible P c } := by
    rw [monoMatchings, Fintype.card_subtype]
  rw [h1, Fintype.card_congr (monoMatchingsEquiv c), Fintype.card_pi]
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  exact TauCeti.card_perfectMatching _ (by rw [Fintype.card_subtype]; exact hcard α)

/-- For `n = 4` vertices, every vertex coloring has `3` bi-chromatic perfect matchings
(`main.tex:130, 158`). -/
theorem card_perfectMatching_four : Fintype.card (PerfectMatching (Fin 4)) = 3 := by
  simpa using card_perfectMatching_fin 2

/-- For `n = 6` vertices, every vertex coloring has `15` bi-chromatic perfect matchings
(Fig. 1d, `main.tex:68`). -/
theorem card_perfectMatching_six : Fintype.card (PerfectMatching (Fin 6)) = 15 := by
  simpa using card_perfectMatching_fin 3

/-- Figure 1b (`main.tex:68`): for `n = 6` and the single-colored basis state `|000000⟩`, there are
`15` monochromatic perfect matchings. -/
theorem card_monoMatchings_six_single_color :
    (monoMatchings (fun _ : Fin 6 ↦ (0 : Fin 3))).card = 15 := by
  have h := card_monoMatchings_eq_prod_doubleFactorial (fun _ : Fin 6 ↦ (0 : Fin 3))
    (fun α ↦ if α = 0 then 3 else 0) (by intro α; fin_cases α <;> decide)
  rw [h]
  decide

/-- Figure 1a (`main.tex:68`): for `n = 6` and the two-colored basis state `|000011⟩`, there are
`3` monochromatic perfect matchings. -/
theorem card_monoMatchings_six_two_color :
    (monoMatchings (![0, 0, 0, 0, 1, 1] : VertexColoring 6 3)).card = 3 := by
  have h := card_monoMatchings_eq_prod_doubleFactorial (![0, 0, 0, 0, 1, 1] : VertexColoring 6 3)
    (fun α ↦ if α = 0 then 2 else if α = 1 then 1 else 0) (by intro α; fin_cases α <;> decide)
  rw [h]
  decide

/-- Figure 1c (`main.tex:68`): for `n = 6` and the three-colored basis state `|001122⟩`, there is
a unique (`1`) monochromatic perfect matching. -/
theorem card_monoMatchings_six_three_color :
    (monoMatchings (![0, 0, 1, 1, 2, 2] : VertexColoring 6 3)).card = 1 := by
  have h := card_monoMatchings_eq_prod_doubleFactorial (![0, 0, 1, 1, 2, 2] : VertexColoring 6 3)
    (fun _ ↦ 1) (by intro α; fin_cases α <;> decide)
  rw [h]
  decide

/-! ### 4. Worked Section 2 Examples (`main.tex:89, 95`) -/

/-- Edge `e_{01}^{00}` in the 6-vertex, 2-color Section 2 examples (`main.tex:89, 95`). -/
def exPair01 : MonochromaticEdge 6 2 := ⟨0, 1, by decide, 0⟩
/-- Edge `e_{23}^{00}` in the 6-vertex, 2-color Section 2 examples (`main.tex:89, 95`). -/
def exPair23 : MonochromaticEdge 6 2 := ⟨2, 3, by decide, 0⟩
/-- Edge `e_{45}^{11}` in the 6-vertex, 2-color Section 2 examples (`main.tex:89, 95`). -/
def exPair45 : MonochromaticEdge 6 2 := ⟨4, 5, by decide, 1⟩
/-- Edge `e_{02}^{00}` in the 6-vertex, 2-color Section 2 example (`main.tex:95`). -/
def exPair02 : MonochromaticEdge 6 2 := ⟨0, 2, by decide, 0⟩
/-- Edge `e_{13}^{00}` in the 6-vertex, 2-color Section 2 example (`main.tex:95`). -/
def exPair13 : MonochromaticEdge 6 2 := ⟨1, 3, by decide, 0⟩

private def pm01_23_45 : PerfectMatching (Fin 6) :=
  PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2, 5, 4])
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)

private def pm02_13_45 : PerfectMatching (Fin 6) :=
  PerfectMatching.ofInvolutive (f := ![2, 3, 0, 1, 5, 4])
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)

private def pm03_12_45 : PerfectMatching (Fin 6) :=
  PerfectMatching.ofInvolutive (f := ![3, 2, 1, 0, 5, 4])
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)

private theorem pm01_apply (i : Fin 6) : pm01_23_45.val i = ![1, 0, 3, 2, 5, 4] i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem pm02_apply (i : Fin 6) : pm02_13_45.val i = ![2, 3, 0, 1, 5, 4] i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem pm03_apply (i : Fin 6) : pm03_12_45.val i = ![3, 2, 1, 0, 5, 4] i :=
  PerfectMatching.ofInvolutive_apply _ _ i

private theorem pm01_pm02_pm03_ne :
    pm01_23_45 ≠ pm02_13_45 ∧ pm01_23_45 ≠ pm03_12_45 ∧ pm02_13_45 ≠ pm03_12_45 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg (fun P : PerfectMatching (Fin 6) ↦ P.val 0) h;
      simp [pm01_apply, pm02_apply, pm03_apply] at this)

private theorem monoMatchings_000011_eq :
    monoMatchings (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      {pm01_23_45, pm02_13_45, pm03_12_45} := by
  have hsub : {pm01_23_45, pm02_13_45, pm03_12_45} ⊆
      monoMatchings (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rw [mem_monoMatchings_iff]
    rcases hP with rfl | rfl | rfl <;>
      (intro i; fin_cases i <;> simp [pm01_apply, pm02_apply, pm03_apply])
  have hcard : (monoMatchings (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2)).card = 3 := by
    have h := card_monoMatchings_eq_prod_doubleFactorial (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2)
      (fun α ↦ if α = 0 then 2 else 1) (by intro α; fin_cases α <;> decide)
    rw [h]; decide
  have hcard3 : ({pm01_23_45, pm02_13_45, pm03_12_45} : Finset (PerfectMatching (Fin 6))).card =
      3 := by
    obtain ⟨h12, h13, h23⟩ := pm01_pm02_pm03_ne
    simp [Finset.card_insert_of_notMem, h12, h13, h23]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private theorem edges_pm01_000011 :
    monoMatchingEdges pm01_23_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      {exPair01, exPair23, exPair45} := by
  ext ⟨i, j, hij, col⟩
  rw [mem_monoMatchingEdges_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, exPair01, exPair23, exPair45,
    MonochromaticEdge.mk.injEq, pm01_apply]
  fin_cases i <;> fin_cases j <;> fin_cases col <;> simp_all

private theorem edges_pm02_000011 :
    monoMatchingEdges pm02_13_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      {exPair02, exPair13, exPair45} := by
  ext ⟨i, j, hij, col⟩
  rw [mem_monoMatchingEdges_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, exPair02, exPair13, exPair45,
    MonochromaticEdge.mk.injEq, pm02_apply]
  fin_cases i <;> fin_cases j <;> fin_cases col <;> simp_all

/-- First worked example (`main.tex:89`): the 3-edge graph `E₁ = {e_{ab}^{00}, e_{cd}^{00},
e_{ef}^{11}}` produces `W(0,0,0,0,1,1) = w_{ab} * w_{cd} * w_{ef}`. -/
theorem section2_example1_weight (w_ab w_cd w_ef : ℂ) :
    let w : MonochromaticWeight 6 2 := fun e ↦
      if e = exPair01 then w_ab else if e = exPair23 then w_cd
      else if e = exPair45 then w_ef else 0
    monoColoringWeight w (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) = w_ab * w_cd * w_ef := by
  intro w
  rw [monoColoringWeight, monoMatchings_000011_eq]
  obtain ⟨h12, h13, h23⟩ := pm01_pm02_pm03_ne
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  have he2 : exPair02 ∈
      monoMatchingEdges pm02_13_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) := by
    rw [edges_pm02_000011]; simp
  have he3 : (⟨0, 3, by decide, 0⟩ : MonochromaticEdge 6 2) ∈
      monoMatchingEdges pm03_12_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) := by
    rw [mem_monoMatchingEdges_iff]
    simp [pm03_apply]
  have hw2 : monoMatchingWeight w pm02_13_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) = 0 :=
    Finset.prod_eq_zero he2 (by simp [w, exPair02, exPair01, exPair23, exPair45])
  have hw3 : monoMatchingWeight w pm03_12_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) = 0 :=
    Finset.prod_eq_zero he3 (by simp [w, exPair01, exPair23, exPair45])
  have hw1 : monoMatchingWeight w pm01_23_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      w_ab * w_cd * w_ef := by
    rw [monoMatchingWeight, edges_pm01_000011]
    have hp12 : exPair01 ≠ exPair23 := by decide
    have hp13 : exPair01 ≠ exPair45 := by decide
    have hp23 : exPair23 ≠ exPair45 := by decide
    rw [Finset.prod_insert (by simp [hp12, hp13]), Finset.prod_insert (by simp [hp23]),
      Finset.prod_singleton]
    simp [w, hp12.symm, hp13.symm, hp23.symm, mul_assoc]
  rw [hw1, hw2, hw3, add_zero, add_zero]

/-- Second worked example (`main.tex:95`): adding `e_{ac}^{00}` and `e_{bd}^{00}` creates a second
perfect matching for `|000011⟩`, giving
`W(0,0,0,0,1,1) = w_{ab} w_{cd} w_{ef} + w_{ac} w_{bd} w_{ef}`, which cancels to `0` for nonzero
weights with `w_{ac} = -w_{ab}` and `w_{bd} = w_{cd}`. -/
theorem section2_example2_weight_and_cancellation (w_ab w_cd w_ef w_ac w_bd : ℂ) :
    let w : MonochromaticWeight 6 2 := fun e ↦
      if e = exPair01 then w_ab
      else if e = exPair23 then w_cd
      else if e = exPair45 then w_ef
      else if e = exPair02 then w_ac
      else if e = exPair13 then w_bd
      else 0
    monoColoringWeight w (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      w_ab * w_cd * w_ef + w_ac * w_bd * w_ef := by
  intro w
  rw [monoColoringWeight, monoMatchings_000011_eq]
  obtain ⟨h12, h13, h23⟩ := pm01_pm02_pm03_ne
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  have he3 : (⟨0, 3, by decide, 0⟩ : MonochromaticEdge 6 2) ∈
      monoMatchingEdges pm03_12_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) := by
    rw [mem_monoMatchingEdges_iff]
    simp [pm03_apply]
  have hw3 : monoMatchingWeight w pm03_12_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) = 0 :=
    Finset.prod_eq_zero he3 (by simp [w, exPair01, exPair23, exPair45, exPair02, exPair13])
  have hw1 : monoMatchingWeight w pm01_23_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      w_ab * w_cd * w_ef := by
    rw [monoMatchingWeight, edges_pm01_000011]
    have hp12 : exPair01 ≠ exPair23 := by decide
    have hp13 : exPair01 ≠ exPair45 := by decide
    have hp23 : exPair23 ≠ exPair45 := by decide
    rw [Finset.prod_insert (by simp [hp12, hp13]), Finset.prod_insert (by simp [hp23]),
      Finset.prod_singleton]
    simp [w, hp12.symm, hp13.symm, hp23.symm, mul_assoc]
  have hw2 : monoMatchingWeight w pm02_13_45 (![0, 0, 0, 0, 1, 1] : VertexColoring 6 2) =
      w_ac * w_bd * w_ef := by
    rw [monoMatchingWeight, edges_pm02_000011]
    have hp12 : exPair02 ≠ exPair13 := by decide
    have hp13 : exPair02 ≠ exPair45 := by decide
    have hp23 : exPair13 ≠ exPair45 := by decide
    rw [Finset.prod_insert (by simp [hp12, hp13]), Finset.prod_insert (by simp [hp23]),
      Finset.prod_singleton]
    simp [w, exPair01, exPair23, exPair45, exPair02, exPair13, mul_assoc]
  rw [hw1, hw2, hw3, add_zero]

/-! ### 5. Benchmark States (Appendix, `main.tex:324-367`) and Constructive Realizations -/

/-- The `n`-party, `d`-dimensional GHZ state
`|GHZ_{n,d}⟩ = (1 / √d) ∑_{k=0}^{d-1} |k⟩^{⊗ n}` (`main.tex:326`). -/
noncomputable def ghzState (n d : ℕ) : VertexColoring n d → ℂ :=
  fun c ↦ if ∃ k : Fin d, c = fun _ ↦ k then ((Real.sqrt (d : ℝ) : ℂ)⁻¹) else 0

/-- Amplitude of `ghzState n d` on a constant vertex coloring `fun _ ↦ k`. -/
theorem ghzState_const {n d : ℕ} (k : Fin d) :
    ghzState n d (fun _ ↦ k) = ((Real.sqrt (d : ℝ) : ℂ)⁻¹) := by
  have hex : ∃ x : Fin d, (fun _ : Fin n ↦ k) = fun _ ↦ x := ⟨k, rfl⟩
  simp [ghzState, hex]

/-- Amplitude of `ghzState n d` vanishes on every non-constant vertex coloring. -/
theorem ghzState_of_not_const {n d : ℕ} {c : VertexColoring n d}
    (h : ¬ ∃ k : Fin d, c = fun _ ↦ k) :
    ghzState n d c = 0 := by
  simp [ghzState, h]

/-- The support of `ghzState n d` (for `1 ≤ n` and `1 ≤ d`): exactly the constant vertex
colorings. -/
theorem ghzState_ne_zero_iff {n d : ℕ} (hd : 1 ≤ d) (c : VertexColoring n d) :
    ghzState n d c ≠ 0 ↔ ∃ k : Fin d, c = fun _ ↦ k := by
  have hsqrt : (Real.sqrt (d : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  unfold ghzState
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ inv_ne_zero hsqrt⟩
  · exact ⟨fun h0 ↦ (h0 rfl).elim, fun h' ↦ (h h').elim⟩

/-- `ghzState n d` is normalized (`∑ c, ‖ghzState n d c‖^2 = 1`) whenever `1 ≤ n` and `1 ≤ d`. -/
theorem ghzState_norm_sq_eq_one {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∑ c : VertexColoring n d, ‖ghzState n d c‖ ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsupp : ∑ c : VertexColoring n d, ‖ghzState n d c‖ ^ 2 =
      ∑ c ∈ Finset.univ.image (fun k : Fin d ↦ (fun _ : Fin n ↦ k)),
        ‖ghzState n d c‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
    have hnot : ¬ ∃ k : Fin d, c = fun _ ↦ k := by
      intro ⟨k, hk⟩
      exact hc (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk.symm⟩)
    simp [ghzState, hnot]
  rw [hsupp, Finset.sum_image]
  · have hterm : ∀ k : Fin d, ‖ghzState n d (fun _ ↦ k)‖ ^ 2 = (d : ℝ)⁻¹ := fun k ↦ by
      have hk : ghzState n d (fun _ ↦ k) = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [ghzState_const, Complex.ofReal_inv]
      rw [hk, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hd_pos.le]
    simp [hterm, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']
  · intro k₁ _ k₂ _ heq
    exact congrFun heq ⟨0, hn⟩

end Papers.arxiv_2109_13273
