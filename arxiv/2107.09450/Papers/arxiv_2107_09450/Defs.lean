module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Complete Multipartite Hypergraphs, Vertex Colorings, and Monochromatic Edge Counting

This module defines monochromatic edges, monochromatic edge counts, and complete multipartite
uniform hypergraphs over `TauCeti.UniformHypergraph`, together with class/color count invariants,
coloring realizability, color/coloring equivalence, monochromatic edge counting identities, and
single-vertex recoloring and two-vertex swap difference formulas.

## Main declarations

- **Hypergraphs & monochromatic edges**: `IsMonochromaticEdge`, `monochromaticEdges`,
  `monochromaticEdgeCount`, `monochromaticEdgeCount_comp_of_injective`,
  `monochromaticEdgeCount_comp_equiv`, `monochromaticEdgeCount_eq_zero_iff_isProperColoring`,
  `completeMultipartite`, `balancedCompleteMultipartite`, `completeMultipartiteOfSizes`.
- **Counts, realizability & equivalence**: `classSize`, `colorCount`, `colorClassCount`,
  `exists_coloring_of_colorClassCount`, `IsMonochromaticClass`, `IsPolychromaticClass`,
  `ColorEquiv`, `ColoringEquiv`, `ColoringEquiv.monochromaticEdgeCount_eq`,
  `coloringEquiv_iff_exists_perm_counts`, `coloringEquiv_iff_exists_perm_counts_balanced`,
  `coloringEquiv_balanced_fin2_iff`.
- **Counting & difference formulas**: `sum_choose_colorClassCount_le_choose_colorCount`,
  `monochromaticEdgeCount_completeMultipartite`, `monochromaticEdgeCount_completeMultipartite_int`,
  `monochromaticEdgeCount_completeMultipartite_two`,
  `monochromaticEdgeCount_completeMultipartite_two_int`, `monochromaticEdgeCount_balanced_two`,
  `monochromaticEdgeCount_balanced_two_int`,
  `monochromaticEdgeCount_completeMultipartiteOfSizes_two`,
  `monochromaticEdgeCount_completeMultipartiteOfSizes_two_int`,
  `monochromaticEdgeCount_completeMultipartite_three`,
  `monochromaticEdgeCount_completeMultipartite_three_int`, `monochromaticEdgeCount_balanced_three`,
  `monochromaticEdgeCount_balanced_three_int`, `colorCount_update`, `colorClassCount_update`,
  `recolor_monochromaticEdgeCount_sub`, `swap_monochromaticEdgeCount_sub`, and
  `monochromaticEdgeCount_muaengwaeng_three`.

## Source correspondence

Formalizes Sections 2.1–2.3 and the two-vertex swap formula
of Teeradej Kittipassorn and Boonpipop Sirirojrattana, *Monochromatic Edges in Complete Multipartite
Hypergraphs*, `arXiv:2107.09450v1` (`main.tex`, lines 84–91,
140–169, and 301–306):
- `\label{sec2}` (`main.tex`, lines 140–169): complete multipartite uniform hypergraphs,
  monochromatic edge counting formulas, and single-vertex recoloring differences.
- `\label{sec:thm:2}` (`main.tex`, lines 301–306): two-vertex swapping difference formula
  `swap_monochromaticEdgeCount_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

open TauCeti TauCeti.UniformHypergraph
open scoped Finset

/-! ## Monochromatic Edges and Complete Multipartite Hypergraphs -/

section MonochromaticEdges

variable {r : ℕ} {V C C' : Type*}

/-- An edge `e : Finset V` is *monochromatic* under `c : V → C` if all its vertices receive the
same color. -/
def IsMonochromaticEdge (c : V → C) (e : Finset V) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, c u = c v

lemma isMonochromaticEdge_def (c : V → C) (e : Finset V) :
    IsMonochromaticEdge c e ↔ ∀ u ∈ e, ∀ v ∈ e, c u = c v := Iff.rfl

@[grind =]
theorem isMonochromaticEdge_iff (c : V → C) (e : Finset V) :
    IsMonochromaticEdge c e ↔ ∀ u ∈ e, ∀ v ∈ e, c u = c v := Iff.rfl

/-- A nonempty edge `e` is monochromatic under `c` iff some color is assigned to every vertex of
`e`. -/
theorem isMonochromaticEdge_iff_exists_color {c : V → C} {e : Finset V} (he : e.Nonempty) :
    IsMonochromaticEdge c e ↔ ∃ γ : C, ∀ v ∈ e, c v = γ :=
  ⟨fun h ↦ let ⟨u, hu⟩ := he; ⟨c u, fun v hv ↦ h v hv u hu⟩,
   fun ⟨_, hγ⟩ u hu v hv ↦ (hγ u hu).trans (hγ v hv).symm⟩

/-- The finset of edges of `H` that are monochromatic under `c : V → C`. -/
def monochromaticEdges [DecidableEq C] (H : UniformHypergraph r V) (c : V → C) :
    Finset (Finset V) :=
  H.edges.filter (fun e ↦ ∀ u ∈ e, ∀ v ∈ e, c u = c v)

lemma monochromaticEdges_def [DecidableEq C] (H : UniformHypergraph r V) (c : V → C) :
    monochromaticEdges H c = H.edges.filter (fun e ↦ ∀ u ∈ e, ∀ v ∈ e, c u = c v) := rfl

@[simp, grind =]
theorem mem_monochromaticEdges_iff [DecidableEq C] {H : UniformHypergraph r V} {c : V → C}
    {e : Finset V} : e ∈ monochromaticEdges H c ↔ e ∈ H.edges ∧ IsMonochromaticEdge c e := by
  simp [monochromaticEdges_def, isMonochromaticEdge_def]

/-- The number of monochromatic edges of `H` under `c : V → C`. -/
def monochromaticEdgeCount [DecidableEq C] (H : UniformHypergraph r V) (c : V → C) : ℕ :=
  #(monochromaticEdges H c)

lemma monochromaticEdgeCount_def [DecidableEq C] (H : UniformHypergraph r V) (c : V → C) :
    monochromaticEdgeCount H c = #(monochromaticEdges H c) := rfl

/-- Post-composing a coloring with an injective map preserves the monochromatic edge count. -/
theorem monochromaticEdgeCount_comp_of_injective [DecidableEq C] [DecidableEq C']
    (H : UniformHypergraph r V) (c : V → C) {f : C → C'} (hf : Function.Injective f) :
    monochromaticEdgeCount H (f ∘ c) = monochromaticEdgeCount H c := by
  rw [monochromaticEdgeCount_def, monochromaticEdgeCount_def]
  congr 1; ext e
  simp only [mem_monochromaticEdges_iff, isMonochromaticEdge_def, Function.comp_apply, hf.eq_iff]

/-- Post-composing a coloring with an equivalence of color types preserves the monochromatic edge
count. -/
theorem monochromaticEdgeCount_comp_equiv [DecidableEq C] [DecidableEq C']
    (H : UniformHypergraph r V) (c : V → C) (σ : C ≃ C') :
    monochromaticEdgeCount H (σ ∘ c) = monochromaticEdgeCount H c :=
  monochromaticEdgeCount_comp_of_injective H c σ.injective

/-- A coloring `c` has zero monochromatic edges in `H` iff it is a proper coloring of
`H.toHypergraph`. -/
theorem monochromaticEdgeCount_eq_zero_iff_isProperColoring [DecidableEq C]
    (H : UniformHypergraph r V) (c : V → C) :
    monochromaticEdgeCount H c = 0 ↔ H.toHypergraph.IsProperColoring c := by
  rw [monochromaticEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Hypergraph.isProperColoring_def]
  constructor
  · intro h e he
    rw [toHypergraph_edgeSet] at he; obtain ⟨f, hf, rfl⟩ := he
    have hnf : ¬ IsMonochromaticEdge c f := fun hm ↦ h f (mem_monochromaticEdges_iff.mpr ⟨hf, hm⟩)
    rw [isMonochromaticEdge_def] at hnf; push Not at hnf; exact hnf
  · intro h e he
    rw [mem_monochromaticEdges_iff, isMonochromaticEdge_def] at he
    obtain ⟨u, hu, v, hv, hne⟩ :=
      h (e : Set V) ((coe_mem_toHypergraph_edgeSet (H := H) (e := e)).mpr he.1)
    exact hne (he.2 u hu v hv)

end MonochromaticEdges

/-- The *complete multipartite `r`-uniform hypergraph* induced by `cls : V → ι`: its edges are all
`r`-element subsets of `V` not entirely contained in a single vertex class. -/
def completeMultipartite (r : ℕ) {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (cls : V → ι) : UniformHypergraph r V where
  edges := (Finset.univ.powersetCard r).filter (fun e ↦ ¬ ∃ i : ι, ∀ v ∈ e, cls v = i)
  edge_card e he := by simp only [Finset.mem_filter, Finset.mem_powersetCard] at he; exact he.1.2

lemma completeMultipartite_def (r : ℕ) {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (cls : V → ι) :
    (completeMultipartite r cls).edges =
      (Finset.univ.powersetCard r).filter (fun e ↦ ¬ ∃ i : ι, ∀ v ∈ e, cls v = i) := rfl

@[simp, grind =]
theorem mem_edges_completeMultipartite_iff {r : ℕ} {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq ι] {cls : V → ι} {e : Finset V} :
    e ∈ (completeMultipartite r cls).edges ↔ e.card = r ∧ ¬ ∃ i : ι, ∀ v ∈ e, cls v = i := by
  simp [completeMultipartite_def, Finset.mem_powersetCard]

/-- The *balanced complete `k`-partite `r`-uniform hypergraph* with `n` vertices per class,
modeled on `Fin k × Fin n` with class projection `Prod.fst`. -/
def balancedCompleteMultipartite (k n r : ℕ) : UniformHypergraph r (Fin k × Fin n) :=
  completeMultipartite r Prod.fst

lemma balancedCompleteMultipartite_def (k n r : ℕ) :
    balancedCompleteMultipartite k n r =
      completeMultipartite r (Prod.fst : Fin k × Fin n → Fin k) := rfl

@[simp, grind =]
theorem mem_edges_balancedCompleteMultipartite_iff {k n r : ℕ} {e : Finset (Fin k × Fin n)} :
    e ∈ (balancedCompleteMultipartite k n r).edges ↔
      e.card = r ∧ ¬ ∃ i : Fin k, ∀ v ∈ e, v.1 = i := by
  rw [balancedCompleteMultipartite_def, mem_edges_completeMultipartite_iff]

/-- The *complete `k`-partite `r`-uniform hypergraph* with class sizes `ns : Fin k → ℕ`,
modeled on `(i : Fin k) × Fin (ns i)` with class projection `Sigma.fst`. -/
def completeMultipartiteOfSizes {k : ℕ} (ns : Fin k → ℕ) (r : ℕ) :
    UniformHypergraph r ((i : Fin k) × Fin (ns i)) :=
  completeMultipartite r Sigma.fst

lemma completeMultipartiteOfSizes_def {k : ℕ} (ns : Fin k → ℕ) (r : ℕ) :
    completeMultipartiteOfSizes ns r =
      completeMultipartite r (Sigma.fst : ((i : Fin k) × Fin (ns i)) → Fin k) := rfl

@[simp, grind =]
theorem mem_edges_completeMultipartiteOfSizes_iff {k : ℕ} {ns : Fin k → ℕ} {r : ℕ}
    {e : Finset ((i : Fin k) × Fin (ns i))} :
    e ∈ (completeMultipartiteOfSizes ns r).edges ↔
      e.card = r ∧ ¬ ∃ i : Fin k, ∀ v ∈ e, v.1 = i := by
  rw [completeMultipartiteOfSizes_def, mem_edges_completeMultipartite_iff]

/-! ## Class/Color Counts, Realizability, and Coloring Equivalence -/

section Counts

variable {V ι C C' : Type*} [Fintype V]

/-- The number of vertices in class `i` under class assignment `cls : V → ι`. -/
def classSize [DecidableEq ι] (cls : V → ι) (i : ι) : ℕ :=
  #(Finset.univ.filter (fun v ↦ cls v = i))

lemma classSize_def [DecidableEq ι] (cls : V → ι) (i : ι) :
    classSize cls i = #(Finset.univ.filter (fun v ↦ cls v = i)) := rfl

/-- The sum of all class sizes equals the total number of vertices. -/
theorem sum_classSize_eq_card [Fintype ι] [DecidableEq ι] (cls : V → ι) :
    ∑ i : ι, classSize cls i = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]; rfl

/-- In `Fin k × Fin n` partitioned by `Prod.fst`, every class has size `n`. -/
@[simp]
theorem classSize_prod_fst (k n : ℕ) (i : Fin k) :
    classSize (Prod.fst : Fin k × Fin n → Fin k) i = n := by
  have h : Finset.univ.filter (fun v : Fin k × Fin n ↦ v.1 = i) =
      ({i} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin n)) := by ext ⟨a, b⟩; simp [eq_comm]
  rw [classSize_def, h, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_fin]

/-- In `(j : Fin k) × Fin (ns j)` partitioned by `Sigma.fst`, class `i` has size `ns i`. -/
@[simp]
theorem classSize_sigma_fst {k : ℕ} (ns : Fin k → ℕ) (i : Fin k) :
    classSize (Sigma.fst : ((j : Fin k) × Fin (ns j)) → Fin k) i = ns i := by
  rw [classSize_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (ns i))))
    (fun j _ ↦ ⟨i, j⟩) (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by simpa using h) ?_).symm.trans
    (Finset.card_fin (ns i))
  rintro ⟨j, x⟩ hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; subst hx
  exact ⟨x, Finset.mem_univ x, rfl⟩

/-- The total number of vertices assigned color `γ` under `c : V → C`. -/
def colorCount [DecidableEq C] (c : V → C) (γ : C) : ℕ :=
  #(Finset.univ.filter (fun v ↦ c v = γ))

lemma colorCount_def [DecidableEq C] (c : V → C) (γ : C) :
    colorCount c γ = #(Finset.univ.filter (fun v ↦ c v = γ)) := rfl

/-- The sum of color counts over all colors equals the total number of vertices. -/
theorem sum_colorCount_eq_card [Fintype C] [DecidableEq C] (c : V → C) :
    ∑ γ : C, colorCount c γ = Fintype.card V := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]; rfl

/-- Relabeling colors by `σ : C ≃ C'` preserves color counts at `σ γ`. -/
@[simp]
theorem colorCount_comp_equiv [DecidableEq C] [DecidableEq C'] (c : V → C) (σ : C ≃ C') (γ : C) :
    colorCount (σ ∘ c) (σ γ) = colorCount c γ := by simp [colorCount_def]

/-- The number of vertices in class `i` assigned color `γ` under `cls` and `c`. -/
def colorClassCount [DecidableEq ι] [DecidableEq C] (cls : V → ι) (c : V → C) (γ : C) (i : ι) :
    ℕ := #(Finset.univ.filter (fun v ↦ cls v = i ∧ c v = γ))

lemma colorClassCount_def [DecidableEq ι] [DecidableEq C] (cls : V → ι) (c : V → C) (γ : C)
    (i : ι) : colorClassCount cls c γ i = #(Finset.univ.filter (fun v ↦ cls v = i ∧ c v = γ)) :=
  rfl

/-- Summing `colorClassCount` over all classes recovers `colorCount`. -/
theorem sum_colorClassCount_over_classes [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c : V → C) (γ : C) :
    ∑ i : ι, colorClassCount cls c γ i = colorCount c γ := by
  rw [colorCount_def, Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [colorClassCount_def, Finset.filter_filter]; congr 1; ext v; simp [and_comm]

/-- Summing `colorClassCount` over all colors recovers `classSize`. -/
theorem sum_colorClassCount_over_colors [Fintype C] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c : V → C) (i : ι) :
    ∑ γ : C, colorClassCount cls c γ i = classSize cls i := by
  rw [classSize_def, Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [colorClassCount_def, Finset.filter_filter]

/-- The number of color-`γ` vertices in class `i` is at most the size of class `i`. -/
theorem colorClassCount_le_classSize [DecidableEq ι] [DecidableEq C] (cls : V → ι) (c : V → C)
    (γ : C) (i : ι) : colorClassCount cls c γ i ≤ classSize cls i :=
  Finset.card_le_card fun _ hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1

/-- The number of color-`γ` vertices in class `i` is at most the total count of color `γ`. -/
theorem colorClassCount_le_colorCount [DecidableEq ι] [DecidableEq C] (cls : V → ι) (c : V → C)
    (γ : C) (i : ι) : colorClassCount cls c γ i ≤ colorCount c γ :=
  Finset.card_le_card fun _ hv ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.2

/-- Relabeling colors by `σ : C ≃ C'` preserves color-class counts at `σ γ`. -/
@[simp]
theorem colorClassCount_comp_equiv [DecidableEq ι] [DecidableEq C] [DecidableEq C']
    (cls : V → ι) (c : V → C) (σ : C ≃ C') (γ : C) (i : ι) :
    colorClassCount cls (σ ∘ c) (σ γ) i = colorClassCount cls c γ i := by
  simp [colorClassCount_def]

/-- Any non-negative integer matrix `a : C → ι → ℕ` whose column sums match `classSize cls i` is
realized as the color-class count matrix of some vertex coloring `c : V → C`. -/
theorem exists_coloring_of_colorClassCount [DecidableEq ι] [Fintype C] [DecidableEq C]
    (cls : V → ι) (a : C → ι → ℕ) (ha : ∀ i, ∑ γ : C, a γ i = classSize cls i) :
    ∃ c : V → C, ∀ γ i, colorClassCount cls c γ i = a γ i := by
  have heq : ∀ i : ι, Nonempty ({v : V // cls v = i} ≃ (γ : C) × Fin (a γ i)) := fun i ↦
    ⟨Fintype.equivOfCardEq <| by
      rw [Fintype.card_sigma, Fintype.card_subtype, ← classSize_def, ← ha i]; simp⟩
  let e := fun i ↦ Classical.choice (heq i)
  let c : V → C := fun v ↦ (e (cls v) ⟨v, rfl⟩).1
  have hc_eval : ∀ (i : ι) (v : V) (hv : cls v = i), c v = (e i ⟨v, hv⟩).1 := by
    intro i v hv; subst hv; rfl
  refine ⟨c, fun γ i ↦ ?_⟩
  rw [colorClassCount_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (a γ i))))
    (fun j _ ↦ ((e i).symm ⟨γ, j⟩).1) ?_ ?_ ?_).symm.trans (Finset.card_fin (a γ i))
  · intro j _; set x := (e i).symm ⟨γ, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x.2, by rw [hc_eval i x.1 x.2]; change (e i x).1 = γ; simp [x]⟩
  · intro j₁ _ j₂ _ h
    have hsig : (⟨γ, j₁⟩ : (γ' : C) × Fin (a γ' i)) = ⟨γ, j₂⟩ :=
      (e i).symm.injective (Subtype.ext h)
    simpa using hsig
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hcls, hcv⟩ := hv; rw [hc_eval i v hcls] at hcv
    rcases hp : e i ⟨v, hcls⟩ with ⟨γ', j⟩; simp only [hp] at hcv; subst hcv
    exact ⟨j, Finset.mem_univ j, by
      simpa using congrArg Subtype.val (show (e i).symm ⟨γ', j⟩ = ⟨v, hcls⟩ by
        rw [← hp, Equiv.symm_apply_apply])⟩

end Counts

section MonochromaticAndPolychromaticClasses

variable {V ι C : Type*}

/-- Class `i` is *monochromatic* under `cls` and `c` if all vertices in class `i` have the same
color. -/
def IsMonochromaticClass (cls : V → ι) (c : V → C) (i : ι) : Prop :=
  ∀ u v, cls u = i → cls v = i → c u = c v

lemma isMonochromaticClass_def (cls : V → ι) (c : V → C) (i : ι) :
    IsMonochromaticClass cls c i ↔ ∀ u v, cls u = i → cls v = i → c u = c v := Iff.rfl

@[grind =]
theorem isMonochromaticClass_iff (cls : V → ι) (c : V → C) (i : ι) :
    IsMonochromaticClass cls c i ↔ ∀ u v, cls u = i → cls v = i → c u = c v := Iff.rfl

/-- When `C` is nonempty, class `i` is monochromatic iff some color accounts for all
`classSize cls i` vertices in class `i`. -/
theorem isMonochromaticClass_iff_exists_eq_classSize [Fintype V] [DecidableEq ι] [DecidableEq C]
    [Nonempty C] (cls : V → ι) (c : V → C) (i : ι) :
    IsMonochromaticClass cls c i ↔ ∃ γ : C, colorClassCount cls c γ i = classSize cls i := by
  constructor
  · intro h
    by_cases hne : (Finset.univ.filter (fun v ↦ cls v = i)).Nonempty
    · obtain ⟨u, hu⟩ := hne; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨c u, ?_⟩; rw [colorClassCount_def, classSize_def]; congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, h v u hv hu⟩⟩
    · obtain ⟨γ⟩ := ‹Nonempty C›
      have hsz : classSize cls i = 0 := by
        simp [classSize_def, Finset.not_nonempty_iff_eq_empty.mp hne]
      have hle := colorClassCount_le_classSize cls c γ i; exact ⟨γ, by omega⟩
  · rintro ⟨γ, hγ⟩ u v hu hv
    have heq := Finset.eq_of_subset_of_card_le
      (show Finset.univ.filter (fun w ↦ cls w = i ∧ c w = γ) ⊆
        Finset.univ.filter (fun w ↦ cls w = i) from fun _ hw ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1)
      (by rw [← colorClassCount_def, ← classSize_def, hγ])
    have hmem : ∀ w, cls w = i → c w = γ := fun w hw ↦
      (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)).2.2
    rw [hmem u hu, hmem v hv]

/-- Class `i` is monochromatic iff at most one color has positive count in class `i`. -/
theorem isMonochromaticClass_iff_atMostOnePos [Fintype V] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c : V → C) (i : ι) :
    IsMonochromaticClass cls c i ↔
      ∀ γ₁ γ₂ : C, 0 < colorClassCount cls c γ₁ i → 0 < colorClassCount cls c γ₂ i → γ₁ = γ₂ := by
  constructor
  · intro h γ₁ γ₂ h₁ h₂; rw [colorClassCount_def, Finset.card_pos] at h₁ h₂
    obtain ⟨u, hu⟩ := h₁; obtain ⟨v, hv⟩ := h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← hu.2, ← hv.2]; exact h u v hu.1 hv.1
  · intro h u v hu hv
    have hpos : ∀ w, cls w = i → 0 < colorClassCount cls c (c w) i := fun w hw ↦
      Finset.card_pos.mpr ⟨w, by simp [hw]⟩
    exact h (c u) (c v) (hpos u hu) (hpos v hv)

/-- Class `i` is *polychromatic* under `cls` and `c` if it is not monochromatic. -/
def IsPolychromaticClass (cls : V → ι) (c : V → C) (i : ι) : Prop :=
  ¬ IsMonochromaticClass cls c i

lemma isPolychromaticClass_def (cls : V → ι) (c : V → C) (i : ι) :
    IsPolychromaticClass cls c i ↔ ¬ IsMonochromaticClass cls c i := Iff.rfl

/-- Class `i` is polychromatic iff it contains two vertices of distinct colors. -/
theorem isPolychromaticClass_iff_exists_ne (cls : V → ι) (c : V → C) (i : ι) :
    IsPolychromaticClass cls c i ↔ ∃ u v, cls u = i ∧ cls v = i ∧ c u ≠ c v := by
  rw [isPolychromaticClass_def, isMonochromaticClass_def]; push Not; rfl

/-- Class `i` is polychromatic iff two distinct colors each occur in class `i`. -/
theorem isPolychromaticClass_iff_exists_two_colors_pos [Fintype V] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c : V → C) (i : ι) :
    IsPolychromaticClass cls c i ↔
      ∃ γ₁ γ₂ : C, γ₁ ≠ γ₂ ∧
        0 < colorClassCount cls c γ₁ i ∧ 0 < colorClassCount cls c γ₂ i := by
  rw [isPolychromaticClass_def, isMonochromaticClass_iff_atMostOnePos]; push Not
  exact ⟨fun ⟨γ₁, γ₂, h₁, h₂, hne⟩ ↦ ⟨γ₁, γ₂, hne, h₁, h₂⟩,
    fun ⟨γ₁, γ₂, hne, h₁, h₂⟩ ↦ ⟨γ₁, γ₂, h₁, h₂, hne⟩⟩

end MonochromaticAndPolychromaticClasses

section Equivalence

variable {V ι C : Type*}

/-- Two colorings `c₁, c₂ : V → C` are *color-equivalent* if `c₂` is obtained from `c₁` by
permuting the color palette. -/
def ColorEquiv (c₁ c₂ : V → C) : Prop :=
  ∃ σ : Equiv.Perm C, ∀ v, c₂ v = σ (c₁ v)

lemma colorEquiv_def (c₁ c₂ : V → C) :
    ColorEquiv c₁ c₂ ↔ ∃ σ : Equiv.Perm C, ∀ v, c₂ v = σ (c₁ v) := Iff.rfl

/-- `ColorEquiv` is reflexive. -/
@[refl]
theorem ColorEquiv.refl (c : V → C) : ColorEquiv c c := ⟨Equiv.refl C, fun _ ↦ rfl⟩

/-- `ColorEquiv` is symmetric. -/
@[symm]
theorem ColorEquiv.symm {c₁ c₂ : V → C} (h : ColorEquiv c₁ c₂) : ColorEquiv c₂ c₁ :=
  let ⟨σ, hσ⟩ := h; ⟨σ.symm, fun v ↦ by rw [hσ v, Equiv.symm_apply_apply]⟩

/-- `ColorEquiv` is transitive. -/
@[trans]
theorem ColorEquiv.trans {c₁ c₂ c₃ : V → C} (h₁ : ColorEquiv c₁ c₂) (h₂ : ColorEquiv c₂ c₃) :
    ColorEquiv c₁ c₃ :=
  let ⟨σ₁, hσ₁⟩ := h₁; let ⟨σ₂, hσ₂⟩ := h₂
  ⟨σ₁.trans σ₂, fun v ↦ by rw [hσ₂ v, hσ₁ v]; rfl⟩

/-- Two colorings `c₁, c₂ : V → C` of `(V, cls)` are *equivalent* if they agree up to a
permutation of colors, a permutation of classes, and a class-respecting permutation of vertices. -/
def ColoringEquiv (cls : V → ι) (c₁ c₂ : V → C) : Prop :=
  ∃ (σ : Equiv.Perm C) (π : Equiv.Perm ι) (e : Equiv.Perm V),
    (∀ v, cls (e v) = π (cls v)) ∧ ∀ v, c₂ (e v) = σ (c₁ v)

lemma coloringEquiv_def (cls : V → ι) (c₁ c₂ : V → C) :
    ColoringEquiv cls c₁ c₂ ↔
      ∃ (σ : Equiv.Perm C) (π : Equiv.Perm ι) (e : Equiv.Perm V),
        (∀ v, cls (e v) = π (cls v)) ∧ ∀ v, c₂ (e v) = σ (c₁ v) := Iff.rfl

/-- `ColoringEquiv` is reflexive. -/
@[refl]
theorem ColoringEquiv.refl (cls : V → ι) (c : V → C) : ColoringEquiv cls c c :=
  ⟨Equiv.refl C, Equiv.refl ι, Equiv.refl V, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `ColoringEquiv` is symmetric. -/
@[symm]
theorem ColoringEquiv.symm {cls : V → ι} {c₁ c₂ : V → C} (h : ColoringEquiv cls c₁ c₂) :
    ColoringEquiv cls c₂ c₁ := by
  obtain ⟨σ, π, e, hcls, hc⟩ := h
  exact ⟨σ.symm, π.symm, e.symm,
    fun v ↦ π.injective (by rw [Equiv.apply_symm_apply, ← hcls (e.symm v), Equiv.apply_symm_apply]),
    fun v ↦ σ.injective (by rw [Equiv.apply_symm_apply, ← hc (e.symm v), Equiv.apply_symm_apply])⟩

/-- `ColoringEquiv` is transitive. -/
@[trans]
theorem ColoringEquiv.trans {cls : V → ι} {c₁ c₂ c₃ : V → C}
    (h₁ : ColoringEquiv cls c₁ c₂) (h₂ : ColoringEquiv cls c₂ c₃) : ColoringEquiv cls c₁ c₃ := by
  obtain ⟨σ₁, π₁, e₁, hcls₁, hc₁⟩ := h₁; obtain ⟨σ₂, π₂, e₂, hcls₂, hc₂⟩ := h₂
  exact ⟨σ₁.trans σ₂, π₁.trans π₂, e₁.trans e₂,
    fun v ↦ by simp [hcls₂, hcls₁], fun v ↦ by simp [hc₂, hc₁]⟩

/-- Color-equivalent colorings are equivalent as multipartite colorings. -/
theorem ColoringEquiv.of_colorEquiv {cls : V → ι} {c₁ c₂ : V → C} (h : ColorEquiv c₁ c₂) :
    ColoringEquiv cls c₁ c₂ :=
  let ⟨σ, hσ⟩ := h; ⟨σ, Equiv.refl ι, Equiv.refl V, fun _ ↦ rfl, hσ⟩

private lemma map_mem_monochromaticEdges_completeMultipartite {r : ℕ} [Fintype V] [Fintype ι]
    [DecidableEq ι] [DecidableEq C] {cls : V → ι} {c₁ c₂ : V → C}
    (σ : Equiv.Perm C) (π : Equiv.Perm ι) (e : Equiv.Perm V)
    (hcls : ∀ v, cls (e v) = π (cls v)) (hc : ∀ v, c₂ (e v) = σ (c₁ v))
    {s : Finset V} (hs : s ∈ monochromaticEdges (completeMultipartite r cls) c₁) :
    s.map e.toEmbedding ∈ monochromaticEdges (completeMultipartite r cls) c₂ := by
  simp only [mem_monochromaticEdges_iff, mem_edges_completeMultipartite_iff,
    isMonochromaticEdge_def] at hs ⊢
  obtain ⟨⟨hcard, hnot⟩, hm⟩ := hs
  refine ⟨⟨by simp [hcard], fun ⟨i, hi⟩ ↦ hnot ⟨π.symm i, fun u hu ↦ π.injective ?_⟩⟩, ?_⟩
  · rw [Equiv.apply_symm_apply, ← hcls u]; exact hi (e u) (Finset.mem_map_of_mem e.toEmbedding hu)
  · intro x hx y hy; rw [Finset.mem_map] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, hc u, hc v]; exact congrArg σ (hm u hu v hv)

/-- Equivalent multipartite colorings yield the same number of monochromatic edges in
`completeMultipartite r cls`. -/
theorem ColoringEquiv.monochromaticEdgeCount_eq {r : ℕ} [Fintype V] [Fintype ι]
    [DecidableEq ι] [DecidableEq C] {cls : V → ι} {c₁ c₂ : V → C}
    (h : ColoringEquiv cls c₁ c₂) :
    monochromaticEdgeCount (completeMultipartite r cls) c₁ =
      monochromaticEdgeCount (completeMultipartite r cls) c₂ := by
  obtain ⟨σ, π, e, hcls, hc⟩ := h
  have hcls' : ∀ v, cls (e.symm v) = π.symm (cls v) := fun v ↦
    π.injective (by rw [Equiv.apply_symm_apply, ← hcls (e.symm v), Equiv.apply_symm_apply])
  have hc' : ∀ v, c₁ (e.symm v) = σ.symm (c₂ v) := fun v ↦
    σ.injective (by rw [Equiv.apply_symm_apply, ← hc (e.symm v), Equiv.apply_symm_apply])
  rw [monochromaticEdgeCount_def, monochromaticEdgeCount_def]
  exact Finset.card_bij (fun s _ ↦ s.map e.toEmbedding)
    (fun _ hs ↦ map_mem_monochromaticEdges_completeMultipartite σ π e hcls hc hs)
    (fun _ _ _ _ hmap ↦ Finset.map_injective e.toEmbedding hmap)
    (fun t ht ↦ ⟨t.map e.symm.toEmbedding,
      map_mem_monochromaticEdges_completeMultipartite σ.symm π.symm e.symm hcls' hc' ht,
      by ext x; simp⟩)

/-- Two colorings of `(V, cls)` are equivalent iff their color-class count matrices agree up to a
permutation of colors and a permutation of classes. -/
theorem coloringEquiv_iff_exists_perm_counts [Fintype V] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c₁ c₂ : V → C) :
    ColoringEquiv cls c₁ c₂ ↔
      ∃ (σ : Equiv.Perm C) (π : Equiv.Perm ι),
        ∀ γ i, colorClassCount cls c₂ (σ γ) (π i) = colorClassCount cls c₁ γ i := by
  constructor
  · rintro ⟨σ, π, e, hcls, hc⟩; refine ⟨σ, π, fun γ i ↦ ?_⟩
    rw [colorClassCount_def, colorClassCount_def]
    refine (Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨by rw [hcls v, hv.1], by rw [hc v, hv.2]⟩)
      (fun _ _ _ _ huv ↦ e.injective huv) fun w hw ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have h1 := hcls (e.symm w); have h2 := hc (e.symm w); rw [Equiv.apply_symm_apply] at h1 h2
    exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      π.injective (h1.symm.trans hw.1), σ.injective (h2.symm.trans hw.2)⟩,
      Equiv.apply_symm_apply e w⟩
  · rintro ⟨σ, π, hcnt⟩
    have hf : ∀ p : C × ι, Nonempty ({v : V // cls v = p.2 ∧ c₁ v = p.1} ≃
        {w : V // cls w = π p.2 ∧ c₂ w = σ p.1}) := fun ⟨γ, i⟩ ↦
      ⟨Fintype.equivOfCardEq <| by
        rw [Fintype.card_subtype, Fintype.card_subtype, ← colorClassCount_def,
          ← colorClassCount_def, hcnt γ i]⟩
    let f := fun p ↦ Classical.choice (hf p)
    let g₁ : V ≃ (p : C × ι) × {v : V // cls v = p.2 ∧ c₁ v = p.1} :=
      { toFun := fun v ↦ ⟨(c₁ v, cls v), ⟨v, rfl, rfl⟩⟩, invFun := fun x ↦ x.2.1
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨γ, i⟩, ⟨v, h1, h2⟩⟩; dsimp only at h1 h2; subst h1; subst h2; rfl }
    let g₂ : V ≃ (p : C × ι) × {w : V // cls w = π p.2 ∧ c₂ w = σ p.1} :=
      { toFun := fun w ↦ ⟨(σ.symm (c₂ w), π.symm (cls w)),
          ⟨w, (Equiv.apply_symm_apply π (cls w)).symm, (Equiv.apply_symm_apply σ (c₂ w)).symm⟩⟩
        invFun := fun x ↦ x.2.1, left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨γ, i⟩, ⟨w, h1, h2⟩⟩
          have hp : (σ.symm (c₂ w), π.symm (cls w)) = (γ, i) := by simp [h1, h2]
          refine Sigma.ext hp ?_; cases hp; rfl }
    let e : Equiv.Perm V := (g₁.trans (Equiv.sigmaCongrRight f)).trans g₂.symm
    exact ⟨σ, π, e, fun v ↦ (f (c₁ v, cls v) ⟨v, rfl, rfl⟩).2.1,
      fun v ↦ (f (c₁ v, cls v) ⟨v, rfl, rfl⟩).2.2⟩

/-- Specialization of `coloringEquiv_iff_exists_perm_counts` to `Fin k × Fin n` with `Prod.fst`. -/
theorem coloringEquiv_iff_exists_perm_counts_balanced {k n : ℕ} [DecidableEq C]
    (c₁ c₂ : Fin k × Fin n → C) :
    ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c₁ c₂ ↔
      ∃ (σ : Equiv.Perm C) (π : Equiv.Perm (Fin k)),
        ∀ γ i, colorClassCount Prod.fst c₂ (σ γ) (π i) = colorClassCount Prod.fst c₁ γ i :=
  coloringEquiv_iff_exists_perm_counts Prod.fst c₁ c₂

/-- For `2`-colorings of `Fin k × Fin n`, equivalence holds iff the per-class color-`0` counts
agree up to a permutation of classes and optional color swap `x ↦ n - x`. -/
theorem coloringEquiv_balanced_fin2_iff {k n : ℕ} (c₁ c₂ : Fin k × Fin n → Fin 2) :
    ColoringEquiv (Prod.fst : Fin k × Fin n → Fin k) c₁ c₂ ↔
      ∃ π : Equiv.Perm (Fin k),
        (∀ i, colorClassCount Prod.fst c₂ 0 (π i) = colorClassCount Prod.fst c₁ 0 i) ∨
        (∀ i, colorClassCount Prod.fst c₂ 0 (π i) = n - colorClassCount Prod.fst c₁ 0 i) := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hsum : ∀ (c : Fin k × Fin n → Fin 2) (i : Fin k),
      colorClassCount Prod.fst c 0 i + colorClassCount Prod.fst c 1 i = n := fun c i ↦ by
    simpa [Fin.sum_univ_two, classSize_prod_fst] using
      sum_colorClassCount_over_colors (Prod.fst : Fin k × Fin n → Fin k) c i
  rw [coloringEquiv_iff_exists_perm_counts_balanced]
  constructor
  · rintro ⟨σ, π, hcnt⟩; refine ⟨π, ?_⟩
    rcases hfin2 (σ 0) with h0 | h0
    · exact Or.inl fun i ↦ by simpa [h0] using hcnt 0 i
    · exact Or.inr fun i ↦ by
        have h1 : σ 1 = 0 := (hfin2 (σ 1)).resolve_right fun h1 ↦
          absurd (σ.injective (h0.trans h1.symm)) (by decide)
        have hci := hcnt 1 i; rw [h1] at hci; have := hsum c₁ i; omega
  · rintro ⟨π, h | h⟩
    · refine ⟨Equiv.refl (Fin 2), π, fun γ i ↦ ?_⟩
      rcases hfin2 γ with rfl | rfl
      · simpa using h i
      · have := hsum c₁ i; have := hsum c₂ (π i); have := h i; simp only [Equiv.refl_apply]; omega
    · refine ⟨Equiv.swap (0 : Fin 2) 1, π, fun γ i ↦ ?_⟩
      rcases hfin2 γ with rfl | rfl
      · have := hsum c₁ i; have := hsum c₂ (π i); have := h i
        simp only [Equiv.swap_apply_left]; omega
      · have := hsum c₁ i; have := h i; simp only [Equiv.swap_apply_right]; omega

end Equivalence

/-! ## Counting Identities and Recoloring / Swapping Difference Formulas -/

section CountingFormulas

variable {r : ℕ} {V ι C : Type*} [Fintype V]

private lemma powersetCard_colorClass_disjoint [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (hr : 1 ≤ r) (cls : V → ι) (c : V → C) (γ : C) :
    ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i ↦ (Finset.univ.filter (fun v ↦ cls v = i ∧ c v = γ)).powersetCard r) := by
  intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
  rw [Finset.mem_powersetCard] at hei hej
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
  exact hij ((Finset.mem_filter.mp (hei.1 hv)).2.1.symm.trans
    (Finset.mem_filter.mp (hej.1 hv)).2.1)

private lemma powersetCard_colorClass_biUnion_subset [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [DecidableEq C] (cls : V → ι) (c : V → C) (γ : C) :
    Finset.univ.biUnion
        (fun i : ι ↦ (Finset.univ.filter (fun v ↦ cls v = i ∧ c v = γ)).powersetCard r) ⊆
      (Finset.univ.filter (fun v ↦ c v = γ)).powersetCard r := by
  intro e he; rw [Finset.mem_biUnion] at he; obtain ⟨i, _, hei⟩ := he
  rw [Finset.mem_powersetCard] at hei ⊢
  exact ⟨fun v hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, (Finset.mem_filter.mp (hei.1 hv)).2.2⟩, hei.2⟩

/-- For `1 ≤ r`, the sum of `(colorClassCount cls c γ i).choose r` over all classes is at most
`(colorCount c γ).choose r`. -/
theorem sum_choose_colorClassCount_le_choose_colorCount [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (hr : 1 ≤ r) (cls : V → ι) (c : V → C) (γ : C) :
    ∑ i : ι, (colorClassCount cls c γ i).choose r ≤ (colorCount c γ).choose r := by
  classical
  have hcard := Finset.card_le_card (powersetCard_colorClass_biUnion_subset (r := r) cls c γ)
  rw [Finset.card_biUnion (powersetCard_colorClass_disjoint hr cls c γ)] at hcard
  simpa only [Finset.card_powersetCard, ← colorClassCount_def, ← colorCount_def] using hcard

private lemma monochromaticEdgeCount_completeMultipartite_of_subset [Fintype ι] [DecidableEq ι]
    [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι) (c : V → C) (s : Finset C) (hs : ∀ v, c v ∈ s) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      ∑ γ ∈ s, ((colorCount c γ).choose r - ∑ i : ι, (colorClassCount cls c γ i).choose r) := by
  classical
  let E : C → Finset (Finset V) := fun γ ↦
    (Finset.univ.filter (fun v ↦ c v = γ)).powersetCard r \ Finset.univ.biUnion
      (fun i : ι ↦ (Finset.univ.filter (fun v ↦ cls v = i ∧ c v = γ)).powersetCard r)
  have hE_mem : ∀ (γ : C) (e : Finset V),
      e ∈ E γ ↔ e.card = r ∧ (∀ v ∈ e, c v = γ) ∧ ¬ ∃ i : ι, ∀ v ∈ e, cls v = i := fun γ e ↦ by
    simp only [E, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_biUnion,
      Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨⟨hS, hcard⟩, hnot⟩
      have hS' : ∀ v ∈ e, c v = γ := fun v hv ↦ (Finset.mem_filter.mp (hS hv)).2
      exact ⟨hcard, hS', fun i hi ↦ hnot i
        ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hi v hv, hS' v hv⟩, hcard⟩⟩
    · rintro ⟨hcard, hS, hnot⟩
      exact ⟨⟨fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hS v hv⟩, hcard⟩,
        fun i ⟨hTi, _⟩ ↦ hnot i fun v hv ↦ (Finset.mem_filter.mp (hTi hv)).2.1⟩
  have hbiUnion : monochromaticEdges (completeMultipartite r cls) c = s.biUnion E := by
    ext e
    simp only [mem_monochromaticEdges_iff, mem_edges_completeMultipartite_iff, Finset.mem_biUnion,
      hE_mem]
    refine ⟨fun ⟨⟨hcard, hnot⟩, hm⟩ ↦ ?_, fun ⟨γ, _, hcard, hγ, hnot⟩ ↦
      ⟨⟨hcard, hnot⟩,
        (isMonochromaticEdge_iff_exists_color (Finset.card_pos.mp (by omega))).mpr ⟨γ, hγ⟩⟩⟩
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨γ, hγ⟩ := (isMonochromaticEdge_iff_exists_color hne).mp hm; obtain ⟨v, hv⟩ := hne
    exact ⟨γ, hγ v hv ▸ hs v, hcard, hγ, hnot⟩
  have hdisj : (s : Set C).PairwiseDisjoint E := fun γ₁ _ γ₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂; rw [hE_mem] at he₁ he₂
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact hne ((he₁.2.1 v hv).symm.trans (he₂.2.1 v hv))
  rw [monochromaticEdgeCount_def, hbiUnion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.card_sdiff_of_subset (powersetCard_colorClass_biUnion_subset (r := r) cls c γ),
    Finset.card_biUnion (powersetCard_colorClass_disjoint hr cls c γ)]
  simp only [Finset.card_powersetCard, ← colorCount_def, ← colorClassCount_def]

private lemma monochromaticEdgeCount_completeMultipartite_of_subset_int [Fintype ι] [DecidableEq ι]
    [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι) (c : V → C) (s : Finset C) (hs : ∀ v, c v ∈ s) :
    (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) =
      ∑ γ ∈ s, (((colorCount c γ).choose r : ℤ) -
        ∑ i : ι, ((colorClassCount cls c γ i).choose r : ℤ)) := by
  rw [monochromaticEdgeCount_completeMultipartite_of_subset hr cls c s hs, Nat.cast_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [Nat.cast_sub (sum_choose_colorClassCount_le_choose_colorCount hr cls c γ), Nat.cast_sum]

/-- Exact monochromatic edge counting formula in `ℕ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite [Fintype ι] [DecidableEq ι] [Fintype C]
    [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι) (c : V → C) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      ∑ γ : C, ((colorCount c γ).choose r - ∑ i : ι, (colorClassCount cls c γ i).choose r) :=
  monochromaticEdgeCount_completeMultipartite_of_subset hr cls c Finset.univ fun _ ↦
    Finset.mem_univ _

/-- Exact monochromatic edge counting formula in `ℤ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite_int [Fintype ι] [DecidableEq ι] [Fintype C]
    [DecidableEq C] (hr : 1 ≤ r) (cls : V → ι) (c : V → C) :
    (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) =
      ∑ γ : C, (((colorCount c γ).choose r : ℤ) -
        ∑ i : ι, ((colorClassCount cls c γ i).choose r : ℤ)) :=
  monochromaticEdgeCount_completeMultipartite_of_subset_int hr cls c Finset.univ fun _ ↦
    Finset.mem_univ _

/-- For a `2`-coloring `c : V → Fin 2`, `colorCount c 0 + colorCount c 1 = Fintype.card V`. -/
theorem colorCount_fin2_add (c : V → Fin 2) :
    colorCount c 0 + colorCount c 1 = Fintype.card V := by
  simpa [Fin.sum_univ_two] using sum_colorCount_eq_card c

/-- For a `2`-coloring `c : V → Fin 2`, `colorCount c 1 = Fintype.card V - colorCount c 0`. -/
theorem colorCount_fin2_one (c : V → Fin 2) :
    colorCount c 1 = Fintype.card V - colorCount c 0 := by have := colorCount_fin2_add c; omega

/-- For a `2`-coloring `c : V → Fin 2`, the counts in class `i` sum to `classSize cls i`. -/
theorem colorClassCount_fin2_add [DecidableEq ι] (cls : V → ι) (c : V → Fin 2) (i : ι) :
    colorClassCount cls c 0 i + colorClassCount cls c 1 i = classSize cls i := by
  simpa [Fin.sum_univ_two] using sum_colorClassCount_over_colors cls c i

/-- For a `2`-coloring, `colorClassCount cls c 1 i` equals
`classSize cls i - colorClassCount cls c 0 i`. -/
theorem colorClassCount_fin2_one [DecidableEq ι] (cls : V → ι) (c : V → Fin 2) (i : ι) :
    colorClassCount cls c 1 i = classSize cls i - colorClassCount cls c 0 i := by
  have := colorClassCount_fin2_add cls c i; omega

/-- Exact `2`-color monochromatic edge count in `ℕ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite_two [Fintype ι] [DecidableEq ι] (hr : 1 ≤ r)
    (cls : V → ι) (c : V → Fin 2) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      ((colorCount c 0).choose r - ∑ i : ι, (colorClassCount cls c 0 i).choose r) +
      ((colorCount c 1).choose r - ∑ i : ι, (colorClassCount cls c 1 i).choose r) := by
  rw [monochromaticEdgeCount_completeMultipartite hr cls c, Fin.sum_univ_two]

/-- Exact `2`-color monochromatic edge count in `ℤ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite_two_int [Fintype ι] [DecidableEq ι]
    (hr : 1 ≤ r) (cls : V → ι) (c : V → Fin 2) :
    (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) =
      (((colorCount c 0).choose r : ℤ) - ∑ i : ι, ((colorClassCount cls c 0 i).choose r : ℤ)) +
      (((colorCount c 1).choose r : ℤ) - ∑ i : ι, ((colorClassCount cls c 1 i).choose r : ℤ)) := by
  rw [monochromaticEdgeCount_completeMultipartite_int hr cls c, Fin.sum_univ_two]

/-- Exact `2`-color monochromatic edge count in `ℕ` for `balancedCompleteMultipartite`. -/
theorem monochromaticEdgeCount_balanced_two {k n : ℕ} (hr : 1 ≤ r) (c : Fin k × Fin n → Fin 2) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) c =
      ((colorCount c 0).choose r - ∑ i : Fin k, (colorClassCount Prod.fst c 0 i).choose r) +
      ((k * n - colorCount c 0).choose r -
        ∑ i : Fin k, (n - colorClassCount Prod.fst c 0 i).choose r) := by
  rw [balancedCompleteMultipartite_def,
    monochromaticEdgeCount_completeMultipartite_two hr Prod.fst c, colorCount_fin2_one]
  simp only [Fintype.card_prod, Fintype.card_fin, colorClassCount_fin2_one, classSize_prod_fst]

/-- Exact `2`-color monochromatic edge count in `ℤ` for `balancedCompleteMultipartite`. -/
theorem monochromaticEdgeCount_balanced_two_int {k n : ℕ} (hr : 1 ≤ r)
    (c : Fin k × Fin n → Fin 2) :
    (monochromaticEdgeCount (balancedCompleteMultipartite k n r) c : ℤ) =
      (((colorCount c 0).choose r : ℤ) -
        ∑ i : Fin k, ((colorClassCount Prod.fst c 0 i).choose r : ℤ)) +
      (((k * n - colorCount c 0).choose r : ℤ) -
        ∑ i : Fin k, ((n - colorClassCount Prod.fst c 0 i).choose r : ℤ)) := by
  rw [balancedCompleteMultipartite_def,
    monochromaticEdgeCount_completeMultipartite_two_int hr Prod.fst c, colorCount_fin2_one]
  simp only [Fintype.card_prod, Fintype.card_fin, colorClassCount_fin2_one, classSize_prod_fst]

/-- Exact `2`-color monochromatic edge count in `ℕ` for `completeMultipartiteOfSizes`. -/
theorem monochromaticEdgeCount_completeMultipartiteOfSizes_two {k : ℕ} (ns : Fin k → ℕ)
    (hr : 1 ≤ r) (c : ((i : Fin k) × Fin (ns i)) → Fin 2) :
    monochromaticEdgeCount (completeMultipartiteOfSizes ns r) c =
      ((colorCount c 0).choose r - ∑ i : Fin k, (colorClassCount Sigma.fst c 0 i).choose r) +
      (((∑ i : Fin k, ns i) - colorCount c 0).choose r -
        ∑ i : Fin k, (ns i - colorClassCount Sigma.fst c 0 i).choose r) := by
  rw [completeMultipartiteOfSizes_def,
    monochromaticEdgeCount_completeMultipartite_two hr Sigma.fst c, colorCount_fin2_one]
  simp only [Fintype.card_sigma, Fintype.card_fin, colorClassCount_fin2_one, classSize_sigma_fst]

/-- Exact `2`-color monochromatic edge count in `ℤ` for `completeMultipartiteOfSizes`. -/
theorem monochromaticEdgeCount_completeMultipartiteOfSizes_two_int {k : ℕ} (ns : Fin k → ℕ)
    (hr : 1 ≤ r) (c : ((i : Fin k) × Fin (ns i)) → Fin 2) :
    (monochromaticEdgeCount (completeMultipartiteOfSizes ns r) c : ℤ) =
      (((colorCount c 0).choose r : ℤ) -
        ∑ i : Fin k, ((colorClassCount Sigma.fst c 0 i).choose r : ℤ)) +
      ((((∑ i : Fin k, ns i) - colorCount c 0).choose r : ℤ) -
        ∑ i : Fin k, ((ns i - colorClassCount Sigma.fst c 0 i).choose r : ℤ)) := by
  rw [completeMultipartiteOfSizes_def,
    monochromaticEdgeCount_completeMultipartite_two_int hr Sigma.fst c, colorCount_fin2_one]
  simp only [Fintype.card_sigma, Fintype.card_fin, colorClassCount_fin2_one, classSize_sigma_fst]

/-- For a `3`-coloring `c : V → Fin 3`, the counts of colors `0`, `1`, and `2` sum to `card V`. -/
theorem colorCount_fin3_add (c : V → Fin 3) :
    colorCount c 0 + colorCount c 1 + colorCount c 2 = Fintype.card V := by
  simpa [Fin.sum_univ_three] using sum_colorCount_eq_card c

/-- For a `3`-coloring `c : V → Fin 3`, the color counts in class `i` sum to `classSize cls i`. -/
theorem colorClassCount_fin3_add [DecidableEq ι] (cls : V → ι) (c : V → Fin 3) (i : ι) :
    colorClassCount cls c 0 i + colorClassCount cls c 1 i + colorClassCount cls c 2 i =
      classSize cls i := by
  simpa [Fin.sum_univ_three] using sum_colorClassCount_over_colors cls c i

/-- Exact `3`-color monochromatic edge count in `ℕ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite_three [Fintype ι] [DecidableEq ι] (hr : 1 ≤ r)
    (cls : V → ι) (c : V → Fin 3) :
    monochromaticEdgeCount (completeMultipartite r cls) c =
      ((colorCount c 0).choose r - ∑ i : ι, (colorClassCount cls c 0 i).choose r) +
      ((colorCount c 1).choose r - ∑ i : ι, (colorClassCount cls c 1 i).choose r) +
      ((colorCount c 2).choose r - ∑ i : ι, (colorClassCount cls c 2 i).choose r) := by
  rw [monochromaticEdgeCount_completeMultipartite hr cls c, Fin.sum_univ_three]

/-- Exact `3`-color monochromatic edge count in `ℤ` for `completeMultipartite r cls` (`1 ≤ r`). -/
theorem monochromaticEdgeCount_completeMultipartite_three_int [Fintype ι] [DecidableEq ι]
    (hr : 1 ≤ r) (cls : V → ι) (c : V → Fin 3) :
    (monochromaticEdgeCount (completeMultipartite r cls) c : ℤ) =
      (((colorCount c 0).choose r : ℤ) - ∑ i : ι, ((colorClassCount cls c 0 i).choose r : ℤ)) +
      (((colorCount c 1).choose r : ℤ) - ∑ i : ι, ((colorClassCount cls c 1 i).choose r : ℤ)) +
      (((colorCount c 2).choose r : ℤ) - ∑ i : ι, ((colorClassCount cls c 2 i).choose r : ℤ)) := by
  rw [monochromaticEdgeCount_completeMultipartite_int hr cls c, Fin.sum_univ_three]

/-- Exact `3`-color monochromatic edge count in `ℕ` for `balancedCompleteMultipartite`. -/
theorem monochromaticEdgeCount_balanced_three {k n : ℕ} (hr : 1 ≤ r) (c : Fin k × Fin n → Fin 3) :
    monochromaticEdgeCount (balancedCompleteMultipartite k n r) c =
      ((colorCount c 0).choose r - ∑ i : Fin k, (colorClassCount Prod.fst c 0 i).choose r) +
      ((colorCount c 1).choose r - ∑ i : Fin k, (colorClassCount Prod.fst c 1 i).choose r) +
      ((colorCount c 2).choose r - ∑ i : Fin k, (colorClassCount Prod.fst c 2 i).choose r) :=
  monochromaticEdgeCount_completeMultipartite_three hr Prod.fst c

/-- Exact `3`-color monochromatic edge count in `ℤ` for `balancedCompleteMultipartite`. -/
theorem monochromaticEdgeCount_balanced_three_int {k n : ℕ} (hr : 1 ≤ r)
    (c : Fin k × Fin n → Fin 3) :
    (monochromaticEdgeCount (balancedCompleteMultipartite k n r) c : ℤ) =
      (((colorCount c 0).choose r : ℤ) -
        ∑ i : Fin k, ((colorClassCount Prod.fst c 0 i).choose r : ℤ)) +
      (((colorCount c 1).choose r : ℤ) -
        ∑ i : Fin k, ((colorClassCount Prod.fst c 1 i).choose r : ℤ)) +
      (((colorCount c 2).choose r : ℤ) -
        ∑ i : Fin k, ((colorClassCount Prod.fst c 2 i).choose r : ℤ)) :=
  monochromaticEdgeCount_completeMultipartite_three_int hr Prod.fst c

end CountingFormulas

section RecoloringAndSwapping

variable {r : ℕ} {V ι C : Type*} [Fintype V]

private lemma card_filter_update_sub {P Q : V → Prop} [DecidablePred P] [DecidablePred Q] {v : V}
    (h : ∀ u, u ≠ v → (P u ↔ Q u)) :
    #(Finset.univ.filter Q) =
      #(Finset.univ.filter P) + (if Q v then 1 else 0) - (if P v then 1 else 0) := by
  classical
  have herase : (Finset.univ.filter Q).erase v = (Finset.univ.filter P).erase v := by
    ext u; by_cases huv : u = v <;> simp [huv, h]
  have hcard : ∀ (R : V → Prop) [DecidablePred R],
      #((Finset.univ.filter R).erase v) + (if R v then 1 else 0) = #(Finset.univ.filter R) := by
    intro R _
    by_cases hv : R v
    · simpa [hv] using Finset.card_erase_add_one (a := v) (s := Finset.univ.filter R) (by simp [hv])
    · simp [hv]
  have hQ := hcard Q; have hP := hcard P; rw [herase] at hQ; omega

/-- Every vertex `v` witnesses that its own color occurs at least once. -/
theorem one_le_colorCount_self [DecidableEq C] (c : V → C) (v : V) : 1 ≤ colorCount c (c v) :=
  Finset.one_le_card.mpr ⟨v, by simp⟩

/-- Every vertex `v` witnesses that its own color occurs at least once in its own class. -/
theorem one_le_colorClassCount_self [DecidableEq ι] [DecidableEq C] (cls : V → ι) (c : V → C)
    (v : V) : 1 ≤ colorClassCount cls c (c v) (cls v) := Finset.one_le_card.mpr ⟨v, by simp⟩

/-- Change in `colorCount` when recoloring a single vertex `v` to color `β`. -/
theorem colorCount_update [DecidableEq V] [DecidableEq C] (c : V → C) (v : V) (β γ : C) :
    colorCount (Function.update c v β) γ =
      colorCount c γ + (if γ = β then 1 else 0) - (if γ = c v then 1 else 0) := by
  simpa only [colorCount_def, Function.update_self, eq_comm (a := γ)] using
    card_filter_update_sub (P := fun u ↦ c u = γ) (Q := fun u ↦ Function.update c v β u = γ)
      (v := v) fun u huv ↦ by simp [Function.update_of_ne huv]

/-- Change in `colorClassCount` when recoloring a single vertex `v` to color `β`. -/
theorem colorClassCount_update [DecidableEq V] [DecidableEq ι] [DecidableEq C] (cls : V → ι)
    (c : V → C) (v : V) (β γ : C) (i : ι) :
    colorClassCount cls (Function.update c v β) γ i =
      colorClassCount cls c γ i + (if cls v = i ∧ γ = β then 1 else 0) -
        (if cls v = i ∧ γ = c v then 1 else 0) := by
  simpa only [colorClassCount_def, Function.update_self, eq_comm (a := γ)] using
    card_filter_update_sub (P := fun u ↦ cls u = i ∧ c u = γ)
      (Q := fun u ↦ cls u = i ∧ Function.update c v β u = γ)
      (v := v) fun u huv ↦ by simp [Function.update_of_ne huv]

private lemma choose_succ_sub_choose_int (m r : ℕ) :
    ((m + 1).choose (r + 1) : ℤ) - (m.choose (r + 1) : ℤ) = (m.choose r : ℤ) := by
  have h : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
  omega

private lemma choose_pred_sub_choose_int {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ((m - 1).choose (r + 1) : ℤ) - (m.choose (r + 1) : ℤ) = -((m - 1).choose r : ℤ) := by
  have h := choose_succ_sub_choose_int (m - 1) r; have hm' : m - 1 + 1 = m := by omega
  rw [hm'] at h; omega

/-- Single-vertex recoloring difference formula in `ℤ` for `completeMultipartite (r + 1) cls`:
recoloring vertex `v` from `c v` to `β ≠ c v` changes the number of monochromatic edges by
`(choose (colorCount c β) r - choose (colorClassCount cls c β (cls v)) r) -
 (choose (colorCount c (c v) - 1) r - choose (colorClassCount cls c (c v) (cls v) - 1) r)`. -/
theorem recolor_monochromaticEdgeCount_sub [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [DecidableEq C] (cls : V → ι) (c : V → C) (v : V) (β : C) (hβ : c v ≠ β) :
    (monochromaticEdgeCount (completeMultipartite (r + 1) cls) (Function.update c v β) : ℤ) -
      (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
      (((colorCount c β).choose r : ℤ) - ((colorClassCount cls c β (cls v)).choose r : ℤ)) -
      ((((colorCount c (c v) - 1).choose r : ℤ) -
        ((colorClassCount cls c (c v) (cls v) - 1).choose r : ℤ))) := by
  let c' := Function.update c v β
  let s : Finset C := insert β (Finset.univ.image c)
  have hs_c : ∀ u, c u ∈ s := fun u ↦
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ u))
  have hs_c' : ∀ u, c' u ∈ s := fun u ↦ by
    by_cases huv : u = v
    · subst huv; simp [c', s]
    · simp only [c', Function.update_of_ne huv]; exact hs_c u
  let F : (V → C) → C → ℤ := fun g γ ↦
    ((colorCount g γ).choose (r + 1) : ℤ) -
      ∑ i : ι, ((colorClassCount cls g γ i).choose (r + 1) : ℤ)
  rw [monochromaticEdgeCount_completeMultipartite_of_subset_int (Nat.succ_pos r) cls c' s hs_c',
    monochromaticEdgeCount_completeMultipartite_of_subset_int (Nat.succ_pos r) cls c s hs_c,
    ← Finset.sum_sub_distrib]
  change ∑ γ ∈ s, (F c' γ - F c γ) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self β _),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hβ, hs_c v⟩),
    Finset.sum_eq_zero fun γ hγ ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hγ
      simp [F, c', colorCount_update, colorClassCount_update, hγ.2.1, hγ.1],
    add_zero]
  have hF_split : ∀ γ, F c' γ - F c γ =
      (((colorCount c' γ).choose (r + 1) : ℤ) - ((colorCount c γ).choose (r + 1) : ℤ)) -
      (((colorClassCount cls c' γ (cls v)).choose (r + 1) : ℤ) -
        ((colorClassCount cls c γ (cls v)).choose (r + 1) : ℤ)) := fun γ ↦ by
    have hsub : ∑ i : ι, ((colorClassCount cls c' γ i).choose (r + 1) : ℤ) -
        ∑ i : ι, ((colorClassCount cls c γ i).choose (r + 1) : ℤ) =
        ((colorClassCount cls c' γ (cls v)).choose (r + 1) : ℤ) -
          ((colorClassCount cls c γ (cls v)).choose (r + 1) : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (cls v)]
      · intro i _ hi; simp [c', colorClassCount_update, hi.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    simp only [F]; omega
  rw [hF_split β, hF_split (c v),
    show colorCount c' β = colorCount c β + 1 by simp [c', colorCount_update, hβ.symm],
    show colorClassCount cls c' β (cls v) = colorClassCount cls c β (cls v) + 1 by
      simp [c', colorClassCount_update, hβ.symm],
    show colorCount c' (c v) = colorCount c (c v) - 1 by simp [c', colorCount_update, hβ],
    show colorClassCount cls c' (c v) (cls v) = colorClassCount cls c (c v) (cls v) - 1 by
      simp [c', colorClassCount_update, hβ],
    choose_succ_sub_choose_int, choose_succ_sub_choose_int,
    choose_pred_sub_choose_int (one_le_colorCount_self c v),
    choose_pred_sub_choose_int (one_le_colorClassCount_self cls c v)]
  ring

/-- Two-vertex swap difference formula in `ℤ` for `completeMultipartite (r + 1) cls`: swapping the
colors of `u` and `v` lying in distinct classes with distinct colors changes the monochromatic edge
count by `(choose (a_u - 1) r + choose (b_v - 1) r) - (choose a_v r + choose b_u r)`, where `a`
and `b` denote the class counts of `c u` and `c v`. -/
theorem swap_monochromaticEdgeCount_sub [DecidableEq V] [Fintype ι] [DecidableEq ι] [DecidableEq C]
    (cls : V → ι) (c : V → C) (u v : V) (hcls : cls u ≠ cls v) (hc : c u ≠ c v) :
    (monochromaticEdgeCount (completeMultipartite (r + 1) cls)
        (Function.update (Function.update c u (c v)) v (c u)) : ℤ) -
      (monochromaticEdgeCount (completeMultipartite (r + 1) cls) c : ℤ) =
      (((colorClassCount cls c (c u) (cls u) - 1).choose r : ℤ) +
        ((colorClassCount cls c (c v) (cls v) - 1).choose r : ℤ)) -
      (((colorClassCount cls c (c u) (cls v)).choose r : ℤ) +
        ((colorClassCount cls c (c v) (cls u)).choose r : ℤ)) := by
  let c₁ := Function.update c u (c v); let c₂ := Function.update c₁ v (c u)
  have hc₁v : c₁ v = c v := Function.update_of_ne (fun h ↦ hcls (congrArg cls h).symm) (c v) c
  have hstep1 := recolor_monochromaticEdgeCount_sub (r := r) cls c u (c v) hc
  have hstep2 := recolor_monochromaticEdgeCount_sub (r := r) cls c₁ v (c u)
    (by rw [hc₁v]; exact hc.symm)
  rw [hc₁v,
    show colorCount c₁ (c u) = colorCount c (c u) - 1 by simp [c₁, colorCount_update, hc],
    show colorCount c₁ (c v) - 1 = colorCount c (c v) by simp [c₁, colorCount_update, hc.symm],
    show colorClassCount cls c₁ (c u) (cls v) = colorClassCount cls c (c u) (cls v) by
      simp [c₁, colorClassCount_update, hcls],
    show colorClassCount cls c₁ (c v) (cls v) = colorClassCount cls c (c v) (cls v) by
      simp [c₁, colorClassCount_update, hcls]] at hstep2
  let M : (V → C) → ℤ :=
    fun g ↦ (monochromaticEdgeCount (completeMultipartite (r + 1) cls) g : ℤ)
  change M c₂ - M c = _
  rw [show M c₂ - M c = (M c₂ - M c₁) + (M c₁ - M c) by ring,
    show M c₂ - M c₁ = _ from hstep2, show M c₁ - M c = _ from hstep1]
  ring

end RecoloringAndSwapping

/-- Non-vacuity benchmark: on the balanced complete tripartite `3`-uniform hypergraph with `3`
vertices per class, the canonical coloring with `(3, 0, 2)` color-`0` vertices in classes `0, 1, 2`
has exactly `12` monochromatic edges. -/
theorem monochromaticEdgeCount_muaengwaeng_three :
    monochromaticEdgeCount (balancedCompleteMultipartite 3 3 3)
      (fun v : Fin 3 × Fin 3 ↦ if v.1 = 0 ∨ (v.1 = 2 ∧ v.2.val < 2) then (0 : Fin 2) else 1) =
      12 := by
  let c : Fin 3 × Fin 3 → Fin 2 := fun v ↦ if v.1 = 0 ∨ (v.1 = 2 ∧ v.2.val < 2) then 0 else 1
  change monochromaticEdgeCount (balancedCompleteMultipartite 3 3 3) c = 12
  rw [monochromaticEdgeCount_balanced_two (by decide : 1 ≤ 3) c, Fin.sum_univ_three,
    Fin.sum_univ_three, show colorCount c 0 = 5 by decide,
    show colorClassCount Prod.fst c 0 0 = 3 by decide,
    show colorClassCount Prod.fst c 0 1 = 0 by decide,
    show colorClassCount Prod.fst c 0 2 = 2 by decide]
  decide

end Papers.arxiv_2107_09450
