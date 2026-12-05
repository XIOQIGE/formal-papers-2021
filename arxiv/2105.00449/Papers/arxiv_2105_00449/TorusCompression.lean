module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Hideki Fukushima-Kimura, Akira Sakai,
   Hisayoshi Toyokawa, Yuki Ueda, "Stability of energy landscape for Ising models",
   arXiv:2105.00449, https://arxiv.org/abs/2105.00449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00449.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# Graph Compression Bounds and 1D Discrete Torus Energy Margin

Vertex-elimination energy-difference bounds for zero-field Ising Hamiltonians on general finite
simple graphs, specialization to the one-dimensional discrete torus $C_{n+3}$, deterministic total
energy margin bounds on $C_{n+3}$, and the almost sure asymptotic limit of $R_H / (n + 3)$ for
i.i.d. standard Gaussian couplings. All results are proved under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2105.00449».ignoredVerts`, `Papers.«arxiv-2105.00449».retainedVerts`,
  `Papers.«arxiv-2105.00449».spliceConfig`: ignored vertex set $V \setminus V_0(\delta)$, retained
  subsystem $V_0(\delta)$, and spliced spin configuration
  $(\sigma_{V_0}, \tau_{V \setminus V_0})$.
- `Papers.«arxiv-2105.00449».abs_isingEnergy_sub_splice_le_sum_neighbors`,
  `Papers.«arxiv-2105.00449».abs_isingEnergy_sub_splice_le_sum_degree`: general graph
  vertex-elimination energy-difference bounds.
- `Papers.«arxiv-2105.00449».cycleEdgeEquiv`, `Papers.«arxiv-2105.00449».card_edgeSet_cycleGraph`,
  `Papers.«arxiv-2105.00449».abs_isingEnergy_cycleGraph_sub_splice_le`: 1D discrete torus edge
  enumeration and specialized compression bound.
- `Papers.«arxiv-2105.00449».lem41_bounds`, `Papers.«arxiv-2105.00449».lem41_bounds_fin`,
  `Papers.«arxiv-2105.00449».lem41_tendsto_ae`: deterministic two-sided margin inequalities and
  almost sure asymptotic limit $R_H / (n + 3) \to 2\sqrt{2/\pi}$.
- `Papers.«arxiv-2105.00449».cycleGraph_four_compression_sanity`: concrete non-vacuity check on
  the four-cycle graph.

## Source correspondence
From `Paper_Stability.tex` (`arXiv:2105.00449`):
- Section 4 (lines 634–647): `ignoredVerts`, `retainedVerts`, `spliceConfig`.
- Section 4 (lines 700–711, 849–852, equation `Hamiltoniandiff2`):
  `abs_isingEnergy_sub_splice_le_sum_neighbors`, `abs_isingEnergy_sub_splice_le_sum_degree`.
- Section 4 (lines 712–715, equation `Hamiltoniandiff`): `cycleEdgeEquiv`,
  `abs_isingEnergy_cycleGraph_sub_splice_le`.
- Section 4 (lines 718–744, Lemma `lem41`): `lem41_bounds`, `lem41_bounds_fin`,
  `lem41_tendsto_ae`.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2105_00449

open Finset Function ProbabilityTheory SimpleGraph MeasureTheory Filter

section CompressionDefs

variable {V : Type*}

/-- The ignored vertex set $V \setminus V_0(\delta)$ consisting of all vertices $x \in V$ whose
incident couplings satisfy $|J_{x,y}| < \delta$. -/
noncomputable def ignoredVerts [Fintype V] (G : SimpleGraph V) (J : G.edgeSet → ℝ)
    (δ : ℝ) : Finset V :=
  let _ := Classical.decPred fun x : V ↦ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ
  Finset.univ.filter fun x ↦ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ

/-- Definitional unfolding of `ignoredVerts`. -/
theorem ignoredVerts_def [Fintype V] (G : SimpleGraph V) (J : G.edgeSet → ℝ) (δ : ℝ) :
    let _ := Classical.decPred fun x : V ↦ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ
    ignoredVerts G J δ =
      Finset.univ.filter fun x ↦ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ := by
  rfl

@[simp]
theorem mem_ignoredVerts_iff [Fintype V] (G : SimpleGraph V) (J : G.edgeSet → ℝ)
    (δ : ℝ) (x : V) :
    x ∈ ignoredVerts G J δ ↔ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ := by
  let _ := Classical.decPred fun x : V ↦ ∀ y, (h : G.Adj x y) → |J ⟨s(x, y), h⟩| < δ
  rw [ignoredVerts_def, Finset.mem_filter]
  simp

/-- The retained subsystem $V_0(\delta) = V \setminus (V \setminus V_0(\delta))$. -/
noncomputable def retainedVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : G.edgeSet → ℝ) (δ : ℝ) : Finset V :=
  Finset.univ \ ignoredVerts G J δ

/-- Definitional unfolding of `retainedVerts`. -/
theorem retainedVerts_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : G.edgeSet → ℝ) (δ : ℝ) :
    retainedVerts G J δ = Finset.univ \ ignoredVerts G J δ := by
  rfl

@[simp]
theorem mem_retainedVerts_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : G.edgeSet → ℝ) (δ : ℝ) (x : V) :
    x ∈ retainedVerts G J δ ↔ ∃ y, ∃ h : G.Adj x y, δ ≤ |J ⟨s(x, y), h⟩| := by
  rw [retainedVerts_def, Finset.mem_sdiff]
  simp

/-- The complement of `retainedVerts G J δ` in `Finset.univ` is `ignoredVerts G J δ`. -/
theorem compl_retainedVerts_eq_ignoredVerts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : G.edgeSet → ℝ) (δ : ℝ) :
    Finset.univ \ retainedVerts G J δ = ignoredVerts G J δ := by
  rw [retainedVerts_def, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]

/-- Spliced spin configuration $(\sigma_{V_0}, \tau_{V \setminus V_0})$ agreeing with `σ` on `V₀`
and with `τ` outside `V₀`. -/
def spliceConfig (V₀ : Finset V) [DecidablePred (· ∈ V₀)] (σ τ : V → Bool) : V → Bool :=
  fun x ↦ if x ∈ V₀ then σ x else τ x

/-- Definitional unfolding of `spliceConfig`. -/
theorem spliceConfig_def (V₀ : Finset V) [DecidablePred (· ∈ V₀)] (σ τ : V → Bool) :
    spliceConfig V₀ σ τ = fun x ↦ if x ∈ V₀ then σ x else τ x := by
  rfl

@[simp]
theorem spliceConfig_of_mem (V₀ : Finset V) [DecidablePred (· ∈ V₀)] (σ τ : V → Bool)
    {x : V} (hx : x ∈ V₀) : spliceConfig V₀ σ τ x = σ x := by
  simp [spliceConfig_def, hx]

@[simp]
theorem spliceConfig_of_notMem (V₀ : Finset V) [DecidablePred (· ∈ V₀)] (σ τ : V → Bool)
    {x : V} (hx : x ∉ V₀) : spliceConfig V₀ σ τ x = τ x := by
  simp [spliceConfig_def, hx]

end CompressionDefs

section GeneralCompression

variable {V : Type*}

private lemma sum_dart_filter_edge_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : G.Dart → ℝ) {u v : V} (huv : G.Adj u v) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)), F d =
      F ⟨(u, v), huv⟩ + F ⟨(v, u), huv.symm⟩ := by
  let d₁ : G.Dart := ⟨(u, v), huv⟩
  let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
  have hne : d₁ ≠ d₂ := by
    intro h
    have hfst : u = v := congrArg (fun d : G.Dart ↦ d.fst) h
    exact G.ne_of_adj huv hfst
  have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have hpair : (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u) :=
        Sym2.eq_iff.mp h
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Dart.ext _ _ (Prod.ext h1 h2)
      · right; exact Dart.ext _ _ (Prod.ext h1 h2)
    · rintro (rfl | rfl)
      · rfl
      · exact Sym2.eq_swap
  rw [hset, Finset.sum_pair hne]

private lemma sum_neighbors_eq_sum_darts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : G.edgeSet → ℝ) (V₀ : Finset V) :
    ∑ y ∈ Finset.univ \ V₀, ∑ x ∈ G.neighborFinset y,
        (if h : G.Adj x y then |J ⟨s(x, y), h⟩| else 0) =
      ∑ d : G.Dart, if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0 := by
  let w : V → V → ℝ := fun x y ↦ if h : G.Adj x y then |J ⟨s(x, y), h⟩| else 0
  have h1 :
      ∑ y ∈ Finset.univ \ V₀, ∑ x ∈ G.neighborFinset y, w x y =
        ∑ y : V, ∑ x : V, if G.Adj x y ∧ y ∉ V₀ then w x y else 0 := by
    have hsdiff : Finset.univ \ V₀ = Finset.univ.filter (fun y ↦ y ∉ V₀) := by
      ext y; simp
    rw [hsdiff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ V₀
    · simp [hy]
    · simp only [hy, not_false_eq_true, and_true, ↓reduceIte]
      have hnb : G.neighborFinset y = Finset.univ.filter (fun x ↦ G.Adj x y) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact G.adj_comm y x
      rw [hnb, Finset.sum_filter]
  change ∑ y ∈ Finset.univ \ V₀, ∑ x ∈ G.neighborFinset y, w x y = _
  rw [h1, ← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p hp ↦ ⟨(p.2, p.1), (Finset.mem_filter.mp hp).2.1⟩)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
    (fun p₁ _ p₂ _ h ↦ by
      have h' : (p₁.2, p₁.1) = (p₂.2, p₂.1) := congrArg Dart.toProd h
      exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
    (fun d hd ↦ ⟨(d.snd, d.fst),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj, (Finset.mem_filter.mp hd).2⟩,
      Dart.ext _ _ (Prod.ext rfl rfl)⟩)
    (fun p hp ↦ by
      have h' := (Finset.mem_filter.mp hp).2.1
      simp only [w, h', ↓reduceDIte]
      rfl)

/-- General finite-graph energy-difference bound when replacing spins outside `V₀` by an arbitrary
configuration `τ`. -/
theorem abs_isingEnergy_sub_splice_le_sum_neighbors [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : G.edgeSet → ℝ)
    (V₀ : Finset V) (σ τ : V → Bool) :
    |isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig V₀ σ τ)| ≤
      2 * ∑ y ∈ Finset.univ \ V₀,
        ∑ x ∈ G.neighborFinset y,
          if h : G.Adj x y then |J ⟨s(x, y), h⟩| else 0 := by
  have hdiff :
      isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig V₀ σ τ) =
        ∑ b : G.edgeSet, J b * (edgeSpinProd (spliceConfig V₀ σ τ) b.1 - edgeSpinProd σ b.1) := by
    simp only [isingEnergy_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hdiff, sum_neighbors_eq_sum_darts]
  have hfiber :
      ∑ d : G.Dart, (if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0) =
        ∑ b ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b),
            if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (s := Finset.univ) (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  rw [hfiber, Finset.mul_sum]
  have hedge :
      ∑ b ∈ G.edgeFinset,
          2 * ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b),
            (if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0) =
        ∑ b : G.edgeSet,
          2 * ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b.1),
            (if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0) := by
    rw [← Finset.sum_coe_sort G.edgeFinset]
    refine Finset.sum_bij (fun b _ ↦ ⟨b.1, G.mem_edgeFinset.mp b.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) h))
      (fun b _ ↦ ⟨⟨b.1, G.mem_edgeFinset.mpr b.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hedge]
  calc |∑ b : G.edgeSet, J b * (edgeSpinProd (spliceConfig V₀ σ τ) b.1 - edgeSpinProd σ b.1)|
      ≤ ∑ b : G.edgeSet, |J b * (edgeSpinProd (spliceConfig V₀ σ τ) b.1 - edgeSpinProd σ b.1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : G.edgeSet,
          2 * ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = b.1),
            (if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        obtain ⟨e, he⟩ := b
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := he
          rw [sum_dart_filter_edge_eq G
            (fun d ↦ if d.snd ∉ V₀ then |J ⟨d.edge, d.edge_mem⟩| else 0) huv]
          have hswap : (⟨s(v, u), huv.symm⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ :=
            Subtype.ext Sym2.eq_swap
          simp only [Dart.edge, hswap]
          have hspin :
              |edgeSpinProd (spliceConfig V₀ σ τ) s(u, v) - edgeSpinProd σ s(u, v)| ≤ 2 := by
            calc |edgeSpinProd (spliceConfig V₀ σ τ) s(u, v) - edgeSpinProd σ s(u, v)|
                ≤ |edgeSpinProd (spliceConfig V₀ σ τ) s(u, v)| + |edgeSpinProd σ s(u, v)| :=
                  abs_sub _ _
              _ = 2 := by rw [abs_edgeSpinProd, abs_edgeSpinProd]; norm_num
          by_cases hu : u ∈ V₀ <;> by_cases hv : v ∈ V₀
          · simp [hu, hv, edgeSpinProd_mk]
          · simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero]
            rw [abs_mul]
            nlinarith [abs_nonneg (J ⟨s(u, v), huv⟩)]
          · simp only [hu, hv, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add]
            rw [abs_mul]
            nlinarith [abs_nonneg (J ⟨s(u, v), huv⟩)]
          · simp only [hu, hv, not_false_eq_true, ↓reduceIte]
            rw [abs_mul]
            nlinarith [abs_nonneg (J ⟨s(u, v), huv⟩)]

/-- Degree-sum energy-difference bound for replacing spins outside `retainedVerts G J δ`. -/
theorem abs_isingEnergy_sub_splice_le_sum_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : G.edgeSet → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (σ τ : V → Bool) :
    |isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig (retainedVerts G J δ) σ τ)| ≤
      2 * δ * ∑ y ∈ ignoredVerts G J δ, (G.degree y : ℝ) := by
  calc |isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig (retainedVerts G J δ) σ τ)|
      ≤ 2 * ∑ y ∈ Finset.univ \ retainedVerts G J δ,
          ∑ x ∈ G.neighborFinset y,
            if h : G.Adj x y then |J ⟨s(x, y), h⟩| else 0 :=
        abs_isingEnergy_sub_splice_le_sum_neighbors G J (retainedVerts G J δ) σ τ
    _ = 2 * ∑ y ∈ ignoredVerts G J δ,
          ∑ x ∈ G.neighborFinset y,
            if h : G.Adj x y then |J ⟨s(x, y), h⟩| else 0 := by
        rw [compl_retainedVerts_eq_ignoredVerts]
    _ ≤ 2 * ∑ y ∈ ignoredVerts G J δ, ∑ _x ∈ G.neighborFinset y, δ := by
        gcongr with y hy x _
        split_ifs with h
        · have hswap : (⟨s(x, y), h⟩ : G.edgeSet) = ⟨s(y, x), h.symm⟩ :=
            Subtype.ext Sym2.eq_swap
          rw [hswap]
          exact le_of_lt ((mem_ignoredVerts_iff G J δ y).mp hy x h.symm)
        · exact hδ
    _ = 2 * δ * ∑ y ∈ ignoredVerts G J δ, (G.degree y : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.sum_mul]
        ring

end GeneralCompression

section CycleGraphCompression

private lemma cycleEdge_adj (n : ℕ) (x : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj x (x + 1) := by
  rw [SimpleGraph.cycleGraph_adj]
  right
  simp

private lemma two_ne_zero_fin_add_three (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have hv : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val := congrArg Fin.val h
  change 2 % (n + 3) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Canonical equivalence between vertices `Fin (n + 3)` and edges of the one-dimensional discrete
torus `cycleGraph (n + 3)`, sending `x` to the edge `{x, x + 1}`. -/
noncomputable def cycleEdgeEquiv (n : ℕ) : Fin (n + 3) ≃ (cycleGraph (n + 3)).edgeSet :=
  Equiv.ofBijective (fun x ↦ ⟨s(x, x + 1), cycleEdge_adj n x⟩) <| by
    constructor
    · intro x y h
      have hs : s(x, x + 1) = s(y, y + 1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨hxy, _⟩ | ⟨h1, h2⟩
      · exact hxy
      · exfalso
        have h2' : (2 : Fin (n + 3)) = 0 := by
          have : y + 2 = y := by
            calc y + 2 = y + (1 + 1) := rfl
              _ = (y + 1) + 1 := (add_assoc y 1 1).symm
              _ = x + 1 := by rw [h1]
              _ = y := h2
          exact add_left_cancel (a := y) (by simpa using this)
        exact two_ne_zero_fin_add_three n h2'
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (cycleGraph (n + 3)).Adj u v := he
        rcases SimpleGraph.cycleGraph_adj.mp huv with h1 | h2
        · refine ⟨v, Subtype.ext ?_⟩
          dsimp only
          have hu : v + 1 = u := by
            calc v + 1 = v + (u - v) := by rw [h1]
              _ = u := add_sub_cancel v u
          rw [hu]
          exact Sym2.eq_swap
        · refine ⟨u, Subtype.ext ?_⟩
          dsimp only
          have hv : u + 1 = v := by
            calc u + 1 = u + (v - u) := by rw [h2]
              _ = v := add_sub_cancel u v
          rw [hv]

@[simp]
theorem cycleEdgeEquiv_apply (n : ℕ) (x : Fin (n + 3)) :
    (cycleEdgeEquiv n x).1 = s(x, x + 1) := by
  rfl

/-- The one-dimensional discrete torus `cycleGraph (n + 3)` has `n + 3` edges. -/
theorem card_edgeSet_cycleGraph (n : ℕ) :
    Fintype.card (cycleGraph (n + 3)).edgeSet = n + 3 := by
  rw [← Fintype.card_congr (cycleEdgeEquiv n), Fintype.card_fin]

/-- Compression energy-difference bound on the one-dimensional discrete torus
`cycleGraph (n + 3)`: replacing spins outside `retainedVerts` changes the zero-field energy by at
most `4 * δ * |ignoredVerts|`. -/
theorem abs_isingEnergy_cycleGraph_sub_splice_le (n : ℕ)
    (J : (cycleGraph (n + 3)).edgeSet → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (σ τ : Fin (n + 3) → Bool) :
    |isingEnergy (cycleGraph (n + 3)) J 0 σ -
        isingEnergy (cycleGraph (n + 3)) J 0
          (spliceConfig (retainedVerts (cycleGraph (n + 3)) J δ) σ τ)| ≤
      4 * δ * ((ignoredVerts (cycleGraph (n + 3)) J δ).card : ℝ) := by
  calc |isingEnergy (cycleGraph (n + 3)) J 0 σ -
          isingEnergy (cycleGraph (n + 3)) J 0
            (spliceConfig (retainedVerts (cycleGraph (n + 3)) J δ) σ τ)|
      ≤ 2 * δ * ∑ y ∈ ignoredVerts (cycleGraph (n + 3)) J δ,
          ((cycleGraph (n + 3)).degree y : ℝ) :=
        abs_isingEnergy_sub_splice_le_sum_degree (cycleGraph (n + 3)) J hδ σ τ
    _ = 2 * δ * ∑ _y ∈ ignoredVerts (cycleGraph (n + 3)) J δ, (2 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [SimpleGraph.cycleGraph_degree_three_le]
        norm_num
    _ = 4 * δ * ((ignoredVerts (cycleGraph (n + 3)) J δ).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

end CycleGraphCompression

section Lemma41

private def chainSpin (a : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => (chainSpin a k == a k)

private lemma isingSpin_mul_beq (b c : Bool) :
    isingSpin b * isingSpin (b == c) = isingSpin c := by
  cases b <;> cases c <;> simp

private lemma val_sub_add_one_eq_succ {N : ℕ} [NeZero N] {x₀ y : Fin N} (hy : y ≠ x₀) :
    (y + 1 - (x₀ + 1)).val = (y - (x₀ + 1)).val + 1 := by
  have h1 : y + 1 - (x₀ + 1) = (y - (x₀ + 1)) + 1 := by abel
  rw [h1]
  have hN1 : 1 < N := by
    have hpos : 0 < N := NeZero.pos N
    by_contra hle
    have hN : N = 1 := by omega
    subst hN
    exact hy (Subsingleton.elim y x₀)
  have h1val : (1 : Fin N).val = 1 := by
    change 1 % N = 1
    exact Nat.mod_eq_of_lt hN1
  have hlt : (y - (x₀ + 1)).val + 1 < N := by
    have hle := (y - (x₀ + 1)).isLt
    by_contra hge
    have hval : (y - (x₀ + 1)).val + 1 = N := by omega
    have hzero : (y - (x₀ + 1)) + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, h1val, hval, Nat.mod_self, Fin.val_zero]
    apply hy
    have hsub : y - x₀ = 0 := by
      calc y - x₀ = (y - (x₀ + 1)) + 1 := by abel
        _ = 0 := hzero
    exact sub_eq_zero.mp hsub
  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]

private lemma isingEnergy_cycleGraph_eq_sum_fin (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → ℝ)
    (σ : Fin (n + 3) → Bool) :
    isingEnergy (cycleGraph (n + 3)) J 0 σ =
      -∑ x : Fin (n + 3),
        J (cycleEdgeEquiv n x) * (isingSpin (σ x) * isingSpin (σ (x + 1))) := by
  rw [isingEnergy_def]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  congr 1
  rw [← Equiv.sum_comp (cycleEdgeEquiv n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cycleEdgeEquiv_apply, edgeSpinProd_mk]

/-- Deterministic two-sided energy-margin bounds on `cycleGraph (n + 3)` indexed by `Fin (n + 3)`.
-/
theorem lem41_bounds_fin (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → ℝ) :
    let S := ∑ x : Fin (n + 3), |J (cycleEdgeEquiv n x)|
    let m := Finset.univ.inf' Finset.univ_nonempty
      (fun x : Fin (n + 3) ↦ |J (cycleEdgeEquiv n x)|)
    2 * S - 4 * m ≤ totalMargin (isingEnergy (cycleGraph (n + 3)) J 0) ∧
      totalMargin (isingEnergy (cycleGraph (n + 3)) J 0) ≤ 2 * S := by
  classical
  dsimp only
  set S := ∑ x : Fin (n + 3), |J (cycleEdgeEquiv n x)|
  set m := Finset.univ.inf' Finset.univ_nonempty
    (fun x : Fin (n + 3) ↦ |J (cycleEdgeEquiv n x)|)
  have hH_le : ∀ σ : Fin (n + 3) → Bool, |isingEnergy (cycleGraph (n + 3)) J 0 σ| ≤ S :=
    fun σ ↦ by
      rw [isingEnergy_cycleGraph_eq_sum_fin, abs_neg]
      calc |∑ x : Fin (n + 3),
              J (cycleEdgeEquiv n x) * (isingSpin (σ x) * isingSpin (σ (x + 1)))|
          ≤ ∑ x : Fin (n + 3),
              |J (cycleEdgeEquiv n x) * (isingSpin (σ x) * isingSpin (σ (x + 1)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = S := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [abs_mul, ← edgeSpinProd_mk, abs_edgeSpinProd, mul_one]
  refine ⟨?_, totalMargin_le_of_forall _ fun ξ η ↦ ?_⟩
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun x : Fin (n + 3) ↦ |J (cycleEdgeEquiv n x)|)
    let aPos : ℕ → Bool := fun k ↦
      decide (0 ≤ J (cycleEdgeEquiv n (x₀ + 1 + Fin.ofNat (n + 3) k)))
    let aNeg : ℕ → Bool := fun k ↦
      decide (J (cycleEdgeEquiv n (x₀ + 1 + Fin.ofNat (n + 3) k)) < 0)
    let σPos : Fin (n + 3) → Bool := fun y ↦ chainSpin aPos (y - (x₀ + 1)).val
    let σNeg : Fin (n + 3) → Bool := fun y ↦ chainSpin aNeg (y - (x₀ + 1)).val
    have hshift :
        ∀ y : Fin (n + 3), x₀ + 1 + Fin.ofNat (n + 3) (y - (x₀ + 1)).val = y := fun y ↦ by
      have hof : Fin.ofNat (n + 3) (y - (x₀ + 1)).val = y - (x₀ + 1) :=
        Fin.ext (Nat.mod_eq_of_lt (y - (x₀ + 1)).isLt)
      rw [hof, add_sub_cancel]
    have hPos_ne : ∀ y : Fin (n + 3), y ≠ x₀ →
        J (cycleEdgeEquiv n y) * (isingSpin (σPos y) * isingSpin (σPos (y + 1))) =
          |J (cycleEdgeEquiv n y)| := fun y hy ↦ by
      dsimp only [σPos]
      rw [val_sub_add_one_eq_succ hy, chainSpin, isingSpin_mul_beq]
      dsimp only [aPos]
      rw [hshift y]
      by_cases hnonneg : 0 ≤ J (cycleEdgeEquiv n y)
      · simp [hnonneg, abs_of_nonneg hnonneg]
      · simp [hnonneg, abs_of_neg (lt_of_not_ge hnonneg)]
    have hNeg_ne : ∀ y : Fin (n + 3), y ≠ x₀ →
        J (cycleEdgeEquiv n y) * (isingSpin (σNeg y) * isingSpin (σNeg (y + 1))) =
          -|J (cycleEdgeEquiv n y)| := fun y hy ↦ by
      dsimp only [σNeg]
      rw [val_sub_add_one_eq_succ hy, chainSpin, isingSpin_mul_beq]
      dsimp only [aNeg]
      rw [hshift y]
      by_cases hlt : J (cycleEdgeEquiv n y) < 0
      · simp [hlt, abs_of_neg hlt]
      · simp [hlt, abs_of_nonneg (le_of_not_gt hlt)]
    have hPos_x₀ :
        -|J (cycleEdgeEquiv n x₀)| ≤
          J (cycleEdgeEquiv n x₀) * (isingSpin (σPos x₀) * isingSpin (σPos (x₀ + 1))) := by
      have h1 : |J (cycleEdgeEquiv n x₀) * (isingSpin (σPos x₀) * isingSpin (σPos (x₀ + 1)))| =
          |J (cycleEdgeEquiv n x₀)| := by
        rw [abs_mul, ← edgeSpinProd_mk, abs_edgeSpinProd, mul_one]
      linarith [neg_abs_le (J (cycleEdgeEquiv n x₀) *
        (isingSpin (σPos x₀) * isingSpin (σPos (x₀ + 1))))]
    have hNeg_x₀ :
        J (cycleEdgeEquiv n x₀) * (isingSpin (σNeg x₀) * isingSpin (σNeg (x₀ + 1))) ≤
          |J (cycleEdgeEquiv n x₀)| := by
      have h1 : |J (cycleEdgeEquiv n x₀) * (isingSpin (σNeg x₀) * isingSpin (σNeg (x₀ + 1)))| =
          |J (cycleEdgeEquiv n x₀)| := by
        rw [abs_mul, ← edgeSpinProd_mk, abs_edgeSpinProd, mul_one]
      linarith [le_abs_self (J (cycleEdgeEquiv n x₀) *
        (isingSpin (σNeg x₀) * isingSpin (σNeg (x₀ + 1))))]
    have hHPos : isingEnergy (cycleGraph (n + 3)) J 0 σPos ≤ -S + 2 * m := by
      rw [isingEnergy_cycleGraph_eq_sum_fin]
      have hsum :
          S - 2 * m ≤
            ∑ y : Fin (n + 3),
              J (cycleEdgeEquiv n y) * (isingSpin (σPos y) * isingSpin (σPos (y + 1))) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
        have hS : S = |J (cycleEdgeEquiv n x₀)| +
            ∑ y ∈ Finset.univ.erase x₀, |J (cycleEdgeEquiv n y)| :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)).symm
        have herase :
            ∑ y ∈ Finset.univ.erase x₀,
                J (cycleEdgeEquiv n y) * (isingSpin (σPos y) * isingSpin (σPos (y + 1))) =
              ∑ y ∈ Finset.univ.erase x₀, |J (cycleEdgeEquiv n y)| :=
          Finset.sum_congr rfl fun y hy ↦ hPos_ne y (Finset.ne_of_mem_erase hy)
        rw [herase, hS, ← hx₀]
        linarith
      linarith
    have hHNeg : S - 2 * m ≤ isingEnergy (cycleGraph (n + 3)) J 0 σNeg := by
      rw [isingEnergy_cycleGraph_eq_sum_fin]
      have hsum :
          ∑ y : Fin (n + 3),
              J (cycleEdgeEquiv n y) * (isingSpin (σNeg y) * isingSpin (σNeg (y + 1))) ≤
            -S + 2 * m := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
        have hS : S = |J (cycleEdgeEquiv n x₀)| +
            ∑ y ∈ Finset.univ.erase x₀, |J (cycleEdgeEquiv n y)| :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)).symm
        have herase :
            ∑ y ∈ Finset.univ.erase x₀,
                J (cycleEdgeEquiv n y) * (isingSpin (σNeg y) * isingSpin (σNeg (y + 1))) =
              ∑ y ∈ Finset.univ.erase x₀, -|J (cycleEdgeEquiv n y)| :=
          Finset.sum_congr rfl fun y hy ↦ hNeg_ne y (Finset.ne_of_mem_erase hy)
        rw [herase, Finset.sum_neg_distrib, hS, ← hx₀]
        linarith
      linarith
    calc 2 * S - 4 * m
        ≤ isingEnergy (cycleGraph (n + 3)) J 0 σNeg -
            isingEnergy (cycleGraph (n + 3)) J 0 σPos := by linarith
      _ ≤ |isingEnergy (cycleGraph (n + 3)) J 0 σNeg -
            isingEnergy (cycleGraph (n + 3)) J 0 σPos| := le_abs_self _
      _ ≤ totalMargin (isingEnergy (cycleGraph (n + 3)) J 0) :=
          abs_sub_le_totalMargin _ σNeg σPos
  · calc |isingEnergy (cycleGraph (n + 3)) J 0 ξ - isingEnergy (cycleGraph (n + 3)) J 0 η|
        ≤ |isingEnergy (cycleGraph (n + 3)) J 0 ξ| +
            |isingEnergy (cycleGraph (n + 3)) J 0 η| := abs_sub _ _
      _ ≤ S + S := add_le_add (hH_le ξ) (hH_le η)
      _ = 2 * S := by ring

/-- The edge set of `cycleGraph (n + 3)` is nonempty. -/
theorem cycleGraph_edgeSet_univ_nonempty (n : ℕ) :
    (Finset.univ : Finset (cycleGraph (n + 3)).edgeSet).Nonempty :=
  ⟨cycleEdgeEquiv n 0, Finset.mem_univ _⟩

/-- Deterministic two-sided energy-margin bounds on `cycleGraph (n + 3)` indexed directly over
`(cycleGraph (n + 3)).edgeSet`. -/
theorem lem41_bounds (n : ℕ) (J : (cycleGraph (n + 3)).edgeSet → ℝ) :
    let G := cycleGraph (n + 3)
    let S := ∑ b : G.edgeSet, |J b|
    let m := Finset.univ.inf' (cycleGraph_edgeSet_univ_nonempty n)
      (fun b : G.edgeSet ↦ |J b|)
    2 * S - 4 * m ≤ totalMargin (isingEnergy G J 0) ∧
      totalMargin (isingEnergy G J 0) ≤ 2 * S := by
  have hS : ∑ b : (cycleGraph (n + 3)).edgeSet, |J b| =
      ∑ x : Fin (n + 3), |J (cycleEdgeEquiv n x)| :=
    (Equiv.sum_comp (cycleEdgeEquiv n) (fun b ↦ |J b|)).symm
  have hm :
      Finset.univ.inf' (cycleGraph_edgeSet_univ_nonempty n)
          (fun b : (cycleGraph (n + 3)).edgeSet ↦ |J b|) =
        Finset.univ.inf' Finset.univ_nonempty
          (fun x : Fin (n + 3) ↦ |J (cycleEdgeEquiv n x)|) := by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun x _ ↦
        Finset.inf'_le (fun b : (cycleGraph (n + 3)).edgeSet ↦ |J b|)
          (Finset.mem_univ (cycleEdgeEquiv n x))
    · refine Finset.le_inf' _ _ fun b _ ↦ ?_
      have hb : b = cycleEdgeEquiv n ((cycleEdgeEquiv n).symm b) :=
        ((cycleEdgeEquiv n).apply_symm_apply b).symm
      rw [hb]
      exact Finset.inf'_le (fun x : Fin (n + 3) ↦ |J (cycleEdgeEquiv n x)|)
        (Finset.mem_univ ((cycleEdgeEquiv n).symm b))
  dsimp only
  rw [hS, hm]
  exact lem41_bounds_fin n J

/-- Almost sure asymptotic limit of the normalized total energy margin on the one-dimensional
discrete torus `cycleGraph (n + 3)` with pairwise independent standard Gaussian edge couplings. -/
theorem lem41_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Jseq : ℕ → Ω → ℝ)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Jseq))
    (hJ : ∀ i, HasLaw (Jseq i) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          totalMargin
            (isingEnergy (cycleGraph (n + 3))
              (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω) 0) /
            ((n + 3 : ℕ) : ℝ))
        atTop (nhds (2 * Real.sqrt (2 / Real.pi))) := by
  let X : ℕ → Ω → ℝ := fun i ω ↦ |Jseq i ω|
  have hX_law : ∀ i, HasLaw (X i) (TauCeti.Probability.foldedNormalMeasure 0 1) P := fun i ↦ by
    have h1 := (hJ i).abs_gaussianReal_foldedNormalMeasure (one_ne_zero : (1 : NNReal) ≠ 0)
    simpa [X] using h1
  have hX_int : Integrable (X 0) P := by
    have h1 := (hX_law 0).integrable_pow_foldedNormalMeasure 1
    simpa using h1
  have hX_indep : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun i j hij ↦
    (hindep hij).comp continuous_abs.measurable continuous_abs.measurable
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (hX_law i).identDistrib (hX_law 0)
  have hX_mean : ∫ ω, X 0 ω ∂P = Real.sqrt (2 / Real.pi) := by
    have h1 := (hX_law 0).integral_foldedNormalMeasure zero_lt_one
    simpa using h1
  have hSLLN := strong_law_ae_real X hX_int hX_indep hX_ident
  rw [hX_mean] at hSLLN
  filter_upwards [hSLLN] with ω hω
  have hshift :
      Tendsto
        (fun n : ℕ ↦ (∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ))
        atTop (nhds (Real.sqrt (2 / Real.pi))) :=
    hω.comp (tendsto_add_atTop_nat 3)
  have hupper_lim :
      Tendsto
        (fun n : ℕ ↦ 2 * ((∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ)))
        atTop (nhds (2 * Real.sqrt (2 / Real.pi))) :=
    hshift.const_mul 2
  have hdiv_zero :
      Tendsto (fun n : ℕ ↦ 4 * |Jseq 0 ω| / ((n + 3 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  have hlower_lim :
      Tendsto
        (fun n : ℕ ↦
          2 * ((∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ)) -
            4 * |Jseq 0 ω| / ((n + 3 : ℕ) : ℝ))
        atTop (nhds (2 * Real.sqrt (2 / Real.pi))) := by
    simpa using hupper_lim.sub hdiv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_lim hupper_lim ?_ ?_
  · intro n
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hbounds := lem41_bounds_fin n (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω)
    dsimp only at hbounds
    have hsum_eq :
        ∑ x : Fin (n + 3), |Jseq ((cycleEdgeEquiv n).symm (cycleEdgeEquiv n x)).val ω| =
          ∑ i ∈ Finset.range (n + 3), |Jseq i ω| := by
      simp only [Equiv.symm_apply_apply]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ |Jseq i ω|) (n + 3)
    have hm_le :
        Finset.univ.inf' Finset.univ_nonempty
            (fun x : Fin (n + 3) ↦
              |Jseq ((cycleEdgeEquiv n).symm (cycleEdgeEquiv n x)).val ω|) ≤
          |Jseq 0 ω| := by
      simpa only [Equiv.symm_apply_apply, Fin.val_zero] using Finset.inf'_le
        (fun x : Fin (n + 3) ↦
          |Jseq ((cycleEdgeEquiv n).symm (cycleEdgeEquiv n x)).val ω|)
        (Finset.mem_univ (0 : Fin (n + 3)))
    have hlow :
        2 * (∑ i ∈ Finset.range (n + 3), |Jseq i ω|) - 4 * |Jseq 0 ω| ≤
          totalMargin
            (isingEnergy (cycleGraph (n + 3))
              (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω) 0) := by
      linarith [hbounds.1, hsum_eq, hm_le]
    have hdiv := div_le_div_of_nonneg_right hlow hpos.le
    calc 2 * ((∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ)) -
            4 * |Jseq 0 ω| / ((n + 3 : ℕ) : ℝ)
        = (2 * (∑ i ∈ Finset.range (n + 3), |Jseq i ω|) - 4 * |Jseq 0 ω|) /
            ((n + 3 : ℕ) : ℝ) := by ring
      _ ≤ totalMargin
            (isingEnergy (cycleGraph (n + 3))
              (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω) 0) /
            ((n + 3 : ℕ) : ℝ) := hdiv
  · intro n
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hbounds := lem41_bounds_fin n (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω)
    dsimp only at hbounds
    have hsum_eq :
        ∑ x : Fin (n + 3), |Jseq ((cycleEdgeEquiv n).symm (cycleEdgeEquiv n x)).val ω| =
          ∑ i ∈ Finset.range (n + 3), |Jseq i ω| := by
      simp only [Equiv.symm_apply_apply]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ |Jseq i ω|) (n + 3)
    have hup :
        totalMargin
            (isingEnergy (cycleGraph (n + 3))
              (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω) 0) ≤
          2 * (∑ i ∈ Finset.range (n + 3), |Jseq i ω|) := by
      linarith [hbounds.2, hsum_eq]
    have hdiv := div_le_div_of_nonneg_right hup hpos.le
    calc totalMargin
            (isingEnergy (cycleGraph (n + 3))
              (fun b ↦ Jseq ((cycleEdgeEquiv n).symm b).val ω) 0) /
            ((n + 3 : ℕ) : ℝ)
        ≤ 2 * (∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ) := hdiv
      _ = 2 * ((∑ i ∈ Finset.range (n + 3), |Jseq i ω|) / ((n + 3 : ℕ) : ℝ)) := by ring

end Lemma41

section NonVacuity

/-- Concrete non-vacuity sanity check on the frustrated four-cycle `cycleGraph 4` with mixed-sign
couplings `(1/4, -1/4, 2, 3)` and threshold `δ = 1`: verifies `ignoredVerts = {1}`, the
compression bound, and the two-sided total energy margin bounds `10 ≤ R_H ≤ 11`. -/
theorem cycleGraph_four_compression_sanity :
    let G := cycleGraph (1 + 3)
    let J : G.edgeSet → ℝ := fun e ↦
      if e.1 = s((0 : Fin 4), 1) then (1 / 4 : ℝ)
      else if e.1 = s((1 : Fin 4), 2) then -(1 / 4 : ℝ)
      else if e.1 = s((2 : Fin 4), 3) then (2 : ℝ)
      else (3 : ℝ)
    let σ : Fin 4 → Bool := fun _ ↦ true
    let τ : Fin 4 → Bool := fun _ ↦ false
    ignoredVerts G J 1 = {(1 : Fin 4)} ∧
      |isingEnergy G J 0 σ - isingEnergy G J 0 (spliceConfig (retainedVerts G J 1) σ τ)| ≤
        4 * (1 : ℝ) * ((ignoredVerts G J 1).card : ℝ) ∧
      (10 : ℝ) ≤ totalMargin (isingEnergy G J 0) ∧
      totalMargin (isingEnergy G J 0) ≤ 11 := by
  dsimp only
  let J : (cycleGraph (1 + 3)).edgeSet → ℝ := fun e ↦
    if e.1 = s((0 : Fin 4), 1) then (1 / 4 : ℝ)
    else if e.1 = s((1 : Fin 4), 2) then -(1 / 4 : ℝ)
    else if e.1 = s((2 : Fin 4), 3) then (2 : ℝ)
    else (3 : ℝ)
  have hJ0 : J (cycleEdgeEquiv 1 0) = 1 / 4 := by
    simp [J, cycleEdgeEquiv_apply]
  have hJ1 : J (cycleEdgeEquiv 1 1) = -(1 / 4) := by
    have hne : s((1 : Fin 4), 2) ≠ s((0 : Fin 4), 1) := by decide
    simp [J, cycleEdgeEquiv_apply, hne]
  have hJ2 : J (cycleEdgeEquiv 1 2) = 2 := by
    have hne1 : s((2 : Fin 4), 3) ≠ s((0 : Fin 4), 1) := by decide
    have hne2 : s((2 : Fin 4), 3) ≠ s((1 : Fin 4), 2) := by decide
    simp [J, cycleEdgeEquiv_apply, hne1, hne2]
  have hJ3 : J (cycleEdgeEquiv 1 3) = 3 := by
    have hne1 : s((3 : Fin 4), 0) ≠ s((0 : Fin 4), 1) := by decide
    have hne2 : s((3 : Fin 4), 0) ≠ s((1 : Fin 4), 2) := by decide
    have hne3 : s((3 : Fin 4), 0) ≠ s((2 : Fin 4), 3) := by decide
    simp [J, cycleEdgeEquiv_apply, hne1, hne2, hne3]
  have hign : ignoredVerts (cycleGraph (1 + 3)) J 1 = {(1 : Fin 4)} := by
    ext x
    rw [mem_ignoredVerts_iff, Finset.mem_singleton]
    fin_cases x
    · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 4) ≠ 1 by decide, iff_false, not_forall]
      refine ⟨3, by decide, ?_⟩
      have hne1 : s((0 : Fin 4), 3) ≠ s((0 : Fin 4), 1) := by decide
      have hne2 : s((0 : Fin 4), 3) ≠ s((1 : Fin 4), 2) := by decide
      have hne3 : s((0 : Fin 4), 3) ≠ s((2 : Fin 4), 3) := by decide
      simp only [J, hne1, hne2, hne3, ↓reduceIte]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, iff_true]
      intro y hy
      fin_cases y
      · have heq : s((1 : Fin 4), 0) = s((0 : Fin 4), 1) := by decide
        simp only [Fin.zero_eta, Fin.isValue, J, heq, ↓reduceIte]
        norm_num
      · exact absurd hy (by decide)
      · have hne : s((1 : Fin 4), 2) ≠ s((0 : Fin 4), 1) := by decide
        simp only [Fin.reduceFinMk, J, hne, ↓reduceIte]
        norm_num
      · exact absurd hy (by decide)
    · simp only [Fin.reduceFinMk, show (2 : Fin 4) ≠ 1 by decide, iff_false, not_forall]
      refine ⟨3, by decide, ?_⟩
      have hne1 : s((2 : Fin 4), 3) ≠ s((0 : Fin 4), 1) := by decide
      have hne2 : s((2 : Fin 4), 3) ≠ s((1 : Fin 4), 2) := by decide
      simp only [J, hne1, hne2, ↓reduceIte]
      norm_num
    · simp only [Fin.reduceFinMk, show (3 : Fin 4) ≠ 1 by decide, iff_false, not_forall]
      refine ⟨2, by decide, ?_⟩
      have heq3 : s((3 : Fin 4), 2) = s((2 : Fin 4), 3) := by decide
      have hne1 : s((2 : Fin 4), 3) ≠ s((0 : Fin 4), 1) := by decide
      have hne2 : s((2 : Fin 4), 3) ≠ s((1 : Fin 4), 2) := by decide
      simp only [J, heq3, hne1, hne2, ↓reduceIte]
      norm_num
  have hcomp := abs_isingEnergy_cycleGraph_sub_splice_le 1 J zero_le_one
    (fun _ ↦ true) (fun _ ↦ false)
  have hbounds := lem41_bounds_fin 1 J
  dsimp only at hbounds
  have hS : ∑ x : Fin 4, |J (cycleEdgeEquiv 1 x)| = 11 / 2 := by
    rw [Fin.sum_univ_four, hJ0, hJ1, hJ2, hJ3]
    norm_num
  have hm :
      Finset.univ.inf' Finset.univ_nonempty
        (fun x : Fin 4 ↦ |J (cycleEdgeEquiv 1 x)|) = 1 / 4 := by
    apply le_antisymm
    · have hle := Finset.inf'_le (fun x : Fin 4 ↦ |J (cycleEdgeEquiv 1 x)|)
        (Finset.mem_univ (0 : Fin 4))
      exact hle.trans (by rw [hJ0]; norm_num)
    · refine Finset.le_inf' _ _ fun x _ ↦ ?_
      fin_cases x
      · change 1 / 4 ≤ |J (cycleEdgeEquiv 1 0)|; rw [hJ0]; norm_num
      · change 1 / 4 ≤ |J (cycleEdgeEquiv 1 1)|; rw [hJ1]; norm_num
      · change 1 / 4 ≤ |J (cycleEdgeEquiv 1 2)|; rw [hJ2]; norm_num
      · change 1 / 4 ≤ |J (cycleEdgeEquiv 1 3)|; rw [hJ3]; norm_num
  rw [hS, hm] at hbounds
  refine ⟨hign, hcomp, ?_, ?_⟩
  · linarith [hbounds.1]
  · linarith [hbounds.2]

end NonVacuity

end Papers.arxiv_2105_00449
