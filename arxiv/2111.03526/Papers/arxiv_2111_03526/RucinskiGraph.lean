module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Maximum Subgraph Density, Isolated-Vertex Reduction, and Necessity in Ruciński's Theorem

Formalizes the graph-theoretic maximum subgraph density $d(G) = \max_{H \subseteq G} e(H)/v(H)$,
the isolated-vertex factorization of `SimpleGraph.copyCount`, the Portmanteau anti-atom obstruction
to standard normal convergence, the necessity of $n^2(1 - p_n) \to \infty$ and
$n p_n^{d(G)} \to \infty$ in Ruciński's subgraph-count central limit theorem, and the edgeless
boundary counterexample.

## Main declarations

- `Papers.«arxiv-2111.03526».subgraphDensity`: maximum subgraph edge-to-vertex ratio $d(G)$.
- `Papers.«arxiv-2111.03526».exists_subgraph_eq_subgraphDensity`: attainment of $d(G)$ on a
  subgraph with at least $2$ vertices and $1$ edge whenever $G$ has at least one edge.
- `Papers.«arxiv-2111.03526».nonIsoVerts`, `Papers.«arxiv-2111.03526».nonIsoGraph`: the induced
  subgraph on non-isolated vertices of $G$.
- `Papers.«arxiv-2111.03526».copyCount_eq_choose_mul_copyCount_nonIsoGraph`: exact binomial
  factorization of unlabelled subgraph copy counts when stripping isolated vertices.
- `Papers.«arxiv-2111.03526».not_tendstoInDistribution_gaussianReal_of_atom_ge`: no sequence of
  random variables with uniformly positive point masses along a subsequence converges in
  distribution to $\mathcal{N}(0, 1)$.
- `Papers.«arxiv-2111.03526».tendsto_sq_mul_one_sub_of_tendstoInDistribution_copyCount`,
  `Papers.«arxiv-2111.03526».tendsto_mul_rpow_subgraphDensity_of_tendstoInDistribution_copyCount`,
  `Papers.«arxiv-2111.03526».rucinski_necessity`: necessity of $n^2(1 - p_n) \to \infty$ and
  $n p_n^{d(G)} \to \infty$ for asymptotic normality of subgraph copy counts in $G(n, p_n)$.
- `Papers.«arxiv-2111.03526».erratum_rucinski_edgeless_counterexample`: witness showing
  that $e(G) > 0$ is necessary in `\label{thm:rucinski}` (`G = ⊥` on `Fin 2` at $p = 1/2$).

## Source correspondence

- `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`
  (`arXiv:2111.03526`, citing Ruciński 1988, *Probab. Theory Related Fields* 78, 1–10).

## Source notes

- `\label{thm:rucinski}` states asymptotic normality of $\tilde{X}_n$ for a graph $G$ on $v(G)$
  vertices and $e(G)$ edges without explicitly excluding edgeless graphs ($e(G) = 0$). When
  $e(G) = 0$ (for example $G = \bot$ on $2$ vertices at constant $p = 1/2$), $d(G) = 0$, both
  divergence conditions $n^2(1 - p) \to \infty$ and $n p^{d(G)} = n \to \infty$ hold, yet
  $X_n = \binom{n}{2}$ is deterministic with zero variance
  (`erratum_rucinski_edgeless_counterexample`). The theorem holds under the standard standing
  hypothesis $e(G) \ge 1$ (`G.edgeSet.Nonempty`).
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Finset

/-! ### Maximum subgraph density `subgraphDensity` -/

section SubgraphDensity

/-- Maximum subgraph density $d(G) = \sup \{e(H) / v(H) \mid H \subseteq G,\; v(H) \ge 1\}$ of a
simple graph $G$. -/
noncomputable def subgraphDensity {W : Type*} (G : SimpleGraph W) : ℝ :=
  sSup {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
    x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)}

/-- Definitional expansion of `subgraphDensity`. -/
theorem subgraphDensity_def {W : Type*} (G : SimpleGraph W) :
    subgraphDensity G = sSup {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)} := by rfl

private lemma finite_subgraphDensitySet {W : Type*} [Finite W] (G : SimpleGraph W) :
    {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)}.Finite :=
  (Set.finite_range (fun H : G.Subgraph ↦
    (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ))).subset
    fun _ ⟨H, _, hx⟩ ↦ ⟨H, hx.symm⟩

private lemma nonempty_subgraphDensitySet {W : Type*} [Nonempty W] (G : SimpleGraph W) :
    {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)}.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty W›
  exact ⟨_, G.singletonSubgraph v, ⟨v, by simp⟩, rfl⟩

/-- The maximum subgraph density of any simple graph is nonnegative. -/
theorem subgraphDensity_nonneg {W : Type*} (G : SimpleGraph W) :
    0 ≤ subgraphDensity G := by
  rw [subgraphDensity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨H, _, rfl⟩
  positivity

/-- The maximum subgraph density of an edgeless graph `⊥` is $0$. -/
@[simp]
theorem subgraphDensity_bot {W : Type*} :
    subgraphDensity (⊥ : SimpleGraph W) = 0 := by
  refine le_antisymm ?_ (subgraphDensity_nonneg _)
  rw [subgraphDensity_def]
  refine Real.sSup_nonpos ?_
  rintro _ ⟨H, _, rfl⟩
  have hempty : H.edgeSet = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨_, he⟩
    have hsub : (⊥ : SimpleGraph W).edgeSet ⊆ ∅ := by simp
    have hmem := hsub (H.edgeSet_subset he)
    rwa [Set.mem_empty_iff_false] at hmem
  simp [hempty]

/-- Every nonempty subgraph $H \subseteq G$ of a finite graph has edge-to-vertex ratio at most
`subgraphDensity G`. -/
theorem div_le_subgraphDensity {W : Type*} [Finite W] {G : SimpleGraph W} (H : G.Subgraph)
    (hH : H.verts.Nonempty) :
    (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ) ≤ subgraphDensity G := by
  rw [subgraphDensity_def]
  exact le_csSup (finite_subgraphDensitySet G).bddAbove ⟨H, hH, rfl⟩

/-- Over a nonempty finite vertex set, `subgraphDensity G ≤ c` iff every nonempty subgraph
$H \subseteq G$ has ratio $e(H)/v(H) \le c$. -/
theorem subgraphDensity_le_iff {W : Type*} [Finite W] [Nonempty W] {G : SimpleGraph W} {c : ℝ} :
    subgraphDensity G ≤ c ↔
      ∀ H : G.Subgraph, H.verts.Nonempty →
        (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ) ≤ c := by
  rw [subgraphDensity_def,
    csSup_le_iff (finite_subgraphDensitySet G).bddAbove (nonempty_subgraphDensitySet G)]
  constructor
  · exact fun h H hH ↦ h _ ⟨H, hH, rfl⟩
  · rintro h _ ⟨H, hH, rfl⟩
    exact h H hH

/-- Over a finite vertex set, `0 < subgraphDensity G` iff $G$ has at least one edge. -/
theorem subgraphDensity_pos_iff {W : Type*} [Finite W] {G : SimpleGraph W} :
    0 < subgraphDensity G ↔ G.edgeSet.Nonempty := by
  constructor
  · intro hpos
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, edgeSet_eq_empty] at hempty
    subst hempty
    simp at hpos
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hverts : (⊤ : G.Subgraph).verts.Nonempty := ⟨u, by simp⟩
    have hedge_pos : 0 < Nat.card (⊤ : G.Subgraph).edgeSet := by
      rw [Subgraph.edgeSet_top]
      have : Nonempty G.edgeSet := ⟨⟨s(u, v), he⟩⟩
      exact Nat.card_pos
    have hvert_pos : 0 < Nat.card (⊤ : G.Subgraph).verts := by
      have : Nonempty (⊤ : G.Subgraph).verts := hverts.to_subtype
      exact Nat.card_pos
    exact lt_of_lt_of_le (by positivity) (div_le_subgraphDensity ⊤ hverts)

/-- Whenever a finite graph $G$ has at least one edge, `subgraphDensity G` is attained by a subgraph
$H$ of $G$ with at least $2$ vertices and at least $1$ edge. -/
theorem exists_subgraph_eq_subgraphDensity {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.edgeSet.Nonempty) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧ 2 ≤ Nat.card H.verts ∧ 1 ≤ Nat.card H.edgeSet ∧
      subgraphDensity G = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hG
  induction e₀ using Sym2.ind with | _ u₀ _ =>
  have : Nonempty W := ⟨u₀⟩
  have hmem : subgraphDensity G ∈ {x : ℝ | ∃ H : G.Subgraph, H.verts.Nonempty ∧
      x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)} := by
    rw [subgraphDensity_def]
    exact (finite_subgraphDensitySet G).isCompact.sSup_mem (nonempty_subgraphDensitySet G)
  rcases hmem with ⟨H, hH_ne, hH_eq⟩
  have hpos : 0 < subgraphDensity G := subgraphDensity_pos_iff.mpr ⟨_, he₀⟩
  have hedge_ne_zero : Nat.card H.edgeSet ≠ 0 := by
    intro h0
    rw [hH_eq, h0, Nat.cast_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hedge_ge_one : 1 ≤ Nat.card H.edgeSet := Nat.one_le_iff_ne_zero.mpr hedge_ne_zero
  have hedge_nonempty : H.edgeSet.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    simp [hem] at hedge_ne_zero
  obtain ⟨e₁, he₁⟩ := hedge_nonempty
  induction e₁ using Sym2.ind with | _ x y =>
  rw [Subgraph.mem_edgeSet] at he₁
  have hxy : x ≠ y := he₁.ne
  have hx : x ∈ H.verts := he₁.fst_mem
  have hy : y ∈ H.verts := he₁.snd_mem
  have hcard_verts : 2 ≤ Nat.card H.verts := by
    let instH : Fintype H.verts := Fintype.ofFinite H.verts
    have : Nontrivial H.verts := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxy (Subtype.ext_iff.mp h)⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exact ⟨H, hH_ne, hcard_verts, hedge_ge_one, hH_eq⟩

private lemma subgraphDensity_le_of_copy {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (f : Copy G₁ G₂) :
    subgraphDensity G₁ ≤ subgraphDensity G₂ := by
  rcases isEmpty_or_nonempty W₁ with hE | hNE
  · rw [subgraphDensity_def]
    have hem : {x : ℝ | ∃ H : G₁.Subgraph, H.verts.Nonempty ∧
        x = (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro H ⟨v, _⟩
      exact isEmptyElim v
    rw [hem, Real.sSup_empty]
    exact subgraphDensity_nonneg G₂
  · refine subgraphDensity_le_iff.mpr fun H hH ↦ ?_
    let H' : G₂.Subgraph := H.map f.toHom
    have hverts : H'.verts = (f : W₁ → W₂) '' H.verts := Subgraph.map_verts f.toHom H
    have hedges : H'.edgeSet = Sym2.map (f : W₁ → W₂) '' H.edgeSet :=
      Subgraph.edgeSet_map f.toHom H
    have hcard_v : Nat.card H'.verts = Nat.card H.verts := by
      rw [hverts]
      exact Nat.card_image_of_injective f.injective _
    have hcard_e : Nat.card H'.edgeSet = Nat.card H.edgeSet := by
      rw [hedges]
      exact Nat.card_image_of_injective (Sym2.map.injective f.injective) _
    rw [← hcard_v, ← hcard_e]
    exact div_le_subgraphDensity H' (hverts ▸ hH.image f)

/-- Isomorphic finite simple graphs have equal maximum subgraph density. -/
theorem subgraphDensity_congr_iso {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    subgraphDensity G₁ = subgraphDensity G₂ :=
  le_antisymm (subgraphDensity_le_of_copy e.toCopy) (subgraphDensity_le_of_copy e.symm.toCopy)

end SubgraphDensity

/-! ### Isolated-vertex stripping and `copyCount` factorization -/

section IsolatedVertexReduction

/-- The set of non-isolated vertices of $G$, i.e. vertices incident to at least one edge of $G$. -/
def nonIsoVerts {W : Type*} (G : SimpleGraph W) : Set W :=
  {v : W | ∃ u, G.Adj v u}

/-- Definitional expansion of `nonIsoVerts`. -/
theorem nonIsoVerts_def {W : Type*} (G : SimpleGraph W) :
    nonIsoVerts G = {v : W | ∃ u, G.Adj v u} := by rfl

/-- Membership in `nonIsoVerts G` holds iff $v$ is adjacent to some vertex in $G$. -/
@[simp]
theorem mem_nonIsoVerts {W : Type*} {G : SimpleGraph W} {v : W} :
    v ∈ nonIsoVerts G ↔ ∃ u, G.Adj v u := by rfl

/-- Classical `Fintype` structure on the non-isolated vertex subtype `nonIsoVerts G`. -/
noncomputable instance instFintypeNonIsoVerts {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Fintype (nonIsoVerts G) :=
  Fintype.ofFinite (nonIsoVerts G)

/-- Induced subgraph of $G$ on its non-isolated vertices `nonIsoVerts G`. -/
def nonIsoGraph {W : Type*} (G : SimpleGraph W) : SimpleGraph (nonIsoVerts G) :=
  G.induce (nonIsoVerts G)

/-- Definitional expansion of `nonIsoGraph`. -/
theorem nonIsoGraph_def {W : Type*} (G : SimpleGraph W) :
    nonIsoGraph G = G.induce (nonIsoVerts G) := by rfl

/-- `nonIsoGraph G` has no isolated vertices. -/
theorem nonIsoGraph_no_isolated {W : Type*} (G : SimpleGraph W) (x : nonIsoVerts G) :
    ∃ y : nonIsoVerts G, (nonIsoGraph G).Adj x y := by
  obtain ⟨u, hxu⟩ := x.2
  exact ⟨⟨u, ⟨x.1, hxu.symm⟩⟩, hxu⟩

private noncomputable def edgeSetNonIsoEquiv {W : Type*} (G : SimpleGraph W) :
    (nonIsoGraph G).edgeSet ≃ G.edgeSet :=
  Equiv.ofBijective (Copy.induce G (nonIsoVerts G)).mapEdgeSet
    ⟨(Copy.induce G (nonIsoVerts G)).mapEdgeSet.injective, by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he
      have hx : x ∈ nonIsoVerts G := ⟨y, he⟩
      have hy : y ∈ nonIsoVerts G := ⟨x, he.symm⟩
      have he₀ : s((⟨x, hx⟩ : nonIsoVerts G), ⟨y, hy⟩) ∈ (nonIsoGraph G).edgeSet :=
        (nonIsoGraph G).mem_edgeSet.mpr he
      exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), he₀⟩, Subtype.ext rfl⟩⟩

/-- Stripping isolated vertices preserves the number of edges. -/
theorem card_edgeSet_nonIsoGraph {W : Type*} (G : SimpleGraph W) :
    Nat.card (nonIsoGraph G).edgeSet = Nat.card G.edgeSet :=
  Nat.card_congr (edgeSetNonIsoEquiv G)

/-- `nonIsoGraph G` has at least one edge iff $G$ has at least one edge. -/
theorem edgeSet_nonIsoGraph_nonempty_iff {W : Type*} (G : SimpleGraph W) :
    (nonIsoGraph G).edgeSet.Nonempty ↔ G.edgeSet.Nonempty := by
  rw [← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact (edgeSetNonIsoEquiv G).nonempty_congr

/-- Stripping isolated vertices preserves maximum subgraph density. -/
@[simp]
theorem subgraphDensity_nonIsoGraph {W : Type*} [Finite W] (G : SimpleGraph W) :
    subgraphDensity (nonIsoGraph G) = subgraphDensity G := by
  refine le_antisymm
    (subgraphDensity_le_of_copy (Copy.induce G (nonIsoVerts G))) ?_
  rcases isEmpty_or_nonempty W with hE | hNE
  · have : IsEmpty (nonIsoVerts G) := ⟨fun x ↦ isEmptyElim x.1⟩
    have hG_bot : G = ⊥ := Subsingleton.elim _ _
    have hG₀_bot : nonIsoGraph G = ⊥ := Subsingleton.elim _ _
    rw [hG₀_bot, hG_bot, subgraphDensity_bot, subgraphDensity_bot]
  · refine subgraphDensity_le_iff.mpr fun H hH ↦ ?_
    by_cases hHe : H.edgeSet.Nonempty
    · let H₀ : (nonIsoGraph G).Subgraph :=
        { verts := {x : nonIsoVerts G | x.1 ∈ H.support}
          Adj := fun x y ↦ H.Adj x.1 y.1
          adj_sub := fun h ↦ H.adj_sub h
          edge_vert := fun h ↦ ⟨_, h⟩
          symm := ⟨fun _ _ h ↦ H.adj_symm h⟩ }
      obtain ⟨e₀, he₀⟩ := hHe
      have hH₀_ne : H₀.verts.Nonempty := by
        induction e₀ using Sym2.ind with | _ u v =>
        rw [Subgraph.mem_edgeSet] at he₀
        have hu_noniso : u ∈ nonIsoVerts G := ⟨v, H.adj_sub he₀⟩
        have hu_supp : u ∈ H.support := ⟨v, he₀⟩
        exact ⟨⟨u, hu_noniso⟩, hu_supp⟩
      have hv_eq : Nat.card H₀.verts = Nat.card H.support := by
        refine Nat.card_congr
          { toFun := fun z ↦ ⟨z.1.1, z.2⟩
            invFun := fun z ↦ ⟨⟨z.1, ?_⟩, z.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        obtain ⟨w, hzw⟩ := z.2
        exact ⟨w, H.adj_sub hzw⟩
      have he_eq : Nat.card H₀.edgeSet = Nat.card H.edgeSet := by
        let edgeMap : H₀.edgeSet → H.edgeSet := fun e ↦
          ⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨e, he⟩
            induction e using Sym2.ind with | _ x y =>
            exact he⟩
        refine Nat.card_congr (Equiv.ofBijective edgeMap ⟨?_, ?_⟩)
        · intro a b hab
          ext1
          exact Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp hab)
        · rintro ⟨e, he⟩
          induction e using Sym2.ind with | _ x y =>
          rw [Subgraph.mem_edgeSet] at he
          have hx : x ∈ nonIsoVerts G := ⟨y, H.adj_sub he⟩
          have hy : y ∈ nonIsoVerts G := ⟨x, H.adj_sub he.symm⟩
          have he₀' : s((⟨x, hx⟩ : nonIsoVerts G), ⟨y, hy⟩) ∈ H₀.edgeSet :=
            H₀.mem_edgeSet.mpr he
          exact ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), he₀'⟩, Subtype.ext rfl⟩
      have hv_le : Nat.card H₀.verts ≤ Nat.card H.verts := by
        rw [hv_eq]
        exact Nat.card_mono (Set.toFinite H.verts) H.support_subset_verts
      have hv_pos : (0 : ℝ) < (Nat.card H₀.verts : ℝ) := by
        have : Nonempty H₀.verts := hH₀_ne.to_subtype
        exact Nat.cast_pos.mpr Nat.card_pos
      calc
        (Nat.card H.edgeSet : ℝ) / (Nat.card H.verts : ℝ)
          = (Nat.card H₀.edgeSet : ℝ) / (Nat.card H.verts : ℝ) := by rw [he_eq]
        _ ≤ (Nat.card H₀.edgeSet : ℝ) / (Nat.card H₀.verts : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv_pos (Nat.cast_le.mpr hv_le)
        _ ≤ subgraphDensity (nonIsoGraph G) := div_le_subgraphDensity H₀ hH₀_ne
    · rw [Set.not_nonempty_iff_eq_empty] at hHe
      rw [hHe]
      simp [subgraphDensity_nonneg]

private def supportSubgraph {V : Type*} {F : SimpleGraph V} (F' : F.Subgraph) : F.Subgraph where
  verts := F'.support
  Adj := F'.Adj
  adj_sub := F'.adj_sub
  edge_vert h := ⟨_, h⟩
  symm := F'.symm

private def addIsoSubgraph {V : Type*} {F : SimpleGraph V} (F₀ : F.Subgraph) (I : Set V) :
    F.Subgraph where
  verts := F₀.verts ∪ I
  Adj := F₀.Adj
  adj_sub := F₀.adj_sub
  edge_vert h := Or.inl (F₀.edge_vert h)
  symm := F₀.symm

private lemma support_eq_verts_of_iso_nonIsoGraph {V W : Type*} {F : SimpleGraph V}
    {G : SimpleGraph W} {F₀ : F.Subgraph} (e : nonIsoGraph G ≃g F₀.coe) :
    F₀.support = F₀.verts := by
  refine Set.Subset.antisymm F₀.support_subset_verts fun v hv ↦ ?_
  obtain ⟨y, hy⟩ := nonIsoGraph_no_isolated G (e.symm ⟨v, hv⟩)
  have hadj : F₀.coe.Adj (e (e.symm ⟨v, hv⟩)) (e y) := e.map_rel_iff.mpr hy
  have happly : e (e.symm ⟨v, hv⟩) = ⟨v, hv⟩ := e.toEquiv.apply_symm_apply ⟨v, hv⟩
  rw [happly] at hadj
  exact ⟨(e y).1, hadj⟩

private lemma iso_supportSubgraph_of_iso {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    {F' : F.Subgraph} (e : G ≃g F'.coe) :
    Nonempty (nonIsoGraph G ≃g (supportSubgraph F').coe) := by
  have hmem : ∀ x : nonIsoVerts G, (e x.1).1 ∈ F'.support := by
    intro x
    obtain ⟨u, hxu⟩ := x.2
    exact ⟨(e u).1, e.map_rel_iff.mpr hxu⟩
  have hmem_symm : ∀ z : F'.support,
      e.symm ⟨z.1, F'.support_subset_verts z.2⟩ ∈ nonIsoVerts G := by
    intro z
    obtain ⟨w, hzw⟩ := z.2
    have hw : w ∈ F'.verts := F'.edge_vert hzw.symm
    exact ⟨e.symm ⟨w, hw⟩, e.symm.map_rel_iff.mpr hzw⟩
  refine ⟨{
    toFun := fun x ↦ ⟨(e x.1).1, hmem x⟩
    invFun := fun z ↦ ⟨e.symm ⟨z.1, F'.support_subset_verts z.2⟩, hmem_symm z⟩
    left_inv := fun x ↦ by ext1; simp
    right_inv := fun z ↦ by ext1; simp
    map_rel_iff' := fun {x y} ↦ by
      change F'.Adj (e x.1).1 (e y.1).1 ↔ G.Adj x.1 y.1
      exact e.map_rel_iff }⟩

private lemma iso_addIsoSubgraph_of_iso {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    {F₀ : F.Subgraph} {I : Set V} (hdisj : Disjoint F₀.verts I)
    (e₀ : nonIsoGraph G ≃g F₀.coe) (e₁ : ↑(nonIsoVerts G)ᶜ ≃ I) :
    Nonempty (G ≃g (addIsoSubgraph F₀ I).coe) := by
  classical
  let φ : W → (addIsoSubgraph F₀ I).verts := fun w ↦
    if hw : w ∈ nonIsoVerts G then
      ⟨(e₀ ⟨w, hw⟩).1, Or.inl (e₀ ⟨w, hw⟩).2⟩
    else
      ⟨(e₁ ⟨w, hw⟩).1, Or.inr (e₁ ⟨w, hw⟩).2⟩
  let ψ : (addIsoSubgraph F₀ I).verts → W := fun z ↦
    if hz : z.1 ∈ F₀.verts then
      (e₀.symm ⟨z.1, hz⟩).1
    else
      (e₁.symm ⟨z.1, z.2.resolve_left hz⟩).1
  refine ⟨{
    toFun := φ
    invFun := ψ
    left_inv := fun w ↦ by
      dsimp only [φ, ψ]
      by_cases hw : w ∈ nonIsoVerts G
      · have hzv : (e₀ ⟨w, hw⟩).1 ∈ F₀.verts := (e₀ ⟨w, hw⟩).2
        simp [hw, hzv]
      · have hzi : (e₁ ⟨w, hw⟩).1 ∈ I := (e₁ ⟨w, hw⟩).2
        have hzv : (e₁ ⟨w, hw⟩).1 ∉ F₀.verts := Set.disjoint_right.mp hdisj hzi
        simp [hw, hzv]
    right_inv := fun z ↦ by
      ext1
      dsimp only [φ, ψ]
      by_cases hz : z.1 ∈ F₀.verts
      · have hw : (e₀.symm ⟨z.1, hz⟩).1 ∈ nonIsoVerts G := (e₀.symm ⟨z.1, hz⟩).2
        simp [hz, hw]
      · have hw : (e₁.symm ⟨z.1, z.2.resolve_left hz⟩).1 ∉ nonIsoVerts G :=
          (e₁.symm ⟨z.1, z.2.resolve_left hz⟩).2
        simp [hz, hw]
    map_rel_iff' := fun {x y} ↦ by
      change F₀.Adj (φ x).1 (φ y).1 ↔ G.Adj x y
      dsimp only [φ]
      by_cases hx : x ∈ nonIsoVerts G
      · by_cases hy : y ∈ nonIsoVerts G
        · simp only [hx, hy, ↓reduceDIte]
          exact e₀.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
        · simp only [hx, hy, ↓reduceDIte]
          have hy_not_verts : (e₁ ⟨y, hy⟩).1 ∉ F₀.verts :=
            Set.disjoint_right.mp hdisj (e₁ ⟨y, hy⟩).2
          exact ⟨fun hadj ↦ (hy_not_verts (F₀.edge_vert hadj.symm)).elim,
            fun hadj ↦ (hy ⟨x, hadj.symm⟩).elim⟩
      · simp only [hx, ↓reduceDIte]
        have hx_not_verts : (e₁ ⟨x, hx⟩).1 ∉ F₀.verts :=
          Set.disjoint_right.mp hdisj (e₁ ⟨x, hx⟩).2
        exact ⟨fun hadj ↦ (hx_not_verts (F₀.edge_vert hadj)).elim,
          fun hadj ↦ (hx ⟨y, hadj⟩).elim⟩ }⟩

/-- **Isolated-vertex `copyCount` factorization**: for any finite graphs $F$ on $V$ and $G$ on $W$,
the number of unlabelled copies of $G$ in $F$ equals
$\binom{|V| - |V_{\mathrm{noniso}}(G)|}{|W| - |V_{\mathrm{noniso}}(G)|}$ times the number of
unlabelled copies of `nonIsoGraph G` in $F$. -/
theorem copyCount_eq_choose_mul_copyCount_nonIsoGraph {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (G : SimpleGraph W) :
    F.copyCount G =
      (Fintype.card V - Fintype.card (nonIsoVerts G)).choose
        (Fintype.card W - Fintype.card (nonIsoVerts G)) * F.copyCount (nonIsoGraph G) := by
  classical
  let s := Fintype.card (nonIsoVerts G)
  let k := Fintype.card W - s
  have hk_compl : Fintype.card ↑(nonIsoVerts G)ᶜ = k := by
    rw [Fintype.card_compl_set]
  let A : Finset F.Subgraph := {F₀ : F.Subgraph | Nonempty (nonIsoGraph G ≃g F₀.coe)}
  let B : Finset F.Subgraph := {F' : F.Subgraph | Nonempty (G ≃g F'.coe)}
  let fiber : F.Subgraph → Finset (Finset V) := fun F₀ ↦
    Finset.powersetCard k (Finset.univ \ F₀.verts.toFinset)
  have hcopyG : F.copyCount G = #B := by rw [copyCount]
  have hcopyG₀ : F.copyCount (nonIsoGraph G) = #A := by rw [copyCount]
  rw [hcopyG, hcopyG₀]
  have hbij : #B = #(A.sigma fiber) := by
    refine Finset.card_bij
      (fun F' _ ↦ ⟨supportSubgraph F', (F'.verts \ F'.support).toFinset⟩)
      (fun F' hF' ↦ ?_)
      (fun F₁ _ F₂ _ heq ↦ ?_)
      (fun p hp ↦ ?_)
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hF'
      obtain ⟨e⟩ := hF'
      have hA : supportSubgraph F' ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iso_supportSubgraph_of_iso e
      obtain ⟨e₀⟩ := iso_supportSubgraph_of_iso e
      have hcard_supp : Fintype.card F'.support = s :=
        Fintype.card_congr e₀.toEquiv.symm
      have hcard_verts : Fintype.card F'.verts = Fintype.card W :=
        Fintype.card_congr e.toEquiv.symm
      have hsub : F'.support.toFinset ⊆ F'.verts.toFinset :=
        Set.toFinset_subset_toFinset.mpr F'.support_subset_verts
      have hcard_diff : #(F'.verts \ F'.support).toFinset = k := by
        rw [Set.toFinset_sdiff, Finset.card_sdiff_of_subset hsub, Set.toFinset_card,
          Set.toFinset_card, hcard_verts, hcard_supp]
      refine Finset.mem_sigma.mpr ⟨hA, Finset.mem_powersetCard.mpr ⟨?_, hcard_diff⟩⟩
      intro v hv
      rw [Set.mem_toFinset, Set.mem_sdiff] at hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Set.mem_toFinset.not.mpr hv.2⟩
    · injection heq with hsupp hdiff
      have hadj : F₁.Adj = F₂.Adj :=
        show (supportSubgraph F₁).Adj = (supportSubgraph F₂).Adj from
          congr_arg (Subgraph.Adj (G := F)) hsupp
      have hsup_eq : F₁.support = F₂.support :=
        show (supportSubgraph F₁).verts = (supportSubgraph F₂).verts from
          congr_arg (Subgraph.verts (G := F)) hsupp
      have hdif_eq : F₁.verts \ F₁.support = F₂.verts \ F₂.support :=
        Set.toFinset_inj.mp hdiff
      refine Subgraph.ext ?_ hadj
      have hu₁ := Set.union_sdiff_cancel F₁.support_subset_verts
      have hu₂ := Set.union_sdiff_cancel F₂.support_subset_verts
      calc
        F₁.verts = F₁.support ∪ (F₁.verts \ F₁.support) := hu₁.symm
        _ = F₂.support ∪ (F₂.verts \ F₂.support) := by rw [hdif_eq, hsup_eq]
        _ = F₂.verts := hu₂
    · rcases p with ⟨F₀, I⟩
      rcases Finset.mem_sigma.mp hp with ⟨hF₀, hI⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hF₀
      obtain ⟨e₀⟩ := hF₀
      rcases Finset.mem_powersetCard.mp hI with ⟨hI_sub, hI_card⟩
      have hdisj : Disjoint F₀.verts (I : Set V) := by
        rw [Set.disjoint_right]
        intro v hvI hvF₀
        have := Finset.mem_sdiff.mp (hI_sub hvI)
        exact this.2 (Set.mem_toFinset.mpr hvF₀)
      have hcard_I : Fintype.card (I : Set V) = Fintype.card ↑(nonIsoVerts G)ᶜ := by
        have hcoe : Fintype.card (I : Set V) = #I := Fintype.card_coe I
        rw [hcoe, hI_card, hk_compl]
      let F' := addIsoSubgraph F₀ (I : Set V)
      have hF'_mem : F' ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iso_addIsoSubgraph_of_iso hdisj e₀ (Fintype.equivOfCardEq hcard_I).symm
      have hsup_F' : F'.support = F₀.verts :=
        support_eq_verts_of_iso_nonIsoGraph e₀
      have hsupp_eq : supportSubgraph F' = F₀ := Subgraph.ext hsup_F' rfl
      have hdiff_eq : (F'.verts \ F'.support).toFinset = I := by
        ext v
        rw [Set.mem_toFinset, Set.mem_sdiff, hsup_F']
        change v ∈ F₀.verts ∪ (I : Set V) ∧ v ∉ F₀.verts ↔ v ∈ I
        simp only [Set.mem_union, Finset.mem_coe]
        exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_left hn,
          fun hv ↦ ⟨Or.inr hv, Set.disjoint_right.mp hdisj hv⟩⟩
      exact ⟨F', hF'_mem, Sigma.ext hsupp_eq (heq_of_eq hdiff_eq)⟩
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ F₀ ∈ A, #(fiber F₀) = (Fintype.card V - s).choose k := by
    intro F₀ hF₀
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hF₀
    obtain ⟨e₀⟩ := hF₀
    have hcard_F₀ : #F₀.verts.toFinset = s := by
      rw [Set.toFinset_card]
      exact Fintype.card_congr e₀.toEquiv.symm
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hcard_F₀]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

end IsolatedVertexReduction

/-! ### Portmanteau anti-atom obstruction to standard normal convergence -/

section AntiAtomPortmanteau

private lemma ofReal_le_gaussianReal_of_eventually_le {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : ℕ) → Ω n → ℝ}
    (hconv : TendstoInDistribution Z atTop id μ (gaussianReal 0 1))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {F : Set ℝ} (hF : IsClosed F) {α : ℝ}
    (hev : ∀ᶠ j in atTop, ENNReal.ofReal α ≤ ((μ (σ j)).map (Z (σ j))) F) :
    ENNReal.ofReal α ≤ gaussianReal 0 1 F := by
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (hconv.tendsto.comp hσ) hF
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  have hle : ENNReal.ofReal α ≤ atTop.limsup (fun j ↦ ((μ (σ j)).map (Z (σ j))) F) := by
    rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal α)]
    exact Filter.limsup_le_limsup hev
  exact hle.trans hport

/-- **Portmanteau atomlessness obstruction**: a sequence of real random variables $Z_n$ cannot
converge in distribution to $\mathcal{N}(0, 1)$ if along some strictly increasing subsequence
$\psi_k$ it carries point masses $\mu_{\psi_k}(Z_{\psi_k} = c_k) \ge \alpha > 0$. -/
theorem not_tendstoInDistribution_gaussianReal_of_atom_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : (n : ℕ) → Ω n → ℝ}
    {α : ℝ} (hα : 0 < α) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {c : ℕ → ℝ}
    (hatom : ∀ k, α ≤ (μ (ψ k)).real {ω | Z (ψ k) ω = c k}) :
    ¬ TendstoInDistribution Z atTop id μ (gaussianReal 0 1) := by
  intro hconv
  have hatom_enn : ∀ k, ENNReal.ofReal α ≤ ((μ (ψ k)).map (Z (ψ k))) {c k} := by
    intro k
    rw [Measure.map_apply_of_aemeasurable (hconv.forall_aemeasurable (ψ k))
      (measurableSet_singleton (c k))]
    have hle := ENNReal.ofReal_le_ofReal (hatom k)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle
  let tailSet : ℕ → Set ℝ := fun m ↦ {x : ℝ | (m : ℝ) ≤ |x|}
  have htail_closed : ∀ m, IsClosed (tailSet m) :=
    fun m ↦ isClosed_le continuous_const continuous_abs
  have htail_anti : Antitone tailSet := by
    intro m₁ m₂ hm x hx
    change (m₁ : ℝ) ≤ |x|
    exact le_trans (Nat.cast_le.mpr hm) hx
  have htail_inter : (⋂ m : ℕ, tailSet m) = ∅ := by
    ext x
    simp only [tailSet, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    exact exists_nat_gt |x|
  have htail_tendsto : Tendsto (fun m : ℕ ↦ gaussianReal 0 1 (tailSet m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (htail_closed m).measurableSet.nullMeasurableSet) htail_anti
      ⟨0, measure_ne_top (gaussianReal 0 1) _⟩
    simpa [Function.comp_def, htail_inter] using ht
  have hα_pos : 0 < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr hα
  obtain ⟨M, hM⟩ := (htail_tendsto.eventually (gt_mem_nhds hα_pos)).exists
  have hport_tail := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (hconv.tendsto.comp hψ.tendsto_atTop) (htail_closed M)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport_tail
  have hev_lt : ∀ᶠ k in atTop,
      ((μ (ψ k)).map (Z (ψ k))) (tailSet M) < ENNReal.ofReal α :=
    Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hport_tail hM)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_lt
  have hc_mem : ∀ j : ℕ, c (j + K₀) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := by
    intro j
    rw [Set.mem_Icc, ← abs_le]
    by_contra hgt
    push Not at hgt
    have hsub : ({c (j + K₀)} : Set ℝ) ⊆ tailSet M :=
      Set.singleton_subset_iff.mpr hgt.le
    have hle := (hatom_enn (j + K₀)).trans (measure_mono hsub)
    exact lt_irrefl _ (lt_of_le_of_lt hle (hK₀ (j + K₀) (Nat.le_add_left K₀ j)))
  obtain ⟨c_star, _, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hc_mem
  let ballSet : ℕ → Set ℝ := fun m ↦
    Set.Icc (c_star - 1 / ((m : ℝ) + 1)) (c_star + 1 / ((m : ℝ) + 1))
  have hball_anti : Antitone ballSet := by
    intro m₁ m₂ hm
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hball_inter : (⋂ m : ℕ, ballSet m) = {c_star} := by
    ext x
    simp only [ballSet, Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne
      have hpos : 0 < |x - c_star| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      have hxm := hx m
      have habs : |x - c_star| ≤ 1 / ((m : ℝ) + 1) := abs_sub_le_iff.mpr
        ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
      linarith
    · subst h
      intro m
      have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  have hno_atom : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hball_tendsto : Tendsto (fun m : ℕ ↦ gaussianReal 0 1 (ballSet m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ isClosed_Icc.measurableSet.nullMeasurableSet) hball_anti
      ⟨0, measure_ne_top (gaussianReal 0 1) _⟩
    rw [hball_inter, measure_singleton] at ht
    exact ht
  obtain ⟨m₀, hm₀⟩ := (hball_tendsto.eventually (gt_mem_nhds hα_pos)).exists
  have hnhds : ballSet m₀ ∈ 𝓝 c_star :=
    Icc_mem_nhds (by linarith [show (0 : ℝ) < 1 / ((m₀ : ℝ) + 1) by positivity])
      (by linarith [show (0 : ℝ) < 1 / ((m₀ : ℝ) + 1) by positivity])
  have hev_ball : ∀ᶠ j in atTop,
      ENNReal.ofReal α ≤ ((μ (ψ (φ j + K₀))).map (Z (ψ (φ j + K₀)))) (ballSet m₀) := by
    filter_upwards [hφ_lim.eventually hnhds] with j hj
    exact (hatom_enn (φ j + K₀)).trans (measure_mono (Set.singleton_subset_iff.mpr hj))
  have hσ_tend : Tendsto (fun j ↦ ψ (φ j + K₀)) atTop atTop :=
    hψ.tendsto_atTop.comp ((tendsto_add_atTop_nat K₀).comp hφ.tendsto_atTop)
  have hle_gauss := ofReal_le_gaussianReal_of_eventually_le hconv hσ_tend isClosed_Icc hev_ball
  exact lt_irrefl _ (lt_of_le_of_lt hle_gauss hm₀)

end AntiAtomPortmanteau

/-! ### Necessity of $n^2(1 - p_n) \to \infty$ and $n p_n^{d(G)} \to \infty$ -/

section RucinskiNecessity

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
    linarith [Real.add_one_le_exp (2 * t)]
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hmul : 1 ≤ (1 - t) * Real.exp (2 * t) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc
    Real.exp (-2 * t) = Real.exp (-2 * t) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * t) * ((1 - t) * Real.exp (2 * t)) :=
      mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
    _ = (1 - t) * (Real.exp (-2 * t) * Real.exp (2 * t)) := by ring
    _ = 1 - t := by rw [hcancel, mul_one]

private lemma exists_strictMono_bound_of_not_tendsto_atTop {a : ℕ → ℝ}
    (hnot : ¬ Tendsto a atTop atTop) :
    ∃ (B : ℝ) (ψ : ℕ → ℕ), 1 ≤ B ∧ StrictMono ψ ∧
      ∀ k, 2 * B ≤ (ψ k : ℝ) ∧ a (ψ k) ≤ B := by
  rw [Filter.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨C, hfreq⟩ := hnot
  let B : ℝ := max C 1
  have hB1 : 1 ≤ B := le_max_right C 1
  obtain ⟨ψ₀, hψ₀, hle⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * B)
  refine ⟨B, fun k ↦ ψ₀ (k + N₀), hB1, hψ₀.comp (strictMono_id.add_const N₀), fun k ↦ ?_⟩
  have hid : k + N₀ ≤ ψ₀ (k + N₀) := hψ₀.id_le (k + N₀)
  have hN_le : (2 * B : ℝ) ≤ (ψ₀ (k + N₀) : ℝ) :=
    hN₀.trans (by exact_mod_cast (Nat.le_add_left N₀ k).trans hid)
  exact ⟨hN_le, (hle (k + N₀)).le.trans (le_max_left C 1)⟩

/-- **Necessity of $n^2(1 - p_n) \to \infty$**: if an affine rescaling of the copy count of $G$ in
$G(n, p_n)$ converges in distribution to $\mathcal{N}(0, 1)$, then
$n^2 (1 - p_n) \to \infty$. -/
theorem tendsto_sq_mul_one_sub_of_tendstoInDistribution_copyCount
    {W : Type*} (G : SimpleGraph W) (p : ℕ → unitInterval)
    (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n ω ↦
        ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n)
      atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
  by_contra hnot
  obtain ⟨B, ψ, hB1, hψ, hbound⟩ := exists_strictMono_bound_of_not_tendsto_atTop hnot
  let Z : (n : ℕ) → ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) → ℝ :=
    fun n ω ↦ ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n
  let c : ℕ → ℝ := fun k ↦ (((⊤ : SimpleGraph (Fin (ψ k))).copyCount G : ℝ) - m_seq (ψ k)) /
    s_seq (ψ k)
  refine not_tendstoInDistribution_gaussianReal_of_atom_ge
    (α := Real.exp (-2 * B)) (Real.exp_pos _) hψ (c := c) (fun k ↦ ?_) hconv
  classical
  let n := ψ k
  obtain ⟨hn_ge, hn_ub⟩ := hbound k
  have hn_sq_ge : 2 * B ≤ (n : ℝ) ^ 2 := by nlinarith [hB1]
  have ht_nonneg : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have ht_half : 1 - (p n : ℝ) ≤ 1 / 2 := by nlinarith
  have hexp_le_p : Real.exp (-2 * (1 - (p n : ℝ))) ≤ (p n : ℝ) := by
    linarith [exp_neg_two_mul_le_one_sub ht_nonneg ht_half]
  let E_top := (⊤ : SimpleGraph (Fin n)).edgeSet
  have hcard_edges : Fintype.card E_top ≤ n ^ 2 := by
    have hle_sym2 : Fintype.card E_top ≤ Fintype.card (Sym2 (Fin n)) :=
      Fintype.card_subtype_le _
    have hle_prod : Fintype.card (Sym2 (Fin n)) ≤ Fintype.card (Fin n × Fin n) :=
      Fintype.card_le_of_surjective (Quot.mk _) Quot.mk_surjective
    simpa [sq] using hle_sym2.trans hle_prod
  let ω_all : E_top → Bool := fun _ ↦ true
  have hsing_prob : ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real {ω_all} =
      (p n : ℝ) ^ Fintype.card E_top := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
    simp [ω_all]
  have hpow_mono : (p n : ℝ) ^ (n ^ 2) ≤ (p n : ℝ) ^ Fintype.card E_top :=
    pow_le_pow_of_le_one (p n).2.1 (p n).2.2 hcard_edges
  have hexp_pow : Real.exp (-2 * B) ≤ (p n : ℝ) ^ (n ^ 2) := by
    calc
      Real.exp (-2 * B)
        ≤ Real.exp (-2 * ((n : ℝ) ^ 2 * (1 - (p n : ℝ)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((n ^ 2 : ℕ) * (-2 * (1 - (p n : ℝ)))) := by
          push_cast; ring_nf
      _ = (Real.exp (-2 * (1 - (p n : ℝ)))) ^ (n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ (p n : ℝ) ^ (n ^ 2) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le_p _
  have hsub_event : ({ω_all} : Set (E_top → Bool)) ⊆ {ω | Z n ω = c k} := by
    rw [Set.singleton_subset_iff]
    change ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph (fun _ ↦ true)).copyCount G : ℝ) -
      m_seq n) / s_seq n = (((⊤ : SimpleGraph (Fin n)).copyCount G : ℝ) - m_seq n) / s_seq n
    rw [SimpleGraph.bondOpenGraph_true]
  calc
    Real.exp (-2 * B) ≤ (p n : ℝ) ^ Fintype.card E_top := hexp_pow.trans hpow_mono
    _ = ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real {ω_all} := hsing_prob.symm
    _ ≤ ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real {ω | Z n ω = c k} :=
      measureReal_mono hsub_event

/-- **Necessity of $n p_n^{d(G)} \to \infty$**: if $G$ has at least one edge and an affine rescaling
of the copy count of $G$ in $G(n, p_n)$ converges in distribution to $\mathcal{N}(0, 1)$, then
$n p_n^{d(G)} \to \infty$. -/
theorem tendsto_mul_rpow_subgraphDensity_of_tendstoInDistribution_copyCount
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval) (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n ω ↦
        ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n)
      atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop := by
  by_contra hnot
  obtain ⟨H, _, hv_ge, he_ge, hd_eq⟩ := exists_subgraph_eq_subgraphDensity hG
  let v : ℕ := Nat.card H.verts
  let e : ℕ := Nat.card H.edgeSet
  have hv_ge' : 2 ≤ v := hv_ge
  have he_ge' : 1 ≤ e := he_ge
  obtain ⟨B, ψ, hB1, hψ, hbound⟩ := exists_strictMono_bound_of_not_tendsto_atTop hnot
  let Z : (n : ℕ) → ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) → ℝ :=
    fun n ω ↦ ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n
  let c : ℕ → ℝ := fun k ↦ (0 - m_seq (ψ k)) / s_seq (ψ k)
  refine not_tendstoInDistribution_gaussianReal_of_atom_ge
    (α := Real.exp (-2 * B ^ v)) (Real.exp_pos _) hψ (c := c) (fun k ↦ ?_) hconv
  classical
  let instH : Fintype H.verts := Fintype.ofFinite H.verts
  let n := ψ k
  obtain ⟨hn_ge, hn_ub⟩ := hbound k
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (Nat.zero_lt_two.trans_le hv_ge')
  have hnv_pe_le : (n : ℝ) ^ v * (p n : ℝ) ^ e ≤ B ^ v := by
    have hpow := pow_le_pow_left₀
      (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (p n).2.1 _)) hn_ub v
    rw [mul_pow, hd_eq, ← Real.rpow_natCast ((p n : ℝ) ^ _) v,
      ← Real.rpow_mul (p n).2.1, div_mul_cancel₀ _ hv_pos.ne', Real.rpow_natCast] at hpow
    exact hpow
  have h2Bv_le_nv : 2 * B ^ v ≤ (n : ℝ) ^ v := by
    have h2v : (2 : ℝ) ≤ (2 : ℝ) ^ v := by
      have h4 : (2 : ℕ) ^ 2 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv_ge'
      have h4' : (4 : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast h4
      linarith
    have hmul_pow : (2 * B) ^ v ≤ (n : ℝ) ^ v :=
      pow_le_pow_left₀ (by linarith) hn_ge v
    rw [mul_pow] at hmul_pow
    have hBv_pos : 0 ≤ B ^ v := pow_nonneg (by linarith) v
    nlinarith
  have hpe_nonneg : 0 ≤ (p n : ℝ) ^ e := pow_nonneg (p n).2.1 e
  have hpe_half : (p n : ℝ) ^ e ≤ 1 / 2 := by
    have hBv_pos : 0 < B ^ v := pow_pos (by linarith) v
    have hle : 2 * B ^ v * (p n : ℝ) ^ e ≤ B ^ v :=
      (mul_le_mul_of_nonneg_right h2Bv_le_nv hpe_nonneg).trans hnv_pe_le
    nlinarith
  have hcard_Hverts : Fintype.card H.verts = v :=
    (Nat.card_eq_fintype_card (α := H.verts)).symm
  have hcard_Hcoe_edges : Nat.card H.coe.edgeSet = e := by
    have himg : Sym2.map (Subtype.val : H.verts → W) '' H.coe.edgeSet = H.edgeSet :=
      H.image_coe_edgeSet_coe
    have hinj := Nat.card_image_of_injective
      (Sym2.map.injective (Subtype.val_injective (p := (· ∈ H.verts)))) H.coe.edgeSet
    rw [himg] at hinj
    exact hinj.symm
  let InjMap := {f : H.verts → Fin n // Function.Injective f}
  let E_top := (⊤ : SimpleGraph (Fin n)).edgeSet
  let edgeImg : InjMap → Set E_top := fun f ↦
    {ε : E_top | ε.1 ∈ Sym2.map f.1 '' H.coe.edgeSet}
  let A : InjMap → Set (E_top → Bool) := fun f ↦ {ω | ∀ ε ∈ edgeImg f, ω ε = true}
  have hA_upper : ∀ f ∈ (Finset.univ : Finset InjMap), IsUpperSet (A f) := by
    intro f _ ω ω' hle hω ε hε
    exact Bool.eq_true_of_true_le (hω ε hε ▸ hle ε)
  have hA_meas : ∀ f ∈ (Finset.univ : Finset InjMap), MeasurableSet (A f) :=
    fun f _ ↦ Set.Countable.measurableSet (Set.to_countable _)
  have hcard_edgeImg : ∀ f : InjMap, Fintype.card (edgeImg f) = e := by
    intro f
    rw [← Nat.card_eq_fintype_card]
    have hsub : Sym2.map f.1 '' H.coe.edgeSet ⊆ E_top := by
      rintro _ ⟨ε₀, hε₀, rfl⟩
      induction ε₀ using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at hε₀
      change s(f.1 x, f.1 y) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet
      rw [mem_edgeSet, top_adj]
      exact f.2.ne hε₀.ne
    have heq_card : Nat.card (edgeImg f) = Nat.card (Sym2.map f.1 '' H.coe.edgeSet) := by
      refine Nat.card_congr
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩
          invFun := fun z ↦ ⟨⟨z.1, hsub z.2⟩, z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq_card, Nat.card_image_of_injective (Sym2.map.injective f.2), hcard_Hcoe_edges]
  have hA_prob : ∀ f : InjMap,
      (bernoulliProdMeasure (fun _ : E_top ↦ p n)).real (A f) = (p n : ℝ) ^ e := by
    intro f
    let domR : (E_top → Bool) → (edgeImg f → Bool) := (edgeImg f).domRestrict
    have hpre : A f = domR ⁻¹' ({fun _ : edgeImg f ↦ true} : Set (edgeImg f → Bool)) := by
      ext ω
      simp [A, domR, Set.domRestrict, funext_iff]
    have hm_dom : Measurable domR := measurable_of_countable domR
    rw [hpre, ← map_measureReal_apply hm_dom (measurableSet_singleton _),
      map_domRestrict_bernoulliProdMeasure, bernoulliProdMeasure_real_singleton]
    simp [hcard_edgeImg f]
  let U : Set (E_top → Bool) := ⋃ f ∈ (Finset.univ : Finset InjMap), A f
  have hfkg := prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet
    (fun _ : E_top ↦ p n) (Finset.univ : Finset InjMap) hA_upper hA_meas
  have hprod_eq : (∏ f ∈ (Finset.univ : Finset InjMap),
      (1 - (bernoulliProdMeasure (fun _ : E_top ↦ p n)).real (A f))) =
      (1 - (p n : ℝ) ^ e) ^ Fintype.card InjMap := by
    simp_rw [hA_prob]
    simp
  rw [hprod_eq] at hfkg
  have hcard_inj : Fintype.card InjMap ≤ n ^ v := by
    calc
      Fintype.card InjMap ≤ Fintype.card (H.verts → Fin n) := Fintype.card_subtype_le _
      _ = n ^ Fintype.card H.verts := by simp
      _ = n ^ v := by rw [hcard_Hverts]
  have h1_sub_nonneg : 0 ≤ 1 - (p n : ℝ) ^ e := sub_nonneg.mpr
    (pow_le_one₀ (p n).2.1 (p n).2.2)
  have h1_sub_le_one : 1 - (p n : ℝ) ^ e ≤ 1 := by linarith
  have hpow_inj : (1 - (p n : ℝ) ^ e) ^ (n ^ v) ≤ (1 - (p n : ℝ) ^ e) ^ Fintype.card InjMap :=
    pow_le_pow_of_le_one h1_sub_nonneg h1_sub_le_one hcard_inj
  have hexp_le_one_sub : Real.exp (-2 * (p n : ℝ) ^ e) ≤ 1 - (p n : ℝ) ^ e :=
    exp_neg_two_mul_le_one_sub hpe_nonneg hpe_half
  have hexp_bound : Real.exp (-2 * B ^ v) ≤ (1 - (p n : ℝ) ^ e) ^ (n ^ v) := by
    calc
      Real.exp (-2 * B ^ v)
        ≤ Real.exp (-2 * ((n : ℝ) ^ v * (p n : ℝ) ^ e)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((n ^ v : ℕ) * (-2 * (p n : ℝ) ^ e)) := by
          push_cast; ring_nf
      _ = (Real.exp (-2 * (p n : ℝ) ^ e)) ^ (n ^ v) := Real.exp_nat_mul _ _
      _ ≤ (1 - (p n : ℝ) ^ e) ^ (n ^ v) :=
          pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le_one_sub _
  have hU_meas : MeasurableSet U :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hcompl_prob : 1 - (bernoulliProdMeasure (fun _ : E_top ↦ p n)).real U =
      ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real Uᶜ := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, probReal_compl_eq_one_sub hU_meas]
  have hsub_zero : Uᶜ ⊆ {ω : E_top → Bool | Z n ω = c k} := by
    intro ω hω
    have hno_H : H.coe.Free ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω) := by
      rintro ⟨g⟩
      apply hω
      refine Set.mem_iUnion₂.mpr ⟨⟨g, g.injective⟩, Finset.mem_univ _, ?_⟩
      rintro ⟨ε, hε_top⟩ hε_img
      rcases hε_img with ⟨ε₀, hε₀, hmap_eq⟩
      induction ε₀ using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at hε₀
      have hadj_open : ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).Adj (g x) (g y) :=
        g.toHom.map_adj hε₀
      rw [bondOpenGraph_adj] at hadj_open
      obtain ⟨h_top_xy, htrue⟩ := hadj_open
      have hmap_pair : s(g x, g y) = ε := hmap_eq
      have hsub_eq : (⟨ε, hε_top⟩ : E_top) =
          ⟨s(g x, g y), (⊤ : SimpleGraph (Fin n)).mem_edgeSet.mpr h_top_xy⟩ :=
        Subtype.ext hmap_pair.symm
      simpa [hsub_eq] using htrue
    have hno_G : G.Free ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω) := fun hG_in ↦
      hno_H (H.coe_isContained.trans hG_in)
    have hzero : ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G = 0 :=
      copyCount_eq_zero.mpr hno_G
    simp [Z, c, n, hzero]
  calc
    Real.exp (-2 * B ^ v)
      ≤ 1 - (bernoulliProdMeasure (fun _ : E_top ↦ p n)).real U :=
        (hexp_bound.trans hpow_inj).trans hfkg
    _ = ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real Uᶜ := hcompl_prob
    _ ≤ ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)).real {ω | Z n ω = c k} :=
      measureReal_mono hsub_zero

/-- **Necessity half of Ruciński's theorem**: for any finite graph $G$ with at least one edge and
any affine normalization of its copy count in $G(n, p_n)$, convergence in distribution to
$\mathcal{N}(0, 1)$ implies both $n^2(1 - p_n) \to \infty$ and $n p_n^{d(G)} \to \infty$. -/
theorem rucinski_necessity
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval) (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n ω ↦
        ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n)
      atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop :=
  ⟨tendsto_sq_mul_one_sub_of_tendstoInDistribution_copyCount G p m_seq s_seq hconv,
    tendsto_mul_rpow_subgraphDensity_of_tendstoInDistribution_copyCount G hG p m_seq s_seq hconv⟩

end RucinskiNecessity

/-! ### Edgeless boundary counterexample (`\label{thm:rucinski}`) -/

section BoundaryCounterexample

/-- **Edgeless boundary witness for `\label{thm:rucinski}` (`e(G) = 0`)**: for the edgeless
$2$-vertex graph $G = \bot$ on `Fin 2` and constant edge probability $p_n = 1/2$, both divergence
conditions $n^2(1 - p_n) \to \infty$ and $n p_n^{d(G)} \to \infty$ hold, yet the subgraph copy
count $X_n(\omega) = \binom{n}{2}$ is deterministic with `Var[X n; μ n] = 0` (so the
non-zero-variance standardized variable of `.tex:206` is undefined) and no affine rescaling
`(X n ω - m_seq n) / s_seq n` converges in distribution to `gaussianReal 0 1`. -/
theorem erratum_rucinski_edgeless_counterexample :
    let G : SimpleGraph (Fin 2) := ⊥
    let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    let μ : (n : ℕ) → Measure ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) :=
      fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)
    let X : (n : ℕ) → ((⊤ : SimpleGraph (Fin n)).edgeSet → Bool) → ℝ :=
      fun n ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ)
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop ∧
      (∀ n ω, ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G = n.choose 2) ∧
      (∀ n, Var[X n; μ n] = 0) ∧
      (∀ m_seq s_seq : ℕ → ℝ,
        ¬ TendstoInDistribution (fun n ω ↦ (X n ω - m_seq n) / s_seq n)
          atTop id μ (gaussianReal 0 1)) := by
  intro G p μ X
  have hcopy : ∀ n ω, ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G = n.choose 2 := by
    intro n ω
    rw [copyCount_eq_choose_mul_copyCount_nonIsoGraph]
    have hempty : IsEmpty (nonIsoVerts G) := ⟨fun x ↦ by obtain ⟨_, h⟩ := x.2; exact h⟩
    have hcard0 : Fintype.card (nonIsoVerts G) = 0 := Fintype.card_eq_zero
    rw [hcard0, copyCount_of_isEmpty]
    simp
  have hX_eq : ∀ n, X n = fun _ ↦ (n.choose 2 : ℝ) := fun n ↦ funext fun ω ↦ by
    change (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) = (n.choose 2 : ℝ)
    exact_mod_cast hcopy n ω
  refine ⟨?_, ?_, hcopy, fun n ↦ ?_, fun m_seq s_seq ↦ ?_⟩
  · have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hmul := hsq.atTop_mul_const (r := (1 / 2 : ℝ)) (by norm_num)
    refine hmul.congr fun n ↦ ?_
    change (n : ℝ) ^ 2 * (1 / 2 : ℝ) = (n : ℝ) ^ 2 * (1 - (1 / 2 : ℝ))
    ring
  · change Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity (⊥ : SimpleGraph (Fin 2)))
      atTop atTop
    simp only [subgraphDensity_bot, Real.rpow_zero, mul_one]
    exact tendsto_natCast_atTop_atTop
  · rw [hX_eq n, variance_eq_integral aemeasurable_const, integral_const, probReal_univ, one_smul]
    simp
  · refine not_tendstoInDistribution_gaussianReal_of_atom_ge
      (α := 1) zero_lt_one strictMono_id
      (c := fun k ↦ ((k.choose 2 : ℝ) - m_seq k) / s_seq k) fun k ↦ ?_
    have hset : {ω | (X k ω - m_seq k) / s_seq k =
        ((k.choose 2 : ℝ) - m_seq k) / s_seq k} = Set.univ := by
      ext ω
      simp [hX_eq k]
    change (1 : ℝ) ≤ (μ k).real {ω | (X k ω - m_seq k) / s_seq k =
      ((k.choose 2 : ℝ) - m_seq k) / s_seq k}
    rw [hset, probReal_univ]

end BoundaryCounterexample

end Papers.arxiv_2111_03526
