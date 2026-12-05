module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Larson, "Connectedness of graphs
   arising from the dual Steenrod algebra", arXiv:2106.03729, https://arxiv.org/abs/2106.03729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03729.WoodConstruction

/-!
# Graph-Theoretic Interpretation of the Coproduct and Antipode in $\mathcal{A}_*(n)$

For every single-edge Frobenius generator power $\xi_i^{2^j}$ ($1 \le i$, $i + j \le n + 1$) in the
truncated mod-$2$ dual Steenrod quotient Hopf algebra $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$,
D. M. Larson gives a directed-path interpretation of both its coproduct $\Delta(\xi_i^{2^j})$ and
its antipode $c(\xi_i^{2^j})$ inside the complete upward Wood digraph on
$\{2^0, 2^1, \dots, 2^{n+1}\}$ in `arXiv:2106.03729v1`, generalizing C. Yearwood's formulas to
arbitrary powers $2^j$.

Specifically:
1. **Coproduct via length-$2$ directed paths**: $\Delta(\xi_i^{2^j})$ splits into the two
   degenerate endpoint tensors $\xi_i^{2^j} \otimes 1 + 1 \otimes \xi_i^{2^j}$ together with the
   sum over all non-degenerate length-$2$ directed paths $2^j \to 2^{j+k} \to 2^{i+j}$
   ($1 \le k \le i - 1$) of the tensor product of the second arc monomial $\xi_{i-k}^{2^{j+k}}$ with
   the first arc monomial $\xi_k^{2^j}$.
2. **Antipode via all directed paths**: Ordered partitions (`Composition i`) correspond bijectively
   to all directed paths from $2^j$ to $2^{i+j}$ in the complete upward Wood digraph. For each
   $\pi \in \mathrm{Comp}(i)$, the consecutive single-edge factors $\xi_{\pi(k)}^{2^{\sigma(k)+j}}$
   have pairwise edge-disjoint Wood graphs, so their product in $\mathcal{A}_*(n)$ is carry-free
   and equals the unique Wood basis monomial whose digraph is that directed path. Distinct
   compositions yield distinct basis monomials (no mod-$2$ cancellation occurs), expressing
   $c(\xi_i^{2^j})$ as the sum of the Wood monomials of all $2^{i-1}$ directed paths from $2^j$ to
   $2^{i+j}$.
3. **Unilateral connectivity via antipode summands**: A Wood digraph $x^{\mathrm{dir}}$ is
   unilateral if and only if for every $\xi_i^{2^j} \in \mathcal{A}_*(n)$, at least one monomial
   summand of $c(\xi_i^{2^j})$ is a carry-free dyadic factor (`IsDyadicFactor`) of $x$. Thus
   unilaterality of $x^{\mathrm{dir}}$ implies ordinary ring divisibility in $\mathcal{A}_*(n)$ by
   at least one summand of every $c(\xi_i^{2^j})$, whereas the converse under ordinary ring
   divisibility fails already in $\mathcal{A}_*(1)$ at $x = \xi_1^2 \xi_2$.

## Main declarations

- `Papers.«arxiv-2106.03729».dualSteenrod_comul_xi`, `dualSteenrod_counit_xi_succ`,
  `dualSteenrod_antipode_recursive`, `dualSteenrod_antipode_formula`, `truncIdeal_isHopfIdeal`
- `Papers.«arxiv-2106.03729».completeWoodDigraph`, `directedPathsFinset`, `arcExp`,
  `pathDigraph`, `pathSimpleGraph`, `directedPathExp`, `woodGraph_directedPathExp`,
  `woodDigraph_directedPathExp`, `directedPathExp_injective`
- `Papers.«arxiv-2106.03729».LengthTwoDirectedPaths`, `lengthTwoPathEquivIcc`,
  `card_lengthTwoDirectedPaths`, `firstEdgeExp`, `secondEdgeExp`, `firstEdgeMonomial`,
  `secondEdgeMonomial`, `comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths`,
  `thm_hopf_witness_xi2_sq`
- `Papers.«arxiv-2106.03729».DirectedPathsBetween`, `compositionEquivDirectedPath`,
  `card_directedPathsBetween`, `antipodePathMonomial`, `compositionStepEdgeExp`, `antipodePathExp`,
  `truncMonomial_antipodePathExp`, `woodDigraph_antipodePathExp`,
  `directedPathExp_compositionEquivDirectedPath`, `antipodePathExp_injective`,
  `antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths`,
  `truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff`
- `Papers.«arxiv-2106.03729».isDirectedPathFromTo_woodDigraph_iff_woodDigraph_le`,
  `isDirectedPathFromTo_woodDigraph_iff_isDyadicFactor`,
  `isUnilateral_woodDigraph_iff_antipode_dyadicFactor`,
  `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor`,
  `exists_antipode_summand_dvd_of_isUnilateral`, `counterexampleExp`,
  `cor_hopf_ring_dvd_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2106.03729v1`, Sections 1 and 5):
  - Subsection 5.2 (`\label{Eqn:Coprod}`, `\label{Eqn:Recursive}`, `\label{Eqn:Anti}`,
    `\label{Eqn:Ideal}`): `dualSteenrod_comul_xi`, `dualSteenrod_counit_xi_succ`,
    `dualSteenrod_antipode_recursive`, `dualSteenrod_antipode_formula`, `truncIdeal_isHopfIdeal`.
  - `\label{Thm:Hopf}` (coproduct part, `\label{Eqn:Coprod}`): `LengthTwoDirectedPaths`,
    `lengthTwoPathEquivIcc`, `firstEdgeExp`, `secondEdgeExp`, `firstEdgeMonomial`,
    `secondEdgeMonomial`, `woodDigraph_firstEdgeExp_arcSet`, `woodDigraph_secondEdgeExp_arcSet`,
    `comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths`, `thm_hopf_witness_xi2_sq`.
  - `\label{Thm:Hopf}` (antipode part, `\label{Eqn:Anti}`): `DirectedPathsBetween`,
    `compositionEquivDirectedPath`, `antipodePathMonomial`, `antipodePathExp`,
    `truncMonomial_antipodePathExp`, `antipodePathExp_injective`, `directedPathExp`,
    `directedPathExp_compositionEquivDirectedPath`,
    `antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths`, `thm_hopf_witness_xi2_sq`.
  - `\label{Cor:Hopf}`: `isDirectedPathFromTo_woodDigraph_iff_woodDigraph_le`,
    `isDirectedPathFromTo_woodDigraph_iff_isDyadicFactor`,
    `isUnilateral_woodDigraph_iff_antipode_dyadicFactor`,
    `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor`,
    `exists_antipode_summand_dvd_of_isUnilateral`, `counterexampleExp`,
    `cor_hopf_ring_dvd_counterexample`.

## Formalization notes

- In `\label{Cor:Hopf}` (`main.tex` lines 306–314 and 1703–1727), the phrase "at least one summand
  of $c(\xi_i^{2^j})$ is a factor of $x$" refers to carry-free dyadic factorhood (`IsDyadicFactor`,
  i.e., subdigraph containment $m^{\mathrm{dir}} \subseteq x^{\mathrm{dir}}$ in the Frobenius
  decomposition of $x$) rather than ordinary ring divisibility in $\mathcal{A}_*(n)$. Under
  `IsDyadicFactor`, the bilateral equivalence holds
  (`isUnilateral_woodDigraph_iff_antipode_dyadicFactor` and
  `isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor`), and the forward
  implication to ring divisibility holds unconditionally
  (`exists_antipode_summand_dvd_of_isUnilateral`). However, under ordinary ring divisibility the
  converse fails (`cor_hopf_ring_dvd_counterexample`): for $x = \xi_1^2 \xi_2 \in \mathcal{A}_*(1)$,
  every antipode $c(\xi_i^{2^j})$ ($1 \le i$, $i + j \le 2$) has a summand dividing $x$ in
  $\mathcal{A}_*(1)$ (since $\xi_1 \cdot (\xi_1 \xi_2) = \xi_1^2 \xi_2$), yet $x^{\mathrm{dir}}$
  has arc set $\{(1, 4), (2, 4)\}$ and is not unilateral.
-/

public section

namespace Papers.arxiv_2106_03729

open PaperLib.AlgebraicTopology.SteenrodHomology
open Finset
open scoped TensorProduct

/-! ### 0. Dual Steenrod Hopf Algebra and Truncation Ideal Recalls -/

/-- Coproduct formula on the Milnor generators $\xi_i$ of $\mathcal{A}_*$. -/
theorem dualSteenrod_comul_xi (i : ℕ) :
    Coalgebra.comul (R := ZMod 2) (_root_.AlgebraicTopology.SteenrodHomology.xi i) =
      ∑ k ∈ Finset.range (i + 1),
        (_root_.AlgebraicTopology.SteenrodHomology.xi (i - k) ^ (2 ^ k)) ⊗ₜ[ZMod 2]
          (_root_.AlgebraicTopology.SteenrodHomology.xi k) :=
  comul_xi i

/-- Counit vanishing on positive-degree Milnor generators $\xi_{k+1}$ of $\mathcal{A}_*$. -/
theorem dualSteenrod_counit_xi_succ (k : ℕ) :
    Coalgebra.counit (R := ZMod 2) (_root_.AlgebraicTopology.SteenrodHomology.xi (k + 1)) = 0 :=
  counit_xi_succ k

/-- Recursive convolution identity defining the Milnor antipode on $\xi_i$ ($i \ge 1$). -/
theorem dualSteenrod_antipode_recursive {i : ℕ} (hi : 1 ≤ i) :
    ∑ k ∈ Finset.range (i + 1),
      _root_.AlgebraicTopology.SteenrodHomology.xi (i - k) ^ (2 ^ k) *
        HopfAlgebra.antipode (ZMod 2) (_root_.AlgebraicTopology.SteenrodHomology.xi k) = 0 :=
  sum_xi_pow_mul_antipode_xi_eq_zero hi

/-- Milnor's ordered-partition formula for the antipode of $\xi_i$ in $\mathcal{A}_*$. -/
theorem dualSteenrod_antipode_formula (i : ℕ) :
    HopfAlgebra.antipode (ZMod 2) (_root_.AlgebraicTopology.SteenrodHomology.xi i) =
      ∑ π : Composition i, ∏ k : Fin π.length,
        _root_.AlgebraicTopology.SteenrodHomology.xi (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k)) :=
  antipode_xi_eq_sum_composition i

/-- Every truncation ideal $I(n) \triangleleft \mathcal{A}_*$ is a Hopf ideal over
$\mathbb{F}_2$. -/
theorem truncIdeal_isHopfIdeal (n : ℕ) : (truncIdeal n).IsHopfIdeal (ZMod 2) :=
  instIsHopfIdealTruncIdeal n

/-! ### 1. Complete Upward Wood Digraph, Finite Path Types, and Path Monomials -/

/-- The complete upward Wood digraph on $\{2^0, 2^1, \dots, 2^{n+1}\}$, realized as the Wood
digraph of the top class $\Delta$. -/
abbrev completeWoodDigraph (n : ℕ) : Digraph (WoodVertex n) := woodDigraph (topExp n)

/-- Adjacency in `completeWoodDigraph n` holds if and only if $u < v$. -/
theorem completeWoodDigraph_adj {n : ℕ} (u v : WoodVertex n) :
    (completeWoodDigraph n).Adj u v ↔ u < v :=
  woodDigraph_topExp_adj u v

/-- Every Wood digraph `woodDigraph r` is a spanning subdigraph of `woodDigraph (topExp n)`. -/
theorem woodDigraph_le_topExp {n : ℕ} (r : TruncatedExp n) :
    woodDigraph r ≤ woodDigraph (topExp n) :=
  fun _ _ hadj ↦ (woodDigraph_topExp_adj _ _).mpr (woodDigraph_adj_imp_lt hadj)

/-- Directed adjacency in `woodDigraph r` is equivalent to strict vertex order together with
undirected adjacency in `woodGraph r`. -/
theorem woodDigraph_adj_iff_lt_and_woodGraph_adj {n : ℕ} (r : TruncatedExp n)
    (u v : WoodVertex n) :
    (woodDigraph r).Adj u v ↔ u < v ∧ (woodGraph r).Adj u v := by
  rw [woodDigraph_adj, woodGraph_adj]
  refine ⟨fun ⟨huv, hc⟩ ↦ ?_, fun ⟨huv, _, hc⟩ ↦ ?_⟩ <;>
    have hle : (woodVertIdx u).val ≤ (woodVertIdx v).val := woodVertIdx_le_iff.mpr huv.le
  · exact ⟨huv, huv.ne, by rwa [max_eq_right hle, min_eq_left hle]⟩
  · rw [max_eq_right hle, min_eq_left hle] at hc; exact ⟨huv, hc⟩

/-- Evaluation of `(edgeExp n i j hi hij a).val` at each generator coordinate $a$. -/
theorem edgeExp_val {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) (a : Fin (n + 1)) :
    (edgeExp n i j hi hij a).val = if a.val = i - 1 then 2 ^ j else 0 := by
  rw [exp_val_eq_sum_dyadicCoeff_range (edgeExp n i j hi hij) a]
  simp only [dyadicCoeff_edgeExp hi hij, ite_mul, one_mul, zero_mul]
  split_ifs with ha
  · rw [Finset.sum_eq_single j]
    · rw [ite_eq_left ⟨by omega, rfl⟩]
    · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.2
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
  · exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨hp, hq⟩ ↦ ha (by omega)

private lemma le_of_reflTransGen_woodDigraph {n : ℕ} {r : TruncatedExp n} {u v : WoodVertex n}
    (h : Relation.ReflTransGen (woodDigraph r).Adj u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hadj ih => exact ih.trans (woodDigraph_adj_imp_lt hadj).le

private lemma sortedLT_of_isDirectedPath_topExp {n : ℕ} {P : List (WoodVertex n)}
    (hP : (woodDigraph (topExp n)).IsDirectedPath P) : P.SortedLT := by
  rw [Digraph.isDirectedPath_iff] at hP
  exact List.sortedLT_iff_isChain.mpr
    (hP.2.2.imp fun _ _ hadj ↦ (woodDigraph_topExp_adj _ _).mp hadj)

private lemma isDirectedPathFromTo_topExp_iff {n : ℕ} {P : List (WoodVertex n)}
    {u w : WoodVertex n} :
    (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ↔
      P ≠ [] ∧ P.SortedLT ∧ P.head? = some u ∧ P.getLast? = some w := by
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff, List.sortedLT_iff_isChain]
  refine ⟨fun ⟨⟨hne, _, hch⟩, hh, hl⟩ ↦
      ⟨hne, hch.imp fun _ _ h ↦ (woodDigraph_topExp_adj _ _).mp h, hh, hl⟩,
    fun ⟨hne, hch, hh, hl⟩ ↦ ?_⟩
  exact ⟨⟨hne, (List.sortedLT_iff_isChain.mpr hch).nodup,
    hch.imp fun _ _ h ↦ (woodDigraph_topExp_adj _ _).mpr h⟩, hh, hl⟩

private lemma getElem_zero_of_head?_eq_some {α : Type*} {L : List α} {u : α} (hpos : 0 < L.length)
    (hh : L.head? = some u) : L[0] = u := by
  rcases L with _ | ⟨x, xs⟩; · simp at hpos
  exact Option.some.inj hh

private lemma getElem_last_of_getLast?_eq_some {α : Type*} {L : List α} {w : α}
    (hpos : 0 < L.length) (hl : L.getLast? = some w) : L[L.length - 1] = w := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos hpos
  rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne] at hl

private lemma simpleGraph_finset_sup_adj {ι V : Type*} (s : Finset ι) (f : ι → SimpleGraph V)
    (x y : V) : (s.sup f).Adj x y ↔ ∃ a ∈ s, (f a).Adj x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' _ ih => simp [SimpleGraph.sup_adj, ih]

/-- Decidability of `Digraph.IsDirectedPathFromTo` on `WoodVertex n` when adjacency is decidable. -/
scoped instance instDecidableIsDirectedPathFromTo {n : ℕ} (D : Digraph (WoodVertex n))
    [DecidableRel D.Adj] (u w : WoodVertex n) (P : List (WoodVertex n)) :
    Decidable (D.IsDirectedPathFromTo P u w) :=
  decidable_of_iff
    ((P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj) ∧ P.head? = some u ∧ P.getLast? = some w)
    (by rw [← Digraph.isDirectedPath_iff, ← Digraph.isDirectedPathFromTo_iff])

/-- Computable `Finset` of all simple directed paths from `u` to `w` in a decidable digraph on
`WoodVertex n`. -/
def directedPathsFinset {n : ℕ} (D : Digraph (WoodVertex n)) [DecidableRel D.Adj]
    (u w : WoodVertex n) : Finset (List (WoodVertex n)) :=
  ((Finset.Icc 1 (n + 2)).biUnion fun m ↦
    (Finset.univ : Finset (Fin m → WoodVertex n)).image List.ofFn).filter
      fun P ↦ D.IsDirectedPathFromTo P u w
lemma directedPathsFinset_def {n : ℕ} (D : Digraph (WoodVertex n)) [DecidableRel D.Adj]
    (u w : WoodVertex n) :
    directedPathsFinset D u w =
      ((Finset.Icc 1 (n + 2)).biUnion fun m ↦
        (Finset.univ : Finset (Fin m → WoodVertex n)).image List.ofFn).filter
          fun P ↦ D.IsDirectedPathFromTo P u w := by rfl

@[simp, grind =] theorem mem_directedPathsFinset_iff {n : ℕ} (D : Digraph (WoodVertex n))
    [DecidableRel D.Adj] (u w : WoodVertex n) (P : List (WoodVertex n)) :
    P ∈ directedPathsFinset D u w ↔ D.IsDirectedPathFromTo P u w := by
  simp only [directedPathsFinset_def, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro hP
  refine ⟨P.length, ⟨hP.isDirectedPath.length_pos,
    by simpa [card_woodVertex n] using hP.isDirectedPath.length_le_card⟩, fun k ↦ P[k.val], ?_⟩
  exact List.ext_getElem (by simp) fun k _ _ ↦ by simp

/-- Computable `Fintype` structure on the subtype of all directed paths from `u` to `w` in any
decidable digraph on `WoodVertex n`. -/
scoped instance instFintypeDirectedPathFromTo {n : ℕ} (D : Digraph (WoodVertex n))
    [DecidableRel D.Adj] (u w : WoodVertex n) :
    Fintype {P : List (WoodVertex n) // D.IsDirectedPathFromTo P u w} :=
  Fintype.subtype (directedPathsFinset D u w) (mem_directedPathsFinset_iff D u w)

/-- Computable `Fintype` structure on the subtype of all directed paths of prescribed vertex-list
length `L` from `u` to `w` in any decidable digraph on `WoodVertex n`. -/
scoped instance instFintypeDirectedPathFromToLength {n : ℕ} (D : Digraph (WoodVertex n))
    [DecidableRel D.Adj] (u w : WoodVertex n) (L : ℕ) :
    Fintype {P : List (WoodVertex n) // D.IsDirectedPathFromTo P u w ∧ P.length = L} :=
  Fintype.subtype ((directedPathsFinset D u w).filter fun P ↦ P.length = L) fun P ↦ by
    rw [Finset.mem_filter, mem_directedPathsFinset_iff]

/-- Truncated exponent tuple representing the single upward arc $(u, v)$ ($u < v$) in
`WoodVertex n`, corresponding to $\xi_{\mathrm{idx}(v) - \mathrm{idx}(u)}^{2^{\mathrm{idx}(u)}}
\in \mathcal{A}_*(n)$. -/
def arcExp {n : ℕ} (u v : WoodVertex n) (huv : u < v) : TruncatedExp n :=
  edgeExp n ((woodVertIdx v).val - (woodVertIdx u).val) (woodVertIdx u).val
    (by have := woodVertIdx_lt_iff.mpr huv; omega)
    (by have := woodVertIdx_lt_iff.mpr huv; have := (woodVertIdx v).isLt; omega)
lemma arcExp_def {n : ℕ} (u v : WoodVertex n) (huv : u < v) :
    arcExp u v huv =
      edgeExp n ((woodVertIdx v).val - (woodVertIdx u).val) (woodVertIdx u).val
        (by have := woodVertIdx_lt_iff.mpr huv; omega)
        (by have := woodVertIdx_lt_iff.mpr huv; have := (woodVertIdx v).isLt; omega) := by rfl

@[simp] theorem truncMonomial_arcExp {n : ℕ} (u v : WoodVertex n) (huv : u < v) :
    truncMonomial n (arcExp u v huv) =
      xiTrunc n ((woodVertIdx v).val - (woodVertIdx u).val) ^ (2 ^ (woodVertIdx u).val) := by
  rw [arcExp_def, truncMonomial_edgeExp]

private lemma woodVert_arcExp_endpoints {n : ℕ} {u v : WoodVertex n} (huv : u < v) :
    woodVert n ⟨(woodVertIdx u).val, by have := (woodVertIdx u).isLt; omega⟩ = u ∧
      woodVert n ⟨(woodVertIdx v).val - (woodVertIdx u).val + (woodVertIdx u).val,
        by have := (woodVertIdx v).isLt; omega⟩ = v := by
  have hlt : (woodVertIdx u).val < (woodVertIdx v).val := woodVertIdx_lt_iff.mpr huv
  refine ⟨woodVert_woodVertIdx u, ?_⟩
  have hidx : (⟨(woodVertIdx v).val - (woodVertIdx u).val + (woodVertIdx u).val,
      by have := (woodVertIdx v).isLt; omega⟩ : Fin (n + 2)) = woodVertIdx v :=
    Fin.ext (by dsimp; omega)
  rw [hidx, woodVert_woodVertIdx]

/-- Adjacency in `woodDigraph (arcExp u v huv)` holds solely for the single ordered pair
$(u, v)$. -/
theorem woodDigraph_arcExp_adj {n : ℕ} (u v : WoodVertex n) (huv : u < v) (x y : WoodVertex n) :
    (woodDigraph (arcExp u v huv)).Adj x y ↔ x = u ∧ y = v := by
  obtain ⟨hu, hv⟩ := woodVert_arcExp_endpoints huv
  rw [arcExp_def, woodDigraph_edgeExp_adj, hu, hv]

/-- Evaluation of `arcExp` on parameterized power-of-two vertices $2^j$ and $2^{i+j}$. -/
theorem arcExp_woodVert {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (huv : woodVert n ⟨j, by omega⟩ < woodVert n ⟨i + j, by omega⟩) :
    arcExp (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) huv =
      edgeExp n i j hi hij := by
  apply woodDigraph_inj.mp; ext x y; rw [woodDigraph_arcExp_adj, woodDigraph_edgeExp_adj]

/-- The arc set of `woodDigraph (arcExp u v huv)` is the singleton $\{(u, v)\}$. -/
theorem woodDigraph_arcExp_arcSet {n : ℕ} (u v : WoodVertex n) (huv : u < v) :
    (woodDigraph (arcExp u v huv)).arcSet = {(u, v)} := by
  ext ⟨x, y⟩; rw [Digraph.mem_arcSet_iff, woodDigraph_arcExp_adj]; simp

/-- The undirected Wood graph of `arcExp u v huv` is the single edge connecting $u$ and $v$. -/
theorem woodGraph_arcExp {n : ℕ} (u v : WoodVertex n) (huv : u < v) :
    woodGraph (arcExp u v huv) = SimpleGraph.edge u v := by
  obtain ⟨hu, hv⟩ := woodVert_arcExp_endpoints huv
  rw [arcExp_def, woodGraph_edgeExp, hu, hv]

/-- Directed graph on `WoodVertex n` formed by the consecutive arcs $(L_k, L_{k+1})$ of a vertex
list `L`. -/
def pathDigraph {n : ℕ} (L : List (WoodVertex n)) : Digraph (WoodVertex n) where
  Adj x y := ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = x ∧ L[k + 1] = y
lemma pathDigraph_def {n : ℕ} (L : List (WoodVertex n)) :
    pathDigraph L =
      ⟨fun x y ↦ ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = x ∧ L[k + 1] = y⟩ := by rfl
@[simp, grind =] theorem pathDigraph_adj {n : ℕ} (L : List (WoodVertex n)) (x y : WoodVertex n) :
    (pathDigraph L).Adj x y ↔ ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = x ∧ L[k + 1] = y := by
  rfl

/-- Simple graph on `WoodVertex n` formed by the union of consecutive undirected edges
$\{L_k, L_{k+1}\}$ along a vertex list `L`. -/
def pathSimpleGraph {n : ℕ} (L : List (WoodVertex n)) : SimpleGraph (WoodVertex n) :=
  (Finset.univ : Finset (Fin (L.length - 1))).sup fun k ↦
    SimpleGraph.edge (L[k.val]'(by omega)) (L[k.val + 1]'(by omega))
lemma pathSimpleGraph_def {n : ℕ} (L : List (WoodVertex n)) :
    pathSimpleGraph L =
      (Finset.univ : Finset (Fin (L.length - 1))).sup fun k ↦
        SimpleGraph.edge (L[k.val]'(by omega)) (L[k.val + 1]'(by omega)) := by rfl

/-- Adjacency characterization for `pathSimpleGraph L`. -/
theorem pathSimpleGraph_adj {n : ℕ} (L : List (WoodVertex n)) (x y : WoodVertex n) :
    (pathSimpleGraph L).Adj x y ↔
      ∃ (k : ℕ) (hk : k + 1 < L.length), (SimpleGraph.edge L[k] L[k + 1]).Adj x y := by
  rw [pathSimpleGraph_def, simpleGraph_finset_sup_adj]
  exact ⟨fun ⟨k, _, hadj⟩ ↦ ⟨k.val, by omega, hadj⟩,
    fun ⟨k, hk, hadj⟩ ↦ ⟨⟨k, by omega⟩, Finset.mem_univ _, hadj⟩⟩

/-- Truncated Milnor exponent tuple whose Wood graph and digraph are the path graph and path
digraph of a directed path `P` in `woodDigraph (topExp n)`. -/
noncomputable def directedPathExp {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w}) :
    TruncatedExp n :=
  (woodExpEquivGraph n).symm (pathSimpleGraph P.val)
lemma directedPathExp_def {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w}) :
    directedPathExp P = (woodExpEquivGraph n).symm (pathSimpleGraph P.val) := by rfl

@[simp] theorem woodGraph_directedPathExp {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w}) :
    woodGraph (directedPathExp P) = pathSimpleGraph P.val := by
  rw [directedPathExp_def, woodGraph_woodExpEquivGraph_symm]

@[simp] theorem woodDigraph_directedPathExp {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w}) :
    woodDigraph (directedPathExp P) = pathDigraph P.val := by
  have hsort : P.val.SortedLT := sortedLT_of_isDirectedPath_topExp P.prop.isDirectedPath
  ext x y
  rw [woodDigraph_adj_iff_lt_and_woodGraph_adj, woodGraph_directedPathExp, pathSimpleGraph_adj,
    pathDigraph_adj]
  refine ⟨fun ⟨hxy, k, hk, hadj⟩ ↦ ?_, fun ⟨k, hk, hkx, hky⟩ ↦ ?_⟩
  · rw [SimpleGraph.edge_adj] at hadj
    have hstep : P.val[k] < P.val[k + 1] := hsort.getElem_lt_getElem_of_lt (Nat.lt_succ_self k)
    rcases hadj.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, hk, rfl, rfl⟩
    · exact (lt_asymm hxy hstep).elim
  · subst hkx; subst hky
    have hstep : P.val[k] < P.val[k + 1] := hsort.getElem_lt_getElem_of_lt (Nat.lt_succ_self k)
    exact ⟨hstep, k, hk, by rw [SimpleGraph.edge_adj]; exact ⟨.inl ⟨rfl, rfl⟩, hstep.ne⟩⟩

/-- Adjacency characterization for `woodDigraph (directedPathExp P)`. -/
theorem woodDigraph_directedPathExp_adj {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w})
    (x y : WoodVertex n) :
    (woodDigraph (directedPathExp P)).Adj x y ↔
      ∃ (k : ℕ) (hk : k + 1 < P.val.length), P.val[k] = x ∧ P.val[k + 1] = y := by
  rw [woodDigraph_directedPathExp, pathDigraph_adj]

/-- `directedPathExp P` is the unique exponent tuple whose Wood digraph equals
`pathDigraph P.val`. -/
theorem woodDigraph_eq_pathDigraph_iff {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w})
    (e : TruncatedExp n) :
    woodDigraph e = pathDigraph P.val ↔ e = directedPathExp P := by
  rw [← woodDigraph_directedPathExp P, woodDigraph_inj]

private lemma mem_directedPath_iff_eq_or_exists_adj {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w})
    (v : WoodVertex n) :
    v ∈ P.val ↔ v = u ∨ ∃ x : WoodVertex n, (pathDigraph P.val).Adj x v := by
  have hpos : 0 < P.val.length := P.prop.isDirectedPath.length_pos
  have h0 : P.val[0] = u := getElem_zero_of_head?_eq_some hpos P.prop.head?_eq
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
    cases m with
    | zero => exact .inl h0
    | succ k => exact .inr ⟨P.val[k], k, hm, rfl, rfl⟩
  · rintro (hvu | ⟨x, k, hk, _, rfl⟩)
    · rw [← h0] at hvu; rw [hvu]; exact List.getElem_mem hpos
    · exact List.getElem_mem hk

/-- Distinct directed paths from `u` to `w` in `woodDigraph (topExp n)` determine distinct
truncated exponent tuples via `directedPathExp`. -/
theorem directedPathExp_injective {n : ℕ} {u w : WoodVertex n} :
    Function.Injective (directedPathExp (n := n) (u := u) (w := w)) := by
  intro P Q heq
  have hdigr : pathDigraph P.val = pathDigraph Q.val := by
    rw [← woodDigraph_directedPathExp P, ← woodDigraph_directedPathExp Q, heq]
  apply Subtype.ext
  refine (sortedLT_of_isDirectedPath_topExp P.prop.isDirectedPath).eq_of_mem_iff
    (sortedLT_of_isDirectedPath_topExp Q.prop.isDirectedPath) fun v ↦ ?_
  rw [mem_directedPath_iff_eq_or_exists_adj P v, mem_directedPath_iff_eq_or_exists_adj Q v, hdigr]

/-! ### 2. Coproduct $\Delta(\xi_i^{2^j})$ via Length-$2$ Directed Paths -/

/-- The finite type of non-degenerate length-$2$ directed paths ($3$-vertex lists
$[2^j, v, 2^{i+j}]$) from $2^j$ to $2^{i+j}$ in the complete upward Wood digraph
`woodDigraph (topExp n)`. -/
abbrev LengthTwoDirectedPaths (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) : Type :=
  {P : List (WoodVertex n) //
    (woodDigraph (topExp n)).IsDirectedPathFromTo P
      (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) ∧ P.length = 3}

private lemma lengthTwoDirectedPath_eq_triple {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    P.val = [u, P.val[1]'(by rw [P.prop.2]; decide), w] ∧
      u < P.val[1]'(by rw [P.prop.2]; decide) ∧
      P.val[1]'(by rw [P.prop.2]; decide) < w := by
  obtain ⟨L, hP, hlen⟩ := P
  obtain ⟨_, hsort, hhead, hlast⟩ := isDirectedPathFromTo_topExp_iff.mp hP
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · obtain ⟨rfl, rfl⟩ : a = u ∧ c = w := ⟨Option.some.inj hhead, Option.some.inj hlast⟩
    rw [List.sortedLT_iff_isChain, List.isChain_cons_cons, List.isChain_cons_cons] at hsort
    exact ⟨rfl, hsort.1, hsort.2.1⟩
  · simp at hlen

/-- Explicit bijection between intermediate index shifts $k \in \{1, \dots, i - 1\}$ and
non-degenerate length-$2$ directed paths $[2^j, 2^{j+k}, 2^{i+j}]$ from $2^j$ to $2^{i+j}$ in
`woodDigraph (topExp n)`. -/
def lengthTwoPathEquivIcc (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    {k : ℕ // k ∈ Finset.Icc 1 (i - 1)} ≃ LengthTwoDirectedPaths n i j hi hij where
  toFun k :=
    ⟨[woodVert n ⟨j, by omega⟩,
        woodVert n ⟨j + k.val, by have := Finset.mem_Icc.mp k.prop; omega⟩,
        woodVert n ⟨i + j, by omega⟩], by
      have hk := Finset.mem_Icc.mp k.prop
      refine ⟨isDirectedPathFromTo_topExp_iff.mpr ⟨List.cons_ne_nil _ _, ?_, rfl, rfl⟩, rfl⟩
      rw [List.sortedLT_iff_isChain, List.isChain_cons_cons, List.isChain_cons_cons]
      exact ⟨woodVert_lt_woodVert_iff.mpr (by change j < j + k.val; omega),
        woodVert_lt_woodVert_iff.mpr (by change j + k.val < i + j; omega),
        List.isChain_singleton _⟩⟩
  invFun P :=
    ⟨(woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val - j, by
      obtain ⟨_, huv, hvw⟩ := lengthTwoDirectedPath_eq_triple P
      have h1 : j < (woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val :=
        Fin.lt_def.mp (by simpa only [woodVertIdx_woodVert] using woodVertIdx_lt_iff.mpr huv)
      have h2 : (woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val < i + j :=
        Fin.lt_def.mp (by simpa only [woodVertIdx_woodVert] using woodVertIdx_lt_iff.mpr hvw)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  left_inv k := Subtype.ext (by
    change (woodVertIdx (woodVert n ⟨j + k.val, _⟩)).val - j = k.val
    rw [woodVertIdx_woodVert]; dsimp; omega)
  right_inv P := by
    obtain ⟨htriple, huv, _⟩ := lengthTwoDirectedPath_eq_triple P
    have h1 : j < (woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val :=
      Fin.lt_def.mp (by simpa only [woodVertIdx_woodVert] using woodVertIdx_lt_iff.mpr huv)
    apply Subtype.ext
    change [woodVert n ⟨j, _⟩, woodVert n ⟨j + ((woodVertIdx _).val - j), _⟩,
      woodVert n ⟨i + j, _⟩] = P.val
    conv_rhs => rw [htriple]
    congr 2
    have hidx : (⟨j + ((woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val - j),
        by have := (woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).isLt; omega⟩ :
          Fin (n + 2)) = woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide)) :=
      Fin.ext (by dsimp; omega)
    rw [hidx, woodVert_woodVertIdx]

@[simp] theorem lengthTwoPathEquivIcc_apply_coe (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (k : {k : ℕ // k ∈ Finset.Icc 1 (i - 1)}) :
    ((lengthTwoPathEquivIcc n i j hi hij k) : List (WoodVertex n)) =
      [woodVert n ⟨j, by omega⟩,
        woodVert n ⟨j + k.val, by have := Finset.mem_Icc.mp k.prop; omega⟩,
        woodVert n ⟨i + j, by omega⟩] := by rfl

@[simp] theorem lengthTwoPathEquivIcc_symm_apply_coe (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (P : LengthTwoDirectedPaths n i j hi hij) :
    ((lengthTwoPathEquivIcc n i j hi hij).symm P : ℕ) =
      (woodVertIdx (P.val[1]'(by rw [P.prop.2]; decide))).val - j := by rfl

/-- There are $i - 1$ non-degenerate length-$2$ directed paths from $2^j$ to $2^{i+j}$ in
`woodDigraph (topExp n)`. -/
theorem card_lengthTwoDirectedPaths (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    Fintype.card (LengthTwoDirectedPaths n i j hi hij) = i - 1 := by
  rw [← Fintype.card_congr (lengthTwoPathEquivIcc n i j hi hij), Fintype.card_coe, Nat.card_Icc]
  omega

/-- Exponent tuple of the first arc $(P_0, P_1)$ of a length-$2$ directed path `P` in
`woodDigraph (topExp n)`. -/
def firstEdgeExp {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) : TruncatedExp n :=
  arcExp (P.val[0]'(by rw [P.prop.2]; decide)) (P.val[1]'(by rw [P.prop.2]; decide)) (by
    exact (sortedLT_of_isDirectedPath_topExp P.prop.1.isDirectedPath).getElem_lt_getElem_of_lt
      (by decide))
lemma firstEdgeExp_def {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    firstEdgeExp P =
      arcExp (P.val[0]'(by rw [P.prop.2]; decide)) (P.val[1]'(by rw [P.prop.2]; decide)) (by
        exact (sortedLT_of_isDirectedPath_topExp P.prop.1.isDirectedPath).getElem_lt_getElem_of_lt
          (by decide)) := by rfl

/-- Exponent tuple of the second arc $(P_1, P_2)$ of a length-$2$ directed path `P` in
`woodDigraph (topExp n)`. -/
def secondEdgeExp {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) : TruncatedExp n :=
  arcExp (P.val[1]'(by rw [P.prop.2]; decide)) (P.val[2]'(by rw [P.prop.2]; decide)) (by
    exact (sortedLT_of_isDirectedPath_topExp P.prop.1.isDirectedPath).getElem_lt_getElem_of_lt
      (by decide))
lemma secondEdgeExp_def {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    secondEdgeExp P =
      arcExp (P.val[1]'(by rw [P.prop.2]; decide)) (P.val[2]'(by rw [P.prop.2]; decide)) (by
        exact (sortedLT_of_isDirectedPath_topExp P.prop.1.isDirectedPath).getElem_lt_getElem_of_lt
          (by decide)) := by rfl

/-- Single-edge Wood monomial in $\mathcal{A}_*(n)$ representing the first arc $(P_0, P_1)$ of a
length-$2$ directed path `P`. -/
noncomputable def firstEdgeMonomial {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) : Truncated n :=
  truncMonomial n (firstEdgeExp P)
lemma firstEdgeMonomial_def {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    firstEdgeMonomial P = truncMonomial n (firstEdgeExp P) := by rfl

/-- Single-edge Wood monomial in $\mathcal{A}_*(n)$ representing the second arc $(P_1, P_2)$ of a
length-$2$ directed path `P`. -/
noncomputable def secondEdgeMonomial {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) : Truncated n :=
  truncMonomial n (secondEdgeExp P)
lemma secondEdgeMonomial_def {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    secondEdgeMonomial P = truncMonomial n (secondEdgeExp P) := by rfl

/-- The Wood digraph of `firstEdgeExp P` consists solely of the first arc $(P_0, P_1)$ of `P`. -/
theorem woodDigraph_firstEdgeExp_arcSet {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    (woodDigraph (firstEdgeExp P)).arcSet =
      {(P.val[0]'(by rw [P.prop.2]; decide), P.val[1]'(by rw [P.prop.2]; decide))} := by
  rw [firstEdgeExp_def, woodDigraph_arcExp_arcSet]

/-- The Wood digraph of `secondEdgeExp P` consists solely of the second arc $(P_1, P_2)$ of `P`. -/
theorem woodDigraph_secondEdgeExp_arcSet {n : ℕ} {u w : WoodVertex n}
    (P : {P : List (WoodVertex n) // (woodDigraph (topExp n)).IsDirectedPathFromTo P u w ∧
      P.length = 3}) :
    (woodDigraph (secondEdgeExp P)).arcSet =
      {(P.val[1]'(by rw [P.prop.2]; decide), P.val[2]'(by rw [P.prop.2]; decide))} := by
  rw [secondEdgeExp_def, woodDigraph_arcExp_arcSet]

@[simp] theorem firstEdgeExp_lengthTwoPathEquivIcc (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (k : {k : ℕ // k ∈ Finset.Icc 1 (i - 1)}) :
    firstEdgeExp (lengthTwoPathEquivIcc n i j hi hij k) =
      edgeExp n k.val j (Finset.mem_Icc.mp k.prop).1
        (by have := Finset.mem_Icc.mp k.prop; omega) := by
  rw [firstEdgeExp_def]
  have hk := Finset.mem_Icc.mp k.prop
  have h0 : (lengthTwoPathEquivIcc n i j hi hij k).val[0] = woodVert n ⟨j, by omega⟩ := rfl
  have h1 : (lengthTwoPathEquivIcc n i j hi hij k).val[1] =
      woodVert n ⟨k.val + j, by omega⟩ := congrArg (woodVert n) (Fin.ext (by dsimp; omega))
  apply woodDigraph_inj.mp; ext x y
  rw [woodDigraph_arcExp_adj, h0, h1, woodDigraph_edgeExp_adj]

@[simp] theorem secondEdgeExp_lengthTwoPathEquivIcc (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (k : {k : ℕ // k ∈ Finset.Icc 1 (i - 1)}) :
    secondEdgeExp (lengthTwoPathEquivIcc n i j hi hij k) =
      edgeExp n (i - k.val) (j + k.val) (by have := Finset.mem_Icc.mp k.prop; omega)
        (by have := Finset.mem_Icc.mp k.prop; omega) := by
  rw [secondEdgeExp_def]
  have hk := Finset.mem_Icc.mp k.prop
  have h1 : (lengthTwoPathEquivIcc n i j hi hij k).val[1] = woodVert n ⟨j + k.val, by omega⟩ := rfl
  have h2 : (lengthTwoPathEquivIcc n i j hi hij k).val[2] =
      woodVert n ⟨(i - k.val) + (j + k.val), by omega⟩ :=
    congrArg (woodVert n) (Fin.ext (by dsimp; omega))
  apply woodDigraph_inj.mp; ext x y
  rw [woodDigraph_arcExp_adj, h1, h2, woodDigraph_edgeExp_adj]

@[simp] theorem firstEdgeMonomial_lengthTwoPathEquivIcc (n i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (k : {k : ℕ // k ∈ Finset.Icc 1 (i - 1)}) :
    firstEdgeMonomial (lengthTwoPathEquivIcc n i j hi hij k) = xiTrunc n k.val ^ (2 ^ j) := by
  rw [firstEdgeMonomial_def, firstEdgeExp_lengthTwoPathEquivIcc, truncMonomial_edgeExp]

@[simp] theorem secondEdgeMonomial_lengthTwoPathEquivIcc (n i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (k : {k : ℕ // k ∈ Finset.Icc 1 (i - 1)}) :
    secondEdgeMonomial (lengthTwoPathEquivIcc n i j hi hij k) =
      xiTrunc n (i - k.val) ^ (2 ^ (j + k.val)) := by
  rw [secondEdgeMonomial_def, secondEdgeExp_lengthTwoPathEquivIcc, truncMonomial_edgeExp]

/-- **Directed-path formula for the coproduct $\Delta(\xi_i^{2^j})$ in $\mathcal{A}_*(n)$**: for
$1 \le i$ and $i + j \le n + 1$, the coproduct of the single-edge monomial $\xi_i^{2^j}$ equals the
sum of the two degenerate endpoint tensors together with the sum over all non-degenerate length-$2$
directed paths $P$ from $2^j$ to $2^{i+j}$ of `secondEdgeMonomial P ⊗ firstEdgeMonomial P`. -/
theorem comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) :
    Coalgebra.comul (R := ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      (truncMonomial n (edgeExp n i j hi hij)) ⊗ₜ[ZMod 2] 1 +
        1 ⊗ₜ[ZMod 2] (truncMonomial n (edgeExp n i j hi hij)) +
        ∑ P : LengthTwoDirectedPaths n i j hi hij,
          (secondEdgeMonomial P) ⊗ₜ[ZMod 2] (firstEdgeMonomial P) := by
  rw [comul_xiTrunc_pow_two_pow_of_pos hi j, truncMonomial_edgeExp]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (i - 1)),
    ← Equiv.sum_comp (lengthTwoPathEquivIcc n i j hi hij)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [secondEdgeMonomial_lengthTwoPathEquivIcc, firstEdgeMonomial_lengthTwoPathEquivIcc]

/-! ### 3. Antipode $c(\xi_i^{2^j})$ via Compositions and All Directed Paths -/

/-- The finite type of all directed paths from $2^j$ to $2^{i+j}$ in the complete upward Wood
digraph `woodDigraph (topExp n)`. -/
abbrev DirectedPathsBetween (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) : Type :=
  {P : List (WoodVertex n) //
    (woodDigraph (topExp n)).IsDirectedPathFromTo P
      (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩)}

private lemma two_le_length_directedPathsBetween {n i j : ℕ} {hi : 1 ≤ i} {hij : i + j ≤ n + 1}
    (P : DirectedPathsBetween n i j hi hij) : 2 ≤ P.val.length :=
  P.prop.two_le_length_of_ne fun heq ↦ by
    have := congrArg Fin.val (woodVert_inj.mp heq); dsimp at this; omega

private lemma isDirectedPathFromTo_compositionOfFn {n i j : ℕ} (hij : i + j ≤ n + 1)
    (π : Composition i) :
    (woodDigraph (topExp n)).IsDirectedPathFromTo
      (List.ofFn fun k : Fin (π.length + 1) ↦
        woodVert n ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩)
      (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) := by
  set L := List.ofFn fun k : Fin (π.length + 1) ↦
    woodVert n ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩
  rw [isDirectedPathFromTo_topExp_iff]
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by simp [L])
  have hstrict : StrictMono fun k : Fin (π.length + 1) ↦
      woodVert n ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩ := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ woodVert_lt_woodVert_iff.mpr ?_
    change j + π.sizeUpTo k.val < j + π.sizeUpTo (k.val + 1)
    have := π.sizeUpTo_strict_mono k.isLt; omega
  have hhead : L.head? = some (woodVert n ⟨j, by omega⟩) := by
    rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero hne]; simp [L]
  have hlast : L.getLast? = some (woodVert n ⟨i + j, by omega⟩) := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne]
    simp only [L, List.length_ofFn, add_tsub_cancel_right, List.getElem_ofFn, woodVert_inj]
    apply Fin.ext; dsimp; rw [π.sizeUpTo_length, add_comm]
  exact ⟨hne, hstrict.sortedLT_ofFn, hhead, hlast⟩

private lemma pathBlocks_partial_sum {n : ℕ} {L : List (WoodVertex n)} (hsort : L.SortedLT)
    (hne : 2 ≤ L.length) :
    ∀ m : ℕ, (hm : m ≤ L.length - 1) →
      (woodVertIdx (L[0]'(by omega))).val +
        ((List.ofFn fun k : Fin (L.length - 1) ↦
          (woodVertIdx (L[k.val + 1]'(by omega))).val -
            (woodVertIdx (L[k.val]'(by omega))).val).take m).sum =
        (woodVertIdx (L[m]'(by omega))).val
  | 0, _ => by simp
  | m + 1, hm => by
    set bs := List.ofFn fun k : Fin (L.length - 1) ↦
      (woodVertIdx (L[k.val + 1]'(by omega))).val - (woodVertIdx (L[k.val]'(by omega))).val
    have hmlt : m < bs.length := by simp [bs]; omega
    rw [List.sum_take_succ bs m hmlt, ← add_assoc, pathBlocks_partial_sum hsort hne m (by omega)]
    have hb : bs[m]'hmlt =
        (woodVertIdx (L[m + 1]'(by omega))).val - (woodVertIdx (L[m]'(by omega))).val := by
      simp [bs]
    have hlt : (woodVertIdx (L[m]'(by omega))).val < (woodVertIdx (L[m + 1]'(by omega))).val :=
      woodVertIdx_lt_iff.mpr (hsort.getElem_lt_getElem_of_lt (Nat.lt_succ_self m))
    rw [hb]; omega

private lemma pathBlocks_pos {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (P : DirectedPathsBetween n i j hi hij) :
    ∀ b ∈ (List.ofFn fun k : Fin (P.val.length - 1) ↦
      (woodVertIdx (P.val[k.val + 1]'(by
          have := two_le_length_directedPathsBetween P; omega))).val -
        (woodVertIdx (P.val[k.val]'(by
          have := two_le_length_directedPathsBetween P; omega))).val), 0 < b := by
  have hsort : P.val.SortedLT := sortedLT_of_isDirectedPath_topExp P.prop.isDirectedPath
  intro b hb
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
  have hlt : (woodVertIdx (P.val[k.val]'(by omega))).val <
      (woodVertIdx (P.val[k.val + 1]'(by omega))).val :=
    woodVertIdx_lt_iff.mpr (hsort.getElem_lt_getElem_of_lt (Nat.lt_succ_self k.val))
  omega

private lemma pathBlocks_sum {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (P : DirectedPathsBetween n i j hi hij) :
    (List.ofFn fun k : Fin (P.val.length - 1) ↦
      (woodVertIdx (P.val[k.val + 1]'(by
          have := two_le_length_directedPathsBetween P; omega))).val -
        (woodVertIdx (P.val[k.val]'(by
          have := two_le_length_directedPathsBetween P; omega))).val).sum = i := by
  have h2 := two_le_length_directedPathsBetween P
  have hsort : P.val.SortedLT := sortedLT_of_isDirectedPath_topExp P.prop.isDirectedPath
  have hsum := pathBlocks_partial_sum hsort h2 (P.val.length - 1) le_rfl
  rw [List.take_of_length_le (by simp)] at hsum
  have h0 : P.val[0]'(by omega) = woodVert n ⟨j, by omega⟩ :=
    getElem_zero_of_head?_eq_some (by omega) P.prop.head?_eq
  have hlast : P.val[P.val.length - 1]'(by omega) = woodVert n ⟨i + j, by omega⟩ :=
    getElem_last_of_getLast?_eq_some (by omega) P.prop.getLast?_eq
  rw [h0, hlast, woodVertIdx_woodVert, woodVertIdx_woodVert] at hsum
  dsimp at hsum; omega

/-- Explicit bijection between ordered partitions (`Composition i`) and all directed paths from
$2^j$ to $2^{i+j}$ in `woodDigraph (topExp n)`, sending $\pi$ to
$[2^{j + \sigma(0)}, 2^{j + \sigma(1)}, \dots, 2^{j + \sigma(\ell(\pi))}]$ and inversely recording
consecutive exponent-index differences. -/
def compositionEquivDirectedPath (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    Composition i ≃ DirectedPathsBetween n i j hi hij where
  toFun π :=
    ⟨List.ofFn fun k : Fin (π.length + 1) ↦
        woodVert n ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩,
      isDirectedPathFromTo_compositionOfFn hij π⟩
  invFun P :=
    { blocks := List.ofFn fun k : Fin (P.val.length - 1) ↦
        (woodVertIdx (P.val[k.val + 1]'(by
            have := two_le_length_directedPathsBetween P; omega))).val -
          (woodVertIdx (P.val[k.val]'(by
            have := two_le_length_directedPathsBetween P; omega))).val
      blocks_pos := fun hb ↦ pathBlocks_pos hi hij P _ hb
      blocks_sum := pathBlocks_sum hi hij P }
  left_inv π := by
    ext1; apply List.ext_getElem (by simp)
    intro k _ hk2
    have hk_lt : k < π.length := by simpa using hk2
    dsimp only; simp only [List.getElem_ofFn, woodVertIdx_woodVert]
    rw [π.sizeUpTo_succ hk_lt]; omega
  right_inv P := by
    have h2 := two_le_length_directedPathsBetween P
    have hsort : P.val.SortedLT := sortedLT_of_isDirectedPath_topExp P.prop.isDirectedPath
    have h0 : P.val[0]'(by omega) = woodVert n ⟨j, by omega⟩ :=
      getElem_zero_of_head?_eq_some (by omega) P.prop.head?_eq
    set π : Composition i :=
      { blocks := List.ofFn fun k : Fin (P.val.length - 1) ↦
          (woodVertIdx (P.val[k.val + 1]'(by omega))).val -
            (woodVertIdx (P.val[k.val]'(by omega))).val
        blocks_pos := fun hb ↦ pathBlocks_pos hi hij P _ hb
        blocks_sum := pathBlocks_sum hi hij P }
    apply Subtype.ext
    have hlen : π.length + 1 = P.val.length := by
      have hbl : π.length = P.val.length - 1 := by rw [← π.blocks_length]; simp [π]
      omega
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro m hm1 hm2
    simp only [List.getElem_ofFn]
    have hps := pathBlocks_partial_sum hsort h2 m (by omega)
    rw [h0, woodVertIdx_woodVert] at hps; dsimp at hps
    have hsize : π.sizeUpTo m = (π.blocks.take m).sum := by
      clear hps hm1
      induction m with
      | zero => simp
      | succ m' ih =>
        have hm'_lt : m' < π.length := by omega
        rw [π.sizeUpTo_succ hm'_lt, ih (by omega), List.sum_take_succ _ _ hm'_lt]
    have hidx : (⟨j + π.sizeUpTo m, by have := π.sizeUpTo_le m; omega⟩ : Fin (n + 2)) =
        woodVertIdx (P.val[m]'hm2) := Fin.ext (by dsimp; rw [hsize]; exact hps)
    rw [hidx, woodVert_woodVertIdx]

@[simp] theorem compositionEquivDirectedPath_apply_coe (n i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (π : Composition i) :
    ((compositionEquivDirectedPath n i j hi hij π) : List (WoodVertex n)) =
      List.ofFn fun k : Fin (π.length + 1) ↦
        woodVert n ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩ := by rfl

@[simp] theorem compositionEquivDirectedPath_symm_blocks (n i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (P : DirectedPathsBetween n i j hi hij) :
    ((compositionEquivDirectedPath n i j hi hij).symm P).blocks =
      List.ofFn fun k : Fin (P.val.length - 1) ↦
        (woodVertIdx (P.val[k.val + 1]'(by
            have := two_le_length_directedPathsBetween P; omega))).val -
          (woodVertIdx (P.val[k.val]'(by
            have := two_le_length_directedPathsBetween P; omega))).val := by rfl

/-- The number of directed paths from $2^j$ to $2^{i+j}$ in `woodDigraph (topExp n)` equals
$2^{i - 1}$. -/
theorem card_directedPathsBetween (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    Fintype.card (DirectedPathsBetween n i j hi hij) = 2 ^ (i - 1) := by
  rw [← Fintype.card_congr (compositionEquivDirectedPath n i j hi hij), composition_card]

/-- Truncated Milnor antipode summand
$q_n(M_j(\pi)) = \prod_{k=0}^{\ell(\pi)-1} \xi_{\pi(k)}^{2^{\sigma(k)+j}} \in \mathcal{A}_*(n)$
associated to an ordered partition $\pi \in \mathrm{Comp}(i)$. -/
noncomputable def antipodePathMonomial (n j : ℕ) {i : ℕ} (π : Composition i) : Truncated n :=
  mkTrunc n (compositionMonomial j π)
lemma antipodePathMonomial_def (n j : ℕ) {i : ℕ} (π : Composition i) :
    antipodePathMonomial n j π = mkTrunc n (compositionMonomial j π) := by rfl

/-- Product expansion of `antipodePathMonomial` in terms of `xiTrunc`. -/
theorem antipodePathMonomial_eq_prod (n j : ℕ) {i : ℕ} (π : Composition i) :
    antipodePathMonomial n j π =
      ∏ k : Fin π.length, xiTrunc n (π.blocksFun k) ^ (2 ^ (π.sizeUpTo k.val + j)) := by
  rw [antipodePathMonomial_def, compositionMonomial_def, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, mkTrunc_apply, xiTrunc_def]

/-- Exponent tuple of the $k$-th consecutive single-edge factor $\xi_{\pi(k)}^{2^{\sigma(k)+j}}$
of an ordered partition $\pi \in \mathrm{Comp}(i)$ ($i + j \le n + 1$). -/
def compositionStepEdgeExp (n i j : ℕ) (hij : i + j ≤ n + 1) (π : Composition i)
    (k : Fin π.length) : TruncatedExp n :=
  edgeExp n (π.blocksFun k) (π.sizeUpTo k.val + j) (π.one_le_blocksFun k) (by
    have hsucc : π.sizeUpTo k.val + π.blocksFun k = π.sizeUpTo (k.val + 1) :=
      (π.sizeUpTo_succ' k).symm
    have hle : π.sizeUpTo (k.val + 1) ≤ i := π.sizeUpTo_le (k.val + 1)
    omega)
lemma compositionStepEdgeExp_def (n i j : ℕ) (hij : i + j ≤ n + 1) (π : Composition i)
    (k : Fin π.length) :
    compositionStepEdgeExp n i j hij π k =
      edgeExp n (π.blocksFun k) (π.sizeUpTo k.val + j) (π.one_le_blocksFun k) (by
        have hsucc : π.sizeUpTo k.val + π.blocksFun k = π.sizeUpTo (k.val + 1) :=
          (π.sizeUpTo_succ' k).symm
        have hle : π.sizeUpTo (k.val + 1) ≤ i := π.sizeUpTo_le (k.val + 1)
        omega) := by rfl

private lemma pairwiseDisjoint_woodGraph_compositionStepEdgeExp {n i j : ℕ} (hij : i + j ≤ n + 1)
    (π : Composition i) :
    (Set.univ : Set (Fin π.length)).PairwiseDisjoint fun k ↦
      woodGraph (compositionStepEdgeExp n i j hij π k) := by
  intro k₁ _ k₂ _ hne
  change Disjoint (woodGraph (compositionStepEdgeExp n i j hij π k₁))
    (woodGraph (compositionStepEdgeExp n i j hij π k₂))
  rw [disjoint_woodGraph_iff_disjoint_woodDigraph, disjoint_iff]
  ext u v; simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
  rintro ⟨h1, h2⟩
  rw [compositionStepEdgeExp_def, woodDigraph_edgeExp_adj] at h1
  rw [compositionStepEdgeExp_def, woodDigraph_edgeExp_adj] at h2
  have hval : π.sizeUpTo k₁.val + j = π.sizeUpTo k₂.val + j :=
    congrArg Fin.val (woodVert_inj.mp (h1.1.symm.trans h2.1))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := lt_of_lt_of_le (π.sizeUpTo_strict_mono k₁.isLt) (π.monotone_sizeUpTo hlt); omega
  · have := lt_of_lt_of_le (π.sizeUpTo_strict_mono k₂.isLt) (π.monotone_sizeUpTo hgt); omega

private lemma pathSimpleGraph_compositionEquivDirectedPath_eq_sup {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (π : Composition i) :
    pathSimpleGraph (compositionEquivDirectedPath n i j hi hij π).val =
      (Finset.univ : Finset (Fin π.length)).sup fun k ↦
        woodGraph (compositionStepEdgeExp n i j hij π k) := by
  ext x y
  rw [pathSimpleGraph_adj, simpleGraph_finset_sup_adj]
  simp only [Finset.mem_univ, true_and, compositionEquivDirectedPath_apply_coe, List.length_ofFn]
  constructor
  · rintro ⟨k, hk, hadj⟩
    have hklt : k < π.length := by omega
    refine ⟨⟨k, hklt⟩, ?_⟩
    rw [compositionStepEdgeExp_def, woodGraph_edgeExp]
    simp only [List.getElem_ofFn] at hadj
    have h1 : (⟨π.sizeUpTo k + j, by have := π.sizeUpTo_le k; omega⟩ : Fin (n + 2)) =
        ⟨j + π.sizeUpTo k, by have := π.sizeUpTo_le k; omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨π.blocksFun ⟨k, hklt⟩ + (π.sizeUpTo k + j), by
        have hsucc : π.sizeUpTo k + π.blocksFun ⟨k, hklt⟩ = π.sizeUpTo (k + 1) :=
          (π.sizeUpTo_succ' ⟨k, hklt⟩).symm
        have := π.sizeUpTo_le (k + 1); omega⟩ : Fin (n + 2)) =
        ⟨j + π.sizeUpTo (k + 1), by have := π.sizeUpTo_le (k + 1); omega⟩ :=
      Fin.ext (by
        dsimp
        have : π.sizeUpTo k + π.blocksFun ⟨k, hklt⟩ = π.sizeUpTo (k + 1) :=
          (π.sizeUpTo_succ' ⟨k, hklt⟩).symm
        omega)
    rwa [h1, h2]
  · rintro ⟨k, hadj⟩
    rw [compositionStepEdgeExp_def, woodGraph_edgeExp] at hadj
    refine ⟨k.val, Nat.add_lt_add_right k.isLt 1, ?_⟩
    simp only [List.getElem_ofFn]
    have h1 : (⟨π.sizeUpTo k.val + j, by have := π.sizeUpTo_le k.val; omega⟩ : Fin (n + 2)) =
        ⟨j + π.sizeUpTo k.val, by have := π.sizeUpTo_le k.val; omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨π.blocksFun k + (π.sizeUpTo k.val + j), by
        have := (π.sizeUpTo_succ' k).symm; have := π.sizeUpTo_le (k.val + 1); omega⟩ :
          Fin (n + 2)) =
        ⟨j + π.sizeUpTo (k.val + 1), by have := π.sizeUpTo_le (k.val + 1); omega⟩ :=
      Fin.ext (by dsimp; rw [π.sizeUpTo_succ' k]; omega)
    rwa [h1, h2] at hadj

/-- Truncated Milnor exponent tuple whose Wood graph and digraph are the path graph and path
digraph of `(compositionEquivDirectedPath n i j hi hij π).val` for $\pi \in \mathrm{Comp}(i)$
($1 \le i$, $i + j \le n + 1$). -/
noncomputable def antipodePathExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (π : Composition i) : TruncatedExp n :=
  (woodExpEquivGraph n).symm (pathSimpleGraph (compositionEquivDirectedPath n i j hi hij π).val)
lemma antipodePathExp_def (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) (π : Composition i) :
    antipodePathExp n i j hi hij π =
      (woodExpEquivGraph n).symm
        (pathSimpleGraph (compositionEquivDirectedPath n i j hi hij π).val) := by rfl

/-- Compatibility between `directedPathExp` and `antipodePathExp` along
`compositionEquivDirectedPath`. -/
@[simp] theorem directedPathExp_compositionEquivDirectedPath (n i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (π : Composition i) :
    directedPathExp (compositionEquivDirectedPath n i j hi hij π) =
      antipodePathExp n i j hi hij π := by
  rw [directedPathExp_def, antipodePathExp_def]

/-- The Wood graph of `antipodePathExp n i j hi hij π` equals the path simple graph of
`(compositionEquivDirectedPath n i j hi hij π).val`. -/
theorem woodGraph_antipodePathExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (π : Composition i) :
    woodGraph (antipodePathExp n i j hi hij π) =
      pathSimpleGraph (compositionEquivDirectedPath n i j hi hij π).val := by
  rw [antipodePathExp_def, woodGraph_woodExpEquivGraph_symm]

/-- The Wood digraph of `antipodePathExp n i j hi hij π` equals the consecutive-arc path digraph
of `(compositionEquivDirectedPath n i j hi hij π).val`. -/
theorem woodDigraph_antipodePathExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (π : Composition i) :
    woodDigraph (antipodePathExp n i j hi hij π) =
      pathDigraph (compositionEquivDirectedPath n i j hi hij π).val := by
  rw [← directedPathExp_compositionEquivDirectedPath, woodDigraph_directedPathExp]

/-- **Carry-free basis monomial theorem for antipode summands**: for $1 \le i$, $i + j \le n + 1$,
and $\pi \in \mathrm{Comp}(i)$, `truncMonomial n (antipodePathExp n i j hi hij π)` equals the
truncated composition monomial `mkTrunc n (compositionMonomial j π)`. -/
theorem truncMonomial_antipodePathExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (π : Composition i) :
    truncMonomial n (antipodePathExp n i j hi hij π) = mkTrunc n (compositionMonomial j π) := by
  obtain ⟨t, hprod, hG, _⟩ :=
    exists_truncMonomial_prod_of_pairwiseDisjoint_woodGraph (Finset.univ : Finset (Fin π.length))
      (compositionStepEdgeExp n i j hij π)
      (by simpa using pairwiseDisjoint_woodGraph_compositionStepEdgeExp hij π)
  have ht : antipodePathExp n i j hi hij π = t := by
    rw [antipodePathExp_def, pathSimpleGraph_compositionEquivDirectedPath_eq_sup, ← hG,
      woodExpEquivGraph_symm_woodGraph]
  rw [ht, ← hprod, ← antipodePathMonomial_def, antipodePathMonomial_eq_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [compositionStepEdgeExp_def, truncMonomial_edgeExp]

/-- Every antipode summand `antipodePathMonomial n j π` ($1 \le i$, $i + j \le n + 1$) is a
nonzero Wood basis monomial in $\mathcal{A}_*(n)$. -/
theorem isWoodMonomial_antipodePathMonomial {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (π : Composition i) :
    IsWoodMonomial n (antipodePathMonomial n j π) :=
  isWoodMonomial_iff.mpr ⟨antipodePathExp n i j hi hij π,
    truncMonomial_antipodePathExp n i j hi hij π⟩

/-- Distinct compositions of $i$ yield distinct truncated exponent tuples via `antipodePathExp`
(hence distinct Milnor basis elements in $\mathcal{A}_*(n)$, with zero mod-$2$ cancellation). -/
theorem antipodePathExp_injective {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    Function.Injective (antipodePathExp n i j hi hij) := by
  intro π₁ π₂ heq
  apply (compositionEquivDirectedPath n i j hi hij).injective
  apply directedPathExp_injective
  rwa [directedPathExp_compositionEquivDirectedPath,
    directedPathExp_compositionEquivDirectedPath]

/-- Ordered-partition expansion of the antipode $c(\xi_i^{2^j})$ into distinct Wood basis
monomials `truncMonomial n (antipodePathExp n i j hi hij π)`. -/
theorem antipode_xiTrunc_pow_two_pow_eq_sum_antipodePathExp {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) :
    HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      ∑ π : Composition i, truncMonomial n (antipodePathExp n i j hi hij π) := by
  rw [antipode_xiTrunc_pow_two_pow]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [truncMonomial_antipodePathExp, ← antipodePathMonomial_def, antipodePathMonomial_eq_prod]

/-- **Directed-path formula for the antipode $c(\xi_i^{2^j})$ in $\mathcal{A}_*(n)$**: for
$1 \le i$ and $i + j \le n + 1$, the antipode of $\xi_i^{2^j}$ equals the sum over all directed
paths $P$ from $2^j$ to $2^{i+j}$ in `woodDigraph (topExp n)` of the Wood monomial
`truncMonomial n (directedPathExp P)`. -/
theorem antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) :
    HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j)) =
      ∑ P : DirectedPathsBetween n i j hi hij, truncMonomial n (directedPathExp P) := by
  rw [antipode_xiTrunc_pow_two_pow_eq_sum_antipodePathExp hi hij,
    ← Equiv.sum_comp (compositionEquivDirectedPath n i j hi hij)]
  exact Finset.sum_congr rfl fun π _ ↦
    congrArg (truncMonomial n) (directedPathExp_compositionEquivDirectedPath n i j hi hij π).symm

/-- Exact Milnor-basis coordinate support of $c(\xi_i^{2^j})$ in $\mathcal{A}_*(n)$: a basis
monomial `m : TruncatedExp n` has nonzero coefficient in $c(\xi_i^{2^j})$ if and only if
`m = antipodePathExp n i j hi hij π` for some ordered partition $\pi \in \mathrm{Comp}(i)$. -/
theorem truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i + j ≤ n + 1) (m : TruncatedExp n) :
    truncCoordEquiv n (HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j))) m ≠ 0 ↔
      ∃ π : Composition i, antipodePathExp n i j hi hij π = m := by
  rw [antipode_xiTrunc_pow_two_pow_eq_sum_antipodePathExp hi hij, map_sum, Finset.sum_apply]
  simp only [truncCoordEquiv_truncMonomial]
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra! hall
    exact hne (Finset.sum_eq_zero fun π _ ↦ ite_eq_right (hall π))
  · rintro ⟨π₀, rfl⟩
    rw [Finset.sum_eq_single π₀]
    · simp
    · exact fun π _ hne ↦ ite_eq_right fun heq ↦ hne (antipodePathExp_injective hi hij heq)
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim

/-- Directed-path reformulation of the Milnor-basis support of $c(\xi_i^{2^j})$ in
$\mathcal{A}_*(n)$. -/
theorem truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff_directedPath {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i + j ≤ n + 1) (m : TruncatedExp n) :
    truncCoordEquiv n (HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j))) m ≠ 0 ↔
      ∃ P : DirectedPathsBetween n i j hi hij, directedPathExp P = m := by
  rw [truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff hi hij]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨compositionEquivDirectedPath n i j hi hij π, ?_⟩, fun ⟨P, hP⟩ ↦ ?_⟩
  · rwa [directedPathExp_compositionEquivDirectedPath]
  · refine ⟨(compositionEquivDirectedPath n i j hi hij).symm P, ?_⟩
    rw [← directedPathExp_compositionEquivDirectedPath, Equiv.apply_symm_apply, hP]

/-! ### 4. Unilaterality via Antipode Summands and Ring-Divisibility Counterexample -/

/-- A directed path `P` from $2^j$ to $2^{i+j}$ in `woodDigraph (topExp n)` lies inside
`woodDigraph r` if and only if `woodDigraph (directedPathExp P) ≤ woodDigraph r`. -/
theorem isDirectedPathFromTo_woodDigraph_iff_woodDigraph_le {n i j : ℕ} {hi : 1 ≤ i}
    {hij : i + j ≤ n + 1} (P : DirectedPathsBetween n i j hi hij) (r : TruncatedExp n) :
    (woodDigraph r).IsDirectedPathFromTo P.val
      (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) ↔
      woodDigraph (directedPathExp P) ≤ woodDigraph r := by
  refine ⟨fun hP x y hxy ↦ ?_, fun hle ↦ Digraph.IsDirectedPathFromTo.mono hle ?_⟩
  · obtain ⟨k, hk, rfl, rfl⟩ := (woodDigraph_directedPathExp_adj P x y).mp hxy
    exact hP.isDirectedPath.isChain.getElem k hk
  · rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff, List.isChain_iff_getElem]
    exact ⟨⟨P.prop.isDirectedPath.ne_nil, P.prop.isDirectedPath.nodup, fun k hk ↦
      (woodDigraph_directedPathExp_adj P _ _).mpr ⟨k, hk, rfl, rfl⟩⟩,
      P.prop.head?_eq, P.prop.getLast?_eq⟩

/-- A directed path `P` from $2^j$ to $2^{i+j}$ in `woodDigraph (topExp n)` lies inside
`woodDigraph r` if and only if `directedPathExp P` is a dyadic factor of `r`. -/
theorem isDirectedPathFromTo_woodDigraph_iff_isDyadicFactor {n i j : ℕ} {hi : 1 ≤ i}
    {hij : i + j ≤ n + 1} (P : DirectedPathsBetween n i j hi hij) (r : TruncatedExp n) :
    (woodDigraph r).IsDirectedPathFromTo P.val
      (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) ↔
      IsDyadicFactor (directedPathExp P) r := by
  rw [isDirectedPathFromTo_woodDigraph_iff_woodDigraph_le, isDyadicFactor_iff_woodDigraph_le]

/-- **Unilaterality characterization via carry-free antipode summands (ordered-partition form)**:
for $r \in E(n)$, the Wood digraph `woodDigraph r` is unilateral if and only if for all $1 \le i$
and $i + j \le n + 1$, at least one composition $\pi \in \mathrm{Comp}(i)$ yields a dyadic factor
`antipodePathExp n i j hi hij π` of `r`. -/
theorem isUnilateral_woodDigraph_iff_antipode_dyadicFactor {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsUnilateral ↔
      ∀ (i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1),
        ∃ π : Composition i, IsDyadicFactor (antipodePathExp n i j hi hij π) r := by
  rw [Digraph.isUnilateral_iff_exists_isDirectedPathFromTo]
  constructor
  · intro huni i j hi hij
    set u := woodVert n ⟨j, by omega⟩
    set w := woodVert n ⟨i + j, by omega⟩
    have huw : u < w := woodVert_lt_woodVert_iff.mpr (by change j < i + j; omega)
    rcases huni u w huw.ne with ⟨P, hP⟩ | ⟨P, hP⟩
    · refine ⟨(compositionEquivDirectedPath n i j hi hij).symm
        ⟨P, hP.mono (woodDigraph_le_topExp r)⟩, ?_⟩
      rwa [← directedPathExp_compositionEquivDirectedPath, Equiv.apply_symm_apply,
        ← isDirectedPathFromTo_woodDigraph_iff_isDyadicFactor]
    · exact (not_lt_of_ge (le_of_reflTransGen_woodDigraph
        (Digraph.reflTransGen_iff_exists_isDirectedPathFromTo.mpr ⟨P, hP⟩)) huw).elim
  · intro hall u w hne
    wlog huw : u < w generalizing u w
    · exact (this w u hne.symm (lt_of_le_of_ne (not_lt.mp huw) hne.symm)).symm
    · refine .inl ?_
      set j := (woodVertIdx u).val; set k := (woodVertIdx w).val
      have hjk : j < k := woodVertIdx_lt_iff.mpr huw
      have hk_lt : k < n + 2 := (woodVertIdx w).isLt
      have hi : 1 ≤ k - j := by omega
      have hij : (k - j) + j ≤ n + 1 := by omega
      obtain ⟨π, hfac⟩ := hall (k - j) j hi hij
      let L : List (WoodVertex n) := (compositionEquivDirectedPath n (k - j) j hi hij π).val
      have hpath : (woodDigraph r).IsDirectedPathFromTo L
          (woodVert n ⟨j, by omega⟩) (woodVert n ⟨(k - j) + j, by omega⟩) := by
        rwa [← directedPathExp_compositionEquivDirectedPath,
          ← isDirectedPathFromTo_woodDigraph_iff_isDyadicFactor] at hfac
      have hw_eq : woodVert n ⟨(k - j) + j, by omega⟩ = w := by
        rw [show (⟨(k - j) + j, by omega⟩ : Fin (n + 2)) = woodVertIdx w from
          Fin.ext (by dsimp [j, k]; omega), woodVert_woodVertIdx]
      rw [woodVert_woodVertIdx u, hw_eq] at hpath
      exact ⟨L, hpath⟩

/-- **Unilaterality characterization via the monomial support of $c(\xi_i^{2^j})$**: for
$r \in E(n)$, `woodDigraph r` is unilateral if and only if for every $\xi_i^{2^j} \in
\mathcal{A}_*(n)$ ($1 \le i$, $i + j \le n + 1$), at least one basis monomial `m` in the support
of `HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j))` is a dyadic factor of `r`. -/
theorem isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor {n : ℕ}
    (r : TruncatedExp n) :
    (woodDigraph r).IsUnilateral ↔
      ∀ (i j : ℕ), 1 ≤ i → i + j ≤ n + 1 →
        ∃ m : TruncatedExp n,
          truncCoordEquiv n (HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j))) m ≠ 0 ∧
            IsDyadicFactor m r := by
  rw [isUnilateral_woodDigraph_iff_antipode_dyadicFactor]
  refine ⟨fun h i j hi hij ↦ ?_, fun h i j hi hij ↦ ?_⟩
  · obtain ⟨π, hfac⟩ := h i j hi hij
    exact ⟨antipodePathExp n i j hi hij π,
      (truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff hi hij _).mpr ⟨π, rfl⟩, hfac⟩
  · obtain ⟨m, hm, hfac⟩ := h i j hi hij
    obtain ⟨π, rfl⟩ := (truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff hi hij m).mp hm
    exact ⟨π, hfac⟩

/-- **Forward ring-divisibility implication**: if `woodDigraph r` is unilateral, then for every
$\xi_i^{2^j} \in \mathcal{A}_*(n)$ ($1 \le i$, $i + j \le n + 1$), at least one monomial summand in
the support of $c(\xi_i^{2^j})$ divides `truncMonomial n r` in the ring $\mathcal{A}_*(n)$. -/
theorem exists_antipode_summand_dvd_of_isUnilateral {n : ℕ} {r : TruncatedExp n}
    (huni : (woodDigraph r).IsUnilateral) (i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    ∃ m : TruncatedExp n,
      truncCoordEquiv n (HopfAlgebra.antipode (ZMod 2) (xiTrunc n i ^ (2 ^ j))) m ≠ 0 ∧
        truncMonomial n m ∣ truncMonomial n r := by
  obtain ⟨m, hm, hfac⟩ :=
    (isUnilateral_woodDigraph_iff_exists_antipode_summand_dyadicFactor r).mp huni i j hi hij
  exact ⟨m, hm, hfac.truncMonomial_dvd⟩

/-- Exponent tuple $(2, 1) \in E(1)$ of the monomial $x = \xi_1^2 \xi_2 \in \mathcal{A}_*(1)$. -/
def counterexampleExp : TruncatedExp 1
  | ⟨0, _⟩ => ⟨2, by norm_num⟩
  | ⟨1, _⟩ => ⟨1, by norm_num⟩

@[simp] theorem counterexampleExp_zero_val : (counterexampleExp 0).val = 2 := by rfl
@[simp] theorem counterexampleExp_one_val : (counterexampleExp 1).val = 1 := by rfl

@[simp] theorem truncMonomial_counterexampleExp :
    truncMonomial 1 counterexampleExp = xiTrunc 1 1 ^ 2 * xiTrunc 1 2 := by
  rw [truncMonomial_def, Fin.prod_univ_two]; simp

/-- The Wood digraph of $\xi_1^2 \xi_2 \in \mathcal{A}_*(1)$ has directed arc set
$\{(1, 4), (2, 4)\}$. -/
theorem arcSet_woodDigraph_counterexampleExp :
    (woodDigraph counterexampleExp).arcSet =
      {(woodVert 1 0, woodVert 1 2), (woodVert 1 1, woodVert 1 2)} := by
  ext ⟨u, v⟩
  rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
  generalize woodVertIdx u = j, woodVertIdx v = k
  rw [Digraph.mem_arcSet_iff, woodDigraph_adj_woodVert]
  fin_cases j <;> fin_cases k
  · simp
  · simp [dyadicCoeff_eq_one_iff (by decide : 0 < 1) (by decide : 1 ≤ 2)]
  · simp [dyadicCoeff_eq_one_iff (by decide : 0 < 2) (by decide : 2 ≤ 2)]
  · simp
  · simp
  · have hbit : dyadicCoeff counterexampleExp 2 1 = 1 :=
      (dyadicCoeff_eq_one_iff (by decide : 1 < 2) (by decide : 2 ≤ 2)).mpr (by
        rw [show (⟨2 - 1 - 1, _⟩ : Fin 2) = 0 from rfl, counterexampleExp_zero_val]; decide)
    simp [hbit]
  · simp
  · simp
  · simp

/-- The Wood digraph of $\xi_1^2 \xi_2 \in \mathcal{A}_*(1)$ is not unilateral, since neither $1$
nor $2$ reaches the other along a directed walk. -/
theorem not_isUnilateral_woodDigraph_counterexampleExp :
    ¬ (woodDigraph counterexampleExp).IsUnilateral := by
  intro huni
  have hadj_iff : ∀ u v : WoodVertex 1, (woodDigraph counterexampleExp).Adj u v ↔
      (u = woodVert 1 0 ∧ v = woodVert 1 2) ∨ (u = woodVert 1 1 ∧ v = woodVert 1 2) := by
    intro u v
    change (u, v) ∈ (woodDigraph counterexampleExp).arcSet ↔ _
    rw [arcSet_woodDigraph_counterexampleExp]; simp
  rcases huni (woodVert 1 0) (woodVert 1 1) (by simp [woodVert_inj]) with h01 | h10
  · have hreach0 : ∀ v : WoodVertex 1,
        Relation.ReflTransGen (woodDigraph counterexampleExp).Adj (woodVert 1 0) v →
          v = woodVert 1 0 ∨ v = woodVert 1 2 := fun v hv ↦ by
      induction hv with
      | refl => exact .inl rfl
      | @tail x y _ hxy _ =>
        rcases (hadj_iff x y).mp hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact .inr rfl
    rcases hreach0 (woodVert 1 1) h01 with heq | heq <;> simp [woodVert_inj] at heq
  · have hle := (woodVert_le_woodVert_iff (n := 1)).mp (le_of_reflTransGen_woodDigraph h10)
    exact absurd hle (by decide)

private lemma antipodePathExp_single {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    antipodePathExp n i j hi hij (Composition.single i hi) = edgeExp n i j hi hij := by
  apply truncMonomial_injective n
  rw [truncMonomial_antipodePathExp, truncMonomial_edgeExp, ← antipodePathMonomial_def,
    antipodePathMonomial_eq_prod]
  have hlen : (Composition.single i hi).length = 1 := Composition.single_length hi
  let z : Fin (Composition.single i hi).length := ⟨0, by omega⟩
  rw [Finset.prod_eq_single z]
  · rw [Composition.single_blocksFun hi z]; simp [z]
  · exact fun k _ hne ↦ (hne (Fin.ext (by have := k.isLt; dsimp [z]; omega))).elim
  · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim

/-- For every $\xi_i^{2^j} \in \mathcal{A}_*(1)$ ($1 \le i$, $i + j \le 2$), the single-edge
summand $\xi_i^{2^j}$ lies in the monomial support of $c(\xi_i^{2^j})$ and divides
$\xi_1^2 \xi_2$ in the ring $\mathcal{A}_*(1)$. -/
theorem exists_antipode_summand_dvd_counterexampleExp (i j : ℕ) (hi : 1 ≤ i)
    (hij : i + j ≤ 1 + 1) :
    ∃ m : TruncatedExp 1,
      truncCoordEquiv 1 (HopfAlgebra.antipode (ZMod 2) (xiTrunc 1 i ^ (2 ^ j))) m ≠ 0 ∧
        truncMonomial 1 m ∣ truncMonomial 1 counterexampleExp := by
  refine ⟨edgeExp 1 i j hi hij, ?_, ?_⟩
  · rw [truncCoordEquiv_antipode_xiTrunc_pow_two_pow_ne_zero_iff hi hij]
    exact ⟨Composition.single i hi, antipodePathExp_single hi hij⟩
  · rw [truncMonomial_dvd_iff]; intro a; rw [edgeExp_val hi hij a]
    fin_cases a
    · change (if (0 : ℕ) = i - 1 then 2 ^ j else 0) ≤ 2
      split_ifs with h0
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
      · omega
    · change (if (1 : ℕ) = i - 1 then 2 ^ j else 0) ≤ 1
      split_ifs with h1
      · have hj : j = 0 := by omega
        subst hj; decide
      · omega

/-- **Counterexample to the ring-divisibility converse in $\mathcal{A}_*(1)$**: for
$x = \xi_1^2 \xi_2 \in \mathcal{A}_*(1)$ (`counterexampleExp`), every antipode $c(\xi_i^{2^j})$
($1 \le i$, $i + j \le 2$) possesses a basis summand dividing $x$ in the ring $\mathcal{A}_*(1)$,
yet the Wood digraph $x^{\mathrm{dir}}$ is not unilateral. -/
theorem cor_hopf_ring_dvd_counterexample :
    truncMonomial 1 counterexampleExp = xiTrunc 1 1 ^ 2 * xiTrunc 1 2 ∧
      (∀ (i j : ℕ), 1 ≤ i → i + j ≤ 1 + 1 →
        ∃ m : TruncatedExp 1,
          truncCoordEquiv 1 (HopfAlgebra.antipode (ZMod 2) (xiTrunc 1 i ^ (2 ^ j))) m ≠ 0 ∧
            truncMonomial 1 m ∣ truncMonomial 1 counterexampleExp) ∧
      ¬ (woodDigraph counterexampleExp).IsUnilateral :=
  ⟨truncMonomial_counterexampleExp, exists_antipode_summand_dvd_counterexampleExp,
    not_isUnilateral_woodDigraph_counterexampleExp⟩

/-- Concrete non-degenerate witness for the directed-path coproduct and antipode formulas at
$\xi_2^2 \in \mathcal{A}_*(2)$: there is $1$ length-$2$ directed path $2 \to 4 \to 8$ and $2$
total directed paths ($2 \to 8$ and $2 \to 4 \to 8$) from $2^1$ to $2^3$, yielding
$\Delta(\xi_2^2) = \xi_2^2 \otimes 1 + 1 \otimes \xi_2^2 + \xi_1^4 \otimes \xi_1^2$ and
$c(\xi_2^2) = \xi_2^2 + \xi_1^6$. -/
theorem thm_hopf_witness_xi2_sq :
    Fintype.card (LengthTwoDirectedPaths 2 2 1 (by decide) (by decide)) = 1 ∧
      Fintype.card (DirectedPathsBetween 2 2 1 (by decide) (by decide)) = 2 ∧
      Coalgebra.comul (R := ZMod 2) (xiTrunc 2 2 ^ (2 ^ 1)) =
        (xiTrunc 2 2 ^ 2) ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] (xiTrunc 2 2 ^ 2) +
          (xiTrunc 2 1 ^ 4) ⊗ₜ[ZMod 2] (xiTrunc 2 1 ^ 2) ∧
      HopfAlgebra.antipode (ZMod 2) (xiTrunc 2 2 ^ (2 ^ 1)) =
        xiTrunc 2 2 ^ 2 + xiTrunc 2 1 ^ 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_lengthTwoDirectedPaths]
  · rw [card_directedPathsBetween]; decide
  · rw [comul_xiTrunc_pow_two_pow_eq_sum_lengthTwoPaths (by decide) (by decide),
      truncMonomial_edgeExp, ← Equiv.sum_comp (lengthTwoPathEquivIcc 2 2 1 (by decide) (by decide))]
    simp only [secondEdgeMonomial_lengthTwoPathEquivIcc, firstEdgeMonomial_lengthTwoPathEquivIcc]
    let k₀ : {k : ℕ // k ∈ Finset.Icc 1 (2 - 1)} := ⟨1, by decide⟩
    rw [Finset.sum_eq_single k₀]
    · rfl
    · intro k _ hk
      have hmem := Finset.mem_Icc.mp k.prop
      exact (hk (Subtype.ext (by dsimp [k₀]; omega))).elim
    · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
  · rw [antipode_xiTrunc_pow_two_pow_eq_sum_directedPaths (by decide) (by decide),
      ← Equiv.sum_comp (compositionEquivDirectedPath 2 2 1 (by decide) (by decide))]
    simp only [directedPathExp_compositionEquivDirectedPath, truncMonomial_antipodePathExp,
      ← antipodePathMonomial_def, antipodePathMonomial_eq_prod]
    let π₁ : Composition 2 := Composition.single 2 (by decide)
    let π₂ : Composition 2 := Composition.ones 2
    have hne : π₁ ≠ π₂ := fun h ↦ by
      have := congrArg Composition.length h
      simp [π₁, π₂] at this
    have huniv : (Finset.univ : Finset (Composition 2)) = {π₁, π₂} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_pair hne, Finset.card_univ, composition_card]
      decide
    rw [huniv, Finset.sum_pair hne]
    have h1 : (∏ k : Fin π₁.length, xiTrunc 2 (π₁.blocksFun k) ^ (2 ^ (π₁.sizeUpTo k.val + 1))) =
        xiTrunc 2 2 ^ 2 := by
      have hlen : π₁.length = 1 := Composition.single_length (by decide)
      let z : Fin π₁.length := ⟨0, by omega⟩
      rw [Finset.prod_eq_single z]
      · rw [Composition.single_blocksFun (by decide) z]; simp [π₁, z]
      · exact fun k _ hk ↦ (hk (Fin.ext (by have := k.isLt; dsimp [z]; omega))).elim
      · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
    have h2 : (∏ k : Fin π₂.length, xiTrunc 2 (π₂.blocksFun k) ^ (2 ^ (π₂.sizeUpTo k.val + 1))) =
        xiTrunc 2 1 ^ 6 := by
      have hlen : π₂.length = 2 := Composition.ones_length 2
      let i0 : Fin π₂.length := ⟨0, by omega⟩
      let i1 : Fin π₂.length := ⟨1, by omega⟩
      have hi_ne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; contradiction
      have hfin : (Finset.univ : Finset (Fin π₂.length)) = {i0, i1} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hi_ne, Finset.card_fin, hlen]
      rw [hfin, Finset.prod_pair hi_ne]
      simp only [π₂, Composition.ones_blocksFun, Composition.ones_sizeUpTo, i0, i1]
      norm_num
      ring
    rw [h1, h2]

end Papers.arxiv_2106_03729
