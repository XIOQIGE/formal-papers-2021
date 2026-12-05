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

import Mathlib.Data.Nat.Bitwise

/-!
# Adjacency-Matrix Connectedness, Unilaterality, and Tree Criteria for Wood's Graphs

Given a Milnor basis monomial $x = \xi_1^{r_1} \xi_2^{r_2} \cdots \xi_{n+1}^{r_{n+1}}$ in the
truncated mod-$2$ dual Steenrod algebra quotient $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$, D. M.
Larson characterizes when Wood's simple graph `woodGraph r` is connected or a tree and when
Yearwood's directed graph `woodDigraph r` is unilaterally connected purely in terms of the binary
dyadic expansion coefficients $a_{p, q}$ (`dyadicCoeff r p q`) of the exponents $r_i$.

This module establishes:
1. **Finite ordered adjacency-matrix criteria for graphs, digraphs, and trees**:
   `Papers.«arxiv-2106.03729».connected_fin_iff_sum_adjMatrix_pow_pos` and
   `Papers.«arxiv-2106.03729».connected_iff_sum_submatrix_adjMatrix_pow_pos` characterizing
   connectivity via positivity of $\sum_{t=1}^{m-1} A_G^t$ above the diagonal;
   `Papers.«arxiv-2106.03729».isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos` characterizing
   unilateral connectivity of an enumerated finite digraph; and
   `Papers.«arxiv-2106.03729».isTree_iff_card_edgeFinset` characterizing finite trees among
   connected graphs by `#G.edgeFinset = Fintype.card V - 1`.
2. **Ordered $(n + 2) \times (n + 2)$ Wood adjacency matrices and dyadic entry formulas**:
   `woodAdjMatrix` ($A_x$) and `woodDirAdjMatrix` ($A_{x^{\mathrm{dir}}}$) indexed by
   `Fin (n + 2)` along $j \mapsto 2^j$, their symmetry, zero-diagonal, strict upper-triangularity,
   and matrix-power transport identities, the superdiagonal dyadic entry formulas
   `woodAdjMatrix_apply_of_lt` and `woodDirAdjMatrix_apply_of_lt`, and the single-edge discrepancy
   witnesses `lem_entry_literal_discrepancy` and `eqns_conn_uni_literal_discrepancy` on
   $\xi_1 \in \mathcal{A}_*(0)$.
3. **Tuple-sum walk counts and combinatorial connectedness / unilaterality criteria**:
   `connTuples` ($T$) and `connNumber` ($C(p, q)$) with the matrix-power expansion
   `woodAdjMatrix_pow_apply_eq_sum_connTuples` and `connected_woodGraph_iff`;
   `uniTuples` ($T'$) and `uniNumber` ($U(p, q)$) with the strictly increasing tuple expansion
   `woodDirAdjMatrix_pow_apply_eq_sum_uniTuples` and `isUnilateral_woodDigraph_iff`.
4. **Tree characterizations in $\mathcal{A}_*(n)$**:
   Yearwood's digit-sum criterion `isTree_woodGraph_of_connected_iff` for connected Wood graphs and
   Larson's unconditional characterization `isTree_woodGraph_iff`.
5. **Concrete examples and truncation-level dependence**:
   explicit $C(p, q)$ and $U(p, q)$ evaluations, connectivity, unilaterality, and tree/non-tree
   verifications for $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`),
   $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`), the lifted family
   $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(n)$ for all $n \ge 4$ (`exMult2bLift`), and the star tree
   $\xi_1 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exTree2`).

## Main declarations

- `Papers.«arxiv-2106.03729».connected_fin_iff_sum_adjMatrix_pow_pos`,
  `Papers.«arxiv-2106.03729».connected_iff_sum_submatrix_adjMatrix_pow_pos`,
  `Papers.«arxiv-2106.03729».isTree_iff_card_edgeFinset`
- `Papers.«arxiv-2106.03729».isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos`
- `Papers.«arxiv-2106.03729».woodAdjMatrix`,
  `Papers.«arxiv-2106.03729».woodDirAdjMatrix`,
  `Papers.«arxiv-2106.03729».woodAdjMatrix_apply_of_lt`,
  `Papers.«arxiv-2106.03729».woodDirAdjMatrix_apply_of_lt`,
  `Papers.«arxiv-2106.03729».lem_entry_literal_discrepancy`,
  `Papers.«arxiv-2106.03729».eqns_conn_uni_literal_discrepancy`
- `Papers.«arxiv-2106.03729».connTuples`,
  `Papers.«arxiv-2106.03729».connNumber`,
  `Papers.«arxiv-2106.03729».woodAdjMatrix_pow_apply_eq_sum_connTuples`,
  `Papers.«arxiv-2106.03729».connNumber_eq_sum_woodAdjMatrix_pow`,
  `Papers.«arxiv-2106.03729».connected_woodGraph_iff`
- `Papers.«arxiv-2106.03729».uniTuples`,
  `Papers.«arxiv-2106.03729».uniNumber`,
  `Papers.«arxiv-2106.03729».woodDirAdjMatrix_pow_apply_eq_sum_uniTuples`,
  `Papers.«arxiv-2106.03729».uniNumber_eq_sum_woodDirAdjMatrix_pow`,
  `Papers.«arxiv-2106.03729».isUnilateral_woodDigraph_iff`
- `Papers.«arxiv-2106.03729».isTree_woodGraph_of_connected_iff`,
  `Papers.«arxiv-2106.03729».isTree_woodGraph_iff`
- `Papers.«arxiv-2106.03729».connNumber_exMult2a`,
  `Papers.«arxiv-2106.03729».uniNumber_exMult2a_zero_one`,
  `Papers.«arxiv-2106.03729».connected_woodGraph_exMult2a`,
  `Papers.«arxiv-2106.03729».not_isUnilateral_woodDigraph_exMult2a`,
  `Papers.«arxiv-2106.03729».not_isTree_woodGraph_exMult2a`,
  `Papers.«arxiv-2106.03729».connNumber_exMult2b`,
  `Papers.«arxiv-2106.03729».uniNumber_exMult2b`,
  `Papers.«arxiv-2106.03729».connected_woodGraph_exMult2b`,
  `Papers.«arxiv-2106.03729».isUnilateral_woodDigraph_exMult2b`,
  `Papers.«arxiv-2106.03729».exMult2bLift`,
  `Papers.«arxiv-2106.03729».not_connected_and_not_isUnilateral_exMult2bLift`,
  `Papers.«arxiv-2106.03729».exTree2`,
  `Papers.«arxiv-2106.03729».isTree_woodGraph_exTree2`

## Source correspondence

- `main.tex` (`arXiv:2106.03729v1`, Section 1, Subsection 2.1,
  Section 3, Subsection 4.1, and Subsection 4.3):
  - `\label{Subsec:GraphDefns}` (ordered adjacency matrices): `woodAdjMatrix`, `woodDirAdjMatrix`,
    `isSymm_woodAdjMatrix`, `woodAdjMatrix_diag`, `woodDirAdjMatrix_apply_eq_zero_of_le`,
    `woodAdjMatrix_eq_woodDirAdjMatrix_add_transpose`.
  - `\label{Prop:Conn}`: `Papers.«arxiv-2106.03729».connected_fin_iff_sum_adjMatrix_pow_pos`,
    `Papers.«arxiv-2106.03729».connected_iff_sum_submatrix_adjMatrix_pow_pos`.
  - `\label{Lem:Entry}`: `woodAdjMatrix_apply_of_lt`, `woodDirAdjMatrix_apply_of_lt`,
    `woodAdjMatrix_apply_eq_testBit_of_lt`, `woodDirAdjMatrix_apply_eq_testBit_of_lt`,
    `lem_entry_literal_discrepancy`.
  - `\label{Thm:Main}`, `\label{Eqn:Conn}`: `connTuples`, `connNumber`,
    `woodAdjMatrix_pow_apply_eq_sum_connTuples`, `connNumber_eq_sum_woodAdjMatrix_pow`,
    `connected_woodGraph_iff`, `eqns_conn_uni_literal_discrepancy`.
  - `\label{Prop:Dir}`:
    `Papers.«arxiv-2106.03729».isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos`.
  - `\label{Thm:Dir}`, `\label{Eqn:Uni}`: `uniTuples`, `uniNumber`,
    `woodDirAdjMatrix_pow_apply_eq_sum_uniTuples`, `uniNumber_eq_sum_woodDirAdjMatrix_pow`,
    `isUnilateral_woodDigraph_iff`, `eqns_conn_uni_literal_discrepancy`.
  - `\label{Eqn:MatrixOne}`, `\label{Eqn:MatrixTwo}`: `connNumber_exMult2a`,
    `uniNumber_exMult2a_zero_one`, `connected_woodGraph_exMult2a`,
    `not_isUnilateral_woodDigraph_exMult2a`.
  - `\label{Eqn:MatrixThree}`, `\label{Eqn:MatrixFour}`, and lines 1045–1052:
    `connNumber_exMult2b`, `uniNumber_exMult2b`, `connected_woodGraph_exMult2b`,
    `isUnilateral_woodDigraph_exMult2b`, `exMult2bLift`, `truncMonomial_exMult2bLift`,
    `not_connected_and_not_isUnilateral_exMult2bLift`.
  - `\label{Prop:Tree}`: `Papers.«arxiv-2106.03729».isTree_iff_card_edgeFinset`.
  - `\label{Prop:Yearwood}`: `isTree_woodGraph_of_connected_iff`.
  - `\label{Thm:Trees}` and Subsection 4.3 lines 1325–1365: `isTree_woodGraph_iff`, `exTree2`,
    `truncMonomial_exTree2`, `connNumber_and_digits_exTree2`, `isTree_woodGraph_exTree2`,
    `digits_two_sum_exMult2a`, `not_isTree_woodGraph_exMult2a`.

## Formalization notes

- Statement discrepancy in `\label{Lem:Entry}`, `\label{Eqn:Conn}`, and `\label{Eqn:Uni}`: for
  $0 \le p < q \le n + 1$, `\label{Lem:Entry}` states that the $(p, q)$-entry of $A_x$ is $a_{p, q}$
  described as "the coefficient on $2^q$ in the dyadic expansion of $r_{p - q}$, as in
  `\label{Eqn:Dyadic}`", and `\label{Eqn:Conn}` and `\label{Eqn:Uni}` write
  $a_{\min(p_{k-1}, p_k), \max(p_{k-1}, p_k)}$ and $a_{p_{k-1}, p_k}$. Under `\label{Eqn:Dyadic}`
  ($r_i = \sum_{m=0}^{n+1-i} a_{n+1-m, n+1-i-m} 2^{n+1-i-m}$, which places the larger index first),
  $p < q$ makes $p - q < 0$, while Wood's construction joins $2^p$ and $2^q$ iff the coefficient of
  $2^p$ in $r_{q - p}$ equals $1$, i.e., $a_{q, p}$ (`dyadicCoeff r q.val p.val`). As verified on
  $x = \xi_1 \in \mathcal{A}_*(0)$ ($n = 0, r_1 = 1, p = 0, q = 1$) in
  `lem_entry_literal_discrepancy` and `eqns_conn_uni_literal_discrepancy`, $(A_x)_{0, 1} = 1$
  (and `woodGraph` is connected and `woodDigraph` is unilateral), whereas bit $q = 1$ of
  $r_1 = 1$ is $0$, `dyadicCoeff r (min 0 1) (max 0 1) = 0`, and both literal printed sums in
  `\label{Eqn:Conn}` and `\label{Eqn:Uni}` vanish. Consistently with `dyadicCoeff`
  ($a_{\mathrm{high}, \mathrm{low}}$), `woodAdjMatrix_apply_of_lt`, `woodDirAdjMatrix_apply_of_lt`,
  `connNumber`, and `uniNumber` order subscripts as `(q, p)`, `(max ..., min ...)`, and
  `(p_k, p_{k-1})`, reproducing all numerical tables in
  `\label{Eqn:MatrixOne}`–`\label{Eqn:MatrixFour}`.
- Minor typographical note in `\label{Thm:Dir}` (line 248) and Subsection 3.2 (line 954): the
  elements $(p_0, p_1, \dots, p_t) \in \{0, \dots, n + 1\}^{t+1}$ of $T'$ are referred to in prose
  as "$(k + 1)$-tuples" rather than "$(t + 1)$-tuples"; `uniTuples n t p q` uses length $t + 1$.
-/

public section

namespace Papers.arxiv_2106_03729

open PaperLib.AlgebraicTopology.SteenrodHomology
open Finset
open scoped Matrix

/-! ### 1. Finite Adjacency-Matrix and Edge-Count Criteria for Graphs and Digraphs -/

/-- A simple graph $G$ on `Fin m` ($m \ge 1$) is connected if and only if for all $0 \le p < q < m$,
the $(p, q)$-entry of $\sum_{t=1}^{m-1} A_G^t$ is positive. -/
theorem connected_fin_iff_sum_adjMatrix_pow_pos {m : ℕ} [NeZero m] {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] :
    G.Connected ↔
      ∀ p q : Fin m, p < q →
        0 < (∑ t ∈ Finset.Icc 1 (m - 1), G.adjMatrix ℕ ^ t) p q := by
  constructor
  · intro hconn p q hpq
    obtain ⟨w, hw⟩ := hconn.exists_isPath p q
    have hlen_pos : 1 ≤ w.length := by
      cases w with
      | nil => exact (hpq.ne rfl).elim
      | cons _ _ => exact Nat.succ_pos _
    have hlen_lt : w.length < m := by simpa [Fintype.card_fin] using hw.length_lt
    have ht_mem : w.length ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hlen_pos, by omega⟩
    have hcard_pos : 0 < (G.adjMatrix ℕ ^ w.length) p q := by
      rw [G.adjMatrix_pow_apply_eq_card_walk w.length p q, Nat.cast_id]
      exact Fintype.card_pos_iff.mpr ⟨⟨w, rfl⟩⟩
    rw [Matrix.sum_apply]
    exact lt_of_lt_of_le hcard_pos
      (Finset.single_le_sum (f := fun t ↦ (G.adjMatrix ℕ ^ t) p q) (fun _ _ ↦ Nat.zero_le _) ht_mem)
  · intro hpos
    have hreach : ∀ {p q : Fin m}, p < q → G.Reachable p q := by
      intro p q hpq
      have hsum := hpos p q hpq
      rw [Matrix.sum_apply, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff] at hsum
      push Not at hsum
      obtain ⟨t, -, ht⟩ := hsum
      have hcard : 0 < Fintype.card {w : G.Walk p q | w.length = t} := by
        have hpos_t := Nat.pos_of_ne_zero ht
        rwa [G.adjMatrix_pow_apply_eq_card_walk t p q, Nat.cast_id] at hpos_t
      obtain ⟨⟨w, -⟩⟩ := Fintype.card_pos_iff.mp hcard
      exact w.reachable
    refine ⟨fun p q ↦ ?_⟩
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hreach hpq
    · exact .rfl
    · exact (hreach hqp).symm

/-- A finite simple graph $G$ with ordered vertex enumeration $v : \mathrm{Fin}(m) \simeq V$
($m \ge 1$) is connected if and only if for all $0 \le p < q < m$, the $(p, q)$-entry of
$\sum_{t=1}^{m-1} A_G^t$ (with $A_G$ indexed via $v$) is positive. -/
theorem connected_iff_sum_submatrix_adjMatrix_pow_pos {V : Type*} {m : ℕ} [NeZero m]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : Fin m ≃ V) :
    G.Connected ↔
      ∀ p q : Fin m, p < q →
        0 < (∑ t ∈ Finset.Icc 1 (m - 1), (G.adjMatrix ℕ).submatrix v v ^ t) p q := by
  classical
  let φ : G.comap v ≃g G := { toEquiv := v, map_rel_iff' := .rfl }
  have hadj : (G.adjMatrix ℕ).submatrix v v = (G.comap v).adjMatrix ℕ := by
    ext p q
    by_cases h : G.Adj (v p) (v q) <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [← φ.connected_iff, connected_fin_iff_sum_adjMatrix_pow_pos, hadj]

/-- A connected finite simple graph $G$ is a tree if and only if its number of edges equals
$|V| - 1$. -/
theorem isTree_iff_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    G.IsTree ↔ #G.edgeFinset = Fintype.card V - 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  rw [G.isTree_iff_connected_and_card, and_iff_right hconn, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← G.edgeFinset_card]
  omega

/-- A finite digraph $D$ with ordered vertex enumeration $v : \mathrm{Fin}(m) \simeq V$ is
unilaterally connected if and only if for all distinct $p \neq q$ in $\mathrm{Fin}(m)$, either the
$(p, q)$-entry or the $(q, p)$-entry of $\sum_{t=1}^{m-1} A_D^t$ (indexed via $v$) is positive. -/
theorem isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos {V : Type*} {m : ℕ} {D : Digraph V}
    (v : Fin m ≃ V) :
    D.IsUnilateral ↔
      ∀ p q : Fin m, p ≠ q →
        0 < (∑ t ∈ Finset.Icc 1 (m - 1), (D.adjMatrix ℕ).submatrix v v ^ t) p q ∨
          0 < (∑ t ∈ Finset.Icc 1 (m - 1), (D.adjMatrix ℕ).submatrix v v ^ t) q p := by
  have hadj : (D.mapEquiv v.symm).adjMatrix ℕ = (D.adjMatrix ℕ).submatrix v v := by
    classical
    ext p q
    simp
  rw [← Digraph.isUnilateral_mapEquiv_iff (e := v.symm),
    Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos, hadj]

/-! ### 2. Ordered $(n + 2) \times (n + 2)$ Wood Adjacency Matrices and Dyadic Entries -/

private lemma matrix_submatrix_equiv_pow {W V R : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] [Semiring R] (A : Matrix V V R) (e : W ≃ V) (t : ℕ) :
    A.submatrix e e ^ t = (A ^ t).submatrix e e := by
  induction t with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ t ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]

private lemma coe_woodVertOrderIso_toEquiv (n : ℕ) :
    ⇑(woodVertOrderIso n).toEquiv = woodVert n :=
  funext (woodVertOrderIso_apply n)

/-- The $(n + 2) \times (n + 2)$ natural-number adjacency matrix $A_x$ of `woodGraph r` with
respect to the ordered power-of-two vertex enumeration $j \mapsto 2^j$ (`woodVert n`). -/
noncomputable def woodAdjMatrix {n : ℕ} (r : TruncatedExp n) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  ((woodGraph r).adjMatrix ℕ).submatrix (woodVert n) (woodVert n)

lemma woodAdjMatrix_def {n : ℕ} (r : TruncatedExp n) :
    woodAdjMatrix r = ((woodGraph r).adjMatrix ℕ).submatrix (woodVert n) (woodVert n) := by rfl

section WoodAdjMatrixAPI
variable {n : ℕ}

/-- If-then-else adjacency evaluation of `woodAdjMatrix r`. -/
theorem woodAdjMatrix_apply_eq_ite (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodAdjMatrix r p q = if (woodGraph r).Adj (woodVert n p) (woodVert n q) then 1 else 0 := by
  rw [woodAdjMatrix_def, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]

@[simp, grind =] theorem woodAdjMatrix_apply (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodAdjMatrix r p q = dyadicCoeff r (max p.val q.val) (min p.val q.val) := by
  rw [woodAdjMatrix_apply_eq_ite]
  by_cases hadj : (woodGraph r).Adj (woodVert n p) (woodVert n q)
  · rw [ite_eq_left hadj]
    exact ((woodGraph_adj_woodVert r p q).mp hadj).2.symm
  · rw [ite_eq_right hadj]
    rcases eq_or_ne p q with rfl | hne
    · simp [dyadicCoeff_eq_zero_of_le]
    · rcases dyadicCoeff_zero_or_one r (max p.val q.val) (min p.val q.val) with h0 | h1
      · exact h0.symm
      · exact (hadj ((woodGraph_adj_woodVert r p q).mpr ⟨hne, h1⟩)).elim

@[simp] theorem transpose_woodAdjMatrix (r : TruncatedExp n) :
    (woodAdjMatrix r)ᵀ = woodAdjMatrix r := by ext p q; simp [max_comm, min_comm]
/-- `woodAdjMatrix r` is symmetric. -/
theorem isSymm_woodAdjMatrix (r : TruncatedExp n) : (woodAdjMatrix r).IsSymm :=
  transpose_woodAdjMatrix r
/-- `woodAdjMatrix r` has zeros along its main diagonal. -/
theorem woodAdjMatrix_diag (r : TruncatedExp n) : (woodAdjMatrix r).diag = 0 := by
  ext p; simp [dyadicCoeff_eq_zero_of_le]
/-- Diagonal entries of `woodAdjMatrix r` vanish. -/
theorem woodAdjMatrix_apply_self (r : TruncatedExp n) (p : Fin (n + 2)) :
    woodAdjMatrix r p p = 0 := by simp [dyadicCoeff_eq_zero_of_le]
/-- Powers of `woodAdjMatrix r` agree with reindexed powers of `(woodGraph r).adjMatrix ℕ` via
`(woodVertOrderIso n).toEquiv`. -/
theorem woodAdjMatrix_pow_eq_submatrix (r : TruncatedExp n) (t : ℕ) :
    woodAdjMatrix r ^ t = ((woodGraph r).adjMatrix ℕ ^ t).submatrix (woodVert n) (woodVert n) := by
  rw [woodAdjMatrix_def, ← coe_woodVertOrderIso_toEquiv n, matrix_submatrix_equiv_pow]
/-- Entrywise power identity relating `woodAdjMatrix r ^ t` to `(woodGraph r).adjMatrix ℕ ^ t`. -/
theorem woodAdjMatrix_pow_apply (r : TruncatedExp n) (t : ℕ) (p q : Fin (n + 2)) :
    (woodAdjMatrix r ^ t) p q =
      ((woodGraph r).adjMatrix ℕ ^ t) (woodVert n p) (woodVert n q) := by
  rw [woodAdjMatrix_pow_eq_submatrix, Matrix.submatrix_apply]

end WoodAdjMatrixAPI

/-- The $(n + 2) \times (n + 2)$ natural-number adjacency matrix $A_{x^{\mathrm{dir}}}$ of
`woodDigraph r` with respect to the ordered vertex enumeration $j \mapsto 2^j$ (`woodVert n`). -/
noncomputable def woodDirAdjMatrix {n : ℕ} (r : TruncatedExp n) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  ((woodDigraph r).adjMatrix ℕ).submatrix (woodVert n) (woodVert n)

lemma woodDirAdjMatrix_def {n : ℕ} (r : TruncatedExp n) :
    woodDirAdjMatrix r = ((woodDigraph r).adjMatrix ℕ).submatrix (woodVert n) (woodVert n) := by
  rfl

section WoodDirAdjMatrixAPI
variable {n : ℕ}

/-- If-then-else directed adjacency evaluation of `woodDirAdjMatrix r`. -/
theorem woodDirAdjMatrix_apply_eq_ite (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodDirAdjMatrix r p q =
      if (woodDigraph r).Adj (woodVert n p) (woodVert n q) then 1 else 0 := by
  rw [woodDirAdjMatrix_def, Matrix.submatrix_apply, Digraph.adjMatrix_apply]

@[simp, grind =] theorem woodDirAdjMatrix_apply (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodDirAdjMatrix r p q = if p < q then dyadicCoeff r q.val p.val else 0 := by
  rw [woodDirAdjMatrix_apply_eq_ite]
  by_cases hadj : (woodDigraph r).Adj (woodVert n p) (woodVert n q)
  · obtain ⟨hpq, hc⟩ := (woodDigraph_adj_woodVert r p q).mp hadj
    rw [ite_eq_left hadj, ite_eq_left hpq, hc]
  · rw [ite_eq_right hadj]
    by_cases hpq : p < q
    · rw [ite_eq_left hpq]
      rcases dyadicCoeff_zero_or_one r q.val p.val with h0 | h1
      · exact h0.symm
      · exact (hadj ((woodDigraph_adj_woodVert r p q).mpr ⟨hpq, h1⟩)).elim
    · rw [ite_eq_right hpq]

/-- Every entry `(p, q)` of `woodDirAdjMatrix r` equals `dyadicCoeff r q.val p.val` (since
`dyadicCoeff r q.val p.val = 0` whenever `q ≤ p`). -/
theorem woodDirAdjMatrix_eq_dyadicCoeff (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodDirAdjMatrix r p q = dyadicCoeff r q.val p.val := by
  rw [woodDirAdjMatrix_apply]
  split_ifs with hpq
  · rfl
  · exact (dyadicCoeff_eq_zero_of_le (not_lt.mp hpq)).symm

/-- `woodDirAdjMatrix r` is strictly upper triangular: `(woodDirAdjMatrix r) p q = 0` for all
`q ≤ p`. -/
theorem woodDirAdjMatrix_apply_eq_zero_of_le (r : TruncatedExp n) {p q : Fin (n + 2)}
    (hpq : q ≤ p) : woodDirAdjMatrix r p q = 0 := by
  simp [not_lt_of_ge hpq]

/-- `woodDirAdjMatrix r` agrees with `woodAdjMatrix r` strictly above the main diagonal and
vanishes on and below it. -/
theorem woodDirAdjMatrix_eq_ite_woodAdjMatrix (r : TruncatedExp n) (p q : Fin (n + 2)) :
    woodDirAdjMatrix r p q = if p < q then woodAdjMatrix r p q else 0 := by
  rw [woodDirAdjMatrix_apply]
  split_ifs with hpq
  · have hle : p.val ≤ q.val := hpq.le
    rw [woodAdjMatrix_apply, max_eq_right hle, min_eq_left hle]
  · rfl

/-- Above the main diagonal (`p < q`), `woodDirAdjMatrix r` and `woodAdjMatrix r` coincide. -/
theorem woodDirAdjMatrix_apply_eq_woodAdjMatrix_of_lt (r : TruncatedExp n) {p q : Fin (n + 2)}
    (hpq : p < q) : woodDirAdjMatrix r p q = woodAdjMatrix r p q := by
  rw [woodDirAdjMatrix_eq_ite_woodAdjMatrix, ite_eq_left hpq]

/-- The undirected adjacency matrix `woodAdjMatrix r` decomposes as the sum of `woodDirAdjMatrix r`
and its transpose. -/
theorem woodAdjMatrix_eq_woodDirAdjMatrix_add_transpose (r : TruncatedExp n) :
    woodAdjMatrix r = woodDirAdjMatrix r + (woodDirAdjMatrix r)ᵀ := by
  ext p q
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · rw [Matrix.add_apply, Matrix.transpose_apply,
      woodDirAdjMatrix_apply_eq_woodAdjMatrix_of_lt r hpq,
      woodDirAdjMatrix_apply_eq_zero_of_le r hpq.le, add_zero]
  · simp [dyadicCoeff_eq_zero_of_le]
  · have hsymm : woodAdjMatrix r p q = woodAdjMatrix r q p := by
      simpa using congrFun (congrFun (transpose_woodAdjMatrix r) q) p
    rw [Matrix.add_apply, Matrix.transpose_apply,
      woodDirAdjMatrix_apply_eq_zero_of_le r hqp.le, zero_add,
      woodDirAdjMatrix_apply_eq_woodAdjMatrix_of_lt r hqp, hsymm]

/-- Powers of `woodDirAdjMatrix r` agree with reindexed powers of `(woodDigraph r).adjMatrix ℕ`
via `(woodVertOrderIso n).toEquiv`. -/
theorem woodDirAdjMatrix_pow_eq_submatrix (r : TruncatedExp n) (t : ℕ) :
    woodDirAdjMatrix r ^ t =
      ((woodDigraph r).adjMatrix ℕ ^ t).submatrix (woodVert n) (woodVert n) := by
  rw [woodDirAdjMatrix_def, ← coe_woodVertOrderIso_toEquiv n, matrix_submatrix_equiv_pow]

/-- Entrywise power identity relating `woodDirAdjMatrix r ^ t` to
`(woodDigraph r).adjMatrix ℕ ^ t`. -/
theorem woodDirAdjMatrix_pow_apply (r : TruncatedExp n) (t : ℕ) (p q : Fin (n + 2)) :
    (woodDirAdjMatrix r ^ t) p q =
      ((woodDigraph r).adjMatrix ℕ ^ t) (woodVert n p) (woodVert n q) := by
  rw [woodDirAdjMatrix_pow_eq_submatrix, Matrix.submatrix_apply]

/-- Positive powers of `woodDirAdjMatrix r` remain strictly upper triangular. -/
theorem woodDirAdjMatrix_pow_apply_eq_zero_of_le (r : TruncatedExp n) {t : ℕ} (ht : 1 ≤ t)
    {p q : Fin (n + 2)} (hpq : q ≤ p) :
    (woodDirAdjMatrix r ^ t) p q = 0 := by
  rw [woodDirAdjMatrix_pow_apply]
  exact Digraph.adjMatrix_pow_apply_eq_zero_of_le
    (fun _ _ hadj ↦ woodDigraph_adj_imp_lt hadj) ht (woodVert_le_woodVert_iff.mpr hpq)

/-- **Dyadic superdiagonal entry formula for $A_x$**: for $0 \le p < q \le n + 1$, the
$(p, q)$-entry of `woodAdjMatrix r` equals `dyadicCoeff r q.val p.val` (the coefficient on $2^p$ in
the dyadic expansion of $r_{q - p}$). -/
theorem woodAdjMatrix_apply_of_lt (r : TruncatedExp n) {p q : Fin (n + 2)} (hpq : p < q) :
    woodAdjMatrix r p q = dyadicCoeff r q.val p.val := by
  have hle : p.val ≤ q.val := hpq.le
  rw [woodAdjMatrix_apply, max_eq_right hle, min_eq_left hle]

/-- **Dyadic superdiagonal entry formula for $A_{x^{\mathrm{dir}}}$**: for $0 \le p < q \le n + 1$,
the $(p, q)$-entry of `woodDirAdjMatrix r` equals `dyadicCoeff r q.val p.val`. -/
theorem woodDirAdjMatrix_apply_of_lt (r : TruncatedExp n) {p q : Fin (n + 2)} (hpq : p < q) :
    woodDirAdjMatrix r p q = dyadicCoeff r q.val p.val := by
  rw [woodDirAdjMatrix_apply, ite_eq_left hpq]

/-- Explicit bit-test form of `woodAdjMatrix_apply_of_lt`: for $0 \le p < q \le n + 1$,
`woodAdjMatrix r p q` equals bit $p$ of $r_{q - p}$ converted to `ℕ`. -/
theorem woodAdjMatrix_apply_eq_testBit_of_lt (r : TruncatedExp n) {p q : Fin (n + 2)}
    (hpq : p < q) :
    woodAdjMatrix r p q = ((r ⟨q.val - p.val - 1, by omega⟩).val.testBit p.val).toNat := by
  rw [woodAdjMatrix_apply_of_lt r hpq, dyadicCoeff_of_lt hpq (Nat.le_of_lt_succ q.isLt)]

/-- Explicit bit-test form of `woodDirAdjMatrix_apply_of_lt`: for $0 \le p < q \le n + 1$,
`woodDirAdjMatrix r p q` equals bit $p$ of $r_{q - p}$ converted to `ℕ`. -/
theorem woodDirAdjMatrix_apply_eq_testBit_of_lt (r : TruncatedExp n) {p q : Fin (n + 2)}
    (hpq : p < q) :
    woodDirAdjMatrix r p q = ((r ⟨q.val - p.val - 1, by omega⟩).val.testBit p.val).toNat := by
  rw [woodDirAdjMatrix_apply_of_lt r hpq, dyadicCoeff_of_lt hpq (Nat.le_of_lt_succ q.isLt)]

end WoodDirAdjMatrixAPI

/-- The finite set $T$ of $(t + 1)$-tuples $(p_0, p_1, \dots, p_t) \in \{0, \dots, n + 1\}^{t+1}$
with $p_0 = p$, $p_t = q$, and $p_{k-1} \neq p_k$ for all $1 \le k \le t$. -/
def connTuples (n t : ℕ) (p q : Fin (n + 2)) : Finset (Fin (t + 1) → Fin (n + 2)) :=
  Finset.univ.filter fun f : Fin (t + 1) → Fin (n + 2) ↦
    f 0 = p ∧ f (Fin.last t) = q ∧ ∀ k : Fin t, f k.castSucc ≠ f k.succ

lemma connTuples_def (n t : ℕ) (p q : Fin (n + 2)) :
    connTuples n t p q =
      Finset.univ.filter fun f : Fin (t + 1) → Fin (n + 2) ↦
        f 0 = p ∧ f (Fin.last t) = q ∧ ∀ k : Fin t, f k.castSucc ≠ f k.succ := by rfl

@[simp, grind =] theorem mem_connTuples_iff {n t : ℕ} {p q : Fin (n + 2)}
    {f : Fin (t + 1) → Fin (n + 2)} :
    f ∈ connTuples n t p q ↔
      f 0 = p ∧ f (Fin.last t) = q ∧ ∀ k : Fin t, f k.castSucc ≠ f k.succ := by
  simp [connTuples_def]

/-- The finite set $T'$ of strictly increasing $(t + 1)$-tuples
$(p_0, p_1, \dots, p_t) \in \{0, \dots, n + 1\}^{t+1}$ starting at $p_0 = p$ and ending at
$p_t = q$. -/
def uniTuples (n t : ℕ) (p q : Fin (n + 2)) : Finset (Fin (t + 1) → Fin (n + 2)) :=
  Finset.univ.filter fun f : Fin (t + 1) → Fin (n + 2) ↦
    f 0 = p ∧ f (Fin.last t) = q ∧ StrictMono f

lemma uniTuples_def (n t : ℕ) (p q : Fin (n + 2)) :
    uniTuples n t p q =
      Finset.univ.filter fun f : Fin (t + 1) → Fin (n + 2) ↦
        f 0 = p ∧ f (Fin.last t) = q ∧ StrictMono f := by rfl

@[simp, grind =] theorem mem_uniTuples_iff {n t : ℕ} {p q : Fin (n + 2)}
    {f : Fin (t + 1) → Fin (n + 2)} :
    f ∈ uniTuples n t p q ↔ f 0 = p ∧ f (Fin.last t) = q ∧ StrictMono f := by
  simp [uniTuples_def]

/-- Single-edge witness $x = \xi_1 \in \mathcal{A}_*(0)$ ($n = 0, r_1 = 1, p = 0, q = 1$)
illustrating the subscript ordering of `dyadicCoeff`:
1. Both `woodGraph` and `woodDigraph` of $\xi_1 \in \mathcal{A}_*(0)$ are connected / unilateral;
2. The $(0, 1)$-entry of `woodAdjMatrix` equals $1$;
3. The coefficient on $2^q = 2^1$ in the binary expansion of $r_{q - p} = r_1 = 1$ equals $0$;
4. `dyadicCoeff` evaluated with `(min 0 1, max 0 1)` equals $0$, whereas `(max 0 1, min 0 1)` yields
   $(A_x)_{0, 1} = 1$. -/
theorem lem_entry_literal_discrepancy :
    ((woodGraph (edgeExp 0 1 0 (by decide) (by decide))).Connected ∧
        (woodDigraph (edgeExp 0 1 0 (by decide) (by decide))).IsUnilateral) ∧
      woodAdjMatrix (edgeExp 0 1 0 (by decide) (by decide)) 0 1 = 1 ∧
      ((edgeExp 0 1 0 (by decide) (by decide) 0).val.testBit (1 : Fin 2).val).toNat = 0 ∧
      dyadicCoeff (edgeExp 0 1 0 (by decide) (by decide)) (min (0 : ℕ) 1) (max (0 : ℕ) 1) = 0 := by
  set r0 : TruncatedExp 0 := edgeExp 0 1 0 (by decide) (by decide)
  have hr0_val : (r0 0).val = 1 := by
    rw [exp_val_eq_sum_dyadicCoeff_range r0 0]
    simp [r0, dyadicCoeff_edgeExp]
  have huni : (woodDigraph r0).IsUnilateral := by
    refine Digraph.isUnilateral_iff.mpr fun u v hne ↦ ?_
    have hjk : woodVertIdx u ≠ woodVertIdx v := fun h ↦ hne (woodVertIdx_inj.mp h)
    rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
    generalize woodVertIdx u = j, woodVertIdx v = k at hjk ⊢
    have hadj01 : (woodDigraph r0).Adj (woodVert 0 0) (woodVert 0 1) :=
      (woodDigraph_edgeExp_adj (by decide) (by decide) _ _).mpr ⟨rfl, rfl⟩
    rcases (show (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) by revert j k hjk; decide) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (.single hadj01)
    · exact .inr (.single hadj01)
  have hconn : (woodGraph r0).Connected := by
    rw [← toSimpleGraphInclusive_woodDigraph r0]
    exact huni.connected
  refine ⟨⟨hconn, huni⟩, ?_, ?_, ?_⟩
  · rw [woodAdjMatrix_apply, dyadicCoeff_edgeExp]
    decide
  · rw [hr0_val]
    decide
  · exact dyadicCoeff_eq_zero_of_le (by decide)

/-- Single-edge witness $x = \xi_1 \in \mathcal{A}_*(0)$ ($n = 0, r_1 = 1, p = 0, q = 1$)
showing that `(woodGraph r0).Connected ∧ (woodDigraph r0).IsUnilateral`, while the literal printed
Equation (3) sum and literal printed Equation (4) sum both vanish. -/
theorem eqns_conn_uni_literal_discrepancy :
    ((woodGraph (edgeExp 0 1 0 (by decide) (by decide))).Connected ∧
        (woodDigraph (edgeExp 0 1 0 (by decide) (by decide))).IsUnilateral) ∧
      (∑ t ∈ Finset.Icc 1 (0 + 1), ∑ f ∈ connTuples 0 t 0 1,
        ∏ k : Fin t,
          dyadicCoeff (edgeExp 0 1 0 (by decide) (by decide))
            (min (f k.castSucc).val (f k.succ).val)
            (max (f k.castSucc).val (f k.succ).val)) = 0 ∧
      (∑ t ∈ Finset.Icc 1 (0 + 1), ∑ f ∈ uniTuples 0 t 0 1,
        ∏ k : Fin t,
          dyadicCoeff (edgeExp 0 1 0 (by decide) (by decide))
            (f k.castSucc).val (f k.succ).val) = 0 := by
  refine ⟨lem_entry_literal_discrepancy.1, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun f _ ↦ ?_
    have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin t)) ?_
    exact dyadicCoeff_eq_zero_of_le min_le_max
  · refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun f hf ↦ ?_
    have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmono : StrictMono f := (mem_uniTuples_iff.mp hf).2.2
    let k0 : Fin t := ⟨0, by omega⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k0)
      (dyadicCoeff_eq_zero_of_le (hmono k0.castSucc_lt_succ).le)

/-! ### 3. Tuple Walk Sums and Connectedness / Unilaterality Criteria -/

section StepTupleHelper

private def stepTuples (m t : ℕ) (R : Fin m → Fin m → Prop) [DecidableRel R] (p q : Fin m) :
    Finset (Fin (t + 1) → Fin m) :=
  Finset.univ.filter fun f : Fin (t + 1) → Fin m ↦
    f 0 = p ∧ f (Fin.last t) = q ∧ ∀ k : Fin t, R (f k.castSucc) (f k.succ)

private lemma mem_stepTuples_iff {m t : ℕ} {R : Fin m → Fin m → Prop} [DecidableRel R]
    {p q : Fin m} {f : Fin (t + 1) → Fin m} :
    f ∈ stepTuples m t R p q ↔
      f 0 = p ∧ f (Fin.last t) = q ∧ ∀ k : Fin t, R (f k.castSucc) (f k.succ) := by
  simp [stepTuples]

private lemma matrix_pow_apply_eq_sum_stepTuples {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ)
    (R : Fin m → Fin m → Prop) [DecidableRel R] (hzero : ∀ u v : Fin m, ¬ R u v → A u v = 0)
    (t : ℕ) (p q : Fin m) :
    (A ^ t) p q =
      ∑ f ∈ stepTuples m t R p q, ∏ k : Fin t, A (f k.castSucc) (f k.succ) := by
  induction t generalizing q with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rcases eq_or_ne p q with rfl | hne
    · have hsing : stepTuples m 0 R p p = {fun _ ↦ p} := by
        ext f
        simp only [mem_stepTuples_iff, Fin.last_zero, and_self, IsEmpty.forall_iff, and_true,
          Finset.mem_singleton]
        exact ⟨fun hf ↦ funext fun i ↦ (Fin.eq_zero i).symm ▸ hf, fun hf ↦ congrFun hf 0⟩
      rw [hsing, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, ite_eq_left rfl]
    · have hemp : stepTuples m 0 R p q = ∅ := by
        ext f
        simp only [mem_stepTuples_iff, Fin.last_zero, Finset.notMem_empty, iff_false, not_and]
        intro hf0 hfq _
        exact hne (hf0.symm.trans hfq)
      rw [hemp, Finset.sum_empty, ite_eq_right hne]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    let S : Finset (Fin m) := Finset.univ.filter fun w ↦ R w q
    have hsigma :
        (∑ w : Fin m, (A ^ t) p w * A w q) =
          ∑ s ∈ S.sigma (fun w ↦ stepTuples m t R p w),
            (∏ k : Fin t, A (s.2 k.castSucc) (s.2 k.succ)) * A s.1 q := by
      rw [Finset.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : R w q
      · rw [ite_eq_left hw, ih w, Finset.sum_mul]
      · rw [ite_eq_right hw, hzero w q hw, mul_zero]
    rw [hsigma]
    refine Finset.sum_bij (fun s _ ↦ Fin.snoc s.2 q) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
      (fun f hf ↦ ?_) (fun s hs ↦ ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_stepTuples_iff] at hs ⊢
      obtain ⟨hwq, hg0, hglast, hgstep⟩ := hs
      refine ⟨by simpa using hg0, by simp, fun k ↦ ?_⟩
      refine k.lastCases ?_ fun j ↦ ?_
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hglast]
        exact hwq
      · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hgstep j
    · simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_stepTuples_iff] at hs₁ hs₂
      have hg : s₁.2 = s₂.2 := by
        funext i
        have hi := congrFun heq i.castSucc
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
      exact Sigma.ext (hs₁.2.2.1.symm.trans (hg ▸ hs₂.2.2.1)) (heq_of_eq hg)
    · simp only [mem_stepTuples_iff] at hf
      obtain ⟨hf0, hflast, hfstep⟩ := hf
      refine ⟨⟨f (Fin.last t).castSucc, Fin.init f⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_stepTuples_iff]
        refine ⟨?_, ?_, rfl, fun j ↦ ?_⟩
        · have hlast_step := hfstep (Fin.last t)
          rwa [Fin.succ_last, hflast] at hlast_step
        · simpa [Fin.init] using hf0
        · simpa [Fin.init, Fin.castSucc_succ] using hfstep j.castSucc
      · simpa only [hflast] using Fin.snoc_init_self f
    · rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        have hs2 := (mem_stepTuples_iff.mp (Finset.mem_sigma.mp hs).2).2.1
        rw [hs2]

end StepTupleHelper

/-- Larson's undirected walk-sum integer
$C(p, q) = \sum_{t=1}^{n+1} \sum_{f \in T} \prod_{k=1}^t a_{\max(p_{k-1}, p_k), \min(p_{k-1}, p_k)}$
associated to $r \in E(n)$ and $p, q \in \{0, \dots, n + 1\}$. -/
def connNumber {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (n + 1), ∑ f ∈ connTuples n t p q,
    ∏ k : Fin t, dyadicCoeff r (max (f k.castSucc).val (f k.succ).val)
      (min (f k.castSucc).val (f k.succ).val)

lemma connNumber_def {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) :
    connNumber r p q =
      ∑ t ∈ Finset.Icc 1 (n + 1), ∑ f ∈ connTuples n t p q,
        ∏ k : Fin t, dyadicCoeff r (max (f k.castSucc).val (f k.succ).val)
          (min (f k.castSucc).val (f k.succ).val) := by rfl

/-- For every $t \ge 0$, the $(p, q)$-entry of `woodAdjMatrix r ^ t` equals the sum over
`connTuples n t p q` of products of dyadic coefficients along consecutive steps. -/
theorem woodAdjMatrix_pow_apply_eq_sum_connTuples {n : ℕ} (r : TruncatedExp n) (t : ℕ)
    (p q : Fin (n + 2)) :
    (woodAdjMatrix r ^ t) p q =
      ∑ f ∈ connTuples n t p q,
        ∏ k : Fin t, dyadicCoeff r (max (f k.castSucc).val (f k.succ).val)
          (min (f k.castSucc).val (f k.succ).val) := by
  have h := matrix_pow_apply_eq_sum_stepTuples (woodAdjMatrix r) (· ≠ ·)
    (fun u v huv ↦ by
      push Not at huv
      subst huv
      exact woodAdjMatrix_apply_self r u) t p q
  rw [h]
  have hset : stepTuples (n + 2) t (· ≠ ·) p q = connTuples n t p q := rfl
  rw [hset]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [woodAdjMatrix_apply]

/-- `connNumber r p q` equals the $(p, q)$-entry of $\sum_{t=1}^{n+1} A_x^t$. -/
theorem connNumber_eq_sum_woodAdjMatrix_pow {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) :
    connNumber r p q = (∑ t ∈ Finset.Icc 1 (n + 1), woodAdjMatrix r ^ t) p q := by
  rw [connNumber_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ (woodAdjMatrix_pow_apply_eq_sum_connTuples r t p q).symm

/-- Symmetry of Larson's walk-count integers: $C(p, q) = C(q, p)$. -/
theorem connNumber_symm {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) :
    connNumber r p q = connNumber r q p := by
  have hsymm : ∀ t : ℕ, (woodAdjMatrix r ^ t)ᵀ = woodAdjMatrix r ^ t := by
    intro t
    induction t with
    | zero => rw [pow_zero, Matrix.transpose_one]
    | succ t ih =>
      rw [pow_succ, Matrix.transpose_mul, ih, transpose_woodAdjMatrix]
      exact (pow_succ' (woodAdjMatrix r) t).symm
  rw [connNumber_eq_sum_woodAdjMatrix_pow, connNumber_eq_sum_woodAdjMatrix_pow,
    Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ congrFun (congrFun (hsymm t) q) p

/-- **Connectedness criterion for Wood's graphs in $\mathcal{A}_*(n)$**: `woodGraph r` is connected
if and only if `0 < connNumber r p q` for all $0 \le p < q \le n + 1$. -/
theorem connected_woodGraph_iff {n : ℕ} (r : TruncatedExp n) :
    (woodGraph r).Connected ↔ ∀ p q : Fin (n + 2), p < q → 0 < connNumber r p q := by
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [connected_iff_sum_submatrix_adjMatrix_pow_pos (woodVertOrderIso n).toEquiv,
    coe_woodVertOrderIso_toEquiv n, ← woodAdjMatrix_def, hsub]
  exact forall₂_congr fun p q ↦ imp_congr_right fun _ ↦ by rw [connNumber_eq_sum_woodAdjMatrix_pow]

/-- For $t \ge 1$ and $q \le p$, there are no strictly increasing $(t + 1)$-tuples from $p$ to
$q$. -/
theorem uniTuples_eq_empty_of_le {n t : ℕ} (ht : 1 ≤ t) {p q : Fin (n + 2)} (hpq : q ≤ p) :
    uniTuples n t p q = ∅ := by
  ext f
  simp only [mem_uniTuples_iff, Finset.notMem_empty, iff_false, not_and]
  intro hf0 hflast hmono
  have hlt : (0 : Fin (t + 1)) < Fin.last t := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    omega
  exact not_lt_of_ge hpq (hf0 ▸ hflast ▸ hmono hlt)

/-- Larson's directed walk-sum integer
$U(p, q) = \sum_{t=1}^{n+1} \sum_{f \in T'} \prod_{k=1}^t a_{p_k, p_{k-1}}$ associated to
$r \in E(n)$ and $p, q \in \{0, \dots, n + 1\}$. -/
def uniNumber {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (n + 1), ∑ f ∈ uniTuples n t p q,
    ∏ k : Fin t, dyadicCoeff r (f k.succ).val (f k.castSucc).val

lemma uniNumber_def {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) :
    uniNumber r p q =
      ∑ t ∈ Finset.Icc 1 (n + 1), ∑ f ∈ uniTuples n t p q,
        ∏ k : Fin t, dyadicCoeff r (f k.succ).val (f k.castSucc).val := by rfl

/-- For every $t \ge 0$, the $(p, q)$-entry of `woodDirAdjMatrix r ^ t` equals the sum over
`uniTuples n t p q` of products of dyadic coefficients along consecutive strictly increasing
steps. -/
theorem woodDirAdjMatrix_pow_apply_eq_sum_uniTuples {n : ℕ} (r : TruncatedExp n) (t : ℕ)
    (p q : Fin (n + 2)) :
    (woodDirAdjMatrix r ^ t) p q =
      ∑ f ∈ uniTuples n t p q,
        ∏ k : Fin t, dyadicCoeff r (f k.succ).val (f k.castSucc).val := by
  have h := matrix_pow_apply_eq_sum_stepTuples (woodDirAdjMatrix r) (· < ·)
    (fun u v huv ↦ woodDirAdjMatrix_apply_eq_zero_of_le r (not_lt.mp huv)) t p q
  rw [h]
  have hset : stepTuples (n + 2) t (· < ·) p q = uniTuples n t p q := by
    ext f
    simp [mem_stepTuples_iff, Fin.strictMono_iff_lt_succ]
  rw [hset]
  refine Finset.sum_congr rfl fun f hf ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have hmono := (mem_uniTuples_iff.mp hf).2.2
  exact woodDirAdjMatrix_apply_of_lt r (hmono k.castSucc_lt_succ)

/-- `uniNumber r p q` equals the $(p, q)$-entry of $\sum_{t=1}^{n+1} A_{x^{\mathrm{dir}}}^t$. -/
theorem uniNumber_eq_sum_woodDirAdjMatrix_pow {n : ℕ} (r : TruncatedExp n) (p q : Fin (n + 2)) :
    uniNumber r p q = (∑ t ∈ Finset.Icc 1 (n + 1), woodDirAdjMatrix r ^ t) p q := by
  rw [uniNumber_def, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ (woodDirAdjMatrix_pow_apply_eq_sum_uniTuples r t p q).symm

/-- `uniNumber r p q` vanishes on and below the main diagonal (`q ≤ p`). -/
theorem uniNumber_eq_zero_of_le {n : ℕ} (r : TruncatedExp n) {p q : Fin (n + 2)} (hpq : q ≤ p) :
    uniNumber r p q = 0 := by
  rw [uniNumber_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [uniTuples_eq_empty_of_le (Finset.mem_Icc.mp ht).1 hpq, Finset.sum_empty]

/-- **Unilaterality criterion for Wood's digraphs in $\mathcal{A}_*(n)$**: `woodDigraph r` is
unilaterally connected if and only if `0 < uniNumber r p q` for all $0 \le p < q \le n + 1$. -/
theorem isUnilateral_woodDigraph_iff {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsUnilateral ↔ ∀ p q : Fin (n + 2), p < q → 0 < uniNumber r p q := by
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [isUnilateral_iff_sum_submatrix_adjMatrix_pow_pos (woodVertOrderIso n).toEquiv,
    coe_woodVertOrderIso_toEquiv n, ← woodDirAdjMatrix_def, hsub]
  refine ⟨fun h p q hpq ↦ ?_, fun h p q hne ↦ ?_⟩
  · have hor := h p q hpq.ne
    rw [← uniNumber_eq_sum_woodDirAdjMatrix_pow, ← uniNumber_eq_sum_woodDirAdjMatrix_pow,
      uniNumber_eq_zero_of_le r hpq.le] at hor
    exact hor.resolve_right (lt_irrefl 0)
  · rw [← uniNumber_eq_sum_woodDirAdjMatrix_pow, ← uniNumber_eq_sum_woodDirAdjMatrix_pow]
    rcases lt_or_gt_of_ne hne with hpq | hqp
    exacts [.inl (h p q hpq), .inr (h q p hqp)]

/-! ### 4. Trees in $\mathcal{A}_*(n)$ -/

/-- **Yearwood's tree criterion for connected Wood graphs**: a connected graph `woodGraph r` in
$\mathcal{A}_*(n)$ is a tree if and only if $\sum_{i=1}^{n+1} \alpha(r_i) = n + 1$. -/
theorem isTree_woodGraph_of_connected_iff {n : ℕ} {r : TruncatedExp n}
    (hconn : (woodGraph r).Connected) :
    (woodGraph r).IsTree ↔ ∑ i : Fin (n + 1), (Nat.digits 2 (r i).val).sum = n + 1 := by
  rw [isTree_iff_card_edgeFinset hconn, card_edgeFinset_woodGraph, card_woodVertex]
  rfl

/-- **Unconditional tree criterion for Wood's graphs in $\mathcal{A}_*(n)$**: `woodGraph r` is a
tree if and only if `0 < connNumber r p q` for all $0 \le p < q \le n + 1$ and
$\sum_{i=1}^{n+1} \alpha(r_i) = n + 1$. -/
theorem isTree_woodGraph_iff {n : ℕ} (r : TruncatedExp n) :
    (woodGraph r).IsTree ↔
      (∀ p q : Fin (n + 2), p < q → 0 < connNumber r p q) ∧
        ∑ i : Fin (n + 1), (Nat.digits 2 (r i).val).sum = n + 1 := by
  refine ⟨fun hT ↦ ⟨(connected_woodGraph_iff r).mp hT.connected,
      (isTree_woodGraph_of_connected_iff hT.connected).mp hT⟩,
    fun ⟨hC, hsum⟩ ↦ ?_⟩
  exact (isTree_woodGraph_of_connected_iff ((connected_woodGraph_iff r).mpr hC)).mpr hsum

/-! ### 5. Concrete Connectedness, Unilaterality, and Tree Examples -/

section Examples

private def dirMatEx2a : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun p q ↦
    if (p = 0 ∧ q = 2) ∨ (p = 0 ∧ q = 3) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) then 1 else 0

private lemma woodDirAdjMatrix_exMult2a_eq : woodDirAdjMatrix exMult2a = dirMatEx2a := by
  ext p q
  rw [woodDirAdjMatrix_apply_eq_ite]
  have hmem : (woodDigraph exMult2a).Adj (woodVert 2 p) (woodVert 2 q) ↔
      (p = 0 ∧ q = 2) ∨ (p = 0 ∧ q = 3) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) := by
    refine (Digraph.mem_arcSet_iff (p := (woodVert 2 p, woodVert 2 q))).symm.trans ?_
    rw [arcSet_woodDigraph_exMult2a]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, woodVert_inj]
  by_cases hadj : (woodDigraph exMult2a).Adj (woodVert 2 p) (woodVert 2 q)
  · rw [ite_eq_left hadj, dirMatEx2a, Matrix.of_apply, ite_eq_left (hmem.mp hadj)]
  · rw [ite_eq_right hadj, dirMatEx2a, Matrix.of_apply, ite_eq_right (mt hmem.mpr hadj)]

private lemma woodAdjMatrix_exMult2a_eq : woodAdjMatrix exMult2a = dirMatEx2a + dirMatEx2aᵀ := by
  rw [woodAdjMatrix_eq_woodDirAdjMatrix_add_transpose, woodDirAdjMatrix_exMult2a_eq]

/-- Explicit walk-sum integers $C(p, q)$ for $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$
(`exMult2a`). -/
theorem connNumber_exMult2a :
    connNumber exMult2a 0 1 = 2 ∧ connNumber exMult2a 0 2 = 6 ∧ connNumber exMult2a 0 3 = 5 ∧
      connNumber exMult2a 1 2 = 4 ∧ connNumber exMult2a 1 3 = 2 ∧ connNumber exMult2a 2 3 = 6 := by
  simp only [connNumber_eq_sum_woodAdjMatrix_pow, woodAdjMatrix_exMult2a_eq]; decide

/-- For $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`), $U(0, 1) = 0$. -/
theorem uniNumber_exMult2a_zero_one : uniNumber exMult2a 0 1 = 0 := by
  rw [uniNumber_eq_sum_woodDirAdjMatrix_pow, woodDirAdjMatrix_exMult2a_eq]; decide

/-- Wood's graph of $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`) is connected. -/
theorem connected_woodGraph_exMult2a : (woodGraph exMult2a).Connected := by
  rw [connected_woodGraph_iff]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := connNumber_exMult2a
  intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all

/-- Wood's digraph of $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`) is not unilateral. -/
theorem not_isUnilateral_woodDigraph_exMult2a : ¬ (woodDigraph exMult2a).IsUnilateral := by
  rw [isUnilateral_woodDigraph_iff]; intro h
  have hpos := h 0 1 (by decide)
  rw [uniNumber_exMult2a_zero_one] at hpos; exact lt_irrefl 0 hpos

/-- Total binary digit sum $\sum_{i=1}^3 \alpha(r_i) = 4$ for
$\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`). -/
theorem digits_two_sum_exMult2a : ∑ i : Fin 3, (Nat.digits 2 (exMult2a i).val).sum = 4 := by
  rw [← card_edgeFinset_woodGraph, edgeFinset_woodGraph_exMult2a]
  have hne : ∀ {a b c d : Fin 4}, (a ≠ c ∨ b ≠ d) → (a ≠ d ∨ b ≠ c) →
      (s(woodVert 2 a, woodVert 2 b) : Sym2 (WoodVertex 2)) ≠ s(woodVert 2 c, woodVert 2 d) := by
    intro a b c d h1 h2 heq; rw [Sym2.eq_iff] at heq
    cases heq with
    | inl h =>
      exact h1.elim (fun hne' ↦ hne' (woodVert_inj.mp h.1)) (fun hne' ↦ hne' (woodVert_inj.mp h.2))
    | inr h =>
      exact h2.elim (fun hne' ↦ hne' (woodVert_inj.mp h.1)) (fun hne' ↦ hne' (woodVert_inj.mp h.2))
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact hne (.inl (by decide)) (.inl (by decide))
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (.inr (by decide)) (.inl (by decide)), hne (.inl (by decide)) (.inl (by decide))⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (.inr (by decide)) (.inl (by decide)),
      hne (.inl (by decide)) (.inl (by decide)), hne (.inl (by decide)) (.inl (by decide))⟩

/-- Wood's graph of $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exMult2a`) is not a tree since
$\sum_{i=1}^3 \alpha(r_i) = 4 \neq 3$. -/
theorem not_isTree_woodGraph_exMult2a : ¬ (woodGraph exMult2a).IsTree := by
  rw [isTree_woodGraph_iff, digits_two_sum_exMult2a]; rintro ⟨-, h⟩; omega

private def dirMatEx2b : Matrix (Fin 5) (Fin 5) ℕ :=
  Matrix.of fun p q ↦
    if (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 1 ∧ q = 4)
    then 1 else 0

private lemma woodDirAdjMatrix_exMult2b_eq : woodDirAdjMatrix exMult2b = dirMatEx2b := by
  ext p q; rw [woodDirAdjMatrix_apply_eq_ite]
  have hmem : (woodDigraph exMult2b).Adj (woodVert 3 p) (woodVert 3 q) ↔
      (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨
        (p = 1 ∧ q = 4) := by
    refine (Digraph.mem_arcSet_iff (p := (woodVert 3 p, woodVert 3 q))).symm.trans ?_
    rw [arcSet_woodDigraph_exMult2b]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, woodVert_inj]
  by_cases hadj : (woodDigraph exMult2b).Adj (woodVert 3 p) (woodVert 3 q)
  · rw [ite_eq_left hadj, dirMatEx2b, Matrix.of_apply, ite_eq_left (hmem.mp hadj)]
  · rw [ite_eq_right hadj, dirMatEx2b, Matrix.of_apply, ite_eq_right (mt hmem.mpr hadj)]

private lemma woodAdjMatrix_exMult2b_eq : woodAdjMatrix exMult2b = dirMatEx2b + dirMatEx2bᵀ := by
  rw [woodAdjMatrix_eq_woodDirAdjMatrix_add_transpose, woodDirAdjMatrix_exMult2b_eq]

/-- Explicit walk-sum integers $C(p, q)$ for $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$
(`exMult2b`). -/
theorem connNumber_exMult2b :
    connNumber exMult2b 0 1 = 4 ∧ connNumber exMult2b 0 2 = 6 ∧ connNumber exMult2b 0 3 = 2 ∧
      connNumber exMult2b 0 4 = 6 ∧ connNumber exMult2b 1 2 = 6 ∧ connNumber exMult2b 1 3 = 12 ∧
      connNumber exMult2b 1 4 = 6 ∧ connNumber exMult2b 2 3 = 5 ∧ connNumber exMult2b 2 4 = 11 ∧
      connNumber exMult2b 3 4 = 5 := by
  simp only [connNumber_eq_sum_woodAdjMatrix_pow, woodAdjMatrix_exMult2b_eq]; decide

/-- Explicit directed walk-sum integers $U(p, q)$ for $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$
(`exMult2b`). -/
theorem uniNumber_exMult2b :
    uniNumber exMult2b 0 1 = 1 ∧ uniNumber exMult2b 0 2 = 1 ∧ uniNumber exMult2b 0 3 = 1 ∧
      uniNumber exMult2b 0 4 = 2 ∧ uniNumber exMult2b 1 2 = 1 ∧ uniNumber exMult2b 1 3 = 1 ∧
      uniNumber exMult2b 1 4 = 2 ∧ uniNumber exMult2b 2 3 = 1 ∧ uniNumber exMult2b 2 4 = 1 ∧
      uniNumber exMult2b 3 4 = 1 := by
  simp only [uniNumber_eq_sum_woodDirAdjMatrix_pow, woodDirAdjMatrix_exMult2b_eq]; decide

/-- Wood's graph of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`) is connected. -/
theorem connected_woodGraph_exMult2b : (woodGraph exMult2b).Connected := by
  rw [connected_woodGraph_iff]
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := connNumber_exMult2b
  intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all

/-- Wood's digraph of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`) is unilateral. -/
theorem isUnilateral_woodDigraph_exMult2b : (woodDigraph exMult2b).IsUnilateral := by
  rw [isUnilateral_woodDigraph_iff]
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := uniNumber_exMult2b
  intro p q hpq; fin_cases p <;> fin_cases q <;> simp_all

/-- Exponent tuple of the monomial $\xi_1^{15} \xi_3^2$ viewed inside $\mathcal{A}_*(n)$ for any
$n \ge 4$. -/
def exMult2bLift (n : ℕ) (hn : 4 ≤ n) : TruncatedExp n := fun i ↦
  if h0 : i.val = 0 then
    ⟨15, lt_of_lt_of_le (by decide : 15 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  else if h2 : i.val = 2 then
    ⟨2, lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))⟩
  else 0
lemma exMult2bLift_def (n : ℕ) (hn : 4 ≤ n) :
    exMult2bLift n hn = fun i ↦
      if h0 : i.val = 0 then
        ⟨15, lt_of_lt_of_le (by decide : 15 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))⟩
      else if h2 : i.val = 2 then
        ⟨2, lt_of_lt_of_le (by decide : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))⟩
      else 0 := by rfl

@[simp] theorem truncMonomial_exMult2bLift {n : ℕ} (hn : 4 ≤ n) :
    truncMonomial n (exMult2bLift n hn) = xiTrunc n 1 ^ 15 * xiTrunc n 3 ^ 2 := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  have hne02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; norm_num [i0, i2] at this
  rw [truncMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase (Finset.univ.erase i0) _
      (Finset.mem_erase.mpr ⟨hne02.symm, Finset.mem_univ i2⟩)]
  have hrest : (∏ i ∈ (Finset.univ.erase i0).erase i2,
      xiTrunc n (i.val + 1) ^ (exMult2bLift n hn i).val) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp only [Finset.mem_erase] at hi
    have hi2 : i.val ≠ 2 := fun h ↦ hi.1 (Fin.ext h)
    have hi0 : i.val ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
    simp [exMult2bLift_def, hi0, hi2]
  rw [hrest, mul_one]; simp [exMult2bLift_def, i0, i2]

/-- For every $n \ge 4$, vertex $2^5 = 32$ is isolated in Wood's graph of
$\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(n)$, so $\xi_1^{15} \xi_3^2$ is neither connected nor
unilateral in $\mathcal{A}_*(n)$. -/
theorem not_connected_and_not_isUnilateral_exMult2bLift {n : ℕ} (hn : 4 ≤ n) :
    (∀ u : WoodVertex n, ¬ (woodGraph (exMult2bLift n hn)).Adj u (woodVert n ⟨5, by omega⟩)) ∧
      ¬ (woodGraph (exMult2bLift n hn)).Connected ∧
      ¬ (woodDigraph (exMult2bLift n hn)).IsUnilateral := by
  have hiso : ∀ u : WoodVertex n,
      ¬ (woodGraph (exMult2bLift n hn)).Adj u (woodVert n ⟨5, by omega⟩) := by
    intro u hadj; rw [← woodVert_woodVertIdx u] at hadj
    set j := woodVertIdx u; rw [woodGraph_adj_woodVert] at hadj
    obtain ⟨hne, hcoeff⟩ := hadj
    set hi := max j.val 5; set lo := min j.val 5
    have hlt : lo < hi := by have hj5 : j.val ≠ 5 := fun h ↦ hne (Fin.ext h); omega
    have hhi_le : hi ≤ n + 1 := by have := j.isLt; omega
    have hhi_ge : 5 ≤ hi := le_max_right j.val 5
    rw [dyadicCoeff_eq_one_iff hlt hhi_le, exMult2bLift_def] at hcoeff; dsimp only at hcoeff
    by_cases h0 : hi - lo - 1 = 0
    · rw [dite_eq_left h0] at hcoeff; have hlo_ge : 4 ≤ lo := by omega
      have hfalse : (15 : ℕ).testBit lo = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 15 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) hlo_ge))
      exact Bool.false_ne_true (hfalse.symm.trans hcoeff)
    · rw [dite_eq_right h0] at hcoeff
      by_cases h2 : hi - lo - 1 = 2
      · rw [dite_eq_left h2] at hcoeff; have hlo_ge : 2 ≤ lo := by omega
        have hfalse : (2 : ℕ).testBit lo = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
            (Nat.pow_le_pow_right (by decide) hlo_ge))
        exact Bool.false_ne_true (hfalse.symm.trans hcoeff)
      · rw [dite_eq_right h2] at hcoeff; simp at hcoeff
  have hnot_conn : ¬ (woodGraph (exMult2bLift n hn)).Connected := by
    intro hconn
    have hne : woodVert n ⟨0, by omega⟩ ≠ woodVert n ⟨5, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val (woodVert_inj.mp h); dsimp at this; omega
    obtain ⟨u, hu⟩ := (hconn.preconnected (woodVert n ⟨0, by omega⟩)
      (woodVert n ⟨5, by omega⟩)).nonempty_neighborSet_right hne
    exact hiso u ((SimpleGraph.mem_neighborSet _ _ _).mp hu).symm
  have hnot_uni : ¬ (woodDigraph (exMult2bLift n hn)).IsUnilateral := by
    intro huni; have hconn := huni.connected
    rw [toSimpleGraphInclusive_woodDigraph] at hconn; exact hnot_conn hconn
  exact ⟨hiso, hnot_conn, hnot_uni⟩

/-- Exponent tuple $(1, 1, 1)$ of the star-tree monomial $\xi_1 \xi_2 \xi_3 \in \mathcal{A}_*(2)$.
-/
def exTree2 : TruncatedExp 2 := fun _ ↦ ⟨1, Nat.one_lt_two_pow (by omega)⟩
lemma exTree2_def : exTree2 = fun _ ↦ ⟨1, Nat.one_lt_two_pow (by omega)⟩ := by rfl
@[simp] theorem exTree2_val (i : Fin 3) : (exTree2 i).val = 1 := by rfl
@[simp] theorem truncMonomial_exTree2 :
    truncMonomial 2 exTree2 = xiTrunc 2 1 * xiTrunc 2 2 * xiTrunc 2 3 := by
  rw [truncMonomial_def, Fin.prod_univ_three]; simp [mul_assoc]

private def dirMatExTree2 : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun p q ↦ if p = 0 ∧ (q = 1 ∨ q = 2 ∨ q = 3) then 1 else 0

private lemma woodDirAdjMatrix_exTree2_eq : woodDirAdjMatrix exTree2 = dirMatExTree2 := by
  ext p q
  rcases lt_or_ge p q with hpq | hqp
  · rw [woodDirAdjMatrix_apply_eq_testBit_of_lt exTree2 hpq, exTree2_val, dirMatExTree2,
      Matrix.of_apply]
    revert hpq; fin_cases p <;> fin_cases q <;> decide
  · rw [woodDirAdjMatrix_apply_eq_zero_of_le exTree2 hqp, dirMatExTree2, Matrix.of_apply]
    revert hqp; fin_cases p <;> fin_cases q <;> decide

private lemma woodAdjMatrix_exTree2_eq :
    woodAdjMatrix exTree2 = dirMatExTree2 + dirMatExTree2ᵀ := by
  rw [woodAdjMatrix_eq_woodDirAdjMatrix_add_transpose, woodDirAdjMatrix_exTree2_eq]

/-- Explicit walk-sum integers $C(p, q)$ and binary digit-sum identity
$\sum_{i=1}^3 \alpha(r_i) = 3$ for $\xi_1 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exTree2`). -/
theorem connNumber_and_digits_exTree2 :
    connNumber exTree2 0 1 = 4 ∧ connNumber exTree2 0 2 = 4 ∧ connNumber exTree2 0 3 = 4 ∧
      connNumber exTree2 1 2 = 1 ∧ connNumber exTree2 1 3 = 1 ∧ connNumber exTree2 2 3 = 1 ∧
      ∑ i : Fin 3, (Nat.digits 2 (exTree2 i).val).sum = 3 := by
  simp only [connNumber_eq_sum_woodAdjMatrix_pow, woodAdjMatrix_exTree2_eq, Fin.sum_univ_three,
    exTree2_val]
  decide

/-- Wood's graph of $\xi_1 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ (`exTree2`) is a tree. -/
theorem isTree_woodGraph_exTree2 : (woodGraph exTree2).IsTree := by
  rw [isTree_woodGraph_iff]
  obtain ⟨h01, h02, h03, h12, h13, h23, hdig⟩ := connNumber_and_digits_exTree2
  refine ⟨fun p q hpq ↦ ?_, hdig⟩
  fin_cases p <;> fin_cases q <;> simp_all

end Examples

end Papers.arxiv_2106_03729
