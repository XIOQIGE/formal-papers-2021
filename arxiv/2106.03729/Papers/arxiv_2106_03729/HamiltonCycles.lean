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

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2106_03729.WoodConstruction

/-!
# Hamilton Cycles and Directed Hamilton Paths in Wood Graphs

For a Milnor basis monomial $x = \xi_1^{r_1} \xi_2^{r_2} \cdots \xi_{n+1}^{r_{n+1}}$ in the
truncated mod-$2$ dual Steenrod algebra quotient $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$, Wood's
construction associates a simple graph on the $(n + 2)$-element vertex set
$\{2^0, 2^1, \dots, 2^{n+1}\}$ and Yearwood's orientation directs every edge toward the larger
power of $2$. This module formalizes Section 4.2 and the Hamilton-cycle and directed-Hamilton-path
examples of Section 4.3 of `arXiv:2106.03729v1`:

1. **Vertex out-degrees, in-degrees, and undirected degrees**: exact dyadic-coefficient counting
   formulas for `(woodDigraph r).outDegree (woodVert n j)`,
   `(woodDigraph r).inDegree (woodVert n j)`, and `(woodGraph r).degree (woodVert n j)` via the
   orientation decomposition `(woodGraph r).degree v = (woodDigraph r).outDegree v +
   (woodDigraph r).inDegree v`.
2. **Dirac sufficiency for Hamilton cycles and threshold analysis**: Dirac's theorem
   (`dirac_theorem`) and its rational half-cardinality bridge
   (`isHamiltonian_of_card_div_two_le_degree`), the repaired sufficient condition at threshold
   $(n + 2) / 2 = |V_x| / 2$ (`isHamiltonian_woodGraph_of_dyadic_degree` and
   `isHamiltonian_woodGraph_of_two_mul_dyadic_degree`) together with a non-complete witness
   $x = \xi_1^7 \xi_2^3 \in \mathcal{A}_*(2)$ (`exDiracNonComplete2`), and explicit counterexamples
   refuting the printed $n / 2$ bound at $n = 1$ ($\xi_1^3$), at $n = 3$
   ($\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \cong K_{2, 3}$), and at every positive integer $n > 0$
   (`thm_ham_literal_counterexample_all_pos`).
3. **Algebraic characterization and uniqueness of directed Hamilton paths**: uniqueness of the
   ascending path $2^0 \to 2^1 \to \dots \to 2^{n+1}$ (`ascendingWoodPath n`) among all directed
   paths of length $n + 2$ in `woodDigraph r`, and the unconditional equivalence between
   `(woodDigraph r).HasDirectedHamiltonPath`, `(r 0).val = 2 ^ (n + 1) - 1`, and divisibility
   $\xi_1^{2^{n+1}-1} \mid x$ in $\mathcal{A}_*(n)$ (`hasDirectedHamiltonPath_woodDigraph_iff`).
4. **Concrete examples in $\mathcal{A}_*(3)$**: full verification of the $10$ dyadic coefficients,
   vertex in-degrees, out-degrees, and total degrees, and the explicit Hamilton cycle
   $2^1, 2^2, 2^4, 2^0, 2^3, 2^1$ for $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$
   (`exHam3`, including `exHam3_degree_zero_lt_repaired_threshold`), and non-Hamiltonicity alongside
   existence and uniqueness of the directed Hamilton path for
   $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`).

## Main declarations

- `Papers.«arxiv-2106.03729».degree_woodGraph_eq_outDegree_add_inDegree`,
  `outDegree_woodDigraph_woodVert`, `inDegree_woodDigraph_woodVert`, `degree_woodGraph_woodVert`,
  `inDegree_woodDigraph_zero`, `outDegree_woodDigraph_last`
- `Papers.«arxiv-2106.03729».dirac_theorem`, `isHamiltonian_of_card_div_two_le_degree`,
  `isHamiltonian_woodGraph_of_dyadic_degree`, `isHamiltonian_woodGraph_of_two_mul_dyadic_degree`,
  `exDiracNonComplete2`, `isHamiltonian_woodGraph_exDiracNonComplete2`
- `Papers.«arxiv-2106.03729».two_le_degree_of_isHamiltonian`,
  `not_isHamiltonian_of_independent_gt_half`, `exCounterexampleOne`,
  `thm_ham_literal_counterexample_one`, `exK23Three`, `woodGraphK23ThreeIso`,
  `thm_ham_literal_counterexample_three_k23`, `thm_ham_literal_counterexample_all_pos`
- `Papers.«arxiv-2106.03729».ascendingWoodPath`,
  `eq_ascendingWoodPath_of_isDirectedPath_length`, `hamPathExp`,
  `isDirectedPath_ascendingWoodPath_iff`,
  `hasDirectedHamiltonPath_woodDigraph_iff_ascendingWoodPath`,
  `hasDirectedHamiltonPath_woodDigraph_iff_exp_zero`, `hasDirectedHamiltonPath_woodDigraph_iff`,
  `isUnilateral_woodDigraph_iff_hasDirectedHamiltonPath`,
  `isUnilateral_woodDigraph_iff_xiTrunc_pow_dvd`
- `Papers.«arxiv-2106.03729».exHam3`, `dyadicCoeff_exHam3`,
  `inDegree_and_outDegree_exHam3`, `degree_woodGraph_exHam3`, `exHam3Cycle`,
  `isHamiltonianCycle_exHam3Cycle`, `isHamiltonian_woodGraph_exHam3`,
  `exHam3_degree_zero_lt_repaired_threshold`, `not_isHamiltonian_woodGraph_exMult2b`,
  `hasDirectedHamiltonPath_woodDigraph_exMult2b`, `unique_directedHamiltonPath_exMult2b`

## Source correspondence

- `main.tex` (`arXiv:2106.03729v1`, Section 1 and
  Subsections 4.2–4.3):
  - `\label{Subsec:GraphDefns}` (lines 499–504): `degree_woodGraph_eq_outDegree_add_inDegree`.
  - `\label{Lem:Deg}` (lines 1139–1208): `outDegree_woodDigraph_woodVert`,
    `inDegree_woodDigraph_woodVert`, `degree_woodGraph_woodVert`, `inDegree_woodDigraph_zero`,
    `outDegree_woodDigraph_last`.
  - `\label{Thm:Dirac}` (lines 1214–1220): `dirac_theorem`,
    `isHamiltonian_of_card_div_two_le_degree`.
  - `\label{Thm:Ham}` (first part, lines 261–273 and 1223–1245):
    `isHamiltonian_woodGraph_of_dyadic_degree`, `isHamiltonian_woodGraph_of_two_mul_dyadic_degree`,
    `exDiracNonComplete2`, `woodGraph_exDiracNonComplete2_ne_top`,
    `isHamiltonian_woodGraph_exDiracNonComplete2`, `two_le_degree_of_isHamiltonian`,
    `not_isHamiltonian_of_independent_gt_half`, `exCounterexampleOne`,
    `thm_ham_literal_counterexample_one`, `exK23Three`, `woodGraphK23ThreeIso`,
    `connected_woodGraph_exK23Three`, `thm_ham_literal_counterexample_three_k23`,
    `thm_ham_literal_counterexample_all_pos`.
  - `\label{Eqn:Ham}` and `\label{Thm:Ham}` (second part, lines 274–279 and 1247–1318):
    `ascendingWoodPath`, `eq_ascendingWoodPath_of_isDirectedPath_length`, `hamPathExp`,
    `xiTrunc_one_pow_two_pow_sub_one_dvd_iff`, `isDirectedPath_ascendingWoodPath_iff`,
    `hasDirectedHamiltonPath_woodDigraph_iff_ascendingWoodPath`,
    `hasDirectedHamiltonPath_woodDigraph_iff_exp_zero`, `hasDirectedHamiltonPath_woodDigraph_iff`,
    `isUnilateral_woodDigraph_iff_hasDirectedHamiltonPath`,
    `isUnilateral_woodDigraph_iff_xiTrunc_pow_dvd`.
  - Subsection 4.3 Hamilton examples (lines 1366–1464): `exHam3`, `dyadicCoeff_exHam3`,
    `inDegree_and_outDegree_exHam3`, `degree_woodGraph_exHam3`, `adj_woodGraph_exHam3_cycle`,
    `exHam3Cycle`, `isHamiltonianCycle_exHam3Cycle`, `isHamiltonian_woodGraph_exHam3`,
    `exHam3_degree_zero_lt_repaired_threshold`,
    `not_hasDirectedHamiltonPath_woodDigraph_exHam3`, `degree_woodGraph_exMult2b_zero`,
    `not_isHamiltonian_woodGraph_exMult2b`, `hasDirectedHamiltonPath_woodDigraph_exMult2b`,
    `unique_directedHamiltonPath_exMult2b`.

## Formalization notes

- In `\label{Thm:Ham}` (lines 263–273 and 1117–1125 of `main.tex`), applying Dirac's theorem
  (`\label{Thm:Dirac}`, $\deg(v) \ge |V_G| / 2$) to a graph $x \in \mathcal{A}_*(n)$ on the
  $(n + 2)$-vertex set $\{2^0, 2^1, \dots, 2^{n+1}\}$ requires minimum degree $(n + 2) / 2$ rather
  than $n / 2$ (`n` is conflated with the vertex count $|V_G|$ of `\label{Thm:Dirac}`). For
  instance, $\xi_1^3 \in \mathcal{A}_*(1)$ (path $1 - 2 - 4$ with degrees $1, 2, 1 \ge 1 / 2$) and
  $\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in \mathcal{A}_*(3)$ ($K_{2, 3}$ with degrees
  $3, 3, 2, 2, 2 \ge 3 / 2$) satisfy the printed $n / 2$ inequality at every vertex yet contain no
  Hamilton cycle; more generally, `thm_ham_literal_counterexample_all_pos` constructs such a
  monomial in $\mathcal{A}_*(n)$ for every $n > 0$. `isHamiltonian_woodGraph_of_dyadic_degree`
  formalizes the intended Dirac threshold $(n + 2) / 2$.
-/

public section

namespace Papers.arxiv_2106_03729

open PaperLib.AlgebraicTopology.SteenrodHomology
open Finset

/-! ### 1. Dyadic Formulas for Vertex Out-Degree, In-Degree, and Degree -/

/-- At every vertex $v \in \{2^0, 2^1, \dots, 2^{n+1}\}$, the undirected degree in `woodGraph r`
equals the sum of the out-degree and in-degree in `woodDigraph r`. -/
theorem degree_woodGraph_eq_outDegree_add_inDegree {n : ℕ} (r : TruncatedExp n)
    (v : WoodVertex n) :
    (woodGraph r).degree v = (woodDigraph r).outDegree v + (woodDigraph r).inDegree v :=
  ((isOrientationOf_woodDigraph r).outDegree_add_inDegree v).symm

/-- Out-degree formula in Yearwood's digraph $x^{\mathrm{dir}}$: for $j \in \{0, \dots, n + 1\}$,
the out-degree of $2^j$ equals $\#\{1 \le k \le n + 1 - j : a_{j+k, j} = 1\}$. -/
theorem outDegree_woodDigraph_woodVert {n : ℕ} (r : TruncatedExp n) (j : Fin (n + 2)) :
    (woodDigraph r).outDegree (woodVert n j) =
      #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} := by
  rw [Digraph.outDegree_eq_card_filter]; symm
  refine Finset.card_bij
    (fun k hk ↦ woodVert n ⟨j.val + k, by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2; have := j.isLt; omega⟩)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun w hw ↦ ?_)
  · obtain ⟨hkI, hkc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hkI
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (woodDigraph_adj_woodVert r j _).mpr ⟨?_, hkc⟩⟩
    change j.val < j.val + k; omega
  · have hval : j.val + k₁ = j.val + k₂ := congrArg Fin.val (woodVert_inj.mp heq); omega
  · have hadj : (woodDigraph r).Adj (woodVert n j) (woodVert n (woodVertIdx w)) := by
      simpa [woodVert_woodVertIdx] using (Finset.mem_filter.mp hw).2
    obtain ⟨hjlt, hcoeff⟩ := (woodDigraph_adj_woodVert r j (woodVertIdx w)).mp hadj
    have hw_lt : (woodVertIdx w).val < n + 2 := (woodVertIdx w).isLt
    have hj_lt_w : j.val < (woodVertIdx w).val := hjlt
    refine ⟨(woodVertIdx w).val - j.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        rwa [show j.val + ((woodVertIdx w).val - j.val) = (woodVertIdx w).val by omega]⟩, ?_⟩
    conv_rhs => rw [← woodVert_woodVertIdx w]
    exact congrArg (woodVert n) (Fin.ext (by dsimp; omega))

/-- In-degree formula in Yearwood's digraph $x^{\mathrm{dir}}$: for $j \in \{0, \dots, n + 1\}$,
the in-degree of $2^j$ equals $\#\{1 \le k \le j : a_{j, j-k} = 1\}$. -/
theorem inDegree_woodDigraph_woodVert {n : ℕ} (r : TruncatedExp n) (j : Fin (n + 2)) :
    (woodDigraph r).inDegree (woodVert n j) =
      #{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} := by
  rw [Digraph.inDegree_eq_card_filter]; symm
  refine Finset.card_bij (fun k _ ↦ woodVert n ⟨j.val - k, by have := j.isLt; omega⟩)
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun u hu ↦ ?_)
  · obtain ⟨hkI, hkc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkle⟩ := Finset.mem_Icc.mp hkI
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (woodDigraph_adj_woodVert r _ j).mpr ⟨?_, hkc⟩⟩
    change j.val - k < j.val; omega
  · have hle₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
    have hle₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2
    have hval : j.val - k₁ = j.val - k₂ := congrArg Fin.val (woodVert_inj.mp heq); omega
  · have hadj : (woodDigraph r).Adj (woodVert n (woodVertIdx u)) (woodVert n j) := by
      simpa [woodVert_woodVertIdx] using (Finset.mem_filter.mp hu).2
    obtain ⟨hult, hcoeff⟩ := (woodDigraph_adj_woodVert r (woodVertIdx u) j).mp hadj
    have hu_lt_j : (woodVertIdx u).val < j.val := hult
    refine ⟨j.val - (woodVertIdx u).val, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
        rwa [show j.val - (j.val - (woodVertIdx u).val) = (woodVertIdx u).val by omega]⟩, ?_⟩
    conv_rhs => rw [← woodVert_woodVertIdx u]
    exact congrArg (woodVert n) (Fin.ext (by dsimp; omega))

/-- Undirected degree formula in Wood's graph $x$: for $j \in \{0, \dots, n + 1\}$, the degree of
$2^j$ in `woodGraph r` equals
$\#\{1 \le k \le n + 1 - j : a_{j+k, j} = 1\} + \#\{1 \le k \le j : a_{j, j-k} = 1\}$. -/
theorem degree_woodGraph_woodVert {n : ℕ} (r : TruncatedExp n) (j : Fin (n + 2)) :
    (woodGraph r).degree (woodVert n j) =
      #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} +
        #{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} := by
  rw [degree_woodGraph_eq_outDegree_add_inDegree, outDegree_woodDigraph_woodVert,
    inDegree_woodDigraph_woodVert]

/-- The initial vertex $2^0 = 1$ has in-degree $0$ in every Wood digraph `woodDigraph r`. -/
@[simp] theorem inDegree_woodDigraph_zero {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).inDegree (woodVert n 0) = 0 := by
  rw [inDegree_woodDigraph_woodVert]; simp

/-- The terminal vertex $2^{n+1}$ has out-degree $0$ in every Wood digraph `woodDigraph r`. -/
@[simp] theorem outDegree_woodDigraph_last {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).outDegree (woodVert n (Fin.last (n + 1))) = 0 := by
  rw [outDegree_woodDigraph_woodVert]; simp

/-! ### 2. Dirac's Theorem, Repaired $(n + 2) / 2$ Condition, and $n / 2$ Counterexamples -/

/-- **Dirac's theorem**: a finite simple graph `G` on at least $3$ vertices is Hamiltonian whenever
`Fintype.card V ≤ 2 * G.degree v` for every vertex `v : V`. -/
theorem dirac_theorem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) : G.IsHamiltonian :=
  SimpleGraph.isHamiltonian_of_dirac hn hdirac

/-- **Dirac's Hamiltonicity criterion** (rational half-order form): a finite simple graph `G` on at
least $3$ vertices is Hamiltonian whenever `(Fintype.card V : ℚ) / 2 ≤ G.degree v` for every vertex
`v : V`. -/
theorem isHamiltonian_of_card_div_two_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, (Fintype.card V : ℚ) / 2 ≤ (G.degree v : ℚ)) :
    G.IsHamiltonian := by
  refine dirac_theorem hn fun v ↦ ?_
  have hv := hdirac v
  have hmul : (Fintype.card V : ℚ) ≤ (2 * G.degree v : ℕ) := by push_cast; linarith
  exact_mod_cast hmul

/-- **Dirac sufficient condition for Hamilton cycles in Wood graphs** (repaired threshold
$(n + 2) / 2$): for $n > 0$ and $r \in E(n)$, if every vertex $2^j$ ($0 \le j \le n + 1$) satisfies
$\#\{1 \le k \le j : a_{j, j-k} = 1\} + \#\{1 \le k \le n + 1 - j : a_{j+k, j} = 1\} \ge
(n + 2) / 2$, then `woodGraph r` is Hamiltonian. -/
theorem isHamiltonian_woodGraph_of_dyadic_degree {n : ℕ} (r : TruncatedExp n) (hn : 0 < n)
    (hdeg : ∀ j : Fin (n + 2),
      ((n : ℚ) + 2) / 2 ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} : ℕ)) :
    (woodGraph r).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (WoodVertex n) := by rw [card_woodVertex]; omega
  refine isHamiltonian_of_card_div_two_le_degree hcard fun v ↦ ?_
  set j := woodVertIdx v
  have hv : (woodGraph r).degree v =
      #{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
        #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} := by
    rw [← woodVert_woodVertIdx v, degree_woodGraph_woodVert r j, Nat.add_comm]
  rw [card_woodVertex, hv]; simpa [Nat.cast_add] using hdeg j

/-- Natural-number form of `isHamiltonian_woodGraph_of_dyadic_degree`: for $n > 0$, `woodGraph r`
is Hamiltonian whenever twice the dyadic vertex degree at every $j \in \mathrm{Fin}(n + 2)$ is at
least $n + 2$. -/
theorem isHamiltonian_woodGraph_of_two_mul_dyadic_degree {n : ℕ} (r : TruncatedExp n) (hn : 0 < n)
    (hdeg : ∀ j : Fin (n + 2),
      n + 2 ≤ 2 * (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
        #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1})) :
    (woodGraph r).IsHamiltonian := by
  refine isHamiltonian_woodGraph_of_dyadic_degree r hn fun j ↦ ?_
  have hj : ((n + 2 : ℕ) : ℚ) ≤
      ((2 * (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
        #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1}) : ℕ) : ℚ) := by
    exact_mod_cast hdeg j
  push_cast at hj ⊢; linarith

/-- Exponent tuple $(7, 3, 0)$ of $\xi_1^7 \xi_2^3 \in \mathcal{A}_*(2)$, whose Wood graph on
$\{1, 2, 4, 8\}$ is $K_4$ minus the edge $\{1, 8\}$. -/
def exDiracNonComplete2 : TruncatedExp 2
  | ⟨0, _⟩ => ⟨7, by norm_num⟩
  | ⟨1, _⟩ => ⟨3, by norm_num⟩
  | ⟨2, _⟩ => ⟨0, by norm_num⟩

lemma exDiracNonComplete2_def (i : Fin 3) :
    exDiracNonComplete2 i =
      match i with
      | ⟨0, _⟩ => ⟨7, by norm_num⟩
      | ⟨1, _⟩ => ⟨3, by norm_num⟩
      | ⟨2, _⟩ => ⟨0, by norm_num⟩ := by rfl

@[simp] theorem truncMonomial_exDiracNonComplete2 :
    truncMonomial 2 exDiracNonComplete2 = xiTrunc 2 1 ^ 7 * xiTrunc 2 2 ^ 3 := by
  rw [truncMonomial_def, Fin.prod_univ_three]; simp [exDiracNonComplete2_def]

/-- Wood's graph of $\xi_1^7 \xi_2^3 \in \mathcal{A}_*(2)$ is not complete (`1` and `8` are
non-adjacent). -/
theorem woodGraph_exDiracNonComplete2_ne_top : woodGraph exDiracNonComplete2 ≠ ⊤ := by
  intro htop
  have hadj : (woodGraph exDiracNonComplete2).Adj (woodVert 2 0) (woodVert 2 3) := by
    rw [htop]; exact (SimpleGraph.top_adj _ _).mpr (woodVert_inj.not.mpr (by decide))
  rw [woodGraph_adj_woodVert, dyadicCoeff_def] at hadj; exact absurd hadj (by decide)

/-- Non-complete witness for `isHamiltonian_woodGraph_of_dyadic_degree`: $\xi_1^7 \xi_2^3 \in
\mathcal{A}_*(2)$ has non-complete Wood graph ($K_4 - e$, degrees $2, 3, 3, 2$), satisfies the
repaired $(2 + 2) / 2 = 2$ degree bound at every vertex, and is Hamiltonian. -/
theorem isHamiltonian_woodGraph_exDiracNonComplete2 :
    woodGraph exDiracNonComplete2 ≠ ⊤ ∧
      (∀ j : Fin 4,
        ((2 : ℚ) + 2) / 2 ≤
          (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exDiracNonComplete2 j.val (j.val - k) = 1} +
            #{k ∈ Finset.Icc 1 (2 + 1 - j.val) |
              dyadicCoeff exDiracNonComplete2 (j.val + k) j.val = 1} : ℕ)) ∧
      (woodGraph exDiracNonComplete2).IsHamiltonian := by
  have hdeg : ∀ j : Fin 4,
      ((2 : ℚ) + 2) / 2 ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exDiracNonComplete2 j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (2 + 1 - j.val) |
            dyadicCoeff exDiracNonComplete2 (j.val + k) j.val = 1} : ℕ) := fun j ↦ by
    have hnat : 2 ≤
        #{k ∈ Finset.Icc 1 j.val | dyadicCoeff exDiracNonComplete2 j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (2 + 1 - j.val) |
            dyadicCoeff exDiracNonComplete2 (j.val + k) j.val = 1} := by
      simp only [dyadicCoeff_def]; revert j; decide
    have hq : (2 : ℚ) ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exDiracNonComplete2 j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (2 + 1 - j.val) |
            dyadicCoeff exDiracNonComplete2 (j.val + k) j.val = 1} : ℕ) := by exact_mod_cast hnat
    linarith
  exact ⟨woodGraph_exDiracNonComplete2_ne_top, hdeg,
    isHamiltonian_woodGraph_of_dyadic_degree exDiracNonComplete2 (by decide) hdeg⟩

/-- Every vertex of a Hamiltonian finite simple graph on at least $3$ vertices has degree at least
$2$. -/
theorem two_le_degree_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hH : G.IsHamiltonian)
    (v : V) : 2 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle v
  have hp : c.tail.IsHamiltonian := hc.isHamiltonian_tail
  have hplen : 2 ≤ c.tail.length := by rw [hp.length_eq]; omega
  let u₁ : V := c.snd
  let u₂ : V := c.tail.getVert (c.tail.length - 1)
  have hadj₁ : G.Adj v u₁ := c.adj_snd hc.not_nil
  have hadj₂ : G.Adj v u₂ := by
    have hstep := c.tail.adj_getVert_succ (show c.tail.length - 1 < c.tail.length by omega)
    rw [show c.tail.length - 1 + 1 = c.tail.length by omega,
      SimpleGraph.Walk.getVert_length] at hstep
    exact hstep.symm
  have hne : u₁ ≠ u₂ := fun heq ↦ by
    have hu₁ : c.tail.getVert 0 = u₁ := SimpleGraph.Walk.getVert_zero c.tail
    have hinj := hp.isPath.getVert_injOn (Nat.zero_le c.tail.length)
      (show c.tail.length - 1 ≤ c.tail.length by omega) (hu₁.trans heq)
    omega
  have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl; exacts [hadj₁, hadj₂]
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
  exact Finset.card_le_card hsub

/-- **Independent-set obstruction to Hamiltonicity**: if a finite simple graph `G` on at least $2$
vertices contains an independent set `B` with `Fintype.card V < 2 * #B`, then `G` is not
Hamiltonian. -/
theorem not_isHamiltonian_of_independent_gt_half {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) {B : Finset V}
    (hind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) (hgt : Fintype.card V < 2 * #B) :
    ¬ G.IsHamiltonian := by
  intro hH
  set N := Fintype.card V
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b₀, _⟩ := Finset.card_pos.mp (show 0 < #B by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle b₀
  have hlen : c.length = N := hc.length_eq
  let f : Fin N → V := fun i ↦ c.getVert i.val
  have hsurj : Function.Surjective f := fun v ↦ by
    obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hc.mem_support v)
    rw [hlen] at hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact ⟨⟨k, hlt⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, by simp [f, ← hlen]⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, Fintype.card_fin N⟩
  let succMod : Fin N → Fin N := fun i ↦
    ⟨if i.val + 1 < N then i.val + 1 else 0, by split_ifs <;> omega⟩
  have hsucc_inj : Function.Injective succMod := fun i j hij ↦ by
    have hval := congrArg Fin.val hij; dsimp [succMod] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  have hadj_step : ∀ i : Fin N, G.Adj (f i) (f (succMod i)) := fun i ↦ by
    have hstep := c.adj_getVert_succ (show i.val < c.length by omega)
    dsimp [f, succMod]; split_ifs with hlt
    · exact hstep
    · rw [SimpleGraph.Walk.getVert_zero]
      rwa [show i.val + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at hstep
  let I : Finset (Fin N) := Finset.univ.filter fun i ↦ f i ∈ B
  have hcardI : #I = #B := Finset.card_bij (fun i _ ↦ f i)
    (fun _ hi ↦ (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ hbij.1 h) fun v hv ↦ by
      obtain ⟨i, rfl⟩ := hbij.2 v; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩, rfl⟩
  let J : Finset (Fin N) := I.map ⟨succMod, hsucc_inj⟩
  have hdisj : Disjoint I J := Finset.disjoint_left.mpr fun x hxI hxJ ↦ by
    obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hxJ
    exact hind (f i) (Finset.mem_filter.mp hiI).2 (f (succMod i))
      (Finset.mem_filter.mp hxI).2 (hadj_step i)
  have hunion : #(I ∪ J) ≤ N := (Finset.card_le_univ (I ∪ J)).trans_eq (Fintype.card_fin N)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hcardI] at hunion; omega

/-- Exponent tuple $(3, 0)$ of $\xi_1^3 \in \mathcal{A}_*(1)$, whose Wood graph is the $3$-vertex
path $1 - 2 - 4$. -/
def exCounterexampleOne : TruncatedExp 1
  | ⟨0, _⟩ => ⟨3, by norm_num⟩
  | ⟨1, _⟩ => ⟨0, by norm_num⟩

lemma exCounterexampleOne_def (i : Fin 2) :
    exCounterexampleOne i =
      match i with | ⟨0, _⟩ => ⟨3, by norm_num⟩ | ⟨1, _⟩ => ⟨0, by norm_num⟩ := by rfl

@[simp] theorem truncMonomial_exCounterexampleOne :
    truncMonomial 1 exCounterexampleOne = xiTrunc 1 1 ^ 3 := by
  rw [truncMonomial_def, Fin.prod_univ_two]; simp [exCounterexampleOne_def]

/-- Counterexample at $n = 1$ to the literal $n / 2$ threshold: $\xi_1^3 \in \mathcal{A}_*(1)$
satisfies $\deg(2^j) \ge 1 / 2$ at every vertex $2^j$ ($j \in \mathrm{Fin}\,3$), yet its Wood graph
is not Hamiltonian. -/
theorem thm_ham_literal_counterexample_one :
    0 < (1 : ℕ) ∧
      (∀ j : Fin (1 + 2),
        (1 : ℚ) / 2 ≤
          (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exCounterexampleOne j.val (j.val - k) = 1} +
            #{k ∈ Finset.Icc 1 (1 + 1 - j.val) |
              dyadicCoeff exCounterexampleOne (j.val + k) j.val = 1} : ℕ)) ∧
      ¬ (woodGraph exCounterexampleOne).IsHamiltonian := by
  refine ⟨by decide, fun j ↦ ?_, fun hH ↦ ?_⟩
  · have hnat : 1 ≤
        #{k ∈ Finset.Icc 1 j.val | dyadicCoeff exCounterexampleOne j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (1 + 1 - j.val) |
            dyadicCoeff exCounterexampleOne (j.val + k) j.val = 1} := by
      simp only [dyadicCoeff_def]; revert j; decide
    have hq : (1 : ℚ) ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exCounterexampleOne j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (1 + 1 - j.val) |
            dyadicCoeff exCounterexampleOne (j.val + k) j.val = 1} : ℕ) := by exact_mod_cast hnat
    linarith
  · have hdeg := two_le_degree_of_isHamiltonian (by rw [card_woodVertex]) hH (woodVert 1 0)
    rw [degree_woodGraph_woodVert] at hdeg; simp only [dyadicCoeff_def] at hdeg
    exact absurd hdeg (by decide)

/-- Exponent tuple $(2, 3, 3, 1)$ of $\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in \mathcal{A}_*(3)$, whose
Wood graph on $\{1, 2, 4, 8, 16\}$ is isomorphic to $K_{2, 3}$. -/
def exK23Three : TruncatedExp 3
  | ⟨0, _⟩ => ⟨2, by norm_num⟩
  | ⟨1, _⟩ => ⟨3, by norm_num⟩
  | ⟨2, _⟩ => ⟨3, by norm_num⟩
  | ⟨3, _⟩ => ⟨1, by norm_num⟩

lemma exK23Three_def (i : Fin 4) :
    exK23Three i =
      match i with
      | ⟨0, _⟩ => ⟨2, by norm_num⟩
      | ⟨1, _⟩ => ⟨3, by norm_num⟩
      | ⟨2, _⟩ => ⟨3, by norm_num⟩
      | ⟨3, _⟩ => ⟨1, by norm_num⟩ := by rfl

@[simp] theorem truncMonomial_exK23Three :
    truncMonomial 3 exK23Three =
      xiTrunc 3 1 ^ 2 * xiTrunc 3 2 ^ 3 * xiTrunc 3 3 ^ 3 * xiTrunc 3 4 := by
  rw [truncMonomial_def, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [exK23Three_def, mul_assoc]

/-- Explicit graph isomorphism identifying `SimpleGraph.k23Graph` ($K_{2, 3}$ on `Fin 5`) with
Wood's graph of $\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in \mathcal{A}_*(3)$ via $j \mapsto 2^j$. -/
def woodGraphK23ThreeIso : SimpleGraph.k23Graph ≃g woodGraph exK23Three where
  toEquiv := (woodVertOrderIso 3).toEquiv
  map_rel_iff' {u v} := by
    rw [show (woodVertOrderIso 3).toEquiv u = woodVert 3 u from woodVertOrderIso_apply 3 u,
      show (woodVertOrderIso 3).toEquiv v = woodVert 3 v from woodVertOrderIso_apply 3 v,
      woodGraph_adj_woodVert, dyadicCoeff_def, SimpleGraph.k23Graph_adj]
    revert u v; decide

lemma woodGraphK23ThreeIso_def :
    woodGraphK23ThreeIso.toEquiv = (woodVertOrderIso 3).toEquiv := by rfl

@[simp] theorem woodGraphK23ThreeIso_apply (j : Fin 5) :
    woodGraphK23ThreeIso j = woodVert 3 j := woodVertOrderIso_apply 3 j

@[simp] theorem woodGraphK23ThreeIso_symm_apply (v : WoodVertex 3) :
    woodGraphK23ThreeIso.symm v = woodVertIdx v := by rw [woodVertIdx_def]; rfl

/-- Wood's graph of $\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in \mathcal{A}_*(3)$ ($K_{2, 3}$) is connected.
-/
theorem connected_woodGraph_exK23Three : (woodGraph exK23Three).Connected := by
  have hreach : ∀ v : WoodVertex 3, (woodGraph exK23Three).Reachable (woodVert 3 0) v := fun v ↦ by
    have hadj : ∀ {a b : Fin 5}, SimpleGraph.k23Graph.Adj a b →
        (woodGraph exK23Three).Adj (woodVert 3 a) (woodVert 3 b) := fun hab ↦ by
      simpa using woodGraphK23ThreeIso.map_adj_iff.mpr hab
    rw [← woodVert_woodVertIdx v]; generalize woodVertIdx v = j
    fin_cases j
    · exact .refl _
    · exact (SimpleGraph.Adj.reachable (hadj (b := 2) (by decide))).trans
        (SimpleGraph.Adj.reachable (hadj (by decide)))
    · exact SimpleGraph.Adj.reachable (hadj (by decide))
    · exact SimpleGraph.Adj.reachable (hadj (by decide))
    · exact SimpleGraph.Adj.reachable (hadj (by decide))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Counterexample at $n = 3$ to the literal $n / 2$ threshold: $\xi_1^2 \xi_2^3 \xi_3^3 \xi_4 \in
\mathcal{A}_*(3)$ has connected Wood graph isomorphic to $K_{2, 3}$ with vertex degrees
$3, 3, 2, 2, 2 \ge 3 / 2$, yet `woodGraph exK23Three` is not Hamiltonian. -/
theorem thm_ham_literal_counterexample_three_k23 :
    0 < (3 : ℕ) ∧
      (woodGraph exK23Three).Connected ∧
      (∀ j : Fin (3 + 2),
        (3 : ℚ) / 2 ≤
          (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exK23Three j.val (j.val - k) = 1} +
            #{k ∈ Finset.Icc 1 (3 + 1 - j.val) |
              dyadicCoeff exK23Three (j.val + k) j.val = 1} : ℕ)) ∧
      ¬ (woodGraph exK23Three).IsHamiltonian := by
  refine ⟨by decide, connected_woodGraph_exK23Three, fun j ↦ ?_, ?_⟩
  · have hnat : 2 ≤
        #{k ∈ Finset.Icc 1 j.val | dyadicCoeff exK23Three j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (3 + 1 - j.val) | dyadicCoeff exK23Three (j.val + k) j.val = 1} := by
      simp only [dyadicCoeff_def]; revert j; decide
    have hq : (2 : ℚ) ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff exK23Three j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (3 + 1 - j.val) |
            dyadicCoeff exK23Three (j.val + k) j.val = 1} : ℕ) := by exact_mod_cast hnat
    linarith
  · let B : Finset (WoodVertex 3) :=
      ({2, 3, 4} : Finset (Fin 5)).map ⟨woodVert 3, woodVert_injective 3⟩
    refine not_isHamiltonian_of_independent_gt_half (by rw [card_woodVertex]; decide)
      (B := B) ?_ ?_
    · simp only [B, Finset.mem_map, Function.Embedding.coeFn_mk, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, woodGraph_adj_woodVert, dyadicCoeff_def]
      decide
    · rw [card_woodVertex, Finset.card_map]; decide

private def splitCounterexampleGraph (n : ℕ) : SimpleGraph (WoodVertex n) where
  Adj u v := u ≠ v ∧ ((woodVertIdx u).val < (n + 1) / 2 ∨ (woodVertIdx v).val < (n + 1) / 2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma split_degree_ge_half {n : ℕ} (j : Fin (n + 2)) :
    (n + 1) / 2 ≤ ((woodExpEquivGraph n |>.symm (splitCounterexampleGraph n) |> woodGraph).degree
      (woodVert n j)) := by
  set s := (n + 1) / 2
  set r := (woodExpEquivGraph n).symm (splitCounterexampleGraph n)
  have hr : woodGraph r = splitCounterexampleGraph n := woodGraph_woodExpEquivGraph_symm n _
  rw [← (woodGraph r).card_neighborFinset_eq_degree]
  by_cases hj : j.val < s
  · have hsub : (Finset.univ.erase (woodVert n j)) ⊆ (woodGraph r).neighborFinset (woodVert n j) :=
      fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset, hr]
        exact ⟨(Finset.mem_erase.mp hw).1.symm, .inl (by simpa using hj)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_woodVertex] at hcard
    omega
  · let f : Fin s → WoodVertex n := fun k ↦ woodVert n ⟨k.val, by have := k.isLt; omega⟩
    have hfinj : Function.Injective f := fun a b hab ↦ Fin.ext (Fin.mk.inj (woodVert_inj.mp hab))
    have hsub : (Finset.univ : Finset (Fin s)).image f ⊆
        (woodGraph r).neighborFinset (woodVert n j) := fun w hw ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
      rw [SimpleGraph.mem_neighborFinset, hr]
      have hk : k.val < s := k.isLt
      refine ⟨fun heq ↦ ?_, .inr (by dsimp [f]; rw [woodVertIdx_woodVert]; exact hk)⟩
      have hjeq : j.val = k.val := congrArg Fin.val (woodVert_inj.mp heq); omega
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard

/-- **Counterexamples in every positive dimension $n > 0$**: for every $n > 0$, there exists a
monomial exponent tuple $r \in E(n)$ satisfying the printed $n / 2$ dyadic degree inequality at
every vertex $2^j$ ($0 \le j \le n + 1$) whose Wood graph `woodGraph r` is not Hamiltonian. -/
theorem thm_ham_literal_counterexample_all_pos {n : ℕ} (hn : 0 < n) :
    ∃ r : TruncatedExp n,
      (∀ j : Fin (n + 2),
        (n : ℚ) / 2 ≤
          (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
            #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} : ℕ)) ∧
      ¬ (woodGraph r).IsHamiltonian := by
  set s := (n + 1) / 2
  let r : TruncatedExp n := (woodExpEquivGraph n).symm (splitCounterexampleGraph n)
  have hr : woodGraph r = splitCounterexampleGraph n := woodGraph_woodExpEquivGraph_symm n _
  refine ⟨r, fun j ↦ ?_, ?_⟩
  · have hs_deg : s ≤ (woodGraph r).degree (woodVert n j) := split_degree_ge_half j
    rw [degree_woodGraph_woodVert, Nat.add_comm] at hs_deg
    have hq1 : (n : ℚ) ≤ 2 * (s : ℚ) := by exact_mod_cast (show n ≤ 2 * s by omega)
    have hq2 : (s : ℚ) ≤
        (#{k ∈ Finset.Icc 1 j.val | dyadicCoeff r j.val (j.val - k) = 1} +
          #{k ∈ Finset.Icc 1 (n + 1 - j.val) | dyadicCoeff r (j.val + k) j.val = 1} : ℕ) := by
      exact_mod_cast hs_deg
    linarith
  · let B : Finset (WoodVertex n) := Finset.univ.filter fun v ↦ s ≤ (woodVertIdx v).val
    have hind : ∀ u ∈ B, ∀ v ∈ B, ¬ (woodGraph r).Adj u v := fun u hu v hv hadj ↦ by
      rw [hr] at hadj
      have hu' : s ≤ (woodVertIdx u).val := (Finset.mem_filter.mp hu).2
      have hv' : s ≤ (woodVertIdx v).val := (Finset.mem_filter.mp hv).2
      rcases hadj.2 with hlt | hlt <;> omega
    have hcardB : #B = n + 2 - s := by
      rw [← Fintype.card_fin (n + 2 - s), ← Finset.card_univ]; symm
      refine Finset.card_bij (fun k _ ↦ woodVert n ⟨s + k.val, by have := k.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun _ _ _ _ hab ↦ Fin.ext (by have := Fin.mk.inj (woodVert_inj.mp hab); omega))
        fun v hv ↦ ?_
      have hv_ge : s ≤ (woodVertIdx v).val := (Finset.mem_filter.mp hv).2
      have hv_lt : (woodVertIdx v).val < n + 2 := (woodVertIdx v).isLt
      refine ⟨⟨(woodVertIdx v).val - s, by omega⟩, Finset.mem_univ _, ?_⟩
      conv_rhs => rw [← woodVert_woodVertIdx v]
      exact congrArg (woodVert n) (Fin.ext (by dsimp; omega))
    refine not_isHamiltonian_of_independent_gt_half (by rw [card_woodVertex]; omega) hind ?_
    rw [card_woodVertex, hcardB]; omega

/-! ### 3. Uniqueness and Divisibility Criterion for Directed Hamilton Paths -/

/-- The canonical ascending power-of-two vertex list $[2^0, 2^1, \dots, 2^{n+1}]$ in
`WoodVertex n`. -/
def ascendingWoodPath (n : ℕ) : List (WoodVertex n) := List.ofFn (woodVert n)

lemma ascendingWoodPath_def (n : ℕ) : ascendingWoodPath n = List.ofFn (woodVert n) := by rfl

@[simp, grind =] theorem length_ascendingWoodPath (n : ℕ) :
    (ascendingWoodPath n).length = n + 2 := by rw [ascendingWoodPath_def, List.length_ofFn]

/-- `ascendingWoodPath n` is nonempty for every $n \ge 0$. -/
theorem ascendingWoodPath_ne_nil (n : ℕ) : ascendingWoodPath n ≠ [] :=
  List.ne_nil_of_length_pos (by simp)

@[simp, grind =] theorem getElem_ascendingWoodPath (n : ℕ) (i : ℕ)
    (hi : i < (ascendingWoodPath n).length) :
    (ascendingWoodPath n)[i]'hi = woodVert n ⟨i, by simpa using hi⟩ := by
  simp only [ascendingWoodPath_def, List.getElem_ofFn]

/-- `ascendingWoodPath n` contains no duplicate vertices. -/
theorem nodup_ascendingWoodPath (n : ℕ) : (ascendingWoodPath n).Nodup := by
  rw [ascendingWoodPath_def]; exact List.nodup_ofFn.mpr (woodVert_injective n)

@[simp] theorem mem_ascendingWoodPath (n : ℕ) (v : WoodVertex n) : v ∈ ascendingWoodPath n := by
  rw [ascendingWoodPath_def, List.mem_ofFn]; exact ⟨woodVertIdx v, woodVert_woodVertIdx v⟩

@[simp] theorem head?_ascendingWoodPath (n : ℕ) :
    (ascendingWoodPath n).head? = some (woodVert n 0) := by
  rw [List.head?_eq_some_head (ascendingWoodPath_ne_nil n), List.head_eq_getElem_zero]; simp

@[simp] theorem getLast?_ascendingWoodPath (n : ℕ) :
    (ascendingWoodPath n).getLast? = some (woodVert n (Fin.last (n + 1))) := by
  rw [List.getLast?_eq_some_getLast (ascendingWoodPath_ne_nil n), List.getLast_eq_getElem]
  simp [Fin.last]

private lemma strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f)
    (i : Fin m) : f i = i := by
  have hstep : ∀ (d k : ℕ) (hkd : k + d < m),
      (f ⟨k, by omega⟩).val + d ≤ (f ⟨k + d, hkd⟩).val := fun d ↦ by
    induction d with
    | zero => intro k hkd; simp
    | succ d ih =>
      intro k hkd
      have hprev := ih k (by omega)
      have hlt : (f ⟨k + d, by omega⟩).val < (f ⟨k + (d + 1), hkd⟩).val :=
        hf (show (⟨k + d, by omega⟩ : Fin m) < ⟨k + (d + 1), hkd⟩ by
          change k + d < k + (d + 1); omega)
      omega
  have hlow : i.val ≤ (f i).val := hf.id_le i
  have hhigh := hstep (m - 1 - i.val) i.val (by have := i.isLt; omega)
  have hlast_lt : (f ⟨i.val + (m - 1 - i.val), by have := i.isLt; omega⟩).val < m := (f _).isLt
  have hi_eq : (⟨i.val, by have := i.isLt; omega⟩ : Fin m) = i := rfl
  rw [hi_eq] at hhigh; exact Fin.ext (by omega)

/-- **Uniqueness of the directed Hamilton path**: any directed path $P$ of length $n + 2$ in
`woodDigraph r` is equal to the ascending vertex sequence `ascendingWoodPath n`
($2^0 \to 2^1 \to \dots \to 2^{n+1}$). -/
theorem eq_ascendingWoodPath_of_isDirectedPath_length {n : ℕ} {r : TruncatedExp n}
    {P : List (WoodVertex n)} (hP : (woodDigraph r).IsDirectedPath P) (hlen : P.length = n + 2) :
    P = ascendingWoodPath n := by
  have hpair : P.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp (hP.isChain.imp fun _ _ hadj ↦ woodDigraph_adj_imp_lt hadj)
  let f : Fin (n + 2) → Fin (n + 2) := fun i ↦ woodVertIdx (P[i.val]'(by omega))
  have hf_strict : StrictMono f := fun i j hij ↦
    woodVertIdx_lt_iff.mpr (List.pairwise_iff_getElem.mp hpair i.val j.val
      (by omega) (by omega) hij)
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  have hidx : woodVertIdx (P[i]'hi₁) = ⟨i, by omega⟩ := strictMono_fin_eq_id hf_strict ⟨i, by omega⟩
  rw [getElem_ascendingWoodPath, ← hidx, woodVert_woodVertIdx]

/-- Exponent tuple $(2^{n+1} - 1, 0, \dots, 0) \in E(n)$ of the monomial
$\xi_1^{2^{n+1}-1} \in \mathcal{A}_*(n)$ whose Wood digraph is the ascending Hamilton path
$2^0 \to 2^1 \to \dots \to 2^{n+1}$. -/
def hamPathExp (n : ℕ) : TruncatedExp n :=
  fun i ↦ if h : i = 0 then
      ⟨2 ^ (n + 1) - 1, by subst h; exact Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one⟩ else 0

lemma hamPathExp_def (n : ℕ) :
    hamPathExp n = fun i ↦ if h : i = 0 then
      ⟨2 ^ (n + 1) - 1, by subst h; exact Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one⟩ else 0 := by
  rfl

@[simp] theorem truncMonomial_hamPathExp (n : ℕ) :
    truncMonomial n (hamPathExp n) = xiTrunc n 1 ^ (2 ^ (n + 1) - 1) := by
  rw [truncMonomial_def, Finset.prod_eq_single 0]
  · simp [hamPathExp_def]
  · intro i _ hne; simp [hamPathExp_def, hne]
  · exact fun hnot ↦ (hnot (Finset.mem_univ 0)).elim

/-- Divisibility of a truncated Milnor monomial `truncMonomial n r` by $\xi_1^{2^{n+1}-1}$ in
$\mathcal{A}_*(n)$ holds if and only if $(r_0).\mathrm{val} = 2^{n+1} - 1$. -/
theorem xiTrunc_one_pow_two_pow_sub_one_dvd_iff {n : ℕ} (r : TruncatedExp n) :
    xiTrunc n 1 ^ (2 ^ (n + 1) - 1) ∣ truncMonomial n r ↔ (r 0).val = 2 ^ (n + 1) - 1 := by
  rw [← truncMonomial_hamPathExp, truncMonomial_dvd_iff]
  refine ⟨fun h ↦ ?_, fun h0 i ↦ ?_⟩
  · have hle : (hamPathExp n 0).val ≤ (r 0).val := h 0
    simp only [hamPathExp_def, ↓reduceDIte] at hle
    have hlt : (r 0).val < 2 ^ (n + 1) := by simpa using (r 0).isLt
    omega
  · by_cases hi : i = 0 <;> [subst hi; skip] <;> simp [hamPathExp_def, *]

/-- `ascendingWoodPath n` ($2^0 \to 2^1 \to \dots \to 2^{n+1}$) is a directed path in
`woodDigraph r` if and only if $(r_0).\mathrm{val} = 2^{n+1} - 1$. -/
theorem isDirectedPath_ascendingWoodPath_iff {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsDirectedPath (ascendingWoodPath n) ↔ (r 0).val = 2 ^ (n + 1) - 1 := by
  rw [Digraph.isDirectedPath_iff]
  refine ⟨fun ⟨_, _, hchain⟩ ↦ ?_,
    fun h0 ↦ ⟨ascendingWoodPath_ne_nil n, nodup_ascendingWoodPath n, ?_⟩⟩
  · have hstep : ∀ q ∈ Finset.range (n + 1), dyadicCoeff r (q + 1) q = 1 := fun q hq ↦ by
      rw [Finset.mem_range] at hq
      have hadj := List.isChain_iff_getElem.mp hchain q (by simp; omega)
      simp only [getElem_ascendingWoodPath, woodDigraph_adj_woodVert] at hadj; exact hadj.2
    have hexp := exp_val_eq_sum_dyadicCoeff_range r 0
    simp only [Fin.val_zero, Nat.sub_zero, add_zero] at hexp
    have hsum : (∑ q ∈ Finset.range (n + 1), dyadicCoeff r (q + 1) q * 2 ^ q) =
        ∑ q ∈ Finset.range (n + 1), 2 ^ q :=
      Finset.sum_congr rfl fun q hq ↦ by rw [hstep q hq, one_mul]
    have hgeom : ∀ k : ℕ, (∑ q ∈ Finset.range k, 2 ^ q) = 2 ^ k - 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; omega
    rw [hexp, hsum, hgeom]
  · rw [List.isChain_iff_getElem]; intro i hi
    rw [length_ascendingWoodPath] at hi
    simp only [getElem_ascendingWoodPath, woodDigraph_adj_woodVert]
    refine ⟨by change i < i + 1; omega, ?_⟩
    rw [dyadicCoeff_eq_one_iff (by omega) (by omega)]
    have hidx : (⟨i + 1 - i - 1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
    rw [hidx, h0, Nat.testBit_two_pow_sub_one]; simp only [decide_eq_true_eq]; omega

/-- `woodDigraph r` admits a directed Hamilton path if and only if `ascendingWoodPath n` is a
directed path in `woodDigraph r`. -/
theorem hasDirectedHamiltonPath_woodDigraph_iff_ascendingWoodPath {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).HasDirectedHamiltonPath ↔
      (woodDigraph r).IsDirectedPath (ascendingWoodPath n) := by
  rw [Digraph.hasDirectedHamiltonPath_iff]
  refine ⟨fun ⟨_, ψ, hψ⟩ ↦ ?_, fun hpath ↦ ⟨inferInstance, ?_⟩⟩
  · let P : List (WoodVertex n) := List.ofFn ψ
    have hlen : P.length = n + 2 := by rw [List.length_ofFn, card_woodVertex]
    have hP : (woodDigraph r).IsDirectedPath P := by
      refine Digraph.isDirectedPath_iff.mpr ⟨List.ne_nil_of_length_pos (by omega),
        List.nodup_ofFn.mpr ψ.injective, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
      rw [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_ofFn]; exact hψ i hi
    rwa [eq_ascendingWoodPath_of_isDirectedPath_length hP hlen] at hP
  · refine ⟨(finCongr (card_woodVertex n)).trans (woodVertOrderIso n).toEquiv, fun i hi ↦ ?_⟩
    have hi' : i + 1 < n + 2 := by rwa [card_woodVertex] at hi
    have hadj := List.isChain_iff_getElem.mp hpath.isChain i (by simp [hi'])
    simpa [finCongr_apply, Fin.cast_mk] using hadj

/-- `woodDigraph r` admits a directed Hamilton path if and only if $(r_0).\mathrm{val} =
2^{n+1} - 1$. -/
theorem hasDirectedHamiltonPath_woodDigraph_iff_exp_zero {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).HasDirectedHamiltonPath ↔ (r 0).val = 2 ^ (n + 1) - 1 := by
  rw [hasDirectedHamiltonPath_woodDigraph_iff_ascendingWoodPath,
    isDirectedPath_ascendingWoodPath_iff]

/-- **Algebraic characterization of directed Hamilton paths in Wood digraphs**: for every $n \ge 0$
and $r \in E(n)$, Yearwood's digraph `woodDigraph r` has a directed Hamilton path if and only if
$\xi_1^{2^{n+1}-1}$ divides `truncMonomial n r` in $\mathcal{A}_*(n)$. -/
theorem hasDirectedHamiltonPath_woodDigraph_iff {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).HasDirectedHamiltonPath ↔
      xiTrunc n 1 ^ (2 ^ (n + 1) - 1) ∣ truncMonomial n r := by
  rw [hasDirectedHamiltonPath_woodDigraph_iff_exp_zero, xiTrunc_one_pow_two_pow_sub_one_dvd_iff]

/-- Because `woodDigraph r` is acyclic on a finite nonempty vertex carrier, `woodDigraph r` is
unilateral if and only if it admits a directed Hamilton path. -/
theorem isUnilateral_woodDigraph_iff_hasDirectedHamiltonPath {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsUnilateral ↔ (woodDigraph r).HasDirectedHamiltonPath :=
  (isAcyclic_woodDigraph r).isUnilateral_iff_hasDirectedHamiltonPath

/-- Unilaterality of `woodDigraph r` is equivalent to divisibility of `truncMonomial n r` by
$\xi_1^{2^{n+1}-1}$ in $\mathcal{A}_*(n)$. -/
theorem isUnilateral_woodDigraph_iff_xiTrunc_pow_dvd {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsUnilateral ↔ xiTrunc n 1 ^ (2 ^ (n + 1) - 1) ∣ truncMonomial n r := by
  rw [isUnilateral_woodDigraph_iff_hasDirectedHamiltonPath, hasDirectedHamiltonPath_woodDigraph_iff]

/-! ### 4. Concrete Hamilton Cycle and Directed Hamilton Path Examples in $\mathcal{A}_*(3)$ -/

/-- Exponent tuple $(6, 6, 1, 1)$ of $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$. -/
def exHam3 : TruncatedExp 3
  | ⟨0, _⟩ => ⟨6, by norm_num⟩
  | ⟨1, _⟩ => ⟨6, by norm_num⟩
  | ⟨2, _⟩ => ⟨1, by norm_num⟩
  | ⟨3, _⟩ => ⟨1, by norm_num⟩

lemma exHam3_def (i : Fin 4) :
    exHam3 i =
      match i with
      | ⟨0, _⟩ => ⟨6, by norm_num⟩
      | ⟨1, _⟩ => ⟨6, by norm_num⟩
      | ⟨2, _⟩ => ⟨1, by norm_num⟩
      | ⟨3, _⟩ => ⟨1, by norm_num⟩ := by rfl

@[simp] theorem truncMonomial_exHam3 :
    truncMonomial 3 exHam3 =
      xiTrunc 3 1 ^ 6 * xiTrunc 3 2 ^ 6 * xiTrunc 3 3 * xiTrunc 3 4 := by
  rw [truncMonomial_def, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [exHam3_def, mul_assoc]

/-- The $10$ dyadic expansion coefficients $a_{p, q}$ ($0 \le q < p \le 4$) of
$\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$. -/
theorem dyadicCoeff_exHam3 :
    dyadicCoeff exHam3 4 3 = 0 ∧ dyadicCoeff exHam3 3 2 = 1 ∧
      dyadicCoeff exHam3 2 1 = 1 ∧ dyadicCoeff exHam3 1 0 = 0 ∧
      dyadicCoeff exHam3 4 2 = 1 ∧ dyadicCoeff exHam3 3 1 = 1 ∧
      dyadicCoeff exHam3 2 0 = 0 ∧ dyadicCoeff exHam3 4 1 = 0 ∧
      dyadicCoeff exHam3 3 0 = 1 ∧ dyadicCoeff exHam3 4 0 = 1 := by
  simp only [dyadicCoeff_def]; decide

/-- In-degrees and out-degrees of the $5$ vertices $1, 2, 4, 8, 16$ in
$(\xi_1^6 \xi_2^6 \xi_3 \xi_4)^{\mathrm{dir}}$: $(0, 2), (0, 2), (1, 2), (3, 0), (2, 0)$. -/
theorem inDegree_and_outDegree_exHam3 :
    ((woodDigraph exHam3).inDegree (woodVert 3 0) = 0 ∧
      (woodDigraph exHam3).outDegree (woodVert 3 0) = 2) ∧
    ((woodDigraph exHam3).inDegree (woodVert 3 1) = 0 ∧
      (woodDigraph exHam3).outDegree (woodVert 3 1) = 2) ∧
    ((woodDigraph exHam3).inDegree (woodVert 3 2) = 1 ∧
      (woodDigraph exHam3).outDegree (woodVert 3 2) = 2) ∧
    ((woodDigraph exHam3).inDegree (woodVert 3 3) = 3 ∧
      (woodDigraph exHam3).outDegree (woodVert 3 3) = 0) ∧
    ((woodDigraph exHam3).inDegree (woodVert 3 4) = 2 ∧
      (woodDigraph exHam3).outDegree (woodVert 3 4) = 0) := by
  simp only [inDegree_woodDigraph_woodVert, outDegree_woodDigraph_woodVert, dyadicCoeff_def]; decide

/-- Undirected degrees $(2, 2, 3, 3, 2)$ of the $5$ vertices $1, 2, 4, 8, 16$ in Wood's graph of
$\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$. -/
theorem degree_woodGraph_exHam3 :
    (woodGraph exHam3).degree (woodVert 3 0) = 2 ∧
      (woodGraph exHam3).degree (woodVert 3 1) = 2 ∧
      (woodGraph exHam3).degree (woodVert 3 2) = 3 ∧
      (woodGraph exHam3).degree (woodVert 3 3) = 3 ∧
      (woodGraph exHam3).degree (woodVert 3 4) = 2 := by
  simp only [degree_woodGraph_woodVert, dyadicCoeff_def]; decide

/-- The five consecutive undirected edges of the cycle $2^1, 2^2, 2^4, 2^0, 2^3, 2^1$ in
`woodGraph exHam3`. -/
theorem adj_woodGraph_exHam3_cycle :
    (woodGraph exHam3).Adj (woodVert 3 1) (woodVert 3 2) ∧
      (woodGraph exHam3).Adj (woodVert 3 2) (woodVert 3 4) ∧
      (woodGraph exHam3).Adj (woodVert 3 4) (woodVert 3 0) ∧
      (woodGraph exHam3).Adj (woodVert 3 0) (woodVert 3 3) ∧
      (woodGraph exHam3).Adj (woodVert 3 3) (woodVert 3 1) := by
  simp only [woodGraph_adj_woodVert, dyadicCoeff_def]; decide

/-- The closed walk $2^1 \to 2^2 \to 2^4 \to 2^0 \to 2^3 \to 2^1$ ($2, 4, 16, 1, 8, 2$) in Wood's
graph of $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$. -/
def exHam3Cycle : (woodGraph exHam3).Walk (woodVert 3 1) (woodVert 3 1) :=
  .cons adj_woodGraph_exHam3_cycle.1 <| .cons adj_woodGraph_exHam3_cycle.2.1 <|
    .cons adj_woodGraph_exHam3_cycle.2.2.1 <| .cons adj_woodGraph_exHam3_cycle.2.2.2.1 <|
      .cons adj_woodGraph_exHam3_cycle.2.2.2.2 .nil

lemma exHam3Cycle_def :
    exHam3Cycle =
      SimpleGraph.Walk.cons adj_woodGraph_exHam3_cycle.1
        (.cons adj_woodGraph_exHam3_cycle.2.1
          (.cons adj_woodGraph_exHam3_cycle.2.2.1
            (.cons adj_woodGraph_exHam3_cycle.2.2.2.1
              (.cons adj_woodGraph_exHam3_cycle.2.2.2.2 .nil)))) := by rfl

@[simp] theorem support_exHam3Cycle :
    exHam3Cycle.support =
      [woodVert 3 1, woodVert 3 2, woodVert 3 4, woodVert 3 0, woodVert 3 3, woodVert 3 1] := by
  rfl

/-- `exHam3Cycle` ($2^1, 2^2, 2^4, 2^0, 2^3, 2^1$) is a Hamiltonian cycle in `woodGraph exHam3`. -/
theorem isHamiltonianCycle_exHam3Cycle : exHam3Cycle.IsHamiltonianCycle := by
  refine SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, ?_⟩
  · rw [exHam3Cycle_def, SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
      woodVert_inj]
    decide
  · rw [card_woodVertex]; rfl

/-- Wood's graph of $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$ is Hamiltonian. -/
theorem isHamiltonian_woodGraph_exHam3 : (woodGraph exHam3).IsHamiltonian :=
  isHamiltonianCycle_exHam3Cycle.isHamiltonian

/-- For $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$, vertex $2^0 = 1$ has degree
$2 < (3 + 2) / 2$, so `woodGraph exHam3` falls below the repaired Dirac threshold yet is
Hamiltonian. -/
theorem exHam3_degree_zero_lt_repaired_threshold :
    ((woodGraph exHam3).degree (woodVert 3 0) : ℚ) < ((3 : ℚ) + 2) / 2 ∧
      (woodGraph exHam3).IsHamiltonian :=
  ⟨by rw [degree_woodGraph_exHam3.1]; norm_num, isHamiltonian_woodGraph_exHam3⟩

/-- Yearwood's digraph of $\xi_1^6 \xi_2^6 \xi_3 \xi_4 \in \mathcal{A}_*(3)$ does not contain a
directed Hamilton path ($r_1 = 6 \ne 15$). -/
theorem not_hasDirectedHamiltonPath_woodDigraph_exHam3 :
    ¬ (woodDigraph exHam3).HasDirectedHamiltonPath := by
  rw [hasDirectedHamiltonPath_woodDigraph_iff_exp_zero]; decide

/-- In Wood's graph of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`), vertex $2^0 = 1$ has
degree $1$. -/
theorem degree_woodGraph_exMult2b_zero :
    (woodGraph exMult2b).degree (woodVert 3 0) = 1 := by
  rw [degree_woodGraph_eq_outDegree_add_inDegree, inDegree_woodDigraph_zero, add_zero,
    Digraph.outDegree_eq_card_filter]
  have hset :
      (Finset.univ.filter fun w : WoodVertex 3 ↦ (woodDigraph exMult2b).Adj (woodVert 3 0) w) =
        {woodVert 3 1} := by
    ext w; rw [← woodVert_woodVertIdx w]; generalize woodVertIdx w = j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      show (woodDigraph exMult2b).Adj (woodVert 3 0) (woodVert 3 j) ↔
        (woodVert 3 0, woodVert 3 j) ∈ (woodDigraph exMult2b).arcSet from
        (Digraph.mem_arcSet_iff (p := (woodVert 3 0, woodVert 3 j))).symm,
      arcSet_woodDigraph_exMult2b]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Finset.mem_singleton, woodVert_inj]
    revert j; decide
  rw [hset, Finset.card_singleton]

/-- Wood's graph of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`) is not Hamiltonian,
since vertex $2^0 = 1$ has degree $1 < 2$. -/
theorem not_isHamiltonian_woodGraph_exMult2b : ¬ (woodGraph exMult2b).IsHamiltonian := fun hH ↦ by
  have hdeg := two_le_degree_of_isHamiltonian (by rw [card_woodVertex]; decide) hH (woodVert 3 0)
  rw [degree_woodGraph_exMult2b_zero] at hdeg; omega

/-- Yearwood's digraph of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ (`exMult2b`) contains a
directed Hamilton path since $\xi_1^{15}$ divides $\xi_1^{15} \xi_3^2$. -/
theorem hasDirectedHamiltonPath_woodDigraph_exMult2b :
    (woodDigraph exMult2b).HasDirectedHamiltonPath := by
  rw [hasDirectedHamiltonPath_woodDigraph_iff]; exact ⟨xiTrunc 3 3 ^ 2, truncMonomial_exMult2b⟩

/-- The ascending sequence $2^0 \to 2^1 \to 2^2 \to 2^3 \to 2^4$ is the unique directed Hamilton
path in $(\xi_1^{15} \xi_3^2)^{\mathrm{dir}} \in \mathcal{A}_*(3)$. -/
theorem unique_directedHamiltonPath_exMult2b :
    (woodDigraph exMult2b).IsDirectedPath (ascendingWoodPath 3) ∧
      ∀ P : List (WoodVertex 3),
        (woodDigraph exMult2b).IsDirectedPath P → P.length = 5 → P = ascendingWoodPath 3 :=
  ⟨(hasDirectedHamiltonPath_woodDigraph_iff_ascendingWoodPath exMult2b).mp
      hasDirectedHamiltonPath_woodDigraph_exMult2b,
    fun _ hP hlen ↦ eq_ascendingWoodPath_of_isDirectedPath_length hP hlen⟩

end Papers.arxiv_2106_03729
