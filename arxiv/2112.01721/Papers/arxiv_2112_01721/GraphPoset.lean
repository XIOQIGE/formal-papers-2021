module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Jen Cheng, Louis Kao, Chih-Wen Weng,
   "Sharp bounds of the $A_\alpha$-spectral radii of mixed trees", arXiv:2112.01721,
   https://arxiv.org/abs/2112.01721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MatrixKelmans
public import PaperLib.LinearAlgebra.Matrix.NonnegEquitable
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2112_01721.Defs

import PaperLib.Analysis.Matrix.SpectralSpread

/-!
# Matrix Preliminaries and the Mixed-Graph Kelmans Poset $\mathcal{G}(n, m)$

This module formalizes the matrix spectral-radius tools (matrix Kelmans monotonicity, block
triangular characteristic polynomials, equitable quotient invariance, and Perron–Frobenius
monotonicity), the structural and degree-sequence properties of the mixed-graph Kelmans
transformation $G_b^a$, the partial order $(\mathcal{G}(n, m), \le)$ on isomorphism classes of
mixed graphs of order $n$ and size $m$, the compatibility between the mixed-graph and matrix
Kelmans transformations on $A_\alpha(G)$, and the monotonicity of $\rho_\alpha$ along
$(\mathcal{G}(n, m), \le)$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Matrix spectral tools:
  `matrix_kelmans_perronRoot_le`, `charpoly_fromBlocks_upper`, `charpoly_fromBlocks_lower`,
  `erratum_lemma_l2_6_counterexample`, `equitableQuotient_perronRoot_eq`,
  `perronRoot_mono_entrywise`, `perronRoot_mono_submatrix`.
* Structural properties of $G_b^a$:
  `kelmansGraph_iso_congr`, `kelmansGraph_swap_iso`, `kelmansGraph_degSeq_ge`,
  `kelmansGraph_degSeq_eq_tfae`, `kelmansGraph_degSeq_eq_iff_iso`,
  `kelmansGraph_iso_iff_neighbors`.
* The Kelmans poset $\mathcal{G}(n, m)$:
  `KelmansStep`, `KelmansLe`, `MixedGraphOfSize`, `mixedGraphIsoSetoid`, `GraphClass`,
  `mkGraphClass`, `graphClassLe`, `instPartialOrderGraphClass`.
* Compatibility with $A_\alpha(G)$ and monotonicity of $\rho_\alpha$:
  `aAlphaMatrix_kelmans_eq`, `aAlphaMatrix_kelmans_params_valid`,
  `erratum_lemma_l2_4_counterexample`, `aAlphaRadius_kelmansGraph_le`,
  `aAlphaRadius_le_of_kelmansLe`, `aAlphaRadiusClass`, `aAlphaRadiusClass_mono`.

## Source correspondence

Corresponds to Section `\label{s2}` and Section `\label{s2.5}` of
`2021_12_3_mixed_tree_spectral-radius.tex` (`arXiv:2112.01721`).

## Formalization notes

See `README.md` (`## Formalization Notes`) (`erratum_lemma_l2_6_counterexample`,
`erratum_lemma_l2_4_counterexample`).
-/

public section

namespace Papers.arxiv_2112_01721

open scoped Matrix BigOperators
open Finset

/-! ### 1. Matrix spectral-radius preliminaries -/

section MatrixPreliminaries

/-- The matrix Kelmans transformation does not decrease the Perron root of a nonnegative matrix. -/
theorem matrix_kelmans_perronRoot_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a b : ι} (hab : a ≠ b) (hcab : C a b = C b a)
    {t s : ι → ℝ} {k : ℝ}
    (hk_lo : max 0 (C b b - C a a) ≤ k) (hk_hi : k ≤ C b b)
    (ht_lo : ∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i)
    (ht_hi : ∀ i, i ≠ a → i ≠ b → t i ≤ C i b)
    (hs_lo : ∀ j, j ≠ a → j ≠ b → max 0 (C b j - C a j) ≤ s j)
    (hs_hi : ∀ j, j ≠ a → j ≠ b → s j ≤ C b j) :
    C.perronRoot ≤ (C.kelmans a b t s k).perronRoot :=
  Matrix.perronRoot_le_kelmans hC hab hcab hk_lo hk_hi ht_lo ht_hi hs_lo hs_hi

/-- Characteristic polynomial of an upper block-triangular matrix. -/
theorem charpoly_fromBlocks_upper {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [CommRing R]
    (M₁ : Matrix ι₁ ι₁ R) (M₂ : Matrix ι₁ ι₂ R) (M₃ : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks M₁ M₂ 0 M₃).charpoly = M₁.charpoly * M₃.charpoly :=
  Matrix.charpoly_fromBlocks_zero₂₁ M₁ M₂ M₃

/-- Characteristic polynomial of a lower block-triangular matrix. -/
theorem charpoly_fromBlocks_lower {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [CommRing R]
    (M₁ : Matrix ι₁ ι₁ R) (M₂ : Matrix ι₂ ι₁ R) (M₃ : Matrix ι₂ ι₂ R) :
    (Matrix.fromBlocks M₁ 0 M₂ M₃).charpoly = M₁.charpoly * M₃.charpoly :=
  Matrix.charpoly_fromBlocks_zero₁₂ M₁ M₂ M₃

/-- Counterexample showing that replacing the second diagonal block `M₃` by the off-diagonal block
`M₂` in the block-triangular characteristic-polynomial formula is false even for nonnegative
matrices whose off-diagonal block is square. -/
theorem erratum_lemma_l2_6_counterexample :
    ∃ (M₁ M₂ M₃ : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i j, 0 ≤ Matrix.fromBlocks M₁ M₂ 0 M₃ i j) ∧
      (Matrix.fromBlocks M₁ M₂ 0 M₃).charpoly ≠ M₁.charpoly * M₂.charpoly ∧
      (∀ i j, 0 ≤ Matrix.fromBlocks M₁ 0 M₂ M₃ i j) ∧
      (Matrix.fromBlocks M₁ 0 M₂ M₃).charpoly ≠ M₁.charpoly * M₂.charpoly := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X - 1 := by
    simp [Matrix.charpoly, Matrix.charmatrix]
  refine ⟨0, 1, 0, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Subsingleton.elim i j]
  · intro h
    rw [Matrix.charpoly_fromBlocks_zero₂₁, h0, h1] at h
    have heval := congrArg (Polynomial.eval (1 : ℝ)) h
    norm_num at heval
  · intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Subsingleton.elim i j]
  · intro h
    rw [Matrix.charpoly_fromBlocks_zero₁₂, h0, h1] at h
    have heval := congrArg (Polynomial.eval (1 : ℝ)) h
    norm_num at heval

/-- A nonnegative matrix and any surjective equitable quotient matrix share the same Perron root. -/
theorem equitableQuotient_perronRoot_eq {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {π : n → k} (hπ : Function.Surjective π) {Q : Matrix k k ℝ} {M : Matrix n n ℝ}
    (h : Matrix.IsEquitablePartition π Q M) (hM : ∀ i j, 0 ≤ M i j) :
    M.perronRoot = Q.perronRoot :=
  h.perronRoot_eq hπ hM

/-- Entrywise monotonicity of the Perron root for nonnegative matrices of the same size. -/
theorem perronRoot_mono_entrywise {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) (hMN : ∀ i j, M i j ≤ N i j) :
    M.perronRoot ≤ N.perronRoot :=
  Matrix.perronRoot_mono_of_nonneg hM hMN

/-- Principal submatrix monotonicity of the Perron root for nonnegative matrices. -/
theorem perronRoot_mono_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {N : Matrix ι ι ℝ} (hN : ∀ i j, 0 ≤ N i j) {f : κ → ι} (hf : Function.Injective f) :
    (N.submatrix f f).perronRoot ≤ N.perronRoot :=
  Matrix.perronRoot_submatrix_inj_le hN hf

end MatrixPreliminaries

/-! ### 2. Structural and degree-sequence properties of $G_b^a$ -/

section KelmansStructure

variable {V : Type*}

/-- Under `NoArcBetween G a b`, directed adjacency between `a` and `b` is symmetric. -/
theorem NoArcBetween.toDigraph_adj_comm {G : MixedGraph V} {a b : V} (h : NoArcBetween G a b) :
    G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := by
  obtain ⟨_, hab1, hab2⟩ := (noArcBetween_def G a b).mp h
  rw [MixedGraph.toDigraph_adj, MixedGraph.toDigraph_adj, or_iff_left hab1, or_iff_left hab2]
  exact G.digon.adj_comm a b

/-- Construct a mixed-graph isomorphism from a vertex equivalence preserving `toDigraph.Adj`. -/
private def mixedGraphIsoOfToDigraph {W : Type*} {G : MixedGraph V} {H : MixedGraph W}
    (e : V ≃ W) (h : ∀ u v : V, H.toDigraph.Adj (e u) (e v) ↔ G.toDigraph.Adj u v) :
    G.Iso H where
  toEquiv := e
  map_digon_iff' {u v} := by
    have h1 : H.digon.Adj (e u) (e v) ↔
        e u ≠ e v ∧ H.toDigraph.Adj (e u) (e v) ∧ H.toDigraph.Adj (e v) (e u) := by
      rw [← MixedGraph.toSimpleGraphStrict_toDigraph H]; rfl
    have h2 : G.digon.Adj u v ↔ u ≠ v ∧ G.toDigraph.Adj u v ∧ G.toDigraph.Adj v u := by
      rw [← MixedGraph.toSimpleGraphStrict_toDigraph G]; rfl
    rw [h1, h2, e.injective.ne_iff, h u v, h v u]
  map_arc_iff' {u v} := by
    have h1 : H.arc (e u) (e v) ↔
        H.toDigraph.Adj (e u) (e v) ∧ ¬ H.toDigraph.Adj (e v) (e u) := by
      conv_lhs => rw [← MixedGraph.ofLooplessDigraph_toDigraph H]
      rw [MixedGraph.ofLooplessDigraph_arc]
    have h2 : G.arc u v ↔ G.toDigraph.Adj u v ∧ ¬ G.toDigraph.Adj v u := by
      conv_lhs => rw [← MixedGraph.ofLooplessDigraph_toDigraph G]
      rw [MixedGraph.ofLooplessDigraph_arc]
    rw [h1, h2, h u v, h v u]

/-- A mixed-graph isomorphism `φ : G.Iso H` transports `kelmansGraph G a b` to
`kelmansGraph H (φ a) (φ b)`. -/
def kelmansGraph_iso_congr {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W} (φ : G.Iso H) (a b : V) :
    (kelmansGraph G a b).Iso (kelmansGraph H (φ a) (φ b)) :=
  mixedGraphIsoOfToDigraph φ.toEquiv fun u v ↦ by
    have hdig : ∀ x y : V, H.toDigraph.Adj (φ x) (φ y) ↔ G.toDigraph.Adj x y := fun x y ↦ by
      simp [MixedGraph.toDigraph_adj]
    rw [kelmansGraph_toDigraph_adj, kelmansGraph_toDigraph_adj,
      kelmansDirRel_def, kelmansDirRel_def]
    simp only [MixedGraph.Iso.coe_toEquiv, EquivLike.apply_eq_iff_eq, hdig]

/-- Underlying vertex map of `kelmansGraph_iso_congr`. -/
@[simp]
theorem kelmansGraph_iso_congr_apply {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W} (φ : G.Iso H) (a b x : V) :
    kelmansGraph_iso_congr φ a b x = φ x := by
  rfl

/-- The transposition `Equiv.swap a b` is a mixed-graph isomorphism from $G_b^a$ to $G_a^b$
whenever `a` and `b` are distinct vertices with no oriented arc between them. -/
def kelmansGraph_swap_iso [DecidableEq V] (G : MixedGraph V) {a b : V}
    (h : NoArcBetween G a b) :
    (kelmansGraph G a b).Iso (kelmansGraph G b a) :=
  mixedGraphIsoOfToDigraph (Equiv.swap a b) fun u v ↦ by
    have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
    have hcomm : G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := h.toDigraph_adj_comm
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hua : u = a
      · by_cases hvb : v = b
        · rw [hua, hvb, Equiv.swap_apply_left, Equiv.swap_apply_right,
            kelmansGraph_toDigraph_adj_ab G hab, kelmansGraph_toDigraph_adj_ab G hab.symm]
          exact hcomm.symm
        · have hva : v ≠ a := fun hv ↦ huv (hua.trans hv.symm)
          rw [hua, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb,
            kelmansGraph_toDigraph_adj_aj G b a hvb hva,
            kelmansGraph_toDigraph_adj_aj G a b hva hvb]
          exact or_comm
      · by_cases hub : u = b
        · by_cases hva : v = a
          · rw [hub, hva, Equiv.swap_apply_right, Equiv.swap_apply_left,
              kelmansGraph_toDigraph_adj_ba G hab, kelmansGraph_toDigraph_adj_ba G hab.symm]
            exact hcomm
          · have hvb : v ≠ b := fun hv ↦ huv (hub.trans hv.symm)
            rw [hub, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb,
              kelmansGraph_toDigraph_adj_bj G hab.symm hvb hva,
              kelmansGraph_toDigraph_adj_bj G hab hva hvb]
            exact and_comm
        · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
          by_cases hva : v = a
          · rw [hva, Equiv.swap_apply_left,
              kelmansGraph_toDigraph_adj_ia G b a hub hua,
              kelmansGraph_toDigraph_adj_ia G a b hua hub]
            exact or_comm
          · by_cases hvb : v = b
            · rw [hvb, Equiv.swap_apply_right,
                kelmansGraph_toDigraph_adj_ib G hab.symm hub hua,
                kelmansGraph_toDigraph_adj_ib G hab hua hub]
              exact and_comm
            · rw [Equiv.swap_apply_of_ne_of_ne hva hvb,
                kelmansGraph_toDigraph_adj_other G b a hub hua hvb hva,
                kelmansGraph_toDigraph_adj_other G a b hua hub hva hvb]

/-- Evaluation of `kelmansGraph_swap_iso` on a vertex `x`. -/
@[simp]
theorem kelmansGraph_swap_iso_apply [DecidableEq V] (G : MixedGraph V) {a b : V}
    (h : NoArcBetween G a b) (x : V) :
    kelmansGraph_swap_iso G h x = Equiv.swap a b x := by
  rfl

private lemma card_eq_card_erase_add_ite [DecidableEq V] (s : Finset V) (y : V) :
    s.card = (s.erase y).card + if y ∈ s then 1 else 0 := by
  split_ifs with hy
  · exact (Finset.card_erase_add_one hy).symm
  · rw [add_zero, Finset.erase_eq_of_notMem hy]

private lemma ite_congr_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (h : P ↔ Q) (c d : α) :
    (if P then c else d) = (if Q then c else d) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := fun hq ↦ hP (h.mpr hq)
    simp [hP, hQ]

section NeighborSets

variable [Fintype V] [DecidableEq V]

/-- Out-neighbors of `a` (excluding `b`) in `kelmansGraph G a b` equal the union of the
out-neighbors of `a` (excluding `b`) and of `b` (excluding `a`) in `G`. -/
theorem kelmansGraph_outNeighbors_a_erase (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (a b : V) :
    (outNeighbors (kelmansGraph G a b) a).erase b =
      (outNeighbors G a).erase b ∪ (outNeighbors G b).erase a := by
  ext v
  simp only [Finset.mem_erase, mem_outNeighbors, Finset.mem_union]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_aj G a b hva hvb]; simp [hvb, hva]

/-- Out-neighbors of `b` (excluding `a`) in `kelmansGraph G a b` equal the intersection of the
out-neighbors of `a` (excluding `b`) and of `b` (excluding `a`) in `G`. -/
theorem kelmansGraph_outNeighbors_b_erase (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b) :
    (outNeighbors (kelmansGraph G a b) b).erase a =
      (outNeighbors G a).erase b ∩ (outNeighbors G b).erase a := by
  ext v
  simp only [Finset.mem_erase, mem_outNeighbors, Finset.mem_inter]
  by_cases hva : v = a
  · subst hva; simp [MixedGraph.toDigraph_adj]
  · by_cases hvb : v = b
    · subst hvb; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_bj G hab hva hvb]; simp [hva, hvb]

/-- In-neighbors of `a` (excluding `b`) in `kelmansGraph G a b` equal the union of the
in-neighbors of `a` (excluding `b`) and of `b` (excluding `a`) in `G`. -/
theorem kelmansGraph_inNeighbors_a_erase (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (a b : V) :
    (inNeighbors (kelmansGraph G a b) a).erase b =
      (inNeighbors G a).erase b ∪ (inNeighbors G b).erase a := by
  ext v
  simp only [Finset.mem_erase, mem_inNeighbors, Finset.mem_union]
  by_cases hvb : v = b
  · subst hvb; simp [MixedGraph.toDigraph_adj]
  · by_cases hva : v = a
    · subst hva; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_ia G a b hva hvb]; simp [hvb, hva]

/-- In-neighbors of `b` (excluding `a`) in `kelmansGraph G a b` equal the intersection of the
in-neighbors of `a` (excluding `b`) and of `b` (excluding `a`) in `G`. -/
theorem kelmansGraph_inNeighbors_b_erase (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b) :
    (inNeighbors (kelmansGraph G a b) b).erase a =
      (inNeighbors G a).erase b ∩ (inNeighbors G b).erase a := by
  ext v
  simp only [Finset.mem_erase, mem_inNeighbors, Finset.mem_inter]
  by_cases hva : v = a
  · subst hva; simp [MixedGraph.toDigraph_adj]
  · by_cases hvb : v = b
    · subst hvb; simp [MixedGraph.toDigraph_adj]
    · rw [kelmansGraph_toDigraph_adj_ib G hab hva hvb]; simp [hva, hvb]

/-- Out-degree of any vertex `x ∉ {a, b}` is preserved by `kelmansGraph G a b`. -/
theorem kelmansGraph_outDeg_other (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b x : V}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    outDeg (kelmansGraph G a b) x = outDeg G x := by
  have hsplit : ∀ f : V → ℕ,
      ∑ v : V, f v = f a + f b + ∑ v ∈ (Finset.univ.erase a).erase b, f v := fun f ↦ by
    have hb : b ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, add_assoc]
  rw [outDeg_def, outDeg_def, outNeighbors_def, outNeighbors_def]
  simp_rw [Finset.card_filter]
  rw [hsplit, hsplit]
  have hsum :
      ∑ v ∈ (Finset.univ.erase a).erase b,
          (if (kelmansGraph G a b).toDigraph.Adj x v then 1 else 0) =
        ∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj x v then 1 else 0) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
      have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp only [kelmansGraph_toDigraph_adj_other G a b hxa hxb hva hvb]
  rw [hsum]
  simp only [kelmansGraph_toDigraph_adj_ia G a b hxa hxb,
    kelmansGraph_toDigraph_adj_ib G hab hxa hxb]
  by_cases h1 : G.toDigraph.Adj x a <;> by_cases h2 : G.toDigraph.Adj x b <;>
    simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]

/-- In-degree of any vertex `x ∉ {a, b}` is preserved by `kelmansGraph G a b`. -/
theorem kelmansGraph_inDeg_other (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b x : V}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    inDeg (kelmansGraph G a b) x = inDeg G x := by
  have hsplit : ∀ f : V → ℕ,
      ∑ v : V, f v = f a + f b + ∑ v ∈ (Finset.univ.erase a).erase b, f v := fun f ↦ by
    have hb : b ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, add_assoc]
  rw [inDeg_def, inDeg_def, inNeighbors_def, inNeighbors_def]
  simp_rw [Finset.card_filter]
  rw [hsplit, hsplit]
  have hsum :
      ∑ v ∈ (Finset.univ.erase a).erase b,
          (if (kelmansGraph G a b).toDigraph.Adj v x then 1 else 0) =
        ∑ v ∈ (Finset.univ.erase a).erase b, (if G.toDigraph.Adj v x then 1 else 0) :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
      have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp only [kelmansGraph_toDigraph_adj_other G a b hva hvb hxa hxb]
  rw [hsum]
  simp only [kelmansGraph_toDigraph_adj_aj G a b hxa hxb,
    kelmansGraph_toDigraph_adj_bj G hab hxa hxb]
  by_cases h1 : G.toDigraph.Adj a x <;> by_cases h2 : G.toDigraph.Adj b x <;>
    simp only [MixedGraph.toDigraph_adj] at h1 h2 <;> simp [h1, h2]

/-- Total degree of any vertex `x ∉ {a, b}` is preserved by `kelmansGraph G a b`. -/
theorem kelmansGraph_totalDeg_other (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b x : V}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    totalDeg (kelmansGraph G a b) x = totalDeg G x := by
  rw [totalDeg_def, totalDeg_def, kelmansGraph_outDeg_other G hab hxa hxb,
    kelmansGraph_inDeg_other G hab hxa hxb]

private lemma sdiff_outNeighbors_erase_eq (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (a b : V) :
    (outNeighbors G b).erase a \ (outNeighbors G a).erase b =
      (outNeighbors G b).erase a \ outNeighbors G a := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_erase, mem_outNeighbors]
  constructor
  · rintro ⟨⟨hva, hbv⟩, hnot⟩
    refine ⟨⟨hva, hbv⟩, fun hav ↦ hnot ⟨?_, hav⟩⟩
    rintro rfl
    simp [MixedGraph.toDigraph_adj] at hbv
  · rintro ⟨⟨hva, hbv⟩, hnot⟩
    exact ⟨⟨hva, hbv⟩, fun ⟨_, hav⟩ ↦ hnot hav⟩

/-- Out-degree of `a` in `kelmansGraph G a b` increases by `|(N^+_G(b) \ {a}) \ N^+_G(a)|`. -/
theorem kelmansGraph_outDeg_a_eq_add_sdiff (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b) :
    outDeg (kelmansGraph G a b) a =
      outDeg G a + ((outNeighbors G b).erase a \ outNeighbors G a).card := by
  have hmem := ite_congr_iff
    (by rw [mem_outNeighbors, mem_outNeighbors, kelmansGraph_toDigraph_adj_ab G hab] :
      b ∈ outNeighbors (kelmansGraph G a b) a ↔ b ∈ outNeighbors G a) (1 : ℕ) 0
  have hcard :
      ((outNeighbors G a).erase b ∪ (outNeighbors G b).erase a).card =
        ((outNeighbors G a).erase b).card +
          ((outNeighbors G b).erase a \ (outNeighbors G a).erase b).card := by
    rw [Finset.union_comm, ← Finset.sdiff_union_self_eq_union,
      Finset.card_union_of_disjoint Finset.sdiff_disjoint, add_comm]
  rw [outDeg_def, outDeg_def,
    card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
    card_eq_card_erase_add_ite (outNeighbors G a) b,
    kelmansGraph_outNeighbors_a_erase, hcard, sdiff_outNeighbors_erase_eq, hmem]
  omega

/-- Out-degree of `b` in `kelmansGraph G a b` decreases by `|(N^+_G(b) \ {a}) \ N^+_G(a)|`. -/
theorem kelmansGraph_outDeg_b_add_sdiff_eq (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b) :
    outDeg (kelmansGraph G a b) b + ((outNeighbors G b).erase a \ outNeighbors G a).card =
      outDeg G b := by
  have hmem := ite_congr_iff
    (by rw [mem_outNeighbors, mem_outNeighbors, kelmansGraph_toDigraph_adj_ba G hab] :
      a ∈ outNeighbors (kelmansGraph G a b) b ↔ a ∈ outNeighbors G b) (1 : ℕ) 0
  have hcard :
      ((outNeighbors G a).erase b ∩ (outNeighbors G b).erase a).card +
          ((outNeighbors G b).erase a \ (outNeighbors G a).erase b).card =
        ((outNeighbors G b).erase a).card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff _ _
  rw [outDeg_def, outDeg_def,
    card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) b) a,
    card_eq_card_erase_add_ite (outNeighbors G b) a,
    kelmansGraph_outNeighbors_b_erase G hab, ← sdiff_outNeighbors_erase_eq, hmem]
  omega

/-- If `N^+_G(b) \ {a} ⊆ N^+_G(a) \ {b}` and `N^-_G(b) \ {a} ⊆ N^-_G(a) \ {b}`, then
`kelmansGraph G a b = G`. -/
theorem kelmansGraph_eq_self_of_subset (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (hab : a ≠ b)
    (hout : (outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b)
    (hin : (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) :
    kelmansGraph G a b = G := by
  apply MixedGraph.toDigraph_injective
  ext i j
  have hout' : ∀ v : V, v ≠ a → v ≠ b → G.toDigraph.Adj b v → G.toDigraph.Adj a v :=
    fun v hva _ hbv ↦ by
      have hv : v ∈ (outNeighbors G b).erase a := Finset.mem_erase.mpr ⟨hva, by simpa using hbv⟩
      exact (mem_outNeighbors G a v).mp (Finset.mem_erase.mp (hout hv)).2
  have hin' : ∀ v : V, v ≠ a → v ≠ b → G.toDigraph.Adj v b → G.toDigraph.Adj v a :=
    fun v hva _ hvb ↦ by
      have hv : v ∈ (inNeighbors G b).erase a := Finset.mem_erase.mpr ⟨hva, by simpa using hvb⟩
      exact (mem_inNeighbors G a v).mp (Finset.mem_erase.mp (hin hv)).2
  by_cases hij : i = j
  · subst hij
    rw [kelmansGraph_toDigraph_adj]
    simp [MixedGraph.toDigraph_adj]
  · by_cases hia : i = a
    · by_cases hjb : j = b
      · rw [hia, hjb]; exact kelmansGraph_toDigraph_adj_ab G hab
      · have hja : j ≠ a := fun h ↦ hij (hia.trans h.symm)
        rw [hia, kelmansGraph_toDigraph_adj_aj G a b hja hjb]
        exact ⟨fun h ↦ h.elim id (hout' j hja hjb), Or.inl⟩
    · by_cases hib : i = b
      · by_cases hja : j = a
        · rw [hib, hja]; exact kelmansGraph_toDigraph_adj_ba G hab
        · have hjb : j ≠ b := fun h ↦ hij (hib.trans h.symm)
          rw [hib, kelmansGraph_toDigraph_adj_bj G hab hja hjb]
          exact ⟨And.right, fun h ↦ ⟨hout' j hja hjb h, h⟩⟩
      · by_cases hja : j = a
        · rw [hja, kelmansGraph_toDigraph_adj_ia G a b hia hib]
          exact ⟨fun h ↦ h.elim id (hin' i hia hib), Or.inl⟩
        · by_cases hjb : j = b
          · rw [hjb, kelmansGraph_toDigraph_adj_ib G hab hia hib]
            exact ⟨And.right, fun h ↦ ⟨hin' i hia hib h, h⟩⟩
          · exact kelmansGraph_toDigraph_adj_other G a b hia hib hja hjb

end NeighborSets

/-! #### Descending-sort dictionary-order helper lemmas -/

section DescendingSortOrder

private lemma list_append_lt_append_of_lt {pref t₁ t₂ : List ℕ} {h₁ h₂ : ℕ} (hlt : h₁ < h₂) :
    pref ++ h₁ :: t₁ < pref ++ h₂ :: t₂ := by
  induction pref with
  | nil => exact List.Lex.rel hlt
  | cons _ _ ih => exact List.Lex.cons ih

private lemma sort_ge_eq_filter_append (M : Multiset ℕ) (x : ℕ) :
    M.sort (· ≥ ·) =
      (M.filter (· > x)).sort (· ≥ ·) ++
        (M.filter (· = x)).sort (· ≥ ·) ++
          (M.filter (· < x)).sort (· ≥ ·) := by
  refine List.Perm.eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort M (· ≥ ·)) ?_ ?_
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩,
      Multiset.pairwise_sort _ _, ?_⟩
    · intro a ha b hb
      have ha' : a > x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp ha)).2
      have hb' : b = x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hb)).2
      omega
    · intro a ha b hb
      have hb' : b < x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hb)).2
      rcases List.mem_append.mp ha with ha1 | ha2
      · have ha' : a > x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp ha1)).2
        omega
      · have ha' : a = x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp ha2)).2
        omega
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.coe_add]
    simp only [Multiset.sort_eq]
    have hsplit1 : M = M.filter (· > x) + M.filter (fun y ↦ ¬ y > x) :=
      (Multiset.filter_add_not (· > x) M).symm
    have hsplit2 :
        M.filter (fun y ↦ ¬ y > x) =
          (M.filter (fun y ↦ ¬ y > x)).filter (· = x) +
            (M.filter (fun y ↦ ¬ y > x)).filter (fun y ↦ ¬ y = x) :=
      (Multiset.filter_add_not (· = x) _).symm
    have heq1 : (M.filter (fun y ↦ ¬ y > x)).filter (· = x) = M.filter (· = x) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun y _ ↦ ?_
      omega
    have heq2 : (M.filter (fun y ↦ ¬ y > x)).filter (fun y ↦ ¬ y = x) = M.filter (· < x) := by
      rw [Multiset.filter_filter]
      refine Multiset.filter_congr fun y _ ↦ ?_
      omega
    rw [heq1, heq2] at hsplit2
    rw [add_assoc, ← hsplit2, ← hsplit1]

private lemma sort_ge_cons_eq_append_singleton (M : Multiset ℕ) (x : ℕ) :
    (x ::ₘ M.filter (· = x)).sort (· ≥ ·) = (M.filter (· = x)).sort (· ≥ ·) ++ [x] := by
  refine List.Perm.eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort _ (· ≥ ·)) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Multiset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    have ha' : a = x := (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp ha)).2
    have hb' : b = x := List.mem_singleton.mp hb
    omega
  · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq]
    have hsing : (([x] : List ℕ) : Multiset ℕ) = ({x} : Multiset ℕ) := rfl
    rw [hsing, add_comm, Multiset.singleton_add]

private lemma sort_ge_lt_of_two_transfer (s : Multiset ℕ) {p q p' q' : ℕ}
    (hsum : p' + q' = p + q) (hp : p < p') (hq : q < p') :
    (p ::ₘ q ::ₘ s).sort (· ≥ ·) < (p' ::ₘ q' ::ₘ s).sort (· ≥ ·) := by
  rw [sort_ge_eq_filter_append (p ::ₘ q ::ₘ s) p', sort_ge_eq_filter_append (p' ::ₘ q' ::ₘ s) p']
  have hgt1 : (p ::ₘ q ::ₘ s).filter (· > p') = s.filter (· > p') := by
    rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
  have hgt2 : (p' ::ₘ q' ::ₘ s).filter (· > p') = s.filter (· > p') := by
    rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
  have heq1 : (p ::ₘ q ::ₘ s).filter (· = p') = s.filter (· = p') := by
    rw [Multiset.filter_cons_of_neg _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]
  have heq2 : (p' ::ₘ q' ::ₘ s).filter (· = p') = p' ::ₘ s.filter (· = p') := by
    rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Multiset.singleton_add,
      Multiset.filter_cons_of_neg s (by omega)]
  rw [hgt1, hgt2, heq1, heq2, sort_ge_cons_eq_append_singleton]
  have hnonempty : ((p ::ₘ q ::ₘ s).filter (· < p')).sort (· ≥ ·) ≠ [] := by
    intro hemp
    have hmem : p ∈ ((p ::ₘ q ::ₘ s).filter (· < p')).sort (· ≥ ·) :=
      (Multiset.mem_sort (· ≥ ·)).mpr (Multiset.mem_filter.mpr ⟨Multiset.mem_cons_self _ _, hp⟩)
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  cases htail : ((p ::ₘ q ::ₘ s).filter (· < p')).sort (· ≥ ·) with
  | nil => exact (hnonempty htail).elim
  | cons hd tl =>
    have hhd : hd < p' := by
      have hmem : hd ∈ ((p ::ₘ q ::ₘ s).filter (· < p')).sort (· ≥ ·) := by
        rw [htail]; exact List.mem_cons_self
      exact (Multiset.mem_filter.mp ((Multiset.mem_sort (· ≥ ·)).mp hmem)).2
    have hrhs :
        (s.filter (· > p')).sort (· ≥ ·) ++ ((s.filter (· = p')).sort (· ≥ ·) ++ [p']) ++
            ((p' ::ₘ q' ::ₘ s).filter (· < p')).sort (· ≥ ·) =
          ((s.filter (· > p')).sort (· ≥ ·) ++ (s.filter (· = p')).sort (· ≥ ·)) ++
            p' :: ((p' ::ₘ q' ::ₘ s).filter (· < p')).sort (· ≥ ·) := by
      simp [List.append_assoc]
    rw [hrhs]
    exact list_append_lt_append_of_lt hhd

private lemma sort_ge_le_of_two_transfer (s : Multiset ℕ) {p q p' q' : ℕ}
    (hsum : p' + q' = p + q) (hp : p ≤ p') (hq : q ≤ p') :
    (p ::ₘ q ::ₘ s).sort (· ≥ ·) ≤ (p' ::ₘ q' ::ₘ s).sort (· ≥ ·) := by
  by_cases hlt : max p q < p'
  · exact le_of_lt (sort_ge_lt_of_two_transfer s hsum (lt_of_le_of_lt (le_max_left _ _) hlt)
      (lt_of_le_of_lt (le_max_right _ _) hlt))
  · have hms : (p ::ₘ q ::ₘ s) = (p' ::ₘ q' ::ₘ s) := by
      by_cases hpq : p ≤ q
      · have hp' : p' = q := by omega
        have hq' : q' = p := by omega
        rw [hp', hq', Multiset.cons_swap]
      · have hp' : p' = p := by omega
        have hq' : q' = q := by omega
        rw [hp', hq']
    rw [hms]

private lemma sort_ge_eq_iff_of_two_transfer (s : Multiset ℕ) {p q p' q' : ℕ}
    (hsum : p' + q' = p + q) (hp : p ≤ p') (hq : q ≤ p') :
    (p' ::ₘ q' ::ₘ s).sort (· ≥ ·) = (p ::ₘ q ::ₘ s).sort (· ≥ ·) ↔ p' = p ∨ p' = q := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    have hlt := sort_ge_lt_of_two_transfer s hsum
      (lt_of_le_of_ne hp hne.1.symm) (lt_of_le_of_ne hq hne.2.symm)
    exact ne_of_lt hlt heq.symm
  · rintro (rfl | rfl)
    · have hq' : q' = q := by omega
      rw [hq']
    · have hq' : q' = p := by omega
      rw [hq', Multiset.cons_swap]

end DescendingSortOrder

section DegreeSequence

variable [Fintype V] [DecidableEq V]

private lemma kelmansGraph_totalDeg_ab_bounds (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b) :
    totalDeg G a ≤ totalDeg (kelmansGraph G a b) a ∧
      totalDeg G b ≤ totalDeg (kelmansGraph G a b) a ∧
      totalDeg (kelmansGraph G a b) a + totalDeg (kelmansGraph G a b) b =
        totalDeg G a + totalDeg G b := by
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  have hcomm : G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := h.toDigraph_adj_comm
  have hout_mem := ite_congr_iff (by simpa [mem_outNeighbors] using hcomm :
    b ∈ outNeighbors G a ↔ a ∈ outNeighbors G b) (1 : ℕ) 0
  have hin_mem := ite_congr_iff (by simpa [mem_inNeighbors] using hcomm.symm :
    b ∈ inNeighbors G a ↔ a ∈ inNeighbors G b) (1 : ℕ) 0
  have hout_ab := ite_congr_iff
    (by rw [mem_outNeighbors, mem_outNeighbors, kelmansGraph_toDigraph_adj_ab G hab] :
      b ∈ outNeighbors (kelmansGraph G a b) a ↔ b ∈ outNeighbors G a) (1 : ℕ) 0
  have hout_ba := ite_congr_iff
    (by rw [mem_outNeighbors, mem_outNeighbors, kelmansGraph_toDigraph_adj_ba G hab] :
      a ∈ outNeighbors (kelmansGraph G a b) b ↔ a ∈ outNeighbors G b) (1 : ℕ) 0
  have hin_ab := ite_congr_iff
    (by rw [mem_inNeighbors, mem_inNeighbors, kelmansGraph_toDigraph_adj_ba G hab] :
      b ∈ inNeighbors (kelmansGraph G a b) a ↔ b ∈ inNeighbors G a) (1 : ℕ) 0
  have hin_ba := ite_congr_iff
    (by rw [mem_inNeighbors, mem_inNeighbors, kelmansGraph_toDigraph_adj_ab G hab] :
      a ∈ inNeighbors (kelmansGraph G a b) b ↔ a ∈ inNeighbors G b) (1 : ℕ) 0
  have hout_le_a : outDeg G a ≤ outDeg (kelmansGraph G a b) a := by
    rw [outDeg_def, outDeg_def, card_eq_card_erase_add_ite (outNeighbors G a) b,
      card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
      kelmansGraph_outNeighbors_a_erase, hout_ab]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _
  have hout_le_b : outDeg G b ≤ outDeg (kelmansGraph G a b) a := by
    rw [outDeg_def, outDeg_def, card_eq_card_erase_add_ite (outNeighbors G b) a,
      card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
      kelmansGraph_outNeighbors_a_erase, hout_ab, hout_mem]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_right) _
  have hout_sum :
      outDeg (kelmansGraph G a b) a + outDeg (kelmansGraph G a b) b = outDeg G a + outDeg G b := by
    rw [outDeg_def, outDeg_def, outDeg_def, outDeg_def,
      card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
      card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) b) a,
      card_eq_card_erase_add_ite (outNeighbors G a) b,
      card_eq_card_erase_add_ite (outNeighbors G b) a,
      kelmansGraph_outNeighbors_a_erase, kelmansGraph_outNeighbors_b_erase G hab,
      hout_ab, hout_ba]
    have hci := Finset.card_union_add_card_inter ((outNeighbors G a).erase b)
      ((outNeighbors G b).erase a)
    omega
  have hin_le_a : inDeg G a ≤ inDeg (kelmansGraph G a b) a := by
    rw [inDeg_def, inDeg_def, card_eq_card_erase_add_ite (inNeighbors G a) b,
      card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
      kelmansGraph_inNeighbors_a_erase, hin_ab]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _
  have hin_le_b : inDeg G b ≤ inDeg (kelmansGraph G a b) a := by
    rw [inDeg_def, inDeg_def, card_eq_card_erase_add_ite (inNeighbors G b) a,
      card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
      kelmansGraph_inNeighbors_a_erase, hin_ab, hin_mem]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_right) _
  have hin_sum :
      inDeg (kelmansGraph G a b) a + inDeg (kelmansGraph G a b) b = inDeg G a + inDeg G b := by
    rw [inDeg_def, inDeg_def, inDeg_def, inDeg_def,
      card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
      card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) b) a,
      card_eq_card_erase_add_ite (inNeighbors G a) b,
      card_eq_card_erase_add_ite (inNeighbors G b) a,
      kelmansGraph_inNeighbors_a_erase, kelmansGraph_inNeighbors_b_erase G hab,
      hin_ab, hin_ba]
    have hci := Finset.card_union_add_card_inter ((inNeighbors G a).erase b)
      ((inNeighbors G b).erase a)
    omega
  rw [totalDeg_def, totalDeg_def, totalDeg_def, totalDeg_def]
  omega

private lemma multiset_map_univ_split (f : V → ℕ) {a b : V} (hab : a ≠ b) :
    Finset.univ.val.map f =
      f a ::ₘ f b ::ₘ ((Finset.univ.erase a).erase b).val.map f := by
  have hb : b ∈ (Finset.univ : Finset V).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have h1 : (Finset.univ : Finset V) = insert a (Finset.univ.erase a) :=
    (Finset.insert_erase (Finset.mem_univ a)).symm
  have h2 : (Finset.univ : Finset V).erase a = insert b ((Finset.univ.erase a).erase b) :=
    (Finset.insert_erase hb).symm
  calc
    Finset.univ.val.map f
        = (insert a (Finset.univ.erase a)).val.map f := by rw [← h1]
    _ = f a ::ₘ (Finset.univ.erase a).val.map f := by
          rw [Finset.insert_val_of_notMem (Finset.notMem_erase a _), Multiset.map_cons]
    _ = f a ::ₘ (insert b ((Finset.univ.erase a).erase b)).val.map f := by rw [← h2]
    _ = f a ::ₘ f b ::ₘ ((Finset.univ.erase a).erase b).val.map f := by
          rw [Finset.insert_val_of_notMem (Finset.notMem_erase b _), Multiset.map_cons]

/-- In dictionary order on descending degree sequences, the mixed-graph Kelmans transformation
never decreases the degree sequence: `degSeq G ≤ degSeq (kelmansGraph G a b)`. -/
theorem kelmansGraph_degSeq_ge (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b) :
    degSeq G ≤ degSeq (kelmansGraph G a b) := by
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  obtain ⟨hle_a, hle_b, hsum⟩ := kelmansGraph_totalDeg_ab_bounds G h
  have hother :
      ((Finset.univ.erase a).erase b).val.map (totalDeg (kelmansGraph G a b)) =
        ((Finset.univ.erase a).erase b).val.map (totalDeg G) := by
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact kelmansGraph_totalDeg_other G hab hxa hxb
  rw [degSeq_def, degSeq_def, multiset_map_univ_split (totalDeg G) hab,
    multiset_map_univ_split (totalDeg (kelmansGraph G a b)) hab, hother]
  exact sort_ge_le_of_two_transfer _ hsum hle_a hle_b

private lemma kelmansGraph_neighbors_of_degSeq_eq (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b)
    (hdeg : degSeq (kelmansGraph G a b) = degSeq G) :
    ((outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
      (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) ∨
    ((outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
      (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) := by
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  obtain ⟨hle_a, hle_b, hsum⟩ := kelmansGraph_totalDeg_ab_bounds G h
  have hother :
      ((Finset.univ.erase a).erase b).val.map (totalDeg (kelmansGraph G a b)) =
        ((Finset.univ.erase a).erase b).val.map (totalDeg G) := by
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact kelmansGraph_totalDeg_other G hab hxa hxb
  rw [degSeq_def, degSeq_def, multiset_map_univ_split (totalDeg G) hab,
    multiset_map_univ_split (totalDeg (kelmansGraph G a b)) hab, hother] at hdeg
  have hcases := (sort_ge_eq_iff_of_two_transfer _ hsum hle_a hle_b).mp hdeg
  have hcomm : G.toDigraph.Adj a b ↔ G.toDigraph.Adj b a := h.toDigraph_adj_comm
  have hout_mem := ite_congr_iff (by simpa [mem_outNeighbors] using hcomm :
    b ∈ outNeighbors G a ↔ a ∈ outNeighbors G b) (1 : ℕ) 0
  have hin_mem := ite_congr_iff (by simpa [mem_inNeighbors] using hcomm.symm :
    b ∈ inNeighbors G a ↔ a ∈ inNeighbors G b) (1 : ℕ) 0
  have hout_ab := ite_congr_iff
    (by rw [mem_outNeighbors, mem_outNeighbors, kelmansGraph_toDigraph_adj_ab G hab] :
      b ∈ outNeighbors (kelmansGraph G a b) a ↔ b ∈ outNeighbors G a) (1 : ℕ) 0
  have hin_ab := ite_congr_iff
    (by rw [mem_inNeighbors, mem_inNeighbors, kelmansGraph_toDigraph_adj_ba G hab] :
      b ∈ inNeighbors (kelmansGraph G a b) a ↔ b ∈ inNeighbors G a) (1 : ℕ) 0
  rcases hcases with heq_a | heq_b
  · right
    have hout_le : outDeg G a ≤ outDeg (kelmansGraph G a b) a := by
      rw [outDeg_def, outDeg_def, card_eq_card_erase_add_ite (outNeighbors G a) b,
        card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
        kelmansGraph_outNeighbors_a_erase, hout_ab]
      exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _
    have hin_le : inDeg G a ≤ inDeg (kelmansGraph G a b) a := by
      rw [inDeg_def, inDeg_def, card_eq_card_erase_add_ite (inNeighbors G a) b,
        card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
        kelmansGraph_inNeighbors_a_erase, hin_ab]
      exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_left) _
    rw [totalDeg_def, totalDeg_def] at heq_a
    have hout_eq : outDeg (kelmansGraph G a b) a = outDeg G a := by omega
    have hin_eq : inDeg (kelmansGraph G a b) a = inDeg G a := by omega
    constructor
    · rw [outDeg_def, outDeg_def,
        card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
        card_eq_card_erase_add_ite (outNeighbors G a) b,
        kelmansGraph_outNeighbors_a_erase, hout_ab] at hout_eq
      have hcard_le : ((outNeighbors G a).erase b ∪ (outNeighbors G b).erase a).card ≤
          ((outNeighbors G a).erase b).card := by omega
      have hunion := Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le
      rw [hunion]
      exact Finset.subset_union_right
    · rw [inDeg_def, inDeg_def,
        card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
        card_eq_card_erase_add_ite (inNeighbors G a) b,
        kelmansGraph_inNeighbors_a_erase, hin_ab] at hin_eq
      have hcard_le : ((inNeighbors G a).erase b ∪ (inNeighbors G b).erase a).card ≤
          ((inNeighbors G a).erase b).card := by omega
      have hunion := Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le
      rw [hunion]
      exact Finset.subset_union_right
  · left
    have hout_le : outDeg G b ≤ outDeg (kelmansGraph G a b) a := by
      rw [outDeg_def, outDeg_def, card_eq_card_erase_add_ite (outNeighbors G b) a,
        card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
        kelmansGraph_outNeighbors_a_erase, hout_ab, hout_mem]
      exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_right) _
    have hin_le : inDeg G b ≤ inDeg (kelmansGraph G a b) a := by
      rw [inDeg_def, inDeg_def, card_eq_card_erase_add_ite (inNeighbors G b) a,
        card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
        kelmansGraph_inNeighbors_a_erase, hin_ab, hin_mem]
      exact Nat.add_le_add_right (Finset.card_le_card Finset.subset_union_right) _
    rw [totalDeg_def, totalDeg_def] at heq_b
    have hout_eq : outDeg (kelmansGraph G a b) a = outDeg G b := by omega
    have hin_eq : inDeg (kelmansGraph G a b) a = inDeg G b := by omega
    constructor
    · rw [outDeg_def, outDeg_def,
        card_eq_card_erase_add_ite (outNeighbors (kelmansGraph G a b) a) b,
        card_eq_card_erase_add_ite (outNeighbors G b) a,
        kelmansGraph_outNeighbors_a_erase, hout_ab, hout_mem] at hout_eq
      have hcard_le : ((outNeighbors G a).erase b ∪ (outNeighbors G b).erase a).card ≤
          ((outNeighbors G b).erase a).card := by omega
      have hunion := Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
      rw [hunion]
      exact Finset.subset_union_left
    · rw [inDeg_def, inDeg_def,
        card_eq_card_erase_add_ite (inNeighbors (kelmansGraph G a b) a) b,
        card_eq_card_erase_add_ite (inNeighbors G b) a,
        kelmansGraph_inNeighbors_a_erase, hin_ab, hin_mem] at hin_eq
      have hcard_le : ((inNeighbors G a).erase b ∪ (inNeighbors G b).erase a).card ≤
          ((inNeighbors G b).erase a).card := by omega
      have hunion := Finset.eq_of_subset_of_card_le Finset.subset_union_right hcard_le
      rw [hunion]
      exact Finset.subset_union_left

private lemma kelmansGraph_iso_of_neighbors (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b)
    (hc : ((outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
        (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) ∨
      ((outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
        (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b)) :
    Nonempty (G.Iso (kelmansGraph G a b)) := by
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  rcases hc with ⟨hout, hin⟩ | ⟨hout, hin⟩
  · have heq : kelmansGraph G b a = G := kelmansGraph_eq_self_of_subset G hab.symm hout hin
    have hswap : (kelmansGraph G a b).Iso (kelmansGraph G b a) := kelmansGraph_swap_iso G h
    have hswap' : (kelmansGraph G a b).Iso G :=
      Eq.mp (congrArg (fun X ↦ (kelmansGraph G a b).Iso X) heq) hswap
    exact ⟨hswap'.symm⟩
  · have heq : kelmansGraph G a b = G := kelmansGraph_eq_self_of_subset G hab hout hin
    rw [heq]
    exact ⟨MixedGraph.Iso.refl G⟩

/-- `degSeq (kelmansGraph G a b) = degSeq G` iff `G` is isomorphic to `kelmansGraph G a b`. -/
theorem kelmansGraph_degSeq_eq_iff_iso (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b) :
    degSeq (kelmansGraph G a b) = degSeq G ↔ Nonempty (G.Iso (kelmansGraph G a b)) :=
  ⟨fun ha ↦ kelmansGraph_iso_of_neighbors G h (kelmansGraph_neighbors_of_degSeq_eq G h ha),
   fun ⟨φ⟩ ↦ degSeq_eq_of_iso φ⟩

/-- `G` is isomorphic to `kelmansGraph G a b` iff the out- and in-neighborhoods of `a` and `b`
(excluding each other) are nested in the same direction. -/
theorem kelmansGraph_iso_iff_neighbors (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b) :
    Nonempty (G.Iso (kelmansGraph G a b)) ↔
      ((outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
          (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) ∨
        ((outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
          (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b) :=
  ⟨fun ⟨φ⟩ ↦ kelmansGraph_neighbors_of_degSeq_eq G h (degSeq_eq_of_iso φ),
   kelmansGraph_iso_of_neighbors G h⟩

/-- Equivalence between degree-sequence preservation, isomorphism with $G_b^a$, and neighborhood
nesting for distinct vertices `a, b` with no oriented arc between them. -/
theorem kelmansGraph_degSeq_eq_tfae (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] {a b : V} (h : NoArcBetween G a b) :
    List.TFAE
      [degSeq (kelmansGraph G a b) = degSeq G,
       Nonempty (G.Iso (kelmansGraph G a b)),
       ((outNeighbors G a).erase b ⊆ (outNeighbors G b).erase a ∧
          (inNeighbors G a).erase b ⊆ (inNeighbors G b).erase a) ∨
        ((outNeighbors G b).erase a ⊆ (outNeighbors G a).erase b ∧
          (inNeighbors G b).erase a ⊆ (inNeighbors G a).erase b)] := by
  have h12 := kelmansGraph_degSeq_eq_iff_iso G h
  have h23 := kelmansGraph_iso_iff_neighbors G h
  refine List.tfae_of_forall (b := Nonempty (G.Iso (kelmansGraph G a b))) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h12
  · exact Iff.rfl
  · exact h23.symm

end DegreeSequence

end KelmansStructure

/-! ### 3. The poset $\mathcal{G}(n, m)$ of mixed graphs -/

section KelmansPoset

private noncomputable def mixedSizeCl {V : Type*} [Fintype V] (X : MixedGraph V) : ℕ :=
  @mixedSize V _ X (Classical.decRel _) (Classical.decRel _)

private lemma mixedSizeCl_eq {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    mixedSizeCl X = mixedSize X :=
  @mixedSize_eq_of_iso V _ V _ X X _ _ (Classical.decRel _) (Classical.decRel _)
    (MixedGraph.Iso.refl X)

private noncomputable def degSeqCl {V : Type*} [Fintype V] (X : MixedGraph V) : List ℕ :=
  @degSeq V _ X (Classical.decRel _) (Classical.decRel _)

private lemma degSeqCl_eq {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    degSeqCl X = degSeq X :=
  @degSeq_eq_of_iso V _ V _ X X _ _ (Classical.decRel _) (Classical.decRel _)
    (MixedGraph.Iso.refl X)

variable {V : Type*} [DecidableEq V]

/-- One step in the Kelmans order: `H` is isomorphic to `kelmansGraph G a b` for some distinct
vertices `a, b` with no oriented arc between them. -/
def KelmansStep (G H : MixedGraph V) : Prop :=
  ∃ a b : V, NoArcBetween G a b ∧ Nonempty ((kelmansGraph G a b).Iso H)

/-- Definitional expansion of `KelmansStep`. -/
theorem kelmansStep_def (G H : MixedGraph V) :
    KelmansStep G H ↔ ∃ a b : V, NoArcBetween G a b ∧ Nonempty ((kelmansGraph G a b).Iso H) :=
  Iff.rfl

/-- Preorder on mixed graphs: `KelmansLe G H` holds iff `H` is isomorphic to `G` or to a mixed
graph obtained from `G` by a nonempty finite sequence of Kelmans transformations. -/
def KelmansLe (G H : MixedGraph V) : Prop :=
  Nonempty (G.Iso H) ∨ Relation.TransGen KelmansStep G H

/-- Definitional expansion of `KelmansLe`. -/
theorem kelmansLe_def (G H : MixedGraph V) :
    KelmansLe G H ↔ Nonempty (G.Iso H) ∨ Relation.TransGen KelmansStep G H :=
  Iff.rfl

private lemma kelmansStep_of_iso_left {G G' H : MixedGraph V}
    (φ : G'.Iso G) (h : KelmansStep G H) : KelmansStep G' H := by
  obtain ⟨a, b, hab, ⟨ψ⟩⟩ := h
  obtain ⟨hne, harc1, harc2⟩ := (noArcBetween_def G a b).mp hab
  refine ⟨φ.symm a, φ.symm b, (noArcBetween_def G' _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun heq ↦ hne (φ.symm.injective heq)
  · intro harc
    have h' : G.arc (φ (φ.symm a)) (φ (φ.symm b)) := φ.map_arc_iff.mpr harc
    simp only [MixedGraph.Iso.apply_symm_apply] at h'
    exact harc1 h'
  · intro harc
    have h' : G.arc (φ (φ.symm b)) (φ (φ.symm a)) := φ.map_arc_iff.mpr harc
    simp only [MixedGraph.Iso.apply_symm_apply] at h'
    exact harc2 h'
  · have hcongr : (kelmansGraph G' (φ.symm a) (φ.symm b)).Iso (kelmansGraph G a b) := by
      have h0 := kelmansGraph_iso_congr φ (φ.symm a) (φ.symm b)
      simpa only [MixedGraph.Iso.apply_symm_apply] using h0
    exact ⟨hcongr.trans ψ⟩

private lemma kelmansStep_of_iso_right {G H H' : MixedGraph V}
    (h : KelmansStep G H) (ψ : H.Iso H') : KelmansStep G H' := by
  obtain ⟨a, b, hab, ⟨φ⟩⟩ := h
  exact ⟨a, b, hab, ⟨φ.trans ψ⟩⟩

private lemma transGen_kelmansStep_of_iso_left {G H : MixedGraph V}
    (h : Relation.TransGen KelmansStep G H) :
    ∀ {G' : MixedGraph V}, G'.Iso G → Relation.TransGen KelmansStep G' H := by
  induction h with
  | single hs => exact fun φ ↦ Relation.TransGen.single (kelmansStep_of_iso_left φ hs)
  | tail _ hs ih => exact fun φ ↦ Relation.TransGen.tail (ih φ) hs

private lemma transGen_kelmansStep_of_iso_right {G H H' : MixedGraph V}
    (h : Relation.TransGen KelmansStep G H) (ψ : H.Iso H') :
    Relation.TransGen KelmansStep G H' := by
  cases h with
  | single hs => exact Relation.TransGen.single (kelmansStep_of_iso_right hs ψ)
  | tail hinit hs => exact Relation.TransGen.tail hinit (kelmansStep_of_iso_right hs ψ)

/-- Reflexivity of `KelmansLe`. -/
theorem kelmansLe_refl (G : MixedGraph V) : KelmansLe G G :=
  Or.inl ⟨MixedGraph.Iso.refl G⟩

/-- Isomorphic mixed graphs satisfy `KelmansLe`. -/
theorem kelmansLe_of_iso {G H : MixedGraph V} (φ : G.Iso H) : KelmansLe G H :=
  Or.inl ⟨φ⟩

/-- A single Kelmans transformation gives `KelmansLe G (kelmansGraph G a b)`. -/
theorem kelmansLe_kelmansGraph (G : MixedGraph V) {a b : V} (h : NoArcBetween G a b) :
    KelmansLe G (kelmansGraph G a b) :=
  Or.inr (Relation.TransGen.single ⟨a, b, h, ⟨MixedGraph.Iso.refl _⟩⟩)

/-- Transitivity of `KelmansLe`. -/
theorem kelmansLe_trans {G H K : MixedGraph V}
    (hGH : KelmansLe G H) (hHK : KelmansLe H K) : KelmansLe G K := by
  rw [kelmansLe_def] at hGH hHK ⊢
  rcases hGH with hφ | h1
  · obtain ⟨φ⟩ := hφ
    rcases hHK with hψ | h2
    · obtain ⟨ψ⟩ := hψ
      exact Or.inl ⟨φ.trans ψ⟩
    · exact Or.inr (transGen_kelmansStep_of_iso_left h2 φ)
  · rcases hHK with hψ | h2
    · obtain ⟨ψ⟩ := hψ
      exact Or.inr (transGen_kelmansStep_of_iso_right h1 ψ)
    · exact Or.inr (Relation.TransGen.trans h1 h2)

/-- `KelmansLe` is invariant under mixed-graph isomorphism on both sides. -/
theorem kelmansLe_congr_iso {G G' H H' : MixedGraph V}
    (hG : Nonempty (G.Iso G')) (hH : Nonempty (H.Iso H')) :
    KelmansLe G H ↔ KelmansLe G' H' := by
  obtain ⟨φ⟩ := hG
  obtain ⟨ψ⟩ := hH
  exact ⟨fun h ↦ kelmansLe_trans (kelmansLe_trans (kelmansLe_of_iso φ.symm) h)
      (kelmansLe_of_iso ψ),
    fun h ↦ kelmansLe_trans (kelmansLe_trans (kelmansLe_of_iso φ) h)
      (kelmansLe_of_iso ψ.symm)⟩

/-- `KelmansLe` preserves `mixedSize` on finite vertex sets. -/
theorem mixedSize_eq_of_kelmansLe [Fintype V] {G H : MixedGraph V}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (h : KelmansLe G H) : mixedSize H = mixedSize G := by
  rw [← mixedSizeCl_eq H, ← mixedSizeCl_eq G]
  have hstep : ∀ {X Y : MixedGraph V}, KelmansStep X Y → mixedSizeCl Y = mixedSizeCl X := by
    intro X Y ⟨a, b, hab, ⟨φ⟩⟩
    have hne : a ≠ b := ((noArcBetween_def X a b).mp hab).1
    let _ : DecidableRel X.digon.Adj := Classical.decRel _
    let _ : DecidableRel X.arc := Classical.decRel _
    calc
      mixedSizeCl Y = mixedSize (kelmansGraph X a b) := by
        rw [← mixedSizeCl_eq (kelmansGraph X a b)]
        exact @mixedSize_eq_of_iso V _ V _ (kelmansGraph X a b) Y
          (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
      _ = mixedSize X := kelmansGraph_mixedSize X hne
      _ = mixedSizeCl X := (mixedSizeCl_eq X).symm
  rw [kelmansLe_def] at h
  rcases h with hφ | htrans
  · obtain ⟨φ⟩ := hφ
    exact @mixedSize_eq_of_iso V _ V _ G H
      (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
  · induction htrans with
    | single hs => exact hstep hs
    | tail _ hs ih => exact (hstep hs).trans ih

/-- `KelmansLe` is monotone with respect to dictionary order on `degSeq`. -/
theorem degSeq_le_of_kelmansLe [Fintype V] {G H : MixedGraph V}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (h : KelmansLe G H) : degSeq G ≤ degSeq H := by
  rw [← degSeqCl_eq G, ← degSeqCl_eq H]
  have hstep : ∀ {X Y : MixedGraph V}, KelmansStep X Y → degSeqCl X ≤ degSeqCl Y := by
    intro X Y ⟨a, b, hab, ⟨φ⟩⟩
    let _ : DecidableRel X.digon.Adj := Classical.decRel _
    let _ : DecidableRel X.arc := Classical.decRel _
    have hY : degSeqCl Y = degSeq (kelmansGraph X a b) := by
      rw [← degSeqCl_eq (kelmansGraph X a b)]
      exact @degSeq_eq_of_iso V _ V _ (kelmansGraph X a b) Y
        (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
    rw [degSeqCl_eq X, hY]
    exact kelmansGraph_degSeq_ge X hab
  rw [kelmansLe_def] at h
  rcases h with hφ | htrans
  · obtain ⟨φ⟩ := hφ
    have heq : degSeqCl H = degSeqCl G := @degSeq_eq_of_iso V _ V _ G H
      (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
    rw [heq]
  · induction htrans with
    | single hs => exact hstep hs
    | tail _ hs ih => exact ih.trans (hstep hs)

/-- Antisymmetry up to isomorphism for `KelmansLe` on finite vertex sets. -/
theorem kelmansLe_antisymm_iso [Finite V] {G H : MixedGraph V}
    (hGH : KelmansLe G H) (hHG : KelmansLe H G) : Nonempty (G.Iso H) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hle_cl : ∀ {X Y : MixedGraph V}, KelmansLe X Y → degSeqCl X ≤ degSeqCl Y := by
    intro X Y hXY
    let _ : DecidableRel X.digon.Adj := Classical.decRel _
    let _ : DecidableRel X.arc := Classical.decRel _
    let _ : DecidableRel Y.digon.Adj := Classical.decRel _
    let _ : DecidableRel Y.arc := Classical.decRel _
    rw [degSeqCl_eq X, degSeqCl_eq Y]
    exact degSeq_le_of_kelmansLe hXY
  have hdeg : degSeqCl G = degSeqCl H := le_antisymm (hle_cl hGH) (hle_cl hHG)
  rw [kelmansLe_def] at hGH
  rcases hGH with hiso | htrans
  · exact hiso
  · have hstep_iso : ∀ {X Y : MixedGraph V}, KelmansStep X Y →
        degSeqCl X = degSeqCl Y → Nonempty (X.Iso Y) := by
      intro X Y ⟨a, b, hab, ⟨φ⟩⟩ hXY
      let _ : DecidableRel X.digon.Adj := Classical.decRel _
      let _ : DecidableRel X.arc := Classical.decRel _
      have hY : degSeqCl Y = degSeq (kelmansGraph X a b) := by
        rw [← degSeqCl_eq (kelmansGraph X a b)]
        exact @degSeq_eq_of_iso V _ V _ (kelmansGraph X a b) Y
          (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ
      have hdegK : degSeq (kelmansGraph X a b) = degSeq X := by
        rw [← hY, ← hXY, degSeqCl_eq X]
      obtain ⟨ψ⟩ := (kelmansGraph_degSeq_eq_iff_iso X hab).mp hdegK
      exact ⟨ψ.trans φ⟩
    have hind : ∀ {X Y : MixedGraph V}, Relation.TransGen KelmansStep X Y →
        degSeqCl X = degSeqCl Y → Nonempty (X.Iso Y) := by
      intro X Y htr
      induction htr with
      | single hs => exact fun heq ↦ hstep_iso hs heq
      | @tail Y Z hXY hYZ ih =>
        intro hXZ
        have hle1 : degSeqCl X ≤ degSeqCl Y := hle_cl (Or.inr hXY)
        have hle2 : degSeqCl Y ≤ degSeqCl Z := hle_cl (Or.inr (Relation.TransGen.single hYZ))
        have hXY_eq : degSeqCl X = degSeqCl Y := le_antisymm hle1 (hXZ ▸ hle2)
        have hYZ_eq : degSeqCl Y = degSeqCl Z := hXY_eq.symm.trans hXZ
        obtain ⟨φ₁⟩ := ih hXY_eq
        obtain ⟨φ₂⟩ := hstep_iso hYZ hYZ_eq
        exact ⟨φ₁.trans φ₂⟩
    exact hind htrans hdeg

/-- Mixed graphs on `Fin n` of size `m`. -/
@[expose]
def MixedGraphOfSize (n m : ℕ) : Type :=
  { G : MixedGraph (Fin n) //
    @mixedSize (Fin n) _ G (Classical.decRel _) (Classical.decRel _) = m }

/-- Isomorphism equivalence relation on mixed graphs of order `n` and size `m`. -/
@[expose]
def mixedGraphIsoSetoid (n m : ℕ) : Setoid (MixedGraphOfSize n m) where
  r G H := Nonempty (G.1.Iso H.1)
  iseqv :=
    ⟨fun G ↦ ⟨MixedGraph.Iso.refl G.1⟩,
     fun ⟨φ⟩ ↦ ⟨φ.symm⟩,
     fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

/-- The set $\mathcal{G}(n, m)$ of isomorphism classes of mixed graphs of order $n$ and size $m$. -/
@[expose]
def GraphClass (n m : ℕ) : Type :=
  Quotient (mixedGraphIsoSetoid n m)

/-- Construct the isomorphism class `[G] ∈ GraphClass n m` of a mixed graph `G` on `Fin n` of
size `m` (independent of the `DecidableRel` instances on `G`). -/
def mkGraphClass {n m : ℕ} (G : MixedGraph (Fin n))
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (hm : mixedSize G = m) :
    GraphClass n m :=
  Quotient.mk (mixedGraphIsoSetoid n m)
    ⟨G, (@mixedSize_eq_of_iso (Fin n) _ (Fin n) _ G G _ _
      (Classical.decRel _) (Classical.decRel _) (MixedGraph.Iso.refl G)).trans hm⟩

/-- Two mixed graphs of order `n` and size `m` represent the same element of `GraphClass n m`
iff they are isomorphic. -/
theorem mkGraphClass_eq_iff {n m : ℕ}
    (G H : MixedGraph (Fin n))
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (hG : mixedSize G = m) (hH : mixedSize H = m) :
    mkGraphClass G hG = mkGraphClass H hH ↔ Nonempty (G.Iso H) :=
  Quotient.eq (r := mixedGraphIsoSetoid n m)

/-- The Kelmans partial order relation on $\mathcal{G}(n, m)$. -/
@[expose]
def graphClassLe {n m : ℕ} : GraphClass n m → GraphClass n m → Prop :=
  Quotient.lift₂ (fun G H : MixedGraphOfSize n m ↦ KelmansLe G.1 H.1) fun _ _ _ _ h₁ h₂ ↦
    propext (kelmansLe_congr_iso h₁ h₂)

/-- Definitional expansion of `graphClassLe`. -/
theorem graphClassLe_def {n m : ℕ} :
    (graphClassLe (n := n) (m := m)) =
      Quotient.lift₂ (fun G H : MixedGraphOfSize n m ↦ KelmansLe G.1 H.1) fun _ _ _ _ h₁ h₂ ↦
        propext (kelmansLe_congr_iso h₁ h₂) :=
  rfl

/-- The Kelmans relation makes $\mathcal{G}(n, m)$ a partially ordered set. -/
scoped instance instPartialOrderGraphClass (n m : ℕ) : PartialOrder (GraphClass n m) where
  le := graphClassLe
  le_refl x := Quotient.inductionOn x fun G ↦ kelmansLe_refl G.1
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ kelmansLe_trans
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦
    Quotient.sound (kelmansLe_antisymm_iso h₁ h₂)

/-- Characterization of `≤` on `GraphClass n m` in terms of `KelmansLe`. -/
@[simp]
theorem mkGraphClass_le_iff {n m : ℕ}
    (G H : MixedGraph (Fin n))
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (hG : mixedSize G = m) (hH : mixedSize H = m) :
    mkGraphClass G hG ≤ mkGraphClass H hH ↔ KelmansLe G H :=
  Iff.rfl

end KelmansPoset

/-! ### 4. Matrix Kelmans compatibility on $A_\alpha(G)$ and monotonicity of $\rho_\alpha$ -/

section AAlphaCompatibility

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma aAlpha_kelmans_or_entry (α : ℝ) {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] (hR : R ↔ P ∨ Q) :
    (if P then 1 - α else 0) +
        (1 - α) * max 0 ((if Q then (1 : ℝ) else 0) - if P then 1 else 0) =
      if R then 1 - α else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hRt : R := hR.mpr (Or.inl hP); simp [hP, hQ, hRt]
  · have hRt : R := hR.mpr (Or.inl hP); simp [hP, hQ, hRt]
  · have hRt : R := hR.mpr (Or.inr hQ); simp [hP, hQ, hRt]
  · have hRf : ¬ R := fun hr ↦ (hR.mp hr).elim hP hQ; simp [hP, hQ, hRf]

private lemma aAlpha_kelmans_and_entry (α : ℝ) {P Q R : Prop}
    [Decidable P] [Decidable Q] [Decidable R] (hR : R ↔ P ∧ Q) :
    (if Q then 1 - α else 0) -
        (1 - α) * max 0 ((if Q then (1 : ℝ) else 0) - if P then 1 else 0) =
      if R then 1 - α else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · have hRt : R := hR.mpr ⟨hP, hQ⟩; simp [hP, hQ, hRt]
  · have hRf : ¬ R := fun hr ↦ hQ (hR.mp hr).2; simp [hP, hQ, hRf]
  · have hRf : ¬ R := fun hr ↦ hP (hR.mp hr).1; simp [hP, hQ, hRf]
  · have hRf : ¬ R := fun hr ↦ hP (hR.mp hr).1; simp [hP, hQ, hRf]

/-- Applying the matrix Kelmans transformation to $A_\alpha(G)$ with diagonal shift
$k = \alpha |N^+_G(b) \setminus (N^+_G(a) \cup \{a\})|$ and off-diagonal shifts
$t_i = (1 - \alpha) \max(0, c_{ib} - c_{ia})$, $s_j = (1 - \alpha) \max(0, c_{bj} - c_{aj})$
yields exactly $A_\alpha(G_b^a)$. -/
theorem aAlphaMatrix_kelmans_eq (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    {a b : V} (hab : a ≠ b) (α : ℝ) :
    let k : ℝ := α * (((outNeighbors G b).erase a \ outNeighbors G a).card : ℝ)
    let t : V → ℝ := fun i ↦ (1 - α) * max 0 (mixedAdjMatrix G i b - mixedAdjMatrix G i a)
    let s : V → ℝ := fun j ↦ (1 - α) * max 0 (mixedAdjMatrix G b j - mixedAdjMatrix G a j)
    (aAlphaMatrix G α).kelmans a b t s k = aAlphaMatrix (kelmansGraph G a b) α := by
  intro k t s
  ext i j
  by_cases hia : i = a
  · by_cases hja : j = a
    · rw [hia, hja, Matrix.kelmans_apply_aa, aAlphaMatrix_apply_self, aAlphaMatrix_apply_self,
        kelmansGraph_outDeg_a_eq_add_sdiff G hab]
      push_cast; dsimp only [k]; ring
    · by_cases hjb : j = b
      · rw [hia, hjb, Matrix.kelmans_apply_ab _ hab, aAlphaMatrix_apply_ne G α hab,
          aAlphaMatrix_apply_ne (kelmansGraph G a b) α hab]
        exact ite_congr_iff (kelmansGraph_toDigraph_adj_ab G hab).symm (1 - α) 0
      · rw [hia, Matrix.kelmans_apply_aj _ a b t s k hja hjb,
          aAlphaMatrix_apply_ne G α (Ne.symm hja),
          aAlphaMatrix_apply_ne (kelmansGraph G a b) α (Ne.symm hja)]
        dsimp only [s]
        rw [mixedAdjMatrix_apply, mixedAdjMatrix_apply]
        exact aAlpha_kelmans_or_entry α (kelmansGraph_toDigraph_adj_aj G a b hja hjb)
  · by_cases hib : i = b
    · by_cases hja : j = a
      · rw [hib, hja, Matrix.kelmans_apply_ba _ hab, aAlphaMatrix_apply_ne G α hab.symm,
          aAlphaMatrix_apply_ne (kelmansGraph G a b) α hab.symm]
        exact ite_congr_iff (kelmansGraph_toDigraph_adj_ba G hab).symm (1 - α) 0
      · by_cases hjb : j = b
        · rw [hib, hjb, Matrix.kelmans_apply_bb _ hab, aAlphaMatrix_apply_self,
            aAlphaMatrix_apply_self]
          have hsub' : (outDeg (kelmansGraph G a b) b : ℝ) +
              (((outNeighbors G b).erase a \ outNeighbors G a).card : ℝ) = (outDeg G b : ℝ) := by
            exact_mod_cast kelmansGraph_outDeg_b_add_sdiff_eq G hab
          dsimp only [k]
          rw [← hsub']; ring
        · rw [hib, Matrix.kelmans_apply_bj _ hab t s k hja hjb,
            aAlphaMatrix_apply_ne G α (Ne.symm hjb),
            aAlphaMatrix_apply_ne (kelmansGraph G a b) α (Ne.symm hjb)]
          dsimp only [s]
          rw [mixedAdjMatrix_apply, mixedAdjMatrix_apply]
          exact aAlpha_kelmans_and_entry α (kelmansGraph_toDigraph_adj_bj G hab hja hjb)
    · by_cases hja : j = a
      · rw [hja, Matrix.kelmans_apply_ia _ a b t s k hia hib,
          aAlphaMatrix_apply_ne G α hia,
          aAlphaMatrix_apply_ne (kelmansGraph G a b) α hia]
        dsimp only [t]
        rw [mixedAdjMatrix_apply, mixedAdjMatrix_apply]
        exact aAlpha_kelmans_or_entry α (kelmansGraph_toDigraph_adj_ia G a b hia hib)
      · by_cases hjb : j = b
        · rw [hjb, Matrix.kelmans_apply_ib _ hab t s k hia hib,
            aAlphaMatrix_apply_ne G α hib,
            aAlphaMatrix_apply_ne (kelmansGraph G a b) α hib]
          dsimp only [t]
          rw [mixedAdjMatrix_apply, mixedAdjMatrix_apply]
          exact aAlpha_kelmans_and_entry α (kelmansGraph_toDigraph_adj_ib G hab hia hib)
        · rw [Matrix.kelmans_apply_other _ a b t s k hia hib hja hjb]
          by_cases hij : i = j
          · rw [hij, aAlphaMatrix_apply_self, aAlphaMatrix_apply_self,
              kelmansGraph_outDeg_other G hab (hij ▸ hia) (hij ▸ hib)]
          · rw [aAlphaMatrix_apply_ne G α hij,
              aAlphaMatrix_apply_ne (kelmansGraph G a b) α hij]
            exact ite_congr_iff (kelmansGraph_toDigraph_adj_other G a b hia hib hja hjb).symm
              (1 - α) 0

/-- For `α ∈ [0, 1]` and `NoArcBetween G a b`, the shift parameters `(t, s, k)` for
`aAlphaMatrix G α` satisfy the symmetry and range inequalities of the matrix Kelmans theorem. -/
theorem aAlphaMatrix_kelmans_params_valid (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    {a b : V} (h : NoArcBetween G a b) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let C : Matrix V V ℝ := aAlphaMatrix G α
    let k : ℝ := α * (((outNeighbors G b).erase a \ outNeighbors G a).card : ℝ)
    let t : V → ℝ := fun i ↦ (1 - α) * max 0 (mixedAdjMatrix G i b - mixedAdjMatrix G i a)
    let s : V → ℝ := fun j ↦ (1 - α) * max 0 (mixedAdjMatrix G b j - mixedAdjMatrix G a j)
    C a b = C b a ∧
      max 0 (C b b - C a a) ≤ k ∧ k ≤ C b b ∧
      (∀ i, i ≠ a → i ≠ b → max 0 (C i b - C i a) ≤ t i ∧ t i ≤ C i b) ∧
      (∀ j, j ≠ a → j ≠ b → max 0 (C b j - C a j) ≤ s j ∧ s j ≤ C b j) := by
  intro C k t s
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  have h1α : 0 ≤ 1 - α := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [C]
    rw [aAlphaMatrix_apply_ne G α hab, aAlphaMatrix_apply_ne G α hab.symm]
    exact ite_congr_iff h.toDigraph_adj_comm (1 - α) 0
  · refine max_le (mul_nonneg hα0 (Nat.cast_nonneg _)) ?_
    dsimp only [C, k]
    rw [aAlphaMatrix_apply_self, aAlphaMatrix_apply_self, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    have hcomm := ite_congr_iff
      (by simpa [mem_outNeighbors] using h.toDigraph_adj_comm :
        b ∈ outNeighbors G a ↔ a ∈ outNeighbors G b) (1 : ℕ) 0
    have hba_le :
        outDeg G b ≤ outDeg G a + ((outNeighbors G b).erase a \ outNeighbors G a).card := by
      rw [outDeg_def, outDeg_def, card_eq_card_erase_add_ite (outNeighbors G b) a,
        card_eq_card_erase_add_ite (outNeighbors G a) b, hcomm, ← sdiff_outNeighbors_erase_eq]
      have hcard := Finset.card_inter_add_card_sdiff ((outNeighbors G b).erase a)
        ((outNeighbors G a).erase b)
      have hinter :
          ((outNeighbors G b).erase a ∩ (outNeighbors G a).erase b).card ≤
            ((outNeighbors G a).erase b).card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    have hba_le' :
        (outDeg G b : ℝ) ≤
          (outDeg G a : ℝ) + (((outNeighbors G b).erase a \ outNeighbors G a).card : ℝ) := by
      exact_mod_cast hba_le
    linarith
  · dsimp only [C, k]
    rw [aAlphaMatrix_apply_self]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    have hsub : (outNeighbors G b).erase a \ outNeighbors G a ⊆ outNeighbors G b :=
      Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset a _)
    rw [outDeg_def]
    exact_mod_cast Finset.card_le_card hsub
  · intro i hia hib
    dsimp only [C, t]
    rw [aAlphaMatrix_apply_ne G α hib, aAlphaMatrix_apply_ne G α hia,
      mixedAdjMatrix_apply, mixedAdjMatrix_apply]
    by_cases h1 : G.toDigraph.Adj i a <;> by_cases h2 : G.toDigraph.Adj i b <;>
      simp only [h1, h2, ↓reduceIte] <;> simp [h1α, hα1]
  · intro j hja hjb
    dsimp only [C, s]
    rw [aAlphaMatrix_apply_ne G α (Ne.symm hjb), aAlphaMatrix_apply_ne G α (Ne.symm hja),
      mixedAdjMatrix_apply, mixedAdjMatrix_apply]
    by_cases h1 : G.toDigraph.Adj a j <;> by_cases h2 : G.toDigraph.Adj b j <;>
      simp only [h1, h2, ↓reduceIte] <;> simp [h1α, hα1]

/-- Counterexample showing that omitting the exclusion of `a` in
$k = \alpha |N^+_G(b) \setminus N^+_G(a)|$ fails when $ab$ is an undirected edge (digon):
for the single undirected edge $K_2$ with $\alpha = 1/2$, the $(0, 0)$ entry of the matrix
Kelmans transform is $1$ whereas the $(0, 0)$ entry of $A_\alpha(G_b^a)$ is $1/2$. -/
theorem erratum_lemma_l2_4_counterexample :
    let G : MixedGraph (Fin 2) := MixedGraph.ofSimpleGraph ⊤
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    let α : ℝ := 1 / 2
    let kOrig : ℝ := α * ((outNeighbors G b \ outNeighbors G a).card : ℝ)
    let t : Fin 2 → ℝ := fun i ↦ (1 - α) * max 0 (mixedAdjMatrix G i b - mixedAdjMatrix G i a)
    let s : Fin 2 → ℝ := fun j ↦ (1 - α) * max 0 (mixedAdjMatrix G b j - mixedAdjMatrix G a j)
    0 ≤ α ∧ α ≤ 1 ∧ NoArcBetween G a b ∧
      (aAlphaMatrix G α).kelmans a b t s kOrig ≠ aAlphaMatrix (kelmansGraph G a b) α := by
  intro G a b α kOrig t s
  refine ⟨by norm_num [α], by norm_num [α], ?_, ?_⟩
  · rw [noArcBetween_def]
    refine ⟨by decide, ?_, ?_⟩ <;> simp [G]
  · intro hmat
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmat
    rw [Matrix.kelmans_apply_aa, aAlphaMatrix_apply_self, aAlphaMatrix_apply_self] at h00
    have hout0 : outNeighbors G 0 = {1} := by
      ext v; fin_cases v <;> simp [G]
    have hout1 : outNeighbors G 1 = {0} := by
      ext v; fin_cases v <;> simp [G]
    have houtK0 : outNeighbors (kelmansGraph G 0 1) 0 = {1} := by
      ext v
      rw [mem_outNeighbors]
      fin_cases v
      · simp [MixedGraph.toDigraph_adj]
      · change (kelmansGraph G 0 1).toDigraph.Adj 0 1 ↔ (1 : Fin 2) ∈ ({1} : Finset (Fin 2))
        rw [kelmansGraph_toDigraph_adj_ab G (by decide : (0 : Fin 2) ≠ 1)]
        simp [G]
    have hsdiff : (outNeighbors G 1 \ outNeighbors G 0).card = 1 := by
      rw [hout1, hout0]; decide
    have hdeg0 : outDeg G 0 = 1 := by rw [outDeg_def, hout0]; simp
    have hdegK0 : outDeg (kelmansGraph G 0 1) 0 = 1 := by rw [outDeg_def, houtK0]; simp
    dsimp only [kOrig, a, b, α] at h00
    rw [hdeg0, hdegK0, hsdiff] at h00
    norm_num at h00

/-- Isomorphic mixed graphs have the same $A_\alpha$-spectral radius for every `α : ℝ`. -/
theorem aAlphaRadius_eq_of_iso_all {W : Type*} [Fintype W] [DecidableEq W]
    {G : MixedGraph V} {H : MixedGraph W}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (φ : G.Iso H) (α : ℝ) :
    aAlphaRadius G α = aAlphaRadius H α := by
  rw [aAlphaRadius_def, aAlphaRadius_def, ← aAlphaMatrix_submatrix_iso φ α,
    ← MixedGraph.Iso.coe_toEquiv]
  exact Matrix.perronRoot_submatrix_equiv (aAlphaMatrix H α) φ.toEquiv

private noncomputable def aAlphaRadiusCl (X : MixedGraph V) (α : ℝ) : ℝ :=
  @aAlphaRadius V _ _ X (Classical.decRel _) (Classical.decRel _) α

private lemma aAlphaRadiusCl_eq (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (α : ℝ) :
    aAlphaRadiusCl X α = aAlphaRadius X α :=
  @aAlphaRadius_eq_of_iso_all V _ _ V _ _ X X
    (Classical.decRel _) (Classical.decRel _) _ _ (MixedGraph.Iso.refl X) α

/-- For `α ∈ [0, 1]`, a mixed-graph Kelmans transformation does not decrease $\rho_\alpha$. -/
theorem aAlphaRadius_kelmansGraph_le (G : MixedGraph V)
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    {a b : V} (h : NoArcBetween G a b) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius G α ≤ aAlphaRadius (kelmansGraph G a b) α := by
  have hab : a ≠ b := ((noArcBetween_def G a b).mp h).1
  obtain ⟨hcab, hk_lo, hk_hi, ht, hs⟩ := aAlphaMatrix_kelmans_params_valid G h hα0 hα1
  rw [aAlphaRadius_def, aAlphaRadius_def, ← aAlphaMatrix_kelmans_eq G hab α]
  exact matrix_kelmans_perronRoot_le (aAlphaMatrix_nonneg G hα0 hα1) hab hcab hk_lo hk_hi
    (fun i hia hib ↦ (ht i hia hib).1) (fun i hia hib ↦ (ht i hia hib).2)
    (fun j hja hjb ↦ (hs j hja hjb).1) (fun j hja hjb ↦ (hs j hja hjb).2)

/-- For `α ∈ [0, 1]`, the $A_\alpha$-spectral radius is monotone with respect to `KelmansLe`. -/
theorem aAlphaRadius_le_of_kelmansLe {G H : MixedGraph V}
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    [DecidableRel H.digon.Adj] [DecidableRel H.arc]
    (hle : KelmansLe G H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadius G α ≤ aAlphaRadius H α := by
  rw [← aAlphaRadiusCl_eq G α, ← aAlphaRadiusCl_eq H α]
  have hstep : ∀ {X Y : MixedGraph V}, KelmansStep X Y →
      aAlphaRadiusCl X α ≤ aAlphaRadiusCl Y α := by
    intro X Y ⟨a, b, hab, ⟨φ⟩⟩
    let _ : DecidableRel X.digon.Adj := Classical.decRel _
    let _ : DecidableRel X.arc := Classical.decRel _
    have hY : aAlphaRadiusCl Y α = aAlphaRadius (kelmansGraph X a b) α := by
      rw [← aAlphaRadiusCl_eq (kelmansGraph X a b) α]
      exact (@aAlphaRadius_eq_of_iso_all V _ _ V _ _ (kelmansGraph X a b) Y
        (Classical.decRel _) (Classical.decRel _) (Classical.decRel _)
        (Classical.decRel _) φ α).symm
    rw [aAlphaRadiusCl_eq X α, hY]
    exact aAlphaRadius_kelmansGraph_le X hab hα0 hα1
  rw [kelmansLe_def] at hle
  rcases hle with hφ | htrans
  · obtain ⟨φ⟩ := hφ
    have heq : aAlphaRadiusCl G α = aAlphaRadiusCl H α :=
      @aAlphaRadius_eq_of_iso_all V _ _ V _ _ G H
        (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ α
    rw [heq]
  · induction htrans with
    | single hs => exact hstep hs
    | tail _ hs ih => exact ih.trans (hstep hs)

/-- The $A_\alpha$-spectral radius $\rho_\alpha([G])$ lifted to the isomorphism poset
$\mathcal{G}(n, m)$. -/
noncomputable def aAlphaRadiusClass {n m : ℕ} (x : GraphClass n m) (α : ℝ) : ℝ :=
  Quotient.liftOn x
    (fun G : MixedGraphOfSize n m ↦ aAlphaRadiusCl G.1 α)
    fun G H ⟨φ⟩ ↦
      @aAlphaRadius_eq_of_iso_all (Fin n) _ _ (Fin n) _ _ G.1 H.1
        (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) (Classical.decRel _) φ α

/-- Evaluation of `aAlphaRadiusClass` on an explicit representative `mkGraphClass G hm`. -/
@[simp]
theorem aAlphaRadiusClass_mk {n m : ℕ} (G : MixedGraph (Fin n))
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] (hm : mixedSize G = m) (α : ℝ) :
    aAlphaRadiusClass (mkGraphClass G hm) α = aAlphaRadius G α :=
  aAlphaRadiusCl_eq G α

/-- For `α ∈ [0, 1]`, the $A_\alpha$-spectral radius is monotone on the poset
$(\mathcal{G}(n, m), \le)$. -/
theorem aAlphaRadiusClass_mono {n m : ℕ} {x y : GraphClass n m} (hxy : x ≤ y)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    aAlphaRadiusClass x α ≤ aAlphaRadiusClass y α := by
  refine Quotient.inductionOn₂ x y (fun G H hGH ↦ ?_) hxy
  let _ : DecidableRel G.1.digon.Adj := Classical.decRel _
  let _ : DecidableRel G.1.arc := Classical.decRel _
  let _ : DecidableRel H.1.digon.Adj := Classical.decRel _
  let _ : DecidableRel H.1.arc := Classical.decRel _
  change aAlphaRadiusCl G.1 α ≤ aAlphaRadiusCl H.1 α
  rw [aAlphaRadiusCl_eq G.1 α, aAlphaRadiusCl_eq H.1 α]
  exact aAlphaRadius_le_of_kelmansLe hGH hα0 hα1

end AAlphaCompatibility

end Papers.arxiv_2112_01721
