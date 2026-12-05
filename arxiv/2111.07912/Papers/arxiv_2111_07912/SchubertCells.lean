module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertVariety
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2111_07912.GaussianGenerating

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Schubert Cells, Schubert Varieties, and Finite Flag and Grassmannian Cardinalities

This module formalizes Subsections 1.1 and 3.1 of Nicholas Ovenhouse, *"$q$-Rationals and Finite
Schubert Varieties"* (`arXiv:2111.07912`, `qrats.tex`), developing
the reversed boundary-path pivot set $I_\lambda \in \binom{[n]}{k}$, reduced row echelon open
Schubert cells $\Omega^\circ_\lambda \subseteq \mathrm{Gr}_k(n)$, their affine parameterization by
$\mathbb{K}^{|\lambda|}$, closed Schubert varieties $\Omega_\lambda$ and cell decomposition
$\Omega_\lambda = \bigcup_{\mu \le \lambda} \Omega^\circ_\mu$, and finite-field cardinalities of
$\mathrm{Fl}(n)$, $\mathrm{Gr}_k(n)$, and $\mathbb{P}^{n-1}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.fitsInBox_of_le`, `Papers.arxiv_2111_07912.pivotOrderEmb`,
  `Papers.arxiv_2111_07912.pivotColSet`, `Papers.arxiv_2111_07912.boxDiagramEquivColSet`.
- `Papers.arxiv_2111_07912.IsRrefOfShape`, `Papers.arxiv_2111_07912.openSchubertCell`,
  `Papers.arxiv_2111_07912.revStdBasis`, `Papers.arxiv_2111_07912.rrefMatrix`,
  `Papers.arxiv_2111_07912.existsUnique_rref_of_mem_openSchubertCell`,
  `Papers.arxiv_2111_07912.openSchubertCellEquivFun`,
  `Papers.arxiv_2111_07912.natCard_openSchubertCell`,
  `Papers.arxiv_2111_07912.ncard_openSchubertCell`,
  `Papers.arxiv_2111_07912.pairwiseDisjoint_openSchubertCell`,
  `Papers.arxiv_2111_07912.iUnion_openSchubertCell_eq_univ`,
  `Papers.arxiv_2111_07912.ncard_biUnion_openSchubertCell`.
- `Papers.arxiv_2111_07912.schubertVariety`,
  `Papers.arxiv_2111_07912.schubertVariety_eq_biUnion_openSchubertCell`,
  `Papers.arxiv_2111_07912.openSchubertCell_subset_schubertVariety`,
  `Papers.arxiv_2111_07912.schubertVariety_boxTop_eq_univ`.
- `Papers.arxiv_2111_07912.natCard_grassmannian_eq_qBinom`,
  `Papers.arxiv_2111_07912.natCard_grassmannian_module_eq_qBinom`,
  `Papers.arxiv_2111_07912.natCard_projectivization_eq_qInt`,
  `Papers.arxiv_2111_07912.natCard_projectivization_mul_sub_one`,
  `Papers.arxiv_2111_07912.completeFlagSuccEquiv`,
  `Papers.arxiv_2111_07912.natCard_completeFlag_eq_qFactorial`,
  `Papers.arxiv_2111_07912.natCard_completeFlag_module_eq_qFactorial`.

## Source correspondence

- `qrats.tex` (`\label{sec:geometry_finite}`, lines 131–170, and
  `\label{sec:Schubert}`, lines 881–971):
  - `\label{thm:finite_variety_sizes}` (Theorem 1.1.1(a)–(b), lines 153–159, and lines 966–971):
    `completeFlagSuccEquiv`, `natCard_completeFlag_eq_qFactorial`,
    `natCard_completeFlag_module_eq_qFactorial`,
    `natCard_grassmannian_eq_sum_ncard_openSchubertCell`, `natCard_grassmannian_eq_qBinom`,
    `natCard_grassmannian_module_eq_qBinom`.
  - `\label{ex:projective_space}` (Example 1.1.1, lines 163–170):
    `natCard_projectivization_eq_qInt`, `natCard_projectivization_module_eq_qInt`,
    `natCard_projectivization_mul_sub_one`.
  - Reversed boundary-path bijection $Y_{n, k} \xrightarrow{\sim} \binom{[n]}{k}$ (lines 894–900):
    `fitsInBox_of_le`, `pivotOrderEmb`, `pivotColSet`, `pivotColSet_eq_map_pivotOrderEmb`,
    `card_pivotColSet`, `boxDiagramEquivColSet`.
  - Open Schubert cells $\Omega^\circ_\lambda$ and $\mathbb{K}^{|\lambda|}$ parameterization
    (Definition 3.1.1, lines 903–913): `IsRrefOfShape`, `openSchubertCell`, `revStdBasis`,
    `mem_openSchubertCell_iff_mem_grassmannianSchubertCell`, `rrefMatrix`,
    `existsUnique_rref_of_mem_openSchubertCell`, `openSchubertCellEquivFun`,
    `natCard_openSchubertCell`, `ncard_openSchubertCell`.
  - `\label{fig:schubert_cell}` (Example 3.1.1, Figure 7, lines 916–948):
    `fitsInBox_three_two_two_one`, `pivotColSet_three_two_two_one`,
    `isRrefOfShape_three_two_two_one`, `ncard_openSchubertCell_three_two_two_one`.
  - Schubert varieties $\Omega_\lambda$ and cell decomposition (Definition 3.1.2, lines 952–962):
    `pairwiseDisjoint_openSchubertCell`, `disjoint_openSchubertCell_of_ne`,
    `iUnion_openSchubertCell_eq_univ`, `ncard_biUnion_openSchubertCell`, `schubertVariety`,
    `schubertVariety_eq_biUnion_openSchubertCell`, `openSchubertCell_subset_schubertVariety`,
    `schubertVariety_mono`, `schubertVariety_boxTop_eq_univ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

/-! ### Box diagram downward closure and reversed boundary-path pivot columns $I_\lambda$ -/

/-- Downward closure of `YoungDiagram.FitsInBox` in Young's lattice. -/
theorem fitsInBox_of_le {k m : ℕ} {mu lam : YoungDiagram} (h : mu ≤ lam)
    (hlam : lam.FitsInBox k m) : mu.FitsInBox k m := by
  rw [YoungDiagram.fitsInBox_iff] at hlam ⊢
  exact ⟨not_lt.mp fun hc ↦ (YoungDiagram.mem_iff_lt_colLen.mp
      (h (YoungDiagram.mem_iff_lt_colLen.mpr hc))).not_ge hlam.1,
    not_lt.mp fun hr ↦ (YoungDiagram.mem_iff_lt_rowLen.mp
      (h (YoungDiagram.mem_iff_lt_rowLen.mpr hr))).not_ge hlam.2⟩

/-- Strictly increasing pivot column embedding `Fin k ↪o Fin n` for $\lambda \in Y_{n, k}$
(`k ≤ n`), sending row $i$ to column $(n - k) + i - \lambda_i$. -/
def pivotOrderEmb {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : Fin k ↪o Fin n :=
  lam.pivotEmb.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toOrderEmbedding

/-- Unfolds `pivotOrderEmb` via `YoungDiagram.BoxDiagram.pivotEmb` and `Fin.castOrderIso`. -/
theorem pivotOrderEmb_def {k n : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    pivotOrderEmb hk lam =
      lam.pivotEmb.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toOrderEmbedding := by rfl

@[simp] theorem coe_pivotOrderEmb_apply {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (i : Fin k) :
    (pivotOrderEmb hk lam i : ℕ) = (n - k) + i.val - lam.1.rowLen i.val := by
  simp [pivotOrderEmb]

/-- The $k$-element pivot column subset $I_\lambda \subseteq \mathrm{Fin}\,n$ of
$\lambda \in Y_{n, k}$, obtained by traversing `boxDiagramEquivGridPath hk lam` backwards and
selecting vertical (`Step.U`) steps. -/
def pivotColSet {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦ (boxDiagramEquivGridPath hk lam).steps (Fin.rev t) = Step.U

/-- Unfolds `pivotColSet` as the reversed-step filter of `boxDiagramEquivGridPath`. -/
theorem pivotColSet_def {k n : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    pivotColSet hk lam = Finset.univ.filter fun t : Fin n ↦
      (boxDiagramEquivGridPath hk lam).steps (Fin.rev t) = Step.U := by rfl

@[simp] theorem mem_pivotColSet_iff {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (t : Fin n) :
    t ∈ pivotColSet hk lam ↔ (boxDiagramEquivGridPath hk lam).steps (Fin.rev t) = Step.U := by
  simp [pivotColSet]

/-- `pivotColSet hk lam` equals the image of `pivotOrderEmb hk lam`. -/
theorem pivotColSet_eq_map_pivotOrderEmb {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    pivotColSet hk lam = Finset.univ.map (pivotOrderEmb hk lam).toEmbedding := by
  ext t
  have ht : Fin.rev ((t.cast (Nat.add_sub_of_le hk).symm).cast (Nat.add_sub_of_le hk)) =
      Fin.rev t := by simp
  rw [mem_pivotColSet_iff, ← ht, steps_boxDiagramEquivGridPath_rev_iff,
    YoungDiagram.BoxDiagram.mem_pivotFinset_iff, Finset.mem_map]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩⟩
  · change (Fin.castOrderIso (Nat.add_sub_of_le hk)) (lam.pivotEmb i) = t
    simp [hi]
  · change (Fin.castOrderIso (Nat.add_sub_of_le hk)) (lam.pivotEmb i) = t at hi
    simp [← hi]

/-- Every pivot column set $I_\lambda$ has cardinality $k$. -/
@[simp] theorem card_pivotColSet {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (pivotColSet hk lam).card = k := by
  rw [pivotColSet_eq_map_pivotOrderEmb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma pivotColSet_eq_map_pivotFinset {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    pivotColSet hk lam =
      lam.pivotFinset.map (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv.toEmbedding := by
  rw [pivotColSet_eq_map_pivotOrderEmb, YoungDiagram.BoxDiagram.pivotFinset_def, Finset.map_map]
  rfl

/-- Bijection $Y_{n, k} \xrightarrow{\sim} \binom{[n]}{k}$ sending $\lambda$ to
`pivotColSet hk lam`. -/
def boxDiagramEquivColSet {k n : ℕ} (hk : k ≤ n) :
    YoungDiagram.BoxDiagram k (n - k) ≃ Set.powersetCard (Fin n) k where
  toFun lam := ⟨pivotColSet hk lam, Set.powersetCard.mem_iff.mpr (card_pivotColSet hk lam)⟩
  invFun S := (YoungDiagram.BoxDiagram.equivPowersetCard k (n - k)).symm
    (Set.powersetCard.map k (Fin.castOrderIso (Nat.add_sub_of_le hk)).symm.toEquiv.toEmbedding S)
  left_inv lam := by
    apply (YoungDiagram.BoxDiagram.equivPowersetCard k (n - k)).injective
    rw [Equiv.apply_symm_apply]; ext t
    simp [Set.powersetCard.val_map, pivotColSet_eq_map_pivotFinset]
  right_inv S := by
    ext t; change t ∈ pivotColSet hk _ ↔ t ∈ S.1
    rw [pivotColSet_eq_map_pivotFinset, YoungDiagram.BoxDiagram.pivotFinset_equivPowersetCard_symm]
    simp [Set.powersetCard.val_map]

@[simp] theorem coe_boxDiagramEquivColSet_apply {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    ((boxDiagramEquivColSet hk lam : Set.powersetCard (Fin n) k) : Finset (Fin n)) =
      pivotColSet hk lam := by rfl

@[simp] theorem pivotColSet_boxDiagramEquivColSet_symm {k n : ℕ} (hk : k ≤ n)
    (S : Set.powersetCard (Fin n) k) :
    pivotColSet hk ((boxDiagramEquivColSet hk).symm S) = S.1 :=
  congrArg Subtype.val ((boxDiagramEquivColSet hk).apply_symm_apply S)

/-! ### Open Schubert cells $\Omega^\circ_\lambda$ and reversed standard-basis bridge -/

/-- Reduced row echelon matrix predicate of shape $\lambda \in Y_{n, k}$ (`k ≤ n`): a $k \times n$
matrix `M` has the identity submatrix in columns `pivotOrderEmb hk lam` and zeros strictly to the
left of each row's pivot. -/
def IsRrefOfShape {K : Type*} [Zero K] [One K] {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (M : Matrix (Fin k) (Fin n) K) : Prop :=
  (∀ i r : Fin k, M i (pivotOrderEmb hk lam r) = if i = r then 1 else 0) ∧
    (∀ (i : Fin k) (j : Fin n), j < pivotOrderEmb hk lam i → M i j = 0)

/-- Unfolds `IsRrefOfShape`. -/
theorem isRrefOfShape_def {K : Type*} [Zero K] [One K] {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (M : Matrix (Fin k) (Fin n) K) :
    IsRrefOfShape hk lam M =
      ((∀ i r : Fin k, M i (pivotOrderEmb hk lam r) = if i = r then 1 else 0) ∧
        (∀ (i : Fin k) (j : Fin n), j < pivotOrderEmb hk lam i → M i j = 0)) := by rfl

@[simp] theorem isRrefOfShape_iff {K : Type*} [Zero K] [One K] {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (M : Matrix (Fin k) (Fin n) K) :
    IsRrefOfShape hk lam M ↔
      (∀ i r : Fin k, M i (pivotOrderEmb hk lam r) = if i = r then 1 else 0) ∧
        (∀ (i : Fin k) (j : Fin n), j < pivotOrderEmb hk lam i → M i j = 0) := by rfl

/-- The open Schubert cell $\Omega^\circ_\lambda \subseteq \mathrm{Gr}_k(K^n)$ (`k ≤ n`),
consisting of $k$-planes spanned by the rows of a $k \times n$ matrix satisfying
`IsRrefOfShape hk ⟨lam, hlam⟩`. -/
def openSchubertCell (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) {lam : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) : Set (Grassmannian K k (Fin n → K)) :=
  {W | ∃ M : Matrix (Fin k) (Fin n) K,
    IsRrefOfShape hk ⟨lam, hlam⟩ M ∧ Submodule.span K (Set.range M) = W.submodule}

/-- Unfolds `openSchubertCell`. -/
theorem openSchubertCell_def (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) {lam : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) :
    openSchubertCell K hk hlam =
      {W | ∃ M : Matrix (Fin k) (Fin n) K,
        IsRrefOfShape hk ⟨lam, hlam⟩ M ∧ Submodule.span K (Set.range M) = W.submodule} := by rfl

@[simp] theorem mem_openSchubertCell_iff {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) {W : Grassmannian K k (Fin n → K)} :
    W ∈ openSchubertCell K hk hlam ↔
      ∃ M : Matrix (Fin k) (Fin n) K,
        IsRrefOfShape hk ⟨lam, hlam⟩ M ∧ Submodule.span K (Set.range M) = W.submodule := by rfl

private def revIndexEquiv {k n : ℕ} (hk : k ≤ n) : Fin n ≃ Fin (k + (n - k)) :=
  Fin.revPerm.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv.symm

private lemma revIndexEquiv_apply {k n : ℕ} (hk : k ≤ n) (j : Fin n) :
    revIndexEquiv hk j = (Fin.rev j).cast (Nat.add_sub_of_le hk).symm := rfl

private lemma revIndexEquiv_symm_apply {k n : ℕ} (hk : k ≤ n) (s : Fin (k + (n - k))) :
    (revIndexEquiv hk).symm s = Fin.rev (s.cast (Nat.add_sub_of_le hk)) := rfl

/-- Reversed standard basis of $K^n$ indexed by `Fin (k + (n - k))` (`k ≤ n`). -/
noncomputable def revStdBasis (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) :
    Module.Basis (Fin (k + (n - k))) K (Fin n → K) :=
  (Pi.basisFun K (Fin n)).reindex (revIndexEquiv hk)

/-- Unfolds `revStdBasis` via `(Pi.basisFun K (Fin n)).reindex`. -/
theorem revStdBasis_def (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) :
    revStdBasis K hk =
      (Pi.basisFun K (Fin n)).reindex
        (Fin.revPerm.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv.symm) := by rfl

@[simp] theorem revStdBasis_apply (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    (s : Fin (k + (n - k))) :
    revStdBasis K hk s = Pi.single (Fin.rev (s.cast (Nat.add_sub_of_le hk))) 1 := by
  rw [revStdBasis, Module.Basis.reindex_apply, Pi.basisFun_apply, revIndexEquiv_symm_apply]

@[simp] theorem revStdBasis_repr_apply (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    (v : Fin n → K) (s : Fin (k + (n - k))) :
    (revStdBasis K hk).repr v s = v (Fin.rev (s.cast (Nat.add_sub_of_le hk))) := by
  rw [revStdBasis, Module.Basis.repr_reindex_apply, Pi.basisFun_repr, revIndexEquiv_symm_apply]

private lemma dual_pivotEmb_eq_revIndexEquiv {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (i : Fin k) :
    lam.dual.pivotEmb (Fin.rev i) = revIndexEquiv hk (pivotOrderEmb hk lam i) := by
  apply Fin.ext
  rw [YoungDiagram.BoxDiagram.coe_pivotEmb_apply,
    YoungDiagram.BoxDiagram.rowLen_dual_of_lt lam (Fin.rev i).isLt, Fin.val_rev,
    revIndexEquiv_apply, Fin.val_cast, Fin.val_rev, coe_pivotOrderEmb_apply]
  have hi := i.isLt
  have hsub : k - 1 - (k - (i.val + 1)) = i.val := by omega
  rw [hsub]
  have hrow := lam.rowLen_le i.val
  omega

private lemma revIndexEquiv_symm_dual_pivotEmb {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (r : Fin k) :
    (revIndexEquiv hk).symm (lam.dual.pivotEmb r) = pivotOrderEmb hk lam (Fin.rev r) := by
  have h := dual_pivotEmb_eq_revIndexEquiv hk lam (Fin.rev r)
  rw [Fin.rev_rev] at h
  exact (Equiv.symm_apply_eq (revIndexEquiv hk)).mpr h

private lemma mem_revStdBasis_flag_succ_iff {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    (s : Fin (k + (n - k))) (v : Fin n → K) :
    v ∈ (revStdBasis K hk).flag s.succ ↔ ∀ j : Fin n, j < (revIndexEquiv hk).symm s → v j = 0 := by
  rw [Module.Basis.mem_flag_iff_repr_eq_zero]
  refine ⟨fun h j hj ↦ ?_, fun h t ht ↦ ?_⟩
  · have hst : s.succ ≤ (revIndexEquiv hk j).castSucc := by
      rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, revIndexEquiv_apply, Fin.val_cast,
        Fin.val_rev]
      rw [Fin.lt_def, revIndexEquiv_symm_apply, Fin.val_rev, Fin.val_cast] at hj
      have := j.isLt; have := s.isLt; omega
    simpa [revStdBasis_repr_apply, revIndexEquiv_apply] using h (revIndexEquiv hk j) hst
  · rw [revStdBasis_repr_apply, ← revIndexEquiv_symm_apply hk]
    refine h _ ?_
    rw [Fin.lt_def, revIndexEquiv_symm_apply, revIndexEquiv_symm_apply, Fin.val_rev, Fin.val_rev,
      Fin.val_cast, Fin.val_cast]
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at ht
    have := t.isLt; have := s.isLt; omega

private lemma stdOppositeFlag_subspace_eq_revStdBasis_flag {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) (m : ℕ) (hm : m < n + 1) :
    (Module.stdOppositeFlag K n).subspace ⟨m, hm⟩ =
      (revStdBasis K hk).flag ⟨m, by omega⟩ := by
  ext v
  rw [Module.mem_stdOppositeFlag_subspace_iff, Module.Basis.mem_flag_iff_repr_eq_zero]
  refine ⟨fun h s hs ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [revStdBasis_repr_apply]; refine h _ ?_; rw [Fin.rev_rev, Fin.val_cast]
    exact Fin.le_def.mp hs
  · have h' := h (revIndexEquiv hk j) (Fin.le_def.mpr (by
      simpa [Fin.val_castSucc, revIndexEquiv_apply] using hj))
    simpa [revStdBasis_repr_apply, revIndexEquiv_apply] using h'

/-- Canonical reduced row echelon matrix representative of $W \in \Omega^\circ_\lambda$. -/
noncomputable def rrefMatrix {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (W : Grassmannian K k (Fin n → K)) :
    Matrix (Fin k) (Fin n) K :=
  fun i ↦ (revStdBasis K hk).flagEchelon W.submodule (lam.dual.pivotEmb (Fin.rev i))

/-- Unfolds `rrefMatrix` via `Module.Basis.flagEchelon` on `revStdBasis`. -/
theorem rrefMatrix_def {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (W : Grassmannian K k (Fin n → K)) (i : Fin k) :
    rrefMatrix hk lam W i =
      (revStdBasis K hk).flagEchelon W.submodule (lam.dual.pivotEmb (Fin.rev i)) := by rfl

private lemma isRrefOfShape_and_span_rrefMatrix_of_flagPivots {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) {W : Grassmannian K k (Fin n → K)}
    (hpiv : (revStdBasis K hk).flagPivots W.submodule = lam.dual.pivotFinset) :
    IsRrefOfShape hk lam (rrefMatrix hk lam W) ∧
      Submodule.span K (Set.range (rrefMatrix hk lam W)) = W.submodule := by
  have hmem_piv : ∀ r : Fin k,
      lam.dual.pivotEmb r ∈ (revStdBasis K hk).flagPivots W.submodule := fun r ↦ by
    rw [hpiv, YoungDiagram.BoxDiagram.mem_pivotFinset_iff]; exact ⟨r, rfl⟩
  refine ⟨⟨fun i r ↦ ?_, fun i j hj ↦ ?_⟩, ?_⟩
  · have hrep := (revStdBasis K hk).repr_flagEchelon (lam.dual.pivotEmb (Fin.rev i))
      (hmem_piv (Fin.rev r))
    rw [revStdBasis_repr_apply, ← revIndexEquiv_symm_apply hk, revIndexEquiv_symm_dual_pivotEmb,
      Fin.rev_rev, Finsupp.single_apply] at hrep
    rw [rrefMatrix_def, hrep]
    exact if_congr (by simp [Fin.rev_inj]) rfl rfl
  · have hfl := (revStdBasis K hk).flagEchelon_mem_flag W.submodule
      (lam.dual.pivotEmb (Fin.rev i))
    rw [mem_revStdBasis_flag_succ_iff, revIndexEquiv_symm_dual_pivotEmb, Fin.rev_rev] at hfl
    exact hfl j hj
  · have hrange : Set.range (rrefMatrix hk lam W) =
        Set.range (fun s : (revStdBasis K hk).flagPivots W.submodule ↦
          (revStdBasis K hk).flagEchelon W.submodule s) := by
      ext v; simp only [Set.mem_range]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨_, hmem_piv (Fin.rev i)⟩, hi⟩, fun ⟨⟨s, hs⟩, hv⟩ ↦ ?_⟩
      obtain ⟨r, rfl⟩ := YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mp (hpiv ▸ hs)
      exact ⟨Fin.rev r, by rw [rrefMatrix_def, Fin.rev_rev]; exact hv⟩
    rw [hrange, (revStdBasis K hk).span_flagEchelon]

private lemma flagPivots_and_eq_rrefMatrix_of_isRrefOfShape {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) {W : Grassmannian K k (Fin n → K)}
    {M : Matrix (Fin k) (Fin n) K} (hM : IsRrefOfShape hk lam M)
    (hspan : Submodule.span K (Set.range M) = W.submodule) :
    (revStdBasis K hk).flagPivots W.submodule = lam.dual.pivotFinset ∧
      M = rrefMatrix hk lam W := by
  let idxOf : lam.dual.pivotFinset → Fin k :=
    Fin.revPerm ∘ (lam.dual.pivotFinset.orderIsoOfFin lam.dual.card_pivotFinset).symm
  have hpiv_idx : ∀ s : lam.dual.pivotFinset,
      lam.dual.pivotEmb (Fin.rev (idxOf s)) = s.1 := fun s ↦ by
    have hord : lam.dual.pivotFinset.orderEmbOfFin lam.dual.card_pivotFinset =
        lam.dual.pivotEmb :=
      (Finset.orderEmbOfFin_unique' lam.dual.card_pivotFinset
        fun i ↦ YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mpr ⟨i, rfl⟩).symm
    change lam.dual.pivotEmb
      (Fin.rev (Fin.rev ((lam.dual.pivotFinset.orderIsoOfFin _).symm s))) = s.1
    rw [Fin.rev_rev, ← hord]
    exact congrArg Subtype.val (OrderIso.apply_symm_apply
      (lam.dual.pivotFinset.orderIsoOfFin lam.dual.card_pivotFinset) s)
  have hbij : Function.Bijective idxOf :=
    Fin.revPerm.bijective.comp
      (lam.dual.pivotFinset.orderIsoOfFin lam.dual.card_pivotFinset).symm.bijective
  let v : lam.dual.pivotFinset → (Fin n → K) := fun s ↦ M (idxOf s)
  have hrange : Set.range v = Set.range M := hbij.surjective.range_comp M
  have hv_flag : ∀ s : lam.dual.pivotFinset, v s ∈ (revStdBasis K hk).flag s.1.succ := fun s ↦ by
    rw [mem_revStdBasis_flag_succ_iff, ← hpiv_idx s, revIndexEquiv_symm_dual_pivotEmb,
      Fin.rev_rev]
    exact hM.2 (idxOf s)
  have hv_repr : ∀ (s : lam.dual.pivotFinset) (t : Fin (k + (n - k))),
      t ∈ lam.dual.pivotFinset →
        (revStdBasis K hk).repr (v s) t = Finsupp.single s.1 1 t := by
    intro s t ht
    obtain ⟨r, rfl⟩ := YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mp ht
    rw [revStdBasis_repr_apply, ← revIndexEquiv_symm_apply hk, revIndexEquiv_symm_dual_pivotEmb]
    change M (idxOf s) (pivotOrderEmb hk lam (Fin.rev r)) = _
    rw [hM.1 (idxOf s) (Fin.rev r), Finsupp.single_apply, ← hpiv_idx s]
    exact if_congr ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by
      have hr := lam.dual.pivotEmb.injective h
      simpa using congrArg Fin.rev hr⟩ rfl rfl
  have hpiv : (revStdBasis K hk).flagPivots W.submodule = lam.dual.pivotFinset := by
    rw [← hspan, ← hrange]; exact (revStdBasis K hk).flagPivots_span_eq hv_flag hv_repr
  refine ⟨hpiv, funext fun i ↦ ?_⟩
  let s : lam.dual.pivotFinset :=
    ⟨lam.dual.pivotEmb (Fin.rev i), YoungDiagram.BoxDiagram.mem_pivotFinset_iff.mpr ⟨_, rfl⟩⟩
  have his : idxOf s = i := by
    simpa using congrArg Fin.rev (lam.dual.pivotEmb.injective (hpiv_idx s))
  have hMi : M i = v s := congrArg M his.symm
  rw [hMi]
  exact (revStdBasis K hk).eq_flagEchelon
    (hMi ▸ hspan ▸ Submodule.subset_span (Set.mem_range_self i))
    fun t ht ↦ hv_repr s t (hpiv ▸ ht)

/-- Bridge between $\Omega^\circ_\lambda$ and `Module.Basis.grassmannianSchubertCell` on
`revStdBasis K hk` at the complementary dual box diagram $\lambda^\vee$. -/
theorem mem_openSchubertCell_iff_mem_grassmannianSchubertCell {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k))
    {W : Grassmannian K k (Fin n → K)} :
    W ∈ openSchubertCell K hk hlam ↔
      W.submodule ∈
        (revStdBasis K hk).grassmannianSchubertCell (YoungDiagram.BoxDiagram.dual ⟨lam, hlam⟩) := by
  rw [mem_openSchubertCell_iff, Module.Basis.mem_grassmannianSchubertCell_iff]
  exact ⟨fun ⟨M, hM, hspan⟩ ↦ (flagPivots_and_eq_rrefMatrix_of_isRrefOfShape hk ⟨lam, hlam⟩
      hM hspan).1,
    fun hpiv ↦ ⟨rrefMatrix hk ⟨lam, hlam⟩ W,
      isRrefOfShape_and_span_rrefMatrix_of_flagPivots hk ⟨lam, hlam⟩ hpiv⟩⟩

/-- For $W \in \Omega^\circ_\lambda$, `rrefMatrix` satisfies `IsRrefOfShape` and spans
`W.submodule`. -/
theorem rrefMatrix_spec {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n) {lam : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) {W : Grassmannian K k (Fin n → K)}
    (hW : W ∈ openSchubertCell K hk hlam) :
    IsRrefOfShape hk ⟨lam, hlam⟩ (rrefMatrix hk ⟨lam, hlam⟩ W) ∧
      Submodule.span K (Set.range (rrefMatrix hk ⟨lam, hlam⟩ W)) = W.submodule :=
  isRrefOfShape_and_span_rrefMatrix_of_flagPivots hk ⟨lam, hlam⟩
    (Module.Basis.mem_grassmannianSchubertCell_iff.mp
      ((mem_openSchubertCell_iff_mem_grassmannianSchubertCell hk hlam).mp hW))

/-- Every $k$-plane $W \in \Omega^\circ_\lambda$ admits a unique $k \times n$ matrix representative
in reduced row echelon form of shape $\lambda$. -/
theorem existsUnique_rref_of_mem_openSchubertCell {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) {W : Grassmannian K k (Fin n → K)}
    (hW : W ∈ openSchubertCell K hk hlam) :
    ∃! M : Matrix (Fin k) (Fin n) K,
      IsRrefOfShape hk ⟨lam, hlam⟩ M ∧ Submodule.span K (Set.range M) = W.submodule :=
  ⟨rrefMatrix hk ⟨lam, hlam⟩ W, rrefMatrix_spec hk hlam hW, fun _ ⟨hM, hspan⟩ ↦
    (flagPivots_and_eq_rrefMatrix_of_isRrefOfShape hk ⟨lam, hlam⟩ hM hspan).2⟩

private noncomputable def openSchubertCellEquivGrassmannianCell (K : Type*) [Field K] {k n : ℕ}
    (hk : k ≤ n) {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    openSchubertCell K hk hlam ≃
      (revStdBasis K hk).grassmannianSchubertCell
        (YoungDiagram.BoxDiagram.dual ⟨lam, hlam⟩) where
  toFun W := ⟨W.1.submodule,
    (mem_openSchubertCell_iff_mem_grassmannianSchubertCell hk hlam).mp W.2⟩
  invFun U := ⟨⟨U.1, inferInstance, Module.Basis.finrank_of_mem_grassmannianSchubertCell U.2⟩,
    (mem_openSchubertCell_iff_mem_grassmannianSchubertCell hk hlam).mpr U.2⟩
  left_inv _ := Subtype.ext (Grassmannian.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Affine coordinate parameterization $\Omega^\circ_\lambda \xrightarrow{\sim} K^{|\lambda|}$ of
the open Schubert cell $\Omega^\circ_\lambda \subseteq \mathrm{Gr}_k(K^n)$ over any field $K$. -/
noncomputable def openSchubertCellEquivFun (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    openSchubertCell K hk hlam ≃ (Fin lam.card → K) :=
  (openSchubertCellEquivGrassmannianCell K hk hlam).trans <|
    ((revStdBasis K hk).grassmannianSchubertCellEquivFun
      (YoungDiagram.BoxDiagram.dual ⟨lam, hlam⟩)).trans <|
      Equiv.arrowCongr
        (finCongr <| by
          have h := YoungDiagram.BoxDiagram.card_add_card_dual ⟨lam, hlam⟩
          change lam.card + (YoungDiagram.BoxDiagram.dual ⟨lam, hlam⟩).1.card = k * (n - k) at h
          omega)
        (Equiv.refl K)

/-- Over a finite field $K = \mathbb{F}_q$, `Nat.card (openSchubertCell K hk hlam) = q ^ |λ|`. -/
theorem natCard_openSchubertCell (K : Type*) [Field K] [Finite K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    Nat.card (openSchubertCell K hk hlam) = Nat.card K ^ lam.card := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (openSchubertCell K hk hlam) :=
    Fintype.ofEquiv (Fin lam.card → K) (openSchubertCellEquivFun K hk hlam).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (openSchubertCellEquivFun K hk hlam), Fintype.card_fun, Fintype.card_fin]

/-- Over a finite field $K = \mathbb{F}_q$, $|\Omega^\circ_\lambda| = q^{|\lambda|}$. -/
theorem ncard_openSchubertCell (K : Type*) [Field K] [Finite K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    (openSchubertCell K hk hlam).ncard = Nat.card K ^ lam.card := by
  rw [← Nat.card_coe_set_eq, natCard_openSchubertCell]

/-- Open Schubert cells indexed by `YoungDiagram.BoxDiagram k (n - k)` are pairwise disjoint. -/
theorem pairwiseDisjoint_openSchubertCell (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) :
    Pairwise fun a b : YoungDiagram.BoxDiagram k (n - k) ↦
      Disjoint (openSchubertCell K hk a.2) (openSchubertCell K hk b.2) := by
  intro a b hab; rw [Set.disjoint_left]; intro W ha hb
  rw [mem_openSchubertCell_iff_mem_grassmannianSchubertCell] at ha hb
  exact Set.disjoint_left.mp
    ((revStdBasis K hk).pairwiseDisjoint_grassmannianSchubertCell
      (fun h ↦ hab (YoungDiagram.BoxDiagram.dual_injective h)))
    ha hb

/-- Open Schubert cells for distinct Young diagrams $\lambda \ne \mu$ in $Y_{n, k}$ are disjoint.
-/
theorem disjoint_openSchubertCell_of_ne (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam mu : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) (hmu : mu.FitsInBox k (n - k))
    (hne : lam ≠ mu) :
    Disjoint (openSchubertCell K hk hlam) (openSchubertCell K hk hmu) :=
  @pairwiseDisjoint_openSchubertCell K _ k n hk ⟨lam, hlam⟩ ⟨mu, hmu⟩
    fun h ↦ hne (congrArg Subtype.val h)

/-- The Grassmannian $\mathrm{Gr}_k(K^n)$ (`k ≤ n`) is the union of all open Schubert cells. -/
theorem iUnion_openSchubertCell_eq_univ (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) :
    (⋃ lam : YoungDiagram.BoxDiagram k (n - k), openSchubertCell K hk lam.2) = Set.univ := by
  ext W
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true,
    mem_openSchubertCell_iff_mem_grassmannianSchubertCell]
  have hmem : W.submodule ∈ {U : Submodule K (Fin n → K) | Module.finrank K U = k} :=
    W.finrank_submodule
  rw [(revStdBasis K hk).grassmannian_eq_iUnion_schubertCell, Set.mem_iUnion] at hmem
  obtain ⟨d, hd⟩ := hmem
  exact ⟨d.dual, by simpa using hd⟩

private lemma finite_grassmannian (K : Type*) [Field K] [Finite K] (k n : ℕ) :
    Finite (Grassmannian K k (Fin n → K)) :=
  have : Finite (Submodule K (Fin n → K)) :=
    Finite.of_injective (SetLike.coe : Submodule K (Fin n → K) → Set (Fin n → K))
      SetLike.coe_injective
  Subtype.finite

private lemma ncard_biUnion_finset {α ι : Type*} [Finite α] (S : Finset ι)
    (f : ι → Set α) (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j)) :
    (⋃ i ∈ S, f i).ncard = ∑ i ∈ S, (f i).ncard := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hcons : (⋃ i ∈ s.cons a ha, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [hcons, Finset.sum_cons, ← ih, Set.ncard_union_eq]
    rw [Set.disjoint_iUnion₂_right]
    exact fun b hb ↦ hdisj (fun h ↦ ha (h ▸ hb))

/-- Over a finite field $K = \mathbb{F}_q$, the union of open Schubert cells over any finset
$S \subseteq Y_{n, k}$ has cardinality $\sum_{\lambda \in S} q^{|\lambda|}$. -/
theorem ncard_biUnion_openSchubertCell (K : Type*) [Field K] [Finite K] {k n : ℕ} (hk : k ≤ n)
    (S : Finset (YoungDiagram.BoxDiagram k (n - k))) :
    (⋃ lam ∈ S, openSchubertCell K hk lam.2).ncard = ∑ lam ∈ S, Nat.card K ^ lam.1.card := by
  have := finite_grassmannian K k n
  rw [ncard_biUnion_finset S (fun lam ↦ openSchubertCell K hk lam.2)
    (pairwiseDisjoint_openSchubertCell K hk)]
  exact Finset.sum_congr rfl fun lam _ ↦ ncard_openSchubertCell K hk lam.2

/-! ### Schubert varieties $\Omega_\lambda$ and cell decomposition -/

/-- The closed Schubert variety $\Omega_\lambda \subseteq \mathrm{Gr}_k(K^n)$ (`k ≤ n`), defined by
the incidence rank conditions $\dim_K(W \cap E'_{n - p_\lambda(i)}) \ge k - i$ against
`Module.stdOppositeFlag K n`. -/
def schubertVariety (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) {lam : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) : Set (Grassmannian K k (Fin n → K)) :=
  {W | ∀ i : Fin k,
    k - i.val ≤ Module.finrank K
      ↥(W.submodule ⊓ (Module.stdOppositeFlag K n).subspace
        ⟨n - (pivotOrderEmb hk ⟨lam, hlam⟩ i).val, by omega⟩)}

/-- Unfolds `schubertVariety`. -/
theorem schubertVariety_def (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) {lam : YoungDiagram}
    (hlam : lam.FitsInBox k (n - k)) :
    schubertVariety K hk hlam =
      {W | ∀ i : Fin k,
        k - i.val ≤ Module.finrank K
          ↥(W.submodule ⊓ (Module.stdOppositeFlag K n).subspace
            ⟨n - (pivotOrderEmb hk ⟨lam, hlam⟩ i).val, by omega⟩)} := by rfl

@[simp] theorem mem_schubertVariety_iff {K : Type*} [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) {W : Grassmannian K k (Fin n → K)} :
    W ∈ schubertVariety K hk hlam ↔
      ∀ i : Fin k,
        k - i.val ≤ Module.finrank K
          ↥(W.submodule ⊓ (Module.stdOppositeFlag K n).subspace
            ⟨n - (pivotOrderEmb hk ⟨lam, hlam⟩ i).val, by omega⟩) := by rfl

private lemma mem_schubertVariety_of_mem_openSchubertCell_iff {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) {mu lam : YoungDiagram} (hmu : mu.FitsInBox k (n - k))
    (hlam : lam.FitsInBox k (n - k)) {W : Grassmannian K k (Fin n → K)}
    (hW : W ∈ openSchubertCell K hk hmu) :
    W ∈ schubertVariety K hk hlam ↔ mu ≤ lam := by
  have hpiv : (revStdBasis K hk).flagPivots W.submodule =
      (YoungDiagram.BoxDiagram.dual ⟨mu, hmu⟩).pivotFinset :=
    Module.Basis.mem_grassmannianSchubertCell_iff.mp
      ((mem_openSchubertCell_iff_mem_grassmannianSchubertCell hk hmu).mp hW)
  have hdim : ∀ i : Fin k,
      Module.finrank K
        ↥(W.submodule ⊓ (Module.stdOppositeFlag K n).subspace
          ⟨n - (pivotOrderEmb hk ⟨lam, hlam⟩ i).val, by omega⟩) =
      (Finset.univ.filter fun r : Fin k ↦
        pivotOrderEmb hk ⟨lam, hlam⟩ i ≤ pivotOrderEmb hk ⟨mu, hmu⟩ r).card := by
    intro i
    rw [stdOppositeFlag_subspace_eq_revStdBasis_flag hk, (revStdBasis K hk).finrank_inf_flag,
      hpiv, YoungDiagram.BoxDiagram.pivotFinset_eq_image, Finset.filter_image,
      Finset.card_image_of_injective _ (YoungDiagram.BoxDiagram.dual ⟨mu, hmu⟩).pivotEmb.injective,
      ← Finset.card_map Fin.revPerm.toEmbedding]
    congr 1; ext r
    rw [Finset.mem_map_equiv, Finset.mem_filter_univ, Finset.mem_filter_univ]
    have hval := dual_pivotEmb_eq_revIndexEquiv hk ⟨mu, hmu⟩ r
    change (((YoungDiagram.BoxDiagram.dual ⟨mu, hmu⟩).pivotEmb (Fin.rev r)).val <
      n - (pivotOrderEmb hk ⟨lam, hlam⟩ i).val) ↔ _
    rw [hval, revIndexEquiv_apply, Fin.val_cast, Fin.val_rev, Fin.le_def]
    have hp1 := (pivotOrderEmb hk ⟨mu, hmu⟩ r).isLt
    have hp2 := (pivotOrderEmb hk ⟨lam, hlam⟩ i).isLt
    omega
  rw [mem_schubertVariety_iff]; simp_rw [hdim]
  refine ⟨fun hrank ↦ YoungDiagram.le_of_forall_rowLen_le fun j ↦ ?_, fun hle i ↦ ?_⟩
  · by_cases hj : j < k
    · let i : Fin k := ⟨j, hj⟩
      have hpli : pivotOrderEmb hk ⟨lam, hlam⟩ i ≤ pivotOrderEmb hk ⟨mu, hmu⟩ i := by
        by_contra hlt; rw [not_le] at hlt
        have hsub : (Finset.univ.filter fun r : Fin k ↦
            pivotOrderEmb hk ⟨lam, hlam⟩ i ≤ pivotOrderEmb hk ⟨mu, hmu⟩ r) ⊆ Finset.Ioi i :=
          fun r hr ↦ Finset.mem_Ioi.mpr (not_le.mp fun hri ↦
            (Finset.mem_filter.mp hr).2.not_gt
              (((pivotOrderEmb hk ⟨mu, hmu⟩).monotone hri).trans_lt hlt))
        have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_Ioi i)
        have hge := hrank i; omega
      rw [Fin.le_def, coe_pivotOrderEmb_apply, coe_pivotOrderEmb_apply] at hpli
      have h1 : mu.rowLen j ≤ n - k := YoungDiagram.BoxDiagram.rowLen_le ⟨mu, hmu⟩ j
      have h2 : lam.rowLen j ≤ n - k := YoungDiagram.BoxDiagram.rowLen_le ⟨lam, hlam⟩ j
      change (n - k) + j - lam.rowLen j ≤ (n - k) + j - mu.rowLen j at hpli; omega
    · rw [mu.rowLen_eq_zero_of_colLen_le ((YoungDiagram.fitsInBox_iff.mp hmu).1.trans
        (not_lt.mp hj))]
      exact Nat.zero_le _
  · have hsub : Finset.Ici i ⊆ (Finset.univ.filter fun r : Fin k ↦
        pivotOrderEmb hk ⟨lam, hlam⟩ i ≤ pivotOrderEmb hk ⟨mu, hmu⟩ r) := fun r hr ↦ by
      rw [Finset.mem_Ici] at hr; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ((pivotOrderEmb hk ⟨lam, hlam⟩).monotone hr).trans ?_⟩
      rw [Fin.le_def, coe_pivotOrderEmb_apply, coe_pivotOrderEmb_apply]
      dsimp only
      have hrow : mu.rowLen r.val ≤ lam.rowLen r.val := not_lt.mp fun hgt ↦
        (YoungDiagram.mem_iff_lt_rowLen.mp
          (hle (YoungDiagram.mem_iff_lt_rowLen.mpr hgt))).not_ge le_rfl
      have h2 : lam.rowLen r.val ≤ n - k := YoungDiagram.BoxDiagram.rowLen_le ⟨lam, hlam⟩ r.val
      omega
    exact (Fin.card_Ici i).symm.trans_le (Finset.card_le_card hsub)

/-- Cell decomposition of Schubert varieties:
$\Omega_\lambda = \bigcup_{\mu \le \lambda} \Omega^\circ_\mu$. -/
theorem schubertVariety_eq_biUnion_openSchubertCell (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    schubertVariety K hk hlam =
      ⋃ (mu : YoungDiagram) (hmu : mu ≤ lam),
        openSchubertCell K hk (fitsInBox_of_le hmu hlam) := by
  ext W
  obtain ⟨nu, hWnu⟩ : ∃ nu : YoungDiagram.BoxDiagram k (n - k), W ∈ openSchubertCell K hk nu.2 := by
    simpa [← iUnion_openSchubertCell_eq_univ K hk] using Set.mem_univ W
  rw [mem_schubertVariety_of_mem_openSchubertCell_iff hk nu.2 hlam hWnu, Set.mem_iUnion₂]
  refine ⟨fun hle ↦ ⟨nu.1, hle, hWnu⟩, fun ⟨mu, hmu, hWmu⟩ ↦ ?_⟩
  have heq : nu.1 = mu := by_contra fun hne ↦
    Set.disjoint_left.mp
      (disjoint_openSchubertCell_of_ne K hk nu.2 (fitsInBox_of_le hmu hlam) hne) hWnu hWmu
  exact heq ▸ hmu

/-- Every open Schubert cell $\Omega^\circ_\lambda$ is contained in $\Omega_\lambda$. -/
theorem openSchubertCell_subset_schubertVariety (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    {lam : YoungDiagram} (hlam : lam.FitsInBox k (n - k)) :
    openSchubertCell K hk hlam ⊆ schubertVariety K hk hlam := by
  intro W hW; rw [schubertVariety_eq_biUnion_openSchubertCell, Set.mem_iUnion₂]
  exact ⟨lam, le_rfl, hW⟩

/-- Monotonicity of Schubert varieties: $\mu \le \lambda \implies \Omega_\mu \subseteq
\Omega_\lambda$. -/
theorem schubertVariety_mono (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n)
    {mu lam : YoungDiagram} (h : mu ≤ lam) (hlam : lam.FitsInBox k (n - k)) :
    schubertVariety K hk (fitsInBox_of_le h hlam) ⊆ schubertVariety K hk hlam := by
  intro W hW
  rw [schubertVariety_eq_biUnion_openSchubertCell, Set.mem_iUnion₂] at hW ⊢
  obtain ⟨nu, hnu, hWnu⟩ := hW
  exact ⟨nu, hnu.trans h, hWnu⟩

/-- The Schubert variety $\Omega_{(n - k)^k}$ of `boxTop` is $\mathrm{Gr}_k(K^n)$. -/
@[simp] theorem schubertVariety_boxTop_eq_univ (K : Type*) [Field K] {k n : ℕ} (hk : k ≤ n) :
    schubertVariety K hk (YoungDiagram.BoxDiagram.boxTop k (n - k)).2 = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro W
  have hmem : W ∈ ⋃ d : YoungDiagram.BoxDiagram k (n - k), openSchubertCell K hk d.2 := by
    rw [iUnion_openSchubertCell_eq_univ]; exact Set.mem_univ W
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hmem
  exact schubertVariety_mono K hk d.le_boxTop (YoungDiagram.BoxDiagram.boxTop k (n - k)).2
    (openSchubertCell_subset_schubertVariety K hk d.2 hd)

/-! ### Finite Grassmannian, projective space, and complete flag variety cardinalities -/

/-- Schubert-cell sum decomposition $|\mathrm{Gr}_k(\mathbb{F}_q^n)| = \sum_{\lambda \in Y_{n, k}}
|\Omega^\circ_\lambda|$ (`k ≤ n`). -/
theorem natCard_grassmannian_eq_sum_ncard_openSchubertCell (K : Type*) [Field K] [Finite K]
    {k n : ℕ} (hk : k ≤ n) :
    Nat.card (Grassmannian K k (Fin n → K)) =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k), (openSchubertCell K hk lam.2).ncard := by
  have := finite_grassmannian K k n
  rw [← Set.ncard_univ, ← iUnion_openSchubertCell_eq_univ K hk]
  have hu : (⋃ lam : YoungDiagram.BoxDiagram k (n - k), openSchubertCell K hk lam.2) =
      ⋃ lam ∈ (Finset.univ : Finset (YoungDiagram.BoxDiagram k (n - k))),
        openSchubertCell K hk lam.2 := by simp
  rw [hu, ncard_biUnion_finset _ _ (pairwiseDisjoint_openSchubertCell K hk)]

/-- Over a finite field $K = \mathbb{F}_q$, $|\mathrm{Gr}_k(n)| = \binom{n}{k}_q$. -/
theorem natCard_grassmannian_eq_qBinom (K : Type*) [Field K] [Finite K] (n k : ℕ) :
    Nat.card (Grassmannian K k (Fin n → K)) = QAnalogue.qBinom (Nat.card K) n k := by
  by_cases hk : k ≤ n
  · rw [natCard_grassmannian_eq_sum_ncard_openSchubertCell K hk]
    simp_rw [ncard_openSchubertCell]
    exact sum_boxDiagram_card_eq_qBinom (Nat.card K) hk
  · have : IsEmpty (Grassmannian K k (Fin n → K)) := ⟨fun W ↦ by
      have hle := Submodule.finrank_le W.submodule
      rw [W.finrank_submodule, Module.finrank_fin_fun] at hle; omega⟩
    rw [Nat.card_of_isEmpty, QAnalogue.qBinom_eq_zero_of_lt (Nat.card K) (not_le.mp hk)]

/-- For any $n$-dimensional vector space $V$ over a finite field $K$, $|\mathrm{Gr}_k(V)| =
\binom{n}{k}_q$. -/
theorem natCard_grassmannian_module_eq_qBinom (K : Type*) [Field K] [Finite K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (hV : Module.finrank K V = n) (k : ℕ) :
    Nat.card (Grassmannian K k V) = QAnalogue.qBinom (Nat.card K) n k := by
  rw [Nat.card_congr (Grassmannian.mapEquiv (Module.finBasisOfFinrankEq K V hV).equivFun),
    natCard_grassmannian_eq_qBinom]

/-- Over a finite field $K = \mathbb{F}_q$, $|\mathbb{P}^{n - 1}| = [n]_q$. -/
theorem natCard_projectivization_eq_qInt (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (Projectivization K (Fin n → K)) = QAnalogue.qInt (Nat.card K) n := by
  rw [← Nat.card_congr (Grassmannian.equivProjectivization K (Fin n → K)),
    natCard_grassmannian_eq_qBinom, QAnalogue.qBinom_one_right]

/-- For any $n$-dimensional vector space $V$ over a finite field $K$, $|\mathbb{P}(V)| = [n]_q$. -/
theorem natCard_projectivization_module_eq_qInt (K : Type*) [Field K] [Finite K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ} (hV : Module.finrank K V = n) :
    Nat.card (Projectivization K V) = QAnalogue.qInt (Nat.card K) n := by
  rw [← Nat.card_congr (Grassmannian.equivProjectivization K V),
    natCard_grassmannian_module_eq_qBinom K V hV 1, QAnalogue.qBinom_one_right]

/-- Orbit-counting identity $|\mathbb{P}^{n - 1}(\mathbb{F}_q)| \cdot (q - 1) = q^n - 1$. -/
theorem natCard_projectivization_mul_sub_one (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (Projectivization K (Fin n → K)) * (Nat.card K - 1) = Nat.card K ^ n - 1 := by
  have h := Projectivization.card' K (Fin n → K)
  rw [Nat.card_fun, Nat.card_fin] at h
  omega

private lemma finrank_map_mkQ_add_finrank {K : Type*} [DivisionRing K] {V : Type*}
    [AddCommGroup V] [Module K V] {L U : Submodule K V} [FiniteDimensional K U] (hLU : L ≤ U) :
    Module.finrank K ↥(U.map L.mkQ) + Module.finrank K L = Module.finrank K U := by
  let f := L.mkQ.comp U.subtype
  have hrange : LinearMap.range f = U.map L.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : (LinearMap.ker f).map U.subtype = L := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, f]
    refine ⟨fun ⟨x, hx, hxv⟩ ↦ ?_, fun hv ↦ ⟨⟨v, hLU hv⟩, ?_, rfl⟩⟩
    · have hxL : (x : V) ∈ LinearMap.ker L.mkQ := hx
      rw [Submodule.ker_mkQ] at hxL; exact hxv ▸ hxL
    · have hv' : v ∈ LinearMap.ker L.mkQ := by rwa [Submodule.ker_mkQ]
      exact hv'
  have hker_dim : Module.finrank K (LinearMap.ker f) = Module.finrank K L := by
    have heq :=
      ((LinearMap.ker f).equivMapOfInjective _ (Submodule.injective_subtype _)).finrank_eq
    rwa [hker] at heq
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker_dim] at hnull

private def quotientCompleteFlag {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (F : Module.CompleteFlag K (n + 1) V) :
    Module.CompleteFlag K n (F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n))).quotientFiber
    where
  subspace j :=
    (F.subspace j.succ).map
      (F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n))).submodule.mkQ
  subspace_zero := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hv
  subspace_last := by
    rw [Fin.succ_last, F.subspace_last]
    exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  mono _ _ hij := Submodule.map_mono (F.mono (Fin.succ_le_succ_iff.mpr hij))
  finrank_subspace j := by
    have hle : (F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n))).submodule ≤
        F.subspace j.succ :=
      F.mono (Fin.succ_le_succ_iff.mpr (Fin.zero_le j))
    have hsum := finrank_map_mkQ_add_finrank hle
    rw [(F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n))).finrank_submodule,
      F.finrank_subspace j.succ, Fin.val_succ] at hsum
    exact Nat.add_right_cancel hsum

private def pullbackStepSubspace {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (L : Grassmannian K 1 V)
    (G : Module.CompleteFlag K n L.quotientFiber) (j : Fin (n + 1)) : Submodule K V :=
  if j = 0 then L.submodule else (G.subspace j).comap L.submodule.mkQ

private lemma pullbackStepSubspace_eq_comap {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] (L : Grassmannian K 1 V)
    (G : Module.CompleteFlag K n L.quotientFiber) (j : Fin (n + 1)) :
    pullbackStepSubspace L G j = (G.subspace j).comap L.submodule.mkQ := by
  by_cases hj : j = 0
  · subst hj; ext v
    simp [pullbackStepSubspace, G.subspace_zero, Submodule.ker_mkQ]
  · simp [pullbackStepSubspace, hj]

private def pullbackCompleteFlag {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : Grassmannian K 1 V)
    (G : Module.CompleteFlag K n L.quotientFiber) : Module.CompleteFlag K (n + 1) V where
  subspace := Fin.cases ⊥ (pullbackStepSubspace L G)
  subspace_zero := rfl
  subspace_last := by
    rw [← Fin.succ_last, Fin.cases_succ, pullbackStepSubspace_eq_comap, G.subspace_last]
    exact Submodule.comap_top _
  mono a b hab := by
    induction a using Fin.cases with
    | zero => exact bot_le
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.succ_ne_zero i ∘ Fin.le_zero_iff.mp)
      | succ j =>
        dsimp only
        rw [Fin.cases_succ, Fin.cases_succ, pullbackStepSubspace_eq_comap,
          pullbackStepSubspace_eq_comap]
        exact Submodule.comap_mono (G.mono (Fin.succ_le_succ_iff.mp hab))
  finrank_subspace a := by
    induction a using Fin.cases with
    | zero => exact finrank_bot K V
    | succ j =>
      rw [Fin.cases_succ, pullbackStepSubspace_eq_comap]
      have hLU : L.submodule ≤ (G.subspace j).comap L.submodule.mkQ := fun v hv ↦ by
        rw [Submodule.mem_comap]
        have hv0 : L.submodule.mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
        rw [hv0]; exact (G.subspace j).zero_mem
      have hmap : ((G.subspace j).comap L.submodule.mkQ).map L.submodule.mkQ = G.subspace j :=
        Submodule.map_comap_eq_self (by
          rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]; exact le_top)
      have hsum := finrank_map_mkQ_add_finrank hLU
      rw [hmap, G.finrank_subspace j, L.finrank_submodule] at hsum
      rw [Fin.val_succ]; exact hsum.symm

/-- Inductive fiber-bundle bijection $\mathrm{Fl}_{n + 1}(V) \xrightarrow{\sim}
\Sigma_{L \in \mathrm{Gr}_1(V)} \mathrm{Fl}_n(V / L)$ sending $F_\bullet$ to $F_1$ and
$(F_{j + 1} / F_1)_{0 \le j \le n}$. -/
def completeFlagSuccEquiv {K : Type*} [DivisionRing K] (n : ℕ) (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Module.CompleteFlag K (n + 1) V ≃
      Σ L : Grassmannian K 1 V, Module.CompleteFlag K n L.quotientFiber where
  toFun F := ⟨F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n)), quotientCompleteFlag F⟩
  invFun p := pullbackCompleteFlag p.1 p.2
  left_inv F := by
    ext a v
    induction a using Fin.cases with
    | zero => simp [pullbackCompleteFlag, F.subspace_zero]
    | succ j =>
      change v ∈ pullbackStepSubspace _ (quotientCompleteFlag F) j ↔ v ∈ F.subspace j.succ
      rw [pullbackStepSubspace_eq_comap]
      change v ∈ ((F.subspace j.succ).map _).comap _ ↔ _
      rw [Submodule.comap_map_eq, Submodule.ker_mkQ, Module.CompleteFlag.toGrassmannian_submodule,
        sup_eq_left.mpr (F.mono (Fin.le_def.mpr (Nat.succ_le_succ (Nat.zero_le j.val))))]
  right_inv := fun ⟨L, G⟩ ↦ by
    refine congrArg (Sigma.mk L) (Module.CompleteFlag.ext (funext fun j ↦ ?_))
    change ((pullbackStepSubspace L G j).map L.submodule.mkQ) = G.subspace j
    rw [pullbackStepSubspace_eq_comap]
    exact Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]; exact le_top)

@[simp] theorem fst_completeFlagSuccEquiv_apply {K : Type*} [DivisionRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F : Module.CompleteFlag K (n + 1) V) :
    (completeFlagSuccEquiv n V F).1 = F.toGrassmannian (Nat.succ_le_succ (Nat.zero_le n)) := by rfl

/-- Over a finite field $K = \mathbb{F}_q$, $|\mathrm{Fl}(n)| = [n]_q!$. -/
theorem natCard_completeFlag_eq_qFactorial (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (Module.CompleteFlag K n (Fin n → K)) = QAnalogue.qFactorial (Nat.card K) n := by
  induction n with
  | zero =>
    have : Unique (Module.CompleteFlag K 0 (Fin 0 → K)) :=
      { default := Module.stdCompleteFlag K 0
        uniq := fun F ↦ Module.CompleteFlag.ext (funext fun i ↦ by
          fin_cases i
          exact F.subspace_zero.trans (Module.stdCompleteFlag K 0).subspace_zero.symm) }
    rw [Nat.card_unique, QAnalogue.qFactorial_zero]
  | succ n ih =>
    have hequiv : Module.CompleteFlag K (n + 1) (Fin (n + 1) → K) ≃
        Grassmannian K 1 (Fin (n + 1) → K) × Module.CompleteFlag K n (Fin n → K) :=
      (completeFlagSuccEquiv n (Fin (n + 1) → K)).trans <|
        (Equiv.sigmaCongrRight fun L ↦ Module.CompleteFlag.mapEquiv
          (Module.finBasisOfFinrankEq K L.quotientFiber
            (by rw [L.finrank_quotientFiber, Module.finrank_fin_fun]; omega)).equivFun).trans
          (Equiv.sigmaEquivProd _ _)
    rw [Nat.card_congr hequiv, Nat.card_prod, natCard_grassmannian_eq_qBinom,
      QAnalogue.qBinom_one_right, ih, mul_comm, ← QAnalogue.qFactorial_succ]

/-- For any $n$-dimensional vector space $V$ over a finite field $K$, $|\mathrm{Fl}_n(V)| = [n]_q!$.
-/
theorem natCard_completeFlag_module_eq_qFactorial (K : Type*) [Field K] [Finite K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ} (hV : Module.finrank K V = n) :
    Nat.card (Module.CompleteFlag K n V) = QAnalogue.qFactorial (Nat.card K) n := by
  rw [Nat.card_congr (Module.CompleteFlag.mapEquiv (Module.finBasisOfFinrankEq K V hV).equivFun),
    natCard_completeFlag_eq_qFactorial]

/-! ### Benchmark example: $\lambda = (3, 2, 2, 1)$ in $\mathrm{Gr}_4(7)$ -/

/-- The partition $\lambda = (3, 2, 2, 1)$ fits inside the $4 \times (7 - 4)$ rectangle. -/
theorem fitsInBox_three_two_two_one :
    (YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide)).FitsInBox 4 (7 - 4) := by
  rw [YoungDiagram.fitsInBox_iff]
  refine ⟨not_lt.mp fun hcol ↦ ?_, ?_⟩
  · obtain ⟨hlen, -⟩ := YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol)
    simp at hlen
  · simpa using (YoungDiagram.rowLen_ofRowLens (w := [3, 2, 2, 1]) (hw := by decide)
      ⟨0, by decide⟩).le

private lemma rowLen_three_two_two_one :
    let lam := YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide)
    lam.rowLen 0 = 3 ∧ lam.rowLen 1 = 2 ∧ lam.rowLen 2 = 2 ∧ lam.rowLen 3 = 1 :=
  ⟨YoungDiagram.rowLen_ofRowLens ⟨0, by decide⟩,
   YoungDiagram.rowLen_ofRowLens ⟨1, by decide⟩,
   YoungDiagram.rowLen_ofRowLens ⟨2, by decide⟩,
   YoungDiagram.rowLen_ofRowLens ⟨3, by decide⟩⟩

/-- For $\lambda = (3, 2, 2, 1)$ in $\mathrm{Gr}_4(7)$, the 0-indexed pivot column set is
$\{0, 2, 3, 5\} \subseteq \mathrm{Fin}\,7$ (1-indexed $I_\lambda = \{1, 3, 4, 6\}$). -/
theorem pivotColSet_three_two_two_one :
    pivotColSet (by decide : 4 ≤ 7)
      ⟨YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide), fitsInBox_three_two_two_one⟩ =
      ({0, 2, 3, 5} : Finset (Fin 7)) := by
  obtain ⟨h0, h1, h2, h3⟩ := rowLen_three_two_two_one
  rw [pivotColSet_eq_map_pivotOrderEmb]; ext t; rw [Finset.mem_map]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ht ↦ ?_⟩
  · change pivotOrderEmb _ _ i = t at hi
    subst hi; fin_cases i <;> simp [Fin.ext_iff, coe_pivotOrderEmb_apply, h0, h1, h2, h3]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _, Fin.ext (by simp [coe_pivotOrderEmb_apply, h0])⟩
    · exact ⟨1, Finset.mem_univ _, Fin.ext (by simp [coe_pivotOrderEmb_apply, h1])⟩
    · exact ⟨2, Finset.mem_univ _, Fin.ext (by simp [coe_pivotOrderEmb_apply, h2])⟩
    · exact ⟨3, Finset.mem_univ _, Fin.ext (by simp [coe_pivotOrderEmb_apply, h3])⟩

/-- Explicit $4 \times 7$ reduced row echelon matrix family for $\lambda = (3, 2, 2, 1)$ in
$\mathrm{Gr}_4(7)$. -/
theorem isRrefOfShape_three_two_two_one {K : Type*} [Zero K] [One K]
    (a₀ a₁ a₂ b₀ b₁ c₀ c₁ d₀ : K) :
    IsRrefOfShape (by decide : 4 ≤ 7)
      ⟨YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide), fitsInBox_three_two_two_one⟩
      (Matrix.of ![![1, a₀, 0, 0, a₁, 0, a₂],
                   ![0, 0,  1, 0, b₀, 0, b₁],
                   ![0, 0,  0, 1, c₀, 0, c₁],
                   ![0, 0,  0, 0, 0,  1, d₀]]) := by
  obtain ⟨h0, h1, h2, h3⟩ := rowLen_three_two_two_one
  let d : YoungDiagram.BoxDiagram 4 (7 - 4) :=
    ⟨YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide), fitsInBox_three_two_two_one⟩
  have hp0 : pivotOrderEmb (by decide : 4 ≤ 7) d 0 = 0 :=
    Fin.ext (by simp [d, coe_pivotOrderEmb_apply, h0])
  have hp1 : pivotOrderEmb (by decide : 4 ≤ 7) d 1 = 2 :=
    Fin.ext (by simp [d, coe_pivotOrderEmb_apply, h1])
  have hp2 : pivotOrderEmb (by decide : 4 ≤ 7) d 2 = 3 :=
    Fin.ext (by simp [d, coe_pivotOrderEmb_apply, h2])
  have hp3 : pivotOrderEmb (by decide : 4 ≤ 7) d 3 = 5 :=
    Fin.ext (by simp [d, coe_pivotOrderEmb_apply, h3])
  refine ⟨fun i r ↦ ?_, fun i j hj ↦ ?_⟩
  · fin_cases i <;> fin_cases r <;> simp [d, hp0, hp1, hp2, hp3]
  · fin_cases i <;> fin_cases j <;> simp_all [d]

/-- Over a finite field $K = \mathbb{F}_q$, $|\Omega^\circ_{(3, 2, 2, 1)}| = q^8$ in
$\mathrm{Gr}_4(7)$. -/
theorem ncard_openSchubertCell_three_two_two_one (K : Type*) [Field K] [Finite K] :
    (openSchubertCell K (by decide : 4 ≤ 7) fitsInBox_three_two_two_one).ncard =
      Nat.card K ^ 8 := by
  obtain ⟨h0, h1, h2, h3⟩ := rowLen_three_two_two_one
  rw [ncard_openSchubertCell]
  have hcard : (YoungDiagram.ofRowLens [3, 2, 2, 1] (by decide)).card = 8 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _
      (YoungDiagram.fitsInBox_iff.mp fitsInBox_three_two_two_one).1]
    simp [Finset.sum_range_succ, h0, h1, h2, h3]
  rw [hcard]

end Papers.arxiv_2111_07912
