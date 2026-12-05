module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van The, Le Anh Vinh, "A point-plane
   incidence theorem in matrix rings", arXiv:2106.03319, https://arxiv.org/abs/2106.03319.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_03319.RankDecomposition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Graph Degree Bounds and Non-Normal Spectral Expansion

This module formalizes the regularity, degree bounds, and quadratic-form spectral expansion bound
from Section 3 (``) of `arXiv:2106.03319` ("A point-plane incidence theorem
in matrix rings" by Nguyen Van The and Le Anh Vinh) under standard Lean axioms:

- Symmetry (`IsSymmetric`), exact degree regularity (`IsRegularOfDegree`), and polynomial/exponent
  upper bounds for the auxiliary rank-stratified graphs `sumProductGraphF` ($\mathcal{G}_{m,k}$),
  `sumProductGraphH` ($H_{m,k}$), and `sumProductGraphE` ($\mathcal{GP}_{m,k}$).
- Direct `IsSpectralExpander` bound
  `sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose` derived from
  `adjMatrix_mul_transpose_sumProductDigraph_partitioned` on `‖A_Gᵀ *ᵥ g‖₂² =
  g ⬝ᵥ ((A_G * A_Gᵀ) *ᵥ g)` without assuming normality of `sumProductDigraph d n F`, establishing
  `(q ^ (d * n ^ 2), C * q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2))`-spectral expansion with `C > 0`
  depending only on `d` and `n`.

## Main declarations

- `Papers.arxiv_2106_03319.sumProductGraphF_isSymmetric`
- `Papers.arxiv_2106_03319.sumProductGraphH_isSymmetric`
- `Papers.arxiv_2106_03319.sumProductGraphE_isSymmetric`
- `Papers.arxiv_2106_03319.sumProductGraphF_isRegularOfDegree`
- `Papers.arxiv_2106_03319.sumProductGraphF_degree_le`
- `Papers.arxiv_2106_03319.sumProductGraphF_degree_le_exp`
- `Papers.arxiv_2106_03319.sumProductGraphH_isRegularOfDegree_le`
- `Papers.arxiv_2106_03319.sumProductGraphE_isRegularOfDegree`
- `Papers.arxiv_2106_03319.sumProductGraphE_degree_mul_pow_le`
- `Papers.arxiv_2106_03319.sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose`

## Source correspondence

- `main.tex` (`arXiv:2106.03319`):
  - Section 3 (`` auxiliary rank graphs, lines 193–206):
    `sumProductGraphF_isSymmetric`, `sumProductGraphH_isSymmetric`,
    `sumProductGraphE_isSymmetric`, `sumProductGraphF_isRegularOfDegree`,
    `sumProductGraphF_degree_le`, `sumProductGraphF_degree_le_exp`,
    `sumProductGraphH_isRegularOfDegree_le`, `sumProductGraphE_isRegularOfDegree`,
    `sumProductGraphE_degree_mul_pow_le`.
  - Section 3 (`` and `` spectral bound, lines
    207–213): `sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose`.

## Formalization Notes

Section 3 (`arXiv:2106.03319`, lines 151–186 and 207–210) bounds eigenvalues of `A_G` from
`A_G A_G^t` via normality of `G`, whereas `sumProductDigraph d n F` is non-normal for `1 ≤ d` and
`2 ≤ n` (`sumProductDigraph_not_isStarNormal`). Since `Digraph.IsSpectralExpander` depends directly
on `‖A_Gᵀ *ᵥ g‖₂² = g ⬝ᵥ ((A_G * A_Gᵀ) *ᵥ g)` on `{g | ∑ u, g u = 0}`, the partitioned
`A_G * A_Gᵀ` identity still yields the Section 3 singular-value / spectral-expansion exponent
directly without normality (`sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_03319

open Finset
open scoped Matrix

/-! ### Exponent Arithmetic Helpers -/

private lemma exp_sub_le_d_sq {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (d - 1) * n + 1 ≤ d * n ^ 2 := by
  have hns : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  have hn2 : 1 ≤ n ^ 2 := by rw [sq]; exact Nat.mul_pos hn hn
  have h1 : (d - 1) * n ≤ (d - 1) * n ^ 2 := Nat.mul_le_mul_left _ hns
  have h2 : (d - 1) * n ^ 2 + n ^ 2 = d * n ^ 2 := by zify [hd]; ring
  omega

private lemma exp_F_le {d n m k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : m < n) (hk : k ≤ n) :
    (d + 1) * n * m + 2 * n * k - m ^ 2 - k ^ 2 ≤ (d + 1) * n ^ 2 - (d - 1) * n - 1 := by
  have hmdn : m ≤ d * n := hm.le.trans (Nat.le_mul_of_pos_left n hd)
  have hm0 : m ^ 2 ≤ (d + 1) * n * m := by
    rw [sq]; exact Nat.mul_le_mul_right m (hmdn.trans (by nlinarith))
  have hm_sq : m ^ 2 ≤ (d + 1) * n * m + 2 * n * k := hm0.trans (Nat.le_add_right _ _)
  have hk0 : k ^ 2 ≤ 2 * n * k := by rw [sq]; exact Nat.mul_le_mul_right k (by omega)
  have hk_sq : k ^ 2 ≤ (d + 1) * n * m + 2 * n * k - m ^ 2 := by omega
  have hsub := exp_sub_le_d_sq hd hn
  have hda : d * n ^ 2 ≤ (d + 1) * n ^ 2 := by nlinarith
  have hs1 : (d - 1) * n ≤ (d + 1) * n ^ 2 := by omega
  have hs2 : 1 ≤ (d + 1) * n ^ 2 - (d - 1) * n := by omega
  zify [hd, hn, hm_sq, hk_sq, hs1, hs2]
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ n - 1 - m)
    (by nlinarith : (0 : ℤ) ≤ (d + 1 : ℤ) * n - (n - 1 + m)), sq_nonneg ((n : ℤ) - k)]

private lemma exp_E_le {d n m k : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hkm : k ≤ m) (hmn : m < n) :
    (n * m + m * (d * n - m) + m * k + k * (n - k)) + n * (d * n - m) ≤
      2 * d * n ^ 2 - (d - 1) * n - 1 := by
  have hmdn : m ≤ d * n := hmn.le.trans (Nat.le_mul_of_pos_left n hd)
  have hkn : k ≤ n := hkm.trans hmn.le
  have hsub := exp_sub_le_d_sq hd hn
  have hd2 : d * n ^ 2 + d * n ^ 2 = 2 * d * n ^ 2 := by ring
  have hs1 : (d - 1) * n ≤ 2 * d * n ^ 2 := by omega
  have hs2 : 1 ≤ 2 * d * n ^ 2 - (d - 1) * n := by omega
  zify [hd, hn, hmdn, hkn, hs1, hs2]
  nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ m - k) (by omega : (0 : ℤ) ≤ n - k),
    mul_nonneg (by omega : (0 : ℤ) ≤ n - 1 - m)
      (by nlinarith : (0 : ℤ) ≤ (d + 1 : ℤ) * n - (n - 1 + m))]

private lemma exp_diag_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    d * n ^ 2 ≤ 2 * d * n ^ 2 - (d - 1) * n - 1 := by
  have hsub := exp_sub_le_d_sq hd hn
  have hd2 : d * n ^ 2 + d * n ^ 2 = 2 * d * n ^ 2 := by ring
  omega

private lemma exp_F_total_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (d - 1) * n ^ 2 + ((d + 1) * n ^ 2 - (d - 1) * n - 1) ≤
      2 * d * n ^ 2 - (d - 1) * n - 1 := by
  have hsub := exp_sub_le_d_sq hd hn
  have hda : d * n ^ 2 ≤ (d + 1) * n ^ 2 := by nlinarith
  have hd_eq : (d - 1) * n ^ 2 + (d + 1) * n ^ 2 = 2 * d * n ^ 2 := by zify [hd]; ring
  omega

/-! ### Auxiliary Rank-Graph Regularity, Degree Bounds, and Non-Normal Spectral Bound -/

private def rowBlockFinEquiv (d n : ℕ) (F : Type*) :
    Matrix (Fin n) (Fin d × Fin n) F ≃ Matrix (Fin n) (Fin (d * n)) F where
  toFun M := M.submatrix (Equiv.refl _) finProdFinEquiv.symm
  invFun M := M.submatrix (Equiv.refl _) finProdFinEquiv
  left_inv M := by
    ext r p; dsimp only [Matrix.submatrix_apply, Equiv.refl_apply]
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv M := by
    ext r j; dsimp only [Matrix.submatrix_apply, Equiv.refl_apply]
    rw [finProdFinEquiv.apply_symm_apply]

private lemma isRegularOfDegree_diff_rowBlock {d n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : Matrix (Fin n) (Fin d × Fin n) F → Matrix (Fin n) (Fin n) F → Prop) :
    let D : Digraph (SumProductVertex d n F) :=
      ⟨fun u v ↦ P (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)⟩
    D.IsRegularOfDegree
      (Nat.card {p : Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F //
        P p.1 p.2}) := by
  classical
  intro D u
  let eOut : SumProductVertex d n F ≃
      Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F :=
    { toFun := fun v ↦ (rowBlockMatrix (u.1 - v.1), u.2 - v.2)
      invFun := fun p ↦ (u.1 - (rowBlockEquiv d n F).symm p.1, u.2 - p.2)
      left_inv := fun v ↦ Prod.ext (by
        dsimp only; rw [← rowBlockEquiv_apply, (rowBlockEquiv d n F).symm_apply_apply,
          sub_sub_cancel]) (sub_sub_cancel _ _)
      right_inv := fun p ↦ Prod.ext (by
        dsimp only; rw [sub_sub_cancel, ← rowBlockEquiv_apply,
          (rowBlockEquiv d n F).apply_symm_apply]) (sub_sub_cancel _ _) }
  let eIn : SumProductVertex d n F ≃
      Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F :=
    { toFun := fun w ↦ (rowBlockMatrix (w.1 - u.1), w.2 - u.2)
      invFun := fun p ↦ ((rowBlockEquiv d n F).symm p.1 + u.1, p.2 + u.2)
      left_inv := fun w ↦ Prod.ext (by
        dsimp only; rw [← rowBlockEquiv_apply, (rowBlockEquiv d n F).symm_apply_apply,
          sub_add_cancel]) (sub_add_cancel _ _)
      right_inv := fun p ↦ Prod.ext (by
        dsimp only; rw [add_sub_cancel_right, ← rowBlockEquiv_apply,
          (rowBlockEquiv d n F).apply_symm_apply]) (add_sub_cancel_right _ _) }
  exact ⟨by rw [D.outDegree_eq_card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact Nat.card_congr (eOut.subtypeEquiv fun _ ↦ Iff.rfl),
         by rw [D.inDegree_eq_card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
            exact Nat.card_congr (eIn.subtypeEquiv fun _ ↦ Iff.rfl)⟩

private lemma rank_fromCols_neg_sub {F : Type*} [Field F] {d n : ℕ}
    (u v : SumProductVertex d n F) :
    (Matrix.fromCols (rowBlockMatrix (v.1 - u.1)) (v.2 - u.2)).rank =
      (Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2)).rank := by
  have hfc : Matrix.fromCols (rowBlockMatrix (v.1 - u.1)) (v.2 - u.2) =
      -Matrix.fromCols (rowBlockMatrix (u.1 - v.1)) (u.2 - v.2) := by
    rw [← neg_sub u.1 v.1, ← neg_sub u.2 v.2, rowBlockMatrix_neg]; ext r (j | j) <;> rfl
  rw [hfc, Matrix.rank_neg]

private lemma rank_sub_comm_pair {F : Type*} [Field F] {d n : ℕ} (u v : SumProductVertex d n F) :
    (rowBlockMatrix (v.1 - u.1)).rank = (rowBlockMatrix (u.1 - v.1)).rank ∧
      (v.2 - u.2).rank = (u.2 - v.2).rank :=
  ⟨by rw [← neg_sub u.1 v.1, rowBlockMatrix_neg, Matrix.rank_neg],
   by rw [← neg_sub u.2 v.2, Matrix.rank_neg]⟩

/-- Symmetry of the rank-difference graph `sumProductGraphF d n m k`. -/
theorem sumProductGraphF_isSymmetric {d n m k : ℕ} {F : Type*} [Field F] :
    (sumProductGraphF (F := F) d n m k).IsSymmetric := fun u v huv ↦ by
  rw [sumProductGraphF_adj] at huv ⊢
  obtain ⟨h1, h2⟩ := rank_sub_comm_pair u v; rw [h1, h2]; exact huv

/-- Symmetry of the unsolvable rank-difference graph `sumProductGraphH d n m k`. -/
theorem sumProductGraphH_isSymmetric {d n m k : ℕ} {F : Type*} [Field F] :
    (sumProductGraphH (F := F) d n m k).IsSymmetric := fun u v huv ↦ by
  rw [sumProductGraphH_adj] at huv ⊢
  obtain ⟨h1, h2⟩ := rank_sub_comm_pair u v; rw [h1, h2, rank_fromCols_neg_sub]; exact huv

/-- Symmetry of the solvable rank-difference graph `sumProductGraphE d n m k`. -/
theorem sumProductGraphE_isSymmetric {d n m k : ℕ} {F : Type*} [Field F] :
    (sumProductGraphE (F := F) d n m k).IsSymmetric := fun u v huv ↦ by
  rw [sumProductGraphE_adj] at huv ⊢
  obtain ⟨h1, h2⟩ := rank_sub_comm_pair u v; rw [h1, h2, rank_fromCols_neg_sub]; exact huv

/-- The rank-difference graph `sumProductGraphF d n m k` ($\mathcal{G}_{m,k}$) is regular of
degree `#(Matrix.rankFinset (Fin n) (Fin d × Fin n) F m) *
#(Matrix.rankFinset (Fin n) (Fin n) F k)`. -/
theorem sumProductGraphF_isRegularOfDegree (d n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    (sumProductGraphF (F := F) d n m k).IsRegularOfDegree
      ((Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card *
        (Matrix.rankFinset (Fin n) (Fin n) F k).card) := by
  classical
  have hreg := isRegularOfDegree_diff_rowBlock (d := d) (n := n) (F := F)
    fun M Y ↦ M.rank = m ∧ Y.rank = k
  let e : {p : Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F //
        p.1.rank = m ∧ p.2.rank = k} ≃
      ((Matrix.rankFinset (Fin n) (Fin d × Fin n) F m) ×ˢ
        (Matrix.rankFinset (Fin n) (Fin n) F k)) :=
    { toFun := fun p ↦ ⟨p.1, Finset.mem_product.mpr ⟨(Matrix.mem_rankFinset m _).mpr p.2.1,
        (Matrix.mem_rankFinset k _).mpr p.2.2⟩⟩
      invFun := fun p ↦ ⟨p.1, ⟨(Matrix.mem_rankFinset m _).mp (Finset.mem_product.mp p.2).1,
        (Matrix.mem_rankFinset k _).mp (Finset.mem_product.mp p.2).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  rw [sumProductGraphF_def, ← Finset.card_product, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← Nat.card_congr e]
  exact hreg

/-- Degree bound for `sumProductGraphF d n m k` in terms of `card_rankFinset_le_choose_mul_pow`
for `1 ≤ d`, `m ≤ n`, and `k ≤ n`. -/
theorem sumProductGraphF_degree_le (F : Type*) [Field F] [Fintype F] {d n m k : ℕ}
    (hd : 1 ≤ d) (hm : m ≤ n) (hk : k ≤ n) :
    (Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card *
        (Matrix.rankFinset (Fin n) (Fin n) F k).card ≤
      ((d * n).choose m * n.choose k) *
        Fintype.card F ^ ((d + 1) * n * m + 2 * n * k - m ^ 2 - k ^ 2) := by
  have hcard : (Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card =
      (Matrix.rankFinset (Fin n) (Fin (d * n)) F m).card := by
    let e := rowBlockFinEquiv d n F
    refine Finset.card_bij (fun A _ ↦ e A) (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun B hB ↦ ⟨e.symm B, ?_, e.apply_symm_apply B⟩) <;> rw [Matrix.mem_rankFinset] at *
    · exact (Matrix.rank_submatrix A (Equiv.refl _) finProdFinEquiv.symm).trans hA
    · exact (Matrix.rank_submatrix B (Equiv.refl _) finProdFinEquiv).trans hB
  rw [hcard]
  have h1 := card_rankFinset_le_choose_mul_pow F (n := n) (t := d * n) (k := m) hm
  have h2 := card_rankFinset_le_choose_mul_pow F (n := n) (t := n) (k := k) hk
  have hmdn : m ≤ d * n := hm.trans (Nat.le_mul_of_pos_left n hd)
  have hm2 : m ^ 2 ≤ d * n * m := by rw [sq]; exact Nat.mul_le_mul_right m hmdn
  have hk2 : k ^ 2 ≤ n * k := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have hexp : (n * m + m * (d * n - m)) + (n * k + k * (n - k)) =
      (d + 1) * n * m + 2 * n * k - m ^ 2 - k ^ 2 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
      show m * (d * n) = d * n * m by ring, show m * m = m ^ 2 by rw [sq],
      show k * n = n * k by ring, show k * k = k ^ 2 by rw [sq],
      show (d + 1) * n * m = d * n * m + n * m by ring, show 2 * n * k = n * k + n * k by ring]
    omega
  calc _ ≤ ((d * n).choose m * Fintype.card F ^ (n * m + m * (d * n - m))) *
          (n.choose k * Fintype.card F ^ (n * k + k * (n - k))) := Nat.mul_le_mul h1 h2
    _ = _ := by rw [← hexp, pow_add]; ring

/-- Uniform worst-case exponent bound on the degree of `sumProductGraphF d n m k` when `1 ≤ d`,
`1 ≤ n`, `m < n`, and `k ≤ n`. -/
theorem sumProductGraphF_degree_le_exp (F : Type*) [Field F] [Fintype F] {d n m k : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hm : m < n) (hk : k ≤ n) :
    (Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card *
        (Matrix.rankFinset (Fin n) (Fin n) F k).card ≤
      ((d * n).choose m * n.choose k) *
        Fintype.card F ^ ((d + 1) * n ^ 2 - (d - 1) * n - 1) :=
  (sumProductGraphF_degree_le F hd hm.le hk).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (exp_F_le hd hn hm hk)))

/-- The unsolvable rank-difference graph `sumProductGraphH d n m k` ($H_{m,k}$) is regular of
some degree `degH` bounded above by the degree of `sumProductGraphF d n m k`. -/
theorem sumProductGraphH_isRegularOfDegree_le (d n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    ∃ degH : ℕ, (sumProductGraphH (F := F) d n m k).IsRegularOfDegree degH ∧
      degH ≤ (Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card *
        (Matrix.rankFinset (Fin n) (Fin n) F k).card := by
  classical
  have hreg : (sumProductGraphH (F := F) d n m k).IsRegularOfDegree
      (Nat.card {p : Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F //
        p.1.rank = m ∧ p.2.rank = k ∧ m < (Matrix.fromCols p.1 p.2).rank}) := by
    rw [sumProductGraphH_def]
    exact isRegularOfDegree_diff_rowBlock (d := d) (n := n) (F := F)
      fun M Y ↦ M.rank = m ∧ Y.rank = k ∧ m < (Matrix.fromCols M Y).rank
  refine ⟨_, hreg, ?_⟩
  have hle : (sumProductGraphH (F := F) d n m k).outDegree 0 ≤
      (sumProductGraphF (F := F) d n m k).outDegree 0 :=
    Digraph.outDegree_mono (fun _ _ huv ↦ by
      rw [sumProductGraphH_adj] at huv; rw [sumProductGraphF_adj]; exact ⟨huv.1, huv.2.1⟩) 0
  rwa [hreg.outDegree_eq 0, (sumProductGraphF_isRegularOfDegree d n m k F).outDegree_eq 0] at hle

/-- The solvable rank-difference graph `sumProductGraphE d n m k` ($\mathcal{GP}_{m,k}$) is
regular of exact degree `solvableMatrixRankPairCount F n (d * n) m k`. -/
theorem sumProductGraphE_isRegularOfDegree (d n m k : ℕ) (F : Type*) [Field F] [Fintype F] :
    (sumProductGraphE (F := F) d n m k).IsRegularOfDegree
      (solvableMatrixRankPairCount F n (d * n) m k) := by
  classical
  have hreg := isRegularOfDegree_diff_rowBlock (d := d) (n := n) (F := F)
    fun M Y ↦ M.rank = m ∧ Y.rank = k ∧ (Matrix.fromCols M Y).rank = m
  let eMat := rowBlockFinEquiv d n F
  have hrank_eq : ∀ M : Matrix (Fin n) (Fin d × Fin n) F, (eMat M).rank = M.rank := fun M ↦
    Matrix.rank_submatrix M (Equiv.refl _) finProdFinEquiv.symm
  have hfrom_eq : ∀ (M : Matrix (Fin n) (Fin d × Fin n) F) (Y : Matrix (Fin n) (Fin n) F),
      (Matrix.fromCols (eMat M) Y).rank = (Matrix.fromCols M Y).rank := fun M Y ↦ by
    have heq_fc : Matrix.fromCols (eMat M) Y = (Matrix.fromCols M Y).submatrix
        (Equiv.refl _) (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)) := by
      ext r (j | j) <;> rfl
    rw [heq_fc]
    exact Matrix.rank_submatrix _ (Equiv.refl _)
      (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  let eSub : {p : Matrix (Fin n) (Fin d × Fin n) F × Matrix (Fin n) (Fin n) F //
        p.1.rank = m ∧ p.2.rank = k ∧ (Matrix.fromCols p.1 p.2).rank = m} ≃
      {p : Matrix (Fin n) (Fin (d * n)) F × Matrix (Fin n) (Fin n) F //
        p.1.rank = m ∧ p.2.rank = k ∧
          ∃ Z : Matrix (Fin (d * n)) (Fin n) F, p.1 * Z = p.2} :=
    { toFun := fun p ↦ ⟨(eMat p.1.1, p.1.2), ⟨(hrank_eq p.1.1).trans p.2.1, p.2.2.1, by
        rw [exists_mul_eq_iff_rank_fromCols_eq, hfrom_eq, hrank_eq, p.2.2.2, p.2.1]⟩⟩
      invFun := fun p ↦ ⟨(eMat.symm p.1.1, p.1.2), by
        have h1 : (eMat.symm p.1.1).rank = p.1.1.rank :=
          (hrank_eq _).symm.trans (congrArg Matrix.rank (eMat.apply_symm_apply _))
        have hfc := (exists_mul_eq_iff_rank_fromCols_eq p.1.1 p.1.2).mp p.2.2.2
        rw [← eMat.apply_symm_apply p.1.1, hfrom_eq, hrank_eq] at hfc
        exact ⟨h1.trans p.2.1, p.2.2.1, hfc.trans (h1.trans p.2.1)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (eMat.symm_apply_apply _) rfl)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext (eMat.apply_symm_apply _) rfl) }
  rw [sumProductGraphE_def, solvableMatrixRankPairCount_def, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr eSub]
  exact hreg

/-- Degree-times-multiplicity bound for `sumProductGraphE d n m k` when `1 ≤ d`, `1 ≤ n`,
`k ≤ m`, and `m < n`, derived from `solvableMatrixRankPairCount_le`. -/
theorem sumProductGraphE_degree_mul_pow_le (F : Type*) [Field F] [Fintype F] {d n m k : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hkm : k ≤ m) (hmn : m < n) :
    solvableMatrixRankPairCount F n (d * n) m k * Fintype.card F ^ (n * (d * n - m)) ≤
      ((d * n).choose m * n.choose k) *
        Fintype.card F ^ (2 * d * n ^ 2 - (d - 1) * n - 1) := by
  have hle := solvableMatrixRankPairCount_le F (n := n) (t := d * n) hkm hmn.le
  calc _ ≤ ((d * n).choose m * n.choose k *
          Fintype.card F ^ (n * m + m * (d * n - m) + m * k + k * (n - k))) *
          Fintype.card F ^ (n * (d * n - m)) := Nat.mul_le_mul_right _ hle
    _ = ((d * n).choose m * n.choose k) *
          Fintype.card F ^ ((n * m + m * (d * n - m) + m * k + k * (n - k)) +
            n * (d * n - m)) := by rw [mul_assoc, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (exp_E_le hd hn hkm hmn))

private lemma abs_dotProduct_adjMatrix_mulVec_le_of_isRegularOfDegree {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hreg : D.IsRegularOfDegree k) (g : V → ℝ) :
    |g ⬝ᵥ (D.adjMatrix ℝ *ᵥ g)| ≤ (k : ℝ) * (g ⬝ᵥ g) := by
  classical
  have hsum : g ⬝ᵥ (D.adjMatrix ℝ *ᵥ g) = ∑ u : V, ∑ v : V, D.adjMatrix ℝ u v * (g u * g v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnn : ∀ u v : V, 0 ≤ D.adjMatrix ℝ u v := fun u v ↦ by
    rw [Digraph.adjMatrix_apply]; split_ifs <;> norm_num
  have hterm : ∀ u v : V, |D.adjMatrix ℝ u v * (g u * g v)| ≤
      D.adjMatrix ℝ u v * (((g u) ^ 2 + (g v) ^ 2) / 2) := fun u v ↦ by
    rw [abs_mul, abs_of_nonneg (hnn u v)]
    refine mul_le_mul_of_nonneg_left ?_ (hnn u v)
    have hsq : 0 ≤ (|g u| - |g v|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hsq; linarith [abs_nonneg (g u * g v)]
  rw [hsum]
  calc |∑ u : V, ∑ v : V, D.adjMatrix ℝ u v * (g u * g v)|
      ≤ ∑ u : V, ∑ v : V, D.adjMatrix ℝ u v * (((g u) ^ 2 + (g v) ^ 2) / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun v _ ↦ hterm u v))
    _ = (∑ u : V, (∑ v : V, D.adjMatrix ℝ u v) * ((g u) ^ 2 / 2)) +
          (∑ v : V, (∑ u : V, D.adjMatrix ℝ u v) * ((g v) ^ 2 / 2)) := by
        simp_rw [show ∀ u v : V, D.adjMatrix ℝ u v * (((g u) ^ 2 + (g v) ^ 2) / 2) =
            D.adjMatrix ℝ u v * ((g u) ^ 2 / 2) + D.adjMatrix ℝ u v * ((g v) ^ 2 / 2)
          from fun _ _ ↦ by ring, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (k : ℝ) * (g ⬝ᵥ g) := by
        simp_rw [hreg.sum_adjMatrix_row ℝ, hreg.sum_adjMatrix_col ℝ, ← Finset.mul_sum,
          ← Finset.sum_div, dotProduct, sq]; ring

private lemma term_quad_le {V : Type*} [Fintype V] {D : Digraph V} {deg : ℕ} {α B : ℝ}
    (hreg : D.IsRegularOfDegree deg) (hα : 0 ≤ α) (hdeg : α * deg ≤ B) (g : V → ℝ) :
    α * |g ⬝ᵥ (D.adjMatrix ℝ *ᵥ g)| ≤ B * (g ⬝ᵥ g) :=
  (mul_le_mul_of_nonneg_left
    (abs_dotProduct_adjMatrix_mulVec_le_of_isRegularOfDegree hreg g) hα).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hdeg
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

private lemma sum_weighted_adj_le {V : Type*} [Fintype V] {n : ℕ} (t : ℕ → Finset ℕ)
    (ht : ∀ m ∈ Finset.range n, t m ⊆ Finset.range (n + 1)) (M : ℕ → ℕ → Matrix V V ℝ)
    (B : ℕ → ℕ → ℝ) (g : V → ℝ)
    (hB : ∀ m ∈ Finset.range n, ∀ k ∈ Finset.range (n + 1), 0 ≤ B m k)
    (hterm : ∀ m ∈ Finset.range n, ∀ k ∈ t m, |g ⬝ᵥ (M m k *ᵥ g)| ≤ B m k * (g ⬝ᵥ g)) :
    (∑ m ∈ Finset.range n, ∑ k ∈ t m, |g ⬝ᵥ (M m k *ᵥ g)|) ≤
      (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1), B m k) * (g ⬝ᵥ g) := by
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  calc _ ≤ ∑ m ∈ Finset.range n, ∑ k ∈ t m, B m k * (g ⬝ᵥ g) :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun k hk ↦ hterm m hm k hk
    _ ≤ ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1), B m k * (g ⬝ᵥ g) :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum_of_subset_of_nonneg (ht m hm)
          fun k hk _ ↦ mul_nonneg (hB m hm k hk) hgg
    _ = _ := by simp_rw [← Finset.sum_mul]

private lemma neg_mul_sum_adj_le {V : Type*} [Fintype V] {n : ℕ} (t : ℕ → Finset ℕ)
    (ht : ∀ m ∈ Finset.range n, t m ⊆ Finset.range (n + 1)) (α : ℝ) (hα : 0 ≤ α)
    (M : ℕ → ℕ → Matrix V V ℝ) (B : ℕ → ℕ → ℝ) (g : V → ℝ)
    (hB : ∀ m ∈ Finset.range n, ∀ k ∈ Finset.range (n + 1), 0 ≤ B m k)
    (hterm : ∀ m ∈ Finset.range n, ∀ k ∈ t m, α * |g ⬝ᵥ (M m k *ᵥ g)| ≤ B m k * (g ⬝ᵥ g)) :
    -(α * ∑ m ∈ Finset.range n, ∑ k ∈ t m, (g ⬝ᵥ (M m k *ᵥ g))) ≤
      (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1), B m k) * (g ⬝ᵥ g) := by
  refine le_trans ?_ (sum_weighted_adj_le t ht (fun m k ↦ α • M m k) B g hB fun m hm k hk ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hα]
    exact hterm m hm k hk)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun _ _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact neg_le_abs _

private lemma dotProduct_sum_right {V : Type*} [Fintype V] {ι : Type*} (s : Finset ι)
    (g : V → ℝ) (f : ι → V → ℝ) : g ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, (g ⬝ᵥ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, dotProduct_add, ih]

private lemma sum_mulVec_apply {V : Type*} [Fintype V] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix V V ℝ) (g : V → ℝ) : (∑ i ∈ s, M i) *ᵥ g = ∑ i ∈ s, (M i *ᵥ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- Direct spectral expansion of `sumProductDigraph d n F` from the `A * Aᵀ` rank decomposition
without assuming normality: for `1 ≤ d` and `1 ≤ n`, there exists a constant `C > 0` depending
only on `d` and `n` such that `sumProductDigraph d n F` is a
`(q ^ (d * n ^ 2), C * q ^ (d * n ^ 2 - (d - 1) * n / 2 - 1 / 2))`-spectral expander for every
finite field `F` of order `q`. -/
theorem sumProductDigraph_isSpectralExpander_of_adjMatrix_mul_transpose
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F],
      (sumProductDigraph d n F).IsSpectralExpander (Fintype.card F ^ (d * n ^ 2))
        (C * (Fintype.card F : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2)) := by
  let S : ℝ := ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1),
    ((d * n).choose m * n.choose k : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let C : ℝ := Real.sqrt (1 + 3 * S)
  refine ⟨C, Real.sqrt_pos.mpr (by linarith), fun F _ _ ↦ ?_⟩
  classical
  rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
  let q := Fintype.card F
  have hq1 : 1 ≤ q := Fintype.card_pos
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    sumProductDigraph_isRegularOfDegree d n F, fun g hg ↦ ?_⟩
  let A := (sumProductDigraph d n F).adjMatrix ℝ
  let c₀ : ℝ := (q : ℝ) ^ ((d - 1) * n ^ 2)
  let Q : ℝ := (q : ℝ) ^ (2 * d * n ^ 2 - (d - 1) * n - 1)
  have hc0_nn : 0 ≤ c₀ := by positivity
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hJ : (Matrix.of (fun (_ _ : SumProductVertex d n F) ↦ (1 : ℝ))) *ᵥ g = 0 := by
    ext u; simp [Matrix.mulVec, dotProduct, hg]
  have hquad : ((Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)) = g ⬝ᵥ ((A * Aᵀ) *ᵥ g) := by
    calc (Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)
        = (g ᵥ* Aᵀᵀ) ⬝ᵥ (Aᵀ *ᵥ g) := by rw [Matrix.vecMul_transpose]
      _ = g ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ g)) := by rw [Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
      _ = g ⬝ᵥ ((A * Aᵀ) *ᵥ g) := by rw [Matrix.mulVec_mulVec]
  have hdecomp := adjMatrix_mul_transpose_sumProductDigraph_partitioned d n F
  dsimp only at hdecomp; change ((Aᵀ *ᵥ g) ⬝ᵥ (Aᵀ *ᵥ g)) ≤ _; rw [hquad, hdecomp]
  have hI : (let _ := Classical.typeDecidableEq F;
      (1 : Matrix (SumProductVertex d n F) (SumProductVertex d n F) ℝ)) *ᵥ g = g := by
    let _ := Classical.typeDecidableEq F
    exact Matrix.one_mulVec g
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hI]
  rw [hJ, smul_zero, add_zero]
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
    sum_mulVec_apply, dotProduct_sum_right]
  let B : ℕ → ℕ → ℝ := fun m k ↦ ((d * n).choose m * n.choose k : ℝ) * Q
  have hB_nn : ∀ m ∈ Finset.range n, ∀ k ∈ Finset.range (n + 1), 0 ≤ B m k :=
    fun _ _ _ _ ↦ by positivity
  have hB_sum : (∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n + 1), B m k) = S * Q := by
    simp only [B, ← Finset.sum_mul, S]
  have hdiag : ((q : ℝ) ^ (d * n ^ 2) - c₀) * (g ⬝ᵥ g) ≤ Q * (g ⬝ᵥ g) := by
    have hq_le : (q : ℝ) ^ (d * n ^ 2) ≤ Q := by
      simpa only [Q, Nat.cast_pow] using
        Nat.cast_le (α := ℝ).mpr (Nat.pow_le_pow_right hq1 (exp_diag_le hd hn))
    exact mul_le_mul_of_nonneg_right (by linarith) hgg
  have hF_deg : ∀ m k, m < n → k ≤ n →
      c₀ * (((Matrix.rankFinset (Fin n) (Fin d × Fin n) F m).card *
          (Matrix.rankFinset (Fin n) (Fin n) F k).card : ℕ) : ℝ) ≤ B m k := fun m k hm hk ↦ by
    have h1 := Nat.mul_le_mul_left (q ^ ((d - 1) * n ^ 2))
      (sumProductGraphF_degree_le_exp F hd hn hm hk)
    have h2 : q ^ ((d - 1) * n ^ 2) * (((d * n).choose m * n.choose k) *
          q ^ ((d + 1) * n ^ 2 - (d - 1) * n - 1)) ≤
        ((d * n).choose m * n.choose k) * q ^ (2 * d * n ^ 2 - (d - 1) * n - 1) := by
      rw [← mul_assoc, mul_comm (q ^ _), mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (exp_F_total_le hd hn))
    simpa only [c₀, Q, B, Nat.cast_mul, Nat.cast_pow] using Nat.cast_le (α := ℝ).mpr (h1.trans h2)
  have hF_sum : -(c₀ * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.Ico (m + 1) (n + 1),
      (g ⬝ᵥ ((sumProductGraphF (F := F) d n m k).adjMatrix ℝ *ᵥ g))) ≤ S * Q * (g ⬝ᵥ g) := by
    rw [← hB_sum]
    exact neg_mul_sum_adj_le (fun m ↦ Finset.Ico (m + 1) (n + 1))
      (fun _ _ _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) c₀ hc0_nn
      (fun m k ↦ (sumProductGraphF (F := F) d n m k).adjMatrix ℝ) B g hB_nn fun m hm k hk ↦
      term_quad_le (sumProductGraphF_isRegularOfDegree d n m k F) hc0_nn
        (hF_deg m k (Finset.mem_range.mp hm) (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)) g
  have hH_sum : -(c₀ * ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
      (g ⬝ᵥ ((if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
        (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) *ᵥ g))) ≤ S * Q * (g ⬝ᵥ g) := by
    rw [← hB_sum]
    refine neg_mul_sum_adj_le (fun m ↦ Finset.range (m + 1))
      (fun m hm k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm hk; omega))
      c₀ hc0_nn (fun m k ↦ if m = 0 ∧ k = 0 then 0 else
        (sumProductGraphH (F := F) d n m k).adjMatrix ℝ) B g hB_nn fun m hm k hk ↦ ?_
    rw [Finset.mem_range] at hm hk; split_ifs
    · simp only [Matrix.zero_mulVec, dotProduct_zero, abs_zero, mul_zero]
      exact mul_nonneg (hB_nn m (Finset.mem_range.mpr hm) k (Finset.mem_range.mpr (by omega))) hgg
    · obtain ⟨degH, hregH, hdegH_le⟩ := sumProductGraphH_isRegularOfDegree_le d n m k F
      exact term_quad_le hregH hc0_nn
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdegH_le) hc0_nn).trans
          (hF_deg m k hm (by omega))) g
  have hE_sum : ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (m + 1),
      (g ⬝ᵥ ((if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
        ((q : ℝ) ^ (n * (d * n - m)) - c₀) •
          (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) *ᵥ g)) ≤ S * Q * (g ⬝ᵥ g) := by
    have hbound := sum_weighted_adj_le (fun m ↦ Finset.range (m + 1))
      (fun m hm k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm hk; omega))
      (fun m k ↦ if m = 0 ∧ k = 0 then (0 : Matrix _ _ ℝ) else
        ((q : ℝ) ^ (n * (d * n - m)) - c₀) •
          (sumProductGraphE (F := F) d n m k).adjMatrix ℝ) B g hB_nn fun m hm k hk ↦ by
      rw [Finset.mem_range] at hm hk; split_ifs
      · simp only [Matrix.zero_mulVec, dotProduct_zero, abs_zero]
        exact mul_nonneg (hB_nn m (Finset.mem_range.mpr hm) k (Finset.mem_range.mpr (by omega))) hgg
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul]
        have hexp_le : (d - 1) * n ^ 2 ≤ n * (d * n - m) := by
          calc (d - 1) * n ^ 2 = n * ((d - 1) * n) := by rw [sq]; ring
            _ = n * (d * n - n) := by rw [Nat.sub_mul, one_mul]
            _ ≤ n * (d * n - m) := Nat.mul_le_mul_left n (Nat.sub_le_sub_left hm.le _)
        have hcoeff_nn : 0 ≤ (q : ℝ) ^ (n * (d * n - m)) - c₀ := by
          have hr : c₀ ≤ (q : ℝ) ^ (n * (d * n - m)) := by
            simpa only [c₀, Nat.cast_pow] using
              Nat.cast_le (α := ℝ).mpr (Nat.pow_le_pow_right hq1 hexp_le)
          linarith
        have hdeg_r : ((q : ℝ) ^ (n * (d * n - m)) - c₀) *
            (solvableMatrixRankPairCount F n (d * n) m k : ℝ) ≤ B m k := by
          have h1 := mul_le_mul_of_nonneg_right
            (show (q : ℝ) ^ (n * (d * n - m)) - c₀ ≤ (q : ℝ) ^ (n * (d * n - m)) by linarith)
            (Nat.cast_nonneg (solvableMatrixRankPairCount F n (d * n) m k))
          have h2 : (solvableMatrixRankPairCount F n (d * n) m k : ℝ) *
              (q : ℝ) ^ (n * (d * n - m)) ≤ B m k := by
            simpa only [Q, B, q, Nat.cast_mul, Nat.cast_pow] using
              Nat.cast_le (α := ℝ).mpr
                (sumProductGraphE_degree_mul_pow_le F hd hn (Nat.lt_succ_iff.mp hk) hm)
          rw [mul_comm] at h2; exact h1.trans h2
        rw [abs_of_nonneg hcoeff_nn]
        exact term_quad_le (sumProductGraphE_isRegularOfDegree d n m k F) hcoeff_nn hdeg_r g
    rw [hB_sum] at hbound
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans hbound
  have hQ_sq : ((q : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2)) ^ 2 = Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hsub := exp_sub_le_d_sq hd hn
    have hd2 : d * n ^ 2 + d * n ^ 2 = 2 * d * n ^ 2 := by ring
    have hsub1 : (d - 1) * n ≤ 2 * d * n ^ 2 := by omega
    have hsub2 : 1 ≤ 2 * d * n ^ 2 - (d - 1) * n := by omega
    rw [show ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2) * ((2 : ℕ) : ℝ) =
        ((2 * d * n ^ 2 - (d - 1) * n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1]; push_cast [Nat.cast_sub hd]; ring,
      Real.rpow_natCast]
  dsimp only [q, c₀] at hdiag hF_sum hH_sum hE_sum
  calc _ ≤ (1 + 3 * S) * Q * (g ⬝ᵥ g) := by linarith
    _ = (C * (q : ℝ) ^ ((d * n ^ 2 : ℝ) - ((d - 1 : ℝ) * n / 2) - 1 / 2)) ^ 2 * (g ⬝ᵥ g) := by
        rw [mul_pow, Real.sq_sqrt (by linarith), hQ_sq]

end Papers.arxiv_2106_03319
