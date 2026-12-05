module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Yuejian Peng, "An Oppenheim type inequality for positive definite block matrices",
arXiv:2109.02819, https://arxiv.org/abs/2109.02819 (Linear and Multilinear Algebra 70 (19)
(2022) 4455-4466, DOI 10.1080/03081087.2021.1882370). Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2109_02819.BlockMatrix

import Papers.arxiv_2109_02819.BaseCase
import Papers.arxiv_2109_02819.LinTheorem

/-!
# Section 3: General Multi-Matrix Block Oppenheim and Oppenheim–Schur Inequalities

Formalization of Section 3 ("The General case"), the main Theorems 1.2 and 1.3, Lemma 3.1, the
Remark inequality (`\eqref{eqlin}`), the positive definite form (`\eqref{eq12}`), and the classical
Oppenheim–Schur inequality (`\eqref{eq3}`) from Yongtao Li and Yuejian Peng, "An Oppenheim type
inequality for positive definite block matrices", arXiv:2109.02819, together with an intended-domain
non-vacuity witness and compiling counterexamples at $m = 1$.

## Main declarations

- `Papers.arxiv_2109_02819.oppenheim_block_posDef` (Theorem 1.2): general $m$-matrix ($m \ge 2$)
  block Oppenheim-type determinant inequality for positive definite block matrices without block
  commutation assumptions.
- `Papers.arxiv_2109_02819.prod_sum_sub_ge_sum_prod_sub` (Lemma 3.1): numerical inequality for
  reals $\ge 1$.
- `Papers.arxiv_2109_02819.prod_add_sub_one_ge` (Remark, Eq. `\eqref{eqlin}`): two-sequence
  ($m = 2$) specialization of Lemma 3.1.
- `Papers.arxiv_2109_02819.oppenheim_schur_block_posDef` (Eq. `\eqref{eq12}`): positive definite
  ratio form of the multi-matrix block Oppenheim–Schur inequality.
- `Papers.arxiv_2109_02819.oppenheim_schur_block_posSemidef` (Theorem 1.3): general $m$-matrix
  ($m \ge 2$) block Oppenheim–Schur inequality for positive semidefinite block matrices.
- `Papers.arxiv_2109_02819.oppenheim_schur_two` (Eq. `\eqref{eq3}`): classical two-matrix
  Oppenheim–Schur determinant inequality as the $m = 2, k = 1$ specialization of Theorem 1.3.
- `Papers.arxiv_2109_02819.oppenheim_block_nonvacuity_witness`: concrete triple
  (`m = 3, n = 2, k = 2`) of non-block-diagonal positive definite block matrices with
  non-commuting blocks attaining strict inequalities in both Theorem 1.2 and Theorem 1.3.
- `Papers.arxiv_2109_02819.errataCounterexampleMatrix`,
  `Papers.arxiv_2109_02819.errataCounterexampleMatrix_def`,
  `Papers.arxiv_2109_02819.errataCounterexampleMatrix_apply`,
  `Papers.arxiv_2109_02819.posDef_errataCounterexampleMatrix`,
  `Papers.arxiv_2109_02819.counterexample_thm11_m_eq_one`,
  `Papers.arxiv_2109_02819.counterexample_thm25_m_eq_one`: concrete $2 \times 2$ positive
  definite witness (`[[2, 1], [1, 2]]`) showing that both Theorem 1.2 and Theorem 1.3 fail at
  $m = 1$.

## Source correspondence

Corresponds to Section 1 (lines 160–167, 249–288) and Section 3 (lines 536–731) of
`main.tex`:
- `` (Theorem 1.2): `Papers.arxiv_2109_02819.oppenheim_block_posDef` (with explicit
  `2 ≤ m`).
- `` (Lemma 3.1): `Papers.arxiv_2109_02819.prod_sum_sub_ge_sum_prod_sub`.
- `` (Remark): `Papers.arxiv_2109_02819.prod_add_sub_one_ge`.
- ``: `Papers.arxiv_2109_02819.oppenheim_schur_block_posDef` (with explicit `2 ≤ m`).
- `` (Theorem 1.3): `Papers.arxiv_2109_02819.oppenheim_schur_block_posSemidef` (with
  explicit `2 ≤ m`).
- `` (Oppenheim–Schur's inequality): `Papers.arxiv_2109_02819.oppenheim_schur_two`.

## Formalization Notes

In `main.tex`, Theorems 1.2 (``) and 1.3
(``) state $i = 1, \ldots, m$ without explicitly restricting to $m \ge 2$, although
the induction proof of Theorem 1.2 begins at the base case $m = 2$. At $m = 1$ with $n \ge 2$,
both inequalities reverse for any positive definite matrix that is not block-diagonal (by Fischer's
inequality, $\det A < \prod_{\mu=1}^n \det A_{\mu\mu}$). The formalized theorems add the explicit
hypothesis `hm : 2 ≤ m`, and `Papers.arxiv_2109_02819.counterexample_thm11_m_eq_one` and
`Papers.arxiv_2109_02819.counterexample_thm25_m_eq_one` witness `3 < 4` at $m = 1$ using
`Papers.arxiv_2109_02819.errataCounterexampleMatrix` (`[[2, 1], [1, 2]]`).
-/

public section

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2109_02819

noncomputable section

/-! ### Auxiliary Helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma ofReal_re_eq_self_of_nonneg {x : 𝕜} (hx : 0 ≤ x) :
    ((RCLike.re x : ℝ) : 𝕜) = x :=
  RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr (RCLike.nonneg_iff.mp hx).2)

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → 𝕜}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma prod_fischer_block_ratio_leading {n k : ℕ}
    {M : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hM : M.PosDef) (t : ℕ) (ht : t + 1 ≤ n) :
    (∏ μ : Fin t,
        (block M ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det) =
      (∏ μ : Fin (t + 1), (block M ⟨μ.1, by omega⟩ ⟨μ.1, by omega⟩).det) /
        (leadingBlockSubmatrix M (t + 1) ht).det := by
  induction t with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Fin.prod_univ_castSucc, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      leadingBlockSubmatrix_one_det M ht]
    exact (div_self (posDef_block_diag hM ⟨0, ht⟩).det_pos.ne').symm
  | succ t ih =>
    have ht1 : t + 1 ≤ n := by omega
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih ht1]
    have hdet_ne : (leadingBlockSubmatrix M (t + 1) ht1).det ≠ 0 :=
      (leadingBlockSubmatrix_det_pos hM (t + 1) ht1).ne'
    have hdet2_ne : (leadingBlockSubmatrix M (t + 2) ht).det ≠ 0 :=
      (leadingBlockSubmatrix_det_pos hM (t + 2) ht).ne'
    field_simp [hdet_ne, hdet2_ne]

private lemma prod_fischer_block_ratio_eq {n k : ℕ}
    {M : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hM : M.PosDef) :
    (∏ μ : Fin (n - 1),
        (block M ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
          (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det /
          (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det) =
      (∏ μ : Fin n, (block M μ μ).det) / M.det := by
  cases n with
  | zero =>
    simp [det_isEmpty]
  | succ p =>
    have hlead := prod_fischer_block_ratio_leading hM p le_rfl
    rw [leadingBlockSubmatrix_full M le_rfl] at hlead
    have hlhs :
        (∏ μ : Fin (p + 1 - 1),
            (block M ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det) =
          ∏ μ : Fin p,
            (block M ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det :=
      Fintype.prod_equiv (finCongr (Nat.add_sub_cancel p 1)) _ _ fun _ ↦ rfl
    rw [hlhs, hlead]

end Helpers

/-! ### 1. Multi-Matrix Block Oppenheim Inequality for Positive Definite Matrices -/

section OppenheimBlockPosDef

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Multi-matrix block Oppenheim-type determinant inequality**: for `m ≥ 2` positive definite
block matrices `A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜`, without any block
commutation assumption,
$$\det\!\left(\prod_{i=1}^m \mathbf{A}^{(i)}\right)
  \prod_{\mu=2}^n \left(\sum_{i=1}^m
    \frac{\det A^{(i)}_{\mu\mu}\,\det \mathbf{A}^{(i)}_{\mu-1}}{\det \mathbf{A}^{(i)}_\mu}
    - (m - 1)\right)
  \le \det\!\left(\prod_{i=1}^m \circ \mathbf{A}^{(i)}\right).$$ -/
theorem oppenheim_block_posDef {m n k : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : ∀ i, (A i).PosDef) :
    (List.ofFn A).prod.det *
      ∏ μ : Fin (n - 1),
        ((∑ i : Fin m,
            (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
          ((m : 𝕜) - 1)) ≤
      (hadamardProd Finset.univ A).det := by
  revert A hA
  induction m, hm using Nat.le_induction with
  | base =>
    intro A hA
    have hdet : (List.ofFn A).prod.det = (A 0 * A 1).det := by
      rw [det_listProd_ofFn, Fin.prod_univ_two, det_mul]
    have hhad : hadamardProd Finset.univ A = A 0 ⊙ A 1 := hadamardProd_fin_two A
    rw [hdet, hhad]
    have hprod :
        (∏ μ : Fin (n - 1),
          ((∑ i : Fin 2,
              (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
            (((2 : ℕ) : 𝕜) - 1))) =
        ∏ μ : Fin (n - 1),
          ((block (A 0) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix (A 0) (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix (A 0) (μ.1 + 2) (by omega)).det +
            (block (A 1) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
              (leadingBlockSubmatrix (A 1) (μ.1 + 1) (by omega)).det /
              (leadingBlockSubmatrix (A 1) (μ.1 + 2) (by omega)).det - 1) := by
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      rw [Fin.sum_univ_two, show ((2 : ℕ) : 𝕜) - 1 = 1 by norm_num]
    rw [hprod]
    exact oppenheim_block_two (hA 0) (hA 1)
  | succ m hm ih =>
    intro A hA
    let A' : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 := fun i ↦ A i.castSucc
    have hA' : ∀ i : Fin m, (A' i).PosDef := fun i ↦ hA i.castSucc
    let P : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 := hadamardProd Finset.univ A'
    have hP : P.PosDef :=
      posDef_hadamardProd (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ ↦ hA' i)
    let B : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 := A (Fin.last m)
    have hB : B.PosDef := hA (Fin.last m)
    let ratio (M : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜) (μ : Fin (n - 1)) : 𝕜 :=
      (block M ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
        (leadingBlockSubmatrix M (μ.1 + 1) (by omega)).det /
        (leadingBlockSubmatrix M (μ.1 + 2) (by omega)).det
    let R : Fin (n - 1) → 𝕜 := fun μ ↦ (∑ i : Fin m, ratio (A' i) μ) - ((m : 𝕜) - 1)
    let S : Fin (n - 1) → 𝕜 := fun μ ↦ ratio P μ + ratio B μ - 1
    let T : Fin (n - 1) → 𝕜 :=
      fun μ ↦ (∑ i : Fin (m + 1), ratio (A i) μ) - (((m + 1 : ℕ) : 𝕜) - 1)
    have hR_ge_one : ∀ μ, (1 : 𝕜) ≤ R μ := fun μ ↦ by
      have hsum : (m : 𝕜) ≤ ∑ i : Fin m, ratio (A' i) μ := by
        have h1 : (m : 𝕜) = ∑ _ : Fin m, (1 : 𝕜) := by
          simp
        rw [h1]
        exact Finset.sum_le_sum fun i _ ↦ one_le_fischer_block_ratio (hA' i) (μ.1 + 1) (by omega)
      have hsub := sub_le_sub_right hsum ((m : 𝕜) - 1)
      simpa [R] using hsub
    have hS_ge_rB : ∀ μ, ratio B μ ≤ S μ := fun μ ↦ by
      have hP1 : (1 : 𝕜) ≤ ratio P μ := one_le_fischer_block_ratio hP (μ.1 + 1) (by omega)
      have hadd := sub_le_sub_right (add_le_add hP1 (le_refl (ratio B μ))) (1 : 𝕜)
      simpa [S] using hadd
    have hS_ge_one : ∀ μ, (1 : 𝕜) ≤ S μ := fun μ ↦
      (one_le_fischer_block_ratio hB (μ.1 + 1) (by omega)).trans (hS_ge_rB μ)
    have hT_eq : ∀ μ, T μ = R μ + ratio B μ - 1 := fun μ ↦ by
      dsimp only [T, R]
      rw [Fin.sum_univ_castSucc]
      push_cast
      ring
    have hT_nn : ∀ μ, 0 ≤ T μ := fun μ ↦ by
      rw [hT_eq μ]
      have hB1 : (1 : 𝕜) ≤ ratio B μ := one_le_fischer_block_ratio hB (μ.1 + 1) (by omega)
      have hge1 : (1 : 𝕜) ≤ R μ + ratio B μ - 1 := by
        have hsum := sub_le_sub_right (add_le_add (hR_ge_one μ) hB1) (1 : 𝕜)
        simpa using hsum
      exact zero_le_one.trans hge1
    have hT_le_RS : ∀ μ, T μ ≤ R μ * S μ := fun μ ↦ by
      have h1 : T μ ≤ R μ + S μ - 1 := by
        rw [hT_eq μ]
        exact sub_le_sub_right (add_le_add (le_refl (R μ)) (hS_ge_rB μ)) 1
      have h2 : R μ + S μ - 1 ≤ R μ * S μ := by
        have hmul : 0 ≤ (R μ - 1) * (S μ - 1) :=
          mul_nonneg (sub_nonneg.mpr (hR_ge_one μ)) (sub_nonneg.mpr (hS_ge_one μ))
        have hid : R μ * S μ - (R μ + S μ - 1) = (R μ - 1) * (S μ - 1) := by ring
        exact sub_nonneg.mp (hid ▸ hmul)
      exact h1.trans h2
    have hprod_le : (∏ μ : Fin (n - 1), T μ) ≤ (∏ μ : Fin (n - 1), R μ) * ∏ μ : Fin (n - 1), S μ :=
      by
        rw [← Finset.prod_mul_distrib]
        exact prod_le_prod_of_nonneg Finset.univ (fun μ _ ↦ hT_nn μ) (fun μ _ ↦ hT_le_RS μ)
    have hdet_split : (List.ofFn A).prod.det = (List.ofFn A').prod.det * B.det := by
      rw [det_listProd_ofFn, det_listProd_ofFn, Fin.prod_univ_castSucc]
    have hdetA_nn : 0 ≤ (List.ofFn A).prod.det := by
      rw [det_listProd_ofFn]
      exact Finset.prod_nonneg fun i _ ↦ (hA i).det_pos.le
    have hBS_nn : 0 ≤ B.det * ∏ μ : Fin (n - 1), S μ :=
      mul_nonneg hB.det_pos.le (Finset.prod_nonneg fun μ _ ↦ zero_le_one.trans (hS_ge_one μ))
    have hIH : (List.ofFn A').prod.det * ∏ μ : Fin (n - 1), R μ ≤ P.det := ih hA'
    have htwo : (P * B).det * ∏ μ : Fin (n - 1), S μ ≤ (P ⊙ B).det := oppenheim_block_two hP hB
    rw [hadamardProd_fin_castSucc A]
    change (List.ofFn A).prod.det * ∏ μ : Fin (n - 1), T μ ≤ (P ⊙ B).det
    calc (List.ofFn A).prod.det * ∏ μ : Fin (n - 1), T μ
        ≤ (List.ofFn A).prod.det * ((∏ μ : Fin (n - 1), R μ) * ∏ μ : Fin (n - 1), S μ) :=
          mul_le_mul_of_nonneg_left hprod_le hdetA_nn
      _ = ((List.ofFn A').prod.det * ∏ μ : Fin (n - 1), R μ) *
            (B.det * ∏ μ : Fin (n - 1), S μ) := by
          rw [hdet_split]; ring
      _ ≤ P.det * (B.det * ∏ μ : Fin (n - 1), S μ) :=
          mul_le_mul_of_nonneg_right hIH hBS_nn
      _ = (P * B).det * ∏ μ : Fin (n - 1), S μ := by rw [det_mul, mul_assoc]
      _ ≤ (P ⊙ B).det := htwo

end OppenheimBlockPosDef

/-! ### 2. Numerical Inequality for Sequences Bounded Below by One -/

section NumericalInequality

/-- **Multi-sequence product-sum inequality**: for any `m n : ℕ` and real numbers
`a : Fin m → Fin n → ℝ` satisfying `1 ≤ a i μ` for all `i, μ`,
$$\sum_{i=1}^m \prod_{\mu=1}^n a^{(i)}_\mu - (m - 1)
  \le \prod_{\mu=1}^n \left(\sum_{i=1}^m a^{(i)}_\mu - (m - 1)\right).$$ -/
theorem prod_sum_sub_ge_sum_prod_sub {m n : ℕ} {a : Fin m → Fin n → ℝ}
    (ha : ∀ i μ, 1 ≤ a i μ) :
    (∑ i : Fin m, ∏ μ : Fin n, a i μ) - ((m : ℝ) - 1) ≤
      ∏ μ : Fin n, ((∑ i : Fin m, a i μ) - ((m : ℝ) - 1)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let a' : Fin m → Fin n → ℝ := fun i μ ↦ a i μ.castSucc
    have ha' : ∀ i μ, 1 ≤ a' i μ := fun i μ ↦ ha i μ.castSucc
    let P : Fin m → ℝ := fun i ↦ ∏ μ : Fin n, a' i μ
    let b : Fin m → ℝ := fun i ↦ a i (Fin.last n)
    have hP_ge_one : ∀ i : Fin m, 1 ≤ P i := fun i ↦
      Finset.prod_induction _ (1 ≤ ·) (fun _ _ hx hy ↦ one_le_mul_of_one_le_of_one_le hx hy)
        le_rfl fun μ _ ↦ ha' i μ
    have hb_ge_one : ∀ i : Fin m, 1 ≤ b i := fun i ↦ ha i (Fin.last n)
    have hb_sum_ge : 1 ≤ (∑ i : Fin m, b i) - ((m : ℝ) - 1) := by
      have hsum : (m : ℝ) ≤ ∑ i : Fin m, b i := by
        have h1 : (m : ℝ) = ∑ _ : Fin m, (1 : ℝ) := by simp
        rw [h1]
        exact Finset.sum_le_sum fun i _ ↦ hb_ge_one i
      linarith
    have hP_le_total : ∀ i : Fin m, P i ≤ (∑ j : Fin m, P j) - ((m : ℝ) - 1) := fun i ↦ by
      have herase_card : ((Finset.univ.erase i).card : ℝ) = (m : ℝ) - 1 := by
        have hc : (Finset.univ.erase i).card + 1 = m := by
          rw [Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hcR : ((Finset.univ.erase i).card : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hc
        linarith
      have herase_ge : (m : ℝ) - 1 ≤ ∑ j ∈ Finset.univ.erase i, P j := by
        rw [← herase_card]
        have h1 : ((Finset.univ.erase i).card : ℝ) = ∑ _ ∈ Finset.univ.erase i, (1 : ℝ) := by simp
        rw [h1]
        exact Finset.sum_le_sum fun j _ ↦ hP_ge_one j
      have hsplit : ∑ j : Fin m, P j = P i + ∑ j ∈ Finset.univ.erase i, P j := by
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      linarith
    have hsum_step :
        ∑ i : Fin m, (b i - 1) * P i ≤
          (∑ i : Fin m, (b i - 1)) * ((∑ j : Fin m, P j) - ((m : ℝ) - 1)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hP_le_total i) (sub_nonneg.mpr (hb_ge_one i))
    have hb_rewrite : (∑ i : Fin m, (b i - 1)) + 1 = (∑ i : Fin m, b i) - ((m : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    have hlhs_eq :
        (∑ i : Fin m, ∏ μ : Fin (n + 1), a i μ) - ((m : ℝ) - 1) =
          (∑ i : Fin m, (b i - 1) * P i) + ((∑ i : Fin m, P i) - ((m : ℝ) - 1)) := by
      have hterm : ∑ i : Fin m, ∏ μ : Fin (n + 1), a i μ =
          (∑ i : Fin m, (b i - 1) * P i) + ∑ i : Fin m, P i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_castSucc]
        change P i * b i = (b i - 1) * P i + P i
        ring
      rw [hterm]
      ring
    rw [Fin.prod_univ_castSucc, hlhs_eq]
    calc (∑ i : Fin m, (b i - 1) * P i) + ((∑ i : Fin m, P i) - ((m : ℝ) - 1))
        ≤ (∑ i : Fin m, (b i - 1)) * ((∑ j : Fin m, P j) - ((m : ℝ) - 1)) +
            ((∑ i : Fin m, P i) - ((m : ℝ) - 1)) := add_le_add hsum_step le_rfl
      _ = ((∑ i : Fin m, P i) - ((m : ℝ) - 1)) * ((∑ i : Fin m, (b i - 1)) + 1) := by ring
      _ = ((∑ i : Fin m, P i) - ((m : ℝ) - 1)) * ((∑ i : Fin m, b i) - ((m : ℝ) - 1)) := by
          rw [hb_rewrite]
      _ ≤ (∏ μ : Fin n, ((∑ i : Fin m, a' i μ) - ((m : ℝ) - 1))) *
            ((∑ i : Fin m, b i) - ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (ih ha') (by linarith)

/-- **Two-sequence product-sum inequality**: for real sequences `a b : Fin n → ℝ` with
`1 ≤ a μ` and `1 ≤ b μ` for all `μ`,
$$\prod_{\mu=1}^n a_\mu + \prod_{\mu=1}^n b_\mu - 1 \le \prod_{\mu=1}^n (a_\mu + b_\mu - 1).$$ -/
theorem prod_add_sub_one_ge {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ μ, 1 ≤ a μ) (hb : ∀ μ, 1 ≤ b μ) :
    (∏ μ : Fin n, a μ) + (∏ μ : Fin n, b μ) - 1 ≤
      ∏ μ : Fin n, (a μ + b μ - 1) := by
  have h := prod_sum_sub_ge_sum_prod_sub (m := 2) (a := ![a, b]) fun i μ ↦ by
    fin_cases i
    · exact ha μ
    · exact hb μ
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  simpa [Fin.sum_univ_two, h21] using h

end NumericalInequality

/-! ### 3. Block Oppenheim–Schur Inequalities (Positive Definite, Semidefinite, and Classical) -/

section OppenheimSchur

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Positive definite block Oppenheim–Schur inequality**: for `m ≥ 2` positive definite block
matrices `A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜`,
$$\left(\prod_{i=1}^m \det \mathbf{A}^{(i)}\right)
  \left(\sum_{i=1}^m \frac{\prod_{\mu=1}^n \det A^{(i)}_{\mu\mu}}{\det \mathbf{A}^{(i)}}
    - (m - 1)\right)
  \le \det\!\left(\prod_{i=1}^m \circ \mathbf{A}^{(i)}\right).$$ -/
theorem oppenheim_schur_block_posDef {m n k : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : ∀ i, (A i).PosDef) :
    (∏ i : Fin m, (A i).det) *
      ((∑ i : Fin m, (∏ μ : Fin n, (block (A i) μ μ).det) / (A i).det) - ((m : 𝕜) - 1)) ≤
      (hadamardProd Finset.univ A).det := by
  let r : Fin m → Fin (n - 1) → 𝕜 := fun i μ ↦
    (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
      (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
      (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det
  have hr_ge_one : ∀ i μ, (1 : 𝕜) ≤ r i μ := fun i μ ↦
    one_le_fischer_block_ratio (hA i) (μ.1 + 1) (by omega)
  have hr_re : ∀ i μ, (1 : ℝ) ≤ RCLike.re (r i μ) := fun i μ ↦ by
    simpa only [RCLike.one_re] using RCLike.re_le_re (hr_ge_one i μ)
  have hr_ofReal : ∀ i μ, ((RCLike.re (r i μ) : ℝ) : 𝕜) = r i μ := fun i μ ↦
    ofReal_re_eq_self_of_nonneg (zero_le_one.trans (hr_ge_one i μ))
  have hnum_real := prod_sum_sub_ge_sum_prod_sub hr_re
  have hnum_𝕜 :
      (∑ i : Fin m, ∏ μ : Fin (n - 1), r i μ) - ((m : 𝕜) - 1) ≤
        ∏ μ : Fin (n - 1), ((∑ i : Fin m, r i μ) - ((m : 𝕜) - 1)) := by
    have hcast := (RCLike.ofReal_le_ofReal (K := 𝕜)).mpr hnum_real
    simpa only [RCLike.ofReal_sub, RCLike.ofReal_sum, RCLike.ofReal_prod, RCLike.ofReal_natCast,
      RCLike.ofReal_one, hr_ofReal] using hcast
  have htele :
      (∑ i : Fin m, ∏ μ : Fin (n - 1), r i μ) =
        ∑ i : Fin m, (∏ μ : Fin n, (block (A i) μ μ).det) / (A i).det :=
    Finset.sum_congr rfl fun i _ ↦ prod_fischer_block_ratio_eq (hA i)
  rw [htele] at hnum_𝕜
  have hdet_nn : 0 ≤ ∏ i : Fin m, (A i).det :=
    Finset.prod_nonneg fun i _ ↦ (hA i).det_pos.le
  have hstep := mul_le_mul_of_nonneg_left hnum_𝕜 hdet_nn
  have hmain := oppenheim_block_posDef hm hA
  rw [det_listProd_ofFn] at hmain
  exact hstep.trans hmain

private lemma oppenheim_schur_block_poly_of_posDef {m n k : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : ∀ i, (A i).PosDef) :
    (∑ i : Fin m,
        (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin n, (block (A i) μ μ).det) ≤
      (hadamardProd Finset.univ A).det + ((m : 𝕜) - 1) * ∏ i : Fin m, (A i).det := by
  have hpd := oppenheim_schur_block_posDef hm hA
  have hrew :
      (∏ i : Fin m, (A i).det) *
          ((∑ i : Fin m, (∏ μ : Fin n, (block (A i) μ μ).det) / (A i).det) - ((m : 𝕜) - 1)) =
        (∑ i : Fin m,
            (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin n, (block (A i) μ μ).det) -
          ((m : 𝕜) - 1) * ∏ i : Fin m, (A i).det := by
    rw [mul_sub, Finset.mul_sum, mul_comm (∏ i : Fin m, (A i).det) ((m : 𝕜) - 1)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ (A j).det) (Finset.mem_univ i),
      mul_assoc, mul_div_cancel₀ _ (hA i).det_pos.ne']
  rw [hrew] at hpd
  exact sub_le_iff_le_add.mp hpd

/-- **Multi-matrix block Oppenheim–Schur inequality**: for `m ≥ 2` positive semidefinite block
matrices `A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜`,
$$\sum_{i=1}^m \left(\prod_{j \neq i} \det \mathbf{A}^{(j)}\right)
    \prod_{\mu=1}^n \det A^{(i)}_{\mu\mu}
  \le \det\!\left(\prod_{i=1}^m \circ \mathbf{A}^{(i)}\right)
    + (m - 1) \prod_{i=1}^m \det \mathbf{A}^{(i)}.$$ -/
theorem oppenheim_schur_block_posSemidef {m n k : ℕ} (hm : 2 ≤ m)
    {A : Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜} (hA : ∀ i, (A i).PosSemidef) :
    (∑ i : Fin m,
        (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin n, (block (A i) μ μ).det) ≤
      (hadamardProd Finset.univ A).det + ((m : 𝕜) - 1) * ∏ i : Fin m, (A i).det := by
  let Aε : ℝ → Fin m → Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜 :=
    fun ε i ↦ A i + (ε : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜)
  let f : ℝ → 𝕜 := fun ε ↦
    ∑ i : Fin m,
      (∏ j ∈ Finset.univ.erase i, (Aε ε j).det) * ∏ μ : Fin n, (block (Aε ε i) μ μ).det
  let g : ℝ → 𝕜 := fun ε ↦
    (hadamardProd Finset.univ (Aε ε)).det + ((m : 𝕜) - 1) * ∏ i : Fin m, (Aε ε i).det
  have hAε_zero : ∀ i : Fin m, Aε 0 i = A i := fun i ↦ by
    simp [Aε]
  have hf0 : f 0 =
      ∑ i : Fin m,
        (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin n, (block (A i) μ μ).det := by
    simp only [f, hAε_zero]
  have hg0 : g 0 = (hadamardProd Finset.univ A).det + ((m : 𝕜) - 1) * ∏ i : Fin m, (A i).det := by
    have hfun : Aε 0 = A := funext hAε_zero
    simp only [g, hfun]
  have hAε_pd : ∀ ε : ℝ, 0 < ε → ∀ i : Fin m, (Aε ε i).PosDef := fun ε hε i ↦ by
    have hεI : ((ε : 𝕜) • (1 : Matrix (Fin n × Fin k) (Fin n × Fin k) 𝕜)).PosDef := by
      rw [smul_one_eq_diagonal, posDef_diagonal_iff]
      intro _; exact RCLike.ofReal_pos.mpr hε
    simpa only [Aε, add_comm] using hεI.posSemidef_add (hA i)
  have hre_pos : ∀ ε ∈ Set.Ioi (0 : ℝ), RCLike.re (f ε) ≤ RCLike.re (g ε) := fun ε hε ↦
    RCLike.re_le_re (oppenheim_schur_block_poly_of_posDef hm (hAε_pd ε hε))
  have hAε_cont : ∀ i : Fin m, Continuous (fun ε : ℝ ↦ Aε ε i) := fun i ↦
    continuous_pi fun p ↦ continuous_pi fun q ↦ by
      simp only [Aε, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.add (RCLike.continuous_ofReal.mul continuous_const)
  have hdet_cont : ∀ i : Fin m, Continuous (fun ε : ℝ ↦ (Aε ε i).det) := fun i ↦
    (hAε_cont i).matrix_det
  have hblk_cont : ∀ (i : Fin m) (μ : Fin n), Continuous (fun ε : ℝ ↦ (block (Aε ε i) μ μ).det) :=
    fun i μ ↦ by
      have hmat : Continuous (fun ε : ℝ ↦ block (Aε ε i) μ μ) :=
        continuous_pi fun a ↦ continuous_pi fun b ↦ by
          simp only [block_apply]
          exact (continuous_apply (μ, b)).comp ((continuous_apply (μ, a)).comp (hAε_cont i))
      exact hmat.matrix_det
  have hhad_cont : Continuous (fun ε : ℝ ↦ (hadamardProd Finset.univ (Aε ε)).det) := by
    have hmat : Continuous (fun ε : ℝ ↦ hadamardProd Finset.univ (Aε ε)) :=
      continuous_pi fun p ↦ continuous_pi fun q ↦ by
        simp only [hadamardProd_apply]
        exact continuous_finsetProd Finset.univ fun i _ ↦
          (continuous_apply q).comp ((continuous_apply p).comp (hAε_cont i))
    exact hmat.matrix_det
  have hf_cont : Continuous (fun ε : ℝ ↦ RCLike.re (f ε)) :=
    RCLike.continuous_re.comp <|
      continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_finsetProd (Finset.univ.erase i) fun j _ ↦ hdet_cont j).mul
          (continuous_finsetProd Finset.univ fun μ _ ↦ hblk_cont i μ)
  have hg_cont : Continuous (fun ε : ℝ ↦ RCLike.re (g ε)) :=
    RCLike.continuous_re.comp <|
      hhad_cont.add
        (continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦ hdet_cont i))
  have hre0 : RCLike.re (f 0) ≤ RCLike.re (g 0) :=
    le_of_tendsto_of_tendsto
      ((hf_cont.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin hre_pos)
  have hf0_nn : 0 ≤ f 0 := by
    rw [hf0]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg
        (Finset.prod_nonneg fun j _ ↦ (hA j).det_nonneg)
        (Finset.prod_nonneg fun μ _ ↦ (posSemidef_block_diag (hA i) μ).det_nonneg)
  have hg0_nn : 0 ≤ g 0 := by
    rw [hg0]
    have hm1 : (0 : 𝕜) ≤ (m : 𝕜) - 1 := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hmK : (1 : 𝕜) ≤ (m : 𝕜) := by
        simpa only [RCLike.ofReal_one, RCLike.ofReal_natCast] using RCLike.ofReal_le_ofReal.mpr hmR
      exact sub_nonneg.mpr hmK
    exact add_nonneg
      (posSemidef_hadamardProd Finset.univ (fun i _ ↦ hA i)).det_nonneg
      (mul_nonneg hm1 (Finset.prod_nonneg fun i _ ↦ (hA i).det_nonneg))
  rw [← hf0, ← hg0, ← ofReal_re_eq_self_of_nonneg hf0_nn, ← ofReal_re_eq_self_of_nonneg hg0_nn]
  exact RCLike.ofReal_le_ofReal.mpr hre0

/-- **Oppenheim–Schur inequality**: for positive semidefinite `A, B : Matrix (Fin n) (Fin n) 𝕜`,
$$\det A \cdot \prod_{i=1}^n b_{ii} + \det B \cdot \prod_{i=1}^n a_{ii}
  \le \det(A \circ B) + \det(AB).$$ -/
theorem oppenheim_schur_two {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * (∏ i : Fin n, B i i) + B.det * (∏ i : Fin n, A i i) ≤
      (A ⊙ B).det + (A * B).det := by
  let e : Fin n × Fin 1 ≃ Fin n :=
    ⟨Prod.fst, fun i ↦ (i, 0), fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), fun _ ↦ rfl⟩
  let F : Fin 2 → Matrix (Fin n × Fin 1) (Fin n × Fin 1) 𝕜 :=
    ![A.submatrix e e, B.submatrix e e]
  have hF : ∀ i : Fin 2, (F i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact hA.submatrix e
    · exact hB.submatrix e
  have hblk := oppenheim_schur_block_posSemidef (hm := le_rfl) hF
  have hdet0 : (F 0).det = A.det := det_submatrix_equiv_self e A
  have hdet1 : (F 1).det = B.det := det_submatrix_equiv_self e B
  have hdiag0 : ∀ μ : Fin n, (block (F 0) μ μ).det = A μ μ := fun μ ↦ by
    rw [det_fin_one]; simp [F, e]
  have hdiag1 : ∀ μ : Fin n, (block (F 1) μ μ).det = B μ μ := fun μ ↦ by
    rw [det_fin_one]; simp [F, e]
  have hhad : (hadamardProd Finset.univ F).det = (A ⊙ B).det := by
    rw [hadamardProd_fin_two]
    have hEq : F 0 ⊙ F 1 = (A ⊙ B).submatrix e e := by ext p q; rfl
    rw [hEq, det_submatrix_equiv_self]
  have hlhs :
      (∑ i : Fin 2,
          (∏ j ∈ Finset.univ.erase i, (F j).det) * ∏ μ : Fin n, (block (F i) μ μ).det) =
        A.det * (∏ i : Fin n, B i i) + B.det * (∏ i : Fin n, A i i) := by
    rw [Fin.sum_univ_two,
      show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton, hdet0, hdet1, add_comm]
    simp only [hdiag0, hdiag1]
  have hrhs :
      (hadamardProd Finset.univ F).det + (((2 : ℕ) : 𝕜) - 1) * ∏ i : Fin 2, (F i).det =
        (A ⊙ B).det + (A * B).det := by
    rw [hhad, Fin.prod_univ_two, hdet0, hdet1, show ((2 : ℕ) : 𝕜) - 1 = 1 by norm_num,
      one_mul, det_mul]
  rwa [hlhs, hrhs] at hblk

end OppenheimSchur

/-! ### 4. Intended-Domain Non-Vacuity Witness (`m = 3, n = 2, k = 2`) -/

section NonVacuityWitness

private lemma star_mul_self_nonneg {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) : 0 ≤ star z * z := by
  simp [RCLike.star_def, RCLike.conj_mul]

private lemma star_mul_self_pos {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : z ≠ 0) :
    (0 : 𝕜) < star z * z := by
  simpa [RCLike.star_def, RCLike.conj_mul] using
    (RCLike.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hz)) :
      (0 : 𝕜) < ((‖z‖ ^ 2 : ℝ) : 𝕜))

/-- Helper: compute the determinant of a `2 × 2` positive definite block matrix with `2 × 2` blocks
given an explicit inverse `inv0` of its `(0, 0)` block. -/
private lemma det_from_block_inv_fin2 {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hM : M.PosDef)
    (inv0 : Matrix (Fin 2) (Fin 2) 𝕜) (hinv : block M 0 0 * inv0 = 1)
    {d0 dS : 𝕜} (hd0 : (block M 0 0).det = d0)
    (hdS : (block M 1 1 - (block M 0 1)ᴴ * inv0 * block M 0 1).det = dS) :
    M.det = d0 * dS := by
  have hfull : M = leadingBlockSubmatrix M 2 le_rfl := (leadingBlockSubmatrix_full M le_rfl).symm
  rw [hfull, det_leadingBlockSubmatrix_succ hM 1 le_rfl, leadingBlockSubmatrix_one_det]
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [h0, hd0]
  congr 1
  have hinv' :
      leadingBlockSubmatrix M 1 (by omega) * inv0.submatrix Prod.snd Prod.snd = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    have h := congrFun (congrFun hinv a) b
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using h
  have hinv_eq : (leadingBlockSubmatrix M 1 (by omega))⁻¹ = inv0.submatrix Prod.snd Prod.snd :=
    Matrix.inv_eq_right_inv hinv'
  have hschur : leadingBlockSchur M 1 le_rfl =
      block M 1 1 - (block M 0 1)ᴴ * inv0 * block M 0 1 := by
    rw [leadingBlockSchur_def, hinv_eq]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      conjTranspose_apply, leadingBlockOffDiag_apply, submatrix_apply, block_apply]
    rfl
  rw [hschur, hdS]

/-- Concrete non-block-diagonal `2 × 2` block matrix with diagonal `2 × 2` blocks
`C₀₀ = C₁₁ = diag(3, 2)` and off-diagonal blocks `C₀₁ = C₁₀ = diag(1, 0)`, whose `(0, 0)` block
does not commute with `block (linWitnessA 𝕜) 0 0`. -/
private def generalWitnessMid (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  Matrix.of fun p q ↦
    if p.2 ≠ q.2 then 0
    else if p.1 = q.1 then (if p.2 = 0 then (3 : 𝕜) else 2)
    else (if p.2 = 0 then (1 : 𝕜) else 0)

private lemma posDef_generalWitnessMid (𝕜 : Type*) [RCLike 𝕜] :
    (generalWitnessMid 𝕜).PosDef := by
  have hH : (generalWitnessMid 𝕜).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> simp [generalWitnessMid]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (generalWitnessMid 𝕜 *ᵥ x) =
        star (x (0, 0) + x (1, 0)) * (x (0, 0) + x (1, 0)) +
          ((2 : ℝ) : 𝕜) * (star (x (0, 0)) * x (0, 0) + star (x (0, 1)) * x (0, 1) +
            star (x (1, 0)) * x (1, 0) + star (x (1, 1)) * x (1, 1)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, generalWitnessMid,
      Matrix.of_apply, Pi.star_apply, star_add]
    push_cast
    ring
  rw [hquad]
  have hne : x (0, 0) ≠ 0 ∨ x (0, 1) ≠ 0 ∨ x (1, 0) ≠ 0 ∨ x (1, 1) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h00, h01, h10, h11⟩ := h
    exact hx (funext fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> assumption)
  have hsum_pos :
      (0 : 𝕜) < star (x (0, 0)) * x (0, 0) + star (x (0, 1)) * x (0, 1) +
        star (x (1, 0)) * x (1, 0) + star (x (1, 1)) * x (1, 1) := by
    have h00 := star_mul_self_nonneg (x (0, 0))
    have h01 := star_mul_self_nonneg (x (0, 1))
    have h10 := star_mul_self_nonneg (x (1, 0))
    have h11 := star_mul_self_nonneg (x (1, 1))
    rcases hne with h | h | h | h
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (star_mul_self_pos h) h01) h10) h11
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h00 (star_mul_self_pos h)) h10) h11
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (add_nonneg h00 h01) (star_mul_self_pos h)) h11
    · exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg h00 h01) h10) (star_mul_self_pos h)
  exact add_pos_of_nonneg_of_pos (star_mul_self_nonneg _)
    (mul_pos (RCLike.ofReal_pos.mpr (by norm_num)) hsum_pos)

/-- **Intended-domain non-vacuity and strict-inequality witness (`m = 3, n = 2, k = 2`)**: there
exists a triple `A : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜` of positive definite
non-block-diagonal block matrices with non-commuting `2 × 2` blocks attaining strict inequalities
`950272 < 2975616` in `oppenheim_block_posDef` and `1474560 < 3499904` in
`oppenheim_schur_block_posSemidef`. -/
theorem oppenheim_block_nonvacuity_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ A : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
      (∀ i, (A i).PosDef) ∧
      (∀ i, block (A i) 0 1 ≠ 0) ∧
      ¬ Commute (block (A 0) 0 0) (block (A 1) 0 0) ∧
      (List.ofFn A).prod.det *
          ∏ μ : Fin (2 - 1),
            ((∑ i : Fin 3,
                (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                  (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                  (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
              ((3 : 𝕜) - 1)) = 950272 ∧
      (hadamardProd Finset.univ A).det = 2975616 ∧
      (List.ofFn A).prod.det *
          ∏ μ : Fin (2 - 1),
            ((∑ i : Fin 3,
                (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                  (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                  (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
              ((3 : 𝕜) - 1)) <
        (hadamardProd Finset.univ A).det ∧
      (∑ i : Fin 3,
          (∏ j ∈ Finset.univ.erase i, (A j).det) *
            ∏ μ : Fin 2, (block (A i) μ μ).det) = 1474560 ∧
      (hadamardProd Finset.univ A).det + ((3 : 𝕜) - 1) * ∏ i : Fin 3, (A i).det = 3499904 ∧
      (∑ i : Fin 3,
          (∏ j ∈ Finset.univ.erase i, (A j).det) *
            ∏ μ : Fin 2, (block (A i) μ μ).det) <
        (hadamardProd Finset.univ A).det + ((3 : 𝕜) - 1) * ∏ i : Fin 3, (A i).det := by
  let A : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
    ![linWitnessA 𝕜, generalWitnessMid 𝕜, linWitnessB 𝕜]
  have hlin := lin_blockHadamard_nonvacuity_witness 𝕜
  have hA0_pd : (A 0).PosDef := hlin.1
  have hA1_pd : (A 1).PosDef := posDef_generalWitnessMid 𝕜
  have hA2_pd : (A 2).PosDef := hlin.2.1
  have hA_pd : ∀ i : Fin 3, (A i).PosDef := fun i ↦ by
    fin_cases i
    · exact hA0_pd
    · exact hA1_pd
    · exact hA2_pd
  have hA_nonblkdiag : ∀ i : Fin 3, block (A i) 0 1 ≠ 0 := fun i h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    fin_cases i <;> simp [A, generalWitnessMid] at h00
  have hnot_comm : ¬ Commute (block (A 0) 0 0) (block (A 1) 0 0) := fun hc ↦ by
    have h01 := congrFun (congrFun hc.eq 0) 1
    simp [A, generalWitnessMid, Matrix.mul_apply] at h01
  have hA0_00 : (block (A 0) 0 0).det = 8 := by
    simp [A, det_fin_two]; norm_num
  have hA0_11 : (block (A 0) 1 1).det = 12 := by
    simp [A, det_fin_two]; norm_num
  have hA1_00 : (block (A 1) 0 0).det = 6 := by
    simp [A, generalWitnessMid, det_fin_two]; norm_num
  have hA1_11 : (block (A 1) 1 1).det = 6 := by
    simp [A, generalWitnessMid, det_fin_two]; norm_num
  have hA2_00 : (block (A 2) 0 0).det = 12 := by
    simp [A, det_fin_two]; norm_num
  have hA2_11 : (block (A 2) 1 1).det = 32 := by
    simp [A, det_fin_two]; norm_num
  have hA0_det : (A 0).det = 64 := by
    have hinv : block (A 0) 0 0 * Matrix.of ![![(3 : 𝕜) / 8, 1 / 8], ![1 / 8, 3 / 8]] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hdS : (block (A 0) 1 1 - (block (A 0) 0 1)ᴴ *
        Matrix.of ![![(3 : 𝕜) / 8, 1 / 8], ![1 / 8, 3 / 8]] * block (A 0) 0 1).det = 8 := by
      simp [A, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    simpa only [show (8 : 𝕜) * 8 = 64 by norm_num] using
      det_from_block_inv_fin2 hA0_pd _ hinv hA0_00 hdS
  have hA1_det : (A 1).det = 32 := by
    have hinv : block (A 1) 0 0 * Matrix.of ![![(1 : 𝕜) / 3, 0], ![0, 1 / 2]] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [A, generalWitnessMid, Matrix.mul_apply]
    have hdS : (block (A 1) 1 1 - (block (A 1) 0 1)ᴴ *
        Matrix.of ![![(1 : 𝕜) / 3, 0], ![0, 1 / 2]] * block (A 1) 0 1).det = 16 / 3 := by
      simp [A, generalWitnessMid, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    simpa only [show (6 : 𝕜) * (16 / 3) = 32 by norm_num] using
      det_from_block_inv_fin2 hA1_pd _ hinv hA1_00 hdS
  have hA2_det : (A 2).det = 128 := by
    have hinv : block (A 2) 0 0 * Matrix.of ![![(1 : 𝕜) / 3, 1 / 6], ![1 / 6, 1 / 3]] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hdS : (block (A 2) 1 1 - (block (A 2) 0 1)ᴴ *
        Matrix.of ![![(1 : 𝕜) / 3, 1 / 6], ![1 / 6, 1 / 3]] * block (A 2) 0 1).det = 32 / 3 := by
      simp [A, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
    simpa only [show (12 : 𝕜) * (32 / 3) = 128 by norm_num] using
      det_from_block_inv_fin2 hA2_pd _ hinv hA2_00 hdS
  have hH_pd : (hadamardProd Finset.univ A).PosDef :=
    posDef_hadamardProd Finset.univ_nonempty fun i _ ↦ hA_pd i
  have hH_det : (hadamardProd Finset.univ A).det = 2975616 := by
    have hH00 : (block (hadamardProd Finset.univ A) 0 0).det = 864 := by
      simp [A, generalWitnessMid, det_fin_two, Fin.prod_univ_three]; norm_num
    have hinv :
        block (hadamardProd Finset.univ A) 0 0 *
          Matrix.of ![![(1 : 𝕜) / 36, 0], ![0, 1 / 24]] = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [A, generalWitnessMid, Matrix.mul_apply, Fin.prod_univ_three] <;>
        norm_num
    have hdS :
        (block (hadamardProd Finset.univ A) 1 1 -
          (block (hadamardProd Finset.univ A) 0 1)ᴴ *
            Matrix.of ![![(1 : 𝕜) / 36, 0], ![0, 1 / 24]] *
            block (hadamardProd Finset.univ A) 0 1).det = 3444 := by
      simp [A, generalWitnessMid, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.prod_univ_three, map_ofNat]
      norm_num
    simpa only [show (864 : 𝕜) * 3444 = 2975616 by norm_num] using
      det_from_block_inv_fin2 hH_pd _ hinv hH00 hdS
  have hdet_prod : (∏ i : Fin 3, (A i).det) = 262144 := by
    rw [Fin.prod_univ_three, hA0_det, hA1_det, hA2_det]; norm_num
  have hlhs1 :
      (List.ofFn A).prod.det *
        ∏ μ : Fin (2 - 1),
          ((∑ i : Fin 3,
              (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
            ((3 : 𝕜) - 1)) = 950272 := by
    rw [det_listProd_ofFn, hdet_prod, Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add, leadingBlockSubmatrix_full, Fin.sum_univ_three]
    rw [leadingBlockSubmatrix_one_det (A 0) (by omega),
      leadingBlockSubmatrix_one_det (A 1) (by omega),
      leadingBlockSubmatrix_one_det (A 2) (by omega)]
    change (262144 : 𝕜) *
      ((block (A 0) 1 1).det * (block (A 0) 0 0).det / (A 0).det +
        (block (A 1) 1 1).det * (block (A 1) 0 0).det / (A 1).det +
        (block (A 2) 1 1).det * (block (A 2) 0 0).det / (A 2).det - ((3 : 𝕜) - 1)) = 950272
    rw [hA0_00, hA0_11, hA0_det, hA1_00, hA1_11, hA1_det, hA2_00, hA2_11, hA2_det]
    norm_num
  have hlhs2 :
      (∑ i : Fin 3,
          (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin 2, (block (A i) μ μ).det) =
        1474560 := by
    rw [Fin.sum_univ_three,
      show (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} by decide,
      show (Finset.univ.erase (1 : Fin 3) : Finset (Fin 3)) = {0, 2} by decide,
      show (Finset.univ.erase (2 : Fin 3) : Finset (Fin 3)) = {0, 1} by decide]
    simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Fin.prod_univ_two, hA0_00, hA0_11, hA0_det, hA1_00, hA1_11, hA1_det, hA2_00, hA2_11, hA2_det]
    norm_num
  have hrhs2 :
      (hadamardProd Finset.univ A).det + ((3 : 𝕜) - 1) * ∏ i : Fin 3, (A i).det = 3499904 := by
    rw [hH_det, hdet_prod]; norm_num
  refine ⟨A, hA_pd, hA_nonblkdiag, hnot_comm, hlhs1, hH_det, ?_, hlhs2, hrhs2, ?_⟩
  · rw [hlhs1, hH_det]; exact_mod_cast (by norm_num : (950272 : ℝ) < 2975616)
  · rw [hlhs2, hrhs2]; exact_mod_cast (by norm_num : (1474560 : ℝ) < 3499904)

end NonVacuityWitness

/-! ### 5. Errata Counterexamples at `m = 1` -/

section ErrataCounterexamples

/-- Concrete `2 × 2` positive definite block matrix with `1 × 1` blocks corresponding to
`![![2, 1], ![1, 2]]`, used to witness the necessity of `2 ≤ m` in `oppenheim_block_posDef`
and `oppenheim_schur_block_posSemidef`. -/
def errataCounterexampleMatrix (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (2 : 𝕜) else 1

/-- Definitional expansion of `errataCounterexampleMatrix`. -/
theorem errataCounterexampleMatrix_def (𝕜 : Type*) [RCLike 𝕜] :
    errataCounterexampleMatrix 𝕜 =
      Matrix.of fun p q ↦ if p.1 = q.1 then (2 : 𝕜) else 1 := by rfl

/-- Entrywise evaluation of `errataCounterexampleMatrix`. -/
@[simp, grind =]
theorem errataCounterexampleMatrix_apply {𝕜 : Type*} [RCLike 𝕜] (p q : Fin 2 × Fin 1) :
    errataCounterexampleMatrix 𝕜 p q = if p.1 = q.1 then (2 : 𝕜) else 1 := by rfl

/-- `errataCounterexampleMatrix 𝕜` is positive definite. -/
theorem posDef_errataCounterexampleMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (errataCounterexampleMatrix 𝕜).PosDef := by
  have hH : (errataCounterexampleMatrix 𝕜).IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ (errataCounterexampleMatrix 𝕜 *ᵥ x) =
        star (x (0, 0) + x (1, 0)) * (x (0, 0) + x (1, 0)) +
          (star (x (0, 0)) * x (0, 0) + star (x (1, 0)) * x (1, 0)) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      errataCounterexampleMatrix_apply, Pi.star_apply, star_add, ↓reduceIte, Fin.reduceEq]
    ring
  rw [hquad]
  have hne : x (0, 0) ≠ 0 ∨ x (1, 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun ⟨i, a⟩ ↦ by fin_cases i <;> fin_cases a <;> simp [h.1, h.2])
  have hsum_pos : (0 : 𝕜) < star (x (0, 0)) * x (0, 0) + star (x (1, 0)) * x (1, 0) := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (star_mul_self_pos h) (star_mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (star_mul_self_nonneg _) (star_mul_self_pos h)
  exact add_pos_of_nonneg_of_pos (star_mul_self_nonneg _) hsum_pos

private lemma det_errataCounterexampleMatrix (𝕜 : Type*) [RCLike 𝕜] :
    (errataCounterexampleMatrix 𝕜).det = 3 := by
  let e : Fin 2 ≃ Fin 2 × Fin 1 :=
    ⟨fun i ↦ (i, 0), Prod.fst, fun _ ↦ rfl, fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩
  rw [← det_submatrix_equiv_self e (errataCounterexampleMatrix 𝕜), det_fin_two]
  simp [e]
  norm_num

/-- **Counterexample at `m = 1` to the unrestricted `oppenheim_block_posDef` inequality**: taking
the single positive definite block matrix `A 0 = errataCounterexampleMatrix 𝕜` gives `3 < 4`,
reversing the inequality when `m = 1`. -/
theorem counterexample_thm11_m_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    let A : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
      fun _ ↦ errataCounterexampleMatrix 𝕜
    (∀ i, (A i).PosDef) ∧
      (hadamardProd Finset.univ A).det <
        (List.ofFn A).prod.det *
          ∏ μ : Fin (2 - 1),
            ((∑ i : Fin 1,
                (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                  (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                  (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
              ((1 : 𝕜) - 1)) := by
  dsimp only
  let A : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
    fun _ ↦ errataCounterexampleMatrix 𝕜
  refine ⟨fun _ ↦ posDef_errataCounterexampleMatrix 𝕜, ?_⟩
  have hhad : (hadamardProd Finset.univ A).det = 3 := by
    have hEq : hadamardProd Finset.univ A = errataCounterexampleMatrix 𝕜 := by
      ext p q; simp [A]
    rw [hEq, det_errataCounterexampleMatrix]
  have hrhs :
      (List.ofFn A).prod.det *
        ∏ μ : Fin (2 - 1),
          ((∑ i : Fin 1,
              (block (A i) ⟨μ.1 + 1, by omega⟩ ⟨μ.1 + 1, by omega⟩).det *
                (leadingBlockSubmatrix (A i) (μ.1 + 1) (by omega)).det /
                (leadingBlockSubmatrix (A i) (μ.1 + 2) (by omega)).det) -
            ((1 : 𝕜) - 1)) = 4 := by
    rw [det_listProd_ofFn, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Fin.val_zero, zero_add, Fin.sum_univ_one, leadingBlockSubmatrix_full]
    rw [leadingBlockSubmatrix_one_det (A 0) (by omega)]
    change (errataCounterexampleMatrix 𝕜).det *
      ((block (errataCounterexampleMatrix 𝕜) 1 1).det *
        (block (errataCounterexampleMatrix 𝕜) 0 0).det /
        (errataCounterexampleMatrix 𝕜).det - ((1 : 𝕜) - 1)) = 4
    rw [det_errataCounterexampleMatrix, det_fin_one, det_fin_one]
    simp only [block_apply, errataCounterexampleMatrix_apply, ↓reduceIte]
    norm_num
  rw [hhad, hrhs]
  exact_mod_cast (by norm_num : (3 : ℝ) < 4)

/-- **Counterexample at `m = 1` to the unrestricted `oppenheim_schur_block_posSemidef` inequality**:
taking the single positive semidefinite block matrix `A 0 = errataCounterexampleMatrix 𝕜` gives
`3 < 4`, reversing the inequality when `m = 1`. -/
theorem counterexample_thm25_m_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    let A : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
      fun _ ↦ errataCounterexampleMatrix 𝕜
    (∀ i, (A i).PosSemidef) ∧
      (hadamardProd Finset.univ A).det + ((1 : 𝕜) - 1) * ∏ i : Fin 1, (A i).det <
        ∑ i : Fin 1,
          (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin 2, (block (A i) μ μ).det := by
  dsimp only
  let A : Fin 1 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) 𝕜 :=
    fun _ ↦ errataCounterexampleMatrix 𝕜
  refine ⟨fun _ ↦ (posDef_errataCounterexampleMatrix 𝕜).posSemidef, ?_⟩
  have hlhs :
      (hadamardProd Finset.univ A).det + ((1 : 𝕜) - 1) * ∏ i : Fin 1, (A i).det = 3 := by
    have hEq : hadamardProd Finset.univ A = errataCounterexampleMatrix 𝕜 := by
      ext p q; simp [A]
    rw [hEq, det_errataCounterexampleMatrix]
    ring
  have hrhs :
      (∑ i : Fin 1,
          (∏ j ∈ Finset.univ.erase i, (A j).det) * ∏ μ : Fin 2, (block (A i) μ μ).det) = 4 := by
    rw [Fin.sum_univ_one, show (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ by decide,
      Finset.prod_empty, one_mul, Fin.prod_univ_two, det_fin_one, det_fin_one]
    simp [A]
    norm_num
  rw [hlhs, hrhs]
  exact_mod_cast (by norm_num : (3 : ℝ) < 4)

end ErrataCounterexamples

end

end Papers.arxiv_2109_02819
