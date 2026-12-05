module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2107_03847.VolterraGramian

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 2: Volterra Gramian Series Convergence, Counterexample, and Congruence Form

This module formalizes the series-summability results for Theorem 2.2 (``) and the
congruence decomposition of Section 2 Remark (2) in Bo Yu, Ning Dong, and Qiong Tang, *"Existence
of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic Dynamical
Systems"* (`arXiv:2107.03847v1`), strictly inside `Papers.arxiv_2107_03847`:

1. **Theorem 2.2 (``), divergence counterexample, and small-input convergence**:
   - `qbehResidual_tsum_volterraGramian_eq_zero`: whenever `A` is Hurwitz stable and the Volterra
     Gramian series `∑' k, X_k` is summable, its sum `X` satisfies `0 ≤ X` and
     `qbehResidual A G F M (vecMulVec b b) X = 0`.
   - `exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol`: explicit `1 × 1`
     counterexample (`A = -1`, `G = F = 1`, `M = 0`, `b = 3`) where `A` is Hurwitz stable, the
     Volterra Gramian series diverges, and the QBEH has no real solution at all.
   - `summable_volterraGramian_of_small_norm` and
     `qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm`: small-norm sufficiency condition
     guaranteeing absolute summability via a quadratic generating-function majorant.
2. **Section 2 Remark (2) congruence decomposition**: `hadamard_eq_sum_diagonal_mul_diagonal`,
   `hadamard_mul_mul_transpose_eq_sum_congruence`, and `hadamard_conj_eq_sum_congruence`
   expressing `(G * X * Gᵀ) ⊙ (F * X * Fᵀ)` as a finite sum of symmetric matrix congruences.

## Main declarations

- `Papers.arxiv_2107_03847.qbehResidual_tsum_volterraGramian_eq_zero`,
  `Papers.arxiv_2107_03847.exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol`,
  `Papers.arxiv_2107_03847.summable_volterraGramian_of_small_norm`,
  `Papers.arxiv_2107_03847.qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm`.
- `Papers.arxiv_2107_03847.hadamard_eq_sum_diagonal_mul_diagonal`,
  `Papers.arxiv_2107_03847.hadamard_mul_mul_transpose_eq_sum_congruence`,
  `Papers.arxiv_2107_03847.hadamard_conj_eq_sum_congruence`.

## Source correspondence

- Section 2, Theorem 2.2 (``, lines 261–308):
  `qbehResidual_tsum_volterraGramian_eq_zero`,
  `exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol`,
  `summable_volterraGramian_of_small_norm`,
  `qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm`.
- Section 2, Remark (2) (line 312): `hadamard_eq_sum_diagonal_mul_diagonal`,
  `hadamard_mul_mul_transpose_eq_sum_congruence`, `hadamard_conj_eq_sum_congruence`.

## Formalization notes

- In Theorem 2.2 (``, lines 261–270 of `arXiv:2107.03847v1`), the series defining
  $X = \sum_{i=1}^\infty X_i$ is stated for every Hurwitz-stable $A$ without a smallness condition
  on $(G, F, M, b)$; `exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol` exhibits
  a `1 × 1` Hurwitz-stable system whose Volterra Gramian series diverges and whose QBEH has no
  real solution, while `summable_volterraGramian_of_small_norm` supplies a sufficient smallness
  condition.
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix MeasureTheory Topology
open scoped Matrix MatrixOrder

/-! ### 1. Theorem 2.2, Divergence Counterexample, and Small-Input Sufficiency -/

section Theorem22AndConvergence

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma entry_abs_le_trace_of_posSemidef
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (r c : n) :
    ‖P r c‖ ≤ P.trace := by
  classical
  have hdiag : ∀ i : n, P i i ≤ P.trace := fun i ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.single_le_sum (fun j _ ↦ hP.diag_nonneg (i := j)) (Finset.mem_univ i)
  have hquad (v : n → ℝ) : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg v
  have hsingle (a b : n) : Pi.single a (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single b 1) = P a b := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hsymm : P c r = P r c := (isHermitian_iff_isSymm.mp hP.isHermitian).apply r c
  have hplus := hquad (Pi.single r 1 + Pi.single c 1)
  have hminus := hquad (Pi.single r 1 - Pi.single c 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_sub, sub_dotProduct,
    dotProduct_sub, hsingle, hsymm] at hplus hminus
  rw [Real.norm_eq_abs, abs_le]
  have hr := hdiag r
  have hc := hdiag c
  constructor <;> linarith

private lemma norm_le_of_posSemidef_trace {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ‖P‖ ≤ (∑ r : n, ∑ c : n, ‖Matrix.single r c (1 : ℝ)‖) *
      ((Fintype.card n : ℝ) ^ 2 * P.trace) := by
  have hdecomp : P = ∑ r : n, ∑ c : n, P r c • Matrix.single r c (1 : ℝ) := by
    ext r c; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have htr_nonneg : 0 ≤ P.trace := Finset.sum_nonneg fun i _ ↦ hP.diag_nonneg
  calc ‖P‖
      = ‖∑ r : n, ∑ c : n, P r c • Matrix.single r c (1 : ℝ)‖ := by conv_lhs => rw [hdecomp]
    _ ≤ ∑ r : n, ∑ c : n, ‖P r c‖ * ‖Matrix.single r c (1 : ℝ)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [norm_smul])
    _ ≤ ∑ r : n, ∑ c : n, P.trace * ‖Matrix.single r c (1 : ℝ)‖ :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_right (entry_abs_le_trace_of_posSemidef hP r c) (norm_nonneg _)
    _ = (∑ r : n, ∑ c : n, ‖Matrix.single r c (1 : ℝ)‖) * P.trace := by
        simp only [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ r : n, ∑ c : n, ‖Matrix.single r c (1 : ℝ)‖) *
          ((Fintype.card n : ℝ) ^ 2 * P.trace) := by
        refine mul_le_mul_of_nonneg_left ?_
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        by_cases hne : Nonempty n
        · have hcard : (1 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
          exact le_mul_of_one_le_left htr_nonneg (by nlinarith)
        · rw [not_nonempty_iff] at hne; simp [trace]

/-- **Theorem 2.2 (``)**: if `A` is Hurwitz stable and the Volterra Gramian series
`∑' k : ℕ, volterraGramianTerm A G F M b k` is summable, then its sum `X` is positive
semidefinite (`0 ≤ X`) and solves the QBEH `qbehResidual A G F M (vecMulVec b b) X = 0`. -/
theorem qbehResidual_tsum_volterraGramian_eq_zero {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {G F M : Matrix n n ℝ} {b : n → ℝ}
    (hsum : Summable (volterraGramianTerm A G F M b)) :
    0 ≤ (∑' k : ℕ, volterraGramianTerm A G F M b k) ∧
      qbehResidual A G F M (vecMulVec b b) (∑' k : ℕ, volterraGramianTerm A G F M b k) = 0 := by
  let X_seq := volterraGramianTerm A G F M b
  let X := ∑' k : ℕ, X_seq k
  have hnonneg_X : 0 ≤ X := by
    refine loewner_le_of_tendsto hsum.hasSum.tendsto_sum_nat fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]; exact add_nonneg ih (nonneg_volterraGramianTerm A G F M b N)
  refine ⟨hnonneg_X, ?_⟩
  let C_norm : ℝ := ∑ r : n, ∑ c : n, ‖Matrix.single r c (1 : ℝ)‖
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    { toFun := fun P ↦ P.trace
      map_add' := fun P Q ↦ trace_add P Q
      map_smul' := fun c P ↦ trace_smul c P
      cont := by simp only [trace, diag]; fun_prop }
  have hsum_tr : Summable (fun k ↦ (X_seq k).trace) := trCLM.summable hsum
  have hsum_norm : Summable (fun k ↦ ‖X_seq k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((C_norm * (Fintype.card n : ℝ) ^ 2) • ContinuousLinearMap.id ℝ ℝ).summable hsum_tr)
    have h := norm_le_of_posSemidef_trace (posSemidef_volterraGramianTerm A G F M b k)
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linarith [mul_assoc C_norm ((Fintype.card n : ℝ) ^ 2) (X_seq k).trace]
  have hX_shift : X = ∑' k : ℕ, X_seq (k + 1) := by
    rw [show X = ∑' k : ℕ, X_seq k from rfl, hsum.tsum_eq_zero_add]; simp [X_seq]
  have hconj_entry_norm (K : Matrix n n ℝ) (r s : n) :
      Summable (fun k ↦ ‖(K * X_seq (k + 1) * Kᵀ) r s‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((‖K‖ * ‖Kᵀ‖) • ContinuousLinearMap.id ℝ ℝ).summable
        ((summable_nat_add_iff 1).mpr hsum_norm))
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    calc ‖(K * X_seq (k + 1) * Kᵀ) r s‖
        ≤ ‖K * X_seq (k + 1) * Kᵀ‖ := Matrix.norm_apply_le_l2_opNorm _ r s
      _ ≤ ‖K‖ * ‖X_seq (k + 1)‖ * ‖Kᵀ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ = ‖K‖ * ‖Kᵀ‖ * ‖X_seq (k + 1)‖ := by ring
  have hL_sum : A * X + X * Aᵀ =
      -(vecMulVec b b + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)) := by
    have hcle_eq (P : Matrix n n ℝ) :
        (continuousLyapunovCLE hA).toContinuousLinearMap P = continuousLyapunovMap A P := by
      rw [ContinuousLinearEquiv.coe_coe, continuousLyapunovCLE_apply, continuousLyapunovMap_apply]
    have hL_tsum : continuousLyapunovMap A X = ∑' k : ℕ, continuousLyapunovMap A (X_seq k) := by
      simpa only [hcle_eq] using (continuousLyapunovCLE hA).toContinuousLinearMap.map_tsum hsum
    have hL_summable : Summable (fun k ↦ continuousLyapunovMap A (X_seq k)) := by
      have hsumm := (continuousLyapunovCLE hA).summable.mpr hsum
      simpa only [ContinuousLinearEquiv.coe_coe, continuousLyapunovCLE_apply,
        ← continuousLyapunovMap_apply] using hsumm
    rw [← continuousLyapunovMap_apply, hL_tsum, hL_summable.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hL_summable).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hL_summable).tsum_eq_zero_add]
    have h0 : continuousLyapunovMap A (X_seq 0) = 0 := by
      dsimp [X_seq]; rw [volterraGramianTerm_zero, map_zero]
    rw [h0, zero_add, continuousLyapunovMap_volterraGramianTerm_one hA,
      continuousLyapunovMap_volterraGramianTerm_two hA]
    dsimp [X_seq]
    simp_rw [continuousLyapunovMap_volterraGramianTerm_succ_three hA]
    let Q_term : ℕ → Matrix n n ℝ := fun k ↦
      ∑ j : Fin (k + 1), (G * X_seq (j.1 + 1) * Gᵀ) ⊙ (F * X_seq (k + 1 - j.1) * Fᵀ)
    let M_term : ℕ → Matrix n n ℝ := fun k ↦ M * X_seq (k + 2) * Mᵀ
    let conjM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      { toFun := fun P ↦ M * P * Mᵀ
        map_add' := fun P Q ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c P ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    let conjG : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      { toFun := fun P ↦ G * P * Gᵀ
        map_add' := fun P Q ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c P ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    let conjF : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      { toFun := fun P ↦ F * P * Fᵀ
        map_add' := fun P Q ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c P ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
        cont := (continuous_const.mul continuous_id).mul continuous_const }
    let proj (r s : n) : Matrix n n ℝ →L[ℝ] ℝ :=
      { toFun := fun P ↦ P r s
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply s).comp (continuous_apply r) }
    have hM_all_sum : Summable (fun k ↦ conjM (X_seq k)) := conjM.summable hsum
    have hM_all_eq : (∑' k : ℕ, conjM (X_seq k)) = M * X * Mᵀ := (conjM.map_tsum hsum).symm
    have hM_shift_sum : Summable M_term := (summable_nat_add_iff 2).mpr hM_all_sum
    have hM_eq : M * X_seq 1 * Mᵀ + ∑' k : ℕ, M_term k = M * X * Mᵀ := by
      have h1 : (∑' k : ℕ, conjM (X_seq k)) =
          conjM (X_seq 0) + (conjM (X_seq 1) + ∑' k : ℕ, M_term k) := by
        rw [hM_all_sum.tsum_eq_zero_add,
          ((summable_nat_add_iff 1).mpr hM_all_sum).tsum_eq_zero_add]; rfl
      have hM0 : M * X_seq 0 * Mᵀ = 0 := by
        dsimp [X_seq]; rw [volterraGramianTerm_zero, Matrix.mul_zero, Matrix.zero_mul]
      change _ = M * X_seq 0 * Mᵀ + (M * X_seq 1 * Mᵀ + ∑' k : ℕ, M_term k) at h1
      rw [hM0, zero_add] at h1; rw [← h1, hM_all_eq]
    have hQ_entry (r s : n) (k : ℕ) :
        (Q_term k) r s = ∑ j ∈ Finset.range (k + 1),
          (G * X_seq (j + 1) * Gᵀ) r s * (F * X_seq (k - j + 1) * Fᵀ) r s := by
      simp only [Q_term, Matrix.sum_apply, hadamard_apply]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        (G * X_seq (j + 1) * Gᵀ) r s * (F * X_seq (k + 1 - j) * Fᵀ) r s)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k + 1 := Finset.mem_range.mp hj
      have hidx : k - j + 1 = k + 1 - j := by omega
      rw [hidx]
    have hQ_sum : Summable Q_term :=
      Pi.summable.mpr fun r ↦ Pi.summable.mpr fun s ↦
        (hasSum_sum_range_mul_of_summable_norm
          (hconj_entry_norm G r s) (hconj_entry_norm F r s)).summable.congr fun k ↦
          (hQ_entry r s k).symm
    have hQ_eq : (∑' k : ℕ, Q_term k) = (G * X * Gᵀ) ⊙ (F * X * Fᵀ) := by
      have hGX : G * X * Gᵀ = ∑' k : ℕ, conjG (X_seq (k + 1)) := by
        rw [hX_shift]; exact conjG.map_tsum ((summable_nat_add_iff 1).mpr hsum)
      have hFX : F * X * Fᵀ = ∑' k : ℕ, conjF (X_seq (k + 1)) := by
        rw [hX_shift]; exact conjF.map_tsum ((summable_nat_add_iff 1).mpr hsum)
      ext r s
      have hproj_Q := (proj r s).map_tsum hQ_sum
      have hproj_G := (proj r s).map_tsum
        (conjG.summable ((summable_nat_add_iff 1).mpr hsum))
      have hproj_F := (proj r s).map_tsum
        (conjF.summable ((summable_nat_add_iff 1).mpr hsum))
      have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        (hconj_entry_norm G r s) (hconj_entry_norm F r s)
      change proj r s (∑' k : ℕ, Q_term k) =
        proj r s (G * X * Gᵀ) * proj r s (F * X * Fᵀ)
      rw [hproj_Q, hGX, hFX, hproj_G, hproj_F]
      change (∑' k : ℕ, (Q_term k) r s) =
        (∑' k : ℕ, (G * X_seq (k + 1) * Gᵀ) r s) * (∑' k : ℕ, (F * X_seq (k + 1) * Fᵀ) r s)
      rw [hcauchy]; exact tsum_congr (hQ_entry r s)
    have htsum_neg : (∑' k : ℕ, -(Q_term k + M_term k)) =
        -((∑' k : ℕ, Q_term k) + ∑' k : ℕ, M_term k) := by
      rw [tsum_neg, hQ_sum.tsum_add hM_shift_sum]
    change -vecMulVec b b + (-(M * X_seq 1 * Mᵀ) + ∑' k : ℕ, -(Q_term k + M_term k)) = _
    rw [htsum_neg, hQ_eq]
    calc -vecMulVec b b + (-(M * X_seq 1 * Mᵀ) +
          -((G * X * Gᵀ) ⊙ (F * X * Fᵀ) + ∑' k : ℕ, M_term k))
        = -(vecMulVec b b + (M * X_seq 1 * Mᵀ + ∑' k : ℕ, M_term k) +
            (G * X * Gᵀ) ⊙ (F * X * Fᵀ)) := by abel
      _ = -(vecMulVec b b + M * X * Mᵀ + (G * X * Gᵀ) ⊙ (F * X * Fᵀ)) := by rw [hM_eq]
  rw [qbehResidual_def, hL_sum]; abel

/-- Explicit `1 × 1` counterexample to the unguarded statement of Theorem 2.2 (``):
for `A = -1`, `G = 1`, `F = 1`, `M = 0`, and `b = fun _ ↦ 3` (`D = 9`), `A` is Hurwitz stable,
the Volterra Gramian series `volterraGramianTerm A G F M b` is not summable, and the QBEH
`x^2 - 2x + 9 = 0` has no real solution at all. -/
theorem exists_hurwitzStable_not_summable_volterraGramian_and_no_qbeh_sol :
    ∃ (A G F M : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ),
      A.IsHurwitzStable ∧
      ¬ Summable (volterraGramianTerm A G F M b) ∧
      ∀ X : Matrix (Fin 1) (Fin 1) ℝ, qbehResidual A G F M (vecMulVec b b) X ≠ 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := -1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let F : Matrix (Fin 1) (Fin 1) ℝ := 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := fun _ ↦ 3
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_iff]
    intro z hz
    have hchar : A.charpoly = Polynomial.X + 1 := by simp [A, Matrix.charpoly, Matrix.charmatrix]
    rw [hchar, map_add, Polynomial.aeval_X, map_one] at hz
    rw [eq_neg_of_add_eq_zero_left hz]; norm_num
  have hno_sol : ∀ X : Matrix (Fin 1) (Fin 1) ℝ,
      qbehResidual A G F M (vecMulVec b b) X ≠ 0 := by
    intro X hX
    have h00 := congr_fun₂ hX 0 0
    simp only [qbehResidual_def, A, G, F, M, b, Matrix.add_apply, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_apply,
      transpose_neg, transpose_one, transpose_zero, hadamard_apply, vecMulVec_apply,
      Matrix.zero_apply] at h00
    nlinarith [sq_nonneg (X 0 0 - 1)]
  refine ⟨A, G, F, M, b, hA, fun hsum ↦ ?_, hno_sol⟩
  exact hno_sol _ (qbehResidual_tsum_volterraGramian_eq_zero hA hsum).2

private def majorantSeq (cQ cM a1 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a1
  | 2 => cM * a1
  | k + 3 =>
    cQ * (∑ j : Fin (k + 1), majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (k + 1 - j.1)) +
      cM * majorantSeq cQ cM a1 (k + 2)
termination_by k => k
decreasing_by all_goals omega

private lemma majorantSeq_nonneg {cQ cM a1 : ℝ} (hcQ : 0 ≤ cQ) (hcM : 0 ≤ cM) (ha1 : 0 ≤ a1) :
    ∀ k : ℕ, 0 ≤ majorantSeq cQ cM a1 k
  | 0 => by rw [majorantSeq]
  | 1 => by rw [majorantSeq]; exact ha1
  | 2 => by rw [majorantSeq]; exact mul_nonneg hcM ha1
  | k + 3 => by
    rw [majorantSeq]
    refine add_nonneg (mul_nonneg hcQ (Finset.sum_nonneg fun j _ ↦ ?_))
      (mul_nonneg hcM (majorantSeq_nonneg hcQ hcM ha1 (k + 2)))
    exact mul_nonneg (majorantSeq_nonneg hcQ hcM ha1 (j.1 + 1))
      (majorantSeq_nonneg hcQ hcM ha1 (k + 1 - j.1))
termination_by k => k
decreasing_by all_goals omega

private lemma majorantSeq_sum_range_le {cQ cM a1 : ℝ} (hcQ : 0 ≤ cQ) (hcM : 0 ≤ cM)
    (hcM_lt : cM < 1) (ha1 : 0 ≤ a1) (hdisc : 4 * cQ * a1 ≤ (1 - cM) ^ 2) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), majorantSeq cQ cM a1 k ≤ r := by
  let s : ℝ := 1 - cM
  have hs : 0 < s := sub_pos.mpr hcM_lt
  let r : ℝ := if cQ = 0 then a1 / s else (s - Real.sqrt (s ^ 2 - 4 * cQ * a1)) / (2 * cQ)
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    split_ifs with hcQ0
    · exact div_nonneg ha1 hs.le
    · have hcQ_pos : 0 < cQ := lt_of_le_of_ne hcQ (Ne.symm hcQ0)
      have hsq : Real.sqrt (s ^ 2 - 4 * cQ * a1) ≤ s := by
        rw [Real.sqrt_le_iff]; exact ⟨hs.le, by nlinarith⟩
      exact div_nonneg (sub_nonneg.mpr hsq) (by positivity)
  have hr_fix : cQ * r ^ 2 + cM * r + a1 = r := by
    dsimp only [r]
    split_ifs with hcQ0
    · simp only [hcQ0, zero_mul, zero_add]
      have hs_ne : s ≠ 0 := hs.ne'
      dsimp only [s]; field_simp [hs_ne]; ring
    · have hcQ_pos : 0 < cQ := lt_of_le_of_ne hcQ (Ne.symm hcQ0)
      have hsqrt_sq : Real.sqrt (s ^ 2 - 4 * cQ * a1) ^ 2 = s ^ 2 - 4 * cQ * a1 :=
        Real.sq_sqrt (sub_nonneg.mpr hdisc)
      have h2cQ : 2 * cQ ≠ 0 := by positivity
      have hs_eq : cM = 1 - s := by dsimp [s]; ring
      have h4 : s ^ 2 - cQ * 4 * a1 = s ^ 2 - 4 * cQ * a1 := by ring
      rw [hs_eq]; field_simp [h2cQ]; rw [h4]; linear_combination hsqrt_sq
  refine ⟨r, hr_nonneg, fun K ↦ ?_⟩
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    match K with
    | 0 => simp [majorantSeq, hr_nonneg]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [majorantSeq, zero_add]; nlinarith [sq_nonneg r]
    | 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [majorantSeq, zero_add]
      have ha1_le : a1 ≤ r := by nlinarith [sq_nonneg r]
      nlinarith [sq_nonneg r]
    | m + 3 =>
      let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range (N + 1), majorantSeq cQ cM a1 k
      have hS_all : ∀ N : ℕ, S (N + 2) =
          a1 + cM * S (N + 1) +
            cQ * ∑ i ∈ Finset.range N,
              ∑ j : Fin (i + 1),
                majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1) := by
        have hstep : ∀ N : ℕ, S (N + 1) = S N + majorantSeq cQ cM a1 (N + 1) := fun N ↦
          Finset.sum_range_succ _ (N + 1)
        intro N
        induction N with
        | zero => simp [S, Finset.sum_range_succ, majorantSeq]
        | succ N ihN =>
          change S ((N + 2) + 1) = a1 + cM * S ((N + 1) + 1) +
            cQ * ∑ i ∈ Finset.range (N + 1),
              ∑ j : Fin (i + 1),
                majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1)
          have hmaj : majorantSeq cQ cM a1 ((N + 2) + 1) =
              cQ * (∑ j : Fin (N + 1),
                majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (N + 1 - j.1)) +
              cM * majorantSeq cQ cM a1 (N + 2) := by
            rw [show (N + 2) + 1 = N + 3 by omega, majorantSeq]
          calc S ((N + 2) + 1)
              = S (N + 2) + majorantSeq cQ cM a1 ((N + 2) + 1) := hstep (N + 2)
            _ = (a1 + cM * S (N + 1) +
                  cQ * ∑ i ∈ Finset.range N,
                    ∑ j : Fin (i + 1),
                      majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1)) +
                (cQ * (∑ j : Fin (N + 1),
                  majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (N + 1 - j.1)) +
                cM * majorantSeq cQ cM a1 (N + 2)) := by rw [ihN, hmaj]
            _ = a1 + cM * (S (N + 1) + majorantSeq cQ cM a1 (N + 2)) +
                  cQ * ((∑ i ∈ Finset.range N,
                    ∑ j : Fin (i + 1),
                      majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1)) +
                    ∑ j : Fin (N + 1),
                      majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (N + 1 - j.1)) := by
                ring
            _ = a1 + cM * S ((N + 1) + 1) +
                  cQ * ∑ i ∈ Finset.range (N + 1),
                    ∑ j : Fin (i + 1),
                      majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1) := by
                rw [← hstep (N + 1), ← Finset.sum_range_succ _ N]
      have hS_split := hS_all (m + 1)
      have hSm2 : S (m + 2) ≤ r := ih (m + 2) (by omega)
      have hSm1 : S (m + 1) ≤ r := ih (m + 1) (by omega)
      have hSm1_nonneg : 0 ≤ S (m + 1) :=
        Finset.sum_nonneg fun k _ ↦ majorantSeq_nonneg hcQ hcM ha1 k
      have hquad_le :
          (∑ i ∈ Finset.range (m + 1),
            ∑ j : Fin (i + 1),
              majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1)) ≤
            (S (m + 1)) ^ 2 := by
        let f : ℕ × ℕ → ℝ := fun pq ↦ majorantSeq cQ cM a1 pq.1 * majorantSeq cQ cM a1 pq.2
        have hf_nonneg : ∀ pq : ℕ × ℕ, 0 ≤ f pq := fun pq ↦
          mul_nonneg (majorantSeq_nonneg hcQ hcM ha1 pq.1) (majorantSeq_nonneg hcQ hcM ha1 pq.2)
        let idxSet : Finset (Σ i : Fin (m + 1), Fin (i.1 + 1)) := Finset.univ
        let embed : (Σ i : Fin (m + 1), Fin (i.1 + 1)) → ℕ × ℕ :=
          fun p ↦ (p.2.1 + 1, p.1.1 + 1 - p.2.1)
        have hinj : Set.InjOn embed ↑idxSet := by
          rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          simp only [embed, Prod.mk.injEq] at heq
          obtain ⟨rfl, hj⟩ : i₁ = i₂ ∧ j₁.1 = j₂.1 := ⟨Fin.ext (by omega), by omega⟩
          congr 1; exact Fin.ext hj
        have hsub : idxSet.image embed ⊆ Finset.range (m + 2) ×ˢ Finset.range (m + 2) := by
          intro pq hpq; rcases Finset.mem_image.mp hpq with ⟨⟨i, j⟩, _, rfl⟩
          simp only [embed, Finset.mem_product, Finset.mem_range]; exact ⟨by omega, by omega⟩
        have hsum_eq :
            (∑ i ∈ Finset.range (m + 1),
              ∑ j : Fin (i + 1),
                majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (i + 1 - j.1)) =
              ∑ pq ∈ idxSet.image embed, f pq := by
          rw [Finset.sum_image hinj, ← Fin.sum_univ_eq_sum_range, Finset.sum_sigma']; rfl
        rw [hsum_eq]
        calc ∑ pq ∈ idxSet.image embed, f pq
            ≤ ∑ pq ∈ Finset.range (m + 2) ×ˢ Finset.range (m + 2), f pq :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ ↦ hf_nonneg pq
          _ = (S (m + 1)) ^ 2 := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      have hSq_le : (S (m + 1)) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hSm1_nonneg hSm1 2
      change S (m + 3) ≤ r
      rw [hS_split]; nlinarith

/-- **Small-input summability of the Volterra Gramian series**: under Hurwitz stability of `A`,
if `C_L * ‖M‖ ^ 2 < 1` and `4 * C_L * ‖G‖ ^ 2 * ‖F‖ ^ 2 * ‖X₁‖ ≤ (1 - C_L * ‖M‖ ^ 2) ^ 2`
(where `C_L = ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖` in the `ℓ²`
operator norm), then `volterraGramianTerm A G F M b` is summable. -/
theorem summable_volterraGramian_of_small_norm {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (G F M : Matrix n n ℝ) (b : n → ℝ)
    (hM_small : ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
      ‖M‖ ^ 2 < 1)
    (hquad_small :
      4 * ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
        ‖G‖ ^ 2 * ‖F‖ ^ 2 * ‖volterraGramianTerm A G F M b 1‖ ≤
        (1 - ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
          ‖M‖ ^ 2) ^ 2) :
    Summable (volterraGramianTerm A G F M b) := by
  let C_L : ℝ := ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖
  let cM : ℝ := C_L * ‖M‖ ^ 2
  let cQ : ℝ := C_L * ‖G‖ ^ 2 * ‖F‖ ^ 2
  let a1 : ℝ := ‖volterraGramianTerm A G F M b 1‖
  have hCL_nonneg : 0 ≤ C_L := norm_nonneg _
  have hcM_nonneg : 0 ≤ cM := mul_nonneg hCL_nonneg (sq_nonneg _)
  have hcQ_nonneg : 0 ≤ cQ := mul_nonneg (mul_nonneg hCL_nonneg (sq_nonneg _)) (sq_nonneg _)
  have ha1_nonneg : 0 ≤ a1 := norm_nonneg _
  have hlyap_bound (Q : Matrix n n ℝ) : ‖infiniteLyapunovIntegral A Q‖ ≤ C_L * ‖Q‖ := by
    have heq : infiniteLyapunovIntegral A Q = -(continuousLyapunovCLE hA).symm Q := by
      rw [continuousLyapunovCLE_symm_apply, neg_neg]
    change ‖infiniteLyapunovIntegral A Q‖ ≤
      ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ * ‖Q‖
    rw [heq, norm_neg]
    exact ((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ).le_opNorm Q
  have hconj_bound (K X : Matrix n n ℝ) : ‖K * X * Kᵀ‖ ≤ ‖K‖ ^ 2 * ‖X‖ := by
    have hKT : ‖Kᵀ‖ = ‖K‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose K
    calc ‖K * X * Kᵀ‖ ≤ ‖K * X‖ * ‖Kᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖K‖ * ‖X‖) * ‖Kᵀ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖K‖ ^ 2 * ‖X‖ := by rw [hKT]; ring
  have hdom : ∀ k : ℕ, ‖volterraGramianTerm A G F M b k‖ ≤ majorantSeq cQ cM a1 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp [majorantSeq]
      | 1 => simp [majorantSeq, a1]
      | 2 =>
        rw [volterraGramianTerm_two hA, majorantSeq]
        calc ‖infiniteLyapunovIntegral A (M * volterraGramianTerm A G F M b 1 * Mᵀ)‖
            ≤ C_L * (‖M‖ ^ 2 * ‖volterraGramianTerm A G F M b 1‖) :=
              (hlyap_bound _).trans <| mul_le_mul_of_nonneg_left (hconj_bound M _) hCL_nonneg
          _ = cM * a1 := by dsimp [cM, a1]; ring
      | k + 3 =>
        rw [volterraGramianTerm_succ_three hA, majorantSeq]
        have hG2 : 0 ≤ ‖G‖ ^ 2 := by rw [sq]; exact mul_self_nonneg _
        have hF2 : 0 ≤ ‖F‖ ^ 2 := by rw [sq]; exact mul_self_nonneg _
        have hsum_bound :
            ‖∑ j : Fin (k + 1),
              (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
                (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)‖ ≤
              ‖G‖ ^ 2 * ‖F‖ ^ 2 *
                ∑ j : Fin (k + 1),
                  majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (k + 1 - j.1) := by
          calc ‖∑ j : Fin (k + 1),
                (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
                  (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)‖
              ≤ ∑ j : Fin (k + 1),
                  (‖G‖ ^ 2 * majorantSeq cQ cM a1 (j.1 + 1)) *
                    (‖F‖ ^ 2 * majorantSeq cQ cM a1 (k + 1 - j.1)) :=
                (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
                  have hpos1 : 0 ≤ ‖G‖ ^ 2 * majorantSeq cQ cM a1 (j.1 + 1) :=
                    mul_nonneg (sq_nonneg _)
                      (majorantSeq_nonneg hcQ_nonneg hcM_nonneg ha1_nonneg _)
                  exact (Matrix.l2_opNorm_hadamard_le _ _).trans <|
                    mul_le_mul ((hconj_bound G _).trans <|
                        mul_le_mul_of_nonneg_left (ih (j.1 + 1) (by omega)) hG2)
                      ((hconj_bound F _).trans <|
                        mul_le_mul_of_nonneg_left (ih (k + 1 - j.1) (by omega)) hF2)
                      (norm_nonneg _) hpos1
            _ = ‖G‖ ^ 2 * ‖F‖ ^ 2 *
                  ∑ j : Fin (k + 1),
                    majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (k + 1 - j.1) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        calc ‖infiniteLyapunovIntegral A
              ((∑ j : Fin (k + 1),
                  (G * volterraGramianTerm A G F M b (j.1 + 1) * Gᵀ) ⊙
                    (F * volterraGramianTerm A G F M b (k + 1 - j.1) * Fᵀ)) +
                M * volterraGramianTerm A G F M b (k + 2) * Mᵀ)‖
            ≤ C_L * ((‖G‖ ^ 2 * ‖F‖ ^ 2 *
                  ∑ j : Fin (k + 1),
                    majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (k + 1 - j.1)) +
                ‖M‖ ^ 2 * majorantSeq cQ cM a1 (k + 2)) :=
              (hlyap_bound _).trans <| mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans <| add_le_add hsum_bound <|
                  (hconj_bound M _).trans <|
                    mul_le_mul_of_nonneg_left (ih (k + 2) (by omega)) (sq_nonneg _)) hCL_nonneg
          _ = cQ * (∑ j : Fin (k + 1),
                  majorantSeq cQ cM a1 (j.1 + 1) * majorantSeq cQ cM a1 (k + 1 - j.1)) +
                cM * majorantSeq cQ cM a1 (k + 2) := by
              dsimp [cQ, cM]; ring
  obtain ⟨r, _, hr_sum⟩ := majorantSeq_sum_range_le hcQ_nonneg hcM_nonneg hM_small ha1_nonneg
    (by simpa [cQ, cM, a1, mul_assoc] using hquad_small)
  have hmaj_sum : Summable (majorantSeq cQ cM a1) :=
    summable_of_sum_range_le (majorantSeq_nonneg hcQ_nonneg hcM_nonneg ha1_nonneg) fun N ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
        fun k _ _ ↦ majorantSeq_nonneg hcQ_nonneg hcM_nonneg ha1_nonneg k).trans (hr_sum N)
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmaj_sum).of_norm

/-- Unconditional small-input existence and Volterra-series representation of a positive
semidefinite QBEH solution: under the small-norm condition of
`summable_volterraGramian_of_small_norm`, `X = ∑' k : ℕ, volterraGramianTerm A G F M b k` satisfies
`0 ≤ X` and `qbehResidual A G F M (vecMulVec b b) X = 0`. -/
theorem qbehResidual_tsum_volterraGramian_eq_zero_of_small_norm {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (G F M : Matrix n n ℝ) (b : n → ℝ)
    (hM_small : ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
      ‖M‖ ^ 2 < 1)
    (hquad_small :
      4 * ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
        ‖G‖ ^ 2 * ‖F‖ ^ 2 * ‖volterraGramianTerm A G F M b 1‖ ≤
        (1 - ‖((continuousLyapunovCLE hA).symm : Matrix n n ℝ →L[ℝ] Matrix n n ℝ)‖ *
          ‖M‖ ^ 2) ^ 2) :
    0 ≤ (∑' k : ℕ, volterraGramianTerm A G F M b k) ∧
      qbehResidual A G F M (vecMulVec b b) (∑' k : ℕ, volterraGramianTerm A G F M b k) = 0 :=
  qbehResidual_tsum_volterraGramian_eq_zero hA
    (summable_volterraGramian_of_small_norm hA G F M b hM_small hquad_small)

end Theorem22AndConvergence

/-! ### 2. Section 2 Remark (2): Hadamard-to-Congruence Decomposition -/

section Remark2Congruence

/-- **Section 2 Remark (2) (diagonal rank-one decomposition)**: over any commutative semiring `R`,
the Hadamard product `U ⊙ V` decomposes into a finite sum of two-sided diagonal products indexed by
the columns of `U`. -/
theorem hadamard_eq_sum_diagonal_mul_diagonal {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (U V : Matrix m n R) :
    U ⊙ V = ∑ j : n, diagonal (fun i ↦ U i j) * V * diagonal (Pi.single j (1 : R)) := by
  ext r s
  simp [Matrix.sum_apply, Pi.single_apply]

/-- Rank-one Hadamard congruence identity over a commutative semiring:
`((u ⊗ u) ⊙ (F * X * Fᵀ)) = (diagonal u * F) * X * (diagonal u * F)ᵀ`. -/
private lemma vecMulVec_hadamard_conj_eq_congruence {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] (u : m → R) (F : Matrix m n R) (X : Matrix n n R) :
    vecMulVec u u ⊙ (F * X * Fᵀ) = (diagonal u * F) * X * (diagonal u * F)ᵀ := by
  ext r s
  simp only [hadamard_apply, vecMulVec_apply, Matrix.mul_apply, diagonal_apply, transpose_apply,
    ite_mul, zero_mul, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_hadamard_left {R m n ι : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (U : ι → Matrix m n R) (V : Matrix m n R) :
    (∑ k ∈ s, U k) ⊙ V = ∑ k ∈ s, (U k ⊙ V) := by
  ext r c; simp [Matrix.sum_apply, Finset.sum_mul]

/-- Factored algebraic congruence decomposition for `(G * (R * Rᵀ) * Gᵀ) ⊙ (F * X * Fᵀ)` over any
commutative semiring `R`. -/
theorem hadamard_mul_mul_transpose_eq_sum_congruence {R m n p : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype p]
    (G F : Matrix m n R) (R_fac : Matrix n p R) (X : Matrix n n R) :
    (G * (R_fac * R_facᵀ) * Gᵀ) ⊙ (F * X * Fᵀ) =
      ∑ k : p,
        (diagonal (fun i ↦ (G * R_fac) i k) * F) * X *
          (diagonal (fun i ↦ (G * R_fac) i k) * F)ᵀ := by
  have houter : G * (R_fac * R_facᵀ) * Gᵀ =
      ∑ k : p, vecMulVec (fun i ↦ (G * R_fac) i k) (fun i ↦ (G * R_fac) i k) := by
    ext r s
    simp only [Matrix.mul_apply, transpose_apply, Matrix.sum_apply, vecMulVec_apply]
    calc (∑ j : n, (∑ i : n, G r i * ∑ k : p, R_fac i k * R_fac j k) * G s j)
        = ∑ j : n, ∑ i : n, ∑ k : p, G r i * (R_fac i k * R_fac j k) * G s j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc (G r i * ∑ k : p, R_fac i k * R_fac j k) * G s j
              = (∑ k : p, G r i * (R_fac i k * R_fac j k)) * G s j := by rw [Finset.mul_sum]
            _ = ∑ k : p, G r i * (R_fac i k * R_fac j k) * G s j := Finset.sum_mul _ _ _
      _ = ∑ j : n, ∑ k : p, ∑ i : n, G r i * (R_fac i k * R_fac j k) * G s j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ k : p, ∑ j : n, ∑ i : n, G r i * (R_fac i k * R_fac j k) * G s j :=
          Finset.sum_comm
      _ = ∑ k : p, (∑ i : n, G r i * R_fac i k) * ∑ j : n, G s j * R_fac j k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc (∑ j : n, G r i * (R_fac i k * R_fac j k) * G s j)
              = ∑ j : n, (G r i * R_fac i k) * (G s j * R_fac j k) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (G r i * R_fac i k) * ∑ j : n, G s j * R_fac j k :=
                (Finset.mul_sum _ _ _).symm
  rw [houter, sum_hadamard_left]
  exact Finset.sum_congr rfl fun k _ ↦
    vecMulVec_hadamard_conj_eq_congruence (fun i ↦ (G * R_fac) i k) F X

/-- **Section 2 Remark (2) (symmetric congruence decomposition)**: for any positive semidefinite
matrix `0 ≤ X` over `ℝ`, the quadratic Hadamard term `(G * X * Gᵀ) ⊙ (F * X * Fᵀ)` decomposes as
a finite sum of symmetric matrix congruences `∑ k : n, K_k * X * K_kᵀ` with
`K_k = diagonal (fun i ↦ (G * CFC.sqrt X) i k) * F`, rewriting the QBEH `\eqref{qbe}` as a
generalized stochastic Riccati equation. -/
theorem hadamard_conj_eq_sum_congruence {n : Type*} [Fintype n] [DecidableEq n]
    (G F : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : 0 ≤ X) :
    (G * X * Gᵀ) ⊙ (F * X * Fᵀ) =
      ∑ k : n,
        (diagonal (fun i ↦ (G * CFC.sqrt X) i k) * F) * X *
          (diagonal (fun i ↦ (G * CFC.sqrt X) i k) * F)ᵀ := by
  have hsqrt_symm : (CFC.sqrt X).IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian
  have hX_fac : X = CFC.sqrt X * (CFC.sqrt X)ᵀ := by
    rw [hsqrt_symm.eq]
    exact (CFC.sqrt_mul_sqrt_self X hX).symm
  conv_lhs => arg 1; rw [hX_fac]
  exact hadamard_mul_mul_transpose_eq_sum_congruence G F (CFC.sqrt X) X

end Remark2Congruence

end Papers.arxiv_2107_03847
