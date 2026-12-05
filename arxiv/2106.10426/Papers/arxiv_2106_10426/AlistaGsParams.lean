module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.Coherence
public import Papers.arxiv_2106_10426.Networks

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ALISTA-GS Parameters, Error Supremum, and Contraction Rate

Formalizes Definition 3 (`def:good2`), the dataset mixed `\ell_{2,1}` error supremum, existence
of good ALISTA-GS thresholds, the per-layer contraction factor and decay rate `alistaRate`,
Remark 3 (optimal step size `\gamma = 1`), and the algebraic Erratum 2 boundary refutation from
Section IV-D and Appendix C of Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.rowVec_transpose_mul_mul`,
  `Papers.arxiv_2106_10426.rowVec_alistaGSIter_noiseless_pre`.
- `Papers.arxiv_2106_10426.supAlistaGsL21Err`,
  `Papers.arxiv_2106_10426.bddAbove_alistaGsL21Err_image`,
  `Papers.arxiv_2106_10426.AlistaGsGoodParameters`,
  `Papers.arxiv_2106_10426.goodAlistaGsTheta`,
  `Papers.arxiv_2106_10426.exists_alistaGsGoodParameters`.
- `Papers.arxiv_2106_10426.alistaContraction`,
  `Papers.arxiv_2106_10426.alistaRate`,
  `Papers.arxiv_2106_10426.alistaContraction_lt_one`,
  `Papers.arxiv_2106_10426.alistaRate_pos`,
  `Papers.arxiv_2106_10426.remark3_optimal_step_size`,
  `Papers.arxiv_2106_10426.erratum2_alistaRate_zero_at_boundary`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Section IV-D, Definition 3 (`\label{def:good2}`, lines 884–892) and Eq. `\eqref{g3}`:
  `supAlistaGsL21Err`, `AlistaGsGoodParameters`, `goodAlistaGsTheta`,
  `exists_alistaGsGoodParameters`.
- Section IV-D, Remark 3 (lines 914–916): `remark3_optimal_step_size`.
- Appendix C (lines 1420–1515): `alistaContraction`, `alistaRate`, `alistaContraction_lt_one`,
  `alistaRate_pos`.

## Formalization Notes

- **Erratum 2 (algebraic rate identity at `s = (1 + 1 / \tilde{\mu}) / 2`)**: Theorem 3
  (`LISTA.tex`, line 898) states `s \le (1 + 1 / \tilde{\mu}) / 2` and asserts `c^\tau > 0`,
  whereas Appendix C (line 1504) requires `s < (1 + 1 / \tilde{\mu}) / 2`; at equality,
  `erratum2_alistaRate_zero_at_boundary` proves `alistaRate μ s γ = 0` identically on `(0, 1)`.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section RowLinearAlgebraHelpers

/-- Row-wise expansion of `Wᵀ * (S * D)` in terms of column inner products
`⟪W[:, i], S[:, j]⟫` and rows of `D`. -/
theorem rowVec_transpose_mul_mul {p q r : Type*} [Fintype p] [Fintype q]
    (W S : Matrix p q ℝ) (D : Matrix q r ℝ) (i : q) :
    (Wᵀ * (S * D)).rowVec i =
      ∑ j : q, ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • D.rowVec j := by
  have hsum (s : Finset q) (g : q → EuclideanSpace ℝ r) (col : r) :
      (∑ j ∈ s, g j) col = ∑ j ∈ s, g j col :=
    Finset.cons_induction rfl (fun _ _ _ ih ↦ by
      rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg₂ (· + ·) rfl ih) s
  ext col
  rw [hsum]
  simp only [← rowVec_smul, PaperLib.Matrix.rowVec_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.colEuclidean_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ell _ ↦ by ring

/-- Pre-thresholding row expansion of a noiseless ALISTA-GS step. -/
theorem rowVec_alistaGSIter_noiseless_pre {p q r : Type*} [Fintype p] [Fintype q]
    (S W : Matrix p q ℝ) (gamma : ℝ) (Xk Xnat : Matrix q r ℝ) (i : q) :
    (Xk + gamma • (Wᵀ * (S * Xnat - S * Xk))).rowVec i =
      Xk.rowVec i -
        gamma • ∑ j : q,
          ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j := by
  have hdiff : S * Xnat - S * Xk = -(S * (Xk - Xnat)) := by rw [Matrix.mul_sub, neg_sub]
  rw [hdiff, Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, rowVec_sub, rowVec_smul,
    rowVec_transpose_mul_mul]

end RowLinearAlgebraHelpers

section AlistaGsGoodParameters

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- Dataset supremum `sup_{(X♮, Z) ∈ X(β, s, 0)} (X^k - X♮).rowL2L1Norm` appearing in
Definition 3 (`def:good2`) and Theorem 3 (`thm:convergence2`). -/
noncomputable def supAlistaGsL21Err (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    (β : ℝ) (s k : ℕ) : ℝ :=
  sSup ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
      (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
    signalNoiseClass β s 0)

/-- Definitional formula for `supAlistaGsL21Err`. -/
lemma supAlistaGsL21Err_def (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ) (β : ℝ) (s k : ℕ) :
    supAlistaGsL21Err (r := r) S W theta gamma β s k =
      sSup ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
          (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
        signalNoiseClass β s 0) := by rfl

/-- Uniform upper bound showing that the layer-`k` error image over `signalNoiseClass β s 0` is
bounded above for every `k : ℕ`. -/
theorem bddAbove_alistaGsL21Err_image (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (s k : ℕ) :
    BddAbove ((fun pair : Matrix q r ℝ × Matrix p r ℝ ↦
        (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm) ''
      signalNoiseClass β s 0) := by
  suffices h : ∃ C : ℝ, 0 ≤ C ∧
      ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s 0,
        (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm ≤ C by
    obtain ⟨C, _, hC⟩ := h
    exact ⟨C, by rintro _ ⟨pair, hmem, rfl⟩; exact hC pair hmem⟩
  induction k with
  | zero =>
    refine ⟨(s : ℝ) * β, mul_nonneg (Nat.cast_nonneg s) hβ, fun pair hmem ↦ ?_⟩
    rw [alistaGSIter_zero, zero_sub, Matrix.rowL2L1Norm_neg]
    exact rowL2L1Norm_le_of_mem_signalNoiseClass hβ hmem
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    let M : ℝ := ∑ i : q, ∑ j : q, |⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    let C' : ℝ :=
      (Fintype.card q : ℝ) * |theta k| + (1 + |gamma k| * (Fintype.card q : ℝ) * M) * C
    refine ⟨C', by positivity, fun ⟨Xnat, Z⟩ hmem ↦ ?_⟩
    have hZ0 : Z = 0 := norm_le_zero_iff.mp ((mem_signalNoiseClass_iff.mp hmem).2.2)
    have hY : S * Xnat + Z = S * Xnat := by simp [hZ0]
    set Xk := alistaGSIter S W theta gamma (S * Xnat) 0 k
    set Uk := Xk + (gamma k) • (Wᵀ * (S * Xnat - S * Xk))
    have hstep : alistaGSIter S W theta gamma (S * Xnat + Z) 0 (k + 1) = msto (theta k) Uk := by
      rw [hY, alistaGSIter_succ]
    rw [hstep, Matrix.rowL2L1Norm_def]
    have hrow_le (i : q) :
        (msto (theta k) Uk - Xnat).rowL2Norm i ≤
          |theta k| + (Xk - Xnat).rowL2Norm i + |gamma k| * M * (Xk - Xnat).rowL2L1Norm := by
      have htri : (msto (theta k) Uk - Xnat).rowL2Norm i ≤
          ‖(msto (theta k) Uk).rowVec i - Uk.rowVec i‖ + ‖Uk.rowVec i - Xnat.rowVec i‖ := by
        rw [rowL2Norm_eq_norm_rowVec, rowVec_sub]
        simpa using norm_sub_le_norm_sub_add_norm_sub ((msto (theta k) Uk).rowVec i)
          (Uk.rowVec i) (Xnat.rowVec i)
      have h1 : ‖(msto (theta k) Uk).rowVec i - Uk.rowVec i‖ ≤ |theta k| :=
        norm_rowVec_msto_sub_le (theta k) Uk i
      have hUk_sub : Uk.rowVec i - Xnat.rowVec i =
          (Xk - Xnat).rowVec i - (gamma k) • ∑ j : q,
            ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j := by
        rw [rowVec_alistaGSIter_noiseless_pre, rowVec_sub]; abel
      have hsum_le :
          ‖∑ j : q, ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ •
              (Xk - Xnat).rowVec j‖ ≤
            M * (Xk - Xnat).rowL2L1Norm := by
        refine (norm_sum_le _ _).trans ?_
        calc
          ∑ j : q, ‖⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ •
                (Xk - Xnat).rowVec j‖
              = ∑ j : q, |⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ| *
                  (Xk - Xnat).rowL2Norm j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, ← rowL2Norm_eq_norm_rowVec]
          _ ≤ ∑ j : q, M * (Xk - Xnat).rowL2Norm j := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right ?_ (Matrix.rowL2Norm_nonneg _ _)
            have hinner :
                ∑ j' : q, |⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j'⟫_ℝ| ≤ M :=
              Finset.single_le_sum (f := fun i' ↦
                ∑ j' : q, |⟪Matrix.colEuclidean W i', Matrix.colEuclidean S j'⟫_ℝ|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans hinner
          _ = M * (Xk - Xnat).rowL2L1Norm := by rw [← Finset.mul_sum, Matrix.rowL2L1Norm_def]
      have h2 : ‖Uk.rowVec i - Xnat.rowVec i‖ ≤
          (Xk - Xnat).rowL2Norm i + |gamma k| * M * (Xk - Xnat).rowL2L1Norm := by
        rw [hUk_sub]
        have h3 := norm_sub_le ((Xk - Xnat).rowVec i)
          ((gamma k) • ∑ j : q,
            ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j)
        rw [← rowL2Norm_eq_norm_rowVec, norm_smul, Real.norm_eq_abs] at h3
        linarith [mul_le_mul_of_nonneg_left hsum_le (abs_nonneg (gamma k))]
      linarith
    calc
      ∑ i : q, (msto (theta k) Uk - Xnat).rowL2Norm i
          ≤ ∑ i : q, (|theta k| + (Xk - Xnat).rowL2Norm i +
              |gamma k| * M * (Xk - Xnat).rowL2L1Norm) := Finset.sum_le_sum fun i _ ↦ hrow_le i
      _ = (Fintype.card q : ℝ) * |theta k| +
            (1 + |gamma k| * (Fintype.card q : ℝ) * M) * (Xk - Xnat).rowL2L1Norm := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Matrix.rowL2L1Norm_def]
        ring
      _ ≤ C' := by
        dsimp only [C']
        have herr_le : (Xk - Xnat).rowL2L1Norm ≤ C := by
          simpa [Xk, hY] using hC (Xnat, Z) hmem
        linarith [mul_le_mul_of_nonneg_left herr_le
          (show 0 ≤ 1 + |gamma k| * (Fintype.card q : ℝ) * M by positivity)]

/-- `supAlistaGsL21Err` is always nonnegative. -/
lemma supAlistaGsL21Err_nonneg (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ) (β : ℝ) (s k : ℕ) :
    0 ≤ supAlistaGsL21Err (r := r) S W theta gamma β s k := by
  rw [supAlistaGsL21Err_def]
  exact Real.sSup_nonneg (by rintro _ ⟨pair, _, rfl⟩; exact Matrix.rowL2L1Norm_nonneg _)

/-- Every sample in `signalNoiseClass β s 0` has layer-`k` mixed `ℓ_{2,1}` error bounded by
`supAlistaGsL21Err`. -/
theorem rowL2L1Norm_le_supAlistaGsL21Err (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (k : ℕ) {pair : Matrix q r ℝ × Matrix p r ℝ}
    (hmem : pair ∈ signalNoiseClass β s 0) :
    (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 k - pair.1).rowL2L1Norm ≤
      supAlistaGsL21Err (r := r) S W theta gamma β s k :=
  le_csSup (bddAbove_alistaGsL21Err_image (r := r) S W theta gamma hβ s k)
    (Set.mem_image_of_mem _ hmem)

/-- At layer `k = 0`, `supAlistaGsL21Err` is bounded above by `s * β`. -/
theorem supAlistaGsL21Err_zero_le (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) :
    supAlistaGsL21Err (r := r) S W theta gamma β s 0 ≤ (s : ℝ) * β := by
  rw [supAlistaGsL21Err_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _
    (zero_mem_signalNoiseClass (p := p) (q := q) (r := r) hβ le_rfl s)⟩ ?_
  rintro _ ⟨pair, hmem, rfl⟩
  dsimp only
  rw [alistaGSIter_zero, zero_sub, Matrix.rowL2L1Norm_neg]
  exact rowL2L1Norm_le_of_mem_signalNoiseClass hβ hmem

/-- Definition 3 (`def:good2`, Eq. `\eqref{g3}`): "good" parameters `{θ^k, γ^k}` and pre-computed
weight matrix `W ∈ W(S)` for ALISTA-GS on `signalNoiseClass β s 0`. -/
def AlistaGsGoodParameters (S W : Matrix p q ℝ) (β : ℝ) (s : ℕ) (theta gamma : ℕ → ℝ) : Prop :=
  W ∈ goodWeightSet S ∧
    ∀ k : ℕ, theta k =
      S.generalizedMutualCoherence * gamma k * supAlistaGsL21Err (r := r) S W theta gamma β s k

/-- Definitional characterization of `AlistaGsGoodParameters`. -/
lemma alistaGsGoodParameters_def (S W : Matrix p q ℝ) (β : ℝ) (s : ℕ) (theta gamma : ℕ → ℝ) :
    AlistaGsGoodParameters (r := r) S W β s theta gamma ↔
      W ∈ goodWeightSet S ∧
        ∀ k : ℕ, theta k =
          S.generalizedMutualCoherence * gamma k *
            supAlistaGsL21Err (r := r) S W theta gamma β s k := by rfl

/-- Weight-set membership extracted from `AlistaGsGoodParameters`. -/
lemma AlistaGsGoodParameters.goodWeight {S W : Matrix p q ℝ} {β : ℝ} {s : ℕ}
    {theta gamma : ℕ → ℝ} (h : AlistaGsGoodParameters (r := r) S W β s theta gamma) :
    W ∈ goodWeightSet S := h.1

/-- Threshold equation extracted from `AlistaGsGoodParameters`. -/
lemma AlistaGsGoodParameters.theta_eq {S W : Matrix p q ℝ} {β : ℝ} {s : ℕ}
    {theta gamma : ℕ → ℝ} (h : AlistaGsGoodParameters (r := r) S W β s theta gamma) (k : ℕ) :
    theta k = S.generalizedMutualCoherence * gamma k *
      supAlistaGsL21Err (r := r) S W theta gamma β s k := h.2 k

/-- Layer-`k` output of `alistaGSIter` depends only on `theta 0, ..., theta (k - 1)`. -/
theorem alistaGSIter_congr_theta (S W : Matrix p q ℝ) {theta₁ theta₂ gamma : ℕ → ℝ}
    (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) {k : ℕ} (h : ∀ m < k, theta₁ m = theta₂ m) :
    alistaGSIter S W theta₁ gamma Y X0 k = alistaGSIter S W theta₂ gamma Y X0 k := by
  induction k with
  | zero => rw [alistaGSIter_zero, alistaGSIter_zero]
  | succ k ih =>
    rw [alistaGSIter_succ, alistaGSIter_succ, h k (Nat.lt_succ_self k),
      ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm)]

/-- `supAlistaGsL21Err` at layer `k` depends only on `theta 0, ..., theta (k - 1)`. -/
theorem supAlistaGsL21Err_congr_theta (S W : Matrix p q ℝ) {theta₁ theta₂ gamma : ℕ → ℝ}
    (β : ℝ) (s : ℕ) {k : ℕ} (h : ∀ m < k, theta₁ m = theta₂ m) :
    supAlistaGsL21Err (r := r) S W theta₁ gamma β s k =
      supAlistaGsL21Err (r := r) S W theta₂ gamma β s k := by
  rw [supAlistaGsL21Err_def, supAlistaGsL21Err_def]
  congr 1; ext c
  simp only [Set.mem_image, alistaGSIter_congr_theta S W _ _ h]

/-- Constructive recursive sequence `θ^k` satisfying the threshold condition in Definition 3
(`def:good2`) for any step-size sequence `γ^k`. -/
noncomputable def goodAlistaGsTheta (S W : Matrix p q ℝ) (gamma : ℕ → ℝ) (β : ℝ) (s : ℕ) :
    ℕ → ℝ :=
  fun k ↦ Nat.strongRecOn (motive := fun _ ↦ ℝ) k fun m ih ↦
    S.generalizedMutualCoherence * gamma m *
      supAlistaGsL21Err (r := r) S W (fun j ↦ if h : j < m then ih j h else 0) gamma β s m

/-- Unfolding equation for `goodAlistaGsTheta` at layer `k`. -/
theorem goodAlistaGsTheta_apply (S W : Matrix p q ℝ) (gamma : ℕ → ℝ) (β : ℝ) (s k : ℕ) :
    goodAlistaGsTheta (r := r) S W gamma β s k =
      S.generalizedMutualCoherence * gamma k *
        supAlistaGsL21Err (r := r) S W
          (goodAlistaGsTheta (r := r) S W gamma β s) gamma β s k := by
  have hrec : goodAlistaGsTheta (r := r) S W gamma β s k =
      S.generalizedMutualCoherence * gamma k *
        supAlistaGsL21Err (r := r) S W
          (fun j ↦ if h : j < k then goodAlistaGsTheta (r := r) S W gamma β s j else 0)
          gamma β s k := by
    dsimp only [goodAlistaGsTheta]; exact Nat.strongRecOn_eq _ _
  rw [hrec]
  congr 1
  exact supAlistaGsL21Err_congr_theta (r := r) S W β s fun j hj ↦ by simp [hj]

/-- For any `W ∈ goodWeightSet S` and any `gamma : ℕ → ℝ`, `(goodAlistaGsTheta, gamma)` satisfies
`AlistaGsGoodParameters`. -/
theorem alistaGsGoodParameters_goodAlistaGsTheta {S W : Matrix p q ℝ}
    (hW : W ∈ goodWeightSet S) (gamma : ℕ → ℝ) (β : ℝ) (s : ℕ) :
    AlistaGsGoodParameters (r := r) S W β s
      (goodAlistaGsTheta (r := r) S W gamma β s) gamma :=
  ⟨hW, goodAlistaGsTheta_apply (r := r) S W gamma β s⟩

/-- Existence of good ALISTA-GS weight matrix and thresholds for every dictionary with nonzero
columns and every step-size schedule `gamma : ℕ → ℝ`. -/
theorem exists_alistaGsGoodParameters {S : Matrix p q ℝ}
    (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0) (gamma : ℕ → ℝ) (β : ℝ) (s : ℕ) :
    ∃ W theta, AlistaGsGoodParameters (r := r) S W β s theta gamma := by
  obtain ⟨W, hW⟩ := nonempty_goodWeightSet hnz
  exact ⟨W, goodAlistaGsTheta (r := r) S W gamma β s,
    alistaGsGoodParameters_goodAlistaGsTheta (r := r) hW gamma β s⟩

end AlistaGsGoodParameters

section ContractionAndRate

/-- Per-layer ALISTA-GS contraction factor `γ (2 μ s - μ) + |1 - γ|` from Theorem 3
(`thm:convergence2`, line 908). -/
def alistaContraction (μ : ℝ) (s : ℕ) (γ : ℝ) : ℝ :=
  γ * (2 * μ * (s : ℝ) - μ) + |1 - γ|

/-- Definitional formula for `alistaContraction`. -/
lemma alistaContraction_def (μ : ℝ) (s : ℕ) (γ : ℝ) :
    alistaContraction μ s γ = γ * (2 * μ * (s : ℝ) - μ) + |1 - γ| := by rfl

/-- Per-layer ALISTA-GS exponential decay rate `c^τ = -log(γ^τ (2 μ̃ s - μ̃) + |1 - γ^τ|)`
(`thm:convergence2`, line 908). -/
noncomputable def alistaRate (μ : ℝ) (s : ℕ) (γ : ℝ) : ℝ :=
  -Real.log (alistaContraction μ s γ)

/-- Definitional formula for `alistaRate`. -/
lemma alistaRate_def (μ : ℝ) (s : ℕ) (γ : ℝ) :
    alistaRate μ s γ = -Real.log (alistaContraction μ s γ) := by rfl

/-- Equivalence between `s < (1 + 1 / μ) / 2` and `2 * μ * s - μ < 1` for `0 < μ` (Appendix C,
line 1504). -/
theorem lt_one_add_inv_div_two_iff {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    (s : ℝ) < (1 + 1 / μ) / 2 ↔ 2 * μ * (s : ℝ) - μ < 1 := by
  have hmul_eq : μ * (1 + 1 / μ) = μ + 1 := by rw [mul_add, mul_one, mul_one_div_cancel hμ.ne']
  constructor <;> intro hs
  · have h2 : μ * (2 * (s : ℝ)) < μ * (1 + 1 / μ) := mul_lt_mul_of_pos_left (by linarith) hμ
    linarith
  · have h2 : 2 * (s : ℝ) < 1 + 1 / μ := (mul_lt_mul_iff_right₀ hμ).mp (by linarith)
    linarith

/-- Boundary equivalence `(s : ℝ) = (1 + 1 / μ) / 2 ↔ 2 * μ * (s : ℝ) - μ = 1` for `0 < μ`. -/
theorem eq_one_add_inv_div_two_iff {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    (s : ℝ) = (1 + 1 / μ) / 2 ↔ 2 * μ * (s : ℝ) - μ = 1 := by
  have hmul_eq : μ * (1 + 1 / μ) = μ + 1 := by rw [mul_add, mul_one, mul_one_div_cancel hμ.ne']
  constructor <;> intro hs
  · have h1 : 2 * (s : ℝ) = 1 + 1 / μ := by linarith
    calc
      2 * μ * (s : ℝ) - μ = μ * (2 * (s : ℝ)) - μ := by ring
      _ = μ * (1 + 1 / μ) - μ := by rw [h1]
      _ = 1 := by linarith
  · have h2 : 2 * (s : ℝ) = 1 + 1 / μ := mul_left_cancel₀ hμ.ne' (by linarith)
    linarith

/-- Nonnegativity of `2 * μ * s - μ` when `0 ≤ μ` and `1 ≤ s`. -/
lemma two_mul_sub_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ 2 * μ * (s : ℝ) - μ := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-- Strict positivity of `2 * μ * s - μ` when `0 < μ` and `1 ≤ s`. -/
lemma two_mul_sub_pos {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s) :
    0 < 2 * μ * (s : ℝ) - μ := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-- `alistaContraction μ s γ` is nonnegative whenever `0 ≤ μ`, `1 ≤ s`, and `0 ≤ γ`. -/
lemma alistaContraction_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ alistaContraction μ s γ := by
  rw [alistaContraction_def]
  exact add_nonneg (mul_nonneg hγ (two_mul_sub_nonneg hμ hs)) (abs_nonneg _)

/-- `alistaContraction μ s γ` is strictly positive whenever `0 < μ`, `1 ≤ s`, and `0 < γ`. -/
theorem alistaContraction_pos {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ) :
    0 < alistaContraction μ s γ := by
  rw [alistaContraction_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hγ (two_mul_sub_pos hμ hs)) (abs_nonneg _)

/-- Appendix C (lines 1504–1514): for `0 ≤ μ`, `1 ≤ s`, `2 * μ * s - μ < 1`, and
`γ ∈ (0, 2 / (1 + 2 * μ * s - μ))`, we have `alistaContraction μ s γ < 1`. -/
theorem alistaContraction_lt_one {μ : ℝ} (hμ : 0 ≤ μ) {s : ℕ} (hs : 1 ≤ s)
    (hsub : 2 * μ * (s : ℝ) - μ < 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ))) :
    alistaContraction μ s γ < 1 := by
  rw [alistaContraction_def]
  have ha0 : 0 ≤ 2 * μ * (s : ℝ) - μ := two_mul_sub_nonneg hμ hs
  rcases le_or_gt γ 1 with hle | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith [hγ.1]
  · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
    have hmul : γ * (1 + 2 * μ * (s : ℝ) - μ) < 2 := (lt_div_iff₀ (by linarith)).mp hγ.2
    linarith

/-- Positivity of the per-layer ALISTA-GS convergence rate `c^τ` (`thm:convergence2`, line 908,
and Appendix C, lines 1503–1515). -/
theorem alistaRate_pos {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s)
    (hs_upper : (s : ℝ) < (1 + 1 / μ) / 2)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ))) :
    0 < alistaRate μ s γ := by
  rw [alistaRate_def]
  exact neg_pos.mpr (Real.log_neg (alistaContraction_pos hμ hs hγ.1)
    (alistaContraction_lt_one hμ.le hs ((lt_one_add_inv_div_two_iff hμ s).mp hs_upper) hγ))

/-- Identity `exp(-alistaRate μ s γ) = alistaContraction μ s γ` for positive parameters. -/
theorem exp_neg_alistaRate {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 0 < γ) :
    Real.exp (-alistaRate μ s γ) = alistaContraction μ s γ := by
  rw [alistaRate_def, neg_neg]
  exact Real.exp_log (alistaContraction_pos hμ hs hγ)

/-- Remark 3 (`LISTA.tex`, lines 914–916): the step size `γ = 1` lies in the admissible interval
`(0, 2 / (1 + 2 μ s - μ))`, uniquely minimizes `alistaContraction μ s γ` across all `γ : ℝ`,
and uniquely maximizes the decay rate `alistaRate μ s γ` across all admissible step sizes. -/
theorem remark3_optimal_step_size {μ : ℝ} (hμ : 0 < μ) {s : ℕ} (hs : 1 ≤ s)
    (hs_upper : (s : ℝ) < (1 + 1 / μ) / 2) :
    (1 : ℝ) ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ)) ∧
      alistaRate μ s 1 = -Real.log (2 * μ * (s : ℝ) - μ) ∧
      (∀ γ : ℝ, alistaContraction μ s 1 ≤ alistaContraction μ s γ) ∧
      (∀ γ : ℝ, γ ≠ 1 → alistaContraction μ s 1 < alistaContraction μ s γ) ∧
      (∀ γ ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ)), alistaRate μ s γ ≤ alistaRate μ s 1) ∧
      (∀ γ ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ)), γ ≠ 1 →
        alistaRate μ s γ < alistaRate μ s 1) := by
  have ha_pos : 0 < 2 * μ * (s : ℝ) - μ := two_mul_sub_pos hμ hs
  have ha_lt : 2 * μ * (s : ℝ) - μ < 1 := (lt_one_add_inv_div_two_iff hμ s).mp hs_upper
  have h1_mem : (1 : ℝ) ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ)) :=
    ⟨zero_lt_one, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩
  have h1_contr : alistaContraction μ s 1 = 2 * μ * (s : ℝ) - μ := by
    simp [alistaContraction_def]
  have h1_rate : alistaRate μ s 1 = -Real.log (2 * μ * (s : ℝ) - μ) := by
    rw [alistaRate_def, h1_contr]
  have hcontr_lt {γ : ℝ} (hne : γ ≠ 1) : alistaContraction μ s 1 < alistaContraction μ s γ := by
    rw [h1_contr, alistaContraction_def]
    rcases lt_trichotomy γ 1 with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr hlt)]; nlinarith
    · exact absurd rfl hne
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]; nlinarith
  have hcontr_le (γ : ℝ) : alistaContraction μ s 1 ≤ alistaContraction μ s γ := by
    by_cases hne : γ = 1
    · subst hne; exact le_rfl
    · exact (hcontr_lt hne).le
  refine ⟨h1_mem, h1_rate, hcontr_le, fun γ hne ↦ hcontr_lt hne, fun γ _ ↦ ?_, fun γ _ hne ↦ ?_⟩
  · rw [alistaRate_def, alistaRate_def, neg_le_neg_iff]
    exact Real.log_le_log (alistaContraction_pos hμ hs zero_lt_one) (hcontr_le γ)
  · rw [alistaRate_def, alistaRate_def, neg_lt_neg_iff]
    exact Real.log_lt_log (alistaContraction_pos hμ hs zero_lt_one) (hcontr_lt hne)

/-- Erratum 2 (algebraic refutation): at the non-strict boundary `s = (1 + 1 / μ) / 2` stated
in Theorem 3 (`LISTA.tex`, line 898), `2 * μ * s - μ = 1`, so `alistaRate μ s γ = 0` identically
for every step size `γ` in `(0, 2 / (1 + 2 * μ * s - μ)) = (0, 1)`. -/
theorem erratum2_alistaRate_zero_at_boundary {μ : ℝ} (hμ : 0 < μ) {s : ℕ}
    (hs_eq : (s : ℝ) = (1 + 1 / μ) / 2)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 (2 / (1 + 2 * μ * (s : ℝ) - μ))) :
    alistaRate μ s γ = 0 := by
  have hsub : 2 * μ * (s : ℝ) - μ = 1 := (eq_one_add_inv_div_two_iff hμ s).mp hs_eq
  have hdenom : 1 + 2 * μ * (s : ℝ) - μ = 2 := by linarith
  have hγ_lt : γ < 1 := by simpa [hdenom] using hγ.2
  have hcontr : alistaContraction μ s γ = 1 := by
    rw [alistaContraction_def, hsub, abs_of_pos (sub_pos.mpr hγ_lt)]; ring
  rw [alistaRate_def, hcontr, Real.log_one, neg_zero]

end ContractionAndRate

end Papers.arxiv_2106_10426
