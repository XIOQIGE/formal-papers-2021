module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.MeanMoments
public import Papers.arxiv_2108_09887.VarianceGrowth
public import Papers.arxiv_2108_09887.VarianceStep

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Papers.arxiv_2108_09887.UpperBound
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Rank-$p$ Reduction, Coupled Variance Recurrence, and Lemma 7

Formalizes Step 3 and Lemma 2 of Section 4.2 (`lowerbound.tex`, lines 305–430) of Yi Li and
David P. Woodruff, *The Product of Gaussian Matrices is Close to Gaussian* (`arXiv:2108.09887v1`),
under standard Lean axioms:

- **Rank-$p$ reduction via minimal LQ**: for any $A \in \mathbb{R}^{p \times d}$ ($p \le d$) and
  $G \sim \mathcal{G}_{d, d'}$, $A (s G)$ shares its Gram trace functionals with $H^\top M_0 H$
  for a positive-semidefinite $M_0 \in \mathbb{R}^{p \times p}$ with
  $\mathrm{tr}(M_0^k) = \mathrm{tr}((A^\top A)^k)$ ($k \ge 1$) and $H \sim \mathcal{G}_{p, d'}$.
- **Coupled variance recurrence**: on `normalizedPrefixProdLaw` up to factor $k + 1$,
  `Var[schattenFourPow] ≤ 640 * C_V^m * (p / D)` and `Var[gramTraceSq] ≤ 640 * C_V^m * (p^3 / D)`
  together with geometric `C_op^m` bounds on the four fourth-order trace moments, where
  $D = \min_{1 \le i \le k+1} d_i$, $C_{\mathrm{op}} = 279936000$, and $C_V = 279936010$.
- **Lemma 2 (`variance_schattenFourPow_normalizedGaussianProduct_le`)**:
  `Var[schattenFourPow; normalizedGaussianProductLaw d] ≤ C_V^(k + 2) * (p^3 q + p q^3) / d_1^4`,
  without requiring $d_1 = d_{r-1}$ or $q \ge p$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Rank-$p$ Reduction and Conditional Gaussian Bounds -/

section RankReductionAndConditionalBounds

private noncomputable def trGram4 {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ((Aᵀ * A) ^ 4).trace

private noncomputable def trGram2Sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (((Aᵀ * A) ^ 2).trace) ^ 2

private noncomputable def trGramMix {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  (Aᵀ * A).trace * Real.sqrt (((Aᵀ * A) ^ 2).trace) * Real.sqrt (((Aᵀ * A) ^ 4).trace)

private noncomputable def trGram1Sq2 {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  ((Aᵀ * A).trace) ^ 2 * ((Aᵀ * A) ^ 2).trace

private lemma trace_smul_pow {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ((c • X) ^ k).trace = c ^ k * (X ^ k).trace := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul]

private lemma gram_pow_trace_nonneg {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (k : ℕ) :
    0 ≤ ((Aᵀ * A) ^ k).trace :=
  ((by simpa using Matrix.posSemidef_conjTranspose_mul_self A : (Aᵀ * A).PosSemidef).pow k
    |>.trace_nonneg)

private lemma continuous_gram_trace {p q : ℕ} :
    Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (Aᵀ * A).trace) :=
  (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)).comp
    (continuous_id.matrix_transpose.matrix_mul continuous_id)

private lemma exists_psd_mul_measurePreserving {p d d' : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) :
    ∃ (M₀ : Matrix (Fin p) (Fin p) ℝ) (H : Matrix (Fin d) (Fin d') ℝ → Matrix (Fin p) (Fin d') ℝ),
      M₀.PosSemidef ∧ Continuous H ∧
      MeasurePreserving H (stdGaussianMatrix d d') (stdGaussianMatrix p d') ∧
      (∀ (s : ℝ) (G : Matrix (Fin d) (Fin d') ℝ),
        (A * (s • G))ᵀ * (A * (s • G)) = s ^ 2 • ((H G)ᵀ * M₀ * H G)) ∧
      (∀ k : ℕ, 1 ≤ k → (M₀ ^ k).trace = ((Aᵀ * A) ^ k).trace) := by
  obtain ⟨B, Q, hAQ, hBzero⟩ := exists_square_factor_mul_orthogonal hp A
  let B₀ : Matrix (Fin p) (Fin p) ℝ := topLeftBlock le_rfl hp B
  let M₀ : Matrix (Fin p) (Fin p) ℝ := B₀ᵀ * B₀
  let H : Matrix (Fin d) (Fin d') ℝ → Matrix (Fin p) (Fin d') ℝ :=
    fun G ↦ topLeftBlock hp le_rfl ((Q : Matrix (Fin d) (Fin d) ℝ) * G)
  have hM₀ : M₀.PosSemidef := by
    simpa [M₀] using Matrix.posSemidef_conjTranspose_mul_self B₀
  have hH_cont : Continuous H :=
    (continuous_topLeftBlock hp le_rfl).comp (continuous_const.matrix_mul continuous_id)
  have hmQ : MeasurePreserving
      (fun G : Matrix (Fin d) (Fin d') ℝ ↦ (Q : Matrix (Fin d) (Fin d) ℝ) * G)
      (stdGaussianMatrix d d') (stdGaussianMatrix d d') :=
    ⟨(continuous_const.matrix_mul continuous_id).measurable, by
      simpa only [scaledStdGaussianMatrix_one] using
        mul_left_invariant_scaledStdGaussianMatrix d d' 1 Q⟩
  have htop : MeasurePreserving (topLeftBlock (q := d') hp le_rfl)
      (stdGaussianMatrix d d') (stdGaussianMatrix p d') :=
    ⟨measurable_topLeftBlock hp le_rfl, by
      simpa only [scaledStdGaussianMatrix_one] using
        map_topLeftBlock_scaledStdGaussianMatrix (p := p) (q := d') (d := d) hp 1⟩
  have hmp_H : MeasurePreserving H (stdGaussianMatrix d d') (stdGaussianMatrix p d') :=
    htop.comp hmQ
  have hAG (G : Matrix (Fin d) (Fin d') ℝ) : A * G = B₀ * H G := by
    rw [hAQ, Matrix.mul_assoc]
    exact topRows_mul_topLeftBlock_eq hp B hBzero ((Q : Matrix (Fin d) (Fin d) ℝ) * G)
  have hgram (s : ℝ) (G : Matrix (Fin d) (Fin d') ℝ) :
      (A * (s • G))ᵀ * (A * (s • G)) = s ^ 2 • ((H G)ᵀ * M₀ * H G) := by
    rw [Matrix.mul_smul, hAG G, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq]
    simp only [M₀, Matrix.mul_assoc]
  have hBBt : B * Bᵀ = B₀ * B₀ᵀ := by
    rw [topRows_mul_topLeftBlock_eq hp B hBzero Bᵀ]
    congr 1
  have hQQt : (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp Q.2
  have hAAt : A * Aᵀ = B₀ * B₀ᵀ := by
    calc A * Aᵀ
        = (B * (Q : Matrix (Fin d) (Fin d) ℝ)) * (B * (Q : Matrix (Fin d) (Fin d) ℝ))ᵀ := by
          rw [hAQ]
      _ = B * ((Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) * Bᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B * Bᵀ := by rw [hQQt, Matrix.mul_one]
      _ = B₀ * B₀ᵀ := hBBt
  have htr (k : ℕ) (hk : 1 ≤ k) : (M₀ ^ k).trace = ((Aᵀ * A) ^ k).trace := by
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    calc (M₀ ^ k).trace = ((B₀ᵀ * B₀) ^ k).trace := rfl
      _ = ((B₀ * B₀ᵀ) ^ k).trace := Matrix.trace_mul_pow_comm_of_ne_zero B₀ᵀ B₀ hk0
      _ = ((A * Aᵀ) ^ k).trace := by rw [hAAt]
      _ = ((Aᵀ * A) ^ k).trace := Matrix.trace_mul_pow_comm_of_ne_zero A Aᵀ hk0
  exact ⟨M₀, H, hM₀, hH_cont, hmp_H, hgram, htr⟩

private lemma variance_schattenFourPow_right_scaled_le {p d d' : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    Var[fun G : Matrix (Fin d) (Fin d') ℝ ↦ schattenFourPow (A * (s • G));
        stdGaussianMatrix d d'] ≤
      s ^ 8 * 160 * ((d' : ℝ) ^ 3 * trGram4 A + (d' : ℝ) ^ 2 * trGram2Sq A +
        (d' : ℝ) ^ 2 * trGramMix A + (d' : ℝ) * trGram1Sq2 A) := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  let g : Matrix (Fin p) (Fin d') ℝ → ℝ := fun Y ↦ s ^ 4 * quadTraceFour M₀ Y
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ schattenFourPow (A * (s • G))) = g ∘ H := by
    funext G
    dsimp [g, Function.comp_def]
    rw [schattenFourPow_def, quadTraceFour_def, hgram s G, trace_smul_pow]
    ring
  have hmg : Measurable g :=
    (continuous_const.mul (contDiff_quadTraceFour M₀).continuous).measurable
  rw [hfn, ← variance_map hmg.aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]
  change Var[fun Y ↦ s ^ 4 * quadTraceFour M₀ Y; stdGaussianMatrix p d'] ≤ _
  rw [variance_const_mul, show (s ^ 4) ^ 2 = s ^ 8 by ring]
  have hvb := mul_le_mul_of_nonneg_left
    (variance_quadTraceFour_stdGaussianMatrix_le (q := d') hM₀)
    (by positivity : 0 ≤ s ^ 8)
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num); have h4 := htr 4 (by norm_num)
  simp only [pow_one] at h1
  refine hvb.trans_eq ?_
  rw [h1, h2, h4, trGram4, trGram2Sq, trGramMix, trGram1Sq2]
  ring

private lemma integral_schattenFourPow_right_scaled {p d d' : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, schattenFourPow (A * (s • G)) ∂(stdGaussianMatrix d d') =
      s ^ 4 * ((d' : ℝ) * ((d' : ℝ) + 1) * ((Aᵀ * A) ^ 2).trace +
        (d' : ℝ) * ((Aᵀ * A).trace) ^ 2) := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ schattenFourPow (A * (s • G))) =
      fun G ↦ s ^ 4 * quadTraceFour M₀ (H G) := by
    funext G
    rw [schattenFourPow_def, quadTraceFour_def, hgram s G, trace_smul_pow]
    ring
  have hsym : M₀ᵀ = M₀ := Matrix.isHermitian_iff_isSymm.mp hM₀.isHermitian
  rw [hfn, integral_const_mul, ← integral_map hmp.measurable.aemeasurable
      (contDiff_quadTraceFour M₀).continuous.aestronglyMeasurable,
    hmp.map_eq, integral_quadTraceFour_stdGaussianMatrix hsym]
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num)
  simp only [pow_one] at h1
  rw [h1, h2]

private lemma variance_gramTraceSq_right_scaled_le {p d d' : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    Var[fun G : Matrix (Fin d) (Fin d') ℝ ↦ gramTraceSq (A * (s • G));
        stdGaussianMatrix d d'] ≤
      s ^ 8 * 128 * ((d' : ℝ) ^ 3 * trGram1Sq2 A + (d' : ℝ) ^ 2 * trGramMix A +
        (d' : ℝ) ^ 2 * trGram2Sq A + (d' : ℝ) * trGram4 A) := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  let g : Matrix (Fin p) (Fin d') ℝ → ℝ := fun Y ↦ s ^ 4 * quadTraceSq M₀ Y
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ gramTraceSq (A * (s • G))) = g ∘ H := by
    funext G
    dsimp [g, Function.comp_def]
    rw [gramTraceSq_def, quadTraceSq_def, hgram s G, Matrix.trace_smul, smul_eq_mul]
    ring
  have hmg : Measurable g := (continuous_const.mul (contDiff_quadTraceSq M₀).continuous).measurable
  rw [hfn, ← variance_map hmg.aemeasurable hmp.measurable.aemeasurable, hmp.map_eq]
  change Var[fun Y ↦ s ^ 4 * quadTraceSq M₀ Y; stdGaussianMatrix p d'] ≤ _
  rw [variance_const_mul, show (s ^ 4) ^ 2 = s ^ 8 by ring]
  have hvb := mul_le_mul_of_nonneg_left
    (variance_quadTraceSq_stdGaussianMatrix_le (q := d') hM₀)
    (by positivity : 0 ≤ s ^ 8)
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num); have h4 := htr 4 (by norm_num)
  simp only [pow_one] at h1
  refine hvb.trans_eq ?_
  rw [h1, h2, h4, trGram4, trGram2Sq, trGramMix, trGram1Sq2]
  ring

private lemma integral_gramTraceSq_right_scaled {p d d' : ℕ} (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, gramTraceSq (A * (s • G)) ∂(stdGaussianMatrix d d') =
      s ^ 4 * (2 * (d' : ℝ) * ((Aᵀ * A) ^ 2).trace + (d' : ℝ) ^ 2 * ((Aᵀ * A).trace) ^ 2) := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ gramTraceSq (A * (s • G))) =
      fun G ↦ s ^ 4 * quadTraceSq M₀ (H G) := by
    funext G
    rw [gramTraceSq_def, quadTraceSq_def, hgram s G, Matrix.trace_smul, smul_eq_mul]
    ring
  have hsym : M₀ᵀ = M₀ := Matrix.isHermitian_iff_isSymm.mp hM₀.isHermitian
  rw [hfn, integral_const_mul, ← integral_map hmp.measurable.aemeasurable
      (contDiff_quadTraceSq M₀).continuous.aestronglyMeasurable,
    hmp.map_eq, integral_quadTraceSq_stdGaussianMatrix hsym]
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num)
  simp only [pow_one] at h1
  rw [h1, h2]

private lemma trGram4_right_scaled_integral_le {p d d' : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, trGram4 (A * (s • G)) ∂(stdGaussianMatrix d d') ≤
      s ^ 8 * 279936000 * (max (p : ℝ) (d' : ℝ)) ^ 4 * trGram4 A := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ trGram4 (A * (s • G))) =
      fun G ↦ s ^ 8 * (((H G)ᵀ * M₀ * H G) ^ 4).trace := by
    funext G
    dsimp [trGram4]
    rw [hgram s G, trace_smul_pow]
    ring
  have hcont : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦ ((Yᵀ * M₀ * Y) ^ 4).trace) :=
    (continuous_trace_pow 4).comp
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
  have hint : ∫ G, (((H G)ᵀ * M₀ * H G) ^ 4).trace ∂(stdGaussianMatrix d d') =
      ∫ Y, ((Yᵀ * M₀ * Y) ^ 4).trace ∂(stdGaussianMatrix p d') := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hfn, integral_const_mul, hint]
  have hb := mul_le_mul_of_nonneg_left
    ((integral_quadTraceFour_pow_two_le (q := d') hp1 hM₀).2)
    (by positivity : 0 ≤ s ^ 8)
  refine hb.trans_eq ?_
  rw [htr 4 (by norm_num), trGram4]
  ring

private lemma trGram2Sq_right_scaled_integral_le {p d d' : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, trGram2Sq (A * (s • G)) ∂(stdGaussianMatrix d d') ≤
      s ^ 8 * 279936000 * (max (p : ℝ) (d' : ℝ)) ^ 4 * trGram2Sq A := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ trGram2Sq (A * (s • G))) =
      fun G ↦ s ^ 8 * (quadTraceFour M₀ (H G)) ^ 2 := by
    funext G
    dsimp [trGram2Sq]
    rw [quadTraceFour_def, hgram s G, trace_smul_pow]
    ring
  have hcont : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦ (quadTraceFour M₀ Y) ^ 2) :=
    (contDiff_quadTraceFour M₀).continuous.pow 2
  have hint : ∫ G, (quadTraceFour M₀ (H G)) ^ 2 ∂(stdGaussianMatrix d d') =
      ∫ Y, (quadTraceFour M₀ Y) ^ 2 ∂(stdGaussianMatrix p d') := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hfn, integral_const_mul, hint]
  have hb := mul_le_mul_of_nonneg_left
    ((integral_quadTraceFour_sq_le (q := d') hp1 hM₀).2)
    (by positivity : 0 ≤ s ^ 8)
  refine hb.trans_eq ?_
  rw [htr 2 (by norm_num), trGram2Sq]
  ring

private lemma trGramMix_right_scaled_integral_le {p d d' : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, trGramMix (A * (s • G)) ∂(stdGaussianMatrix d d') ≤
      s ^ 8 * 279936000 * (max (p : ℝ) (d' : ℝ)) ^ 4 * trGramMix A := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ trGramMix (A * (s • G))) =
      fun G ↦ s ^ 8 * (((H G)ᵀ * M₀ * H G).trace * Real.sqrt (quadTraceFour M₀ (H G)) *
        Real.sqrt ((((H G)ᵀ * M₀ * H G) ^ 4).trace)) := by
    funext G
    dsimp [trGramMix]; rw [quadTraceFour_def, hgram s G, Matrix.trace_smul, smul_eq_mul,
      trace_smul_pow, trace_smul_pow]
    rw [show (s ^ 2) ^ 4 = (s ^ 4) ^ 2 by ring,
      Real.sqrt_mul (sq_nonneg (s ^ 2)), Real.sqrt_sq (sq_nonneg s),
      Real.sqrt_mul (sq_nonneg (s ^ 4)), Real.sqrt_sq (by positivity : 0 ≤ s ^ 4)]
    ring
  have hcont_tr : Continuous (fun X : Matrix (Fin d') (Fin d') ℝ ↦ X.trace) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hcont1 : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦ (Yᵀ * M₀ * Y).trace) :=
    hcont_tr.comp
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
  have hcont4 : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦ ((Yᵀ * M₀ * Y) ^ 4).trace) :=
    (continuous_trace_pow 4).comp
      ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
  have hcont : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦
      (Yᵀ * M₀ * Y).trace * Real.sqrt (quadTraceFour M₀ Y) *
        Real.sqrt (((Yᵀ * M₀ * Y) ^ 4).trace)) :=
    (hcont1.mul (contDiff_quadTraceFour M₀).continuous.sqrt).mul hcont4.sqrt
  have hint : ∫ G, ((H G)ᵀ * M₀ * H G).trace * Real.sqrt (quadTraceFour M₀ (H G)) *
      Real.sqrt ((((H G)ᵀ * M₀ * H G) ^ 4).trace) ∂(stdGaussianMatrix d d') =
      ∫ Y, (Yᵀ * M₀ * Y).trace * Real.sqrt (quadTraceFour M₀ Y) *
        Real.sqrt (((Yᵀ * M₀ * Y) ^ 4).trace) ∂(stdGaussianMatrix p d') := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hfn, integral_const_mul, hint]
  have hb := mul_le_mul_of_nonneg_left
    ((integral_trace_mul_frob_mul_sqrt_tr4_le (q := d') hp1 hM₀).2)
    (by positivity : 0 ≤ s ^ 8)
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num); have h4 := htr 4 (by norm_num)
  simp only [pow_one] at h1
  refine hb.trans_eq ?_
  rw [h1, h2, h4, trGramMix]
  ring

private lemma trGram1Sq2_right_scaled_integral_le {p d d' : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ d)
    (A : Matrix (Fin p) (Fin d) ℝ) (s : ℝ) :
    ∫ G : Matrix (Fin d) (Fin d') ℝ, trGram1Sq2 (A * (s • G)) ∂(stdGaussianMatrix d d') ≤
      s ^ 8 * 279936000 * (max (p : ℝ) (d' : ℝ)) ^ 4 * trGram1Sq2 A := by
  obtain ⟨M₀, H, hM₀, _, hmp, hgram, htr⟩ := exists_psd_mul_measurePreserving (d' := d') hp A
  have hfn : (fun G : Matrix (Fin d) (Fin d') ℝ ↦ trGram1Sq2 (A * (s • G))) =
      fun G ↦ s ^ 8 * (quadTraceSq M₀ (H G) * quadTraceFour M₀ (H G)) := by
    funext G
    dsimp [trGram1Sq2]
    rw [quadTraceSq_def, quadTraceFour_def, hgram s G, Matrix.trace_smul, smul_eq_mul,
      trace_smul_pow]
    ring
  have hcont : Continuous (fun Y : Matrix (Fin p) (Fin d') ℝ ↦
      quadTraceSq M₀ Y * quadTraceFour M₀ Y) :=
    (contDiff_quadTraceSq M₀).continuous.mul (contDiff_quadTraceFour M₀).continuous
  have hint : ∫ G, quadTraceSq M₀ (H G) * quadTraceFour M₀ (H G) ∂(stdGaussianMatrix d d') =
      ∫ Y, quadTraceSq M₀ Y * quadTraceFour M₀ Y ∂(stdGaussianMatrix p d') := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  rw [hfn, integral_const_mul, hint]
  have hb := mul_le_mul_of_nonneg_left
    ((integral_quadTraceSq_mul_quadTraceFour_le (q := d') hp1 hM₀).2)
    (by positivity : 0 ≤ s ^ 8)
  have h1 := htr 1 le_rfl; have h2 := htr 2 (by norm_num)
  simp only [pow_one] at h1
  refine hb.trans_eq ?_
  rw [h1, h2, trGram1Sq2]
  ring

end RankReductionAndConditionalBounds

/-! ### 2. Prefix Pushforwards, Polynomial $L^r$ Bounds, and Product Total Variance -/

section PrefixPushforwardAndMemLp

private lemma holderTriple_two_mul (r : ℝ≥0) (hr : 0 < r) :
    ENNReal.HolderTriple ((2 * r : ℝ≥0) : ℝ≥0∞) ((2 * r : ℝ≥0) : ℝ≥0∞) (r : ℝ≥0∞) := by
  rw [ENNReal.holderTriple_coe_iff hr.ne', ← NNReal.holderTriple_coe_iff, Real.holderTriple_iff]
  have hr_pos : (0 : ℝ) < r := hr
  refine ⟨?_, by positivity, by positivity⟩; push_cast; field_simp; ring

private lemma memLp_all_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, ∀ r : ℝ≥0, 0 < r → MemLp (f i) r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun ω ↦ ∑ i ∈ s, f i ω) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r _; simp
  | @insert i s hi ih =>
      intro r hr; simp_rw [Finset.sum_insert hi]
      exact MemLp.add (f := f i) (g := fun ω ↦ ∑ j ∈ s, f j ω)
        (hf i (Finset.mem_insert_self i s) r hr)
        (ih (fun j hj r' hr' ↦ hf j (Finset.mem_insert_of_mem hj) r' hr') r hr)

private lemma memLp_all_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ r : ℝ≥0, 0 < r → MemLp f r μ) (hg : ∀ r : ℝ≥0, 0 < r → MemLp g r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun ω ↦ f ω * g ω) r μ := fun r hr ↦
  have := holderTriple_two_mul r hr
  (hf (2 * r) (mul_pos two_pos hr)).fun_mul (hg (2 * r) (mul_pos two_pos hr))

private lemma normalizedPrefixProd_eq_smul : ∀ {r : ℕ} (d : Fin (r + 1) → ℕ)
    (G : gaussChainSpace r d), normalizedPrefixProd d G =
      (∏ i : Fin r, (Real.sqrt (d i.succ : ℝ))⁻¹) • chainPrefixProd d G
  | 0, _, _ => by simp [normalizedPrefixProd_zero, chainPrefixProd_zero]
  | r + 1, d, G => by
    rw [normalizedPrefixProd_succ, chainPrefixProd_succ, normalizedPrefixProd_eq_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_castSucc]; rfl

private lemma memLp_entry_normalizedPrefixProdLaw :
    ∀ {m : ℕ} (d : Fin (m + 1) → ℕ) (i : Fin (d 0)) (j : Fin (d (Fin.last m)))
      (r : ℝ≥0), 0 < r →
      MemLp (fun A : Matrix (Fin (d 0)) (Fin (d (Fin.last m))) ℝ ↦ A i j) r
        (normalizedPrefixProdLaw d) := by
  intro m d i j r _
  rw [normalizedPrefixProdLaw_def, memLp_map_measure_iff
    (by fun_prop : Continuous fun A : Matrix _ _ ℝ ↦ A i j).aestronglyMeasurable
    (measurable_normalizedPrefixProd d).aemeasurable]
  simp_rw [Function.comp_def, normalizedPrefixProd_eq_smul, Matrix.smul_apply, smul_eq_mul]
  exact (memLp_entry_chainPrefixProd d i j r).const_mul _

private lemma memLp_all_gramPow_entry {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ i j (r : ℝ≥0), 0 < r → MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) r μ) :
    ∀ (k : ℕ) (i j : Fin q) (r : ℝ≥0), 0 < r →
      MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ^ k) i j) r μ
  | 0, i, j, _, _ => by
      simp only [pow_zero]
      exact memLp_const _
  | k + 1, i, j, r, hr => by
      have hgram (l m : Fin q) (r' : ℝ≥0) (hr' : 0 < r') :
          MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (Aᵀ * A) l m) r' μ := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        exact memLp_all_finsetSum Finset.univ (fun a _ ↦ memLp_all_mul (hμ a l) (hμ a m)) r' hr'
      simp_rw [pow_succ, Matrix.mul_apply]
      exact memLp_all_finsetSum Finset.univ (fun l _ ↦
        memLp_all_mul (memLp_all_gramPow_entry hμ k i l) (hgram l j)) r hr

private lemma memLp_all_gramPow_trace {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ i j (r : ℝ≥0), 0 < r → MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) r μ)
    (k : ℕ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ^ k).trace) r μ := by
  simp_rw [Matrix.trace, Matrix.diag]
  exact memLp_all_finsetSum Finset.univ fun i _ ↦ memLp_all_gramPow_entry hμ k i i

private lemma memLp_trace_moment_bundle {p q : ℕ} {μ : Measure (Matrix (Fin p) (Fin q) ℝ)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ i j (r : ℝ≥0), 0 < r → MemLp (fun A : Matrix (Fin p) (Fin q) ℝ ↦ A i j) r μ) :
    MemLp (schattenFourPow (p := p) (q := q)) 2 μ ∧
    MemLp (gramTraceSq (p := p) (q := q)) 2 μ ∧
    Integrable (trGram4 (p := p) (q := q)) μ ∧
    Integrable (trGram2Sq (p := p) (q := q)) μ ∧
    Integrable (trGramMix (p := p) (q := q)) μ ∧
    Integrable (trGram1Sq2 (p := p) (q := q)) μ := by
  have h1 := memLp_all_gramPow_trace hμ 1
  have h2 := memLp_all_gramPow_trace hμ 2
  have h4 := memLp_all_gramPow_trace hμ 4
  have hsch : MemLp (schattenFourPow (p := p) (q := q)) 2 μ := by
    have hfn : schattenFourPow (p := p) (q := q) = fun A ↦ ((Aᵀ * A) ^ 2).trace := rfl
    exact hfn ▸ h2 2 two_pos
  have hgramSq : MemLp (gramTraceSq (p := p) (q := q)) 2 μ := by
    have hfn : gramTraceSq (p := p) (q := q) =
        fun A ↦ ((Aᵀ * A) ^ 1).trace * ((Aᵀ * A) ^ 1).trace := by
      funext A; simp [gramTraceSq_def, sq]
    exact hfn ▸ memLp_all_mul h1 h1 2 two_pos
  have hint4 : Integrable (trGram4 (p := p) (q := q)) μ := by
    have hfn : trGram4 (p := p) (q := q) = fun A ↦ ((Aᵀ * A) ^ 4).trace := rfl
    exact hfn ▸ memLp_one_iff_integrable.mp (h4 1 one_pos)
  have hint22 : Integrable (trGram2Sq (p := p) (q := q)) μ := by
    have hfn : trGram2Sq (p := p) (q := q) =
        fun A ↦ ((Aᵀ * A) ^ 2).trace * ((Aᵀ * A) ^ 2).trace := by
      funext A; simp [trGram2Sq, sq]
    exact hfn ▸ memLp_one_iff_integrable.mp (memLp_all_mul h2 h2 1 one_pos)
  have hint12 : Integrable (trGram1Sq2 (p := p) (q := q)) μ := by
    have hfn : trGram1Sq2 (p := p) (q := q) =
        fun A ↦ (((Aᵀ * A) ^ 1).trace * ((Aᵀ * A) ^ 1).trace) * ((Aᵀ * A) ^ 2).trace := by
      funext A; simp [trGram1Sq2, sq]
    exact hfn ▸ memLp_one_iff_integrable.mp (memLp_all_mul (memLp_all_mul h1 h1) h2 1 one_pos)
  have hdom : Integrable (fun A : Matrix (Fin p) (Fin q) ℝ ↦
      (Aᵀ * A).trace * (((Aᵀ * A) ^ 2).trace + ((Aᵀ * A) ^ 4).trace)) μ := by
    have hfn : (fun A : Matrix (Fin p) (Fin q) ℝ ↦
        (Aᵀ * A).trace * (((Aᵀ * A) ^ 2).trace + ((Aᵀ * A) ^ 4).trace)) =
        fun A ↦ ((Aᵀ * A) ^ 1).trace * (((Aᵀ * A) ^ 2).trace + ((Aᵀ * A) ^ 4).trace) := by
      funext A; simp
    rw [hfn]
    exact memLp_one_iff_integrable.mp
      (memLp_all_mul h1 (fun r hr ↦ MemLp.add (h2 r hr) (h4 r hr)) 1 one_pos)
  have hcont_mix : Continuous (trGramMix (p := p) (q := q)) := by
    have hc1 : Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ (Aᵀ * A).trace) :=
      continuous_gram_trace
    have hc2 : Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ^ 2).trace) :=
      (continuous_trace_pow 2).comp (continuous_id.matrix_transpose.matrix_mul continuous_id)
    have hc4 : Continuous (fun A : Matrix (Fin p) (Fin q) ℝ ↦ ((Aᵀ * A) ^ 4).trace) :=
      (continuous_trace_pow 4).comp (continuous_id.matrix_transpose.matrix_mul continuous_id)
    exact (hc1.mul hc2.sqrt).mul hc4.sqrt
  have hint_mix : Integrable (trGramMix (p := p) (q := q)) μ := by
    refine hdom.mono' hcont_mix.aestronglyMeasurable (ae_of_all _ fun A ↦ ?_)
    have ht1 : 0 ≤ (Aᵀ * A).trace := by simpa using gram_pow_trace_nonneg A 1
    have ht2 : 0 ≤ ((Aᵀ * A) ^ 2).trace := gram_pow_trace_nonneg A 2
    have ht4 : 0 ≤ ((Aᵀ * A) ^ 4).trace := gram_pow_trace_nonneg A 4
    have hnn : 0 ≤ trGramMix A :=
      mul_nonneg (mul_nonneg ht1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have ham : Real.sqrt ((Aᵀ * A) ^ 2).trace * Real.sqrt ((Aᵀ * A) ^ 4).trace ≤
        ((Aᵀ * A) ^ 2).trace + ((Aᵀ * A) ^ 4).trace := by
      have hsq := sq_nonneg (Real.sqrt ((Aᵀ * A) ^ 2).trace - Real.sqrt ((Aᵀ * A) ^ 4).trace)
      rw [sub_sq, Real.sq_sqrt ht2, Real.sq_sqrt ht4] at hsq
      linarith [mul_nonneg (Real.sqrt_nonneg (((Aᵀ * A) ^ 2).trace))
        (Real.sqrt_nonneg (((Aᵀ * A) ^ 4).trace))]
    rw [Real.norm_of_nonneg hnn]
    exact (show trGramMix A = (Aᵀ * A).trace *
      (Real.sqrt ((Aᵀ * A) ^ 2).trace * Real.sqrt ((Aᵀ * A) ^ 4).trace) by
        dsimp [trGramMix]; ring) ▸ mul_le_mul_of_nonneg_left ham ht1
  exact ⟨hsch, hgramSq, hint4, hint22, hint_mix, hint12⟩

/-- `schattenFourPow` belongs to $L^2(\mathrm{normalizedGaussianProductLaw}\,d)$. -/
theorem memLp_schattenFourPow_normalizedGaussianProductLaw {k : ℕ} (d : Fin (k + 3) → ℕ) :
    MemLp (schattenFourPow (p := d 0) (q := d (Fin.last (k + 2)))) 2
      (normalizedGaussianProductLaw d) :=
  (memLp_trace_moment_bundle fun i j r _ ↦
    memLp_entry_normalizedGaussianProductLaw d i j r).1

private lemma variance_step1b_gram_le {p d : ℕ} (q : ℕ)
    (μ : Measure (Matrix (Fin p) (Fin d) ℝ)) [IsProbabilityMeasure μ]
    (hSch : MemLp (schattenFourPow (p := p) (q := d)) 2 μ)
    (hGr : MemLp (gramTraceSq (p := p) (q := d)) 2 μ) :
    Var[fun A : Matrix (Fin p) (Fin d) ℝ ↦
        (q : ℝ) * ((q : ℝ) + 1) * ((Aᵀ * A) ^ 2).trace +
          (q : ℝ) * ((Aᵀ * A).trace) ^ 2; μ] ≤
      (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 * Var[schattenFourPow; μ] +
        (q : ℝ) ^ 2 * Var[gramTraceSq; μ] +
        2 * (q : ℝ) ^ 2 * ((q : ℝ) + 1) *
          Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) := by
  let gram : Matrix (Fin p) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Aᵀ * A
  let μM : Measure (Matrix (Fin d) (Fin d) ℝ) := μ.map gram
  have hgram_meas : Measurable gram :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have _ : IsProbabilityMeasure μM :=
    (Measure.isProbabilityMeasure_map_iff hgram_meas.aemeasurable).mpr inferInstance
  have hFrob : MemLp (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace) 2 μM :=
    (memLp_map_measure_iff ((continuous_trace_pow 2).aestronglyMeasurable)
      hgram_meas.aemeasurable).mpr hSch
  have hTrSq : MemLp (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) 2 μM := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_apply i)).pow 2
    exact (memLp_map_measure_iff hcont.aestronglyMeasurable hgram_meas.aemeasurable).mpr hGr
  have hvar_lin : Var[fun A : Matrix (Fin p) (Fin d) ℝ ↦
      (q : ℝ) * ((q : ℝ) + 1) * ((Aᵀ * A) ^ 2).trace + (q : ℝ) * ((Aᵀ * A).trace) ^ 2; μ] =
      Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦
        (q : ℝ) * ((q : ℝ) + 1) * (M ^ 2).trace + (q : ℝ) * (M.trace) ^ 2; μM] := by
    have hmeas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        (q : ℝ) * ((q : ℝ) + 1) * (M ^ 2).trace + (q : ℝ) * (M.trace) ^ 2) := by
      have ht1 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
        continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
      exact ((continuous_const.mul (continuous_trace_pow 2)).add
        (continuous_const.mul (ht1.pow 2))).measurable
    exact (variance_map (Y := gram) hmeas.aemeasurable hgram_meas.aemeasurable).symm
  have hvar_sch : Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace; μM] =
      Var[schattenFourPow; μ] :=
    variance_map (X := fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace) (Y := gram)
      (continuous_trace_pow 2).measurable.aemeasurable hgram_meas.aemeasurable
  have hvar_gr : Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2; μM] =
      Var[gramTraceSq; μ] := by
    have ht1 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
    exact variance_map (X := fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) (Y := gram)
      (ht1.pow 2).measurable.aemeasurable hgram_meas.aemeasurable
  rw [hvar_lin, ← hvar_sch, ← hvar_gr]
  exact variance_step1b_le q μM hFrob hTrSq

private lemma variance_step2b_gram_le {p d : ℕ} (q : ℕ)
    (μ : Measure (Matrix (Fin p) (Fin d) ℝ)) [IsProbabilityMeasure μ]
    (hSch : MemLp (schattenFourPow (p := p) (q := d)) 2 μ)
    (hGr : MemLp (gramTraceSq (p := p) (q := d)) 2 μ) :
    Var[fun A : Matrix (Fin p) (Fin d) ℝ ↦
        2 * (q : ℝ) * ((Aᵀ * A) ^ 2).trace + (q : ℝ) ^ 2 * ((Aᵀ * A).trace) ^ 2; μ] ≤
      4 * (q : ℝ) ^ 2 * Var[schattenFourPow; μ] +
        (q : ℝ) ^ 4 * Var[gramTraceSq; μ] +
        4 * (q : ℝ) ^ 3 *
          Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) := by
  let gram : Matrix (Fin p) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun A ↦ Aᵀ * A
  let μM : Measure (Matrix (Fin d) (Fin d) ℝ) := μ.map gram
  have hgram_meas : Measurable gram :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have _ : IsProbabilityMeasure μM :=
    (Measure.isProbabilityMeasure_map_iff hgram_meas.aemeasurable).mpr inferInstance
  have hFrob : MemLp (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace) 2 μM :=
    (memLp_map_measure_iff ((continuous_trace_pow 2).aestronglyMeasurable)
      hgram_meas.aemeasurable).mpr hSch
  have hTrSq : MemLp (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) 2 μM := by
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_apply i)).pow 2
    exact (memLp_map_measure_iff hcont.aestronglyMeasurable hgram_meas.aemeasurable).mpr hGr
  have hvar_lin : Var[fun A : Matrix (Fin p) (Fin d) ℝ ↦
      2 * (q : ℝ) * ((Aᵀ * A) ^ 2).trace + (q : ℝ) ^ 2 * ((Aᵀ * A).trace) ^ 2; μ] =
      Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦
        2 * (q : ℝ) * (M ^ 2).trace + (q : ℝ) ^ 2 * (M.trace) ^ 2; μM] := by
    have hmeas : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦
        2 * (q : ℝ) * (M ^ 2).trace + (q : ℝ) ^ 2 * (M.trace) ^ 2) := by
      have ht1 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
        continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
      exact ((continuous_const.mul (continuous_trace_pow 2)).add
        (continuous_const.mul (ht1.pow 2))).measurable
    exact (variance_map (Y := gram) hmeas.aemeasurable hgram_meas.aemeasurable).symm
  have hvar_sch : Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace; μM] =
      Var[schattenFourPow; μ] :=
    variance_map (X := fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M ^ 2).trace) (Y := gram)
      (continuous_trace_pow 2).measurable.aemeasurable hgram_meas.aemeasurable
  have hvar_gr : Var[fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2; μM] =
      Var[gramTraceSq; μ] := by
    have ht1 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
    exact variance_map (X := fun M : Matrix (Fin d) (Fin d) ℝ ↦ (M.trace) ^ 2) (Y := gram)
      (ht1.pow 2).measurable.aemeasurable hgram_meas.aemeasurable
  rw [hvar_lin, ← hvar_sch, ← hvar_gr]
  exact variance_step2b_le q μM hFrob hTrSq

private abbrev prefixDims {k : ℕ} (d : Fin (k + 3) → ℕ) {m : ℕ} (hm : m ≤ k + 1) :
    Fin (m + 1) → ℕ :=
  fun i ↦ d ⟨i.1, by omega⟩

private lemma map_prod_normalizedPrefixProdLaw_step {m : ℕ} (d' : Fin (m + 2) → ℕ) :
    ((normalizedPrefixProdLaw (fun j : Fin (m + 1) ↦ d' j.castSucc)).prod
      (stdGaussianMatrix (d' (Fin.last m).castSucc) (d' (Fin.last (m + 1))))).map
      (fun x : Matrix (Fin (d' (Fin.castSucc 0))) (Fin (d' (Fin.last m).castSucc)) ℝ ×
          Matrix (Fin (d' (Fin.last m).castSucc)) (Fin (d' (Fin.last (m + 1)))) ℝ ↦
        x.1 * (((Real.sqrt (d' (Fin.last (m + 1)) : ℝ))⁻¹) • x.2)) =
      normalizedPrefixProdLaw d' := by
  let dPrev : Fin (m + 1) → ℕ := fun j ↦ d' j.castSucc
  have hm1 : Measurable (normalizedPrefixProd dPrev) := measurable_normalizedPrefixProd dPrev
  have hm2 : Measurable (fun x :
      Matrix (Fin (dPrev 0)) (Fin (dPrev (Fin.last m))) ℝ ×
      Matrix (Fin (d' (Fin.last m).castSucc)) (Fin (d' (Fin.last (m + 1)))) ℝ ↦
      x.1 * (((Real.sqrt (d' (Fin.last (m + 1)) : ℝ))⁻¹) • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul _).comp continuous_snd)).measurable
  have hsp : Measurable (fun G : gaussChainSpace (m + 1) d' ↦
      (fun i : Fin m ↦ G i.castSucc, G (Fin.last m))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  have hprod : (normalizedPrefixProdLaw dPrev).prod
      (stdGaussianMatrix (d' (Fin.last m).castSucc) (d' (Fin.last (m + 1)))) =
      ((stdGaussianChainMeasure m dPrev).prod
        (stdGaussianMatrix (d' (Fin.last m).castSucc) (d' (Fin.last (m + 1))))).map
        (Prod.map (normalizedPrefixProd dPrev) id) := by
    rw [normalizedPrefixProdLaw_def, ← Measure.map_id
      (μ := stdGaussianMatrix (d' (Fin.last m).castSucc) (d' (Fin.last (m + 1)))),
      Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
  have hstep : ((normalizedPrefixProdLaw dPrev).prod
      (stdGaussianMatrix (d' (Fin.last m).castSucc) (d' (Fin.last (m + 1))))).map
      (fun x : Matrix (Fin (dPrev 0)) (Fin (dPrev (Fin.last m))) ℝ ×
          Matrix (Fin (d' (Fin.last m).castSucc)) (Fin (d' (Fin.last (m + 1)))) ℝ ↦
        x.1 * (((Real.sqrt (d' (Fin.last (m + 1)) : ℝ))⁻¹) • x.2)) =
      normalizedPrefixProdLaw d' := by
    rw [hprod, Measure.map_map hm2 (hm1.prodMap measurable_id),
      ← map_stdGaussianChainMeasure_splitLast m d',
      Measure.map_map (hm2.comp (hm1.prodMap measurable_id)) hsp, normalizedPrefixProdLaw_def]
    exact congrArg (fun f ↦ (stdGaussianChainMeasure (m + 1) d').map f)
      (funext fun G ↦ (normalizedPrefixProd_succ d' G).symm)
  exact hstep

private lemma map_prod_normalizedGaussianProductLaw {k : ℕ} (d : Fin (k + 3) → ℕ) :
    ((normalizedPrefixProdLaw (prefixDims d (le_refl (k + 1)))).prod
      (stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
        (d (Fin.last (k + 2))))).map
      (fun x : Matrix (Fin (prefixDims d (le_refl (k + 1)) 0))
          (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))) ℝ ×
          Matrix (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1))))
            (Fin (d (Fin.last (k + 2)))) ℝ ↦
        x.1 * (((Real.sqrt (d 1 : ℝ))⁻¹) • x.2)) =
      normalizedGaussianProductLaw d := by
  let dPrev : Fin (k + 2) → ℕ := fun j ↦ d j.castSucc
  have hm1 : Measurable (normalizedPrefixProd dPrev) := measurable_normalizedPrefixProd dPrev
  have hm2 : Measurable (fun x :
      Matrix (Fin (dPrev 0)) (Fin (dPrev (Fin.last (k + 1)))) ℝ ×
      Matrix (Fin (d (Fin.last (k + 1)).castSucc)) (Fin (d (Fin.last (k + 2)))) ℝ ↦
      x.1 * (((Real.sqrt (d 1 : ℝ))⁻¹) • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul _).comp continuous_snd)).measurable
  have hsp : Measurable (fun G : gaussChainSpace (k + 2) d ↦
      (fun i : Fin (k + 1) ↦ G i.castSucc, G (Fin.last (k + 1)))) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last (k + 1)))
  have hprod : (normalizedPrefixProdLaw dPrev).prod
      (stdGaussianMatrix (d (Fin.last (k + 1)).castSucc) (d (Fin.last (k + 2)))) =
      ((stdGaussianChainMeasure (k + 1) dPrev).prod
        (stdGaussianMatrix (d (Fin.last (k + 1)).castSucc) (d (Fin.last (k + 2))))).map
        (Prod.map (normalizedPrefixProd dPrev) id) := by
    rw [normalizedPrefixProdLaw_def, ← Measure.map_id
      (μ := stdGaussianMatrix (d (Fin.last (k + 1)).castSucc) (d (Fin.last (k + 2)))),
      Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id]
  have hstep : ((normalizedPrefixProdLaw dPrev).prod
      (stdGaussianMatrix (d (Fin.last (k + 1)).castSucc) (d (Fin.last (k + 2))))).map
      (fun x : Matrix (Fin (dPrev 0)) (Fin (dPrev (Fin.last (k + 1)))) ℝ ×
          Matrix (Fin (d (Fin.last (k + 1)).castSucc)) (Fin (d (Fin.last (k + 2)))) ℝ ↦
        x.1 * (((Real.sqrt (d 1 : ℝ))⁻¹) • x.2)) =
      normalizedGaussianProductLaw d := by
    rw [hprod, Measure.map_map hm2 (hm1.prodMap measurable_id),
      ← map_stdGaussianChainMeasure_splitLast (k + 1) d,
      Measure.map_map (hm2.comp (hm1.prodMap measurable_id)) hsp, normalizedGaussianProductLaw_def]
    exact congrArg (fun f ↦ (stdGaussianChainMeasure (k + 2) d).map f)
      (funext fun G ↦ (normalizedGaussianProduct_def d G).symm)
  exact hstep

private lemma integrable_variance_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    Integrable (fun a ↦ Var[fun b ↦ F (a, b); ν]) μ := by
  let m : α → ℝ := fun a ↦ ∫ b, F (a, b) ∂ν
  let s : α → ℝ := fun a ↦ ∫ b, (F (a, b)) ^ 2 ∂ν
  have hm_int : Integrable m μ := (hF.integrable one_le_two).integral_prod_left
  have hs_int : Integrable s μ := hF.integrable_sq.integral_prod_left
  have hae_var : (s - fun a ↦ (m a) ^ 2) =ᵐ[μ] (fun a ↦ Var[fun b ↦ F (a, b); ν]) := by
    filter_upwards [hF.ae_memLp_prod_right] with a ha; exact (variance_eq_sub ha).symm
  have hm_sq_int : Integrable (fun a ↦ (m a) ^ 2) μ := by
    refine hs_int.mono' (hm_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hae_var] with a ha
    have hv : 0 ≤ Var[fun b ↦ F (a, b); ν] := variance_nonneg _ ν
    change s a - (m a) ^ 2 = Var[fun b ↦ F (a, b); ν] at ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  exact (hs_int.sub hm_sq_int).congr hae_var

private lemma integral_map_mul_right_scaled_le {p a b : ℕ}
    (μ : Measure (Matrix (Fin p) (Fin a) ℝ)) [IsProbabilityMeasure μ] (s : ℝ)
    {f : Matrix (Fin p) (Fin b) ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f ((μ.prod (stdGaussianMatrix a b)).map (fun x ↦ x.1 * (s • x.2))))
    {g : Matrix (Fin p) (Fin a) ℝ → ℝ} (hg_int : Integrable g μ)
    (hpt : ∀ A, ∫ G, f (A * (s • G)) ∂(stdGaussianMatrix a b) ≤ g A) :
    ∫ X, f X ∂((μ.prod (stdGaussianMatrix a b)).map (fun x ↦ x.1 * (s • x.2))) ≤
      ∫ A, g A ∂μ := by
  have hm : Measurable (fun x : Matrix (Fin p) (Fin a) ℝ × Matrix (Fin a) (Fin b) ℝ ↦
      x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hprod_int : Integrable (fun x : Matrix (Fin p) (Fin a) ℝ × Matrix (Fin a) (Fin b) ℝ ↦
      f (x.1 * (s • x.2))) (μ.prod (stdGaussianMatrix a b)) :=
    (integrable_map_measure hf_cont.aestronglyMeasurable hm.aemeasurable).mp hf_int
  rw [integral_map hm.aemeasurable hf_cont.aestronglyMeasurable,
    integral_prod (fun x ↦ f (x.1 * (s • x.2))) hprod_int]
  exact integral_mono hprod_int.integral_prod_left hg_int hpt

private lemma variance_map_mul_right_scaled_eq {p a b : ℕ}
    (μ : Measure (Matrix (Fin p) (Fin a) ℝ)) [IsProbabilityMeasure μ] (s : ℝ)
    {f : Matrix (Fin p) (Fin b) ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mem : MemLp f 2 ((μ.prod (stdGaussianMatrix a b)).map (fun x ↦ x.1 * (s • x.2)))) :
    Var[f; ((μ.prod (stdGaussianMatrix a b)).map (fun x ↦ x.1 * (s • x.2)))] =
      (∫ A, Var[fun G ↦ f (A * (s • G)); stdGaussianMatrix a b] ∂μ) +
        Var[fun A ↦ ∫ G, f (A * (s • G)) ∂(stdGaussianMatrix a b); μ] := by
  have hm : Measurable (fun x : Matrix (Fin p) (Fin a) ℝ × Matrix (Fin a) (Fin b) ℝ ↦
      x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hF_mem : MemLp (fun x : Matrix (Fin p) (Fin a) ℝ × Matrix (Fin a) (Fin b) ℝ ↦
      f (x.1 * (s • x.2))) 2 (μ.prod (stdGaussianMatrix a b)) :=
    (memLp_map_measure_iff hf_cont.aestronglyMeasurable hm.aemeasurable).mp hf_mem
  rw [variance_map hf_cont.measurable.aemeasurable hm.aemeasurable]
  exact variance_prod_eq_integral_variance_add_variance_integral hF_mem

end PrefixPushforwardAndMemLp

/-! ### 3. Coupled Recurrence Induction and Lemma 2 -/

section CoupledVarianceRecurrence

private lemma min_intermediate_bounds {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0)
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) :
    let D : ℕ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (k + 1) ↦ d ⟨i.1 + 1, by omega⟩
    1 ≤ D ∧ max (d 0) (d (Fin.last (k + 2))) ≤ D ∧
      ∀ i : Fin (k + 1), D ≤ d ⟨i.1 + 1, by omega⟩ := by
  intro D
  have hle : max (d 0) (d (Fin.last (k + 2))) ≤ D :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hd_ge i
  have h1 : 1 ≤ D := le_trans (hp1.trans (le_max_left _ _)) hle
  exact ⟨h1, hle, fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)⟩

private lemma coupled_step_trace_moments {p d_m d' m : ℕ} (hp1 : 1 ≤ p) (hp_dm : p ≤ d_m)
    (hp_d' : p ≤ d') (μ : Measure (Matrix (Fin p) (Fin d_m) ℝ)) [IsProbabilityMeasure μ]
    (hmb : Integrable (trGram4 (p := p) (q := d_m)) μ ∧
      Integrable (trGram2Sq (p := p) (q := d_m)) μ ∧
      Integrable (trGramMix (p := p) (q := d_m)) μ ∧
      Integrable (trGram1Sq2 (p := p) (q := d_m)) μ)
    (h4 : ∫ A, trGram4 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ))
    (h22 : ∫ A, trGram2Sq A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (hMix : ∫ A, trGramMix A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (h12 : ∫ A, trGram1Sq2 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 3)
    (hnext : ∀ i j (r : ℝ≥0), 0 < r →
      MemLp (fun A : Matrix (Fin p) (Fin d') ℝ ↦ A i j) r
        ((μ.prod (stdGaussianMatrix d_m d')).map
          (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2)))) :
    let μNext := (μ.prod (stdGaussianMatrix d_m d')).map
      (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2))
    (∫ A, trGram4 A ∂μNext ≤ (279936000 : ℝ) ^ (m + 1) * (p : ℝ)) ∧
    (∫ A, trGram2Sq A ∂μNext ≤ (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 2) ∧
    (∫ A, trGramMix A ∂μNext ≤ (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 2) ∧
    (∫ A, trGram1Sq2 A ∂μNext ≤ (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 3) := by
  intro μNext
  let s : ℝ := (Real.sqrt (d' : ℝ))⁻¹
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hp1.trans hp_d'
  have hp_le_d' : (p : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hp_d'
  have hs8 : s ^ 8 = ((d' : ℝ) ^ 4)⁻¹ := by
    dsimp [s]; rw [inv_pow, show (Real.sqrt (d' : ℝ)) ^ 8 = ((Real.sqrt (d' : ℝ)) ^ 2) ^ 4 by ring,
      Real.sq_sqrt hd'_pos.le]
  have hmax : s ^ 8 * 279936000 * (max (p : ℝ) (d' : ℝ)) ^ 4 = 279936000 := by
    rw [max_eq_right hp_le_d', hs8]; field_simp [hd'_pos.ne']
  have hm_meas : Measurable (fun x :
      Matrix (Fin p) (Fin d_m) ℝ × Matrix (Fin d_m) (Fin d') ℝ ↦ x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have _ : IsProbabilityMeasure μNext :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr inferInstance
  have hmb_next := memLp_trace_moment_bundle hnext
  have hcont4 : Continuous (trGram4 (p := p) (q := d')) :=
    (continuous_trace_pow 4).comp (continuous_id.matrix_transpose.matrix_mul continuous_id)
  have hcont22 : Continuous (trGram2Sq (p := p) (q := d')) :=
    ((continuous_trace_pow 2).comp (continuous_id.matrix_transpose.matrix_mul continuous_id)).pow 2
  have hcont12 : Continuous (trGram1Sq2 (p := p) (q := d')) :=
    (continuous_gram_trace.pow 2).mul
      ((continuous_trace_pow 2).comp (continuous_id.matrix_transpose.matrix_mul continuous_id))
  have hcontMix : Continuous (trGramMix (p := p) (q := d')) :=
    (continuous_gram_trace.mul ((continuous_trace_pow 2).comp
      (continuous_id.matrix_transpose.matrix_mul continuous_id)).sqrt).mul
      ((continuous_trace_pow 4).comp (continuous_id.matrix_transpose.matrix_mul continuous_id)).sqrt
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (integral_map_mul_right_scaled_le μ s hcont4 hmb_next.2.2.1
      (hmb.1.const_mul 279936000) fun A ↦ by
        simpa [hmax] using trGram4_right_scaled_integral_le (d' := d') hp1 hp_dm A s).trans ?_
    rw [integral_const_mul]
    calc 279936000 * ∫ A, trGram4 A ∂μ ≤ 279936000 * ((279936000 : ℝ) ^ m * (p : ℝ)) := by gcongr
      _ = (279936000 : ℝ) ^ (m + 1) * (p : ℝ) := by ring
  · refine (integral_map_mul_right_scaled_le μ s hcont22 hmb_next.2.2.2.1
      (hmb.2.1.const_mul 279936000) fun A ↦ by
        simpa [hmax] using trGram2Sq_right_scaled_integral_le (d' := d') hp1 hp_dm A s).trans ?_
    rw [integral_const_mul]
    calc 279936000 * ∫ A, trGram2Sq A ∂μ
        ≤ 279936000 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2) := by gcongr
      _ = (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 2 := by ring
  · refine (integral_map_mul_right_scaled_le μ s hcontMix hmb_next.2.2.2.2.1
      (hmb.2.2.1.const_mul 279936000) fun A ↦ by
        simpa [hmax] using trGramMix_right_scaled_integral_le (d' := d') hp1 hp_dm A s).trans ?_
    rw [integral_const_mul]
    calc 279936000 * ∫ A, trGramMix A ∂μ
        ≤ 279936000 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2) := by gcongr
      _ = (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 2 := by ring
  · refine (integral_map_mul_right_scaled_le μ s hcont12 hmb_next.2.2.2.2.2
      (hmb.2.2.2.const_mul 279936000) fun A ↦ by
        simpa [hmax] using trGram1Sq2_right_scaled_integral_le (d' := d') hp1 hp_dm A s).trans ?_
    rw [integral_const_mul]
    calc 279936000 * ∫ A, trGram1Sq2 A ∂μ
        ≤ 279936000 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 3) := by gcongr
      _ = (279936000 : ℝ) ^ (m + 1) * (p : ℝ) ^ 3 := by ring

private lemma coupled_step_U_le {p d_m d' D m : ℕ} (hp1 : 1 ≤ p) (hD1 : 1 ≤ D)
    (hp_dm : p ≤ d_m) (hp_d' : p ≤ d') (hD_d' : D ≤ d')
    (μ : Measure (Matrix (Fin p) (Fin d_m) ℝ)) [IsProbabilityMeasure μ]
    (hmb : MemLp (schattenFourPow (p := p) (q := d_m)) 2 μ ∧
      MemLp (gramTraceSq (p := p) (q := d_m)) 2 μ ∧
      Integrable (trGram4 (p := p) (q := d_m)) μ ∧
      Integrable (trGram2Sq (p := p) (q := d_m)) μ ∧
      Integrable (trGramMix (p := p) (q := d_m)) μ ∧
      Integrable (trGram1Sq2 (p := p) (q := d_m)) μ)
    (hU : Var[schattenFourPow; μ] ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)))
    (hV : Var[gramTraceSq; μ] ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)))
    (h4 : ∫ A, trGram4 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ))
    (h22 : ∫ A, trGram2Sq A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (hMix : ∫ A, trGramMix A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (h12 : ∫ A, trGram1Sq2 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 3)
    (hnext_mem : MemLp (schattenFourPow (p := p) (q := d')) 2
      ((μ.prod (stdGaussianMatrix d_m d')).map
        (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2)))) :
    Var[schattenFourPow; ((μ.prod (stdGaussianMatrix d_m d')).map
        (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2)))] ≤
      640 * (279936010 : ℝ) ^ (m + 1) * ((p : ℝ) / (D : ℝ)) := by
  let s : ℝ := (Real.sqrt (d' : ℝ))⁻¹
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hd'_ge_1 : 1 ≤ d' := hp1.trans hp_d'
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_ge_1
  have hp_le_d' : (p : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hp_d'
  have hD_le_d' : (D : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hD_d'
  have hs4 : s ^ 4 = ((d' : ℝ) ^ 2)⁻¹ := by
    dsimp [s]; rw [inv_pow, show (Real.sqrt (d' : ℝ)) ^ 4 = ((Real.sqrt (d' : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hd'_pos.le]
  have hs8 : s ^ 8 = ((d' : ℝ) ^ 4)⁻¹ := by
    rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, hs4, inv_pow, ← pow_mul]
  have hm_meas : Measurable (fun x :
      Matrix (Fin p) (Fin d_m) ℝ × Matrix (Fin d_m) (Fin d') ℝ ↦ x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hU_mem_prod : MemLp (fun x :
      Matrix (Fin p) (Fin d_m) ℝ × Matrix (Fin d_m) (Fin d') ℝ ↦
      schattenFourPow (x.1 * (s • x.2))) 2 (μ.prod (stdGaussianMatrix d_m d')) :=
    (memLp_map_measure_iff continuous_schattenFourPow.aestronglyMeasurable
      hm_meas.aemeasurable).mp hnext_mem
  have hint_U_outer : Integrable (fun A : Matrix (Fin p) (Fin d_m) ℝ ↦
      s ^ 8 * 160 * ((d' : ℝ) ^ 3 * trGram4 A + (d' : ℝ) ^ 2 * trGram2Sq A +
        (d' : ℝ) ^ 2 * trGramMix A + (d' : ℝ) * trGram1Sq2 A)) μ :=
    ((((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _)).fun_add
      (hmb.2.2.2.2.1.const_mul _)).fun_add (hmb.2.2.2.2.2.const_mul _)).const_mul _
  have hstep1a : ∫ A, Var[fun G ↦ schattenFourPow (A * (s • G)); stdGaussianMatrix d_m d'] ∂μ ≤
      640 * (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) := by
    refine (integral_mono (integrable_variance_prod_right hU_mem_prod) hint_U_outer fun A ↦
      variance_schattenFourPow_right_scaled_le hp_dm A s).trans ?_
    rw [integral_const_mul, integral_add
        (((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _)).fun_add
          (hmb.2.2.2.2.1.const_mul _)) (hmb.2.2.2.2.2.const_mul _),
      integral_add ((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _))
        (hmb.2.2.2.2.1.const_mul _),
      integral_add (hmb.2.2.1.const_mul _) (hmb.2.2.2.1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hs8]
    have htr1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ∫ A, trGram4 A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ∫ A, trGram4 A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ((279936000 : ℝ) ^ m * (p : ℝ))) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ((279936000 : ℝ) ^ m * (p : ℝ))) =
          (279936000 : ℝ) ^ m * ((p : ℝ) / (d' : ℝ)) := by field_simp [hd'_pos.ne']
      exact h1.trans (h2 ▸ by gcongr)
    have htr2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGram2Sq A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGram2Sq A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) =
          (279936000 : ℝ) ^ m * (((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ))) := by
        field_simp [hd'_pos.ne']
      have hle2 : ((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ)) ≤ (p : ℝ) / (D : ℝ) :=
        (mul_le_of_le_one_right (div_nonneg hp_pos.le hd'_pos.le)
          ((div_le_one hd'_pos).mpr hp_le_d')).trans
          (div_le_div_of_nonneg_left hp_pos.le hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    have htr3 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGramMix A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGramMix A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) =
          (279936000 : ℝ) ^ m * (((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ))) := by
        field_simp [hd'_pos.ne']
      have hle2 : ((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ)) ≤ (p : ℝ) / (D : ℝ) :=
        (mul_le_of_le_one_right (div_nonneg hp_pos.le hd'_pos.le)
          ((div_le_one hd'_pos).mpr hp_le_d')).trans
          (div_le_div_of_nonneg_left hp_pos.le hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    have htr4 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ∫ A, trGram1Sq2 A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ∫ A, trGram1Sq2 A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 3)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 3)) =
          (279936000 : ℝ) ^ m * (((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ)) ^ 2) := by
        field_simp [hd'_pos.ne']
      have hle1 : ((p : ℝ) / (d' : ℝ)) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg hp_pos.le hd'_pos.le) ((div_le_one hd'_pos).mpr hp_le_d')
      have hle2 : ((p : ℝ) / (d' : ℝ)) * ((p : ℝ) / (d' : ℝ)) ^ 2 ≤ (p : ℝ) / (D : ℝ) :=
        (mul_le_of_le_one_right (div_nonneg hp_pos.le hd'_pos.le) hle1).trans
          (div_le_div_of_nonneg_left hp_pos.le hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    nlinarith [htr1, htr2, htr3, htr4]
  let K : ℝ := 640 * (279936010 : ℝ) ^ m
  have hsqrtUV : Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
      K * ((p : ℝ) ^ 2 / (D : ℝ)) := by
    have hprod := mul_le_mul hU hV (variance_nonneg _ _) (by positivity)
    rw [show (K * ((p : ℝ) / (D : ℝ))) * (K * ((p : ℝ) ^ 3 / (D : ℝ))) =
      (K * ((p : ℝ) ^ 2 / (D : ℝ))) ^ 2 by ring] at hprod
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hstep1b : Var[fun A ↦ ∫ G, schattenFourPow (A * (s • G)) ∂(stdGaussianMatrix d_m d'); μ] ≤
      9 * K * ((p : ℝ) / (D : ℝ)) := by
    have hfn : (fun A : Matrix (Fin p) (Fin d_m) ℝ ↦
        ∫ G, schattenFourPow (A * (s • G)) ∂(stdGaussianMatrix d_m d')) =
        fun A ↦ s ^ 4 * ((d' : ℝ) * ((d' : ℝ) + 1) * ((Aᵀ * A) ^ 2).trace +
          (d' : ℝ) * ((Aᵀ * A).trace) ^ 2) :=
      funext fun A ↦ integral_schattenFourPow_right_scaled hp_dm A s
    rw [hfn, variance_const_mul, show (s ^ 4) ^ 2 = s ^ 8 by ring]
    have h1b := mul_le_mul_of_nonneg_left (variance_step1b_gram_le d' μ hmb.1 hmb.2.1)
      (by positivity : 0 ≤ s ^ 8)
    refine h1b.trans ?_
    rw [hs8]
    have hd'1 : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge_1
    have hT1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((d' : ℝ) + 1) ^ 2 *
        Var[schattenFourPow; μ]) ≤ 4 * K * ((p : ℝ) / (D : ℝ)) := by
      have hcoeff : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((d' : ℝ) + 1) ^ 2) ≤ 4 := by
        have hsq : ((d' : ℝ) + 1) ^ 2 ≤ (2 * (d' : ℝ)) ^ 2 := by nlinarith
        rw [inv_mul_le_iff₀ (pow_pos hd'_pos 4)]
        nlinarith [sq_nonneg (d' : ℝ)]
      calc ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((d' : ℝ) + 1) ^ 2 * Var[schattenFourPow; μ])
          = (((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((d' : ℝ) + 1) ^ 2)) *
              Var[schattenFourPow; μ] := by ring
        _ ≤ 4 * (K * ((p : ℝ) / (D : ℝ))) :=
            mul_le_mul hcoeff hU (variance_nonneg _ _) (by norm_num)
        _ = 4 * K * ((p : ℝ) / (D : ℝ)) := by ring
    have hT2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * Var[gramTraceSq; μ]) ≤
        K * ((p : ℝ) / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * Var[gramTraceSq; μ]) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * (K * ((p : ℝ) ^ 3 / (D : ℝ)))) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * (K * ((p : ℝ) ^ 3 / (D : ℝ)))) =
          ((p : ℝ) / (d' : ℝ)) ^ 2 * (K * ((p : ℝ) / (D : ℝ))) := by field_simp [hd'_pos.ne']
      have hle1 : ((p : ℝ) / (d' : ℝ)) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg hp_pos.le hd'_pos.le) ((div_le_one hd'_pos).mpr hp_le_d')
      exact h1.trans (h2 ▸ mul_le_of_le_one_left (by positivity) hle1)
    have hT3 : ((d' : ℝ) ^ 4)⁻¹ * (2 * (d' : ℝ) ^ 2 * ((d' : ℝ) + 1) *
        Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ])) ≤
        4 * K * ((p : ℝ) / (D : ℝ)) := by
      have hcoeff : ((d' : ℝ) ^ 4)⁻¹ * (2 * (d' : ℝ) ^ 2 * ((d' : ℝ) + 1)) ≤ 4 / (d' : ℝ) := by
        rw [inv_mul_le_iff₀ (pow_pos hd'_pos 4)]
        have hmul : (d' : ℝ) ^ 4 * (4 / (d' : ℝ)) = 4 * (d' : ℝ) ^ 3 := by
          field_simp [hd'_pos.ne']
        rw [hmul]; nlinarith [sq_nonneg (d' : ℝ)]
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * (2 * (d' : ℝ) ^ 2 * ((d' : ℝ) + 1) *
          Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ])) ≤
          (4 / (d' : ℝ)) * (K * ((p : ℝ) ^ 2 / (D : ℝ))) := by
        rw [show ((d' : ℝ) ^ 4)⁻¹ * (2 * (d' : ℝ) ^ 2 * ((d' : ℝ) + 1) *
            Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ])) =
            (((d' : ℝ) ^ 4)⁻¹ * (2 * (d' : ℝ) ^ 2 * ((d' : ℝ) + 1))) *
            Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) by ring]
        exact mul_le_mul hcoeff hsqrtUV (Real.sqrt_nonneg _) (by positivity)
      have h2 : (4 / (d' : ℝ)) * (K * ((p : ℝ) ^ 2 / (D : ℝ))) =
          4 * ((p : ℝ) / (d' : ℝ)) * (K * ((p : ℝ) / (D : ℝ))) := by ring
      have h3 : 4 * ((p : ℝ) / (d' : ℝ)) * (K * ((p : ℝ) / (D : ℝ))) ≤
          4 * 1 * (K * ((p : ℝ) / (D : ℝ))) := by
        have hle1 : (p : ℝ) / (d' : ℝ) ≤ 1 := (div_le_one hd'_pos).mpr hp_le_d'
        gcongr
      exact h1.trans ((h2 ▸ h3).trans_eq (by ring))
    rw [mul_add, mul_add]; linarith
  rw [variance_map_mul_right_scaled_eq μ s continuous_schattenFourPow hnext_mem]
  have hpow : (279936000 : ℝ) ^ m ≤ (279936010 : ℝ) ^ m := by gcongr; norm_num
  have h10 : (10 : ℝ) ≤ (279936010 : ℝ) := by norm_num
  have hx : 0 ≤ (p : ℝ) / (D : ℝ) := by positivity
  calc (∫ A, Var[fun G ↦ schattenFourPow (A * (s • G)); stdGaussianMatrix d_m d'] ∂μ) +
        Var[fun A ↦ ∫ G, schattenFourPow (A * (s • G)) ∂(stdGaussianMatrix d_m d'); μ]
      ≤ 640 * (279936000 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) +
          9 * K * ((p : ℝ) / (D : ℝ)) := add_le_add hstep1a hstep1b
    _ ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)) +
          9 * (640 * (279936010 : ℝ) ^ m) * ((p : ℝ) / (D : ℝ)) := by gcongr
    _ = 640 * (10 * (279936010 : ℝ) ^ m) * ((p : ℝ) / (D : ℝ)) := by ring
    _ ≤ 640 * ((279936010 : ℝ) * (279936010 : ℝ) ^ m) * ((p : ℝ) / (D : ℝ)) := by gcongr
    _ = 640 * (279936010 : ℝ) ^ (m + 1) * ((p : ℝ) / (D : ℝ)) := by ring

private lemma coupled_step_V_le {p d_m d' D m : ℕ} (hp1 : 1 ≤ p) (hD1 : 1 ≤ D)
    (hp_dm : p ≤ d_m) (hp_d' : p ≤ d') (hD_d' : D ≤ d')
    (μ : Measure (Matrix (Fin p) (Fin d_m) ℝ)) [IsProbabilityMeasure μ]
    (hmb : MemLp (schattenFourPow (p := p) (q := d_m)) 2 μ ∧
      MemLp (gramTraceSq (p := p) (q := d_m)) 2 μ ∧
      Integrable (trGram4 (p := p) (q := d_m)) μ ∧
      Integrable (trGram2Sq (p := p) (q := d_m)) μ ∧
      Integrable (trGramMix (p := p) (q := d_m)) μ ∧
      Integrable (trGram1Sq2 (p := p) (q := d_m)) μ)
    (hU : Var[schattenFourPow; μ] ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) / (D : ℝ)))
    (hV : Var[gramTraceSq; μ] ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)))
    (h4 : ∫ A, trGram4 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ))
    (h22 : ∫ A, trGram2Sq A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (hMix : ∫ A, trGramMix A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 2)
    (h12 : ∫ A, trGram1Sq2 A ∂μ ≤ (279936000 : ℝ) ^ m * (p : ℝ) ^ 3)
    (hnext_mem : MemLp (gramTraceSq (p := p) (q := d')) 2
      ((μ.prod (stdGaussianMatrix d_m d')).map
        (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2)))) :
    Var[gramTraceSq; ((μ.prod (stdGaussianMatrix d_m d')).map
        (fun x ↦ x.1 * (((Real.sqrt (d' : ℝ))⁻¹) • x.2)))] ≤
      640 * (279936010 : ℝ) ^ (m + 1) * ((p : ℝ) ^ 3 / (D : ℝ)) := by
  let s : ℝ := (Real.sqrt (d' : ℝ))⁻¹
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hd'_ge_1 : 1 ≤ d' := hp1.trans hp_d'
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_ge_1
  have hD_le_d' : (D : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hD_d'
  have hp1_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hq1_r : (1 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'_ge_1
  have hp_le_cube : (p : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith
  have hp_sq_le : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 3 := by nlinarith
  have hs4 : s ^ 4 = ((d' : ℝ) ^ 2)⁻¹ := by
    dsimp [s]; rw [inv_pow, show (Real.sqrt (d' : ℝ)) ^ 4 = ((Real.sqrt (d' : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hd'_pos.le]
  have hs8 : s ^ 8 = ((d' : ℝ) ^ 4)⁻¹ := by
    rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, hs4, inv_pow, ← pow_mul]
  have hm_meas : Measurable (fun x :
      Matrix (Fin p) (Fin d_m) ℝ × Matrix (Fin d_m) (Fin d') ℝ ↦ x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hV_mem_prod : MemLp (fun x :
      Matrix (Fin p) (Fin d_m) ℝ × Matrix (Fin d_m) (Fin d') ℝ ↦
      gramTraceSq (x.1 * (s • x.2))) 2 (μ.prod (stdGaussianMatrix d_m d')) :=
    (memLp_map_measure_iff continuous_gramTraceSq.aestronglyMeasurable
      hm_meas.aemeasurable).mp hnext_mem
  have hint_V_outer : Integrable (fun A : Matrix (Fin p) (Fin d_m) ℝ ↦
      s ^ 8 * 128 * ((d' : ℝ) ^ 3 * trGram1Sq2 A + (d' : ℝ) ^ 2 * trGramMix A +
        (d' : ℝ) ^ 2 * trGram2Sq A + (d' : ℝ) * trGram4 A)) μ :=
    ((((hmb.2.2.2.2.2.const_mul _).fun_add (hmb.2.2.2.2.1.const_mul _)).fun_add
      (hmb.2.2.2.1.const_mul _)).fun_add (hmb.2.2.1.const_mul _)).const_mul _
  have hstep2a : ∫ A, Var[fun G ↦ gramTraceSq (A * (s • G)); stdGaussianMatrix d_m d'] ∂μ ≤
      640 * (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) := by
    refine (integral_mono (integrable_variance_prod_right hV_mem_prod) hint_V_outer fun A ↦
      variance_gramTraceSq_right_scaled_le hp_dm A s).trans ?_
    rw [integral_const_mul, integral_add
        (((hmb.2.2.2.2.2.const_mul _).fun_add (hmb.2.2.2.2.1.const_mul _)).fun_add
          (hmb.2.2.2.1.const_mul _)) (hmb.2.2.1.const_mul _),
      integral_add ((hmb.2.2.2.2.2.const_mul _).fun_add (hmb.2.2.2.2.1.const_mul _))
        (hmb.2.2.2.1.const_mul _),
      integral_add (hmb.2.2.2.2.2.const_mul _) (hmb.2.2.2.2.1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hs8]
    have htr1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ∫ A, trGram1Sq2 A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ∫ A, trGram1Sq2 A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 3)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 3 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 3)) =
          (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (d' : ℝ)) := by field_simp [hd'_pos.ne']
      exact h1.trans (h2 ▸ by gcongr)
    have htr2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGramMix A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGramMix A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) =
          (279936000 : ℝ) ^ m * (((p : ℝ) ^ 2 / (d' : ℝ)) * (d' : ℝ)⁻¹) := by
        field_simp [hd'_pos.ne']
      have hle2 : ((p : ℝ) ^ 2 / (d' : ℝ)) * (d' : ℝ)⁻¹ ≤ (p : ℝ) ^ 3 / (D : ℝ) :=
        (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hq1_r)).trans
          (div_le_div₀ (by positivity) hp_sq_le hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    have htr3 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGram2Sq A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ∫ A, trGram2Sq A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 2 * ((279936000 : ℝ) ^ m * (p : ℝ) ^ 2)) =
          (279936000 : ℝ) ^ m * (((p : ℝ) ^ 2 / (d' : ℝ)) * (d' : ℝ)⁻¹) := by
        field_simp [hd'_pos.ne']
      have hle2 : ((p : ℝ) ^ 2 / (d' : ℝ)) * (d' : ℝ)⁻¹ ≤ (p : ℝ) ^ 3 / (D : ℝ) :=
        (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hq1_r)).trans
          (div_le_div₀ (by positivity) hp_sq_le hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    have htr4 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ∫ A, trGram4 A ∂μ) ≤
        (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ∫ A, trGram4 A ∂μ) ≤
          ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ((279936000 : ℝ) ^ m * (p : ℝ))) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) * ((279936000 : ℝ) ^ m * (p : ℝ))) =
          (279936000 : ℝ) ^ m * (((p : ℝ) / (d' : ℝ)) * ((d' : ℝ)⁻¹) ^ 2) := by
        field_simp [hd'_pos.ne']
      have hle2 : ((p : ℝ) / (d' : ℝ)) * ((d' : ℝ)⁻¹) ^ 2 ≤ (p : ℝ) ^ 3 / (D : ℝ) :=
        (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1_r))).trans
          (div_le_div₀ (by positivity) hp_le_cube hD_pos hD_le_d')
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hle2 (by positivity))
    nlinarith [htr1, htr2, htr3, htr4,
      show (0 : ℝ) ≤ (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) by positivity]
  let K : ℝ := 640 * (279936010 : ℝ) ^ m
  have hsqrtUV : Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
      K * ((p : ℝ) ^ 2 / (D : ℝ)) := by
    have hprod := mul_le_mul hU hV (variance_nonneg _ _) (by positivity)
    rw [show (K * ((p : ℝ) / (D : ℝ))) * (K * ((p : ℝ) ^ 3 / (D : ℝ))) =
      (K * ((p : ℝ) ^ 2 / (D : ℝ))) ^ 2 by ring] at hprod
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hstep2b : Var[fun A ↦ ∫ G, gramTraceSq (A * (s • G)) ∂(stdGaussianMatrix d_m d'); μ] ≤
      9 * K * ((p : ℝ) ^ 3 / (D : ℝ)) := by
    have hfn : (fun A : Matrix (Fin p) (Fin d_m) ℝ ↦
        ∫ G, gramTraceSq (A * (s • G)) ∂(stdGaussianMatrix d_m d')) =
        fun A ↦ s ^ 4 * (2 * (d' : ℝ) * ((Aᵀ * A) ^ 2).trace +
          (d' : ℝ) ^ 2 * ((Aᵀ * A).trace) ^ 2) :=
      funext fun A ↦ integral_gramTraceSq_right_scaled hp_dm A s
    rw [hfn, variance_const_mul, show (s ^ 4) ^ 2 = s ^ 8 by ring]
    have h2b := mul_le_mul_of_nonneg_left (variance_step2b_gram_le d' μ hmb.1 hmb.2.1)
      (by positivity : 0 ≤ s ^ 8)
    refine h2b.trans ?_
    rw [hs8]
    have hT1 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 2 * Var[schattenFourPow; μ]) ≤
        4 * K * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 2 * Var[schattenFourPow; μ]) ≤
          ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 2 * (K * ((p : ℝ) / (D : ℝ)))) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 2 * (K * ((p : ℝ) / (D : ℝ)))) =
          ((d' : ℝ)⁻¹) ^ 2 * (4 * K * ((p : ℝ) / (D : ℝ))) := by field_simp [hd'_pos.ne']
      have h3 : ((d' : ℝ)⁻¹) ^ 2 * (4 * K * ((p : ℝ) / (D : ℝ))) ≤ 4 * K * ((p : ℝ) / (D : ℝ)) :=
        mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq1_r))
      exact h1.trans (h2 ▸ h3.trans (by gcongr))
    have hT2 : ((d' : ℝ) ^ 4)⁻¹ * ((d' : ℝ) ^ 4 * Var[gramTraceSq; μ]) ≤
        K * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hd'_pos 4).ne', one_mul]; exact hV
    have hT3 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 3 *
        Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ])) ≤
        4 * K * ((p : ℝ) ^ 3 / (D : ℝ)) := by
      have h1 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 3 *
          Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ])) ≤
          ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 3 * (K * ((p : ℝ) ^ 2 / (D : ℝ)))) := by gcongr
      have h2 : ((d' : ℝ) ^ 4)⁻¹ * (4 * (d' : ℝ) ^ 3 * (K * ((p : ℝ) ^ 2 / (D : ℝ)))) =
          (d' : ℝ)⁻¹ * (4 * K * ((p : ℝ) ^ 2 / (D : ℝ))) := by field_simp [hd'_pos.ne']
      have h3 : (d' : ℝ)⁻¹ * (4 * K * ((p : ℝ) ^ 2 / (D : ℝ))) ≤
          4 * K * ((p : ℝ) ^ 2 / (D : ℝ)) :=
        mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hq1_r)
      exact h1.trans (h2 ▸ h3.trans (by gcongr))
    rw [mul_add, mul_add]; linarith
  rw [variance_map_mul_right_scaled_eq μ s continuous_gramTraceSq hnext_mem]
  have hpow : (279936000 : ℝ) ^ m ≤ (279936010 : ℝ) ^ m := by gcongr; norm_num
  have h10 : (10 : ℝ) ≤ (279936010 : ℝ) := by norm_num
  have hx : 0 ≤ (p : ℝ) ^ 3 / (D : ℝ) := by positivity
  calc (∫ A, Var[fun G ↦ gramTraceSq (A * (s • G)); stdGaussianMatrix d_m d'] ∂μ) +
        Var[fun A ↦ ∫ G, gramTraceSq (A * (s • G)) ∂(stdGaussianMatrix d_m d'); μ]
      ≤ 640 * (279936000 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) +
          9 * K * ((p : ℝ) ^ 3 / (D : ℝ)) := add_le_add hstep2a hstep2b
    _ ≤ 640 * (279936010 : ℝ) ^ m * ((p : ℝ) ^ 3 / (D : ℝ)) +
          9 * (640 * (279936010 : ℝ) ^ m) * ((p : ℝ) ^ 3 / (D : ℝ)) := by gcongr
    _ = 640 * (10 * (279936010 : ℝ) ^ m) * ((p : ℝ) ^ 3 / (D : ℝ)) := by ring
    _ ≤ 640 * ((279936010 : ℝ) * (279936010 : ℝ) ^ m) * ((p : ℝ) ^ 3 / (D : ℝ)) := by gcongr
    _ = 640 * (279936010 : ℝ) ^ (m + 1) * ((p : ℝ) ^ 3 / (D : ℝ)) := by ring

private lemma coupled_recurrence_prefix {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0)
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) :
    let D : ℕ := Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin (k + 1) ↦ d ⟨i.1 + 1, by omega⟩
    ∀ (m : ℕ) (hm : m ≤ k + 1),
      Var[schattenFourPow; normalizedPrefixProdLaw (prefixDims d hm)] ≤
          640 * (279936010 : ℝ) ^ m * ((d 0 : ℝ) / (D : ℝ)) ∧
        Var[gramTraceSq; normalizedPrefixProdLaw (prefixDims d hm)] ≤
          640 * (279936010 : ℝ) ^ m * ((d 0 : ℝ) ^ 3 / (D : ℝ)) ∧
        (∫ A, trGram4 A ∂(normalizedPrefixProdLaw (prefixDims d hm))) ≤
          (279936000 : ℝ) ^ m * (d 0 : ℝ) ∧
        (∫ A, trGram2Sq A ∂(normalizedPrefixProdLaw (prefixDims d hm))) ≤
          (279936000 : ℝ) ^ m * (d 0 : ℝ) ^ 2 ∧
        (∫ A, trGramMix A ∂(normalizedPrefixProdLaw (prefixDims d hm))) ≤
          (279936000 : ℝ) ^ m * (d 0 : ℝ) ^ 2 ∧
        (∫ A, trGram1Sq2 A ∂(normalizedPrefixProdLaw (prefixDims d hm))) ≤
          (279936000 : ℝ) ^ m * (d 0 : ℝ) ^ 3 := by
  let Dnat : ℕ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (k + 1) ↦ d ⟨i.1 + 1, by omega⟩
  obtain ⟨hD1, hDmax, hDle⟩ := min_intermediate_bounds d hp1 hd_ge
  have hp_pos : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hp1
  intro _ m
  induction m with
  | zero =>
      intro hm
      let d0 : Fin 1 → ℕ := prefixDims d hm
      let oneM : Matrix (Fin (d0 0)) (Fin (d0 0)) ℝ := 1
      have hdirac : normalizedPrefixProdLaw d0 = Measure.dirac oneM := by
        rw [show normalizedPrefixProdLaw d0 =
          (stdGaussianChainMeasure 0 d0).map (normalizedPrefixProd d0) from rfl]
        have hfn : normalizedPrefixProd d0 = fun _ ↦ oneM :=
          funext fun G ↦ normalizedPrefixProd_zero d0 G
        rw [hfn, Measure.map_const, measure_univ, one_smul]
      have hd0 : (d0 0 : ℝ) = (d 0 : ℝ) := rfl
      have h1 : (oneMᵀ * oneM).trace = (d 0 : ℝ) := by simp [oneM, Matrix.trace, hd0]
      have h2 : ((oneMᵀ * oneM) ^ 2).trace = (d 0 : ℝ) := by simp [oneM, Matrix.trace, hd0]
      have h4 : ((oneMᵀ * oneM) ^ 4).trace = (d 0 : ℝ) := by simp [oneM, Matrix.trace, hd0]
      have hsm4 : StronglyMeasurable (trGram4 (p := d0 0) (q := d0 0)) :=
        ((continuous_trace_pow 4).comp
          (continuous_id.matrix_transpose.matrix_mul continuous_id)).stronglyMeasurable
      have hsm22 : StronglyMeasurable (trGram2Sq (p := d0 0) (q := d0 0)) :=
        (((continuous_trace_pow 2).comp
          (continuous_id.matrix_transpose.matrix_mul continuous_id)).pow 2).stronglyMeasurable
      have hsmMix : StronglyMeasurable (trGramMix (p := d0 0) (q := d0 0)) :=
        ((continuous_gram_trace.mul ((continuous_trace_pow 2).comp
          (continuous_id.matrix_transpose.matrix_mul continuous_id)).sqrt).mul
          ((continuous_trace_pow 4).comp
            (continuous_id.matrix_transpose.matrix_mul continuous_id)).sqrt).stronglyMeasurable
      have hsm12 : StronglyMeasurable (trGram1Sq2 (p := d0 0) (q := d0 0)) :=
        ((continuous_gram_trace.pow 2).mul
          ((continuous_trace_pow 2).comp
            (continuous_id.matrix_transpose.matrix_mul continuous_id))).stronglyMeasurable
      change Var[schattenFourPow; normalizedPrefixProdLaw d0] ≤ _ ∧
        Var[gramTraceSq; normalizedPrefixProdLaw d0] ≤ _ ∧
        (∫ A : Matrix (Fin (d0 0)) (Fin (d0 0)) ℝ, trGram4 A ∂(normalizedPrefixProdLaw d0)) ≤ _ ∧
        (∫ A : Matrix (Fin (d0 0)) (Fin (d0 0)) ℝ, trGram2Sq A ∂(normalizedPrefixProdLaw d0)) ≤ _ ∧
        (∫ A : Matrix (Fin (d0 0)) (Fin (d0 0)) ℝ, trGramMix A ∂(normalizedPrefixProdLaw d0)) ≤ _ ∧
        (∫ A : Matrix (Fin (d0 0)) (Fin (d0 0)) ℝ, trGram1Sq2 A ∂(normalizedPrefixProdLaw d0)) ≤ _
      rw [hdirac, variance_dirac, variance_dirac,
        integral_dirac' _ _ hsm4, integral_dirac' _ _ hsm22,
        integral_dirac' _ _ hsmMix, integral_dirac' _ _ hsm12]
      refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
      · simp [trGram4, h4]
      · simp [trGram2Sq, h2]
      · simp only [pow_zero, one_mul, trGramMix, h1, h2, h4]
        rw [mul_assoc, Real.mul_self_sqrt hp_pos.le, sq]
      · simp [trGram1Sq2, h1, h2]; ring_nf; rfl
  | succ m ih =>
      intro hm
      have hm_le : m ≤ k + 1 := Nat.le_of_succ_le hm
      obtain ⟨ihU, ihV, ih4, ih22, ihMix, ih12⟩ := ih hm_le
      have hprob : IsProbabilityMeasure (normalizedPrefixProdLaw (prefixDims d hm_le)) :=
        instIsProbabilityMeasure_normalizedPrefixProdLaw (prefixDims d hm_le)
      have hpush : (((normalizedPrefixProdLaw (prefixDims d hm_le)).prod
          (stdGaussianMatrix (prefixDims d hm_le (Fin.last m))
            (prefixDims d hm (Fin.last (m + 1))))).map
          (fun x ↦ x.1 * (((Real.sqrt (prefixDims d hm (Fin.last (m + 1)) : ℝ))⁻¹) • x.2))) =
          normalizedPrefixProdLaw (prefixDims d hm) :=
        map_prod_normalizedPrefixProdLaw_step (prefixDims d hm)
      have hmb := memLp_trace_moment_bundle fun i j r hr ↦
        memLp_entry_normalizedPrefixProdLaw (prefixDims d hm_le) i j r hr
      have hnext_entry : ∀ i j (r : ℝ≥0), 0 < r →
          MemLp (fun A : Matrix (Fin (prefixDims d hm_le 0))
            (Fin (prefixDims d hm (Fin.last (m + 1)))) ℝ ↦ A i j) r
            (((normalizedPrefixProdLaw (prefixDims d hm_le)).prod
              (stdGaussianMatrix (prefixDims d hm_le (Fin.last m))
                (prefixDims d hm (Fin.last (m + 1))))).map
              (fun x ↦ x.1 * (((Real.sqrt (prefixDims d hm (Fin.last (m + 1)) : ℝ))⁻¹) • x.2))) :=
        fun i j r hr ↦ by
          have h := memLp_entry_normalizedPrefixProdLaw (prefixDims d hm) i j r hr
          exact show MemLp _ r (((normalizedPrefixProdLaw _).prod _).map _) from hpush.symm ▸ h
      have hmb_next := memLp_trace_moment_bundle hnext_entry
      have hp_le_dm : prefixDims d hm_le 0 ≤ prefixDims d hm_le (Fin.last m) := by
        rcases m with _ | m'
        · exact le_rfl
        · exact (le_max_left _ _).trans (hd_ge ⟨m', by omega⟩)
      have hp_le_d' : prefixDims d hm_le 0 ≤ prefixDims d hm (Fin.last (m + 1)) :=
        (le_max_left _ _).trans (hd_ge ⟨m, by omega⟩)
      have hD_le_d' : Dnat ≤ prefixDims d hm (Fin.last (m + 1)) := hDle ⟨m, by omega⟩
      have htr := @coupled_step_trace_moments (prefixDims d hm_le 0)
        (prefixDims d hm_le (Fin.last m)) (prefixDims d hm (Fin.last (m + 1))) m
        hp1 hp_le_dm hp_le_d' (normalizedPrefixProdLaw (prefixDims d hm_le)) hprob
        ⟨hmb.2.2.1, hmb.2.2.2.1, hmb.2.2.2.2.1, hmb.2.2.2.2.2⟩ ih4 ih22 ihMix ih12 hnext_entry
      have hU := @coupled_step_U_le (prefixDims d hm_le 0)
        (prefixDims d hm_le (Fin.last m)) (prefixDims d hm (Fin.last (m + 1))) Dnat m
        hp1 hD1 hp_le_dm hp_le_d' hD_le_d' (normalizedPrefixProdLaw (prefixDims d hm_le)) hprob
        hmb ihU ihV ih4 ih22 ihMix ih12 hmb_next.1
      have hV := @coupled_step_V_le (prefixDims d hm_le 0)
        (prefixDims d hm_le (Fin.last m)) (prefixDims d hm (Fin.last (m + 1))) Dnat m
        hp1 hD1 hp_le_dm hp_le_d' hD_le_d' (normalizedPrefixProdLaw (prefixDims d hm_le)) hprob
        hmb ihU ihV ih4 ih22 ihMix ih12 hmb_next.2.1
      rw [← hpush]
      exact ⟨hU, hV, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩

/-- **Lemma 2 (`lowerbound.tex:28-33`, Section 4.2)**:
for $r = k + 2 \ge 2$ normalized Gaussian matrices with dimensions
$d : \mathrm{Fin}(k + 3) \to \mathbb{N}$ satisfying $p = d_0 \ge 1$, $q = d_{k+2} \ge 1$, and
$\max(p, q) \le d_i$ for all $1 \le i \le k + 1$,
$$\mathrm{Var}\!\left(\mathrm{tr}((A_r^\top A_r)^2)\right)
\le (279936010)^{k + 2} \frac{p^3 q + p q^3}{d_1^4}.$$
Note that neither $d_1 = d_{r-1}$ nor $q \ge p$ is required. -/
theorem variance_schattenFourPow_normalizedGaussianProduct_le {k : ℕ} (d : Fin (k + 3) → ℕ)
    (hp1 : 1 ≤ d 0) (hq1 : 1 ≤ d (Fin.last (k + 2)))
    (hd_ge : ∀ i : Fin (k + 1), max (d 0) (d (Fin.last (k + 2))) ≤ d ⟨i.1 + 1, by omega⟩) :
    Var[schattenFourPow; normalizedGaussianProductLaw d] ≤
      (279936010 : ℝ) ^ (k + 2) *
        ((d 0 : ℝ) ^ 3 * (d (Fin.last (k + 2)) : ℝ) +
          (d 0 : ℝ) * (d (Fin.last (k + 2)) : ℝ) ^ 3) / (d 1 : ℝ) ^ 4 := by
  let Dnat : ℕ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (k + 1) ↦ d ⟨i.1 + 1, by omega⟩
  obtain ⟨hD1, hDmax, _⟩ := min_intermediate_bounds d hp1 hd_ge
  obtain ⟨hU, hV, h4, h22, hMix, h12⟩ := coupled_recurrence_prefix d hp1 hd_ge (k + 1) le_rfl
  let μ := normalizedPrefixProdLaw (prefixDims d (le_refl (k + 1)))
  have _ : IsProbabilityMeasure μ := instIsProbabilityMeasure_normalizedPrefixProdLaw _
  let s : ℝ := (Real.sqrt (d 1 : ℝ))⁻¹
  have hpush : ((μ.prod (stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
      (d (Fin.last (k + 2))))).map (fun x ↦ x.1 * (s • x.2))) =
      normalizedGaussianProductLaw d :=
    map_prod_normalizedGaussianProductLaw d
  have hp_le_dprev : prefixDims d (le_refl (k + 1)) 0 ≤
      prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)) :=
    (le_max_left _ _).trans (hd_ge (Fin.last k))
  have hq_le_D : (d (Fin.last (k + 2)) : ℝ) ≤ (Dnat : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hDmax
  have hD_pos : (0 : ℝ) < (Dnat : ℝ) := by exact_mod_cast hD1
  have hd1_ge_1 : 1 ≤ d 1 := hp1.trans ((le_max_left _ _).trans (hd_ge ⟨0, by omega⟩))
  have hd1_pos : (0 : ℝ) < (d 1 : ℝ) := by exact_mod_cast hd1_ge_1
  have hq_ge_1 : (1 : ℝ) ≤ (d (Fin.last (k + 2)) : ℝ) := by exact_mod_cast hq1
  let pr : ℝ := (d 0 : ℝ)
  let qr : ℝ := (d (Fin.last (k + 2)) : ℝ)
  have hs4 : s ^ 4 = ((d 1 : ℝ) ^ 2)⁻¹ := by
    dsimp [s]
    rw [inv_pow, show (Real.sqrt (d 1 : ℝ)) ^ 4 = ((Real.sqrt (d 1 : ℝ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt hd1_pos.le]
  have hs8 : s ^ 8 = ((d 1 : ℝ) ^ 4)⁻¹ := by
    rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, hs4, inv_pow, ← pow_mul]
  have hmb := memLp_trace_moment_bundle fun i j r hr ↦
    memLp_entry_normalizedPrefixProdLaw (prefixDims d (le_refl (k + 1))) i j r hr
  have hm_meas : Measurable (fun x :
      Matrix (Fin (prefixDims d (le_refl (k + 1)) 0))
        (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))) ℝ ×
      Matrix (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1))))
        (Fin (d (Fin.last (k + 2)))) ℝ ↦ x.1 * (s • x.2)) :=
    (continuous_fst.matrix_mul ((continuous_const_smul s).comp continuous_snd)).measurable
  have hnext_mem : MemLp (schattenFourPow (p := prefixDims d (le_refl (k + 1)) 0)
      (q := d (Fin.last (k + 2)))) 2
      ((μ.prod (stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
        (d (Fin.last (k + 2))))).map (fun x ↦ x.1 * (s • x.2))) :=
    show MemLp _ 2 ((μ.prod _).map _) from
      hpush.symm ▸ memLp_schattenFourPow_normalizedGaussianProductLaw d
  have hU_mem_prod : MemLp (fun x :
      Matrix (Fin (prefixDims d (le_refl (k + 1)) 0))
        (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))) ℝ ×
      Matrix (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1))))
        (Fin (d (Fin.last (k + 2)))) ℝ ↦
      schattenFourPow (x.1 * (s • x.2))) 2
      (μ.prod (stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
        (d (Fin.last (k + 2))))) :=
    (memLp_map_measure_iff continuous_schattenFourPow.aestronglyMeasurable
      hm_meas.aemeasurable).mp hnext_mem
  have hint_U_outer : Integrable (fun A : Matrix (Fin (prefixDims d (le_refl (k + 1)) 0))
      (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))) ℝ ↦
      s ^ 8 * 160 * (qr ^ 3 * trGram4 A + qr ^ 2 * trGram2Sq A +
        qr ^ 2 * trGramMix A + qr * trGram1Sq2 A)) μ :=
    ((((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _)).fun_add
      (hmb.2.2.2.2.1.const_mul _)).fun_add (hmb.2.2.2.2.2.const_mul _)).const_mul _
  have htwo_sq : 2 * pr ^ 2 * qr ^ 2 ≤ pr ^ 3 * qr + pr * qr ^ 3 := by
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (d 0))
      (Nat.cast_nonneg (d (Fin.last (k + 2))))) (sq_nonneg (pr - qr))]
  have hstep1a : ∫ A, Var[fun G ↦ schattenFourPow (A * (s • G));
      stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
        (d (Fin.last (k + 2)))] ∂μ ≤
      320 * (279936000 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) / (d 1 : ℝ) ^ 4 := by
    refine (integral_mono (integrable_variance_prod_right hU_mem_prod) hint_U_outer fun A ↦
      variance_schattenFourPow_right_scaled_le hp_le_dprev A s).trans ?_
    rw [integral_const_mul, integral_add
        (((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _)).fun_add
          (hmb.2.2.2.2.1.const_mul _)) (hmb.2.2.2.2.2.const_mul _),
      integral_add ((hmb.2.2.1.const_mul _).fun_add (hmb.2.2.2.1.const_mul _))
        (hmb.2.2.2.2.1.const_mul _),
      integral_add (hmb.2.2.1.const_mul _) (hmb.2.2.2.1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hs8,
      mul_assoc, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hd1_pos 4).le
    have hs1 : qr ^ 3 * ∫ A, trGram4 A ∂μ ≤
        (279936000 : ℝ) ^ (k + 1) * (pr * qr ^ 3) := by
      calc qr ^ 3 * ∫ A, trGram4 A ∂μ
          ≤ qr ^ 3 * ((279936000 : ℝ) ^ (k + 1) * pr) := by gcongr
        _ = (279936000 : ℝ) ^ (k + 1) * (pr * qr ^ 3) := by ring
    have hs2 : qr ^ 2 * ∫ A, trGram2Sq A ∂μ ≤
        (279936000 : ℝ) ^ (k + 1) * (pr ^ 2 * qr ^ 2) := by
      calc qr ^ 2 * ∫ A, trGram2Sq A ∂μ
          ≤ qr ^ 2 * ((279936000 : ℝ) ^ (k + 1) * pr ^ 2) := by gcongr
        _ = (279936000 : ℝ) ^ (k + 1) * (pr ^ 2 * qr ^ 2) := by ring
    have hs3 : qr ^ 2 * ∫ A, trGramMix A ∂μ ≤
        (279936000 : ℝ) ^ (k + 1) * (pr ^ 2 * qr ^ 2) := by
      calc qr ^ 2 * ∫ A, trGramMix A ∂μ
          ≤ qr ^ 2 * ((279936000 : ℝ) ^ (k + 1) * pr ^ 2) := by gcongr
        _ = (279936000 : ℝ) ^ (k + 1) * (pr ^ 2 * qr ^ 2) := by ring
    have hs4' : qr * ∫ A, trGram1Sq2 A ∂μ ≤
        (279936000 : ℝ) ^ (k + 1) * (pr ^ 3 * qr) := by
      calc qr * ∫ A, trGram1Sq2 A ∂μ
          ≤ qr * ((279936000 : ℝ) ^ (k + 1) * pr ^ 3) := by gcongr
        _ = (279936000 : ℝ) ^ (k + 1) * (pr ^ 3 * qr) := by ring
    have hsum : 160 * (qr ^ 3 * ∫ A, trGram4 A ∂μ + qr ^ 2 * ∫ A, trGram2Sq A ∂μ +
        qr ^ 2 * ∫ A, trGramMix A ∂μ + qr * ∫ A, trGram1Sq2 A ∂μ) ≤
        160 * ((279936000 : ℝ) ^ (k + 1) * (pr * qr ^ 3 + 2 * pr ^ 2 * qr ^ 2 + pr ^ 3 * qr)) := by
      linarith [hs1, hs2, hs3, hs4']
    refine hsum.trans ?_
    calc 160 * ((279936000 : ℝ) ^ (k + 1) * (pr * qr ^ 3 + 2 * pr ^ 2 * qr ^ 2 + pr ^ 3 * qr))
        ≤ 160 * ((279936000 : ℝ) ^ (k + 1) * (2 * (pr ^ 3 * qr + pr * qr ^ 3))) := by
          gcongr; linarith
      _ = 320 * (279936000 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) := by ring
  let K : ℝ := 640 * (279936010 : ℝ) ^ (k + 1)
  have hsqrtUV : Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
      K * (pr ^ 2 / (Dnat : ℝ)) := by
    have hprod := mul_le_mul hU hV (variance_nonneg _ _) (by positivity)
    rw [show (K * (pr / (Dnat : ℝ))) * (K * (pr ^ 3 / (Dnat : ℝ))) =
      (K * (pr ^ 2 / (Dnat : ℝ))) ^ 2 by ring] at hprod
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hstep1b : Var[fun A ↦ ∫ G, schattenFourPow (A * (s • G))
      ∂(stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
        (d (Fin.last (k + 2)))); μ] ≤
      6 * K * (pr ^ 3 * qr + pr * qr ^ 3) / (d 1 : ℝ) ^ 4 := by
    have hfn : (fun A : Matrix (Fin (prefixDims d (le_refl (k + 1)) 0))
        (Fin (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))) ℝ ↦
        ∫ G, schattenFourPow (A * (s • G))
          ∂(stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
            (d (Fin.last (k + 2))))) =
        fun A ↦ s ^ 4 * (qr * (qr + 1) * ((Aᵀ * A) ^ 2).trace + qr * ((Aᵀ * A).trace) ^ 2) :=
      funext fun A ↦ integral_schattenFourPow_right_scaled hp_le_dprev A s
    rw [hfn, variance_const_mul, show (s ^ 4) ^ 2 = s ^ 8 by ring]
    have h1b := mul_le_mul_of_nonneg_left
      (variance_step1b_gram_le (d (Fin.last (k + 2))) μ hmb.1 hmb.2.1)
      (by positivity : 0 ≤ s ^ 8)
    refine h1b.trans ?_
    rw [hs8, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hd1_pos 4).le
    have hqD : qr / (Dnat : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hq_le_D
    have hT1 : qr ^ 2 * (qr + 1) ^ 2 * Var[schattenFourPow; μ] ≤ K * (4 * pr * qr ^ 3) := by
      have h1 : qr ^ 2 * (qr + 1) ^ 2 * Var[schattenFourPow; μ] ≤
          qr ^ 2 * (2 * qr) ^ 2 * (K * (pr / (Dnat : ℝ))) :=
        mul_le_mul (by gcongr; linarith) hU (variance_nonneg _ _) (by positivity)
      have h2 : qr ^ 2 * (2 * qr) ^ 2 * (K * (pr / (Dnat : ℝ))) =
          (qr / (Dnat : ℝ)) * (K * (4 * pr * qr ^ 3)) := by ring
      exact h1.trans (h2 ▸ mul_le_of_le_one_left (by positivity) hqD)
    have hT2 : qr ^ 2 * Var[gramTraceSq; μ] ≤ K * (pr ^ 3 * qr) := by
      have h1 : qr ^ 2 * Var[gramTraceSq; μ] ≤ qr ^ 2 * (K * (pr ^ 3 / (Dnat : ℝ))) := by gcongr
      have h2 : qr ^ 2 * (K * (pr ^ 3 / (Dnat : ℝ))) =
          (qr / (Dnat : ℝ)) * (K * (pr ^ 3 * qr)) := by ring
      exact h1.trans (h2 ▸ mul_le_of_le_one_left (by positivity) hqD)
    have hT3 : 2 * qr ^ 2 * (qr + 1) *
        Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
        K * (2 * (pr ^ 3 * qr + pr * qr ^ 3)) := by
      have h1 : 2 * qr ^ 2 * (qr + 1) *
          Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
          2 * qr ^ 2 * (2 * qr) * (K * (pr ^ 2 / (Dnat : ℝ))) :=
        mul_le_mul (by gcongr; linarith) hsqrtUV (Real.sqrt_nonneg _) (by positivity)
      have h2 : 2 * qr ^ 2 * (2 * qr) * (K * (pr ^ 2 / (Dnat : ℝ))) =
          (qr / (Dnat : ℝ)) * (K * (4 * pr ^ 2 * qr ^ 2)) := by ring
      have h3 : (qr / (Dnat : ℝ)) * (K * (4 * pr ^ 2 * qr ^ 2)) ≤
          K * (4 * pr ^ 2 * qr ^ 2) := mul_le_of_le_one_left (by positivity) hqD
      have h4 : K * (4 * pr ^ 2 * qr ^ 2) ≤ K * (2 * (pr ^ 3 * qr + pr * qr ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith [htwo_sq]) (by positivity)
      exact h1.trans (h2 ▸ h3.trans h4)
    have hsumT : qr ^ 2 * (qr + 1) ^ 2 * Var[schattenFourPow; μ] +
        qr ^ 2 * Var[gramTraceSq; μ] +
        2 * qr ^ 2 * (qr + 1) * Real.sqrt (Var[schattenFourPow; μ] * Var[gramTraceSq; μ]) ≤
        6 * K * (pr ^ 3 * qr + pr * qr ^ 3) := by
      have hprqr : 0 ≤ K * (pr ^ 3 * qr) := by positivity
      have hprqr3 : 0 ≤ K * (pr * qr ^ 3) := by positivity
      linarith [hT1, hT2, hT3]
    exact hsumT
  have hvar_eq : Var[schattenFourPow; normalizedGaussianProductLaw d] =
      Var[schattenFourPow (p := prefixDims d (le_refl (k + 1)) 0) (q := d (Fin.last (k + 2)));
        ((μ.prod (stdGaussianMatrix (prefixDims d (le_refl (k + 1)) (Fin.last (k + 1)))
          (d (Fin.last (k + 2))))).map (fun x ↦ x.1 * (s • x.2)))] := by
    congr 1; exact hpush.symm
  rw [hvar_eq, variance_map_mul_right_scaled_eq μ s continuous_schattenFourPow hnext_mem]
  refine (add_le_add hstep1a hstep1b).trans ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hd1_pos 4).le
  have hpow : (279936000 : ℝ) ^ (k + 1) ≤ (279936010 : ℝ) ^ (k + 1) := by gcongr; norm_num
  have hnum : (4160 : ℝ) ≤ (279936010 : ℝ) := by norm_num
  have hxy : 0 ≤ pr ^ 3 * qr + pr * qr ^ 3 := by positivity
  calc 320 * (279936000 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) +
        6 * K * (pr ^ 3 * qr + pr * qr ^ 3)
      ≤ 320 * (279936010 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) +
          6 * (640 * (279936010 : ℝ) ^ (k + 1)) * (pr ^ 3 * qr + pr * qr ^ 3) := by gcongr
    _ = 4160 * (279936010 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) := by ring
    _ ≤ (279936010 : ℝ) * (279936010 : ℝ) ^ (k + 1) * (pr ^ 3 * qr + pr * qr ^ 3) := by gcongr
    _ = (279936010 : ℝ) ^ (k + 2) * (pr ^ 3 * qr + pr * qr ^ 3) := by ring

end CoupledVarianceRecurrence

end Papers.arxiv_2108_09887

end
