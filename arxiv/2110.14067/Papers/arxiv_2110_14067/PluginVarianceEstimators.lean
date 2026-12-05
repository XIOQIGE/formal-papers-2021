/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.YuleWalker

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Plug-In Influence Sequences, Lag-Window Variance Estimators, and Measurability

Defines the plug-in empirical influence sequences and lag-window covariance estimators for sample
autocovariances (`sampleAutocovVarEst`), sample autocorrelations (`sampleAutocorrInfluence`,
`sampleAutocorrVarEst`), and Yule–Walker AR($p$) coefficients (`sampleARInfluence`,
`sampleARVarEst`), and proves their Borel measurability (`measurable_matrixMoorePenrose_apply` and
estimator measurability theorems) for `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».sampleAutocovVarEst`,
  `Papers.«arxiv-2110.14067».sampleAutocorrInfluence`,
  `Papers.«arxiv-2110.14067».sampleAutocorrVarEst`,
  `Papers.«arxiv-2110.14067».sampleARInfluence`,
  `Papers.«arxiv-2110.14067».sampleARVarEst`
* `Papers.«arxiv-2110.14067».measurable_matrixMoorePenrose_apply`,
  `Papers.«arxiv-2110.14067».measurable_sampleAutocovLag_of`,
  `Papers.«arxiv-2110.14067».measurable_sampleAutocovVarEst`,
  `Papers.«arxiv-2110.14067».measurable_sampleAutocorrInfluence`,
  `Papers.«arxiv-2110.14067».measurable_sampleAutocorrVarEst`,
  `Papers.«arxiv-2110.14067».measurable_arLinearizationCol_entry`,
  `Papers.«arxiv-2110.14067».measurable_sampleARInfluence`,
  `Papers.«arxiv-2110.14067».measurable_sampleARVarEst`

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\eqref{eq.sigmaX}`, `\eqref{eq.def_autocorr}`, `\eqref{eq.sigmaCorr}`, `\eqref{eq.defZHAT}`,
  and `\eqref{eq.third}` (`Arxiv.tex:729-775`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory Real
open scoped Matrix NNReal RealInnerProductSpace Topology

/-! ### Section 1: Plug-In Influence Sequences and Lag-Window Variance Estimators -/

/-- Plug-in lag-window covariance estimator for sample autocovariances (`\eqref{eq.sigmaX}`). -/
noncomputable def sampleAutocovVarEst (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
    K (((i₁ : ℝ) - (i₂ : ℝ)) / k) *
      (X (i₁ : ℤ) * X ((i₁ : ℤ) - (j₁ : ℤ)) - sampleAutocovLag X T j₁) *
      (X (i₂ : ℤ) * X ((i₂ : ℤ) - (j₂ : ℤ)) - sampleAutocovLag X T j₂)

lemma sampleAutocovVarEst_def (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) :
    sampleAutocovVarEst K k X T j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) *
          (X (i₁ : ℤ) * X ((i₁ : ℤ) - (j₁ : ℤ)) - sampleAutocovLag X T j₁) *
          (X (i₂ : ℤ) * X ((i₂ : ℤ) - (j₂ : ℤ)) - sampleAutocovLag X T j₂) := by rfl

@[simp, grind =]
lemma sampleAutocovVarEst_apply (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) :
    sampleAutocovVarEst K k X T j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) *
          (X (i₁ : ℤ) * X ((i₁ : ℤ) - (j₁ : ℤ)) - sampleAutocovLag X T j₁) *
          (X (i₂ : ℤ) * X ((i₂ : ℤ) - (j₂ : ℤ)) - sampleAutocovLag X T j₂) := by rfl

/-- Plug-in empirical influence sequence for sample autocorrelations (`\eqref{eq.def_autocorr}`). -/
noncomputable def sampleAutocorrInfluence (X : ℤ → ℝ) (T j : ℕ) (i : ℤ) : ℝ :=
  -(sampleAutocovLag X T j / (sampleAutocovLag X T 0) ^ 2) *
      ((X i) ^ 2 - sampleAutocovLag X T 0) +
    (1 / sampleAutocovLag X T 0) * (X i * X (i - (j : ℤ)) - sampleAutocovLag X T j)

lemma sampleAutocorrInfluence_def (X : ℤ → ℝ) (T j : ℕ) (i : ℤ) :
    sampleAutocorrInfluence X T j i =
      -(sampleAutocovLag X T j / (sampleAutocovLag X T 0) ^ 2) *
          ((X i) ^ 2 - sampleAutocovLag X T 0) +
        (1 / sampleAutocovLag X T 0) * (X i * X (i - (j : ℤ)) - sampleAutocovLag X T j) := by rfl

@[simp, grind =]
lemma sampleAutocorrInfluence_apply (X : ℤ → ℝ) (T j : ℕ) (i : ℤ) :
    sampleAutocorrInfluence X T j i =
      -(sampleAutocovLag X T j / (sampleAutocovLag X T 0) ^ 2) *
          ((X i) ^ 2 - sampleAutocovLag X T 0) +
        (1 / sampleAutocovLag X T 0) * (X i * X (i - (j : ℤ)) - sampleAutocovLag X T j) := by rfl

/-- Plug-in lag-window covariance estimator for sample autocorrelations (`\eqref{eq.sigmaCorr}`). -/
noncomputable def sampleAutocorrVarEst (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
    K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleAutocorrInfluence X T j₁ (i₁ : ℤ) *
      sampleAutocorrInfluence X T j₂ (i₂ : ℤ)

lemma sampleAutocorrVarEst_def (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) :
    sampleAutocorrVarEst K k X T j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleAutocorrInfluence X T j₁ (i₁ : ℤ) *
          sampleAutocorrInfluence X T j₂ (i₂ : ℤ) := by rfl

@[simp, grind =]
lemma sampleAutocorrVarEst_apply (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T j₁ j₂ : ℕ) :
    sampleAutocorrVarEst K k X T j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁ + 1) T, ∑ i₂ ∈ Finset.Icc (j₂ + 1) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleAutocorrInfluence X T j₁ (i₁ : ℤ) *
          sampleAutocorrInfluence X T j₂ (i₂ : ℤ) := by rfl

/-- Plug-in empirical influence sequence for Yule–Walker AR($p$) coefficients
(`\eqref{eq.defZHAT}`). -/
noncomputable def sampleARInfluence (X : ℤ → ℝ) (T p : ℕ) (j : Fin p) (i : ℤ) : ℝ :=
  ∑ l : Fin (p + 1),
    arLinearizationCol p (matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T)))
        (lagCovVec p (sampleAutocovLag X T)) l j *
      (X i * X (i - (l.1 : ℤ)) - sampleAutocovLag X T l.1)

lemma sampleARInfluence_def (X : ℤ → ℝ) (T p : ℕ) (j : Fin p) (i : ℤ) :
    sampleARInfluence X T p j i =
      ∑ l : Fin (p + 1),
        arLinearizationCol p (matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T)))
            (lagCovVec p (sampleAutocovLag X T)) l j *
          (X i * X (i - (l.1 : ℤ)) - sampleAutocovLag X T l.1) := by rfl

@[simp, grind =]
lemma sampleARInfluence_apply (X : ℤ → ℝ) (T p : ℕ) (j : Fin p) (i : ℤ) :
    sampleARInfluence X T p j i =
      ∑ l : Fin (p + 1),
        arLinearizationCol p (matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T)))
            (lagCovVec p (sampleAutocovLag X T)) l j *
          (X i * X (i - (l.1 : ℤ)) - sampleAutocovLag X T l.1) := by rfl

/-- Plug-in lag-window covariance estimator for Yule–Walker AR($p$) coefficients
(`\eqref{eq.third}`; 0-indexed `j : Fin p` shifts `j + 1` in 1-indexed notation to `j.1 + 2`). -/
noncomputable def sampleARVarEst (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T p : ℕ)
    (j₁ j₂ : Fin p) : ℝ :=
  (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁.1 + 2) T, ∑ i₂ ∈ Finset.Icc (j₂.1 + 2) T,
    K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleARInfluence X T p j₁ (i₁ : ℤ) *
      sampleARInfluence X T p j₂ (i₂ : ℤ)

lemma sampleARVarEst_def (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T p : ℕ) (j₁ j₂ : Fin p) :
    sampleARVarEst K k X T p j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁.1 + 2) T, ∑ i₂ ∈ Finset.Icc (j₂.1 + 2) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleARInfluence X T p j₁ (i₁ : ℤ) *
          sampleARInfluence X T p j₂ (i₂ : ℤ) := by rfl

@[simp, grind =]
lemma sampleARVarEst_apply (K : ℝ → ℝ) (k : ℝ) (X : ℤ → ℝ) (T p : ℕ) (j₁ j₂ : Fin p) :
    sampleARVarEst K k X T p j₁ j₂ =
      (T : ℝ)⁻¹ * ∑ i₁ ∈ Finset.Icc (j₁.1 + 2) T, ∑ i₂ ∈ Finset.Icc (j₂.1 + 2) T,
        K (((i₁ : ℝ) - (i₂ : ℝ)) / k) * sampleARInfluence X T p j₁ (i₁ : ℤ) *
          sampleARInfluence X T p j₂ (i₂ : ℤ) := by rfl

/-! ### Section 2: Borel Measurability of Matrix Moore–Penrose and Plug-In Estimators -/

/-- Entrywise Borel measurability of `ω ↦ matrixMoorePenrose (M ω) i j` via Tikhonov
regularization `(Aᴴ * A + (n + 1)⁻¹ • 1)⁻¹ * Aᴴ → matrixMoorePenrose A`. -/
theorem measurable_matrixMoorePenrose_apply {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {M : Ω → Matrix (Fin p) (Fin p) ℝ} (hM : ∀ a b, Measurable fun ω ↦ M ω a b)
    (i₀ j₀ : Fin p) : Measurable (fun ω ↦ matrixMoorePenrose (M ω) i₀ j₀) := by
  let Tik : ℕ → (Fin p → Fin p → ℝ) → ℝ := fun n F ↦
    (((Matrix.of F)ᴴ * Matrix.of F + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *
      (Matrix.of F)ᴴ) i₀ j₀
  have hcOf : Continuous (Matrix.of : (Fin p → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) :=
    continuous_id
  have hTik_meas : ∀ n : ℕ, Measurable (Tik n) := fun n ↦ by
    let B : (Fin p → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
      fun F ↦ (Matrix.of F)ᴴ * Matrix.of F + ((n : ℝ) + 1)⁻¹ • 1
    have hcB : Continuous B := (hcOf.matrix_conjTranspose.mul hcOf).add continuous_const
    have hrew : Tik n = fun F ↦ ∑ k : Fin p, ((B F).det)⁻¹ * (B F).adjugate i₀ k * F j₀ k := by
      ext F
      simp only [Tik, B, Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
        smul_eq_mul, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    rw [hrew]
    exact Finset.measurable_sum _ fun k _ ↦ (hcB.matrix_det.measurable.inv.mul
      (((continuous_apply k).comp ((continuous_apply i₀).comp hcB.matrix_adjugate)).measurable)).mul
      ((measurable_pi_apply k).comp (measurable_pi_apply j₀))
  have hmp_meas : Measurable (fun F : Fin p → Fin p → ℝ ↦ matrixMoorePenrose (Matrix.of F) i₀ j₀) :=
    measurable_of_tendsto_metrizable hTik_meas (tendsto_pi_nhds.mpr fun F ↦ by
      set A : Matrix (Fin p) (Fin p) ℝ := Matrix.of F
      let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let S : Matrix (Fin p) (Fin p) ℝ := Aᴴ * A
      have hS : S.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
      let b := hS.eigenvectorBasis; let lam : Fin p → ℝ := hS.eigenvalues
      have hSb (i : Fin p) : Matrix.toEuclideanCLM (𝕜 := ℝ) S (b i) = lam i • b i :=
        WithLp.ofLp_injective 2 <| by
          rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]; exact hS.mulVec_eigenvectorBasis i
      have hS_inner (u v : EuclideanSpace ℝ (Fin p)) :
          ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ = ⟪L u, L v⟫ := by
        rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) S = L.adjoint.comp L by
          dsimp only [S, L]; rw [map_mul, Matrix.adjoint_toEuclideanCLM]; rfl,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have hlam_eq (i : Fin p) : lam i = ‖L (b i)‖ ^ 2 := by
        have h1 := hS_inner (b i) (b i)
        rw [hSb i, inner_smul_right, real_inner_self_eq_norm_sq (b i), b.orthonormal.1 i, one_pow,
          mul_one, real_inner_self_eq_norm_sq] at h1
        exact h1
      let y : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j₀ (1 : ℝ))
      set z := L.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y
      have hmp := L.isMoorePenroseInverse_moorePenrose (Submodule.isClosed_of_finiteDimensional _)
      have hnorm_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) S z = L.adjoint y :=
        ext_inner_left ℝ fun v ↦ by
          have hsym := hmp.isSymmetric_comp (L v) y
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hsym
          have happ : L ((L.moorePenrose (Submodule.isClosed_of_finiteDimensional _)) (L v)) =
            L v :=
            hmp.apply_apply_apply v
          rw [hS_inner, ← hsym, happ, ContinuousLinearMap.adjoint_inner_right]
      have htik_y (n : ℕ) :
          Matrix.toEuclideanCLM (𝕜 := ℝ)
              ((Aᴴ * A + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᴴ) y =
            ∑ i : Fin p, ((lam i + ((n : ℝ) + 1)⁻¹)⁻¹ * ⟪b i, L.adjoint y⟫) • b i := by
        set δ : ℝ := ((n : ℝ) + 1)⁻¹; have hδ : 0 < δ := by positivity
        set B : Matrix (Fin p) (Fin p) ℝ := S + δ • 1
        have hBH : B.IsHermitian := by
          ext r s
          simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
            star_trivial, smul_eq_mul, Matrix.one_apply, eq_comm (a := s) (b := r)]
          rw [show S s r = S r s by simpa using congrArg (fun Q ↦ Q r s) hS]
        have hB_unit : IsUnit B := (posDef_isUnit_opNorm_inv_le_of_coercive hBH hδ fun v ↦ by
          dsimp only [B]
          rw [map_add, map_smul, map_one, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
            inner_smul_right, hS_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          nlinarith [sq_nonneg ‖L v‖]).2.1
        have hB_inv_b (i : Fin p) :
            Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ (b i) = (lam i + δ)⁻¹ • b i := by
          have hpos : 0 < lam i + δ := by linarith [hlam_eq i, sq_nonneg ‖L (b i)‖]
          have hBb : Matrix.toEuclideanCLM (𝕜 := ℝ) B ((lam i + δ)⁻¹ • b i) = b i := by
            dsimp only [B]
            rw [ContinuousLinearMap.map_smul, map_add, map_smul, map_one, add_apply, hSb i,
              smul_apply, one_apply_eq_self, ← add_smul, smul_smul, inv_mul_cancel₀ hpos.ne',
              one_smul]
          calc Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ (b i)
              = (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) B)
                  ((lam i + δ)⁻¹ • b i) := by rw [mul_apply_eq_comp, hBb]
            _ = (lam i + δ)⁻¹ • b i := by
                rw [← map_mul,
                  Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit),
                  map_one, one_apply_eq_self]
        rw [map_mul, ← Matrix.adjoint_toEuclideanCLM, mul_apply_eq_comp]
        change Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ (L.adjoint y) = _
        conv_lhs => rw [(b.sum_repr' (L.adjoint y)).symm]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.map_smul, hB_inv_b i, smul_smul, mul_comm]
      have hz_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose A) y =
          ∑ i : Fin p, ⟪b i, z⟫ • b i := by
        rw [toEuclideanCLM_matrixMoorePenrose]; exact (b.sum_repr' z).symm
      have hvec : Tendsto (fun n : ℕ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((Aᴴ * A + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Aᴴ) y) atTop
          (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixMoorePenrose A) y)) := by
        simp_rw [htik_y, hz_eq]
        refine tendsto_finsetSum _ fun i _ ↦ Tendsto.smul_const ?_ (b i)
        have hrel : lam i * ⟪b i, z⟫ = ⟪b i, L.adjoint y⟫ :=
          calc lam i * ⟪b i, z⟫ = ⟪lam i • b i, z⟫ := (real_inner_smul_left ..).symm
            _ = ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) S (b i)⟫ := by rw [← hSb i, real_inner_comm]
            _ = ⟪L (b i), L z⟫ := by rw [hS_inner, real_inner_comm]
            _ = ⟪b i, L.adjoint y⟫ := by rw [← hS_inner, hnorm_eq]
        by_cases h0 : lam i = 0
        · have hLb0 : L (b i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((hlam_eq i).symm.trans h0))
          have hc0 : ⟪b i, L.adjoint y⟫ = 0 := by
            rw [ContinuousLinearMap.adjoint_inner_right, hLb0, inner_zero_left]
          have hz0 : ⟪b i, z⟫ = 0 := by
            have hmem :=
              L.moorePenrose_apply_mem_ker_orthogonal (Submodule.isClosed_of_finiteDimensional _) y
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal' _ _).mp hmem (b i) (LinearMap.mem_ker.mpr hLb0)
          simp_rw [hc0, hz0, mul_zero]; exact tendsto_const_nhds
        · rw [show ⟪b i, z⟫ = (lam i)⁻¹ * ⟪b i, L.adjoint y⟫ by field_simp [h0]; linarith]
          have hlim : Tendsto (fun n : ℕ ↦ lam i + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (lam i + 0)) :=
            tendsto_const_nhds.add
              (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _)
          rw [add_zero] at hlim; exact (hlim.inv₀ h0).mul_const _
      have hentry (Q : Matrix (Fin p) (Fin p) ℝ) :
          Q i₀ j₀ = (Matrix.toEuclideanCLM (𝕜 := ℝ) Q y) i₀ := by
        rw [Matrix.toEuclideanCLM_apply_apply]; simp [y, Pi.single_apply]
      change Tendsto (fun n : ℕ ↦ Tik n F) atTop (𝓝 (matrixMoorePenrose A i₀ j₀))
      rw [hentry (matrixMoorePenrose A)]
      exact (((PiLp.continuous_apply 2 _ i₀).tendsto _).comp hvec).congr fun n ↦ (hentry _).symm)
  exact hmp_meas.comp (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hM a b)

/-- Measurability of the lag-$j$ sample autocovariance `sampleAutocovLag` for a measurable process.
-/
lemma measurable_sampleAutocovLag_of {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (T j : ℕ) :
    Measurable (fun ω ↦ sampleAutocovLag (fun i ↦ X i ω) T j) := by
  simp_rw [sampleAutocovLag_apply]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (hX (i : ℤ)).mul (hX ((i : ℤ) - (j : ℤ))))

/-- Pathwise measurability of `sampleAutocovVarEst` for a measurable time series `X`. -/
theorem measurable_sampleAutocovVarEst {Ω : Type*} [MeasurableSpace Ω] (K : ℝ → ℝ) (k : ℝ)
    {X : ℤ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (T j₁ j₂ : ℕ) :
    Measurable (fun ω ↦ sampleAutocovVarEst K k (fun i ↦ X i ω) T j₁ j₂) := by
  simp_rw [sampleAutocovVarEst_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i₁ _ ↦ Finset.measurable_sum _ fun i₂ _ ↦
    (measurable_const.mul (((hX (i₁ : ℤ)).mul (hX ((i₁ : ℤ) - (j₁ : ℤ)))).sub
      (measurable_sampleAutocovLag_of hX T j₁))).mul
      (((hX (i₂ : ℤ)).mul (hX ((i₂ : ℤ) - (j₂ : ℤ)))).sub
        (measurable_sampleAutocovLag_of hX T j₂)))

/-- Pathwise measurability of `sampleAutocorrInfluence` for a measurable time series `X`. -/
theorem measurable_sampleAutocorrInfluence {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (T j : ℕ) (i : ℤ) :
    Measurable (fun ω ↦ sampleAutocorrInfluence (fun r ↦ X r ω) T j i) := by
  simp_rw [sampleAutocorrInfluence_apply]
  have h0 := measurable_sampleAutocovLag_of hX T 0
  have hj := measurable_sampleAutocovLag_of hX T j
  exact ((hj.div (h0.pow_const 2)).neg.mul (((hX i).pow_const 2).sub h0)).add
    ((measurable_const.div h0).mul (((hX i).mul (hX (i - (j : ℤ)))).sub hj))

/-- Pathwise measurability of `sampleAutocorrVarEst` for a measurable time series `X`. -/
theorem measurable_sampleAutocorrVarEst {Ω : Type*} [MeasurableSpace Ω] (K : ℝ → ℝ) (k : ℝ)
    {X : ℤ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (T j₁ j₂ : ℕ) :
    Measurable (fun ω ↦ sampleAutocorrVarEst K k (fun i ↦ X i ω) T j₁ j₂) := by
  simp_rw [sampleAutocorrVarEst_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i₁ _ ↦ Finset.measurable_sum _ fun i₂ _ ↦
    (measurable_const.mul (measurable_sampleAutocorrInfluence hX T j₁ (i₁ : ℤ))).mul
      (measurable_sampleAutocorrInfluence hX T j₂ (i₂ : ℤ)))

/-- Entrywise measurability of `arLinearizationCol` in measurable matrix and vector inputs. -/
lemma measurable_arLinearizationCol_entry {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {M : Ω → Matrix (Fin p) (Fin p) ℝ} {γ : Ω → Fin p → ℝ}
    (hM : ∀ a b, Measurable fun ω ↦ M ω a b) (hγ : ∀ a, Measurable fun ω ↦ γ ω a)
    (l : Fin (p + 1)) (j : Fin p) :
    Measurable (fun ω ↦ arLinearizationCol p (M ω) (γ ω) l j) := by
  have hc : Continuous (fun q : (Fin p → Fin p → ℝ) × (Fin p → ℝ) ↦
      (arLinearizationCol p (Matrix.of q.1) q.2 l) j) := by
    refine (continuous_apply j).comp ?_
    have hOf : Continuous (fun q : (Fin p → Fin p → ℝ) × (Fin p → ℝ) ↦ Matrix.of q.1) :=
      continuous_fst
    simp only [arLinearizationCol_def]; split_ifs
    · exact ((hOf.mul hOf).matrix_mulVec continuous_snd).neg
    · exact (hOf.matrix_mulVec continuous_const).sub
        (((hOf.mul continuous_const).mul hOf).matrix_mulVec continuous_snd)
    · exact hOf.matrix_mulVec continuous_const
  exact hc.measurable.comp ((Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
    hM a b).prodMk (Measurable.of_eval fun a ↦ hγ a))

/-- Pathwise measurability of `sampleARInfluence` for a measurable time series `X`. -/
theorem measurable_sampleARInfluence {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (T p : ℕ) (j : Fin p) (i : ℤ) :
    Measurable (fun ω ↦ sampleARInfluence (fun r ↦ X r ω) T p j i) := by
  have hM : ∀ a b : Fin p, Measurable (fun ω ↦
      matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag (fun r ↦ X r ω) T)) a b) :=
    fun a b ↦ measurable_matrixMoorePenrose_apply (fun r s ↦ by
      simp only [toeplitzCovMatrix_apply]; exact measurable_sampleAutocovLag_of hX T _) a b
  have hγ : ∀ a : Fin p, Measurable (fun ω ↦ lagCovVec p (sampleAutocovLag (fun r ↦ X r ω) T) a) :=
    fun a ↦ by simp only [lagCovVec_apply]; exact measurable_sampleAutocovLag_of hX T _
  simp_rw [sampleARInfluence_apply]
  exact Finset.measurable_sum _ fun l _ ↦ (measurable_arLinearizationCol_entry hM hγ l j).mul
    (((hX i).mul (hX (i - (l.1 : ℤ)))).sub (measurable_sampleAutocovLag_of hX T l.1))

/-- Pathwise measurability of `sampleARVarEst` for a measurable time series `X`. -/
theorem measurable_sampleARVarEst {Ω : Type*} [MeasurableSpace Ω] (K : ℝ → ℝ) (k : ℝ)
    {X : ℤ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (T p : ℕ) (j₁ j₂ : Fin p) :
    Measurable (fun ω ↦ sampleARVarEst K k (fun i ↦ X i ω) T p j₁ j₂) := by
  simp_rw [sampleARVarEst_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i₁ _ ↦ Finset.measurable_sum _ fun i₂ _ ↦
    (measurable_const.mul (measurable_sampleARInfluence hX T p j₁ (i₁ : ℤ))).mul
      (measurable_sampleARInfluence hX T p j₂ (i₂ : ℤ)))

end Papers.arxiv_2110_14067
