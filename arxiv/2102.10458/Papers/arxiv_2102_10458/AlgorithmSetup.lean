module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2102_10458.Beamsplitters
public import Papers.arxiv_2102_10458.Defs
public import Papers.arxiv_2102_10458.SpectralPerturbation

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algorithm 1 Sampling Model, Estimators, and Entrywise Guarantee

This module defines the measurement sampling model (`basisDist`, `fermionExperimentPMF`),
resource counters (`totalCopies`, `classicalOps`), empirical occupation frequencies (`empOcc`),
Algorithm 1's literal estimator (`literalKernelEstimate`, `main.tex:695–703`), the Hermitian
paired-difference estimator (`rawKernelEstimate`), and the spectrally projected estimator
(`learnedKernel`). It also proves unbiasedness (`expect_literalKernelEstimate_apply`) and the
entrywise concentration guarantee (`literalKernelEstimate_entrywise_guarantee`, `main.tex:708–712`).
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped BigOperators NNReal ENNReal

/-! ### Measurement sampling model and Algorithm 1 estimators -/

/-- Single-copy output distribution when applying `basisUnitary m b` to `A` and measuring in the
standard basis. -/
noncomputable def basisDist {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hA : IsColOrthonormal A)
    (b : BasisIdx m) : PMF (FermionConfig m n) :=
  fermionDist ((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * A)
    (hA.unitary_mul (basisUnitary m b))

/-- Joint product distribution of `N` independent copies measured in each of the `O(m)` bases
indexed by `BasisIdx m`. -/
noncomputable def fermionExperimentPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hA : IsColOrthonormal A) (N : ℕ) :
    PMF (BasisIdx m × Fin N → FermionConfig m n) :=
  Cslib.Probability.PMF.pi (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1)

/-- Total number of state copies consumed across all `1 + 2 * matchingCount m` bases. -/
def totalCopies (m N : ℕ) : ℕ :=
  Fintype.card (BasisIdx m) * N

/-- Classical post-processing operation count: tallying `m`-mode outcomes across `totalCopies m N`
shots, assembling the `m × m` Hermitian matrix, and computing its top-`n` spectral projection. -/
def classicalOps (m N : ℕ) : ℕ :=
  totalCopies m N * m + m ^ 2 + m ^ 3

/-- Empirical one-mode occupation frequency at mode `a` in measurement basis `b`. -/
noncomputable def empOcc (m n N : ℕ) (ω : BasisIdx m × Fin N → FermionConfig m n)
    (b : BasisIdx m) (a : Fin m) : ℝ :=
  (∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) / (N : ℝ)

/-- Literal Algorithm 1 matrix estimator (`main.tex:695–703`): estimates diagonal entries in the
standard basis and off-diagonal entries `i < j` via `k'_{ii} - (k_{ii} + k_{jj}) / 2`, symmetrized
to be Hermitian. -/
noncomputable def literalKernelEstimate (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if hij : i = j then
      (empOcc m n N ω .std i : ℂ)
    else if i < j then
      let ℓ := pairRound m i j hij
      let rePart := empOcc m n N ω (.realPair ℓ) i -
        (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2
      let imPart := empOcc m n N ω (.imagPair ℓ) i -
        (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2
      (rePart : ℂ) + (imPart : ℂ) * Complex.I
    else
      let ℓ := pairRound m j i (Ne.symm hij)
      let rePart := empOcc m n N ω (.realPair ℓ) j -
        (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2
      let imPart := empOcc m n N ω (.imagPair ℓ) j -
        (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2
      (rePart : ℂ) - (imPart : ℂ) * Complex.I

/-- Hermitian paired-difference estimator using the same beamsplitter measurement data: for each
matched pair `i < j` in round `ℓ`, sets
`Re(K̂_{ij}) = (k'_{ii} - k'_{jj}) / 2` and `Im(K̂_{ij}) = (k''_{ii} - k''_{jj}) / 2`. -/
noncomputable def rawKernelEstimate (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j =>
    if hij : i = j then
      (empOcc m n N ω .std i : ℂ)
    else if i < j then
      let ℓ := pairRound m i j hij
      let rePart := (empOcc m n N ω (.realPair ℓ) i - empOcc m n N ω (.realPair ℓ) j) / 2
      let imPart := (empOcc m n N ω (.imagPair ℓ) i - empOcc m n N ω (.imagPair ℓ) j) / 2
      (rePart : ℂ) + (imPart : ℂ) * Complex.I
    else
      let ℓ := pairRound m j i (Ne.symm hij)
      let rePart := (empOcc m n N ω (.realPair ℓ) j - empOcc m n N ω (.realPair ℓ) i) / 2
      let imPart := (empOcc m n N ω (.imagPair ℓ) j - empOcc m n N ω (.imagPair ℓ) i) / 2
      (rePart : ℂ) - (imPart : ℂ) * Complex.I

/-- Final learned fermionic kernel: top-`n` spectral projection of `rawKernelEstimate`. -/
noncomputable def learnedKernel (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) : Matrix (Fin m) (Fin m) ℂ :=
  spectralProject m n (rawKernelEstimate m n N ω)

/-- Copies per measurement basis for accuracy parameter `γ` and failure probability `δ`. -/
noncomputable def copiesPerBasisForGamma (γ δ : ℝ) : ℕ :=
  Nat.ceil (12500 * Real.log (2 / δ) / γ ^ 2)

/-- Number of copies per measurement basis for Theorem 1.1 with TV error `ε` and confidence `δ`. -/
noncomputable def copiesPerBasis (m n : ℕ) (ε δ : ℝ) : ℕ :=
  if m = 0 ∨ n = 0 then 1
  else copiesPerBasisForGamma (ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ))) δ

theorem basisDist_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hA : IsColOrthonormal A)
    (b : BasisIdx m) :
    basisDist A hA b =
      fermionDist ((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * A)
        (hA.unitary_mul (basisUnitary m b)) := by rfl

theorem fermionExperimentPMF_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hA : IsColOrthonormal A)
    (N : ℕ) :
    fermionExperimentPMF A hA N =
      Cslib.Probability.PMF.pi (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) := by rfl

theorem totalCopies_eq (m N : ℕ) : totalCopies m N = Fintype.card (BasisIdx m) * N := by rfl

theorem classicalOps_eq (m N : ℕ) :
    classicalOps m N = totalCopies m N * m + m ^ 2 + m ^ 3 := by rfl

theorem empOcc_eq (m n N : ℕ) (ω : BasisIdx m × Fin N → FermionConfig m n)
    (b : BasisIdx m) (a : Fin m) :
    empOcc m n N ω b a =
      (∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) / (N : ℝ) := by rfl

theorem rawKernelEstimate_apply (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) (i j : Fin m) :
    rawKernelEstimate m n N ω i j =
      if hij : i = j then
        (empOcc m n N ω .std i : ℂ)
      else if i < j then
        let ℓ := pairRound m i j hij
        let rePart := (empOcc m n N ω (.realPair ℓ) i - empOcc m n N ω (.realPair ℓ) j) / 2
        let imPart := (empOcc m n N ω (.imagPair ℓ) i - empOcc m n N ω (.imagPair ℓ) j) / 2
        (rePart : ℂ) + (imPart : ℂ) * Complex.I
      else
        let ℓ := pairRound m j i (Ne.symm hij)
        let rePart := (empOcc m n N ω (.realPair ℓ) j - empOcc m n N ω (.realPair ℓ) i) / 2
        let imPart := (empOcc m n N ω (.imagPair ℓ) j - empOcc m n N ω (.imagPair ℓ) i) / 2
        (rePart : ℂ) - (imPart : ℂ) * Complex.I := by rfl

theorem learnedKernel_eq (m n N : ℕ) (ω : BasisIdx m × Fin N → FermionConfig m n) :
    learnedKernel m n N ω = spectralProject m n (rawKernelEstimate m n N ω) := by rfl

theorem copiesPerBasisForGamma_eq (γ δ : ℝ) :
    copiesPerBasisForGamma γ δ = Nat.ceil (12500 * Real.log (2 / δ) / γ ^ 2) := by rfl

theorem copiesPerBasis_eq (m n : ℕ) (ε δ : ℝ) :
    copiesPerBasis m n ε δ =
      if m = 0 ∨ n = 0 then 1
      else copiesPerBasisForGamma (ε / (2 * (n : ℝ) * Real.sqrt (m : ℝ))) δ := by rfl

theorem rawKernelEstimate_isHermitian (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) :
    (rawKernelEstimate m n N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rawKernelEstimate, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp only [hij, hji, hlt, hnot, ↓reduceDIte, ↓reduceIte, Complex.star_def, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp only [hij, hji, hlt, hlt', ↓reduceDIte, ↓reduceIte, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring

theorem literalKernelEstimate_isHermitian (m n N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) :
    (literalKernelEstimate m n N ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, literalKernelEstimate, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hnot : ¬ j < i := not_lt.mpr hlt.le
      simp only [hij, hji, hlt, hnot, ↓reduceDIte, ↓reduceIte, Complex.star_def, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp only [hij, hji, hlt, hlt', ↓reduceDIte, ↓reduceIte, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring

/-- `learnedKernel` always yields a valid rank-`n` fermionic kernel when `n ≤ m`. -/
theorem isFermionKernel_learnedKernel {m n : ℕ} (hnm : n ≤ m) (N : ℕ)
    (ω : BasisIdx m × Fin N → FermionConfig m n) :
    IsFermionKernel m n (learnedKernel m n N ω) :=
  isFermionKernel_spectralProject hnm _

/-! ### Exact expectations of `empOcc` and `literalKernelEstimate` -/

theorem basisDist_one_mode_marginal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (b : BasisIdx m) (a : Fin m) :
    ∑ S : FermionConfig m n,
      (basisDist A hA b S).toReal * (if a ∈ S.val then (1 : ℝ) else 0) =
      (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
        (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re := by
  have h1 := fermionDist_one_mode_marginal (hA.unitary_mul (basisUnitary m b)) a
  have hK : ((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * A) *
      ((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * A)ᴴ =
      (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
      (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hK] at h1
  exact h1

theorem expect_empOcc {m n N : ℕ} (hN : 0 < N) {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (b : BasisIdx m) (a : Fin m) :
    ∑ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω b a =
      (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
        (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsum :
      ∑ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω b a =
        (∑ t : Fin N, ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
          (if a ∈ (ω (b, t)).val then (1 : ℝ) else 0)) / (N : ℝ) := by
    have hpt : ∀ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω b a =
        (∑ t : Fin N, (fermionExperimentPMF A hA N ω).toReal *
          (if a ∈ (ω (b, t)).val then (1 : ℝ) else 0)) / (N : ℝ) := fun ω => by
      simp only [empOcc, mul_div_assoc', Finset.mul_sum]
    simp_rw [hpt]
    rw [← Finset.sum_div, Finset.sum_comm]
  rw [hsum]
  have hterm : ∀ t : Fin N,
      ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
        (if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) =
        (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
          (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re := fun t => by
    have h1 := Cslib.Probability.PMF.sum_pi_mul_eval
      (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) (b, t)
      (fun S => if a ∈ S.val then (1 : ℝ) else 0)
    change ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
      (if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) = _ at h1
    rw [h1]
    exact basisDist_one_mode_marginal hA b a
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]

theorem expect_empOcc_std {m n N : ℕ} (hN : 0 < N) {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (a : Fin m) :
    ∑ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std a =
      ((A * Aᴴ) a a).re := by
  rw [expect_empOcc hN hA .std a, basisUnitary_std]
  simp

/-- Unbiasedness of Algorithm 1's literal estimator (`main.tex:695–703`): for every entry `(i, j)`
and `N > 0`, `𝔼[literalKernelEstimate i j] = (A * Aᴴ) i j`. -/
theorem expect_literalKernelEstimate_apply {m n N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A) (i j : Fin m) :
    ∑ ω, ((fermionExperimentPMF A hA N ω).toReal : ℂ) * literalKernelEstimate m n N ω i j =
      (A * Aᴴ) i j := by
  have hHerm : (A * Aᴴ).IsHermitian := hA.kernel_properties.1
  have hreal_sum : ∀ f : (BasisIdx m × Fin N → FermionConfig m n) → ℝ,
      ∑ ω, ((fermionExperimentPMF A hA N ω).toReal : ℂ) * (f ω : ℂ) =
        ((∑ ω, (fermionExperimentPMF A hA N ω).toReal * f ω : ℝ) : ℂ) := fun f => by
    push_cast; rfl
  simp only [literalKernelEstimate, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, hreal_sum, expect_empOcc_std hN hA]
    apply Complex.ext
    · simp
    · simp [(hA.kernel_diag_mem_Icc i).1]
  · by_cases hlt : i < j
    · set ℓ := pairRound m i j hij
      have hmatch : matchingPartner m ℓ i = j := matchingPartner_pairRound m i j hij
      simp only [hij, hlt, ↓reduceDIte, ↓reduceIte, mul_add, Finset.sum_add_distrib, ← mul_assoc,
        ← Finset.sum_mul, hreal_sum]
      have hre :
          ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
            (empOcc m n N ω (.realPair ℓ) i -
              (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) =
            ((A * Aᴴ) i j).re := by
        have hlin :
            ∀ ω, (fermionExperimentPMF A hA N ω).toReal *
              (empOcc m n N ω (.realPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) =
              (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω (.realPair ℓ) i -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std i) -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std j) :=
          fun _ => by ring
        simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum,
          expect_empOcc hN hA (.realPair ℓ) i, expect_empOcc_std hN hA,
          basisUnitary_realPair, realBeamsplitterUnitary_coe]
        rw [realBeamsplitter_conj_diag_lt hHerm ℓ hlt hmatch]
        ring
      have him :
          ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
            (empOcc m n N ω (.imagPair ℓ) i -
              (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) =
            ((A * Aᴴ) i j).im := by
        have hlin :
            ∀ ω, (fermionExperimentPMF A hA N ω).toReal *
              (empOcc m n N ω (.imagPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) =
              (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω (.imagPair ℓ) i -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std i) -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std j) :=
          fun _ => by ring
        simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum,
          expect_empOcc hN hA (.imagPair ℓ) i, expect_empOcc_std hN hA,
          basisUnitary_imagPair, imagBeamsplitterUnitary_coe]
        rw [imagBeamsplitter_conj_diag_lt hHerm ℓ hlt hmatch]
        ring
      rw [hre, him]
      exact Complex.re_add_im _
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
      set ℓ := pairRound m j i (Ne.symm hij)
      have hmatch : matchingPartner m ℓ j = i := matchingPartner_pairRound m j i (Ne.symm hij)
      simp only [hij, hlt, ↓reduceDIte, ↓reduceIte]
      have hsplit :
          ∑ ω, ((fermionExperimentPMF A hA N ω).toReal : ℂ) *
            (((empOcc m n N ω (.realPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ) -
             ((empOcc m n N ω (.imagPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ) * Complex.I) =
          (∑ ω, ((fermionExperimentPMF A hA N ω).toReal : ℂ) *
            ((empOcc m n N ω (.realPair ℓ) j -
              (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ)) -
          (∑ ω, ((fermionExperimentPMF A hA N ω).toReal : ℂ) *
            ((empOcc m n N ω (.imagPair ℓ) j -
              (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ)) * Complex.I := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit, hreal_sum, hreal_sum]
      have hre :
          ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
            (empOcc m n N ω (.realPair ℓ) j -
              (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) =
            ((A * Aᴴ) j i).re := by
        have hlin :
            ∀ ω, (fermionExperimentPMF A hA N ω).toReal *
              (empOcc m n N ω (.realPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) =
              (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω (.realPair ℓ) j -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std j) -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std i) :=
          fun _ => by ring
        simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum,
          expect_empOcc hN hA (.realPair ℓ) j, expect_empOcc_std hN hA,
          basisUnitary_realPair, realBeamsplitterUnitary_coe]
        rw [realBeamsplitter_conj_diag_lt hHerm ℓ hlt' hmatch]
        ring
      have him :
          ∑ ω, (fermionExperimentPMF A hA N ω).toReal *
            (empOcc m n N ω (.imagPair ℓ) j -
              (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) =
            ((A * Aᴴ) j i).im := by
        have hlin :
            ∀ ω, (fermionExperimentPMF A hA N ω).toReal *
              (empOcc m n N ω (.imagPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) =
              (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω (.imagPair ℓ) j -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std j) -
              (1 / 2 : ℝ) * ((fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω .std i) :=
          fun _ => by ring
        simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum,
          expect_empOcc hN hA (.imagPair ℓ) j, expect_empOcc_std hN hA,
          basisUnitary_imagPair, imagBeamsplitterUnitary_coe]
        rw [imagBeamsplitter_conj_diag_lt hHerm ℓ hlt' hmatch]
        ring
      rw [hre, him]
      have hsym : (A * Aᴴ) i j = star ((A * Aᴴ) j i) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq i) j).symm
      rw [hsym]
      apply Complex.ext <;> simp


/-! ### Entrywise guarantee for Algorithm 1's literal estimator (`main.tex:708–712`) -/

/-- Entrywise concentration guarantee for Algorithm 1's literal estimator (`main.tex:708–712`):
with `N = ⌈16 * Real.log (6 * (m : ℝ) ^ 2 / δ) / γ ^ 2⌉₊` copies per basis (for `m ≥ 1`), every
entry of `literalKernelEstimate m n N ω - A * Aᴴ` has magnitude at most `γ` with probability at
least `1 - δ`. -/
theorem literalKernelEstimate_entrywise_guarantee {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℂ} (hA : IsColOrthonormal A)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let N := Nat.ceil (16 * Real.log (6 * (m : ℝ) ^ 2 / δ) / γ ^ 2)
    (fermionExperimentPMF A hA N).toOuterMeasure
      {ω | ∃ i j : Fin m, γ < ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖} ≤
      ENNReal.ofReal δ := by
  intro N
  have hHerm : (A * Aᴴ).IsHermitian := hA.kernel_properties.1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog_pos : 0 < Real.log (6 * (m : ℝ) ^ 2 / δ) := by
    apply Real.log_pos
    rw [one_lt_div hδ0]
    nlinarith
  have hN_ge : 16 * Real.log (6 * (m : ℝ) ^ 2 / δ) / γ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos_real : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  -- Each empirical occupation frequency in basis `b` at mode `a` is within `γ / 4` of its mean
  let errEvt (b : BasisIdx m) (a : Fin m) : Set (BasisIdx m × Fin N → FermionConfig m n) :=
    {ω | (N : ℝ) * (γ / 4) ≤
      |(∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) -
        (N : ℝ) * (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
          (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re|}
  have herr_prob : ∀ (b : BasisIdx m) (a : Fin m),
      ((fermionExperimentPMF A hA N).toOuterMeasure (errEvt b a)).toReal ≤
        2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8) := by
    intro b a
    let f : (BasisIdx m × Fin N → FermionConfig m n) → ℝ :=
      fun ω => ∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0
    let c : BasisIdx m × Fin N → ℝ := fun idx => if idx.1 = b then 1 else 0
    have hbd : Cslib.Probability.HasBoundedDifferences f c := by
      intro ω ⟨b', t'⟩ S
      by_cases hb : b' = b
      · subst hb
        have hdiff : f (Function.update ω (b', t') S) - f ω =
            (if a ∈ S.val then (1 : ℝ) else 0) - (if a ∈ (ω (b', t')).val then 1 else 0) := by
          dsimp only [f]
          rw [← Finset.sum_sub_distrib]
          refine (Finset.sum_eq_single t' (fun t _ ht => ?_)
            (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
          · have hne : (b', t) ≠ (b', t') := fun h => ht (Prod.mk.inj h).2
            simp [Function.update_of_ne hne]
          · simp
        rw [hdiff]
        dsimp only [c]
        simp only [↓reduceIte]
        split_ifs <;> norm_num
      · have hsame : f (Function.update ω (b', t') S) = f ω := by
          dsimp only [f]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hne : (b, t) ≠ (b', t') := fun h => hb (Prod.mk.inj h).1.symm
          simp [Function.update_of_ne hne]
        rw [hsame, sub_self, abs_zero]
        dsimp only [c]
        simp [hb]
    have hmean :
        ∑ ω, (fermionExperimentPMF A hA N ω).toReal * f ω =
          (N : ℝ) * (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
            (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re := by
      have h1 := expect_empOcc hN_pos hA b a
      have h2 : ∑ ω, (fermionExperimentPMF A hA N ω).toReal * f ω =
          (N : ℝ) * ∑ ω, (fermionExperimentPMF A hA N ω).toReal * empOcc m n N ω b a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [f, empOcc]; field_simp [ne_of_gt hN_pos_real]
      rw [h2, h1]
    have hcsq : ∑ idx : BasisIdx m × Fin N, c idx ^ 2 = (N : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp [c]
    have hmc := hbd.pi_abs_sub_mean_ge
      (fun idx : BasisIdx m × Fin N => basisDist A hA idx.1) (ε := (N : ℝ) * (γ / 4))
      (by positivity)
    rw [← fermionExperimentPMF_eq] at hmc
    rw [hmean, hcsq] at hmc
    refine hmc.trans_eq (congrArg (fun x => 2 * Real.exp x) ?_)
    field_simp [ne_of_gt hN_pos_real]
    ring
  -- Good event: all `(b, a)` pairs are within `γ / 4` of their means
  have hsub :
      {ω | ∃ i j : Fin m, γ < ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖} ⊆
        ⋃ idx : BasisIdx m × Fin m, errEvt idx.1 idx.2 := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hgood : ∀ (b : BasisIdx m) (a : Fin m),
        |empOcc m n N ω b a - (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
          (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re| < γ / 4 := by
      intro b a
      have h := hnot (b, a)
      simp only [errEvt, Set.mem_ofPred_eq, not_le] at h
      set μ := (((basisUnitary m b : Matrix (Fin m) (Fin m) ℂ) * (A * Aᴴ) *
        (basisUnitary m b : Matrix (Fin m) (Fin m) ℂ)ᴴ) a a).re
      rw [empOcc]
      have hdiv :
          |(∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) / (N : ℝ) - μ| =
            |(∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) - (N : ℝ) * μ| / (N : ℝ) := by
        rw [show (∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) / (N : ℝ) - μ =
            ((∑ t : Fin N, if a ∈ (ω (b, t)).val then (1 : ℝ) else 0) - (N : ℝ) * μ) / (N : ℝ) by
            field_simp [hN_pos_real.ne'], abs_div, abs_of_pos hN_pos_real]
      rw [hdiv, div_lt_iff₀ hN_pos_real]
      linarith
    obtain ⟨i, j, hij_gt⟩ := hω
    have hle : ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖ ≤ γ := by
      have hstd : ∀ a, |empOcc m n N ω .std a - ((A * Aᴴ) a a).re| < γ / 4 := fun a => by
        have h := hgood .std a
        rw [basisUnitary_std] at h
        simpa using h
      simp only [Matrix.sub_apply, literalKernelEstimate, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceDIte]
        have hKeq : (A * Aᴴ) i i = (((A * Aᴴ) i i).re : ℂ) := by
          apply Complex.ext <;> simp [(hA.kernel_diag_mem_Icc i).1]
        rw [hKeq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith [hstd i]
      · by_cases hlt : i < j
        · set ℓ := pairRound m i j hij
          have hmatch : matchingPartner m ℓ i = j := matchingPartner_pairRound m i j hij
          simp only [hij, hlt, ↓reduceDIte, ↓reduceIte]
          have hre_err :
              |(empOcc m n N ω (.realPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) - ((A * Aᴴ) i j).re| <
                γ / 2 := by
            have hr := hgood (.realPair ℓ) i
            rw [basisUnitary_realPair, realBeamsplitterUnitary_coe,
              realBeamsplitter_conj_diag_lt hHerm ℓ hlt hmatch] at hr
            have hi := abs_lt.mp (hstd i)
            have hj := abs_lt.mp (hstd j)
            have hr' := abs_lt.mp hr
            rw [abs_lt]
            constructor <;> linarith
          have him_err :
              |(empOcc m n N ω (.imagPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2) - ((A * Aᴴ) i j).im| <
                γ / 2 := by
            have hi' := hgood (.imagPair ℓ) i
            rw [basisUnitary_imagPair, imagBeamsplitterUnitary_coe,
              imagBeamsplitter_conj_diag_lt hHerm ℓ hlt hmatch] at hi'
            have hi := abs_lt.mp (hstd i)
            have hj := abs_lt.mp (hstd j)
            have him' := abs_lt.mp hi'
            rw [abs_lt]
            constructor <;> linarith
          set rx : ℝ := empOcc m n N ω (.realPair ℓ) i -
            (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2 - ((A * Aᴴ) i j).re
          set ix : ℝ := empOcc m n N ω (.imagPair ℓ) i -
            (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2 - ((A * Aᴴ) i j).im
          have hdiff_split :
              ((empOcc m n N ω (.realPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2 : ℝ) : ℂ) +
              ((empOcc m n N ω (.imagPair ℓ) i -
                (empOcc m n N ω .std i + empOcc m n N ω .std j) / 2 : ℝ) : ℂ) * Complex.I -
              (A * Aᴴ) i j = (rx : ℂ) + (ix : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [rx, ix]
          rw [hdiff_split]
          calc ‖(rx : ℂ) + (ix : ℂ) * Complex.I‖
              ≤ ‖(rx : ℂ)‖ + ‖(ix : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |rx| + |ix| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ γ := by linarith
        · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
          set ℓ := pairRound m j i (Ne.symm hij)
          have hmatch : matchingPartner m ℓ j = i := matchingPartner_pairRound m j i (Ne.symm hij)
          simp only [hij, hlt, ↓reduceDIte, ↓reduceIte]
          have hre_err :
              |(empOcc m n N ω (.realPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) - ((A * Aᴴ) j i).re| <
                γ / 2 := by
            have hr := hgood (.realPair ℓ) j
            rw [basisUnitary_realPair, realBeamsplitterUnitary_coe,
              realBeamsplitter_conj_diag_lt hHerm ℓ hlt' hmatch] at hr
            have hi := abs_lt.mp (hstd i)
            have hj := abs_lt.mp (hstd j)
            have hr' := abs_lt.mp hr
            rw [abs_lt]
            constructor <;> linarith
          have him_err :
              |(empOcc m n N ω (.imagPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2) - ((A * Aᴴ) j i).im| <
                γ / 2 := by
            have hi' := hgood (.imagPair ℓ) j
            rw [basisUnitary_imagPair, imagBeamsplitterUnitary_coe,
              imagBeamsplitter_conj_diag_lt hHerm ℓ hlt' hmatch] at hi'
            have hi := abs_lt.mp (hstd i)
            have hj := abs_lt.mp (hstd j)
            have him' := abs_lt.mp hi'
            rw [abs_lt]
            constructor <;> linarith
          have hsym : (A * Aᴴ) i j = star ((A * Aᴴ) j i) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm.eq i) j).symm
          set rx : ℝ := empOcc m n N ω (.realPair ℓ) j -
            (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 - ((A * Aᴴ) j i).re
          set ix : ℝ := empOcc m n N ω (.imagPair ℓ) j -
            (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 - ((A * Aᴴ) j i).im
          have hdiff_split :
              ((empOcc m n N ω (.realPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ) -
              ((empOcc m n N ω (.imagPair ℓ) j -
                (empOcc m n N ω .std j + empOcc m n N ω .std i) / 2 : ℝ) : ℂ) * Complex.I -
              (A * Aᴴ) i j = (rx : ℂ) - (ix : ℂ) * Complex.I := by
            rw [hsym]
            apply Complex.ext <;> simp [rx, ix] ; ring
          rw [hdiff_split]
          calc ‖(rx : ℂ) - (ix : ℂ) * Complex.I‖
              ≤ ‖(rx : ℂ)‖ + ‖(ix : ℂ) * Complex.I‖ := norm_sub_le _ _
            _ = |rx| + |ix| := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ γ := by linarith
    linarith
  have hreal_le :
      ((fermionExperimentPMF A hA N).toOuterMeasure
        {ω | ∃ i j : Fin m, γ < ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖}).toReal ≤ δ := by
    have h1 :
        (fermionExperimentPMF A hA N).toOuterMeasure
          {ω | ∃ i j : Fin m, γ < ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖} ≤
          ∑ idx : BasisIdx m × Fin m,
            (fermionExperimentPMF A hA N).toOuterMeasure (errEvt idx.1 idx.2) :=
      (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_iUnion_fintype_le _ _)
    have hfin : ∀ idx : BasisIdx m × Fin m,
        (fermionExperimentPMF A hA N).toOuterMeasure (errEvt idx.1 idx.2) ≠ ⊤ := fun _ =>
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hfin i) h1
    rw [ENNReal.toReal_sum (fun i _ => hfin i)] at h2
    have hcard_le : (Fintype.card (BasisIdx m × Fin m) : ℝ) ≤ 3 * (m : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have hb : (Fintype.card (BasisIdx m) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        exact_mod_cast card_basisIdx_le m
      push_cast
      nlinarith
    have hexp_le : Real.exp (-(N : ℝ) * γ ^ 2 / 8) ≤ δ / (6 * (m : ℝ) ^ 2) := by
      have harg : Real.log (6 * (m : ℝ) ^ 2 / δ) ≤ (N : ℝ) * γ ^ 2 / 8 := by
        have hmul := mul_le_mul_of_nonneg_right hN_ge (sq_nonneg γ)
        have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
        have hlhs : 16 * Real.log (6 * (m : ℝ) ^ 2 / δ) / γ ^ 2 * γ ^ 2 =
            16 * Real.log (6 * (m : ℝ) ^ 2 / δ) := by field_simp [hγ2]
        linarith
      calc Real.exp (-(N : ℝ) * γ ^ 2 / 8)
          = (Real.exp ((N : ℝ) * γ ^ 2 / 8))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
        _ ≤ (Real.exp (Real.log (6 * (m : ℝ) ^ 2 / δ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
        _ = δ / (6 * (m : ℝ) ^ 2) := by
            rw [Real.exp_log (by positivity), inv_div]
    calc _ ≤ ∑ _idx : BasisIdx m × Fin m, (2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8)) :=
          h2.trans (Finset.sum_le_sum fun idx _ => herr_prob idx.1 idx.2)
      _ = (Fintype.card (BasisIdx m × Fin m) : ℝ) * (2 * Real.exp (-(N : ℝ) * γ ^ 2 / 8)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (3 * (m : ℝ) ^ 2) * (2 * (δ / (6 * (m : ℝ) ^ 2))) :=
          mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
            (by positivity) (by positivity)
      _ = δ := by field_simp [show (m : ℝ) ≠ 0 by positivity]; ring
  have hne_top := Cslib.Probability.PMF.toOuterMeasure_ne_top (fermionExperimentPMF A hA N)
    {ω | ∃ i j : Fin m, γ < ‖(literalKernelEstimate m n N ω - A * Aᴴ) i j‖}
  rw [← ENNReal.ofReal_toReal hne_top]
  exact ENNReal.ofReal_le_ofReal hreal_le


end Papers.arxiv_2102_10458
