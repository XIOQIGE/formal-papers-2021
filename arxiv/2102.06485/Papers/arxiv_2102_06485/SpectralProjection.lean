module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2102_06485.RealPeriodicSobolev

import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.Fourier.Monomial

/-!
# Spectral Projection and Linear Peridynamic Operator on 2D Periodic Tori

This module formalizes the spectral Fourier projection $P_N$, Canuto--Quarteroni approximation
error bounds, the 2D linear peridynamic multiplier $\mathcal{L}$ and semi-discrete operator
$\mathcal{L}_N = P_N \mathcal{L}$, and the spectral analysis of Section 2.1 of Luciano Lopez and
Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear peridynamic model on a
2D lamina"* (`arXiv:2102.06485v1`).

## Main declarations

* `Papers.«arxiv-2102.06485».projSNL2`, `Papers.«arxiv-2102.06485».projSNSobolev`,
  `Papers.«arxiv-2102.06485».projSNReal`,
  `Papers.«arxiv-2102.06485».inner_sub_projSNL2_eq_zero`,
  `Papers.«arxiv-2102.06485».periodicLaplacianL_projSNSobolev`:
  orthogonal Fourier projection $P_N$ onto $S_N$ across $L^2$, integer-order, and real-order
  periodic Sobolev spaces, $L^2$-orthogonality, and commutation with the periodic Laplacian.
* `Papers.«arxiv-2102.06485».exists_norm_sub_projSNReal_le`,
  `Papers.«arxiv-2102.06485».exists_norm_sub_projSNReal_mesh_le`,
  `Papers.«arxiv-2102.06485».exists_norm_sub_projSNSobolev_le`:
  Canuto--Quarteroni spectral approximation estimates across real and integer Sobolev orders.
* `Papers.«arxiv-2102.06485».peridynamicSymbol`, `Papers.«arxiv-2102.06485».linearPeridynamicCLM`,
  `Papers.«arxiv-2102.06485».discretePeridynamicCLM`,
  `Papers.«arxiv-2102.06485».tentMicromodulus`:
  2D nonlocal peridynamic Fourier multiplier $\mathcal{L}$, truncated operator
  $\mathcal{L}_N = P_N \mathcal{L}$, and canonical horizon-supported continuous micromodulus.
* `Papers.«arxiv-2102.06485».exists_projSNSobolev_discretePeridynamicCLM_ne`,
  `Papers.«arxiv-2102.06485».zero_mem_spectrum_neg_discretePeridynamicCLM`,
  `Papers.«arxiv-2102.06485».not_exists_pos_lower_bound_spectrum_neg_discretePeridynamicCLM`,
  `Papers.«arxiv-2102.06485».not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM`,
  `Papers.«arxiv-2102.06485».spectrum_neg_discretePeridynamicCLM_subset_Icc`,
  `Papers.«arxiv-2102.06485».exists_coercive_neg_discretePeridynamicCLM_zeroMean`:
  statement discrepancy counterexamples for the printed identity $P_N \mathcal{L}_N = \mathcal{L}$
  and spectral inclusion, paired with the exact self-adjoint spectrum bound
  $\sigma(-\mathcal{L}_N) \subseteq [0, 2\gamma]$ and strict zero-mean coercivity on $S_N$.

## Source correspondence

* `arXiv:2102.06485v1`, Section 2.1 (`\label{sec:spectral}`):
  * `\eqref{eq:orthogonal}`: `inner_sub_projSNL2_eq_zero`
  * Commutation of $P_N$ with spatial derivatives: `periodicLaplacianL_projSNSobolev`
  * `\eqref{eq:duality}`: `projSNSobolev_discretePeridynamicCLM`,
    `discretePeridynamicCLM_projSNSobolev`,
    `discretePeridynamicCLM_eq_linearPeridynamicCLM_of_memTrigPoly`,
    `exists_projSNSobolev_discretePeridynamicCLM_ne`
  * `\label{lm:rhostima}` (`\eqref{eq:sobolev}`): `exists_norm_sub_projSNReal_le`,
    `exists_norm_sub_projSNReal_mesh_le`,
    `exists_norm_sub_projSNSobolev_le`
  * `\label{lm:spectral}`: `zero_mem_spectrum_neg_discretePeridynamicCLM`,
    `not_exists_pos_lower_bound_spectrum_neg_discretePeridynamicCLM`,
    `not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM`,
    `spectrum_neg_discretePeridynamicCLM_subset_Icc`,
    `exists_coercive_neg_discretePeridynamicCLM_zeroMean`

## Formalization Notes

* In `\eqref{eq:duality}`, the second printed relation $P_N \mathcal{L}_N = \mathcal{L}$ does not
  hold on $H^m_p(V)$ because $P_N \mathcal{L}_N = \mathcal{L}_N$ vanishes on Fourier modes outside
  `[-N, N]^2` whereas $\mathcal{L}$ acts nontrivially on high-frequency modes for genuine
  horizon-supported micromoduli (`exists_projSNSobolev_discretePeridynamicCLM_ne`).
  The valid operator identities are $P_N \mathcal{L}_N = \mathcal{L}_N$,
  $\mathcal{L}_N P_N = P_N \mathcal{L}$, and $\mathcal{L}_N u = \mathcal{L} u$ for $u \in S_N$.
* In `\label{lm:spectral}`, the printed inclusion
  $\mathrm{sp}(-\mathcal{L}_N) \subseteq [\lambda_*, \lambda^* (\Delta x)^2]$ with $\lambda_* > 0$
  cannot hold on $H^m_p(V)$ or $S_N$: constant periodic displacements lie in $\ker(-\mathcal{L}_N)$
  so $0 \in \sigma(-\mathcal{L}_N)$
  (`zero_mem_spectrum_neg_discretePeridynamicCLM`), and any fixed nonzero mode such as
  $(1, 0)$ has a strictly positive $N$-independent eigenvalue as $\Delta x = L / N \to 0$
  (`not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM`). For every
  even nonnegative integrable micromodulus $C$, $-\mathcal{L}_N$ is self-adjoint and positive
  semi-definite with $\sigma(-\mathcal{L}_N) \subseteq [0, 2 \int_V C]$
  (`spectrum_neg_discretePeridynamicCLM_subset_Icc`) and strictly coercive on the
  zero-mean subspace of $S_N$ (`exists_coercive_neg_discretePeridynamicCLM_zeroMean`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2102_06485

/-! ### Part 1. Orthogonal Fourier Projection $P_N$ and Error Bounds -/

section SpectralProjection

private theorem rpow_wt_pos' {d : ℕ} (L s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + periodicFreqSq L k) ^ s :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)) s

section Operators

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem ite_freqBox_even {N : ℕ} {f : (Fin d → ℤ) → ℝ} (hf : ∀ k, f (-k) = f k)
    (k : Fin d → ℤ) :
    (if -k ∈ freqBox d N then f (-k) else 0) = if k ∈ freqBox d N then f k else 0 := by
  simp only [neg_mem_freqBox_iff, hf]

private theorem ite_freqBox_odd {N : ℕ} {f : (Fin d → ℤ) → ℝ} (hf : ∀ k, f (-k) = -f k)
    (k : Fin d → ℤ) :
    (if -k ∈ freqBox d N then f (-k) else 0) = -(if k ∈ freqBox d N then f k else 0) := by
  simp only [neg_mem_freqBox_iff, hf]; split_ifs <;> ring

/-- Orthogonal Fourier projection `P_N : L²([0, L]^d) →L[ℝ] L²([0, L]^d)` onto $S_N$. -/
def projSNL2 (N : ℕ) :
    Lp ℝ 2 (periodicBoxMeasure d L) →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  let f : Lp ℝ 2 (periodicBoxMeasure d L) → Lp ℝ 2 (periodicBoxMeasure d L) := fun u ↦
    ofRealFourierCoeffs hL.out
      (fun k ↦ if k ∈ freqBox d N then torusCosCoeff u k else 0)
      (fun k ↦ if k ∈ freqBox d N then torusSinCoeff u k else 0)
      (summable_of_ne_finset_zero (s := freqBox d N) fun k hk ↦ by simp [hk])
  have hf_cos (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
      torusCosCoeff (f u) k = if k ∈ freqBox d N then torusCosCoeff u k else 0 :=
    torusCosCoeff_ofRealFourierCoeffs hL.out _ _
      (ite_freqBox_even (torusCosCoeff_neg _)) (ite_freqBox_odd (torusSinCoeff_neg _)) _ k
  have hf_sin (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
      torusSinCoeff (f u) k = if k ∈ freqBox d N then torusSinCoeff u k else 0 :=
    torusSinCoeff_ofRealFourierCoeffs hL.out _ _
      (ite_freqBox_even (torusCosCoeff_neg _)) (ite_freqBox_odd (torusSinCoeff_neg _)) _ k
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          rw [hf_cos, torusCosCoeff_add_periodic hL.out, torusCosCoeff_add_periodic hL.out,
            hf_cos, hf_cos]; split_ifs <;> ring)
        (fun k ↦ by
          rw [hf_sin, torusSinCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out,
            hf_sin, hf_sin]; split_ifs <;> ring)
      map_smul' := fun c u ↦ eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          rw [hf_cos, RingHom.id_apply, torusCosCoeff_smul_periodic hL.out,
            torusCosCoeff_smul_periodic hL.out, hf_cos]; split_ifs <;> ring)
        (fun k ↦ by
          rw [hf_sin, RingHom.id_apply, torusSinCoeff_smul_periodic hL.out,
            torusSinCoeff_smul_periodic hL.out, hf_sin]; split_ifs <;> ring) }
    1 fun u ↦ by
      rw [one_mul]; change ‖f u‖ ≤ ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hasSum_le (fun k ↦ by
          rw [hf_cos, hf_sin]
          by_cases hk : k ∈ freqBox d N
          · simp [hk]
          · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              add_zero, mul_zero]
            exact mul_nonneg (pow_nonneg hL.out.le d) (by positivity))
          (hasSum_norm_sq_periodicBoxMeasure hL.out (f u))
          (hasSum_norm_sq_periodicBoxMeasure hL.out u)
      nlinarith [norm_nonneg (f u), norm_nonneg u]

@[simp, grind =]
theorem torusCosCoeff_projSNL2 (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusCosCoeff (projSNL2 N u) k = if k ∈ freqBox d N then torusCosCoeff u k else 0 :=
  torusCosCoeff_ofRealFourierCoeffs hL.out _ _
    (ite_freqBox_even (torusCosCoeff_neg _)) (ite_freqBox_odd (torusSinCoeff_neg _)) _ k

@[simp, grind =]
theorem torusSinCoeff_projSNL2 (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) (k : Fin d → ℤ) :
    torusSinCoeff (projSNL2 N u) k = if k ∈ freqBox d N then torusSinCoeff u k else 0 :=
  torusSinCoeff_ofRealFourierCoeffs hL.out _ _
    (ite_freqBox_even (torusCosCoeff_neg _)) (ite_freqBox_odd (torusSinCoeff_neg _)) _ k

/-- `projSNL2 N u` belongs to $S_N$ (`MemTrigPoly N`). -/
theorem memTrigPoly_projSNL2 (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemTrigPoly N (projSNL2 N u) := by
  rw [memTrigPoly_iff]; intro _ hk; simp [hk]

@[simp]
theorem projSNL2_idem (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    projSNL2 N (projSNL2 N u) = projSNL2 N u :=
  eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ by by_cases hk : k ∈ freqBox d N <;> simp [hk])
    (fun k ↦ by by_cases hk : k ∈ freqBox d N <;> simp [hk])

/-- `u ∈ S_N` iff `projSNL2 N u = u`. -/
theorem memTrigPoly_iff_projSNL2_eq (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    MemTrigPoly N u ↔ projSNL2 N u = u := by
  refine ⟨fun hu ↦ eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_),
    fun heq ↦ heq ▸ memTrigPoly_projSNL2 N u⟩
  · by_cases hk : k ∈ freqBox d N <;> [simp [hk]; simp [hk, ((memTrigPoly_iff N u).1 hu k hk).1]]
  · by_cases hk : k ∈ freqBox d N <;> [simp [hk]; simp [hk, ((memTrigPoly_iff N u).1 hu k hk).2]]

/-- `projSNL2 N` is self-adjoint in `L²(periodicBoxMeasure d L)`. -/
theorem inner_projSNL2_left (N : ℕ) (u v : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ⟪projSNL2 N u, v⟫_ℝ = ⟪u, projSNL2 N v⟫_ℝ := by
  refine ((hasSum_inner_periodicBoxMeasure hL.out (projSNL2 N u) v).congr_fun fun k ↦ ?_).unique
    (hasSum_inner_periodicBoxMeasure hL.out u (projSNL2 N v))
  by_cases hk : k ∈ freqBox d N <;> simp [hk]

/-- `projSNL2 N` is norm-contractive: `‖projSNL2 N u‖ ≤ ‖u‖`. -/
theorem norm_projSNL2_le (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ‖projSNL2 N u‖ ≤ ‖u‖ := by
  have hsq : ‖projSNL2 N u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      by_cases hk : k ∈ freqBox d N
      · simp [hk]
      · simp only [torusCosCoeff_projSNL2, torusSinCoeff_projSNL2, hk, ↓reduceIte, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        exact mul_nonneg (pow_nonneg hL.out.le d) (by positivity))
      (hasSum_norm_sq_periodicBoxMeasure hL.out (projSNL2 N u))
      (hasSum_norm_sq_periodicBoxMeasure hL.out u)
  nlinarith [norm_nonneg (projSNL2 N u), norm_nonneg u]

/-- **$L^2$-orthogonality of the spectral projection `P_N`** (`\eqref{eq:orthogonal}`):
for every `u, φ ∈ L²(periodicBoxMeasure d L)` with `φ ∈ S_N`, `⟪u - P_N u, φ⟫_ℝ = 0`. -/
theorem inner_sub_projSNL2_eq_zero (N : ℕ) (u : Lp ℝ 2 (periodicBoxMeasure d L))
    {φ : Lp ℝ 2 (periodicBoxMeasure d L)} (hφ : MemTrigPoly N φ) :
    ⟪u - projSNL2 N u, φ⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_projSNL2_left, (memTrigPoly_iff_projSNL2_eq N φ).1 hφ, sub_self]

/-- Orthogonal Fourier projection `P_N : PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L m`. -/
def projSNSobolev {m : ℕ} (N : ℕ) :
    PeriodicSobolev d L m →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 0)
    (fun k ↦ if k ∈ freqBox d N then 1 else 0)
    (fun k ↦ by simp only [neg_mem_freqBox_iff])
    ⟨1, fun k ↦ by by_cases hk : k ∈ freqBox d N <;> simp [hk]⟩

/-- Cosine Fourier coefficients of `projSNSobolev N u`. -/
@[grind =]
theorem torusCosCoeff_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusCosCoeff (projSNSobolev N u).val k =
      if k ∈ freqBox d N then torusCosCoeff u.val k else 0 := by
  unfold projSNSobolev; rw [torusCosCoeff_periodicMultiplierCLM]; split_ifs <;> ring

/-- Sine Fourier coefficients of `projSNSobolev N u`. -/
@[grind =]
theorem torusSinCoeff_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) (k : Fin d → ℤ) :
    torusSinCoeff (projSNSobolev N u).val k =
      if k ∈ freqBox d N then torusSinCoeff u.val k else 0 := by
  unfold projSNSobolev; rw [torusSinCoeff_periodicMultiplierCLM]; split_ifs <;> ring

@[simp, grind =]
theorem val_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    (projSNSobolev N u).val = projSNL2 N u.val :=
  eq_of_torusCoeff_eq_periodic hL.out
    (fun k ↦ by rw [torusCosCoeff_projSNSobolev, torusCosCoeff_projSNL2])
    (fun k ↦ by rw [torusSinCoeff_projSNSobolev, torusSinCoeff_projSNL2])

/-- `projSNSobolev N` commutes with `PeriodicSobolev.toL2`. -/
theorem toL2_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    PeriodicSobolev.toL2 (projSNSobolev N u) = projSNL2 N (PeriodicSobolev.toL2 u) := by
  simpa only [PeriodicSobolev.toL2_apply] using val_projSNSobolev N u

/-- `projSNSobolev N` commutes with `PeriodicSobolev.toLower`. -/
theorem toLower_projSNSobolev {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (N : ℕ) (u : PeriodicSobolev d L m₂) :
    PeriodicSobolev.toLower h (projSNSobolev N u) =
      projSNSobolev N (PeriodicSobolev.toLower h u) := by apply PeriodicSobolev.ext; simp

/-- `projSNSobolev N u` belongs to $S_N$ (`MemTrigPoly N`). -/
theorem memTrigPoly_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    MemTrigPoly N (projSNSobolev N u).val := by
  rw [val_projSNSobolev]; exact memTrigPoly_projSNL2 N u.val

@[simp]
theorem projSNSobolev_idem {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    projSNSobolev N (projSNSobolev N u) = projSNSobolev N u := by apply PeriodicSobolev.ext; simp

/-- `u.val ∈ S_N` iff `projSNSobolev N u = u`. -/
theorem memTrigPoly_iff_projSNSobolev_eq {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    MemTrigPoly N u.val ↔ projSNSobolev N u = u := by
  rw [memTrigPoly_iff_projSNL2_eq, PeriodicSobolev.ext_iff, val_projSNSobolev]

/-- `projSNSobolev N` is self-adjoint in `PeriodicSobolev d L m`. -/
theorem inner_projSNSobolev_left {m : ℕ} (N : ℕ) (u v : PeriodicSobolev d L m) :
    ⟪projSNSobolev N u, v⟫_ℝ = ⟪u, projSNSobolev N v⟫_ℝ := by
  refine ((PeriodicSobolev.hasSum_inner (projSNSobolev N u) v).congr_fun fun k ↦ ?_).unique
    (PeriodicSobolev.hasSum_inner u (projSNSobolev N v))
  by_cases hk : k ∈ freqBox d N <;> simp [hk]

/-- `projSNSobolev N` is norm-contractive: `‖projSNSobolev N u‖ ≤ ‖u‖`. -/
theorem norm_projSNSobolev_le {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L m) :
    ‖projSNSobolev N u‖ ≤ ‖u‖ := by
  unfold projSNSobolev
  simpa only [one_mul] using
    norm_periodicMultiplierCLM_le (d := d) (L := L) (m := m) (s := 0)
      (fun k ↦ if k ∈ freqBox d N then 1 else 0) (fun k ↦ by simp only [neg_mem_freqBox_iff])
      ⟨1, fun k ↦ by by_cases hk : k ∈ freqBox d N <;> simp [hk]⟩
      zero_le_one (fun k ↦ by by_cases hk : k ∈ freqBox d N <;> simp [hk]) u

/-- **Commutation of `P_N` with the periodic Laplacian**:
`Δ (P_N u) = P_N (Δ u)` for all `u ∈ H^{m+2}_p([0, L]^d)`. -/
theorem periodicLaplacianL_projSNSobolev {m : ℕ} (N : ℕ) (u : PeriodicSobolev d L (m + 2)) :
    periodicLaplacianL d L m (projSNSobolev N u) =
      projSNSobolev N (periodicLaplacianL d L m u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k ∈ freqBox d N <;> simp [hk]
  · by_cases hk : k ∈ freqBox d N <;> simp [hk]

/-- Orthogonal Fourier projection `P_N` on `PeriodicSobolevReal d L s`. -/
def projSNReal {s : ℝ} (N : ℕ) :
    PeriodicSobolevReal d L s →L[ℝ] PeriodicSobolevReal d L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨projSNL2 N u.val, (memTrigPoly_projSNL2 N u.val).memPeriodicSobolevReal s⟩
      map_add' := fun _ _ ↦ PeriodicSobolevReal.ext (by simp)
      map_smul' := fun _ _ ↦ PeriodicSobolevReal.ext (by simp) }
    1 fun u ↦ by
      rw [one_mul]
      let pu : PeriodicSobolevReal d L s :=
        ⟨projSNL2 N u.val, (memTrigPoly_projSNL2 N u.val).memPeriodicSobolevReal s⟩
      have hsq : ‖pu‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hasSum_le (fun k ↦ by
          change L ^ d * (1 + periodicFreqSq L k) ^ s *
              (torusCosCoeff (projSNL2 N u.val) k ^ 2 + torusSinCoeff (projSNL2 N u.val) k ^ 2) ≤ _
          by_cases hk : k ∈ freqBox d N
          · simp [hk]
          · simp only [torusCosCoeff_projSNL2, torusSinCoeff_projSNL2, hk, ↓reduceIte, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
            exact mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (rpow_wt_pos' L s k).le)
              (by positivity))
          (PeriodicSobolevReal.hasSum_norm_sq pu) (PeriodicSobolevReal.hasSum_norm_sq u)
      change ‖pu‖ ≤ ‖u‖; nlinarith [norm_nonneg pu, norm_nonneg u]

@[simp, grind =]
theorem val_projSNReal {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) :
    (projSNReal N u).val = projSNL2 N u.val := by rfl

/-- Cosine Fourier coefficients of `projSNReal N u`. -/
@[grind =]
theorem torusCosCoeff_projSNReal {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) (k : Fin d → ℤ) :
    torusCosCoeff (projSNReal N u).val k =
      if k ∈ freqBox d N then torusCosCoeff u.val k else 0 := by
  rw [val_projSNReal, torusCosCoeff_projSNL2]

/-- Sine Fourier coefficients of `projSNReal N u`. -/
@[grind =]
theorem torusSinCoeff_projSNReal {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) (k : Fin d → ℤ) :
    torusSinCoeff (projSNReal N u).val k =
      if k ∈ freqBox d N then torusSinCoeff u.val k else 0 := by
  rw [val_projSNReal, torusSinCoeff_projSNL2]

/-- `projSNReal N u` belongs to $S_N$ (`MemTrigPoly N`). -/
theorem memTrigPoly_projSNReal {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) :
    MemTrigPoly N (projSNReal N u).val := memTrigPoly_projSNL2 N u.val

@[simp]
theorem projSNReal_idem {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) :
    projSNReal N (projSNReal N u) = projSNReal N u := by apply PeriodicSobolevReal.ext; simp

/-- `u.val ∈ S_N` iff `projSNReal N u = u`. -/
theorem memTrigPoly_iff_projSNReal_eq {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) :
    MemTrigPoly N u.val ↔ projSNReal N u = u := by
  rw [memTrigPoly_iff_projSNL2_eq, PeriodicSobolevReal.ext_iff, val_projSNReal]

/-- `projSNReal N` is self-adjoint in `PeriodicSobolevReal d L s`. -/
theorem inner_projSNReal_left {s : ℝ} (N : ℕ) (u v : PeriodicSobolevReal d L s) :
    ⟪projSNReal N u, v⟫_ℝ = ⟪u, projSNReal N v⟫_ℝ := by
  refine ((PeriodicSobolevReal.hasSum_inner (projSNReal N u) v).congr_fun fun k ↦ ?_).unique
    (PeriodicSobolevReal.hasSum_inner u (projSNReal N v))
  by_cases hk : k ∈ freqBox d N <;> simp [hk]

/-- `projSNReal N` is norm-contractive: `‖projSNReal N u‖ ≤ ‖u‖`. -/
theorem norm_projSNReal_le {s : ℝ} (N : ℕ) (u : PeriodicSobolevReal d L s) :
    ‖projSNReal N u‖ ≤ ‖u‖ := by
  have hsq : ‖projSNReal N u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      by_cases hk : k ∈ freqBox d N
      · simp [hk]
      · simp only [torusCosCoeff_projSNReal, torusSinCoeff_projSNReal, hk, ↓reduceIte, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (rpow_wt_pos' L s k).le)
          (by positivity))
      (PeriodicSobolevReal.hasSum_norm_sq (projSNReal N u))
      (PeriodicSobolevReal.hasSum_norm_sq u)
  nlinarith [norm_nonneg (projSNReal N u), norm_nonneg u]

/-- `projSNReal N` commutes with `PeriodicSobolevReal.toL2`. -/
theorem toL2_projSNReal {s : ℝ} [Fact (0 ≤ s)] (N : ℕ) (u : PeriodicSobolevReal d L s) :
    PeriodicSobolevReal.toL2 (projSNReal N u) = projSNL2 N (PeriodicSobolevReal.toL2 u) := by
  simp

/-- `projSNReal N` commutes with `PeriodicSobolevReal.toLower`. -/
theorem toLower_projSNReal {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (N : ℕ) (u : PeriodicSobolevReal d L s₂) :
    PeriodicSobolevReal.toLower h (projSNReal N u) =
      projSNReal N (PeriodicSobolevReal.toLower h u) := by apply PeriodicSobolevReal.ext; simp

/-- `projSNReal N` intertwines with `projSNSobolev N` under `PeriodicSobolevReal.equivNat`. -/
theorem equivNat_projSNReal (m : ℕ) (N : ℕ) (u : PeriodicSobolevReal d L (m : ℝ)) :
    PeriodicSobolevReal.equivNat d L m (projSNReal N u) =
      projSNSobolev N (PeriodicSobolevReal.equivNat d L m u) := by apply PeriodicSobolev.ext; simp

end Operators

/-! ### Canuto--Quarteroni Spectral Projection Error Bounds (`\label{lm:rhostima}`) -/

section ApproximationBounds

/-- **Spectral projection approximation estimate across real Sobolev orders**
(`arXiv:2102.06485v1`, `\label{lm:rhostima}`, `\eqref{eq:sobolev}`):
for every dimension `d : ℕ`, period `L > 0`, and real orders `μ ≤ s`, there exists a constant
`L_const > 0` (independent of `N` and `u`) such that for every `1 ≤ N` and every
`u : PeriodicSobolevReal d L s`,
`‖toLower hμs u - projSNReal N (toLower hμs u)‖ ≤ L_const * (N : ℝ) ^ (μ - s) * ‖u‖`. -/
theorem exists_norm_sub_projSNReal_le {d : ℕ} {L μ s : ℝ} [hL : Fact (0 < L)] (hμs : μ ≤ s) :
    ∃ L_const > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolevReal d L s,
      ‖PeriodicSobolevReal.toLower hμs u - projSNReal N (PeriodicSobolevReal.toLower hμs u)‖ ≤
        L_const * (N : ℝ) ^ (μ - s) * ‖u‖ := by
  let L_const : ℝ := (2 * Real.pi / L) ^ (μ - s)
  have hbase_c : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out
  have hLc_pos : 0 < L_const := Real.rpow_pos_of_pos hbase_c (μ - s)
  refine ⟨L_const, hLc_pos, fun {N} hN u ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  let α : ℝ := (L_const * (N : ℝ) ^ (μ - s)) ^ 2
  have hα_pos : 0 < α := sq_pos_of_pos (mul_pos hLc_pos (Real.rpow_pos_of_pos hN_pos (μ - s)))
  let rem : PeriodicSobolevReal d L μ :=
    PeriodicSobolevReal.toLower hμs u - projSNReal N (PeriodicSobolevReal.toLower hμs u)
  have hsq : ‖rem‖ ^ 2 ≤ α * ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolevReal.hasSum_norm_sq rem)
      ((PeriodicSobolevReal.hasSum_norm_sq u).mul_left α)
    rw [PeriodicSobolevReal.val_sub, torusCosCoeff_sub_periodic hL.out,
      torusSinCoeff_sub_periodic hL.out, torusCosCoeff_projSNReal, torusSinCoeff_projSNReal,
      PeriodicSobolevReal.val_toLower]
    by_cases hk : k ∈ freqBox d N
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero]
      exact mul_nonneg hα_pos.le
        (mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (rpow_wt_pos' L s k).le) (by positivity))
    · simp only [hk, ↓reduceIte, sub_zero]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, (N : ℝ) < |(k i : ℝ)| := by
        by_contra hall; push Not at hall; apply hk; rw [mem_freqBox_iff]
        intro i; have h1 := abs_le.1 (hall i)
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      have hfreq : (2 * Real.pi * (N : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
        have hstep : (2 * Real.pi * (N : ℝ) / L) ^ 2 ≤ (2 * Real.pi * (k i : ℝ) / L) ^ 2 := by
          rw [show (2 * Real.pi * (N : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (N : ℝ) ^ 2 by ring,
            show (2 * Real.pi * (k i : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * |(k i : ℝ)| ^ 2 by
              rw [sq_abs]; ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN_pos.le hi.le 2) (sq_nonneg _)
        rw [periodicFreqSq_def]
        exact hstep.trans (Finset.single_le_sum (f := fun j : Fin d ↦
          (2 * Real.pi * (k j : ℝ) / L) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have hw_pos : 0 < 1 + periodicFreqSq L k :=
        lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
      have hwt : (1 + periodicFreqSq L k) ^ μ ≤ α * (1 + periodicFreqSq L k) ^ s := by
        have hbase_N : 0 < 2 * Real.pi * (N : ℝ) / L := div_pos (by positivity) hL.out
        have hα_eq : α = ((2 * Real.pi * (N : ℝ) / L) ^ 2) ^ (μ - s) := by
          dsimp only [α, L_const]
          rw [← Real.mul_rpow hbase_c.le hN_pos.le,
            show 2 * Real.pi / L * (N : ℝ) = 2 * Real.pi * (N : ℝ) / L by ring,
            ← Real.rpow_natCast (_ ^ (μ - s)) 2, ← Real.rpow_mul hbase_N.le,
            ← Real.rpow_natCast (2 * Real.pi * (N : ℝ) / L) 2, ← Real.rpow_mul hbase_N.le]
          congr 1; push_cast; ring
        have hrpow_le : (1 + periodicFreqSq L k) ^ (μ - s) ≤ α := by
          rw [hα_eq]
          exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hbase_N) (by linarith) (by linarith)
        calc (1 + periodicFreqSq L k) ^ μ
            = (1 + periodicFreqSq L k) ^ (μ - s) * (1 + periodicFreqSq L k) ^ s := by
                rw [← Real.rpow_add hw_pos]; congr 1; ring
          _ ≤ α * (1 + periodicFreqSq L k) ^ s :=
                mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_pos_of_pos hw_pos s).le
      calc L ^ d * (1 + periodicFreqSq L k) ^ μ *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)
          ≤ L ^ d * (α * (1 + periodicFreqSq L k) ^ s) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hwt (pow_nonneg hL.out.le d)) (by positivity)
        _ = α * (L ^ d * (1 + periodicFreqSq L k) ^ s *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
  have hnonneg : 0 ≤ L_const * (N : ℝ) ^ (μ - s) * ‖u‖ :=
    mul_nonneg (mul_nonneg hLc_pos.le (Real.rpow_pos_of_pos hN_pos _).le) (norm_nonneg u)
  have hsq' : ‖rem‖ ^ 2 ≤ (L_const * (N : ℝ) ^ (μ - s) * ‖u‖) ^ 2 := by
    simpa only [α, mul_pow] using hsq
  change ‖rem‖ ≤ L_const * (N : ℝ) ^ (μ - s) * ‖u‖; nlinarith [norm_nonneg rem]

/-- Mesh-size `(Δx = (b - a) / N)` form of the real-order spectral approximation estimate on
$V = [a, b]^d$ with period `L = b - a > 0` (`μ ≤ s`, `1 ≤ N`). -/
theorem exists_norm_sub_projSNReal_mesh_le {d : ℕ} {a b μ s : ℝ} (hab : a < b) (hμs : μ ≤ s) :
    have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    ∃ M_const > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolevReal d (b - a) s,
      ‖PeriodicSobolevReal.toLower hμs u - projSNReal N (PeriodicSobolevReal.toLower hμs u)‖ ≤
        M_const * ((b - a) / (N : ℝ)) ^ (s - μ) * ‖u‖ := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  have hL_pos : 0 < b - a := sub_pos.2 hab
  obtain ⟨Lc, hLc, hbd⟩ := exists_norm_sub_projSNReal_le (d := d) (L := b - a) hμs
  refine ⟨Lc * (b - a) ^ (μ - s), mul_pos hLc (Real.rpow_pos_of_pos hL_pos _), fun {N} hN u ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  refine (hbd hN u).trans_eq ?_
  have hdiv : ((b - a) / (N : ℝ)) ^ (s - μ) = (b - a) ^ (s - μ) * (N : ℝ) ^ (μ - s) := by
    rw [Real.div_rpow hL_pos.le hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le,
      show -(s - μ) = μ - s by ring]
  have hcancel : (b - a) ^ (μ - s) * (b - a) ^ (s - μ) = 1 := by
    rw [← Real.rpow_add hL_pos, show μ - s + (s - μ) = 0 by ring, Real.rpow_zero]
  rw [hdiv]
  calc Lc * (N : ℝ) ^ (μ - s) * ‖u‖
      = Lc * ((b - a) ^ (μ - s) * (b - a) ^ (s - μ)) * (N : ℝ) ^ (μ - s) * ‖u‖ := by
          rw [hcancel, mul_one]
    _ = Lc * (b - a) ^ (μ - s) * ((b - a) ^ (s - μ) * (N : ℝ) ^ (μ - s)) * ‖u‖ := by ring

/-- Integer-order corollary of the spectral projection error bound (`m₁ ≤ m₂`, `1 ≤ N`). -/
theorem exists_norm_sub_projSNSobolev_le {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    ∃ (L_const M_mesh : ℝ), 0 < L_const ∧ 0 < M_mesh ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ u : PeriodicSobolev d L m₂,
        ‖PeriodicSobolev.toLower hm u - projSNSobolev N (PeriodicSobolev.toLower hm u)‖ ≤
          L_const * (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ)) * ‖u‖ ∧
        ‖PeriodicSobolev.toLower hm u - projSNSobolev N (PeriodicSobolev.toLower hm u)‖ ≤
          M_mesh * (L / (N : ℝ)) ^ (m₂ - m₁) * ‖u‖ := by
  have hμs : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.2 hm
  obtain ⟨Lc, hLc, hbd⟩ := exists_norm_sub_projSNReal_le (d := d) (L := L) hμs
  let M_mesh : ℝ := Lc * L ^ ((m₁ : ℝ) - (m₂ : ℝ))
  refine ⟨Lc, M_mesh, hLc, mul_pos hLc (Real.rpow_pos_of_pos hL.out _), fun {N} hN u ↦ ?_⟩
  let uR : PeriodicSobolevReal d L (m₂ : ℝ) := (PeriodicSobolevReal.equivNat d L m₂).symm u
  have hrem_eq :
      PeriodicSobolevReal.equivNat d L m₁
        (PeriodicSobolevReal.toLower hμs uR - projSNReal N (PeriodicSobolevReal.toLower hμs uR)) =
      PeriodicSobolev.toLower hm u - projSNSobolev N (PeriodicSobolev.toLower hm u) := by
    rw [map_sub, PeriodicSobolevReal.equivNat_toLower hm uR, equivNat_projSNReal,
      PeriodicSobolevReal.equivNat_toLower hm uR, LinearIsometryEquiv.apply_symm_apply]
  have h1 : ‖PeriodicSobolev.toLower hm u - projSNSobolev N (PeriodicSobolev.toLower hm u)‖ ≤
      Lc * (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ)) * ‖u‖ := by
    rw [← hrem_eq, LinearIsometryEquiv.norm_map,
      ← (PeriodicSobolevReal.equivNat d L m₂).symm.norm_map u]
    exact hbd hN uR
  refine ⟨h1, h1.trans_eq ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hpow_div : (L / (N : ℝ)) ^ (m₂ - m₁) = L ^ ((m₂ : ℝ) - (m₁ : ℝ)) *
      (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ)) := by
    rw [← Real.rpow_natCast (L / (N : ℝ)) (m₂ - m₁), Nat.cast_sub hm,
      Real.div_rpow hL.out.le hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le,
      show -((m₂ : ℝ) - (m₁ : ℝ)) = (m₁ : ℝ) - (m₂ : ℝ) by ring]
  have hcancel : L ^ ((m₁ : ℝ) - (m₂ : ℝ)) * L ^ ((m₂ : ℝ) - (m₁ : ℝ)) = 1 := by
    rw [← Real.rpow_add hL.out, show (m₁ : ℝ) - (m₂ : ℝ) + ((m₂ : ℝ) - (m₁ : ℝ)) = 0 by ring,
      Real.rpow_zero]
  dsimp only [M_mesh]; rw [hpow_div]
  calc Lc * (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ)) * ‖u‖
      = Lc * (L ^ ((m₁ : ℝ) - (m₂ : ℝ)) * L ^ ((m₂ : ℝ) - (m₁ : ℝ))) *
          (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ)) * ‖u‖ := by rw [hcancel, mul_one]
    _ = Lc * L ^ ((m₁ : ℝ) - (m₂ : ℝ)) *
          (L ^ ((m₂ : ℝ) - (m₁ : ℝ)) * (N : ℝ) ^ ((m₁ : ℝ) - (m₂ : ℝ))) * ‖u‖ := by ring

end ApproximationBounds

end SpectralProjection

/-! ### Part 2. Linear Peridynamic Operator $\mathcal{L}$, Truncated $\mathcal{L}_N$, & Spectrum -/

section PeridynamicOperators

/-- Fourier symbol of the 2D linear peridynamic operator with micromodulus `C`:
`σ_C(k) = ∫_V C(z) (cos(2π k · z) - 1) dμ_L(z)`. -/
def peridynamicSymbol (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (k : Fin 2 → ℤ) : ℝ :=
  ∫ z, C z * ((mFourier k z).re - 1) ∂(periodicBoxMeasure 2 L)

/-- Definitional unfolding of `peridynamicSymbol`. -/
theorem peridynamicSymbol_def (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (k : Fin 2 → ℤ) :
    peridynamicSymbol L C k = ∫ z, C z * ((mFourier k z).re - 1) ∂(periodicBoxMeasure 2 L) := by
  rfl

/-- `peridynamicSymbol L C` is even in `k` for every `C`. -/
@[simp]
theorem peridynamicSymbol_neg (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (k : Fin 2 → ℤ) :
    peridynamicSymbol L C (-k) = peridynamicSymbol L C k := by
  rw [peridynamicSymbol_def, peridynamicSymbol_def]
  congr 1; ext z; rw [mFourier_neg]; simp

/-- `peridynamicSymbol L C 0 = 0` since `mFourier 0 = 1`. -/
@[simp]
theorem peridynamicSymbol_zero (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) :
    peridynamicSymbol L C 0 = 0 := by
  rw [peridynamicSymbol_def]
  have hzero : (fun z : UnitAddTorus (Fin 2) ↦ C z * ((mFourier 0 z).re - 1)) = fun _ ↦ 0 := by
    funext z; rw [mFourier_zero]; simp
  rw [hzero, integral_zero]

private theorem abs_re_mFourier_sub_one_le_two (k : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    |(mFourier k z).re - 1| ≤ 2 ∧ (mFourier k z).re - 1 ≤ 0 := by
  obtain ⟨hl, hu⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k z))
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

/-- Uniform symbol bound `|peridynamicSymbol L C k| ≤ 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)`. -/
theorem abs_peridynamicSymbol_le {L : ℝ} {C : UnitAddTorus (Fin 2) → ℝ}
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (k : Fin 2 → ℤ) :
    |peridynamicSymbol L C k| ≤ 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L) := by
  rw [peridynamicSymbol_def, ← Real.norm_eq_abs]
  calc ‖∫ z, C z * ((mFourier k z).re - 1) ∂(periodicBoxMeasure 2 L)‖
      ≤ ∫ z, ‖C z * ((mFourier k z).re - 1)‖ ∂(periodicBoxMeasure 2 L) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, 2 * |C z| ∂(periodicBoxMeasure 2 L) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hInt.norm.const_mul 2) (Eventually.of_forall fun z ↦ by
            change ‖C z * ((mFourier k z).re - 1)‖ ≤ 2 * |C z|
            rw [Real.norm_eq_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (abs_re_mFourier_sub_one_le_two k z).1 (abs_nonneg _))
    _ = 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L) := integral_const_mul 2 _

/-- For a nonnegative integrable micromodulus `C ≥ 0`,
`-(2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)) ≤ peridynamicSymbol L C k ≤ 0`. -/
theorem peridynamicSymbol_bounds_of_nonneg {L : ℝ} {C : UnitAddTorus (Fin 2) → ℝ}
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (hNonneg : ∀ z, 0 ≤ C z) (k : Fin 2 → ℤ) :
    -(2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)) ≤ peridynamicSymbol L C k ∧
      peridynamicSymbol L C k ≤ 0 := by
  have habs := abs_peridynamicSymbol_le hInt k
  rw [integral_congr_ae (Eventually.of_forall fun z ↦ abs_of_nonneg (hNonneg z))] at habs
  refine ⟨(abs_le.1 habs).1, ?_⟩
  rw [peridynamicSymbol_def]
  exact integral_nonpos fun z ↦
    mul_nonpos_of_nonneg_of_nonpos (hNonneg z) (abs_re_mFourier_sub_one_le_two k z).2

/-- Bounded 2D linear peridynamic Fourier multiplier
`linearPeridynamicCLM : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m` (`s = 0`). -/
def linearPeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m : ℕ) :
    PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m :=
  periodicMultiplierCLM (d := 2) (L := L) (m := m) (s := 0)
    (peridynamicSymbol L C) (peridynamicSymbol_neg L C)
    ⟨2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L), fun k ↦ by
      rw [pow_zero, mul_one]; exact abs_peridynamicSymbol_le hInt k⟩

@[simp, grind =]
theorem torusCosCoeff_linearPeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m : ℕ)
    (u : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
    torusCosCoeff (linearPeridynamicCLM C hInt m u).val k =
      peridynamicSymbol L C k * torusCosCoeff u.val k := by
  unfold linearPeridynamicCLM; rw [torusCosCoeff_periodicMultiplierCLM]

@[simp, grind =]
theorem torusSinCoeff_linearPeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m : ℕ)
    (u : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
    torusSinCoeff (linearPeridynamicCLM C hInt m u).val k =
      peridynamicSymbol L C k * torusSinCoeff u.val k := by
  unfold linearPeridynamicCLM; rw [torusSinCoeff_periodicMultiplierCLM]

/-- Semi-discrete spectral peridynamic operator `L_N = P_N ∘ L_lin` on `PeriodicSobolev 2 L m`. -/
def discretePeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) :
    PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m :=
  (projSNSobolev N).comp (linearPeridynamicCLM C hInt m)

/-- Definitional unfolding of `discretePeridynamicCLM`. -/
theorem discretePeridynamicCLM_def {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) :
    discretePeridynamicCLM C hInt m N =
      (projSNSobolev N).comp (linearPeridynamicCLM C hInt m) := by rfl

@[simp, grind =]
theorem discretePeridynamicCLM_apply {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) (u : PeriodicSobolev 2 L m) :
    discretePeridynamicCLM C hInt m N u =
      projSNSobolev N (linearPeridynamicCLM C hInt m u) := by rfl

/-- Cosine Fourier coefficients of `discretePeridynamicCLM C hInt m N u`. -/
@[grind =]
theorem torusCosCoeff_discretePeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    (u : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
    torusCosCoeff (discretePeridynamicCLM C hInt m N u).val k =
      if k ∈ freqBox 2 N then peridynamicSymbol L C k * torusCosCoeff u.val k else 0 := by
  rw [discretePeridynamicCLM_apply, torusCosCoeff_projSNSobolev,
    torusCosCoeff_linearPeridynamicCLM]

/-- Sine Fourier coefficients of `discretePeridynamicCLM C hInt m N u`. -/
@[grind =]
theorem torusSinCoeff_discretePeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    (u : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
    torusSinCoeff (discretePeridynamicCLM C hInt m N u).val k =
      if k ∈ freqBox 2 N then peridynamicSymbol L C k * torusSinCoeff u.val k else 0 := by
  rw [discretePeridynamicCLM_apply, torusSinCoeff_projSNSobolev,
    torusSinCoeff_linearPeridynamicCLM]

/-- Valid operator identity `P_N (L_N u) = L_N u` (`\eqref{eq:duality}`). -/
theorem projSNSobolev_discretePeridynamicCLM {L : ℝ} [Fact (0 < L)] (C : UnitAddTorus (Fin 2) → ℝ)
    (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) (u : PeriodicSobolev 2 L m) :
    projSNSobolev N (discretePeridynamicCLM C hInt m N u) =
      discretePeridynamicCLM C hInt m N u := by simp

/-- Valid operator commutation identity `L_N (P_N u) = P_N (L_lin u)` (`\eqref{eq:duality}`). -/
theorem discretePeridynamicCLM_projSNSobolev {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    (u : PeriodicSobolev 2 L m) :
    discretePeridynamicCLM C hInt m N (projSNSobolev N u) =
      projSNSobolev N (linearPeridynamicCLM C hInt m u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k ∈ freqBox 2 N <;> simp [hk]
  · by_cases hk : k ∈ freqBox 2 N <;> simp [hk]

/-- On trigonometric polynomials `u ∈ S_N`, `L_N u = L_lin u` (`\eqref{eq:duality}` on $S_N$). -/
theorem discretePeridynamicCLM_eq_linearPeridynamicCLM_of_memTrigPoly {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    {u : PeriodicSobolev 2 L m} (hu : MemTrigPoly N u.val) :
    discretePeridynamicCLM C hInt m N u = linearPeridynamicCLM C hInt m u := by
  rw [memTrigPoly_iff] at hu
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k ∈ freqBox 2 N <;> [simp [hk]; simp [hk, (hu k hk).1]]
  · by_cases hk : k ∈ freqBox 2 N <;> [simp [hk]; simp [hk, (hu k hk).2]]

/-! ### Canonical Genuine Horizon-Supported Micromodulus Benchmark `tentMicromodulus` -/

/-- Canonical continuous, even, nonnegative, horizon-supported micromodulus on the scaled 2-torus:
`tentMicromodulus L δ z = max 0 (δ² - L² (‖z₀‖² + ‖z₁‖²))`. -/
def tentMicromodulus (L δ : ℝ) (z : UnitAddTorus (Fin 2)) : ℝ :=
  max 0 (δ ^ 2 - L ^ 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2))

/-- Definitional unfolding of `tentMicromodulus`. -/
theorem tentMicromodulus_def (L δ : ℝ) (z : UnitAddTorus (Fin 2)) :
    tentMicromodulus L δ z = max 0 (δ ^ 2 - L ^ 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) := by rfl

/-- `tentMicromodulus L δ` is continuous on `UnitAddTorus (Fin 2)`. -/
theorem continuous_tentMicromodulus (L δ : ℝ) : Continuous (tentMicromodulus L δ) := by
  unfold tentMicromodulus; fun_prop

/-- `tentMicromodulus L δ` is integrable with respect to `periodicBoxMeasure 2 L`. -/
theorem integrable_tentMicromodulus (L δ : ℝ) :
    Integrable (tentMicromodulus L δ) (periodicBoxMeasure 2 L) :=
  (continuous_tentMicromodulus L δ).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- `tentMicromodulus L δ` is pointwise nonnegative. -/
theorem tentMicromodulus_nonneg (L δ : ℝ) (z : UnitAddTorus (Fin 2)) :
    0 ≤ tentMicromodulus L δ z := le_max_left _ _

@[simp]
theorem tentMicromodulus_neg (L δ : ℝ) (z : UnitAddTorus (Fin 2)) :
    tentMicromodulus L δ (-z) = tentMicromodulus L δ z := by
  simp only [tentMicromodulus_def, Pi.neg_apply, norm_neg]

/-- Finite-horizon cutoff property: `tentMicromodulus L δ z = 0` outside the horizon ball. -/
theorem tentMicromodulus_eq_zero_of_horizon_le {L δ : ℝ} {z : UnitAddTorus (Fin 2)}
    (hz : δ ^ 2 ≤ L ^ 2 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2)) :
    tentMicromodulus L δ z = 0 := max_eq_left (by linarith)

/-- Strict positivity of `∫ z, tentMicromodulus L δ z ∂(periodicBoxMeasure 2 L)` (`0 < L, δ`). -/
theorem integral_tentMicromodulus_pos {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    0 < ∫ z, tentMicromodulus L δ z ∂(periodicBoxMeasure 2 L) := by
  rw [integral_periodicBoxMeasure_real hL.le]
  refine mul_pos (pow_pos hL 2) (integral_pos_of_integrable_nonneg_ne_zero
    (x := (0 : UnitAddTorus (Fin 2))) (continuous_tentMicromodulus L δ)
    ((continuous_tentMicromodulus L δ).integrable_of_hasCompactSupport (.of_compactSpace _))
    (tentMicromodulus_nonneg L δ) ?_)
  have h0 : tentMicromodulus L δ 0 = δ ^ 2 := by
    simp [tentMicromodulus_def, max_eq_right (sq_nonneg δ)]
  rw [h0]; positivity

/-- Every nonzero wavevector `k ≠ 0` has strictly negative peridynamic symbol under
`tentMicromodulus L δ` (`0 < L`, `0 < δ`): `0 < -peridynamicSymbol L (tentMicromodulus L δ) k`. -/
theorem neg_peridynamicSymbol_tentMicromodulus_pos {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < -peridynamicSymbol L (tentMicromodulus L δ) k := by
  rw [peridynamicSymbol_def, integral_periodicBoxMeasure_real hL.le]
  have hrew : -(L ^ 2 * ∫ z, tentMicromodulus L δ z * ((mFourier k z).re - 1)) =
      L ^ 2 * ∫ z, tentMicromodulus L δ z * (1 - (mFourier k z).re) := by
    have hfun : (fun z ↦ -(tentMicromodulus L δ z * ((mFourier k z).re - 1))) =
        fun z ↦ tentMicromodulus L δ z * (1 - (mFourier k z).re) := funext fun _ ↦ by ring
    rw [← mul_neg, ← integral_neg, hfun]
  rw [hrew]
  refine mul_pos (pow_pos hL 2) ?_
  let F : UnitAddTorus (Fin 2) → ℝ := fun z ↦ tentMicromodulus L δ z * (1 - (mFourier k z).re)
  have hF_cont : Continuous F :=
    (continuous_tentMicromodulus L δ).mul
      (continuous_const.sub (Complex.continuous_re.comp (mFourier k).continuous))
  have hF_nonneg (z : UnitAddTorus (Fin 2)) : 0 ≤ F z :=
    mul_nonneg (tentMicromodulus_nonneg L δ z)
      (by linarith [(abs_re_mFourier_sub_one_le_two k z).2])
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 2, k i ≠ 0 := by
    by_contra hall; push Not at hall; exact hk (funext hall)
  let r : ℝ := min (δ / (2 * L)) (1 / (4 * |(k i₀ : ℝ)|))
  have hk_abs_pos : 0 < |(k i₀ : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hi₀)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_half : |r| ≤ |1| / 2 := by
    rw [abs_of_pos hr_pos, abs_one]
    have h1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    have h2 : r ≤ 1 / (4 * |(k i₀ : ℝ)|) := min_le_right _ _
    have h3 : 1 / (4 * |(k i₀ : ℝ)|) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  let z₀ : UnitAddTorus (Fin 2) := fun j ↦ if j = i₀ then ((r : ℝ) : UnitAddCircle) else 0
  have hz₀_norm (j : Fin 2) : ‖z₀ j‖ = if j = i₀ then r else 0 := by
    dsimp only [z₀]; split_ifs
    · rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 hr_le_half, abs_of_pos hr_pos]
    · exact norm_zero
  have htent_pos : 0 < tentMicromodulus L δ z₀ := by
    rw [tentMicromodulus_def, lt_max_iff]; right
    have hsum_sq : ‖z₀ 0‖ ^ 2 + ‖z₀ 1‖ ^ 2 = r ^ 2 := by
      rw [hz₀_norm 0, hz₀_norm 1]; fin_cases i₀ <;> simp
    rw [hsum_sq]
    have hr_lt : L * r ≤ δ / 2 := by
      have h2 := mul_le_mul_of_nonneg_left (min_le_left _ _ : r ≤ δ / (2 * L)) hL.le
      rwa [show L * (δ / (2 * L)) = δ / 2 by field_simp [hL.ne']] at h2
    have hsq : L ^ 2 * r ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr_lt 2
    nlinarith
  have hcos_lt : (mFourier k z₀).re < 1 := by
    have hz₀_coe : z₀ = fun j : Fin 2 ↦ ((if j = i₀ then r else 0 : ℝ) : UnitAddCircle) := by
      funext j; dsimp only [z₀]; split_ifs <;> simp
    rw [hz₀_coe, TauCeti.UnitAddTorus.mFourier_coe_apply]
    let θ : ℝ := 2 * Real.pi * ((k i₀ : ℝ) * r)
    have harg : (2 * ↑Real.pi * I * ∑ j : Fin 2, (k j : ℂ) * ((if j = i₀ then r else 0 : ℝ) : ℂ)) =
        (θ : ℂ) * I := by
      have hsum : (∑ j : Fin 2, (k j : ℂ) * ((if j = i₀ then r else 0 : ℝ) : ℂ)) =
          (k i₀ : ℂ) * (r : ℂ) := by
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hsum]; dsimp only [θ]; push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero]
    have hθ_ne0 : θ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (mul_ne_zero (Int.cast_ne_zero.2 hi₀) hr_pos.ne')
    have hθ_abs : |θ| ≤ Real.pi / 2 := by
      dsimp only [θ]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_pos hr_pos]
      have h1 : |(k i₀ : ℝ)| * r ≤ 1 / 4 := by
        calc |(k i₀ : ℝ)| * r ≤ |(k i₀ : ℝ)| * (1 / (4 * |(k i₀ : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hk_abs_pos.le
          _ = 1 / 4 := by field_simp [hk_abs_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    have hsin_ne : Real.sin (|θ| / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos (abs_pos.2 hθ_ne0))
        (by linarith [Real.pi_pos])).ne'
    have hcos_abs : Real.cos |θ| < 1 := by
      have hident : 1 - Real.cos |θ| = 2 * Real.sin (|θ| / 2) ^ 2 := by
        have h := Real.cos_two_mul (|θ| / 2)
        rw [show 2 * (|θ| / 2) = |θ| by ring] at h
        linarith [Real.sin_sq_add_cos_sq (|θ| / 2)]
      linarith [sq_pos_of_ne_zero hsin_ne]
    rwa [Real.cos_abs] at hcos_abs
  exact integral_pos_of_integrable_nonneg_ne_zero hF_cont
    (hF_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) hF_nonneg
    (mul_pos htent_pos (by linarith)).ne'

/-! ### Discrepancy Counterexamples & Repaired Spectral Theory (`\label{lm:spectral}`) -/

private def singleCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ : Fin 2 → ℤ) :
    PeriodicSobolev 2 L m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = k₀ ∨ k = -k₀ then 1 else 0) (fun _ ↦ 0)
    (fun k ↦ by
      by_cases h1 : k = k₀
      · subst h1; simp
      · by_cases h2 : k = -k₀
        · subst h2; simp
        · simp [h1, h2, show -k ≠ k₀ from fun h ↦ h2 (by rw [← h, neg_neg]),
            show -k ≠ -k₀ from fun h ↦ h1 (neg_inj.1 h)])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk.1, hk.2])

private theorem torusCosCoeff_singleCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ k : Fin 2 → ℤ) :
    torusCosCoeff (singleCosMode (L := L) m k₀).val k = if k = k₀ ∨ k = -k₀ then 1 else 0 :=
  PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

private theorem torusSinCoeff_singleCosMode {L : ℝ} [Fact (0 < L)] (m : ℕ) (k₀ k : Fin 2 → ℤ) :
    torusSinCoeff (singleCosMode (L := L) m k₀).val k = 0 :=
  PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- **Counterexample to the printed identity $P_N \mathcal{L}_N = \mathcal{L}$ in
`\eqref{eq:duality}`**:
for `tentMicromodulus L δ` (`0 < δ < L / 2`) and every `N : ℕ`, there exists
`u : PeriodicSobolev 2 L 2` such that `projSNSobolev N (discretePeridynamicCLM ... 2 N u) ≠
linearPeridynamicCLM ... 2 u`. -/
theorem exists_projSNSobolev_discretePeridynamicCLM_ne {L δ : ℝ} [hL : Fact (0 < L)]
    (hδ : 0 < δ) (_hδL : δ < L / 2) (N : ℕ) :
    ∃ u : PeriodicSobolev 2 L 2,
      projSNSobolev N (discretePeridynamicCLM (tentMicromodulus L δ)
        (integrable_tentMicromodulus L δ) 2 N u) ≠
        linearPeridynamicCLM (tentMicromodulus L δ) (integrable_tentMicromodulus L δ) 2 u := by
  let kHi : Fin 2 → ℤ := ![((N : ℤ) + 1), 0]
  have hkHi_ne0 : kHi ≠ 0 := fun h ↦ by have := congrFun h 0; simp [kHi] at this; omega
  have hkHi_notMem : kHi ∉ freqBox 2 N := by
    rw [mem_freqBox_iff]; push Not; exact ⟨0, fun _ ↦ by simp [kHi]⟩
  refine ⟨singleCosMode 2 kHi, fun heq ↦ ?_⟩
  have hc := congrArg (fun w : PeriodicSobolev 2 L 2 ↦ torusCosCoeff w.val kHi) heq
  rw [projSNSobolev_discretePeridynamicCLM, torusCosCoeff_discretePeridynamicCLM,
    ite_eq_right hkHi_notMem, torusCosCoeff_linearPeridynamicCLM, torusCosCoeff_singleCosMode,
    ite_eq_left (Or.inl rfl), mul_one] at hc
  linarith [neg_peridynamicSymbol_tentMicromodulus_pos hL.out hδ hkHi_ne0]

/-- Any mode `k₀ ∈ freqBox 2 N` contributes the eigenvalue `-peridynamicSymbol L C k₀` to
`spectrum ℝ (-discretePeridynamicCLM C hInt m N)`. -/
theorem neg_peridynamicSymbol_mem_spectrum_neg_discretePeridynamicCLM {L : ℝ} [hL : Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    {k₀ : Fin 2 → ℤ} (hk₀ : k₀ ∈ freqBox 2 N) :
    -peridynamicSymbol L C k₀ ∈ spectrum ℝ (-discretePeridynamicCLM C hInt m N) := by
  let μ : ℝ := -peridynamicSymbol L C k₀
  rw [spectrum.mem_iff]
  rintro ⟨U, hU⟩
  let ek : PeriodicSobolev 2 L m := singleCosMode m k₀
  have hek_ne : ek ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun w : PeriodicSobolev 2 L m ↦ torusCosCoeff w.val k₀) h0
    have hcos1 : torusCosCoeff ek.val k₀ = 1 := by
      simpa using torusCosCoeff_singleCosMode (L := L) m k₀ k₀
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out, hcos1] at hc
    linarith
  have heig : (algebraMap ℝ (PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m) μ -
      (-discretePeridynamicCLM C hInt m N)) ek = 0 := by
    rw [sub_neg_eq_add, add_apply, ContinuousLinearMap.algebraMap_apply]
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul, torusCosCoeff_add_periodic hL.out,
        torusCosCoeff_smul_periodic hL.out, torusCosCoeff_discretePeridynamicCLM,
        PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out]
      by_cases h1 : k = k₀
      · subst h1; simp [ek, torusCosCoeff_singleCosMode, hk₀, μ]
      · by_cases h2 : k = -k₀
        · subst h2
          simp [ek, torusCosCoeff_singleCosMode, neg_mem_freqBox_iff.2 hk₀, peridynamicSymbol_neg,
            μ]
        · simp [ek, torusCosCoeff_singleCosMode, h1, h2]
    · rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul, torusSinCoeff_add_periodic hL.out,
        torusSinCoeff_smul_periodic hL.out, torusSinCoeff_discretePeridynamicCLM,
        PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out]
      simp [ek, torusSinCoeff_singleCosMode]
  have h1 : (↑(U⁻¹) * ↑U : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m) ek = ek := by
    rw [Units.inv_mul]; rfl
  rw [hU] at h1
  change (↑(U⁻¹) : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m)
    ((algebraMap ℝ _ μ - (-discretePeridynamicCLM C hInt m N)) ek) = ek at h1
  rw [heig, map_zero] at h1
  exact hek_ne h1.symm

/-- Constant displacements belong to `ker (-L_N)`, hence `0 ∈ spectrum ℝ (-L_N)`. -/
theorem zero_mem_spectrum_neg_discretePeridynamicCLM {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) :
    (0 : ℝ) ∈ spectrum ℝ (-discretePeridynamicCLM C hInt m N) := by
  simpa using neg_peridynamicSymbol_mem_spectrum_neg_discretePeridynamicCLM C hInt m N
    (zero_mem_freqBox 2 N)

/-- **Refutation of a strictly positive lower spectral bound for $-\mathcal{L}_N$**
(`\label{lm:spectral}`, part (a)):
because `0 ∈ spectrum ℝ (-L_N)`, there cannot exist `lam_lower > 0` and `B` with
`spectrum ℝ (-L_N) ⊆ [lam_lower, B]`. -/
theorem not_exists_pos_lower_bound_spectrum_neg_discretePeridynamicCLM {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ) :
    ¬ ∃ (lam_lower B : ℝ), 0 < lam_lower ∧
      spectrum ℝ (-discretePeridynamicCLM C hInt m N) ⊆ Set.Icc lam_lower B := by
  rintro ⟨lam_lower, B, hpos, hsub⟩
  linarith [(hsub (zero_mem_spectrum_neg_discretePeridynamicCLM C hInt m N)).1]

/-- **Refutation of an $O((\Delta x)^2)$ upper spectral bound for $-\mathcal{L}_N$**
(`\label{lm:spectral}`, part (b)):
for `tentMicromodulus L δ` (`0 < δ < L / 2`), mode `![1, 0]` has strictly positive eigenvalue
`μ₁₀ > 0` independent of `N` for all `N ≥ 1`, refuting `sp(-L_N) ⊆ [A, lam_upper * (L / N)²]`. -/
theorem not_exists_meshSq_upper_bound_spectrum_neg_discretePeridynamicCLM {L δ : ℝ}
    [hL : Fact (0 < L)] (hδ : 0 < δ) (_hδL : δ < L / 2) (m : ℕ) :
    ¬ ∃ (A lam_upper : ℝ), ∀ N : ℕ, 1 ≤ N →
      spectrum ℝ (-discretePeridynamicCLM (tentMicromodulus L δ)
        (integrable_tentMicromodulus L δ) m N) ⊆
          Set.Icc A (lam_upper * (L / (N : ℝ)) ^ 2) := by
  rintro ⟨A, lam_upper, hsub⟩
  let k10 : Fin 2 → ℤ := ![1, 0]
  have hk10_ne0 : k10 ≠ 0 := fun h ↦ by have := congrFun h 0; simp [k10] at this
  let μ₁₀ : ℝ := -peridynamicSymbol L (tentMicromodulus L δ) k10
  have hμ_pos : 0 < μ₁₀ := neg_peridynamicSymbol_tentMicromodulus_pos hL.out hδ hk10_ne0
  let B : ℝ := max lam_upper 1 * L ^ 2
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (pow_pos hL.out 2)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (Real.sqrt (B / μ₁₀))
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_gt : Real.sqrt (B / μ₁₀) < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
  have hk10_mem : k10 ∈ freqBox 2 N := by
    rw [mem_freqBox_iff]; intro i; fin_cases i <;> simp [k10]; omega
  have hle_upper : μ₁₀ ≤ lam_upper * (L / (N : ℝ)) ^ 2 :=
    (hsub N hN1 (neg_peridynamicSymbol_mem_spectrum_neg_discretePeridynamicCLM
      (tentMicromodulus L δ) (integrable_tentMicromodulus L δ) m N hk10_mem)).2
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have hsq_gt : B / μ₁₀ < (N : ℝ) ^ 2 := by
    have hp := pow_lt_pow_left₀ hN_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at hp
  have hB_lt : B < (N : ℝ) ^ 2 * μ₁₀ := (div_lt_iff₀ hμ_pos).1 hsq_gt
  have hupper_le : lam_upper * (L / (N : ℝ)) ^ 2 * (N : ℝ) ^ 2 ≤ B := by
    rw [show lam_upper * (L / (N : ℝ)) ^ 2 * (N : ℝ) ^ 2 = lam_upper * L ^ 2 by
      field_simp [hN_pos.ne']]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg L)
  linarith [mul_le_mul_of_nonneg_right hle_upper (sq_nonneg (N : ℝ))]

/-- Self-adjointness of `linearPeridynamicCLM` in `PeriodicSobolev 2 L m`. -/
theorem inner_linearPeridynamicCLM_symm {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m : ℕ)
    (u v : PeriodicSobolev 2 L m) :
    ⟪linearPeridynamicCLM C hInt m u, v⟫_ℝ = ⟪u, linearPeridynamicCLM C hInt m v⟫_ℝ := by
  refine ((PeriodicSobolev.hasSum_inner (linearPeridynamicCLM C hInt m u) v).congr_fun fun k ↦
    ?_).unique (PeriodicSobolev.hasSum_inner u (linearPeridynamicCLM C hInt m v))
  simp only [torusCosCoeff_linearPeridynamicCLM, torusSinCoeff_linearPeridynamicCLM]; ring

/-- Self-adjointness of `discretePeridynamicCLM` in `PeriodicSobolev 2 L m`. -/
theorem inner_discretePeridynamicCLM_symm {L : ℝ} [Fact (0 < L)]
    (C : UnitAddTorus (Fin 2) → ℝ) (hInt : Integrable C (periodicBoxMeasure 2 L)) (m N : ℕ)
    (u v : PeriodicSobolev 2 L m) :
    ⟪discretePeridynamicCLM C hInt m N u, v⟫_ℝ = ⟪u, discretePeridynamicCLM C hInt m N v⟫_ℝ := by
  refine ((PeriodicSobolev.hasSum_inner (discretePeridynamicCLM C hInt m N u) v).congr_fun fun k ↦
    ?_).unique (PeriodicSobolev.hasSum_inner u (discretePeridynamicCLM C hInt m N v))
  by_cases hk : k ∈ freqBox 2 N <;> simp only [torusCosCoeff_discretePeridynamicCLM,
    torusSinCoeff_discretePeridynamicCLM, hk, ↓reduceIte] <;> ring

/-- Positive semi-definiteness and `[0, 2γ]` quadratic-form bounds for `-linearPeridynamicCLM`. -/
theorem inner_neg_linearPeridynamicCLM_bounds {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) (m : ℕ) (u : PeriodicSobolev 2 L m) :
    0 ≤ ⟪-linearPeridynamicCLM C hInt m u, u⟫_ℝ ∧
      ⟪-linearPeridynamicCLM C hInt m u, u⟫_ℝ ≤
        (2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)) * ‖u‖ ^ 2 := by
  let γ2 : ℝ := 2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)
  have hhs := PeriodicSobolev.hasSum_inner (-linearPeridynamicCLM C hInt m u) u
  have hterm (k : Fin 2 → ℤ) :
      0 ≤ L ^ 2 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff (-linearPeridynamicCLM C hInt m u).val k * torusCosCoeff u.val k +
            torusSinCoeff (-linearPeridynamicCLM C hInt m u).val k * torusSinCoeff u.val k) ∧
      L ^ 2 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff (-linearPeridynamicCLM C hInt m u).val k * torusCosCoeff u.val k +
            torusSinCoeff (-linearPeridynamicCLM C hInt m u).val k * torusSinCoeff u.val k) ≤
        γ2 * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    obtain ⟨hlo, hhi⟩ := peridynamicSymbol_bounds_of_nonneg hInt hNonneg k
    rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic hL.out,
      torusSinCoeff_neg_periodic hL.out, torusCosCoeff_linearPeridynamicCLM,
      torusSinCoeff_linearPeridynamicCLM]
    have hw : 0 ≤ L ^ 2 * (1 + periodicFreqSq L k) ^ m :=
      mul_nonneg (pow_nonneg hL.out.le 2) (one_add_periodicFreqSq_pow_pos L m k).le
    have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
    have heq : L ^ 2 * (1 + periodicFreqSq L k) ^ m *
        (-(peridynamicSymbol L C k * torusCosCoeff u.val k) * torusCosCoeff u.val k +
          -(peridynamicSymbol L C k * torusSinCoeff u.val k) * torusSinCoeff u.val k) =
        (-peridynamicSymbol L C k) * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by ring
    rw [heq]
    exact ⟨mul_nonneg (by linarith) (mul_nonneg hw hcs),
      mul_le_mul_of_nonneg_right (by dsimp [γ2]; linarith) (mul_nonneg hw hcs)⟩
  exact ⟨hasSum_le (fun k ↦ (hterm k).1) hasSum_zero hhs,
    hasSum_le (fun k ↦ (hterm k).2) hhs ((PeriodicSobolev.hasSum_norm_sq u).mul_left γ2)⟩

/-- Positive semi-definiteness and `[0, 2γ]` quadratic-form bounds for `-discretePeridynamicCLM`. -/
theorem inner_neg_discretePeridynamicCLM_bounds {L : ℝ} [Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) (m N : ℕ) (u : PeriodicSobolev 2 L m) :
    0 ≤ ⟪-discretePeridynamicCLM C hInt m N u, u⟫_ℝ ∧
      ⟪-discretePeridynamicCLM C hInt m N u, u⟫_ℝ ≤
        (2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)) * ‖u‖ ^ 2 := by
  have hrew : ⟪-discretePeridynamicCLM C hInt m N u, u⟫_ℝ =
      ⟪-linearPeridynamicCLM C hInt m (projSNSobolev N u), projSNSobolev N u⟫_ℝ := by
    have hcomm : projSNSobolev N (linearPeridynamicCLM C hInt m (projSNSobolev N u)) =
        projSNSobolev N (linearPeridynamicCLM C hInt m u) :=
      discretePeridynamicCLM_projSNSobolev C hInt m N u
    rw [inner_neg_left, inner_neg_left, discretePeridynamicCLM_apply, ← hcomm,
      inner_projSNSobolev_left]
  rw [hrew]
  obtain ⟨h0, hbd⟩ := inner_neg_linearPeridynamicCLM_bounds hInt hNonneg m (projSNSobolev N u)
  exact ⟨h0, hbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projSNSobolev_le N u) 2)
    (mul_nonneg zero_le_two (integral_nonneg hNonneg)))⟩

/-- **Sharp repaired spectral inclusion for $-\mathcal{L}_N$** (`\label{lm:spectral}`):
for every nonnegative integrable micromodulus `C` on `UnitAddTorus (Fin 2)` (`0 < L`), regularity
order `m : ℕ`, and cutoff `N : ℕ`,
`spectrum ℝ (-discretePeridynamicCLM C hInt m N) ⊆ [0, 2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)]`. -/
theorem spectrum_neg_discretePeridynamicCLM_subset_Icc {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (hNonneg : ∀ z, 0 ≤ C z) (m N : ℕ) :
    spectrum ℝ (-discretePeridynamicCLM C hInt m N) ⊆
      Set.Icc 0 (2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)) := by
  let γ2 : ℝ := 2 * ∫ z, C z ∂(periodicBoxMeasure 2 L)
  have hγ2_nonneg : 0 ≤ γ2 := mul_nonneg zero_le_two (integral_nonneg hNonneg)
  intro μ hμ; by_contra hnotMem
  have hgap_ex : ∃ δ > 0, ∀ k : Fin 2 → ℤ,
      δ ≤ |μ - if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0| := by
    have hcases : μ < 0 ∨ γ2 < μ := by
      by_contra hc; push Not at hc; exact hnotMem ⟨hc.1, hc.2⟩
    have hval_in (k : Fin 2 → ℤ) :
        0 ≤ (if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0) ∧
        (if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0) ≤ γ2 := by
      by_cases hk : k ∈ freqBox 2 N
      · simp only [hk, ↓reduceIte]
        obtain ⟨hlo, hhi⟩ := peridynamicSymbol_bounds_of_nonneg hInt hNonneg k
        exact ⟨by linarith, by dsimp [γ2]; linarith⟩
      · simp [hk, hγ2_nonneg]
    rcases hcases with hlt | hgt
    · exact ⟨-μ, by linarith, fun k ↦ by
        have h0 := (hval_in k).1; rw [abs_of_neg (by linarith)]; linarith⟩
    · exact ⟨μ - γ2, by linarith, fun k ↦ by
        have h1 := (hval_in k).2; rw [abs_of_pos (by linarith)]; linarith⟩
  obtain ⟨δ, hδ_pos, hgap⟩ := hgap_ex
  let σ : (Fin 2 → ℤ) → ℝ := fun k ↦
    (μ - if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0)⁻¹
  have hEven : ∀ k, σ (-k) = σ k := fun k ↦ by
    simp only [σ, neg_mem_freqBox_iff, peridynamicSymbol_neg]
  have hBound : ∃ B, ∀ k, |σ k| ≤ B * (1 + periodicFreqSq L k) ^ 0 :=
    ⟨δ⁻¹, fun k ↦ by rw [pow_zero, mul_one, abs_inv]; exact inv_anti₀ hδ_pos (hgap k)⟩
  let R : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m :=
    periodicMultiplierCLM (d := 2) (L := L) (m := m) (s := 0) σ hEven hBound
  let T : PeriodicSobolev 2 L m →L[ℝ] PeriodicSobolev 2 L m :=
    algebraMap ℝ _ μ - (-discretePeridynamicCLM C hInt m N)
  have hne_zero (k : Fin 2 → ℤ) :
      μ - (if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0) ≠ 0 := by
    intro hz; have := hgap k; rw [hz, abs_zero] at this; linarith
  have hT_cos (w : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
      torusCosCoeff (T w).val k =
        (μ - if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0) *
          torusCosCoeff w.val k := by
    have hTw : T w = μ • w + discretePeridynamicCLM C hInt m N w := by
      dsimp only [T]; rw [sub_neg_eq_add, add_apply, ContinuousLinearMap.algebraMap_apply]
    rw [hTw, PeriodicSobolev.val_add, PeriodicSobolev.val_smul, torusCosCoeff_add_periodic hL.out,
      torusCosCoeff_smul_periodic hL.out, torusCosCoeff_discretePeridynamicCLM]
    by_cases hk : k ∈ freqBox 2 N <;> simp only [hk, ↓reduceIte] <;> ring
  have hT_sin (w : PeriodicSobolev 2 L m) (k : Fin 2 → ℤ) :
      torusSinCoeff (T w).val k =
        (μ - if k ∈ freqBox 2 N then -peridynamicSymbol L C k else 0) *
          torusSinCoeff w.val k := by
    have hTw : T w = μ • w + discretePeridynamicCLM C hInt m N w := by
      dsimp only [T]; rw [sub_neg_eq_add, add_apply, ContinuousLinearMap.algebraMap_apply]
    rw [hTw, PeriodicSobolev.val_add, PeriodicSobolev.val_smul, torusSinCoeff_add_periodic hL.out,
      torusSinCoeff_smul_periodic hL.out, torusSinCoeff_discretePeridynamicCLM]
    by_cases hk : k ∈ freqBox 2 N <;> simp only [hk, ↓reduceIte] <;> ring
  have hTR : T * R = 1 := by
    ext u : 1; apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · change torusCosCoeff (T (R u)).val k = torusCosCoeff u.val k
      rw [hT_cos, torusCosCoeff_periodicMultiplierCLM, ← mul_assoc]; dsimp only [σ]
      rw [mul_inv_cancel₀ (hne_zero k), one_mul]
    · change torusSinCoeff (T (R u)).val k = torusSinCoeff u.val k
      rw [hT_sin, torusSinCoeff_periodicMultiplierCLM, ← mul_assoc]; dsimp only [σ]
      rw [mul_inv_cancel₀ (hne_zero k), one_mul]
  have hRT : R * T = 1 := by
    ext u : 1; apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · change torusCosCoeff (R (T u)).val k = torusCosCoeff u.val k
      rw [torusCosCoeff_periodicMultiplierCLM, hT_cos, ← mul_assoc]; dsimp only [σ]
      rw [inv_mul_cancel₀ (hne_zero k), one_mul]
    · change torusSinCoeff (R (T u)).val k = torusSinCoeff u.val k
      rw [torusSinCoeff_periodicMultiplierCLM, hT_sin, ← mul_assoc]; dsimp only [σ]
      rw [inv_mul_cancel₀ (hne_zero k), one_mul]
  exact (spectrum.mem_iff.1 hμ) (Units.isUnit ⟨T, R, hTR, hRT⟩)

/-- **Strict zero-mean coercivity of $-\mathcal{L}_N$ on $S_N$**:
when `1 ≤ N` and `-peridynamicSymbol L C k > 0` for every nonzero `k ∈ freqBox 2 N` (in particular
for `tentMicromodulus L δ`), there exists `lam_min > 0` such that for every
`u : PeriodicSobolev 2 L m` with `MemTrigPoly N u.val` and `IsPeriodicZeroMean u.val`,
`lam_min * ‖u‖ ^ 2 ≤ ⟪-discretePeridynamicCLM C hInt m N u, u⟫_ℝ`. -/
theorem exists_coercive_neg_discretePeridynamicCLM_zeroMean {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    {N : ℕ} (hN : 1 ≤ N)
    (hPos : ∀ k ∈ freqBox 2 N, k ≠ 0 → 0 < -peridynamicSymbol L C k) (m : ℕ) :
    ∃ lam_min > 0, ∀ u : PeriodicSobolev 2 L m,
      MemTrigPoly N u.val → IsPeriodicZeroMean u.val →
        lam_min * ‖u‖ ^ 2 ≤ ⟪-discretePeridynamicCLM C hInt m N u, u⟫_ℝ := by
  let S_nz : Finset (Fin 2 → ℤ) := (freqBox 2 N).filter fun k ↦ k ≠ 0
  have hS_ne : S_nz.Nonempty := ⟨![1, 0], Finset.mem_filter.2
    ⟨by rw [mem_freqBox_iff]; intro i; fin_cases i <;> simp; omega,
     fun h ↦ by have := congrFun h 0; simp at this⟩⟩
  let lam_min : ℝ := S_nz.inf' hS_ne fun k ↦ -peridynamicSymbol L C k
  have hlam_pos : 0 < lam_min := (Finset.lt_inf'_iff _).2 fun k hk ↦
    hPos k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2
  refine ⟨lam_min, hlam_pos, fun u hu_trig hu_zm ↦ ?_⟩
  refine hasSum_le (fun k ↦ ?_) ((PeriodicSobolev.hasSum_norm_sq u).mul_left lam_min)
    (PeriodicSobolev.hasSum_inner (-discretePeridynamicCLM C hInt m N u) u)
  rw [PeriodicSobolev.val_neg, torusCosCoeff_neg_periodic hL.out,
    torusSinCoeff_neg_periodic hL.out, torusCosCoeff_discretePeridynamicCLM,
    torusSinCoeff_discretePeridynamicCLM]
  by_cases hk : k ∈ freqBox 2 N
  · simp only [hk, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; rw [isPeriodicZeroMean_iff] at hu_zm; simp [hu_zm, torusSinCoeff_zero]
    · have hle : lam_min ≤ -peridynamicSymbol L C k :=
        Finset.inf'_le (fun j ↦ -peridynamicSymbol L C j) (Finset.mem_filter.2 ⟨hk, hk0⟩)
      have hw : 0 ≤ L ^ 2 * (1 + periodicFreqSq L k) ^ m :=
        mul_nonneg (pow_nonneg hL.out.le 2) (one_add_periodicFreqSq_pow_pos L m k).le
      have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
      calc lam_min * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))
          ≤ (-peridynamicSymbol L C k) * (L ^ 2 * (1 + periodicFreqSq L k) ^ m *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg hw hcs)
        _ = L ^ 2 * (1 + periodicFreqSq L k) ^ m *
              (-(peridynamicSymbol L C k * torusCosCoeff u.val k) * torusCosCoeff u.val k +
                -(peridynamicSymbol L C k * torusSinCoeff u.val k) * torusSinCoeff u.val k) := by
            ring
  · obtain ⟨hc, hs⟩ := (memTrigPoly_iff N u.val).1 hu_trig k hk; simp [hk, hc, hs]

end PeridynamicOperators

end Papers.arxiv_2102_06485

