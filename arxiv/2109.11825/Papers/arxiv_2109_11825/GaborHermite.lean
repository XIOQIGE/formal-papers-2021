module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannTransform
public import Papers.arxiv_2109_11825.SamplingToMZ

import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import PaperLib.Analysis.SeipSamplingInterpolation.SeipWallstenSufficiency
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Gabor Frames for Subspaces Spanned by Hermite Functions

This module formalizes Section 7 and the Gabor-frame application of Section 1 of Karlheinz
Gröchenig and Joaquim Ortega-Cerdà (*Marcinkiewicz-Zygmund Inequalities for Polynomials in Fock
Space*, `arXiv:2109.11825`) in `namespace Papers.arxiv_2109_11825`:

1. **`π`-normalized Hermite functions, subspaces, and Bargmann transform**: transports the
   canonical `α = 1` Hermite basis `scaledHermiteHilbertBasis` and Bargmann transform
   `bargmannTransform` via the unitary `L²(ℝ)` dilation `D_{√π}` and Fock dilation
   `fockDilation 1 ((√π)⁻¹)` to obtain:
   - the `L²`-normalized Hermite functions `hermiteFunctionPi k` (with `h₀(t) = 2^{1/4} e^{-π t²}`),
     orthonormal `HilbertBasis` `hermiteBasisPi`, and finite-dimensional Hermite signal subspaces
     `hermiteSubspacePi n = span {h₀, …, hₙ}` of dimension `n + 1`;
   - the unitary Bargmann transform `bargmannTransformPi : Lp ℂ 2 volume ≃ₗᵢ[ℂ] BargmannFockSpace
     Real.pi` satisfying the integral formula `B f (z) = 2^{1/4} ∫ t, f t * exp (2π z t - π t²) dt
     * exp (-π z² / 2)`, mapping `hermiteBasisPi k` to `fockMonomial Real.pi k`, and mapping
     `hermiteSubspacePi n` onto `fockPolySubspace n`.
2. **Coherent-state identities and Fock-sampling / Gabor-frame equivalence**: defines the
   normalized Gaussian Gabor atoms `gaborGaussianAtom z = M_{-Im z} T_{Re z} h₀` (Section 7) and
   `gaborTimeFreqAtom z = M_{Im z} T_{Re z} h₀` (Section 1 `π(z) h₀`), computes their Bargmann
   images as phase multiples of `fockNormKernel Real.pi z` and `fockNormKernel Real.pi (conj z)`,
   proves complex-conjugation invariance of sampling sets in `BargmannFockSpace Real.pi`, and
   establishes the equivalence between `(A, B)`-sampling in `BargmannFockSpace Real.pi` and
   `(A, B)`-Hilbert Gabor frames in `L²(ℝ, ℂ)` for both conventions.
3. **Subspace Gabor frame theorems and discrepancy witnesses**: transfers the weighted Fock
   polynomial sampling theorem
   (`exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet`) through
   `bargmannTransformPi` to obtain uniform `(A / 2, B)`-frame bounds on `hermiteSubspacePi n`
   (both in direct `L²` inner-product form and as `InnerProductSpace.IsHilbertFrame` on
   orthogonally projected atoms) for `{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ n + √n * τ}` in both the Section 7
   (`gaborGaussianAtom`) and Section 1 (`gaborTimeFreqAtom`) conventions, and refutes the linear
   norm lower-bound typo `A * ‖f‖₂` appearing in the source displays.

## Main declarations

Inside `namespace Papers.arxiv_2109_11825`:

- `hermiteFunctionPi`, `hermiteFunctionPi_def`, `hermiteFunctionPi_apply`,
  `hermiteFunctionPi_zero`, `hermiteBasisPi`, `hermiteBasisPi_apply`, `coeFn_hermiteBasisPi`,
  `hermiteSubspacePi`, `hermiteSubspacePi_def`, `hermiteBasisPi_mem_hermiteSubspacePi`,
  `hermiteSubspacePi_mono`, `instFiniteDimensionalHermiteSubspacePi`,
  `instCompleteSpaceHermiteSubspacePi`, `finrank_hermiteSubspacePi`,
  `instNontrivialHermiteSubspacePi`
- `bargmannTransformPi`, `bargmannTransformPi_apply`, `bargmannTransformPi_hermiteBasisPi`,
  `map_hermiteSubspacePi_bargmannTransformPi`
- `gaborGaussianAtom`, `gaborGaussianAtom_def`, `norm_gaborGaussianAtom`, `gaborTimeFreqAtom`,
  `gaborTimeFreqAtom_def`, `norm_gaborTimeFreqAtom`, `bargmannTransformPi_gaborGaussianAtom`,
  `bargmannTransformPi_gaborTimeFreqAtom`, `norm_inner_gaborGaussianAtom`,
  `norm_inner_gaborTimeFreqAtom`
- `fockConj`, `fockConj_apply`, `norm_fockConj`, `fockConj_fockConj`,
  `isSamplingSet_bargmannFock_pi_conj_iff`,
  `isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborGaussianAtom`,
  `isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborTimeFreqAtom`
- `exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet`,
  `exists_tau_isHilbertFrame_orthogonalProjection_gaborGaussianAtom`,
  `exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet`,
  `exists_tau_isHilbertFrame_orthogonalProjection_gaborTimeFreqAtom`,
  `not_linear_norm_lower_bound_gabor_subspace`,
  `exists_isSamplingSet_not_gabor_subspace_frame_zero`

## Source correspondence

From `mz-fock-final.tex` (Section 1 lines 275–296 and Section 7
lines 1559–1619), inside `namespace Papers.arxiv_2109_11825`:

- Section 1 (lines 278–281, time-frequency shifts and `h_0(t) = 2^{1/4} e^{-π t²}`):
  `hermiteFunctionPi`, `hermiteFunctionPi_zero`, `hermiteBasisPi`, `hermiteSubspacePi`,
  `gaborTimeFreqAtom`.
- Section 7 (line 1567, Bargmann transform integral formula and property (i)):
  `bargmannTransformPi`, `bargmannTransformPi_apply`.
- Section 7 (lines 1577–1582, property (ii)):
  `gaborGaussianAtom`, `bargmannTransformPi_gaborGaussianAtom`, `norm_inner_gaborGaussianAtom`.
- Section 7 (lines 1584–1588, property (iii)):
  `bargmannTransformPi_hermiteBasisPi`, `map_hermiteSubspacePi_bargmannTransformPi`.
- Section 7 (lines 1591–1593, Gabor-frame / Fock-sampling equivalence):
  `isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborGaussianAtom`,
  `isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborTimeFreqAtom`.
- Section 7 Theorem (lines 1602–1619):
  `exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet`,
  `exists_tau_isHilbertFrame_orthogonalProjection_gaborGaussianAtom`.
- Section 1 Theorem (lines 285–296):
  `exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet`,
  `exists_tau_isHilbertFrame_orthogonalProjection_gaborTimeFreqAtom`.

## Formalization Notes

1. In `mz-fock-final.tex` (lines 292 and 1609), the lower frame bound is printed as `A \|f\|_2`
   instead of `A \|f\|_2^2`. The literal linear-norm inequality fails on every finite set `S ⊆ ℂ`
   for sufficiently small nonzero `f ∈ V_0`, witnessed by
   `not_linear_norm_lower_bound_gabor_subspace`; the formalized theorems use the squared norm
   `(A / 2) * ‖f‖ ^ 2`.
2. In `mz-fock-final.tex` (lines 285–296 and 1602–1619), the Gabor subspace frame theorems omit a
   lower degree threshold `n ≥ n₀`. Whenever `Λ` is a Fock sampling set with `0 ∉ Λ` (e.g. a
   shifted supercritical lattice), at `n = 0` the truncated set
   `{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ 0 + √0 * τ} = Λ ∩ {0}` is empty, so no positive lower frame bound can
   hold on `hermiteSubspacePi 0`, witnessed by `exists_isSamplingSet_not_gabor_subspace_frame_zero`;
   the formalized theorems therefore include `∃ n₀ : ℕ, ∀ n ≥ n₀`.
3. In `mz-fock-final.tex` (lines 1577–1580), `\phi_z(t) = e^{-2\pi i y t} e^{-\pi (t - x)^2}` omits
   the `2^{1/4}` normalization of `h_0` and the display `B \phi_z(w) = e^{\pi \bar{z} w}` omits the
   unimodular phase `e^{-\pi i x y}` and Gaussian normalization `e^{-\pi |z|^2 / 2}`. Using the
   unit-norm atom `gaborGaussianAtom z = M_{-y} T_x h_0`, the exact Bargmann image is
   `exp (-π i x y) • fockNormKernel Real.pi z`, giving the exact modulus identity
   `‖⟪f, gaborGaussianAtom z⟫_ℂ‖ ^ 2 = ‖bargmannTransformPi f z‖ ^ 2 * exp (-π * ‖z‖ ^ 2)`.
-/

public noncomputable section

namespace Papers.arxiv_2109_11825

open Complex
open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### 1. `π`-Normalized Hermite Functions, Subspaces, and Unitary Bargmann Transform -/

private lemma sqrt_pi_ne_zero : Real.sqrt Real.pi ≠ 0 :=
  (Real.sqrt_pos.mpr Real.pi_pos).ne'

private def dilateSqrtPi : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt Real.pi) sqrt_pi_ne_zero

private instance instNeZeroInvSqrtPiComplex :
    NeZero (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹) :=
  ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr sqrt_pi_ne_zero)⟩

private lemma one_div_norm_inv_sqrt_pi_sq :
    (1 : ℝ) / ‖((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹‖ ^ 2 = Real.pi := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt Real.pi_pos.le, one_div, inv_inv]

/-- The `π`-normalized `k`-th Hermite function on `ℝ`, given by
`h_k(t) = π^{1/4} * scaledHermiteFunction k (√π * t)`, whose zeroth mode is the normalized
Gaussian `h_0(t) = 2^{1/4} exp (-π t²)`. -/
def hermiteFunctionPi (k : ℕ) (t : ℝ) : ℂ :=
  ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) * scaledHermiteFunction k (Real.sqrt Real.pi * t)

/-- Definitional equation for `Papers.arxiv_2109_11825.hermiteFunctionPi`. -/
theorem hermiteFunctionPi_def (k : ℕ) :
    hermiteFunctionPi k = fun t : ℝ ↦
      ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        scaledHermiteFunction k (Real.sqrt Real.pi * t) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2109_11825.hermiteFunctionPi`. -/
@[grind =] theorem hermiteFunctionPi_apply (k : ℕ) (t : ℝ) :
    hermiteFunctionPi k t =
      ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
        scaledHermiteFunction k (Real.sqrt Real.pi * t) := by rfl

/-- The zeroth `π`-normalized Hermite function is the normalized Gaussian
`h_0(t) = 2^{1/4} exp (-π t²)`. -/
@[simp, grind =] theorem hermiteFunctionPi_zero (t : ℝ) :
    hermiteFunctionPi 0 t =
      (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) := by
  rw [hermiteFunctionPi_apply, scaledHermiteFunction_zero, ← mul_assoc]
  have hcoef : ((Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) = (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.div_rpow zero_le_two Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul Real.pi_pos.le, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) = (1 : ℝ) / 4 by norm_num,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos Real.pi_pos _).ne']
  have hexp : -(((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2) = -(Real.pi : ℂ) * (t : ℂ) ^ 2 := by
    rw [Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hcoef, hexp]

/-- The `π`-normalized Hermite orthonormal `HilbertBasis` of `L²(ℝ, ℂ)`, obtained by transporting
`scaledHermiteHilbertBasis` under the unitary dilation `D_{√π}`. -/
def hermiteBasisPi : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr (dilateSqrtPi.symm.trans scaledHermiteHilbertBasis.repr)

/-- Each basis vector `hermiteBasisPi k` is the `D_{√π}`-image of `scaledHermiteHilbertBasis k`. -/
theorem hermiteBasisPi_apply (k : ℕ) :
    hermiteBasisPi k =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos).ne'
        (scaledHermiteHilbertBasis k) := by
  have h := hermiteBasisPi.repr_self k
  simp only [hermiteBasisPi, LinearIsometryEquiv.trans_apply] at h
  have h2 := congrArg scaledHermiteHilbertBasis.repr.symm h
  rw [LinearIsometryEquiv.symm_apply_apply, HilbertBasis.repr_symm_single] at h2
  exact (LinearIsometryEquiv.symm_apply_eq dilateSqrtPi).mp h2

/-- Almost-everywhere representative of `hermiteBasisPi k` is `hermiteFunctionPi k`. -/
theorem coeFn_hermiteBasisPi (k : ℕ) :
    (⇑(hermiteBasisPi k) : ℝ → ℂ) =ᵐ[volume] hermiteFunctionPi k := by
  rw [hermiteBasisPi_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (Real.sqrt Real.pi) sqrt_pi_ne_zero
      (scaledHermiteHilbertBasis k),
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) sqrt_pi_ne_zero).ae_eq_comp
      (coeFn_scaledHermiteHilbertBasis k)] with t h1 h2
  simp only [Function.comp_apply, smul_eq_mul, Complex.real_smul, hfin,
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), ← Real.sqrt_eq_rpow] at h1 h2
  rw [h1, h2, hermiteFunctionPi_apply]

/-- The finite-dimensional Hermite signal subspace `V_n = span {h_0, …, h_n}` inside
`L²(ℝ, ℂ)`. -/
def hermiteSubspacePi (n : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.span ℂ (hermiteBasisPi '' Set.Iic n)

/-- Definitional equation for `Papers.arxiv_2109_11825.hermiteSubspacePi`. -/
theorem hermiteSubspacePi_def (n : ℕ) :
    hermiteSubspacePi n = Submodule.span ℂ (hermiteBasisPi '' Set.Iic n) := by rfl

/-- Every basis vector `hermiteBasisPi k` with `k ≤ n` lies in `hermiteSubspacePi n`. -/
theorem hermiteBasisPi_mem_hermiteSubspacePi {k n : ℕ} (hkn : k ≤ n) :
    hermiteBasisPi k ∈ hermiteSubspacePi n :=
  Submodule.subset_span ⟨k, hkn, rfl⟩

/-- Monotonicity of Hermite subspaces: `m ≤ n` implies
`hermiteSubspacePi m ≤ hermiteSubspacePi n`. -/
theorem hermiteSubspacePi_mono : Monotone hermiteSubspacePi := fun _ _ hmn ↦
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))

/-- Each Hermite subspace `hermiteSubspacePi n` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalHermiteSubspacePi (n : ℕ) :
    FiniteDimensional ℂ (hermiteSubspacePi n) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Iic n).image hermiteBasisPi)

/-- Each Hermite subspace `hermiteSubspacePi n` is a complete Hilbert subspace. -/
instance instCompleteSpaceHermiteSubspacePi (n : ℕ) : CompleteSpace (hermiteSubspacePi n) :=
  FiniteDimensional.completeSpace ℂ (hermiteSubspacePi n)

/-- Every Hermite subspace `hermiteSubspacePi n` is nontrivial (contains `h_0`). -/
instance instNontrivialHermiteSubspacePi (n : ℕ) : Nontrivial (hermiteSubspacePi n) :=
  ⟨⟨hermiteBasisPi 0, hermiteBasisPi_mem_hermiteSubspacePi (Nat.zero_le n)⟩, 0, fun h ↦ by
    have h0 : hermiteBasisPi 0 = 0 := congrArg Subtype.val h
    have hn : ‖hermiteBasisPi 0‖ = 1 := hermiteBasisPi.orthonormal.1 0
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn⟩

private def fockCast {α β : ℝ} (h : α = β) :
    BargmannFockSpace α ≃ₗᵢ[ℂ] BargmannFockSpace β where
  toFun f := h ▸ f
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl
  invFun g := h.symm ▸ g
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl
  norm_map' _ := by subst h; rfl

private lemma fockCast_apply {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)] (h : α = β)
    (f : BargmannFockSpace α) (z : ℂ) : fockCast h f z = f z := by
  subst h; rfl

private def fockDilationOneToPi :
    BargmannFockSpace (1 : ℝ) ≃ₗᵢ[ℂ] BargmannFockSpace Real.pi :=
  (fockDilation (1 : ℝ) (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹)).trans
    (fockCast one_div_norm_inv_sqrt_pi_sq)

private lemma fockDilationOneToPi_apply (f : BargmannFockSpace (1 : ℝ)) (z : ℂ) :
    fockDilationOneToPi f z = f (((Real.sqrt Real.pi : ℝ) : ℂ) * z) := by
  simp only [fockDilationOneToPi, LinearIsometryEquiv.trans_apply]
  rw [fockCast_apply, fockDilation_apply, div_inv_eq_mul, mul_comm]

private lemma fockDilationOneToPi_fockNormKernel (w : ℂ) :
    fockDilationOneToPi (fockNormKernel (1 : ℝ) w) =
      fockNormKernel Real.pi (((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * w) := by
  ext z
  rw [fockDilationOneToPi_apply, fockNormKernel_apply, fockNormKernel_apply]
  congr 1
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    inv_pow, Real.sq_sqrt Real.pi_pos.le, map_mul, map_inv₀, Complex.conj_ofReal]
  have hpi : (Real.pi : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt_pi_ne_zero
  have hpi' : Real.pi / 2 * (Real.pi⁻¹ * ‖w‖ ^ 2) = 1 / 2 * ‖w‖ ^ 2 := by
    field_simp [Real.pi_pos.ne']
  rw [hpi', hpi]
  field_simp [hsq]
  simp

private lemma fockDilationOneToPi_fockMonomial (k : ℕ) :
    fockDilationOneToPi (fockMonomial (1 : ℝ) k) = fockMonomial Real.pi k := by
  ext z
  rw [fockDilationOneToPi_apply, fockMonomial_apply, fockMonomial_apply, mul_pow, ← mul_assoc,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 2
  have hpow : Real.sqrt Real.pi ^ k = Real.sqrt (Real.pi ^ k) :=
    (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp <| by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt Real.pi_pos.le,
        Real.sq_sqrt (pow_nonneg Real.pi_pos.le k)]
  rw [one_pow, hpow, ← Real.sqrt_mul (by positivity), one_div, inv_mul_eq_div]

/-- The `π`-normalized unitary Bargmann transform
`B : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] BargmannFockSpace Real.pi`, satisfying
`(B f) z = 2^{1/4} * (∫ t, f t * exp (2π z t - π t²)) * exp (-π z² / 2)`. -/
def bargmannTransformPi : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] BargmannFockSpace Real.pi :=
  dilateSqrtPi.symm.trans (bargmannTransform.trans fockDilationOneToPi)

/-- The `π`-normalized unitary Bargmann transform maps the `k`-th `π`-normalized Hermite basis
vector `hermiteBasisPi k` to `fockMonomial Real.pi k`. -/
@[simp] theorem bargmannTransformPi_hermiteBasisPi (k : ℕ) :
    bargmannTransformPi (hermiteBasisPi k) = fockMonomial Real.pi k := by
  simp only [bargmannTransformPi, LinearIsometryEquiv.trans_apply]
  have hsymm : dilateSqrtPi.symm (hermiteBasisPi k) = scaledHermiteHilbertBasis k := by
    rw [hermiteBasisPi_apply]; exact dilateSqrtPi.symm_apply_apply _
  rw [hsymm, bargmannTransform_scaledHermiteHilbertBasis_eq_fockMonomial,
    fockDilationOneToPi_fockMonomial]

/-- The `π`-normalized Bargmann transform `bargmannTransformPi` maps the Hermite signal subspace
`hermiteSubspacePi n` onto the polynomial subspace `fockPolySubspace n`. -/
theorem map_hermiteSubspacePi_bargmannTransformPi (n : ℕ) :
    Submodule.map bargmannTransformPi.toLinearMap (hermiteSubspacePi n) = fockPolySubspace n := by
  rw [hermiteSubspacePi_def, fockPolySubspace_def, Submodule.map_span, ← Set.image_comp]
  refine congrArg (Submodule.span ℂ) (Set.image_congr fun k _ ↦ ?_)
  exact bargmannTransformPi_hermiteBasisPi k

/-- Dimension of `hermiteSubspacePi n`: `Module.finrank ℂ (hermiteSubspacePi n) = n + 1`. -/
theorem finrank_hermiteSubspacePi (n : ℕ) :
    Module.finrank ℂ (hermiteSubspacePi n) = n + 1 := by
  have heq : hermiteSubspacePi n ≃ₗ[ℂ] fockPolySubspace n :=
    (bargmannTransformPi.toLinearEquiv.submoduleMap (hermiteSubspacePi n)).trans
      (LinearEquiv.ofEq _ _ (map_hermiteSubspacePi_bargmannTransformPi n))
  rw [heq.finrank_eq, finrank_fockPolySubspace]

/-- Integral representation of `bargmannTransformPi`: pointwise evaluation of
`bargmannTransformPi f` at `z : ℂ` equals
`2^{1/4} * (∫ t : ℝ, f t * exp (2π z t - π t²)) * exp (-π z² / 2)`. -/
theorem bargmannTransformPi_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    bargmannTransformPi f z =
      (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
        (∫ t : ℝ, (f : ℝ → ℂ) t *
          Complex.exp (2 * (Real.pi : ℂ) * z * (t : ℂ) - (Real.pi : ℂ) * (t : ℂ) ^ 2)) *
        Complex.exp (-(Real.pi : ℂ) * z ^ 2 / 2) := by
  simp only [bargmannTransformPi, LinearIsometryEquiv.trans_apply]
  rw [fockDilationOneToPi_apply, bargmannTransform_apply]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hae : (⇑(dilateSqrtPi.symm f) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        (f : ℝ → ℂ) ((Real.sqrt Real.pi)⁻¹ * u) := by
    have hsymm : dilateSqrtPi.symm =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt Real.pi)⁻¹ (inv_ne_zero sqrt_pi_ne_zero) :=
      Lp.dilateLinearIsometryEquiv_symm (Real.sqrt Real.pi) sqrt_pi_ne_zero
    rw [hsymm]
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (Real.sqrt Real.pi)⁻¹
      (inv_ne_zero sqrt_pi_ne_zero) f] with u hu
    simp only [hfin, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)),
      ← Real.sqrt_eq_rpow, smul_eq_mul, Complex.real_smul] at hu
    exact hu
  have h1 : (∫ u : ℝ, (dilateSqrtPi.symm f : ℝ → ℂ) u *
        bargmannKernel (((Real.sqrt Real.pi : ℝ) : ℂ) * z) u) =
      ∫ u : ℝ, ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        (f : ℝ → ℂ) ((Real.sqrt Real.pi)⁻¹ * u) *
        bargmannKernel (((Real.sqrt Real.pi : ℝ) : ℂ) * z) u :=
    integral_congr_ae (hae.mono fun u hu ↦ by dsimp only; rw [hu])
  rw [h1]
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
      (f : ℝ → ℂ) ((Real.sqrt Real.pi)⁻¹ * u) *
      bargmannKernel (((Real.sqrt Real.pi : ℝ) : ℂ) * z) u) (Real.sqrt Real.pi)
  have hsub' : (∫ u : ℝ, ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        (f : ℝ → ℂ) ((Real.sqrt Real.pi)⁻¹ * u) *
        bargmannKernel (((Real.sqrt Real.pi : ℝ) : ℂ) * z) u) =
      Real.sqrt Real.pi • ∫ t : ℝ, ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
        (f : ℝ → ℂ) ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi * t)) *
        bargmannKernel (((Real.sqrt Real.pi : ℝ) : ℂ) * z) (Real.sqrt Real.pi * t) := by
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))] at hsub
    have hsm := congrArg (fun v : ℂ ↦ Real.sqrt Real.pi • v) hsub
    simp only [smul_smul, mul_inv_cancel₀ sqrt_pi_ne_zero, one_smul] at hsm
    exact hsm.symm
  rw [hsub', Complex.real_smul, ← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left₀ sqrt_pi_ne_zero, bargmannKernel_apply]
  have hcoef : ((Real.sqrt Real.pi : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) *
      (((2 / Real.pi) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) = (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hpi1 : Real.sqrt (Real.sqrt Real.pi)⁻¹ = Real.pi ^ (-(1 : ℝ) / 4) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le,
        ← Real.rpow_neg Real.pi_pos.le]
      congr 1; norm_num
    rw [hpi1, Real.sqrt_eq_rpow, Real.div_rpow zero_le_two Real.pi_pos.le,
      ← Real.rpow_add Real.pi_pos, show (1 : ℝ) / 2 + -(1 : ℝ) / 4 = (1 : ℝ) / 4 by norm_num,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos Real.pi_pos _).ne']
  have hexp : Complex.exp (2 * ((Real.sqrt Real.pi * t : ℝ) : ℂ) *
        (((Real.sqrt Real.pi : ℝ) : ℂ) * z) -
        ((Real.sqrt Real.pi * t : ℝ) : ℂ) ^ 2 -
        (((Real.sqrt Real.pi : ℝ) : ℂ) * z) ^ 2 / 2) =
      Complex.exp (2 * (Real.pi : ℂ) * z * (t : ℂ) - (Real.pi : ℂ) * (t : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * z ^ 2 / 2) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_mul, mul_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    linear_combination 2 * (t : ℂ) * z * hsq
  rw [hexp]
  linear_combination (f : ℝ → ℂ) t *
    (Complex.exp (2 * (Real.pi : ℂ) * z * (t : ℂ) - (Real.pi : ℂ) * (t : ℂ) ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * z ^ 2 / 2)) * hcoef

/-! ### 2. Coherent States, Conjugation Symmetry, and Gabor–Sampling Equivalence -/

/-- Normalized conjugate-modulated Gaussian Gabor atom `φ_z = M_{-Im z} T_{Re z} h_0` in
`L²(ℝ, ℂ)`, satisfying `B φ_z = exp (-π i Re z Im z) • fockNormKernel Real.pi z`. -/
def gaborGaussianAtom (z : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.timeFreqShiftLp z.re (-z.im) (hermiteBasisPi 0)

/-- Definitional equation for `Papers.arxiv_2109_11825.gaborGaussianAtom`. -/
theorem gaborGaussianAtom_def (z : ℂ) :
    gaborGaussianAtom z = Gabor.timeFreqShiftLp z.re (-z.im) (hermiteBasisPi 0) := by rfl

/-- Unit `L²` norm of `gaborGaussianAtom z`. -/
@[simp] theorem norm_gaborGaussianAtom (z : ℂ) : ‖gaborGaussianAtom z‖ = 1 := by
  rw [gaborGaussianAtom_def, LinearIsometryEquiv.norm_map, hermiteBasisPi.orthonormal.1 0]

/-- Normalized time-frequency Gabor atom `π(z) h_0 = M_{Im z} T_{Re z} h_0` in `L²(ℝ, ℂ)` for
`z = x + i ξ`. -/
def gaborTimeFreqAtom (z : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.timeFreqShiftLp z.re z.im (hermiteBasisPi 0)

/-- Definitional equation for `Papers.arxiv_2109_11825.gaborTimeFreqAtom`. -/
theorem gaborTimeFreqAtom_def (z : ℂ) :
    gaborTimeFreqAtom z = Gabor.timeFreqShiftLp z.re z.im (hermiteBasisPi 0) := by rfl

/-- Unit `L²` norm of `gaborTimeFreqAtom z`. -/
@[simp] theorem norm_gaborTimeFreqAtom (z : ℂ) : ‖gaborTimeFreqAtom z‖ = 1 := by
  rw [gaborTimeFreqAtom_def, LinearIsometryEquiv.norm_map, hermiteBasisPi.orthonormal.1 0]

private lemma bargmannTransformPi_timeFreqShiftLp_hermiteBasisPi_zero (x ξ : ℝ) :
    bargmannTransformPi (Gabor.timeFreqShiftLp x ξ (hermiteBasisPi 0)) =
      Complex.exp (((Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) •
        fockNormKernel Real.pi ((x : ℂ) - (ξ : ℂ) * Complex.I) := by
  have hsymm : dilateSqrtPi.symm (Gabor.timeFreqShiftLp x ξ (hermiteBasisPi 0)) =
      Gabor.timeFreqShiftLp (Real.sqrt Real.pi * x) (ξ / Real.sqrt Real.pi)
        (scaledHermiteHilbertBasis 0) := by
    apply dilateSqrtPi.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    change Gabor.timeFreqShiftLp x ξ (hermiteBasisPi 0) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (Real.sqrt Real.pi) sqrt_pi_ne_zero
        (Gabor.timeFreqShiftLp (Real.sqrt Real.pi * x) (ξ / Real.sqrt Real.pi)
          (scaledHermiteHilbertBasis 0))
    rw [Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp, mul_div_cancel_left₀ x sqrt_pi_ne_zero,
      mul_div_cancel₀ ξ sqrt_pi_ne_zero, ← hermiteBasisPi_apply]
  simp only [bargmannTransformPi, LinearIsometryEquiv.trans_apply]
  rw [hsymm, bargmannTransform_timeFreqShiftLp_gauss, map_smul, fockDilationOneToPi_fockNormKernel]
  have hphase : Real.pi * (Real.sqrt Real.pi * x) * (ξ / Real.sqrt Real.pi) = Real.pi * x * ξ := by
    field_simp [sqrt_pi_ne_zero]
  have harg : ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ *
      (((Real.sqrt Real.pi * x : ℝ) : ℂ) -
        ((Real.pi * (ξ / Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) - (ξ : ℂ) * Complex.I := by
    have hpi : Real.pi * (ξ / Real.sqrt Real.pi) = Real.sqrt Real.pi * ξ := by
      field_simp [sqrt_pi_ne_zero]
      rw [Real.sq_sqrt Real.pi_pos.le, mul_comm]
    rw [hpi, Complex.ofReal_mul, Complex.ofReal_mul]
    have hsq0 : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr sqrt_pi_ne_zero
    field_simp [hsq0]
  rw [hphase, harg]

/-- Bargmann coherent-state identity: `bargmannTransformPi (gaborGaussianAtom z)` equals
`exp (-π i Re z Im z) • fockNormKernel Real.pi z`. -/
theorem bargmannTransformPi_gaborGaussianAtom (z : ℂ) :
    bargmannTransformPi (gaborGaussianAtom z) =
      Complex.exp (-(((Real.pi * z.re * z.im : ℝ) : ℂ) * Complex.I)) •
        fockNormKernel Real.pi z := by
  rw [gaborGaussianAtom_def, bargmannTransformPi_timeFreqShiftLp_hermiteBasisPi_zero]
  have hphase : (((Real.pi * z.re * -z.im : ℝ) : ℂ) * Complex.I) =
      -(((Real.pi * z.re * z.im : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have harg : (z.re : ℂ) - ((-z.im : ℝ) : ℂ) * Complex.I = z := by
    rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]
  rw [hphase, harg]

/-- Bargmann coherent-state identity for `gaborTimeFreqAtom z`:
`bargmannTransformPi (gaborTimeFreqAtom z) =
exp (π i Re z Im z) • fockNormKernel Real.pi (conj z)`. -/
theorem bargmannTransformPi_gaborTimeFreqAtom (z : ℂ) :
    bargmannTransformPi (gaborTimeFreqAtom z) =
      Complex.exp (((Real.pi * z.re * z.im : ℝ) : ℂ) * Complex.I) •
        fockNormKernel Real.pi (starRingEnd ℂ z) := by
  rw [gaborTimeFreqAtom_def, bargmannTransformPi_timeFreqShiftLp_hermiteBasisPi_zero]
  have harg : (z.re : ℂ) - (z.im : ℂ) * Complex.I = starRingEnd ℂ z := by
    apply Complex.ext <;> simp
  rw [harg]

/-- Squared Gabor coefficient identity for `gaborGaussianAtom z`:
`‖⟪f, gaborGaussianAtom z⟫_ℂ‖ ^ 2 = ‖bargmannTransformPi f z‖ ^ 2 * exp (-π * ‖z‖ ^ 2)`. -/
theorem norm_inner_gaborGaussianAtom (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    ‖⟪f, gaborGaussianAtom z⟫_ℂ‖ ^ 2 =
      ‖bargmannTransformPi f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [norm_inner_symm, ← bargmannTransformPi.inner_map_map, bargmannTransformPi_gaborGaussianAtom,
    inner_smul_left, norm_mul, RCLike.norm_conj,
    show -(((Real.pi * z.re * z.im : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi * z.re * z.im) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, inner_fockNormKernel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  congr 2; ring

/-- Squared Gabor coefficient identity for `gaborTimeFreqAtom z`:
`‖⟪f, gaborTimeFreqAtom z⟫_ℂ‖ ^ 2 = ‖bargmannTransformPi f (conj z)‖ ^ 2 * exp (-π * ‖z‖ ^ 2)`. -/
theorem norm_inner_gaborTimeFreqAtom (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    ‖⟪f, gaborTimeFreqAtom z⟫_ℂ‖ ^ 2 =
      ‖bargmannTransformPi f (starRingEnd ℂ z)‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) := by
  rw [norm_inner_symm, ← bargmannTransformPi.inner_map_map, bargmannTransformPi_gaborTimeFreqAtom,
    inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, one_mul,
    inner_fockNormKernel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    norm_conj]
  congr 2; ring

private lemma differentiable_fockConj (f : BargmannFockSpace Real.pi) :
    Differentiable ℂ (fun z : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) := fun z ↦ by
  simpa only [Function.comp_def, RCLike.conj_conj] using
    (f.differentiable (starRingEnd ℂ z)).conj_conj

private lemma memLp_fockConj (f : BargmannFockSpace Real.pi) :
    MemLp (fun z : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) 2 (gaussianPlanarMeasure Real.pi) := by
  rw [memLp_two_iff_integrable_sq_norm (differentiable_fockConj f).continuous.aestronglyMeasurable,
    integrable_gaussianPlanarMeasure_iff Real.pi_pos.le]
  have hmp : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume :=
    Complex.conjLIE.measurePreserving
  have hint := (integrable_gaussianPlanarMeasure_iff Real.pi_pos.le).mp f.integrable_norm_sq
  have hcomp := (hmp.integrable_comp_emb Complex.conjLIE.toHomeomorph.measurableEmbedding).mpr hint
  refine hcomp.congr (.of_forall fun z ↦ ?_)
  simp [Complex.conjLIE_apply]

/-- Anti-unitary complex-conjugation involution on `BargmannFockSpace Real.pi`, sending an entire
function `f` to `z ↦ conj (f (conj z))`. -/
def fockConj (f : BargmannFockSpace Real.pi) : BargmannFockSpace Real.pi :=
  BargmannFockSpace.ofEntire (differentiable_fockConj f) (memLp_fockConj f)

/-- Pointwise evaluation `(fockConj f) z = conj (f (conj z))`. -/
@[simp, grind =] theorem fockConj_apply (f : BargmannFockSpace Real.pi) (z : ℂ) :
    fockConj f z = starRingEnd ℂ (f (starRingEnd ℂ z)) :=
  BargmannFockSpace.ofEntire_apply (differentiable_fockConj f) (memLp_fockConj f) z

/-- `fockConj` is an involution: `fockConj (fockConj f) = f`. -/
@[simp] theorem fockConj_fockConj (f : BargmannFockSpace Real.pi) :
    fockConj (fockConj f) = f := by
  ext z; simp

/-- `fockConj` preserves the Bargmann–Fock norm. -/
@[simp] theorem norm_fockConj (f : BargmannFockSpace Real.pi) : ‖fockConj f‖ = ‖f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [BargmannFockSpace.norm_sq_eq_integral, BargmannFockSpace.norm_sq_eq_integral,
      integral_gaussianPlanarMeasure Real.pi_pos.le, integral_gaussianPlanarMeasure Real.pi_pos.le]
    have hmp : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume :=
      Complex.conjLIE.measurePreserving
    have hch := hmp.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding
      (fun z : ℂ ↦ ((Real.pi / Real.pi) * Real.exp (-Real.pi * ‖z‖ ^ 2)) • ‖f z‖ ^ 2)
    rw [← hch]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [Complex.conjLIE_apply]

/-- Complex-conjugation invariance of Fock sampling sets: `conj '' Λ` is an `(A, B)`-sampling set
for `BargmannFockSpace Real.pi` iff `Λ` is. -/
theorem isSamplingSet_bargmannFock_pi_conj_iff {Λ : Set ℂ} {A B : ℝ} :
    RKHS.IsSamplingSet (BargmannFockSpace Real.pi) (starRingEnd ℂ '' Λ) A B ↔
      RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B := by
  let σ : Λ ≃ ↥(starRingEnd ℂ '' Λ) :=
    Equiv.Set.image (starRingEnd ℂ) Λ (starRingEnd ℂ).injective
  have hterm : ∀ (f : BargmannFockSpace Real.pi) (x : Λ),
      ‖f (σ x : ℂ)‖ ^ 2 / ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (σ x : ℂ)‖ ^ 2 =
        ‖fockConj f (x : ℂ)‖ ^ 2 / ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (x : ℂ)‖ ^ 2 := by
    intro f x
    change ‖f (starRingEnd ℂ (x : ℂ))‖ ^ 2 /
        ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (starRingEnd ℂ (x : ℂ))‖ ^ 2 = _
    simp [fockConj_apply]
  rw [RKHS.isSamplingSet_iff, RKHS.isSamplingSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨_, hf⟩ ↦ ⟨fun x _ ↦ scalarKer_bargmannFockSpace_ne_zero Real.pi x, fun f ↦ ?_⟩,
    fun ⟨_, hf⟩ ↦ ⟨fun x _ ↦ scalarKer_bargmannFockSpace_ne_zero Real.pi x, fun f ↦ ?_⟩⟩
  · have h := hf (fockConj f)
    rw [← σ.summable_iff, ← σ.tsum_eq] at h
    have hfun : (fun x : Λ ↦ ‖fockConj f (σ x : ℂ)‖ ^ 2 /
          ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (σ x : ℂ)‖ ^ 2) =
        fun x : Λ ↦ ‖f (x : ℂ)‖ ^ 2 /
          ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (x : ℂ)‖ ^ 2 := funext fun x ↦ by
      rw [hterm (fockConj f) x, fockConj_fockConj]
    simpa only [Function.comp_def, hfun, norm_fockConj] using h
  · have h := hf (fockConj f)
    rw [← σ.summable_iff, ← σ.tsum_eq]
    have hfun : (fun x : Λ ↦ ‖f (σ x : ℂ)‖ ^ 2 /
          ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (σ x : ℂ)‖ ^ 2) =
        fun x : Λ ↦ ‖fockConj f (x : ℂ)‖ ^ 2 /
          ‖RKHS.scalarKer (BargmannFockSpace Real.pi) (x : ℂ)‖ ^ 2 := funext (hterm f)
    simpa only [Function.comp_def, hfun, norm_fockConj] using h

/-- Equivalence between Bargmann–Fock sampling sets and conjugate-modulated Gaussian Gabor frames:
`Λ` is an `(A, B)`-sampling set for `BargmannFockSpace Real.pi` iff `(gaborGaussianAtom x)_{x ∈ Λ}`
is an `(A, B)`-Hilbert frame in `L²(ℝ, ℂ)`. -/
theorem isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborGaussianAtom {Λ : Set ℂ} {A B : ℝ} :
    RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun x : Λ ↦ gaborGaussianAtom (x : ℂ)) A B := by
  rw [RKHS.isSamplingSet_iff_isHilbertFrame
        (fun x _ ↦ scalarKer_bargmannFockSpace_ne_zero Real.pi x),
    ← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff bargmannTransformPi]
  simp only [InnerProductSpace.isHilbertFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have hnorm : ∀ x : Λ,
      ‖⟪RKHS.normKerFun (BargmannFockSpace Real.pi) (x : ℂ), g⟫_ℂ‖ ^ 2 =
        ‖⟪bargmannTransformPi (gaborGaussianAtom (x : ℂ)), g⟫_ℂ‖ ^ 2 := fun x ↦ by
    rw [normKerFun_bargmannFockSpace, bargmannTransformPi_gaborGaussianAtom, inner_smul_left,
      norm_mul, RCLike.norm_conj,
      show -(((Real.pi * (x : ℂ).re * (x : ℂ).im : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi * (x : ℂ).re * (x : ℂ).im) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hnorm]

/-- Equivalence between Bargmann–Fock sampling sets and time-frequency Gaussian Gabor frames: `Λ`
is an `(A, B)`-sampling set for `BargmannFockSpace Real.pi` iff `(gaborTimeFreqAtom x)_{x ∈ Λ}`
is an `(A, B)`-Hilbert frame in `L²(ℝ, ℂ)`. -/
theorem isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborTimeFreqAtom {Λ : Set ℂ} {A B : ℝ} :
    RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun x : Λ ↦ gaborTimeFreqAtom (x : ℂ)) A B := by
  rw [← isSamplingSet_bargmannFock_pi_conj_iff,
    isSamplingSet_bargmannFock_pi_iff_isHilbertFrame_gaborGaussianAtom]
  let σ : Λ ≃ ↥(starRingEnd ℂ '' Λ) :=
    Equiv.Set.image (starRingEnd ℂ) Λ (starRingEnd ℂ).injective
  rw [← InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]
  have heq : (fun x : ↥(starRingEnd ℂ '' Λ) ↦ gaborGaussianAtom (x : ℂ)) ∘ σ =
      fun x : Λ ↦ gaborTimeFreqAtom (x : ℂ) := funext fun x ↦ by
    change gaborGaussianAtom (starRingEnd ℂ (x : ℂ)) = gaborTimeFreqAtom (x : ℂ)
    simp [gaborGaussianAtom_def, gaborTimeFreqAtom_def]
  rw [heq]

/-! ### 3. Main Gabor Subspace Frame Theorems and Errata Witnesses -/

private lemma filter_pi_norm_sq_eq_inter_closedBall (Λ : Set ℂ) {r : ℝ} (hr : 0 ≤ r) :
    {z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ r} = Λ ∩ Metric.closedBall (0 : ℂ) (Real.sqrt (r / Real.pi)) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Real.le_sqrt (norm_nonneg z) (by positivity), le_div_iff₀' Real.pi_pos]

/-- If `Λ` is an `(A, B)`-sampling set for `BargmannFockSpace Real.pi`, then there exists `τ₀ > 0`
such that for all `τ ≥ τ₀`, there exists `n₀ : ℕ` beyond which the finite section
`{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ n + √n * τ}` satisfies uniform `(A / 2, B)` frame inequalities with
`gaborGaussianAtom` on the Hermite subspace `hermiteSubspacePi n`. -/
theorem exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ({z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).Finite ∧
      ∀ f ∈ hermiteSubspacePi n,
        (A / 2) * ‖f‖ ^ 2 ≤
          (∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
            ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2) ∧
        (∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
            ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2) ≤
          B * ‖f‖ ^ 2 := by
  obtain ⟨τ₀, hτ₀, hmain⟩ :=
    exists_tau_weighted_fock_sampling_fockPolySubspace_of_isSamplingSet hΛ
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  let ρ : ℕ → ℝ := fun n ↦ Real.sqrt (((n : ℝ) + Real.sqrt n * τ) / Real.pi)
  have hρ : ∀ᶠ n in atTop, 0 ≤ ρ n ∧ Real.pi * ρ n ^ 2 = n + Real.sqrt n * τ :=
    Filter.Eventually.of_forall fun n ↦ ⟨Real.sqrt_nonneg _, by
      dsimp only [ρ]
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ Real.pi_pos.ne']⟩
  obtain ⟨n₀, hn₀⟩ := hmain τ hτ ρ hρ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin, hweight⟩ := hn₀ n hn
  have hset : {z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ} =
      Λ ∩ Metric.closedBall (0 : ℂ) (ρ n) :=
    filter_pi_norm_sq_eq_inter_closedBall Λ (by positivity)
  rw [hset]
  refine ⟨hfin, fun f hf ↦ ?_⟩
  have hp_mem : bargmannTransformPi f ∈ fockPolySubspace n := by
    rw [← map_hermiteSubspacePi_bargmannTransformPi n]
    exact ⟨f, hf, rfl⟩
  let p : fockPolySubspace n := ⟨bargmannTransformPi f, hp_mem⟩
  have hnorm_p : ‖p‖ = ‖f‖ := by
    change ‖bargmannTransformPi f‖ = ‖f‖
    exact bargmannTransformPi.norm_map f
  have hterm : (fun x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)) ↦
        ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2) =
      fun x : ↥(Λ ∩ Metric.closedBall (0 : ℂ) (ρ n)) ↦
        ‖(p : ℂ → ℂ) x‖ ^ 2 * Real.exp (-Real.pi * ‖(x : ℂ)‖ ^ 2) := funext fun x ↦ by
    rw [norm_inner_gaborGaussianAtom, ← RKHS.coe_coe (fockPolySubspace n)]
  rw [hterm, ← hnorm_p]
  exact hweight p

/-- Hilbert-frame formulation on projected atoms: if `Λ` is an `(A, B)`-sampling set for
`BargmannFockSpace Real.pi`, then for all sufficiently large `τ > 0` and all sufficiently large
`n : ℕ`, the orthogonally projected `gaborGaussianAtom` atoms over
`{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ n + √n * τ}` form an `(A / 2, B)`-Hilbert frame for
`hermiteSubspacePi n`. -/
theorem exists_tau_isHilbertFrame_orthogonalProjection_gaborGaussianAtom
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ({z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).Finite ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ} ↦
          (hermiteSubspacePi n).orthogonalProjectionOnto (gaborGaussianAtom (x : ℂ)))
        (A / 2) B := by
  obtain ⟨hA, hAB, _, _⟩ := RKHS.isSamplingSet_iff.mp hΛ
  obtain ⟨τ₀, hτ₀, hmain⟩ := exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet hΛ
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain τ hτ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin, hbounds⟩ := hn₀ n hn
  have _ : Finite ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ} := hfin.to_subtype
  refine ⟨hfin, InnerProductSpace.isHilbertFrame_iff.mpr ⟨by positivity, by linarith, fun f ↦ ?_⟩⟩
  have hinner : ∀ x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
      ‖⟪(hermiteSubspacePi n).orthogonalProjectionOnto (gaborGaussianAtom (x : ℂ)), f⟫_ℂ‖ ^ 2 =
        ‖⟪(f : Lp ℂ 2 (volume : Measure ℝ)), gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2 := fun x ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, norm_inner_symm]
  simp_rw [hinner]
  exact ⟨Summable.of_finite, by simpa only [Submodule.norm_coe] using hbounds f f.2⟩

/-- If `Λ` is an `(A, B)`-sampling set for `BargmannFockSpace Real.pi`, then there exists `τ₀ > 0`
such that for all `τ ≥ τ₀`, there exists `n₀ : ℕ` beyond which the finite section
`{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ n + √n * τ}` satisfies uniform `(A / 2, B)` frame inequalities with
`gaborTimeFreqAtom` on `hermiteSubspacePi n`. -/
theorem exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ({z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).Finite ∧
      ∀ f ∈ hermiteSubspacePi n,
        (A / 2) * ‖f‖ ^ 2 ≤
          (∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
            ‖⟪f, gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2) ∧
        (∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
            ‖⟪f, gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2) ≤
          B * ‖f‖ ^ 2 := by
  have hΛ_conj : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) (starRingEnd ℂ '' Λ) A B :=
    isSamplingSet_bargmannFock_pi_conj_iff.mpr hΛ
  obtain ⟨τ₀, hτ₀, hmain⟩ := exists_tau_gaborGaussianAtom_subspace_frame_of_isSamplingSet hΛ_conj
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain τ hτ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin_conj, hbounds_conj⟩ := hn₀ n hn
  let S : Set ℂ := {z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}
  let S' : Set ℂ := {z ∈ starRingEnd ℂ '' Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}
  let σ : S ≃ S' :=
    { toFun := fun x ↦ ⟨starRingEnd ℂ (x : ℂ), ⟨(x : ℂ), x.2.1, rfl⟩, by simpa using x.2.2⟩
      invFun := fun y ↦ ⟨starRingEnd ℂ (y : ℂ), by
        rcases y.2.1 with ⟨z, hz, hzy⟩
        simpa [← hzy] using hz, by simpa using y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  have hfin : S.Finite := by
    have _ : Finite S' := hfin_conj.to_subtype
    have _ : Finite S := Finite.of_equiv S' σ.symm
    exact Set.toFinite S
  refine ⟨hfin, fun f hf ↦ ?_⟩
  have hsum_eq :
      (∑' x : S, ‖⟪f, gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2) =
        ∑' y : S', ‖⟪f, gaborGaussianAtom (y : ℂ)⟫_ℂ‖ ^ 2 := by
    rw [← σ.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    change ‖⟪f, gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2 =
      ‖⟪f, gaborGaussianAtom (starRingEnd ℂ (x : ℂ))⟫_ℂ‖ ^ 2
    have hatom : gaborGaussianAtom (starRingEnd ℂ (x : ℂ)) = gaborTimeFreqAtom (x : ℂ) := by
      simp [gaborGaussianAtom_def, gaborTimeFreqAtom_def]
    rw [hatom]
  rw [hsum_eq]
  exact hbounds_conj f hf

/-- Hilbert-frame formulation on projected atoms: if `Λ` is an `(A, B)`-sampling set for
`BargmannFockSpace Real.pi`, then for all sufficiently large `τ > 0` and all sufficiently large
`n : ℕ`, the orthogonally projected `gaborTimeFreqAtom` atoms over
`{λ ∈ Λ | π * ‖λ‖ ^ 2 ≤ n + √n * τ}` form an `(A / 2, B)`-Hilbert frame for
`hermiteSubspacePi n`. -/
theorem exists_tau_isHilbertFrame_orthogonalProjection_gaborTimeFreqAtom
    {Λ : Set ℂ} {A B : ℝ} (hΛ : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ({z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ}).Finite ∧
      InnerProductSpace.IsHilbertFrame ℂ
        (fun x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ} ↦
          (hermiteSubspacePi n).orthogonalProjectionOnto (gaborTimeFreqAtom (x : ℂ)))
        (A / 2) B := by
  obtain ⟨hA, hAB, _, _⟩ := RKHS.isSamplingSet_iff.mp hΛ
  obtain ⟨τ₀, hτ₀, hmain⟩ := exists_tau_gaborTimeFreqAtom_subspace_frame_of_isSamplingSet hΛ
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hmain τ hτ
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin, hbounds⟩ := hn₀ n hn
  have _ : Finite ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ} := hfin.to_subtype
  refine ⟨hfin, InnerProductSpace.isHilbertFrame_iff.mpr ⟨by positivity, by linarith, fun f ↦ ?_⟩⟩
  have hinner : ∀ x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (n : ℝ) + Real.sqrt n * τ},
      ‖⟪(hermiteSubspacePi n).orthogonalProjectionOnto (gaborTimeFreqAtom (x : ℂ)), f⟫_ℂ‖ ^ 2 =
        ‖⟪(f : Lp ℂ 2 (volume : Measure ℝ)), gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2 := fun x ↦ by
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, norm_inner_symm]
  simp_rw [hinner]
  exact ⟨Summable.of_finite, by simpa only [Submodule.norm_coe] using hbounds f f.2⟩

/-- Counterexample refuting a linear-norm lower frame bound: for every `A > 0` and every finite set
`S ⊆ ℂ`, the inequality `A * ‖f‖ ≤ ∑' x : S, ‖⟪f, gaborGaussianAtom x⟫_ℂ‖ ^ 2` fails on
`hermiteSubspacePi 0`. -/
theorem not_linear_norm_lower_bound_gabor_subspace {A : ℝ} (hA : 0 < A) {S : Set ℂ}
    (hS : S.Finite) :
    ¬ ∀ f ∈ hermiteSubspacePi 0,
        A * ‖f‖ ≤ ∑' x : S, ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2 := by
  classical
  intro h
  let _ : Fintype S := hS.fintype
  let c : ℝ := A / (2 * ((Fintype.card S : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  let f : Lp ℂ 2 (volume : Measure ℝ) := (c : ℂ) • hermiteBasisPi 0
  have hf_mem : f ∈ hermiteSubspacePi 0 :=
    Submodule.smul_mem _ _ (hermiteBasisPi_mem_hermiteSubspacePi le_rfl)
  have hf_norm : ‖f‖ = c := by
    simp only [f, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      hermiteBasisPi.orthonormal.1 0, mul_one]
  have hbound := h f hf_mem
  have hrhs_le : (∑' x : S, ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2) ≤
      (Fintype.card S : ℝ) * c ^ 2 := by
    rw [tsum_fintype]
    calc ∑ x : S, ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2
        ≤ ∑ _x : S, c ^ 2 := Finset.sum_le_sum fun x _ ↦ by
          have hcs := norm_inner_le_norm (𝕜 := ℂ) f (gaborGaussianAtom (x : ℂ))
          rw [hf_norm, norm_gaborGaussianAtom, mul_one] at hcs
          exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (Fintype.card S : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [hf_norm] at hbound
  have h1 : A * c ≤ (Fintype.card S : ℝ) * c ^ 2 := hbound.trans hrhs_le
  have h2 : A ≤ (Fintype.card S : ℝ) * c := by nlinarith
  have h3 : (Fintype.card S : ℝ) * c < A / 2 := by
    dsimp only [c]
    have hcard_lt : (Fintype.card S : ℝ) < (Fintype.card S : ℝ) + 1 := lt_add_one _
    have hden_pos : 0 < (Fintype.card S : ℝ) + 1 := by positivity
    rw [show A / (2 * ((Fintype.card S : ℝ) + 1)) = (A / 2) / ((Fintype.card S : ℝ) + 1) by
        field_simp [hden_pos.ne'],
      mul_div_assoc', div_lt_iff₀ hden_pos]
    nlinarith
  linarith

/-- Counterexample refuting uniform subspace frame bounds down to `n = 0`: there exists an
`(A, B)`-sampling set `Λ` for `BargmannFockSpace Real.pi` with `0 ∉ Λ` such that for every
`τ : ℝ` and `A' > 0`, the `n = 0` section `{z ∈ Λ | π * ‖z‖ ^ 2 ≤ 0 + √0 * τ}` is empty and fails
the quadratic lower frame bound on `hermiteSubspacePi 0` for both `gaborGaussianAtom` and
`gaborTimeFreqAtom`. -/
theorem exists_isSamplingSet_not_gabor_subspace_frame_zero :
    ∃ (Λ : Set ℂ) (A B : ℝ), RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B ∧
      ∀ (τ A' : ℝ), 0 < A' →
        (∃ f ∈ hermiteSubspacePi 0,
          ¬ A' * ‖f‖ ^ 2 ≤ ∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (0 : ℝ) + Real.sqrt 0 * τ},
            ‖⟪f, gaborGaussianAtom (x : ℂ)⟫_ℂ‖ ^ 2) ∧
        (∃ f ∈ hermiteSubspacePi 0,
          ¬ A' * ‖f‖ ^ 2 ≤ ∑' x : ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (0 : ℝ) + Real.sqrt 0 * τ},
            ‖⟪f, gaborTimeFreqAtom (x : ℂ)⟫_ℂ‖ ^ 2) := by
  let a : ℂ := ((1 / 2 : ℝ) : ℂ)
  have ha_ne : a ≠ 0 := by norm_num [a]
  have ha_sq : ‖a‖ ^ 2 < Real.pi / Real.pi := by
    rw [div_self Real.pi_pos.ne']; norm_num [a]
  obtain ⟨A, B, hL_samp⟩ :=
    exists_isSamplingSet_bargmannFock_span_int_I_mul (α := Real.pi) ha_ne ha_sq
  let w : ℂ := ((1 / 4 : ℝ) : ℂ)
  let L : Set ℂ := (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)
  let Λ : Set ℂ := (· + w) '' L
  have hΛ_samp : RKHS.IsSamplingSet (BargmannFockSpace Real.pi) Λ A B :=
    (isSamplingSet_bargmannFock_image_add_right_iff L w A B).mpr hL_samp
  have hzero_not_mem : (0 : ℂ) ∉ Λ := by
    rintro ⟨z, hz, hzw⟩
    rw [SetLike.mem_coe, mem_span_int_pair_iff] at hz
    rcases hz with ⟨m, n, rfl⟩
    have hre := congrArg Complex.re hzw
    simp only [a, w, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re] at hre
    have h4 : (((m : ℤ) * 2 + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
    have hm1 : (m : ℤ) * 2 + 1 = 0 := Int.cast_injective h4
    omega
  refine ⟨Λ, A, B, hΛ_samp, fun τ A' hA' ↦ ?_⟩
  have hempty : {z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (0 : ℝ) + Real.sqrt 0 * τ} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hle
    rw [Real.sqrt_zero, zero_mul, zero_add] at hle
    have hnorm0 : ‖z‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle Real.pi_pos) (sq_nonneg _)
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact hzero_not_mem (hz0 ▸ hz)
  have _ : IsEmpty ↥{z ∈ Λ | Real.pi * ‖z‖ ^ 2 ≤ (0 : ℝ) + Real.sqrt 0 * τ} := by
    rw [hempty]; exact Set.isEmpty_coe_sort.mpr rfl
  have hf_mem : hermiteBasisPi 0 ∈ hermiteSubspacePi 0 :=
    hermiteBasisPi_mem_hermiteSubspacePi le_rfl
  have hf_norm : ‖hermiteBasisPi 0‖ = 1 := hermiteBasisPi.orthonormal.1 0
  have hfail : ¬ A' * ‖hermiteBasisPi 0‖ ^ 2 ≤ (0 : ℝ) := by
    rw [hf_norm, one_pow, mul_one]; exact not_le_of_gt hA'
  refine ⟨⟨hermiteBasisPi 0, hf_mem, ?_⟩, ⟨hermiteBasisPi 0, hf_mem, ?_⟩⟩
  · simpa only [tsum_empty] using hfail
  · simpa only [tsum_empty] using hfail

end Papers.arxiv_2109_11825
