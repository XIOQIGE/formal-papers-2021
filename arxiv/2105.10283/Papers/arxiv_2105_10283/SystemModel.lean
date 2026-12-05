module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyao Sun, Wei Xu, Le Liang, Ning Wang,
   Geoffery Ye Li, Xiaohu You, "A Lightweight Deep Network for Efficient CSI Feedback in Massive
   MIMO Systems", arXiv:2105.10283 (v1), https://arxiv.org/abs/2105.10283. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Massive MIMO Spatial-Frequency and Angular-Delay Channel System Model

This module formalizes the downlink FDD massive MIMO OFDM system model, the 2D discrete Fourier
transform (DFT) to the angular-delay domain (bridged to Mathlib's `ZMod.dft` and
`ZMod.unitaryDFT`), Frobenius norm preservation via `TauCeti.Analysis.Matrix.Frobenius`, the
truncated delay-window channel state information (CSI) matrix with its real and imaginary parts,
and the angular-domain and delay-domain correlation functions from Section II and Section III.A of
Sun et al., *A Lightweight Deep Network for Efficient CSI Feedback in Massive MIMO Systems*
(`arXiv:2105.10283v1`).

## Main declarations

- `Papers.arxiv_2105_10283.receivedSignal`: OFDM downlink received signal at subcarrier `n`
  (`Eq. (1)`).
- `Papers.arxiv_2105_10283.spatialFreqChannel`: spatial-frequency channel matrix
  `H ∈ ℂ^{N_c × N_t}` assembled from conjugate-transposed subcarrier channel vectors.
- `Papers.arxiv_2105_10283.dftMatrix`, `Papers.arxiv_2105_10283.unitaryDftMatrix`: unnormalized
  and unitary `N × N` DFT matrices over `ℂ`, orthogonality (`dftMatrix_mul_conjTranspose`,
  `unitaryDftMatrix_mem_unitaryGroup`), and bridge to `ZMod.dft` / `ZMod.unitaryDFT`.
- `Papers.arxiv_2105_10283.dftTransform2D`, `Papers.arxiv_2105_10283.angularDelayChannel`:
  angular-delay domain channel matrix `H_a = F_c H F_t^H` (`Eq. (2)`), its exact inverse
  (`angularDelayChannel_inverse`), and Frobenius energy invariance
  (`frobenius_norm_sq_angularDelayChannel`).
- `Papers.arxiv_2105_10283.truncatedCsi`, `csiRealPart`, `csiImagPart`: first `N_cc` delay rows
  `H_s ∈ ℂ^{N_cc × N_t}` and its real and imaginary components `H_R, H_I ∈ ℝ^{N_cc × N_t}`.
- `Papers.arxiv_2105_10283.compressionRatio`: compression ratio `γ = M / (N_cc * N_t)`.
- `Papers.arxiv_2105_10283.PolarCsiChannel`: polar-form random angular-delay CSI matrix
  `H_s(ω)_{i,j} = a_{i,j}(ω) exp(i θ_{i,j}(ω))`.
- `Papers.arxiv_2105_10283.angularCorrReal`, `angularCorrImag`, `delayCorrReal`,
  `delayCorrImag`: angular-domain (`Eq. (5)`) and delay-domain (`Eq. (6)`) correlations of `H_R`
  and `H_I`.

## Source correspondence

- `ENet_2021.05.21.tex` (`arXiv:2105.10283v1`), Section II
  (`Eqs. (1)–(2)`) and Section III.A (`Eqs. (5)–(6)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_10283

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

/-- Downlink received scalar signal `y_n = h_n^H v_n x_n + z_n` at subcarrier `n` (`Eq. (1)`). -/
noncomputable def receivedSignal {N_t : ℕ} (h v : Fin N_t → ℂ) (x z : ℂ) : ℂ :=
  (∑ k : Fin N_t, star (h k) * v k) * x + z

/-- Definitional formula for `receivedSignal`. -/
lemma receivedSignal_def {N_t : ℕ} (h v : Fin N_t → ℂ) (x z : ℂ) :
    receivedSignal h v x z = (∑ k : Fin N_t, star (h k) * v k) * x + z := by
  unfold receivedSignal
  rfl

/-- `receivedSignal` expressed using the conjugate-transpose dot product `star h ⬝ᵥ v`. -/
lemma receivedSignal_eq_dotProduct {N_t : ℕ} (h v : Fin N_t → ℂ) (x z : ℂ) :
    receivedSignal h v x z = (star h ⬝ᵥ v) * x + z := by
  unfold receivedSignal
  rfl

/-- Spatial-frequency domain channel matrix `H = [h_1 ⋯ h_{N_c}]^H ∈ ℂ^{N_c × N_t}` whose `(n, k)`
entry is `conj(h_n(k))`. -/
def spatialFreqChannel {N_c N_t : ℕ} (h : Fin N_c → Fin N_t → ℂ) :
    Matrix (Fin N_c) (Fin N_t) ℂ :=
  Matrix.of fun n k => star (h n k)

/-- Pointwise entry of `spatialFreqChannel`. -/
@[simp]
lemma spatialFreqChannel_apply {N_c N_t : ℕ} (h : Fin N_c → Fin N_t → ℂ)
    (n : Fin N_c) (k : Fin N_t) :
    spatialFreqChannel h n k = star (h n k) := by
  unfold spatialFreqChannel
  rfl

/-- `spatialFreqChannel h` is the conjugate transpose of the matrix whose `n`-th column is
`h n`. -/
lemma spatialFreqChannel_eq_conjTranspose {N_c N_t : ℕ} (h : Fin N_c → Fin N_t → ℂ) :
    spatialFreqChannel h = (Matrix.of fun k n => h n k)ᴴ := by
  ext n k
  simp [Matrix.conjTranspose_apply]

/-- Unnormalized `N × N` discrete Fourier transform matrix over `ℂ` with `(k, m)` entry
`exp(-2π i k m / N)` (defined as `1` when `N = 0`). -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k m =>
    Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ))

/-- Definitional formula for `dftMatrix`. -/
lemma dftMatrix_def (N : ℕ) :
    dftMatrix N = Matrix.of fun k m =>
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
  unfold dftMatrix
  rfl

/-- Pointwise entry of `dftMatrix`. -/
@[simp]
lemma dftMatrix_apply (N : ℕ) (k m : Fin N) :
    dftMatrix N k m =
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
  unfold dftMatrix
  rfl

/-- `dftMatrix N` is symmetric (`(dftMatrix N)ᵀ = dftMatrix N`). -/
@[simp]
lemma dftMatrix_transpose (N : ℕ) : (dftMatrix N)ᵀ = dftMatrix N := by
  ext k m
  simp only [Matrix.transpose_apply, dftMatrix_apply]
  congr 1
  ring

/-- Normalized unitary `N × N` discrete Fourier transform matrix over `ℂ` with `(k, m)` entry
`(√N)⁻¹ * exp(-2π i k m / N)`. -/
noncomputable def unitaryDftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) • dftMatrix N

/-- Definitional formula for `unitaryDftMatrix`. -/
lemma unitaryDftMatrix_def (N : ℕ) :
    unitaryDftMatrix N = ((Real.sqrt N : ℂ)⁻¹) • dftMatrix N := by
  unfold unitaryDftMatrix
  rfl

/-- Pointwise entry of `unitaryDftMatrix`. -/
@[simp]
lemma unitaryDftMatrix_apply (N : ℕ) (k m : Fin N) :
    unitaryDftMatrix N k m =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ)) := by
  unfold unitaryDftMatrix
  simp

private lemma exp_two_pi_I_nat_div_sum {N : ℕ} (hN : 0 < N) (d : ℤ) :
    (∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (m.val : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  have hterm : ∀ m : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (m.val : ℂ) / (N : ℂ)) = ω ^ m.val := by
    intro m
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  have hωN : ω ^ N = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNe]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  by_cases hd : (N : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hd
    have hω1 : ω = 1 := by
      dsimp [ω]
      have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have harg : 2 * Real.pi * Complex.I * ((N : ℤ) * q : ℤ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hNe]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · simp only [hd, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdq : (d : ℂ) = ((q * (N : ℤ) : ℤ) : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (N : ℂ)) hq
        simp only [div_mul_cancel₀ _ hNe] at hmul
        have hcancel : (d : ℂ) = (q : ℂ) * (N : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc
            (2 * Real.pi * Complex.I) * (d : ℂ)
                = 2 * Real.pi * Complex.I * (d : ℂ) := by ring
            _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := hmul
            _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (N : ℂ)) := by ring
        push_cast
        exact hcancel
      have hdq_int : d = q * (N : ℤ) := Int.cast_injective hdq
      exact hd ⟨q, by linarith⟩
    have hgeom := geom_sum_mul ω N
    rw [hωN, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

/-- Row orthogonality of `dftMatrix N`: `F * F^H = N • I` for `0 < N`. -/
theorem dftMatrix_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ m : Fin N,
      dftMatrix N j m * (dftMatrix N)ᴴ m k =
        Complex.exp (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) *
          (m.val : ℂ) / (N : ℂ)) := by
    intro m
    rw [Matrix.conjTranspose_apply, dftMatrix_apply, dftMatrix_apply, Complex.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal,
      Complex.conj_I]
    push_cast
    ring
  simp_rw [hterm]
  rw [exp_two_pi_I_nat_div_sum hN ((k.val : ℤ) - (j.val : ℤ))]
  split_ifs with hd hjk hjk
  · ring
  · exfalso
    have hdiff : ((k.val : ℤ) - (j.val : ℤ)).natAbs < N := by omega
    have hdvd_nat : N ∣ ((k.val : ℤ) - (j.val : ℤ)).natAbs := Int.ofNat_dvd_left.mp hd
    have hzero : ((k.val : ℤ) - (j.val : ℤ)).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd_nat hdiff
    exact hjk (Fin.ext (by omega))
  · exfalso
    apply hd
    subst hjk
    simp
  · ring

/-- Column orthogonality of `dftMatrix N`: `F^H * F = N • I` for `0 < N`. -/
theorem conjTranspose_mul_dftMatrix {N : ℕ} (hN : 0 < N) :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h := dftMatrix_mul_conjTranspose hN
  ext j k
  have hkj := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M k j) h
  rw [Matrix.mul_apply] at hkj
  rw [Matrix.mul_apply]
  calc
    ∑ m : Fin N, (dftMatrix N)ᴴ j m * dftMatrix N m k
        = ∑ m : Fin N, dftMatrix N k m * (dftMatrix N)ᴴ m j := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, dftMatrix_apply,
            dftMatrix_apply, dftMatrix_apply, dftMatrix_apply]
          have hs1 : -2 * Real.pi * Complex.I * (m.val : ℂ) * (j.val : ℂ) / (N : ℂ) =
              -2 * Real.pi * Complex.I * (j.val : ℂ) * (m.val : ℂ) / (N : ℂ) := by ring
          have hs2 : -2 * Real.pi * Complex.I * (m.val : ℂ) * (k.val : ℂ) / (N : ℂ) =
              -2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (N : ℂ) := by ring
          rw [hs1, hs2, mul_comm]
    _ = ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) k j := hkj
    _ = ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) j k := by
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]

/-- Unitarity of `unitaryDftMatrix N`: `F_u * F_u^H = 1` for `0 < N`. -/
theorem unitaryDftMatrix_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    unitaryDftMatrix N * (unitaryDftMatrix N)ᴴ = 1 := by
  rw [unitaryDftMatrix_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    dftMatrix_mul_conjTranspose hN, smul_smul, smul_smul]
  have hstar : star ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by simp
  have hsqrt_sq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [hstar, show ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (N : ℂ) = 1 by
    rw [← mul_inv, hsqrt_sq, inv_mul_cancel₀ hN_ne], one_smul]

/-- `unitaryDftMatrix N` belongs to the unitary group `Matrix.unitaryGroup (Fin N) ℂ` for
`0 < N`. -/
theorem unitaryDftMatrix_mem_unitaryGroup {N : ℕ} (hN : 0 < N) :
    unitaryDftMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (Matrix.mem_unitaryGroup_iff).mpr (unitaryDftMatrix_mul_conjTranspose hN)

/-- Matrix-vector multiplication by `dftMatrix N` coincides with Mathlib's `ZMod.dft`. -/
theorem dftMatrix_mulVec_eq_zmod_dft (N : ℕ) [NeZero N] (v : ZMod N → ℂ) (k : ZMod N) :
    (dftMatrix N *ᵥ (fun m : Fin N => v (m.val : ZMod N))) ⟨k.val, ZMod.val_lt k⟩ =
      ZMod.dft v k := by
  simp only [Matrix.mulVec, dotProduct, ZMod.dft_apply]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun m => (m.val : ZMod N)
      invFun := fun j => ⟨j.val, ZMod.val_lt j⟩
      left_inv := fun m => Fin.ext (by
        dsimp only
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt m.isLt])
      right_inv := fun j => ZMod.natCast_zmod_val j }
  refine Fintype.sum_equiv e
    (fun m : Fin N => dftMatrix N ⟨k.val, ZMod.val_lt k⟩ m * v (m.val : ZMod N))
    (fun j : ZMod N => ZMod.stdAddChar (-(j * k)) • v j)
    fun m => ?_
  have he : e m = (m.val : ZMod N) := rfl
  rw [he, smul_eq_mul, dftMatrix_apply]
  have hcast : -((m.val : ZMod N) * k) =
      ((-( (m.val : ℤ) * (k.val : ℤ) ) : ℤ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- Matrix-vector multiplication by `unitaryDftMatrix N` coincides with
`PaperLib`'s `ZMod.unitaryDFT`. -/
theorem unitaryDftMatrix_mulVec_eq_unitaryDFT (N : ℕ) [NeZero N]
    (v : EuclideanSpace ℂ (ZMod N)) (k : ZMod N) :
    (unitaryDftMatrix N *ᵥ (fun m : Fin N => v (m.val : ZMod N))) ⟨k.val, ZMod.val_lt k⟩ =
      ZMod.unitaryDFT N v k := by
  rw [unitaryDftMatrix_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    ZMod.unitaryDFT_apply, dftMatrix_mulVec_eq_zmod_dft]

/-- General 2D transform `F_c H F_t^H` (`Eq. (2)`). -/
noncomputable def dftTransform2D {N_c N_t : ℕ}
    (F_c : Matrix (Fin N_c) (Fin N_c) ℂ) (H : Matrix (Fin N_c) (Fin N_t) ℂ)
    (F_t : Matrix (Fin N_t) (Fin N_t) ℂ) : Matrix (Fin N_c) (Fin N_t) ℂ :=
  F_c * H * F_tᴴ

/-- Definitional formula for `dftTransform2D`. -/
lemma dftTransform2D_def {N_c N_t : ℕ}
    (F_c : Matrix (Fin N_c) (Fin N_c) ℂ) (H : Matrix (Fin N_c) (Fin N_t) ℂ)
    (F_t : Matrix (Fin N_t) (Fin N_t) ℂ) :
    dftTransform2D F_c H F_t = F_c * H * F_tᴴ := by
  unfold dftTransform2D
  rfl

/-- Unitary angular-delay domain channel matrix `H_a = F_c H F_t^H` (`Eq. (2)`), using
unitary DFT matrices `unitaryDftMatrix N_c` and `unitaryDftMatrix N_t`. -/
noncomputable def angularDelayChannel {N_c N_t : ℕ} (H : Matrix (Fin N_c) (Fin N_t) ℂ) :
    Matrix (Fin N_c) (Fin N_t) ℂ :=
  dftTransform2D (unitaryDftMatrix N_c) H (unitaryDftMatrix N_t)

/-- Definitional formula for `angularDelayChannel`. -/
lemma angularDelayChannel_def {N_c N_t : ℕ} (H : Matrix (Fin N_c) (Fin N_t) ℂ) :
    angularDelayChannel H = unitaryDftMatrix N_c * H * (unitaryDftMatrix N_t)ᴴ := by
  unfold angularDelayChannel dftTransform2D
  rfl

/-- Exact 2D inverse DFT recovery `F_c^H H_a F_t = H` when `0 < N_c` and `0 < N_t`. -/
theorem angularDelayChannel_inverse {N_c N_t : ℕ} (hc : 0 < N_c) (ht : 0 < N_t)
    (H : Matrix (Fin N_c) (Fin N_t) ℂ) :
    (unitaryDftMatrix N_c)ᴴ * angularDelayChannel H * unitaryDftMatrix N_t = H := by
  have hc_unit : (unitaryDftMatrix N_c)ᴴ * unitaryDftMatrix N_c = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (unitaryDftMatrix_mem_unitaryGroup hc)
  have ht_unit : (unitaryDftMatrix N_t)ᴴ * unitaryDftMatrix N_t = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (unitaryDftMatrix_mem_unitaryGroup ht)
  calc
    (unitaryDftMatrix N_c)ᴴ * angularDelayChannel H * unitaryDftMatrix N_t
        = ((unitaryDftMatrix N_c)ᴴ * unitaryDftMatrix N_c) * H *
            ((unitaryDftMatrix N_t)ᴴ * unitaryDftMatrix N_t) := by
          simp only [angularDelayChannel_def, Matrix.mul_assoc]
    _ = (1 : Matrix (Fin N_c) (Fin N_c) ℂ) * H * (1 : Matrix (Fin N_t) (Fin N_t) ℂ) := by
          rw [hc_unit, ht_unit]
    _ = H := by simp

private lemma frobenius_norm_sq_eq_re_trace_conjTranspose_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Unitary 2D DFT preserves total channel energy in Frobenius norm (`‖H_a‖_F^2 = ‖H‖_F^2`). -/
theorem frobenius_norm_sq_angularDelayChannel {N_c N_t : ℕ} (hc : 0 < N_c) (ht : 0 < N_t)
    (H : Matrix (Fin N_c) (Fin N_t) ℂ) :
    ‖angularDelayChannel H‖ ^ 2 = ‖H‖ ^ 2 := by
  have hc_unit : (unitaryDftMatrix N_c)ᴴ * unitaryDftMatrix N_c = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (unitaryDftMatrix_mem_unitaryGroup hc)
  have ht_unit : (unitaryDftMatrix N_t)ᴴ * unitaryDftMatrix N_t = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (unitaryDftMatrix_mem_unitaryGroup ht)
  apply Complex.ofReal_injective
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul]
  have hmul :
      (angularDelayChannel H)ᴴ * angularDelayChannel H =
        unitaryDftMatrix N_t * (Hᴴ * H) * (unitaryDftMatrix N_t)ᴴ := by
    calc
      (angularDelayChannel H)ᴴ * angularDelayChannel H
          = (unitaryDftMatrix N_t * Hᴴ * (unitaryDftMatrix N_c)ᴴ) *
              (unitaryDftMatrix N_c * H * (unitaryDftMatrix N_t)ᴴ) := by
            simp only [angularDelayChannel_def, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = unitaryDftMatrix N_t * (Hᴴ * ((unitaryDftMatrix N_c)ᴴ * unitaryDftMatrix N_c) * H) *
            (unitaryDftMatrix N_t)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = unitaryDftMatrix N_t * (Hᴴ * H) * (unitaryDftMatrix N_t)ᴴ := by
          rw [hc_unit, Matrix.mul_one]
  rw [hmul, Matrix.trace_mul_cycle, ht_unit, Matrix.one_mul]

/-- Truncated angular-delay CSI matrix `H_s ∈ ℂ^{N_cc × N_t}` retaining the first `N_cc` rows
of `H_a` (`Section II`, after `Eq. (2)`). -/
def truncatedCsi {N_c N_cc N_t : ℕ} (h_le : N_cc ≤ N_c)
    (H_a : Matrix (Fin N_c) (Fin N_t) ℂ) : Matrix (Fin N_cc) (Fin N_t) ℂ :=
  H_a.submatrix (Fin.castLE h_le) id

/-- Pointwise entry of `truncatedCsi`. -/
@[simp]
lemma truncatedCsi_apply {N_c N_cc N_t : ℕ} (h_le : N_cc ≤ N_c)
    (H_a : Matrix (Fin N_c) (Fin N_t) ℂ) (i : Fin N_cc) (j : Fin N_t) :
    truncatedCsi h_le H_a i j = H_a (Fin.castLE h_le i) j := by
  unfold truncatedCsi
  rfl

/-- Real part `H_R ∈ ℝ^{N_cc × N_t}` of the truncated angular-delay CSI matrix `H_s`. -/
def csiRealPart {N_cc N_t : ℕ} (H_s : Matrix (Fin N_cc) (Fin N_t) ℂ) :
    Matrix (Fin N_cc) (Fin N_t) ℝ :=
  Matrix.of fun i j => (H_s i j).re

/-- Imaginary part `H_I ∈ ℝ^{N_cc × N_t}` of the truncated angular-delay CSI matrix `H_s`. -/
def csiImagPart {N_cc N_t : ℕ} (H_s : Matrix (Fin N_cc) (Fin N_t) ℂ) :
    Matrix (Fin N_cc) (Fin N_t) ℝ :=
  Matrix.of fun i j => (H_s i j).im

/-- Pointwise entry of `csiRealPart`. -/
@[simp]
lemma csiRealPart_apply {N_cc N_t : ℕ} (H_s : Matrix (Fin N_cc) (Fin N_t) ℂ)
    (i : Fin N_cc) (j : Fin N_t) :
    csiRealPart H_s i j = (H_s i j).re := by
  unfold csiRealPart
  rfl

/-- Pointwise entry of `csiImagPart`. -/
@[simp]
lemma csiImagPart_apply {N_cc N_t : ℕ} (H_s : Matrix (Fin N_cc) (Fin N_t) ℂ)
    (i : Fin N_cc) (j : Fin N_t) :
    csiImagPart H_s i j = (H_s i j).im := by
  unfold csiImagPart
  rfl

/-- Reassembling the real and imaginary parts recovers `H_s = H_R + i H_I`. -/
theorem csi_reconstruct_eq {N_cc N_t : ℕ} (H_s : Matrix (Fin N_cc) (Fin N_t) ℂ) :
    Matrix.of (fun i j => (csiRealPart H_s i j : ℂ) + (csiImagPart H_s i j : ℂ) * Complex.I) =
      H_s := by
  ext i j
  simp [Complex.re_add_im]

/-- Compression ratio `γ = M / N` where `N = N_cc * N_t` (`Section II`, after `Eq. (3)`). -/
noncomputable def compressionRatio (N_cc N_t M : ℕ) : ℝ :=
  (M : ℝ) / ((N_cc * N_t : ℕ) : ℝ)

/-- Definitional formula for `compressionRatio`. -/
lemma compressionRatio_def (N_cc N_t M : ℕ) :
    compressionRatio N_cc N_t M = (M : ℝ) / ((N_cc * N_t : ℕ) : ℝ) := by
  unfold compressionRatio
  rfl

/-- When `0 < N_cc * N_t`, the codeword dimension satisfies `M = γ * N`. -/
theorem compressionRatio_mul_dim {N_cc N_t : ℕ} (hpos : 0 < N_cc * N_t) (M : ℕ) :
    compressionRatio N_cc N_t M * ((N_cc * N_t : ℕ) : ℝ) = (M : ℝ) := by
  have hne : ((N_cc * N_t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [compressionRatio_def, div_mul_cancel₀ _ hne]

/-- Random angular-delay CSI matrix represented in polar coordinates
`H_s(ω)_{i,j} = mag ω i j * exp(i * phase ω i j)` (`Appendix A`). -/
@[ext]
structure PolarCsiChannel (Ω : Type*) (N_cc N_t : ℕ) where
  /-- Magnitude `a_{i,j}(ω)` of entry `(i, j)`. -/
  mag : Ω → Fin N_cc → Fin N_t → ℝ
  /-- Phase angle `θ_{i,j}(ω)` of entry `(i, j)`. -/
  phase : Ω → Fin N_cc → Fin N_t → ℝ

/-- Complex-valued truncated CSI matrix `H_s(ω)` associated with a `PolarCsiChannel`. -/
noncomputable def PolarCsiChannel.matrix {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) : Matrix (Fin N_cc) (Fin N_t) ℂ :=
  Matrix.of fun i j =>
    (ch.mag ω i j : ℂ) * Complex.exp ((ch.phase ω i j : ℂ) * Complex.I)

/-- Pointwise entry of `PolarCsiChannel.matrix`. -/
@[simp]
lemma PolarCsiChannel.matrix_apply {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) (i : Fin N_cc) (j : Fin N_t) :
    ch.matrix ω i j = (ch.mag ω i j : ℂ) * Complex.exp ((ch.phase ω i j : ℂ) * Complex.I) := by
  unfold PolarCsiChannel.matrix
  rfl

/-- Real part `(ch.matrix ω i j).re = a_{i,j}(ω) cos θ_{i,j}(ω)`. -/
lemma PolarCsiChannel.matrix_re {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) (i : Fin N_cc) (j : Fin N_t) :
    (ch.matrix ω i j).re = ch.mag ω i j * Real.cos (ch.phase ω i j) := by
  simp [PolarCsiChannel.matrix_apply, Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re,
    Complex.sin_ofReal_im]

/-- Imaginary part `(ch.matrix ω i j).im = a_{i,j}(ω) sin θ_{i,j}(ω)`. -/
lemma PolarCsiChannel.matrix_im {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) (i : Fin N_cc) (j : Fin N_t) :
    (ch.matrix ω i j).im = ch.mag ω i j * Real.sin (ch.phase ω i j) := by
  simp [PolarCsiChannel.matrix_apply, Complex.exp_mul_I, Complex.mul_im, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re]

/-- Entry `(i, j)` of `csiRealPart (ch.matrix ω)` equals `a_{i,j}(ω) cos θ_{i,j}(ω)`. -/
lemma PolarCsiChannel.realPart_apply {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) (i : Fin N_cc) (j : Fin N_t) :
    csiRealPart (ch.matrix ω) i j = ch.mag ω i j * Real.cos (ch.phase ω i j) := by
  simp

/-- Entry `(i, j)` of `csiImagPart (ch.matrix ω)` equals `a_{i,j}(ω) sin θ_{i,j}(ω)`. -/
lemma PolarCsiChannel.imagPart_apply {Ω : Type*} {N_cc N_t : ℕ}
    (ch : PolarCsiChannel Ω N_cc N_t) (ω : Ω) (i : Fin N_cc) (j : Fin N_t) :
    csiImagPart (ch.matrix ω) i j = ch.mag ω i j * Real.sin (ch.phase ω i j) := by
  simp

/-- Correlation `R_a^R(t_a)` of `H_R` in the angular domain at lag `t_a` (`1 ≤ t_a < N_t`)
(`Eq. (5)`). -/
noncomputable def angularCorrReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_a : ℕ) (ht : 1 + t_a ≤ N_t) : ℝ :=
  (1 / (N_cc : ℝ)) *
    ∫ ω, ∑ i : Fin N_cc,
      csiRealPart (H_s ω) i ⟨0, by omega⟩ * csiRealPart (H_s ω) i ⟨t_a, by omega⟩ ∂μ

/-- Correlation `R_a^I(t_a)` of `H_I` in the angular domain at lag `t_a` (`1 ≤ t_a < N_t`)
(`Section III.A`, after `Eq. (5)`). -/
noncomputable def angularCorrImag {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_a : ℕ) (ht : 1 + t_a ≤ N_t) : ℝ :=
  (1 / (N_cc : ℝ)) *
    ∫ ω, ∑ i : Fin N_cc,
      csiImagPart (H_s ω) i ⟨0, by omega⟩ * csiImagPart (H_s ω) i ⟨t_a, by omega⟩ ∂μ

/-- Correlation `R_d^R(t_d)` of `H_R` in the delay domain at lag `t_d` (`1 ≤ t_d < N_cc`)
(`Eq. (6)`). -/
noncomputable def delayCorrReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_d : ℕ) (ht : 1 + t_d ≤ N_cc) : ℝ :=
  (1 / (N_t : ℝ)) *
    ∫ ω, ∑ i : Fin N_t,
      csiRealPart (H_s ω) ⟨0, by omega⟩ i * csiRealPart (H_s ω) ⟨t_d, by omega⟩ i ∂μ

/-- Correlation `R_d^I(t_d)` of `H_I` in the delay domain at lag `t_d` (`1 ≤ t_d < N_cc`)
(`Section III.A`, after `Eq. (6)`). -/
noncomputable def delayCorrImag {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_d : ℕ) (ht : 1 + t_d ≤ N_cc) : ℝ :=
  (1 / (N_t : ℝ)) *
    ∫ ω, ∑ i : Fin N_t,
      csiImagPart (H_s ω) ⟨0, by omega⟩ i * csiImagPart (H_s ω) ⟨t_d, by omega⟩ i ∂μ

/-- Definitional formula for `angularCorrReal`. -/
lemma angularCorrReal_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_a : ℕ) (ht : 1 + t_a ≤ N_t) :
    angularCorrReal μ H_s t_a ht =
      (1 / (N_cc : ℝ)) *
        ∫ ω, ∑ i : Fin N_cc,
          csiRealPart (H_s ω) i ⟨0, by omega⟩ * csiRealPart (H_s ω) i ⟨t_a, by omega⟩ ∂μ := by
  unfold angularCorrReal
  rfl

/-- Definitional formula for `angularCorrImag`. -/
lemma angularCorrImag_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_a : ℕ) (ht : 1 + t_a ≤ N_t) :
    angularCorrImag μ H_s t_a ht =
      (1 / (N_cc : ℝ)) *
        ∫ ω, ∑ i : Fin N_cc,
          csiImagPart (H_s ω) i ⟨0, by omega⟩ * csiImagPart (H_s ω) i ⟨t_a, by omega⟩ ∂μ := by
  unfold angularCorrImag
  rfl

/-- Definitional formula for `delayCorrReal`. -/
lemma delayCorrReal_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_d : ℕ) (ht : 1 + t_d ≤ N_cc) :
    delayCorrReal μ H_s t_d ht =
      (1 / (N_t : ℝ)) *
        ∫ ω, ∑ i : Fin N_t,
          csiRealPart (H_s ω) ⟨0, by omega⟩ i * csiRealPart (H_s ω) ⟨t_d, by omega⟩ i ∂μ := by
  unfold delayCorrReal
  rfl

/-- Definitional formula for `delayCorrImag`. -/
lemma delayCorrImag_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N_cc N_t : ℕ}
    (H_s : Ω → Matrix (Fin N_cc) (Fin N_t) ℂ) (t_d : ℕ) (ht : 1 + t_d ≤ N_cc) :
    delayCorrImag μ H_s t_d ht =
      (1 / (N_t : ℝ)) *
        ∫ ω, ∑ i : Fin N_t,
          csiImagPart (H_s ω) ⟨0, by omega⟩ i * csiImagPart (H_s ω) ⟨t_d, by omega⟩ i ∂μ := by
  unfold delayCorrImag
  rfl

end Papers.arxiv_2105_10283
