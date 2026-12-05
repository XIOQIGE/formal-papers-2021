module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Shabara, C. Emre Koksal, Eylem Ekici,
   "How Long to Estimate Sparse MIMO Channels", arXiv:2101.07287 (v1),
   https://arxiv.org/abs/2101.07287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DavenportBound
public import PaperLib.LinearAlgebra.Matrix.SparkUniqueness
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Sparse MIMO System Model, Compressed Sensing Background, and Vectorized Sensing Formulation

This module formalizes Section II (`text/sysModel.tex`) and Section III (`text/CS.tex` and
`text/theProblem.tex`) of Yahia Shabara, C. Emre Koksal, and Eylem Ekici,
*"How Long to Estimate Sparse MIMO Channels"*, `arXiv:2101.07287v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_07287.basebandPathGain`: complex baseband path gain
  `α_p * √(n_t * n_r) * exp(-i * 2π * ρ_p / lam_c)` (`text/sysModel.tex`, Eq. (1)).
- `Papers.arxiv_2101_07287.spatialSignature`: ULA spatial signature vector `e_i(Ω)` and its unit
  Euclidean norm (`norm_sq_spatialSignature`) and DFT-column specialization
  (`dftMatrix_col_eq_spatialSignature`, `text/sysModel.tex`, Eq. (3)).
- `Papers.arxiv_2101_07287.mimoChannelMatrix`, `Papers.arxiv_2101_07287.angularChannel`:
  multi-path MIMO channel matrix `Q`, unitary DFT angular representation `Q^a = U_rᴴ Q U_t`
  (``), unitary inversion `mimoChannel_of_angularChannel`, and
  `k`-sparsity of `angularChannel` on the DFT angular grid (`ncard_support_vec_angularChannel_le`).
- `Papers.arxiv_2101_07287.mimoMeasurement`, `Papers.arxiv_2101_07287.simoMeasurement`,
  `Papers.arxiv_2101_07287.misoMeasurement`: non-adaptive MIMO, SIMO, and MISO measurement
  models (``, ``,
  ``).
- `Papers.arxiv_2101_07287.thm_spark`, `Papers.arxiv_2101_07287.spark_measurement_lower_bound`:
  Donoho–Elad sparse uniqueness criterion (``) and row bound `2 * k ≤ m`.
- `Papers.arxiv_2101_07287.thm_davenport_bound_real`,
  `Papers.arxiv_2101_07287.thm_davenport_bound_complex`,
  `Papers.arxiv_2101_07287.counterexample_thm_davenport_order_k`: repaired `2 * k`-RIP Davenport
  volumetric bounds (``, ``) and `1 × 1000`
  symmetric-RIP counterexample refuting the un-doubled order-`k` statement at `k = 1`.
- `Papers.arxiv_2101_07287.txBlockMatrix`, `Papers.arxiv_2101_07287.rxBlockMatrix`,
  `Papers.arxiv_2101_07287.mimoSensingMatrix`,
  `Papers.arxiv_2101_07287.vec_mimoMeasurement_eq_mimoSensingMatrix_mulVec_add`: Kronecker
  sensing matrix `G_v = (Fᴴ U_t)* ⊗ (Wᴴ U_r)` and the six-step vectorization derivation
  (``, ``).

## Source correspondence

- `text/sysModel.tex:18-68` (``): `basebandPathGain`,
  `spatialSignature`, `mimoChannelMatrix`, `angularChannel`, `mimoChannel_of_angularChannel`,
  `ncard_support_vec_angularChannel_le`.
- `text/sysModel.tex:83-121` (``, ``,
  ``): `mimoMeasurement`, `simoMeasurement`, `misoMeasurement`,
  `mimoMeasurement_simo`, `mimoMeasurement_miso`.
- `text/CS.tex:18-69` (``, ``, ``,
  ``): `thm_spark`, `spark_measurement_lower_bound`,
  `thm_davenport_bound_real`, `thm_davenport_bound_complex`,
  `counterexample_thm_davenport_order_k`.
- `text/theProblem.tex:18-65` (``, ``):
  `txBlockMatrix`, `rxBlockMatrix`, `mimoSensingMatrix`, `vec_mul_conj_mul`,
  `vec_mimoMeasurement_eq_mimoSensingMatrix_mulVec_add`.

## Formalization Notes

- In `text/CS.tex:61-69` (``), transcribing Theorem 3.5 of Davenport
  (2010), the hypothesis is printed as RIP of order `k` rather than `2 * k` (note that
  `text/lowerBound.tex:3-10` and `216-221` apply the theorem at order `2 * k`). At `k = 1`, the
  `1 × 1000` real matrix in `counterexample_thm_davenport_order_k` satisfies `1 < 1000`, symmetric
  tightest `1`-RIP bounds about `1`, and exact `1`-RIP constant `1 / 2 ∈ (0, 1)`, while
  `m = 1 < c_{1/2} * 1 * log(1000 / 1)`. Requiring RIP of order `2 * k` restores Davenport's
  theorem (`thm_davenport_bound_real`, `thm_davenport_bound_complex`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_07287

open Finset Matrix
open scoped Kronecker Matrix

/-! ### Section II: Sparse ULA MIMO Channel and Measurement Model -/

/-- Complex baseband path gain `α_p^b = α_p √(n_t n_r) exp(-i 2π ρ_p / lam_c)` of propagation path
`p` with complex gain `α_p`, path length `ρ_p`, and carrier wavelength `lam_c`. -/
noncomputable def basebandPathGain (n_t n_r : ℕ) (lam_c : ℝ) (α_p : ℂ) (ρ_p : ℝ) : ℂ :=
  α_p * (Real.sqrt ((n_t * n_r : ℕ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((2 * Real.pi * ρ_p / lam_c : ℝ) : ℂ))

/-- Defining equation for `basebandPathGain`. -/
theorem basebandPathGain_def (n_t n_r : ℕ) (lam_c : ℝ) (α_p : ℂ) (ρ_p : ℝ) :
    basebandPathGain n_t n_r lam_c α_p ρ_p =
      α_p * (Real.sqrt ((n_t * n_r : ℕ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * ρ_p / lam_c : ℝ) : ℂ)) := by
  rfl

/-- Magnitude of the baseband path gain: phase rotation has unit modulus, so
`‖basebandPathGain n_t n_r lam_c α_p ρ_p‖ = ‖α_p‖ * √(n_t * n_r)`. -/
@[simp]
theorem norm_basebandPathGain (n_t n_r : ℕ) (lam_c : ℝ) (α_p : ℂ) (ρ_p : ℝ) :
    ‖basebandPathGain n_t n_r lam_c α_p ρ_p‖ = ‖α_p‖ * Real.sqrt ((n_t * n_r : ℕ) : ℝ) := by
  rw [basebandPathGain_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi * ρ_p / lam_c : ℝ) : ℂ))‖ = 1 := by
    have hEq : -Complex.I * ((2 * Real.pi * ρ_p / lam_c : ℝ) : ℂ) =
        (-(2 * Real.pi * ρ_p / lam_c) : ℝ) * Complex.I := by push_cast; ring
    rw [hEq, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one]

/-- Uniform Linear Array (ULA) spatial signature vector `e_i(Ω) ∈ ℂ^{n_i}` with normalized antenna
spacing `Δ_i` at angular cosine `Ω`, having `r`-th entry `(1 / √n_i) exp(-i 2π r Δ_i Ω)`. -/
noncomputable def spatialSignature (n_i : ℕ) (Δ_i Ω : ℝ) : Fin n_i → ℂ :=
  fun r ↦ ((Real.sqrt (n_i : ℝ) : ℂ)⁻¹) *
    Complex.exp (-Complex.I * ((2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω : ℝ) : ℂ))

/-- Defining equation for `spatialSignature`. -/
theorem spatialSignature_def (n_i : ℕ) (Δ_i Ω : ℝ) :
    spatialSignature n_i Δ_i Ω = fun r ↦ ((Real.sqrt (n_i : ℝ) : ℂ)⁻¹) *
      Complex.exp (-Complex.I * ((2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω : ℝ) : ℂ)) := by
  rfl

/-- Entrywise formula for `spatialSignature`. -/
@[simp]
theorem spatialSignature_apply (n_i : ℕ) (Δ_i Ω : ℝ) (r : Fin n_i) :
    spatialSignature n_i Δ_i Ω r = ((Real.sqrt (n_i : ℝ) : ℂ)⁻¹) *
      Complex.exp (-Complex.I * ((2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω : ℝ) : ℂ)) := by
  rfl

/-- Every ULA spatial signature vector on `n_i ≥ 1` antennas has unit Euclidean norm squared. -/
theorem norm_sq_spatialSignature (n_i : ℕ) [NeZero n_i] (Δ_i Ω : ℝ) :
    (∑ r : Fin n_i, ‖spatialSignature n_i Δ_i Ω r‖ ^ 2) = 1 := by
  have hn_pos : (0 : ℝ) < n_i := Nat.cast_pos.mpr (NeZero.pos n_i)
  have hterm : ∀ r : Fin n_i, ‖spatialSignature n_i Δ_i Ω r‖ ^ 2 = (n_i : ℝ)⁻¹ := fun r ↦ by
    rw [spatialSignature_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hexp : ‖Complex.exp (-Complex.I * ((2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω : ℝ) : ℂ))‖ = 1 := by
      have hEq : -Complex.I * ((2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω : ℝ) : ℂ) =
          (-(2 * Real.pi * (r.1 : ℝ) * Δ_i * Ω) : ℝ) * Complex.I := by push_cast; ring
      rw [hEq, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, inv_pow, Real.sq_sqrt hn_pos.le]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hn_pos.ne'

/-- At normalized array length `L_i = n_i Δ_i` (`Δ_i ≠ 0`, `n_i ≠ 0`), the `ℓ`-th column of the
canonical unitary DFT matrix `Matrix.dftMatrix n_i` equals `spatialSignature n_i Δ_i (ℓ / L_i)`. -/
theorem dftMatrix_col_eq_spatialSignature (n_i : ℕ) [NeZero n_i] {Δ_i : ℝ} (hΔ : Δ_i ≠ 0)
    (ℓ : Fin n_i) :
    (Matrix.dftMatrix n_i).col ℓ =
      spatialSignature n_i Δ_i ((ℓ.1 : ℝ) / ((n_i : ℝ) * Δ_i)) := by
  have hn : ((n_i : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n_i)
  have hΔc : (Δ_i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  ext r
  rw [Matrix.col_apply, Matrix.dftMatrix_apply, spatialSignature_apply]
  congr 2
  push_cast
  field_simp [hn, hΔc]

/-- Multi-path ULA MIMO channel matrix
`Q = ∑_{p=1}^k (α_p^b / μ) e_r(Ω_{r,p}) e_t(Ω_{t,p})ᴴ ∈ ℂ^{n_r × n_t}`. -/
noncomputable def mimoChannelMatrix (n_r n_t : ℕ) {k : ℕ} (μ : ℂ) (α_b : Fin k → ℂ)
    (Δ_r Δ_t : ℝ) (Ω_r Ω_t : Fin k → ℝ) : Matrix (Fin n_r) (Fin n_t) ℂ :=
  ∑ p : Fin k, (α_b p / μ) •
    Matrix.vecMulVec (spatialSignature n_r Δ_r (Ω_r p)) (star (spatialSignature n_t Δ_t (Ω_t p)))

/-- Defining equation for `mimoChannelMatrix`. -/
theorem mimoChannelMatrix_def (n_r n_t : ℕ) {k : ℕ} (μ : ℂ) (α_b : Fin k → ℂ)
    (Δ_r Δ_t : ℝ) (Ω_r Ω_t : Fin k → ℝ) :
    mimoChannelMatrix n_r n_t μ α_b Δ_r Δ_t Ω_r Ω_t =
      ∑ p : Fin k, (α_b p / μ) • Matrix.vecMulVec
        (spatialSignature n_r Δ_r (Ω_r p)) (star (spatialSignature n_t Δ_t (Ω_t p))) := by
  rfl

/-- Entrywise formula for `mimoChannelMatrix`. -/
@[simp]
theorem mimoChannelMatrix_apply (n_r n_t : ℕ) {k : ℕ} (μ : ℂ) (α_b : Fin k → ℂ)
    (Δ_r Δ_t : ℝ) (Ω_r Ω_t : Fin k → ℝ) (i : Fin n_r) (j : Fin n_t) :
    mimoChannelMatrix n_r n_t μ α_b Δ_r Δ_t Ω_r Ω_t i j =
      ∑ p : Fin k, (α_b p / μ) *
        (spatialSignature n_r Δ_r (Ω_r p) i * star (spatialSignature n_t Δ_t (Ω_t p) j)) := by
  simp [mimoChannelMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Angular channel representation `Q^a = U_rᴴ Q U_t` in the orthonormal DFT bases
`U_r = Matrix.dftMatrix n_r` and `U_t = Matrix.dftMatrix n_t`. -/
noncomputable def angularChannel {n_r n_t : ℕ} (Q : Matrix (Fin n_r) (Fin n_t) ℂ) :
    Matrix (Fin n_r) (Fin n_t) ℂ :=
  (Matrix.dftMatrix n_r)ᴴ * Q * Matrix.dftMatrix n_t

/-- Defining equation for `angularChannel`. -/
theorem angularChannel_def {n_r n_t : ℕ} (Q : Matrix (Fin n_r) (Fin n_t) ℂ) :
    angularChannel Q = (Matrix.dftMatrix n_r)ᴴ * Q * Matrix.dftMatrix n_t := by
  rfl

/-- Entrywise formula for `angularChannel`. -/
@[simp]
theorem angularChannel_apply {n_r n_t : ℕ} (Q : Matrix (Fin n_r) (Fin n_t) ℂ)
    (i : Fin n_r) (j : Fin n_t) :
    angularChannel Q i j = ((Matrix.dftMatrix n_r)ᴴ * Q * Matrix.dftMatrix n_t) i j := by
  rfl

/-- Unitary DFT inversion (`Q = U_r Q^a U_tᴴ`) recovering the spatial MIMO channel from its
angular representation. -/
theorem mimoChannel_of_angularChannel {n_r n_t : ℕ} [NeZero n_r] [NeZero n_t]
    (Q : Matrix (Fin n_r) (Fin n_t) ℂ) :
    Matrix.dftMatrix n_r * angularChannel Q * (Matrix.dftMatrix n_t)ᴴ = Q := by
  have hUr : Matrix.dftMatrix n_r * (Matrix.dftMatrix n_r)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup n_r))
  have hUt : Matrix.dftMatrix n_t * (Matrix.dftMatrix n_t)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup n_t))
  rw [angularChannel_def]
  calc Matrix.dftMatrix n_r * ((Matrix.dftMatrix n_r)ᴴ * Q * Matrix.dftMatrix n_t) *
        (Matrix.dftMatrix n_t)ᴴ
      = (Matrix.dftMatrix n_r * (Matrix.dftMatrix n_r)ᴴ) * Q *
          (Matrix.dftMatrix n_t * (Matrix.dftMatrix n_t)ᴴ) := by simp [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin n_r) (Fin n_r) ℂ) * Q * (1 : Matrix (Fin n_t) (Fin n_t) ℂ) := by
          rw [hUr, hUt]
    _ = Q := by rw [Matrix.one_mul, Matrix.mul_one]

/-- On the DFT angular grid `Ω_{r,p} = idx_r(p) / (n_r Δ_r)` and `Ω_{t,p} = idx_t(p) / (n_t Δ_t)`,
the vectorized angular channel `vec(Q^a)` has at most `k` nonzero entries (`‖vec(Q^a)‖_0 ≤ k`). -/
theorem ncard_support_vec_angularChannel_le (n_r n_t : ℕ) {k : ℕ} [NeZero n_r] [NeZero n_t]
    (μ : ℂ) (α_b : Fin k → ℂ) {Δ_r Δ_t : ℝ} (hΔ_r : Δ_r ≠ 0) (hΔ_t : Δ_t ≠ 0)
    (idx_r : Fin k → Fin n_r) (idx_t : Fin k → Fin n_t) :
    (Function.support
      (angularChannel (mimoChannelMatrix n_r n_t μ α_b Δ_r Δ_t
        (fun p ↦ ((idx_r p).1 : ℝ) / ((n_r : ℝ) * Δ_r))
        (fun p ↦ ((idx_t p).1 : ℝ) / ((n_t : ℝ) * Δ_t)))).vec).ncard ≤ k := by
  have hUr : (Matrix.dftMatrix n_r)ᴴ * Matrix.dftMatrix n_r = 1 :=
    Matrix.dftMatrix_conjTranspose_mul_self n_r
  have hUt : (Matrix.dftMatrix n_t)ᴴ * Matrix.dftMatrix n_t = 1 :=
    Matrix.dftMatrix_conjTranspose_mul_self n_t
  have hQa : angularChannel (mimoChannelMatrix n_r n_t μ α_b Δ_r Δ_t
      (fun p ↦ ((idx_r p).1 : ℝ) / ((n_r : ℝ) * Δ_r))
      (fun p ↦ ((idx_t p).1 : ℝ) / ((n_t : ℝ) * Δ_t))) =
      ∑ p : Fin k, (α_b p / μ) • Matrix.single (idx_r p) (idx_t p) (1 : ℂ) := by
    rw [angularChannel_def, mimoChannelMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext i j
    rw [← dftMatrix_col_eq_spatialSignature n_r hΔ_r (idx_r p),
      ← dftMatrix_col_eq_spatialSignature n_t hΔ_t (idx_t p)]
    have hleft : ∑ a : Fin n_r, (Matrix.dftMatrix n_r)ᴴ i a * Matrix.dftMatrix n_r a (idx_r p) =
        (1 : Matrix (Fin n_r) (Fin n_r) ℂ) i (idx_r p) := by
      rw [← hUr, Matrix.mul_apply]
    have hright : ∑ b : Fin n_t,
        star (Matrix.dftMatrix n_t b (idx_t p)) * Matrix.dftMatrix n_t b j =
        (1 : Matrix (Fin n_t) (Fin n_t) ℂ) (idx_t p) j := by
      rw [← hUt, Matrix.mul_apply]; rfl
    have hprod : ((Matrix.dftMatrix n_r)ᴴ *
        Matrix.vecMulVec ((Matrix.dftMatrix n_r).col (idx_r p))
          (star ((Matrix.dftMatrix n_t).col (idx_t p))) *
        Matrix.dftMatrix n_t) i j =
        (∑ a : Fin n_r, (Matrix.dftMatrix n_r)ᴴ i a * Matrix.dftMatrix n_r a (idx_r p)) *
          (∑ b : Fin n_t, star (Matrix.dftMatrix n_t b (idx_t p)) * Matrix.dftMatrix n_t b j) := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hprod, hleft, hright, Matrix.single_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases hi : i = idx_r p <;> by_cases hj : idx_t p = j <;> simp [hi, hj, eq_comm]
  rw [hQa, Matrix.vec_sum]
  let S : Finset (Fin n_t × Fin n_r) := Finset.univ.image (fun p : Fin k ↦ (idx_t p, idx_r p))
  have hsub : Function.support (∑ p : Fin k,
      ((α_b p / μ) • Matrix.single (idx_r p) (idx_t p) (1 : ℂ)).vec) ⊆ (S : Set _) := by
    intro q hq
    by_contra hqS
    apply hq
    simp only [Finset.sum_apply, Matrix.vec_smul, Pi.smul_apply, Matrix.vec_single]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : q ≠ (idx_t p, idx_r p) := fun hEq ↦
      hqS (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hEq.symm⟩)
    simp [Pi.single_eq_of_ne hne]
  calc (Function.support (∑ p : Fin k,
        ((α_b p / μ) • Matrix.single (idx_r p) (idx_t p) (1 : ℂ)).vec)).ncard
      ≤ (S : Set _).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-- Non-adaptive MIMO measurement matrix `Y = Wᴴ Q F + N ∈ ℂ^{m_r × m_t}`. -/
def mimoMeasurement {n_r n_t m_r m_t : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (Q : Matrix (Fin n_r) (Fin n_t) ℂ)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (N : Matrix (Fin m_r) (Fin m_t) ℂ) :
    Matrix (Fin m_r) (Fin m_t) ℂ :=
  Wᴴ * Q * F + N

/-- Defining equation for `mimoMeasurement`. -/
theorem mimoMeasurement_def {n_r n_t m_r m_t : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (Q : Matrix (Fin n_r) (Fin n_t) ℂ)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (N : Matrix (Fin m_r) (Fin m_t) ℂ) :
    mimoMeasurement W Q F N = Wᴴ * Q * F + N := by
  rfl

/-- Entrywise formula for `mimoMeasurement`. -/
@[simp]
theorem mimoMeasurement_apply {n_r n_t m_r m_t : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (Q : Matrix (Fin n_r) (Fin n_t) ℂ)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (N : Matrix (Fin m_r) (Fin m_t) ℂ)
    (i : Fin m_r) (j : Fin m_t) :
    mimoMeasurement W Q F N i j = (Wᴴ * Q * F) i j + N i j := by
  rfl

/-- Single-Input Multiple-Output (SIMO, `n_t = 1`) measurement vector `y = Wᴴ q + n`. -/
def simoMeasurement {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (q : Fin n_r → ℂ) (n : Fin m_r → ℂ) : Fin m_r → ℂ :=
  Wᴴ *ᵥ q + n

/-- Defining equation for `simoMeasurement`. -/
theorem simoMeasurement_def {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (q : Fin n_r → ℂ) (n : Fin m_r → ℂ) :
    simoMeasurement W q n = Wᴴ *ᵥ q + n := by
  rfl

/-- Entrywise formula for `simoMeasurement`. -/
@[simp]
theorem simoMeasurement_apply {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (q : Fin n_r → ℂ) (n : Fin m_r → ℂ) (i : Fin m_r) :
    simoMeasurement W q n i = (Wᴴ *ᵥ q) i + n i := by
  rfl

/-- Multiple-Input Single-Output (MISO, `n_r = 1`) measurement vector `y = Fᴴ q + n`. -/
def misoMeasurement {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (q : Fin n_t → ℂ) (n : Fin m_t → ℂ) : Fin m_t → ℂ :=
  Fᴴ *ᵥ q + n

/-- Defining equation for `misoMeasurement`. -/
theorem misoMeasurement_def {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (q : Fin n_t → ℂ) (n : Fin m_t → ℂ) :
    misoMeasurement F q n = Fᴴ *ᵥ q + n := by
  rfl

/-- Entrywise formula for `misoMeasurement`. -/
@[simp]
theorem misoMeasurement_apply {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (q : Fin n_t → ℂ) (n : Fin m_t → ℂ) (j : Fin m_t) :
    misoMeasurement F q n j = (Fᴴ *ᵥ q) j + n j := by
  rfl

/-- When `n_t = 1`, `m_t = 1`, and the scalar precoder is `F = 1`, the single column of
`mimoMeasurement` reduces to `simoMeasurement`. -/
theorem mimoMeasurement_simo {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (Q : Matrix (Fin n_r) (Fin 1) ℂ)
    (N : Matrix (Fin m_r) (Fin 1) ℂ) :
    (fun i : Fin m_r ↦ mimoMeasurement W Q 1 N i 0) =
      simoMeasurement W (fun r ↦ Q r 0) (fun i ↦ N i 0) := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- When `n_r = 1`, `m_r = 1`, and the scalar combiner is `W = 1`, the conjugate transpose of the
single row of `mimoMeasurement` reduces to `misoMeasurement`. -/
theorem mimoMeasurement_miso {n_t m_t : ℕ}
    (Q : Matrix (Fin 1) (Fin n_t) ℂ) (F : Matrix (Fin n_t) (Fin m_t) ℂ)
    (N : Matrix (Fin 1) (Fin m_t) ℂ) :
    (fun j : Fin m_t ↦ star (mimoMeasurement 1 Q F N 0 j)) =
      misoMeasurement F (fun t ↦ star (Q 0 t)) (fun j ↦ star (N 0 j)) := by
  ext j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-! ### Section III-A: Compressed Sensing Background -/

/-- Donoho–Elad sparse uniqueness criterion: for `k ≤ n` and `G : Matrix (Fin m) (Fin n) ℝ`, every
`y ∈ ℝ^m` admits at most one `k`-sparse solution `q^a ∈ ℝ^n` (`‖q^a‖_0 = k`) to `y = G q^a` if and
only if `((2 * k : ℕ) : ℕ∞) < G.spark`. -/
theorem thm_spark {m n k : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ n) :
    (∀ (y : Fin m → ℝ) (q₁ q₂ : Fin n → ℝ),
      (Function.support q₁).ncard = k → (Function.support q₂).ncard = k →
      G *ᵥ q₁ = y → G *ᵥ q₂ = y → q₁ = q₂) ↔
      ((2 * k : ℕ) : ℕ∞) < G.spark :=
  (Matrix.unique_eq_sparse_mulVec_iff_lt_spark (G := G) (k := k) two_ne_zero
    (by simpa using hk)).symm

/-- Support-inequality (`‖q^a‖_0 ≤ k`) companion to `thm_spark` over any ring. -/
theorem thm_spark_le {m n k : ℕ} {R : Type*} [Ring R] (G : Matrix (Fin m) (Fin n) R) :
    (∀ (y : Fin m → R) (q₁ q₂ : Fin n → R),
      (Function.support q₁).ncard ≤ k → (Function.support q₂).ncard ≤ k →
      G *ᵥ q₁ = y → G *ᵥ q₂ = y → q₁ = q₂) ↔
      ((2 * k : ℕ) : ℕ∞) < G.spark :=
  (Matrix.unique_le_sparse_mulVec_iff_lt_spark G k).symm

/-- Immediate measurement lower bound `2 * k ≤ m` from `((2 * k : ℕ) : ℕ∞) < G.spark` in the
underdetermined regime `m < n`. -/
theorem spark_measurement_lower_bound {m n k : ℕ} {𝕜 : Type*} [Field 𝕜]
    (G : Matrix (Fin m) (Fin n) 𝕜) (hmn : m < n) (hspark : ((2 * k : ℕ) : ℕ∞) < G.spark) :
    2 * k ≤ m := by
  simpa using Matrix.le_card_row_of_lt_spark (G := G) (r := 2 * k)
    (Or.inr (by simpa using hmn)) hspark

/-- Real Davenport volumetric RIP lower bound at sparsity order `2 * k`: if
`G : Matrix (Fin m) (Fin n) ℝ` satisfies RIP of order `2 * k` with constant `δ ∈ (0, 1)`, then
both `m ≥ c_δ * k * log(n / k)` and `m ≥ c_δ * (2 * k) * log(n / (2 * k))`. -/
theorem thm_davenport_bound_real {m n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Matrix (Fin m) (Fin n) ℝ) (hG : G.HasRIPWith (2 * k) δ) :
    Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (m : ℝ) ∧
    Matrix.davenportConst δ * (2 * (k : ℝ)) * Real.log ((n : ℝ) / (2 * (k : ℝ))) ≤ (m : ℝ) := by
  refine ⟨by simpa using Matrix.davenport_rip_lower_bound_real hδ.2 hG, ?_⟩
  have h := Matrix.davenport_twoMul_rip_lower_bound_real hδ.2 hG
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

/-- Complex Davenport volumetric RIP lower bound at sparsity order `2 * k`: if
`G : Matrix (Fin m) (Fin n) ℂ` satisfies RIP of order `2 * k` with constant `δ ∈ (0, 1)`, then
`m ≥ (1 / 2) * c_δ * k * log(n / k)` and `m ≥ c_δ * k * log(n / (2 * k))`. -/
theorem thm_davenport_bound_complex {m n k : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (G : Matrix (Fin m) (Fin n) ℂ) (hG : G.HasRIPWith (2 * k) δ) :
    (1 / 2 : ℝ) * Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) ≤ (m : ℝ) ∧
    Matrix.davenportConst δ * (k : ℝ) * Real.log ((n : ℝ) / (2 * (k : ℝ))) ≤ (m : ℝ) := by
  refine ⟨by simpa using Matrix.davenport_rip_lower_bound_complex hδ.2 hG, ?_⟩
  simpa using Matrix.davenport_twoMul_rip_lower_bound_complex hδ.2 hG

/-- Counterexample to the un-doubled order-`k` volumetric RIP bound: at `m = 1 < n = 1000` and
`k = 1`, there exists `G : Matrix (Fin 1) (Fin 1000) ℝ` with symmetric tightest `1`-RIP bounds
about `1` and exact `1`-RIP constant `δ₁ = 1 / 2 ∈ (0, 1)` such that
`m = 1 < c_{1/2} * 1 * log(1000 / 1)`. -/
theorem counterexample_thm_davenport_order_k :
    ∃ G : Matrix (Fin 1) (Fin 1000) ℝ,
      1 < 1000 ∧
      G.IsSymmetricRIP 1 ∧
      G.ripConst 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      G.HasRIPWith 1 (G.ripConst 1) ∧
      ((1 : ℕ) : ℝ) <
        Matrix.davenportConst (G.ripConst 1) * (1 : ℝ) *
          Real.log ((1000 : ℝ) / (1 : ℝ)) := by
  obtain ⟨G, hsym, hconst, hrip, hlt⟩ := Matrix.exists_isSymmetricRIP_one_lt_davenport
  refine ⟨G, by omega, hsym, ?_, ?_, ?_⟩
  · rw [hconst]; exact ⟨by norm_num, by norm_num⟩
  · rwa [hconst]
  · simpa [hconst] using hlt

/-! ### Section III-B: Vectorized MIMO Sensing Matrix -/

/-- Transmit sensing block `M_t = (Fᴴ U_t)* ∈ ℂ^{m_t × n_t}`. -/
def txBlockMatrix {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ) :
    Matrix (Fin m_t) (Fin n_t) ℂ :=
  (Fᴴ * U_t).map star

/-- Defining equation for `txBlockMatrix`. -/
theorem txBlockMatrix_def {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ) :
    txBlockMatrix F U_t = (Fᴴ * U_t).map star := by
  rfl

/-- Entrywise formula for `txBlockMatrix`. -/
@[simp]
theorem txBlockMatrix_apply {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (j : Fin m_t) (ℓ : Fin n_t) :
    txBlockMatrix F U_t j ℓ = star ((Fᴴ * U_t) j ℓ) := by
  rfl

/-- Algebraic identity `(Fᴴ U_t)* = Fᵀ U_t*` for the transmit sensing block. -/
theorem txBlockMatrix_eq_transpose_mul_map_star {n_t m_t : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ) :
    txBlockMatrix F U_t = Fᵀ * U_t.map star := by
  ext j ℓ
  simp [Matrix.mul_apply, mul_comm]

/-- Receive sensing block `M_r = Wᴴ U_r ∈ ℂ^{m_r × n_r}`. -/
def rxBlockMatrix {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ) :
    Matrix (Fin m_r) (Fin n_r) ℂ :=
  Wᴴ * U_r

/-- Defining equation for `rxBlockMatrix`. -/
theorem rxBlockMatrix_def {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ) :
    rxBlockMatrix W U_r = Wᴴ * U_r := by
  rfl

/-- Entrywise formula for `rxBlockMatrix`. -/
@[simp]
theorem rxBlockMatrix_apply {n_r m_r : ℕ}
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (i : Fin m_r) (ℓ : Fin n_r) :
    rxBlockMatrix W U_r i ℓ = (Wᴴ * U_r) i ℓ := by
  rfl

/-- Vectorized MIMO sensing matrix `G_v = (Fᴴ U_t)* ⊗ (Wᴴ U_r) ∈ ℂ^{(m_t m_r) × (n_t n_r)}`. -/
def mimoSensingMatrix {n_t m_t n_r m_r : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ) :
    Matrix (Fin m_t × Fin m_r) (Fin n_t × Fin n_r) ℂ :=
  txBlockMatrix F U_t ⊗ₖ rxBlockMatrix W U_r

/-- Defining equation for `mimoSensingMatrix`. -/
theorem mimoSensingMatrix_def {n_t m_t n_r m_r : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ) :
    mimoSensingMatrix F U_t W U_r = txBlockMatrix F U_t ⊗ₖ rxBlockMatrix W U_r := by
  rfl

/-- Entrywise formula for `mimoSensingMatrix`. -/
@[simp]
theorem mimoSensingMatrix_apply {n_t m_t n_r m_r : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (p : Fin m_t × Fin m_r) (q : Fin n_t × Fin n_r) :
    mimoSensingMatrix F U_t W U_r p q =
      txBlockMatrix F U_t p.1 q.1 * rxBlockMatrix W U_r p.2 q.2 := by
  rfl

/-- Kronecker-vectorization identity `vec(Wᴴ (U_r Q^a U_tᴴ) F) = ((Fᴴ U_t)* ⊗ (Wᴴ U_r)) vec(Q^a)`.
-/
theorem vec_mul_conj_mul {n_t m_t n_r m_r : ℕ}
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (U_t : Matrix (Fin n_t) (Fin n_t) ℂ)
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (U_r : Matrix (Fin n_r) (Fin n_r) ℂ)
    (Qa : Matrix (Fin n_r) (Fin n_t) ℂ) :
    (Wᴴ * (U_r * Qa * U_tᴴ) * F).vec = mimoSensingMatrix F U_t W U_r *ᵥ Qa.vec := by
  have hUt_tr : (U_tᴴ)ᵀ = U_t.map star := by ext a b; rfl
  calc (Wᴴ * (U_r * Qa * U_tᴴ) * F).vec
      = (Fᵀ ⊗ₖ Wᴴ) *ᵥ (U_r * Qa * U_tᴴ).vec := by
        simpa using (Matrix.kronecker_mulVec_vec Wᴴ (U_r * Qa * U_tᴴ) Fᵀ).symm
    _ = (Fᵀ ⊗ₖ Wᴴ) *ᵥ (((U_t.map star) ⊗ₖ U_r) *ᵥ Qa.vec) := by
        rw [← hUt_tr, Matrix.kronecker_mulVec_vec U_r Qa (U_tᴴ)ᵀ, Matrix.transpose_transpose]
    _ = ((Fᵀ ⊗ₖ Wᴴ) * ((U_t.map star) ⊗ₖ U_r)) *ᵥ Qa.vec := by
        rw [Matrix.mulVec_mulVec]
    _ = ((Fᵀ * U_t.map star) ⊗ₖ (Wᴴ * U_r)) *ᵥ Qa.vec := by
        rw [Matrix.mul_kronecker_mul]
    _ = mimoSensingMatrix F U_t W U_r *ᵥ Qa.vec := by
        rw [mimoSensingMatrix_def, txBlockMatrix_eq_transpose_mul_map_star, rxBlockMatrix_def]

/-- Vectorized MIMO compressed sensing equation: for `n_r, n_t ≥ 1`,
`vec(Y) = G_v vec(Q^a) + vec(N)` where `G_v = (Fᴴ U_t)* ⊗ (Wᴴ U_r)` and `Q^a = U_rᴴ Q U_t`. -/
theorem vec_mimoMeasurement_eq_mimoSensingMatrix_mulVec_add {n_t m_t n_r m_r : ℕ}
    [NeZero n_t] [NeZero n_r]
    (W : Matrix (Fin n_r) (Fin m_r) ℂ) (Q : Matrix (Fin n_r) (Fin n_t) ℂ)
    (F : Matrix (Fin n_t) (Fin m_t) ℂ) (N : Matrix (Fin m_r) (Fin m_t) ℂ) :
    (mimoMeasurement W Q F N).vec =
      mimoSensingMatrix F (Matrix.dftMatrix n_t) W (Matrix.dftMatrix n_r) *ᵥ
        (angularChannel Q).vec + N.vec := by
  rw [mimoMeasurement_def, Matrix.vec_add]
  congr 1
  conv_lhs => rw [← mimoChannel_of_angularChannel Q]
  exact vec_mul_conj_mul F (Matrix.dftMatrix n_t) W (Matrix.dftMatrix n_r) (angularChannel Q)

end Papers.arxiv_2101_07287
