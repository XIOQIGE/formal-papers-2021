module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Laura
   Cottatellucci, David Gesbert, "Enforcing Statistical Orthogonality in Massive MIMO Systems
   via Covariance Shaping", arXiv:2106.07952 (v2), https://arxiv.org/abs/2106.07952. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SkewHermitianSpectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multi-UE Massive MIMO Channel Model, Covariance Shaping, and Uplink LMMSE Estimation

Formalizes the channel model, UE-side covariance shaping, uplink pilot-aided LMMSE channel
estimation, channel-estimation NMSE metrics, and discrete physical ULA/UPA Ricean multipath
channel model of Mursia, Atzeni, Cottatellucci, and Gesbert (`arXiv:2106.07952v2`).

## Main declarations

- **Channel & shaping**: `Papers.arxiv_2106_07952.vecColMajor`,
  `Papers.arxiv_2106_07952.covBlock`, `Papers.arxiv_2106_07952.ueCovariance`,
  `Papers.arxiv_2106_07952.bsCovariance`, `Papers.arxiv_2106_07952.effChannel`,
  `Papers.arxiv_2106_07952.effCovRaw`, `Papers.arxiv_2106_07952.effCov`,
  `Papers.arxiv_2106_07952.effCov_isHermitian`, `Papers.arxiv_2106_07952.effCov_posSemidef`,
  `Papers.arxiv_2106_07952.effCov_posDef`, `Papers.arxiv_2106_07952.trace_effCov`,
  `Papers.arxiv_2106_07952.hasLaw_effChannelHerm_properComplexGaussian`,
  `Papers.arxiv_2106_07952.integral_norm_effChannel_sq`.
- **Uplink pilot LMMSE estimation**: `Papers.arxiv_2106_07952.pilotNormCov`,
  `Papers.arxiv_2106_07952.pilotNormCov_posDef`,
  `Papers.arxiv_2106_07952.uplinkPilotSignalMulti`,
  `Papers.arxiv_2106_07952.uplinkPilotSignalMulti_mul_pilot_conj`,
  `Papers.arxiv_2106_07952.mmseEstMulti`, `Papers.arxiv_2106_07952.uplinkPilotSignalEff`,
  `Papers.arxiv_2106_07952.mmseEstEff`, `Papers.arxiv_2106_07952.mmseEstEff_lmmse_optimality`.
- **NMSE & physical ULA/UPA channel**: `Papers.arxiv_2106_07952.effChannelNMSE`,
  `Papers.arxiv_2106_07952.multiChannelNMSE`, `Papers.arxiv_2106_07952.ulaResponse`,
  `Papers.arxiv_2106_07952.upaResponse`,
  `Papers.arxiv_2106_07952.upaResponse_one_zero_eq_ulaResponse`,
  `Papers.arxiv_2106_07952.steeringResponse_literal_realExp_counterexample`,
  `Papers.arxiv_2106_07952.discretePhysicalChannel`,
  `Papers.arxiv_2106_07952.integral_discretePhysicalChannel_nlos_cov`.

## Source correspondence

- `arXiv:2106.07952v2`, Sec. II.A (Eq. (1), `R_k`, `T_k`): `vecColMajor`, `covBlock`,
  `ueCovariance`, `bsCovariance`.
- `arXiv:2106.07952v2`, Sec. II.B (Eqs. (2)–(3)): `uplinkPilotSignalMulti`,
  `uplinkPilotSignalMulti_mul_pilot_conj`, `mmseEstMulti`, `mmseEstMulti_eq_filter_mulVec`.
- `arXiv:2106.07952v2`, Sec. III & Sec. IV (Eqs. (6)–(7), Eq. (23)): `effChannel`,
  `effCovRaw`, `effCov`, `trace_effCov`, `hasLaw_effChannelHerm_properComplexGaussian`,
  `integral_effChannelHerm_mul_conj`, `integral_effChannel_mul_conj`,
  `integral_norm_effChannel_sq`.
- `arXiv:2106.07952v2`, Sec. III.A (Eqs. (8)–(9)): `pilotNormCov`,
  `pilotNormCov_posDef`, `uplinkPilotSignalEff`, `mmseEstEff`,
  `uplinkPilotSignalEff_mul_pilot_conj`, `mmseEstEff_eq_filter_mulVec`,
  `mmseEstEff_lmmse_optimality`.
- `arXiv:2106.07952v2`, Sec. V (Eqs. (36)–(40), physical channel, Sec. V.A NMSE): `effChannelNMSE`,
  `multiChannelNMSE`, `ulaResponse`, `upaResponse`, `upaResponse_eq_kronecker`,
  `upaResponse_one_zero_eq_ulaResponse`, `discretePhysicalChannel`,
  `integral_discretePhysicalChannel_nlos_cov`.

## Formalization notes

- Compiled `main.tex:486, 490--493` (Eqs. (36)–(37)) writes the ULA and UPA steering vector
  exponents `-2πδ...` without the imaginary unit `i = √(-1)`, which yields decaying positive
  real entries rather than unit-modulus phase shifts
  (`steeringResponse_literal_realExp_counterexample`). `ulaResponse` and `upaResponse` restore
  `* Complex.I` (`norm_ulaResponse`, `norm_upaResponse`), consistent with unit-modulus steering
  vectors in `discretePhysicalChannel` and the polar plots of Section IV.A.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2106_07952

section ChannelAndShaping

variable {M N : ℕ}

/-- Column-major vectorization `vec(H)` of an `N × M` channel matrix `H`. -/
def vecColMajor (H : Matrix (Fin N) (Fin M) ℂ) : Fin M × Fin N → ℂ := fun mn ↦ H mn.2 mn.1
@[simp] theorem vecColMajor_apply (H : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (n : Fin N) :
    vecColMajor H (m, n) = H n m := by rfl

/-- `(m, n)`-th `N × N` cross-covariance block `Σ_{mn} = 𝔼[h_m h_nᴴ]` of `Cov`. -/
def covBlock (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (m n : Fin M) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ Cov (m, i) (n, j)
@[simp] theorem covBlock_apply (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (m n : Fin M) (i j : Fin N) : covBlock Cov m n i j = Cov (m, i) (n, j) := by rfl

/-- When `Cov` is Hermitian, its `(m, n)` and `(n, m)` blocks satisfy `Cov_{mn}ᴴ = Cov_{nm}`. -/
theorem covBlock_conjTranspose {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.IsHermitian) (m n : Fin M) : (covBlock Cov m n)ᴴ = covBlock Cov n m := by
  ext i j; simpa [Matrix.conjTranspose_apply] using hCov.apply (n, i) (m, j)

/-- Every diagonal block `Cov_{mm}` of a positive-semidefinite covariance `Cov` is PSD. -/
theorem covBlock_diag_posSemidef {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosSemidef) (m : Fin M) : (covBlock Cov m m).PosSemidef :=
  hCov.submatrix (fun i : Fin N ↦ (m, i))

/-- Every diagonal block `Cov_{mm}` of a positive-definite covariance `Cov` is PD. -/
theorem covBlock_diag_posDef {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosDef) (m : Fin M) : (covBlock Cov m m).PosDef :=
  hCov.submatrix fun _ _ h ↦ (Prod.ext_iff.mp h).2

/-- UE-side receive covariance matrix `R_k = 𝔼[H_k H_kᴴ] = ∑_{m=1}^M Σ_{k,mm}`. -/
def ueCovariance (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ m : Fin M, covBlock Cov m m
theorem ueCovariance_def (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) :
    ueCovariance Cov = ∑ m : Fin M, covBlock Cov m m := by rfl
@[simp] theorem ueCovariance_apply (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (i j : Fin N) :
    ueCovariance Cov i j = ∑ m : Fin M, Cov (m, i) (m, j) := by
  simp [ueCovariance_def, Matrix.sum_apply]

/-- `ueCovariance Cov` is Hermitian whenever `Cov` is Hermitian. -/
theorem ueCovariance_isHermitian {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.IsHermitian) : (ueCovariance Cov).IsHermitian := by
  rw [ueCovariance_def]
  exact Finset.sum_induction (fun m ↦ covBlock Cov m m) (fun A ↦ A.IsHermitian)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.isHermitian_zero fun m _ ↦ covBlock_conjTranspose hCov m m

/-- `ueCovariance Cov` is positive semidefinite whenever `Cov` is positive semidefinite. -/
theorem ueCovariance_posSemidef {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosSemidef) : (ueCovariance Cov).PosSemidef := by
  rw [ueCovariance_def]
  exact Finset.sum_induction (fun m ↦ covBlock Cov m m) (fun A ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun m _ ↦ covBlock_diag_posSemidef hCov m

/-- `ueCovariance Cov` is positive definite whenever `Cov` is positive definite and `0 < M`. -/
theorem ueCovariance_posDef [NeZero M] {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosDef) : (ueCovariance Cov).PosDef := by
  rw [ueCovariance_def]
  obtain ⟨m₀⟩ := (inferInstance : Nonempty (Fin M))
  rw [← Finset.add_sum_erase Finset.univ (fun m ↦ covBlock Cov m m) (Finset.mem_univ m₀)]
  refine (covBlock_diag_posDef hCov m₀).add_posSemidef ?_
  exact Finset.sum_induction (fun m ↦ covBlock Cov m m) (fun A ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun m _ ↦ covBlock_diag_posSemidef hCov.posSemidef m

/-- BS-side transmit covariance matrix `T_k = 𝔼[H_kᴴ H_k]` with `(m, n)` entry `tr(Σ_{k,nm})`. -/
def bsCovariance (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m n : Fin M ↦ (covBlock Cov n m).trace
@[simp] theorem bsCovariance_apply (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ) (m n : Fin M) :
    bsCovariance Cov m n = (covBlock Cov n m).trace := by rfl

/-- `bsCovariance Cov` is Hermitian whenever `Cov` is Hermitian. -/
theorem bsCovariance_isHermitian {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.IsHermitian) : (bsCovariance Cov).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, bsCovariance_apply, Matrix.trace, Matrix.diag_apply,
    covBlock_apply]
  rw [star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simpa using hCov.apply (n, i) (m, i)

/-- Effective MISO channel row vector `gBar_k = v_kᴴ H_k ∈ ℂ^{1 × M}`. -/
def effChannel (v : EuclideanSpace ℂ (Fin N)) (H : Matrix (Fin N) (Fin M) ℂ) : Fin M → ℂ :=
  fun m ↦ ∑ n : Fin N, star (v n) * H n m
@[simp] theorem effChannel_apply (v : EuclideanSpace ℂ (Fin N)) (H : Matrix (Fin N) (Fin M) ℂ)
    (m : Fin M) : effChannel v H m = ∑ n : Fin N, star (v n) * H n m := by rfl

/-- Row-vector matrix `vᴴ ∈ ℂ^{1 × N}` for a covariance shaping vector `v`. -/
def shapingRow (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin 1) (Fin N) ℂ :=
  Matrix.of fun _ n ↦ star (v n)
@[simp] theorem shapingRow_apply (v : EuclideanSpace ℂ (Fin N)) (i : Fin 1) (n : Fin N) :
    shapingRow v i n = star (v n) := by rfl

/-- Column-vector matrix `v ∈ ℂ^{N × 1}` for a covariance shaping vector `v`. -/
def shapingCol (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun n _ ↦ v n
@[simp] theorem shapingCol_apply (v : EuclideanSpace ℂ (Fin N)) (n : Fin N) (i : Fin 1) :
    shapingCol v n i = v n := by rfl
@[simp] theorem shapingRow_conjTranspose (v : EuclideanSpace ℂ (Fin N)) :
    (shapingRow v)ᴴ = shapingCol v := by ext n _; simp
@[simp] theorem shapingCol_conjTranspose (v : EuclideanSpace ℂ (Fin N)) :
    (shapingCol v)ᴴ = shapingRow v := by ext _ n; simp

/-- Un-transposed Kronecker contraction `(I_M ⊗ vᴴ) Σ (I_M ⊗ v) ∈ ℂ^{M × M}`. -/
def effCovRaw (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin M) (Fin M) ℂ :=
  (((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ shapingRow v) * Cov *
    ((1 : Matrix (Fin M) (Fin M) ℂ) ⊗ₖ shapingCol v)).submatrix (fun m ↦ (m, 0)) (fun n ↦ (n, 0))

@[simp] theorem effCovRaw_apply (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) :
    effCovRaw Cov v m n = ∑ i : Fin N, ∑ j : Fin N, star (v i) * Cov (m, i) (n, j) * v j := by
  dsimp only [effCovRaw, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb]) (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  simp only [↓reduceIte, one_mul, shapingCol_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m (fun a _ ha ↦ by simp [ha.symm])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp only [↓reduceIte, one_mul, shapingRow_apply, Finset.sum_mul]

private lemma effCovRaw_eq_conjTranspose_mul_mul (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    let R : Matrix (Fin M × Fin N) (Fin M) ℂ :=
      Matrix.of fun mn m ↦ if mn.1 = m then v mn.2 else 0
    effCovRaw Cov v = Rᴴ * Cov * R := by
  intro R; ext m n
  simp only [effCovRaw_apply, R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  symm
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb]) (fun hn ↦ absurd (Finset.mem_univ n) hn)]
  simp only [↓reduceIte]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m (fun a _ ha ↦ by simp [ha]) (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp only [↓reduceIte, Finset.sum_mul]

/-- `effCovRaw Cov v` is Hermitian whenever `Cov` is Hermitian. -/
theorem effCovRaw_isHermitian {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.IsHermitian) (v : EuclideanSpace ℂ (Fin N)) : (effCovRaw Cov v).IsHermitian := by
  ext m n
  simp only [Matrix.conjTranspose_apply, effCovRaw_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h : star (Cov (n, j) (m, i)) = Cov (m, i) (n, j) := by
    simpa [Matrix.conjTranspose_apply] using hCov.apply (m, i) (n, j)
  rw [h]; ring

/-- Effective channel covariance matrix `PhiBar_k(v_k) = ((I_M ⊗ v_kᴴ) Σ_k (I_M ⊗ v_k))ᵀ`. -/
def effCov (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) : Matrix (Fin M) (Fin M) ℂ := (effCovRaw Cov v)ᵀ
theorem effCov_def (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) : effCov Cov v = (effCovRaw Cov v)ᵀ := by rfl
@[simp] theorem effCov_apply (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) :
    effCov Cov v m n = ∑ i : Fin N, ∑ j : Fin N, star (v i) * Cov (n, i) (m, j) * v j := by
  simp [effCov_def]

/-- `effCov Cov v` is Hermitian whenever `Cov` is Hermitian. -/
theorem effCov_isHermitian {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.IsHermitian) (v : EuclideanSpace ℂ (Fin N)) : (effCov Cov v).IsHermitian := by
  ext m n
  simpa [effCov_def, Matrix.conjTranspose_apply] using
    congrFun (congrFun (effCovRaw_isHermitian hCov v).eq n) m

/-- `effCov Cov v` is positive semidefinite whenever `Cov` is positive semidefinite. -/
theorem effCov_posSemidef {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosSemidef) (v : EuclideanSpace ℂ (Fin N)) : (effCov Cov v).PosSemidef := by
  rw [effCov_def, effCovRaw_eq_conjTranspose_mul_mul]
  exact (hCov.conjTranspose_mul_mul_same _).transpose

/-- `effCov Cov v` is positive definite whenever `Cov` is positive definite and `v ≠ 0`. -/
theorem effCov_posDef {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ}
    (hCov : Cov.PosDef) {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) : (effCov Cov v).PosDef := by
  let R : Matrix (Fin M × Fin N) (Fin M) ℂ :=
    Matrix.of fun mn m ↦ if mn.1 = m then v mn.2 else 0
  have hR_inj : Function.Injective R.mulVec := by
    intro x y hxy
    have h0 : ∃ n₀ : Fin N, v n₀ ≠ 0 := by
      by_contra h; push Not at h; exact hv (PiLp.ext fun n ↦ h n)
    obtain ⟨n₀, hn₀⟩ := h0; ext m
    have hm := congrFun hxy (m, n₀)
    simp only [R, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hm
    exact mul_left_cancel₀ hn₀ hm
  rw [effCov_def, effCovRaw_eq_conjTranspose_mul_mul]
  exact (hCov.conjTranspose_mul_mul_same hR_inj).transpose

/-- Trace identity `tr(PhiBar_k(v)) = vᴴ (∑_{m=1}^M Σ_{k,mm}) v`. -/
theorem trace_effCov (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    (effCov Cov v).trace = star v.ofLp ⬝ᵥ (ueCovariance Cov) *ᵥ v.ofLp := by
  simp only [Matrix.trace, Matrix.diag_apply, effCov_apply, dotProduct, Matrix.mulVec,
    ueCovariance_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Real-part inner-product form of `tr(PhiBar_k(v))`. -/
theorem re_trace_effCov_eq_inner (Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) :
    (effCov Cov v).trace.re = (⟪v, (ueCovariance Cov).toEuclideanLin v⟫_ℂ).re := by
  rw [trace_effCov]
  have hinner : ⟪v, (ueCovariance Cov).toEuclideanLin v⟫_ℂ =
      star v.ofLp ⬝ᵥ (ueCovariance Cov) *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, dotProduct,
      Matrix.mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]; rfl
  rw [hinner]

/-- Affine pushforward Gaussian law of `gBar_k = v_kᴴ H_k` under `vecColMajor H ~ CN(0, Cov)`:
`(gBar_k)_m = ∑_n star (v_n) * z (m, n)` follows `CN(0, effCovRaw Cov v)`. -/
theorem hasLaw_effChannel_properComplexGaussian
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : Cov.PosSemidef)
    (v : EuclideanSpace ℂ (Fin N)) :
    (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov).map
        (fun z m ↦ ∑ n : Fin N, star (v n) * z (m, n)) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) (effCovRaw Cov v) := by
  let L : Matrix (Fin M) (Fin M × Fin N) ℂ :=
    Matrix.of fun m mn ↦ if m = mn.1 then star (v mn.2) else 0
  have hL_apply : ∀ z : Fin M × Fin N → ℂ,
      L *ᵥ z = fun m ↦ ∑ n : Fin N, star (v n) * z (m, n) := by
    intro z; ext m
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single m (fun b _ hb ↦ by simp [hb.symm])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)]
    simp only [↓reduceIte]
  have hL_cov : L * Cov * Lᴴ = effCovRaw Cov v := by
    ext m n
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, effCovRaw_apply]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb.symm])
      (fun hn ↦ absurd (Finset.mem_univ n) hn)]
    simp only [↓reduceIte, star_star]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hin : ∀ x : Fin N,
        (∑ a : Fin M, ∑ i : Fin N, (if m = a then star (v i) else 0) * Cov (a, i) (n, j)) * v x =
        (∑ i : Fin N, star (v i) * Cov (m, i) (n, j)) * v x := fun _ ↦ by
      congr 1
      rw [Finset.sum_eq_single m (fun a _ ha ↦ by simp [ha.symm])
        (fun hm ↦ absurd (Finset.mem_univ m) hm)]
      simp only [↓reduceIte]
    rw [hin j, Finset.sum_mul]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) hCov L 0
  have h0 : L *ᵥ (0 : Fin M × Fin N → ℂ) + 0 = 0 := by simp
  rw [h0, hL_cov] at hmap
  simpa only [add_zero, hL_apply] using hmap

private lemma map_star_properComplexGaussianMeasure_zero
    {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) C).map
        (fun w : Fin M → ℂ ↦ fun m ↦ star (w m)) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) Cᵀ := by
  let J : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ :=
    Matrix.diagonal fun s ↦ Sum.casesOn s (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  have hJ_apply : ∀ w : Fin M → ℂ,
      TauCeti.complexToRealEuclidean (Fin M) (fun m ↦ star (w m)) =
        J.toEuclideanLin (TauCeti.complexToRealEuclidean (Fin M) w) := by
    intro w; ext s
    cases s <;> simp [J, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hmap_equiv : ∀ x : EuclideanSpace ℝ (Fin M ⊕ Fin M),
      (fun m ↦ star ((TauCeti.complexToRealEuclidean (Fin M)).symm x m)) =
        (TauCeti.complexToRealEuclidean (Fin M)).symm (J.toEuclideanLin x + 0) := by
    intro x
    apply (TauCeti.complexToRealEuclidean (Fin M)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, add_zero,
      hJ_apply ((TauCeti.complexToRealEuclidean (Fin M)).symm x),
      ContinuousLinearEquiv.apply_symm_apply]
  have hJ_cov : J * complexGaussianRealCovariance C * Jᵀ =
      complexGaussianRealCovariance Cᵀ := by
    have hJT : Jᵀ = J := Matrix.diagonal_transpose _
    rw [hJT]
    ext a b
    have hdiag_left : ∀ (A : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) (i j : Fin M ⊕ Fin M),
        (J * A * J) i j =
          (Sum.casesOn i (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))) * A i j *
            (Sum.casesOn j (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))) := by
      intro A i j
      simp [J, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
    rw [hdiag_left]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hre : (C j i).re = (C i j).re := by
          simpa using congrArg Complex.re (hC.isHermitian.apply i j)
        simp [hre]
      | inr j =>
        have him : -(C j i).im = (C i j).im := by
          simpa using congrArg Complex.im (hC.isHermitian.apply i j)
        simp [← him]; ring
    | inr i =>
      cases b with
      | inl j =>
        have him : -(C j i).im = (C i j).im := by
          simpa using congrArg Complex.im (hC.isHermitian.apply i j)
        simp [← him]; ring
      | inr j =>
        have hre : (C j i).re = (C i j).re := by
          simpa using congrArg Complex.re (hC.isHermitian.apply i j)
        simp [hre]
  rw [properComplexGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun : ((fun w : Fin M → ℂ ↦ fun m ↦ star (w m)) ∘
      (TauCeti.complexToRealEuclidean (Fin M)).symm) =
      ((TauCeti.complexToRealEuclidean (Fin M)).symm ∘ fun x ↦ J.toEuclideanLin x + 0) :=
    funext hmap_equiv
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_multivariateGaussian _ ((posSemidef_complexGaussianRealCovariance_iff C).2 hC) J 0,
    hJ_cov, map_zero, map_zero, add_zero]
  rw [properComplexGaussianMeasure_def 0 Cᵀ, map_zero]

/-- Conjugate pushforward Gaussian law of `gBar_kᴴ` (`(gBar_kᴴ)_m = star (gBar_{k,m})`) under
`vecColMajor H ~ CN(0, Cov)`: `gBar_kᴴ ~ CN(0, PhiBar_k(v_k))` where
`PhiBar_k(v_k) = effCov Cov v = (effCovRaw Cov v)ᵀ`. -/
theorem hasLaw_effChannelHerm_properComplexGaussian
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : Cov.PosSemidef)
    (v : EuclideanSpace ℂ (Fin N)) :
    (properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov).map
        (fun z m ↦ star (∑ n : Fin N, star (v n) * z (m, n))) =
      properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov v) := by
  have hcomp : (fun z : Fin M × Fin N → ℂ ↦ fun m : Fin M ↦
      star (∑ n : Fin N, star (v n) * z (m, n))) =
      (fun w : Fin M → ℂ ↦ fun m ↦ star (w m)) ∘
        (fun z : Fin M × Fin N → ℂ ↦ fun m ↦ ∑ n : Fin N, star (v n) * z (m, n)) := rfl
  have hraw_psd : (effCovRaw Cov v).PosSemidef := by
    rw [effCovRaw_eq_conjTranspose_mul_mul]
    exact hCov.conjTranspose_mul_mul_same _
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    hasLaw_effChannel_properComplexGaussian hCov v,
    map_star_properComplexGaussianMeasure_zero hraw_psd, ← effCov_def]

/-- Second-moment identity `𝔼[(gBar_kᴴ)_m * star ((gBar_kᴴ)_n)] = PhiBar_{k,mn}(v_k)`. -/
theorem integral_effChannelHerm_mul_conj
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : Cov.PosSemidef)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) :
    (∫ z, (star (∑ i : Fin N, star (v i) * z (m, i))) *
        star (star (∑ j : Fin N, star (v j) * z (n, j)))
        ∂properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov) = effCov Cov v m n := by
  let f : (Fin M × Fin N → ℂ) → (Fin M → ℂ) :=
    fun z m' ↦ star (∑ i : Fin N, star (v i) * z (m', i))
  have hf_meas : Measurable f := by fun_prop
  have hid : (∫ w, w m * star (w n)
      ∂((properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov).map f)) = effCov Cov v m n := by
    rw [hasLaw_effChannelHerm_properComplexGaussian hCov v]
    simpa using integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin M → ℂ) (effCov_posSemidef hCov v) m n
  rw [integral_map hf_meas.aemeasurable (by fun_prop)] at hid
  exact hid

/-- Second-moment identity `𝔼[gBar_{k,m} * star (gBar_{k,n})] = (PhiBar_k(v_k))ᵀ_{mn}`. -/
theorem integral_effChannel_mul_conj
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : Cov.PosSemidef)
    (v : EuclideanSpace ℂ (Fin N)) (m n : Fin M) :
    (∫ z, (∑ i : Fin N, star (v i) * z (m, i)) * star (∑ j : Fin N, star (v j) * z (n, j))
        ∂properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov) = effCovRaw Cov v m n := by
  have h := integral_effChannelHerm_mul_conj hCov v n m
  simp only [star_star, effCov_apply, effCovRaw_apply] at h ⊢
  convert h using 2; ext z; ring

/-- Expected squared Euclidean norm identity `𝔼[‖gBar_k‖^2] = tr(PhiBar_k(v_k))`. -/
theorem integral_norm_effChannel_sq
    {Cov : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ} (hCov : Cov.PosSemidef)
    (v : EuclideanSpace ℂ (Fin N)) :
    (∫ z, (∑ m : Fin M, ‖∑ i : Fin N, star (v i) * z (m, i)‖ ^ 2)
        ∂properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov) = (effCov Cov v).trace.re := by
  let f : (Fin M × Fin N → ℂ) → (Fin M → ℂ) :=
    fun z m ↦ star (∑ i : Fin N, star (v i) * z (m, i))
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable (fun w : Fin M → ℂ ↦ ∑ m : Fin M, ‖w m‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun m _ ↦ ((measurable_pi_apply m).norm.pow_const 2)
  have hid : (∫ w, (∑ m : Fin M, ‖w m‖ ^ 2)
      ∂((properComplexGaussianMeasure (0 : Fin M × Fin N → ℂ) Cov).map f)) =
      (effCov Cov v).trace.re := by
    rw [hasLaw_effChannelHerm_properComplexGaussian hCov v]
    rw [integral_finsetSum Finset.univ fun m _ ↦ by
      simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin M → ℂ) (effCov Cov v) m]
    have hsum : (∑ m : Fin M, ∫ w, ‖w m‖ ^ 2
        ∂properComplexGaussianMeasure (0 : Fin M → ℂ) (effCov Cov v)) =
        ∑ m : Fin M, (effCov Cov v m m).re :=
      Finset.sum_congr rfl fun m _ ↦ by
        simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin M → ℂ) (effCov_posSemidef hCov v) m
    rw [hsum, Matrix.trace, ← Complex.re_sum]; rfl
  rw [integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable] at hid
  simpa only [f, norm_star] using hid

end ChannelAndShaping

section UplinkPilotEstimation

variable {M K N P τ : ℕ}

/-- Normalized pilot covariance `Q_k = PhiBar_k + ∑_{j ∈ S_p \ {k}} PhiBar_j + (1/(τ varrho)) I`. -/
noncomputable def pilotNormCov (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P)
    (τ : ℕ) (varrhoUE : ℝ) (k : Fin K) : Matrix (Fin M) (Fin M) ℂ :=
  Φ k + (∑ j ∈ Finset.univ.erase k, if pilotOf j = pilotOf k then Φ j else 0) +
    (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
theorem pilotNormCov_def (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P)
    (τ : ℕ) (varrhoUE : ℝ) (k : Fin K) :
    pilotNormCov Φ pilotOf τ varrhoUE k =
      Φ k + (∑ j ∈ Finset.univ.erase k, if pilotOf j = pilotOf k then Φ j else 0) +
        (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by rfl

/-- Sum form `Q_k = (∑_{j : pilotOf j = pilotOf k} PhiBar_j) + (1 / (τ varrho_UE)) I_M`. -/
theorem pilotNormCov_eq_sum (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P)
    (τ : ℕ) (varrhoUE : ℝ) (k : Fin K) :
    pilotNormCov Φ pilotOf τ varrhoUE k =
      (∑ j : Fin K, if pilotOf j = pilotOf k then Φ j else 0) +
        (((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  rw [pilotNormCov_def, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ if pilotOf j = pilotOf k then Φ j else 0) (Finset.mem_univ k)]; simp

/-- `pilotNormCov` depends only on the pilot group `pilotOf k`. -/
theorem pilotNormCov_eq_of_pilot_eq (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (varrhoUE : ℝ) {j k : Fin K} (hp : pilotOf j = pilotOf k) :
    pilotNormCov Φ pilotOf τ varrhoUE j = pilotNormCov Φ pilotOf τ varrhoUE k := by
  simp only [pilotNormCov_eq_sum, hp]

/-- `pilotNormCov` is positive definite whenever each `Φ j` is PSD, `0 < τ`, and `0 < varrhoUE`. -/
theorem pilotNormCov_posDef {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (pilotOf : Fin K → Fin P)
    {τ : ℕ} (hτ : 0 < τ) {varrhoUE : ℝ} (hvar : 0 < varrhoUE) (k : Fin K) :
    (pilotNormCov Φ pilotOf τ varrhoUE k).PosDef := by
  rw [pilotNormCov_eq_sum, add_comm]
  have hsum_psd : (∑ j : Fin K, if pilotOf j = pilotOf k then Φ j else 0).PosSemidef := by
    refine Finset.sum_induction (fun j ↦ if pilotOf j = pilotOf k then Φ j else 0)
      (fun A ↦ A.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
    split_ifs
    · exact hΦ j
    · exact Matrix.PosSemidef.zero
  have hc : (0 : ℝ) < 1 / ((τ : ℝ) * varrhoUE) := by positivity
  have hid_pd : ((((1 / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) •
      (1 : Matrix (Fin M) (Fin M) ℂ))).PosDef := by
    rw [Complex.coe_smul]; exact Matrix.PosDef.one.smul hc
  exact hid_pd.add_posSemidef hsum_psd

/-- Multi-antenna uplink pilot received signal `Y = ∑_p ∑_{k ∈ S_p} √ρ_UE H_kᴴ P_p + Z`. -/
noncomputable def uplinkPilotSignalMulti (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ) (pilotOf : Fin K → Fin P)
    (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) : Matrix (Fin M) (Fin τ) ℂ :=
  (∑ k : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) • ((H k)ᴴ * Pmat (pilotOf k))) + Z
theorem uplinkPilotSignalMulti_def (H : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ) (pilotOf : Fin K → Fin P)
    (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) :
    uplinkPilotSignalMulti H Pmat pilotOf ρUE Z =
      (∑ k : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) • ((H k)ᴴ * Pmat (pilotOf k))) + Z := by rfl

/-- Multi-antenna LMMSE channel estimate column `(gHat_{k,n})ᴴ`. -/
noncomputable def mmseEstMulti (PhiDiag : Fin K → Fin N → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE : ℝ)
    (Y : Matrix (Fin M) (Fin τ) ℂ) (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ)
    (k : Fin K) (n : Fin N) : Fin M → ℂ :=
  let Qknn := (∑ j : Fin K, if pilotOf j = pilotOf k then PhiDiag j n else 0) +
    ((((N : ℝ) / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  let ycorr : Fin M → ℂ := fun m ↦ ∑ t : Fin τ, Y m t * star (Pmat (pilotOf k) n t)
  (((N : ℝ) / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) • ((PhiDiag k n * Qknn⁻¹) *ᵥ ycorr)
theorem mmseEstMulti_def (PhiDiag : Fin K → Fin N → Matrix (Fin M) (Fin M) ℂ)
    (pilotOf : Fin K → Fin P) (τ : ℕ) (ρUE varrhoUE : ℝ)
    (Y : Matrix (Fin M) (Fin τ) ℂ) (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ)
    (k : Fin K) (n : Fin N) :
    mmseEstMulti PhiDiag pilotOf τ ρUE varrhoUE Y Pmat k n =
      let Qknn := (∑ j : Fin K, if pilotOf j = pilotOf k then PhiDiag j n else 0) +
        ((((N : ℝ) / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
      let ycorr : Fin M → ℂ := fun m ↦ ∑ t : Fin τ, Y m t * star (Pmat (pilotOf k) n t)
      (((N : ℝ) / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) • ((PhiDiag k n * Qknn⁻¹) *ᵥ ycorr) := by rfl

/-- Correlation of `uplinkPilotSignalMulti` with `(P_{pilotOf k})ᴴ e_n` under
`P_p P_qᴴ = (τ / N) δ_{pq} I_N`. -/
theorem uplinkPilotSignalMulti_mul_pilot_conj
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ)
    (hpilot : ∀ p q : Fin P, Pmat p * (Pmat q)ᴴ =
      if p = q then ((((τ : ℝ) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) else 0)
    (pilotOf : Fin K → Fin P) (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) (k : Fin K) (n : Fin N) :
    (fun m ↦ ∑ t : Fin τ, uplinkPilotSignalMulti H Pmat pilotOf ρUE Z m t *
        star (Pmat (pilotOf k) n t)) =
      fun m ↦ ((((τ : ℝ) / (N : ℝ)) * Real.sqrt ρUE : ℝ) : ℂ) *
        (∑ j : Fin K, if pilotOf j = pilotOf k then star (H j n m) else 0) +
        ∑ t : Fin τ, Z m t * star (Pmat (pilotOf k) n t) := by
  ext m
  simp only [uplinkPilotSignalMulti_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hrow : ∀ n' : Fin N,
      (∑ t : Fin τ, (((Real.sqrt ρUE : ℝ) : ℂ) * (star (H j n' m) * Pmat (pilotOf j) n' t)) *
        star (Pmat (pilotOf k) n t)) =
      ((Real.sqrt ρUE : ℝ) : ℂ) * star (H j n' m) *
        (Pmat (pilotOf j) * (Pmat (pilotOf k))ᴴ) n' n := fun n' ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hrow, hpilot (pilotOf j) (pilotOf k)]
  by_cases hj : pilotOf j = pilotOf k
  · simp only [hj, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    push_cast; ring
  · simp [hj]

/-- Linear-filter representation of `mmseEstMulti` under `P_p P_qᴴ = (τ / N) δ_{pq} I_N`. -/
theorem mmseEstMulti_eq_filter_mulVec
    (PhiDiag : Fin K → Fin N → Matrix (Fin M) (Fin M) ℂ)
    (H : Fin K → Matrix (Fin N) (Fin M) ℂ) (Pmat : Fin P → Matrix (Fin N) (Fin τ) ℂ)
    (hpilot : ∀ p q : Fin P, Pmat p * (Pmat q)ᴴ =
      if p = q then ((((τ : ℝ) / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) else 0)
    (pilotOf : Fin K → Fin P) (hN : 0 < N) (hτ : 0 < τ) {ρUE : ℝ} (hρ : 0 < ρUE)
    (varrhoUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) (k : Fin K) (n : Fin N) :
    let Qknn := (∑ j : Fin K, if pilotOf j = pilotOf k then PhiDiag j n else 0) +
      ((((N : ℝ) / ((τ : ℝ) * varrhoUE) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
    mmseEstMulti PhiDiag pilotOf τ ρUE varrhoUE
        (uplinkPilotSignalMulti H Pmat pilotOf ρUE Z) Pmat k n =
      (PhiDiag k n * Qknn⁻¹) *ᵥ
        (fun m ↦ (∑ j : Fin K, if pilotOf j = pilotOf k then star (H j n m) else 0) +
          ((((N : ℝ) / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ t : Fin τ, Z m t * star (Pmat (pilotOf k) n t))) := by
  intro Qknn
  rw [mmseEstMulti_def, uplinkPilotSignalMulti_mul_pilot_conj H Pmat hpilot, ← Matrix.mulVec_smul]
  congr 1; ext m
  have hN_ne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hτ_ne : ((τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hρ_ne : ((Real.sqrt ρUE : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hρ).ne'
  simp only [Pi.smul_apply, smul_eq_mul, mul_add]; push_cast; field_simp [hN_ne, hτ_ne, hρ_ne]

/-- Covariance-shaped uplink pilot signal `YBar = ∑_p ∑_{k ∈ S_p} √ρ_UE gBar_kᴴ p_p + Z`. -/
noncomputable def uplinkPilotSignalEff (gBar : Fin K → Fin M → ℂ) (pVec : Fin P → Fin τ → ℂ)
    (pilotOf : Fin K → Fin P) (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) : Matrix (Fin M) (Fin τ) ℂ :=
  (∑ k : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) •
    Matrix.of (fun m t ↦ star (gBar k m) * pVec (pilotOf k) t)) + Z
theorem uplinkPilotSignalEff_def (gBar : Fin K → Fin M → ℂ) (pVec : Fin P → Fin τ → ℂ)
    (pilotOf : Fin K → Fin P) (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) :
    uplinkPilotSignalEff gBar pVec pilotOf ρUE Z =
      (∑ k : Fin K, ((Real.sqrt ρUE : ℝ) : ℂ) •
        Matrix.of (fun m t ↦ star (gBar k m) * pVec (pilotOf k) t)) + Z := by rfl

/-- Covariance-shaped LMMSE channel estimate `(gBarHat_k)ᴴ`. -/
noncomputable def mmseEstEff (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P)
    (τ : ℕ) (ρUE varrhoUE : ℝ) (YBar : Matrix (Fin M) (Fin τ) ℂ)
    (pVec : Fin P → Fin τ → ℂ) (k : Fin K) : Fin M → ℂ :=
  let ycorr : Fin M → ℂ := fun m ↦ ∑ t : Fin τ, YBar m t * star (pVec (pilotOf k) t)
  (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) •
    ((Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹) *ᵥ ycorr))
theorem mmseEstEff_def (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (pilotOf : Fin K → Fin P)
    (τ : ℕ) (ρUE varrhoUE : ℝ) (YBar : Matrix (Fin M) (Fin τ) ℂ)
    (pVec : Fin P → Fin τ → ℂ) (k : Fin K) :
    mmseEstEff Φ pilotOf τ ρUE varrhoUE YBar pVec k =
      let ycorr : Fin M → ℂ := fun m ↦ ∑ t : Fin τ, YBar m t * star (pVec (pilotOf k) t)
      (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) •
        ((Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹) *ᵥ ycorr)) := by rfl

/-- Correlation of `uplinkPilotSignalEff` with pilot `pVec (pilotOf k)` under orthogonal pilots. -/
theorem uplinkPilotSignalEff_mul_pilot_conj
    (gBar : Fin K → Fin M → ℂ) (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (pilotOf : Fin K → Fin P) (ρUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) (k : Fin K) :
    (fun m ↦ ∑ t : Fin τ, uplinkPilotSignalEff gBar pVec pilotOf ρUE Z m t *
        star (pVec (pilotOf k) t)) =
      fun m ↦ (((τ : ℝ) * Real.sqrt ρUE : ℝ) : ℂ) *
        (∑ j : Fin K, if pilotOf j = pilotOf k then star (gBar j m) else 0) +
        ∑ t : Fin τ, Z m t * star (pVec (pilotOf k) t) := by
  ext m
  simp only [uplinkPilotSignalEff_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hpilot]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : pilotOf j = pilotOf k
  · simp only [hj, ↓reduceIte]; push_cast; ring
  · simp [hj]

/-- Linear-filter representation of `mmseEstEff` applied to
`(1 / (τ √ρ_UE)) YBar p_{pilotOf k}ᴴ`. -/
theorem mmseEstEff_eq_filter_mulVec
    (Φ : Fin K → Matrix (Fin M) (Fin M) ℂ) (gBar : Fin K → Fin M → ℂ)
    (pVec : Fin P → Fin τ → ℂ)
    (hpilot : ∀ p q : Fin P,
      (∑ t : Fin τ, pVec p t * star (pVec q t)) = if p = q then (τ : ℂ) else 0)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ) {ρUE : ℝ} (hρ : 0 < ρUE)
    (varrhoUE : ℝ) (Z : Matrix (Fin M) (Fin τ) ℂ) (k : Fin K) :
    mmseEstEff Φ pilotOf τ ρUE varrhoUE (uplinkPilotSignalEff gBar pVec pilotOf ρUE Z) pVec k =
      (Φ k * (pilotNormCov Φ pilotOf τ varrhoUE k)⁻¹) *ᵥ
        (fun m ↦ (∑ j : Fin K, if pilotOf j = pilotOf k then star (gBar j m) else 0) +
          (((1 / ((τ : ℝ) * Real.sqrt ρUE) : ℝ) : ℂ) *
            ∑ t : Fin τ, Z m t * star (pVec (pilotOf k) t))) := by
  rw [mmseEstEff_def, uplinkPilotSignalEff_mul_pilot_conj gBar pVec hpilot, ← Matrix.mulVec_smul]
  congr 1; ext m
  have hne : (((τ : ℝ) * Real.sqrt ρUE : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Nat.cast_pos.mpr hτ) (Real.sqrt_pos.mpr hρ)).ne'
  simp only [Pi.smul_apply, smul_eq_mul, mul_add]; push_cast; rw [← mul_assoc]; field_simp [hne]

/-- **LMMSE Orthogonality Principle & Global MSE Optimality**: `W_k = Φ_k Q_k⁻¹` satisfies
`W_k Q_k = Φ_k` and achieves the global minimum MSE over all `M × M` linear estimators `A`. -/
theorem mmseEstEff_lmmse_optimality
    {Φ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hΦ : ∀ j, (Φ j).PosSemidef)
    (pilotOf : Fin K → Fin P) (hτ : 0 < τ) {varrhoUE : ℝ} (hvar : 0 < varrhoUE)
    (k : Fin K) (A : Matrix (Fin M) (Fin M) ℂ) :
    let Q := pilotNormCov Φ pilotOf τ varrhoUE k
    let W := Φ k * Q⁻¹
    W * Q = Φ k ∧
      ((Φ k - W * Φ k - Φ k * Wᴴ + W * Q * Wᴴ).trace.re ≤
        (Φ k - A * Φ k - Φ k * Aᴴ + A * Q * Aᴴ).trace.re) := by
  intro Q W
  have hQ_pd : Q.PosDef := pilotNormCov_posDef hΦ pilotOf hτ hvar k
  have hQ_unit : IsUnit Q := hQ_pd.isUnit
  have hWQ : W * Q = Φ k := by
    dsimp only [W]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Q (hQ_unit.map Matrix.detMonoidHom),
      Matrix.mul_one]
  have hW_herm : Wᴴ = Q⁻¹ * Φ k := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hQ_pd.isHermitian.eq,
      (hΦ k).isHermitian.eq]
  have hQW_star : Q * Wᴴ = Φ k := by
    rw [hW_herm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q (hQ_unit.map Matrix.detMonoidHom),
      Matrix.one_mul]
  have hdiff_id :
      (Φ k - A * Φ k - Φ k * Aᴴ + A * Q * Aᴴ) - (Φ k - W * Φ k - Φ k * Wᴴ + W * Q * Wᴴ) =
        (A - W) * Q * (A - W)ᴴ := by
    have hAW : A * Q * Wᴴ = A * Φ k := by rw [Matrix.mul_assoc, hQW_star]
    have hWA : W * Q * Aᴴ = Φ k * Aᴴ := by rw [hWQ]
    have hWW : W * Q * Wᴴ = W * Φ k := by rw [Matrix.mul_assoc, hQW_star]
    have hΦW_symm : Φ k * Wᴴ = W * Φ k := by
      calc Φ k * Wᴴ = (W * Q) * Wᴴ := by rw [hWQ]
        _ = W * (Q * Wᴴ) := Matrix.mul_assoc W Q Wᴴ
        _ = W * Φ k := by rw [hQW_star]
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    rw [hAW, hWA, hWW, hΦW_symm]; abel
  have hdiff_psd : ((A - W) * Q * (A - W)ᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      hQ_pd.posSemidef.conjTranspose_mul_mul_same (A - W)ᴴ
  have htr_nonneg : 0 ≤ ((A - W) * Q * (A - W)ᴴ).trace.re := by
    simpa only [Matrix.one_mul, RCLike.re_to_complex] using
      Matrix.PosSemidef.one.re_trace_mul_nonneg hdiff_psd
  have htr_sub :
      (Φ k - A * Φ k - Φ k * Aᴴ + A * Q * Aᴴ).trace.re -
        (Φ k - W * Φ k - Φ k * Wᴴ + W * Q * Wᴴ).trace.re =
        ((A - W) * Q * (A - W)ᴴ).trace.re := by
    rw [← hdiff_id, Matrix.trace_sub, Complex.sub_re]
  exact ⟨hWQ, sub_nonneg.mp (htr_sub ▸ htr_nonneg)⟩

end UplinkPilotEstimation

section NMSEAndPhysicalChannel

/-- Normalized MSE `𝔼[‖gBarHat_k - gBar_k‖^2 / ‖gBar_k‖^2]` for effective channel estimation. -/
noncomputable def effChannelNMSE {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gBarHat gBar : Ω → Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ∫ ω, (∑ m : Fin M, ‖gBarHat ω k m - gBar ω k m‖ ^ 2) / (∑ m : Fin M, ‖gBar ω k m‖ ^ 2) ∂μ
theorem effChannelNMSE_def {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gBarHat gBar : Ω → Fin K → Fin M → ℂ) (k : Fin K) :
    effChannelNMSE μ gBarHat gBar k =
      ∫ ω, (∑ m : Fin M, ‖gBarHat ω k m - gBar ω k m‖ ^ 2) /
        (∑ m : Fin M, ‖gBar ω k m‖ ^ 2) ∂μ := by rfl

/-- `effChannelNMSE` is nonnegative. -/
theorem effChannelNMSE_nonneg {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gBarHat gBar : Ω → Fin K → Fin M → ℂ) (k : Fin K) : 0 ≤ effChannelNMSE μ gBarHat gBar k :=
  integral_nonneg fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem effChannelNMSE_self {K M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (gBar : Ω → Fin K → Fin M → ℂ) (k : Fin K) : effChannelNMSE μ gBar gBar k = 0 := by
  simp [effChannelNMSE_def]

/-- Per-antenna averaged NMSE `(1 / N) ∑_{n=1}^N 𝔼[‖gHat_{k,n} - g_{k,n}‖^2 / ‖g_{k,n}‖^2]`. -/
noncomputable def multiChannelNMSE {K N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Hhat H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N,
    ∫ ω, (∑ m : Fin M, ‖Hhat ω k n m - H ω k n m‖ ^ 2) / (∑ m : Fin M, ‖H ω k n m‖ ^ 2) ∂μ
theorem multiChannelNMSE_def {K N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Hhat H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    multiChannelNMSE μ Hhat H k =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        ∫ ω, (∑ m : Fin M, ‖Hhat ω k n m - H ω k n m‖ ^ 2) /
          (∑ m : Fin M, ‖H ω k n m‖ ^ 2) ∂μ := by rfl

/-- `multiChannelNMSE` is nonnegative. -/
theorem multiChannelNMSE_nonneg {K N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Hhat H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    0 ≤ multiChannelNMSE μ Hhat H k :=
  mul_nonneg (by positivity) <| Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem multiChannelNMSE_self {K N M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Fin K → Matrix (Fin N) (Fin M) ℂ) (k : Fin K) : multiChannelNMSE μ H H k = 0 := by
  simp [multiChannelNMSE_def]

/-- ULA azimuth steering vector `a(θ) ∈ ℂ^N` with `n`-th entry `exp(-2π i δ n cos θ)`. -/
noncomputable def ulaResponse (N : ℕ) (δ θ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp (((-2 * Real.pi * δ * ((n : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.I)
theorem ulaResponse_def (N : ℕ) (δ θ : ℝ) :
    ulaResponse N δ θ = fun n : Fin N ↦
      Complex.exp (((-2 * Real.pi * δ * ((n : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.I) := by rfl
@[simp] theorem ulaResponse_apply (N : ℕ) (δ θ : ℝ) (n : Fin N) :
    ulaResponse N δ θ n =
      Complex.exp (((-2 * Real.pi * δ * ((n : ℕ) : ℝ) * Real.cos θ : ℝ) : ℂ) * Complex.I) := by rfl

/-- Initial ULA element has unit phase `1`. -/
theorem ulaResponse_zero {N : ℕ} [NeZero N] (δ θ : ℝ) : ulaResponse N δ θ 0 = 1 := by simp

/-- Every entry of `ulaResponse` has unit modulus. -/
theorem norm_ulaResponse (N : ℕ) (δ θ : ℝ) (n : Fin N) : ‖ulaResponse N δ θ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- UPA steering vector `b(φ, ψ) ∈ ℂ^{Mx * My}` formed by the Kronecker product of azimuth and
elevation steering vectors. -/
noncomputable def upaResponse (Mx My : ℕ) (δ φ ψ : ℝ) : Fin (Mx * My) → ℂ :=
  fun m ↦ ulaResponse Mx δ φ (finProdFinEquiv.symm m).1 *
    Complex.exp (((-2 * Real.pi * δ * (((finProdFinEquiv.symm m).2 : ℕ) : ℝ) *
      Real.sin ψ : ℝ) : ℂ) * Complex.I)
theorem upaResponse_def (Mx My : ℕ) (δ φ ψ : ℝ) :
    upaResponse Mx My δ φ ψ = fun m : Fin (Mx * My) ↦
      ulaResponse Mx δ φ (finProdFinEquiv.symm m).1 *
        Complex.exp (((-2 * Real.pi * δ * (((finProdFinEquiv.symm m).2 : ℕ) : ℝ) *
          Real.sin ψ : ℝ) : ℂ) * Complex.I) := by rfl
@[simp] theorem upaResponse_finProdFinEquiv (Mx My : ℕ) (δ φ ψ : ℝ) (mx : Fin Mx) (my : Fin My) :
    upaResponse Mx My δ φ ψ (finProdFinEquiv (mx, my)) = ulaResponse Mx δ φ mx *
      Complex.exp (((-2 * Real.pi * δ * ((my : ℕ) : ℝ) * Real.sin ψ : ℝ) : ℂ) * Complex.I) := by
  simp [upaResponse_def]

/-- Kronecker-product matrix form of `upaResponse` matching `b(φ, ψ) = a_x(φ) ⊗ a_y(ψ)`. -/
theorem upaResponse_eq_kronecker (Mx My : ℕ) (δ φ ψ : ℝ) (mx : Fin Mx) (my : Fin My) :
    upaResponse Mx My δ φ ψ (finProdFinEquiv (mx, my)) =
      ((Matrix.of fun (i : Fin Mx) (_ : Fin 1) ↦ ulaResponse Mx δ φ i) ⊗ₖ
        (Matrix.of fun (j : Fin My) (_ : Fin 1) ↦
          Complex.exp (((-2 * Real.pi * δ * ((j : ℕ) : ℝ) * Real.sin ψ : ℝ) : ℂ) *
            Complex.I))) (mx, my) (0, 0) := by simp

/-- Every entry of `upaResponse` has unit modulus. -/
theorem norm_upaResponse (Mx My : ℕ) (δ φ ψ : ℝ) (m : Fin (Mx * My)) :
    ‖upaResponse Mx My δ φ ψ m‖ = 1 := by
  rw [upaResponse_def, norm_mul, norm_ulaResponse, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Setting `Mx = M`, `My = 1`, and `ψ = 0` in `upaResponse` recovers `ulaResponse M δ φ`. -/
theorem upaResponse_one_zero_eq_ulaResponse (M : ℕ) (δ φ : ℝ) (m : Fin M) :
    upaResponse M 1 δ φ 0 (finProdFinEquiv (m, 0)) = ulaResponse M δ φ m := by simp

/-- Counterexample to the literal real-exponent ULA/UPA steering formulas in `main.tex:486,
490--493` (`eq:pla_b`), where omitting `i = √(-1)` produces exponentially decaying positive entries
(`e^{-π} < 1` for ULA at `N = 2, δ = 1/2, θ = 0, n = 1` and `e^{-2π} < 1` for UPA at
`Mx = 2, My = 2, δ = 1/2, φ = 0, ψ = π/2`) instead of unit-modulus array responses. -/
theorem steeringResponse_literal_realExp_counterexample :
    let aLit : Fin 2 → ℂ := fun n ↦
      Complex.exp ((-2 * Real.pi * (1 / 2 : ℝ) * ((n : ℕ) : ℝ) * Real.cos 0 : ℝ) : ℂ)
    let bLit : Fin 2 × Fin 2 → ℂ := fun m ↦
      Complex.exp ((-2 * Real.pi * (1 / 2 : ℝ) * ((m.1 : ℕ) : ℝ) * Real.cos 0 : ℝ) : ℂ) *
        Complex.exp
          ((-2 * Real.pi * (1 / 2 : ℝ) * ((m.2 : ℕ) : ℝ) * Real.sin (Real.pi / 2) : ℝ) : ℂ)
    aLit 1 = (Real.exp (-Real.pi) : ℂ) ∧ ‖aLit 1‖ < 1 ∧ ‖aLit 1‖ ≠ 1 ∧
      bLit (1, 1) = (Real.exp (-2 * Real.pi) : ℂ) ∧ ‖bLit (1, 1)‖ < 1 ∧ ‖bLit (1, 1)‖ ≠ 1 := by
  intro aLit bLit
  have ha1 : aLit 1 = (Real.exp (-Real.pi) : ℂ) := by
    simp only [aLit, Fin.val_one, Nat.cast_one, Real.cos_zero, mul_one]
    rw [show (-2 * Real.pi * (1 / 2 : ℝ) : ℝ) = -Real.pi by ring, ← Complex.ofReal_exp]
  have hb11 : bLit (1, 1) = (Real.exp (-2 * Real.pi) : ℂ) := by
    simp only [bLit, Fin.val_one, Nat.cast_one, Real.cos_zero, Real.sin_pi_div_two, mul_one]
    rw [show (-2 * Real.pi * (1 / 2 : ℝ) : ℝ) = -Real.pi by ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add, show -Real.pi + -Real.pi = -2 * Real.pi by ring]
  have hna : ‖aLit 1‖ < 1 := by
    rw [ha1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hnb : ‖bLit (1, 1)‖ < 1 := by
    rw [hb11, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  exact ⟨ha1, hna, hna.ne, hb11, hnb, hnb.ne⟩

/-- Discrete physical Ricean multipath channel matrix `H_k`. -/
noncomputable def discretePhysicalChannel {N Mx My U : ℕ}
    (κ β δ dLoS θLoS φLoS ψLoS : ℝ)
    (dPath θPath φPath ψPath : Fin U → ℝ) (αPath : Fin U → ℂ) : Matrix (Fin N) (Fin (Mx * My)) ℂ :=
  (((Real.sqrt (κ / (1 + κ)) * dLoS ^ (-β / 2) : ℝ) : ℂ) •
      Matrix.of fun n m ↦ ulaResponse N δ θLoS n * star (upaResponse Mx My δ φLoS ψLoS m)) +
    (((Real.sqrt (1 / (1 + κ)) : ℝ) : ℂ) •
      ∑ u : Fin U, (((dPath u ^ (-β / 2) : ℝ) : ℂ) * αPath u) •
        Matrix.of fun n m ↦
          ulaResponse N δ (θPath u) n * star (upaResponse Mx My δ (φPath u) (ψPath u) m))
theorem discretePhysicalChannel_def {N Mx My U : ℕ}
    (κ β δ dLoS θLoS φLoS ψLoS : ℝ)
    (dPath θPath φPath ψPath : Fin U → ℝ) (αPath : Fin U → ℂ) :
    discretePhysicalChannel κ β δ dLoS θLoS φLoS ψLoS dPath θPath φPath ψPath αPath =
      (((Real.sqrt (κ / (1 + κ)) * dLoS ^ (-β / 2) : ℝ) : ℂ) •
          Matrix.of fun n m ↦ ulaResponse N δ θLoS n * star (upaResponse Mx My δ φLoS ψLoS m)) +
        (((Real.sqrt (1 / (1 + κ)) : ℝ) : ℂ) •
          ∑ u : Fin U, (((dPath u ^ (-β / 2) : ℝ) : ℂ) * αPath u) •
            Matrix.of fun n m ↦ ulaResponse N δ (θPath u) n *
              star (upaResponse Mx My δ (φPath u) (ψPath u) m)) := by rfl

/-- In the NLoS regime (`κ = 0`) with uncorrelated unit-variance path gains `α_{k,u}`, the spatial
covariance of `vecColMajor (discretePhysicalChannel 0 ...)` equals the sum of path-wise rank-one
steering outer products. -/
theorem integral_discretePhysicalChannel_nlos_cov {N Mx My U : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (β δ dLoS θLoS φLoS ψLoS : ℝ)
    (dPath θPath φPath ψPath : Fin U → ℝ) (αPath : Ω → Fin U → ℂ)
    (hα_int : ∀ u v : Fin U, Integrable (fun ω ↦ αPath ω u * star (αPath ω v)) μ)
    (hα_cov : ∀ u v : Fin U, ∫ ω, αPath ω u * star (αPath ω v) ∂μ = if u = v then 1 else 0)
    (p q : Fin (Mx * My) × Fin N) :
    (∫ ω, vecColMajor (discretePhysicalChannel (0 : ℝ) β δ dLoS θLoS φLoS ψLoS
          dPath θPath φPath ψPath (αPath ω)) p *
        star (vecColMajor (discretePhysicalChannel (0 : ℝ) β δ dLoS θLoS φLoS ψLoS
          dPath θPath φPath ψPath (αPath ω)) q) ∂μ) =
      ∑ u : Fin U, (((dPath u ^ (-β / 2)) ^ 2 : ℝ) : ℂ) *
        (ulaResponse N δ (θPath u) p.2 * star (upaResponse Mx My δ (φPath u) (ψPath u) p.1)) *
        star (ulaResponse N δ (θPath u) q.2 *
          star (upaResponse Mx My δ (φPath u) (ψPath u) q.1)) := by
  let g : Fin U → Fin (Mx * My) × Fin N → ℂ := fun u r ↦
    ulaResponse N δ (θPath u) r.2 * star (upaResponse Mx My δ (φPath u) (ψPath u) r.1)
  have hvec : ∀ (H : Matrix (Fin N) (Fin (Mx * My)) ℂ) (r : Fin (Mx * My) × Fin N),
      vecColMajor H r = H r.2 r.1 := fun _ _ ↦ rfl
  have hpoint : ∀ ω,
      vecColMajor (discretePhysicalChannel (0 : ℝ) β δ dLoS θLoS φLoS ψLoS
          dPath θPath φPath ψPath (αPath ω)) p *
        star (vecColMajor (discretePhysicalChannel (0 : ℝ) β δ dLoS θLoS φLoS ψLoS
          dPath θPath φPath ψPath (αPath ω)) q) =
      ∑ u : Fin U, ∑ v : Fin U,
        ((((dPath u ^ (-β / 2) : ℝ) : ℂ) * g u p) *
          star (((dPath v ^ (-β / 2) : ℝ) : ℂ) * g v q)) * (αPath ω u * star (αPath ω v)) := by
    intro ω; rw [hvec, hvec, discretePhysicalChannel_def]
    simp only [Real.sqrt_zero, zero_mul, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
      div_one, Real.sqrt_one, Complex.ofReal_one, one_smul, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [g, star_mul']; ring
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun u _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦ (hα_int u v).const_mul _]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun v _ ↦ (hα_int u v).const_mul _, Finset.sum_eq_single u]
  · rw [integral_const_mul, hα_cov u u, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    simp only [g, star_mul', RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
  · intro v _ hvu
    rw [integral_const_mul, hα_cov u v, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hvu, mul_zero]
  · intro hu; exact absurd (Finset.mem_univ u) hu

end NMSEAndPhysicalChannel

end Papers.arxiv_2106_07952
