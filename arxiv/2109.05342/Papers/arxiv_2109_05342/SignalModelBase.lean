module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.PosDef

/-!
# Stochastic Array Signal Model and Covariance Matrices

Foundational definitions and covariance identities from Kono, Yukawa, and Piotrowski, *Relaxed
Zero-Forcing Beamformer under Temporally-Correlated Interference* (`arXiv:2109.05342v1`), Section 2
and Section 3 (eqs. (4) and (6b)).

## Main declarations

- **Channel Matrices and Constraint Sets**: `interferenceMatrix`, `channelMatrix`,
  `augChannelMatrix`, `DistortionlessSet`, `interferenceBall`, `interferenceLeakageSq`,
  `interferenceLeakageSq_eq_norm_sq`, `interferenceLeakageSq_eq_quadForm`.
- **Stochastic Signal Model and Covariance Matrices**: `CorrelatedSignalModel`,
  `CorrelatedSignalModel.HasNonzeroCorr`, `receivedSignal`, `sourceCovMatrix`,
  `signalCovMatrix`, `integral_receivedSignal_mul_star_eq_signalCovMatrix`,
  `signalCovMatrix_posDef`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 2, eq. (1) and Assumption 1: `CorrelatedSignalModel`,
  `CorrelatedSignalModel.HasNonzeroCorr`, `receivedSignal`.
- Section 3, eqs. (4) and (6b): `DistortionlessSet`, `interferenceBall`, `interferenceLeakageSq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2109_05342

/-! ### 1. Channel Matrices and Beamforming Constraint Sets -/

section ChannelMatrices

variable {𝕜 : Type*} {N J : ℕ}

/-- Interference channel matrix whose `j`-th column is the interference channel vector `hI j`. -/
@[expose]
def interferenceMatrix (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) : Matrix (Fin N) (Fin J) 𝕜 :=
  Matrix.of fun i j => hI j i

/-- Entrywise characterization of `interferenceMatrix`. -/
@[simp, grind =]
theorem interferenceMatrix_apply (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) (i : Fin N) (j : Fin J) :
    interferenceMatrix hI i j = hI j i :=
  rfl

/-- Combined channel matrix with column `0` given by `h₀` and column `j + 1` given by `hI j`. -/
@[expose]
def channelMatrix (h₀ : EuclideanSpace 𝕜 (Fin N)) (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) :
    Matrix (Fin N) (Fin (J + 1)) 𝕜 :=
  Matrix.of fun i => Fin.cases (h₀ i) (fun j => hI j i)

/-- Column `0` of `channelMatrix` is the desired-signal channel vector `h₀`. -/
@[simp, grind =]
theorem channelMatrix_zero (h₀ : EuclideanSpace 𝕜 (Fin N))
    (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) (i : Fin N) :
    channelMatrix h₀ hI i 0 = h₀ i :=
  rfl

/-- Column `j.succ` of `channelMatrix` is the `j`-th interference channel vector `hI j`. -/
@[simp, grind =]
theorem channelMatrix_succ (h₀ : EuclideanSpace 𝕜 (Fin N))
    (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) (i : Fin N) (j : Fin J) :
    channelMatrix h₀ hI i j.succ = hI j i :=
  rfl

/-- Combined channel matrix built from `h₀` and an arbitrary interference matrix `H_I`. -/
@[expose]
def augChannelMatrix (h₀ : EuclideanSpace 𝕜 (Fin N)) (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    Matrix (Fin N) (Fin (J + 1)) 𝕜 :=
  Matrix.of fun i => Fin.cases (h₀ i) (fun j => H_I i j)

/-- Column `0` of `augChannelMatrix` is `h₀`. -/
@[simp, grind =]
theorem augChannelMatrix_zero (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (i : Fin N) :
    augChannelMatrix h₀ H_I i 0 = h₀ i :=
  rfl

/-- Column `j.succ` of `augChannelMatrix` is column `j` of `H_I`. -/
@[simp, grind =]
theorem augChannelMatrix_succ (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (i : Fin N) (j : Fin J) :
    augChannelMatrix h₀ H_I i j.succ = H_I i j :=
  rfl

/-- `augChannelMatrix` agrees with `channelMatrix` when `H_I = interferenceMatrix hI`. -/
@[simp]
theorem augChannelMatrix_interferenceMatrix (h₀ : EuclideanSpace 𝕜 (Fin N))
    (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) :
    augChannelMatrix h₀ (interferenceMatrix hI) = channelMatrix h₀ hI :=
  rfl

variable [RCLike 𝕜]

/-- Distortionless response constraint set `{w | ⟪w, h₀⟫_𝕜 = 1}` for desired channel `h₀`. -/
@[expose]
def DistortionlessSet (h₀ : EuclideanSpace 𝕜 (Fin N)) : Set (EuclideanSpace 𝕜 (Fin N)) :=
  {w | ⟪w, h₀⟫_𝕜 = 1}

/-- Definitional unfolding of `DistortionlessSet`. -/
theorem DistortionlessSet_def (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    DistortionlessSet h₀ = {w | ⟪w, h₀⟫_𝕜 = 1} :=
  rfl

/-- Membership characterization for `DistortionlessSet`. -/
@[simp, grind =]
theorem mem_distortionlessSet_iff (h₀ w : EuclideanSpace 𝕜 (Fin N)) :
    w ∈ DistortionlessSet h₀ ↔ ⟪w, h₀⟫_𝕜 = 1 :=
  Iff.rfl

/-- The distortionless constraint set is convex over `ℝ`. -/
theorem convex_distortionlessSet (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    Convex ℝ (DistortionlessSet h₀) := by
  intro u hu v hv a b _ _ hab
  rw [mem_distortionlessSet_iff] at hu hv ⊢
  rw [inner_add_left, ← algebraMap_smul 𝕜 a u, ← algebraMap_smul 𝕜 b v,
    inner_smul_left, inner_smul_left, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal,
    RCLike.conj_ofReal, hu, hv, mul_one, mul_one]
  exact_mod_cast hab

/-- Any unit-norm channel vector `h₀` belongs to its own distortionless constraint set. -/
theorem self_mem_distortionlessSet {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : ‖h₀‖ = 1) :
    h₀ ∈ DistortionlessSet h₀ := by
  rw [mem_distortionlessSet_iff, inner_self_eq_norm_sq_to_K, hh₀]
  simp

/-- Closed Euclidean squared-norm ball of radius `ε` in `EuclideanSpace 𝕜 (Fin J)`. -/
@[expose]
def interferenceBall (J : ℕ) (ε : ℝ) : Set (EuclideanSpace 𝕜 (Fin J)) :=
  {s | ‖s‖ ^ 2 ≤ ε}

/-- Definitional unfolding of `interferenceBall`. -/
theorem interferenceBall_def (J : ℕ) (ε : ℝ) :
    interferenceBall (𝕜 := 𝕜) J ε = {s | ‖s‖ ^ 2 ≤ ε} :=
  rfl

/-- Membership characterization for `interferenceBall`. -/
@[simp, grind =]
theorem mem_interferenceBall_iff (J : ℕ) (ε : ℝ) (s : EuclideanSpace 𝕜 (Fin J)) :
    s ∈ interferenceBall (𝕜 := 𝕜) J ε ↔ ‖s‖ ^ 2 ≤ ε :=
  Iff.rfl

/-- Total interference leakage power `∑ j, ‖⟪w, hI j⟫_𝕜‖ ^ 2` for beamformer `w`. -/
@[expose]
def interferenceLeakageSq (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  ∑ j : Fin J, ‖⟪w, hI j⟫_𝕜‖ ^ 2

/-- Definitional unfolding of `interferenceLeakageSq`. -/
theorem interferenceLeakageSq_def (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) :
    interferenceLeakageSq hI w = ∑ j : Fin J, ‖⟪w, hI j⟫_𝕜‖ ^ 2 :=
  rfl

/-- Interference leakage power is always nonnegative. -/
theorem interferenceLeakageSq_nonneg (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) :
    0 ≤ interferenceLeakageSq hI w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Identity `star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜)` for `RCLike`. -/
lemma star_mul_self_eq_ofReal_norm_sq (z : 𝕜) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← starRingEnd_apply, RCLike.conj_mul]
  push_cast
  rfl

private lemma inner_eq_sum_star_mul {M : ℕ} (u v : EuclideanSpace 𝕜 (Fin M)) :
    ⟪u, v⟫_𝕜 = ∑ i : Fin M, star (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Double-sum formula for `⟪u, A.toEuclideanLin v⟫_𝕜`. -/
lemma inner_toEuclideanLin_eq_sum {M K : ℕ}
    (A : Matrix (Fin M) (Fin K) 𝕜) (u : EuclideanSpace 𝕜 (Fin M))
    (v : EuclideanSpace 𝕜 (Fin K)) :
    ⟪u, A.toEuclideanLin v⟫_𝕜 = ∑ i : Fin M, ∑ j : Fin K, star (u i) * A i j * v j := by
  rw [inner_eq_sum_star_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (mul_assoc _ _ _).symm

/-- Dot-product formula for `⟪u, A.toEuclideanLin v⟫_𝕜`. -/
lemma inner_toEuclideanLin_eq_dotProduct {M K : ℕ}
    (A : Matrix (Fin M) (Fin K) 𝕜) (u : EuclideanSpace 𝕜 (Fin M))
    (v : EuclideanSpace 𝕜 (Fin K)) :
    ⟪u, A.toEuclideanLin v⟫_𝕜 = star u.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact mul_assoc _ _ _

private lemma sum_rankOne_quad (c : Fin J → 𝕜) (u v : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * (∑ j : Fin J, c j * u j i * star (v j i')) * w i' =
      ∑ j : Fin J, c j * ⟪w, u j⟫_𝕜 * ⟪v j, w⟫_𝕜 := by
  simp only [inner_eq_sum_star_mul]
  have hL : (∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * (∑ j : Fin J, c j * u j i * star (v j i')) * w i') =
      ∑ i' : Fin N, ∑ i : Fin N, ∑ j : Fin J,
        star (w i) * (c j * u j i * star (v j i')) * w i' := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  calc
    ∑ i : Fin N, ∑ i' : Fin N,
        star (w i) * (∑ j : Fin J, c j * u j i * star (v j i')) * w i'
      = ∑ i' : Fin N, ∑ i : Fin N, ∑ j : Fin J,
          star (w i) * (c j * u j i * star (v j i')) * w i' := hL
    _ = ∑ i' : Fin N, ∑ j : Fin J, ∑ i : Fin N,
          star (w i) * (c j * u j i * star (v j i')) * w i' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j : Fin J, ∑ i' : Fin N, ∑ i : Fin N,
          star (w i) * (c j * u j i * star (v j i')) * w i' := Finset.sum_comm
    _ = ∑ j : Fin J, c j * (∑ i : Fin N, star (w i) * u j i) *
          (∑ i : Fin N, star (v j i) * w i) := by
        refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- Quadratic form of `H_I * H_Iᴴ` equals the squared norm of `H_Iᴴ *ᵥ w.ofLp`. -/
lemma inner_conjTranspose_mul_self_toEuclideanLin (H_I : Matrix (Fin N) (Fin J) 𝕜)
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ⟪w, (H_I * H_Iᴴ).toEuclideanLin w⟫_𝕜 =
      ((‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_toEuclideanLin_eq_sum, PiLp.norm_sq_eq_of_L2, RCLike.ofReal_sum]
  let col : Fin J → EuclideanSpace 𝕜 (Fin N) := fun j => WithLp.toLp 2 (H_I.col j)
  have hrew : ∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * (H_I * H_Iᴴ) i i' * w i' =
      ∑ i : Fin N, ∑ i' : Fin N,
        star (w i) * (∑ j : Fin J, (1 : 𝕜) * col j i * star (col j i')) * w i' := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply, one_mul, col]
  rw [hrew, sum_rankOne_quad]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ⟪col j, w⟫_𝕜 = (H_Iᴴ *ᵥ w.ofLp) j := by
    rw [inner_eq_sum_star_mul]
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, col]
  have h2 : ⟪w, col j⟫_𝕜 = star ((H_Iᴴ *ᵥ w.ofLp) j) := by
    rw [← inner_conj_symm, h1, starRingEnd_apply]
  rw [one_mul, h1, h2, star_mul_self_eq_ofReal_norm_sq]

/-- Interference leakage power equals `‖WithLp.toLp 2 ((interferenceMatrix hI)ᴴ *ᵥ w.ofLp)‖ ^ 2`.
-/
theorem interferenceLeakageSq_eq_norm_sq (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) :
    interferenceLeakageSq hI w =
      ‖WithLp.toLp 2 ((interferenceMatrix hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 := by
  rw [interferenceLeakageSq_def, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : ((WithLp.toLp 2 ((interferenceMatrix hI)ᴴ *ᵥ w.ofLp)) j) = ⟪hI j, w⟫_𝕜 := by
    rw [inner_eq_sum_star_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, interferenceMatrix_apply]
  rw [hcoord, ← inner_conj_symm w (hI j), RCLike.norm_conj]

/-- Interference leakage power equals the quadratic form of `H_I * H_Iᴴ`. -/
theorem interferenceLeakageSq_eq_quadForm (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) :
    interferenceLeakageSq hI w =
      RCLike.re ⟪w, ((interferenceMatrix hI) * (interferenceMatrix hI)ᴴ).toEuclideanLin w⟫_𝕜 := by
  rw [interferenceLeakageSq_eq_norm_sq, inner_conjTranspose_mul_self_toEuclideanLin,
    RCLike.ofReal_re]

/-- Membership of the dual-domain interference vector in `interferenceBall J ε` is equivalent to
`interferenceLeakageSq hI w ≤ ε`. -/
theorem mem_interferenceBall_mulVec_iff (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (w : EuclideanSpace 𝕜 (Fin N)) (ε : ℝ) :
    WithLp.toLp 2 ((interferenceMatrix hI)ᴴ *ᵥ w.ofLp) ∈ interferenceBall (𝕜 := 𝕜) J ε ↔
      interferenceLeakageSq hI w ≤ ε := by
  rw [mem_interferenceBall_iff, interferenceLeakageSq_eq_norm_sq]

end ChannelMatrices

/-! ### 2. Stochastic Signal Model and Covariance Matrices -/

section SignalModel

/-- Stochastic narrowband array signal model with desired source `s₀`, `J` temporally-correlated
interfering sources `sI`, additive white sensor noise `noise`, and unit-norm steering vectors. -/
structure CorrelatedSignalModel (𝕜 : Type*) [RCLike 𝕜] (Ω : Type*) [MeasureSpace Ω]
    (N J : ℕ) where
  /-- Desired-signal channel vector. -/
  h₀ : EuclideanSpace 𝕜 (Fin N)
  /-- Unit-norm normalization of `h₀`. -/
  h₀_norm : ‖h₀‖ = 1
  /-- Interference channel vectors. -/
  hI : Fin J → EuclideanSpace 𝕜 (Fin N)
  /-- Unit-norm normalization of each interference channel vector. -/
  hI_norm : ∀ j, ‖hI j‖ = 1
  /-- Desired source signal process. -/
  s₀ : ℕ → Ω → 𝕜
  /-- Interfering source signal processes. -/
  sI : Fin J → ℕ → Ω → 𝕜
  /-- Additive spatial noise process. -/
  noise : ℕ → Ω → EuclideanSpace 𝕜 (Fin N)
  /-- Desired-signal power `σ₀² > 0`. -/
  σ₀Sq : ℝ
  /-- Positivity of desired-signal power. -/
  σ₀Sq_pos : 0 < σ₀Sq
  /-- Noise variance per sensor `σₙ² > 0`. -/
  σnSq : ℝ
  /-- Positivity of noise variance. -/
  σnSq_pos : 0 < σnSq
  /-- Temporal cross-correlations `c_j = E[s₀*(k) s_j(k)]`. -/
  c : Fin J → 𝕜
  /-- Interference cross-correlation matrix `cI l j = E[s_l*(k) s_j(k)]`. -/
  cI : Matrix (Fin J) (Fin J) 𝕜
  /-- Square-integrability of the desired signal. -/
  s₀_memLp : ∀ k, MemLp (s₀ k) 2 ℙ
  /-- Square-integrability of the interfering signals. -/
  sI_memLp : ∀ j k, MemLp (sI j k) 2 ℙ
  /-- Square-integrability of the sensor noise. -/
  noise_memLp : ∀ k, MemLp (noise k) 2 ℙ
  /-- Zero-mean condition on the desired signal. -/
  s₀_mean : ∀ k, ∫ ω, s₀ k ω ∂ℙ = 0
  /-- Zero-mean condition on the interfering signals. -/
  sI_mean : ∀ j k, ∫ ω, sI j k ω ∂ℙ = 0
  /-- Zero-mean condition on the sensor noise. -/
  noise_mean : ∀ k, ∫ ω, noise k ω ∂ℙ = 0
  /-- Stationarity of desired-signal second moment. -/
  s₀_secondMoment : ∀ k, ∫ ω, star (s₀ k ω) * s₀ k ω ∂ℙ = (σ₀Sq : 𝕜)
  /-- Stationarity of desired-interference cross-correlations. -/
  s₀_sI_corr : ∀ j k, ∫ ω, star (s₀ k ω) * sI j k ω ∂ℙ = c j
  /-- Stationarity of interference cross-correlation matrix. -/
  sI_corr : ∀ l j k, ∫ ω, star (sI l k ω) * sI j k ω ∂ℙ = cI l j
  /-- Uncorrelatedness of desired signal and sensor noise. -/
  s₀_noise_uncorr : ∀ k i, ∫ ω, star (s₀ k ω) * noise k ω i ∂ℙ = 0
  /-- Uncorrelatedness of interfering signals and sensor noise. -/
  sI_noise_uncorr : ∀ j k i, ∫ ω, star (sI j k ω) * noise k ω i ∂ℙ = 0
  /-- Spatial whiteness of sensor noise. -/
  noise_cov : ∀ k i i',
    ∫ ω, noise k ω i * star (noise k ω i') ∂ℙ = if i = i' then (σnSq : 𝕜) else 0

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasureSpace Ω] {N J : ℕ}

/-- Standing assumption that every interfering source has nonzero temporal correlation with the
desired source. -/
@[expose]
def CorrelatedSignalModel.HasNonzeroCorr (m : CorrelatedSignalModel 𝕜 Ω N J) : Prop :=
  ∀ j, m.c j ≠ 0

/-- Definitional unfolding of `CorrelatedSignalModel.HasNonzeroCorr`. -/
theorem CorrelatedSignalModel.hasNonzeroCorr_def (m : CorrelatedSignalModel 𝕜 Ω N J) :
    m.HasNonzeroCorr ↔ ∀ j, m.c j ≠ 0 := by rfl

/-- Characterization of `CorrelatedSignalModel.HasNonzeroCorr`. -/
@[simp, grind =]
theorem CorrelatedSignalModel.hasNonzeroCorr_iff (m : CorrelatedSignalModel 𝕜 Ω N J) :
    m.HasNonzeroCorr ↔ ∀ j, m.c j ≠ 0 := by rfl

/-- Received sensor array snapshot `y(k) = s₀(k) h₀ + ∑ j, s_j(k) h_j + n(k)` at time `k`. -/
@[expose]
def receivedSignal (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (ω : Ω) :
    EuclideanSpace 𝕜 (Fin N) :=
  m.s₀ k ω • m.h₀ + ∑ j, m.sI j k ω • m.hI j + m.noise k ω

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (ω : Ω) :
    receivedSignal m k ω = m.s₀ k ω • m.h₀ + ∑ j, m.sI j k ω • m.hI j + m.noise k ω :=
  rfl

/-- Entrywise formula for `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (ω : Ω) (i : Fin N) :
    receivedSignal m k ω i =
      m.s₀ k ω * m.h₀ i + ∑ j, m.sI j k ω * m.hI j i + m.noise k ω i := by
  simp [receivedSignal_def, Finset.sum_apply, mul_comm]

/-- Joint `(J + 1) × (J + 1)` source covariance matrix `E[s(k) s(k)ᴴ]`, where
`c_j = E[s₀*(k) s_j(k)]` and `C_I l j = E[s_l*(k) s_j(k)]`. -/
@[expose]
def sourceCovMatrix (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) 𝕜 :=
  Matrix.of fun a b =>
    Fin.cases
      (Fin.cases (σ₀Sq : 𝕜) (fun j => star (c j)) b)
      (fun l => Fin.cases (c l) (fun j => C_I j l) b)
      a

/-- Definitional equation for `sourceCovMatrix`. -/
theorem sourceCovMatrix_def (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜) :
    sourceCovMatrix σ₀Sq c C_I =
      Matrix.of fun a b =>
        Fin.cases
          (Fin.cases (σ₀Sq : 𝕜) (fun j => star (c j)) b)
          (fun l => Fin.cases (c l) (fun j => C_I j l) b)
          a :=
  rfl

@[simp]
theorem sourceCovMatrix_zero_zero (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜) :
    sourceCovMatrix σ₀Sq c C_I 0 0 = (σ₀Sq : 𝕜) :=
  rfl

@[simp]
theorem sourceCovMatrix_zero_succ (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜)
    (j : Fin J) :
    sourceCovMatrix σ₀Sq c C_I 0 j.succ = star (c j) :=
  rfl

@[simp]
theorem sourceCovMatrix_succ_zero (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜)
    (l : Fin J) :
    sourceCovMatrix σ₀Sq c C_I l.succ 0 = c l :=
  rfl

@[simp]
theorem sourceCovMatrix_succ_succ (σ₀Sq : ℝ) (c : Fin J → 𝕜) (C_I : Matrix (Fin J) (Fin J) 𝕜)
    (l j : Fin J) :
    sourceCovMatrix σ₀Sq c C_I l.succ j.succ = C_I j l :=
  rfl

/-- Received signal covariance matrix `R = σₙ² I + H S Hᴴ`. -/
@[expose]
def signalCovMatrix (m : CorrelatedSignalModel 𝕜 Ω N J) : Matrix (Fin N) (Fin N) 𝕜 :=
  (m.σnSq : 𝕜) • 1 +
    channelMatrix m.h₀ m.hI * sourceCovMatrix m.σ₀Sq m.c m.cI * (channelMatrix m.h₀ m.hI)ᴴ

/-- Definitional unfolding of `signalCovMatrix`. -/
theorem signalCovMatrix_def (m : CorrelatedSignalModel 𝕜 Ω N J) :
    signalCovMatrix m =
      (m.σnSq : 𝕜) • 1 +
        channelMatrix m.h₀ m.hI * sourceCovMatrix m.σ₀Sq m.c m.cI * (channelMatrix m.h₀ m.hI)ᴴ :=
  rfl

private lemma integral_add_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Ω → E} (hf : Integrable f ℙ) (hg : Integrable g ℙ) :
    ∫ ω, f ω + g ω ∂ℙ = ∫ ω, f ω ∂ℙ + ∫ ω, g ω ∂ℙ :=
  integral_add hf hg

private lemma integral_finsetSum_fn {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  simpa only [← Finset.sum_apply] using integral_finsetSum s hf

private lemma memLp_smul_const {f : Ω → 𝕜} (hf : MemLp f 2 ℙ)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    MemLp (fun ω => f ω • v) 2 ℙ := by
  have hfn : (fun ω => f ω • v) =
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v) ∘ f := rfl
  rw [hfn]
  exact ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v).comp_memLp' hf

private lemma noiseCoord_memLp (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (i : Fin N) :
    MemLp (fun ω => m.noise k ω i) 2 ℙ := by
  have hfn : (fun ω => m.noise k ω i) =
      (innerSL 𝕜 (EuclideanSpace.single i (1 : 𝕜))) ∘ (m.noise k) := by
    ext ω; simp [EuclideanSpace.inner_single_left]
  rw [hfn]
  exact (innerSL 𝕜 (EuclideanSpace.single i (1 : 𝕜))).comp_memLp' (m.noise_memLp k)

private lemma receivedSignal_memLp (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) :
    MemLp (receivedSignal m k) 2 ℙ := by
  have h1 : MemLp (fun ω => m.s₀ k ω • m.h₀) 2 ℙ := memLp_smul_const (m.s₀_memLp k) m.h₀
  have h2 : MemLp (fun ω => ∑ j : Fin J, m.sI j k ω • m.hI j) 2 ℙ := by
    simpa only [Finset.sum_fn] using
      memLp_finsetSum Finset.univ fun j _ => memLp_smul_const (m.sI_memLp j k) (m.hI j)
  exact (h1.add h2).add (m.noise_memLp k)

private lemma integral_mul_star_eq_conj {f g : Ω → 𝕜} :
    ∫ ω, f ω * star (g ω) ∂ℙ = star (∫ ω, star (f ω) * g ω ∂ℙ) := by
  have hconj : (fun ω => f ω * star (g ω)) =
      fun ω => (starRingEnd 𝕜) (star (f ω) * g ω) := by
    ext ω; simp [mul_comm]
  rw [hconj, integral_conj]
  rfl

private lemma integral_mul_star_add_sum_left {a₀ an g : Ω → 𝕜} {aI : Fin J → Ω → 𝕜}
    (ha₀ : MemLp a₀ 2 ℙ) (haI : ∀ j, MemLp (aI j) 2 ℙ) (han : MemLp an 2 ℙ)
    (hg : MemLp g 2 ℙ) :
    ∫ ω, (a₀ ω + ∑ j, aI j ω + an ω) * star (g ω) ∂ℙ =
      (∫ ω, a₀ ω * star (g ω) ∂ℙ) + (∑ j, ∫ ω, aI j ω * star (g ω) ∂ℙ) +
        (∫ ω, an ω * star (g ω) ∂ℙ) := by
  have hint : ∀ f : Ω → 𝕜, MemLp f 2 ℙ → Integrable (fun ω => f ω * star (g ω)) ℙ :=
    fun _ hf => hf.integrable_mul hg.star
  have hsumInt : Integrable (fun ω => ∑ j, aI j ω * star (g ω)) ℙ :=
    integrable_finsetSum _ fun j _ => hint _ (haI j)
  have hadd1 : Integrable (fun ω => a₀ ω * star (g ω) + ∑ j, aI j ω * star (g ω)) ℙ :=
    (hint _ ha₀).add hsumInt
  have hexp : (fun ω => (a₀ ω + ∑ j, aI j ω + an ω) * star (g ω)) =
      fun ω => (a₀ ω * star (g ω) + ∑ j, aI j ω * star (g ω)) + an ω * star (g ω) := by
    ext ω; simp only [add_mul, Finset.sum_mul]
  rw [hexp, integral_add hadd1 (hint _ han), integral_add (hint _ ha₀) hsumInt,
    integral_finsetSum_fn Finset.univ (fun j ω => aI j ω * star (g ω)) fun j _ => hint _ (haI j)]

private lemma integral_mul_star_add_sum_right {f b₀ bn : Ω → 𝕜} {bI : Fin J → Ω → 𝕜}
    (hf : MemLp f 2 ℙ) (hb₀ : MemLp b₀ 2 ℙ) (hbI : ∀ j, MemLp (bI j) 2 ℙ)
    (hbn : MemLp bn 2 ℙ) :
    ∫ ω, f ω * star (b₀ ω + ∑ j, bI j ω + bn ω) ∂ℙ =
      (∫ ω, f ω * star (b₀ ω) ∂ℙ) + (∑ j, ∫ ω, f ω * star (bI j ω) ∂ℙ) +
        (∫ ω, f ω * star (bn ω) ∂ℙ) := by
  have hcomm : (fun ω => star (f ω) * (b₀ ω + ∑ j, bI j ω + bn ω)) =
      fun ω => (b₀ ω + ∑ j, bI j ω + bn ω) * star (f ω) :=
    funext fun ω => mul_comm _ _
  have hterm : ∀ g : Ω → 𝕜,
      star (∫ ω, g ω * star (f ω) ∂ℙ) = ∫ ω, f ω * star (g ω) ∂ℙ := fun g => by
    rw [integral_mul_star_eq_conj (f := f) (g := g)]
    exact congrArg star (integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _))
  rw [integral_mul_star_eq_conj, hcomm, integral_mul_star_add_sum_left hb₀ hbI hbn hf]
  simp only [star_add, star_sum, hterm]

/-- Entrywise formula for `signalCovMatrix m`. -/
lemma signalCovMatrix_entry_eq (m : CorrelatedSignalModel 𝕜 Ω N J) (i i' : Fin N) :
    signalCovMatrix m i i' =
      (if i = i' then (m.σnSq : 𝕜) else 0) +
        ((m.σ₀Sq : 𝕜) * m.h₀ i * star (m.h₀ i') +
          ∑ j, star (m.c j) * m.h₀ i * star (m.hI j i')) +
        ((∑ l, m.c l * m.hI l i * star (m.h₀ i')) +
          ∑ l, ∑ j, m.cI j l * m.hI l i * star (m.hI j i')) := by
  rw [signalCovMatrix_def]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, channelMatrix_zero, channelMatrix_succ, sourceCovMatrix_zero_zero,
    sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero, sourceCovMatrix_succ_succ]
  rw [add_mul, Finset.sum_mul]
  have hrow :
      (∑ x : Fin J, (m.h₀ i * star (m.c x) + ∑ i_1 : Fin J, m.hI i_1 i * m.cI x i_1) *
        star (m.hI x i')) =
      (∑ j : Fin J, star (m.c j) * m.h₀ i * star (m.hI j i')) +
        ∑ l : Fin J, ∑ j : Fin J, m.cI j l * m.hI l i * star (m.hI j i') := by
    have hpt : ∀ x : Fin J,
        (m.h₀ i * star (m.c x) + ∑ i_1 : Fin J, m.hI i_1 i * m.cI x i_1) * star (m.hI x i') =
        star (m.c x) * m.h₀ i * star (m.hI x i') +
          ∑ i_1 : Fin J, m.cI x i_1 * m.hI i_1 i * star (m.hI x i') := fun x => by
      rw [add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
  rw [hrow]
  have hl : (∑ x : Fin J, (m.hI x i * m.c x) * star (m.h₀ i')) =
      ∑ l : Fin J, m.c l * m.hI l i * star (m.h₀ i') :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hl]
  ring

/-- Entry `(i, i')` of the outer-product expectation `E[y(k) y(k)ᴴ]` equals `signalCovMatrix m`. -/
theorem integral_receivedSignal_mul_star_eq_signalCovMatrix
    (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (i i' : Fin N) :
    ∫ ω, receivedSignal m k ω i * star (receivedSignal m k ω i') ∂ℙ =
      signalCovMatrix m i i' := by
  let a₀ : Ω → 𝕜 := fun ω => m.s₀ k ω * m.h₀ i
  let aI : Fin J → Ω → 𝕜 := fun j ω => m.sI j k ω * m.hI j i
  let an : Ω → 𝕜 := fun ω => m.noise k ω i
  let b₀ : Ω → 𝕜 := fun ω => m.s₀ k ω * m.h₀ i'
  let bI : Fin J → Ω → 𝕜 := fun j ω => m.sI j k ω * m.hI j i'
  let bn : Ω → 𝕜 := fun ω => m.noise k ω i'
  have ha₀ : MemLp a₀ 2 ℙ := (m.s₀_memLp k).mul_const _
  have haI : ∀ j, MemLp (aI j) 2 ℙ := fun j => (m.sI_memLp j k).mul_const _
  have han : MemLp an 2 ℙ := noiseCoord_memLp m k i
  have hb₀ : MemLp b₀ 2 ℙ := (m.s₀_memLp k).mul_const _
  have hbI : ∀ j, MemLp (bI j) 2 ℙ := fun j => (m.sI_memLp j k).mul_const _
  have hbn : MemLp bn 2 ℙ := noiseCoord_memLp m k i'
  have hbSum : MemLp (fun ω => b₀ ω + ∑ j, bI j ω + bn ω) 2 ℙ :=
    (hb₀.add (by simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ fun j _ => hbI j)).add
      hbn
  simp_rw [receivedSignal_apply]
  rw [integral_mul_star_add_sum_left ha₀ haI han hbSum,
    integral_mul_star_add_sum_right ha₀ hb₀ hbI hbn,
    integral_mul_star_add_sum_right han hb₀ hbI hbn]
  simp_rw [integral_mul_star_add_sum_right (haI _) hb₀ hbI hbn]
  have h00 : ∫ ω, a₀ ω * star (b₀ ω) ∂ℙ = (m.σ₀Sq : 𝕜) * m.h₀ i * star (m.h₀ i') := by
    rw [show (fun ω => a₀ ω * star (b₀ ω)) =
      fun ω => (star (m.s₀ k ω) * m.s₀ k ω) * (m.h₀ i * star (m.h₀ i')) from
        funext fun ω => by simp [a₀, b₀, star_mul]; ring,
      integral_mul_const, m.s₀_secondMoment]
    ring
  have h0j : ∀ j, ∫ ω, a₀ ω * star (bI j ω) ∂ℙ =
      star (m.c j) * m.h₀ i * star (m.hI j i') := fun j => by
    rw [show (fun ω => a₀ ω * star (bI j ω)) =
      fun ω => (m.s₀ k ω * star (m.sI j k ω)) * (m.h₀ i * star (m.hI j i')) from
        funext fun ω => by simp [a₀, bI, star_mul]; ring,
      integral_mul_const, integral_mul_star_eq_conj, m.s₀_sI_corr]
    ring
  have h0n : ∫ ω, a₀ ω * star (bn ω) ∂ℙ = 0 := by
    rw [show (fun ω => a₀ ω * star (bn ω)) =
      fun ω => m.h₀ i * (m.s₀ k ω * star (m.noise k ω i')) from
        funext fun ω => by simp [a₀, bn]; ring,
      integral_const_mul, integral_mul_star_eq_conj, m.s₀_noise_uncorr, star_zero, mul_zero]
  have hl0 : ∀ l, ∫ ω, aI l ω * star (b₀ ω) ∂ℙ = m.c l * m.hI l i * star (m.h₀ i') := fun l => by
    rw [show (fun ω => aI l ω * star (b₀ ω)) =
      fun ω => (star (m.s₀ k ω) * m.sI l k ω) * (m.hI l i * star (m.h₀ i')) from
        funext fun ω => by simp [aI, b₀, star_mul]; ring,
      integral_mul_const, m.s₀_sI_corr]
    ring
  have hlj : ∀ l j, ∫ ω, aI l ω * star (bI j ω) ∂ℙ =
      m.cI j l * m.hI l i * star (m.hI j i') := fun l j => by
    rw [show (fun ω => aI l ω * star (bI j ω)) =
      fun ω => (star (m.sI j k ω) * m.sI l k ω) * (m.hI l i * star (m.hI j i')) from
        funext fun ω => by simp [aI, bI, star_mul]; ring,
      integral_mul_const, m.sI_corr]
    ring
  have hln : ∀ l, ∫ ω, aI l ω * star (bn ω) ∂ℙ = 0 := fun l => by
    rw [show (fun ω => aI l ω * star (bn ω)) =
      fun ω => m.hI l i * (m.sI l k ω * star (m.noise k ω i')) from
        funext fun ω => by simp [aI, bn]; ring,
      integral_const_mul, integral_mul_star_eq_conj, m.sI_noise_uncorr, star_zero, mul_zero]
  have hn0 : ∫ ω, an ω * star (b₀ ω) ∂ℙ = 0 := by
    rw [show (fun ω => an ω * star (b₀ ω)) =
      fun ω => star (m.h₀ i') * (star (m.s₀ k ω) * m.noise k ω i) from
        funext fun ω => by simp [an, b₀, star_mul]; ring,
      integral_const_mul, m.s₀_noise_uncorr, mul_zero]
  have hnj : ∀ j, ∫ ω, an ω * star (bI j ω) ∂ℙ = 0 := fun j => by
    rw [show (fun ω => an ω * star (bI j ω)) =
      fun ω => star (m.hI j i') * (star (m.sI j k ω) * m.noise k ω i) from
        funext fun ω => by simp [an, bI, star_mul]; ring,
      integral_const_mul, m.sI_noise_uncorr, mul_zero]
  rw [h00, h0n, hn0, m.noise_cov k i i']
  simp_rw [h0j, hl0, hlj, hln, hnj]
  rw [signalCovMatrix_entry_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero, zero_add]
  ring

private lemma ofReal_pos_rclike {r : ℝ} (hr : 0 < r) : (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]
  exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_nonneg_rclike {r : ℝ} (hr : 0 ≤ r) : (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]
  exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma posSemidef_of_gram_integral {M : ℕ} (A : Matrix (Fin M) (Fin M) 𝕜)
    (f : Fin M → Ω → 𝕜) (hf : ∀ a, MemLp (f a) 2 ℙ)
    (hA : ∀ a b, A a b = ∫ ω, star (f a ω) * f b ω ∂ℙ) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    rw [Matrix.conjTranspose_apply, hA b a, hA a b,
      ← integral_mul_star_eq_conj (f := f b) (g := f a)]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · intro x
    have hsum : star x ⬝ᵥ A *ᵥ x =
        ∫ ω, ((‖∑ a : Fin M, x a * f a ω‖ ^ 2 : ℝ) : 𝕜) ∂ℙ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      have hcongr : ∀ a b, star (x a) * (A a b * x b) =
          ∫ ω, (star (x a) * star (f a ω)) * (x b * f b ω) ∂ℙ := fun a b => by
        rw [show (fun ω => (star (x a) * star (f a ω)) * (x b * f b ω)) =
          fun ω => (star (x a) * x b) * (star (f a ω) * f b ω) from funext fun ω => by ring,
          integral_const_mul, ← hA a b]
        ring
      have hsum_congr : (∑ x_1 : Fin M, ∑ i : Fin M, star (x x_1) * (A x_1 i * x i)) =
          ∑ a : Fin M, ∑ b : Fin M, ∫ ω, (star (x a) * star (f a ω)) * (x b * f b ω) ∂ℙ :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hcongr a b
      rw [hsum_congr]
      have hint : ∀ a b : Fin M,
          Integrable (fun ω => (star (x a) * star (f a ω)) * (x b * f b ω)) ℙ := fun a b =>
        ((hf a).star.const_mul (star (x a))).integrable_mul ((hf b).const_mul (x b))
      simp_rw [← integral_finsetSum_fn Finset.univ (fun b ω =>
        (star (x _) * star (f _ ω)) * (x b * f b ω)) (fun b _ => hint _ b)]
      rw [← integral_finsetSum_fn Finset.univ (fun a ω =>
        ∑ b : Fin M, (star (x a) * star (f a ω)) * (x b * f b ω))
        (fun a _ => integrable_finsetSum _ fun b _ => hint a b)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      have hpt : (∑ i : Fin M, ∑ b : Fin M, star (x i) * star (f i ω) * (x b * f b ω)) =
          ((‖∑ a : Fin M, x a * f a ω‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← star_mul_self_eq_ofReal_norm_sq, star_sum]
        simp_rw [star_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring
      exact hpt
    rw [hsum]
    have hintR : Integrable (fun ω => ‖∑ a : Fin M, x a * f a ω‖ ^ 2) ℙ := by
      have hfn : (fun ω => ‖∑ a : Fin M, x a * f a ω‖ ^ 2) =
          fun ω => RCLike.re (star (∑ a : Fin M, x a * f a ω) *
            (∑ a : Fin M, x a * f a ω)) := by
        ext ω; rw [star_mul_self_eq_ofReal_norm_sq, RCLike.ofReal_re]
      rw [hfn]
      have hmem : MemLp (fun ω => ∑ a : Fin M, x a * f a ω) 2 ℙ := by
        simpa only [Finset.sum_fn] using
          memLp_finsetSum Finset.univ fun a _ => (hf a).const_mul (x a)
      exact (RCLike.reCLM (K := 𝕜)).integrable_comp (hmem.star.integrable_mul hmem)
    have hre : ∫ ω, ((‖∑ a : Fin M, x a * f a ω‖ ^ 2 : ℝ) : 𝕜) ∂ℙ =
        ((∫ ω, ‖∑ a : Fin M, x a * f a ω‖ ^ 2 ∂ℙ : ℝ) : 𝕜) :=
      (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hintR
    rw [hre]
    exact ofReal_nonneg_rclike (integral_nonneg fun _ => sq_nonneg _)

/-- The interference cross-correlation matrix `m.cI` is positive semidefinite. -/
theorem CorrelatedSignalModel.C_I_posSemidef (m : CorrelatedSignalModel 𝕜 Ω N J) :
    m.cI.PosSemidef :=
  posSemidef_of_gram_integral m.cI (fun j => m.sI j 0) (fun j => m.sI_memLp j 0)
    (fun l j => (m.sI_corr l j 0).symm)

/-- The joint source covariance matrix `sourceCovMatrix m.σ₀Sq m.c m.cI` is positive
semidefinite. -/
theorem sourceCovMatrix_posSemidef (m : CorrelatedSignalModel 𝕜 Ω N J) :
    (sourceCovMatrix m.σ₀Sq m.c m.cI).PosSemidef := by
  let f : Fin (J + 1) → Ω → 𝕜 :=
    Fin.cases (fun ω => star (m.s₀ 0 ω)) (fun j ω => star (m.sI j 0 ω))
  have hf : ∀ a, MemLp (f a) 2 ℙ :=
    Fin.cases (m.s₀_memLp 0).star (fun j => (m.sI_memLp j 0).star)
  refine posSemidef_of_gram_integral (sourceCovMatrix m.σ₀Sq m.c m.cI) f hf ?_
  intro a b
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero =>
      have hpt : (fun ω => star (f 0 ω) * f 0 ω) = fun ω => star (m.s₀ 0 ω) * m.s₀ 0 ω :=
        funext fun ω => by simp [f, mul_comm]
      rw [sourceCovMatrix_zero_zero, hpt, m.s₀_secondMoment 0]
    | succ j =>
      have hpt : (fun ω => star (f 0 ω) * f j.succ ω) =
          fun ω => m.s₀ 0 ω * star (m.sI j 0 ω) :=
        funext fun ω => by simp [f]
      rw [sourceCovMatrix_zero_succ, hpt, integral_mul_star_eq_conj, m.s₀_sI_corr j 0]
  | succ l =>
    induction b using Fin.cases with
    | zero =>
      have hpt : (fun ω => star (f l.succ ω) * f 0 ω) =
          fun ω => star (m.s₀ 0 ω) * m.sI l 0 ω :=
        funext fun ω => by simp [f, mul_comm]
      rw [sourceCovMatrix_succ_zero, hpt, m.s₀_sI_corr l 0]
    | succ j =>
      have hpt : (fun ω => star (f l.succ ω) * f j.succ ω) =
          fun ω => star (m.sI j 0 ω) * m.sI l 0 ω :=
        funext fun ω => by simp [f, mul_comm]
      rw [sourceCovMatrix_succ_succ, hpt, m.sI_corr j l 0]

/-- The received signal covariance matrix `signalCovMatrix m` is positive definite. -/
theorem signalCovMatrix_posDef (m : CorrelatedSignalModel 𝕜 Ω N J) :
    (signalCovMatrix m).PosDef := by
  rw [signalCovMatrix_def]
  exact ((Matrix.PosDef.one (n := Fin N) (R := 𝕜)).smul
    (ofReal_pos_rclike m.σnSq_pos)).add_mul_posSemidef_mul_conjTranspose
    (sourceCovMatrix_posSemidef m) (channelMatrix m.h₀ m.hI)

end SignalModel

end Papers.arxiv_2109_05342
