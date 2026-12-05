module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mehdi Rahmati, Hafiz
   Malik, "Location-aware Beamforming for MIMO-enabled UAV Communications: An Unknown Input
   Observer Approach", arXiv:2111.10665 (v1), https://arxiv.org/abs/2111.10665. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Nonautonomous.DiscreteObserver.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Communication Model and Zero-Forcing Beamformer Design

This module formalizes the uniform linear array (ULA) mmWave MIMO communication model and
zero-forcing transmit beamformer design from Section II ("Communication Model" and "Beamformer
Design") of Mohammadi, Rahmati, and Malik (`arXiv:2111.10665v1`).

## Main declarations

* `steeringPhaseNode`: complex inter-element ULA phase factor
  `exp (I * (2 * π / λ * d * sin θ))`.
* `centralSteeringVec`, `uavSteeringVec`: ULA steering vectors on the central UAV (`M_CE` antennas)
  and on each moving UAV (`N_U` antennas), together with their Vandermonde power representation and
  squared Euclidean norm identities.
* `receivedSignal`: Saleh--Valenzuela line-of-sight mmWave received signal model at a UAV.
* `steeringMatrix`: `M_CE × N` Vandermonde-type central UAV steering matrix across `N` UAV angles.
* `zfBeamformer`: zero-forcing transmit beamformer `A^* (Aᵀ A^*)⁻¹` formalized via
  `Matrix.conjRightMoorePenrose`.
* `steeringPhaseNode_injOn_Ioo`, `steeringPhaseNode_injOn_Icc_of_lt`: injectivity of the ULA
  spatial frequency map on `(-π / 2, π / 2)` for `2 * d ≤ λ` (including half-wavelength spacing
  `d = λ / 2`) and on `[-π / 2, π / 2]` for `2 * d < λ`.
* `steeringMatrix_injective_of_pairwise_ne`, `zfBeamformer_gram_posDef`,
  `zfBeamformer_right_inv`, `zfBeamformer_conj_hermitian_inv`, `zfBeamformer_zero_forcing`:
  full-column-rank injectivity of the steering matrix via Vandermonde determinants, positive
  definiteness of the Gram matrix `Aᵀ A^*`, right/Hermitian inverse identities, and zero-forcing
  inter-UAV interference cancellation.
-/

public section

namespace Matrix
export PaperLib.Matrix (leftMoorePenrose conjRightMoorePenrose)
end Matrix

namespace Papers.arxiv_2111_10665

open scoped InnerProductSpace Matrix ComplexOrder
open PaperLib

/-- Complex inter-element phase factor `exp (I * (2 * π / lam * d * sin θ))` of a uniform linear
array with antenna spacing `d`, carrier wavelength `lam`, and angle `θ`. -/
@[expose] noncomputable def steeringPhaseNode (d lam θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi / lam * d * Real.sin θ : ℝ) : ℂ))

/-- Definitional unfolding of `steeringPhaseNode`. -/
theorem steeringPhaseNode_def (d lam θ : ℝ) :
    steeringPhaseNode d lam θ =
      Complex.exp (Complex.I * ((2 * Real.pi / lam * d * Real.sin θ : ℝ) : ℂ)) :=
  rfl

/-- Uniform linear array steering vector of length `M_CE` at the central UAV for antenna spacing
`d`, carrier wavelength `lam`, and angle of departure `θ`. -/
@[expose] noncomputable def centralSteeringVec (M_CE : ℕ) (d lam θ : ℝ) :
    EuclideanSpace ℂ (Fin M_CE) :=
  WithLp.toLp 2 (fun m : Fin M_CE ↦
    Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (m : ℝ) * Real.sin θ : ℝ) : ℂ)))

/-- Definitional unfolding of `centralSteeringVec`. -/
theorem centralSteeringVec_def (M_CE : ℕ) (d lam θ : ℝ) :
    centralSteeringVec M_CE d lam θ =
      WithLp.toLp 2 (fun m : Fin M_CE ↦
        Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (m : ℝ) * Real.sin θ : ℝ) : ℂ))) :=
  rfl

/-- Coordinatewise evaluation of `centralSteeringVec`. -/
@[simp]
theorem centralSteeringVec_apply (M_CE : ℕ) (d lam θ : ℝ) (m : Fin M_CE) :
    centralSteeringVec M_CE d lam θ m =
      Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (m : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  rfl

/-- Vandermonde power representation of the `m`-th entry of `centralSteeringVec`. -/
theorem centralSteeringVec_eq_pow (M_CE : ℕ) (d lam θ : ℝ) (m : Fin M_CE) :
    centralSteeringVec M_CE d lam θ m = steeringPhaseNode d lam θ ^ (m : ℕ) := by
  rw [centralSteeringVec_apply, steeringPhaseNode_def, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Squared Euclidean norm of `centralSteeringVec M_CE d lam θ` equals the antenna count `M_CE`. -/
theorem norm_sq_centralSteeringVec (M_CE : ℕ) (d lam θ : ℝ) :
    ‖centralSteeringVec M_CE d lam θ‖ ^ 2 = M_CE := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [centralSteeringVec_apply, Complex.norm_exp]

/-- Uniform linear array steering vector of length `N_U` at a receiving UAV for antenna spacing
`d`, carrier wavelength `lam`, and angle of arrival `θ`. -/
@[expose] noncomputable def uavSteeringVec (N_U : ℕ) (d lam θ : ℝ) :
    EuclideanSpace ℂ (Fin N_U) :=
  WithLp.toLp 2 (fun n : Fin N_U ↦
    Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (n : ℝ) * Real.sin θ : ℝ) : ℂ)))

/-- Definitional unfolding of `uavSteeringVec`. -/
theorem uavSteeringVec_def (N_U : ℕ) (d lam θ : ℝ) :
    uavSteeringVec N_U d lam θ =
      WithLp.toLp 2 (fun n : Fin N_U ↦
        Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (n : ℝ) * Real.sin θ : ℝ) : ℂ))) :=
  rfl

/-- Coordinatewise evaluation of `uavSteeringVec`. -/
@[simp]
theorem uavSteeringVec_apply (N_U : ℕ) (d lam θ : ℝ) (n : Fin N_U) :
    uavSteeringVec N_U d lam θ n =
      Complex.exp (Complex.I * ((2 * Real.pi / lam * d * (n : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  rfl

/-- Squared Euclidean norm of `uavSteeringVec N_U d lam θ` equals the antenna count `N_U`. -/
theorem norm_sq_uavSteeringVec (N_U : ℕ) (d lam θ : ℝ) :
    ‖uavSteeringVec N_U d lam θ‖ ^ 2 = N_U :=
  norm_sq_centralSteeringVec N_U d lam θ

/-- Line-of-sight mmWave received signal vector at a moving UAV with `N_U` antennas from a
central UAV with `M_CE` antennas, complex channel gain `h`, angle `θ`, transmitted signal `s`,
and additive noise vector `ν`. -/
@[expose] noncomputable def receivedSignal (M_CE N_U : ℕ) (d lam : ℝ) (h : ℂ) (θ : ℝ)
    (s : EuclideanSpace ℂ (Fin M_CE)) (ν : EuclideanSpace ℂ (Fin N_U)) :
    EuclideanSpace ℂ (Fin N_U) :=
  (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * ⟪centralSteeringVec M_CE d lam θ, s⟫_ℂ) •
    uavSteeringVec N_U d lam θ + ν

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def (M_CE N_U : ℕ) (d lam : ℝ) (h : ℂ) (θ : ℝ)
    (s : EuclideanSpace ℂ (Fin M_CE)) (ν : EuclideanSpace ℂ (Fin N_U)) :
    receivedSignal M_CE N_U d lam h θ s ν =
      (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * ⟪centralSteeringVec M_CE d lam θ, s⟫_ℂ) •
        uavSteeringVec N_U d lam θ + ν :=
  rfl

/-- Simplification of `receivedSignal` in the noiseless case `ν = 0`. -/
@[simp]
theorem receivedSignal_noiseless (M_CE N_U : ℕ) (d lam : ℝ) (h : ℂ) (θ : ℝ)
    (s : EuclideanSpace ℂ (Fin M_CE)) :
    receivedSignal M_CE N_U d lam h θ s 0 =
      (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * ⟪centralSteeringVec M_CE d lam θ, s⟫_ℂ) •
        uavSteeringVec N_U d lam θ := by
  simp [receivedSignal]

/-- Central UAV steering matrix `A(θ) ∈ ℂ^{M_CE × N}` whose `i`-th column is
`centralSteeringVec M_CE d lam (θ i)`. -/
@[expose] noncomputable def steeringMatrix (M_CE N : ℕ) (d lam : ℝ) (θ : Fin N → ℝ) :
    Matrix (Fin M_CE) (Fin N) ℂ :=
  Matrix.of fun m i ↦ centralSteeringVec M_CE d lam (θ i) m

/-- Definitional unfolding of `steeringMatrix`. -/
theorem steeringMatrix_def (M_CE N : ℕ) (d lam : ℝ) (θ : Fin N → ℝ) :
    steeringMatrix M_CE N d lam θ = Matrix.of fun m i ↦ centralSteeringVec M_CE d lam (θ i) m :=
  rfl

/-- Entrywise evaluation of `steeringMatrix`. -/
@[simp]
theorem steeringMatrix_apply (M_CE N : ℕ) (d lam : ℝ) (θ : Fin N → ℝ)
    (m : Fin M_CE) (i : Fin N) :
    steeringMatrix M_CE N d lam θ m i = centralSteeringVec M_CE d lam (θ i) m :=
  rfl

/-- Zero-forcing baseband transmit beamformer `A^*(θhat) (Aᵀ(θhat) A^*(θhat))⁻¹` defined via
`Matrix.conjRightMoorePenrose`. -/
@[expose] noncomputable def zfBeamformer (M_CE N : ℕ) (d lam : ℝ) (θhat : Fin N → ℝ) :
    Matrix (Fin M_CE) (Fin N) ℂ :=
  (steeringMatrix M_CE N d lam θhat).conjRightMoorePenrose

/-- Definitional unfolding of `zfBeamformer`. -/
theorem zfBeamformer_def (M_CE N : ℕ) (d lam : ℝ) (θhat : Fin N → ℝ) :
    zfBeamformer M_CE N d lam θhat = (steeringMatrix M_CE N d lam θhat).conjRightMoorePenrose :=
  rfl

/-- Explicit matrix formula `A^* (Aᵀ A^*)⁻¹` for `zfBeamformer`. -/
theorem zfBeamformer_eq (M_CE N : ℕ) (d lam : ℝ) (θhat : Fin N → ℝ) :
    zfBeamformer M_CE N d lam θhat =
      (steeringMatrix M_CE N d lam θhat).map star *
        ((steeringMatrix M_CE N d lam θhat)ᵀ *
          (steeringMatrix M_CE N d lam θhat).map star)⁻¹ :=
  rfl

private lemma eq_of_steeringPhaseNode_eq {d lam θ₁ θ₂ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hθ₁ : θ₁ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hθ₂ : θ₂ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hdiff : |2 * d / lam * (Real.sin θ₁ - Real.sin θ₂)| < 2)
    (heq : steeringPhaseNode d lam θ₁ = steeringPhaseNode d lam θ₂) :
    θ₁ = θ₂ := by
  rw [steeringPhaseNode_def, steeringPhaseNode_def, Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have him : 2 * Real.pi / lam * d * Real.sin θ₁ =
      2 * Real.pi / lam * d * Real.sin θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  have hscaled : (k : ℝ) * (2 * Real.pi) =
      Real.pi * (2 * d / lam * (Real.sin θ₁ - Real.sin θ₂)) := by
    linear_combination -him
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs := abs_lt.mp hdiff
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
  have hcoeff : 2 * Real.pi / lam * d ≠ 0 := by positivity
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hcoeff him
  rw [neg_div] at hθ₁ hθ₂
  exact Real.injOn_sin hθ₁ hθ₂ hsin

/-- On the open interval `(-π / 2, π / 2)`, `steeringPhaseNode d lam` is injective whenever
`0 < d`, `0 < lam`, and `2 * d ≤ lam` (covering half-wavelength antenna spacing `d = lam / 2`). -/
theorem steeringPhaseNode_injOn_Ioo {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hdlam : 2 * d ≤ lam) :
    Set.InjOn (steeringPhaseNode d lam) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hpi2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hθ₁_icc : θ₁ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨le_of_lt hθ₁.1, le_of_lt hθ₁.2⟩
  have hθ₂_icc : θ₂ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨le_of_lt hθ₂.1, le_of_lt hθ₂.2⟩
  have hθ₁_icc' : θ₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hθ₁_icc
  have hθ₂_icc' : θ₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hθ₂_icc
  have hs1_gt : -1 < Real.sin θ₁ := by
    simpa [neg_div] using
      Real.strictMonoOn_sin ⟨le_rfl, hpi2⟩ hθ₁_icc' (by linarith [hθ₁.1])
  have hs1_lt : Real.sin θ₁ < 1 := by
    simpa using Real.strictMonoOn_sin hθ₁_icc' ⟨hpi2, le_rfl⟩ hθ₁.2
  have hs2_gt : -1 < Real.sin θ₂ := by
    simpa [neg_div] using
      Real.strictMonoOn_sin ⟨le_rfl, hpi2⟩ hθ₂_icc' (by linarith [hθ₂.1])
  have hs2_lt : Real.sin θ₂ < 1 := by
    simpa using Real.strictMonoOn_sin hθ₂_icc' ⟨hpi2, le_rfl⟩ hθ₂.2
  have hsdiff : |Real.sin θ₁ - Real.sin θ₂| < 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hr_pos : 0 < 2 * d / lam := by positivity
  have hr_le : 2 * d / lam ≤ 1 := (div_le_one hlam).mpr hdlam
  have hdiff : |2 * d / lam * (Real.sin θ₁ - Real.sin θ₂)| < 2 := by
    rw [abs_mul, abs_of_pos hr_pos]
    nlinarith [abs_nonneg (Real.sin θ₁ - Real.sin θ₂)]
  exact eq_of_steeringPhaseNode_eq hd hlam hθ₁_icc hθ₂_icc hdiff heq

/-- On the closed interval `[-π / 2, π / 2]`, `steeringPhaseNode d lam` is injective whenever
`0 < d`, `0 < lam`, and `2 * d < lam`. -/
theorem steeringPhaseNode_injOn_Icc_of_lt {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hdlam : 2 * d < lam) :
    Set.InjOn (steeringPhaseNode d lam) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hs1_ge : -1 ≤ Real.sin θ₁ := Real.neg_one_le_sin θ₁
  have hs1_le : Real.sin θ₁ ≤ 1 := Real.sin_le_one θ₁
  have hs2_ge : -1 ≤ Real.sin θ₂ := Real.neg_one_le_sin θ₂
  have hs2_le : Real.sin θ₂ ≤ 1 := Real.sin_le_one θ₂
  have hsdiff : |Real.sin θ₁ - Real.sin θ₂| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hr_pos : 0 < 2 * d / lam := by positivity
  have hr_lt : 2 * d / lam < 1 := (div_lt_one hlam).mpr hdlam
  have hdiff : |2 * d / lam * (Real.sin θ₁ - Real.sin θ₂)| < 2 := by
    rw [abs_mul, abs_of_pos hr_pos]
    nlinarith [abs_nonneg (Real.sin θ₁ - Real.sin θ₂)]
  exact eq_of_steeringPhaseNode_eq hd hlam hθ₁ hθ₂ hdiff heq

/-- When `N ≤ M_CE` and the steering phase nodes `steeringPhaseNode d lam (θ i)` are pairwise
distinct, the steering matrix `steeringMatrix M_CE N d lam θ` acts injectively on
`EuclideanSpace ℂ (Fin N)`. -/
theorem steeringMatrix_injective_of_pairwise_ne {M_CE N : ℕ} {d lam : ℝ} {θ : Fin N → ℝ}
    (hN : N ≤ M_CE)
    (hθ : Pairwise (fun i j ↦ steeringPhaseNode d lam (θ i) ≠ steeringPhaseNode d lam (θ j))) :
    Function.Injective (steeringMatrix M_CE N d lam θ).toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hf : Function.Injective (fun j : Fin N ↦ steeringPhaseNode d lam (θ j)) := by
    intro i j hij
    by_contra hne
    exact hθ hne hij
  have hfv : ∀ i : Fin N,
      (∑ j : Fin N, v.ofLp j * steeringPhaseNode d lam (θ j) ^ (i : ℕ)) = 0 := by
    intro i
    have hi := congrArg (fun u : EuclideanSpace ℂ (Fin M_CE) ↦ u (Fin.castLE hN i)) hv
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.zero_apply, Matrix.mulVec,
      dotProduct, steeringMatrix_apply, centralSteeringVec_eq_pow, Fin.val_castLE] at hi
    simpa [mul_comm] using hi
  have hv0 : v.ofLp = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf hfv
  ext j
  exact congrFun hv0 j

/-- Under `N ≤ M_CE` and pairwise distinct steering phase nodes, the complex Gram matrix
`Aᵀ(θhat) A^*(θhat)` is Hermitian positive definite. -/
theorem zfBeamformer_gram_posDef {M_CE N : ℕ} {d lam : ℝ} {θhat : Fin N → ℝ}
    (hN : N ≤ M_CE)
    (hθ : Pairwise (fun i j ↦
      steeringPhaseNode d lam (θhat i) ≠ steeringPhaseNode d lam (θhat j))) :
    ((steeringMatrix M_CE N d lam θhat)ᵀ *
      (steeringMatrix M_CE N d lam θhat).map star).PosDef :=
  Matrix.posDef_transpose_mul_conj_of_injective
    (steeringMatrix_injective_of_pairwise_ne hN hθ)

/-- Under `N ≤ M_CE` and pairwise distinct steering phase nodes, `zfBeamformer` is a right
inverse of `(steeringMatrix M_CE N d lam θhat)ᵀ`. -/
theorem zfBeamformer_right_inv {M_CE N : ℕ} {d lam : ℝ} {θhat : Fin N → ℝ}
    (hN : N ≤ M_CE)
    (hθ : Pairwise (fun i j ↦
      steeringPhaseNode d lam (θhat i) ≠ steeringPhaseNode d lam (θhat j))) :
    (steeringMatrix M_CE N d lam θhat)ᵀ * zfBeamformer M_CE N d lam θhat = 1 :=
  Matrix.transpose_mul_conjRightMoorePenrose
    (steeringMatrix_injective_of_pairwise_ne hN hθ)

/-- Under `N ≤ M_CE` and pairwise distinct steering phase nodes, `(zfBeamformer).map star` is a
right inverse of `(steeringMatrix M_CE N d lam θhat)ᴴ`. -/
theorem zfBeamformer_conj_hermitian_inv {M_CE N : ℕ} {d lam : ℝ} {θhat : Fin N → ℝ}
    (hN : N ≤ M_CE)
    (hθ : Pairwise (fun i j ↦
      steeringPhaseNode d lam (θhat i) ≠ steeringPhaseNode d lam (θhat j))) :
    (steeringMatrix M_CE N d lam θhat)ᴴ * (zfBeamformer M_CE N d lam θhat).map star = 1 :=
  Matrix.conjTranspose_mul_conj_conjRightMoorePenrose
    (steeringMatrix_injective_of_pairwise_ne hN hθ)

/-- Zero-forcing interference cancellation: when `N ≤ M_CE` and the estimated angles `θhat` have
pairwise distinct steering phase nodes, beamforming `sHat` via
`s = WithLp.toLp 2 ((zfBeamformer M_CE N d lam θhat).map star *ᵥ sHat.ofLp)` recovers `sHat i`
on the `i`-th steering inner product and eliminates inter-UAV interference in `receivedSignal`. -/
theorem zfBeamformer_zero_forcing {M_CE N : ℕ} (N_U : ℕ) {d lam : ℝ} (h : ℂ)
    {θhat : Fin N → ℝ} (hN : N ≤ M_CE)
    (hθ : Pairwise (fun i j ↦
      steeringPhaseNode d lam (θhat i) ≠ steeringPhaseNode d lam (θhat j)))
    (sHat : EuclideanSpace ℂ (Fin N)) (ν : EuclideanSpace ℂ (Fin N_U)) (i : Fin N) :
    let s : EuclideanSpace ℂ (Fin M_CE) :=
      WithLp.toLp 2 ((zfBeamformer M_CE N d lam θhat).map star *ᵥ sHat.ofLp)
    ⟪centralSteeringVec M_CE d lam (θhat i), s⟫_ℂ = sHat i ∧
      receivedSignal M_CE N_U d lam h (θhat i) s ν =
        (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * sHat i) •
          uavSteeringVec N_U d lam (θhat i) + ν := by
  intro s
  have hinner : ⟪centralSteeringVec M_CE d lam (θhat i), s⟫_ℂ = sHat i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hrow : star (centralSteeringVec M_CE d lam (θhat i)).ofLp =
        (steeringMatrix M_CE N d lam θhat)ᴴ i := by
      ext m
      simp
    have hinv := congrArg (fun M ↦ (M *ᵥ sHat.ofLp) i) (zfBeamformer_conj_hermitian_inv hN hθ)
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at hinv
    rw [hrow]
    exact hinv
  exact ⟨hinner, by rw [receivedSignal_def, hinner]⟩

end Papers.arxiv_2111_10665
