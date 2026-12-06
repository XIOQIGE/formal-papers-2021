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

public import Papers.arxiv_2109_05342.SignalModelBase

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.PosDef

/-!
# MSE Decompositions and MMSE-DR Optimality

Mean squared error (MSE) decompositions under correlated interference and uniqueness of the
minimum mean squared error distortionless-response (MMSE-DR) beamformer from Kono, Yukawa, and
Piotrowski, *Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference*
(`arXiv:2109.05342v1`), Section 3 (eqs. (3), (5)) and Section 4.1 (Lemma 1, eqs. (10)--(12)).

## Main declarations

- `mseCost`, `mseCost_at_time`, `mseCost_eq_expanded`, `mseCost_eq_quadForm`,
  `mseCost_eq_outputVariance_sub`, `mseCost_eq_beamformerMSE`.
- `distortionlessMseMatrix`, `beamformerMSE`, `beamformerMSE_eq_quadForm`,
  `distortionlessMseMatrix_posDef`.
- `mmseDrBeamformer`, `posDef_distortionless_isUniqueMinOn`, `mmseDrBeamformer_isUniqueMinOn`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 3, eqs. (3) and (5): `mseCost_eq_quadForm`, `mseCost_eq_outputVariance_sub`.
- Section 4.1, Lemma 1 (eqs. (10)--(12)): `mseCost_eq_expanded`, `distortionlessMseMatrix`,
  `beamformerMSE`, `mseCost_eq_beamformerMSE`, `beamformerMSE_eq_quadForm`, `mmseDrBeamformer`,
  `mmseDrBeamformer_isUniqueMinOn`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2109_05342

section MSEDecompositions

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [MeasureSpace Ω] {N J : ℕ}

/-- Mean squared error `E[‖⟪w, y(0)⟫_𝕜 - s₀(0)‖²]` of beamformer `w`. -/
@[expose]
noncomputable def mseCost (m : CorrelatedSignalModel 𝕜 Ω N J)
    (w : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  ∫ ω, ‖⟪w, receivedSignal m 0 ω⟫_𝕜 - m.s₀ 0 ω‖ ^ 2 ∂ℙ

/-- Definitional unfolding of `mseCost`. -/
theorem mseCost_def (m : CorrelatedSignalModel 𝕜 Ω N J) (w : EuclideanSpace 𝕜 (Fin N)) :
    mseCost m w = ∫ ω, ‖⟪w, receivedSignal m 0 ω⟫_𝕜 - m.s₀ 0 ω‖ ^ 2 ∂ℙ :=
  rfl

/-- Interference-only covariance matrix `R̃ = σₙ² I + H_I C_Iᵀ H_Iᴴ` for distortionless MSE. -/
@[expose]
def distortionlessMseMatrix (σnSq : ℝ) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (C_I : Matrix (Fin J) (Fin J) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  (σnSq : 𝕜) • 1 + interferenceMatrix hI * C_Iᵀ * (interferenceMatrix hI)ᴴ

/-- Definitional unfolding of `distortionlessMseMatrix`. -/
theorem distortionlessMseMatrix_def (σnSq : ℝ) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (C_I : Matrix (Fin J) (Fin J) 𝕜) :
    distortionlessMseMatrix σnSq hI C_I =
      (σnSq : 𝕜) • 1 + interferenceMatrix hI * C_Iᵀ * (interferenceMatrix hI)ᴴ :=
  rfl

/-- Distortionless MSE formula `σₙ² ‖w‖² + Re(∑ l j, C_I l j ⟪hI l, w⟫_𝕜 ⟪w, hI j⟫_𝕜)`. -/
@[expose]
noncomputable def beamformerMSE (σnSq : ℝ) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (C_I : Matrix (Fin J) (Fin J) 𝕜) (w : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  σnSq * ‖w‖ ^ 2 + RCLike.re (∑ l, ∑ j, C_I l j * ⟪hI l, w⟫_𝕜 * ⟪w, hI j⟫_𝕜)

/-- Definitional unfolding of `beamformerMSE`. -/
theorem beamformerMSE_def (σnSq : ℝ) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (C_I : Matrix (Fin J) (Fin J) 𝕜) (w : EuclideanSpace 𝕜 (Fin N)) :
    beamformerMSE σnSq hI C_I w =
      σnSq * ‖w‖ ^ 2 + RCLike.re (∑ l, ∑ j, C_I l j * ⟪hI l, w⟫_𝕜 * ⟪w, hI j⟫_𝕜) :=
  rfl

private lemma inner_eq_sum_star_mul {M : ℕ} (u v : EuclideanSpace 𝕜 (Fin M)) :
    ⟪u, v⟫_𝕜 = ∑ i : Fin M, star (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]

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

private lemma inner_distortionlessMseMatrix_toEuclideanLin (σnSq : ℝ)
    (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) (C_I : Matrix (Fin J) (Fin J) 𝕜)
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ⟪w, (distortionlessMseMatrix σnSq hI C_I).toEuclideanLin w⟫_𝕜 =
      (σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) +
        ∑ l, ∑ j, C_I l j * ⟪hI l, w⟫_𝕜 * ⟪w, hI j⟫_𝕜 := by
  rw [distortionlessMseMatrix_def, inner_toEuclideanLin_eq_sum]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    interferenceMatrix_apply]
  have hdiag : ∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * (if i = i' then (σnSq : 𝕜) else 0) * w i' =
      (σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
    rw [PiLp.norm_sq_eq_of_L2]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [mul_assoc, mul_comm (σnSq : 𝕜) (w i), ← mul_assoc, star_mul_self_eq_ofReal_norm_sq]
    push_cast
    ring
  have hcross : ∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * (∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' =
      ∑ l, ∑ j, C_I l j * ⟪hI l, w⟫_𝕜 * ⟪w, hI j⟫_𝕜 := by
    have h1 : ∀ j : Fin J,
        (∑ i : Fin N, ∑ i' : Fin N,
          star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
        ∑ l : Fin J, C_I j l * ⟪w, hI l⟫_𝕜 * ⟪hI j, w⟫_𝕜 := fun j => by
      have h0 : (∑ i : Fin N, ∑ i' : Fin N,
          star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
          ∑ i : Fin N, ∑ i' : Fin N,
            star (w i) * (∑ l : Fin J, C_I j l * hI l i * star (hI j i')) * w i' := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        have hinner : ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) =
            ∑ l : Fin J, C_I j l * hI l i * star (hI j i') := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => ?_; ring
        rw [hinner]
      exact h0.trans (sum_rankOne_quad (fun l => C_I j l) hI (fun _ => hI j) w)
    have hpull : (∑ i : Fin N, ∑ i' : Fin N,
        star (w i) * (∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
        ∑ j : Fin J, ∑ i : Fin N, ∑ i' : Fin N,
          star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' := by
      have ha : (∑ i : Fin N, ∑ i' : Fin N,
          star (w i) * (∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
          ∑ i : Fin N, ∑ i' : Fin N, ∑ j : Fin J,
            star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
      have hb : (∑ i : Fin N, ∑ i' : Fin N, ∑ j : Fin J,
          star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
          ∑ i : Fin N, ∑ j : Fin J, ∑ i' : Fin N,
            star (w i) * ((∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact ha.trans (hb.trans (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)))
    rw [hpull, Finset.sum_congr rfl fun j _ => h1 j]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_comm ⟪w, hI j⟫_𝕜, ← mul_assoc]
  have hsplitSum : (∑ i : Fin N, ∑ i' : Fin N,
      star (w i) * ((if i = i' then (σnSq : 𝕜) else 0) +
        ∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i') =
      (∑ i : Fin N, ∑ i' : Fin N, star (w i) * (if i = i' then (σnSq : 𝕜) else 0) * w i') +
        ∑ i : Fin N, ∑ i' : Fin N,
          star (w i) * (∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' := by
    have hpt : ∀ i i' : Fin N,
        star (w i) * ((if i = i' then (σnSq : 𝕜) else 0) +
          ∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' =
        star (w i) * (if i = i' then (σnSq : 𝕜) else 0) * w i' +
          star (w i) * (∑ j : Fin J, (∑ l : Fin J, hI l i * C_I j l) * star (hI j i')) * w i' :=
      fun _ _ => by rw [mul_add, add_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => hpt i i']
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsplitSum, hdiag, hcross]

/-- The distortionless MSE functional equals the quadratic form of `distortionlessMseMatrix`. -/
theorem beamformerMSE_eq_quadForm (σnSq : ℝ) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (C_I : Matrix (Fin J) (Fin J) 𝕜) (w : EuclideanSpace 𝕜 (Fin N)) :
    beamformerMSE σnSq hI C_I w =
      RCLike.re ⟪w, (distortionlessMseMatrix σnSq hI C_I).toEuclideanLin w⟫_𝕜 := by
  rw [inner_distortionlessMseMatrix_toEuclideanLin, map_add, ← RCLike.ofReal_mul, RCLike.ofReal_re,
    beamformerMSE_def]

private lemma toEuclideanLin_add_eq (A B : Matrix (Fin N) (Fin N) 𝕜) :
    (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_signalCovMatrix_eq (m : CorrelatedSignalModel 𝕜 Ω N J)
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ⟪w, (signalCovMatrix m).toEuclideanLin w⟫_𝕜 =
      (m.σ₀Sq : 𝕜) * ⟪w, m.h₀⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 +
        (∑ j, star (m.c j) * ⟪w, m.h₀⟫_𝕜 * ⟪m.hI j, w⟫_𝕜) +
        (∑ l, m.c l * ⟪w, m.hI l⟫_𝕜 * ⟪m.h₀, w⟫_𝕜) +
        ⟪w, (distortionlessMseMatrix m.σnSq m.hI m.cI).toEuclideanLin w⟫_𝕜 := by
  have hsplit : signalCovMatrix m =
      distortionlessMseMatrix m.σnSq m.hI m.cI +
        Matrix.of fun i i' =>
          (m.σ₀Sq : 𝕜) * m.h₀ i * star (m.h₀ i') +
            (∑ j, star (m.c j) * m.h₀ i * star (m.hI j i')) +
            (∑ l, m.c l * m.hI l i * star (m.h₀ i')) := by
    ext i i'
    rw [signalCovMatrix_entry_eq, Matrix.add_apply, Matrix.of_apply,
      distortionlessMseMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      interferenceMatrix_apply]
    have hs : (∑ x : Fin J, ∑ x_1 : Fin J, m.cI x_1 x * m.hI x i * star (m.hI x_1 i')) =
        ∑ j : Fin J, (∑ x : Fin J, m.hI x i * m.cI j x) * star (m.hI j i') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    ring
  rw [hsplit, toEuclideanLin_add_eq, LinearMap.add_apply, inner_add_right]
  conv_lhs => arg 2; rw [inner_toEuclideanLin_eq_sum]
  simp only [Matrix.of_apply]
  have hlin : (∑ x : Fin N, ∑ x_1 : Fin N,
      star (w x) * ((m.σ₀Sq : 𝕜) * m.h₀ x * star (m.h₀ x_1) +
        (∑ j : Fin J, star (m.c j) * m.h₀ x * star (m.hI j x_1)) +
        ∑ l : Fin J, m.c l * m.hI l x * star (m.h₀ x_1)) * w x_1) =
      (∑ x : Fin N, ∑ x_1 : Fin N, star (w x) * ((m.σ₀Sq : 𝕜) * m.h₀ x * star (m.h₀ x_1)) * w x_1) +
        (∑ x : Fin N, ∑ x_1 : Fin N,
          star (w x) * (∑ j : Fin J, star (m.c j) * m.h₀ x * star (m.hI j x_1)) * w x_1) +
        ∑ x : Fin N, ∑ x_1 : Fin N,
          star (w x) * (∑ l : Fin J, m.c l * m.hI l x * star (m.h₀ x_1)) * w x_1 := by
    have hpt : ∀ x x_1 : Fin N,
        star (w x) * ((m.σ₀Sq : 𝕜) * m.h₀ x * star (m.h₀ x_1) +
          (∑ j : Fin J, star (m.c j) * m.h₀ x * star (m.hI j x_1)) +
          ∑ l : Fin J, m.c l * m.hI l x * star (m.h₀ x_1)) * w x_1 =
        star (w x) * ((m.σ₀Sq : 𝕜) * m.h₀ x * star (m.h₀ x_1)) * w x_1 +
          star (w x) * (∑ j : Fin J, star (m.c j) * m.h₀ x * star (m.hI j x_1)) * w x_1 +
          star (w x) * (∑ l : Fin J, m.c l * m.hI l x * star (m.h₀ x_1)) * w x_1 :=
      fun _ _ => by ring
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x_1 _ => hpt x x_1]
    simp only [Finset.sum_add_distrib]
  rw [hlin]
  have t1 : (∑ x : Fin N, ∑ x_1 : Fin N,
      star (w x) * ((m.σ₀Sq : 𝕜) * m.h₀ x * star (m.h₀ x_1)) * w x_1) =
      (m.σ₀Sq : 𝕜) * ⟪w, m.h₀⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 := by
    have h := sum_rankOne_quad (fun _ : Fin 1 => (m.σ₀Sq : 𝕜)) (fun _ => m.h₀) (fun _ => m.h₀) w
    simpa [mul_assoc] using h
  have t2 : (∑ x : Fin N, ∑ x_1 : Fin N,
      star (w x) * (∑ j : Fin J, star (m.c j) * m.h₀ x * star (m.hI j x_1)) * w x_1) =
      ∑ j : Fin J, star (m.c j) * ⟪w, m.h₀⟫_𝕜 * ⟪m.hI j, w⟫_𝕜 :=
    sum_rankOne_quad (fun j => star (m.c j)) (fun _ => m.h₀) m.hI w
  have t3 : (∑ x : Fin N, ∑ x_1 : Fin N,
      star (w x) * (∑ l : Fin J, m.c l * m.hI l x * star (m.h₀ x_1)) * w x_1) =
      ∑ l : Fin J, m.c l * ⟪w, m.hI l⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 :=
    sum_rankOne_quad m.c m.hI (fun _ => m.h₀) w
  rw [t1, t2, t3]
  ring

private lemma integral_finsetSum_fn {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  simpa only [← Finset.sum_apply] using integral_finsetSum s hf

private lemma noiseCoord_memLp (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ) (i : Fin N) :
    MemLp (fun ω => m.noise k ω i) 2 ℙ := by
  have hfn : (fun ω => m.noise k ω i) =
      (innerSL 𝕜 (EuclideanSpace.single i (1 : 𝕜))) ∘ (m.noise k) := by
    ext ω; simp [EuclideanSpace.inner_single_left]
  rw [hfn]
  exact (innerSL 𝕜 (EuclideanSpace.single i (1 : 𝕜))).comp_memLp' (m.noise_memLp k)

private lemma memLp_smul_const {f : Ω → 𝕜} (hf : MemLp f 2 ℙ)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    MemLp (fun ω => f ω • v) 2 ℙ := by
  have hfn : (fun ω => f ω • v) =
      ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v) ∘ f := rfl
  rw [hfn]
  exact ((ContinuousLinearMap.id 𝕜 𝕜).smulRight v).comp_memLp' hf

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

private lemma mseCost_expanded_at_time (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ)
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ∫ ω, ‖⟪w, receivedSignal m k ω⟫_𝕜 - m.s₀ k ω‖ ^ 2 ∂ℙ =
      m.σ₀Sq * RCLike.re (1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) +
        m.σnSq * ‖w‖ ^ 2 +
        RCLike.re (∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜 +
          ∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜 +
          ∑ l, ∑ j, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) := by
  let z : Ω → 𝕜 := fun ω => ⟪w, receivedSignal m k ω⟫_𝕜 - m.s₀ k ω
  have hzMem : MemLp z 2 ℙ :=
    ((innerSL 𝕜 w).comp_memLp' (receivedSignal_memLp m k)).sub (m.s₀_memLp k)
  have hreInt : ∫ ω, ‖z ω‖ ^ 2 ∂ℙ = RCLike.re (∫ ω, star (z ω) * z ω ∂ℙ) := by
    have hnorm : (fun ω => ‖z ω‖ ^ 2) = fun ω => RCLike.re (star (z ω) * z ω) := by
      ext ω; rw [star_mul_self_eq_ofReal_norm_sq, RCLike.ofReal_re]
    rw [hnorm]
    exact (RCLike.reCLM (K := 𝕜)).integral_comp_comm (hzMem.star.integrable_mul hzMem)
  let p₀ : Ω → 𝕜 := fun ω => m.s₀ k ω * (⟪w, m.h₀⟫_𝕜 - 1)
  let pI : Fin J → Ω → 𝕜 := fun j ω => m.sI j k ω * ⟪w, m.hI j⟫_𝕜
  let pn : Ω → 𝕜 := fun ω => ⟪w, m.noise k ω⟫_𝕜
  have hp₀ : MemLp p₀ 2 ℙ := (m.s₀_memLp k).mul_const _
  have hpI : ∀ j, MemLp (pI j) 2 ℙ := fun j => (m.sI_memLp j k).mul_const _
  have hpn : MemLp pn 2 ℙ := (innerSL 𝕜 w).comp_memLp' (m.noise_memLp k)
  have hpSum : MemLp (fun ω => p₀ ω + ∑ j, pI j ω + pn ω) 2 ℙ :=
    (hp₀.add (by simpa only [Finset.sum_fn] using memLp_finsetSum Finset.univ fun j _ => hpI j)).add
      hpn
  have hz_eq : ∀ ω, z ω = p₀ ω + (∑ j, pI j ω) + pn ω := fun ω => by
    simp only [z, receivedSignal_def, inner_add_right, inner_sum, inner_smul_right, p₀, pI, pn]
    ring
  have hstar_prod : (fun ω => star (z ω) * z ω) =
      fun ω => (p₀ ω + ∑ j, pI j ω + pn ω) * star (p₀ ω + ∑ l, pI l ω + pn ω) := by
    ext ω; rw [hz_eq]; ring
  rw [hreInt, hstar_prod, integral_mul_star_add_sum_left hp₀ hpI hpn hpSum,
    integral_mul_star_add_sum_right hp₀ hp₀ hpI hpn,
    integral_mul_star_add_sum_right hpn hp₀ hpI hpn]
  simp_rw [integral_mul_star_add_sum_right (hpI _) hp₀ hpI hpn]
  have hconj_h₀ : star (⟪w, m.h₀⟫_𝕜 - 1) = ⟪m.h₀, w⟫_𝕜 - 1 := by
    simp only [← starRingEnd_apply, map_sub, map_one, inner_conj_symm]
  have hconj_hI : ∀ j, star ⟪w, m.hI j⟫_𝕜 = ⟪m.hI j, w⟫_𝕜 := fun j => by
    rw [← starRingEnd_apply, inner_conj_symm]
  have hnp : ∀ {g : Ω → 𝕜}, MemLp g 2 ℙ →
      (∀ i, ∫ ω, star (g ω) * m.noise k ω i ∂ℙ = 0) →
      ∫ ω, pn ω * star (g ω) ∂ℙ = 0 := by
    intro g hg huncorr
    have hexp : (fun ω => pn ω * star (g ω)) =
        fun ω => ∑ i : Fin N, star (w i) * (star (g ω) * m.noise k ω i) := by
      ext ω
      simp only [pn, inner_eq_sum_star_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_; ring
    rw [hexp, integral_finsetSum_fn Finset.univ
      (fun i ω => star (w i) * (star (g ω) * m.noise k ω i))
      (fun i _ => (hg.star.integrable_mul (noiseCoord_memLp m k i)).const_mul _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, huncorr i, mul_zero]
  have hnp₀ : ∫ ω, pn ω * star (p₀ ω) ∂ℙ = 0 := by
    refine hnp hp₀ fun i => ?_
    rw [show (fun ω => star (p₀ ω) * m.noise k ω i) =
      fun ω => (⟪m.h₀, w⟫_𝕜 - 1) * (star (m.s₀ k ω) * m.noise k ω i) from
        funext fun ω => by simp [p₀, star_mul, hconj_h₀]; ring,
      integral_const_mul, m.s₀_noise_uncorr, mul_zero]
  have hnpI : ∀ j, ∫ ω, pn ω * star (pI j ω) ∂ℙ = 0 := fun j => by
    refine hnp (hpI j) fun i => ?_
    rw [show (fun ω => star (pI j ω) * m.noise k ω i) =
      fun ω => ⟪m.hI j, w⟫_𝕜 * (star (m.sI j k ω) * m.noise k ω i) from
        funext fun ω => by simp [pI, star_mul, hconj_hI]; ring,
      integral_const_mul, m.sI_noise_uncorr, mul_zero]
  have hp₀n : ∫ ω, p₀ ω * star (pn ω) ∂ℙ = 0 := by
    rw [integral_mul_star_eq_conj (f := p₀) (g := pn)]
    have hcomm : (fun ω => star (p₀ ω) * pn ω) = fun ω => pn ω * star (p₀ ω) :=
      funext fun ω => mul_comm _ _
    rw [hcomm, hnp₀, star_zero]
  have hpIn : ∀ j, ∫ ω, pI j ω * star (pn ω) ∂ℙ = 0 := fun j => by
    rw [integral_mul_star_eq_conj (f := pI j) (g := pn)]
    have hcomm : (fun ω => star (pI j ω) * pn ω) = fun ω => pn ω * star (pI j ω) :=
      funext fun ω => mul_comm _ _
    rw [hcomm, hnpI j, star_zero]
  have hnn : ∫ ω, pn ω * star (pn ω) ∂ℙ = (m.σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
    have hexp : (fun ω => pn ω * star (pn ω)) =
        fun ω => ∑ i : Fin N, ∑ i' : Fin N,
          (star (w i) * w i') * (m.noise k ω i * star (m.noise k ω i')) := by
      ext ω
      simp only [pn, inner_eq_sum_star_mul, star_sum, star_mul, star_star, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
    rw [hexp, integral_finsetSum_fn Finset.univ
      (fun i ω => ∑ i' : Fin N, (star (w i) * w i') * (m.noise k ω i * star (m.noise k ω i')))
      (fun i _ => integrable_finsetSum _ fun i' _ =>
        ((noiseCoord_memLp m k i).integrable_mul (noiseCoord_memLp m k i').star).const_mul _)]
    have hterm : ∀ i : Fin N,
        ∫ ω, (∑ i' : Fin N, (star (w i) * w i') * (m.noise k ω i * star (m.noise k ω i'))) ∂ℙ =
          (m.σnSq : 𝕜) * (star (w i) * w i) := fun i => by
      rw [integral_finsetSum_fn Finset.univ
        (fun i' ω => (star (w i) * w i') * (m.noise k ω i * star (m.noise k ω i')))
        (fun i' _ =>
          ((noiseCoord_memLp m k i).integrable_mul (noiseCoord_memLp m k i').star).const_mul _)]
      simp_rw [integral_const_mul, m.noise_cov k]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    simp_rw [star_mul_self_eq_ofReal_norm_sq]
    rw [← RCLike.ofReal_sum, ← PiLp.norm_sq_eq_of_L2]
  have hp₀p₀ : ∫ ω, p₀ ω * star (p₀ ω) ∂ℙ =
      (m.σ₀Sq : 𝕜) * (1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) := by
    have hquad : (⟪w, m.h₀⟫_𝕜 - 1) * star (⟪w, m.h₀⟫_𝕜 - 1) =
        1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜 := by
      have hsymm : ⟪m.h₀, w⟫_𝕜 = star ⟪w, m.h₀⟫_𝕜 := by
        rw [← inner_conj_symm, starRingEnd_apply]
      rw [hconj_h₀, hsymm, ← star_mul_self_eq_ofReal_norm_sq]
      ring
    rw [show (fun ω => p₀ ω * star (p₀ ω)) =
      fun ω => (star (m.s₀ k ω) * m.s₀ k ω) * ((⟪w, m.h₀⟫_𝕜 - 1) * star (⟪w, m.h₀⟫_𝕜 - 1)) from
        funext fun ω => by simp [p₀, star_mul]; ring,
      integral_mul_const, m.s₀_secondMoment, hquad]
  have hp₀pI : ∀ j, ∫ ω, p₀ ω * star (pI j ω) ∂ℙ =
      star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜 := fun j => by
    rw [show (fun ω => p₀ ω * star (pI j ω)) =
      fun ω => (m.s₀ k ω * star (m.sI j k ω)) * ((⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜) from
        funext fun ω => by simp [p₀, pI, star_mul, hconj_hI]; ring,
      integral_mul_const, integral_mul_star_eq_conj, m.s₀_sI_corr]
    ring
  have hpIp₀ : ∀ j, ∫ ω, pI j ω * star (p₀ ω) ∂ℙ =
      m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜 := fun j => by
    rw [show (fun ω => pI j ω * star (p₀ ω)) =
      fun ω => (star (m.s₀ k ω) * m.sI j k ω) * ((⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜) from
        funext fun ω => by simp [pI, p₀, star_mul, hconj_h₀]; ring,
      integral_mul_const, m.s₀_sI_corr]
    ring
  have hpIpI : ∀ j l, ∫ ω, pI j ω * star (pI l ω) ∂ℙ =
      m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜 := fun j l => by
    rw [show (fun ω => pI j ω * star (pI l ω)) =
      fun ω => (star (m.sI l k ω) * m.sI j k ω) * (⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) from
        funext fun ω => by simp [pI, star_mul, hconj_hI]; ring,
      integral_mul_const, m.sI_corr]
    ring
  simp_rw [hnn, hnp₀, hnpI, hp₀n, hpIn, hp₀p₀, hp₀pI, hpIp₀, hpIpI]
  have hswap : (∑ j : Fin J, ∑ l : Fin J, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) =
      ∑ l : Fin J, ∑ j : Fin J, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜 :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero, zero_add]
  have hsumK : (m.σ₀Sq : 𝕜) * (1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) +
      (∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜) +
      ((∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜) +
        ∑ j, ∑ l, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) +
      (m.σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) =
      (m.σ₀Sq : 𝕜) * (1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) +
        (m.σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) +
        ((∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜) +
          (∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜) +
          (∑ l, ∑ j, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜)) := by
    rw [hswap]; ring
  rw [hsumK]
  simp only [map_add, RCLike.re_ofReal_mul, RCLike.ofReal_re]

/-- Stationarity of the MSE cost across arbitrary discrete time instants `k`. -/
theorem mseCost_at_time (m : CorrelatedSignalModel 𝕜 Ω N J) (k : ℕ)
    (w : EuclideanSpace 𝕜 (Fin N)) :
    ∫ ω, ‖⟪w, receivedSignal m k ω⟫_𝕜 - m.s₀ k ω‖ ^ 2 ∂ℙ = mseCost m w := by
  rw [mseCost_def, mseCost_expanded_at_time m k w, mseCost_expanded_at_time m 0 w]

/-- Five-term MSE decomposition for arbitrary `w ∈ EuclideanSpace 𝕜 (Fin N)`. -/
theorem mseCost_eq_expanded (m : CorrelatedSignalModel 𝕜 Ω N J) (w : EuclideanSpace 𝕜 (Fin N)) :
    mseCost m w =
      m.σ₀Sq * RCLike.re (1 + ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) +
        m.σnSq * ‖w‖ ^ 2 +
        RCLike.re (∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜 +
          ∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜 +
          ∑ l, ∑ j, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) :=
  mseCost_expanded_at_time m 0 w

/-- Quadratic-form MSE decomposition in terms of `signalCovMatrix m`. -/
theorem mseCost_eq_quadForm (m : CorrelatedSignalModel 𝕜 Ω N J) (w : EuclideanSpace 𝕜 (Fin N)) :
    mseCost m w =
      RCLike.re (⟪w, (signalCovMatrix m).toEuclideanLin w⟫_𝕜 +
        (m.σ₀Sq : 𝕜) * (1 - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) -
        ∑ j, (m.c j * ⟪w, m.hI j⟫_𝕜 + star (m.c j) * ⟪m.hI j, w⟫_𝕜)) := by
  rw [mseCost_eq_expanded, inner_signalCovMatrix_eq,
    inner_distortionlessMseMatrix_toEuclideanLin]
  have hnorm : ((‖⟪w, m.h₀⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪w, m.h₀⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 := by
    rw [← star_mul_self_eq_ofReal_norm_sq, ← starRingEnd_apply, inner_conj_symm, mul_comm]
  rw [hnorm]
  have hsum :
      (∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜) +
        (∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜) =
      (∑ j, star (m.c j) * ⟪w, m.h₀⟫_𝕜 * ⟪m.hI j, w⟫_𝕜) +
        (∑ l, m.c l * ⟪w, m.hI l⟫_𝕜 * ⟪m.h₀, w⟫_𝕜) -
        ∑ j, (m.c j * ⟪w, m.hI j⟫_𝕜 + star (m.c j) * ⟪m.hI j, w⟫_𝕜) := by
    simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ x, m.c x * ⟪m.h₀, w⟫_𝕜 * ⟪w, m.hI x⟫_𝕜) =
        ∑ l, m.c l * ⟪w, m.hI l⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [ha]
    ring
  have hlin : (m.σ₀Sq : 𝕜) * (1 + ⟪w, m.h₀⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) +
      (m.σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) +
      ((∑ j, m.c j * (⟪m.h₀, w⟫_𝕜 - 1) * ⟪w, m.hI j⟫_𝕜) +
        (∑ j, star (m.c j) * (⟪w, m.h₀⟫_𝕜 - 1) * ⟪m.hI j, w⟫_𝕜) +
        (∑ l, ∑ j, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜)) =
      (m.σ₀Sq : 𝕜) * ⟪w, m.h₀⟫_𝕜 * ⟪m.h₀, w⟫_𝕜 +
        (∑ j, star (m.c j) * ⟪w, m.h₀⟫_𝕜 * ⟪m.hI j, w⟫_𝕜) +
        (∑ l, m.c l * ⟪w, m.hI l⟫_𝕜 * ⟪m.h₀, w⟫_𝕜) +
        ((m.σnSq : 𝕜) * ((‖w‖ ^ 2 : ℝ) : 𝕜) +
          ∑ l, ∑ j, m.cI l j * ⟪m.hI l, w⟫_𝕜 * ⟪w, m.hI j⟫_𝕜) +
        (m.σ₀Sq : 𝕜) * (1 - ⟪w, m.h₀⟫_𝕜 - ⟪m.h₀, w⟫_𝕜) -
        ∑ j, (m.c j * ⟪w, m.hI j⟫_𝕜 + star (m.c j) * ⟪m.hI j, w⟫_𝕜) := by
    rw [hsum]
    ring
  have hre := congrArg RCLike.re hlin
  simpa only [map_add, map_sub, RCLike.re_ofReal_mul, RCLike.ofReal_re] using hre

/-- Output-variance MSE decomposition under the distortionless constraint `⟪w, h₀⟫_𝕜 = 1`. -/
theorem mseCost_eq_outputVariance_sub (m : CorrelatedSignalModel 𝕜 Ω N J)
    {w : EuclideanSpace 𝕜 (Fin N)} (hw : w ∈ DistortionlessSet m.h₀) :
    mseCost m w =
      RCLike.re ⟪w, (signalCovMatrix m).toEuclideanLin w⟫_𝕜 - m.σ₀Sq -
        RCLike.re (∑ j, (m.c j * ⟪w, m.hI j⟫_𝕜 + star (m.c j) * ⟪m.hI j, w⟫_𝕜)) := by
  rw [mem_distortionlessSet_iff] at hw
  have hw' : ⟪m.h₀, w⟫_𝕜 = 1 := by rw [← inner_conj_symm, hw, map_one]
  rw [mseCost_eq_quadForm, hw, hw']
  simp only [sub_self, zero_sub, mul_neg, mul_one, map_add, map_sub, map_neg, RCLike.ofReal_re]
  ring

/-- Reduction of `mseCost m w` to `beamformerMSE m.σnSq m.hI m.cI w` on `DistortionlessSet m.h₀`.
-/
theorem mseCost_eq_beamformerMSE (m : CorrelatedSignalModel 𝕜 Ω N J)
    {w : EuclideanSpace 𝕜 (Fin N)} (hw : w ∈ DistortionlessSet m.h₀) :
    mseCost m w = beamformerMSE m.σnSq m.hI m.cI w := by
  rw [mem_distortionlessSet_iff] at hw
  have hw' : ⟪m.h₀, w⟫_𝕜 = 1 := by rw [← inner_conj_symm, hw, map_one]
  rw [mseCost_eq_expanded, beamformerMSE_def, hw, hw']
  simp

/-- Positive definiteness of the distortionless MSE matrix `distortionlessMseMatrix`. -/
theorem distortionlessMseMatrix_posDef (m : CorrelatedSignalModel 𝕜 Ω N J) :
    (distortionlessMseMatrix m.σnSq m.hI m.cI).PosDef := by
  rw [distortionlessMseMatrix_def]
  have hpos : (0 : 𝕜) < (m.σnSq : 𝕜) := by
    rw [RCLike.pos_iff]
    exact ⟨by simpa [RCLike.ofReal_re] using m.σnSq_pos, by simp⟩
  exact ((Matrix.PosDef.one (n := Fin N) (R := 𝕜)).smul hpos).add_mul_posSemidef_mul_conjTranspose
    m.C_I_posSemidef.transpose (interferenceMatrix m.hI)

/-- Minimum mean squared error distortionless-response (MMSE-DR) beamformer
`R̃⁻¹ h₀ / ⟪h₀, R̃⁻¹ h₀⟫_𝕜`. -/
@[expose]
noncomputable def mmseDrBeamformer (Rtilde : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  (⟪h₀, Rtilde⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • Rtilde⁻¹.toEuclideanLin h₀

/-- Definitional unfolding of `mmseDrBeamformer`. -/
theorem mmseDrBeamformer_def (Rtilde : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    mmseDrBeamformer Rtilde h₀ =
      (⟪h₀, Rtilde⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • Rtilde⁻¹.toEuclideanLin h₀ :=
  rfl

/-- Conjugate symmetry of `⟪u, M.toEuclideanLin v⟫_𝕜` for a Hermitian matrix `M`. -/
lemma inner_toEuclideanLin_hermitian_conj {M : Matrix (Fin N) (Fin N) 𝕜}
    (hM : M.IsHermitian) (u v : EuclideanSpace 𝕜 (Fin N)) :
    ⟪u, M.toEuclideanLin v⟫_𝕜 = star ⟪v, M.toEuclideanLin u⟫_𝕜 := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : M j i = star (M i j) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun₂ hM.eq j i).symm
  simp only [star_mul, star_star]
  rw [hij]
  ring

/-- Non-vanishing of `⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜` for positive-definite `M` and `h₀ ≠ 0`. -/
lemma posDef_inner_inv_ne_zero {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) :
    ⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜 ≠ 0 := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact (hM.inv.dotProduct_mulVec_pos fun h => hh₀ (WithLp.ofLp_injective 2 h)).ne'

/-- Reality of `⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜` for positive-definite `M`. -/
lemma posDef_inner_inv_conj {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    star ⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜 = ⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜 :=
  (inner_toEuclideanLin_hermitian_conj hM.inv.isHermitian h₀ h₀).symm

/-- Action of `M` on `M⁻¹ h₀ / ⟪h₀, M⁻¹ h₀⟫_𝕜`. -/
lemma posDef_distortionless_mul_eq {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    M.toEuclideanLin ((⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • M⁻¹.toEuclideanLin h₀) =
      (⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • h₀ := by
  ext i
  change (M *ᵥ ((⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • (M⁻¹ *ᵥ h₀.ofLp))) i =
    (⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ * h₀ i
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.det_pos.ne'.isUnit,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Unique quadratic-form optimality from `M`-orthogonality of admissible variations. -/
lemma posDef_quad_isUniqueMinOn {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef)
    {S : Set (EuclideanSpace 𝕜 (Fin N))} {wStar : EuclideanSpace 𝕜 (Fin N)} (_hwStar : wStar ∈ S)
    (horth : ∀ w ∈ S, ⟪w - wStar, M.toEuclideanLin wStar⟫_𝕜 = 0) :
    IsMinOn (fun w => RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜) S wStar ∧
      ∀ w ∈ S,
        RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, M.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  have hquad : ∀ w ∈ S,
      ⟪w, M.toEuclideanLin w⟫_𝕜 =
        ⟪wStar, M.toEuclideanLin wStar⟫_𝕜 +
          ⟪w - wStar, M.toEuclideanLin (w - wStar)⟫_𝕜 := by
    intro w hw
    have hv_right := horth w hw
    have hv_left : ⟪wStar, M.toEuclideanLin (w - wStar)⟫_𝕜 = 0 := by
      rw [inner_toEuclideanLin_hermitian_conj hM.isHermitian, hv_right, star_zero]
    conv_lhs => rw [(add_sub_cancel wStar w).symm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hv_left, hv_right]
    ring
  refine ⟨fun w hw => ?_, fun w hw hle => ?_⟩
  · change RCLike.re ⟪wStar, M.toEuclideanLin wStar⟫_𝕜 ≤ RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜
    rw [hquad w hw, map_add, le_add_iff_nonneg_right, inner_toEuclideanLin_eq_dotProduct]
    exact (RCLike.nonneg_iff.mp (hM.posSemidef.dotProduct_mulVec_nonneg _)).1
  · by_contra hne
    have hdiff : (w - wStar).ofLp ≠ 0 := fun h => hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
    have hpos : 0 < RCLike.re ⟪w - wStar, M.toEuclideanLin (w - wStar)⟫_𝕜 := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact (RCLike.pos_iff.mp (hM.dotProduct_mulVec_pos hdiff)).1
    have hlt : RCLike.re ⟪wStar, M.toEuclideanLin wStar⟫_𝕜 <
        RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜 := by
      rw [hquad w hw, map_add]
      linarith
    exact not_le_of_gt hlt hle

/-- Unique distortionless quadratic-form minimizer for any positive-definite matrix `M`. -/
theorem posDef_distortionless_isUniqueMinOn {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) :
    let wStar := (⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • M⁻¹.toEuclideanLin h₀
    wStar ∈ DistortionlessSet h₀ ∧
      IsMinOn (fun w => RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜) (DistortionlessSet h₀) wStar ∧
      ∀ w ∈ DistortionlessSet h₀,
        RCLike.re ⟪w, M.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, M.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  intro wStar
  set d := ⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜
  have hd_ne : d ≠ 0 := posDef_inner_inv_ne_zero hM hh₀
  have hd_conj : star d = d := posDef_inner_inv_conj hM h₀
  have hwStar_mem : wStar ∈ DistortionlessSet h₀ := by
    rw [mem_distortionlessSet_iff]
    change ⟪d⁻¹ • M⁻¹.toEuclideanLin h₀, h₀⟫_𝕜 = 1
    have hsymm : ⟪M⁻¹.toEuclideanLin h₀, h₀⟫_𝕜 = star ⟪h₀, M⁻¹.toEuclideanLin h₀⟫_𝕜 := by
      rw [← inner_conj_symm, starRingEnd_apply]
    rw [inner_smul_left, map_inv₀, starRingEnd_apply, hd_conj, hsymm]
    dsimp only [d]
    rw [hd_conj, inv_mul_cancel₀ hd_ne]
  refine ⟨hwStar_mem, posDef_quad_isUniqueMinOn hM hwStar_mem fun w hw => ?_⟩
  rw [posDef_distortionless_mul_eq hM h₀, inner_smul_right, inner_sub_left,
    (mem_distortionlessSet_iff h₀ w).mp hw, (mem_distortionlessSet_iff h₀ wStar).mp hwStar_mem,
    sub_self, mul_zero]

/-- The MMSE-DR beamformer is the unique global minimizer of `mseCost m` on
`DistortionlessSet m.h₀`. -/
theorem mmseDrBeamformer_isUniqueMinOn (m : CorrelatedSignalModel 𝕜 Ω N J) :
    let Rtilde := distortionlessMseMatrix m.σnSq m.hI m.cI
    let wStar := mmseDrBeamformer Rtilde m.h₀
    wStar ∈ DistortionlessSet m.h₀ ∧
      IsMinOn (mseCost m) (DistortionlessSet m.h₀) wStar ∧
      ∀ w ∈ DistortionlessSet m.h₀, mseCost m w ≤ mseCost m wStar → w = wStar := by
  intro Rtilde wStar
  have hh₀ : m.h₀ ≠ 0 := fun h0 => by
    have h := m.h₀_norm
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  obtain ⟨hwStar, hmin, huniq⟩ :=
    posDef_distortionless_isUniqueMinOn (distortionlessMseMatrix_posDef m) hh₀
  have hwStar_mem : wStar ∈ DistortionlessSet m.h₀ := hwStar
  refine ⟨hwStar_mem, ?_, ?_⟩
  · intro w hw
    change mseCost m wStar ≤ mseCost m w
    rw [mseCost_eq_beamformerMSE m hwStar_mem, mseCost_eq_beamformerMSE m hw,
      beamformerMSE_eq_quadForm, beamformerMSE_eq_quadForm]
    exact hmin hw
  · intro w hw hle
    rw [mseCost_eq_beamformerMSE m hwStar_mem, mseCost_eq_beamformerMSE m hw,
      beamformerMSE_eq_quadForm, beamformerMSE_eq_quadForm] at hle
    exact huniq w hw hle

end MSEDecompositions

end Papers.arxiv_2109_05342
