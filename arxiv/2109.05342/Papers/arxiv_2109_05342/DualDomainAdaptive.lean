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

public import Papers.arxiv_2109_05342.Beamformers

/-!
# Dual-Domain Adaptive Algorithm and Multi-Interference Beamforming Formulas

Formalization of the approximate minimum MSE (A-MMSE) beamformer and uniform linear array (ULA)
steering vector model from Section 5.1, together with the metric projection operators, primal-dual
update directions, and distortionless constraint invariance of the Dual-Domain Adaptive Algorithm
(DDAA) from Appendix A of Kono, Yukawa, and Piotrowski, *Relaxed Zero-Forcing Beamformer under
Temporally-Correlated Interference* (`arXiv:2109.05342v1`).

## Main declarations

- **Uniform Linear Array and A-MMSE Beamformer (Section 5.1)**: `ulaSteeringVector`,
  `norm_ulaSteeringVector`, `approxMseObj`, `ammseBeamformer`, `ammseBeamformer_isUniqueMin`.
- **Dual-Domain Adaptive Algorithm (Appendix A)**: `ballProjDiff`, `add_ballProjDiff_mem`,
  `add_ballProjDiff_isMinDist`, `orthCompProjMatrix`, `orthCompProjMatrix_isHermitian`,
  `orthCompProjMatrix_idem`, `orthCompProjMatrix_mulVec_h₀`, `affineHyperplaneProjDiff`,
  `add_affineHyperplaneProjDiff_mem`, `add_affineHyperplaneProjDiff_isMinDist`,
  `ddaaDirection`, `ddaaStepScale`, `ddaaStepScale_nonneg`, `ddaaUpdate`,
  `ddaaUpdate_mem_distortionlessSet`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 5.1 (lines 1844--1846, 1977--1986): `ulaSteeringVector`, `norm_ulaSteeringVector`,
  `approxMseObj`, `ammseBeamformer`, `ammseBeamformer_isUniqueMin`.
- Appendix A (lines 2381--2447): `ballProjDiff`, `add_ballProjDiff_isMinDist`,
  `orthCompProjMatrix`, `affineHyperplaneProjDiff`, `add_affineHyperplaneProjDiff_isMinDist`,
  `ddaaDirection`, `ddaaStepScale`, `ddaaUpdate`, `ddaaUpdate_mem_distortionlessSet`.

## Formalization Notes

- Appendix A (line 2412) writes `w_kᴴ y(k)` in the numerator of `g_k^(1)`; under the
  conjugate-first inner product `⟪x, y⟫_𝕜 = xᴴ y`, `affineHyperplaneProjDiff` uses
  `⟪y, w⟫_𝕜 = yᴴ w` so that `w + affineHyperplaneProjDiff h₀ w y` lies on `H_k` and is the
  unique metric projection over `ℂ` as well as `ℝ`. See `README.md#formalization-notes`.
-/

public section

open Set
open scoped InnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2109_05342

section SectionFiveModels

/-- Uniform linear array (ULA) steering vector
`h(θ) = N⁻¹ᐟ² [1, exp(2π i (d / λ) cos θ), ..., exp(2π i (N - 1) (d / λ) cos θ)]ᵀ ∈ ℂᴺ`
for direction of arrival `θ` and spacing-to-wavelength ratio `dOverLam`. -/
noncomputable def ulaSteeringVector (N : ℕ) (dOverLam θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N =>
    (((Real.sqrt N : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.val : ℂ) *
        (dOverLam : ℂ) * (Real.cos θ : ℂ))

/-- Every ULA steering vector has unit Euclidean norm for `1 ≤ N`. -/
theorem norm_ulaSteeringVector {N : ℕ} (hN : 1 ≤ N) (dOverLam θ : ℝ) :
    ‖ulaSteeringVector N dOverLam θ‖ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hexp : ∀ n : Fin N,
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n.val : ℂ) *
        (dOverLam : ℂ) * (Real.cos θ : ℂ))‖ = 1 := fun n => by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n.val : ℂ) * (dOverLam : ℂ) * (Real.cos θ : ℂ) =
        ((2 * Real.pi * (n.val : ℝ) * dOverLam * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsq : ‖ulaSteeringVector N dOverLam θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [ulaSteeringVector, PiLp.toLp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, hexp, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [abs_inv, abs_of_pos (Real.sqrt_pos.mpr hNpos), inv_pow, hsqN,
      mul_inv_cancel₀ hNpos.ne']
  nlinarith [norm_nonneg (ulaSteeringVector N dOverLam θ)]

variable {𝕜 : Type*} [RCLike 𝕜] {N J : ℕ}

/-- Approximate MSE objective `Ĵ_MSE(w)` parameterized by estimated signal power `σ₀HatSq` and
estimated cross-correlations `cHat`. -/
noncomputable def approxMseObj (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (σ₀HatSq : ℝ) (cHat : Fin J → 𝕜) (w : EuclideanSpace 𝕜 (Fin N)) : ℝ :=
  RCLike.re (⟪w, R.toEuclideanLin w⟫_𝕜 +
    (σ₀HatSq : 𝕜) * (1 - ⟪w, h₀⟫_𝕜 - ⟪h₀, w⟫_𝕜) -
    ∑ j, (cHat j * ⟪w, hI j⟫_𝕜 + star (cHat j) * ⟪hI j, w⟫_𝕜))

/-- Approximate MMSE (A-MMSE) beamformer `w_A-MMSE = R⁻¹ (σ̂₀² h₀ + ∑ j, ĉ_j h_j)`. -/
noncomputable def ammseBeamformer (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (σ₀HatSq : ℝ) (cHat : Fin J → 𝕜) : EuclideanSpace 𝕜 (Fin N) :=
  R⁻¹.toEuclideanLin ((σ₀HatSq : 𝕜) • h₀ + ∑ j, cHat j • hI j)

/-- For `R.PosDef`, `ammseBeamformer` is the unique global minimizer of `approxMseObj` over all
`w ∈ EuclideanSpace 𝕜 (Fin N)`. -/
theorem ammseBeamformer_isUniqueMin {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (hI : Fin J → EuclideanSpace 𝕜 (Fin N))
    (σ₀HatSq : ℝ) (cHat : Fin J → 𝕜) :
    let wStar := ammseBeamformer R h₀ hI σ₀HatSq cHat
    (∀ w, approxMseObj R h₀ hI σ₀HatSq cHat wStar ≤ approxMseObj R h₀ hI σ₀HatSq cHat w) ∧
      (∀ w, approxMseObj R h₀ hI σ₀HatSq cHat w ≤ approxMseObj R h₀ hI σ₀HatSq cHat wStar →
        w = wStar) := by
  intro wStar
  let b : EuclideanSpace 𝕜 (Fin N) := (σ₀HatSq : 𝕜) • h₀ + ∑ j, cHat j • hI j
  have hRb : R.toEuclideanLin wStar = b := by
    ext i
    change (R *ᵥ (R⁻¹ *ᵥ b.ofLp)) i = b i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hquad : ∀ w : EuclideanSpace 𝕜 (Fin N),
      approxMseObj R h₀ hI σ₀HatSq cHat w =
        approxMseObj R h₀ hI σ₀HatSq cHat wStar +
          RCLike.re ⟪w - wStar, R.toEuclideanLin (w - wStar)⟫_𝕜 := by
    intro w
    have hlin : ∀ u : EuclideanSpace 𝕜 (Fin N),
        RCLike.re ((σ₀HatSq : 𝕜) * (1 - ⟪u, h₀⟫_𝕜 - ⟪h₀, u⟫_𝕜) -
          ∑ j, (cHat j * ⟪u, hI j⟫_𝕜 + star (cHat j) * ⟪hI j, u⟫_𝕜)) =
        σ₀HatSq - RCLike.re (⟪u, b⟫_𝕜 + ⟪b, u⟫_𝕜) := by
      intro u
      have hb_right : ⟪u, b⟫_𝕜 = (σ₀HatSq : 𝕜) * ⟪u, h₀⟫_𝕜 + ∑ j, cHat j * ⟪u, hI j⟫_𝕜 := by
        dsimp only [b]
        rw [inner_add_right, inner_smul_right, inner_sum]
        simp_rw [inner_smul_right]
      have hb_left : ⟪b, u⟫_𝕜 = (σ₀HatSq : 𝕜) * ⟪h₀, u⟫_𝕜 + ∑ j, star (cHat j) * ⟪hI j, u⟫_𝕜 := by
        dsimp only [b]
        rw [inner_add_left, inner_smul_left, sum_inner, RCLike.conj_ofReal]
        simp_rw [inner_smul_left, starRingEnd_apply]
      rw [hb_right, hb_left]
      have hid : (σ₀HatSq : 𝕜) * (1 - ⟪u, h₀⟫_𝕜 - ⟪h₀, u⟫_𝕜) -
          ∑ j, (cHat j * ⟪u, hI j⟫_𝕜 + star (cHat j) * ⟪hI j, u⟫_𝕜) =
          (σ₀HatSq : 𝕜) - (((σ₀HatSq : 𝕜) * ⟪u, h₀⟫_𝕜 + ∑ j, cHat j * ⟪u, hI j⟫_𝕜) +
            ((σ₀HatSq : 𝕜) * ⟪h₀, u⟫_𝕜 + ∑ j, star (cHat j) * ⟪hI j, u⟫_𝕜)) := by
        rw [Finset.sum_add_distrib]
        ring
      rw [hid, map_sub, RCLike.ofReal_re]
    have hdiff_R : ⟪w, R.toEuclideanLin w⟫_𝕜 =
        ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 + ⟪w - wStar, R.toEuclideanLin (w - wStar)⟫_𝕜 +
          (⟪w - wStar, b⟫_𝕜 + ⟪b, w - wStar⟫_𝕜) := by
      have hsymm : ⟪wStar, R.toEuclideanLin (w - wStar)⟫_𝕜 = ⟪b, w - wStar⟫_𝕜 := by
        rw [inner_toEuclideanLin_hermitian_conj hR.isHermitian, hRb, ← inner_conj_symm,
          starRingEnd_apply, star_star]
      conv_lhs => rw [(add_sub_cancel wStar w).symm]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hRb, hsymm]
      ring
    have hre_obj : ∀ u : EuclideanSpace 𝕜 (Fin N),
        approxMseObj R h₀ hI σ₀HatSq cHat u =
          RCLike.re ⟪u, R.toEuclideanLin u⟫_𝕜 + σ₀HatSq -
            RCLike.re (⟪u, b⟫_𝕜 + ⟪b, u⟫_𝕜) := fun u => by
      have hlin' := hlin u
      unfold approxMseObj
      simp only [map_sub, map_add] at hlin' ⊢
      linarith
    rw [hre_obj w, hre_obj wStar, hdiff_R, map_add, map_add]
    have hsub_b : ⟪w - wStar, b⟫_𝕜 + ⟪b, w - wStar⟫_𝕜 =
        (⟪w, b⟫_𝕜 + ⟪b, w⟫_𝕜) - (⟪wStar, b⟫_𝕜 + ⟪b, wStar⟫_𝕜) := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hsub_b]
    simp only [map_sub, map_add]
    ring
  refine ⟨fun w => ?_, fun w hle => ?_⟩
  · rw [hquad w, le_add_iff_nonneg_right, inner_toEuclideanLin_eq_dotProduct]
    exact (RCLike.nonneg_iff.mp (hR.posSemidef.dotProduct_mulVec_nonneg _)).1
  · by_contra hne
    have hdiff : (w - wStar).ofLp ≠ 0 := fun h => hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h))
    have hpos : 0 < RCLike.re ⟪w - wStar, R.toEuclideanLin (w - wStar)⟫_𝕜 := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact (RCLike.pos_iff.mp (hR.dotProduct_mulVec_pos hdiff)).1
    rw [hquad w] at hle
    linarith

end SectionFiveModels

section DualDomainAdaptiveAlgorithm

variable {𝕜 : Type*} [RCLike 𝕜] {N J : ℕ}

/-- Dual-domain residual `g_k^(2)(z) = P_{B_ε}(z) - z` onto the closed Euclidean squared-norm
ball `interferenceBall J ε` (eq. for `g_k^(2)` in Appendix A). -/
noncomputable def ballProjDiff (ε : ℝ) (z : EuclideanSpace 𝕜 (Fin J)) :
    EuclideanSpace 𝕜 (Fin J) :=
  if ε < ‖z‖ ^ 2 then ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z else 0

/-- For `0 ≤ ε`, `z + ballProjDiff ε z` belongs to `interferenceBall J ε`. -/
theorem add_ballProjDiff_mem {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace 𝕜 (Fin J)) :
    z + ballProjDiff ε z ∈ interferenceBall (𝕜 := 𝕜) J ε := by
  rw [mem_interferenceBall_iff]
  unfold ballProjDiff
  split_ifs with hgt
  · have hz_pos : 0 < ‖z‖ := by
      by_contra hle
      have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
      rw [hz0, zero_pow two_ne_zero] at hgt
      linarith
    have hsum : z + ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z =
        ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z := by
      conv_lhs => arg 1; rw [← one_smul 𝕜 z]
      rw [← add_smul]
      congr 1
      push_cast
      ring
    rw [hsum, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg ε) hz_pos.le),
      div_mul_cancel₀ _ hz_pos.ne', Real.sq_sqrt hε]
  · rw [add_zero]
    exact not_lt.mp hgt

/-- Metric projection optimality: for `0 ≤ ε`, `p = z + ballProjDiff ε z` is the unique nearest
point in `interferenceBall J ε` to `z`. -/
theorem add_ballProjDiff_isMinDist {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace 𝕜 (Fin J)) :
    let p := z + ballProjDiff ε z
    p ∈ interferenceBall (𝕜 := 𝕜) J ε ∧
      (∀ y ∈ interferenceBall (𝕜 := 𝕜) J ε, ‖z - p‖ ≤ ‖z - y‖) ∧
      (∀ y ∈ interferenceBall (𝕜 := 𝕜) J ε, ‖z - y‖ ≤ ‖z - p‖ → y = p) := by
  intro p
  refine ⟨add_ballProjDiff_mem hε z, ?_, ?_⟩
  · unfold p ballProjDiff
    split_ifs with hgt
    · have hz_pos : 0 < ‖z‖ := by
        by_contra hle
        have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
        rw [hz0, zero_pow two_ne_zero] at hgt
        linarith
      have hzp : z - (z + ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z) =
          ((1 - Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z := by
        rw [sub_add_cancel_left, ← neg_smul]
        congr 1; push_cast; ring
      have hsqrt_le : Real.sqrt ε ≤ ‖z‖ := by
        nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε]
      have hratio_le : Real.sqrt ε / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr hsqrt_le
      have hnorm_zp : ‖z - (z + ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z)‖ =
          ‖z‖ - Real.sqrt ε := by
        rw [hzp, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith), sub_mul, one_mul,
          div_mul_cancel₀ _ hz_pos.ne']
      intro y hy
      rw [mem_interferenceBall_iff] at hy
      have hy_norm : ‖y‖ ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le hy
      have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := norm_le_insert' z y
      linarith
    · intro y _
      simp [norm_nonneg]
  · unfold p ballProjDiff
    split_ifs with hgt
    · have hz_pos : 0 < ‖z‖ := by
        by_contra hle
        have hz0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
        rw [hz0, zero_pow two_ne_zero] at hgt
        linarith
      have hzp : z - (z + ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z) =
          ((1 - Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z := by
        rw [sub_add_cancel_left, ← neg_smul]
        congr 1; push_cast; ring
      have hsqrt_le : Real.sqrt ε ≤ ‖z‖ := by
        nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε]
      have hratio_le : Real.sqrt ε / ‖z‖ ≤ 1 := (div_le_one hz_pos).mpr hsqrt_le
      have hnorm_zp : ‖z - (z + ((Real.sqrt ε / ‖z‖ - 1 : ℝ) : 𝕜) • z)‖ =
          ‖z‖ - Real.sqrt ε := by
        rw [hzp, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by linarith), sub_mul, one_mul,
          div_mul_cancel₀ _ hz_pos.ne']
      intro y hy hle
      rw [mem_interferenceBall_iff] at hy
      have hy_norm : ‖y‖ ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le hy
      have htri : ‖z‖ ≤ ‖y‖ + ‖z - y‖ := norm_le_insert' z y
      have hy_eq_norm : ‖y‖ = Real.sqrt ε := by linarith
      have hzy_eq_norm : ‖z - y‖ = ‖z‖ - Real.sqrt ε := by linarith
      have hinner_sq : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re ⟪z, y⟫_𝕜 + ‖y‖ ^ 2 := by
        have h1 : ((‖z - y‖ ^ 2 : ℝ) : 𝕜) =
            ((‖z‖ ^ 2 : ℝ) : 𝕜) - ⟪z, y⟫_𝕜 - ⟪y, z⟫_𝕜 + ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
          push_cast
          simp only [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_sub_left, inner_sub_right]
          ring
        have hre := congrArg RCLike.re h1
        have hconj : RCLike.re ⟪y, z⟫_𝕜 = RCLike.re ⟪z, y⟫_𝕜 := by
          rw [← inner_conj_symm, RCLike.conj_re]
        simp only [RCLike.ofReal_re, map_add, map_sub, hconj] at hre
        linarith
      have hre_inner : RCLike.re ⟪z, y⟫_𝕜 = ‖z‖ * Real.sqrt ε := by
        rw [hzy_eq_norm, hy_eq_norm] at hinner_sq
        nlinarith
      have hdiff_sq : ‖y - ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z‖ ^ 2 = 0 := by
        have h1 : ((‖y - ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z‖ ^ 2 : ℝ) : 𝕜) =
            ((‖y‖ ^ 2 : ℝ) : 𝕜) -
              ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) * ⟪y, z⟫_𝕜 -
              ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) * ⟪z, y⟫_𝕜 +
              ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) ^ 2 * ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
          push_cast
          simp only [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_sub_left,
            inner_sub_right, inner_smul_left, inner_smul_right, map_div₀, RCLike.conj_ofReal]
          ring
        have hre := congrArg RCLike.re h1
        have hconj : RCLike.re ⟪y, z⟫_𝕜 = RCLike.re ⟪z, y⟫_𝕜 := by
          rw [← inner_conj_symm, RCLike.conj_re]
        have hre_term :
            RCLike.re (((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) ^ 2 * ((‖z‖ ^ 2 : ℝ) : 𝕜)) =
              (Real.sqrt ε / ‖z‖) ^ 2 * ‖z‖ ^ 2 := by
          norm_cast
        simp only [RCLike.ofReal_re, map_add, map_sub, RCLike.re_ofReal_mul, hconj] at hre
        rw [hre, hy_eq_norm, hre_inner, hre_term]
        field_simp [hz_pos.ne']
        ring
      have hy_eq : y = ((Real.sqrt ε / ‖z‖ : ℝ) : 𝕜) • z :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
      rw [hy_eq]
      conv_rhs => arg 1; rw [← one_smul 𝕜 z]
      rw [← add_smul]
      congr 1; push_cast; ring
    · intro y _ hle
      rw [add_zero, sub_self, norm_zero] at hle
      rw [add_zero]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm

/-- Orthogonal complement projector `Q = I - h₀ h₀ᴴ / ⟪h₀, h₀⟫_𝕜` onto `{h₀}⊥` (Appendix A). -/
noncomputable def orthCompProjMatrix (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  1 - (⟪h₀, h₀⟫_𝕜)⁻¹ • Matrix.of fun i i' => h₀ i * star (h₀ i')

/-- `orthCompProjMatrix h₀` is Hermitian. -/
theorem orthCompProjMatrix_isHermitian (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    (orthCompProjMatrix h₀).IsHermitian := by
  have hconj : star ⟪h₀, h₀⟫_𝕜 = ⟪h₀, h₀⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← starRingEnd_apply, map_pow, RCLike.conj_ofReal]
  unfold orthCompProjMatrix
  ext i i'
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hii : i = i'
  · subst hii
    simp [star_sub, star_mul, star_inv₀, mul_comm]
  · have hii' : i' ≠ i := Ne.symm hii
    simp [hii, hii', star_mul, star_inv₀, mul_comm]

/-- `orthCompProjMatrix h₀` is idempotent (`Q ^ 2 = Q`) whenever `h₀ ≠ 0`. -/
theorem orthCompProjMatrix_idem {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) :
    orthCompProjMatrix h₀ * orthCompProjMatrix h₀ = orthCompProjMatrix h₀ := by
  have hd : ⟪h₀, h₀⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hh₀
  have hsum : ∑ k : Fin N, h₀.ofLp k * star (h₀.ofLp k) = ⟪h₀, h₀⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  ext i i'
  simp only [orthCompProjMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
  have hrank : ∑ k : Fin N, (h₀.ofLp i * star (h₀.ofLp k)) * (h₀.ofLp k * star (h₀.ofLp i')) =
      ⟪h₀, h₀⟫_𝕜 * (h₀.ofLp i * star (h₀.ofLp i')) := by
    calc
      ∑ k : Fin N, (h₀.ofLp i * star (h₀.ofLp k)) * (h₀.ofLp k * star (h₀.ofLp i'))
        = (∑ k : Fin N, h₀.ofLp k * star (h₀.ofLp k)) * (h₀.ofLp i * star (h₀.ofLp i')) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ⟪h₀, h₀⟫_𝕜 * (h₀.ofLp i * star (h₀.ofLp i')) := by rw [hsum]
  by_cases hii : i = i'
  · subst hii
    simp only [↓reduceIte, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have hkron1 : ∑ k : Fin N, (if i = k then (1 : 𝕜) else 0) *
        ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i))) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i)) := by
      simp
    have hkron2 : ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
        (if k = i then (1 : 𝕜) else 0) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i)) := by
      simp
    have hkron3 : ∑ k : Fin N, (if i = k then (1 : 𝕜) else 0) * (if k = i then (1 : 𝕜) else 0) =
        (1 : 𝕜) := by
      simp
    have hquad : ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
        ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i))) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i)) := by
      calc
        ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
            ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i)))
          = ((⟪h₀, h₀⟫_𝕜)⁻¹ * (⟪h₀, h₀⟫_𝕜)⁻¹) *
              ∑ k : Fin N, (h₀.ofLp i * star (h₀.ofLp k)) * (h₀.ofLp k * star (h₀.ofLp i)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((⟪h₀, h₀⟫_𝕜)⁻¹ * (⟪h₀, h₀⟫_𝕜)⁻¹) * (⟪h₀, h₀⟫_𝕜 * (h₀.ofLp i * star (h₀.ofLp i))) := by
              rw [hrank]
        _ = (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i)) := by
              rw [← mul_assoc, mul_assoc (⟪h₀, h₀⟫_𝕜)⁻¹, inv_mul_cancel₀ hd, mul_one]
    rw [hkron1, hkron2, hkron3, hquad]
    ring
  · simp only [hii, ↓reduceIte, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have hkron1 : ∑ k : Fin N, (if i = k then (1 : 𝕜) else 0) *
        ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i'))) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i')) := by
      simp
    have hkron2 : ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
        (if k = i' then (1 : 𝕜) else 0) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i')) := by
      simp
    have hkron3 : ∑ k : Fin N, (if i = k then (1 : 𝕜) else 0) * (if k = i' then (1 : 𝕜) else 0) =
        (0 : 𝕜) := by
      simp [hii]
    have hquad : ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
        ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i'))) =
        (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i')) := by
      calc
        ∑ k : Fin N, ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp k))) *
            ((⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp k * star (h₀.ofLp i')))
          = ((⟪h₀, h₀⟫_𝕜)⁻¹ * (⟪h₀, h₀⟫_𝕜)⁻¹) *
              ∑ k : Fin N, (h₀.ofLp i * star (h₀.ofLp k)) * (h₀.ofLp k * star (h₀.ofLp i')) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => by ring
        _ = ((⟪h₀, h₀⟫_𝕜)⁻¹ * (⟪h₀, h₀⟫_𝕜)⁻¹) * (⟪h₀, h₀⟫_𝕜 * (h₀.ofLp i * star (h₀.ofLp i'))) := by
              rw [hrank]
        _ = (⟪h₀, h₀⟫_𝕜)⁻¹ * (h₀.ofLp i * star (h₀.ofLp i')) := by
              rw [← mul_assoc, mul_assoc (⟪h₀, h₀⟫_𝕜)⁻¹, inv_mul_cancel₀ hd, mul_one]
    rw [hkron1, hkron2, hkron3, hquad]
    ring

/-- `orthCompProjMatrix h₀` annihilates `h₀` (`Q h₀ = 0`) whenever `h₀ ≠ 0`. -/
theorem orthCompProjMatrix_mulVec_h₀ {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) :
    (orthCompProjMatrix h₀).toEuclideanLin h₀ = 0 := by
  have hd : ⟪h₀, h₀⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hh₀
  have hsum : ∑ j : Fin N, star (h₀.ofLp j) * h₀.ofLp j = ⟪h₀, h₀⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  ext i
  simp only [orthCompProjMatrix, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, PiLp.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow : ∑ j : Fin N, h₀.ofLp i * star (h₀.ofLp j) * h₀.ofLp j = h₀.ofLp i * ⟪h₀, h₀⟫_𝕜 := by
    calc
      ∑ j : Fin N, h₀.ofLp i * star (h₀.ofLp j) * h₀.ofLp j
        = h₀.ofLp i * ∑ j : Fin N, star (h₀.ofLp j) * h₀.ofLp j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
      _ = h₀.ofLp i * ⟪h₀, h₀⟫_𝕜 := by rw [hsum]
  rw [hrow, mul_comm (h₀.ofLp i), ← mul_assoc, inv_mul_cancel₀ hd, one_mul, sub_self]

/-- Primal-domain affine projection step
`g_k^(1) = P_{C ∩ H_k}(w) - w = -(⟪y, w⟫_𝕜 / ⟪y, Q y⟫_𝕜) • (Q y)` (Appendix A). -/
noncomputable def affineHyperplaneProjDiff (h₀ w y : EuclideanSpace 𝕜 (Fin N)) :
    EuclideanSpace 𝕜 (Fin N) :=
  let Qy := (orthCompProjMatrix h₀).toEuclideanLin y;
  -(⟪y, w⟫_𝕜 / ⟪y, Qy⟫_𝕜) • Qy

/-- `affineHyperplaneProjDiff` is orthogonal to `h₀` whenever `h₀ ≠ 0`. -/
theorem inner_affineHyperplaneProjDiff_h₀ {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0)
    (w y : EuclideanSpace 𝕜 (Fin N)) :
    ⟪affineHyperplaneProjDiff h₀ w y, h₀⟫_𝕜 = 0 := by
  unfold affineHyperplaneProjDiff
  dsimp only
  rw [inner_smul_left, ← inner_conj_symm ((orthCompProjMatrix h₀).toEuclideanLin y) h₀]
  simp only [starRingEnd_apply]
  rw [← inner_toEuclideanLin_hermitian_conj (orthCompProjMatrix_isHermitian h₀) y h₀,
    orthCompProjMatrix_mulVec_h₀ hh₀, inner_zero_right, mul_zero]

/-- For `w ∈ DistortionlessSet h₀` and `(orthCompProjMatrix h₀).toEuclideanLin y ≠ 0`,
`w + affineHyperplaneProjDiff h₀ w y` lies in `DistortionlessSet h₀ ∩ {u | ⟪u, y⟫_𝕜 = 0}` and is the
unique nearest point in that affine intersection to `w`. -/
theorem add_affineHyperplaneProjDiff_isMinDist {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0)
    {w y : EuclideanSpace 𝕜 (Fin N)} (hw : w ∈ DistortionlessSet h₀)
    (hQy : (orthCompProjMatrix h₀).toEuclideanLin y ≠ 0) :
    let S := {u ∈ DistortionlessSet h₀ | ⟪u, y⟫_𝕜 = 0}
    let p := w + affineHyperplaneProjDiff h₀ w y
    p ∈ S ∧ (∀ u ∈ S, ‖w - p‖ ≤ ‖w - u‖) ∧ (∀ u ∈ S, ‖w - u‖ ≤ ‖w - p‖ → u = p) := by
  intro S p
  set Q := orthCompProjMatrix h₀
  have hQ_idem : Q * Q = Q := orthCompProjMatrix_idem hh₀
  have hQ_herm : Q.IsHermitian := orthCompProjMatrix_isHermitian h₀
  have hQy_inner : ⟪y, Q.toEuclideanLin y⟫_𝕜 = ((‖Q.toEuclideanLin y‖ ^ 2 : ℝ) : 𝕜) := by
    have hQQ : (Q * Q).toEuclideanLin y = Q.toEuclideanLin (Q.toEuclideanLin y) := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    conv_lhs => rw [← hQ_idem, hQQ]
    rw [inner_toEuclideanLin_hermitian_conj hQ_herm, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
      ← starRingEnd_apply, map_pow, RCLike.conj_ofReal]
    push_cast
    rfl
  have hden_ne : ⟪y, Q.toEuclideanLin y⟫_𝕜 ≠ 0 := by
    rw [hQy_inner]
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hQy)
  have hp_mem : p ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_distortionlessSet_iff, inner_add_left, (mem_distortionlessSet_iff h₀ w).mp hw,
        inner_affineHyperplaneProjDiff_h₀ hh₀ w y, add_zero]
    · have hinner_swap : ⟪(orthCompProjMatrix h₀).toEuclideanLin y, y⟫_𝕜 =
          ⟪y, (orthCompProjMatrix h₀).toEuclideanLin y⟫_𝕜 := by
        change ⟪Q.toEuclideanLin y, y⟫_𝕜 = ⟪y, Q.toEuclideanLin y⟫_𝕜
        rw [← inner_conj_symm (Q.toEuclideanLin y) y, starRingEnd_apply]
        symm
        exact inner_toEuclideanLin_hermitian_conj hQ_herm y y
      have hconj_den : starRingEnd 𝕜 ⟪y, (orthCompProjMatrix h₀).toEuclideanLin y⟫_𝕜 =
          ⟪y, (orthCompProjMatrix h₀).toEuclideanLin y⟫_𝕜 := by
        change starRingEnd 𝕜 ⟪y, Q.toEuclideanLin y⟫_𝕜 = ⟪y, Q.toEuclideanLin y⟫_𝕜
        rw [hQy_inner, RCLike.conj_ofReal]
      simp only [p, affineHyperplaneProjDiff, inner_add_left, inner_smul_left, map_neg, map_div₀,
        inner_conj_symm, hinner_swap, hconj_den]
      change ⟪w, y⟫_𝕜 + -(⟪w, y⟫_𝕜 / ⟪y, Q.toEuclideanLin y⟫_𝕜) * ⟪y, Q.toEuclideanLin y⟫_𝕜 = 0
      rw [neg_mul, div_mul_cancel₀ _ hden_ne, add_neg_cancel]
  have horth : ∀ u ∈ S, ⟪u - p, p - w⟫_𝕜 = 0 := by
    intro u hu
    have hu_h₀ : ⟪u - p, h₀⟫_𝕜 = 0 := by
      rw [inner_sub_left, (mem_distortionlessSet_iff h₀ u).mp hu.1,
        (mem_distortionlessSet_iff h₀ p).mp hp_mem.1, sub_self]
    have hu_y : ⟪u - p, y⟫_𝕜 = 0 := by
      rw [inner_sub_left, hu.2, hp_mem.2, sub_self]
    have hu_Qy : ⟪u - p, Q.toEuclideanLin y⟫_𝕜 = 0 := by
      rw [inner_toEuclideanLin_hermitian_conj hQ_herm]
      have hQ_up : Q.toEuclideanLin (u - p) = u - p := by
        ext i
        simp only [Q, orthCompProjMatrix, Matrix.toLpLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.of_apply]
        have hsum : ∑ j : Fin N, h₀.ofLp i * star (h₀.ofLp j) * (u - p).ofLp j =
            h₀.ofLp i * ⟪h₀, u - p⟫_𝕜 := by
          calc
            ∑ j : Fin N, h₀.ofLp i * star (h₀.ofLp j) * (u - p).ofLp j
              = h₀.ofLp i * ∑ j : Fin N, star (h₀.ofLp j) * (u - p).ofLp j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ => by ring
            _ = h₀.ofLp i * ⟪h₀, u - p⟫_𝕜 := by
                  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
                  refine congrArg (h₀.ofLp i * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
        have hh₀_up : ⟪h₀, u - p⟫_𝕜 = 0 := by
          rw [← inner_conj_symm, hu_h₀, map_zero]
        rw [hsum, hh₀_up]
        ring
      rw [hQ_up, ← inner_conj_symm, hu_y, map_zero, star_zero]
    have hpw : p - w = affineHyperplaneProjDiff h₀ w y := add_sub_cancel_left w _
    rw [hpw, affineHyperplaneProjDiff, inner_smul_right, hu_Qy, mul_zero]
  have hpyth : ∀ u ∈ S, ‖w - u‖ ^ 2 = ‖w - p‖ ^ 2 + ‖u - p‖ ^ 2 := by
    intro u hu
    have h1 : ((‖w - u‖ ^ 2 : ℝ) : 𝕜) =
        ((‖w - p‖ ^ 2 : ℝ) : 𝕜) + ((‖u - p‖ ^ 2 : ℝ) : 𝕜) := by
      have hdecomp : w - u = (w - p) - (u - p) := by abel
      rw [hdecomp]
      push_cast
      simp only [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), inner_sub_left, inner_sub_right]
      have hwp : w - p = -(p - w) := (neg_sub p w).symm
      have hr : ⟪w - p, u - p⟫_𝕜 = 0 := by
        rw [← inner_conj_symm, hwp, inner_neg_right, horth u hu, neg_zero, map_zero]
      have hl : ⟪u - p, w - p⟫_𝕜 = 0 := by
        rw [hwp, inner_neg_right, horth u hu, neg_zero]
      have hr' : ⟪w, u⟫_𝕜 - ⟪p, u⟫_𝕜 - (⟪w, p⟫_𝕜 - ⟪p, p⟫_𝕜) = 0 := by
        simpa only [inner_sub_left, inner_sub_right] using hr
      have hl' : ⟪u, w⟫_𝕜 - ⟪p, w⟫_𝕜 - (⟪u, p⟫_𝕜 - ⟪p, p⟫_𝕜) = 0 := by
        simpa only [inner_sub_left, inner_sub_right] using hl
      linear_combination -hr' - hl'
    exact_mod_cast h1
  refine ⟨hp_mem, fun u hu => ?_, fun u hu hle => ?_⟩
  · have hsq : ‖w - p‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
      rw [hpyth u hu]; linarith [sq_nonneg ‖u - p‖]
    nlinarith [norm_nonneg (w - p), norm_nonneg (w - u)]
  · have hsq : ‖w - u‖ ^ 2 ≤ ‖w - p‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hpyth u hu] at hsq
    have hup0 : ‖u - p‖ = 0 := by nlinarith [sq_nonneg ‖u - p‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hup0)

/-- Combined primal-dual DDAA update direction
`g_k = α_k g_k^(1) + (1 - α_k) Q H̃_I g_k^(2)` (Appendix A). -/
noncomputable def ddaaDirection (h₀ w y : EuclideanSpace 𝕜 (Fin N))
    (HtildeI : Matrix (Fin N) (Fin J) 𝕜) (ε α : ℝ) : EuclideanSpace 𝕜 (Fin N) :=
  let g₁ := affineHyperplaneProjDiff h₀ w y
  let g₂ := ballProjDiff ε (WithLp.toLp 2 (HtildeIᴴ *ᵥ w.ofLp))
  (α : 𝕜) • g₁ + ((1 - α : ℝ) : 𝕜) •
    ((orthCompProjMatrix h₀).toEuclideanLin (HtildeI.toEuclideanLin g₂))

/-- Adaptive step normalization factor `η_k` in DDAA (Appendix A). -/
noncomputable def ddaaStepScale (h₀ w y : EuclideanSpace 𝕜 (Fin N))
    (HtildeI : Matrix (Fin N) (Fin J) 𝕜) (ε α : ℝ) : ℝ :=
  let g₁ := affineHyperplaneProjDiff h₀ w y
  let g₂ := ballProjDiff ε (WithLp.toLp 2 (HtildeIᴴ *ᵥ w.ofLp))
  let g := ddaaDirection h₀ w y HtildeI ε α
  if g = 0 then 1 else (α * ‖g₁‖ ^ 2 + (1 - α) * ‖g₂‖ ^ 2) / ‖g‖ ^ 2

/-- `ddaaStepScale` is always nonnegative for `α ∈ [0, 1]`. -/
theorem ddaaStepScale_nonneg (h₀ w y : EuclideanSpace 𝕜 (Fin N))
    (HtildeI : Matrix (Fin N) (Fin J) 𝕜) (ε : ℝ) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    0 ≤ ddaaStepScale h₀ w y HtildeI ε α := by
  unfold ddaaStepScale
  dsimp only
  split_ifs
  · exact zero_le_one
  · have h1 : 0 ≤ α * ‖affineHyperplaneProjDiff h₀ w y‖ ^ 2 := mul_nonneg hα.1 (sq_nonneg _)
    have h2 : 0 ≤ (1 - α) * ‖ballProjDiff ε (WithLp.toLp 2 (HtildeIᴴ *ᵥ w.ofLp))‖ ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg _)
    exact div_nonneg (add_nonneg h1 h2) (sq_nonneg _)

/-- Single-step DDAA update `w_{k+1} = w_k + λ_{w,k} η_k g_k` (Appendix A). -/
noncomputable def ddaaUpdate (h₀ w y : EuclideanSpace 𝕜 (Fin N))
    (HtildeI : Matrix (Fin N) (Fin J) 𝕜) (ε α lamW : ℝ) : EuclideanSpace 𝕜 (Fin N) :=
  w + ((lamW * ddaaStepScale h₀ w y HtildeI ε α : ℝ) : 𝕜) •
    ddaaDirection h₀ w y HtildeI ε α

/-- Every DDAA update preserves membership in `DistortionlessSet h₀` whenever `h₀ ≠ 0`. -/
theorem ddaaUpdate_mem_distortionlessSet {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0)
    {w : EuclideanSpace 𝕜 (Fin N)} (hw : w ∈ DistortionlessSet h₀)
    (y : EuclideanSpace 𝕜 (Fin N)) (HtildeI : Matrix (Fin N) (Fin J) 𝕜)
    (ε α lamW : ℝ) :
    ddaaUpdate h₀ w y HtildeI ε α lamW ∈ DistortionlessSet h₀ := by
  rw [mem_distortionlessSet_iff]
  unfold ddaaUpdate ddaaDirection
  have hQ_orth : ∀ v : EuclideanSpace 𝕜 (Fin N),
      ⟪(orthCompProjMatrix h₀).toEuclideanLin v, h₀⟫_𝕜 = 0 := fun v => by
    rw [← inner_conj_symm, inner_toEuclideanLin_hermitian_conj (orthCompProjMatrix_isHermitian h₀),
      orthCompProjMatrix_mulVec_h₀ hh₀, inner_zero_right, star_zero, map_zero]
  rw [inner_add_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
    (mem_distortionlessSet_iff h₀ w).mp hw, inner_affineHyperplaneProjDiff_h₀ hh₀ w y, hQ_orth]
  simp

end DualDomainAdaptiveAlgorithm

end Papers.arxiv_2109_05342
