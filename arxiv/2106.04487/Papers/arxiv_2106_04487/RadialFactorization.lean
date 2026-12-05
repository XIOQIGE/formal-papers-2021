module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.RadialCompression
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerLaplace
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# 3D Electrostatic Multipole Bridge, Laurent-Polynomial ODE, and Exponential Decomposition

Formalizes the 3D Legendre bridge and classical electrostatic multipole and spherical harmonic
addition theorems (Section 3.3, Eqs. (4)–(5)), the Laurent-polynomial ODE derivative and rational
matrix-rank radial compression algorithm (Section A.4), and the explicit rank-2 radial
factorization of the 3D exponential kernel `K(r) = e^{-r}` at truncation order `p = 7` and
degrees `k = 0, 1, 2` (Table 2) of Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*
(`arXiv:2106.04487v1`).

## Main declarations

* `Papers.arxiv_2106_04487.legendreEval`,
  `Papers.arxiv_2106_04487.gegenbauerEval_three_eq_legendreEval`,
  `Papers.arxiv_2106_04487.additionNormConst_three`,
  `Papers.arxiv_2106_04487.electrostatic_multipole_expansion`,
  `Papers.arxiv_2106_04487.sphericalHarmonicAtArea3`,
  `Papers.arxiv_2106_04487.legendreEval_cosAngle_eq_sum_sphericalHarmonicAt`,
  `Papers.arxiv_2106_04487.legendreEval_cosAngle_eq_area_sum`: Legendre evaluation, 3D
  Gegenbauer specialization `C_k^{(1/2)} = P_k`, classical `1 / ‖u - v‖` multipole series for
  all `‖u‖ < ‖v‖`, and 3D spherical harmonic addition formulas.
* `Papers.arxiv_2106_04487.laurentDeriv`, `Papers.arxiv_2106_04487.laurentEval`,
  `Papers.arxiv_2106_04487.deriv_laurent_eval₂`,
  `Papers.arxiv_2106_04487.odeLaurentCoeff`,
  `Papers.arxiv_2106_04487.iteratedDeriv_eq_odeLaurentCoeff`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_of_matrix_rank_le`: formal derivative and
  evaluation of real Laurent polynomials, iterated ODE multiplier recurrence for `K'(r) = q(r)K(r)`,
  and rational column-space rank bound for separable radial expansions.
* `Papers.arxiv_2106_04487.table2F`, `Papers.arxiv_2106_04487.table2G`,
  `Papers.arxiv_2106_04487.radialGegenbauerPartial_exp_three_seven`,
  `Papers.arxiv_2106_04487.hasRadialRankAtMost_exp_three_seven`: exact 2-term radial
  factorization for `K(r) = e^{-r}` (`d = 3`, `p = 7`, `k ≤ 2`).

## Source correspondence

* Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*, `arXiv:2106.04487v1`
  (`neurips_2021.tex`):
  - Section 3.3, `\label{eq:electro}` (lines 289–300): `legendreEval`,
    `gegenbauerEval_three_eq_legendreEval`, `electrostatic_multipole_expansion`.
  - Section 3.3, `\label{eq:spheradditiontheorem}` (lines 301–308): `additionNormConst_three`,
    `sphericalHarmonicAtArea3`, `legendreEval_cosAngle_eq_sum_sphericalHarmonicAt`,
    `legendreEval_cosAngle_eq_area_sum`.
  - Section A.4, `\label{sec:rankradial}` (lines 1242–1256): `laurentDeriv`, `laurentEval`,
    `deriv_laurent_eval₂`, `odeLaurentCoeff`, `iteratedDeriv_eq_odeLaurentCoeff`,
    `hasRadialRankAtMost_of_matrix_rank_le`.
  - Section A.4, `\label{table:exp_decomp}` (lines 1195–1231): `table2F`, `table2G`,
    `radialGegenbauerPartial_exp_three_seven`, `hasRadialRankAtMost_exp_three_seven`.

## Source notes

* In `neurips_2021.tex` line 1229, the caption of Table 2 (`\label{table:exp_decomp}`) omits the
  common prefactor `r'^k / r^{k+1}` from `\mathcal{K}^{(k)}_7(r', r) = F_{k,1} G_{k,1} +
  F_{k,2} G_{k,2}` (and mixes 1-based caption indices `F_{k,1}, F_{k,2}` with the 0-based table
  header `i = 0, i = 1`). `radialGegenbauerPartial_exp_three_seven` restores the exact prefactor
  `r'^k / r^{k+1}`.
-/

public section

open Finset
open scoped RealInnerProductSpace Nat ComplexConjugate Topology

namespace Papers.arxiv_2106_04487

section LegendreAndElectrostatic

/-- Pointwise evaluation `P_k(x)` of the `k`-th Legendre polynomial `C_k^{(1/2)}(x)` at `x : ℝ`. -/
noncomputable def legendreEval (k : ℕ) (x : ℝ) : ℝ :=
  gegenbauerEval 3 k x

/-- Unfolding equation for `legendreEval`. -/
theorem legendreEval_def (k : ℕ) (x : ℝ) :
    legendreEval k x = gegenbauerEval 3 k x := by
  rfl

/-- In three ambient dimensions, Gegenbauer evaluation coincides with Legendre evaluation:
`C_k^{(1/2)}(x) = P_k(x)`. -/
theorem gegenbauerEval_three_eq_legendreEval (k : ℕ) (x : ℝ) :
    gegenbauerEval 3 k x = legendreEval k x := by
  rfl

/-- Value of the degree-`0` Legendre polynomial `P_0(x) = 1`. -/
@[simp]
theorem legendreEval_zero (x : ℝ) : legendreEval 0 x = 1 := by
  rw [← gegenbauerEval_three_eq_legendreEval, gegenbauerEval_zero]

/-- Value of the degree-`1` Legendre polynomial `P_1(x) = x`. -/
@[simp]
theorem legendreEval_one (x : ℝ) : legendreEval 1 x = x := by
  rw [← gegenbauerEval_three_eq_legendreEval, gegenbauerEval_one, alphaOfDim_def]
  norm_num

/-- Value of the degree-`2` Legendre polynomial `P_2(x) = (3/2) x^2 - 1/2`. -/
@[simp]
theorem legendreEval_two (x : ℝ) : legendreEval 2 x = (3 / 2 : ℝ) * x ^ 2 - 2⁻¹ := by
  rw [← gegenbauerEval_three_eq_legendreEval, gegenbauerEval_def, alphaOfDim_def,
    show (((3 : ℕ) : ℝ) - 2) / 2 = (1 / 2 : ℝ) by norm_num, Polynomial.gegenbauerPoly_half_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_div]

/-- Normalization constant `Z_k^{(1/2)} = 1 / (2k + 1)` in three dimensions. -/
theorem additionNormConst_three (k : ℕ) :
    additionNormConst 3 k = 1 / (2 * (k : ℝ) + 1) := by
  rw [additionNormConst_def, harmonicDim_three, show k + 3 - 3 = k by omega, Nat.choose_self]
  push_cast
  rfl

/-- **Classical 3D electrostatic multipole expansion**: for `u, v : EuclideanSpace ℝ (Fin 3)` with
`v ≠ 0` and `‖u‖ < ‖v‖`, the series `\sum_{k=0}^\infty r⁻¹ (r'/r)^k P_k(\cos \gamma)` converges
unconditionally to `‖u - v‖⁻¹`. -/
theorem electrostatic_multipole_expansion (u v : EuclideanSpace ℝ (Fin 3))
    (hv : v ≠ 0) (huv : ‖u‖ < ‖v‖) :
    let cosGamma : ℝ := if ‖u‖ = 0 then 0 else ⟪u, v⟫ / (‖u‖ * ‖v‖)
    HasSum (fun k : ℕ ↦ ‖v‖⁻¹ * (‖u‖ / ‖v‖) ^ k * legendreEval k cosGamma) ‖u - v‖⁻¹ := by
  intro cosGamma
  have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := ‖u‖ / ‖v‖
  have ht_nonneg : 0 ≤ t := div_nonneg (norm_nonneg u) hr_pos.le
  have ht_lt : t < 1 := (div_lt_one hr_pos).mpr huv
  have hcos_mem : cosGamma ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [cosGamma]
    split_ifs with hu0
    · exact ⟨by norm_num, by norm_num⟩
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hden_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hr_pos
      have habs : |⟪u, v⟫ / (‖u‖ * ‖v‖)| ≤ 1 := by
        rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
        exact abs_real_inner_le_norm u v
      exact abs_le.mp habs
  let θ : ℝ := Real.arccos cosGamma
  have hcosθ : Real.cos θ = cosGamma := Real.cos_arccos hcos_mem.1 hcos_mem.2
  let z₁ : ℂ := (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let z₂ : ℂ := (t : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))
  have hz₁_norm : ‖z₁‖ = t := by
    have he1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I θ
    rw [norm_mul, Complex.norm_of_nonneg ht_nonneg, he1, mul_one]
  have hz₂_norm : ‖z₂‖ = t := by
    have he2 : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    rw [norm_mul, Complex.norm_of_nonneg ht_nonneg, he2, mul_one]
  have hz₁_lt : ‖z₁‖ < 1 := hz₁_norm.symm ▸ ht_lt
  have hz₂_lt : ‖z₂‖ < 1 := hz₂_norm.symm ▸ ht_lt
  have hmc (n : ℕ) :
      ((Ring.multichoose (1 / 2 : ℝ) n : ℝ) : ℂ) = Ring.multichoose (1 / 2 : ℂ) n := by
    simpa using Ring.map_multichoose Complex.ofRealHom (1 / 2 : ℝ) n
  let f : ℕ → ℂ := fun a ↦ ((Ring.multichoose (1 / 2 : ℝ) a : ℝ) : ℂ) * z₁ ^ a
  let g : ℕ → ℂ := fun b ↦ ((Ring.multichoose (1 / 2 : ℝ) b : ℝ) : ℂ) * z₂ ^ b
  have hf_has : HasSum f (1 / (1 - z₁) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := (1 / 2 : ℂ)) hz₁_lt
    dsimp only [f]
    simp_rw [hmc]
    exact h
  have hg_has : HasSum g (1 / (1 - z₂) ^ (1 / 2 : ℂ)) := by
    have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := (1 / 2 : ℂ)) hz₂_lt
    dsimp only [g]
    simp_rw [hmc]
    exact h
  have hf_norm : Summable fun a ↦ ‖f a‖ := by
    exact summable_norm_iff.mpr
      ((TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one
        (𝕂 := ℂ) (r := 1 / 2) (q := z₁) (by norm_num)).mpr hz₁_lt)
  have hg_norm : Summable fun b ↦ ‖g b‖ := by
    exact summable_norm_iff.mpr
      ((TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one
        (𝕂 := ℂ) (r := 1 / 2) (q := z₂) (by norm_num)).mpr hz₂_lt)
  have hprod :
      HasSum (fun n : ℕ ↦ ∑ k ∈ range (n + 1), f k * g (n - k))
        ((1 / (1 - z₁) ^ (1 / 2 : ℂ)) * (1 / (1 - z₂) ^ (1 / 2 : ℂ))) := by
    simpa [hf_has.tsum_eq, hg_has.tsum_eq] using
      hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  let w : ℂ := 1 - z₁
  have hstar_z₁ : star z₁ = z₂ := by
    dsimp only [z₁, z₂]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I]
    ring
  have h1mz₂ : 1 - z₂ = star w := by
    dsimp only [w]
    rw [star_sub, star_one, hstar_z₁]
  have hw_re : w.re = 1 - t * cosGamma := by
    dsimp only [w, z₁]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
    simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hcosθ]
  have hw_im : w.im = -(t * Real.sin θ) := by
    dsimp only [w, z₁]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
    simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sin_ofReal_re]
  have hw_re_pos : 0 < w.re := by
    rw [hw_re]
    nlinarith [hcos_mem.2]
  have hw_slit : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hw_re_pos)
  have hw_arg : w.arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hw_slit
  have hconj_pow : (star w) ^ (1 / 2 : ℂ) = star (w ^ (1 / 2 : ℂ)) := by
    have h := Complex.conj_cpow w (1 / 2 : ℂ) hw_arg
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hhalf] at h
    rw [Complex.star_def]
    exact h
  have hmul_pow :
      w ^ (1 / 2 : ℂ) * (star w) ^ (1 / 2 : ℂ) = ((‖w‖ : ℝ) : ℂ) := by
    rw [hconj_pow, Complex.star_def, Complex.mul_conj']
    have hsq : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
      rw [show (1 / 2 : ℂ) = ((2 : ℂ)⁻¹) by norm_num]
      exact Complex.cpow_nat_inv_pow w (by norm_num)
    have hnorm_sq : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by
      calc ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖(w ^ (1 / 2 : ℂ)) ^ (2 : ℕ)‖ := (norm_pow _ 2).symm
        _ = ‖w‖ := by rw [hsq]
    rw [← Complex.ofReal_pow, hnorm_sq]
  have hnorm_w : ‖w‖ = Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma) := by
    have hnorm_sq : ‖w‖ ^ 2 = 1 + epsOfAngle ‖u‖ ‖v‖ cosGamma := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, epsOfAngle_def]
      dsimp only [t]
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      rw [hcosθ] at hcs
      calc (1 - ‖u‖ / ‖v‖ * cosGamma) * (1 - ‖u‖ / ‖v‖ * cosGamma) +
            (-(‖u‖ / ‖v‖ * Real.sin θ)) * (-(‖u‖ / ‖v‖ * Real.sin θ))
          = 1 - 2 * (‖u‖ / ‖v‖) * cosGamma +
              (‖u‖ / ‖v‖) ^ 2 * (cosGamma ^ 2 + Real.sin θ ^ 2) := by ring
        _ = 1 - 2 * (‖u‖ / ‖v‖) * cosGamma + (‖u‖ / ‖v‖) ^ 2 * 1 := by rw [hcs]
        _ = 1 + (‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ - 2 * cosGamma) := by ring
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg w)]
  have hrhs_eq :
      (1 / (1 - z₁) ^ (1 / 2 : ℂ)) * (1 / (1 - z₂) ^ (1 / 2 : ℂ)) =
        (((Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma))⁻¹ : ℝ) : ℂ) := by
    rw [show (1 - z₁) = w from rfl, h1mz₂, one_div_mul_one_div, hmul_pow, hnorm_w,
      one_div, Complex.ofReal_inv]
  rw [hrhs_eq] at hprod
  have hre : HasSum (fun n : ℕ ↦ (∑ k ∈ range (n + 1), f k * g (n - k)).re)
      (Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma))⁻¹ := by
    simpa [Complex.ofReal_re] using Complex.reCLM.hasSum hprod
  have hterm_eq : ∀ n : ℕ,
      (∑ k ∈ range (n + 1), f k * g (n - k)).re = t ^ n * legendreEval n cosGamma := by
    intro n
    rw [Complex.re_sum]
    have hinner : ∀ k ∈ range (n + 1),
        (f k * g (n - k)).re =
          t ^ n * (Ring.choose ((k : ℝ) + (1 / 2 : ℝ) - 1) k *
            Ring.choose (((n - k : ℕ) : ℝ) + (1 / 2 : ℝ) - 1) (n - k) *
            Real.cos (((n : ℤ) - 2 * (k : ℤ)) * θ)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hz1k : z₁ ^ k = (t : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) := by
        dsimp only [z₁]
        rw [mul_pow, ← Complex.exp_nat_mul]
      have hz2nk : z₂ ^ (n - k) =
          (t : ℂ) ^ (n - k) * Complex.exp (((n - k : ℕ) : ℂ) * (-(Complex.I * (θ : ℂ)))) := by
        dsimp only [z₂]
        rw [mul_pow, ← Complex.exp_nat_mul]
      have ht_pow : (t : ℂ) ^ k * (t : ℂ) ^ (n - k) = (t : ℂ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have hexp_eq :
          Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (((n - k : ℕ) : ℂ) * (-(Complex.I * (θ : ℂ)))) =
            Complex.exp (((((2 * (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        rw [Nat.cast_sub hkn]
        ring
      have hfk_mul :
          f k * g (n - k) =
            ((Ring.multichoose (1 / 2 : ℝ) k * Ring.multichoose (1 / 2 : ℝ) (n - k) *
                t ^ n : ℝ) : ℂ) *
              Complex.exp (((((2 * (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [f, g]
        calc ((Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) * z₁ ^ k *
              (((Ring.multichoose (1 / 2 : ℝ) (n - k) : ℝ) : ℂ) * z₂ ^ (n - k))
            = (((Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) *
                ((Ring.multichoose (1 / 2 : ℝ) (n - k) : ℝ) : ℂ)) *
                (z₁ ^ k * z₂ ^ (n - k)) := by ring
          _ = (((Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) *
                ((Ring.multichoose (1 / 2 : ℝ) (n - k) : ℝ) : ℂ)) *
                (((t : ℂ) ^ k * (t : ℂ) ^ (n - k)) *
                  (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
                    Complex.exp (((n - k : ℕ) : ℂ) * (-(Complex.I * (θ : ℂ)))))) := by
              rw [hz1k, hz2nk]; ring
          _ = ((Ring.multichoose (1 / 2 : ℝ) k * Ring.multichoose (1 / 2 : ℝ) (n - k) *
                t ^ n : ℝ) : ℂ) *
                Complex.exp (((((2 * (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
              rw [ht_pow, hexp_eq]
              push_cast
              ring
      rw [hfk_mul, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hcos_neg :
          Real.cos ((((2 * (k : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) =
            Real.cos ((((n : ℤ) - 2 * (k : ℤ)) : ℝ) * θ) := by
        rw [← Real.cos_neg]
        congr 1
        push_cast
        ring
      rw [hcos_neg, Ring.multichoose_eq (1 / 2 : ℝ) k, Ring.multichoose_eq (1 / 2 : ℝ) (n - k),
        add_comm (1 / 2 : ℝ) (k : ℝ), add_comm (1 / 2 : ℝ) ((n - k : ℕ) : ℝ)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      ← Polynomial.gegenbauerPoly_eval_cos_eq_sum (1 / 2 : ℝ) n θ, hcosθ]
    have hgegen :
        (Polynomial.gegenbauerPoly ℝ (1 / 2 : ℝ) n).eval cosGamma = legendreEval n cosGamma := by
      rw [← gegenbauerEval_three_eq_legendreEval, gegenbauerEval_def, alphaOfDim_def]
      norm_num
    rw [hgegen]
  simp_rw [hterm_eq] at hre
  have hscaled := hre.mul_left ‖v‖⁻¹
  have hnorm_sub := (norm_sub_eq_mul_sqrt_one_add_eps u v hv).2
  have hinv_eq : ‖v‖⁻¹ * (Real.sqrt (1 + epsOfAngle ‖u‖ ‖v‖ cosGamma))⁻¹ = ‖u - v‖⁻¹ := by
    rw [hnorm_sub, mul_inv_rev, mul_comm]
  rw [hinv_eq] at hscaled
  simpa [mul_assoc, t] using hscaled

/-- Area-normalized 3D spherical harmonic `(4π)^{-1/2} Y_k^h(x)` for `x : EuclideanSpace ℝ (Fin 3)`.
-/
noncomputable def sphericalHarmonicAtArea3 (k : ℕ) (h : Fin (harmonicDim 3 k))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h x

/-- Unfolding equation for `sphericalHarmonicAtArea3`. -/
theorem sphericalHarmonicAtArea3_def (k : ℕ) (h : Fin (harmonicDim 3 k))
    (x : EuclideanSpace ℝ (Fin 3)) :
    sphericalHarmonicAtArea3 k h x =
      (Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h x := by
  rfl

/-- **3D spherical harmonic addition theorem** (unnormalized `L^2(S^2)` basis): for nonzero
`u, v : EuclideanSpace ℝ (Fin 3)`,
`(2k + 1) P_k(\cos \gamma) = \sum_{h=0}^{2k} Y_k^h(u) Y_k^h(v)`. -/
theorem legendreEval_cosAngle_eq_sum_sphericalHarmonicAt (k : ℕ)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hv : v ≠ 0) :
    (2 * (k : ℝ) + 1) * legendreEval k (⟪u, v⟫ / (‖u‖ * ‖v‖)) =
      ∑ h : Fin (harmonicDim 3 k),
        sphericalHarmonicAt (by omega) k h u * sphericalHarmonicAt (by omega) k h v := by
  rw [← gegenbauerEval_three_eq_legendreEval,
    gegenbauerEval_cosAngle_eq_additionNormConst_mul_sum_sphericalHarmonicAt
      (by omega : 3 ≤ 3) k hu hv,
    additionNormConst_three]
  have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [← mul_assoc, mul_one_div_cancel hpos, one_mul]

/-- **3D spherical harmonic addition theorem** (area-normalized basis): for nonzero
`u, v : EuclideanSpace ℝ (Fin 3)`,
`((2k + 1) / (4π)) P_k(\cos \gamma) = \sum_h \widetilde{Y}_k^h(u) \widetilde{Y}_k^h(v)`. -/
theorem legendreEval_cosAngle_eq_area_sum (k : ℕ)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((2 * (k : ℝ) + 1) / (4 * Real.pi)) * legendreEval k (⟪u, v⟫ / (‖u‖ * ‖v‖)) =
      ∑ h : Fin (harmonicDim 3 k),
        sphericalHarmonicAtArea3 k h u * sphericalHarmonicAtArea3 k h v := by
  simp_rw [sphericalHarmonicAtArea3_def]
  have hfactor : ∀ h : Fin (harmonicDim 3 k),
      (Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h u *
          ((Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h v) =
        (4 * Real.pi)⁻¹ *
          (sphericalHarmonicAt (by omega : 1 ≤ 3) k h u *
            sphericalHarmonicAt (by omega : 1 ≤ 3) k h v) := by
    intro h
    have hsq : Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi) = 4 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h u *
          ((Real.sqrt (4 * Real.pi))⁻¹ * sphericalHarmonicAt (by omega : 1 ≤ 3) k h v)
        = (Real.sqrt (4 * Real.pi) * Real.sqrt (4 * Real.pi))⁻¹ *
            (sphericalHarmonicAt (by omega : 1 ≤ 3) k h u *
              sphericalHarmonicAt (by omega : 1 ≤ 3) k h v) := by
            rw [mul_inv]; ring
      _ = (4 * Real.pi)⁻¹ *
            (sphericalHarmonicAt (by omega : 1 ≤ 3) k h u *
              sphericalHarmonicAt (by omega : 1 ≤ 3) k h v) := by rw [hsq]
  rw [Finset.sum_congr rfl fun h _ ↦ hfactor h, ← Finset.mul_sum,
    ← legendreEval_cosAngle_eq_sum_sphericalHarmonicAt k hu hv]
  ring

end LegendreAndElectrostatic

section LaurentODEAndMatrixRank

/-- Formal derivative `d/dT` on real Laurent polynomials `ℝ[T;T⁻¹]`, mapping `C a * T n` to
`C (a * n) * T (n - 1)`. -/
noncomputable def laurentDeriv (p : LaurentPolynomial ℝ) : LaurentPolynomial ℝ :=
  p.coeff.sum fun n a ↦ LaurentPolynomial.C (a * (n : ℝ)) * LaurentPolynomial.T (n - 1)

/-- Unfolding equation for `laurentDeriv`. -/
theorem laurentDeriv_def (p : LaurentPolynomial ℝ) :
    laurentDeriv p =
      p.coeff.sum fun n a ↦ LaurentPolynomial.C (a * (n : ℝ)) * LaurentPolynomial.T (n - 1) := by
  rfl

/-- Formal derivative of `0 : LaurentPolynomial ℝ` is `0`. -/
@[simp]
theorem laurentDeriv_zero : laurentDeriv 0 = 0 := by
  rw [laurentDeriv_def]
  simp

/-- Additivity of `laurentDeriv`. -/
theorem laurentDeriv_add (p q : LaurentPolynomial ℝ) :
    laurentDeriv (p + q) = laurentDeriv p + laurentDeriv q := by
  rw [laurentDeriv_def, laurentDeriv_def, laurentDeriv_def, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index]
  · intro n _; simp
  · intro n _ a b; simp [add_mul, map_add]

/-- Formal derivative of a Laurent monomial `C a * T n`. -/
theorem laurentDeriv_C_mul_T (a : ℝ) (n : ℤ) :
    laurentDeriv (LaurentPolynomial.C a * LaurentPolynomial.T n) =
      LaurentPolynomial.C (a * (n : ℝ)) * LaurentPolynomial.T (n - 1) := by
  rw [laurentDeriv_def, ← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single n a).sum _ = _
  rw [Finsupp.sum_single_index]
  simp

/-- Pointwise evaluation of a real Laurent polynomial `p : LaurentPolynomial ℝ` at `x : ℝ`,
matching `p.eval₂ (RingHom.id ℝ) (Units.mk0 x hx)` for `x ≠ 0`. -/
noncomputable def laurentEval (p : LaurentPolynomial ℝ) (x : ℝ) : ℝ :=
  p.coeff.sum fun n a ↦ a * x ^ n

/-- Unfolding equation for `laurentEval`. -/
theorem laurentEval_def (p : LaurentPolynomial ℝ) (x : ℝ) :
    laurentEval p x = p.coeff.sum fun n a ↦ a * x ^ n := by
  rfl

/-- Evaluation of `0 : LaurentPolynomial ℝ` is `0`. -/
@[simp]
theorem laurentEval_zero (x : ℝ) : laurentEval 0 x = 0 := by
  rw [laurentEval_def]
  simp

/-- Evaluation of `1 : LaurentPolynomial ℝ` is `1`. -/
@[simp]
theorem laurentEval_one (x : ℝ) : laurentEval 1 x = 1 := by
  rw [laurentEval_def]
  change (Finsupp.single (0 : ℤ) (1 : ℝ)).sum _ = 1
  rw [Finsupp.sum_single_index] <;> simp

/-- Additivity of `laurentEval`. -/
theorem laurentEval_add (p q : LaurentPolynomial ℝ) (x : ℝ) :
    laurentEval (p + q) x = laurentEval p x + laurentEval q x := by
  rw [laurentEval_def, laurentEval_def, laurentEval_def, AddMonoidAlgebra.coeff_add,
    Finsupp.sum_add_index]
  · intro n _; simp
  · intro n _ a b; ring

/-- Evaluation of a Laurent monomial `C a * T n` at `x : ℝ`. -/
theorem laurentEval_C_mul_T (a : ℝ) (n : ℤ) (x : ℝ) :
    laurentEval (LaurentPolynomial.C a * LaurentPolynomial.T n) x = a * x ^ n := by
  rw [laurentEval_def, ← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single n a).sum _ = _
  rw [Finsupp.sum_single_index]
  simp

/-- Agreement between `laurentEval p x` and `LaurentPolynomial.eval₂` at nonzero `x : ℝ`. -/
theorem laurentEval_eq_eval₂ (p : LaurentPolynomial ℝ) {x : ℝ} (hx : x ≠ 0) :
    laurentEval p x = p.eval₂ (RingHom.id ℝ) (Units.mk0 x hx) := by
  rw [laurentEval_def]
  have hid : RingHom.id ℝ = algebraMap ℝ ℝ := rfl
  rw [hid, LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  rw [smul_eq_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Multiplicativity of `laurentEval` at nonzero `x : ℝ`. -/
theorem laurentEval_mul_of_ne_zero (p q : LaurentPolynomial ℝ) {x : ℝ} (hx : x ≠ 0) :
    laurentEval (p * q) x = laurentEval p x * laurentEval q x := by
  rw [laurentEval_eq_eval₂ (p * q) hx, laurentEval_eq_eval₂ p hx,
    laurentEval_eq_eval₂ q hx, map_mul]

/-- Derivative of `laurentEval p` at any nonzero `r : ℝ`. -/
theorem hasDerivAt_laurentEval (p : LaurentPolynomial ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x ↦ laurentEval p x) (laurentEval (laurentDeriv p) r) r := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun x ↦ laurentEval (p + q) x) = fun x ↦ laurentEval p x + laurentEval q x := by
      ext x; exact laurentEval_add p q x
    rw [hfun, laurentDeriv_add, laurentEval_add]
    exact hp.add hq
  | C_mul_T n a =>
    have hfun : (fun x ↦ laurentEval (LaurentPolynomial.C a * LaurentPolynomial.T n) x) =
        fun x ↦ a * x ^ n := by
      ext x; exact laurentEval_C_mul_T a n x
    rw [hfun, laurentDeriv_C_mul_T, laurentEval_C_mul_T]
    have hz : HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * r ^ (n - 1)) r :=
      hasDerivAt_zpow n r (Or.inl hr)
    simpa [mul_assoc] using hz.const_mul a

/-- Derivative of `LaurentPolynomial.eval₂` at positive `r : ℝ`. -/
theorem deriv_laurent_eval₂ (p : LaurentPolynomial ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun x : ℝ ↦ if hx : x = 0 then 0 else p.eval₂ (RingHom.id ℝ) (Units.mk0 x hx))
      ((laurentDeriv p).eval₂ (RingHom.id ℝ) (Units.mk0 r hr.ne')) r := by
  have hev : (fun x : ℝ ↦ if hx : x = 0 then 0 else p.eval₂ (RingHom.id ℝ) (Units.mk0 x hx)) =ᶠ[𝓝 r]
      fun x ↦ laurentEval p x := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    simp only [hx0, ↓reduceDIte]
    exact (laurentEval_eq_eval₂ p hx0).symm
  rw [← laurentEval_eq_eval₂ (laurentDeriv p) hr.ne']
  exact (hasDerivAt_laurentEval p hr.ne').congr_of_eventuallyEq hev

/-- Iterated Laurent-polynomial ODE multipliers `q_m \in ℝ[T;T⁻¹]` defined recursively by
`q_0 = 1` and `q_{m+1} = q_m' + q * q_m`. -/
noncomputable def odeLaurentCoeff (q : LaurentPolynomial ℝ) : ℕ → LaurentPolynomial ℝ
  | 0 => 1
  | m + 1 => laurentDeriv (odeLaurentCoeff q m) + q * odeLaurentCoeff q m

/-- Unfolding equation for `odeLaurentCoeff`. -/
theorem odeLaurentCoeff_def (q : LaurentPolynomial ℝ) (m : ℕ) :
    odeLaurentCoeff q m = match m with
      | 0 => 1
      | m + 1 => laurentDeriv (odeLaurentCoeff q m) + q * odeLaurentCoeff q m := by
  cases m <;> rfl

/-- Base case `odeLaurentCoeff q 0 = 1`. -/
@[simp]
theorem odeLaurentCoeff_zero (q : LaurentPolynomial ℝ) : odeLaurentCoeff q 0 = 1 := by
  rw [odeLaurentCoeff_def]

/-- Step recurrence `odeLaurentCoeff q (m + 1) = laurentDeriv (odeLaurentCoeff q m) +
q * odeLaurentCoeff q m`. -/
theorem odeLaurentCoeff_succ (q : LaurentPolynomial ℝ) (m : ℕ) :
    odeLaurentCoeff q (m + 1) = laurentDeriv (odeLaurentCoeff q m) + q * odeLaurentCoeff q m := by
  rw [odeLaurentCoeff_def]

/-- Iterated derivative formula for a kernel solving `K'(r) = laurentEval q r * K r` on
`(0, \infty)`: `iteratedDeriv m K r = laurentEval (odeLaurentCoeff q m) r * K r`. -/
theorem iteratedDeriv_eq_odeLaurentCoeff_laurentEval {K : ℝ → ℝ} {q : LaurentPolynomial ℝ}
    (hDiff : DifferentiableOn ℝ K (Set.Ioi 0))
    (hODE : ∀ r : ℝ, 0 < r → deriv K r = laurentEval q r * K r)
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv m K r = laurentEval (odeLaurentCoeff q m) r * K r := by
  induction m generalizing r with
  | zero =>
    rw [iteratedDeriv_zero, odeLaurentCoeff_zero, laurentEval_one, one_mul]
  | succ m ih =>
    have hev : iteratedDeriv m K =ᶠ[𝓝 r] fun x ↦ laurentEval (odeLaurentCoeff q m) x * K x := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
      exact ih (Set.mem_Ioi.mp hx)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hK_da : DifferentiableAt ℝ K r := hDiff.differentiableAt (isOpen_Ioi.mem_nhds hr)
    have hmul : HasDerivAt (fun x ↦ laurentEval (odeLaurentCoeff q m) x * K x)
        (laurentEval (laurentDeriv (odeLaurentCoeff q m)) r * K r +
          laurentEval (odeLaurentCoeff q m) r * deriv K r) r :=
      (hasDerivAt_laurentEval (odeLaurentCoeff q m) hr.ne').mul hK_da.hasDerivAt
    rw [hmul.deriv, hODE r hr, odeLaurentCoeff_succ, laurentEval_add,
      laurentEval_mul_of_ne_zero q (odeLaurentCoeff q m) hr.ne']
    ring

/-- Iterated derivative formula using `LaurentPolynomial.eval₂`: for a kernel solving
`K'(r) = q(r) K(r)` on `(0, \infty)`, `K^{(m)}(r) = (odeLaurentCoeff q m)(r) K(r)`. -/
theorem iteratedDeriv_eq_odeLaurentCoeff {K : ℝ → ℝ} {q : LaurentPolynomial ℝ}
    (hDiff : DifferentiableOn ℝ K (Set.Ioi 0))
    (hODE : ∀ (r : ℝ) (hr : 0 < r),
      deriv K r = q.eval₂ (RingHom.id ℝ) (Units.mk0 r hr.ne') * K r)
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv m K r =
      (odeLaurentCoeff q m).eval₂ (RingHom.id ℝ) (Units.mk0 r hr.ne') * K r := by
  have hODE' : ∀ x : ℝ, 0 < x → deriv K x = laurentEval q x * K x := fun x hx ↦ by
    rw [laurentEval_eq_eval₂ q hx.ne']
    exact hODE x hx
  rw [← laurentEval_eq_eval₂ (odeLaurentCoeff q m) hr.ne']
  exact iteratedDeriv_eq_odeLaurentCoeff_laurentEval hDiff hODE' m hr

/-- Rational column-space rank bound for separable radial expansions: if
`\overline{\mathcal{K}}_p^{(k)}(r', r) = K(r) \sum_{s, e} A_{s,e} f_s(r') g_e(r)` for a rational
matrix `A` of rank at most `R`, then `HasRadialRankAtMost K d p k R`. -/
theorem hasRadialRankAtMost_of_matrix_rank_le {K : ℝ → ℝ} {d p k R M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℚ) (hRank : A.rank ≤ R)
    (f : Fin M → ℝ → ℝ) (g : Fin N → ℝ → ℝ)
    (hEq : ∀ r' r : ℝ, 0 < r →
      radialGegenbauerPartial K d p k r' r =
        K r * ∑ s : Fin M, ∑ e : Fin N, (A s e : ℝ) * f s r' * g e r) :
    HasRadialRankAtMost K d p k R := by
  let W : Submodule ℚ (Fin M → ℚ) := Submodule.span ℚ (Set.range A.col)
  have hfin : Module.finrank ℚ W = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  let b : Module.Basis (Fin A.rank) ℚ W := Module.finBasisOfFinrankEq ℚ W hfin
  have hcol : ∀ e : Fin N, A.col e ∈ W := fun e ↦ Submodule.subset_span ⟨e, rfl⟩
  refine hasRadialRankAtMost_mono hRank ((hasRadialRankAtMost_def _ _ _ _ _).mpr ?_)
  let F : Fin A.rank → ℝ → ℝ := fun i r ↦
    K r * ∑ e : Fin N, ((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r
  let G : Fin A.rank → ℝ → ℝ := fun i r' ↦
    ∑ s : Fin M, (((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r'
  refine ⟨F, G, fun r' r hr ↦ ?_⟩
  rw [hEq r' r hr]
  have hA : ∀ (s : Fin M) (e : Fin N),
      (A s e : ℝ) = ∑ i : Fin A.rank,
        ((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * (((b i : Fin M → ℚ) s : ℚ) : ℝ) := by
    intro s e
    have hvec : ∑ i : Fin A.rank, b.repr ⟨A.col e, hcol e⟩ i • b i = ⟨A.col e, hcol e⟩ :=
      b.sum_repr ⟨A.col e, hcol e⟩
    have hval := congrArg (fun v : W ↦ (v : Fin M → ℚ) s) hvec
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.col_apply] at hval
    exact_mod_cast hval.symm
  have hinner :
      ∑ s : Fin M, ∑ e : Fin N, (A s e : ℝ) * f s r' * g e r =
        ∑ s : Fin M, ∑ e : Fin N, ∑ i : Fin A.rank,
          (((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
            ((((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r') := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hA s e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hswap :
      ∑ s : Fin M, ∑ e : Fin N, ∑ i : Fin A.rank,
          (((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
            ((((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r') =
        ∑ i : Fin A.rank, ∑ s : Fin M, ∑ e : Fin N,
          (((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
            ((((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r') := by
    calc _ = ∑ s : Fin M, ∑ i : Fin A.rank, ∑ e : Fin N,
          (((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
            ((((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r') := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hinner, hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [F, G]
  have hfact :
      ∑ s : Fin M, ∑ e : Fin N,
          (((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
            ((((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r') =
        (∑ e : Fin N, ((b.repr ⟨A.col e, hcol e⟩ i : ℚ) : ℝ) * g e r) *
          ∑ s : Fin M, (((b i : Fin M → ℚ) s : ℚ) : ℝ) * f s r' := by
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
  rw [hfact]
  ring

end LaurentODEAndMatrixRank

section TableTwoExponential

/-- Target-radius factor `F_{k,i}(r)` for the 3D exponential kernel `K(r) = e^{-r}` at truncation
order `7` and degrees `k ≤ 2`. -/
noncomputable def table2F (k : ℕ) (i : Fin 2) (r : ℝ) : ℝ :=
  match k, i.1 with
  | 0, 0 => r * Real.exp (-r)
  | 0, 1 => (-1 / 3 : ℝ) * Real.exp (-r)
  | 1, 0 => r ^ 2 * Real.exp (-r)
  | 1, 1 => ((-1 / 5 : ℝ) * r + (-1 / 5 : ℝ)) * Real.exp (-r)
  | 2, 0 => ((1 / 3 : ℝ) * r ^ 2 + (1 / 3 : ℝ) * r ^ 3) * Real.exp (-r)
  | 2, 1 =>
      ((-1 / 7 : ℝ) * r + (-1 / 42 : ℝ) * r ^ 2 + (1 / 42 : ℝ) * r ^ 3 + (-1 / 7 : ℝ)) *
        Real.exp (-r)
  | _, _ => 0

/-- Unfolding equation for `table2F`. -/
theorem table2F_def (k : ℕ) (i : Fin 2) (r : ℝ) :
    table2F k i r =
      match k, i.1 with
      | 0, 0 => r * Real.exp (-r)
      | 0, 1 => (-1 / 3 : ℝ) * Real.exp (-r)
      | 1, 0 => r ^ 2 * Real.exp (-r)
      | 1, 1 => ((-1 / 5 : ℝ) * r + (-1 / 5 : ℝ)) * Real.exp (-r)
      | 2, 0 => ((1 / 3 : ℝ) * r ^ 2 + (1 / 3 : ℝ) * r ^ 3) * Real.exp (-r)
      | 2, 1 =>
          ((-1 / 7 : ℝ) * r + (-1 / 42 : ℝ) * r ^ 2 + (1 / 42 : ℝ) * r ^ 3 + (-1 / 7 : ℝ)) *
            Real.exp (-r)
      | _, _ => 0 := by
  rfl

/-- Source-radius factor `G_{k,i}(r')` for the 3D exponential kernel `K(r) = e^{-r}` at truncation
order `7` and degrees `k ≤ 2`. -/
noncomputable def table2G (k : ℕ) (i : Fin 2) (r' : ℝ) : ℝ :=
  match k, i.1 with
  | 0, 0 => 1 + (1 / 6 : ℝ) * r' ^ 2 + (1 / 120 : ℝ) * r' ^ 4 + (1 / 5040 : ℝ) * r' ^ 6
  | 0, 1 => r' ^ 2 + (1 / 10 : ℝ) * r' ^ 4 + (1 / 280 : ℝ) * r' ^ 6
  | 1, 0 => 1 + (1 / 10 : ℝ) * r' ^ 2 + (1 / 280 : ℝ) * r' ^ 4 + (1 / 15120 : ℝ) * r' ^ 6
  | 1, 1 => r' ^ 2 + (1 / 14 : ℝ) * r' ^ 4 + (1 / 504 : ℝ) * r' ^ 6
  | 2, 0 => 1 + (-1 / 504 : ℝ) * r' ^ 4
  | 2, 1 => r' ^ 2 + (1 / 18 : ℝ) * r' ^ 4
  | _, _ => 0

/-- Unfolding equation for `table2G`. -/
theorem table2G_def (k : ℕ) (i : Fin 2) (r' : ℝ) :
    table2G k i r' =
      match k, i.1 with
      | 0, 0 => 1 + (1 / 6 : ℝ) * r' ^ 2 + (1 / 120 : ℝ) * r' ^ 4 + (1 / 5040 : ℝ) * r' ^ 6
      | 0, 1 => r' ^ 2 + (1 / 10 : ℝ) * r' ^ 4 + (1 / 280 : ℝ) * r' ^ 6
      | 1, 0 => 1 + (1 / 10 : ℝ) * r' ^ 2 + (1 / 280 : ℝ) * r' ^ 4 + (1 / 15120 : ℝ) * r' ^ 6
      | 1, 1 => r' ^ 2 + (1 / 14 : ℝ) * r' ^ 4 + (1 / 504 : ℝ) * r' ^ 6
      | 2, 0 => 1 + (-1 / 504 : ℝ) * r' ^ 4
      | 2, 1 => r' ^ 2 + (1 / 18 : ℝ) * r' ^ 4
      | _, _ => 0 := by
  rfl

private def oddDF : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDF k

private lemma oddDoubleFactorial_eq_oddDF (k : ℕ) : oddDoubleFactorial k = oddDF k := by
  induction k with
  | zero => rw [oddDoubleFactorial_zero]; rfl
  | succ k ih => rw [oddDoubleFactorial_succ, ih]; rfl

private def risingFactorialRat (a : ℚ) (m : ℕ) : ℚ :=
  ∏ s ∈ Finset.range m, (a + (s : ℚ))

private lemma risingFactorialReal_half_eq (m : ℕ) :
    risingFactorialReal (1 / 2 : ℝ) m = (risingFactorialRat (1 / 2) m : ℝ) := by
  rw [risingFactorialReal_def, risingFactorialRat]
  push_cast
  rfl

private def cosChangeRat3 (k i : ℕ) : ℚ :=
  if k ≤ i ∧ (i - k) % 2 = 0 then
    (i.factorial : ℚ) * ((1 / 2 : ℚ) + (k : ℚ)) /
      ((2 : ℚ) ^ i * (((i - k) / 2).factorial : ℚ) * risingFactorialRat (1 / 2) ((i + k) / 2 + 1))
  else 0

private lemma cosChangeCoeff_three_eq (k i : ℕ) :
    cosChangeCoeff 3 k i = (cosChangeRat3 k i : ℝ) := by
  rw [cosChangeCoeff_def, cosChangeRat3]
  have hα : alphaOfDim 3 = (1 / 2 : ℝ) := by rw [alphaOfDim_def]; norm_num
  rw [hα]
  split_ifs with h
  · rw [risingFactorialReal_half_eq]
    push_cast
    rfl
  · simp

private def bellSqrtRat (n m : ℕ) : ℚ :=
  if 1 ≤ m ∧ m ≤ n then
    (-1 : ℚ) ^ (n + m) * (oddDF (n - m) : ℚ) / (2 : ℚ) ^ n *
      ((2 * n - m - 1).choose (m - 1) : ℚ)
  else 0

private lemma bellSqrtCoeff_eq (n m : ℕ) : bellSqrtCoeff n m = (bellSqrtRat n m : ℝ) := by
  rw [bellSqrtCoeff_def, bellSqrtRat, oddDoubleFactorial_eq_oddDF]
  split_ifs with h
  · push_cast; rfl
  · simp

private def tBarRat3 (k j m : ℕ) : ℚ :=
  if k ≤ j ∧ (j - k) % 2 = 0 ∧ 1 ≤ m ∧ m ≤ j then
    ∑ n ∈ Finset.Icc (max ((j + k) / 2) m) j,
      cosChangeRat3 k (2 * n - j) * (-2 : ℚ) ^ (2 * n - j) *
        ((n.choose (2 * n - j) : ℚ) / (n.factorial : ℚ)) * bellSqrtRat n m
  else 0

private lemma tBarCoeff_three_eq (k j m : ℕ) :
    tBarCoeff 3 k j m = (tBarRat3 k j m : ℝ) := by
  rw [tBarCoeff_def, tBarRat3]
  split_ifs with h
  · push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [cosChangeCoeff_three_eq, bellSqrtCoeff_eq]
  · simp

private def rPolyVec (k j : ℕ) (e : Fin 8) : ℚ :=
  if j = 0 then (if k = 0 ∧ e.1 = 7 then 1 else 0)
  else ∑ m ∈ Finset.Icc 1 j,
    if 7 + m - j = e.1 then (-1 : ℚ) ^ m * tBarRat3 k j m else 0

private def table2FRat (k : ℕ) (i : Fin 2) (a : Fin 4) : ℚ :=
  match k, i.1, a.1 with
  | 0, 0, 1 => 1
  | 0, 1, 0 => -1 / 3
  | 1, 0, 2 => 1
  | 1, 1, 0 => -1 / 5
  | 1, 1, 1 => -1 / 5
  | 2, 0, 2 => 1 / 3
  | 2, 0, 3 => 1 / 3
  | 2, 1, 0 => -1 / 7
  | 2, 1, 1 => -1 / 7
  | 2, 1, 2 => -1 / 42
  | 2, 1, 3 => 1 / 42
  | _, _, _ => 0

private def table2GRat (k : ℕ) (i : Fin 2) (deg : ℕ) : ℚ :=
  match k, i.1, deg with
  | 0, 0, 0 => 1
  | 0, 0, 2 => 1 / 6
  | 0, 0, 4 => 1 / 120
  | 0, 0, 6 => 1 / 5040
  | 0, 1, 2 => 1
  | 0, 1, 4 => 1 / 10
  | 0, 1, 6 => 1 / 280
  | 1, 0, 0 => 1
  | 1, 0, 2 => 1 / 10
  | 1, 0, 4 => 1 / 280
  | 1, 0, 6 => 1 / 15120
  | 1, 1, 2 => 1
  | 1, 1, 4 => 1 / 14
  | 1, 1, 6 => 1 / 504
  | 2, 0, 0 => 1
  | 2, 0, 4 => -1 / 504
  | 2, 1, 2 => 1
  | 2, 1, 4 => 1 / 18
  | _, _, _ => 0

private def table2PolyVec (k j : ℕ) (e : Fin 8) : ℚ :=
  if k ≤ j then
    ∑ i : Fin 2, ∑ a : Fin 4,
      if 6 - k + a.1 = e.1 then table2FRat k i a * table2GRat k i (j - k) else 0
  else 0

private lemma rPolyVec_eq_table2PolyVec_zero :
    ∀ j ∈ Finset.Icc 0 7, ∀ e : Fin 8, rPolyVec 0 j e = table2PolyVec 0 j e := by
  decide +kernel

private lemma rPolyVec_eq_table2PolyVec_one :
    ∀ j ∈ Finset.Icc 1 7, ∀ e : Fin 8, rPolyVec 1 j e = table2PolyVec 1 j e := by
  decide +kernel

private lemma rPolyVec_eq_table2PolyVec_two :
    ∀ j ∈ Finset.Icc 2 7, ∀ e : Fin 8, rPolyVec 2 j e = table2PolyVec 2 j e := by
  decide +kernel

private lemma iteratedDeriv_exp_neg (m : ℕ) (r : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y)) r = (-1 : ℝ) ^ m * Real.exp (-r) := by
  induction m generalizing r with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hfun : iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y)) =
        fun y ↦ (-1 : ℝ) ^ m * Real.exp (-y) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-r) * (-1)) r :=
      (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)
    rw [(h1.const_mul ((-1 : ℝ) ^ m)).deriv, pow_succ]
    ring

private lemma mul_rFactor_exp_three_eq {k j : ℕ} (hj : j ≤ 7) {r : ℝ} (hr : 0 < r) :
    r ^ 7 * radialGegenbauerRFactor (fun y : ℝ ↦ Real.exp (-y)) 3 k j r =
      Real.exp (-r) * ∑ e : Fin 8, (rPolyVec k j e : ℝ) * r ^ e.1 := by
  rw [radialGegenbauerRFactor_def]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [↓reduceIte, rPolyVec]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, true_and]
      rw [Finset.sum_eq_single (⟨7, by omega⟩ : Fin 8)]
      · simp [mul_comm]
      · intro e _ he
        have he7 : e.1 ≠ 7 := fun h ↦ he (Fin.ext h)
        simp [he7]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hk0]
  · simp only [hj0, ↓reduceIte, rPolyVec]
    have hterm : ∀ m ∈ Finset.Icc 1 j,
        r ^ 7 * (iteratedDeriv m (fun y : ℝ ↦ Real.exp (-y)) r * r ^ ((m : ℤ) - (j : ℤ)) *
          tBarCoeff 3 k j m) =
        Real.exp (-r) * ∑ e : Fin 8,
          ((if 7 + m - j = e.1 then (-1 : ℚ) ^ m * tBarRat3 k j m else 0 : ℚ) : ℝ) *
            r ^ e.1 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_lt : 7 + m - j < 8 := by omega
      rw [iteratedDeriv_exp_neg, tBarCoeff_three_eq]
      have hpow : r ^ 7 * r ^ ((m : ℤ) - (j : ℤ)) = r ^ (7 + m - j) := by
        rw [← zpow_natCast r 7, ← zpow_add₀ hr.ne', ← zpow_natCast r (7 + m - j)]
        congr 1
        omega
      have hsum :
          ∑ e : Fin 8,
              ((if 7 + m - j = e.1 then (-1 : ℚ) ^ m * tBarRat3 k j m else 0 : ℚ) : ℝ) *
                r ^ e.1 =
            ((-1 : ℝ) ^ m * (tBarRat3 k j m : ℝ)) * r ^ (7 + m - j) := by
        rw [Finset.sum_eq_single (⟨7 + m - j, hm_lt⟩ : Fin 8)]
        · simp
        · intro e _ he
          have hene : 7 + m - j ≠ e.1 := fun h ↦ he (Fin.ext h.symm)
          simp [hene]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      calc r ^ 7 * ((-1 : ℝ) ^ m * Real.exp (-r) * r ^ ((m : ℤ) - (j : ℤ)) *
              (tBarRat3 k j m : ℝ))
          = Real.exp (-r) * (((-1 : ℝ) ^ m * (tBarRat3 k j m : ℝ)) *
              (r ^ 7 * r ^ ((m : ℤ) - (j : ℤ)))) := by ring
        _ = Real.exp (-r) * (((-1 : ℝ) ^ m * (tBarRat3 k j m : ℝ)) * r ^ (7 + m - j)) := by
              rw [hpow]
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    push_cast
    rw [← Finset.sum_mul]

private lemma table2F_eq_sum {k : ℕ} (hk : k ≤ 2) (i : Fin 2) (r : ℝ) :
    table2F k i r = Real.exp (-r) * ∑ a : Fin 4, (table2FRat k i a : ℝ) * r ^ a.1 := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl <;> fin_cases i <;>
    simp [table2F_def, table2FRat, Fin.sum_univ_four] <;> ring

private lemma table2G_eq_sum {k : ℕ} (hk : k ≤ 2) (i : Fin 2) (r' : ℝ) :
    table2G k i r' = ∑ j ∈ Finset.Icc k 7, (table2GRat k i (j - k) : ℝ) * r' ^ (j - k) := by
  have h0 : Finset.Icc 0 7 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  have h1 : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by decide
  have h2 : Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} := by decide
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl <;> fin_cases i <;>
    simp [h0, h1, h2, table2G_def, table2GRat] <;> ring

private lemma table2FRat_eq_zero_of_gt {k : ℕ} (hk : k ≤ 2) (i : Fin 2) (a : Fin 4)
    (ha : k + 1 < a.1) : table2FRat k i a = 0 := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl <;> fin_cases i <;> fin_cases a <;>
    simp_all [table2FRat]

private lemma mul_table2_rhs_eq {k : ℕ} (hk : k ≤ 2) (r' : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 7 * ((r' ^ k / r ^ (k + 1)) * ∑ i : Fin 2, table2F k i r * table2G k i r') =
      Real.exp (-r) *
        ∑ j ∈ Finset.Icc k 7, r' ^ j * ∑ e : Fin 8, (table2PolyVec k j e : ℝ) * r ^ e.1 := by
  have hr_pow : r ^ 7 * (r' ^ k / r ^ (k + 1)) = r' ^ k * r ^ (6 - k) := by
    have h7 : r ^ 7 = r ^ (k + 1) * r ^ (6 - k) := by
      rw [← pow_add]
      congr 1
      omega
    calc r ^ 7 * (r' ^ k / r ^ (k + 1))
        = r ^ (6 - k) * (r ^ (k + 1) * (r' ^ k / r ^ (k + 1))) := by rw [h7]; ring
      _ = r ^ (6 - k) * r' ^ k := by rw [mul_div_cancel₀ _ (pow_ne_zero (k + 1) hr.ne')]
      _ = r' ^ k * r ^ (6 - k) := mul_comm _ _
  rw [← mul_assoc, hr_pow]
  simp_rw [table2F_eq_sum hk, table2G_eq_sum hk]
  rw [Finset.mul_sum]
  have hterm_i : ∀ i : Fin 2,
      r' ^ k * r ^ (6 - k) *
          ((Real.exp (-r) * ∑ a : Fin 4, (table2FRat k i a : ℝ) * r ^ a.1) *
            ∑ j ∈ Finset.Icc k 7, (table2GRat k i (j - k) : ℝ) * r' ^ (j - k)) =
        Real.exp (-r) * ∑ j ∈ Finset.Icc k 7, r' ^ j *
          ∑ a : Fin 4,
            (table2FRat k i a : ℝ) * (table2GRat k i (j - k) : ℝ) * r ^ (6 - k + a.1) := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hkj : r' ^ k * r' ^ (j - k) = r' ^ j := by
      rw [← pow_add, Nat.add_sub_of_le hj.1]
    have hpowr : r ^ (6 - k) * r ^ a.1 = r ^ (6 - k + a.1) := (pow_add r (6 - k) a.1).symm
    calc r' ^ k * r ^ (6 - k) *
          ((Real.exp (-r) * ((table2FRat k i a : ℝ) * r ^ a.1)) *
            ((table2GRat k i (j - k) : ℝ) * r' ^ (j - k)))
        = Real.exp (-r) * ((r' ^ k * r' ^ (j - k)) *
            ((table2FRat k i a : ℝ) * (table2GRat k i (j - k) : ℝ) *
              (r ^ (6 - k) * r ^ a.1))) := by ring
      _ = Real.exp (-r) * (r' ^ j *
            ((table2FRat k i a : ℝ) * (table2GRat k i (j - k) : ℝ) *
              r ^ (6 - k + a.1))) := by
            rw [hkj, hpowr]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm_i i, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.mul_sum]
  congr 1
  have hpoly : ∀ i : Fin 2, ∀ a : Fin 4,
      (table2FRat k i a : ℝ) * (table2GRat k i (j - k) : ℝ) * r ^ (6 - k + a.1) =
        ∑ e : Fin 8,
          ((if 6 - k + a.1 = e.1 then table2FRat k i a * table2GRat k i (j - k) else 0 : ℚ) :
            ℝ) * r ^ e.1 := by
    intro i a
    by_cases ha : a.1 ≤ k + 1
    · have hlt : 6 - k + a.1 < 8 := by omega
      rw [Finset.sum_eq_single (⟨6 - k + a.1, hlt⟩ : Fin 8)]
      · simp
      · intro e _ he
        have hene : 6 - k + a.1 ≠ e.1 := fun h ↦ he (Fin.ext h.symm)
        simp [hene]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hfa : table2FRat k i a = 0 := table2FRat_eq_zero_of_gt hk i a (by omega)
      simp [hfa]
  simp_rw [hpoly]
  have hswap :
      ∑ i : Fin 2, ∑ a : Fin 4, ∑ e : Fin 8,
          ((if 6 - k + a.1 = e.1 then table2FRat k i a * table2GRat k i (j - k) else 0 : ℚ) :
            ℝ) * r ^ e.1 =
        ∑ e : Fin 8, ∑ i : Fin 2, ∑ a : Fin 4,
          ((if 6 - k + a.1 = e.1 then table2FRat k i a * table2GRat k i (j - k) else 0 : ℚ) :
            ℝ) * r ^ e.1 := by
    calc _ = ∑ i : Fin 2, ∑ e : Fin 8, ∑ a : Fin 4,
          ((if 6 - k + a.1 = e.1 then table2FRat k i a * table2GRat k i (j - k) else 0 : ℚ) :
            ℝ) * r ^ e.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [table2PolyVec, hj.1, ↓reduceIte]
  push_cast
  simp only [Finset.sum_mul]

/-- **Exact 2-term radial factorization of the 3D exponential kernel** `K(r) = e^{-r}` at
truncation order `p = 7` and degrees `k = 0, 1, 2` (restoring the prefactor `r'^k / r^{k+1}`). -/
theorem radialGegenbauerPartial_exp_three_seven (k : ℕ) (hk : k ≤ 2) (r' : ℝ)
    {r : ℝ} (hr : 0 < r) :
    radialGegenbauerPartial (fun y : ℝ ↦ Real.exp (-y)) 3 7 k r' r =
      (r' ^ k / r ^ (k + 1)) * ∑ i : Fin 2, table2F k i r * table2G k i r' := by
  apply mul_left_cancel₀ (pow_ne_zero 7 hr.ne')
  rw [mul_table2_rhs_eq hk r' hr, radialGegenbauerPartial_def, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Icc k 7,
      r ^ 7 * radialGegenbauerTerm (fun y : ℝ ↦ Real.exp (-y)) 3 k j r' r =
        Real.exp (-r) * (r' ^ j * ∑ e : Fin 8, (table2PolyVec k j e : ℝ) * r ^ e.1) := by
    intro j hj
    have hj7 : j ≤ 7 := (Finset.mem_Icc.mp hj).2
    rw [radialGegenbauerTerm_eq_pow_mul_rFactor,
      show r ^ 7 * (r' ^ j * radialGegenbauerRFactor (fun y : ℝ ↦ Real.exp (-y)) 3 k j r) =
        r' ^ j * (r ^ 7 * radialGegenbauerRFactor (fun y : ℝ ↦ Real.exp (-y)) 3 k j r) by ring,
      mul_rFactor_exp_three_eq hj7 hr]
    have hpoly_eq : ∀ e : Fin 8, rPolyVec k j e = table2PolyVec k j e := by
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact rPolyVec_eq_table2PolyVec_zero j hj
      · exact rPolyVec_eq_table2PolyVec_one j hj
      · exact rPolyVec_eq_table2PolyVec_two j hj
    simp_rw [hpoly_eq]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Rank-2 radial compression for the 3D exponential kernel** `K(r) = e^{-r}` at truncation
order `p = 7` and degrees `k ≤ 2`. -/
theorem hasRadialRankAtMost_exp_three_seven (k : ℕ) (hk : k ≤ 2) :
    HasRadialRankAtMost (fun y : ℝ ↦ Real.exp (-y)) 3 7 k 2 := by
  refine (hasRadialRankAtMost_def _ _ _ _ _).mpr
    ⟨fun i r ↦ (r ^ (k + 1))⁻¹ * table2F k i r, fun i r' ↦ r' ^ k * table2G k i r',
      fun r' r hr ↦ ?_⟩
  rw [radialGegenbauerPartial_exp_three_seven k hk r' hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

end TableTwoExponential

end Papers.arxiv_2106_04487
