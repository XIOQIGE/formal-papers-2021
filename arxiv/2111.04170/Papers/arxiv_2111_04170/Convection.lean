module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicProduct
public import PaperLib.Analysis.Sobolev.PeriodicSubcriticalProduct
public import Papers.arxiv_2111_04170.Stokes

/-!
# Convection Operators on Toroidal Sobolev Spaces (Theorem 3)

This module formalizes the bilinear and quadratic convection operators `B(w) = (w · ∇)w` in
subcritical and supercritical Sobolev regimes (Theorem 3 of Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*,
`arXiv:2111.04170`, `stat-torus-paper5.tex`), under standard Lean
axioms:

1. **Subcritical regime `0 < s < n / 2` (`(i)`, `\eqref{eq:mik37}`–`38`,
   `\eqref{eq:mik41}`)**: `torusMulSubcritical`, `torusMulSubcriticalCLM`, `convSubcritBilin`,
   `convSubcritOp`, `norm_convSubcritBilin_le`, `norm_convSubcritOp_le`, and
   `continuous_convSubcritOp` via `PeriodicBox.mulSubcritical`.
2. **Supercritical regime `s > n / 2` (`(ii)`, `\eqref{eq:mik39}`–`40`)**:
   `torusMulWithLower`, `convSuperBilin`, `convSuperOp`, `convSuperOp_coeff_eq_divProd`,
   `norm_convSuperBilin_le`, `norm_convSuperOp_le`, and `continuous_convSuperOp` via
   `PeriodicBox.mulWithLower`.

## Main declarations

* `torusMulSubcritical`, `torusMulSubcriticalCLM`, `convSubcritBilin`, `convSubcritOp`,
  `norm_convSubcritBilin_le`, `norm_convSubcritOp_le`, `continuous_convSubcritOp`.
* `torusMulWithLower`, `convSuperBilin`, `convSuperOp`, `convSuperOp_coeff_eq_divProd`,
  `norm_convSuperBilin_le`, `norm_convSuperOp_le`, `continuous_convSuperOp`.

## Source correspondence

* `stat-torus-paper5.tex` (``,
  `\eqref{eq:mik36}`–`\eqref{eq:mik41}`, lines 527–611): all declarations in this module.

## Formalization Notes

* In `\eqref{eq:mik38}` and `\eqref{eq:mik41}`, the paper omits `div = 0` (and `s > 1/2`) when
  writing the quadratic/bilinear estimate for all `w, v₁, v₂ ∈ H^s_#` with `0 < s < n / 2`.
  For `w ∈ \dot{\mathbf{H}}^s_{#\sigma}` (`div w = 0`), `(w · ∇)w = ∑_j ∂_j (w_j w)` holds for
  all `0 < s < n / 2`. See `Papers/arxiv_2111_04170/ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section SubcriticalConvection

private theorem tsum_mul_conj_coeff {n : ℕ} {r₁ r₂ : ℝ} (f : TorusSobolev n r₁)
    (g : TorusSobolev n r₂) (ξ : Fin n → ℤ) :
    (∑' m : Fin n → ℤ, f.coeff (-ξ - m) * g.coeff m) =
      star (∑' m : Fin n → ℤ, f.coeff (ξ - m) * g.coeff m) := by
  have h1 : (∑' m : Fin n → ℤ, f.coeff (-ξ - m) * g.coeff m) =
      ∑' m : Fin n → ℤ, f.coeff (-ξ - (-m)) * g.coeff (-m) :=
    ((Equiv.neg (Fin n → ℤ)).tsum_eq
      (fun m ↦ f.coeff (-ξ - m) * g.coeff m)).symm
  rw [h1, tsum_star]
  refine tsum_congr fun m ↦ ?_
  rw [show -ξ - (-m) = -(ξ - m) by abel, TorusSobolev.coeff_def, TorusSobolev.coeff_def,
    f.conj_coeff (ξ - m), g.conj_coeff m, star_mul']
  rfl

/-- Operator norm bound `‖partDeriv n r j‖ ≤ 2π`. -/
theorem norm_partDeriv_le (n : ℕ) (r : ℝ) (j : Fin n) :
    ‖partDeriv n r j‖ ≤ 2 * Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hsq : ‖partDeriv n r j u‖ ^ 2 ≤ (2 * Real.pi * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun ξ ↦ ?_) (hasSum_norm_sq (partDeriv n r j u))
      ((hasSum_norm_sq u).mul_left ((2 * Real.pi) ^ 2))
    simp only [partDeriv_coeff, ← besselWeight_sq, ← mul_pow]
    have hξ : |(ξ j : ℝ)| ≤ besselWeight 1 ξ := by
      have h1 : (ξ j : ℝ) ^ 2 ≤ 1 + intNormSq ξ :=
        le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j))
      rw [besselWeight_def, ← Real.sqrt_eq_rpow]
      exact Real.abs_le_sqrt h1
    have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : besselWeight r ξ * ‖(2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * u.coeff ξ‖ ≤
        (2 * Real.pi) * (besselWeight (r + 1) ξ * ‖u.coeff ξ‖) := by
      simp only [norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast]
      calc besselWeight r ξ * ((2 * Real.pi) * |(ξ j : ℝ)| * ‖u.coeff ξ‖)
          = (2 * Real.pi) * (besselWeight r ξ * |(ξ j : ℝ)| * ‖u.coeff ξ‖) := by ring
        _ ≤ (2 * Real.pi) * (besselWeight r ξ * besselWeight 1 ξ * ‖u.coeff ξ‖) := by
              gcongr; exact besselWeight_nonneg r ξ
        _ = (2 * Real.pi) * (besselWeight (r + 1) ξ * ‖u.coeff ξ‖) := by
              rw [← besselWeight_add]
    exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _)) hle 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Summability of squared Fourier coefficients for `u : TorusSobolev n r` when `0 ≤ r`. -/
theorem summable_sq_coeff_of_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (u : TorusSobolev n r) :
    Summable fun ξ : Fin n → ℤ ↦ ‖u.coeff ξ‖ ^ 2 := by
  refine (hasSum_norm_sq u).summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun ξ ↦ ?_
  have h1 : (1 : ℝ) ≤ (1 + intNormSq ξ) ^ r :=
    Real.one_le_rpow (le_add_of_nonneg_right (intNormSq_nonneg ξ)) hr
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖u.coeff ξ‖)

/-- Summability of the convolution series `u.coeff (ξ - m) * v.coeff m` when `0 ≤ r₁, r₂`. -/
theorem summable_conv_coeff_of_nonneg {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (u : TorusSobolev n r₁) (v : TorusSobolev n r₂) (ξ : Fin n → ℤ) :
    Summable fun m : Fin n → ℤ ↦ u.coeff (ξ - m) * v.coeff m := by
  have hu : Summable fun m : Fin n → ℤ ↦ ‖u.coeff (ξ - m)‖ ^ 2 :=
    ((Equiv.subLeft ξ).summable_iff (f := fun m ↦ ‖u.coeff m‖ ^ 2)).2
      (summable_sq_coeff_of_nonneg hr₁ u)
  have hv : Summable fun m : Fin n → ℤ ↦ ‖v.coeff m‖ ^ 2 := summable_sq_coeff_of_nonneg hr₂ v
  refine Summable.of_norm_bounded (((hu.add hv).mul_left (1 / 2 : ℝ))) fun m ↦ ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖u.coeff (ξ - m)‖ - ‖v.coeff m‖)]

/-- Toroidal Sobolev multiplication `u * v` in the subcritical regime `0 < s < n / 2`, mapping
`H^s_# × H^s_# → H^{2s - n/2}_#` via `PeriodicBox.mulSubcritical`. -/
def torusMulSubcritical {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (u v : TorusSobolev n s) : TorusSobolev n (2 * s - (n : ℝ) / 2) where
  toBox := PeriodicBox.mulSubcritical hs0 hsd u.toBox v.toBox
  conj_coeff ξ := by
    simp only [PeriodicBox.mulSubcritical_coeff, TorusSobolev.toBox_coeff]
    exact tsum_mul_conj_coeff u v ξ

@[simp] theorem torusMulSubcritical_coeff {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (u v : TorusSobolev n s) (ξ : Fin n → ℤ) :
    (torusMulSubcritical hs0 hsd u v).coeff ξ = ∑' m : Fin n → ℤ, u.coeff (ξ - m) * v.coeff m := by
  rw [TorusSobolev.coeff_def, torusMulSubcritical, PeriodicBox.mulSubcritical_coeff]
  rfl

/-- Norm bound for subcritical toroidal Sobolev multiplication. -/
theorem norm_torusMulSubcritical_le {n : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hsd : s < (n : ℝ) / 2) (u v : TorusSobolev n s) :
    ‖torusMulSubcritical hs0 hsd u v‖ ≤
      ((torusLowerConst (2 * s - (n : ℝ) / 2))⁻¹ *
        PeriodicBox.subcriticalMulConst (unitBox n) s *
        torusUpperConst s ^ 2) * ‖u‖ * ‖v‖ := by
  have h1 : ‖torusMulSubcritical hs0 hsd u v‖ ≤
      (torusLowerConst (2 * s - (n : ℝ) / 2))⁻¹ *
        ‖PeriodicBox.mulSubcritical hs0 hsd u.toBox v.toBox‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' (torusLowerConst_pos _)]
    exact norm_le_norm_toBox (torusMulSubcritical hs0 hsd u v)
  have h2 := PeriodicBox.norm_mulSubcritical_le hs0 hsd u.toBox v.toBox
  have hu := norm_toBox_le u; have hv := norm_toBox_le v
  have hsc := (PeriodicBox.subcriticalMulConst_pos (unitBox n) hs0 hsd).le
  have htl := (torusLowerConst_pos (2 * s - (n : ℝ) / 2)).le
  have htu := (torusUpperConst_pos s).le
  have h3 : PeriodicBox.subcriticalMulConst (unitBox n) s * ‖u.toBox‖ * ‖v.toBox‖ ≤
      PeriodicBox.subcriticalMulConst (unitBox n) s * (torusUpperConst s * ‖u‖) *
        (torusUpperConst s * ‖v‖) := by gcongr
  calc
    ‖torusMulSubcritical hs0 hsd u v‖
      ≤ (torusLowerConst (2 * s - (n : ℝ) / 2))⁻¹ *
          (PeriodicBox.subcriticalMulConst (unitBox n) s * (torusUpperConst s * ‖u‖) *
            (torusUpperConst s * ‖v‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.2 htl))
    _ = _ := by ring

private lemma torusMulSubcritical_add_left {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (u₁ u₂ v : TorusSobolev n s) :
    torusMulSubcritical hs0 hsd (u₁ + u₂) v =
      torusMulSubcritical hs0 hsd u₁ v + torusMulSubcritical hs0 hsd u₂ v := by
  apply TorusSobolev.ext_coeff; intro ξ
  have hs1 := summable_conv_coeff_of_nonneg hs0.le hs0.le u₁ v ξ
  have hs2 := summable_conv_coeff_of_nonneg hs0.le hs0.le u₂ v ξ
  simp only [TorusSobolev.add_coeff, torusMulSubcritical_coeff, _root_.add_mul]
  exact hs1.tsum_add hs2

private lemma torusMulSubcritical_add_right {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (u v₁ v₂ : TorusSobolev n s) :
    torusMulSubcritical hs0 hsd u (v₁ + v₂) =
      torusMulSubcritical hs0 hsd u v₁ + torusMulSubcritical hs0 hsd u v₂ := by
  apply TorusSobolev.ext_coeff; intro ξ
  have hs1 := summable_conv_coeff_of_nonneg hs0.le hs0.le u v₁ ξ
  have hs2 := summable_conv_coeff_of_nonneg hs0.le hs0.le u v₂ ξ
  simp only [TorusSobolev.add_coeff, torusMulSubcritical_coeff, _root_.mul_add]
  exact hs1.tsum_add hs2

private lemma torusMulSubcritical_smul_left {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (r : ℝ) (u v : TorusSobolev n s) :
    torusMulSubcritical hs0 hsd (r • u) v = r • torusMulSubcritical hs0 hsd u v := by
  apply TorusSobolev.ext_coeff; intro ξ
  simp only [TorusSobolev.smul_coeff, torusMulSubcritical_coeff, _root_.mul_assoc, tsum_mul_left]

private lemma torusMulSubcritical_smul_right {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (r : ℝ) (u v : TorusSobolev n s) :
    torusMulSubcritical hs0 hsd u (r • v) = r • torusMulSubcritical hs0 hsd u v := by
  apply TorusSobolev.ext_coeff; intro ξ
  simp only [TorusSobolev.smul_coeff, torusMulSubcritical_coeff]
  have hrew : (fun m ↦ u.coeff (ξ - m) * ((r : ℂ) * v.coeff m)) =
      fun m ↦ (r : ℂ) * (u.coeff (ξ - m) * v.coeff m) := funext fun m ↦ by ring
  rw [hrew, tsum_mul_left]

/-- Continuous `ℝ`-bilinear subcritical product
`torusMulSubcriticalCLM : H^s_# →L[ℝ] H^s_# →L[ℝ] H^{2s - n/2}_#` for `0 < s < n / 2`. -/
def torusMulSubcriticalCLM {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2) :
    TorusSobolev n s →L[ℝ] TorusSobolev n s →L[ℝ] TorusSobolev n (2 * s - (n : ℝ) / 2) :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := torusMulSubcritical hs0 hsd u
          map_add' := fun v₁ v₂ ↦ torusMulSubcritical_add_right hs0 hsd u v₁ v₂
          map_smul' := fun r v ↦ by
            rw [RingHom.id_apply]; exact torusMulSubcritical_smul_right hs0 hsd r u v }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp [torusMulSubcritical_add_left]
      map_smul' := fun r u ↦ by
        ext v; simp [torusMulSubcritical_smul_left] }
    ((torusLowerConst (2 * s - (n : ℝ) / 2))⁻¹ *
      PeriodicBox.subcriticalMulConst (unitBox n) s * torusUpperConst s ^ 2)
    (norm_torusMulSubcritical_le hs0 hsd)

/-- Subcritical bilinear convection `B_{sub}(v₁, v₂)_k = ∑_j ∂_j (v₁_j v₂_k)` when `0 < s < n / 2`
(which equals `(v₁ · ∇) v₂` whenever `div v₁ = 0`). -/
def convSubcritBilin {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (v₁ v₂ : VecTorusSobolev n s) : MeanZeroVecTorusSobolev n (2 * s - 1 - (n : ℝ) / 2) :=
  fun k ↦ ⟨∑ j : Fin n, partDeriv n (2 * s - 1 - (n : ℝ) / 2) j
    (sobolevCast (by ring : 2 * s - (n : ℝ) / 2 = (2 * s - 1 - (n : ℝ) / 2) + 1)
      (torusMulSubcritical hs0 hsd (v₁ j) (v₂ k))),
    mem_meanZeroSubmodule.2 <| by simp [partDeriv_coeff]⟩

@[simp] theorem convSubcritBilin_coeff {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (v₁ v₂ : VecTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convSubcritBilin hs0 hsd v₁ v₂ k : TorusSobolev n (2 * s - 1 - (n : ℝ) / 2)).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (v₁ j).coeff (ξ - m) * (v₂ k).coeff m := by
  simp [convSubcritBilin]

/-- Subcritical quadratic convection operator
`convSubcritOp : \dot{\mathbf{H}}^s_{#\sigma} → \dot{\mathbf{H}}^{2s - 1 - n/2}_#`
for `0 < s < n / 2` (`(i)`, `\eqref{eq:mik37}`–`\eqref{eq:mik38}`). -/
def convSubcritOp {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (w : DivFreeTorusSobolev n s) : MeanZeroVecTorusSobolev n (2 * s - 1 - (n : ℝ) / 2) :=
  convSubcritBilin hs0 hsd (fun j ↦ (w.1 j : TorusSobolev n s))
    (fun k ↦ (w.1 k : TorusSobolev n s))

@[simp] theorem convSubcritOp_coeff {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (w : DivFreeTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convSubcritOp hs0 hsd w k : TorusSobolev n (2 * s - 1 - (n : ℝ) / 2)).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (w.1 j : TorusSobolev n s).coeff (ξ - m) *
          (w.1 k : TorusSobolev n s).coeff m :=
  convSubcritBilin_coeff hs0 hsd _ _ k ξ

/-- Bilinear bound `\eqref{eq:mik41}` (repaired under `div v₁ = 0` or conservative form) for
`convSubcritBilin` (`0 < s < n / 2`). -/
theorem norm_convSubcritBilin_le {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ v₁ v₂ : VecTorusSobolev n s,
      ‖convSubcritBilin hs0 hsd v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖ := by
  let c0 := (torusLowerConst (2 * s - (n : ℝ) / 2))⁻¹ *
    PeriodicBox.subcriticalMulConst (unitBox n) s * torusUpperConst s ^ 2
  have hc0 : 0 < c0 := by
    have := torusLowerConst_pos (2 * s - (n : ℝ) / 2)
    have := PeriodicBox.subcriticalMulConst_pos (unitBox n) hs0 hsd
    have := torusUpperConst_pos s
    positivity
  let C : ℝ := (n : ℝ) * (2 * Real.pi) * c0 + 1
  refine ⟨C, by positivity, fun v₁ v₂ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
  change ‖∑ j : Fin n, partDeriv n (2 * s - 1 - (n : ℝ) / 2) j
      (sobolevCast (by ring : 2 * s - (n : ℝ) / 2 = (2 * s - 1 - (n : ℝ) / 2) + 1)
        (torusMulSubcritical hs0 hsd (v₁ j) (v₂ k)))‖ ≤ C * ‖v₁‖ * ‖v₂‖
  have hsum_le : ‖∑ j : Fin n, partDeriv n (2 * s - 1 - (n : ℝ) / 2) j
      (sobolevCast (by ring : 2 * s - (n : ℝ) / 2 = (2 * s - 1 - (n : ℝ) / 2) + 1)
        (torusMulSubcritical hs0 hsd (v₁ j) (v₂ k)))‖ ≤
      ∑ j : Fin n, (2 * Real.pi) * (c0 * ‖v₁‖ * ‖v₂‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hp := (partDeriv n (2 * s - 1 - (n : ℝ) / 2) j).le_opNorm
      (sobolevCast (by ring : 2 * s - (n : ℝ) / 2 = (2 * s - 1 - (n : ℝ) / 2) + 1)
        (torusMulSubcritical hs0 hsd (v₁ j) (v₂ k)))
    have hpd : ‖partDeriv n (2 * s - 1 - (n : ℝ) / 2) j‖ ≤ 2 * Real.pi :=
      norm_partDeriv_le n (2 * s - 1 - (n : ℝ) / 2) j
    have hm := norm_torusMulSubcritical_le hs0 hsd (v₁ j) (v₂ k)
    have hj1 : ‖v₁ j‖ ≤ ‖v₁‖ := norm_le_pi_norm v₁ j
    have hk2 : ‖v₂ k‖ ≤ ‖v₂‖ := norm_le_pi_norm v₂ k
    rw [LinearIsometryEquiv.norm_map] at hp
    calc
      ‖partDeriv n (2 * s - 1 - (n : ℝ) / 2) j _‖
        ≤ ‖partDeriv n (2 * s - 1 - (n : ℝ) / 2) j‖ *
            ‖torusMulSubcritical hs0 hsd (v₁ j) (v₂ k)‖ := hp
      _ ≤ (2 * Real.pi) * (c0 * ‖v₁ j‖ * ‖v₂ k‖) :=
            mul_le_mul hpd hm (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.pi) * (c0 * ‖v₁‖ * ‖v₂‖) := by gcongr
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
  nlinarith [norm_nonneg v₁, norm_nonneg v₂]

/-- **Theorem 3(i) — Quadratic bound (``, `\eqref{eq:mik38}` on
`\dot{\mathbf{H}}^s_{#\sigma}`)**: for `0 < s < n / 2`,
`‖convSubcritOp hs0 hsd w‖ ≤ C * ‖w‖ ^ 2`. -/
theorem norm_convSubcritOp_le {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : DivFreeTorusSobolev n s, ‖convSubcritOp hs0 hsd w‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := norm_convSubcritBilin_le hs0 hsd
  refine ⟨C, hC, fun w ↦ ?_⟩
  have h1 := hbound (fun j ↦ (w.1 j : TorusSobolev n s)) (fun k ↦ (w.1 k : TorusSobolev n s))
  have hnorm : ‖(fun j ↦ (w.1 j : TorusSobolev n s))‖ = ‖w‖ := by
    change _ = ‖w.1‖
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w.1)).2 fun j ↦ ?_
      simpa [Submodule.norm_coe] using norm_le_pi_norm w.1 j
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
      change ‖(w.1 j : TorusSobolev n s)‖ ≤ _
      exact norm_le_pi_norm (fun i ↦ (w.1 i : TorusSobolev n s)) j
  calc
    ‖convSubcritOp hs0 hsd w‖
      = ‖convSubcritBilin hs0 hsd (fun j ↦ (w.1 j : TorusSobolev n s))
          (fun k ↦ (w.1 k : TorusSobolev n s))‖ := rfl
    _ ≤ C * ‖(fun j ↦ (w.1 j : TorusSobolev n s))‖ *
          ‖(fun k ↦ (w.1 k : TorusSobolev n s))‖ := h1
    _ = C * ‖w‖ ^ 2 := by rw [hnorm, sq, _root_.mul_assoc]

private lemma convSubcritBilin_sub_bound {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2)
    (C : ℝ) (hbound : ∀ v₁ v₂ : VecTorusSobolev n s,
      ‖convSubcritBilin hs0 hsd v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖)
    (v₁ v₂ : VecTorusSobolev n s) :
    ‖convSubcritBilin hs0 hsd v₁ v₁ - convSubcritBilin hs0 hsd v₂ v₂‖ ≤
      C * ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
  have hdecomp :
      convSubcritBilin hs0 hsd v₁ v₁ - convSubcritBilin hs0 hsd v₂ v₂ =
        convSubcritBilin hs0 hsd (v₁ - v₂) v₁ + convSubcritBilin hs0 hsd v₂ (v₁ - v₂) := by
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    simp only [Pi.sub_apply, Pi.add_apply, Submodule.coe_sub, Submodule.coe_add,
      TorusSobolev.sub_coeff, TorusSobolev.add_coeff, convSubcritBilin_coeff]
    have hsum1 (j : Fin n) : Summable fun m ↦ (v₁ j).coeff (ξ - m) * (v₁ k).coeff m :=
      summable_conv_coeff_of_nonneg hs0.le hs0.le (v₁ j) (v₁ k) ξ
    have hsum2 (j : Fin n) : Summable fun m ↦ (v₂ j).coeff (ξ - m) * (v₂ k).coeff m :=
      summable_conv_coeff_of_nonneg hs0.le hs0.le (v₂ j) (v₂ k) ξ
    have hsum3 (j : Fin n) : Summable fun m ↦ (v₂ j).coeff (ξ - m) * (v₁ k).coeff m :=
      summable_conv_coeff_of_nonneg hs0.le hs0.le (v₂ j) (v₁ k) ξ
    have hpt (j : Fin n) :
        (∑' m, (v₁ j).coeff (ξ - m) * (v₁ k).coeff m) -
            (∑' m, (v₂ j).coeff (ξ - m) * (v₂ k).coeff m) =
          (∑' m, ((v₁ j).coeff (ξ - m) - (v₂ j).coeff (ξ - m)) * (v₁ k).coeff m) +
            (∑' m, (v₂ j).coeff (ξ - m) * ((v₁ k).coeff m - (v₂ k).coeff m)) := by
      have ha := (hsum1 j).tsum_sub (hsum3 j)
      have hb := (hsum3 j).tsum_sub (hsum2 j)
      have hc1 : (∑' m, ((v₁ j).coeff (ξ - m) - (v₂ j).coeff (ξ - m)) * (v₁ k).coeff m) =
          (∑' m, (v₁ j).coeff (ξ - m) * (v₁ k).coeff m) -
            (∑' m, (v₂ j).coeff (ξ - m) * (v₁ k).coeff m) := by
        rw [← ha]; exact tsum_congr fun m ↦ sub_mul _ _ _
      have hc2 : (∑' m, (v₂ j).coeff (ξ - m) * ((v₁ k).coeff m - (v₂ k).coeff m)) =
          (∑' m, (v₂ j).coeff (ξ - m) * (v₁ k).coeff m) -
            (∑' m, (v₂ j).coeff (ξ - m) * (v₂ k).coeff m) := by
        rw [← hb]; exact tsum_congr fun m ↦ _root_.mul_sub _ _ _
      rw [hc1, hc2]; ring
    rw [← Finset.sum_sub_distrib]
    have hterm (j : Fin n) :
        (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
            (∑' m, (v₁ j).coeff (ξ - m) * (v₁ k).coeff m) -
          (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
            (∑' m, (v₂ j).coeff (ξ - m) * (v₂ k).coeff m) =
          (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
            (∑' m, ((v₁ j).coeff (ξ - m) - (v₂ j).coeff (ξ - m)) * (v₁ k).coeff m) +
          (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
            (∑' m, (v₂ j).coeff (ξ - m) * ((v₁ k).coeff m - (v₂ k).coeff m)) := by
      rw [← _root_.mul_sub, hpt j, _root_.mul_add]
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have h1 := hbound (v₁ - v₂) v₁
  have h2 := hbound v₂ (v₁ - v₂)
  linarith

/-- **Theorem 3(i) — Continuity (``, `\eqref{eq:mik37}`)**: for `0 < s < n / 2`,
`convSubcritOp hs0 hsd : \dot{\mathbf{H}}^s_{#\sigma} → \dot{\mathbf{H}}^{2s - 1 - n/2}_#` is
continuous (in fact locally Lipschitz). -/
theorem continuous_convSubcritOp {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hsd : s < (n : ℝ) / 2) :
    Continuous (convSubcritOp (n := n) hs0 hsd) := by
  obtain ⟨C, hC, hbound⟩ := norm_convSubcritBilin_le hs0 hsd
  let toVec : DivFreeTorusSobolev n s → VecTorusSobolev n s :=
    fun w j ↦ (w.1 j : TorusSobolev n s)
  have hcont_toVec : Continuous toVec :=
    continuous_pi fun j ↦ continuous_subtype_val.comp ((continuous_apply j).comp
      continuous_subtype_val)
  have hcont_quad : Continuous fun v : VecTorusSobolev n s ↦ convSubcritBilin hs0 hsd v v := by
    rw [Metric.continuous_iff]
    intro v ε hε
    have hden : 0 < C * (2 * ‖v‖ + 1) := by have := norm_nonneg v; positivity
    refine ⟨min 1 (ε / (C * (2 * ‖v‖ + 1))), lt_min zero_lt_one (div_pos hε hden), fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hw1 : ‖w - v‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w - v‖ < ε / (C * (2 * ‖v‖ + 1)) := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
      calc ‖w‖ = ‖(w - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + 1 := by linarith
    have hsub := convSubcritBilin_sub_bound hs0 hsd C hbound w v
    have hstep1 : C * ‖w - v‖ * (‖w‖ + ‖v‖) ≤ C * ‖w - v‖ * (2 * ‖v‖ + 1) := by
      have hvw : ‖w‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hvw (by positivity)
    have hstep2 : C * ‖w - v‖ * (2 * ‖v‖ + 1) < ε := by
      calc C * ‖w - v‖ * (2 * ‖v‖ + 1) = (C * (2 * ‖v‖ + 1)) * ‖w - v‖ := by ring
        _ < (C * (2 * ‖v‖ + 1)) * (ε / (C * (2 * ‖v‖ + 1))) := mul_lt_mul_of_pos_left hw2 hden
        _ = ε := mul_div_cancel₀ _ hden.ne'
    exact hsub.trans_lt (hstep1.trans_lt hstep2)
  exact hcont_quad.comp hcont_toVec

end SubcriticalConvection

section SupercriticalConvection

/-- Toroidal Sobolev multiplication `u * w` in the tame supercritical regime `s > n / 2` and
`0 ≤ r ≤ s`, mapping `H^s_# × H^r_# → H^r_#` via `PeriodicBox.mulWithLower`. -/
def torusMulWithLower {n : ℕ} {s r : ℝ} (hs : (n : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : TorusSobolev n s) (w : TorusSobolev n r) : TorusSobolev n r where
  toBox := PeriodicBox.mulWithLower hs hr0 hrs u.toBox w.toBox
  conj_coeff ξ := by
    simp only [PeriodicBox.mulWithLower_coeff, TorusSobolev.toBox_coeff]
    exact tsum_mul_conj_coeff u w ξ

@[simp] theorem torusMulWithLower_coeff {n : ℕ} {s r : ℝ} (hs : (n : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : TorusSobolev n s) (w : TorusSobolev n r) (ξ : Fin n → ℤ) :
    (torusMulWithLower hs hr0 hrs u w).coeff ξ = ∑' m : Fin n → ℤ, u.coeff (ξ - m) * w.coeff m := by
  rw [TorusSobolev.coeff_def, torusMulWithLower, PeriodicBox.mulWithLower_coeff]
  rfl

theorem norm_torusMulWithLower_le {n : ℕ} {s r : ℝ} (hs : (n : ℝ) / 2 < s) (hr0 : 0 ≤ r)
    (hrs : r ≤ s) (u : TorusSobolev n s) (w : TorusSobolev n r) :
    ‖torusMulWithLower hs hr0 hrs u w‖ ≤
      ((torusLowerConst r)⁻¹ * (2 : ℝ) ^ (r + 3) * PeriodicBox.embeddingConst (unitBox n) s *
        torusUpperConst s * torusUpperConst r) * ‖u‖ * ‖w‖ := by
  have h1 : ‖torusMulWithLower hs hr0 hrs u w‖ ≤
      (torusLowerConst r)⁻¹ * ‖PeriodicBox.mulWithLower hs hr0 hrs u.toBox w.toBox‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' (torusLowerConst_pos r)]
    exact norm_le_norm_toBox (torusMulWithLower hs hr0 hrs u w)
  have h2 := PeriodicBox.norm_mulWithLower_le hs hr0 hrs u.toBox w.toBox
  have hu := norm_toBox_le u; have hw := norm_toBox_le w
  have hec := PeriodicBox.embeddingConst_nonneg (unitBox n) s
  have htl := (torusLowerConst_pos r).le
  have hts := (torusUpperConst_pos s).le; have htr := (torusUpperConst_pos r).le
  have h3 : (2 : ℝ) ^ (r + 3) * PeriodicBox.embeddingConst (unitBox n) s * ‖u.toBox‖ * ‖w.toBox‖ ≤
      (2 : ℝ) ^ (r + 3) * PeriodicBox.embeddingConst (unitBox n) s * (torusUpperConst s * ‖u‖) *
        (torusUpperConst r * ‖w‖) := by gcongr
  calc
    ‖torusMulWithLower hs hr0 hrs u w‖
      ≤ (torusLowerConst r)⁻¹ * ((2 : ℝ) ^ (r + 3) * PeriodicBox.embeddingConst (unitBox n) s *
          (torusUpperConst s * ‖u‖) * (torusUpperConst r * ‖w‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.2 htl))
    _ = _ := by ring

/-- Supercritical bilinear convection `B_{sup}(v₁, v₂)_k = ∑_j v₁_j ∂_j v₂_k` for `n ≥ 2` and
`s > n / 2`, mapping `\mathbf{H}^s_# × \mathbf{H}^s_# → \mathbf{H}^{s-1}_#`. -/
def convSuperBilin {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (v₁ v₂ : VecTorusSobolev n s) : VecTorusSobolev n (s - 1) :=
  have hs1 : 0 ≤ s - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  fun k ↦ ∑ j : Fin n, torusMulWithLower hs hs1 (by linarith) (v₁ j)
    (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k)))

@[simp] theorem convSuperBilin_coeff {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (v₁ v₂ : VecTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convSuperBilin hn hs v₁ v₂ k).coeff ξ =
      ∑ j : Fin n, ∑' m : Fin n → ℤ,
        (v₁ j).coeff (ξ - m) * ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m) := by
  simp [convSuperBilin]

/-- Bilinear bound `\eqref{eq:mik40}` in Theorem 3(ii) (`n ≥ 2`, `s > n / 2`) for all
`v₁, v₂ ∈ \mathbf{H}^s_#`: `‖(v₁ · ∇) v₂‖_{H^{s-1}} ≤ C * ‖v₁‖_{H^s} * ‖v₂‖_{H^s}`. -/
theorem norm_convSuperBilin_le {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v₁ v₂ : VecTorusSobolev n s,
      ‖convSuperBilin hn hs v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖ := by
  have hs1 : 0 ≤ s - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let c0 := (torusLowerConst (s - 1))⁻¹ * (2 : ℝ) ^ ((s - 1) + 3) *
    PeriodicBox.embeddingConst (unitBox n) s * torusUpperConst s * torusUpperConst (s - 1)
  have hc0 : 0 < c0 := by
    have := torusLowerConst_pos (s - 1)
    have := PeriodicBox.embeddingConst_pos (unitBox n) hs
    have := torusUpperConst_pos s
    have := torusUpperConst_pos (s - 1)
    positivity
  let C : ℝ := (n : ℝ) * (2 * Real.pi) * c0 + 1
  refine ⟨C, by positivity, fun v₁ v₂ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
  change ‖∑ j : Fin n, torusMulWithLower hs hs1 (by linarith) (v₁ j)
      (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k)))‖ ≤
    C * ‖v₁‖ * ‖v₂‖
  have hsum_le : ‖∑ j : Fin n, torusMulWithLower hs hs1 (by linarith) (v₁ j)
      (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k)))‖ ≤
      ∑ j : Fin n, c0 * ‖v₁‖ * ((2 * Real.pi) * ‖v₂‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hm := norm_torusMulWithLower_le hs hs1 (by linarith) (v₁ j)
      (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k)))
    have hp := (partDeriv n (s - 1) j).le_opNorm
      (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k))
    have hpd : ‖partDeriv n (s - 1) j‖ ≤ 2 * Real.pi :=
      norm_partDeriv_le n (s - 1) j
    have hj1 : ‖v₁ j‖ ≤ ‖v₁‖ := norm_le_pi_norm v₁ j
    have hk2 : ‖v₂ k‖ ≤ ‖v₂‖ := norm_le_pi_norm v₂ k
    rw [LinearIsometryEquiv.norm_map] at hp
    have hderiv_le : ‖partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k))‖ ≤
        (2 * Real.pi) * ‖v₂‖ :=
      hp.trans (mul_le_mul hpd hk2 (norm_nonneg _) (by positivity))
    calc
      ‖torusMulWithLower hs hs1 (by linarith) (v₁ j) _‖
        ≤ c0 * ‖v₁ j‖ *
            ‖partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k))‖ := hm
      _ ≤ c0 * ‖v₁‖ * ((2 * Real.pi) * ‖v₂‖) := by gcongr
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
  nlinarith [norm_nonneg v₁, norm_nonneg v₂]

private lemma sum_partDeriv_mul_eq_conv_divFree {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w₁ : DivFreeTorusSobolev n (r + 1)) (w₂k : TorusSobolev n r)
    (hs_sum : ∀ j ξ, Summable fun m : Fin n → ℤ ↦
      ((2 * Real.pi : ℂ) * Complex.I * ((ξ j - m j : ℤ) : ℂ) *
        (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m)) * w₂k.coeff m)
    (ξ : Fin n → ℤ) :
    (∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) * w₂k.coeff m) =
      ∑ j : Fin n, ∑' m : Fin n → ℤ,
        (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) *
          ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * w₂k.coeff m) := by
  have h1 (j : Fin n) : Summable fun m : Fin n → ℤ ↦
      (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) * w₂k.coeff m :=
    summable_conv_coeff_of_nonneg (by linarith) hr (w₁.1 j : TorusSobolev n (r + 1)) w₂k ξ
  have hsplit (j : Fin n) :
      (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
          ∑' m : Fin n → ℤ, (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) * w₂k.coeff m =
        (∑' m : Fin n → ℤ,
          ((2 * Real.pi : ℂ) * Complex.I * ((ξ j - m j : ℤ) : ℂ) *
            (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m)) * w₂k.coeff m) +
          ∑' m : Fin n → ℤ,
            (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) *
              ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * w₂k.coeff m) := by
    have hs2 : Summable fun m : Fin n → ℤ ↦
        (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) *
          ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * w₂k.coeff m) := by
      have hm1 := (h1 j).mul_left ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ))
      have hsub := hm1.sub (hs_sum j ξ)
      refine hsub.congr fun m ↦ ?_
      simp only [Int.cast_sub]; ring
    rw [← tsum_mul_left, ← (hs_sum j ξ).tsum_add hs2]
    refine tsum_congr fun m ↦ ?_
    simp only [Int.cast_sub]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hzero : (∑ j : Fin n, ∑' m : Fin n → ℤ,
      ((2 * Real.pi : ℂ) * Complex.I * ((ξ j - m j : ℤ) : ℂ) *
        (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m)) * w₂k.coeff m) = 0 := by
    rw [← Summable.tsum_finsetSum fun j _ ↦ hs_sum j ξ]
    refine (tsum_congr fun m ↦ ?_).trans tsum_zero
    have hsum_j :
        (∑ j : Fin n, ((2 * Real.pi : ℂ) * Complex.I * ((ξ j - m j : ℤ) : ℂ) *
          (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m)) * w₂k.coeff m) =
          (2 * Real.pi : ℂ) * Complex.I * w₂k.coeff m *
            ∑ j : Fin n, ((ξ - m) j : ℂ) * (w₁.1 j : TorusSobolev n (r + 1)).coeff (ξ - m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.sub_apply, Int.cast_sub]; ring
    rw [hsum_j, (mem_divFreeSubmodule.1 w₁.2) (ξ - m), MulZeroClass.mul_zero]
  rw [hzero, zero_add]

/-- For `n ≥ 2`, `s > n / 2`, and `w ∈ \dot{\mathbf{H}}^s_{#\sigma}` (`div w = 0`),
`convSuperBilin hn hs w.1 w.1` has zero `0`-th Fourier mode, yielding the mean-zero quadratic
operator `convSuperOp : \dot{\mathbf{H}}^s_{#\sigma} → \dot{\mathbf{H}}^{s-1}_#`
(`(ii)`, `\eqref{eq:mik39}`–`\eqref{eq:mik40}`). -/
def convSuperOp {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (w : DivFreeTorusSobolev n s) : MeanZeroVecTorusSobolev n (s - 1) :=
  have hs1 : 0 ≤ s - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let w1 : DivFreeTorusSobolev n ((s - 1) + 1) :=
    ⟨fun j ↦ ⟨sobolevCast (by ring : s = (s - 1) + 1) (w.1 j : TorusSobolev n s),
        mem_meanZeroSubmodule.2 <| by simp [mem_meanZeroSubmodule.1 (w.1 j).2]⟩,
      mem_divFreeSubmodule.2 fun ξ ↦ by simpa using mem_divFreeSubmodule.1 w.2 ξ⟩
  fun k ↦ ⟨convSuperBilin hn hs (fun j ↦ (w.1 j : TorusSobolev n s))
      (fun i ↦ (w.1 i : TorusSobolev n s)) k,
    mem_meanZeroSubmodule.2 <| by
      rw [convSuperBilin_coeff]
      have hdiv := (sum_partDeriv_mul_eq_conv_divFree hs1 w1
        (sobolevCast (by ring : s = (s - 1) + 1) (w.1 k : TorusSobolev n s) |>
          fun u ↦ sobolevInclusion (by linarith : s - 1 ≤ (s - 1) + 1) u)
        (fun j ξ ↦ by
          refine ((summable_conv_coeff_of_nonneg hs1 hs1
            (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1)
              (w.1 j : TorusSobolev n s)))
            (sobolevInclusion (by linarith : s - 1 ≤ (s - 1) + 1)
              (sobolevCast (by ring : s = (s - 1) + 1) (w.1 k : TorusSobolev n s))) ξ).congr
            fun m ↦ by simp [w1, partDeriv_coeff, sobolevCast_coeff, sobolevInclusion_coeff]))
        0).symm
      simp only [w1, sobolevCast_coeff, sobolevInclusion_coeff] at hdiv
      rw [hdiv]
      simp⟩

@[simp] theorem convSuperOp_coeff {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (w : DivFreeTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convSuperOp hn hs w k : TorusSobolev n (s - 1)).coeff ξ =
      ∑ j : Fin n, ∑' m : Fin n → ℤ,
        (w.1 j : TorusSobolev n s).coeff (ξ - m) *
          ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (w.1 k : TorusSobolev n s).coeff m) := by
  exact convSuperBilin_coeff hn hs _ _ k ξ

/-- Conservative vs convective Fourier-coefficient equality for `convSuperOp`: when `div w = 0`,
`convSuperOp` equals `∑_j ∂_j (w_j w_k)` at every Fourier mode `ξ`. -/
theorem convSuperOp_coeff_eq_divProd {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (w : DivFreeTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convSuperOp hn hs w k : TorusSobolev n (s - 1)).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (w.1 j : TorusSobolev n s).coeff (ξ - m) *
          (w.1 k : TorusSobolev n s).coeff m := by
  have hs1 : 0 ≤ s - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let w1 : DivFreeTorusSobolev n ((s - 1) + 1) :=
    ⟨fun j ↦ ⟨sobolevCast (by ring : s = (s - 1) + 1) (w.1 j : TorusSobolev n s),
        mem_meanZeroSubmodule.2 <| by simp [mem_meanZeroSubmodule.1 (w.1 j).2]⟩,
      mem_divFreeSubmodule.2 fun ξ ↦ by simpa using mem_divFreeSubmodule.1 w.2 ξ⟩
  have hdiv := (sum_partDeriv_mul_eq_conv_divFree hs1 w1
    (sobolevInclusion (by linarith : s - 1 ≤ (s - 1) + 1)
      (sobolevCast (by ring : s = (s - 1) + 1) (w.1 k : TorusSobolev n s)))
    (fun j ζ ↦ by
      refine ((summable_conv_coeff_of_nonneg hs1 hs1
        (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1)
          (w.1 j : TorusSobolev n s)))
        (sobolevInclusion (by linarith : s - 1 ≤ (s - 1) + 1)
          (sobolevCast (by ring : s = (s - 1) + 1) (w.1 k : TorusSobolev n s))) ζ).congr
        fun m ↦ by simp [w1, partDeriv_coeff, sobolevCast_coeff, sobolevInclusion_coeff])) ξ).symm
  simpa [convSuperOp_coeff, w1, sobolevCast_coeff, sobolevInclusion_coeff] using hdiv

/-- **Theorem 3(ii) — Quadratic bound (``, `\eqref{eq:mik40}`)**: for `n ≥ 2` and
`s > n / 2`, `‖convSuperOp hn hs w‖ ≤ C * ‖w‖ ^ 2`. -/
theorem norm_convSuperOp_le {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : DivFreeTorusSobolev n s, ‖convSuperOp hn hs w‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := norm_convSuperBilin_le hn hs
  refine ⟨C, hC, fun w ↦ ?_⟩
  have h1 := hbound (fun j ↦ (w.1 j : TorusSobolev n s)) (fun k ↦ (w.1 k : TorusSobolev n s))
  have hnorm : ‖(fun j ↦ (w.1 j : TorusSobolev n s))‖ = ‖w‖ := by
    change _ = ‖w.1‖
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w.1)).2 fun j ↦ ?_
      simpa [Submodule.norm_coe] using norm_le_pi_norm w.1 j
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
      change ‖(w.1 j : TorusSobolev n s)‖ ≤ _
      exact norm_le_pi_norm (fun i ↦ (w.1 i : TorusSobolev n s)) j
  have hcoe : ‖convSuperOp hn hs w‖ = ‖convSuperBilin hn hs
      (fun j ↦ (w.1 j : TorusSobolev n s)) (fun k ↦ (w.1 k : TorusSobolev n s))‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      change ‖(convSuperOp hn hs w k : TorusSobolev n (s - 1))‖ ≤ _
      exact norm_le_pi_norm (convSuperBilin hn hs _ _) k
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ ?_
      exact norm_le_pi_norm (convSuperOp hn hs w) k
  calc
    ‖convSuperOp hn hs w‖
      = ‖convSuperBilin hn hs (fun j ↦ (w.1 j : TorusSobolev n s))
          (fun k ↦ (w.1 k : TorusSobolev n s))‖ := hcoe
    _ ≤ C * ‖(fun j ↦ (w.1 j : TorusSobolev n s))‖ *
          ‖(fun k ↦ (w.1 k : TorusSobolev n s))‖ := h1
    _ = C * ‖w‖ ^ 2 := by rw [hnorm, sq, _root_.mul_assoc]

private lemma convSuperBilin_sub_bound {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s)
    (C : ℝ) (hbound : ∀ v₁ v₂ : VecTorusSobolev n s,
      ‖convSuperBilin hn hs v₁ v₂‖ ≤ C * ‖v₁‖ * ‖v₂‖)
    (v₁ v₂ : VecTorusSobolev n s) :
    ‖convSuperBilin hn hs v₁ v₁ - convSuperBilin hn hs v₂ v₂‖ ≤
      C * ‖v₁ - v₂‖ * (‖v₁‖ + ‖v₂‖) := by
  have hs1 : 0 ≤ s - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdecomp :
      convSuperBilin hn hs v₁ v₁ - convSuperBilin hn hs v₂ v₂ =
        convSuperBilin hn hs (v₁ - v₂) v₁ + convSuperBilin hn hs v₂ (v₁ - v₂) := by
    ext1 k; apply TorusSobolev.ext_coeff; intro ξ
    simp only [Pi.sub_apply, Pi.add_apply, TorusSobolev.sub_coeff, TorusSobolev.add_coeff,
      convSuperBilin_coeff]
    have hsum1 (j : Fin n) : Summable fun m ↦ (v₁ j).coeff (ξ - m) *
        ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m) :=
      (summable_conv_coeff_of_nonneg (by linarith) hs1 (v₁ j)
        (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₁ k))) ξ).congr
        fun m ↦ by simp [partDeriv_coeff, sobolevCast_coeff]
    have hsum2 (j : Fin n) : Summable fun m ↦ (v₂ j).coeff (ξ - m) *
        ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m) :=
      (summable_conv_coeff_of_nonneg (by linarith) hs1 (v₂ j)
        (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₂ k))) ξ).congr
        fun m ↦ by simp [partDeriv_coeff, sobolevCast_coeff]
    have hsum3 (j : Fin n) : Summable fun m ↦ (v₂ j).coeff (ξ - m) *
        ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m) :=
      (summable_conv_coeff_of_nonneg (by linarith) hs1 (v₂ j)
        (partDeriv n (s - 1) j (sobolevCast (by ring : s = (s - 1) + 1) (v₁ k))) ξ).congr
        fun m ↦ by simp [partDeriv_coeff, sobolevCast_coeff]
    have hpt (j : Fin n) :
        (∑' m, (v₁ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) -
          (∑' m, (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m)) =
          (∑' m, ((v₁ j).coeff (ξ - m) - (v₂ j).coeff (ξ - m)) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) +
            (∑' m, (v₂ j).coeff (ξ - m) *
              ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
                ((v₁ k).coeff m - (v₂ k).coeff m))) := by
      have ha := (hsum1 j).tsum_sub (hsum3 j)
      have hb := (hsum3 j).tsum_sub (hsum2 j)
      have hc1 : (∑' m, ((v₁ j).coeff (ξ - m) - (v₂ j).coeff (ξ - m)) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) =
          (∑' m, (v₁ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) -
          (∑' m, (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) := by
        rw [← ha]; exact tsum_congr fun m ↦ sub_mul _ _ _
      have hc2 : (∑' m, (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) *
              ((v₁ k).coeff m - (v₂ k).coeff m))) =
          (∑' m, (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m)) -
          (∑' m, (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m)) := by
        have hrew : (fun m ↦ (v₂ j).coeff (ξ - m) *
            ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * ((v₁ k).coeff m - (v₂ k).coeff m))) =
            fun m ↦ (v₂ j).coeff (ξ - m) *
              ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₁ k).coeff m) -
              (v₂ j).coeff (ξ - m) *
                ((2 * Real.pi : ℂ) * Complex.I * (m j : ℂ) * (v₂ k).coeff m) :=
          funext fun m ↦ by ring
        rw [hrew]; exact hb
      rw [hc1, hc2]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have h1 := hbound (v₁ - v₂) v₁
  have h2 := hbound v₂ (v₁ - v₂)
  linarith

/-- **Theorem 3(ii) — Continuity (``, `\eqref{eq:mik39}`)**: for `n ≥ 2` and
`s > n / 2`, `convSuperOp hn hs : \dot{\mathbf{H}}^s_{#\sigma} → \dot{\mathbf{H}}^{s-1}_#` is
continuous. -/
theorem continuous_convSuperOp {n : ℕ} {s : ℝ} (hn : 2 ≤ n) (hs : (n : ℝ) / 2 < s) :
    Continuous (convSuperOp (n := n) hn hs) := by
  obtain ⟨C, hC, hbound⟩ := norm_convSuperBilin_le hn hs
  let toVec : DivFreeTorusSobolev n s → VecTorusSobolev n s :=
    fun w j ↦ (w.1 j : TorusSobolev n s)
  have hcont_toVec : Continuous toVec :=
    continuous_pi fun j ↦ continuous_subtype_val.comp ((continuous_apply j).comp
      continuous_subtype_val)
  have hcont_quad : Continuous fun v : VecTorusSobolev n s ↦ convSuperBilin hn hs v v := by
    rw [Metric.continuous_iff]
    intro v ε hε
    have hden : 0 < C * (2 * ‖v‖ + 1) := by have := norm_nonneg v; positivity
    refine ⟨min 1 (ε / (C * (2 * ‖v‖ + 1))), lt_min zero_lt_one (div_pos hε hden), fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hw1 : ‖w - v‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w - v‖ < ε / (C * (2 * ‖v‖ + 1)) := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_norm : ‖w‖ ≤ ‖v‖ + 1 := by
      calc ‖w‖ = ‖(w - v) + v‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ ‖v‖ + 1 := by linarith
    have hsub := convSuperBilin_sub_bound hn hs C hbound w v
    have hstep1 : C * ‖w - v‖ * (‖w‖ + ‖v‖) ≤ C * ‖w - v‖ * (2 * ‖v‖ + 1) := by
      have hvw : ‖w‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hvw (by positivity)
    have hstep2 : C * ‖w - v‖ * (2 * ‖v‖ + 1) < ε := by
      calc C * ‖w - v‖ * (2 * ‖v‖ + 1) = (C * (2 * ‖v‖ + 1)) * ‖w - v‖ := by ring
        _ < (C * (2 * ‖v‖ + 1)) * (ε / (C * (2 * ‖v‖ + 1))) := mul_lt_mul_of_pos_left hw2 hden
        _ = ε := mul_div_cancel₀ _ hden.ne'
    exact hsub.trans_lt (hstep1.trans_lt hstep2)
  exact continuous_pi fun k ↦ Continuous.subtype_mk
    ((continuous_apply k).comp (hcont_quad.comp hcont_toVec)) _

end SupercriticalConvection

end Papers.arxiv_2111_04170
