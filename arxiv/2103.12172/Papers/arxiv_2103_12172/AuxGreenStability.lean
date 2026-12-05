module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.DifferencePotentials

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Auxiliary Green Stability and General Reznik Difference-Potential Convergence

This module proves the unconditional uniform $\ell^\infty$ stability of the discrete auxiliary
Green operator `auxGreenOp` (`auxGreenOp_norm_le`) and establishes Reznik's general order-`p`
difference-potential convergence theorem (`reznik_error_bound_of_order` and
`reznik_error_bound_of_order_hom`) for the fourth-order compact Helmholtz discretization of
North, Tsynkov, and Turkel (`arXiv:2103.12172v1`, ``,
``, `` line 627) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2103_12172.horizModeOp_evanescent_norm_le`,
  `Papers.arxiv_2103_12172.horizModePropConst`,
  `Papers.arxiv_2103_12172.discreteWronskian_inhom_step`,
  `Papers.arxiv_2103_12172.horizModeOp_propagating_norm_le`,
  `Papers.arxiv_2103_12172.card_propagating_modes_le_floor`:
  modal discrete maximum principle for evanescent modes and discrete Wronskian Gronwall bound for
  propagating modes.
* `Papers.arxiv_2103_12172.auxGreenStabilityConst`,
  `Papers.arxiv_2103_12172.auxGreenOp_norm_le`,
  `Papers.arxiv_2103_12172.norm_compactHelmholtzLHS_le`,
  `Papers.arxiv_2103_12172.norm_diffPotential_le`:
  unconditional uniform $\ell^\infty$ stability of `auxGreenOp` and `diffPotential`.
* `Papers.arxiv_2103_12172.reznikErrorConst`,
  `Papers.arxiv_2103_12172.reznik_error_identity`,
  `Papers.arxiv_2103_12172.reznik_error_bound_of_order`,
  `Papers.arxiv_2103_12172.reznik_error_bound_of_order_hom`:
  general `(p + 2)`-term Reznik difference-potential convergence identity and error bounds.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 453--493), ``
  (lines 542--573), and `` (line 627, citing Reznik).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2103_12172

/-! ### 1. Unconditional Uniform $\ell^\infty$ Stability of `auxGreenOp` -/

private lemma ofReal_mul_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by
  simp [Complex.mul_im]

private lemma sommerfeld_pair_norm_eq {α : ℝ} (hα : 0 < α) (γ : ℝ) {u₀ u₁ : ℂ}
    (hbc : (α : ℂ) * (u₁ - u₀) + Complex.I * (γ : ℂ) * (u₁ + u₀) / 2 = 0) : ‖u₁‖ = ‖u₀‖ := by
  let zP : ℂ := (α : ℂ) + Complex.I * (γ : ℂ) / 2
  let zM : ℂ := (α : ℂ) - Complex.I * (γ : ℂ) / 2
  have hrel : zP * u₁ = zM * u₀ := by dsimp only [zP, zM]; linear_combination hbc
  have hconj : starRingEnd ℂ zP = zM := by
    dsimp only [zP, zM]
    simp only [map_add, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  have hz_re : zP.re = α := by simp [zP, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
  have hz_ne : ‖zP‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
    hα.ne' (by rw [← hz_re, h0, Complex.zero_re])
  have hnorm_eq := congr_arg norm hrel
  rw [norm_mul, norm_mul, ← hconj, RCLike.norm_conj] at hnorm_eq
  exact mul_left_cancel₀ hz_ne hnorm_eq

/-- Homogeneous left fourth-order modal Sommerfeld boundary condition preserves boundary modulus:
`‖v 0‖ = ‖v (Fin.succ 0)‖`. -/
theorem horizModeOp_left_norm_eq {M : ℕ} {h k σ : ℝ} (hh : 0 < h) (hσ : σ < 4)
    {v : Fin (M + 2) → ℂ} (hL : (horizModeOp M h k σ v).2.2 = 0) :
    ‖v 0‖ = ‖v (Fin.succ 0)‖ := by
  rw [horizModeOp_apply_snd_snd] at hL
  have hL' : (horizModeAlpha h k σ : ℂ) * (v (Fin.succ 0) - v 0) +
      Complex.I * ((-horizModeBeta h k σ : ℝ) : ℂ) * (v (Fin.succ 0) + v 0) / 2 = 0 := by
    push_cast; linear_combination hL
  exact (sommerfeld_pair_norm_eq (horizModeAlpha_pos hh k hσ) (-horizModeBeta h k σ) hL').symm

/-- Homogeneous right fourth-order modal Sommerfeld boundary condition preserves boundary modulus:
`‖v (Fin.last (M + 1))‖ = ‖v (Fin.last M).castSucc‖`. -/
theorem horizModeOp_right_norm_eq {M : ℕ} {h k σ : ℝ} (hh : 0 < h) (hσ : σ < 4)
    {v : Fin (M + 2) → ℂ} (hR : (horizModeOp M h k σ v).2.1 = 0) :
    ‖v (Fin.last (M + 1))‖ = ‖v (Fin.last M).castSucc‖ := by
  rw [horizModeOp_apply_snd_fst] at hR
  exact sommerfeld_pair_norm_eq (horizModeAlpha_pos hh k hσ) (horizModeBeta h k σ) hR

/-- **Discrete Maximum Principle for Evanescent Horizontal Modes**: whenever `0 < h`, `k ≠ 0`,
`0 < σ < 4`, and `2 * k ^ 2 ≤ σ / h ^ 2`, any solution `v` of
`horizModeOp M h k σ v = (fHat, 0, 0)` with `∀ m, ‖fHat m‖ ≤ Fmax` (`0 ≤ Fmax`) satisfies
`‖v j‖ ≤ (2 * h ^ 2 / σ) * Fmax` at every node `j : Fin (M + 2)`. -/
theorem horizModeOp_evanescent_norm_le {M : ℕ} {h k σ Fmax : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) (hevan : 2 * k ^ 2 ≤ σ / h ^ 2) (hF0 : 0 ≤ Fmax)
    {v : Fin (M + 2) → ℂ} {fHat : Fin M → ℂ} (hv : horizModeOp M h k σ v = (fHat, 0, 0))
    (hf : ∀ m : Fin M, ‖fHat m‖ ≤ Fmax) (j : Fin (M + 2)) :
    ‖v j‖ ≤ (2 * h ^ 2 / σ) * Fmax := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have hv0 : v = 0 := horizModeOp_injective 0 hh hk hσ
      (by rw [hv, Subsingleton.elim fHat 0, map_zero]; rfl)
    rw [hv0, Pi.zero_apply, norm_zero]; have := hσ.1; positivity
  · obtain ⟨mStar, _, hmStar⟩ := Finset.exists_max_image Finset.univ
      (fun m : Fin M ↦ ‖v m.succ.castSucc‖) ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    have hL : (horizModeOp M h k σ v).2.2 = 0 := by rw [hv]
    have hR : (horizModeOp M h k σ v).2.1 = 0 := by rw [hv]
    have hnorm_all : ∀ i : Fin (M + 2), ‖v i‖ ≤ ‖v mStar.succ.castSucc‖ := fun i ↦ by
      by_cases hi0 : i.1 = 0
      · rw [show i = 0 from Fin.ext hi0, horizModeOp_left_norm_eq hh hσ.2 hL,
          show Fin.succ (0 : Fin (M + 1)) = (⟨0, hM_pos⟩ : Fin M).succ.castSucc from
            Fin.ext (by simp)]
        exact hmStar ⟨0, hM_pos⟩ (Finset.mem_univ _)
      · by_cases hiM : i.1 = M + 1
        · rw [show i = Fin.last (M + 1) from Fin.ext hiM, horizModeOp_right_norm_eq hh hσ.2 hR,
            show (Fin.last M).castSucc = (⟨M - 1, by omega⟩ : Fin M).succ.castSucc from
              Fin.ext (by simp; omega)]
          exact hmStar ⟨M - 1, by omega⟩ (Finset.mem_univ _)
        · rw [show i = (⟨i.1 - 1, by omega⟩ : Fin M).succ.castSucc from Fin.ext (by simp; omega)]
          exact hmStar ⟨i.1 - 1, by omega⟩ (Finset.mem_univ _)
    have hA_pos : 0 < horizModeA h k σ := horizModeA_pos hh k hσ.2
    have hnegB : σ / (2 * h ^ 2) ≤ -horizModeB h k σ := by
      rw [horizModeB_def, neg_div]
      have : k ^ 2 * (1 - σ / 12) ≤ k ^ 2 := by nlinarith [sq_nonneg k, hσ.1]
      linarith [show σ / (2 * h ^ 2) = (1 / 2) * (σ / h ^ 2) by ring]
    have hint := congr_fun (congr_arg Prod.fst hv) mStar
    rw [horizModeOp_apply_fst] at hint
    let A := horizModeA h k σ; let B := horizModeB h k σ
    have hrearr : ((2 * A - B : ℝ) : ℂ) * v mStar.succ.castSucc =
        (A : ℂ) * v mStar.succ.succ + (A : ℂ) * v mStar.castSucc.castSucc - fHat mStar := by
      dsimp only [A, B]; push_cast; linear_combination -hint
    have h2AB_pos : 0 < 2 * A - B := by
      have : 0 < σ / (2 * h ^ 2) := by have := hσ.1; positivity
      dsimp only [A, B]; linarith
    have hle := congr_arg norm hrearr
    rw [norm_mul, Complex.norm_of_nonneg h2AB_pos.le] at hle
    have hrhs : ‖(A : ℂ) * v mStar.succ.succ +
          (A : ℂ) * v mStar.castSucc.castSucc - fHat mStar‖ ≤
        2 * A * ‖v mStar.succ.castSucc‖ + Fmax := by
      have h1 := norm_sub_le ((A : ℂ) * v mStar.succ.succ + (A : ℂ) * v mStar.castSucc.castSucc)
        (fHat mStar)
      have h2 := norm_add_le ((A : ℂ) * v mStar.succ.succ) ((A : ℂ) * v mStar.castSucc.castSucc)
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hA_pos.le] at h2
      have h3 := mul_le_mul_of_nonneg_left (hnorm_all mStar.succ.succ) hA_pos.le
      have h4 := mul_le_mul_of_nonneg_left (hnorm_all mStar.castSucc.castSucc) hA_pos.le
      linarith [hf mStar]
    have hσ_bound : (σ / (2 * h ^ 2)) * ‖v mStar.succ.castSucc‖ ≤ Fmax :=
      (mul_le_mul_of_nonneg_right hnegB (norm_nonneg _)).trans (by linarith)
    have hσ0 := hσ.1
    have hmul := mul_le_mul_of_nonneg_left hσ_bound (by positivity : 0 ≤ 2 * h ^ 2 / σ)
    have hcancel : (2 * h ^ 2 / σ) * ((σ / (2 * h ^ 2)) * ‖v mStar.succ.castSucc‖) =
        ‖v mStar.succ.castSucc‖ := by have := hh.ne'; have := hσ0.ne'; field_simp
    rw [hcancel] at hmul; exact (hnorm_all j).trans hmul

/-- Explicit grid-independent $\ell^\infty$ stability constant for propagating and near-cutoff
horizontal tridiagonal modes ($\sigma / h^2 < 2 k^2$) on an auxiliary interval of half-width
$L_x > 0$ at wavenumber $k \neq 0$. -/
noncomputable def horizModePropConst (Lx k : ℝ) : ℝ :=
  let E := Real.exp (2 * (1 + 6 * k ^ 2) * Lx)
  let C₀ := 1 + 2 * |k| * (1 + k ^ 2 / 8)
  ((E * C₀) ^ 2 * ((24 + k ^ 2) / (2 * |k|)) + 12 * E) * Lx

/-- Definitional unfolding of `horizModePropConst`. -/
theorem horizModePropConst_def (Lx k : ℝ) :
    horizModePropConst Lx k =
      ((Real.exp (2 * (1 + 6 * k ^ 2) * Lx) * (1 + 2 * |k| * (1 + k ^ 2 / 8))) ^ 2 *
          ((24 + k ^ 2) / (2 * |k|)) +
        12 * Real.exp (2 * (1 + 6 * k ^ 2) * Lx)) * Lx := by rfl

/-- Strict positivity of `horizModePropConst Lx k` whenever `0 < Lx` and `k ≠ 0`. -/
theorem horizModePropConst_pos {Lx k : ℝ} (hLx : 0 < Lx) (hk : k ≠ 0) :
    0 < horizModePropConst Lx k := by
  rw [horizModePropConst_def]; have : 0 < |k| := abs_pos.mpr hk; positivity

private lemma horizMode_prop_coeff_bounds {h k σ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hσ : 0 < σ ∧ σ < 4) (hprop : σ / h ^ 2 < 2 * k ^ 2) :
    1 / 3 ≤ h ^ 2 * horizModeA h k σ ∧ 5 / 6 ≤ h * horizModeAlpha h k σ ∧
      h * horizModeAlpha h k σ ≤ 1 + k ^ 2 / 24 ∧ |k| / 2 ≤ |horizModeBeta h k σ| ∧
      |horizModeBeta h k σ| ≤ |k| * (1 + k ^ 2 / 8) ∧ |horizModeB h k σ| ≤ 2 * k ^ 2 := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hk2h2_le : k ^ 2 * h ^ 2 ≤ k ^ 2 := by
    have : h ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg k]
  have hk2h2_nn : 0 ≤ k ^ 2 * h ^ 2 := by positivity
  have hA_eq : h ^ 2 * horizModeA h k σ = 1 - σ / 6 + k ^ 2 * h ^ 2 / 12 := by
    rw [horizModeA_def]; field_simp
  have hα_eq : h * horizModeAlpha h k σ = 1 - σ / 24 + k ^ 2 * h ^ 2 / 24 := by
    rw [horizModeAlpha_def]; field_simp
  have hβ_fac_pos : 0 < 1 - σ / 8 + k ^ 2 * h ^ 2 / 8 := by linarith [hσ.2]
  have hβ_abs : |horizModeBeta h k σ| = |k| * (1 - σ / 8 + k ^ 2 * h ^ 2 / 8) := by
    rw [horizModeBeta_def, abs_mul, abs_of_pos hβ_fac_pos]
  refine ⟨by linarith [hσ.2], by linarith [hσ.2], by linarith [hσ.1], ?_, ?_, ?_⟩
  · rw [hβ_abs, div_eq_mul_inv]
    have h12 : (2 : ℝ)⁻¹ ≤ 1 - σ / 8 + k ^ 2 * h ^ 2 / 8 := by linarith [hσ.2]
    exact mul_le_mul_of_nonneg_left h12 (abs_nonneg k)
  · rw [hβ_abs]; exact mul_le_mul_of_nonneg_left (by linarith [hσ.1]) (abs_nonneg k)
  · rw [horizModeB_def, neg_div, abs_le]
    have hσh_pos : 0 < σ / h ^ 2 := by have := hσ.1; positivity
    have h12_nn : 0 ≤ k ^ 2 * (1 - σ / 12) := mul_nonneg (sq_nonneg k) (by linarith [hσ.2])
    have h12_le : k ^ 2 * (1 - σ / 12) ≤ k ^ 2 := by nlinarith [sq_nonneg k, hσ.1]
    exact ⟨by linarith, by linarith [sq_nonneg k]⟩

private lemma sum_fin_succ_sub_castSucc {M : ℕ} (f : Fin (M + 1) → ℝ) :
    (∑ m : Fin M, (f m.succ - f m.castSucc)) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun r : Fin (M + 1) ↦ f r.castSucc)
    simp_rw [Fin.succ_castSucc] at hih ⊢
    rw [hih, Fin.succ_last, Fin.castSucc_zero]; ring

/-- Stepwise inhomogeneous discrete Wronskian balance along a 1D tridiagonal profile `v`. -/
theorem discreteWronskian_inhom_step {M : ℕ} (h k σ : ℝ) (v : Fin (M + 2) → ℂ) (m : Fin M) :
    horizModeA h k σ * (discreteWronskian v m.succ - discreteWronskian v m.castSucc) =
      (starRingEnd ℂ (v m.succ.castSucc) * (horizModeOp M h k σ v).1 m).im := by
  let A := horizModeA h k σ; let B := horizModeB h k σ
  let v₀ := v m.castSucc.castSucc; let v₁ := v m.succ.castSucc; let v₂ := v m.succ.succ
  have hprod : starRingEnd ℂ v₁ * (horizModeOp M h k σ v).1 m =
      (A : ℂ) * (starRingEnd ℂ v₁ * v₂) + (A : ℂ) * (starRingEnd ℂ v₁ * v₀) +
        ((B - 2 * A : ℝ) : ℂ) * (starRingEnd ℂ v₁ * v₁) := by
    rw [horizModeOp_apply_fst]; dsimp only [A, B, v₀, v₁, v₂]; push_cast; ring
  have him := congr_arg Complex.im hprod
  have hself : (starRingEnd ℂ v₁ * v₁).im = 0 := by simp [Complex.mul_im]; ring
  have hswap : (starRingEnd ℂ v₁ * v₀).im = -(starRingEnd ℂ v₀ * v₁).im := by
    simp [Complex.mul_im]; ring
  simp only [Complex.add_im, ofReal_mul_im] at him
  rw [hself, mul_zero, add_zero, hswap] at him
  rw [discreteWronskian_def, discreteWronskian_def, Fin.succ_castSucc]
  change A * ((starRingEnd ℂ v₁ * v₂).im - (starRingEnd ℂ v₀ * v₁).im) = _; linarith

/-- Global inhomogeneous discrete Wronskian telescoping identity across `Fin M`. -/
theorem discreteWronskian_inhom_sum {M : ℕ} (h k σ : ℝ) (v : Fin (M + 2) → ℂ) :
    horizModeA h k σ * (discreteWronskian v (Fin.last M) - discreteWronskian v 0) =
      ∑ m : Fin M, (starRingEnd ℂ (v m.succ.castSucc) * (horizModeOp M h k σ v).1 m).im := by
  rw [← sum_fin_succ_sub_castSucc (discreteWronskian v), Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ discreteWronskian_inhom_step h k σ v m

private lemma sommerfeld_pair_decomp {α : ℝ} (hα : 0 < α) (γ : ℝ) {u₀ u₁ : ℂ}
    (hbc : (α : ℂ) * (u₁ - u₀) + Complex.I * (γ : ℂ) * (u₁ + u₀) / 2 = 0) :
    let s := (u₁ + u₀) / 2
    u₁ - u₀ = -Complex.I * ((γ / α : ℝ) : ℂ) * s ∧
      u₀ = (1 + Complex.I * ((γ / (2 * α) : ℝ) : ℂ)) * s ∧
      (starRingEnd ℂ u₀ * u₁).im = -(γ / α) * ‖s‖ ^ 2 := by
  intro s
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hdiff : u₁ - u₀ = -Complex.I * ((γ / α : ℝ) : ℂ) * s := by
    apply mul_left_cancel₀ hαC; dsimp only [s]; push_cast
    rw [show (α : ℂ) * (-Complex.I * ((γ : ℂ) / (α : ℂ)) * ((u₁ + u₀) / 2)) =
      -Complex.I * (γ : ℂ) * (u₁ + u₀) / 2 by field_simp]
    linear_combination hbc
  have hu₀ : u₀ = (1 + Complex.I * ((γ / (2 * α) : ℝ) : ℂ)) * s := by
    rw [show u₀ = s - (u₁ - u₀) / 2 by dsimp only [s]; ring, hdiff]; push_cast; field_simp; ring
  have hu₁ : u₁ = (1 - Complex.I * ((γ / (2 * α) : ℝ) : ℂ)) * s := by
    rw [show u₁ = s + (u₁ - u₀) / 2 by dsimp only [s]; ring, hdiff]; push_cast; field_simp; ring
  refine ⟨hdiff, hu₀, ?_⟩
  let d : ℝ := γ / (2 * α)
  have hprod : starRingEnd ℂ u₀ * u₁ =
      ((1 - Complex.I * (d : ℂ)) ^ 2) * (starRingEnd ℂ s * s) := by
    rw [hu₀, hu₁]; simp only [d, map_mul, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hss : starRingEnd ℂ s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by rw [RCLike.conj_mul]; norm_cast
  have h1d : ((1 - Complex.I * (d : ℂ)) ^ 2).im = -2 * d := by
    simp [sq, Complex.mul_im, Complex.mul_re]; ring
  rw [hprod, hss, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, h1d]
  dsimp only [d]; ring

private lemma horizMode_left_flux_and_init {M : ℕ} {Lx h k σ Vmax Fmax : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0) (hσ : 0 < σ ∧ σ < 4)
    (hprop : σ / h ^ 2 < 2 * k ^ 2) (hMh : (M : ℝ) * h ≤ 2 * Lx) (hV0 : 0 ≤ Vmax)
    (hF0 : 0 ≤ Fmax) {v : Fin (M + 2) → ℂ} {fHat : Fin M → ℂ}
    (hv : horizModeOp M h k σ v = (fHat, 0, 0)) (hV : ∀ i : Fin (M + 2), ‖v i‖ ≤ Vmax)
    (hf : ∀ m : Fin M, ‖fHat m‖ ≤ Fmax) :
    let sL := (v (Fin.succ 0) + v 0) / 2
    ‖sL‖ ^ 2 ≤ ((24 + k ^ 2) / (2 * |k|)) * Lx * Vmax * Fmax ∧
      ‖v 0‖ + ‖v (Fin.succ 0) - v 0‖ / h ≤ (1 + 2 * |k| * (1 + k ^ 2 / 8)) * ‖sL‖ := by
  intro sL
  obtain ⟨hA_lo, hα_lo, hα_hi, hβ_lo, hβ_hi, _⟩ := horizMode_prop_coeff_bounds hh hh1 hσ hprop
  have hA_pos : 0 < horizModeA h k σ := horizModeA_pos hh k hσ.2
  have hα_pos : 0 < horizModeAlpha h k σ := horizModeAlpha_pos hh k hσ.2
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hR_raw : (horizModeOp M h k σ v).2.1 = 0 := by rw [hv]
  rw [horizModeOp_apply_snd_fst] at hR_raw
  have hL_raw : (horizModeOp M h k σ v).2.2 = 0 := by rw [hv]
  rw [horizModeOp_apply_snd_snd] at hL_raw
  have hL_bc : (horizModeAlpha h k σ : ℂ) * (v (Fin.succ 0) - v 0) +
      Complex.I * ((-horizModeBeta h k σ : ℝ) : ℂ) * (v (Fin.succ 0) + v 0) / 2 = 0 := by
    push_cast; linear_combination hL_raw
  obtain ⟨hdL, hv0_eq, hWL_im⟩ := sommerfeld_pair_decomp hα_pos (-horizModeBeta h k σ) hL_bc
  obtain ⟨_, _, hWR_im⟩ := sommerfeld_pair_decomp hα_pos (horizModeBeta h k σ) hR_raw
  let sR : ℂ := (v (Fin.last (M + 1)) + v (Fin.last M).castSucc) / 2
  have htel := discreteWronskian_inhom_sum h k σ v
  rw [congr_arg Prod.fst hv, discreteWronskian_def, Fin.succ_last, hWR_im,
    discreteWronskian_def, Fin.castSucc_zero, hWL_im] at htel
  have hflux_id : -(horizModeA h k σ * horizModeBeta h k σ / horizModeAlpha h k σ) *
      (‖sL‖ ^ 2 + ‖sR‖ ^ 2) =
      ∑ m : Fin M, (starRingEnd ℂ (v m.succ.castSucc) * fHat m).im := by
    dsimp only [sL, sR] at *; rw [← htel]; ring
  have hflux_abs :
      (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) * ‖sL‖ ^ 2 ≤
        (M : ℝ) * Vmax * Fmax := by
    have hlhs_abs :
        |-(horizModeA h k σ * horizModeBeta h k σ / horizModeAlpha h k σ) *
            (‖sL‖ ^ 2 + ‖sR‖ ^ 2)| =
          (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) *
            (‖sL‖ ^ 2 + ‖sR‖ ^ 2) := by
      rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hA_pos, abs_of_pos hα_pos,
        abs_of_nonneg (by positivity : 0 ≤ ‖sL‖ ^ 2 + ‖sR‖ ^ 2)]
    have hsum_le : |∑ m : Fin M, (starRingEnd ℂ (v m.succ.castSucc) * fHat m).im| ≤
        (M : ℝ) * Vmax * Fmax := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : Fin M ↦ Vmax * Fmax) fun m _ ↦
        (Complex.abs_im_le_norm _).trans ?_).trans_eq ?_
      · rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hV _) (hf m) (norm_nonneg _) hV0
      · simp [mul_assoc]
    have hle1 : (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) * ‖sL‖ ^ 2 ≤
        (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) *
          (‖sL‖ ^ 2 + ‖sR‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖sR‖]) (by positivity)
    rw [← hflux_id, hlhs_abs] at hsum_le; exact hle1.trans hsum_le
  refine ⟨?_, ?_⟩
  · have hcoeff_h : 4 * |k| / (24 + k ^ 2) ≤
        h * (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) := by
      have hid : h * (horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) =
          ((h ^ 2 * horizModeA h k σ) * |horizModeBeta h k σ|) / (h * horizModeAlpha h k σ) := by
        have := hh.ne'; field_simp
      rw [hid, show 4 * |k| / (24 + k ^ 2) = (|k| / 6) / (1 + k ^ 2 / 24) by field_simp; ring]
      exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))
          (mul_pos hh hα_pos) hα_hi)
    have hmul_h : (4 * |k| / (24 + k ^ 2)) * ‖sL‖ ^ 2 ≤ 2 * Lx * Vmax * Fmax := by
      calc (4 * |k| / (24 + k ^ 2)) * ‖sL‖ ^ 2
          ≤ h * ((horizModeA h k σ * |horizModeBeta h k σ| / horizModeAlpha h k σ) *
              ‖sL‖ ^ 2) := by
            linarith [mul_le_mul_of_nonneg_right hcoeff_h (sq_nonneg ‖sL‖)]
        _ ≤ h * ((M : ℝ) * Vmax * Fmax) := mul_le_mul_of_nonneg_left hflux_abs hh.le
        _ = ((M : ℝ) * h) * (Vmax * Fmax) := by ring
        _ ≤ 2 * Lx * Vmax * Fmax := by
            linarith [mul_le_mul_of_nonneg_right hMh (mul_nonneg hV0 hF0)]
    have hmul2 := mul_le_mul_of_nonneg_left hmul_h (by positivity : 0 ≤ (24 + k ^ 2) / (4 * |k|))
    have hcl : ((24 + k ^ 2) / (4 * |k|)) * ((4 * |k| / (24 + k ^ 2)) * ‖sL‖ ^ 2) = ‖sL‖ ^ 2 := by
      have hk_ne : |k| ≠ 0 := hk_abs.ne'; have h24_ne : (24 + k ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
    have hcr : ((24 + k ^ 2) / (4 * |k|)) * (2 * Lx * Vmax * Fmax) =
        ((24 + k ^ 2) / (2 * |k|)) * Lx * Vmax * Fmax := by
      have := hk_abs.ne'; field_simp; ring
    rwa [hcl, hcr] at hmul2
  · have h2α_pos : 0 < 2 * horizModeAlpha h k σ := mul_pos two_pos hα_pos
    have hv0_norm : ‖v 0‖ ≤ (1 + (3 / 5) * |horizModeBeta h k σ|) * ‖sL‖ := by
      rw [hv0_eq, norm_mul]
      have h1_norm := norm_add_le (1 : ℂ)
        (Complex.I * ((-horizModeBeta h k σ / (2 * horizModeAlpha h k σ) : ℝ) : ℂ))
      rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_neg, abs_of_pos h2α_pos] at h1_norm
      have hquot : |horizModeBeta h k σ| / (2 * horizModeAlpha h k σ) ≤
          (3 / 5) * |horizModeBeta h k σ| := by
        have h2α_ge : (5 / 3 : ℝ) ≤ 2 * horizModeAlpha h k σ := by nlinarith
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h2α_ge).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (h1_norm.trans (by linarith)) (norm_nonneg sL)
    have hd0_norm : ‖v (Fin.succ 0) - v 0‖ / h ≤ (6 / 5) * |horizModeBeta h k σ| * ‖sL‖ := by
      rw [hdL, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hα_pos,
        show ((|horizModeBeta h k σ| / horizModeAlpha h k σ) * ‖sL‖) / h =
          (|horizModeBeta h k σ| / (h * horizModeAlpha h k σ)) * ‖sL‖ by
          have := hh.ne'; field_simp]
      exact mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hα_lo).trans_eq (by ring))
        (norm_nonneg sL)
    have hβ_bound : 1 + (9 / 5) * |horizModeBeta h k σ| ≤ 1 + 2 * |k| * (1 + k ^ 2 / 8) := by
      nlinarith [abs_nonneg (horizModeBeta h k σ)]
    have hsum_id : (1 + (3 / 5) * |horizModeBeta h k σ|) * ‖sL‖ +
        (6 / 5) * |horizModeBeta h k σ| * ‖sL‖ =
        (1 + (9 / 5) * |horizModeBeta h k σ|) * ‖sL‖ := by ring
    exact (add_le_add hv0_norm hd0_norm).trans
      (hsum_id.le.trans (mul_le_mul_of_nonneg_right hβ_bound (norm_nonneg sL)))

private lemma discrete_gronwall_fin {M : ℕ} {K h Lx Fmax : ℝ}
    (hK : 0 < K) (hh : 0 < h) (hF0 : 0 ≤ Fmax) (hMh : (M : ℝ) * h ≤ 2 * Lx)
    {W : Fin (M + 1) → ℝ} (hW0 : 0 ≤ W 0)
    (hstep : ∀ m : Fin M, W m.succ ≤ (1 + K * h) * W m.castSucc + 3 * h * Fmax)
    (r : Fin (M + 1)) :
    W r ≤ Real.exp (2 * K * Lx) * W 0 + 6 * Real.exp (2 * K * Lx) * Lx * Fmax := by
  have hind : ∀ j : Fin (M + 1),
      W j ≤ (1 + K * h) ^ j.1 * W 0 + (1 + K * h) ^ j.1 * (3 * (j.1 : ℝ) * h * Fmax) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ m ih =>
      have h1_le : 1 ≤ (1 + K * h) ^ (m.1 + 1) := one_le_pow₀ (by linarith [mul_pos hK hh])
      have hmul_ih := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + K * h)
      simp only [Fin.val_castSucc] at hmul_ih; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      calc W m.succ ≤ (1 + K * h) * W m.castSucc + 3 * h * Fmax := hstep m
        _ ≤ (1 + K * h) * ((1 + K * h) ^ m.1 * W 0 +
              (1 + K * h) ^ m.1 * (3 * (m.1 : ℝ) * h * Fmax)) +
            (1 + K * h) ^ (m.1 + 1) * (3 * h * Fmax) :=
          add_le_add hmul_ih (le_mul_of_one_le_left (by positivity) h1_le)
        _ = (1 + K * h) ^ (m.1 + 1) * W 0 +
              (1 + K * h) ^ (m.1 + 1) * (3 * ((m.1 : ℝ) + 1) * h * Fmax) := by
          rw [pow_succ']; ring
  have hpow : (1 + K * h) ^ r.1 ≤ Real.exp (2 * K * Lx) := by
    have h1 : (1 + K * h) ^ r.1 ≤ (1 + K * h) ^ M :=
      pow_le_pow_right₀ (by linarith [mul_pos hK hh]) (Nat.le_of_lt_succ r.isLt)
    have h2 : (1 + K * h) ^ M ≤ (Real.exp (K * h)) ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * h)]) M
    exact h1.trans (h2.trans (((Real.exp_nat_mul (K * h) M).symm).trans_le
      (Real.exp_le_exp.mpr (by nlinarith))))
  have hrM : (r.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have hrh : 3 * (r.1 : ℝ) * h * Fmax ≤ 6 * Lx * Fmax := by
    have : (r.1 : ℝ) * h ≤ 2 * Lx := (mul_le_mul_of_nonneg_right hrM hh.le).trans hMh
    nlinarith
  calc W r ≤ (1 + K * h) ^ r.1 * W 0 + (1 + K * h) ^ r.1 * (3 * (r.1 : ℝ) * h * Fmax) := hind r
    _ ≤ Real.exp (2 * K * Lx) * W 0 + Real.exp (2 * K * Lx) * (6 * Lx * Fmax) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow hW0)
        (mul_le_mul hpow hrh (by positivity) (Real.exp_pos _).le)
    _ = Real.exp (2 * K * Lx) * W 0 + 6 * Real.exp (2 * K * Lx) * Lx * Fmax := by ring

/-- **Wronskian Flux and Discrete Gronwall Stability for Propagating Modes**: whenever
`0 < h ≤ 1`, `k ≠ 0`, `0 < σ < 4`, `σ / h ^ 2 < 2 * k ^ 2`, `0 < Lx`, and
`((M : ℝ) + 1) * h ≤ 2 * Lx`, any solution `v` of `horizModeOp M h k σ v = (fHat, 0, 0)` with
`∀ m, ‖fHat m‖ ≤ Fmax` (`0 ≤ Fmax`) satisfies `‖v j‖ ≤ horizModePropConst Lx k * Fmax` at every
node `j : Fin (M + 2)`. -/
theorem horizModeOp_propagating_norm_le {M : ℕ} {Lx h k σ Fmax : ℝ}
    (hLx : 0 < Lx) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hσ : 0 < σ ∧ σ < 4) (hprop : σ / h ^ 2 < 2 * k ^ 2)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hF0 : 0 ≤ Fmax)
    {v : Fin (M + 2) → ℂ} {fHat : Fin M → ℂ} (hv : horizModeOp M h k σ v = (fHat, 0, 0))
    (hf : ∀ m : Fin M, ‖fHat m‖ ≤ Fmax) (j : Fin (M + 2)) :
    ‖v j‖ ≤ horizModePropConst Lx k * Fmax := by
  obtain ⟨hA_lo, _, _, _, _, hB_abs⟩ := horizMode_prop_coeff_bounds hh hh1 hσ hprop
  have hA_pos : 0 < horizModeA h k σ := horizModeA_pos hh k hσ.2
  have hAC : (horizModeA h k σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hMh : (M : ℝ) * h ≤ 2 * Lx := by linarith
  let Vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (M + 2) ↦ ‖v i‖)
  have hVmax_ge : ∀ i : Fin (M + 2), ‖v i‖ ≤ Vmax := fun i ↦
    Finset.le_sup' (fun r : Fin (M + 2) ↦ ‖v r‖) (Finset.mem_univ i)
  have hVmax_nn : 0 ≤ Vmax := (norm_nonneg (v 0)).trans (hVmax_ge 0)
  obtain ⟨hsL_sq, hW0_le⟩ :=
    horizMode_left_flux_and_init hh hh1 hk hσ hprop hMh hVmax_nn hF0 hv hVmax_ge hf
  let W : Fin (M + 1) → ℝ := fun r ↦ ‖v r.castSucc‖ + ‖v r.succ - v r.castSucc‖ / h
  have hW_step : ∀ m : Fin M,
      W m.succ ≤ (1 + (1 + 6 * k ^ 2) * h) * W m.castSucc + 3 * h * Fmax := fun m ↦ by
    let v₀ := v m.castSucc.castSucc; let v₁ := v m.succ.castSucc; let v₂ := v m.succ.succ
    have hWm : W m.castSucc = ‖v₀‖ + ‖v₁ - v₀‖ / h := by
      dsimp only [W, v₀, v₁]; rw [Fin.succ_castSucc]
    have hv₁_le : ‖v₁‖ ≤ ‖v₀‖ + h * (‖v₁ - v₀‖ / h) := by
      simpa only [add_sub_cancel, mul_div_cancel₀ _ hh.ne'] using norm_add_le v₀ (v₁ - v₀)
    have hv₁_le_W : ‖v₁‖ ≤ W m.castSucc := by
      rw [hWm]; linarith [mul_le_mul_of_nonneg_right hh1 (by positivity : 0 ≤ ‖v₁ - v₀‖ / h)]
    have hint_m := congr_fun (congr_arg Prod.fst hv) m
    rw [horizModeOp_apply_fst] at hint_m; dsimp only at hint_m
    have hd_eq : v₂ - v₁ =
        (v₁ - v₀) + (fHat m - (horizModeB h k σ : ℂ) * v₁) / (horizModeA h k σ : ℂ) := by
      apply mul_left_cancel₀ hAC; dsimp only [v₀, v₁, v₂]; field_simp; linear_combination hint_m
    have htri1 : ‖(v₁ - v₀) +
          (fHat m - (horizModeB h k σ : ℂ) * v₁) / (horizModeA h k σ : ℂ)‖ ≤
        ‖v₁ - v₀‖ + (‖fHat m‖ + |horizModeB h k σ| * ‖v₁‖) / horizModeA h k σ := by
      have h1 := norm_add_le (v₁ - v₀)
        ((fHat m - (horizModeB h k σ : ℂ) * v₁) / (horizModeA h k σ : ℂ))
      rw [norm_div, Complex.norm_of_nonneg hA_pos.le] at h1
      have h2 := norm_sub_le (fHat m) ((horizModeB h k σ : ℂ) * v₁)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
      exact h1.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h2 hA_pos.le))
    have hdiv := div_le_div_of_nonneg_right htri1 hh.le
    have hsplit : (‖v₁ - v₀‖ + (‖fHat m‖ + |horizModeB h k σ| * ‖v₁‖) / horizModeA h k σ) / h =
        ‖v₁ - v₀‖ / h + (h / (h ^ 2 * horizModeA h k σ)) * ‖fHat m‖ +
          (h * |horizModeB h k σ| / (h ^ 2 * horizModeA h k σ)) * ‖v₁‖ := by
      have := hh.ne'; have := hA_pos.ne'; field_simp; ring
    rw [← hd_eq, hsplit] at hdiv
    have hinvA : h / (h ^ 2 * horizModeA h k σ) ≤ 3 * h :=
      (div_le_div_of_nonneg_left hh.le (by norm_num) hA_lo).trans_eq (by ring)
    have hBA : h * |horizModeB h k σ| / (h ^ 2 * horizModeA h k σ) ≤ 6 * k ^ 2 * h :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB_abs hh.le)
        (by norm_num) hA_lo).trans_eq (by ring)
    have ht1 := mul_le_mul hinvA (hf m) (norm_nonneg _) (by positivity)
    have ht2 := mul_le_mul hBA hv₁_le_W (norm_nonneg _) (by positivity)
    change ‖v₁‖ + ‖v₂ - v₁‖ / h ≤ _; rw [hWm] at *
    have : 0 ≤ h * ‖v₀‖ := by positivity
    nlinarith
  have hW_all := discrete_gronwall_fin (by positivity : 0 < 1 + 6 * k ^ 2) hh hF0 hMh
    (by dsimp only [W]; positivity) hW_step
  have hR : (horizModeOp M h k σ v).2.1 = 0 := by rw [hv]
  let E := Real.exp (2 * (1 + 6 * k ^ 2) * Lx)
  have hVmax_le_W : Vmax ≤ E * W 0 + 6 * E * Lx * Fmax := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    by_cases hi : i.1 < M + 1
    · let r : Fin (M + 1) := ⟨i.1, hi⟩
      rw [show i = r.castSucc from Fin.ext rfl]
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ ‖v r.succ - v r.castSucc‖ / h)).trans
        (hW_all r)
    · rw [show i = Fin.last (M + 1) from Fin.ext (by simp; omega),
        horizModeOp_right_norm_eq hh hσ.2 hR]
      exact (le_add_of_nonneg_right (by positivity :
        0 ≤ ‖v (Fin.last M).succ - v (Fin.last M).castSucc‖ / h)).trans (hW_all (Fin.last M))
  let C₀ := 1 + 2 * |k| * (1 + k ^ 2 / 8)
  let sL := (v (Fin.succ 0) + v 0) / 2
  let D := (E * C₀) ^ 2 * ((24 + k ^ 2) / (2 * |k|)) * Lx
  have hEW0 : E * W 0 ≤ E * C₀ * ‖sL‖ := by
    have h0 : W 0 ≤ C₀ * ‖sL‖ := by simpa only [W, Fin.castSucc_zero] using hW0_le
    exact (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le).trans_eq (by ring)
  let A_val := E * C₀ * ‖sL‖; let B_val := (1 / 2) * Vmax + (D / 2) * Fmax
  have hA_nn : 0 ≤ A_val := by dsimp only [A_val, C₀]; positivity
  have hB_nn : 0 ≤ B_val := by dsimp only [B_val, D, C₀]; positivity
  have hA_sq : A_val ^ 2 ≤ D * Vmax * Fmax :=
    (show A_val ^ 2 = (E * C₀) ^ 2 * ‖sL‖ ^ 2 by dsimp only [A_val]; ring).trans_le
      ((mul_le_mul_of_nonneg_left hsL_sq (sq_nonneg _)).trans_eq (by dsimp only [D]; ring))
  have hB_sq : A_val ^ 2 ≤ B_val ^ 2 := by
    have hid : B_val ^ 2 = ((1 / 2) * Vmax - (D / 2) * Fmax) ^ 2 + D * Vmax * Fmax := by
      dsimp only [B_val]; ring
    linarith [sq_nonneg ((1 / 2) * Vmax - (D / 2) * Fmax)]
  have hAB : A_val ≤ B_val := by nlinarith
  have hconst : D + 12 * E * Lx = horizModePropConst Lx k := by
    rw [horizModePropConst_def]; dsimp only [D, E, C₀]; ring
  have h1 : Vmax ≤ D * Fmax + 12 * E * Lx * Fmax := by
    have : Vmax ≤ B_val + 6 * E * Lx * Fmax := by dsimp only [A_val] at hEW0 hAB; linarith
    dsimp only [B_val] at this; linarith
  exact (hVmax_ge j).trans (h1.trans_eq (by rw [← hconst]; ring))

/-- Lower bound `4 * ((ℓ.1 + 1) / (N + 1)) ^ 2 ≤ Matrix.poissonTridiagEig N ℓ` for every vertical
Dirichlet Laplacian eigenvalue via Jordan's inequality `(2 / π) θ ≤ sin θ` on `[0, π / 2]`. -/
theorem poissonTridiagEig_ge_sq (N : ℕ) (ℓ : Fin N) :
    4 * (((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 ≤ Matrix.poissonTridiagEig N ℓ := by
  rw [Matrix.poissonTridiagEig_def]
  let θ : ℝ := (((ℓ.1 : ℝ) + 1) * Real.pi) / (2 * ((N : ℝ) + 1))
  have hθ_hi : θ ≤ Real.pi / 2 := by
    dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]
    have hℓ : (ℓ.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast le_of_lt (Nat.succ_lt_succ ℓ.isLt)
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin (by dsimp only [θ]; positivity) hθ_hi
  rw [show 2 / Real.pi * θ = ((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1) by
    dsimp only [θ]; have := Real.pi_ne_zero; field_simp] at hsin
  linarith [pow_le_pow_left₀ (by positivity) hsin 2]

/-- **Propagating Vertical Mode Count Bound**: when `2 * Ly = ((N : ℝ) + 1) * h` (`0 < Ly`,
`0 < h`, `k ≠ 0`), at most `Nat.floor (2 * |k| * Ly)` vertical DST-I modes satisfy the
propagating/near-cutoff condition `Matrix.poissonTridiagEig N ℓ / h ^ 2 < 2 * k ^ 2`. -/
theorem card_propagating_modes_le_floor {N : ℕ} {Ly h k : ℝ}
    (hLy : 0 < Ly) (hh : 0 < h) (hk : k ≠ 0) (hN : 2 * Ly = ((N : ℝ) + 1) * h) :
    (by classical exact
      (Finset.univ.filter fun ℓ : Fin N ↦
        Matrix.poissonTridiagEig N ℓ / h ^ 2 < 2 * k ^ 2).card) ≤
      Nat.floor (2 * |k| * Ly) := by
  classical
  let S := Finset.univ.filter fun ℓ : Fin N ↦ Matrix.poissonTridiagEig N ℓ / h ^ 2 < 2 * k ^ 2
  have hinj : Set.InjOn (fun ℓ : Fin N ↦ ℓ.1) (S : Set (Fin N)) := fun _ _ _ _ h ↦ Fin.ext h
  have hmaps : Set.MapsTo (fun ℓ : Fin N ↦ ℓ.1) (S : Set (Fin N))
      (Finset.range (Nat.floor (2 * |k| * Ly)) : Set ℕ) := by
    intro ℓ hℓ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hℓ
    rw [Finset.mem_coe, Finset.mem_range]
    have hσ_ge : (((ℓ.1 : ℝ) + 1) / Ly) ^ 2 ≤ Matrix.poissonTridiagEig N ℓ / h ^ 2 := by
      have heig := div_le_div_of_nonneg_right (poissonTridiagEig_ge_sq N ℓ) (sq_nonneg h)
      have hid : (4 * (((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) / h ^ 2 =
          (((ℓ.1 : ℝ) + 1) / Ly) ^ 2 := by
        have : ((N : ℝ) + 1) ≠ 0 := by positivity
        have := hh.ne'; have := hLy.ne'
        rw [show (4 * (((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) / h ^ 2 =
          (2 * ((ℓ.1 : ℝ) + 1) / (((N : ℝ) + 1) * h)) ^ 2 by field_simp; ring, ← hN]
        field_simp
      rwa [hid] at heig
    have hk_pos : 0 < |k| := abs_pos.mpr hk
    have hsq_lt : (((ℓ.1 : ℝ) + 1) / Ly) ^ 2 < (2 * |k|) ^ 2 := by
      rw [mul_pow, sq_abs]; linarith [sq_pos_of_ne_zero hk, hσ_ge.trans_lt hℓ]
    have hlt_abs : ((ℓ.1 : ℝ) + 1) / Ly < 2 * |k| := by
      by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ (by positivity) hge 2]
    have hle_fl : ((ℓ.1 : ℝ) + 1) ≤ 2 * |k| * Ly := ((div_lt_iff₀ hLy).mp hlt_abs).le
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self ℓ.1)
      ((Nat.le_floor_iff (by positivity)).mpr (by push_cast; exact hle_fl))
  simpa using Finset.card_le_card_of_injOn (fun ℓ : Fin N ↦ ℓ.1) hmaps hinj

private lemma sum_inv_succ_sq_le_two (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  rcases N with _ | m
  · simp
  · have htele : ∀ n : ℕ,
        (∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((n : ℝ) + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ]; push_cast
        let a : ℝ := (n : ℝ) + 1; have ha : 0 < a := by dsimp only [a]; positivity
        have hstep : 1 / (a + 1) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
          rw [show 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) by field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        change (∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2) + 1 / (a + 1) ^ 2 ≤
          2 - 1 / (a + 1)
        linarith
    linarith [htele m, (by positivity : 0 ≤ 1 / ((m : ℝ) + 1))]

private lemma norm_dstOneMatrixC_le (N : ℕ) (i j : Fin N) :
    ‖dstOneMatrixC N i j‖ ≤ Real.sqrt (2 / ((N : ℝ) + 1)) := by
  rw [dstOneMatrixC_apply, Complex.norm_real, Real.norm_eq_abs, Matrix.dstOneMatrix_apply,
    Matrix.discreteSineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma norm_vertSineTransformInt_le {M N : ℕ} {g : Fin M × Fin N → ℂ} {Gmax : ℝ}
    (hg : ∀ p : Fin M × Fin N, ‖g p‖ ≤ Gmax) (ℓ : Fin N) (m : Fin M) :
    ‖vertSineTransformInt g ℓ m‖ ≤ (N : ℝ) * Real.sqrt (2 / ((N : ℝ) + 1)) * Gmax := by
  rw [vertSineTransformInt_def, Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ : Fin N ↦ Real.sqrt (2 / ((N : ℝ) + 1)) * Gmax)
    fun n _ ↦ ?_).trans_eq (by simp [mul_assoc])
  rw [norm_mul]
  exact mul_le_mul (norm_dstOneMatrixC_le N ℓ n) (hg (m, n)) (norm_nonneg _)
    (Real.sqrt_nonneg _)

/-- Explicit grid-independent $\ell^\infty \to \ell^\infty$ stability constant for `auxGreenOp`
depending solely on the auxiliary rectangle half-widths `Lx, Ly` and wavenumber `k`. -/
noncomputable def auxGreenStabilityConst (Lx Ly k : ℝ) : ℝ :=
  4 * |k| * Ly * horizModePropConst Lx k + 8 * Ly ^ 2

/-- Definitional unfolding of `auxGreenStabilityConst`. -/
theorem auxGreenStabilityConst_def (Lx Ly k : ℝ) :
    auxGreenStabilityConst Lx Ly k =
      4 * |k| * Ly * horizModePropConst Lx k + 8 * Ly ^ 2 := by rfl

/-- Strict positivity of `auxGreenStabilityConst Lx Ly k` whenever `0 < Lx`, `0 < Ly`, and
`k ≠ 0`. -/
theorem auxGreenStabilityConst_pos {Lx Ly k : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hk : k ≠ 0) :
    0 < auxGreenStabilityConst Lx Ly k := by
  rw [auxGreenStabilityConst_def]
  have := horizModePropConst_pos hLx hk; have : 0 < |k| := abs_pos.mpr hk; positivity

/-- **Unconditional Uniform $\ell^\infty$ Stability of `auxGreenOp`**: for any `Lx > 0`, `Ly > 0`,
and `k ≠ 0`, whenever `0 < h ≤ 1`, `((M : ℝ) + 1) * h ≤ 2 * Lx`, and
`2 * Ly = ((N : ℝ) + 1) * h`, every interior source `g : Fin M × Fin N → ℂ` bounded by `Gmax ≥ 0`
satisfies `‖auxGreenOp M N h k hh hk g q‖ ≤ auxGreenStabilityConst Lx Ly k * Gmax` at every grid
node `q : Fin (M + 2) × Fin (N + 2)`. -/
theorem auxGreenOp_norm_le {M N : ℕ} {Lx Ly h k Gmax : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (hG0 : 0 ≤ Gmax) {g : Fin M × Fin N → ℂ} (hg : ∀ p : Fin M × Fin N, ‖g p‖ ≤ Gmax)
    (q : Fin (M + 2) × Fin (N + 2)) :
    ‖auxGreenOp M N h k hh hk g q‖ ≤ auxGreenStabilityConst Lx Ly k * Gmax := by
  classical
  have hconst_pos := auxGreenStabilityConst_pos hLx hLy hk
  rw [auxGreenOp_def, fromVertSineModes_def]
  split_ifs with hn
  · let uHat : Fin N → Fin (M + 2) → ℂ := fun ℓ ↦
      (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).symm (vertSineTransformInt g ℓ, 0, 0)
    let w : ℝ := Real.sqrt (2 / ((N : ℝ) + 1))
    let Fmax : ℝ := (N : ℝ) * w * Gmax
    have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have hF0 : 0 ≤ Fmax := by dsimp only [Fmax]; positivity
    have hmode_eq : ∀ ℓ : Fin N,
        horizModeOp M h k (Matrix.poissonTridiagEig N ℓ) (uHat ℓ) =
          (vertSineTransformInt g ℓ, 0, 0) := fun ℓ ↦
      (horizModeEquiv M hh hk (poissonTridiagEig_bounds N ℓ)).apply_symm_apply _
    have hf_le : ∀ (ℓ : Fin N) (m : Fin M), ‖vertSineTransformInt g ℓ m‖ ≤ Fmax :=
      fun ℓ m ↦ norm_vertSineTransformInt_le hg ℓ m
    have hsynth : ‖(dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ q.1) ⟨q.2.1 - 1, by omega⟩‖ ≤
        w * ∑ ℓ : Fin N, ‖uHat ℓ q.1‖ := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_dstOneMatrixC_le N _ ℓ) (norm_nonneg _)
    let P : Fin N → Prop := fun ℓ ↦ Matrix.poissonTridiagEig N ℓ / h ^ 2 < 2 * k ^ 2
    have hsplit_sum : (∑ ℓ : Fin N, ‖uHat ℓ q.1‖) =
        (∑ ℓ ∈ Finset.univ.filter P, ‖uHat ℓ q.1‖) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ P ℓ), ‖uHat ℓ q.1‖) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ P (fun ℓ ↦ ‖uHat ℓ q.1‖)).symm
    have hprop_sum : (∑ ℓ ∈ Finset.univ.filter P, ‖uHat ℓ q.1‖) ≤
        (2 * |k| * Ly * horizModePropConst Lx k) * Fmax := by
      have hcard_real : ((Finset.univ.filter P).card : ℝ) ≤ 2 * |k| * Ly :=
        (Nat.cast_le.mpr (card_propagating_modes_le_floor hLy hh hk hN)).trans
          (Nat.floor_le (by positivity))
      refine (Finset.sum_le_sum fun ℓ hℓ ↦
        horizModeOp_propagating_norm_le hLx hh hh1 hk (poissonTridiagEig_bounds N ℓ)
          (Finset.mem_filter.mp hℓ).2 hM hF0 (hmode_eq ℓ) (hf_le ℓ) q.1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right hcard_real
        (mul_nonneg (horizModePropConst_pos hLx hk).le hF0)]
    have hevan_sum : (∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ P ℓ), ‖uHat ℓ q.1‖) ≤
        (4 * Ly ^ 2) * Fmax := by
      have hterm : ∀ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ P ℓ),
          ‖uHat ℓ q.1‖ ≤ (2 * Ly ^ 2 / ((ℓ.1 : ℝ) + 1) ^ 2) * Fmax := fun ℓ hℓ ↦ by
        have hb := horizModeOp_evanescent_norm_le hh hk (poissonTridiagEig_bounds N ℓ)
          (not_lt.mp (Finset.mem_filter.mp hℓ).2) hF0 (hmode_eq ℓ) (hf_le ℓ) q.1
        have hid : 2 * h ^ 2 / (4 * (((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) =
            2 * Ly ^ 2 / ((ℓ.1 : ℝ) + 1) ^ 2 := by
          have : ((N : ℝ) + 1) ≠ 0 := by positivity
          have : ((ℓ.1 : ℝ) + 1) ≠ 0 := by positivity
          rw [show 2 * h ^ 2 / (4 * (((ℓ.1 : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2) =
            (((N : ℝ) + 1) * h) ^ 2 / (2 * ((ℓ.1 : ℝ) + 1) ^ 2) by field_simp; ring, ← hN]
          field_simp
        exact hb.trans (mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_left (by positivity) (by positivity)
            (poissonTridiagEig_ge_sq N ℓ)).trans_eq hid) hF0)
      calc (∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ P ℓ), ‖uHat ℓ q.1‖)
          ≤ ∑ ℓ : Fin N, (2 * Ly ^ 2 / ((ℓ.1 : ℝ) + 1) ^ 2) * Fmax :=
            (Finset.sum_le_sum hterm).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
        _ = (2 * Ly ^ 2 * Fmax) * (∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) N, Finset.mul_sum]
            exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
        _ ≤ (4 * Ly ^ 2) * Fmax := by
            linarith [mul_le_mul_of_nonneg_left (sum_inv_succ_sq_le_two N)
              (by positivity : 0 ≤ 2 * Ly ^ 2 * Fmax)]
    have hwF : w * Fmax ≤ 2 * Gmax := by
      dsimp only [Fmax, w]
      have hsq : Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sqrt (2 / ((N : ℝ) + 1)) =
          2 / ((N : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
      have hN1_nn : (N : ℝ) + 1 ≠ 0 := by positivity
      calc Real.sqrt (2 / ((N : ℝ) + 1)) * ((N : ℝ) * Real.sqrt (2 / ((N : ℝ) + 1)) * Gmax)
          = (N : ℝ) * (Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sqrt (2 / ((N : ℝ) + 1))) * Gmax := by
            ring
        _ = (2 * (N : ℝ) / ((N : ℝ) + 1)) * Gmax := by rw [hsq]; ring
        _ ≤ 2 * Gmax :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by linarith)) hG0
    calc ‖(dstOneMatrixC N *ᵥ fun ℓ : Fin N ↦ uHat ℓ q.1) ⟨q.2.1 - 1, by omega⟩‖
        ≤ w * (((2 * |k| * Ly * horizModePropConst Lx k) + 4 * Ly ^ 2) * Fmax) :=
          hsynth.trans (mul_le_mul_of_nonneg_left (by rw [hsplit_sum]; linarith) hw_nn)
      _ = ((2 * |k| * Ly * horizModePropConst Lx k) + 4 * Ly ^ 2) * (w * Fmax) := by ring
      _ ≤ ((2 * |k| * Ly * horizModePropConst Lx k) + 4 * Ly ^ 2) * (2 * Gmax) :=
          mul_le_mul_of_nonneg_left hwF (by have := horizModePropConst_pos hLx hk; positivity)
      _ = auxGreenStabilityConst Lx Ly k * Gmax := by rw [auxGreenStabilityConst_def]; ring
  · rw [norm_zero]; positivity

/-! ### 2. General Order-`p` Reznik Difference-Potential Convergence Theorem -/

/-- Exact weight-sum norm bound for the nine-point compact Helmholtz stencil `compactHelmholtzLHS`
for arbitrary `h > 0` and real wavenumber `k`. -/
theorem norm_compactHelmholtzLHS_le_general {M N : ℕ} {h k E : ℝ} (hh : 0 < h)
    {w : Fin (M + 2) × Fin (N + 2) → ℂ} (hw : ∀ q, ‖w q‖ ≤ E) (p : Fin M × Fin N) :
    ‖compactHelmholtzLHS h (k : ℂ) w p‖ ≤ ((20 / 3) / h ^ 2 + k ^ 2) * E := by
  let mL : Fin (M + 2) := p.1.castSucc.castSucc; let mC : Fin (M + 2) := p.1.succ.castSucc
  let mR : Fin (M + 2) := p.1.succ.succ; let nB : Fin (N + 2) := p.2.castSucc.castSucc
  let nC : Fin (N + 2) := p.2.succ.castSucc; let nT : Fin (N + 2) := p.2.succ.succ
  let sAx : ℂ := w (mR, nC) + w (mL, nC) + w (mC, nT) + w (mC, nB)
  let sCor : ℂ := w (mR, nT) + w (mL, nT) + w (mR, nB) + w (mL, nB)
  have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hid : compactHelmholtzLHS h (k : ℂ) w p =
      ((2 / (3 * h ^ 2) + k ^ 2 / 12 : ℝ) : ℂ) * sAx +
        ((1 / (6 * h ^ 2) : ℝ) : ℂ) * sCor +
        ((-10 / (3 * h ^ 2) + 2 * k ^ 2 / 3 : ℝ) : ℂ) * w (mC, nC) := by
    rw [compactHelmholtzLHS_def]; dsimp only [sAx, sCor, mL, mC, mR, nB, nC, nT]
    push_cast; field_simp; ring
  have hs4 : ∀ a b c d : ℂ, ‖a‖ ≤ E → ‖b‖ ≤ E → ‖c‖ ≤ E → ‖d‖ ≤ E →
      ‖a + b + c + d‖ ≤ 4 * E := fun a b c d ha hb hc hd ↦ by
    linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  have hc1_nn : 0 ≤ 2 / (3 * h ^ 2) + k ^ 2 / 12 := by positivity
  have hc2_nn : 0 ≤ 1 / (6 * h ^ 2) := by positivity
  have hc3_le : |-10 / (3 * h ^ 2) + 2 * k ^ 2 / 3| ≤ 10 / (3 * h ^ 2) + 2 * k ^ 2 / 3 := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [show -10 / (3 * h ^ 2) = -(10 / (3 * h ^ 2)) by ring, abs_neg,
      abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
  rw [hid]
  have ht1 := norm_add_le (((2 / (3 * h ^ 2) + k ^ 2 / 12 : ℝ) : ℂ) * sAx +
    ((1 / (6 * h ^ 2) : ℝ) : ℂ) * sCor)
    (((-10 / (3 * h ^ 2) + 2 * k ^ 2 / 3 : ℝ) : ℂ) * w (mC, nC))
  have ht2 := norm_add_le (((2 / (3 * h ^ 2) + k ^ 2 / 12 : ℝ) : ℂ) * sAx)
    (((1 / (6 * h ^ 2) : ℝ) : ℂ) * sCor)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht1
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hc1_nn, Complex.norm_of_nonneg hc2_nn] at ht2
  have hb1 := mul_le_mul_of_nonneg_left
    (hs4 (w (mR, nC)) (w (mL, nC)) (w (mC, nT)) (w (mC, nB)) (hw _) (hw _) (hw _) (hw _)) hc1_nn
  have hb2 := mul_le_mul_of_nonneg_left
    (hs4 (w (mR, nT)) (w (mL, nT)) (w (mR, nB)) (w (mL, nB)) (hw _) (hw _) (hw _) (hw _)) hc2_nn
  have hb3 := mul_le_mul hc3_le (hw (mC, nC)) (norm_nonneg _) (by positivity)
  have hsum : (2 / (3 * h ^ 2) + k ^ 2 / 12) * (4 * E) + (1 / (6 * h ^ 2)) * (4 * E) +
      (10 / (3 * h ^ 2) + 2 * k ^ 2 / 3) * E = ((20 / 3) / h ^ 2 + k ^ 2) * E := by
    have := hh.ne'; field_simp; ring
  linarith

/-- **Nine-Point Compact Stencil Norm Bound**: for `0 < h ≤ 1`, if `∀ q, ‖w q‖ ≤ E` (`0 ≤ E`),
then `‖compactHelmholtzLHS h (k : ℂ) w p‖ ≤ (20 / 3 + k ^ 2) * E / h ^ 2`. -/
theorem norm_compactHelmholtzLHS_le {M N : ℕ} {h k E : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hE : 0 ≤ E) {w : Fin (M + 2) × Fin (N + 2) → ℂ} (hw : ∀ q, ‖w q‖ ≤ E)
    (p : Fin M × Fin N) :
    ‖compactHelmholtzLHS h (k : ℂ) w p‖ ≤ (20 / 3 + k ^ 2) * E / h ^ 2 := by
  have hk_div : k ^ 2 ≤ k ^ 2 / h ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : h ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right (sq_nonneg k) h2
  have hsum : (20 / 3) / h ^ 2 + k ^ 2 ≤ (20 / 3 + k ^ 2) / h ^ 2 := by
    rw [add_div]; linarith
  exact (norm_compactHelmholtzLHS_le_general (k := k) hh hw p).trans
    ((mul_le_mul_of_nonneg_right hsum hE).trans_eq (by ring))

/-- **Difference-Potential Boundary Perturbation Bound**: for `0 < h ≤ 1`, `((M : ℝ) + 1) * h ≤
2 * Lx`, `2 * Ly = ((N : ℝ) + 1) * h`, and `k ≠ 0`, any boundary density `η : ↥G.gamma → ℂ`
bounded by `E ≥ 0` satisfies
`‖diffPotential G h k hh hk η q‖ ≤ (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2) / h ^ 2)
* E`. -/
theorem norm_diffPotential_le {M N : ℕ} (G : SubdomainGridSets M N) {Lx Ly h k E : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (hE : 0 ≤ E) {η : ↥G.gamma → ℂ} (hη : ∀ r : ↥G.gamma, ‖η r‖ ≤ E)
    (q : Fin (M + 2) × Fin (N + 2)) :
    ‖diffPotential G h k hh hk η q‖ ≤
      (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2) / h ^ 2) * E := by
  let w := zeroExtGamma G.gamma η
  have hw : ∀ r : Fin (M + 2) × Fin (N + 2), ‖w r‖ ≤ E := fun r ↦ by
    dsimp only [w]
    by_cases hr : r ∈ G.gamma
    · rw [zeroExtGamma_of_mem G.gamma η hr]; exact hη ⟨r, hr⟩
    · rw [zeroExtGamma_of_notMem G.gamma η hr, norm_zero]; exact hE
  let Gmax := (20 / 3 + k ^ 2) * E / h ^ 2
  have hG0 : 0 ≤ Gmax := by dsimp only [Gmax]; positivity
  have htrunc : ∀ p : Fin M × Fin N,
      ‖truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) w) p‖ ≤ Gmax := fun p ↦ by
    by_cases hp : p ∈ G.Mplus
    · rw [truncInt_of_mem _ _ hp]; exact norm_compactHelmholtzLHS_le hh hh1 hE hw p
    · rw [truncInt_of_notMem _ _ hp, norm_zero]; exact hG0
  have hgreen := auxGreenOp_norm_le hLx hLy hh hh1 hk hM hN hG0 htrunc q
  rw [diffPotential_def]
  exact (norm_sub_le _ _).trans ((add_le_add (hw q) hgreen).trans_eq (by dsimp only [Gmax]; ring))

/-- Explicit combined error constant for Reznik's difference-potential convergence theorem. -/
noncomputable def reznikErrorConst (Lx Ly k C_ext C_int : ℝ) : ℝ :=
  (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2)) * C_ext +
    auxGreenStabilityConst Lx Ly k * C_int

/-- Definitional unfolding of `reznikErrorConst`. -/
theorem reznikErrorConst_def (Lx Ly k C_ext C_int : ℝ) :
    reznikErrorConst Lx Ly k C_ext C_int =
      (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2)) * C_ext +
        auxGreenStabilityConst Lx Ly k * C_int := by rfl

/-- Nonnegativity of `reznikErrorConst` when `0 < Lx`, `0 < Ly`, `k ≠ 0`, `0 ≤ C_ext`, and
`0 ≤ C_int`. -/
theorem reznikErrorConst_nonneg {Lx Ly k C_ext C_int : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hk : k ≠ 0) (hCe : 0 ≤ C_ext) (hCi : 0 ≤ C_int) :
    0 ≤ reznikErrorConst Lx Ly k C_ext C_int := by
  rw [reznikErrorConst_def]; have := auxGreenStabilityConst_pos hLx hLy hk; positivity

/-- Error identity decomposing `diffPotential G ξ + auxGreenOp (truncInt G.Mplus g) - u_grid` into
a boundary density error and an interior compact-scheme residual. -/
theorem reznik_error_identity {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {h k : ℝ} (hh : 0 < h) (hk : k ≠ 0)
    (u_grid : Fin (M + 2) × Fin (N + 2) → ℂ) (g : Fin M × Fin N → ℂ) (ξ : ↥G.gamma → ℂ)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    (diffPotential G h k hh hk ξ q + auxGreenOp M N h k hh hk (truncInt G.Mplus g) q) -
        u_grid q =
      diffPotential G h k hh hk (ξ - traceGamma G.gamma u_grid) q -
        auxGreenOp M N h k hh hk
          (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid - g)) q := by
  have hdecomp := diffPotential_sub_eq_error_decomp hG h k hh hk u_grid ξ hq
  have htrunc_sub : truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid) - truncInt G.Mplus g =
      truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid - g) := by
    ext r
    by_cases hr : r ∈ G.Mplus
    · rw [Pi.sub_apply, truncInt_of_mem _ _ hr, truncInt_of_mem _ _ hr, truncInt_of_mem _ _ hr,
        Pi.sub_apply]
    · rw [Pi.sub_apply, truncInt_of_notMem _ _ hr, truncInt_of_notMem _ _ hr,
        truncInt_of_notMem _ _ hr, sub_zero]
  have hmap : auxGreenOp M N h k hh hk
        (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid - g)) q =
      auxGreenOp M N h k hh hk (truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid)) q -
        auxGreenOp M N h k hh hk (truncInt G.Mplus g) q := by
    rw [← htrunc_sub, map_sub, Pi.sub_apply]
  rw [hmap]; linear_combination hdecomp

/-- **General Order-`p` Reznik Difference-Potential Convergence Theorem**: on any collared grid set
`G` inside a rectangular auxiliary grid (`0 < h ≤ 1`, `((M : ℝ) + 1) * h ≤ 2 * Lx`,
`2 * Ly = ((N : ℝ) + 1) * h`, `k ≠ 0`), if `ξ : ↥G.gamma → ℂ` approximates `u_grid` on `G.gamma`
to order `h ^ (p + 2)` and the compact scheme has order-`p` truncation consistency on `G.Mplus`,
then at every node `q ∈ G.Nplus` the solution error is bounded by
`reznikErrorConst Lx Ly k C_ext C_int * h ^ p`. -/
theorem reznik_error_bound_of_order {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {Lx Ly h k C_ext C_int : ℝ} (p : ℕ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (hCe : 0 ≤ C_ext) (hCi : 0 ≤ C_int)
    (u_grid : Fin (M + 2) × Fin (N + 2) → ℂ) (g : Fin M × Fin N → ℂ) (ξ : ↥G.gamma → ℂ)
    (h_ext : ∀ r : ↥G.gamma, ‖ξ r - u_grid r.1‖ ≤ C_ext * h ^ (p + 2))
    (h_int : ∀ r ∈ G.Mplus, ‖compactHelmholtzLHS h (k : ℂ) u_grid r - g r‖ ≤ C_int * h ^ p)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    ‖(diffPotential G h k hh hk ξ q + auxGreenOp M N h k hh hk (truncInt G.Mplus g) q) -
        u_grid q‖ ≤ reznikErrorConst Lx Ly k C_ext C_int * h ^ p := by
  have herr_id := reznik_error_identity hG hh hk u_grid g ξ hq
  have hdp := norm_diffPotential_le G hLx hLy hh hh1 hk hM hN
    (E := C_ext * h ^ (p + 2)) (by positivity) (η := ξ - traceGamma G.gamma u_grid)
    (fun r ↦ by simpa only [Pi.sub_apply, traceGamma_apply] using h_ext r) q
  have hhp2_le : h ^ (p + 2) ≤ h ^ p := by
    rw [pow_add]; exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have hdp' : ‖diffPotential G h k hh hk (ξ - traceGamma G.gamma u_grid) q‖ ≤
      (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2)) * C_ext * h ^ p := by
    rw [show (1 + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2) / h ^ 2) *
        (C_ext * h ^ (p + 2)) =
        C_ext * h ^ (p + 2) + auxGreenStabilityConst Lx Ly k * (20 / 3 + k ^ 2) * C_ext * h ^ p by
      have := hh.ne'; rw [pow_add]; field_simp] at hdp
    linarith [mul_le_mul_of_nonneg_left hhp2_le hCe]
  have hres_le : ∀ r : Fin M × Fin N,
      ‖truncInt G.Mplus (compactHelmholtzLHS h (k : ℂ) u_grid - g) r‖ ≤ C_int * h ^ p := fun r ↦ by
    by_cases hr : r ∈ G.Mplus
    · rw [truncInt_of_mem _ _ hr, Pi.sub_apply]; exact h_int r hr
    · rw [truncInt_of_notMem _ _ hr, norm_zero]; positivity
  have hgreen := auxGreenOp_norm_le hLx hLy hh hh1 hk hM hN (by positivity) hres_le q
  rw [herr_id]
  exact (norm_sub_le _ _).trans
    ((add_le_add hdp' hgreen).trans_eq (by rw [reznikErrorConst_def]; ring))

/-- **Homogeneous General Order-`p` Reznik Convergence Theorem (`g = 0`)**: when the governing PDE
is homogeneous (`‖compactHelmholtzLHS h (k : ℂ) u_grid r‖ ≤ C_int * h ^ p` on `G.Mplus`) and
`‖ξ r - u_grid r.1‖ ≤ C_ext * h ^ (p + 2)` on `G.gamma`, the difference potential
`diffPotential G h k hh hk ξ` converges to `u_grid` on `G.Nplus` at rate `O(h ^ p)`. -/
theorem reznik_error_bound_of_order_hom {M N : ℕ} {G : SubdomainGridSets M N}
    (hG : IsCollaredGridSet G) {Lx Ly h k C_ext C_int : ℝ} (p : ℕ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hh : 0 < h) (hh1 : h ≤ 1) (hk : k ≠ 0)
    (hM : ((M : ℝ) + 1) * h ≤ 2 * Lx) (hN : 2 * Ly = ((N : ℝ) + 1) * h)
    (hCe : 0 ≤ C_ext) (hCi : 0 ≤ C_int)
    (u_grid : Fin (M + 2) × Fin (N + 2) → ℂ) (ξ : ↥G.gamma → ℂ)
    (h_ext : ∀ r : ↥G.gamma, ‖ξ r - u_grid r.1‖ ≤ C_ext * h ^ (p + 2))
    (h_int : ∀ r ∈ G.Mplus, ‖compactHelmholtzLHS h (k : ℂ) u_grid r‖ ≤ C_int * h ^ p)
    {q : Fin (M + 2) × Fin (N + 2)} (hq : q ∈ G.Nplus) :
    ‖diffPotential G h k hh hk ξ q - u_grid q‖ ≤
      reznikErrorConst Lx Ly k C_ext C_int * h ^ p := by
  have hb := reznik_error_bound_of_order hG p hLx hLy hh hh1 hk hM hN hCe hCi u_grid 0 ξ h_ext
    (fun r hr ↦ by simpa using h_int r hr) hq
  simpa only [truncInt_zero, map_zero, Pi.zero_apply, add_zero] using hb

end Papers.arxiv_2103_12172
