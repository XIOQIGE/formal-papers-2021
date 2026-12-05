module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03677.MainTheorem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Lightlike Solitons, Section 3 Polar Coordinates, and Non-Vacuity

Formalization of `Proposition c4ld1` (`\label{c4ld1}` with `\eqref{ws}` and repaired `\eqref{D}`),
the explicit $D = 0$ lightlike soliton curve on $(-\infty, 1)$ from Section 3 (`line 1206`),
the Section 3 polar-coordinate equations `\eqref{ex2}` and $Y$ (`lines 1155–1168`), and joint
intended-domain non-vacuity witnesses across the main existence and classification theorems.

## Main declarations

- `icfLightlikeAntideriv`, `hasDerivAt_icfLightlikeAntideriv`: explicit $r$-antiderivative of
  $(r^{3/2} + D)^{-2}$ for $D > 0, r > 0$.
- `prop_c4ld1`: explicit integration of lightlike ICF solitons in $C$ (`Proposition c4ld1`).
- `explicitLightlikeSoliton`, `explicitLightlikeSoliton_properties`: explicit $D = 0$ lightlike
  soliton on $(-\infty, 1)$.
- `conePolarChart`, `sec3_polar_equations`: polar parametrization $\chi(\rho, \varphi)$ and
  equations `\eqref{ex2}` for $T$, $k$, and $Y$.
- `main_theorems_nonvacuous`: joint non-vacuity witness across `thm_c3t4` and `prop_c4ld1`.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Section 2 (`Proposition c4ld1`, lines 1032–1152) and Section 3
  (`\eqref{ex2}`, lines 1154–1168; $D = 0$ example, line 1206).
- `Proposition c4ld1` (lines 1041, 1051–1055): repairs $-\tilde{\tau}(s)$ to
  $+\sigma \tilde{\tau}(s)$ in $\tilde{y}_3$ (matching line 1118) and supplies the factor $-a$
  between the $s$-integral on line 1041 and the $r$-antiderivative `\eqref{D}`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2109_03677

/-! ### 1. Local Frame-Sign and Duality Helpers -/

private lemma exists_const_cross_frame_sign_local {X : ℝ → Fin 3 → ℝ} {I : Set ℝ}
    (hX : IsSpacelikeCurveOn X I) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ I, minkowski3Cross (X s) (assocCurve X s) = σ • unitTangent X s := by
  let ρ : ℝ → ℝ := fun s ↦
    minkowski3Inner (minkowski3Cross (X s) (assocCurve X s)) (unitTangent X s)
  have hcont : ∀ {f : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ f I →
      ∀ i : Fin 3, ContinuousOn (fun s ↦ f s i) I := fun hf i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).continuous.comp_continuousOn
      hf.continuousOn)
  have hXc := hcont hX.contDiffOn
  have hYc := hcont (contDiffOn_assocCurve_of_isSpacelike_any hX)
  have hTc := hcont (contDiffOn_unitTangent_of_isSpacelike hX)
  have hρ_cont : ContinuousOn ρ I := by
    have heq : ρ = fun s ↦
        -(-(X s 1 * assocCurve X s 2 - X s 2 * assocCurve X s 1) * unitTangent X s 0) +
          -(X s 0 * assocCurve X s 2 - X s 2 * assocCurve X s 0) * unitTangent X s 1 +
          (X s 0 * assocCurve X s 1 - X s 1 * assocCurve X s 0) * unitTangent X s 2 := by
      funext s
      simp only [ρ, minkowski3Inner_apply, minkowski3Cross_apply_zero,
        minkowski3Cross_apply_one, minkowski3Cross_apply_two]
      ring
    rw [heq]
    exact (((((((hXc 1).mul (hYc 2)).sub ((hXc 2).mul (hYc 1))).neg).mul (hTc 0)).neg).add
      ((((((hXc 0).mul (hYc 2)).sub ((hXc 2).mul (hYc 0))).neg).mul (hTc 1)))).add
      (((((hXc 0).mul (hYc 1)).sub ((hXc 1).mul (hYc 0))).mul (hTc 2)))
  have hcr : ∀ s ∈ I,
      minkowski3Cross (X s) (assocCurve X s) = unitTangent X s ∨
      minkowski3Cross (X s) (assocCurve X s) = -unitTangent X s := fun s hs ↦
    minkowski3Cross_frame_eq_pos_or_neg
      (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
      (minkowski3Inner_assocCurve_self hX hs) (minkowski3Inner_unitTangent_self hX hs)
      (minkowski3Inner_X_unitTangent hX hs)
      (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
      (minkowski3Inner_X_assocCurve hX hs)
  have hρ_pm : ∀ s ∈ I, ρ s = 1 ∨ ρ s = -1 := fun s hs ↦ by
    rcases hcr s hs with h1 | h1
    · left; dsimp only [ρ]; rw [h1, minkowski3Inner_unitTangent_self hX hs]
    · right; dsimp only [ρ]; rw [h1, minkowski3Inner_neg_left,
        minkowski3Inner_unitTangent_self hX hs]
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  refine ⟨ρ s₀, hρ_pm s₀ hs₀, fun s hs ↦ ?_⟩
  have hρ_eq : ρ s = ρ s₀ :=
    eq_const_of_continuousOn_pm_one hX.ordConnected hρ_cont hρ_pm hs₀ hs
  rcases hcr s hs with h1 | h1 <;> rcases hρ_pm s hs with h2 | h2
  · rw [h1, ← hρ_eq, h2, one_smul]
  · exfalso
    have : ρ s = 1 := by dsimp only [ρ]; rw [h1, minkowski3Inner_unitTangent_self hX hs]
    linarith
  · exfalso
    have : ρ s = -1 := by
      dsimp only [ρ]; rw [h1, minkowski3Inner_neg_left, minkowski3Inner_unitTangent_self hX hs]
    linarith
  · rw [h1, ← hρ_eq, h2, neg_one_smul]

private lemma negAssoc_soliton_cf_of_icf {X : ℝ → Fin 3 → ℝ} {I : Set ℝ} {v : Fin 3 → ℝ}
    (hX : IsSpacelikeCurveOn X I) (hv : v ≠ 0) (hk_ne : ∀ s ∈ I, curvature X s ≠ 0)
    (hk : ∀ s ∈ I, (curvature X s)⁻¹ = minkowski3Inner (unitTangent X s) v) :
    IsSolitonCurvatureFlowSol (fun s ↦ -assocCurve X s) I := by
  let W : ℝ → Fin 3 → ℝ := fun s ↦ -assocCurve X s
  have hW : IsSpacelikeCurveOn W I := isSpacelikeCurveOn_negAssoc hX hk_ne
  let ρ : ℝ → ℝ := fun s ↦ minkowski3Inner (unitTangent W s) (unitTangent X s)
  have hcont : ∀ {f : ℝ → Fin 3 → ℝ}, ContDiffOn ℝ ∞ f I →
      ∀ i : Fin 3, ContinuousOn (fun s ↦ f s i) I := fun hf i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).continuous.comp_continuousOn
      hf.continuousOn)
  have hWTc := hcont (contDiffOn_unitTangent_of_isSpacelike hW)
  have hXTc := hcont (contDiffOn_unitTangent_of_isSpacelike hX)
  have hρ_cont : ContinuousOn ρ I := by
    have heq : ρ = fun s ↦
        -(unitTangent W s 0 * unitTangent X s 0) +
          unitTangent W s 1 * unitTangent X s 1 +
          unitTangent W s 2 * unitTangent X s 2 := by
      funext s; simp [ρ, minkowski3Inner_apply]
    rw [heq]
    exact (((hWTc 0).mul (hXTc 0)).neg.add ((hWTc 1).mul (hXTc 1))).add
      ((hWTc 2).mul (hXTc 2))
  have hρ_val : ∀ s ∈ I, ρ s = if 0 < curvature X s then (1 : ℝ) else -1 := fun s hs ↦ by
    dsimp only [ρ]
    rw [(frame_negAssoc hX hk_ne hs).1, minkowski3Inner_smul_left,
      minkowski3Inner_unitTangent_self hX hs, mul_one]
  have hρ_pm : ∀ s ∈ I, ρ s = 1 ∨ ρ s = -1 := fun s hs ↦ by
    rw [hρ_val s hs]; split_ifs <;> simp
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  have hρ_const : ∀ s ∈ I, unitTangent W s = ρ s₀ • unitTangent X s := fun s hs ↦ by
    have hρ_eq := eq_const_of_continuousOn_pm_one hX.ordConnected hρ_cont hρ_pm hs₀ hs
    rw [hρ_val s hs] at hρ_eq
    rw [(frame_negAssoc hX hk_ne hs).1, hρ_eq]
  have hρ_ne : ρ s₀ ≠ 0 := by rcases hρ_pm s₀ hs₀ with h | h <;> simp [h]
  have hρ_sq : ρ s₀ * ρ s₀ = 1 := by rcases hρ_pm s₀ hs₀ with h | h <;> simp [h]
  refine (thm_c3t2_soliton hW).mpr ⟨ρ s₀ • v, smul_ne_zero hρ_ne hv, fun s hs ↦ ?_⟩
  rw [negAssoc_curvature_eq_inv hX hk_ne hs, hk s hs, hρ_const s hs, minkowski3Inner_smul_left,
    minkowski3Inner_smul_right, ← mul_assoc, hρ_sq, one_mul]

/-! ### 2. Explicit Antiderivative Identity (`\eqref{D}`) -/

/-- Explicit $r$-antiderivative function appearing on the RHS of `\eqref{D}` (`lines 1046–1055`).
For $r = \tilde{\eta}(s) > 0$ and $D > 0$, $\frac{d}{dr}\,\mathrm{icfLightlikeAntideriv}(D, r) =
(r^{3/2} + D)^{-2}$, so its $s$-derivative along $\tilde{\eta}(s) = \tilde{\eta}_0 - s/a$ is
$-a^{-1}(\tilde{\eta}(s)^{3/2} + D)^{-2}$. -/
noncomputable def icfLightlikeAntideriv (D r : ℝ) : ℝ :=
  let u := Real.sqrt r
  let d := D ^ ((1 : ℝ) / 3)
  (1 / (9 * d ^ 4)) * Real.log ((r - d * (u - d)) / (u + d) ^ 2) +
    (2 / (3 * Real.sqrt 3 * d ^ 4)) *
      (Real.arctan ((2 * u - d) / (Real.sqrt 3 * d)) +
        (Real.sqrt 3 * r) /
          (D ^ (-(1 : ℝ) / 3) * r ^ ((3 : ℝ) / 2) + D ^ ((2 : ℝ) / 3)))

lemma icfLightlikeAntideriv_def (D r : ℝ) :
    icfLightlikeAntideriv D r =
      let u := Real.sqrt r
      let d := D ^ ((1 : ℝ) / 3)
      (1 / (9 * d ^ 4)) * Real.log ((r - d * (u - d)) / (u + d) ^ 2) +
        (2 / (3 * Real.sqrt 3 * d ^ 4)) *
          (Real.arctan ((2 * u - d) / (Real.sqrt 3 * d)) +
            (Real.sqrt 3 * r) /
              (D ^ (-(1 : ℝ) / 3) * r ^ ((3 : ℝ) / 2) + D ^ ((2 : ℝ) / 3))) := by rfl

/-- Exact derivative identity for `icfLightlikeAntideriv D`: for $D > 0$ and $r > 0$, its
$r$-derivative is $(r^{3/2} + D)^{-2}$. -/
theorem hasDerivAt_icfLightlikeAntideriv {D r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    HasDerivAt (icfLightlikeAntideriv D) ((r ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) r := by
  let d : ℝ := D ^ ((1 : ℝ) / 3)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hD _
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd3 : d ^ 3 = D := by
    dsimp only [d]; rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
  have hD_neg : D ^ (-(1 : ℝ) / 3) = d⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hD.le]
  have hD_two : D ^ ((2 : ℝ) / 3) = d ^ 2 := by
    have : (2 : ℝ) / 3 = ((1 : ℝ) / 3) * 2 := by ring
    rw [this, Real.rpow_mul hD.le, Real.rpow_two]
  have hpow32 : ∀ x : ℝ, 0 < x → x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := fun x hx ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let G : ℝ → ℝ := fun u ↦
    (1 / (9 * d ^ 4)) * (Real.log (u ^ 2 - d * u + d ^ 2) - 2 * Real.log (u + d)) +
      (2 / (3 * Real.sqrt 3 * d ^ 4)) *
        (Real.arctan ((2 * u - d) / (Real.sqrt 3 * d)) +
          (Real.sqrt 3 * u ^ 2) / (d⁻¹ * u ^ 3 + d ^ 2))
  have hev : (fun x ↦ icfLightlikeAntideriv D x) =ᶠ[𝓝 r] fun x ↦ G (Real.sqrt x) := by
    filter_upwards [eventually_gt_nhds hr] with x hx
    have hux : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hxsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hquad_pos : 0 < Real.sqrt x ^ 2 - d * Real.sqrt x + d ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt x - d / 2), sq_nonneg d, hd_pos]
    have hsum_pos : 0 < Real.sqrt x + d := add_pos hux hd_pos
    have hlog1 : Real.log ((x - d * (Real.sqrt x - d)) / (Real.sqrt x + d) ^ 2) =
        Real.log (Real.sqrt x ^ 2 - d * Real.sqrt x + d ^ 2) -
          2 * Real.log (Real.sqrt x + d) := by
      have heq1 : x - d * (Real.sqrt x - d) = Real.sqrt x ^ 2 - d * Real.sqrt x + d ^ 2 := by
        rw [hxsq]; ring
      rw [heq1, Real.log_div hquad_pos.ne' (pow_ne_zero 2 hsum_pos.ne'), Real.log_pow]
      ring
    rw [icfLightlikeAntideriv_def]
    dsimp only [G]
    rw [hlog1, hD_neg, hD_two, hpow32 x hx, hxsq]
  let u := Real.sqrt r
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hr
  have hquad_pos : 0 < u ^ 2 - d * u + d ^ 2 := by
    nlinarith [sq_nonneg (u - d / 2), sq_nonneg d, hd_pos]
  have hsum_pos : 0 < u + d := add_pos hu_pos hd_pos
  have hden_pos : 0 < d⁻¹ * u ^ 3 + d ^ 2 := by positivity
  have h1a : HasDerivAt (fun x ↦ x ^ 2 - d * x + d ^ 2) (2 * u - d) u := by
    simpa using (((hasDerivAt_id u).pow 2).sub ((hasDerivAt_id u).const_mul d)).add_const
      (d ^ 2)
  have h1b : HasDerivAt (fun x ↦ Real.log (x ^ 2 - d * x + d ^ 2))
      ((2 * u - d) / (u ^ 2 - d * u + d ^ 2)) u := HasDerivAt.log h1a hquad_pos.ne'
  have h1c : HasDerivAt (fun x ↦ 2 * Real.log (x + d)) (2 / (u + d)) u := by
    have hd := HasDerivAt.log ((hasDerivAt_id u).add_const d) hsum_pos.ne'
    exact (hd.const_mul 2).congr_deriv (by dsimp; field_simp [hsum_pos.ne'])
  have h1 : HasDerivAt (fun x ↦ (1 / (9 * d ^ 4)) *
        (Real.log (x ^ 2 - d * x + d ^ 2) - 2 * Real.log (x + d)))
      ((u - d) / (3 * d ^ 3 * (u ^ 3 + d ^ 3))) u := by
    refine ((h1b.sub h1c).const_mul (1 / (9 * d ^ 4))).congr_deriv ?_
    have hsub : (2 * u - d) / (u ^ 2 - d * u + d ^ 2) - 2 / (u + d) =
        (3 * d * (u - d)) / (u ^ 3 + d ^ 3) := by
      rw [div_sub_div _ _ hquad_pos.ne' hsum_pos.ne',
        show (2 * u - d) * (u + d) - (u ^ 2 - d * u + d ^ 2) * 2 = 3 * d * (u - d) by ring,
        show (u ^ 2 - d * u + d ^ 2) * (u + d) = u ^ 3 + d ^ 3 by ring]
    rw [hsub]
    have hden3 : 0 < u ^ 3 + d ^ 3 := by positivity
    field_simp [hd_ne, hden3.ne']
    ring
  have h2a : HasDerivAt (fun x ↦ (2 * x - d) / (Real.sqrt 3 * d)) (2 / (Real.sqrt 3 * d)) u := by
    simpa using (((hasDerivAt_id u).const_mul 2).sub_const d).div_const (Real.sqrt 3 * d)
  have h2b : HasDerivAt (fun x ↦ Real.arctan ((2 * x - d) / (Real.sqrt 3 * d)))
      ((2 / (Real.sqrt 3 * d)) / (1 + ((2 * u - d) / (Real.sqrt 3 * d)) ^ 2)) u :=
    h2a.arctan.congr_deriv (by ring)
  have h2c : HasDerivAt (fun x ↦ Real.sqrt 3 * x ^ 2) (2 * Real.sqrt 3 * u) u := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_id u).pow 2).const_mul (Real.sqrt 3)
  have h2d : HasDerivAt (fun x ↦ d⁻¹ * x ^ 3 + d ^ 2) (3 * d⁻¹ * u ^ 2) u := by
    have hd := (((hasDerivAt_id u).pow 3).const_mul d⁻¹).add_const (d ^ 2)
    refine hd.congr_deriv ?_; dsimp; ring
  have h2e : HasDerivAt (fun x ↦ (Real.sqrt 3 * x ^ 2) / (d⁻¹ * x ^ 3 + d ^ 2))
      (((2 * Real.sqrt 3 * u) * (d⁻¹ * u ^ 3 + d ^ 2) -
        (Real.sqrt 3 * u ^ 2) * (3 * d⁻¹ * u ^ 2)) / (d⁻¹ * u ^ 3 + d ^ 2) ^ 2) u :=
    h2c.div h2d hden_pos.ne'
  have h2 : HasDerivAt (fun x ↦ (2 / (3 * Real.sqrt 3 * d ^ 4)) *
        (Real.arctan ((2 * x - d) / (Real.sqrt 3 * d)) +
          (Real.sqrt 3 * x ^ 2) / (d⁻¹ * x ^ 3 + d ^ 2)))
      ((2 * u) / (u ^ 3 + d ^ 3) ^ 2 - (u - d) / (3 * d ^ 3 * (u ^ 3 + d ^ 3))) u := by
    refine ((h2b.add h2e).const_mul (2 / (3 * Real.sqrt 3 * d ^ 4))).congr_deriv ?_
    have hden_pos2 : 0 < u ^ 3 + d ^ 3 := by positivity
    have hsum1 : (2 / (Real.sqrt 3 * d)) / (1 + ((2 * u - d) / (Real.sqrt 3 * d)) ^ 2) =
        (Real.sqrt 3 * d * (u + d)) / (2 * (u ^ 3 + d ^ 3)) := by
      have hden_q : 1 + ((2 * u - d) / (Real.sqrt 3 * d)) ^ 2 =
          (4 * (u ^ 2 - d * u + d ^ 2)) / (3 * d ^ 2) := by
        field_simp [hd_ne, hrt3]; rw [hsq3]; ring
      rw [hden_q, div_div_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (by norm_num) hquad_pos.ne') (by positivity),
        show u ^ 3 + d ^ 3 = (u + d) * (u ^ 2 - d * u + d ^ 2) by ring]
      field_simp [hd_ne, hrt3]; rw [hsq3]; ring
    have h2e_eq : ((2 * Real.sqrt 3 * u) * (d⁻¹ * u ^ 3 + d ^ 2) -
        (Real.sqrt 3 * u ^ 2) * (3 * d⁻¹ * u ^ 2)) / (d⁻¹ * u ^ 3 + d ^ 2) ^ 2 =
        Real.sqrt 3 * d * u * (2 * d ^ 3 - u ^ 3) / (u ^ 3 + d ^ 3) ^ 2 := by
      rw [show d⁻¹ * u ^ 3 + d ^ 2 = d⁻¹ * (u ^ 3 + d ^ 3) by field_simp [hd_ne]]
      field_simp [hd_ne, hden_pos2.ne']
      ring
    rw [hsum1, h2e_eq]
    field_simp [hd_ne, hrt3, hden_pos2.ne']
    ring
  have hG : HasDerivAt G ((2 * u) / (u ^ 3 + d ^ 3) ^ 2) u :=
    (h1.add h2).congr_deriv (by ring)
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * u)) r := Real.hasDerivAt_sqrt hr.ne'
  have hcomp := (hG.comp r hsqrt).congr_of_eventuallyEq hev
  refine hcomp.congr_deriv ?_
  rw [hpow32 r hr, ← hd3]
  have hden : (u ^ 3 + d ^ 3) ≠ 0 := by positivity
  rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  dsimp only [u] at hden ⊢
  field_simp [hu_pos.ne', hden]

/-! ### 3. Explicit Lightlike Solitons (`Proposition c4ld1` and $D = 0$ Example) -/

/-- **Proposition `c4ld1`** (`\label{c4ld1}`, lines 1032–1152, with repaired sign in
$\tilde{y}_3$ and repaired $-a$ factor in `\eqref{D}`):
for any unit-speed lightlike ICF soliton $\tilde{X} : I \to Q_+^2$ corresponding to
$\tilde{\psi}(s) = (\tilde{\alpha}(s), \tilde{\tau}(s), \tilde{\eta}(s))$ of `\eqref{s3}` with
$c = 0$, $a > 0$, $\tilde{\psi}(0) \in C$, and $v = a e_2$:
- $\tilde{\eta}_0 = \tilde{\eta}(0) > 0$, $s < a \tilde{\eta}_0$ on $I$, and $-\tilde{Y}$ is a CF
  soliton on $Q_+^2$;
- $\tilde{\eta}$, $\tilde{\alpha}$, $\tilde{\tau}$, $\tilde{X}$, and $\tilde{Y}$ take the explicit
  forms of lines 1035–1038;
- under the cross-frame sign $\tilde{X} \times \tilde{Y} = \sigma \tilde{T}$
  ($\sigma \in \{1, -1\}$; $\sigma = 1$ in the proof at line 1106),
  $\tilde{y}_3 = (\tilde{\eta}\tilde{x}_3 + \sigma\tilde{\tau}) / \tilde{\alpha}$
  (repairing `-\tilde{\tau}` at line 1041), $\tilde{x}_3$ solves
  $\tilde{x}_3'(s) + (2\tilde{\eta}/\tilde{\tau})\tilde{x}_3(s) = -\sigma$,
  and for $D > 0$, `\eqref{D}` gives the exact $s$-antiderivative up to factor $-a$. -/
theorem prop_c4ld1 {a : ℝ} (ha : 0 < a) {Xtilde : ℝ → Fin 3 → ℝ} {ψtilde : ℝ → ℝ × ℝ × ℝ}
    {I : Set ℝ} (hX : IsSpacelikeCurveOn Xtilde I) (hU : IsUnitSpeedOn Xtilde I)
    (hψ : IsIcfSsSolOn a 0 ψtilde I) (hC : ψtilde 0 ∈ setC)
    (hcoords : ∀ s ∈ I,
      minkowski3Inner (Xtilde s) e2Vec = (ψtilde s).1 ∧
      minkowski3Inner (unitTangent Xtilde s) e2Vec = (ψtilde s).2.1 ∧
      minkowski3Inner (assocCurve Xtilde s) e2Vec = (ψtilde s).2.2)
    (hk : ∀ s ∈ I, (curvature Xtilde s)⁻¹ = a * (ψtilde s).2.1) :
    let η₀ := (ψtilde 0).2.2
    let τ₀ := (ψtilde 0).2.1
    let C₁ := (3 * τ₀ - 2 * a * η₀ ^ 2) / (3 * Real.sqrt η₀)
    let D := (3 / (2 * a)) * C₁
    let Ytilde := assocCurve Xtilde
    0 < η₀ ∧
    (∀ s ∈ I, s < a * η₀) ∧
    (∀ s ∈ I, 0 < (ψtilde s).2.2 ∧ (ψtilde s).1 < 0 ∧ (ψtilde s).2.1 ≠ 0) ∧
    IsSolitonInverseCurvatureFlowSol Xtilde I ∧
    IsSolitonCurvatureFlowSol (fun s ↦ -Ytilde s) I ∧
    (∀ s ∈ I, (ψtilde s).2.2 = -(s / a) + η₀) ∧
    (∀ s ∈ I, (ψtilde s).1 = -((ψtilde s).2.1 ^ 2) / (2 * (ψtilde s).2.2)) ∧
    (∀ s ∈ I, (ψtilde s).2.1 = 2 * a * (ψtilde s).2.2 ^ 2 / 3 +
      Real.sqrt (ψtilde s).2.2 * C₁) ∧
    (∀ s ∈ I,
      let α := (ψtilde s).1
      let η := (ψtilde s).2.2
      let x₃ := Xtilde s 2
      let y₃ := Ytilde s 2
      Xtilde s = ![-(x₃ ^ 2 + α ^ 2) / (2 * α), (-x₃ ^ 2 + α ^ 2) / (2 * α), x₃] ∧
      Ytilde s = ![-(y₃ ^ 2 + η ^ 2) / (2 * η), (-y₃ ^ 2 + η ^ 2) / (2 * η), y₃]) ∧
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ s ∈ I, minkowski3Cross (Xtilde s) (Ytilde s) = σ • unitTangent Xtilde s) ∧
      (∀ s ∈ I, Ytilde s 2 =
        ((ψtilde s).2.2 * Xtilde s 2 + σ * (ψtilde s).2.1) / (ψtilde s).1) ∧
      (∀ s ∈ I, HasDerivAt (fun t ↦ Xtilde t 2)
        (-σ - 2 * (ψtilde s).2.2 / (ψtilde s).2.1 * Xtilde s 2) s) ∧
      (∀ {K : Set ℝ} {G : ℝ → ℝ}, IsOpen K → K.OrdConnected → K ⊆ I → K.Nonempty →
        (∀ s ∈ K, (ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D ≠ 0) →
        (∀ s ∈ K, HasDerivAt G (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) s) →
        ∃ C : ℝ, ∀ s ∈ K,
          Xtilde s 2 = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 * (-σ * G s + C)) ∧
      (0 < D →
        (∀ s ∈ I, HasDerivAt (fun t ↦ -a * icfLightlikeAntideriv D (-(t / a) + η₀))
          (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) s) ∧
        ∃ C : ℝ, ∀ s ∈ I,
          Xtilde s 2 = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 *
            (σ * a * icfLightlikeAntideriv D (-(s / a) + η₀) + C)) := by
  intro η₀ τ₀ C₁ D Ytilde
  obtain ⟨_, hC_inv, _, hC_η⟩ := mem_setC_iff.mp hC
  have hk_ne : ∀ s ∈ I, curvature Xtilde s ≠ 0 := fun s hs h0 ↦ by
    have h1 := hk s hs; rw [h0, inv_zero] at h1
    exact hψ.denom_ne_zero hs (by simpa using h1.symm)
  have hτ_ne : ∀ s ∈ I, (ψtilde s).2.1 ≠ 0 := fun s hs h0 ↦
    hψ.denom_ne_zero hs (by simp [h0])
  have hinv_eq : ∀ s ∈ I, 2 * (ψtilde s).1 * (ψtilde s).2.2 + (ψtilde s).2.1 ^ 2 = 0 :=
    fun s hs ↦ by
      have h := ssInvariant_eq_of_isIcfSsSolOn hψ hs
      rw [hC_inv, ssInvariant_def] at h
      exact h
  have hη₀_ne : η₀ ≠ 0 := fun h0 ↦ by
    have h := hinv_eq 0 hψ.zero_mem
    change 2 * (ψtilde 0).1 * η₀ + τ₀ ^ 2 = 0 at h
    rw [h0, mul_zero, zero_add] at h
    exact hτ_ne 0 hψ.zero_mem (sq_eq_zero_iff.mp h)
  have hη₀_pos : 0 < η₀ := lt_of_le_of_ne hC_η hη₀_ne.symm
  have hη_eq : ∀ s ∈ I, (ψtilde s).2.2 = -(s / a) + η₀ := fun s hs ↦ by
    have hdiff : ∀ t ∈ I, HasDerivAt (fun r ↦ (ψtilde r).2.2 - (-(r / a) + η₀)) 0 t :=
      fun t ht ↦ by
        have h1 := hasDerivAt_icf_eta hψ ht
        have h2 : HasDerivAt (fun r ↦ -(r / a) + η₀) (-a⁻¹) t := by
          simpa using (((hasDerivAt_id t).div_const a).neg).add_const η₀
        refine (h1.sub h2).congr_deriv ?_
        have hτ := hτ_ne t ht
        rw [zero_add]; field_simp [ha.ne', hτ]; ring
    have hc := eq_const_of_hasDerivAt_zero_on hψ.ordConnected hψ.zero_mem hdiff s hs
    change (ψtilde s).2.2 - (-(s / a) + η₀) = η₀ - (-((0 : ℝ) / a) + η₀) at hc
    simp only [zero_div, neg_zero, zero_add, sub_self] at hc
    exact sub_eq_zero.mp hc
  have hη_pos : ∀ s ∈ I, 0 < (ψtilde s).2.2 := fun s hs ↦ by
    have hcont : ContinuousOn (fun t ↦ (ψtilde t).2.2) I :=
      (continuous_snd.comp continuous_snd).comp_continuousOn hψ.continuousOn
    have hne : ∀ t ∈ I, (ψtilde t).2.2 ≠ 0 := fun t ht h0 ↦ by
      have h := hinv_eq t ht; rw [h0, mul_zero, zero_add] at h
      exact hτ_ne t ht (sq_eq_zero_iff.mp h)
    by_contra hle
    have hnp : (ψtilde s).2.2 ≤ 0 := not_lt.mp hle
    rcases le_total 0 s with h0s | hs0
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' h0s
        (hcont.mono (hψ.ordConnected.out hψ.zero_mem hs)) ⟨hnp, hη₀_pos.le⟩
      exact hne t (hψ.ordConnected.out hψ.zero_mem hs ht) h0
    · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hs0
        (hcont.mono (hψ.ordConnected.out hs hψ.zero_mem)) ⟨hnp, hη₀_pos.le⟩
      exact hne t (hψ.ordConnected.out hs hψ.zero_mem ht) h0
  have hs_lt : ∀ s ∈ I, s < a * η₀ := fun s hs ↦ by
    have h := hη_pos s hs; rw [hη_eq s hs] at h
    have hm := mul_lt_mul_of_pos_left h ha
    rw [mul_zero, mul_add, mul_neg, mul_div_cancel₀ _ ha.ne'] at hm
    linarith
  have hα_eq : ∀ s ∈ I, (ψtilde s).1 = -((ψtilde s).2.1 ^ 2) / (2 * (ψtilde s).2.2) :=
    fun s hs ↦ by
      have h := hinv_eq s hs
      have hη := (hη_pos s hs).ne'
      field_simp [hη]; linarith
  have hα_neg : ∀ s ∈ I, (ψtilde s).1 < 0 := fun s hs ↦ by
    rw [hα_eq s hs]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (hτ_ne s hs)))
      (by linarith [hη_pos s hs])
  have he2_ne : e2Vec ≠ 0 := by simp
  have hv_ne : a • e2Vec ≠ 0 := smul_ne_zero ha.ne' he2_ne
  have hkv : ∀ s ∈ I,
      (curvature Xtilde s)⁻¹ = minkowski3Inner (unitTangent Xtilde s) (a • e2Vec) :=
    fun s hs ↦ by rw [hk s hs, minkowski3Inner_smul_right, (hcoords s hs).2.1]
  have hICF : IsSolitonInverseCurvatureFlowSol Xtilde I := (thm_c3t3 hX hk_ne).2 hv_ne hkv
  have hCF : IsSolitonCurvatureFlowSol (fun s ↦ -Ytilde s) I :=
    negAssoc_soliton_cf_of_icf hX hv_ne hk_ne hkv
  have hτ_eq : ∀ s ∈ I, (ψtilde s).2.1 = 2 * a * (ψtilde s).2.2 ^ 2 / 3 +
      Real.sqrt (ψtilde s).2.2 * C₁ := fun s hs ↦ by
    let F : ℝ → ℝ := fun t ↦
      (Real.sqrt (ψtilde t).2.2)⁻¹ * (ψtilde t).2.1 - (2 * a / 3) * (ψtilde t).2.2 ^ ((3 : ℝ) / 2)
    have hFd : ∀ t ∈ I, HasDerivAt F 0 t := fun t ht ↦ by
      have hηp := hη_pos t ht
      have hηd : HasDerivAt (fun r ↦ (ψtilde r).2.2) (-a⁻¹) t := by
        refine (hasDerivAt_icf_eta hψ ht).congr_deriv ?_
        have hτ := hτ_ne t ht
        rw [zero_add]; field_simp [ha.ne', hτ]
      have hsqrt_d : HasDerivAt (fun r ↦ Real.sqrt (ψtilde r).2.2)
          ((-a⁻¹) / (2 * Real.sqrt (ψtilde t).2.2)) t := HasDerivAt.sqrt hηd hηp.ne'
      have hinv_d : HasDerivAt (fun r ↦ (Real.sqrt (ψtilde r).2.2)⁻¹)
          (-((-a⁻¹) / (2 * Real.sqrt (ψtilde t).2.2)) / (Real.sqrt (ψtilde t).2.2) ^ 2) t :=
        hsqrt_d.inv (Real.sqrt_pos.mpr hηp).ne'
      have hτd : HasDerivAt (fun r ↦ (ψtilde r).2.1)
          ((ψtilde t).1 / (a * (ψtilde t).2.1) - (ψtilde t).2.2) t := by
        simpa [zero_add] using hasDerivAt_icf_tau hψ ht
      have hrpow_d : HasDerivAt (fun r ↦ (ψtilde r).2.2 ^ ((3 : ℝ) / 2))
          (((3 : ℝ) / 2) * (ψtilde t).2.2 ^ ((3 : ℝ) / 2 - 1) * (-a⁻¹)) t :=
        (hηd.rpow_const (Or.inl hηp.ne')).congr_deriv (by ring)
      have hF' := ((hinv_d.mul hτd).sub (hrpow_d.const_mul (2 * a / 3)))
      refine hF'.congr_deriv ?_
      have hspos : 0 < Real.sqrt (ψtilde t).2.2 := Real.sqrt_pos.mpr hηp
      have hsq : Real.sqrt (ψtilde t).2.2 ^ 2 = (ψtilde t).2.2 := Real.sq_sqrt hηp.le
      have hsq4 : Real.sqrt (ψtilde t).2.2 ^ 4 = (ψtilde t).2.2 ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
      have hr12 : (ψtilde t).2.2 ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (ψtilde t).2.2 := by
        rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hr12, hα_eq t ht]
      field_simp [ha.ne', hτ_ne t ht, hηp.ne', hspos.ne']
      rw [hsq, hsq4]; ring
    have hFc := eq_const_of_hasDerivAt_zero_on hψ.ordConnected hψ.zero_mem hFd s hs
    have hF0 : F 0 = C₁ := by
      dsimp only [F, C₁]
      change (Real.sqrt η₀)⁻¹ * τ₀ - (2 * a / 3) * η₀ ^ ((3 : ℝ) / 2) =
        (3 * τ₀ - 2 * a * η₀ ^ 2) / (3 * Real.sqrt η₀)
      have hr32 : η₀ ^ ((3 : ℝ) / 2) = η₀ * Real.sqrt η₀ := by
        rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hη₀_pos,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hr32]
      field_simp [(Real.sqrt_pos.mpr hη₀_pos).ne']
      rw [Real.sq_sqrt hη₀_pos.le]; ring
    rw [hF0] at hFc
    dsimp only [F] at hFc
    have hr32 : (ψtilde s).2.2 ^ ((3 : ℝ) / 2) =
        (ψtilde s).2.2 * Real.sqrt (ψtilde s).2.2 := by
      rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (hη_pos s hs),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsn : Real.sqrt (ψtilde s).2.2 ≠ 0 := (Real.sqrt_pos.mpr (hη_pos s hs)).ne'
    have h1 := congrArg (Real.sqrt (ψtilde s).2.2 * ·) hFc
    rw [hr32] at h1
    field_simp [hsn] at h1
    rw [Real.sq_sqrt (hη_pos s hs).le] at h1
    linarith
  have hXY_coords : ∀ s ∈ I,
      let α := (ψtilde s).1
      let η := (ψtilde s).2.2
      let x₃ := Xtilde s 2
      let y₃ := Ytilde s 2
      Xtilde s = ![-(x₃ ^ 2 + α ^ 2) / (2 * α), (-x₃ ^ 2 + α ^ 2) / (2 * α), x₃] ∧
      Ytilde s = ![-(y₃ ^ 2 + η ^ 2) / (2 * η), (-y₃ ^ 2 + η ^ 2) / (2 * η), y₃] := by
    intro s hs α η x₃ y₃
    have hXα : -(Xtilde s 0) + Xtilde s 1 = α := by
      have h := (hcoords s hs).1; simpa [e2Vec_def, minkowski3Inner_apply] using h
    have hXnull : -(Xtilde s 0) ^ 2 + Xtilde s 1 ^ 2 + x₃ ^ 2 = 0 := by
      have h := (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
      simpa [minkowski3Inner_apply, x₃, sq] using h
    have hX2 : Xtilde s 1 = Xtilde s 0 + α := by linarith
    have hα_ne : α ≠ 0 := (hα_neg s hs).ne
    have hX0 : Xtilde s 0 = -(x₃ ^ 2 + α ^ 2) / (2 * α) := by
      rw [hX2] at hXnull
      exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hα_ne) (by linarith)
    have hX1 : Xtilde s 1 = (-x₃ ^ 2 + α ^ 2) / (2 * α) := by
      rw [hX2, hX0]; field_simp [hα_ne]; ring
    have hYη : -(Ytilde s 0) + Ytilde s 1 = η := by
      have h := (hcoords s hs).2.2; simpa [e2Vec_def, minkowski3Inner_apply, Ytilde] using h
    have hYnull : -(Ytilde s 0) ^ 2 + Ytilde s 1 ^ 2 + y₃ ^ 2 = 0 := by
      have h := minkowski3Inner_assocCurve_self hX hs
      simpa [minkowski3Inner_apply, Ytilde, y₃, sq] using h
    have hY2 : Ytilde s 1 = Ytilde s 0 + η := by linarith
    have hη_ne : η ≠ 0 := (hη_pos s hs).ne'
    have hY0 : Ytilde s 0 = -(y₃ ^ 2 + η ^ 2) / (2 * η) := by
      rw [hY2] at hYnull
      exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hη_ne) (by linarith)
    have hY1 : Ytilde s 1 = (-y₃ ^ 2 + η ^ 2) / (2 * η) := by
      rw [hY2, hY0]; field_simp [hη_ne]; ring
    refine ⟨?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [hX0, hX1, x₃, hY0, hY1, y₃]
  obtain ⟨σ, hσ, hcross⟩ := exists_const_cross_frame_sign_local hX
  have hy₃ : ∀ s ∈ I, Ytilde s 2 =
      ((ψtilde s).2.2 * Xtilde s 2 + σ * (ψtilde s).2.1) / (ψtilde s).1 := fun s hs ↦ by
    have hcr : minkowski3Inner (minkowski3Cross (Xtilde s) (Ytilde s)) e2Vec =
        σ * (ψtilde s).2.1 := by
      rw [show Ytilde = assocCurve Xtilde from rfl, hcross s hs, minkowski3Inner_smul_left,
        (hcoords s hs).2.1]
    have hXα : -(Xtilde s 0) + Xtilde s 1 = (ψtilde s).1 := by
      simpa [e2Vec_def, minkowski3Inner_apply] using (hcoords s hs).1
    have hYη : -(Ytilde s 0) + Ytilde s 1 = (ψtilde s).2.2 := by
      simpa [e2Vec_def, minkowski3Inner_apply, Ytilde] using (hcoords s hs).2.2
    have hdet : (ψtilde s).1 * Ytilde s 2 - (ψtilde s).2.2 * Xtilde s 2 = σ * (ψtilde s).2.1 := by
      have h1 := hcr
      simp only [minkowski3Inner_apply, minkowski3Cross_apply_zero, minkowski3Cross_apply_one,
        minkowski3Cross_apply_two, e2Vec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
      rw [← hXα, ← hYη, ← h1]
      ring
    exact eq_div_of_mul_eq (hα_neg s hs).ne (by linarith)
  have hx₃_deriv : ∀ s ∈ I, HasDerivAt (fun t ↦ Xtilde t 2)
      (-σ - 2 * (ψtilde s).2.2 / (ψtilde s).2.1 * Xtilde s 2) s := fun s hs ↦ by
    have hdX : HasDerivAt (fun t ↦ Xtilde t 2) (unitTangent Xtilde s 2) s := by
      have h1 := (hasDerivAt_pi.mp (hX.hasDerivAt_X hs)) 2
      rwa [unitTangent_eq_deriv_of_unitSpeed hU hs]
    have hexp := eq_frame_linearCombo
      (mem_posLightCone_iff.mp (hX.mem_posLightCone hs)).2.1
      (minkowski3Inner_assocCurve_self hX hs)
      (minkowski3Inner_unitTangent_self hX hs)
      (minkowski3Inner_X_unitTangent hX hs)
      (by rw [minkowski3Inner_comm]; exact minkowski3Inner_assocCurve_unitTangent hX hs)
      (minkowski3Inner_X_assocCurve hX hs) e2Vec
    have he2_eq : (ψtilde s).2.2 * Xtilde s 2 + (ψtilde s).2.1 * unitTangent Xtilde s 2 +
        (ψtilde s).1 * Ytilde s 2 = 0 := by
      have hc := congrFun hexp 2
      rw [minkowski3Inner_comm e2Vec (assocCurve Xtilde s), (hcoords s hs).2.2,
        minkowski3Inner_comm e2Vec (unitTangent Xtilde s), (hcoords s hs).2.1,
        minkowski3Inner_comm e2Vec (Xtilde s), (hcoords s hs).1] at hc
      simpa [e2Vec_def, Ytilde] using hc.symm
    rw [hy₃ s hs, mul_div_cancel₀ _ (hα_neg s hs).ne] at he2_eq
    refine hdX.congr_deriv ?_
    have hτ := hτ_ne s hs
    field_simp [hτ]
    linarith
  have hx₃_int : ∀ {K : Set ℝ} {G : ℝ → ℝ}, IsOpen K → K.OrdConnected → K ⊆ I → K.Nonempty →
      (∀ s ∈ K, (ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D ≠ 0) →
      (∀ s ∈ K, HasDerivAt G (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) s) →
      ∃ C : ℝ, ∀ s ∈ K,
        Xtilde s 2 = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 * (-σ * G s + C) := by
    intro K G hK_open hK_ord hKI ⟨s₀, hs₀⟩ hDne hGd
    let μ : ℝ → ℝ := fun t ↦ ((ψtilde t).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)
    have hconst_d : ∀ s ∈ K, HasDerivAt (fun t ↦ μ t * Xtilde t 2 + σ * G t) 0 s := fun s hs ↦ by
      have hsI := hKI hs
      have hηp := hη_pos s hsI
      have hηd : HasDerivAt (fun r ↦ (ψtilde r).2.2) (-a⁻¹) s := by
        refine (hasDerivAt_icf_eta hψ hsI).congr_deriv ?_
        have hτ := hτ_ne s hsI
        rw [zero_add]; field_simp [ha.ne', hτ]
      have hrpow_d : HasDerivAt (fun r ↦ (ψtilde r).2.2 ^ ((3 : ℝ) / 2) + D)
          (((3 : ℝ) / 2) * (ψtilde s).2.2 ^ ((3 : ℝ) / 2 - 1) * (-a⁻¹)) s :=
        ((hηd.rpow_const (Or.inl hηp.ne')).add_const D).congr_deriv (by ring)
      have hμ_d : HasDerivAt μ
          ((-2 : ℤ) * ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-3 : ℤ) *
            (((3 : ℝ) / 2) * (ψtilde s).2.2 ^ ((3 : ℝ) / 2 - 1) * (-a⁻¹))) s := by
        have hcomp := (hasDerivAt_zpow (-2) ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D)
          (Or.inl (hDne s hs))).comp s hrpow_d
        dsimp only [μ]
        refine hcomp.congr_deriv ?_
        rw [show (-2 : ℤ) - 1 = (-3 : ℤ) by norm_num]
      have hprod := (hμ_d.mul (hx₃_deriv s hsI)).add ((hGd s hs).const_mul σ)
      refine hprod.congr_deriv ?_
      have hτs := hτ_eq s hsI
      have hD_rel : 2 * a * D = 3 * C₁ := by dsimp [D]; field_simp [ha.ne']
      have hτ_fac : (ψtilde s).2.1 =
          (2 * a / 3) * Real.sqrt (ψtilde s).2.2 * ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) := by
        have hr32 : (ψtilde s).2.2 ^ ((3 : ℝ) / 2) =
            (ψtilde s).2.2 * Real.sqrt (ψtilde s).2.2 := by
          rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hηp,
            Real.rpow_one, ← Real.sqrt_eq_rpow]
        rw [hr32, hτs]
        have h1 : 2 * a / 3 * Real.sqrt (ψtilde s).2.2 *
            ((ψtilde s).2.2 * Real.sqrt (ψtilde s).2.2 + D) =
            2 * a * (ψtilde s).2.2 * (Real.sqrt (ψtilde s).2.2 ^ 2) / 3 +
            Real.sqrt (ψtilde s).2.2 * (2 * a * D / 3) := by ring
        rw [h1, Real.sq_sqrt hηp.le, hD_rel]; ring
      have hr12 : (ψtilde s).2.2 ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (ψtilde s).2.2 := by
        rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num, Real.sqrt_eq_rpow]
      have hsn : Real.sqrt (ψtilde s).2.2 ≠ 0 := (Real.sqrt_pos.mpr hηp).ne'
      have hDn : (ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D ≠ 0 := hDne s hs
      have hz2 : ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ) =
          (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2)⁻¹ := by
        rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hz3 : ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-3 : ℤ) =
          ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D)⁻¹ ^ 3 := by
        rw [zpow_neg, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]
      dsimp only [μ]
      rw [hr12, hz2, hz3, hτ_fac]
      have h2a3 : (2 * a / 3 : ℝ) ≠ 0 := (div_pos (mul_pos two_pos ha) (by norm_num)).ne'
      have hfac_ne : (2 * a / 3 * Real.sqrt (ψtilde s).2.2 *
          ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero h2a3 hsn) hDn
      field_simp [ha.ne', hsn, hDn, hfac_ne]
      rw [Real.sq_sqrt hηp.le]
      norm_num; ring
    let C := μ s₀ * Xtilde s₀ 2 + σ * G s₀
    refine ⟨C, fun s hs ↦ ?_⟩
    have hconst := eq_const_of_hasDerivAt_zero_on hK_ord hs₀ hconst_d s hs
    have hDn := hDne s hs
    have hμ_inv : μ s = (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2)⁻¹ := by
      dsimp only [μ]
      rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [hμ_inv] at hconst
    have hmul : (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2)⁻¹ * Xtilde s 2 = -σ * G s + C := by
      linarith
    have hsq_ne : ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 ≠ 0 := pow_ne_zero 2 hDn
    calc Xtilde s 2
        = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 *
            ((((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2)⁻¹ * Xtilde s 2) := by
          field_simp [hsq_ne]
      _ = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 * (-σ * G s + C) := by rw [hmul]
  have hD_pos : 0 < D →
      (∀ s ∈ I, HasDerivAt (fun t ↦ -a * icfLightlikeAntideriv D (-(t / a) + η₀))
        (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) s) ∧
      ∃ C : ℝ, ∀ s ∈ I,
        Xtilde s 2 = ((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ 2 *
          (σ * a * icfLightlikeAntideriv D (-(s / a) + η₀) + C) := by
    intro hDp
    have hd_all : ∀ s ∈ I, HasDerivAt (fun t ↦ -a * icfLightlikeAntideriv D (-(t / a) + η₀))
        (((ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)) s := fun s hs ↦ by
      have hηp := hη_pos s hs
      rw [hη_eq s hs] at hηp ⊢
      have harg : HasDerivAt (fun t ↦ -(t / a) + η₀) (-a⁻¹) s := by
        simpa using (((hasDerivAt_id s).div_const a).neg).add_const η₀
      have hcomp := (hasDerivAt_icfLightlikeAntideriv hDp hηp).comp s harg
      refine (hcomp.const_mul (-a)).congr_deriv ?_
      change -a * (((-(s / a) + η₀) ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ) * -a⁻¹) =
        ((-(s / a) + η₀) ^ ((3 : ℝ) / 2) + D) ^ (-2 : ℤ)
      field_simp [ha.ne']
    have hDne : ∀ s ∈ I, (ψtilde s).2.2 ^ ((3 : ℝ) / 2) + D ≠ 0 := fun s hs ↦ by
      have : 0 ≤ (ψtilde s).2.2 ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (hη_pos s hs).le _
      linarith
    obtain ⟨C, hC⟩ := hx₃_int hX.isOpen hX.ordConnected Subset.rfl hX.nonempty hDne hd_all
    refine ⟨hd_all, C, fun s hs ↦ ?_⟩
    simpa [mul_neg, neg_neg, mul_assoc] using hC s hs
  refine ⟨hη₀_pos, hs_lt, fun s hs ↦ ⟨hη_pos s hs, hα_neg s hs, hτ_ne s hs⟩,
    hICF, hCF, hη_eq, hα_eq, hτ_eq, hXY_coords, σ, hσ, hcross, hy₃, hx₃_deriv,
    fun hKo hKord hKI hKne hDne hGd ↦ hx₃_int hKo hKord hKI hKne hDne hGd, hD_pos⟩

/-- Explicit $D = 0$ lightlike soliton curve $\tilde{X}_0 : (-\infty, 1) \to Q_+^2$ from Section 3
(`line 1206`, with $a = 1$, $c = 0$, $v = e_2$, $\tilde{\eta}_0 = 1$, $\tilde{\tau}_0 = 2/3$,
$\tilde{x}_3(0) = 1$). -/
noncomputable def explicitLightlikeSoliton (s : ℝ) : Fin 3 → ℝ :=
  let η := 1 - s
  let α := -(2 / 9 : ℝ) * η ^ 3
  let x₃ := -(1 / 2 : ℝ) * η + (3 / 2 : ℝ) * η ^ 3
  ![-(x₃ ^ 2 + α ^ 2) / (2 * α), (-x₃ ^ 2 + α ^ 2) / (2 * α), x₃]

/-- Explicit properties of `explicitLightlikeSoliton` on $I = (-\infty, 1)$:
it is a unit-speed spacelike ICF soliton on $Q_+^2$ satisfying `\eqref{s3}` with
$a = 1, c = 0$, and its dual curve $-\tilde{Y}_0$ is a CF soliton on $Q_+^2$. -/
lemma explicitLightlikeSoliton_properties :
    let X₀ := explicitLightlikeSoliton
    let I := Iio (1 : ℝ)
    let ψ₀ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (-(2 / 9 : ℝ) * (1 - s) ^ 3, (2 / 3 : ℝ) * (1 - s) ^ 2, 1 - s)
    (0 : ℝ) ∈ I ∧
    ψ₀ 0 ∈ setC ∧
    IsIcfSsSolOn 1 0 ψ₀ I ∧
    IsSpacelikeCurveOn X₀ I ∧
    IsUnitSpeedOn X₀ I ∧
    X₀ 0 = ![85 / 36, 77 / 36, 1] ∧
    (∀ s ∈ I, curvature X₀ s = ((ψ₀ s).2.1)⁻¹) ∧
    (∀ s ∈ I,
      minkowski3Inner (X₀ s) e2Vec = (ψ₀ s).1 ∧
      minkowski3Inner (unitTangent X₀ s) e2Vec = (ψ₀ s).2.1 ∧
      minkowski3Inner (assocCurve X₀ s) e2Vec = (ψ₀ s).2.2) ∧
    (∀ s ∈ I, minkowski3Cross (X₀ s) (assocCurve X₀ s) = unitTangent X₀ s) ∧
    (∀ s ∈ I, assocCurve X₀ s 2 = -(27 / 4 : ℝ) * (1 - s) - (3 / 4 : ℝ) * (1 - s)⁻¹) ∧
    IsSolitonInverseCurvatureFlowSol X₀ I ∧
    IsSolitonCurvatureFlowSol (fun s ↦ -assocCurve X₀ s) I := by
  intro X₀ I ψ₀
  have h0I : (0 : ℝ) ∈ I := by simp [I]
  have hη_pos : ∀ s ∈ I, 0 < 1 - s := fun s hs ↦ by linarith [mem_Iio.mp hs]
  have hη_ne_all : ∀ {s : ℝ}, s ≠ 1 → 1 - s ≠ 0 := fun h ↦ sub_ne_zero.mpr h.symm
  have hC0 : ψ₀ 0 ∈ setC := by
    rw [mem_setC_iff, ssInvariant_mk]
    refine ⟨fun h ↦ by have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h; norm_num [ψ₀] at this,
      by norm_num [ψ₀], by norm_num [ψ₀], by norm_num [ψ₀]⟩
  have hXeq_all : ∀ {s : ℝ}, s ≠ 1 → X₀ s =
      ![9 / 16 * (1 - s)⁻¹ - 27 / 8 * (1 - s) + 745 / 144 * (1 - s) ^ 3,
        9 / 16 * (1 - s)⁻¹ - 27 / 8 * (1 - s) + 713 / 144 * (1 - s) ^ 3,
        -(1 / 2) * (1 - s) + 3 / 2 * (1 - s) ^ 3] := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    ext i; fin_cases i
    · dsimp [X₀, explicitLightlikeSoliton]; field_simp [hη]; ring
    · dsimp [X₀, explicitLightlikeSoliton]; field_simp [hη]; ring
    · dsimp [X₀, explicitLightlikeSoliton]
  have hXsmooth : ContDiffOn ℝ ∞ X₀ I := by
    let F : ℝ → Fin 3 → ℝ := fun s ↦
      ![9 / 16 * (1 - s)⁻¹ - 27 / 8 * (1 - s) + 745 / 144 * (1 - s) ^ 3,
        9 / 16 * (1 - s)⁻¹ - 27 / 8 * (1 - s) + 713 / 144 * (1 - s) ^ 3,
        -(1 / 2) * (1 - s) + 3 / 2 * (1 - s) ^ 3]
    have hF : ContDiffOn ℝ ∞ F I := by
      rw [contDiffOn_pi]; intro i
      have hη : ContDiffOn ℝ ∞ (fun s : ℝ ↦ 1 - s) I := contDiffOn_const.sub contDiffOn_id
      have hinv := hη.inv fun s hs ↦ hη_ne_all (mem_Iio.mp hs).ne
      fin_cases i
      · exact ((contDiffOn_const.mul hinv).sub (contDiffOn_const.mul hη)).add
          (contDiffOn_const.mul (hη.pow 3))
      · exact ((contDiffOn_const.mul hinv).sub (contDiffOn_const.mul hη)).add
          (contDiffOn_const.mul (hη.pow 3))
      · exact (contDiffOn_const.mul hη).add (contDiffOn_const.mul (hη.pow 3))
    exact hF.congr fun s hs ↦ hXeq_all (mem_Iio.mp hs).ne
  have hd1_all : ∀ {s : ℝ}, s ≠ 1 → HasDerivAt X₀
      ![9 / 16 * (1 - s)⁻¹ ^ 2 + 27 / 8 - 745 / 48 * (1 - s) ^ 2,
        9 / 16 * (1 - s)⁻¹ ^ 2 + 27 / 8 - 713 / 48 * (1 - s) ^ 2,
        1 / 2 - 9 / 2 * (1 - s) ^ 2] s := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    have hη_d : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hinv_d : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) ((1 - s)⁻¹ ^ 2) s :=
      (hη_d.inv hη).congr_deriv (by rw [neg_neg, one_div, ← inv_pow])
    have hpow_d : HasDerivAt (fun t ↦ (1 - t) ^ 3) (-3 * (1 - s) ^ 2) s :=
      (hη_d.pow 3).congr_deriv (by ring)
    have hev : X₀ =ᶠ[𝓝 s] fun t ↦
        ![9 / 16 * (1 - t)⁻¹ - 27 / 8 * (1 - t) + 745 / 144 * (1 - t) ^ 3,
          9 / 16 * (1 - t)⁻¹ - 27 / 8 * (1 - t) + 713 / 144 * (1 - t) ^ 3,
          -(1 / 2) * (1 - t) + 3 / 2 * (1 - t) ^ 3] := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht; exact hXeq_all ht
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).congr_of_eventuallyEq hev
    fin_cases i
    · exact (((hinv_d.const_mul (9 / 16)).fun_sub (hη_d.const_mul (27 / 8))).fun_add
        (hpow_d.const_mul (745 / 144))).congr_deriv (by simp; ring)
    · exact (((hinv_d.const_mul (9 / 16)).fun_sub (hη_d.const_mul (27 / 8))).fun_add
        (hpow_d.const_mul (713 / 144))).congr_deriv (by simp; ring)
    · exact ((hη_d.const_mul (-(1 / 2))).fun_add (hpow_d.const_mul (3 / 2))).congr_deriv
        (by simp; ring)
  have hd2_all : ∀ {s : ℝ}, s ≠ 1 → HasDerivAt (deriv X₀)
      ![9 / 8 * (1 - s)⁻¹ ^ 3 + 745 / 24 * (1 - s),
        9 / 8 * (1 - s)⁻¹ ^ 3 + 713 / 24 * (1 - s),
        9 * (1 - s)] s := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    have hη_d : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hinv2_d : HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹ ^ 2) (2 * (1 - s)⁻¹ ^ 3) s := by
      have h1 := (hη_d.inv hη).congr_deriv (by rw [neg_neg, one_div, ← inv_pow])
      exact (h1.pow 2).congr_deriv (by dsimp; ring)
    have hpow2_d : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - s)) s :=
      (hη_d.pow 2).congr_deriv (by ring)
    have hev : deriv X₀ =ᶠ[𝓝 s] fun t ↦
        ![9 / 16 * (1 - t)⁻¹ ^ 2 + 27 / 8 - 745 / 48 * (1 - t) ^ 2,
          9 / 16 * (1 - t)⁻¹ ^ 2 + 27 / 8 - 713 / 48 * (1 - t) ^ 2,
          1 / 2 - 9 / 2 * (1 - t) ^ 2] := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht; exact (hd1_all ht).deriv
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).congr_of_eventuallyEq hev
    fin_cases i
    · exact (((hinv2_d.const_mul (9 / 16)).add_const (27 / 8)).fun_sub
        (hpow2_d.const_mul (745 / 48))).congr_deriv (by simp; ring)
    · exact (((hinv2_d.const_mul (9 / 16)).add_const (27 / 8)).fun_sub
        (hpow2_d.const_mul (713 / 48))).congr_deriv (by simp; ring)
    · exact ((hasDerivAt_const s (1 / 2)).fun_sub (hpow2_d.const_mul (9 / 2))).congr_deriv
        (by simp; ring)
  have hU_all : ∀ {s : ℝ}, s ≠ 1 → minkowski3Inner (deriv X₀ s) (deriv X₀ s) = 1 :=
    fun {s} hs ↦ by
      have hη := hη_ne_all hs
      rw [(hd1_all hs).deriv, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp [hη]; ring
  have hU : IsUnitSpeedOn X₀ I := isUnitSpeedOn_iff.mpr fun s hs ↦ hU_all (mem_Iio.mp hs).ne
  have hXsp : IsSpacelikeCurveOn X₀ I :=
    IsSpacelikeCurveOn.mk isOpen_Iio ordConnected_Iio ⟨0, h0I⟩ hXsmooth
      (fun s hs ↦ by
        have hηp := hη_pos s hs
        rw [posLightCone_eq_coord]
        refine ⟨?_, ?_⟩
        · dsimp [X₀, explicitLightlikeSoliton]
          have hαn : -(2 / 9 : ℝ) * (1 - s) ^ 3 < 0 := by nlinarith [pow_pos hηp 3]
          exact div_pos_of_neg_of_neg
            (by nlinarith [sq_nonneg (-(1 / 2 : ℝ) * (1 - s) + 3 / 2 * (1 - s) ^ 3), hαn])
            (by linarith)
        · dsimp [X₀, explicitLightlikeSoliton]
          have hαn : -(2 / 9 : ℝ) * (1 - s) ^ 3 ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero 3 hηp.ne')
          field_simp [hαn]; ring)
      fun s hs ↦ by rw [isUnitSpeedOn_iff.mp hU s hs]; norm_num
  have hT_all : ∀ {s : ℝ}, s ≠ 1 → unitTangent X₀ s = deriv X₀ s := fun {s} hs ↦ by
    rw [unitTangent_def, hU_all hs, Real.sqrt_one, inv_one, one_smul]
  have hcurv_all : ∀ {s : ℝ}, s ≠ 1 → curvature X₀ s = ((ψ₀ s).2.1)⁻¹ := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    have hev : unitTangent X₀ =ᶠ[𝓝 s] deriv X₀ := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht; exact hT_all ht
    rw [curvature_def, arcDerivUnitTangent_def, hU_all hs, Real.sqrt_one, inv_one, one_smul,
      hev.deriv_eq, (hd2_all hs).deriv, minkowski3Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ψ₀]
    field_simp [hη]; ring
  have hcurv : ∀ s ∈ I, curvature X₀ s = ((ψ₀ s).2.1)⁻¹ := fun s hs ↦
    hcurv_all (mem_Iio.mp hs).ne
  have hk_ne : ∀ s ∈ I, curvature X₀ s ≠ 0 := fun s hs ↦ by
    rw [hcurv s hs]
    exact inv_ne_zero (by simpa [ψ₀] using pow_ne_zero 2 (hη_ne_all (mem_Iio.mp hs).ne))
  have hY_all : ∀ {s : ℝ}, s ≠ 1 → assocCurve X₀ s =
      ![-(745 / 32) * (1 - s) - 81 / 16 * (1 - s)⁻¹ - 9 / 32 * (1 - s)⁻¹ ^ 3,
        -(713 / 32) * (1 - s) - 81 / 16 * (1 - s)⁻¹ - 9 / 32 * (1 - s)⁻¹ ^ 3,
        -(27 / 4) * (1 - s) - 3 / 4 * (1 - s)⁻¹] := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    have hev : unitTangent X₀ =ᶠ[𝓝 s] deriv X₀ := by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht; exact hT_all ht
    rw [assocCurve_def, arcDerivUnitTangent_def, hU_all hs, Real.sqrt_one, inv_one, one_smul,
      hev.deriv_eq, hcurv_all hs, (hd2_all hs).deriv]
    ext i; fin_cases i <;>
      simp [X₀, ψ₀, explicitLightlikeSoliton] <;> field_simp [hη] <;> ring
  have hcoords_all : ∀ {s : ℝ}, s ≠ 1 →
      minkowski3Inner (X₀ s) e2Vec = (ψ₀ s).1 ∧
      minkowski3Inner (unitTangent X₀ s) e2Vec = (ψ₀ s).2.1 ∧
      minkowski3Inner (assocCurve X₀ s) e2Vec = (ψ₀ s).2.2 := fun {s} hs ↦ by
    have hη := hη_ne_all hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hXeq_all hs, e2Vec_def, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ψ₀]
      field_simp [hη]; ring
    · rw [hT_all hs, (hd1_all hs).deriv, e2Vec_def, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ψ₀]
      field_simp [hη]; ring
    · rw [hY_all hs, e2Vec_def, minkowski3Inner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ψ₀]
      field_simp [hη]; ring
  have hψ_eq : (fun s ↦ (minkowski3Inner (X₀ s) (canonicalEi 1),
      minkowski3Inner (unitTangent X₀ s) (canonicalEi 1),
      minkowski3Inner (assocCurve X₀ s) (canonicalEi 1))) = ψ₀ := by
    funext s
    rw [canonicalEi_one]
    by_cases hs : s = 1
    · subst hs
      have hX_at_1 : X₀ 1 = 0 := by
        ext i; fin_cases i <;> simp [X₀, explicitLightlikeSoliton]
      have hnot_diff : ¬ DifferentiableAt ℝ X₀ 1 := fun hd ↦ by
        have hcont0 : ContinuousAt (fun t ↦ (1 - t) * X₀ t 0) 1 :=
          (continuousAt_const.sub continuousAt_id).mul
            ((continuous_apply 0).continuousAt.comp hd.continuousAt)
        have hlim0 : Tendsto (fun t ↦ (1 - t) * X₀ t 0) (𝓝[<] 1) (𝓝 0) := by
          have h0 : (1 - (1 : ℝ)) * X₀ 1 0 = 0 := by simp
          exact h0 ▸ hcont0.continuousWithinAt
        have hcont_poly : ContinuousAt
            (fun t : ℝ ↦ 9 / 16 - 27 / 8 * (1 - t) ^ 2 + 745 / 144 * (1 - t) ^ 4) 1 := by
          fun_prop
        have hlim1 : Tendsto (fun t ↦ (1 - t) * X₀ t 0) (𝓝[<] 1) (𝓝 (9 / 16)) := by
          have hlim_p : Tendsto (fun t : ℝ ↦ 9 / 16 - 27 / 8 * (1 - t) ^ 2 +
              745 / 144 * (1 - t) ^ 4) (𝓝[<] 1) (𝓝 (9 / 16)) := by
            simpa using hcont_poly.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
          have heq : (fun t : ℝ ↦ 9 / 16 - 27 / 8 * (1 - t) ^ 2 +
              745 / 144 * (1 - t) ^ 4) =ᶠ[𝓝[<] 1] fun t ↦ (1 - t) * X₀ t 0 := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have htl : t ≠ 1 := (mem_Iio.mp ht).ne
            have hη := hη_ne_all htl
            rw [hXeq_all htl]; simp only [Matrix.cons_val_zero]
            field_simp [hη]
          exact hlim_p.congr' heq
        have heq := tendsto_nhds_unique hlim0 hlim1
        norm_num at heq
      have hd0 : deriv X₀ 1 = 0 := deriv_zero_of_not_differentiableAt hnot_diff
      have hT0 : unitTangent X₀ 1 = 0 := by rw [unitTangent_def, hd0, smul_zero]
      have harc0 : arcDerivUnitTangent X₀ 1 = 0 := by
        rw [arcDerivUnitTangent_def, hd0, minkowski3Inner_zero_left, Real.sqrt_zero, inv_zero,
          zero_smul]
      have hk0 : curvature X₀ 1 = 0 := by
        rw [curvature_def, harc0, minkowski3Inner_zero_left, mul_zero]
      have hY0 : assocCurve X₀ 1 = 0 := by
        rw [assocCurve_def, hk0, harc0, zero_smul, sub_zero]
      rw [hX_at_1, hT0, hY0]
      simp [ψ₀]
    · obtain ⟨h1, h2, h3⟩ := hcoords_all hs
      exact Prod.ext h1 (Prod.ext h2 h3)
  have hψ_sol : IsIcfSsSolOn 1 0 ψ₀ I := by
    have hprop := ((prop_propinvers 1 (a := 1) (c := 0) one_pos).1 hXsp hU h0I hk_ne).1
    rw [hψ_eq] at hprop
    exact (hprop.mp fun s hs ↦ by rw [hcurv s hs, inv_inv, zero_add, one_mul]).1
  have hX0 : X₀ 0 = ![85 / 36, 77 / 36, 1] := by
    ext i; fin_cases i <;> norm_num [X₀, explicitLightlikeSoliton]
  have hcoords : ∀ s ∈ I,
      minkowski3Inner (X₀ s) e2Vec = (ψ₀ s).1 ∧
      minkowski3Inner (unitTangent X₀ s) e2Vec = (ψ₀ s).2.1 ∧
      minkowski3Inner (assocCurve X₀ s) e2Vec = (ψ₀ s).2.2 := fun s hs ↦
    hcoords_all (mem_Iio.mp hs).ne
  have hcross : ∀ s ∈ I, minkowski3Cross (X₀ s) (assocCurve X₀ s) = unitTangent X₀ s :=
    fun s hs ↦ by
      have hsl := (mem_Iio.mp hs).ne
      have hη := hη_ne_all hsl
      rw [hXeq_all hsl, hY_all hsl, hT_all hsl, (hd1_all hsl).deriv]
      ext i; fin_cases i <;>
        simp [minkowski3Cross_apply_zero, minkowski3Cross_apply_one, minkowski3Cross_apply_two] <;>
        field_simp [hη] <;> ring
  have he2_ne : e2Vec ≠ 0 := by simp
  have hkv : ∀ s ∈ I, (curvature X₀ s)⁻¹ = minkowski3Inner (unitTangent X₀ s) e2Vec :=
    fun s hs ↦ by rw [hcurv s hs, inv_inv, (hcoords s hs).2.1]
  have hICF : IsSolitonInverseCurvatureFlowSol X₀ I := (thm_c3t3 hXsp hk_ne).2 he2_ne hkv
  have hCF : IsSolitonCurvatureFlowSol (fun s ↦ -assocCurve X₀ s) I :=
    negAssoc_soliton_cf_of_icf hXsp he2_ne hk_ne hkv
  exact ⟨h0I, hC0, hψ_sol, hXsp, hU, hX0, hcurv, hcoords, hcross,
    fun s hs ↦ by rw [hY_all (mem_Iio.mp hs).ne]; simp, hICF, hCF⟩

/-! ### 4. Section 3 Polar Coordinates (`\eqref{ex2}` and $Y$) -/

/-- Polar parametrization $\chi(\rho, \varphi) = (\rho, \rho\cos\varphi, \rho\sin\varphi)$ of
$Q_+^2$ from Section 3 (`line 1155`). -/
noncomputable def conePolarChart (ρ φ : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * Real.cos φ, ρ * Real.sin φ]

@[simp] lemma conePolarChart_apply (ρ φ : ℝ) :
    conePolarChart ρ φ = ![ρ, ρ * Real.cos φ, ρ * Real.sin φ] := by rfl

/-- **Section 3 polar equations** (`\eqref{ex2}` and $Y$, lines 1155–1168):
for smooth functions $\rho, \varphi : I \to \mathbb{R}$ with $\rho > 0$ and $\rho \varphi' = 1$,
$X(s) = \chi(\rho(s), \varphi(s))$ is a unit-speed spacelike curve on $Q_+^2$ whose unit tangent
$T$, curvature ODE `\eqref{ex2}`, and associated curve $Y$ take the exact forms of lines
1157–1168. -/
theorem sec3_polar_equations {ρ φ : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (hI_ne : I.Nonempty)
    (hρ_sm : ContDiffOn ℝ ∞ ρ I) (hφ_sm : ContDiffOn ℝ ∞ φ I)
    (hρ_pos : ∀ s ∈ I, 0 < ρ s) (harc : ∀ s ∈ I, ρ s * deriv φ s = 1) :
    let X : ℝ → Fin 3 → ℝ := fun s ↦ conePolarChart (ρ s) (φ s)
    IsSpacelikeCurveOn X I ∧ IsUnitSpeedOn X I ∧
    (∀ s ∈ I, unitTangent X s = ![deriv ρ s,
      deriv ρ s * Real.cos (φ s) - Real.sin (φ s),
      deriv ρ s * Real.sin (φ s) + Real.cos (φ s)]) ∧
    (∀ s ∈ I, deriv (deriv ρ) s = ρ s * curvature X s + (1 + deriv ρ s ^ 2) / (2 * ρ s)) ∧
    (∀ s ∈ I, assocCurve X s = (2 * ρ s)⁻¹ •
      ![-(1 + deriv ρ s ^ 2),
        2 * deriv ρ s * Real.sin (φ s) + (1 - deriv ρ s ^ 2) * Real.cos (φ s),
        -2 * deriv ρ s * Real.cos (φ s) + (1 - deriv ρ s ^ 2) * Real.sin (φ s)]) := by
  intro X
  have hρ_d : ∀ s ∈ I, HasDerivAt ρ (deriv ρ s) s := fun s hs ↦
    ((hρ_sm.differentiableOn (by simp) s hs).differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
  have hφ_d : ∀ s ∈ I, HasDerivAt φ (deriv φ s) s := fun s hs ↦
    ((hφ_sm.differentiableOn (by simp) s hs).differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
  have hρ_d1_sm : ContDiffOn ℝ ∞ (deriv ρ) I := by
    have h1 : ContDiffOn ℝ (∞ + 1) ρ I := by simpa using hρ_sm
    exact h1.deriv_of_isOpen hI_open (by simp)
  have hρ_dd : ∀ s ∈ I, HasDerivAt (deriv ρ) (deriv (deriv ρ) s) s := fun s hs ↦
    ((hρ_d1_sm.differentiableOn (by simp) s hs).differentiableAt (hI_open.mem_nhds hs)).hasDerivAt
  have hφ' : ∀ s ∈ I, deriv φ s = (ρ s)⁻¹ := fun s hs ↦ by
    have h := harc s hs; exact eq_inv_of_mul_eq_one_right (by linarith)
  have hX_sm : ContDiffOn ℝ ∞ X I := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact hρ_sm
    · exact hρ_sm.mul (Real.contDiff_cos.comp_contDiffOn hφ_sm)
    · exact hρ_sm.mul (Real.contDiff_sin.comp_contDiffOn hφ_sm)
  have hdX : ∀ s ∈ I, HasDerivAt X ![deriv ρ s,
      deriv ρ s * Real.cos (φ s) - Real.sin (φ s),
      deriv ρ s * Real.sin (φ s) + Real.cos (φ s)] s := fun s hs ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    have hcos := (hφ_d s hs).cos
    have hsin := (hφ_d s hs).sin
    have hρp := (hρ_pos s hs).ne'
    fin_cases i
    · exact hρ_d s hs
    · refine ((hρ_d s hs).fun_mul hcos).congr_deriv ?_
      dsimp; rw [hφ' s hs]; field_simp [hρp]; ring
    · refine ((hρ_d s hs).fun_mul hsin).congr_deriv ?_
      dsimp; rw [hφ' s hs]; field_simp [hρp]
  have hU : IsUnitSpeedOn X I := isUnitSpeedOn_iff.mpr fun s hs ↦ by
    rw [(hdX s hs).deriv, minkowski3Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hc := Real.cos_sq_add_sin_sq (φ s)
    linear_combination (deriv ρ s ^ 2 + 1) * hc
  have hX_sp : IsSpacelikeCurveOn X I :=
    IsSpacelikeCurveOn.mk hI_open hI_ord hI_ne hX_sm
      (fun s hs ↦ posLightCone_eq_coord.mpr ⟨hρ_pos s hs, by
        simp only [X, conePolarChart_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hc := Real.cos_sq_add_sin_sq (φ s)
        linear_combination -(ρ s) ^ 2 * hc⟩)
      fun s hs ↦ by rw [isUnitSpeedOn_iff.mp hU s hs]; norm_num
  have hT_eq : ∀ s ∈ I, unitTangent X s = ![deriv ρ s,
      deriv ρ s * Real.cos (φ s) - Real.sin (φ s),
      deriv ρ s * Real.sin (φ s) + Real.cos (φ s)] := fun s hs ↦ by
    rw [unitTangent_eq_deriv_of_unitSpeed hU hs, (hdX s hs).deriv]
  have hdT : ∀ s ∈ I, HasDerivAt (unitTangent X) ![deriv (deriv ρ) s,
      deriv (deriv ρ) s * Real.cos (φ s) - deriv ρ s / ρ s * Real.sin (φ s) -
        (ρ s)⁻¹ * Real.cos (φ s),
      deriv (deriv ρ) s * Real.sin (φ s) + deriv ρ s / ρ s * Real.cos (φ s) -
        (ρ s)⁻¹ * Real.sin (φ s)] s := fun s hs ↦ by
    have hρp := (hρ_pos s hs).ne'
    have hev : unitTangent X =ᶠ[𝓝 s] fun t ↦ ![deriv ρ t,
        deriv ρ t * Real.cos (φ t) - Real.sin (φ t),
        deriv ρ t * Real.sin (φ t) + Real.cos (φ t)] := by
      filter_upwards [hI_open.mem_nhds hs] with t ht; exact hT_eq t ht
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).congr_of_eventuallyEq hev
    have hcos := (hφ_d s hs).cos
    have hsin := (hφ_d s hs).sin
    fin_cases i
    · exact hρ_dd s hs
    · refine (((hρ_dd s hs).fun_mul hcos).fun_sub hsin).congr_deriv ?_
      dsimp; rw [hφ' s hs]; field_simp [hρp]; ring
    · refine (((hρ_dd s hs).fun_mul hsin).fun_add hcos).congr_deriv ?_
      dsimp; rw [hφ' s hs]; field_simp [hρp]; ring
  have hk_ode : ∀ s ∈ I,
      deriv (deriv ρ) s = ρ s * curvature X s + (1 + deriv ρ s ^ 2) / (2 * ρ s) := fun s hs ↦ by
    have hρp := (hρ_pos s hs).ne'
    have hTp : arcDerivUnitTangent X s = deriv (unitTangent X) s := by
      rw [arcDerivUnitTangent_def, isUnitSpeedOn_iff.mp hU s hs, Real.sqrt_one, inv_one, one_smul]
    rw [curvature_def, hTp, (hdT s hs).deriv, minkowski3Inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ← sq]
    have hsq : (deriv (deriv ρ) s * Real.cos (φ s) - deriv ρ s / ρ s * Real.sin (φ s) -
          (ρ s)⁻¹ * Real.cos (φ s)) ^ 2 +
        (deriv (deriv ρ) s * Real.sin (φ s) + deriv ρ s / ρ s * Real.cos (φ s) -
          (ρ s)⁻¹ * Real.sin (φ s)) ^ 2 =
        (deriv (deriv ρ) s - (ρ s)⁻¹) ^ 2 + (deriv ρ s / ρ s) ^ 2 := by
      linear_combination ((deriv (deriv ρ) s - (ρ s)⁻¹) ^ 2 + (deriv ρ s / ρ s) ^ 2) *
        Real.cos_sq_add_sin_sq (φ s)
    rw [add_assoc, hsq]
    field_simp [hρp]
    ring
  have hY_eq : ∀ s ∈ I, assocCurve X s = (2 * ρ s)⁻¹ •
      ![-(1 + deriv ρ s ^ 2),
        2 * deriv ρ s * Real.sin (φ s) + (1 - deriv ρ s ^ 2) * Real.cos (φ s),
        -2 * deriv ρ s * Real.cos (φ s) + (1 - deriv ρ s ^ 2) * Real.sin (φ s)] := fun s hs ↦ by
    have hρp := (hρ_pos s hs).ne'
    have hTp : arcDerivUnitTangent X s = deriv (unitTangent X) s := by
      rw [arcDerivUnitTangent_def, isUnitSpeedOn_iff.mp hU s hs, Real.sqrt_one, inv_one, one_smul]
    rw [assocCurve_def, hTp, (hdT s hs).deriv]
    have hk_val : curvature X s =
        (deriv (deriv ρ) s - (1 + deriv ρ s ^ 2) / (2 * ρ s)) / ρ s := by
      have h := hk_ode s hs
      field_simp [hρp] at h ⊢; linarith
    rw [hk_val]
    ext i; fin_cases i <;>
      simp [X, conePolarChart_apply] <;> field_simp [hρp] <;> ring
  exact ⟨hX_sp, hU, hT_eq, hk_ode, hY_eq⟩

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

/-- **Joint non-vacuity check** across `thm_c3t4` (timelike `e1Vec`, lightlike `e2Vec`,
spacelike `e3Vec`), `cor_c3_4` / `cor_c5_6_9` / `cor_c10_11_12`, and `prop_c4ld1` /
`explicitLightlikeSoliton`: constructs genuine nontrivial non-conic self-similar CF and ICF
curves on $Q_+^2$. -/
theorem main_theorems_nonvacuous :
    (∃ (X : ℝ → Fin 3 → ℝ) (I : Set ℝ), (0 : ℝ) ∈ I ∧ IsSpacelikeCurveOn X I ∧
      IsUnitSpeedOn X I ∧ IsSolitonInverseCurvatureFlowSol X I ∧
      IsSolitonCurvatureFlowSol (fun s ↦ -assocCurve X s) I ∧
      ¬ IsParabolaOn X I ∧ ¬ IsEllipseOn X I ∧ ¬ IsHyperbolaOn X I) ∧
    (∀ v ∈ ({e1Vec, e2Vec, e3Vec} : Set (Fin 3 → ℝ)), ∀ c ∈ ({-1, 0, 1} : Set ℝ),
      ∃ (X : ℝ → Fin 3 → ℝ) (I : Set ℝ),
        (0 : ℝ) ∈ I ∧ IsSpacelikeCurveOn X I ∧ IsUnitSpeedOn X I ∧
        (∀ s ∈ I, curvature X s = c + minkowski3Inner (unitTangent X s) v) ∧
        IsSelfSimilarCurvatureFlowSol X I ∧
        ¬ IsParabolaOn X I ∧ ¬ IsEllipseOn X I ∧ ¬ IsHyperbolaOn X I) := by
  refine ⟨?_, ?_⟩
  · refine ⟨explicitLightlikeSoliton, Iio (1 : ℝ),
      explicitLightlikeSoliton_properties.1,
      explicitLightlikeSoliton_properties.2.2.2.1,
      explicitLightlikeSoliton_properties.2.2.2.2.1,
      explicitLightlikeSoliton_properties.2.2.2.2.2.2.2.2.2.2.1,
      explicitLightlikeSoliton_properties.2.2.2.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩
    · intro hP
      have h0 := (isParabolaOn_iff.mp hP).2 0 explicitLightlikeSoliton_properties.1
      have h1 := explicitLightlikeSoliton_properties.2.2.2.2.2.2.1 0
        explicitLightlikeSoliton_properties.1
      norm_num [h0] at h1
    · intro hE
      obtain ⟨_, k₀, _, hk⟩ := isEllipseOn_iff.mp hE
      have h0 := hk 0 explicitLightlikeSoliton_properties.1
      have hm1 := hk (-1) (by norm_num)
      have h0' := explicitLightlikeSoliton_properties.2.2.2.2.2.2.1 0
        explicitLightlikeSoliton_properties.1
      have hm1' := explicitLightlikeSoliton_properties.2.2.2.2.2.2.1 (-1) (by norm_num)
      norm_num at h0' hm1'; linarith
    · intro hH
      obtain ⟨_, k₀, _, hk⟩ := isHyperbolaOn_iff.mp hH
      have h0 := hk 0 explicitLightlikeSoliton_properties.1
      have hm1 := hk (-1) (by norm_num)
      have h0' := explicitLightlikeSoliton_properties.2.2.2.2.2.2.1 0
        explicitLightlikeSoliton_properties.1
      have hm1' := explicitLightlikeSoliton_properties.2.2.2.2.2.2.1 (-1) (by norm_num)
      norm_num at h0' hm1'; linarith
  · intro v hv c hc
    have hv0 : v ≠ 0 := by
      rcases hv with rfl | rfl | rfl
      · simp
      · simp
      · simp
    obtain ⟨Q, a, σ, i, _, ha, _, _, hfam, hpar⟩ := thm_c3t4 hv0 c
    fin_cases i
    · obtain ⟨hH, hnt⟩ := hpar (-1) 2 (by norm_num) (Or.inl (by norm_num))
      obtain ⟨X, I', h0, hsp, hU, _, _, _, hkv, hCF, _, hP, hE, hH', _⟩ :=
        hfam (-1, 2, (-1 - 2 ^ 2) / (2 * (-1))) hH hnt
      exact ⟨X, I', h0, hsp, hU, hkv, hCF, hP, hE, hH'⟩
    · obtain ⟨hC, hnt⟩ := hpar (-1) 2 (by norm_num) (Or.inl (by norm_num))
      obtain ⟨X, I', h0, hsp, hU, _, _, _, hkv, hCF, _, hP, hE, hH', _⟩ :=
        hfam (-1, 2, -(2 ^ 2) / (2 * (-1))) hC hnt
      exact ⟨X, I', h0, hsp, hU, hkv, hCF, hP, hE, hH'⟩
    · obtain ⟨hS, hnt⟩ := hpar 1 2 (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨X, I', h0, hsp, hU, _, _, _, hkv, hCF, _, hP, hE, hH', _⟩ :=
        hfam (1, 2, (1 - 2 ^ 2) / (2 * 1)) hS hnt
      exact ⟨X, I', h0, hsp, hU, hkv, hCF, hP, hE, hH'⟩

end Papers.arxiv_2109_03677
