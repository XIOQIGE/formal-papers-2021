module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2105_06626.AsymptoticTheta
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Far-Field Asymptotic Expansion of the Single-Ion Solution

This module defines the three-term far-field asymptotic approximant
`Papers.arxiv_2105_06626.farFieldApprox` on `[0, 1)` and establishes the uniform `O(1 / λ ^ 3)`
error estimates for both the potential and its derivative on arbitrary compact subsets `K ⊆ [0, 1)`.
As consequences, we obtain the `C¹(K)` remainder convergence `(2.02)`, the uniform weighted
supremum convergence `(1.16)`, and the pointwise limits `(2.04)`.

## Main declarations

* `Papers.arxiv_2105_06626.farFieldApprox`, `Papers.arxiv_2105_06626.farFieldApprox_def`,
  `Papers.arxiv_2105_06626.farFieldApprox_zero`,
  `Papers.arxiv_2105_06626.farFieldApprox_eq_tan`,
  `Papers.arxiv_2105_06626.farFieldApprox_contDiffOn`,
  `Papers.arxiv_2105_06626.farFieldApprox_deriv`,
  `Papers.arxiv_2105_06626.farFieldApprox_derivWithin`,
  `Papers.arxiv_2105_06626.farFieldApprox_derivWithin_Icc`: the explicit far-field approximant up
  to order `λ⁻²`, its `C²([0, 1))` regularity, tangent form `(3.09)`, and explicit derivative
  `(2.03)` / `(3.11)`.
* `Papers.arxiv_2105_06626.farField_val_uniform_bound`,
  `Papers.arxiv_2105_06626.farField_val_uniform_isBigO`,
  `Papers.arxiv_2105_06626.farField_deriv_uniform_bound`,
  `Papers.arxiv_2105_06626.farField_deriv_uniform_isBigO`,
  `Papers.arxiv_2105_06626.farField_c1Norm_isBigO`: uniform `O(1 / λ ^ 3)` value, derivative, and
  `C¹(K)` error bounds on every compact subset `K ⊆ [0, 1)`.
* `Papers.arxiv_2105_06626.farField_c1Norm_tendsto_zero`,
  `Papers.arxiv_2105_06626.farField_sup_tilde_tendsto_zero`,
  `Papers.arxiv_2105_06626.farField_pointwise_tendsto`,
  `Papers.arxiv_2105_06626.farField_deriv_pointwise_tendsto`: convergence statements `(2.02)`,
  `(1.16)`, and `(2.04)`.

## Source correspondence

* Equations `(1.16)`, `(2.02)`, `(2.03)`, `(2.04)`, `(3.06)`, `(3.07)`, `(3.08)`, `(3.09)`,
  `(3.11)`, `` (second part), and `` in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Set Filter Topology

namespace Papers.arxiv_2105_06626

/-! ### Far-field approximant `farFieldApprox` (`eq:1.16`, `eq:2.02`, `eq:2.03`) -/

/-- Three-term far-field asymptotic approximant of `u_λ` on `[0, 1)` up to order `λ⁻²` from
`(1.16)` and `(2.02)`. -/
noncomputable def farFieldApprox (lam r : ℝ) : ℝ :=
  limitOuterSol r +
    Real.pi * r * (Real.sin (Real.pi * r) / lam -
      (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) *
      (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2

theorem farFieldApprox_def (lam r : ℝ) :
    farFieldApprox lam r =
      limitOuterSol r +
        Real.pi * r * (Real.sin (Real.pi * r) / lam -
          (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) *
          (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 :=
  rfl

@[simp]
theorem farFieldApprox_zero (lam : ℝ) : farFieldApprox lam 0 = 0 := by
  simp [farFieldApprox_def]

private lemma cos_pos_of_mem_Ioo_pi_div_two {t : ℝ}
    (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩

private lemma cos_pi_div_two_mul_pos {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.cos (Real.pi / 2 * r) := by
  apply cos_pos_of_mem_Ioo_pi_div_two
  refine ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, hr.1, hr.2]

/-- Tangent form `(3.09)` of `farFieldApprox`. -/
theorem farFieldApprox_eq_tan (lam r : ℝ) :
    farFieldApprox lam r =
      limitOuterSol r + 2 * Real.pi * r * Real.tan (Real.pi / 2 * r) / lam -
        Real.pi * r * (4 * Real.tan (Real.pi / 2 * r) +
          Real.pi * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam ^ 2 := by
  rw [farFieldApprox_def]
  have hsin : Real.sin (Real.pi * r) =
      2 * Real.sin (Real.pi / 2 * r) * Real.cos (Real.pi / 2 * r) := by
    rw [show Real.pi * r = 2 * (Real.pi / 2 * r) by ring, Real.sin_two_mul]
  rw [hsin, Real.tan_eq_sin_div_cos]
  set c := Real.cos (Real.pi / 2 * r)
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hlam : lam = 0
    · simp [hlam]
    · simp only [inv_pow]
      field_simp [hc, hlam]
      ring

/-- Regularity of `farFieldApprox lam`: it is `C²` on `[0, 1)`. -/
theorem farFieldApprox_contDiffOn (lam : ℝ) :
    ContDiffOn ℝ 2 (farFieldApprox lam) (Ico 0 1) := by
  have hfn : farFieldApprox lam = fun r ↦
      limitOuterSol r +
        Real.pi * r * (Real.sin (Real.pi * r) / lam -
          (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) *
          (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 :=
    funext (farFieldApprox_def lam)
  rw [hfn]
  have houter : ContDiffOn ℝ 2 limitOuterSol (Ico 0 1) :=
    (isLBGEigenSolOnIco_iff.mp (isLimitingOuterSol_iff.mp limitOuterSol_isLimitingOuterSol)).1
  have hlin : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.pi * r) (Ico 0 1) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hsin : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.sin (Real.pi * r)) (Ico 0 1) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hcos : ContDiffOn ℝ 2 (fun r : ℝ ↦ Real.cos (Real.pi / 2 * r)) (Ico 0 1) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hcos_ne : ∀ r ∈ Ico (0 : ℝ) 1, Real.cos (Real.pi / 2 * r) ≠ 0 := fun r hr ↦
    (cos_pi_div_two_mul_pos ⟨by linarith [hr.1], hr.2⟩).ne'
  have hsec2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) (Ico 0 1) :=
    (hcos.inv hcos_ne).pow 2
  have hcoeff : ContDiffOn ℝ 2
      (fun r : ℝ ↦ Real.sin (Real.pi * r) / lam -
        (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) (Ico 0 1) := by
    simpa only [div_eq_mul_inv] using
      (hsin.mul contDiffOn_const).sub
        ((hlin.add (contDiffOn_const.mul hsin)).mul contDiffOn_const)
  exact houter.add ((hlin.mul hcoeff).mul hsec2)

private lemma farFieldApprox_hasDerivAt (lam : ℝ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (farFieldApprox lam)
      (-Real.pi * Real.tan (Real.pi / 2 * r) +
        (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
          Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
        (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
          4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
            Real.tan (Real.pi / 2 * r)) / lam ^ 2) r := by
  have hc : Real.cos (Real.pi / 2 * r) ≠ 0 := (cos_pi_div_two_mul_pos hr).ne'
  have hfn : farFieldApprox lam = fun x ↦
      limitOuterSol x + 2 * Real.pi * x * Real.tan (Real.pi / 2 * x) / lam -
        Real.pi * x * (4 * Real.tan (Real.pi / 2 * x) +
          Real.pi * x * (Real.cos (Real.pi / 2 * x))⁻¹ ^ 2) / lam ^ 2 :=
    funext (farFieldApprox_eq_tan lam)
  rw [hfn]
  have hinner : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 * x) (Real.pi / 2) r := by
    simpa using (hasDerivAt_id r).const_mul (Real.pi / 2)
  have houter : HasDerivAt limitOuterSol (-Real.pi * Real.tan (Real.pi / 2 * r)) r := by
    have houter_fn : limitOuterSol = fun x ↦ 2 * Real.log (Real.cos (Real.pi / 2 * x)) :=
      funext limitOuterSol_def
    rw [houter_fn]
    convert ((hinner.cos).log hc).const_mul (2 : ℝ) using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  have htan : HasDerivAt (fun x ↦ Real.tan (Real.pi / 2 * x))
      (1 / Real.cos (Real.pi / 2 * r) ^ 2 * (Real.pi / 2)) r :=
    (Real.hasDerivAt_tan hc).comp r hinner
  have hsec2 : HasDerivAt (fun x ↦ (Real.cos (Real.pi / 2 * x))⁻¹ ^ 2)
      (2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 1 *
        (-(-Real.sin (Real.pi / 2 * r) * (Real.pi / 2)) / Real.cos (Real.pi / 2 * r) ^ 2)) r :=
    ((hinner.cos).inv hc).pow 2
  have hx1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
  have hx2 : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi r := by
    simpa using (hasDerivAt_id r).const_mul Real.pi
  have hterm1 : HasDerivAt (fun x ↦ 2 * Real.pi * x * Real.tan (Real.pi / 2 * x) / lam)
      ((2 * Real.pi * Real.tan (Real.pi / 2 * r) +
        2 * Real.pi * r * (1 / Real.cos (Real.pi / 2 * r) ^ 2 * (Real.pi / 2))) / lam) r :=
    (hx1.mul htan).div_const lam
  have hbracket : HasDerivAt
      (fun x ↦ 4 * Real.tan (Real.pi / 2 * x) +
        Real.pi * x * (Real.cos (Real.pi / 2 * x))⁻¹ ^ 2)
      (4 * (1 / Real.cos (Real.pi / 2 * r) ^ 2 * (Real.pi / 2)) +
        (Real.pi * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi * r * (2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 1 *
            (-(-Real.sin (Real.pi / 2 * r) * (Real.pi / 2)) /
              Real.cos (Real.pi / 2 * r) ^ 2)))) r :=
    (htan.const_mul 4).add (hx2.mul hsec2)
  have hterm2 : HasDerivAt
      (fun x ↦ Real.pi * x * (4 * Real.tan (Real.pi / 2 * x) +
        Real.pi * x * (Real.cos (Real.pi / 2 * x))⁻¹ ^ 2) / lam ^ 2)
      ((Real.pi * (4 * Real.tan (Real.pi / 2 * r) +
        Real.pi * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) +
        Real.pi * r * (4 * (1 / Real.cos (Real.pi / 2 * r) ^ 2 * (Real.pi / 2)) +
          (Real.pi * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
            Real.pi * r * (2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 1 *
              (-(-Real.sin (Real.pi / 2 * r) * (Real.pi / 2)) /
                Real.cos (Real.pi / 2 * r) ^ 2))))) / lam ^ 2) r :=
    (hx2.mul hbracket).div_const (lam ^ 2)
  convert (houter.add hterm1).sub hterm2 using 1
  rw [Real.tan_eq_sin_div_cos]
  by_cases hlam : lam = 0
  · simp [hlam]
  · field_simp [hc, hlam]
    ring

/-- Explicit derivative `(2.03)` / `(3.11)` of `farFieldApprox lam` on `[0, 1)`. -/
theorem farFieldApprox_deriv (lam : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    deriv (farFieldApprox lam) r =
      -Real.pi * Real.tan (Real.pi / 2 * r) +
        (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
          Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
        (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
          4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
            Real.tan (Real.pi / 2 * r)) / lam ^ 2 :=
  (farFieldApprox_hasDerivAt lam ⟨by linarith [hr.1], hr.2⟩).deriv

/-- Explicit within-`[0, 1)` derivative `(2.03)` / `(3.11)` of `farFieldApprox lam` on `[0, 1)`. -/
theorem farFieldApprox_derivWithin (lam : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    derivWithin (farFieldApprox lam) (Ico 0 1) r =
      -Real.pi * Real.tan (Real.pi / 2 * r) +
        (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
          Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
        (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
          4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
            Real.tan (Real.pi / 2 * r)) / lam ^ 2 :=
  (farFieldApprox_hasDerivAt lam ⟨by linarith [hr.1], hr.2⟩).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) 1 r hr)

/-- Explicit within-`[0, 1]` derivative `(2.03)` / `(3.11)` of `farFieldApprox lam` on `[0, 1)`. -/
theorem farFieldApprox_derivWithin_Icc (lam : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    derivWithin (farFieldApprox lam) (Icc 0 1) r =
      -Real.pi * Real.tan (Real.pi / 2 * r) +
        (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
          Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
        (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
          4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
            Real.tan (Real.pi / 2 * r)) / lam ^ 2 := by
  rw [derivWithin_Icc_eq_Ico hr.2]
  exact farFieldApprox_derivWithin lam hr

/-- For every `r : ℝ`, `farFieldApprox lam r → limitOuterSol r` as `λ → ∞`. -/
theorem tendsto_farFieldApprox_atTop (r : ℝ) :
    Tendsto (fun lam ↦ farFieldApprox lam r) atTop (𝓝 (limitOuterSol r)) := by
  have hfn : (fun lam ↦ farFieldApprox lam r) = fun lam ↦
      limitOuterSol r +
        Real.pi * r * (Real.sin (Real.pi * r) / lam -
          (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) *
          (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 :=
    funext fun lam ↦ farFieldApprox_def lam r
  rw [hfn]
  have h1 : Tendsto (fun lam : ℝ ↦ Real.sin (Real.pi * r) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto
      (fun lam : ℝ ↦ (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have htail : Tendsto
      (fun lam : ℝ ↦ Real.pi * r * (Real.sin (Real.pi * r) / lam -
        (Real.pi * r + 2 * Real.sin (Real.pi * r)) / lam ^ 2) *
        (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, zero_mul] using
      (((h1.sub h2).const_mul (Real.pi * r)).mul_const ((Real.cos (Real.pi / 2 * r))⁻¹ ^ 2))
  simpa only [add_zero] using tendsto_const_nhds.add htail

/-- For `r ∈ [0, 1)`, `derivWithin (farFieldApprox lam) (Icc 0 1) r` converges to
`-π * tan (π / 2 * r)` as `λ → ∞`. -/
theorem tendsto_derivWithin_farFieldApprox_atTop {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun lam ↦ derivWithin (farFieldApprox lam) (Icc 0 1) r)
      atTop (𝓝 (-Real.pi * Real.tan (Real.pi / 2 * r))) := by
  have hfn : (fun lam ↦ derivWithin (farFieldApprox lam) (Icc 0 1) r) = fun lam ↦
      -Real.pi * Real.tan (Real.pi / 2 * r) +
        (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
          Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
        (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
          4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
          Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
            Real.tan (Real.pi / 2 * r)) / lam ^ 2 :=
    funext fun lam ↦ farFieldApprox_derivWithin_Icc lam hr
  rw [hfn]
  have h1 : Tendsto (fun lam : ℝ ↦
      (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
        Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun lam : ℝ ↦
      (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
        4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
        Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
          Real.tan (Real.pi / 2 * r)) / lam ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  simpa using ((tendsto_const_nhds (x := -Real.pi * Real.tan (Real.pi / 2 * r))).add h1).sub h2

/-! ### Taylor remainder bounds on `[0, b] ⊂ (-π / 2, π / 2)` -/

private lemma logCos_contDiffOn :
    ContDiffOn ℝ 3 (fun t : ℝ ↦ 2 * Real.log (Real.cos t)) (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  contDiffOn_const.mul (Real.contDiff_cos.contDiffOn.log fun _ ht ↦
    (cos_pos_of_mem_Ioo_pi_div_two ht).ne')

private lemma tan_contDiffOn :
    ContDiffOn ℝ 3 Real.tan (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have hfn : Real.tan = fun t ↦ Real.sin t / Real.cos t := funext Real.tan_eq_sin_div_cos
  rw [hfn]
  exact Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn fun _ ht ↦
    (cos_pos_of_mem_Ioo_pi_div_two ht).ne'

private lemma taylorWithinEval_logCos {t : ℝ} (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
    (y : ℝ) :
    taylorWithinEval (fun x ↦ 2 * Real.log (Real.cos x)) 2 univ t y =
      2 * Real.log (Real.cos t) - 2 * Real.tan t * (y - t) -
        (Real.cos t)⁻¹ ^ 2 * (y - t) ^ 2 := by
  rw [TauCeti.taylorWithinEval_univ_two]
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_Ioo_pi_div_two ht).ne'
  have hd1 : deriv (fun x ↦ 2 * Real.log (Real.cos x)) t = -2 * Real.tan t := by
    have hlog := ((Real.hasDerivAt_cos t).log hc).const_mul (2 : ℝ)
    convert hlog.deriv using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hev : deriv (fun x ↦ 2 * Real.log (Real.cos x)) =ᶠ[𝓝 t] fun x ↦ -2 * Real.tan x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hcx : Real.cos x ≠ 0 := (cos_pos_of_mem_Ioo_pi_div_two hx).ne'
    have hlog := ((Real.hasDerivAt_cos x).log hcx).const_mul (2 : ℝ)
    convert hlog.deriv using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hd2 : deriv (deriv (fun x ↦ 2 * Real.log (Real.cos x))) t = -2 * (Real.cos t)⁻¹ ^ 2 := by
    rw [hev.deriv_eq]
    have htan := (Real.hasDerivAt_tan hc).const_mul (-2 : ℝ)
    convert htan.deriv using 1
    ring
  rw [hd1, hd2]
  ring

private lemma taylorWithinEval_tan {t : ℝ} (ht : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) (y : ℝ) :
    taylorWithinEval Real.tan 2 univ t y =
      Real.tan t + (Real.cos t)⁻¹ ^ 2 * (y - t) +
        (Real.cos t)⁻¹ ^ 2 * Real.tan t * (y - t) ^ 2 := by
  rw [TauCeti.taylorWithinEval_univ_two]
  have hc : Real.cos t ≠ 0 := (cos_pos_of_mem_Ioo_pi_div_two ht).ne'
  have hd1 : deriv Real.tan t = (Real.cos t)⁻¹ ^ 2 := by
    simp [one_div, inv_pow, (Real.hasDerivAt_tan hc).deriv]
  have hev : deriv Real.tan =ᶠ[𝓝 t] fun x ↦ (Real.cos x)⁻¹ ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hcx : Real.cos x ≠ 0 := (cos_pos_of_mem_Ioo_pi_div_two hx).ne'
    simp [one_div, inv_pow, (Real.hasDerivAt_tan hcx).deriv]
  have hd2 : deriv (deriv Real.tan) t = 2 * (Real.cos t)⁻¹ ^ 2 * Real.tan t := by
    rw [hev.deriv_eq]
    have hsec2 : HasDerivAt (fun x ↦ (Real.cos x)⁻¹ ^ 2)
        (2 * (Real.cos t)⁻¹ ^ 1 * (-(-Real.sin t) / Real.cos t ^ 2)) t :=
      ((Real.hasDerivAt_cos t).inv hc).pow 2
    convert hsec2.deriv using 1
    rw [Real.tan_eq_sin_div_cos]
    simp only [inv_pow]
    field_simp [hc]
  rw [hd1, hd2]
  ring

private lemma exists_bound_iteratedDeriv_three_of_contDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Ioo (-Real.pi / 2) (Real.pi / 2))) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < Real.pi / 2) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 b, |iteratedDeriv 3 f t| ≤ B := by
  have hsub : Icc 0 b ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb1⟩
  have hc_within : ContinuousOn
      (iteratedDerivWithin 3 f (Ioo (-Real.pi / 2) (Real.pi / 2)))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    hf.continuousOn_iteratedDerivWithin (n := 3) (m := 3) le_rfl isOpen_Ioo.uniqueDiffOn
  have heq : EqOn (iteratedDerivWithin 3 f (Ioo (-Real.pi / 2) (Real.pi / 2)))
      (iteratedDeriv 3 f) (Ioo (-Real.pi / 2) (Real.pi / 2)) := fun t ht ↦
    iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
      (hf.contDiffAt (isOpen_Ioo.mem_nhds ht)) ht
  have hc_abs : ContinuousOn (fun t ↦ |iteratedDeriv 3 f t|) (Icc 0 b) :=
    ((hc_within.congr heq.symm).mono hsub).abs
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hb0⟩ hc_abs
  exact ⟨|iteratedDeriv 3 f t₀|, abs_nonneg _, fun t ht ↦ ht₀_max ht⟩

private lemma logCos_taylor_bound {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < Real.pi / 2) :
    ∃ B ≥ 0, ∀ x₀ ∈ Icc 0 b, ∀ x ∈ Icc 0 b,
      |2 * Real.log (Real.cos x) -
        (2 * Real.log (Real.cos x₀) - 2 * Real.tan x₀ * (x - x₀) -
          (Real.cos x₀)⁻¹ ^ 2 * (x - x₀) ^ 2)| ≤ B * |x - x₀| ^ 3 / 6 := by
  obtain ⟨B, hB, hM⟩ := exists_bound_iteratedDeriv_three_of_contDiffOn logCos_contDiffOn hb0 hb1
  refine ⟨B, hB, fun x₀ hx₀ x hx ↦ ?_⟩
  have hsub : uIcc x₀ x ⊆ Icc 0 b := uIcc_subset_Icc hx₀ hx
  have hsub_oo : Icc 0 b ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb1⟩
  have hstay := TauCeti.abs_sub_taylorWithinEval_le
    (f := fun t ↦ 2 * Real.log (Real.cos t)) (n := 2) (M := B) (x₀ := x₀) (x := x)
    (fun t ht ↦ logCos_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub_oo (hsub ht))))
    (fun t ht ↦ hM t (hsub (uIoo_subset_uIcc_self ht)))
  rw [taylorWithinEval_logCos (hsub_oo hx₀)] at hstay
  simpa [Nat.factorial] using hstay

private lemma tan_taylor_bound {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < Real.pi / 2) :
    ∃ B ≥ 0, ∀ x₀ ∈ Icc 0 b, ∀ x ∈ Icc 0 b,
      |Real.tan x -
        (Real.tan x₀ + (Real.cos x₀)⁻¹ ^ 2 * (x - x₀) +
          (Real.cos x₀)⁻¹ ^ 2 * Real.tan x₀ * (x - x₀) ^ 2)| ≤ B * |x - x₀| ^ 3 / 6 := by
  obtain ⟨B, hB, hM⟩ := exists_bound_iteratedDeriv_three_of_contDiffOn tan_contDiffOn hb0 hb1
  refine ⟨B, hB, fun x₀ hx₀ x hx ↦ ?_⟩
  have hsub : uIcc x₀ x ⊆ Icc 0 b := uIcc_subset_Icc hx₀ hx
  have hsub_oo : Icc 0 b ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb1⟩
  have hstay := TauCeti.abs_sub_taylorWithinEval_le
    (f := Real.tan) (n := 2) (M := B) (x₀ := x₀) (x := x)
    (fun t ht ↦ tan_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds (hsub_oo (hsub ht))))
    (fun t ht ↦ hM t (hsub (uIoo_subset_uIcc_self ht)))
  rw [taylorWithinEval_tan (hsub_oo hx₀)] at hstay
  simpa [Nat.factorial] using hstay

/-! ### Uniform `O(1 / λ ^ 3)` error estimates on compact subsets `K ⊆ [0, 1)` -/

private lemma exists_mem_Ico_subset_Icc_of_isCompact {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ico 0 1) :
    ∃ M ∈ Ico (0 : ℝ) 1, K ⊆ Icc 0 M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, left_mem_Ico.mpr zero_lt_one, empty_subset _⟩
  · obtain ⟨M, hMK, hMmax⟩ := hK.exists_isMaxOn hne continuousOn_id
    exact ⟨M, hsub hMK, fun r hr ↦ ⟨(hsub hr).1, hMmax hr⟩⟩

private lemma eventually_abs_le_inv_pow {f : ℝ → ℝ} {n : ℕ}
    (hf : f =O[atTop] fun lam ↦ 1 / lam ^ n) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, |f lam| ≤ C / lam ^ n := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hf
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hle
  calc
    |f lam| ≤ C * (1 / lam ^ n) := hle
    _ ≤ max C 0 * (1 / lam ^ n) := mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ = max C 0 / lam ^ n := mul_one_div _ _

private lemma singleIonDelta_asymptotic_bounds :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ᶠ lam in atTop,
        1 ≤ lam ∧
          |singleIonDelta lam| ≤ C₁ / lam ∧
          |singleIonDelta lam ^ 2 - (Real.pi / lam) ^ 2| ≤ C₂ / lam ^ 3 ∧
          |singleIonDelta lam - (Real.pi / lam - 2 * Real.pi / lam ^ 2)| ≤ C₃ / lam ^ 3 := by
  obtain ⟨C₁, hC₁, hδ1⟩ :=
    eventually_abs_le_inv_pow (n := 1) (by simpa only [pow_one] using isBigO_singleIonDelta_inv)
  obtain ⟨C₁', hC₁', hsub1⟩ := eventually_abs_le_inv_pow singleIonDelta_sub_one_isBigO
  obtain ⟨C₃, hC₃, hsub2⟩ := eventually_abs_le_inv_pow singleIonDelta_sub_two_isBigO
  refine ⟨C₁, C₁' * (C₁ + Real.pi), C₃, hC₁, by positivity, hC₃, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hδ1, hsub1, hsub2]
    with lam hlam1 h1 h2 h3
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  simp only [pow_one] at h1
  refine ⟨hlam1, h1, ?_, h3⟩
  have hsq : singleIonDelta lam ^ 2 - (Real.pi / lam) ^ 2 =
      (singleIonDelta lam - Real.pi / lam) * (singleIonDelta lam + Real.pi / lam) := by ring
  have hsum : |singleIonDelta lam + Real.pi / lam| ≤ (C₁ + Real.pi) / lam := by
    calc
      |singleIonDelta lam + Real.pi / lam|
          ≤ |singleIonDelta lam| + |Real.pi / lam| := abs_add_le _ _
      _ ≤ C₁ / lam + Real.pi / lam := by
          gcongr
          rw [abs_of_nonneg (by positivity)]
      _ = (C₁ + Real.pi) / lam := by ring
  rw [hsq, abs_mul]
  calc
    |singleIonDelta lam - Real.pi / lam| * |singleIonDelta lam + Real.pi / lam|
        ≤ (C₁' / lam ^ 2) * ((C₁ + Real.pi) / lam) := by gcongr
    _ = C₁' * (C₁ + Real.pi) / lam ^ 3 := by ring

private lemma tan_nonneg_le_of_mem_Icc {b t : ℝ} (hb : b < Real.pi / 2) (ht : t ∈ Icc 0 b) :
    0 ≤ Real.tan t ∧ Real.tan t ≤ Real.tan b := by
  have hb0 : 0 ≤ b := ht.1.trans ht.2
  have h0_oo : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩
  have ht_oo : t ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb⟩
  have hb_oo : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hb0], hb⟩
  have hmono : MonotoneOn Real.tan (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    rw [neg_div]
    exact Real.strictMonoOn_tan.monotoneOn
  refine ⟨?_, hmono ht_oo hb_oo ht.2⟩
  simpa using hmono h0_oo ht_oo ht.1

private lemma cos_inv_sq_le_of_mem_Icc {b t : ℝ} (hb : b < Real.pi / 2) (ht : t ∈ Icc 0 b) :
    (Real.cos t)⁻¹ ^ 2 ≤ (Real.cos b)⁻¹ ^ 2 := by
  have hcb_pos : 0 < Real.cos b :=
    cos_pos_of_mem_Ioo_pi_div_two ⟨by linarith [Real.pi_pos, ht.1, ht.2], hb⟩
  have hct_pos : 0 < Real.cos t :=
    cos_pos_of_mem_Ioo_pi_div_two ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_lt hb⟩
  have hanti : AntitoneOn Real.cos (Icc 0 Real.pi) := Real.strictAntiOn_cos.antitoneOn
  have hle : Real.cos b ≤ Real.cos t :=
    hanti ⟨ht.1, ht.2.trans (by linarith [hb, Real.pi_pos])⟩
      ⟨ht.1.trans ht.2, by linarith [hb, Real.pi_pos]⟩ ht.2
  have hinv : (Real.cos t)⁻¹ ≤ (Real.cos b)⁻¹ := inv_anti₀ hcb_pos hle
  exact pow_le_pow_left₀ (inv_nonneg.mpr hct_pos.le) hinv 2

private lemma farField_val_uniform_bound_Icc {M : ℝ} (hM : M ∈ Ico (0 : ℝ) 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ Icc 0 M,
      |u lam r - farFieldApprox lam r| ≤ C / lam ^ 3 := by
  let b : ℝ := Real.pi / 2 * M
  have hb0 : 0 ≤ b := mul_nonneg Real.pi_div_two_pos.le hM.1
  have hb1 : b < Real.pi / 2 := by dsimp only [b]; nlinarith [Real.pi_pos, hM.2]
  obtain ⟨B₁, hB₁, hTay⟩ := logCos_taylor_bound hb0 hb1
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hδ⟩ := singleIonDelta_asymptotic_bounds
  have htb : 0 ≤ Real.tan b := (tan_nonneg_le_of_mem_Icc hb1 ⟨hb0, le_rfl⟩).1
  let C : ℝ := B₁ * C₁ ^ 3 / 6 + 2 * C₃ * Real.tan b + C₂ * (Real.cos b)⁻¹ ^ 2
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hu, hδ] with lam hsol ⟨hlam1, hδ1, hδ2, hδ3⟩
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  intro r hr
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hM.2.le⟩
  have ht₀ : Real.pi / 2 * r ∈ Icc 0 b :=
    ⟨mul_nonneg Real.pi_div_two_pos.le hr.1, mul_le_mul_of_nonneg_left hr.2 Real.pi_div_two_pos.le⟩
  have hθ := singleIonTheta_mem_Ioo hlam
  have ht₁ : singleIonTheta lam * r ∈ Icc 0 b := by
    refine ⟨mul_nonneg hθ.1.le hr.1, ?_⟩
    calc
      singleIonTheta lam * r ≤ Real.pi / 2 * r := mul_le_mul_of_nonneg_right hθ.2.le hr.1
      _ ≤ b := ht₀.2
  set t₀ : ℝ := Real.pi / 2 * r
  set t₁ : ℝ := singleIonTheta lam * r
  set δ : ℝ := singleIonDelta lam
  set δ₀ : ℝ := Real.pi / lam - 2 * Real.pi / lam ^ 2
  have ht_diff : t₁ - t₀ = -δ * r := by
    dsimp only [t₁, t₀, δ]
    rw [singleIonDelta_def]
    ring
  have hr1 : r ≤ 1 := hr_Icc.2
  have hid : u lam r - farFieldApprox lam r =
      (2 * Real.log (Real.cos t₁) -
        (2 * Real.log (Real.cos t₀) - 2 * Real.tan t₀ * (t₁ - t₀) -
          (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) ^ 2)) +
      2 * (δ - δ₀) * r * Real.tan t₀ -
      (δ ^ 2 - (Real.pi / lam) ^ 2) * r ^ 2 * (Real.cos t₀)⁻¹ ^ 2 := by
    rw [hsol.eq_formula hlam hr_Icc, farFieldApprox_eq_tan, limitOuterSol_def]
    change 2 * Real.log (Real.cos t₁) -
        (2 * Real.log (Real.cos t₀) + 2 * Real.pi * r * Real.tan t₀ / lam -
          Real.pi * r * (4 * Real.tan t₀ + Real.pi * r * (Real.cos t₀)⁻¹ ^ 2) / lam ^ 2) = _
    rw [ht_diff]
    dsimp only [δ₀]
    ring
  have h_p1 : |2 * Real.log (Real.cos t₁) -
      (2 * Real.log (Real.cos t₀) - 2 * Real.tan t₀ * (t₁ - t₀) -
        (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) ^ 2)| ≤ B₁ * C₁ ^ 3 / 6 / lam ^ 3 := by
    have htay := hTay t₀ ht₀ t₁ ht₁
    have hdiff_le : |t₁ - t₀| ≤ C₁ / lam := by
      rw [ht_diff, abs_mul, abs_neg, abs_of_nonneg hr.1]
      calc
        |δ| * r ≤ (C₁ / lam) * 1 := mul_le_mul hδ1 hr1 hr.1 (by positivity)
        _ = C₁ / lam := mul_one _
    calc
      _ ≤ B₁ * |t₁ - t₀| ^ 3 / 6 := htay
      _ ≤ B₁ * (C₁ / lam) ^ 3 / 6 := by gcongr
      _ = B₁ * C₁ ^ 3 / 6 / lam ^ 3 := by ring
  obtain ⟨hr0, _⟩ := hr
  obtain ⟨htan0, htanb⟩ := tan_nonneg_le_of_mem_Icc hb1 ht₀
  have hcos_le := cos_inv_sq_le_of_mem_Icc hb1 ht₀
  have h_p2 : |2 * (δ - δ₀) * r * Real.tan t₀| ≤ 2 * C₃ * Real.tan b / lam ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg hr0, abs_of_nonneg htan0]
    calc
      2 * |δ - δ₀| * r * Real.tan t₀ ≤ 2 * (C₃ / lam ^ 3) * 1 * Real.tan b := by gcongr
      _ = 2 * C₃ * Real.tan b / lam ^ 3 := by ring
  have h_p3 : |(δ ^ 2 - (Real.pi / lam) ^ 2) * r ^ 2 * (Real.cos t₀)⁻¹ ^ 2| ≤
      C₂ * (Real.cos b)⁻¹ ^ 2 / lam ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
      abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹))]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr0, hr1]
    calc
      |δ ^ 2 - (Real.pi / lam) ^ 2| * r ^ 2 * (Real.cos t₀)⁻¹ ^ 2
          ≤ (C₂ / lam ^ 3) * 1 * (Real.cos b)⁻¹ ^ 2 := by gcongr
      _ = C₂ * (Real.cos b)⁻¹ ^ 2 / lam ^ 3 := by ring
  rw [hid]
  set E₁ := 2 * Real.log (Real.cos t₁) -
    (2 * Real.log (Real.cos t₀) - 2 * Real.tan t₀ * (t₁ - t₀) -
      (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) ^ 2)
  set E₂ := 2 * (δ - δ₀) * r * Real.tan t₀
  set E₃ := (δ ^ 2 - (Real.pi / lam) ^ 2) * r ^ 2 * (Real.cos t₀)⁻¹ ^ 2
  calc
    |E₁ + E₂ - E₃| ≤ |E₁ + E₂| + |E₃| := abs_sub _ _
    _ ≤ |E₁| + |E₂| + |E₃| := by linarith [abs_add_le E₁ E₂]
    _ ≤ B₁ * C₁ ^ 3 / 6 / lam ^ 3 + 2 * C₃ * Real.tan b / lam ^ 3 +
          C₂ * (Real.cos b)⁻¹ ^ 2 / lam ^ 3 := add_le_add (add_le_add h_p1 h_p2) h_p3
    _ = C / lam ^ 3 := by dsimp only [C]; ring

/-- Uniform pointwise `O(1 / λ ^ 3)` error bound for `u_λ - farFieldApprox λ` on any compact
subset `K ⊆ [0, 1)`. -/
theorem farField_val_uniform_bound {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ K, |u lam r - farFieldApprox lam r| ≤ C / lam ^ 3 := by
  obtain ⟨M, hM, hKM⟩ := exists_mem_Ico_subset_Icc_of_isCompact hK hsub
  obtain ⟨C, hC, hbd⟩ := farField_val_uniform_bound_Icc hM hu
  exact ⟨C, hC, hbd.mono fun lam h r hr ↦ h r (hKM hr)⟩

/-- Uniform `O(1 / λ ^ 3)` supremum error bound `(2.03)` for `u_λ - farFieldApprox λ` on any
compact subset `K ⊆ [0, 1)`. -/
theorem farField_val_uniform_isBigO {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ sSup ((fun r ↦ |u lam r - farFieldApprox lam r|) '' K)) =O[atTop]
      fun lam ↦ 1 / lam ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := farField_val_uniform_bound hK hsub hu
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
  have hnn : 0 ≤ sSup ((fun r ↦ |u lam r - farFieldApprox lam r|) '' K) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hle : sSup ((fun r ↦ |u lam r - farFieldApprox lam r|) '' K) ≤ C / lam ^ 3 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨r, hr, rfl⟩
    exact hlam_bd r hr
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact hle

private lemma farField_deriv_uniform_bound_Icc {M : ℝ} (hM : M ∈ Ico (0 : ℝ) 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ Icc 0 M,
      |derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r| ≤
        C / lam ^ 3 := by
  let b : ℝ := Real.pi / 2 * M
  have hb0 : 0 ≤ b := mul_nonneg Real.pi_div_two_pos.le hM.1
  have hb1 : b < Real.pi / 2 := by dsimp only [b]; nlinarith [Real.pi_pos, hM.2]
  obtain ⟨B₂, hB₂, hTay⟩ := tan_taylor_bound hb0 hb1
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hδ⟩ := singleIonDelta_asymptotic_bounds
  have htb : 0 ≤ Real.tan b := (tan_nonneg_le_of_mem_Icc hb1 ⟨hb0, le_rfl⟩).1
  let K_t : ℝ := Real.pi * B₂ * C₁ ^ 3 / 6
  let K_1 : ℝ := 2 * C₃ * Real.tan b
  let K_2 : ℝ := (Real.pi * C₃ + 2 * C₂) * (Real.cos b)⁻¹ ^ 2
  let K_3 : ℝ := (Real.pi * C₂ + 2 * C₁ ^ 3) * (Real.cos b)⁻¹ ^ 2 * Real.tan b
  refine ⟨K_t + K_1 + K_2 + K_3, by positivity, ?_⟩
  filter_upwards [hu, hδ] with lam hsol ⟨hlam1, hδ1, hδ2, hδ3⟩
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  intro r hr
  have hr_Ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_lt hM.2⟩
  have hr_Icc : r ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hr_Ico
  have ht₀ : Real.pi / 2 * r ∈ Icc 0 b :=
    ⟨mul_nonneg Real.pi_div_two_pos.le hr.1, mul_le_mul_of_nonneg_left hr.2 Real.pi_div_two_pos.le⟩
  have hθ := singleIonTheta_mem_Ioo hlam
  have ht₁ : singleIonTheta lam * r ∈ Icc 0 b := by
    refine ⟨mul_nonneg hθ.1.le hr.1, ?_⟩
    calc
      singleIonTheta lam * r ≤ Real.pi / 2 * r := mul_le_mul_of_nonneg_right hθ.2.le hr.1
      _ ≤ b := ht₀.2
  set t₀ : ℝ := Real.pi / 2 * r
  set t₁ : ℝ := singleIonTheta lam * r
  set δ : ℝ := singleIonDelta lam
  set δ₀ : ℝ := Real.pi / lam - 2 * Real.pi / lam ^ 2
  have ht_diff : t₁ - t₀ = -δ * r := by
    dsimp only [t₁, t₀, δ]
    rw [singleIonDelta_def]
    ring
  have hθ_eq : -2 * singleIonTheta lam = -Real.pi + 2 * δ := by
    dsimp only [δ]
    rw [singleIonDelta_def]
    ring
  have hr1 : r ≤ 1 := hr_Icc.2
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr1]
  have hid : derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r =
      (-Real.pi + 2 * δ) * (Real.tan t₁ -
        (Real.tan t₀ + (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) +
          (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀) ^ 2)) +
      2 * (δ - δ₀) * Real.tan t₀ +
      (Real.pi * (δ - δ₀) - 2 * (δ ^ 2 - (Real.pi / lam) ^ 2)) * r * (Real.cos t₀)⁻¹ ^ 2 +
      (-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2) + 2 * δ ^ 3) * r ^ 2 *
        (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ := by
    rw [hsol.derivWithin_eq_formula hlam hr_Icc, farFieldApprox_derivWithin_Icc lam hr_Ico]
    change -2 * singleIonTheta lam * Real.tan t₁ -
        (-Real.pi * Real.tan t₀ +
          (2 * Real.pi * Real.tan t₀ + Real.pi ^ 2 * r * (Real.cos t₀)⁻¹ ^ 2) / lam -
          (4 * Real.pi * Real.tan t₀ + 4 * Real.pi ^ 2 * r * (Real.cos t₀)⁻¹ ^ 2 +
            Real.pi ^ 3 * r ^ 2 * (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀) / lam ^ 2) = _
    rw [hθ_eq, ht_diff]
    dsimp only [δ₀]
    ring
  obtain ⟨hr0, _⟩ := hr
  obtain ⟨htan0, htanb⟩ := tan_nonneg_le_of_mem_Icc hb1 ht₀
  have hcos_le := cos_inv_sq_le_of_mem_Icc hb1 ht₀
  have h_pt : |(-Real.pi + 2 * δ) * (Real.tan t₁ -
      (Real.tan t₀ + (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) +
        (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀) ^ 2))| ≤ K_t / lam ^ 3 := by
    have hcoeff : |-Real.pi + 2 * δ| ≤ Real.pi := by
      rw [← hθ_eq, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hθ.1]
      linarith [hθ.2]
    have hdiff_le : |t₁ - t₀| ≤ C₁ / lam := by
      rw [ht_diff, abs_mul, abs_neg, abs_of_nonneg hr0]
      calc
        |δ| * r ≤ (C₁ / lam) * 1 := mul_le_mul hδ1 hr1 hr0 (by positivity)
        _ = C₁ / lam := mul_one _
    have htay := hTay t₀ ht₀ t₁ ht₁
    rw [abs_mul]
    calc
      |-Real.pi + 2 * δ| * |Real.tan t₁ - _|
          ≤ Real.pi * (B₂ * |t₁ - t₀| ^ 3 / 6) :=
            mul_le_mul hcoeff htay (abs_nonneg _) Real.pi_pos.le
      _ ≤ Real.pi * (B₂ * (C₁ / lam) ^ 3 / 6) := by gcongr
      _ = K_t / lam ^ 3 := by dsimp only [K_t]; ring
  have h_p1 : |2 * (δ - δ₀) * Real.tan t₀| ≤ K_1 / lam ^ 3 := by
    rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg htan0]
    calc
      2 * |δ - δ₀| * Real.tan t₀ ≤ 2 * (C₃ / lam ^ 3) * Real.tan b := by gcongr
      _ = K_1 / lam ^ 3 := by dsimp only [K_1]; ring
  have h_p2 : |(Real.pi * (δ - δ₀) - 2 * (δ ^ 2 - (Real.pi / lam) ^ 2)) *
      r * (Real.cos t₀)⁻¹ ^ 2| ≤ K_2 / lam ^ 3 := by
    have hc2 : |Real.pi * (δ - δ₀) - 2 * (δ ^ 2 - (Real.pi / lam) ^ 2)| ≤
        (Real.pi * C₃ + 2 * C₂) / lam ^ 3 := by
      calc
        |Real.pi * (δ - δ₀) - 2 * (δ ^ 2 - (Real.pi / lam) ^ 2)|
            ≤ |Real.pi * (δ - δ₀)| + |2 * (δ ^ 2 - (Real.pi / lam) ^ 2)| := abs_sub _ _
        _ = Real.pi * |δ - δ₀| + 2 * |δ ^ 2 - (Real.pi / lam) ^ 2| := by
            rw [abs_mul, abs_of_pos Real.pi_pos, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        _ ≤ Real.pi * (C₃ / lam ^ 3) + 2 * (C₂ / lam ^ 3) := by gcongr
        _ = (Real.pi * C₃ + 2 * C₂) / lam ^ 3 := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹))]
    calc
      _ ≤ ((Real.pi * C₃ + 2 * C₂) / lam ^ 3) * 1 * (Real.cos b)⁻¹ ^ 2 := by gcongr
      _ = K_2 / lam ^ 3 := by dsimp only [K_2]; ring
  have h_p3 : |(-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2) + 2 * δ ^ 3) * r ^ 2 *
      (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀| ≤ K_3 / lam ^ 3 := by
    have hc3 : |-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2) + 2 * δ ^ 3| ≤
        (Real.pi * C₂ + 2 * C₁ ^ 3) / lam ^ 3 := by
      calc
        |-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2) + 2 * δ ^ 3|
            ≤ |-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2)| + |2 * δ ^ 3| := abs_add_le _ _
        _ = Real.pi * |δ ^ 2 - (Real.pi / lam) ^ 2| + 2 * |δ| ^ 3 := by
            rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_mul,
              show |(2 : ℝ)| = 2 by norm_num, abs_pow]
        _ ≤ Real.pi * (C₂ / lam ^ 3) + 2 * (C₁ / lam) ^ 3 := by gcongr
        _ = (Real.pi * C₂ + 2 * C₁ ^ 3) / lam ^ 3 := by ring
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
      abs_of_nonneg (sq_nonneg ((Real.cos t₀)⁻¹)), abs_of_nonneg htan0]
    calc
      _ ≤ ((Real.pi * C₂ + 2 * C₁ ^ 3) / lam ^ 3) * 1 * (Real.cos b)⁻¹ ^ 2 * Real.tan b := by
          gcongr
      _ = K_3 / lam ^ 3 := by dsimp only [K_3]; ring
  rw [hid]
  set E₀ := (-Real.pi + 2 * δ) * (Real.tan t₁ -
    (Real.tan t₀ + (Real.cos t₀)⁻¹ ^ 2 * (t₁ - t₀) +
      (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀ * (t₁ - t₀) ^ 2))
  set E₁ := 2 * (δ - δ₀) * Real.tan t₀
  set E₂ := (Real.pi * (δ - δ₀) - 2 * (δ ^ 2 - (Real.pi / lam) ^ 2)) * r * (Real.cos t₀)⁻¹ ^ 2
  set E₃ := (-Real.pi * (δ ^ 2 - (Real.pi / lam) ^ 2) + 2 * δ ^ 3) * r ^ 2 *
    (Real.cos t₀)⁻¹ ^ 2 * Real.tan t₀
  calc
    |E₀ + E₁ + E₂ + E₃|
        ≤ |E₀ + E₁ + E₂| + |E₃| := abs_add_le _ _
    _ ≤ |E₀ + E₁| + |E₂| + |E₃| := by linarith [abs_add_le (E₀ + E₁) E₂]
    _ ≤ |E₀| + |E₁| + |E₂| + |E₃| := by linarith [abs_add_le E₀ E₁]
    _ ≤ K_t / lam ^ 3 + K_1 / lam ^ 3 + K_2 / lam ^ 3 + K_3 / lam ^ 3 :=
        add_le_add (add_le_add (add_le_add h_pt h_p1) h_p2) h_p3
    _ = (K_t + K_1 + K_2 + K_3) / lam ^ 3 := by ring

/-- Uniform pointwise `O(1 / λ ^ 3)` error bound for
`derivWithin (u lam) (Icc 0 1) - derivWithin (farFieldApprox lam) (Icc 0 1)` on any compact subset
`K ⊆ [0, 1)`. -/
theorem farField_deriv_uniform_bound {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    ∃ C ≥ 0, ∀ᶠ lam in atTop, ∀ r ∈ K,
      |derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r| ≤
        C / lam ^ 3 := by
  obtain ⟨M, hM, hKM⟩ := exists_mem_Ico_subset_Icc_of_isCompact hK hsub
  obtain ⟨C, hC, hbd⟩ := farField_deriv_uniform_bound_Icc hM hu
  exact ⟨C, hC, hbd.mono fun lam h r hr ↦ h r (hKM hr)⟩

/-- Uniform `O(1 / λ ^ 3)` supremum derivative error bound `(2.03)` on any compact subset
`K ⊆ [0, 1)`. -/
theorem farField_deriv_uniform_isBigO {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ sSup ((fun r ↦
      |derivWithin (u lam) (Icc 0 1) r -
        derivWithin (farFieldApprox lam) (Icc 0 1) r|) '' K)) =O[atTop]
      fun lam ↦ 1 / lam ^ 3 := by
  obtain ⟨C, hC, hbd⟩ := farField_deriv_uniform_bound hK hsub hu
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
  have hnn : 0 ≤ sSup ((fun r ↦
      |derivWithin (u lam) (Icc 0 1) r -
        derivWithin (farFieldApprox lam) (Icc 0 1) r|) '' K) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  have hle : sSup ((fun r ↦
      |derivWithin (u lam) (Icc 0 1) r -
        derivWithin (farFieldApprox lam) (Icc 0 1) r|) '' K) ≤ C / lam ^ 3 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨r, hr, rfl⟩
    exact hlam_bd r hr
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), mul_one_div]
  exact hle

/-- Uniform `O(1 / λ ^ 3)` bound in the `C¹(K)` norm `(1.15)` for `u_λ - farFieldApprox λ` on any
compact subset `K ⊆ [0, 1)`. -/
theorem farField_c1Norm_isBigO {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    (fun lam ↦ domainC1Norm K (fun r ↦ u lam r - farFieldApprox lam r)) =O[atTop]
      fun lam ↦ 1 / lam ^ 3 := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := farField_val_uniform_bound hK hsub hu
  obtain ⟨C₂, hC₂, hbd₂⟩ := farField_deriv_uniform_bound hK hsub hu
  refine isBigO_iff.mpr ⟨C₁ + C₂, ?_⟩
  filter_upwards [hu, hbd₁, hbd₂, eventually_gt_atTop (0 : ℝ)] with lam hsol hv1 hv2 hlam
  have hdiff_c1 : ContDiffOn ℝ 1 (fun r ↦ u lam r - farFieldApprox lam r) (Ico 0 1) :=
    ((hsol.contDiffOn.mono Ico_subset_Icc_self).sub
      (farFieldApprox_contDiffOn lam)).of_le one_le_two
  have hbdd := bddAbove_c1Values_of_contDiffOn_Ico hK hsub hdiff_c1
  have hc_nn : 0 ≤ (C₁ + C₂) / lam ^ 3 := by positivity
  have hle : domainC1Norm K (fun r ↦ u lam r - farFieldApprox lam r) ≤ (C₁ + C₂) / lam ^ 3 := by
    rw [domainC1Norm_le_iff hc_nn hbdd]
    intro r hr
    have hr_Ico : r ∈ Ico (0 : ℝ) 1 := hsub hr
    have hr_Icc : r ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hr_Ico
    have hd_u : HasDerivWithinAt (u lam) (derivWithin (u lam) (Icc 0 1) r) (Icc 0 1) r :=
      hsol.hasDerivWithinAt hr_Icc
    have hd_f : HasDerivWithinAt (farFieldApprox lam)
        (derivWithin (farFieldApprox lam) (Icc 0 1) r) (Icc 0 1) r := by
      have ha := farFieldApprox_hasDerivAt lam ⟨by linarith [hr_Ico.1], hr_Ico.2⟩
      have hdw : derivWithin (farFieldApprox lam) (Icc 0 1) r =
          -Real.pi * Real.tan (Real.pi / 2 * r) +
            (2 * Real.pi * Real.tan (Real.pi / 2 * r) +
              Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2) / lam -
            (4 * Real.pi * Real.tan (Real.pi / 2 * r) +
              4 * Real.pi ^ 2 * r * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 +
              Real.pi ^ 3 * r ^ 2 * (Real.cos (Real.pi / 2 * r))⁻¹ ^ 2 *
                Real.tan (Real.pi / 2 * r)) / lam ^ 2 :=
        farFieldApprox_derivWithin_Icc lam hr_Ico
      rw [hdw]
      exact ha.hasDerivWithinAt
    have hd_sub : derivWithin (fun x ↦ u lam x - farFieldApprox lam x) (Icc 0 1) r =
        derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r :=
      (hd_u.sub hd_f).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr_Icc)
    rw [hd_sub]
    calc
      |u lam r - farFieldApprox lam r| +
          |derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r|
          ≤ C₁ / lam ^ 3 + C₂ / lam ^ 3 := add_le_add (hv1 r hr) (hv2 r hr)
      _ = (C₁ + C₂) / lam ^ 3 := by ring
  rw [Real.norm_of_nonneg (domainC1Norm_nonneg _ _), Real.norm_of_nonneg (by positivity),
    mul_one_div]
  exact hle

/-! ### `C¹(K)` convergence `(2.02)`, `(1.16)` and pointwise limits `(2.04)` -/

/-- `C¹(K)` far-field expansion `(2.02)`: for every compact subset `K ⊆ [0, 1)`,
`λ ^ 2 * ‖u_λ - farFieldApprox λ‖_{C¹(K)} → 0` as `λ → ∞`. -/
theorem farField_c1Norm_tendsto_zero {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto (fun lam ↦ lam ^ 2 * domainC1Norm K (fun r ↦ u lam r - farFieldApprox lam r))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := eventually_abs_le_inv_pow (farField_c1Norm_isBigO hK hsub hu)
  have h0 : Tendsto (fun lam : ℝ ↦ C / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h0
  · exact Eventually.of_forall fun lam ↦ mul_nonneg (sq_nonneg lam) (domainC1Norm_nonneg _ _)
  · filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hle hlam
    rw [abs_of_nonneg (domainC1Norm_nonneg _ _)] at hle
    calc
      lam ^ 2 * domainC1Norm K (fun r ↦ u lam r - farFieldApprox lam r)
          ≤ lam ^ 2 * (C / lam ^ 3) := mul_le_mul_of_nonneg_left hle (sq_nonneg lam)
      _ = C / lam := by
          have hne : lam ≠ 0 := hlam.ne'
          field_simp [hne]

/-- Weighted supremum convergence `(1.16)`: for every compact subset `K ⊆ [0, 1)`,
`sup_{r ∈ K} |λ ^ 2 * (u_λ(r) - farFieldApprox λ r)| → 0` as `λ → ∞`. -/
theorem farField_sup_tilde_tendsto_zero {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ico 0 1)
    {u : ℝ → ℝ → ℝ} (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) :
    Tendsto
      (fun lam ↦ sSup ((fun r ↦ |lam ^ 2 * (u lam r - farFieldApprox lam r)|) '' K))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := farField_val_uniform_bound hK hsub hu
  have h0 : Tendsto (fun lam : ℝ ↦ C / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h0
  · exact Eventually.of_forall fun lam ↦
      Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
  · filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with lam hlam_bd hlam
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg (sq_nonneg lam)]
    calc
      lam ^ 2 * |u lam r - farFieldApprox lam r|
          ≤ lam ^ 2 * (C / lam ^ 3) := mul_le_mul_of_nonneg_left (hlam_bd r hr) (sq_nonneg lam)
      _ = C / lam := by
          have hne : lam ≠ 0 := hlam.ne'
          field_simp [hne]

/-- Pointwise convergence `(2.04)`: for every `r ∈ [0, 1)`, `u_λ(r) → limitOuterSol r` and
`derivWithin (u_λ) [0, 1] r → -π tan (π r / 2)` as `λ → ∞`. -/
theorem farField_pointwise_tendsto {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun lam ↦ u lam r) atTop (𝓝 (limitOuterSol r)) ∧
      Tendsto (fun lam ↦ derivWithin (u lam) (Icc 0 1) r) atTop
        (𝓝 (-Real.pi * Real.tan (Real.pi / 2 * r))) := by
  have hsub : ({r} : Set ℝ) ⊆ Ico 0 1 := singleton_subset_iff.mpr hr
  obtain ⟨C₁, hC₁, hv1⟩ := farField_val_uniform_bound isCompact_singleton hsub hu
  obtain ⟨C₂, hC₂, hv2⟩ := farField_deriv_uniform_bound isCompact_singleton hsub hu
  have hdiff_val : Tendsto (fun lam ↦ u lam r - farFieldApprox lam r) atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ C₁ / lam ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hv1] with lam hle
    rw [Real.norm_eq_abs]
    exact hle r (mem_singleton r)
  have hdiff_deriv : Tendsto
      (fun lam ↦ derivWithin (u lam) (Icc 0 1) r - derivWithin (farFieldApprox lam) (Icc 0 1) r)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ C₂ / lam ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hv2] with lam hle
    rw [Real.norm_eq_abs]
    exact hle r (mem_singleton r)
  refine ⟨?_, ?_⟩
  · simpa using hdiff_val.add (tendsto_farFieldApprox_atTop r)
  · simpa using hdiff_deriv.add (tendsto_derivWithin_farFieldApprox_atTop hr)

/-- Pointwise interior derivative convergence `(2.04)`: for every `r ∈ (0, 1)`,
`deriv (u_λ) r → -π tan (π r / 2)` as `λ → ∞`. -/
theorem farField_deriv_pointwise_tendsto {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun lam ↦ deriv (u lam) r) atTop (𝓝 (-Real.pi * Real.tan (Real.pi / 2 * r))) := by
  have h_eq : (fun lam ↦ derivWithin (u lam) (Icc 0 1) r) = fun lam ↦ deriv (u lam) r := by
    ext lam
    exact derivWithin_Icc_eq_deriv hr
  rw [← h_eq]
  exact (farField_pointwise_tendsto hu (Ioo_subset_Ico_self hr)).2

end Papers.arxiv_2105_06626
