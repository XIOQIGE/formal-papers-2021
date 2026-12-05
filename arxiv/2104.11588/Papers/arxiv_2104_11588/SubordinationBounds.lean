module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović and Nikola Tuneski,
   "Coefficients of the inverse of functions for the subclass of the class U(\lambda)",
   arXiv:2104.11588 (arXiv:2104.11588v1, 2021-04-22), https://arxiv.org/abs/2104.11588.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import Papers.arxiv_2104_11588.Defs
public import Papers.arxiv_2104_11588.InverseCoeffs

import PaperLib.Analysis.Complex.BoundarySchwarz.HigherOrder
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Differential Reformulation, Univalence, and Subordination Bounds for $\mathcal{U}(\lambda)$

Establishes (under standard Lean axioms) the differential reformulation of `IsUClass`, the
second-order Schwarz lemma bound, univalence of $\mathcal{U}(\lambda)$ for $0 < \lambda \le 1$, the
quarter-disc inverse power series, Carlson's inequalities for the subordinated subclass, and
explicit fourth-order inverse Taylor coefficient identities, following M. Obradović and N. Tuneski
(`main.tex`, `arXiv:2104.11588`, `arXiv:2104.11588v1`,
`2021-04-22`).

## Main declarations

- `Papers.arxiv_2104_11588.IsUClass.differentiableOn_inv_dslope`,
  `Papers.arxiv_2104_11588.IsUClass.inv_dslope_sub_mul_deriv_eq`,
  `Papers.arxiv_2104_11588.isUClass_iff_inv_dslope_sub_mul_deriv_lt`,
  `Papers.arxiv_2104_11588.IsUClass.norm_inv_dslope_sub_mul_deriv_sub_one_le`: differential
  reformulation $z / f(z) - z (z / f(z))' - 1$ and second-order Schwarz estimate bounded by
  $\lambda |z|^2$.
- `Papers.arxiv_2104_11588.IsUClass.isSchlicht`,
  `Papers.arxiv_2104_11588.IsUClass.hasSum_invFunOn_ball_one_fourth`: univalence of
  $\mathcal{U}(\lambda)$ for $\lambda \le 1$ and convergent inverse Taylor series on
  `Metric.ball (0 : ℂ) (1 / 4)`.
- `Papers.arxiv_2104_11588.uClass_subord_carlson_bounds`: Carlson-type coefficient inequalities
  for subordinated functions in $\mathcal{U}(\lambda)$.
- `Papers.arxiv_2104_11588.invTaylorCoeff_of_dslope_eq_inv_one_sub_mul`,
  `Papers.arxiv_2104_11588.invTaylorCoeff_four_decomp_of_dslope_eq`: explicit inverse Taylor
  coefficients $A_2, A_3, A_4$ and the grouped $A_4$ decomposition under Schwarz parameterization.

## Source correspondence

In `main.tex` (`arXiv:2104.11588v1`, `2021-04-22`):

- Line 70 (univalence of $\mathcal{U}(\lambda)$ for $0 < \lambda \le 1$):
  `IsUClass.isSchlicht`.
- Lines 100–104 (differential reformulation and $\lambda |z|^2$ bound):
  `IsUClass.differentiableOn_inv_dslope`, `IsUClass.inv_dslope_sub_mul_deriv_eq`,
  `isUClass_iff_inv_dslope_sub_mul_deriv_lt`,
  `IsUClass.norm_inv_dslope_sub_mul_deriv_sub_one_le`.
- Lines 105–112 (``, Carlson bounds): `uClass_subord_carlson_bounds`.
- Lines 114–122 (``, quarter-disc inverse expansion):
  `IsUClass.hasSum_invFunOn_ball_one_fourth`.
- Lines 169–178 & line 191 (`` and `A_4` grouping):
  `invTaylorCoeff_of_dslope_eq_inv_one_sub_mul`, `invTaylorCoeff_four_decomp_of_dslope_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11588

open Complex Filter Metric Set Topology

/-! ### Differential reformulation and second-order Schwarz bound -/

section DifferentialReformulation

private lemma inv_dslope_sub_mul_deriv_eq_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hfA : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z =
      (dslope f 0 z)⁻¹ ^ 2 * deriv f z := by
  let g : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hfA.differentiableOn_dslope.inv hne
  have hev : (fun w ↦ f w * g w) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [hfA.eq_mul_dslope w, mul_assoc, mul_inv_cancel₀ (hne w hw), mul_one, id_eq]
  have hf_d : HasDerivAt f (deriv f z) z :=
    (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg_d : HasDerivAt g (deriv g z) z :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hfg_deriv : deriv f z * g z + f z * deriv g z = 1 := by
    have h1 := (hf_d.fun_mul hg_d).deriv.symm
    rwa [hev.deriv_eq, deriv_id z] at h1
  have hfz : f z * g z = z := by
    rw [hfA.eq_mul_dslope z, mul_assoc, mul_inv_cancel₀ (hne z hz), mul_one]
  change g z - z * deriv g z = g z ^ 2 * deriv f z
  linear_combination -g z * hfg_deriv + deriv g z * hfz

/-- For `IsUClass lam f`, the reciprocal difference quotient `z ↦ (dslope f 0 z)⁻¹` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUClass.differentiableOn_inv_dslope {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) :
    DifferentiableOn ℂ (fun z ↦ (dslope f 0 z)⁻¹) (Metric.ball 0 1) :=
  hf.isNormalizedAnalytic.differentiableOn_dslope.inv fun _ hz ↦ hf.dslope_ne_zero hz

/-- Differential identity on `Metric.ball (0 : ℂ) 1` for `IsUClass lam f`:
`(dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z = (dslope f 0 z)⁻¹ ^ 2 * deriv f z`. -/
theorem IsUClass.inv_dslope_sub_mul_deriv_eq {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z =
      (dslope f 0 z)⁻¹ ^ 2 * deriv f z :=
  inv_dslope_sub_mul_deriv_eq_of_isNormalizedAnalytic hf.isNormalizedAnalytic
    (fun _ hw ↦ hf.dslope_ne_zero hw) hz

/-- Differential characterization of `IsUClass lam`: `IsUClass lam f` holds if and only if
`IsNormalizedAnalytic f`, `dslope f 0 z ≠ 0` on `Metric.ball (0 : ℂ) 1`, and
`‖(dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z - 1‖ < lam` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem isUClass_iff_inv_dslope_sub_mul_deriv_lt {lam : ℝ} {f : ℂ → ℂ} :
    IsUClass lam f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖(dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z - 1‖ < lam := by
  rw [isUClass_iff]
  constructor
  · rintro ⟨hfA, hne, hlt⟩
    refine ⟨hfA, hne, fun z hz ↦ ?_⟩
    rw [inv_dslope_sub_mul_deriv_eq_of_isNormalizedAnalytic hfA hne hz]
    exact hlt z hz
  · rintro ⟨hfA, hne, hlt⟩
    refine ⟨hfA, hne, fun z hz ↦ ?_⟩
    rw [← inv_dslope_sub_mul_deriv_eq_of_isNormalizedAnalytic hfA hne hz]
    exact hlt z hz

private lemma isUClass_scaled_quotient_props {lam : ℝ} {f : ℂ → ℂ} (hf : IsUClass lam f) :
    let q : ℂ → ℂ := fun w ↦
      (lam : ℂ)⁻¹ * ((dslope f 0 w)⁻¹ - w * deriv (fun u ↦ (dslope f 0 u)⁻¹) w - 1)
    DifferentiableOn ℂ q (Metric.ball 0 1) ∧
      Set.MapsTo q (Metric.ball 0 1) (Metric.ball 0 1) ∧
      ∀ j < 2, taylorCoeffZero q j = 0 := by
  intro q
  let g : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  let h : ℂ → ℂ := fun w ↦ g w - w * deriv g w - 1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_inv_dslope
  have hdg_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) := hg_diff.deriv isOpen_ball
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (hg_diff.sub (differentiableOn_id.mul hdg_diff)).sub (differentiableOn_const 1)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const _).mul hh_diff
  have hlam0 : 0 < lam := hf.pos
  have hq_maps : Set.MapsTo q (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hhw : ‖h w‖ < lam := by
      dsimp only [h, g]
      rw [hf.inv_dslope_sub_mul_deriv_eq hw]
      exact hf.norm_inv_dslope_sq_mul_deriv_sub_one_lt hw
    change ‖(lam : ℂ)⁻¹ * h w‖ < 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    calc lam⁻¹ * ‖h w‖ < lam⁻¹ * lam := mul_lt_mul_of_pos_left hhw (inv_pos.mpr hlam0)
      _ = 1 := inv_mul_cancel₀ hlam0.ne'
  have hh0 : h 0 = 0 := by
    dsimp only [h, g]
    rw [hf.isNormalizedAnalytic.dslope_zero, inv_one, zero_mul, sub_zero, sub_self]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdh0 : deriv h 0 = 0 := by
    have hg0 : HasDerivAt g (deriv g 0) 0 :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hdg0 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
      (hdg_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hh_d : HasDerivAt h (deriv g 0 - (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 :=
      (hg0.sub ((hasDerivAt_id' (0 : ℂ)).fun_mul hdg0)).sub_const 1
    simpa using hh_d.deriv
  have hq_van : ∀ j < 2, taylorCoeffZero q j = 0 := by
    intro j hj
    rcases j with _ | _ | j
    · change taylorCoeffZero (fun w ↦ (lam : ℂ)⁻¹ * h w) 0 = 0
      rw [taylorCoeffZero_zero, hh0, mul_zero]
    · change taylorCoeffZero (fun w ↦ (lam : ℂ)⁻¹ * h w) 1 = 0
      have hh_at : HasDerivAt h (deriv h 0) 0 :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
      rw [taylorCoeffZero_one, (hh_at.const_mul (lam : ℂ)⁻¹).deriv, hdh0, mul_zero]
    · omega
  exact ⟨hq_diff, hq_maps, hq_van⟩

/-- Second-order Schwarz bound for `IsUClass lam f`: for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖(dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z - 1‖ ≤ lam * ‖z‖ ^ 2`. -/
theorem IsUClass.norm_inv_dslope_sub_mul_deriv_sub_one_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsUClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z - 1‖ ≤ lam * ‖z‖ ^ 2 := by
  let q : ℂ → ℂ := fun w ↦
    (lam : ℂ)⁻¹ * ((dslope f 0 w)⁻¹ - w * deriv (fun u ↦ (dslope f 0 u)⁻¹) w - 1)
  obtain ⟨hq_diff, hq_maps, hq_van⟩ := isUClass_scaled_quotient_props hf
  obtain ⟨hfac, _⟩ := PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero 2 hq_diff hq_van
  have hquo := mem_closedBall_zero_iff.mp
    (PaperLib.Complex.mapsTo_originQuotient_closedBall 2 hq_diff hq_maps hq_van hz)
  have hq_le : ‖q z‖ ≤ ‖z‖ ^ 2 := by
    have hqz : q z = z ^ 2 * PaperLib.Complex.originQuotient 2 q z := hfac z
    rw [hqz, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) hquo
  have hlam0 : 0 < lam := hf.pos
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0.ne'
  have hmul : (dslope f 0 z)⁻¹ - z * deriv (fun w ↦ (dslope f 0 w)⁻¹) z - 1 =
      (lam : ℂ) * q z := by
    dsimp only [q]
    rw [← mul_assoc, mul_inv_cancel₀ hlamc, one_mul]
  rw [hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
  exact mul_le_mul_of_nonneg_left hq_le hlam0.le

end DifferentialReformulation

/-! ### Univalence of $\mathcal{U}(\lambda)$ and quarter-disc inverse series -/

section UnivalenceAndQuarterDisc

/-- **Univalence of $\mathcal{U}(\lambda)$ (`0 < lam ≤ 1`).** Every function in `IsUClass lam`
with `lam ≤ 1` is injective on `Metric.ball (0 : ℂ) 1` and hence belongs to `Complex.IsSchlicht`. -/
theorem IsUClass.isSchlicht {lam : ℝ} (hlam1 : lam ≤ 1) {f : ℂ → ℂ} (hf : IsUClass lam f) :
    IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf.isNormalizedAnalytic, ?_⟩
  let g : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  let ψ : ℂ → ℂ := dslope g 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_inv_dslope
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [hf.isNormalizedAnalytic.dslope_zero, inv_one]
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff
  have hg_eq : ∀ w : ℂ, g w = 1 + w * ψ w := fun w ↦ by
    have h1 := sub_smul_dslope g 0 w
    rw [sub_zero, smul_eq_mul, hg0] at h1
    linear_combination -h1
  have hderiv_ψ_le_nz : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → ‖deriv ψ w‖ ≤ 1 := by
    intro w hw hw0
    have hψ_d : HasDerivAt ψ (deriv ψ w) w :=
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hg_d : HasDerivAt g (ψ w + w * deriv ψ w) w := by
      rw [show g = fun u ↦ 1 + u * ψ u from funext hg_eq]
      have hd := ((hasDerivAt_id' w).fun_mul hψ_d).const_add (1 : ℂ)
      simpa using hd
    have hbound := hf.norm_inv_dslope_sub_mul_deriv_sub_one_le hw
    have hid : g w - w * deriv g w - 1 = -(w ^ 2 * deriv ψ w) := by
      rw [hg_eq w, hg_d.deriv]
      ring
    change ‖g w - w * deriv g w - 1‖ ≤ lam * ‖w‖ ^ 2 at hbound
    rw [hid, norm_neg, norm_mul, norm_pow] at hbound
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hlam_le : ‖deriv ψ w‖ ≤ lam := by
      nlinarith
    exact hlam_le.trans hlam1
  have hderiv_ψ_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖deriv ψ w‖ ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      have hcont : ContinuousAt (fun u ↦ ‖deriv ψ u‖) 0 :=
        ((hψ_diff.deriv isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).norm
      have hseq : Tendsto (fun n : ℕ ↦ Complex.ofReal ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
      refine le_of_tendsto (hcont.tendsto.comp hseq) (Eventually.of_forall fun n ↦ ?_)
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hmem : Complex.ofReal ((n : ℝ) + 2)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_lt_one_iff₀]
        exact Or.inr (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have hne : Complex.ofReal ((n : ℝ) + 2)⁻¹ ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
      exact hderiv_ψ_le_nz _ hmem hne
    · exact hderiv_ψ_le_nz w hw hw0
  have hψ_lip : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ z₂ ∈ Metric.ball (0 : ℂ) 1,
      ‖ψ z₁ - ψ z₂‖ ≤ ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hmv := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := ψ)
      (fun u hu ↦ hψ_diff.differentiableAt (isOpen_ball.mem_nhds hu))
      hderiv_ψ_le hz₂ hz₁
    simpa [one_mul] using hmv
  intro z₁ hz₁ z₂ hz₂ heq
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0
    by_contra hz₂0
    have hfz₂ : f z₂ = 0 := heq.symm.trans hf.isNormalizedAnalytic.map_zero
    exact hf.ne_zero hz₂ (Ne.symm hz₂0) hfz₂
  · by_cases hz₂0 : z₂ = 0
    · subst hz₂0
      have hfz₁ : f z₁ = 0 := heq.trans hf.isNormalizedAnalytic.map_zero
      exact (hf.ne_zero hz₁ hz₁0 hfz₁).elim
    · have hinv_eq : (f z₁)⁻¹ = (f z₂)⁻¹ := congrArg Inv.inv heq
      have hinv_id : ∀ z : ℂ, z ≠ 0 → (f z)⁻¹ = z⁻¹ + ψ z := fun z hz0 ↦ by
        rw [hf.isNormalizedAnalytic.eq_mul_dslope z, mul_inv, mul_comm,
          show (dslope f 0 z)⁻¹ = g z from rfl, hg_eq z]
        field_simp [hz0]
      rw [hinv_id z₁ hz₁0, hinv_id z₂ hz₂0] at hinv_eq
      have hdiff_inv : z₁⁻¹ - z₂⁻¹ = ψ z₂ - ψ z₁ := by linear_combination hinv_eq
      have hdiv_eq : z₁⁻¹ - z₂⁻¹ = (z₂ - z₁) / (z₁ * z₂) := by
        field_simp [hz₁0, hz₂0]
      have hnorm_eq : ‖z₂ - z₁‖ / (‖z₁‖ * ‖z₂‖) = ‖ψ z₂ - ψ z₁‖ := by
        rw [← norm_mul, ← norm_div, ← hdiv_eq, hdiff_inv]
      have hle : ‖z₂ - z₁‖ / (‖z₁‖ * ‖z₂‖) ≤ ‖z₂ - z₁‖ := by
        rw [hnorm_eq]
        exact hψ_lip z₂ hz₂ z₁ hz₁
      by_contra hne
      have hsub_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hmul_pos : 0 < ‖z₁‖ * ‖z₂‖ :=
        mul_pos (norm_pos_iff.mpr hz₁0) (norm_pos_iff.mpr hz₂0)
      have hprod_lt : ‖z₁‖ * ‖z₂‖ < 1 := by
        have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
        have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
        nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      rw [div_le_iff₀ hmul_pos] at hle
      nlinarith

/-- For `IsUClass lam f` with `lam ≤ 1`, the global inverse `Function.invFunOn f (Metric.ball 0 1)`
is complex differentiable on `Metric.ball (0 : ℂ) (1 / 4)` and equals the convergent power series
`∑' n, invTaylorCoeff f n * w ^ n` there. -/
theorem IsUClass.hasSum_invFunOn_ball_one_fourth {lam : ℝ} (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsUClass lam f) :
    DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
        HasSum (fun n : ℕ ↦ invTaylorCoeff f n * w ^ n)
          (Function.invFunOn f (Metric.ball 0 1) w) := by
  have hsch := hf.isSchlicht hlam1
  obtain ⟨hdiff, hsum⟩ := hasSum_invFunOn_ball_one_fourth_of_isSchlicht hsch
  refine ⟨hdiff, fun w hw ↦ (hsum w hw).congr_fun fun n ↦ ?_⟩
  rw [invTaylorCoeff_eq_taylorCoeffZero_invFunOn hsch n]

end UnivalenceAndQuarterDisc

/-! ### Carlson inequalities and inverse Taylor coefficient identities -/

section CarlsonAndInverseCoeffs

private lemma coeff_taylorSeries_eq_taylorCoeffZero' {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (n : ℕ) : PowerSeries.coeff n (TauCeti.taylorSeries f 0) = taylorCoeffZero f n := by
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    taylorCoeffZero_def]

private lemma taylorCoeffZero_deriv_eq {G : ℂ → ℂ} (k : ℕ) :
    taylorCoeffZero (deriv G) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero G (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]

private lemma taylorSeries_const_mul' (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    TauCeti.taylorSeries (fun w ↦ c * f w) 0 = PowerSeries.C c * TauCeti.taylorSeries f 0 := by
  change TauCeti.taylorSeries ((fun _ : ℂ ↦ c) * f) 0 = _
  rw [TauCeti.taylorSeries_mul analyticAt_const hf, TauCeti.taylorSeries_const]

private lemma taylorSeries_sub' {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    TauCeti.taylorSeries (f - g) 0 = TauCeti.taylorSeries f 0 - TauCeti.taylorSeries g 0 := by
  have hneg : TauCeti.taylorSeries (-g) 0 = -TauCeti.taylorSeries g 0 := by
    rw [show -g = fun w ↦ (-1 : ℂ) * g w from funext fun _ ↦ by simp,
      taylorSeries_const_mul' (-1) hg, map_neg, map_one, neg_mul, one_mul]
  rw [sub_eq_add_neg, TauCeti.taylorSeries_add hf hg.neg, hneg, sub_eq_add_neg]

/-- **Carlson-type coefficient inequalities** for a function `f ∈ IsUClass lam` (`lam ≤ 1`) whose
normalized quotient `dslope f 0` has Schwarz representation
`((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem uClass_subord_carlson_bounds {lam : ℝ} (hlam1 : lam ≤ 1) {f ω : ℂ → ℂ}
    (hf : IsUClass lam f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    ‖(1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2‖ ≤ lam ∧
      ‖2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂‖ ≤
        lam - ‖(1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2‖ ^ 2 / lam := by
  intro c₁ c₂ c₃
  let g : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹
  let h : ℂ → ℂ := fun w ↦ g w - w * deriv g w - 1
  let q : ℂ → ℂ := fun w ↦ (lam : ℂ)⁻¹ * h w
  let φ : ℂ → ℂ := PaperLib.Complex.originQuotient 2 q
  obtain ⟨hq_diff, hq_maps, hq_van⟩ := isUClass_scaled_quotient_props hf
  obtain ⟨hfac, heval⟩ := PaperLib.Complex.eq_pow_mul_originQuotient_and_eval_zero 2 hq_diff hq_van
  change φ 0 = taylorCoeffZero q 2 at heval
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    PaperLib.Complex.differentiableOn_originQuotient 2 hq_diff
  have hφ_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦
    mem_closedBall_zero_iff.mp
      (PaperLib.Complex.mapsTo_originQuotient_closedBall 2 hq_diff hq_maps hq_van hz)
  obtain ⟨hφ0_le, hdφ0_le⟩ := norm_deriv_zero_le_one_sub_norm_sq_of_norm_le_one hφ_diff hφ_le
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hφ_an : AnalyticAt ℂ φ 0 := hφ_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hid0 : AnalyticAt ℂ (fun z : ℂ ↦ z - 0) 0 := analyticAt_id.sub analyticAt_const
  have hdφ0_eq : deriv φ 0 = taylorCoeffZero q 3 := by
    have hq_eq : q = (fun z : ℂ ↦ z - 0) ^ 2 * φ := funext fun z ↦ by
      simp only [Pi.mul_apply, Pi.pow_apply, sub_zero]
      exact hfac z
    have hts : TauCeti.taylorSeries q 0 = PowerSeries.X ^ 2 * TauCeti.taylorSeries φ 0 := by
      rw [hq_eq, TauCeti.taylorSeries_mul (hid0.pow 2) hφ_an, TauCeti.taylorSeries_pow hid0 2,
        TauCeti.taylorSeries_sub_const]
    have hcoeff := congrArg (PowerSeries.coeff 3) hts
    rw [coeff_taylorSeries_eq_taylorCoeffZero' hq_an 3, sq, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_taylorSeries_eq_taylorCoeffZero' hφ_an 1, taylorCoeffZero_one] at hcoeff
    exact hcoeff.symm
  have hlam0 : 0 < lam := hf.pos
  have hlam_norm : ‖(lam : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    exact hlam1
  let G : ℂ → ℂ := fun w ↦ 1 - (1 + (lam : ℂ)) * ω w + (lam : ℂ) * ω w ^ 2
  have hgG : Set.EqOn g G (Metric.ball 0 1) := fun w hw ↦ by
    have hωw : ‖ω w‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hw)
    have h1 : 1 - ω w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hωw).ne_zero
    have h2 : 1 - (lam : ℂ) * ω w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hlam_norm).trans_lt hωw)).ne_zero
    have hmul : dslope f 0 w * G w = 1 := by
      rw [heq w hw, show G w = (1 - ω w) * (1 - (lam : ℂ) * ω w) by dsimp only [G]; ring]
      exact inv_mul_cancel₀ (mul_ne_zero h1 h2)
    exact inv_eq_of_mul_eq_one_right hmul
  have hh_ev : h =ᶠ[𝓝 (0 : ℂ)] fun w ↦ G w - w * deriv G w - 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw
    have hdw : deriv g w = deriv G w :=
      (hgG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    dsimp only [h]
    rw [hgG hw, hdw]
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hG_an : AnalyticAt ℂ G 0 :=
    (analyticAt_const.sub (analyticAt_const.mul hω_an)).add
      (analyticAt_const.mul (hω_an.pow 2))
  have hh_an : AnalyticAt ℂ h 0 := by
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_inv_dslope
    have hdg_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 1) := hg_diff.deriv isOpen_ball
    exact ((hg_diff.sub (differentiableOn_id.mul hdg_diff)).sub
      (differentiableOn_const 1)).analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hts_h : ∀ k : ℕ, taylorCoeffZero h (k + 1) =
      -((k : ℕ) : ℂ) * taylorCoeffZero G (k + 1) := by
    intro k
    have hts_eq : TauCeti.taylorSeries h 0 =
        TauCeti.taylorSeries G 0 - PowerSeries.X * TauCeti.taylorSeries (deriv G) 0 -
          PowerSeries.C (1 : ℂ) := by
      have hsub1 : (fun w : ℂ ↦ G w - w * deriv G w - 1) =
          (G - (fun w : ℂ ↦ w - 0) * deriv G) - fun _ ↦ 1 :=
        funext fun w ↦ by simp
      have hmul_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - 0) * deriv G) 0 := hid0.mul hG_an.deriv
      rw [TauCeti.taylorSeries_congr hh_ev, hsub1,
        taylorSeries_sub' (hG_an.sub hmul_an) analyticAt_const,
        taylorSeries_sub' hG_an hmul_an, TauCeti.taylorSeries_const,
        TauCeti.taylorSeries_mul hid0 hG_an.deriv, TauCeti.taylorSeries_sub_const]
    have hcoeff := congrArg (PowerSeries.coeff (k + 1)) hts_eq
    rw [coeff_taylorSeries_eq_taylorCoeffZero' hh_an (k + 1), map_sub, map_sub,
      coeff_taylorSeries_eq_taylorCoeffZero' hG_an (k + 1), PowerSeries.coeff_succ_X_mul,
      coeff_taylorSeries_eq_taylorCoeffZero' hG_an.deriv k, taylorCoeffZero_deriv_eq k,
      PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k), sub_zero] at hcoeff
    rw [hcoeff]
    push_cast
    ring
  have hts_G : TauCeti.taylorSeries G 0 =
      PowerSeries.C (1 : ℂ) - PowerSeries.C (1 + (lam : ℂ)) * TauCeti.taylorSeries ω 0 +
        PowerSeries.C (lam : ℂ) * TauCeti.taylorSeries ω 0 ^ 2 := by
    have hG_eq : G = ((fun _ : ℂ ↦ (1 : ℂ)) - fun w ↦ (1 + (lam : ℂ)) * ω w) +
        fun w ↦ (lam : ℂ) * (ω ^ 2) w :=
      funext fun w ↦ by dsimp [G]
    have h1_an : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
    have h2_an : AnalyticAt ℂ (fun w : ℂ ↦ (1 + (lam : ℂ)) * ω w) 0 :=
      analyticAt_const.mul hω_an
    have h3_an : AnalyticAt ℂ (fun w : ℂ ↦ (lam : ℂ) * (ω ^ 2) w) 0 :=
      analyticAt_const.mul (hω_an.pow 2)
    rw [hG_eq, TauCeti.taylorSeries_add (h1_an.sub h2_an) h3_an,
      taylorSeries_sub' h1_an h2_an, TauCeti.taylorSeries_const,
      taylorSeries_const_mul' (1 + (lam : ℂ)) hω_an,
      taylorSeries_const_mul' (lam : ℂ) (hω_an.pow 2), TauCeti.taylorSeries_pow hω_an 2]
  let W := TauCeti.taylorSeries ω 0
  have hW_coeff : ∀ k : ℕ, PowerSeries.coeff k W = taylorCoeffZero ω k :=
    fun k ↦ coeff_taylorSeries_eq_taylorCoeffZero' hω_an k
  have hW0 : PowerSeries.coeff 0 W = 0 := by rw [hW_coeff 0, taylorCoeffZero_zero, hω.map_zero]
  have hW2_2 : PowerSeries.coeff 2 (W ^ 2) = c₁ ^ 2 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hW0]
    simp [hW_coeff 1, c₁, sq]
  have hW2_3 : PowerSeries.coeff 3 (W ^ 2) = 2 * c₁ * c₂ := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hW0]
    simp [hW_coeff 1, hW_coeff 2, c₁, c₂]
    ring
  have hG2 : taylorCoeffZero G 2 = -(1 + (lam : ℂ)) * c₂ + (lam : ℂ) * c₁ ^ 2 := by
    have hcoeff := congrArg (PowerSeries.coeff 2) hts_G
    rw [coeff_taylorSeries_eq_taylorCoeffZero' hG_an 2, map_add, map_sub,
      PowerSeries.coeff_C, ite_eq_right (by decide), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hcoeff
    change taylorCoeffZero G 2 = 0 - (1 + (lam : ℂ)) * PowerSeries.coeff 2 W +
      (lam : ℂ) * PowerSeries.coeff 2 (W ^ 2) at hcoeff
    rw [hW_coeff 2, hW2_2] at hcoeff
    rw [hcoeff]
    dsimp [c₁, c₂]
    ring
  have hG3 : taylorCoeffZero G 3 = -(1 + (lam : ℂ)) * c₃ + 2 * (lam : ℂ) * c₁ * c₂ := by
    have hcoeff := congrArg (PowerSeries.coeff 3) hts_G
    rw [coeff_taylorSeries_eq_taylorCoeffZero' hG_an 3, map_add, map_sub,
      PowerSeries.coeff_C, ite_eq_right (by decide), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul] at hcoeff
    change taylorCoeffZero G 3 = 0 - (1 + (lam : ℂ)) * PowerSeries.coeff 3 W +
      (lam : ℂ) * PowerSeries.coeff 3 (W ^ 2) at hcoeff
    rw [hW_coeff 3, hW2_3] at hcoeff
    rw [hcoeff]
    dsimp [c₁, c₂, c₃]
    ring
  have hq_scale : ∀ k : ℕ, taylorCoeffZero q k = (lam : ℂ)⁻¹ * taylorCoeffZero h k := by
    intro k
    have hts := congrArg (PowerSeries.coeff k) (taylorSeries_const_mul' (lam : ℂ)⁻¹ hh_an)
    rw [PowerSeries.coeff_C_mul, coeff_taylorSeries_eq_taylorCoeffZero' hh_an k] at hts
    change PowerSeries.coeff k (TauCeti.taylorSeries q 0) = _ at hts
    rwa [coeff_taylorSeries_eq_taylorCoeffZero' hq_an k] at hts
  have hφ0_eq : φ 0 = (lam : ℂ)⁻¹ * ((1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2) := by
    rw [heval, hq_scale 2, hts_h 1, hG2]
    push_cast
    ring
  have hdφ0_val : deriv φ 0 =
      (lam : ℂ)⁻¹ * (2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂) := by
    rw [hdφ0_eq, hq_scale 3, hts_h 2, hG3]
    push_cast
    ring
  have hinv_norm : ‖(lam : ℂ)⁻¹‖ = lam⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
  rw [hφ0_eq, norm_mul, hinv_norm] at hφ0_le hdφ0_le
  rw [hdφ0_val, norm_mul, hinv_norm] at hdφ0_le
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hφ0_le hlam0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul, mul_one] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hdφ0_le hlam0.le
    rw [← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul] at hmul
    refine hmul.trans_eq ?_
    field_simp [hlam0.ne']

/-- Explicit formulas for the inverse Taylor coefficients `A₂`, `A₃`, `A₄` of a normalized
analytic function `f` whose origin difference quotient equals
`((1 - ω z) * (1 - lam * ω z))⁻¹` on `Metric.ball (0 : ℂ) 1` for a Schwarz map `ω` and
`0 ≤ lam ≤ 1`. -/
theorem invTaylorCoeff_of_dslope_eq_inv_one_sub_mul {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    invTaylorCoeff f 2 = -(1 + (lam : ℂ)) * c₁ ∧
      invTaylorCoeff f 3 =
        -(1 + (lam : ℂ)) * c₂ + (1 + 3 * (lam : ℂ) + (lam : ℂ) ^ 2) * c₁ ^ 2 ∧
      invTaylorCoeff f 4 =
        -(1 + (lam : ℂ)) * c₃ + (3 + 8 * (lam : ℂ) + 3 * (lam : ℂ) ^ 2) * c₁ * c₂ -
          (1 + (lam : ℂ)) * (1 + 5 * (lam : ℂ) + (lam : ℂ) ^ 2) * c₁ ^ 3 := by
  intro c₁ c₂ c₃
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_eq_of_dslope_eq_inv_one_sub_mul hlam0 hlam1 hf hω heq
  have hg := hf.localInvZero_spec
  have h2 : invTaylorCoeff f 2 = -taylorCoeffZero f 2 := by
    rw [invTaylorCoeff_eq_taylorCoeffZero hf hg 2, taylorCoeffZero_localInv_two hf hg]
  have h3 : invTaylorCoeff f 3 = -taylorCoeffZero f 3 + 2 * (taylorCoeffZero f 2) ^ 2 := by
    rw [invTaylorCoeff_eq_taylorCoeffZero hf hg 3, taylorCoeffZero_localInv_three hf hg]
  have h4 : invTaylorCoeff f 4 =
      -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * (taylorCoeffZero f 2) ^ 3 := by
    rw [invTaylorCoeff_eq_taylorCoeffZero hf hg 4, taylorCoeffZero_localInv_four hf hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, ha2]
    dsimp [c₁]
    ring
  · rw [h3, ha2, ha3]
    dsimp [c₁, c₂]
    ring
  · rw [h4, ha2, ha3, ha4]
    dsimp [c₁, c₂, c₃]
    ring

/-- Grouped decomposition of the fourth inverse Taylor coefficient `A₄` in terms of
`2 * (1 + lam) * c₃ - 4 * lam * c₁ * c₂` and `(1 + lam) * c₂ - lam * c₁ ^ 2`. -/
theorem invTaylorCoeff_four_decomp_of_dslope_eq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = ((1 - ω z) * (1 - (lam : ℂ) * ω z))⁻¹) :
    let c₁ := taylorCoeffZero ω 1
    let c₂ := taylorCoeffZero ω 2
    let c₃ := taylorCoeffZero ω 3
    invTaylorCoeff f 4 =
      -(1 / 2 : ℂ) *
        ((2 * (1 + (lam : ℂ)) * c₃ - 4 * (lam : ℂ) * c₁ * c₂) -
          6 * (1 + (lam : ℂ)) * c₁ * ((1 + (lam : ℂ)) * c₂ - (lam : ℂ) * c₁ ^ 2) +
          2 * (1 + (lam : ℂ)) ^ 3 * c₁ ^ 3) := by
  intro c₁ c₂ c₃
  rw [(invTaylorCoeff_of_dslope_eq_inv_one_sub_mul hlam0 hlam1 hf hω heq).2.2]
  ring

end CarlsonAndInverseCoeffs

end Papers.arxiv_2104_11588
