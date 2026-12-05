module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11685.ODEIntervalEnclosure
public import Papers.arxiv_2103_11685.EllipticComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Section 3.1 Counterexamples and Printed Formula Errata

This module formalizes the counterexamples to literal Proposition 2.1, the
diagonal upper bound in `\eqref{theta_pm}`, and the printed elliptic formula errata in Section 3.1
(`lines 369–477`) of Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and blow-up in the
relativistic model of cold collisional plasma* (`arXiv:2103.11685`). Counterexamples to literal
Proposition 2.2 (`\label{utv2.2}`, `\eqref{cond_bl}`) appear in
`Papers.arxiv_2103_11685.BlowupCriterionCounterexamples`.

## Main declarations

* `Papers.arxiv_2103_11685.not_prop2_1_literal_beta_zero`: counterexample to literal
  Proposition 2.1 in the $\beta = 0, \alpha > 0$ branch via a certified
  60-step Taylor-2 enclosure (`ODEIntervalEnclosure`) exhibiting blow-up in $(0, 15/4) \subset
  (0, 2\pi)$.
* `Papers.arxiv_2103_11685.not_prop2_1_literal_beta_neg`: counterexample to literal
  Proposition 2.1 in the $\beta < 0$ branch via a certified 60-step Taylor-2
  enclosure exhibiting blow-up in $(0, 15/4) \subset (0, 2\pi)$.
* `Papers.arxiv_2103_11685.not_forall_theta_pm_bound`: elementary calculus counterexample to the
  diagonal upper bound `1 / Q ≤ ellipticU 1 ν u₀ θ + ellipticLambda 1 ν α β θ` in
  `\eqref{theta_pm}`.
* `Papers.arxiv_2103_11685.ellipticBlowupAngleTimePrinted`,
  `Papers.arxiv_2103_11685.not_vanish_ellipticAngle_at_printed_T`,
  `Papers.arxiv_2103_11685.ellipticPsiPlusPrintedFactor`,
  `Papers.arxiv_2103_11685.not_eq_ellipticPsiPlusPrintedFactor`,
  `Papers.arxiv_2103_11685.ellipticFMinusPrinted`,
  `Papers.arxiv_2103_11685.not_eq_ellipticFMinusPrinted`: printed formula expressions from lines
  390, 426, 431, 469, and 471 and explicit refutations.

## Source correspondence

* Section 3.1 (lines 369–477):
  - Literal Proposition 2.1 ->
    `Papers.arxiv_2103_11685.not_prop2_1_literal_beta_zero`,
    `Papers.arxiv_2103_11685.not_prop2_1_literal_beta_neg`
  - Literal `\eqref{theta_pm}` -> `Papers.arxiv_2103_11685.not_forall_theta_pm_bound`
  - Printed `\eqref{Tminus}`, $T_+$, lines 431/469, and `Remark 2.1` (line 471) ->
    `Papers.arxiv_2103_11685.not_vanish_ellipticAngle_at_printed_T`,
    `Papers.arxiv_2103_11685.not_eq_ellipticPsiPlusPrintedFactor`,
    `Papers.arxiv_2103_11685.not_eq_ellipticFMinusPrinted`

## Formalization Notes

All Section 3.1 discrepancies here (and Proposition 2.2 in `BlowupCriterionCounterexamples`) are
refuted under standard Lean axioms and repaired in `ProjectivePhase`, `EllipticComparison`, and
`FirstRevolution`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Elementary calculus helpers for counterexamples -/

private lemma ivScale_real : (ivScale : ℝ) = 1048576 := by
  exact_mod_cast (by decide : ivScale = 1048576)

private lemma exists_blowup_before_two_pi_of_runCharSteps {P₀ E₀ : ℝ → ℝ}
    (hP₀ : ContDiff ℝ 2 P₀) (hE₀ : ContDiff ℝ 2 E₀)
    {init out : IVBox}
    (hinit : init.Mem (P₀ 0) (E₀ 0) (deriv P₀ 0) (deriv E₀ 0))
    (halpha : deriv E₀ 0 ≠ 1)
    (hrun : runCharSteps 65536 65536 60 init = some out)
    (hEt_hi : (out.2.2.2.2 : ℝ) / 1048576 < -(1 - deriv E₀ 0)) :
    ∃ θs ∈ Ioo 0 (2 * Real.pi),
      charJacobian (1 / 16) P₀ E₀ 0 θs = 0 ∧
      charETilde (1 / 16) P₀ E₀ 0 θs ≠ 0 ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution (1 / 16) P₀ E₀ (Ico 0 (2 * Real.pi)) P E := by
  have hnu : (((65536 : ℤ) : ℝ) / (ivScale : ℝ)) = 1 / 16 := by rw [ivScale_real]; norm_num
  have hB0 : init.Mem (charP (((65536 : ℤ) : ℝ) / ivScale) P₀ E₀ 0 0)
      (charE (((65536 : ℤ) : ℝ) / ivScale) P₀ E₀ 0 0)
      (charPTilde (((65536 : ℤ) : ℝ) / ivScale) P₀ E₀ 0 0)
      (charETilde (((65536 : ℤ) : ℝ) / ivScale) P₀ E₀ 0 0) := by
    rw [hnu]
    simpa [charP_zero, charE_zero, charPTilde_zero, charETilde_zero] using hinit
  have hout := mem_of_runCharSteps hP₀ hE₀ hB0 hrun
  have ht_eq : (0 : ℝ) + ((60 : ℕ) : ℝ) * (((65536 : ℤ) : ℝ) / ivScale) = 15 / 4 := by
    rw [hnu]; norm_num
  have hEt_le0 := ((ivBoxMem_iff _ _ _ _ _).1 hout).2.2.2
  rw [ivMem_iff, ht_eq, hnu, ivScale_real] at hEt_le0
  have hEt_le : charETilde (1 / 16) P₀ E₀ 0 (15 / 4) ≤ (out.2.2.2.2 : ℝ) / 1048576 := hEt_le0.2
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le one_le_two
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le one_le_two
  have hJ_end : charJacobian (1 / 16) P₀ E₀ 0 (15 / 4) < 0 := by
    rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 0 (15 / 4)]
    linarith
  have hJ_cont : ContinuousOn (charJacobian (1 / 16) P₀ E₀ 0) (Icc 0 (15 / 4)) := fun t _ ↦
    (hasDerivAt_charJacobian (ν := 1 / 16) hP₀ hE₀ 0 t).continuousAt.continuousWithinAt
  have hJ0 : charJacobian (1 / 16) P₀ E₀ 0 0 = 1 := charJacobian_zero hP₀1 hE₀1 0
  obtain ⟨θs, hθs_mem, hθs_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 15 / 4)
    hJ_cont ⟨hJ_end.le, by rw [hJ0]; norm_num⟩
  have hθs_pos : 0 < θs := lt_of_le_of_ne hθs_mem.1 fun h ↦ by linarith [h.symm ▸ hθs_eq, hJ0]
  have hθs_lt : θs < 2 * Real.pi := hθs_mem.2.trans_lt (by linarith [Real.pi_gt_three])
  have hEt_val : charETilde (1 / 16) P₀ E₀ 0 θs = -(1 - deriv E₀ 0) := by
    have hsub := charETilde_sub_charJacobian (ν := 1 / 16) hP₀1 hE₀1 0 θs
    linarith [hθs_eq]
  have hEt_ne : charETilde (1 / 16) P₀ E₀ 0 θs ≠ 0 := by
    rw [hEt_val]
    exact neg_ne_zero.2 (sub_ne_zero.2 halpha.symm)
  refine ⟨θs, ⟨hθs_pos, hθs_lt⟩, hθs_eq, hEt_ne, fun ⟨P, E, hsol⟩ ↦ ?_⟩
  exact not_isC1PlasmaSolution_of_charJacobian_eq_zero hP₀1 hE₀1 hθs_pos.le hθs_eq
    (Or.inr hEt_ne)
    ⟨P, E, hsol.mono (left_mem_Icc.2 hθs_pos.le) (Icc_subset_Ico_right hθs_lt)⟩

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t - Real.sin t := fun t ht ↦ by
    have hm : MonotoneOn (fun s ↦ s - Real.sin s) (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_id.sub Real.continuous_sin).continuousOn
        (fun s _ ↦ ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).differentiableAt
          |>.differentiableWithinAt)
        fun s _ ↦ by
          have hd : HasDerivAt (fun r ↦ r - Real.sin r) (1 - Real.cos s) s :=
            (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
          rw [hd.deriv]
          linarith [Real.cos_le_one s]
    simpa using hm (left_mem_Icc.2 zero_le_one) ht ht.1
  have hm2 : MonotoneOn (fun s ↦ Real.cos s - (1 - s ^ 2 / 2)) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      (fun s _ ↦ ((Real.hasDerivAt_cos s).sub
        ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).differentiableAt
          |>.differentiableWithinAt)
      fun s hs ↦ by
        have hs_icc := interior_subset hs
        have hd : HasDerivAt (fun r ↦ Real.cos r - (1 - r ^ 2 / 2)) (s - Real.sin s) s :=
          ((Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv (by ring)
        rw [hd.deriv]
        exact h1 s hs_icc
  have hres := hm2 (left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, sub_self] at hres
  linarith

private lemma cos_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t ^ 2 / 2 - (1 - Real.cos t) := fun t ht ↦ by
    linarith [one_sub_sq_div_two_le_cos ht.1 ht.2]
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t - t + t ^ 3 / 6 := fun t ht ↦ by
    have hm : MonotoneOn (fun s ↦ Real.sin s - s + s ^ 3 / 6) (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((Real.continuous_sin.sub continuous_id).add ((continuous_pow 3).div_const 6)).continuousOn
        (fun s _ ↦ (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 3 s).div_const 6)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs_icc := interior_subset hs
          have hd : HasDerivAt (fun r ↦ Real.sin r - r + r ^ 3 / 6)
              (s ^ 2 / 2 - (1 - Real.cos s)) s :=
            (((Real.hasDerivAt_sin s).sub (hasDerivAt_id s)).add
              ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring)
          rw [hd.deriv]
          exact h1 s hs_icc
    simpa using hm (left_mem_Icc.2 zero_le_one) ht ht.1
  have hm3 : MonotoneOn (fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      (fun s _ ↦ ((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub
          (Real.hasDerivAt_cos s)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs_icc := interior_subset hs
        have hd : HasDerivAt (fun r ↦ (1 - r ^ 2 / 2 + r ^ 4 / 24) - Real.cos r)
            (Real.sin s - s + s ^ 3 / 6) s :=
          ((((hasDerivAt_const s 1).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)).sub
              (Real.hasDerivAt_cos s)).congr_deriv (by ring)
        rw [hd.deriv]
        exact h2 s hs_icc
  have hres := hm3 (left_mem_Icc.2 zero_le_one) ⟨hx0, hx1⟩ hx0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hres
  linarith

/-! ### Counterexamples to literal Proposition 2.1 -/

/-- Counterexample refuting literal Proposition 2.1 (`\label{utv2.1}`, lines 369–382) in the
$\beta = 0, \alpha > 0$ branch: for $\nu = 1/16$, $P_0(\rho) = 2$, and
$E_0(\rho) = -1 + \frac{63}{128} \arctan\rho$, the data are $C^\infty$, bounded, non-simple-wave,
satisfy `\eqref{cond0}` ($\beta^2 + 2\alpha - 1 < 0$) and $\beta = 0 \land \alpha > 0$ everywhere on
$\mathbb{R}$, yet blow up in finite time $\theta_* \in (0, 2\pi)$ (certified at $\theta = 15/4$). -/
theorem not_prop2_1_literal_beta_zero :
    let ν : ℝ := 1 / 16
    let P₀ : ℝ → ℝ := fun _ ↦ 2
    let E₀ : ℝ → ℝ := fun ρ ↦ -1 + (63 / 128) * Real.arctan ρ
    (0 < ν ∧ ν < 2) ∧
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    ¬ IsSimpleWaveData ν P₀ E₀ ∧
    (∀ ρ, ellipseCond (deriv E₀ ρ) (deriv P₀ ρ) ∧ deriv P₀ ρ = 0 ∧ 0 < deriv E₀ ρ) ∧
    ∃ θs ∈ Ioo 0 (2 * Real.pi),
      charJacobian ν P₀ E₀ 0 θs = 0 ∧
      charETilde ν P₀ E₀ 0 θs ≠ 0 ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi)) P E := by
  intro ν P₀ E₀
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_const
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hE₀_der : ∀ ρ, HasDerivAt E₀ ((63 / 128 : ℝ) * (1 + ρ ^ 2)⁻¹) ρ := fun ρ ↦ by
    have h := (Real.hasDerivAt_arctan ρ).const_mul (63 / 128 : ℝ)
    simpa [E₀] using h.const_add (-1 : ℝ)
  refine ⟨⟨by norm_num [ν], by norm_num [ν]⟩, hP₀, hE₀, ⟨2, fun ρ ↦ ?_⟩, ?_, fun ρ ↦ ?_, ?_⟩
  · have harctan : |Real.arctan ρ| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan ρ).le, (Real.arctan_lt_pi_div_two ρ).le⟩
    have hE_bd : |E₀ ρ| ≤ 2 := by
      have htri : |-1 + (63 / 128 : ℝ) * Real.arctan ρ| ≤
          |(-1 : ℝ)| + |(63 / 128 : ℝ) * Real.arctan ρ| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 63 / 128)] at htri
      have : |(-1 : ℝ)| = 1 := by norm_num
      linarith [Real.pi_lt_four]
    exact ⟨by simp [P₀], hE_bd⟩
  · intro hsw
    obtain ⟨w, -, hw, -⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    have h01 : E₀ 0 = E₀ 1 := by simp only [P₀] at hw; rw [hw 0, hw 1]
    have hlt : 0 < Real.arctan 1 := Real.arctan_pos.2 one_pos
    simp only [E₀, Real.arctan_zero, mul_zero, add_zero] at h01
    linarith
  · have hP0' : deriv P₀ ρ = 0 := deriv_const ρ 2
    have hE0' : deriv E₀ ρ = (63 / 128 : ℝ) * (1 + ρ ^ 2)⁻¹ := (hE₀_der ρ).deriv
    have hinv_pos : 0 < (1 + ρ ^ 2)⁻¹ := inv_pos.2 (by positivity)
    have hinv_le : (1 + ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ρ])
    rw [ellipseCond_iff, hP0', hE0']
    exact ⟨by nlinarith, rfl, mul_pos (by norm_num) hinv_pos⟩
  · let init : IVBox := ((2097152, 2097152), (-1048576, -1048576), (0, 0), (516096, 516096))
    have hok : (match runCharSteps 65536 65536 60 init with
        | some b => b.2.2.2.2 < -532480
        | none => false) = true := by
      decide
    cases hrun : runCharSteps 65536 65536 60 init with
    | none => simp [hrun] at hok
    | some b =>
        rw [hrun] at hok
        simp only [decide_eq_true_eq] at hok
        have hP0_d : deriv P₀ 0 = 0 := deriv_const 0 2
        have hE0_d : deriv E₀ 0 = 63 / 128 := by simp [(hE₀_der 0).deriv]
        have hinit : init.Mem (P₀ 0) (E₀ 0) (deriv P₀ 0) (deriv E₀ 0) := by
          rw [hP0_d, hE0_d, ivBoxMem_iff, ivMem_iff, ivMem_iff, ivMem_iff, ivMem_iff]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
            simp [init, P₀, E₀, ivScale_real] <;> norm_num
        have hEt_hi : (b.2.2.2.2 : ℝ) / 1048576 < -(1 - deriv E₀ 0) := by
          have hbR : (b.2.2.2.2 : ℝ) < -532480 := by exact_mod_cast hok
          rw [hE0_d]
          linarith
        exact exists_blowup_before_two_pi_of_runCharSteps (hP₀.of_le (by simp))
          (hE₀.of_le (by simp)) hinit (by rw [hE0_d]; norm_num) hrun hEt_hi

/-- Counterexample refuting literal Proposition 2.1 (`\label{utv2.1}`, lines 369–382) in the
$\beta < 0$ branch: for $\nu = 1/16$, $P_0(\rho) = 2 - \frac{1}{16}\arctan\rho$, and
$E_0(\rho) = -1 + \frac{63}{128}\arctan\rho$, the data are $C^\infty$, bounded, non-simple-wave,
satisfy `\eqref{cond0}` and $\beta < 0$ everywhere on $\mathbb{R}$, yet blow up in finite time
$\theta_* \in (0, 2\pi)$ (certified at $\theta = 15/4$). -/
theorem not_prop2_1_literal_beta_neg :
    let ν : ℝ := 1 / 16
    let P₀ : ℝ → ℝ := fun ρ ↦ 2 - (1 / 16) * Real.arctan ρ
    let E₀ : ℝ → ℝ := fun ρ ↦ -1 + (63 / 128) * Real.arctan ρ
    (0 < ν ∧ ν < 2) ∧
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    ¬ IsSimpleWaveData ν P₀ E₀ ∧
    (∀ ρ, ellipseCond (deriv E₀ ρ) (deriv P₀ ρ) ∧ deriv P₀ ρ < 0) ∧
    ∃ θs ∈ Ioo 0 (2 * Real.pi),
      charJacobian ν P₀ E₀ 0 θs = 0 ∧
      charETilde ν P₀ E₀ 0 θs ≠ 0 ∧
      ¬ ∃ P E : ℝ × ℝ → ℝ, IsC1PlasmaSolution ν P₀ E₀ (Ico 0 (2 * Real.pi)) P E := by
  intro ν P₀ E₀
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_const.sub (contDiff_const.mul Real.contDiff_arctan)
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
  have hP₀_der : ∀ ρ, HasDerivAt P₀ (-(1 / 16 : ℝ) * (1 + ρ ^ 2)⁻¹) ρ := fun ρ ↦ by
    have h := (Real.hasDerivAt_arctan ρ).const_mul (1 / 16 : ℝ)
    convert (hasDerivAt_const ρ (2 : ℝ)).sub h using 1
    ring
  have hE₀_der : ∀ ρ, HasDerivAt E₀ ((63 / 128 : ℝ) * (1 + ρ ^ 2)⁻¹) ρ := fun ρ ↦ by
    have h := (Real.hasDerivAt_arctan ρ).const_mul (63 / 128 : ℝ)
    simpa [E₀] using h.const_add (-1 : ℝ)
  refine ⟨⟨by norm_num [ν], by norm_num [ν]⟩, hP₀, hE₀, ⟨3, fun ρ ↦ ?_⟩, ?_, fun ρ ↦ ?_, ?_⟩
  · have harctan : |Real.arctan ρ| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan ρ).le, (Real.arctan_lt_pi_div_two ρ).le⟩
    have hP_bd : |P₀ ρ| ≤ 3 := by
      have htri : |2 - (1 / 16 : ℝ) * Real.arctan ρ| ≤
          |(2 : ℝ)| + |(1 / 16 : ℝ) * Real.arctan ρ| := abs_sub _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at htri
      have : |(2 : ℝ)| = 2 := by norm_num
      linarith [Real.pi_lt_four]
    have hE_bd : |E₀ ρ| ≤ 3 := by
      have htri : |-1 + (63 / 128 : ℝ) * Real.arctan ρ| ≤
          |(-1 : ℝ)| + |(63 / 128 : ℝ) * Real.arctan ρ| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 63 / 128)] at htri
      have : |(-1 : ℝ)| = 1 := by norm_num
      linarith [Real.pi_lt_four]
    exact ⟨hP_bd, hE_bd⟩
  · intro hsw
    obtain ⟨w, hw_diff, hw_eq, hw_ode⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    have hcomp : HasDerivAt E₀ (deriv w (P₀ 0) * (-(1 / 16 : ℝ) * (1 + (0 : ℝ) ^ 2)⁻¹)) 0 :=
      ((hw_diff (P₀ 0)).hasDerivAt.comp 0 (hP₀_der 0)).congr_of_eventuallyEq
        (.of_forall fun r ↦ hw_eq r)
    have heq_d := (hE₀_der 0).unique hcomp
    have hdw : deriv w 2 = -(63 / 8) := by
      have hP0_val : P₀ 0 = 2 := by simp [P₀]
      rw [hP0_val] at heq_d
      norm_num at heq_d
      linarith
    have hode0 := hw_ode 0
    have hw2 : w 2 = -1 := by
      have := (hw_eq 0).symm
      simpa [P₀, E₀] using this
    simp only [P₀, Real.arctan_zero, mul_zero, sub_zero, hw2, hdw, ν] at hode0
    have hrel_pos : 0 < relVelocity (2 : ℝ) := by
      rw [relVelocity_eq_div_lorentzGamma]
      exact div_pos (by norm_num) (lorentzGamma_pos 2)
    linarith
  · have hP0' : deriv P₀ ρ = -(1 / 16 : ℝ) * (1 + ρ ^ 2)⁻¹ := (hP₀_der ρ).deriv
    have hE0' : deriv E₀ ρ = (63 / 128 : ℝ) * (1 + ρ ^ 2)⁻¹ := (hE₀_der ρ).deriv
    have hinv_pos : 0 < (1 + ρ ^ 2)⁻¹ := inv_pos.2 (by positivity)
    have hinv_le : (1 + ρ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ρ])
    rw [ellipseCond_iff, hP0', hE0']
    have hsq_le : (-(1 / 16 : ℝ) * (1 + ρ ^ 2)⁻¹) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have habs : |-(1 / 16 : ℝ) * (1 + ρ ^ 2)⁻¹| ≤ 1 / 16 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
          abs_of_pos hinv_pos]
        nlinarith
      rw [← sq_abs]
      nlinarith [abs_nonneg (-(1 / 16 : ℝ) * (1 + ρ ^ 2)⁻¹)]
    exact ⟨by nlinarith, by nlinarith⟩
  · let init : IVBox := ((2097152, 2097152), (-1048576, -1048576), (-65536, -65536),
      (516096, 516096))
    have hok : (match runCharSteps 65536 65536 60 init with
        | some b => b.2.2.2.2 < -532480
        | none => false) = true := by
      decide
    cases hrun : runCharSteps 65536 65536 60 init with
    | none => simp [hrun] at hok
    | some b =>
        rw [hrun] at hok
        simp only [decide_eq_true_eq] at hok
        have hP0_d : deriv P₀ 0 = -(1 / 16) := by simp [(hP₀_der 0).deriv]
        have hE0_d : deriv E₀ 0 = 63 / 128 := by simp [(hE₀_der 0).deriv]
        have hinit : init.Mem (P₀ 0) (E₀ 0) (deriv P₀ 0) (deriv E₀ 0) := by
          rw [hP0_d, hE0_d, ivBoxMem_iff, ivMem_iff, ivMem_iff, ivMem_iff, ivMem_iff]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
            simp [init, P₀, E₀, ivScale_real] <;> norm_num
        have hEt_hi : (b.2.2.2.2 : ℝ) / 1048576 < -(1 - deriv E₀ 0) := by
          have hbR : (b.2.2.2.2 : ℝ) < -532480 := by exact_mod_cast hok
          rw [hE0_d]
          linarith
        exact exists_blowup_before_two_pi_of_runCharSteps (hP₀.of_le (by simp))
          (hE₀.of_le (by simp)) hinit (by rw [hE0_d]; norm_num) hrun hEt_hi

/-! ### Counterexample to literal `\eqref{theta_pm}` diagonal upper bound -/

/-- Counterexample refuting the literal diagonal upper inequality in `\eqref{theta_pm}` (lines
408–415): for $\nu = 0$, $P_0(\rho) = 1 - \frac{1}{8}\sin\rho$, $E_0 = 0$, $\rho_0 = 0$, and
$T = 1/2 < T_+(1, 0, 0) = \pi/2$, the trajectory has $J > 0$ and $Q_c < 0$ on $[0, 1/2]$, yet
$(Q_c(0, 1/2))^{-1} > u_+(1/2) + \lambda_+(1/2)$. -/
theorem not_forall_theta_pm_bound :
    let P₀ : ℝ → ℝ := fun ρ ↦ 1 - (1 / 8) * Real.sin ρ
    let E₀ : ℝ → ℝ := fun _ ↦ 0
    ContDiff ℝ ∞ P₀ ∧ ContDiff ℝ ∞ E₀ ∧
    (∃ M, ∀ ρ, |P₀ ρ| ≤ M ∧ |E₀ ρ| ≤ M) ∧
    (∀ ν, ¬ IsSimpleWaveData ν P₀ E₀) ∧
    deriv P₀ 0 < 0 ∧ 0 < 1 - deriv E₀ 0 ∧
    (1 / 2 : ℝ) < ellipticBlowupAngleTime 1 0 (deriv E₀ 0 / deriv P₀ 0) ∧
    (∀ θ ∈ Icc (0 : ℝ) (1 / 2), 0 < charJacobian 0 P₀ E₀ 0 θ ∧ charQ 0 P₀ E₀ 0 θ < 0) ∧
    ellipticU 1 0 (deriv E₀ 0 / deriv P₀ 0) (1 / 2) +
        ellipticLambda 1 0 (deriv E₀ 0) (deriv P₀ 0) (1 / 2) <
      (charQ 0 P₀ E₀ 0 (1 / 2))⁻¹ := by
  intro P₀ E₀
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_const.sub (contDiff_const.mul Real.contDiff_sin)
  have hE₀ : ContDiff ℝ ∞ E₀ := contDiff_const
  have hP₀_der : ∀ ρ, HasDerivAt P₀ (-(1 / 8 : ℝ) * Real.cos ρ) ρ := fun ρ ↦ by
    have h := (Real.hasDerivAt_sin ρ).const_mul (1 / 8 : ℝ)
    convert (hasDerivAt_const ρ (1 : ℝ)).sub h using 1
    ring
  have hP0_0 : P₀ 0 = 1 := by simp [P₀]
  have hE0_0 : E₀ 0 = 0 := rfl
  have hβ : deriv P₀ 0 = -(1 / 8) := by simp [(hP₀_der 0).deriv]
  have hα : deriv E₀ 0 = 0 := by simp [E₀]
  let P : ℝ → ℝ := charP 0 P₀ E₀ 0
  let E : ℝ → ℝ := charE 0 P₀ E₀ 0
  let Pt : ℝ → ℝ := charPTilde 0 P₀ E₀ 0
  let Et : ℝ → ℝ := charETilde 0 P₀ E₀ 0
  let J : ℝ → ℝ := charJacobian 0 P₀ E₀ 0
  have hP₀1 : ContDiff ℝ 1 P₀ := hP₀.of_le (by simp)
  have hE₀1 : ContDiff ℝ 1 E₀ := hE₀.of_le (by simp)
  have hP₀2 : ContDiff ℝ 2 P₀ := hP₀.of_le (by simp)
  have hE₀2 : ContDiff ℝ 2 E₀ := hE₀.of_le (by simp)
  have hP_der : ∀ t, HasDerivAt P (-E t) t := fun t ↦ by
    simpa [P, E] using hasDerivAt_charP 0 P₀ E₀ 0 t
  have hE_der : ∀ t, HasDerivAt E (relVelocity (P t)) t := fun t ↦
    hasDerivAt_charE 0 P₀ E₀ 0 t
  have hPt_der : ∀ t, HasDerivAt Pt (-Et t) t := fun t ↦ by
    simpa [Pt, Et] using (hasDerivAt_charPTilde_charETilde (ν := 0) hP₀2 hE₀2 0 t).1
  have hEt_der : ∀ t, HasDerivAt Et (relCurvature (P t) * Pt t) t := fun t ↦
    (hasDerivAt_charPTilde_charETilde (ν := 0) hP₀2 hE₀2 0 t).2
  have hE_abs : ∀ t, |E t| ≤ 1 := fun t ↦ by
    have hcon := charEnergy_char_zero P₀ E₀ 0 t
    rw [charEnergy_apply, charEnergy_apply] at hcon
    have hsq : E t ^ 2 ≤ 2 * √(1 + 1 ^ 2) - 2 := by
      have h1 : 2 ≤ 2 * √(1 + P t ^ 2) := by
        nlinarith [Real.one_le_sqrt.2 (by linarith [sq_nonneg (P t)] : 1 ≤ 1 + P t ^ 2)]
      change 2 * √(1 + P t ^ 2) + E t ^ 2 = 2 * √(1 + P₀ 0 ^ 2) + E₀ 0 ^ 2 at hcon
      rw [hP0_0, hE0_0] at hcon
      linarith
    have hrt : √2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
    have hE_sq : E t ^ 2 ≤ 1 := by
      rw [show (1 + (1 : ℝ) ^ 2) = 2 by norm_num] at hsq
      linarith
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hP_lb : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (7 / 8 : ℝ) ≤ P t := fun t ht ↦ by
    have hP_ge_half : ∀ s ∈ Icc (0 : ℝ) (1 / 2), (1 / 2 : ℝ) ≤ P s := fun s hs ↦ by
      have hm := (convex_Icc 0 s).mul_sub_le_image_sub_of_le_deriv
        (fun r _ ↦ (hP_der r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hP_der r).differentiableAt.differentiableWithinAt)
        (fun r _ ↦ show (-1 : ℝ) ≤ deriv P r by
          rw [(hP_der r).deriv]; linarith [(abs_le.1 (hE_abs r)).2])
        0 (left_mem_Icc.2 hs.1) s (right_mem_Icc.2 hs.1) hs.1
      have hP0_val : P 0 = 1 := by dsimp [P]; rw [charP_zero, hP0_0]
      linarith [hs.2]
    have hE_bd_s : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ E s ∧ E s ≤ s := fun s hs ↦ by
      have hm_lo : MonotoneOn E (Icc 0 s) := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun r _ ↦ (hE_der r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hE_der r).differentiableAt.differentiableWithinAt)
        fun r hr ↦ by
          have hr_icc := interior_subset hr
          rw [(hE_der r).deriv, relVelocity_eq_div_lorentzGamma]
          exact div_nonneg (by linarith [hP_ge_half r ⟨hr_icc.1, hr_icc.2.trans hs.2⟩])
            (lorentzGamma_pos _).le
      have hm_hi := (convex_Icc 0 s).image_sub_le_mul_sub_of_deriv_le
        (fun r _ ↦ (hE_der r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hE_der r).differentiableAt.differentiableWithinAt)
        (fun r _ ↦ show deriv E r ≤ (1 : ℝ) by
          rw [(hE_der r).deriv]
          exact (abs_le.1 (abs_relVelocity_lt_one (P r)).le).2)
        0 (left_mem_Icc.2 hs.1) s (right_mem_Icc.2 hs.1) hs.1
      have hE0_val : E 0 = 0 := by dsimp [E]; rw [charE_zero, hE0_0]
      have h0le := hm_lo (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
      exact ⟨by linarith, by linarith⟩
    have hmono : MonotoneOn (fun s ↦ P s + s ^ 2 / 2) (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun r _ ↦ ((hP_der r).add ((hasDerivAt_pow 2 r).div_const 2)).continuousAt
          |>.continuousWithinAt)
        (fun r _ ↦ ((hP_der r).add ((hasDerivAt_pow 2 r).div_const 2)).differentiableAt
          |>.differentiableWithinAt)
        fun r hr ↦ by
          have hr_icc := interior_subset hr
          have hd : HasDerivAt (fun s ↦ P s + s ^ 2 / 2) (-E r + r) r :=
            ((hP_der r).add ((hasDerivAt_pow 2 r).div_const 2)).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [(hE_bd_s r ⟨hr_icc.1, hr_icc.2.trans ht.2⟩).2]
    have hm := hmono (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) ht.1
    have hP0_val : P 0 = 1 := by dsimp [P]; rw [charP_zero, hP0_0]
    have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    dsimp only at hm
    linarith
  have hK_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), relCurvature (P t) ≤ 44 / 100 := fun t ht ↦ by
    have hP_val := hP_lb t ht
    have h1P : (113 / 64 : ℝ) ≤ 1 + P t ^ 2 := by nlinarith
    have hsq_le : relCurvature (P t) ^ 2 ≤ (44 / 100 : ℝ) ^ 2 := by
      have hpow : (1 + P t ^ 2) ^ 3 ≥ (113 / 64 : ℝ) ^ 3 := by
        have h1P_nn : (0 : ℝ) ≤ 113 / 64 := by norm_num
        nlinarith [sq_nonneg (1 + P t ^ 2), sq_nonneg (113 / 64 : ℝ)]
      have hinv : ((1 + P t ^ 2) ^ 3)⁻¹ ≤ ((113 / 64 : ℝ) ^ 3)⁻¹ :=
        inv_anti₀ (by norm_num) hpow
      have hK_sq : relCurvature (P t) ^ 2 = ((1 + P t ^ 2) ^ 3)⁻¹ := by
        rw [relCurvature_eq_inv_lorentzGamma_pow, inv_pow, inv_pow, ← pow_mul,
          show 3 * 2 = 2 * 3 by ring, pow_mul, lorentzGamma_sq]
      rw [hK_sq]
      linarith [show ((113 / 64 : ℝ) ^ 3)⁻¹ ≤ (44 / 100 : ℝ) ^ 2 by norm_num]
    exact le_of_sq_le_sq hsq_le (by norm_num)
  have hPt_cont : Continuous Pt := continuous_iff_continuousAt.2 fun t ↦
    (hPt_der t).continuousAt
  have hPt_Et_neg : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Pt t < 0 ∧ Et t ≤ 0 ∧ -(1 / 8 : ℝ) ≤ Pt t := by
    have hPt_neg : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Pt t < 0 := by
      by_contra hnot; push Not at hnot
      obtain ⟨t_bad, ht_bad, hbad⟩ := hnot
      let S := {t ∈ Icc (0 : ℝ) (1 / 2) | 0 ≤ Pt t}
      have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, hbad⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
      let t₁ := sInf S
      have ht₁_mem : t₁ ∈ S := IsClosed.csInf_mem (by
        have heq : S = Icc 0 (1 / 2) ∩ Pt ⁻¹' Ici 0 := by ext y; simp [S]
        rw [heq]; exact hPt_cont.continuousOn.preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici) hS_ne hS_bdd
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
        have hPt0 : Pt 0 = -(1 / 8) := by dsimp [Pt]; rw [charPTilde_zero, hβ]
        have h0_nn : 0 ≤ Pt 0 := le_trans ht₁_mem.2 (le_of_eq (congrArg Pt h.symm))
        linarith
      have hPt_before : ∀ t ∈ Ico 0 t₁, Pt t < 0 := fun t ht ↦ by
        by_contra hle; push Not at hle
        exact (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hle⟩).not_gt ht.2
      have hPt_icc : ∀ t ∈ Icc 0 t₁, Pt t ≤ 0 := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · have hev : ∀ᶠ s in 𝓝[<] t₁, Pt s ≤ 0 := by
            filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
            exact (hPt_before s ⟨hs.1.le, hs.2⟩).le
          exact le_of_tendsto (hPt_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
        · exact (hPt_before t ⟨ht.1, hlt⟩).le
      have hEt_icc : ∀ t ∈ Icc 0 t₁, Et t ≤ 0 := fun t ht ↦ by
        have hanti : AntitoneOn Et (Icc 0 t₁) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
          (fun s _ ↦ (hEt_der s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hEt_der s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [(hEt_der s).deriv]
            exact mul_nonpos_of_nonneg_of_nonpos (relCurvature_pos _).le
              (hPt_icc s (interior_subset hs))
        have hEt0 : Et 0 = 0 := by dsimp [Et]; rw [charETilde_zero, hα]
        linarith [hanti (left_mem_Icc.2 ht₁_pos.le) ht ht.1]
      have hL_anti : AntitoneOn (fun s ↦ Pt s ^ 2 + Et s ^ 2) (Icc 0 t₁) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
          (fun s _ ↦ ((hPt_der s).pow 2 |>.add ((hEt_der s).pow 2)).continuousAt
            |>.continuousWithinAt)
          (fun s _ ↦ ((hPt_der s).pow 2 |>.add ((hEt_der s).pow 2)).differentiableAt
            |>.differentiableWithinAt)
          fun s hs ↦ by
            have hs_icc := interior_subset hs
            have hd := ((hPt_der s).pow 2).add ((hEt_der s).pow 2)
            have hd' : HasDerivAt (fun r ↦ Pt r ^ 2 + Et r ^ 2)
                (2 * (relCurvature (P s) - 1) * Pt s * Et s) s := hd.congr_deriv (by ring)
            rw [hd'.deriv, mul_assoc]
            have hK1 : relCurvature (P s) ≤ 1 := relCurvature_char_le_one 0 P₀ E₀ 0 s
            have hPE : 0 ≤ Pt s * Et s :=
              mul_nonneg_of_nonpos_of_nonpos (hPt_icc s hs_icc) (hEt_icc s hs_icc)
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hPE
      have hEt_bd : ∀ s ∈ Icc 0 t₁, -Et s ≤ 1 / 8 := fun s hs ↦ by
        have hm := hL_anti (left_mem_Icc.2 ht₁_pos.le) hs hs.1
        have h0 : Pt 0 ^ 2 + Et 0 ^ 2 = (1 / 8) ^ 2 := by
          dsimp [Pt, Et]; rw [charPTilde_zero, charETilde_zero, hβ, hα]; norm_num
        nlinarith [sq_nonneg (Pt s)]
      have hm := (convex_Icc 0 t₁).image_sub_le_mul_sub_of_deriv_le
        (fun s _ ↦ (hPt_der s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hPt_der s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ show deriv Pt s ≤ (1 / 8 : ℝ) by
          rw [(hPt_der s).deriv]; exact hEt_bd s (interior_subset hs))
        0 (left_mem_Icc.2 ht₁_pos.le) t₁ (right_mem_Icc.2 ht₁_pos.le) ht₁_pos.le
      have hPt0 : Pt 0 = -(1 / 8) := by dsimp [Pt]; rw [charPTilde_zero, hβ]
      linarith [ht₁_mem.1.2, ht₁_mem.2]
    have hEt_le0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Et t ≤ 0 := fun t ht ↦ by
      have hanti : AntitoneOn Et (Icc 0 (1 / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
          (fun s _ ↦ (hEt_der s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hEt_der s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [(hEt_der s).deriv]
            exact mul_nonpos_of_nonneg_of_nonpos (relCurvature_pos _).le
              (hPt_neg s (interior_subset hs)).le
      have hEt0 : Et 0 = 0 := by dsimp [Et]; rw [charETilde_zero, hα]
      linarith [hanti (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) ht ht.1]
    have hPt_ge : ∀ t ∈ Icc (0 : ℝ) (1 / 2), -(1 / 8 : ℝ) ≤ Pt t := fun t ht ↦ by
      have hmono : MonotoneOn Pt (Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun s _ ↦ (hPt_der s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hPt_der s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by rw [(hPt_der s).deriv]; linarith [hEt_le0 s (interior_subset hs)]
      have hPt0 : Pt 0 = -(1 / 8) := by dsimp [Pt]; rw [charPTilde_zero, hβ]
      linarith [hmono (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) ht ht.1]
    exact fun t ht ↦ ⟨hPt_neg t ht, hEt_le0 t ht, hPt_ge t ht⟩
  have hEt_lo : ∀ t ∈ Icc (0 : ℝ) (1 / 2), -(11 / 200 : ℝ) * t ≤ Et t := fun t ht ↦ by
    have hm := (convex_Icc 0 t).mul_sub_le_image_sub_of_le_deriv
      (fun s _ ↦ (hEt_der s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hEt_der s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ show -(11 / 200 : ℝ) ≤ deriv Et s by
        have hs_icc := interior_subset hs
        have hs0 : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨hs_icc.1, hs_icc.2.trans ht.2⟩
        rw [(hEt_der s).deriv]
        have hK := hK_le s hs0
        have hPt_lo := (hPt_Et_neg s hs0).2.2
        have hPt_hi := (hPt_Et_neg s hs0).1.le
        have h1 : (44 / 100 : ℝ) * Pt s ≤ relCurvature (P s) * Pt s :=
          mul_le_mul_of_nonpos_right hK hPt_hi
        linarith)
      0 (left_mem_Icc.2 ht.1) t (right_mem_Icc.2 ht.1) ht.1
    have hEt0 : Et 0 = 0 := by dsimp [Et]; rw [charETilde_zero, hα]
    linarith
  have hJ_bounds : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < J t ∧ J t ≤ 1 := fun t ht ↦ by
    have hJ_eq : J t = 1 + Et t := by
      dsimp [J, Et]
      rw [charJacobian_eq_one_sub_deriv_add_charETilde hP₀1 hE₀1 0 t, hα]
      ring
    have hlo := hEt_lo t ht
    have hhi := (hPt_Et_neg t ht).2.1
    exact ⟨by linarith [ht.2], by linarith⟩
  have hPt_half : Pt (1 / 2) ≤ -(189 / 1600 : ℝ) := by
    have hanti : AntitoneOn (fun s ↦ Pt s - (11 / 400 : ℝ) * s ^ 2) (Icc 0 (1 / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        (fun s _ ↦ ((hPt_der s).sub ((hasDerivAt_pow 2 s).const_mul (11 / 400 : ℝ)))
          |>.continuousAt.continuousWithinAt)
        (fun s _ ↦ ((hPt_der s).sub ((hasDerivAt_pow 2 s).const_mul (11 / 400 : ℝ)))
          |>.differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs_icc := interior_subset hs
          have hd : HasDerivAt (fun r ↦ Pt r - (11 / 400 : ℝ) * r ^ 2)
              (-Et s - (11 / 200 : ℝ) * s) s :=
            ((hPt_der s).sub ((hasDerivAt_pow 2 s).const_mul (11 / 400 : ℝ))).congr_deriv
              (by ring)
          rw [hd.deriv]
          linarith [hEt_lo s hs_icc]
    have hres := hanti (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by norm_num)
    dsimp only at hres
    have hPt0 : Pt 0 = -(1 / 8) := by dsimp [Pt]; rw [charPTilde_zero, hβ]
    linarith
  refine ⟨hP₀, hE₀, ⟨9 / 8, fun ρ ↦ ?_⟩, fun ν hsw ↦ ?_, by rw [hβ]; norm_num,
    by rw [hα]; norm_num, ?_, fun θ hθ ↦ ?_, ?_⟩
  · have htri : |1 - (1 / 8 : ℝ) * Real.sin ρ| ≤ |(1 : ℝ)| + |(1 / 8 : ℝ) * Real.sin ρ| :=
      abs_sub _ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at htri
    have hsin : |Real.sin ρ| ≤ 1 := Real.abs_sin_le_one ρ
    exact ⟨by dsimp [P₀]; linarith [show |(1 : ℝ)| = 1 by norm_num], by simp [E₀]; norm_num⟩
  · obtain ⟨w, hw_diff, hw_eq, hw_ode⟩ := (isSimpleWaveData_iff ν P₀ E₀).1 hsw
    have hcomp := ((hw_diff (P₀ 0)).hasDerivAt.comp 0 (hP₀_der 0)).deriv
    have h0 : (fun r ↦ w (P₀ r)) = fun _ ↦ 0 := funext fun r ↦ (hw_eq r).symm
    change (w ∘ P₀) = fun _ ↦ 0 at h0
    rw [h0, deriv_const] at hcomp
    have hP0_d : (-(1 / 8 : ℝ) * Real.cos 0) ≠ 0 := by simp
    have hdw : deriv w (P₀ 0) = 0 := (mul_eq_zero.1 hcomp.symm).resolve_right hP0_d
    have hode0 := hw_ode 0
    rw [hdw, mul_zero, zero_eq_neg, relVelocity_eq_zero_iff, hP0_0] at hode0
    norm_num at hode0
  · rw [hα, hβ, ellipticBlowupAngleTime_apply, ellipticFreq_apply]
    norm_num
    linarith [Real.pi_gt_three]
  · refine ⟨(hJ_bounds θ hθ).1, ?_⟩
    rw [charQ_def]
    exact div_neg_of_neg_of_pos (hPt_Et_neg θ hθ).1 (hJ_bounds θ hθ).1
  · have hQ_inv : (charQ 0 P₀ E₀ 0 (1 / 2))⁻¹ = J (1 / 2) / Pt (1 / 2) := by
      rw [charQ_def]; simp [J, Pt]
    have hJ_le1_h : J (1 / 2) ≤ 1 := (hJ_bounds (1 / 2) (right_mem_Icc.2 (by norm_num))).2
    have hPt_neg_h : Pt (1 / 2) < 0 := (hPt_Et_neg (1 / 2) (right_mem_Icc.2 (by norm_num))).1
    have hQ_inv_ge : -(1600 / 189 : ℝ) ≤ (charQ 0 P₀ E₀ 0 (1 / 2))⁻¹ := by
      rw [hQ_inv]
      have h1 : 1 / Pt (1 / 2) ≤ J (1 / 2) / Pt (1 / 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hJ_le1_h (inv_nonpos.2 hPt_neg_h.le)
      have h2 : -(1600 / 189 : ℝ) ≤ 1 / Pt (1 / 2) := by
        rw [show -(1600 / 189 : ℝ) = 1 / -(189 / 1600 : ℝ) by norm_num]
        exact one_div_le_one_div_of_neg_of_le (by norm_num) hPt_half
      linarith
    have hsin_bd : Real.sin (1 / 2) ≤ 1 / 2 := Real.sin_le (by norm_num)
    have hcos_bd : Real.cos (1 / 2) ≤ 337 / 384 := by
      have h := cos_le_quartic (x := 1 / 2) (by norm_num) (by norm_num)
      linarith
    have hcos_pos : 0 < Real.cos (1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hval : ellipticU 1 0 (deriv E₀ 0 / deriv P₀ 0) (1 / 2) +
        ellipticLambda 1 0 (deriv E₀ 0) (deriv P₀ 0) (1 / 2) =
        (Real.sin (1 / 2) - 8) / Real.cos (1 / 2) := by
      have hcos_pos' : 0 < Real.cos (ellipticAngle 1 0 (deriv E₀ 0 / deriv P₀ 0) (1 / 2)) := by
        rw [ellipticAngle_apply, ellipticFreq_apply, hα, hβ]
        simpa using hcos_pos
      rw [ellipticU_apply, ellipticLambda_eq_div_cos hcos_pos', ellipticAngle_apply,
        ellipticFreq_apply, hα, hβ]
      simp only [zero_div, zero_add, neg_zero, Real.arctan_zero, sub_zero,
        Real.tan_eq_sin_div_cos]
      norm_num
      field_simp [hcos_pos.ne']
      ring
    rw [hval]
    have hnum_lt : Real.sin (1 / 2) - 8 ≤ -(15 / 2 : ℝ) := by linarith
    have hfrac_le : (Real.sin (1 / 2) - 8) / Real.cos (1 / 2) ≤ -(15 / 2 : ℝ) / (337 / 384) := by
      calc (Real.sin (1 / 2) - 8) / Real.cos (1 / 2)
          ≤ -(15 / 2 : ℝ) / Real.cos (1 / 2) :=
              div_le_div_of_nonneg_right hnum_lt hcos_pos.le
        _ ≤ -(15 / 2 : ℝ) / (337 / 384) := by
              rw [div_le_div_iff₀ hcos_pos (by norm_num)]
              nlinarith
    linarith [show -(15 / 2 : ℝ) / (337 / 384) < -(1600 / 189 : ℝ) by norm_num]

/-! ### Printed Section 3.1 elliptic formula errata (`lines 390, 426, 431, 469, 471`) -/

/-- Printed elliptic pole time formula from `\eqref{Tminus}` (line 390) and $T_+$ (line 426),
which omits the square root around $K_\pm - \nu^2 / 4$ in the outer denominator. -/
def ellipticBlowupAngleTimePrinted (K ν u₀ : ℝ) : ℝ :=
  (Real.pi / 2 - Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)) / (K - ν ^ 2 / 4)

@[simp]
theorem ellipticBlowupAngleTimePrinted_apply (K ν u₀ : ℝ) :
    ellipticBlowupAngleTimePrinted K ν u₀ =
      (Real.pi / 2 - Real.arctan ((u₀ + ν / 2) / ellipticFreq K ν)) / (K - ν ^ 2 / 4) := by rfl

/-- Refutation of printed `\eqref{Tminus}` (line 390) and $T_+$ (line 426): for both $K = 1/4,
\nu = 0$ and $K = 1, \nu = 1$, the printed denominator $K - \nu^2 / 4$ misses the $\pi / 2$ pole
of `ellipticAngle` (and does not vanish `Real.cos`). -/
theorem not_vanish_ellipticAngle_at_printed_T :
    Real.cos (ellipticAngle (1 / 4) 0 0 (ellipticBlowupAngleTimePrinted (1 / 4) 0 0)) ≠ 0 ∧
    ellipticAngle 1 1 0 (ellipticBlowupAngleTimePrinted 1 1 0) ≠ Real.pi / 2 := by
  have h1 : ellipticAngle (1 / 4) 0 0 (ellipticBlowupAngleTimePrinted (1 / 4) 0 0) = Real.pi := by
    rw [ellipticAngle_apply, ellipticBlowupAngleTimePrinted, ellipticFreq_apply]
    have hrt : √((1 / 4 : ℝ) - 0 ^ 2 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) - 0 ^ 2 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt]
    simp only [zero_div, Real.arctan_zero, sub_zero, sq, mul_zero, add_zero]
    field_simp
    ring
  refine ⟨by rw [h1, Real.cos_pi]; norm_num, ?_⟩
  rw [ellipticAngle_apply, ellipticBlowupAngleTimePrinted, ellipticFreq_apply]
  have hω : √((1 : ℝ) - 1 ^ 2 / 4) = √(3 / 4) := by norm_num
  have hω_pos : 0 < √(3 / 4 : ℝ) := by positivity
  have hlt : Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  have hdiff_pos : 0 < Real.pi / 2 - Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4)) :=
    sub_pos.2 hlt
  have hne : √(3 / 4 : ℝ) ≠ 3 / 4 := by
    intro heq
    have := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  intro heq
  rw [hω] at heq
  have hmul : √(3 / 4 : ℝ) * ((Real.pi / 2 - Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4))) /
      ((1 : ℝ) - 1 ^ 2 / 4)) =
      Real.pi / 2 - Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4)) := by linarith
  have h14 : (1 : ℝ) - 1 ^ 2 / 4 = 3 / 4 := by norm_num
  rw [h14] at hmul
  have hrat : √(3 / 4 : ℝ) / (3 / 4) = 1 := by
    have hmul' : (√(3 / 4 : ℝ) / (3 / 4)) *
        (Real.pi / 2 - Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4))) =
        1 * (Real.pi / 2 - Real.arctan ((0 + (1 : ℝ) / 2) / √(3 / 4))) := by linarith
    exact mul_right_cancel₀ hdiff_pos.ne' hmul'
  exact hne ((div_eq_one_iff_eq (by norm_num)).1 hrat)

/-- Printed RHS factor from line 431 (and line 469), omitting $\beta \cos \varphi_\pm(\theta)$
in the denominator. -/
def ellipticPsiPlusPrintedFactor (K ν α β θ : ℝ) : ℝ :=
  Real.exp (ν * θ / 2) / √(((α / β + ν / 2) / ellipticFreq K ν) ^ 2 + 1) * ellipticF K ν α β θ

/-- Refutation of line 431 (and line 469): at $K = 1, \nu = 0, \alpha = 0, \beta = -1/2,
\theta = 0$, $u_+(0) + \lambda_+(0) = -2 \ne 1 =$ `ellipticPsiPlusPrintedFactor 1 0 0 (-1/2) 0`. -/
theorem not_eq_ellipticPsiPlusPrintedFactor :
    ellipticU 1 0 0 0 + ellipticLambda 1 0 0 (-1 / 2) 0 ≠
      ellipticPsiPlusPrintedFactor 1 0 0 (-1 / 2) 0 := by
  rw [ellipticU_zero (by norm_num), ellipticLambda_zero, ellipticPsiPlusPrintedFactor,
    ellipticF_zero, ellipticFreq_apply]
  norm_num

/-- Printed `Remark 2.1` Hill-denominator function from line 471, missing the factor $K_-$ in
$2 K_- \beta$ and the factor $2$ in the denominator $2 \widetilde{K}_-$. -/
def ellipticFMinusPrinted (K ν α β θ : ℝ) : ℝ :=
  1 - α + ((ν * α + 2 * β) / ellipticFreq K ν * Real.sin (ellipticFreq K ν * θ) +
    α * Real.cos (ellipticFreq K ν * θ)) * Real.exp (-(ν * θ / 2))

/-- Refutation of `Remark 2.1` (line 471): for $K_- = 1/4, \nu = 0, \alpha = 0, \beta = -1$,
`ellipticFMinusPrinted` disagrees with both the exact factor `ellipticF` at $\theta = \pi$
($-3 \ne 1/2$) and its $\theta = 0$ derivative ($-2 \ne -1/4$). -/
theorem not_eq_ellipticFMinusPrinted :
    ellipticFMinusPrinted (1 / 4) 0 0 (-1) Real.pi ≠ ellipticF (1 / 4) 0 0 (-1) Real.pi ∧
    deriv (ellipticFMinusPrinted (1 / 4) 0 0 (-1)) 0 ≠
      deriv (ellipticF (1 / 4) 0 0 (-1)) 0 := by
  have hfreq : ellipticFreq (1 / 4) 0 = 1 / 2 := by
    rw [ellipticFreq_apply, show (1 / 4 : ℝ) - 0 ^ 2 / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  constructor
  · rw [ellipticFMinusPrinted, ellipticF_apply, hfreq]
    have harg : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · have harg : HasDerivAt (fun θ : ℝ ↦ (1 / 2 : ℝ) * θ) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have hsin : HasDerivAt (fun θ ↦ Real.sin ((1 / 2 : ℝ) * θ)) (Real.cos 0 * (1 / 2)) 0 :=
      ((Real.hasDerivAt_sin ((1 / 2 : ℝ) * 0)).comp 0 harg).congr_of_eventuallyEq
        (.of_forall fun θ ↦ rfl) |>.congr_deriv (by simp)
    have hd_prt : HasDerivAt (ellipticFMinusPrinted (1 / 4) 0 0 (-1)) (-2 : ℝ) 0 := by
      have hfun : ellipticFMinusPrinted (1 / 4) 0 0 (-1) =
          fun θ ↦ 1 + (-4 : ℝ) * Real.sin ((1 / 2 : ℝ) * θ) := funext fun θ ↦ by
        rw [ellipticFMinusPrinted, hfreq]
        have hexp : Real.exp (-(0 * θ / 2)) = 1 := by simp
        rw [hexp]; ring
      rw [hfun]
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsin.const_mul (-4 : ℝ))).congr_deriv
        (by norm_num)
    have hd_true : HasDerivAt (ellipticF (1 / 4) 0 0 (-1)) (-(1 / 4) : ℝ) 0 := by
      have hfun : ellipticF (1 / 4) 0 0 (-1) =
          fun θ ↦ 1 + (-(1 / 2) : ℝ) * Real.sin ((1 / 2 : ℝ) * θ) := funext fun θ ↦ by
        rw [ellipticF_apply, hfreq]
        have hexp : Real.exp (-(0 * θ / 2)) = 1 := by simp
        rw [hexp]; ring
      rw [hfun]
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsin.const_mul (-(1 / 2) : ℝ))).congr_deriv
        (by norm_num)
    rw [hd_prt.deriv, hd_true.deriv]
    norm_num

end Papers.arxiv_2103_11685

end

end
