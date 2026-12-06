module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.MajorArcAnalysis

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier Analysis of the Singular Slice Integral and Positivity of Constants

Rescaling, Fubini slicing `(6.10)`, Fourier inversion `(6.11)`, Lipschitz continuity
`Lemma 6.1`, positivity `(6.16)` of singular constants, and the truncation note counterexample
for `(6.9)` in Constantinos Poulias, *Diophantine Inequalities of Fractional Degree*,
*Mathematika* (2021), `arXiv:2107.14536v1`, proved under standard Lean axioms:

1. **Rescaling and unit-scale integrability**: `oscApprox_mul_rpow_neg`,
   `integrable_prod_oscApprox_unit`, and `integrable_norm_mul_prod_oscApprox_unit`.
2. **Fubini slicing `(6.10)`**: `prod_oscApprox_eq_fourier_singularSliceIntegral` expressing
   $\prod_{i=1}^s \upsilon(\lambda_i \alpha; P)$ as the scaled Fourier transform of
   `singularSliceIntegral θ lam`.
3. **Fourier inversion `(6.11)`**: `singularSliceIntegral_eq_fourierInv_unit` and
   `singularSliceIntegral_eq_fourierInv` recovering $\Psi_0(\widetilde{\beta})$ via
   `Continuous.fourierInv_fourier_eq`.
4. **Lemma 6.1**: `abs_singularSliceIntegral_sub_zero_le` and
   `abs_singularSliceIntegral_sub_zero_lt_bound` establishing $|\Psi_0(\widetilde{\beta}) -
   \Psi_0(0)| \ll |\widetilde{\beta}|$.
5. **Positivity `(6.16)`**: `singularConstC_pos` and `singularIntegralFactor_pos` when
   the signs $\sigma_i$ are not all equal.
6. **Truncation counterexample for `(6.9)`**: `not_truncatedSingularSlice_lipschitz`
   and `truncatedSingularSlice_counterexample_concrete` showing that `[0, |\lambda_s|]`-truncated
   `truncatedSingularSlice` fails Lemma 6.1 for negative $\widetilde{\beta}$.

## Main declarations

- `Papers.arxiv_2107_14536.oscApprox_mul_rpow_neg`,
  `Papers.arxiv_2107_14536.integrable_prod_oscApprox_unit`,
  `Papers.arxiv_2107_14536.integrable_norm_mul_prod_oscApprox_unit`.
- `Papers.arxiv_2107_14536.prod_oscApprox_eq_fourier_singularSliceIntegral`.
- `Papers.arxiv_2107_14536.singularSliceIntegral_eq_fourierInv_unit`,
  `Papers.arxiv_2107_14536.singularSliceIntegral_eq_fourierInv`.
- `Papers.arxiv_2107_14536.abs_singularSliceIntegral_sub_zero_le`,
  `Papers.arxiv_2107_14536.abs_singularSliceIntegral_sub_zero_lt_bound`.
- `Papers.arxiv_2107_14536.singularConstC_pos`,
  `Papers.arxiv_2107_14536.singularIntegralFactor_pos`.
- `Papers.arxiv_2107_14536.not_truncatedSingularSlice_lipschitz`,
  `Papers.arxiv_2107_14536.truncatedSingularSlice_counterexample_concrete`.

## Source correspondence

- `main.tex` (`\label{eq2.6.7}`–`\label{eq2.6.11}`,
  `\label{lemma2.6.1}`, `\label{eq2.6.16}`, `\label{eq2.6.9}`).

## Formalization notes

See `README.md#formalization-notes` and `not_truncatedSingularSlice_lipschitz` regarding the
`[0, |\lambda_s|]` truncation in `(6.9)` versus the untruncated slice integral
`singularSliceIntegral`.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators FourierTransform Topology

/-! ### Part 1: Rescaling and Unit-Scale Integrability -/

private lemma measurableSet_singularSliceDomain {s : ℕ} (hs : 1 ≤ s) (lam : Fin s → ℝ)
    (βtilde : ℝ) : MeasurableSet (singularSliceDomain lam βtilde) := by
  rw [singularSliceDomain_of_one_le hs]
  have h1 : IsClosed {β : Fin (s - 1) → ℝ |
      ∀ i : Fin (s - 1), β i ∈ Set.Icc 0 |lam ⟨i.val, by omega⟩|} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i : Fin (s - 1) ↦ isClosed_Icc.preimage (continuous_apply i)
  have h2 : IsClosed {β : Fin (s - 1) → ℝ |
      βtilde - ∑ i : Fin (s - 1),
        signCoeff (lam ⟨s - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i ∈
      Set.Icc 0 |lam ⟨s - 1, by omega⟩|} :=
    isClosed_Icc.preimage (by fun_prop)
  exact (h1.inter h2).measurableSet

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (A : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (r : ℝ) : (∏ i ∈ A, f i) ^ r = ∏ i ∈ A, f i ^ r := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow (hf a (Finset.mem_insert_self a S))
      (Finset.prod_nonneg hS0), ih hS0, Finset.prod_insert ha]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (A : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ A, 0 ≤ f i) (hfg : ∀ i ∈ A, f i ≤ g i) : ∏ i ∈ A, f i ≤ ∏ i ∈ A, g i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS0 : ∀ i ∈ S, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a S))
      (ih hS0 fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)) (Finset.prod_nonneg hS0)
      ((hf a (Finset.mem_insert_self a S)).trans (hfg a (Finset.mem_insert_self a S)))

private lemma stdExp_sum {ι : Type*} (A : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ A, f i) = ∏ i ∈ A, CircleMethod.stdExp (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

private lemma oscApprox_eq_mul_integral_unit (θ : ℝ) {P : ℝ} (hP : 0 < P) (β : ℝ) :
    oscApprox θ P β = (P : ℂ) * ∫ t in (0 : ℝ)..1, CircleMethod.stdExp (β * P ^ θ * t ^ θ) := by
  rw [oscApprox_def]
  have hsc := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (f := fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ θ)) P
  rw [mul_zero, mul_one, Complex.real_smul] at hsc; rw [← hsc]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht; rw [Real.mul_rpow hP.le ht.1, mul_assoc]

/-- Rescaling identity `oscApprox θ P (u * P ^ (-θ)) = P * oscApprox θ 1 u` for $\theta > 0$
and $P > 0$. -/
theorem oscApprox_mul_rpow_neg {θ P : ℝ} (_hθ : 0 < θ) (hP : 0 < P) (u : ℝ) :
    oscApprox θ P (u * P ^ (-θ)) = P * oscApprox θ 1 u := by
  rw [oscApprox_eq_mul_integral_unit θ hP, oscApprox_def]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_assoc u (P ^ (-θ)) (P ^ θ), ← Real.rpow_add hP, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Integrability of $\alpha \mapsto \prod_{i=1}^s \upsilon(\lambda_i \alpha; 1)$ on $\mathbb{R}$
for $\theta > 1$, $s > \theta$, and $\lambda_i \ne 0$. -/
theorem integrable_prod_oscApprox_unit {s : ℕ} {θ : ℝ} (hθ : 1 < θ) (hs : θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    Integrable (fun α : ℝ ↦ ∏ i : Fin s, oscApprox θ 1 (lam i * α)) :=
  integrable_prod_oscApprox hθ hs hlam zero_le_one

private lemma integrableOn_abs_rpow_ge_one {r : ℝ} (hr : r < -1) :
    IntegrableOn (fun α : ℝ ↦ |α| ^ r) {α : ℝ | (1 : ℝ) ≤ |α|} := by
  have hi : Integrable ((Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ x ^ r)) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_Ioi_rpow_of_lt hr one_pos)
  have heq : ∀ α : ℝ,
      (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ x ^ r) α +
        (Set.Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ x ^ r) (-α) =
      ({α : ℝ | (1 : ℝ) < |α|} : Set ℝ).indicator (fun α : ℝ ↦ |α| ^ r) α := fun α ↦ by
    rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · by_cases hm : 1 < -α
      · simp [hm, show ¬(1 < α) by linarith, abs_of_neg hlt]
      · simp [hm, show ¬(1 < α) by linarith, abs_of_neg hlt]
    · simp
    · by_cases hm : 1 < α
      · simp [hm, show ¬(1 < -α) by linarith, abs_of_pos hgt]
      · simp [hm, show ¬(1 < -α) by linarith, abs_of_pos hgt]
  have h1 : IntegrableOn (fun α : ℝ ↦ |α| ^ r) {α : ℝ | (1 : ℝ) < |α|} :=
    (integrable_indicator_iff (isOpen_lt continuous_const continuous_abs).measurableSet).mp
      ((hi.add hi.comp_neg).congr (Filter.Eventually.of_forall fun α ↦ by
        rw [Pi.add_apply]; exact heq α))
  refine h1.congr_set_ae ?_
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({1, -1} : Set ℝ)).measure_zero volume)]
    with α hα
  exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq1 ↦ hα (by
    rcases (abs_eq zero_le_one).mp heq1.symm with rfl | rfl <;> simp), le_of_lt⟩

/-- Integrability of $\alpha \mapsto |\alpha| \cdot \|\prod_{i=1}^s \upsilon(\lambda_i \alpha; 1)\|$
on $\mathbb{R}$ for $\theta > 2$, $s > 2\theta$, and $\lambda_i \ne 0$. -/
theorem integrable_norm_mul_prod_oscApprox_unit {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    Integrable (fun α : ℝ ↦ |α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ; have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hr : 1 - (s : ℝ) / θ < -1 := by
    have : 2 < (s : ℝ) / θ := (lt_div_iff₀ hθ0).mpr (by linarith); linarith
  obtain ⟨C₀, hC₀, hosc⟩ := norm_oscApprox_le hθ1
  set M : ℝ := ∏ i : Fin s, C₀ * |lam i| ^ (-(1 / θ))
  have hdom1 : Integrable ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  have hdom2 : Integrable (({α : ℝ | (1 : ℝ) ≤ |α|} : Set ℝ).indicator
      (fun α ↦ M * |α| ^ (1 - (s : ℝ) / θ))) :=
    (integrable_indicator_iff (isClosed_le continuous_const continuous_abs).measurableSet).mpr
      ((integrableOn_abs_rpow_ge_one hr).const_mul M)
  have hcont : Continuous (fun α : ℝ ↦ |α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖) :=
    continuous_abs.mul (Continuous.norm (continuous_finsetProd Finset.univ fun i _ ↦
      (continuous_oscApprox θ zero_le_one).comp (continuous_const.mul continuous_id)))
  refine (hdom1.add hdom2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg α) (norm_nonneg _)), Pi.add_apply]
  rcases le_or_gt 1 |α| with hα | hα
  · have hα_pos : 0 < |α| := lt_of_lt_of_le zero_lt_one hα
    have hprod : ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖ ≤ M * |α| ^ (-((s : ℝ) / θ)) := by
      rw [norm_prod]
      refine (finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
        (g := fun i ↦ C₀ * |lam i| ^ (-(1 / θ)) * |α| ^ (-(1 / θ))) fun i _ ↦ ?_).trans_eq ?_
      · refine ((hosc zero_le_one (mul_ne_zero (hlam i) (abs_pos.mp hα_pos))).1).trans ?_
        rw [mul_assoc, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]; congr 2; ring
    have hle : |α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖ ≤
        M * |α| ^ (1 - (s : ℝ) / θ) := by
      refine (mul_le_mul_of_nonneg_left hprod hα_pos.le).trans_eq ?_
      calc _ = M * (|α| ^ (1 : ℝ) * |α| ^ (-((s : ℝ) / θ))) := by rw [Real.rpow_one]; ring
        _ = M * |α| ^ (1 - (s : ℝ) / θ) := by rw [← Real.rpow_add hα_pos, sub_eq_add_neg]
    refine hle.trans ?_; rw [indicator_of_mem (show α ∈ {α : ℝ | (1 : ℝ) ≤ |α|} from hα)]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · have hprod : ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖ ≤ 1 := by
      rw [norm_prod]; exact (finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_oscApprox_le_self θ zero_le_one _)).trans_eq (by simp)
    refine (show |α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖ ≤ 1 by
      nlinarith [abs_nonneg α, norm_nonneg (∏ i : Fin s, oscApprox θ 1 (lam i * α))]).trans ?_
    rw [indicator_of_mem (abs_le.mp hα.le)]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) _)

/-! ### Part 2: Fubini Slicing Identity `(6.10)` -/

private lemma oscApprox_eq_integral_Ioc_rpow {θ P : ℝ} (hθ : 1 < θ) (hP : 0 < P)
    {c : ℝ} (hc : c ≠ 0) (α : ℝ) :
    oscApprox θ P (c * α) =
      (((P / θ) * |c| ^ (-(1 / θ)) : ℝ) : ℂ) *
        ∫ β : ℝ, (Set.Ioc 0 |c|).indicator (fun u : ℝ ↦
          ((u ^ (1 / θ - 1) : ℝ) : ℂ) *
            CircleMethod.stdExp (α * P ^ θ * signCoeff c * u)) β := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ; have hc_pos : 0 < |c| := abs_pos.mpr hc
  let f : ℝ → ℝ := fun t ↦ |c| * t ^ θ; let f' : ℝ → ℝ := fun t ↦ |c| * θ * t ^ (θ - 1)
  let g : ℝ → ℂ := fun u ↦
    ((u ^ (1 / θ - 1) : ℝ) : ℂ) * CircleMethod.stdExp (α * P ^ θ * signCoeff c * u)
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Ioo 0 1) t :=
    fun t ht ↦ ((Real.hasDerivAt_rpow_const
      (Or.inl ht.1.ne')).const_mul |c|).hasDerivWithinAt.congr_deriv (by dsimp [f']; ring)
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have hpow := congrArg (fun x : ℝ ↦ x ^ (1 / θ)) (mul_left_cancel₀ hc_pos.ne' h12)
    rwa [← Real.rpow_mul ht₁.1.le, ← Real.rpow_mul ht₂.1.le,
      mul_one_div_cancel hθ0.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hf_img : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 |c| := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo]; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mul_pos hc_pos (Real.rpow_pos_of_pos ht0 θ),
        (mul_lt_mul_of_pos_left (Real.rpow_lt_one ht0.le ht1 hθ0) hc_pos).trans_eq (mul_one _)⟩
    · rintro ⟨hu0, hu_lt⟩
      refine ⟨(u / |c|) ^ (1 / θ), ⟨Real.rpow_pos_of_pos (div_pos hu0 hc_pos) _,
        Real.rpow_lt_one (div_pos hu0 hc_pos).le ((div_lt_one hc_pos).mpr hu_lt)
          (by positivity)⟩, ?_⟩
      dsimp [f]; rw [← Real.rpow_mul (div_pos hu0 hc_pos).le, one_div_mul_cancel hθ0.ne',
        Real.rpow_one, mul_div_cancel₀ _ hc_pos.ne']
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hf_deriv hf_inj g
  rw [hf_img] at hjac
  have hcongr_t : Set.EqOn (fun t : ℝ ↦ |f' t| • g (f t))
      (fun t : ℝ ↦ ((θ * |c| ^ (1 / θ) : ℝ) : ℂ) *
        CircleMethod.stdExp (c * α * P ^ θ * t ^ θ)) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; have ht0 := ht.1
    rw [abs_of_pos (mul_pos (mul_pos hc_pos hθ0) (Real.rpow_pos_of_pos ht0 _)), Complex.real_smul]
    dsimp [f, f', g]
    have hcoeff : |c| * θ * t ^ (θ - 1) * (|c| * t ^ θ) ^ (1 / θ - 1) = θ * |c| ^ (1 / θ) := by
      rw [Real.mul_rpow hc_pos.le (Real.rpow_pos_of_pos ht0 θ).le, ← Real.rpow_mul ht0.le]
      have hc1 : |c| * |c| ^ (1 / θ - 1) = |c| ^ (1 / θ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one |c|]
        rw [← Real.rpow_add hc_pos]; ring_nf
      have ht1 : t ^ (θ - 1) * t ^ (θ * (1 / θ - 1)) = 1 := by
        rw [← Real.rpow_add ht0,
          show θ - 1 + θ * (1 / θ - 1) = 0 by field_simp [hθ0.ne']; ring, Real.rpow_zero]
      calc _ = θ * (|c| * |c| ^ (1 / θ - 1)) * (t ^ (θ - 1) * t ^ (θ * (1 / θ - 1))) := by ring
        _ = θ * |c| ^ (1 / θ) := by rw [hc1, ht1, mul_one]
    have hphase : α * P ^ θ * signCoeff c * (|c| * t ^ θ) = c * α * P ^ θ * t ^ θ := by
      calc _ = (signCoeff c * |c|) * α * P ^ θ * t ^ θ := by ring
        _ = c * α * P ^ θ * t ^ θ := by rw [signCoeff_mul_abs c]
    rw [← mul_assoc, ← Complex.ofReal_mul, hcoeff, hphase]
  have hIoo_01 : ∫ t in Set.Ioo (0 : ℝ) 1, |f' t| • g (f t) =
      ((θ * |c| ^ (1 / θ) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, CircleMethod.stdExp (c * α * P ^ θ * t ^ θ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr_t, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hIoo_01] at hjac
  rw [integral_indicator measurableSet_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc.symm, hjac,
    oscApprox_eq_mul_integral_unit θ hP (c * α), ← mul_assoc, ← Complex.ofReal_mul]
  exact congrArg (· * _) (congrArg Complex.ofReal (by
    calc P = P / θ * θ * 1 := by field_simp [hθ0.ne']
      _ = P / θ * θ * (|c| ^ (-(1 / θ)) * |c| ^ (1 / θ)) := by
          rw [← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero]
      _ = (P / θ) * |c| ^ (-(1 / θ)) * (θ * |c| ^ (1 / θ)) := by ring))

private lemma integrable_Ioc_rpow (M : ℝ) {r : ℝ} (hr : -1 < r) :
    Integrable ((Set.Ioc 0 M).indicator (fun u : ℝ ↦ u ^ r)) :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) hr).1

private lemma integrable_indicator_Ioc_rpow_mul_stdExp {θ : ℝ} (hθ : 1 < θ) (M ω : ℝ) :
    Integrable ((Set.Ioc 0 M).indicator (fun u : ℝ ↦
      ((u ^ (1 / θ - 1) : ℝ) : ℂ) * CircleMethod.stdExp (ω * u))) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  refine (integrable_Ioc_rpow M (by linarith [one_div_pos.mpr hθ0] : -1 < 1 / θ - 1)).mono'
    (Measurable.indicator (by fun_prop) measurableSet_Ioc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Ioc 0 M
  · rw [indicator_of_mem hu, indicator_of_mem hu, norm_mul, CircleMethod.norm_stdExp, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.1.le _)]
  · simp [hu]

private lemma integrable_mul_prod {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] [RCLike 𝕜]
    {f : α → 𝕜} {g : β → 𝕜} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β ↦ f p.1 * g p.2) (μ.prod ν) := by
  refine ⟨hf.1.comp_fst.mul hg.1.comp_snd, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc ∫⁻ p : α × β, ‖f p.1 * g p.2‖ₑ ∂μ.prod ν
      = ∫⁻ p : α × β, ‖f p.1‖ₑ * ‖g p.2‖ₑ ∂μ.prod ν := lintegral_congr fun _ ↦ eNorm_mul _ _
    _ = (∫⁻ x : α, ‖f x‖ₑ ∂μ) * ∫⁻ y : β, ‖g y‖ₑ ∂ν :=
        MeasureTheory.lintegral_prod_mul hf.aemeasurable.eNorm hg.aemeasurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hf.2 hg.2

private lemma integrable_fin_prod_volume {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (m : ℕ) (f : Fin m → ℝ → 𝕜), (∀ i, Integrable (f i)) →
      Integrable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, f i (x i))
  | 0, _, _ => by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const _
  | k + 1, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hprod := integrable_mul_prod (hf 0)
        (integrable_fin_prod_volume k (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
      have hrew : (fun p : ℝ × (Fin k → ℝ) ↦ ∏ i : Fin (k + 1), f i (e.symm p i)) =
          fun p : ℝ × (Fin k → ℝ) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
        ext p; rw [Fin.prod_univ_succ]; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← hrew, ← Measure.volume_eq_prod] at hprod
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hprod

private lemma integrable_shear_prod {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {gL : ℝ → 𝕜} {gj : Fin m → ℝ → 𝕜} {S : (Fin m → ℝ) → ℝ}
    (hgL_int : Integrable gL) (hgL_meas : Measurable gL)
    (hgj_int : ∀ j, Integrable (gj j)) (hgj_meas : ∀ j, Measurable (gj j))
    (hS_meas : Measurable S) :
    Integrable (fun p : (Fin m → ℝ) × ℝ ↦ gL (p.2 - S p.1) * ∏ j : Fin m, gj j (p.1 j)) := by
  have hmeas : Measurable (fun p : (Fin m → ℝ) × ℝ ↦
      gL (p.2 - S p.1) * ∏ j : Fin m, gj j (p.1 j)) :=
    (hgL_meas.comp (measurable_snd.sub (hS_meas.comp measurable_fst))).mul
      (Finset.measurable_prod _ fun j _ ↦
        (hgj_meas j).comp ((measurable_pi_apply j).comp measurable_fst))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, Measure.volume_eq_prod,
    lintegral_prod _ hmeas.eNorm.aemeasurable]
  have hinner : ∀ y : Fin m → ℝ, ∫⁻ βtilde : ℝ, ‖gL (βtilde - S y) * ∏ j, gj j (y j)‖ₑ =
      (∫⁻ u : ℝ, ‖gL u‖ₑ) * ‖∏ j : Fin m, gj j (y j)‖ₑ := fun y ↦ by
    calc ∫⁻ βtilde : ℝ, ‖gL (βtilde - S y) * ∏ j, gj j (y j)‖ₑ
        = ∫⁻ u : ℝ, ‖gL u * ∏ j, gj j (y j)‖ₑ :=
          lintegral_sub_right_eq_self (fun u ↦ ‖gL u * ∏ j, gj j (y j)‖ₑ) (S y)
      _ = ∫⁻ u : ℝ, ‖gL u‖ₑ * ‖∏ j, gj j (y j)‖ₑ := lintegral_congr fun _ ↦ eNorm_mul _ _
      _ = (∫⁻ u : ℝ, ‖gL u‖ₑ) * ‖∏ j, gj j (y j)‖ₑ := lintegral_mul_const _ hgL_meas.eNorm
  simp_rw [hinner]
  have hmeas_prod : Measurable (fun y : Fin m → ℝ ↦ ‖∏ j : Fin m, gj j (y j)‖ₑ) :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (hgj_meas j).comp (measurable_pi_apply j)).eNorm
  rw [lintegral_const_mul _ hmeas_prod]
  exact ENNReal.mul_lt_top hgL_int.2 (integrable_fin_prod_volume m gj hgj_int).2

private lemma slice_indicator_eq_prod_Ioc {m : ℕ} {θ : ℝ} (hθ : 1 < θ)
    (lam : Fin (m + 1) → ℝ) (βtilde : ℝ) (y : Fin m → ℝ) :
    (singularSliceDomain lam βtilde).indicator (singularSliceIntegrand θ lam βtilde) y =
      (Set.Ioc 0 |lam (Fin.last m)|).indicator (fun v ↦ v ^ (1 / θ - 1))
        (βtilde - ∑ j : Fin m, signCoeff (lam (Fin.last m)) *
          signCoeff (lam j.castSucc) * y j) *
      ∏ j : Fin m, (Set.Ioc 0 |lam j.castSucc|).indicator (fun v ↦ v ^ (1 / θ - 1)) (y j) := by
  have hs1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hr_ne : 1 / θ - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt ((div_lt_one (zero_lt_one.trans hθ)).mpr hθ))
  by_cases hy : y ∈ singularSliceDomain lam βtilde
  · have hy' := hy; rw [singularSliceDomain_of_one_le hs1] at hy'
    have hind_last : (Set.Ioc 0 |lam (Fin.last m)|).indicator (fun v ↦ v ^ (1 / θ - 1))
        (βtilde - ∑ j : Fin m, signCoeff (lam (Fin.last m)) *
          signCoeff (lam j.castSucc) * y j) =
        (βtilde - ∑ j : Fin m, signCoeff (lam (Fin.last m)) *
          signCoeff (lam j.castSucc) * y j) ^ (1 / θ - 1) := by
      by_cases h0 : βtilde - ∑ j : Fin m,
          signCoeff (lam (Fin.last m)) * signCoeff (lam j.castSucc) * y j = 0
      · rw [h0, indicator_of_notMem Set.left_notMem_Ioc, Real.zero_rpow hr_ne]
      · exact indicator_of_mem (⟨lt_of_le_of_ne hy'.2.1 (Ne.symm h0), hy'.2.2⟩ :
          _ ∈ Set.Ioc 0 |lam (Fin.last m)|) _
    have hind_j : ∀ j : Fin m, (Set.Ioc 0 |lam j.castSucc|).indicator
        (fun v ↦ v ^ (1 / θ - 1)) (y j) = (y j) ^ (1 / θ - 1) := fun j ↦ by
      by_cases h0 : y j = 0
      · rw [h0, indicator_of_notMem Set.left_notMem_Ioc, Real.zero_rpow hr_ne]
      · exact indicator_of_mem (⟨lt_of_le_of_ne (hy'.1 j).1 (Ne.symm h0), (hy'.1 j).2⟩ :
          _ ∈ Set.Ioc 0 |lam j.castSucc|) _
    rw [hind_last, indicator_of_mem hy, singularSliceIntegrand_of_one_le hs1,
      finset_prod_rpow_of_nonneg Finset.univ (fun j _ ↦ (hy'.1 j).1)]
    simp_rw [hind_j]; rfl
  · rw [indicator_of_notMem hy]
    rw [singularSliceDomain_of_one_le hs1] at hy
    change ¬ ((∀ i : Fin m, y i ∈ Set.Icc 0 |lam i.castSucc|) ∧
      βtilde - ∑ i : Fin m,
          signCoeff (lam (Fin.last m)) * signCoeff (lam i.castSucc) * y i ∈
        Set.Icc 0 |lam (Fin.last m)|) at hy
    rw [not_and_or] at hy
    rcases hy with hnot_box | hnot_last
    · push Not at hnot_box; obtain ⟨j₀, hj₀⟩ := hnot_box
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀)
        (indicator_of_notMem (fun hm : y j₀ ∈ Set.Ioc 0 |lam j₀.castSucc| ↦
          hj₀ ⟨hm.1.le, hm.2⟩) _), mul_zero]
    · rw [indicator_of_notMem (fun hm : βtilde - ∑ j : Fin m, signCoeff (lam (Fin.last m)) *
          signCoeff (lam j.castSucc) * y j ∈ Set.Ioc 0 |lam (Fin.last m)| ↦
        hnot_last ⟨hm.1.le, hm.2⟩), zero_mul]

/-- Fubini slicing identity `(6.10)` expressing
$\prod_{i=1}^s \upsilon(\lambda_i \alpha; P)$ as the scaled Fourier transform of
`singularSliceIntegral θ lam`. -/
theorem prod_oscApprox_eq_fourier_singularSliceIntegral {s : ℕ} (hs : 1 ≤ s) {θ : ℝ}
    (hθ : 1 < θ) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {P : ℝ} (hP : 0 ≤ P) (α : ℝ) :
    ∏ i : Fin s, oscApprox θ P (lam i * α) =
      (((P / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ)) : ℝ) : ℂ) *
        ∫ βtilde : ℝ, (singularSliceIntegral θ lam βtilde : ℂ) *
          CircleMethod.stdExp (α * P ^ θ * signCoeff (lam ⟨s - 1, by omega⟩) * βtilde) := by
  rcases eq_or_lt_of_le hP with rfl | hPpos
  · have hs0 : s ≠ 0 := by omega
    rw [show (0 / θ) ^ s = 0 by simp [hs0], zero_mul, Complex.ofReal_zero, zero_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hs⟩ : Fin s))
      (by rw [oscApprox_def, intervalIntegral.integral_same])
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hs1 : 1 ≤ m + 1 := Nat.succ_pos m
  let g : Fin (m + 1) → ℝ → ℂ := fun i u ↦
    (Set.Ioc 0 |lam i|).indicator (fun v : ℝ ↦
      ((v ^ (1 / θ - 1) : ℝ) : ℂ) *
        CircleMethod.stdExp (α * P ^ θ * signCoeff (lam i) * v)) u
  have hg_int : ∀ i, Integrable (g i) :=
    fun i ↦ integrable_indicator_Ioc_rpow_mul_stdExp hθ |lam i| (α * P ^ θ * signCoeff (lam i))
  have hg_meas : ∀ i, Measurable (g i) :=
    fun i ↦ Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hprod_osc : ∏ i : Fin (m + 1), oscApprox θ P (lam i * α) =
      (((P / θ) ^ (m + 1) * |∏ i : Fin (m + 1), lam i| ^ (-(1 / θ)) : ℝ) : ℂ) *
        ∏ i : Fin (m + 1), ∫ u : ℝ, g i u := by
    simp_rw [fun i ↦ oscApprox_eq_integral_Ioc_rpow hθ hPpos (hlam i) α, Finset.prod_mul_distrib]
    congr 1; rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.abs_prod,
      finset_prod_rpow_of_nonneg Finset.univ (fun i _ ↦ abs_nonneg (lam i))]
  rw [hprod_osc]; congr 1
  rw [← MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i u ↦ g i u)]
  let last : Fin (m + 1) := Fin.last m
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) last
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) last
  have hint_prod := integrable_mul_prod (hg_int last)
    (integrable_fin_prod_volume m (fun j ↦ g j.castSucc) (fun j ↦ hg_int j.castSucc))
  have hrew1 : ∫ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), g i (x i) =
      ∫ y : Fin m → ℝ, ∫ u : ℝ, g last u * ∏ j : Fin m, g j.castSucc (y j) := by
    have hcomp : ∫ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), g i (x i) =
        ∫ p : ℝ × (Fin m → ℝ), ∏ i : Fin (m + 1), g i (e.symm p i) := by
      rw [Measure.volume_eq_prod]
      exact (hmp.symm.integral_comp' (fun x ↦ ∏ i : Fin (m + 1), g i (x i))).symm
    rw [hcomp]
    have hrew_p : (fun p : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1), g i (e.symm p i)) =
        fun p : ℝ × (Fin m → ℝ) ↦ g last p.1 * ∏ j : Fin m, g j.castSucc (p.2 j) := by
      ext p; rw [Fin.prod_univ_succAbove _ last]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, last]
    rw [hrew_p, Measure.volume_eq_prod]
    exact MeasureTheory.integral_prod_symm _ hint_prod
  rw [hrew1]
  let S : (Fin m → ℝ) → ℝ := fun y ↦
    ∑ j : Fin m, signCoeff (lam last) * signCoeff (lam j.castSucc) * y j
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  let F : (Fin m → ℝ) → ℝ → ℂ := fun y βtilde ↦
    g last (βtilde - S y) * ∏ j : Fin m, g j.castSucc (y j)
  have htrans : ∀ y : Fin m → ℝ,
      ∫ u : ℝ, g last u * ∏ j : Fin m, g j.castSucc (y j) = ∫ βtilde : ℝ, F y βtilde := fun y ↦
    (integral_sub_right_eq_self (fun u : ℝ ↦ g last u * ∏ j : Fin m, g j.castSucc (y j))
      (S y)).symm
  simp_rw [htrans]
  have hF_int := integrable_shear_prod (hg_int last) (hg_meas last) (fun j ↦ hg_int j.castSucc)
    (fun j ↦ hg_meas j.castSucc) hS_meas
  rw [MeasureTheory.integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun βtilde ↦ ?_)
  dsimp only
  have hg_split : ∀ (i : Fin (m + 1)) (u : ℝ), g i u =
      (((Set.Ioc 0 |lam i|).indicator (fun v ↦ v ^ (1 / θ - 1)) u : ℝ) : ℂ) *
        CircleMethod.stdExp (α * P ^ θ * signCoeff (lam i) * u) := fun i u ↦ by
    by_cases hu : u ∈ Set.Ioc 0 |lam i| <;> simp [g, hu]
  have hrew_y : ∀ y : Fin m → ℝ, F y βtilde =
      (((singularSliceDomain lam βtilde).indicator
        (singularSliceIntegrand θ lam βtilde) y : ℝ) : ℂ) *
        CircleMethod.stdExp (α * P ^ θ * signCoeff (lam last) * βtilde) := fun y ↦ by
    dsimp [F]
    rw [hg_split last (βtilde - S y)]
    simp_rw [hg_split _ (y _), Finset.prod_mul_distrib]
    have hphase : CircleMethod.stdExp (α * P ^ θ * signCoeff (lam last) * (βtilde - S y)) *
        ∏ j : Fin m, CircleMethod.stdExp (α * P ^ θ * signCoeff (lam j.castSucc) * y j) =
        CircleMethod.stdExp (α * P ^ θ * signCoeff (lam last) * βtilde) := by
      rw [← stdExp_sum, ← CircleMethod.stdExp_add]; congr 1; dsimp [S]
      rw [mul_sub, sub_add_eq_add_sub, add_sub_assoc]
      have hcancel : (∑ j : Fin m, α * P ^ θ * signCoeff (lam j.castSucc) * y j) -
          α * P ^ θ * signCoeff (lam last) *
            (∑ j : Fin m, signCoeff (lam last) * signCoeff (lam j.castSucc) * y j) = 0 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        calc _ = α * P ^ θ * (1 - signCoeff (lam last) ^ 2) *
              signCoeff (lam j.castSucc) * y j := by ring
          _ = 0 := by
              rw [signCoeff_sq_of_ne_zero (hlam last), sub_self, mul_zero, zero_mul, zero_mul]
      rw [hcancel, add_zero]
    rw [slice_indicator_eq_prod_Ioc hθ lam βtilde y, Complex.ofReal_mul, Complex.ofReal_prod,
      ← hphase]
    ring
  simp_rw [hrew_y, integral_mul_const]
  rw [integral_complex_ofReal]
  change ((∫ x : Fin (m + 1 - 1) → ℝ,
        (singularSliceDomain lam βtilde).indicator
          (singularSliceIntegrand θ lam βtilde) x : ℝ) : ℂ) *
      CircleMethod.stdExp (α * P ^ θ * signCoeff (lam last) * βtilde) = _
  rw [integral_indicator (measurableSet_singularSliceDomain hs1 lam βtilde),
    ← singularSliceIntegral_def]
  rfl

/-! ### Part 3: Fourier Inversion `(6.11)` -/

/-- Unit-scale Fourier inversion formula `(6.11)` at $P = 1$:
$\Psi_0(\widetilde{\beta}) = \theta^s |\lambda_1 \cdots \lambda_s|^{1/\theta}
\int_{-\infty}^\infty \Phi_1(\alpha) e(-\sigma_s \widetilde{\beta} \alpha)\,d\alpha$. -/
theorem singularSliceIntegral_eq_fourierInv_unit {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (βtilde : ℝ) :
    (singularSliceIntegral θ lam βtilde : ℂ) =
      ((θ ^ s * |∏ i : Fin s, lam i| ^ (1 / θ) : ℝ) : ℂ) *
        ∫ α : ℝ, (∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
          CircleMethod.stdExp (-signCoeff (lam ⟨s - 1,
            Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) *
            βtilde * α) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ; have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hs1 : 1 ≤ s := Nat.cast_pos (α := ℝ).mp (by linarith)
  set last : Fin s := ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩
  set σs : ℝ := signCoeff (lam last)
  have hσs_ne : σs ≠ 0 := by rcases lt_or_gt_of_ne (hlam last) with h | h <;> simp [σs, h]
  have hσs_sq : σs ^ 2 = 1 := signCoeff_sq_of_ne_zero (hlam last)
  have hσs_abs : |σs| = 1 := abs_signCoeff_of_ne_zero (hlam last)
  set c_prod : ℝ := (1 / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ))
  set c_inv : ℝ := θ ^ s * |∏ i : Fin s, lam i| ^ (1 / θ)
  have hc_mul : c_prod * c_inv = 1 := by
    calc c_prod * c_inv = ((1 / θ) ^ s * θ ^ s) * (|∏ i : Fin s, lam i| ^ (-(1 / θ)) *
            |∏ i : Fin s, lam i| ^ (1 / θ)) := by dsimp [c_prod, c_inv]; ring
      _ = 1 := by
          rw [← mul_pow, one_div_mul_cancel hθ0.ne', ← Real.rpow_add (abs_pos.mpr
            (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i)), neg_add_cancel, Real.rpow_zero,
            one_pow, mul_one]
  let f : ℝ → ℂ := fun t ↦ (singularSliceIntegral θ lam t : ℂ)
  have hF_eq : ∀ w : ℝ, 𝓕 f w =
      (c_inv : ℂ) * ∏ i : Fin s, oscApprox θ 1 (lam i * (-σs * w)) := fun w ↦ by
    have hslice := prod_oscApprox_eq_fourier_singularSliceIntegral hs1 hθ1 hlam zero_le_one
      (-σs * w)
    simp only [Real.one_rpow, mul_one] at hslice
    have hf_w : 𝓕 f w = ∫ t : ℝ, (singularSliceIntegral θ lam t : ℂ) *
        CircleMethod.stdExp
          (-σs * w * signCoeff (lam ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩) * t) := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [f]; rw [smul_eq_mul, Real.inner_apply, mul_comm]
      congr 2; rw [CircleMethod.stdExp_def]; congr 1
      have hre : -2 * Real.pi * (t * w) =
          2 * Real.pi * (-σs * w * signCoeff (lam ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩) * t) := by
        change -2 * Real.pi * (t * w) = 2 * Real.pi * (-σs * w * σs * t)
        calc -2 * Real.pi * (t * w) = 2 * Real.pi * (-(σs ^ 2) * t * w) := by rw [hσs_sq]; ring
          _ = 2 * Real.pi * (-σs * w * σs * t) := by ring
      calc (((-2 * Real.pi * (t * w) : ℝ) : ℂ) * Complex.I)
          = (((2 * Real.pi * (-σs * w *
              signCoeff (lam ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩) * t) : ℝ) : ℂ) *
              Complex.I) := by rw [hre]
        _ = 2 * (Real.pi : ℂ) * Complex.I *
              ((-σs * w * signCoeff (lam ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩) * t : ℝ) : ℂ) := by
            push_cast; ring
    rw [hf_w]
    have hmul := congrArg ((c_inv : ℂ) * ·) hslice
    rw [← mul_assoc, ← Complex.ofReal_mul, show c_inv * c_prod = 1 by linarith [hc_mul],
      Complex.ofReal_one, one_mul] at hmul
    exact hmul.symm
  have hF_int : Integrable (𝓕 f) := by
    rw [funext hF_eq]
    exact ((integrable_prod_oscApprox_unit hθ1 (by linarith) hlam).comp_mul_left'
      (neg_ne_zero.mpr hσs_ne)).const_mul _
  have hinv := congrFun ((Complex.continuous_ofReal.comp
    (continuous_singularSliceIntegral hθ hs hlam)).fourierInv_fourier_eq
    (integrable_singularSliceIntegral hθ hs hlam).ofReal hF_int) βtilde
  rw [Real.fourierInv_eq'] at hinv
  change (Complex.ofReal ∘ singularSliceIntegral θ lam) βtilde = _
  rw [← hinv]
  have hrew : (fun w : ℝ ↦
        Complex.exp (↑(2 * Real.pi * inner ℝ w βtilde) * Complex.I) •
          𝓕 (Complex.ofReal ∘ singularSliceIntegral θ lam) w) =
      fun w : ℝ ↦ (c_inv : ℂ) * ((∏ i : Fin s, oscApprox θ 1 (lam i * (-σs * w))) *
        CircleMethod.stdExp (βtilde * w)) := by
    ext w
    change Complex.exp (↑(2 * Real.pi * inner ℝ w βtilde) * Complex.I) • 𝓕 f w = _
    rw [hF_eq w, smul_eq_mul, Real.inner_apply]
    have hexp : Complex.exp (↑(2 * Real.pi * (w * βtilde)) * Complex.I) =
        CircleMethod.stdExp (βtilde * w) := by
      rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hrew, integral_const_mul]; congr 1
  have hsub := Measure.integral_comp_mul_left (fun α : ℝ ↦
    (∏ i : Fin s, oscApprox θ 1 (lam i * α)) * CircleMethod.stdExp (-σs * βtilde * α)) (-σs)
  rw [abs_inv, abs_neg, hσs_abs, inv_one, one_smul] at hsub; rw [← hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_); dsimp only; congr 2
  calc βtilde * w = σs ^ 2 * βtilde * w := by rw [hσs_sq, one_mul]
    _ = -σs * βtilde * (-σs * w) := by ring

/-- General Fourier inversion formula `(6.11)`:
$\Psi_0(\widetilde{\beta}) = (\theta / P)^s |\lambda_1 \cdots \lambda_s|^{1/\theta}
\int_{-\infty}^\infty \Phi(\alpha P^{-\theta}) e(-\sigma_s \widetilde{\beta} \alpha)\,d\alpha$
for $P > 0$. -/
theorem singularSliceIntegral_eq_fourierInv {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {P : ℝ} (hP : 0 < P)
    (βtilde : ℝ) :
    (singularSliceIntegral θ lam βtilde : ℂ) =
      (((θ / P) ^ s * |∏ i : Fin s, lam i| ^ (1 / θ) : ℝ) : ℂ) *
        ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * (α * P ^ (-θ)))) *
          CircleMethod.stdExp (-signCoeff (lam ⟨s - 1,
            Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) *
            βtilde * α) := by
  have hθ0 : 0 < θ := by linarith
  have hrew : (fun α : ℝ ↦ (∏ i : Fin s, oscApprox θ P (lam i * (α * P ^ (-θ)))) *
        CircleMethod.stdExp (-signCoeff (lam ⟨s - 1,
          Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) * βtilde * α)) =
      fun α : ℝ ↦ (P ^ s : ℂ) * ((∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
        CircleMethod.stdExp (-signCoeff (lam ⟨s - 1,
          Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) *
          βtilde * α)) := by
    ext α
    have hprod : ∏ i : Fin s, oscApprox θ P (lam i * (α * P ^ (-θ))) =
        (P ^ s : ℂ) * ∏ i : Fin s, oscApprox θ 1 (lam i * α) := by
      simp_rw [← mul_assoc, oscApprox_mul_rpow_neg hθ0 hP, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, mul_assoc]
  rw [hrew, integral_const_mul, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    show (θ / P) ^ s * |∏ i : Fin s, lam i| ^ (1 / θ) * P ^ s =
      θ ^ s * |∏ i : Fin s, lam i| ^ (1 / θ) by rw [div_pow]; field_simp [hP.ne']]
  exact singularSliceIntegral_eq_fourierInv_unit hθ hs hlam βtilde

/-! ### Part 4: Lipschitz Continuity of `singularSliceIntegral` (Lemma 6.1) -/

/-- Lemma 6.1 (`\label{lemma2.6.1}`) for `singularSliceIntegral`: when $\theta > 2$,
$s > 2\theta$, and $\lambda_i \ne 0$, there exists $C_0 > 0$ such that
$|\Psi_0(\widetilde{\beta}) - \Psi_0(0)| \le C_0 |\widetilde{\beta}|$ for all
$\widetilde{\beta} \in \mathbb{R}$. -/
theorem abs_singularSliceIntegral_sub_zero_le {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ βtilde : ℝ,
      |singularSliceIntegral θ lam βtilde - singularSliceIntegral θ lam 0| ≤ C₀ * |βtilde| := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ
  have hs1 : 1 ≤ s := Nat.cast_pos (α := ℝ).mp (by linarith)
  set last : Fin s := ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩
  set σs : ℝ := signCoeff (lam last)
  have hσs_abs : |σs| = 1 := abs_signCoeff_of_ne_zero (hlam last)
  set c_inv : ℝ := θ ^ s * |∏ i : Fin s, lam i| ^ (1 / θ)
  have hc_inv_nn : 0 ≤ c_inv := by positivity
  have hint_norm := integrable_norm_mul_prod_oscApprox_unit hθ hs hlam
  set I₀ : ℝ := ∫ α : ℝ, |α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖
  set C₀ : ℝ := max 1 (c_inv * (2 * Real.pi * I₀))
  refine ⟨C₀, lt_max_of_lt_left one_pos, fun βtilde ↦ ?_⟩
  have hunit := integrable_prod_oscApprox_unit hθ1 (by linarith) hlam
  have hbi : ∀ t : ℝ, Integrable (fun α : ℝ ↦ (∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
      CircleMethod.stdExp (-σs * t * α)) := fun t ↦
    (hunit.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun α ↦
      (CircleMethod.norm_stdExp _).le)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hdiff_eq : ((singularSliceIntegral θ lam βtilde - singularSliceIntegral θ lam 0 : ℝ) : ℂ) =
      (c_inv : ℂ) * ∫ α : ℝ, (∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
        (CircleMethod.stdExp (-σs * βtilde * α) - 1) := by
    rw [Complex.ofReal_sub, singularSliceIntegral_eq_fourierInv_unit hθ hs hlam βtilde,
      singularSliceIntegral_eq_fourierInv_unit hθ hs hlam 0, ← mul_sub,
      ← integral_sub (hbi βtilde) (hbi 0)]
    congr 2; ext α; simp [mul_sub]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc_inv_nn]
  have hint_le : ‖∫ α : ℝ, (∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
      (CircleMethod.stdExp (-σs * βtilde * α) - 1)‖ ≤ (2 * Real.pi * |βtilde|) * I₀ := by
    refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hint_norm.const_mul _) (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only; rw [norm_mul, ← CircleMethod.stdExp_zero]
    calc _ ≤ ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖ * (2 * Real.pi * |-σs * βtilde * α - 0|) :=
          mul_le_mul_of_nonneg_left (CircleMethod.norm_stdExp_sub_stdExp_le _ _) (norm_nonneg _)
      _ = 2 * Real.pi * |βtilde| * (|α| * ‖∏ i : Fin s, oscApprox θ 1 (lam i * α)‖) := by
          rw [sub_zero, abs_mul, abs_mul, abs_neg, hσs_abs, one_mul]; ring
  calc c_inv * ‖∫ α : ℝ, (∏ i : Fin s, oscApprox θ 1 (lam i * α)) *
          (CircleMethod.stdExp (-σs * βtilde * α) - 1)‖
      ≤ c_inv * (2 * Real.pi * |βtilde| * I₀) := mul_le_mul_of_nonneg_left hint_le hc_inv_nn
    _ = c_inv * (2 * Real.pi * I₀) * |βtilde| := by ring
    _ ≤ C₀ * |βtilde| := mul_le_mul_of_nonneg_right (le_max_right 1 _) (abs_nonneg _)

/-- Specialization of `abs_singularSliceIntegral_sub_zero_le` to $|\widetilde{\beta}| <
\tau P^{-\theta}$. -/
theorem abs_singularSliceIntegral_sub_zero_lt_bound {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {τ P βtilde : ℝ}, |βtilde| < τ * P ^ (-θ) →
      |singularSliceIntegral θ lam βtilde - singularSliceIntegral θ lam 0| ≤
        C₀ * τ * P ^ (-θ) := by
  obtain ⟨C₀, hC₀, hle⟩ := abs_singularSliceIntegral_sub_zero_le hθ hs hlam
  exact ⟨C₀, hC₀, fun hβ ↦ (hle _).trans ((mul_le_mul_of_nonneg_left hβ.le hC₀.le).trans_eq
    (by ring))⟩

/-! ### Part 5: Positivity `(6.16)` -/

private lemma ae_integrableOn_singularSliceIntegrand {m : ℕ} {θ : ℝ} (hθ : 1 < θ)
    (lam : Fin (m + 1) → ℝ) :
    ∀ᵐ βtilde : ℝ, IntegrableOn (singularSliceIntegrand θ lam βtilde)
      (singularSliceDomain lam βtilde) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hs1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hr : -1 < 1 / θ - 1 := by linarith [one_div_pos.mpr hθ0]
  let last : Fin (m + 1) := Fin.last m
  let S : (Fin m → ℝ) → ℝ := fun y ↦
    ∑ j : Fin m, signCoeff (lam last) * signCoeff (lam j.castSucc) * y j
  let g : Fin (m + 1) → ℝ → ℝ := fun i u ↦ (Set.Ioc 0 |lam i|).indicator (fun v ↦ v ^ (1 / θ - 1)) u
  have hg_int : ∀ i, Integrable (g i) := fun i ↦ integrable_Ioc_rpow |lam i| hr
  have hg_meas : ∀ i, Measurable (g i) :=
    fun i ↦ Measurable.indicator (by fun_prop) measurableSet_Ioc
  have hS_meas : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).const_mul _
  have hprod_int := integrable_shear_prod (hg_int last) (hg_meas last) (fun j ↦ hg_int j.castSucc)
    (fun j ↦ hg_meas j.castSucc) hS_meas
  have heq : (fun p : (Fin m → ℝ) × ℝ ↦ g last (p.2 - S p.1) * ∏ j : Fin m, g j.castSucc (p.1 j)) =
      fun p : (Fin m → ℝ) × ℝ ↦
        (singularSliceDomain lam p.2).indicator (singularSliceIntegrand θ lam p.2) p.1 := by
    ext ⟨y, βtilde⟩; exact (slice_indicator_eq_prod_Ioc hθ lam βtilde y).symm
  rw [heq, Measure.volume_eq_prod] at hprod_int
  filter_upwards [hprod_int.prod_left_ae] with βtilde hβ_int
  exact (integrable_indicator_iff (measurableSet_singularSliceDomain hs1 lam βtilde)).mp hβ_int

/-- Positivity `(6.16)` of $C(s, \theta; \boldsymbol{\lambda}) = \Psi_0(0)$ for $\theta > 2$,
$s > 2\theta$, nonzero $\lambda_i \ne 0$, and mixed signs $\exists i, j,\, \lambda_i > 0 >
\lambda_j$. -/
theorem singularConstC_pos {s : ℕ} {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0) :
    0 < singularConstC θ lam := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ; have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hs2 : 2 ≤ s := by
    have : (4 : ℝ) < (s : ℝ) := by linarith
    exact_mod_cast (by exact_mod_cast this : 4 < s).le.trans' (by decide : 2 ≤ 4)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n + 2 := ⟨s - 2, by omega⟩
  have hs1 : 1 ≤ n + 2 := by omega
  let last : Fin (n + 2) := Fin.last (n + 1)
  let σ : Fin (n + 1) → ℝ := fun i ↦ signCoeff (lam last) * signCoeff (lam i.castSucc)
  have hk_ex : ∃ k : Fin (n + 1), σ k = -1 := by
    obtain ⟨i₀, j₀, hi₀, hj₀⟩ := hsig
    rcases lt_or_gt_of_ne (hlam last) with hl | hl
    · have hne : i₀ ≠ last := fun heq ↦ by rw [heq] at hi₀; linarith
      refine ⟨⟨i₀.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt)
        (fun heq ↦ hne (Fin.ext heq))⟩, ?_⟩
      change signCoeff (lam last) * signCoeff (lam i₀) = -1; simp [hl, hi₀]
    · have hne : j₀ ≠ last := fun heq ↦ by rw [heq] at hj₀; linarith
      refine ⟨⟨j₀.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j₀.isLt)
        (fun heq ↦ hne (Fin.ext heq))⟩, ?_⟩
      change signCoeff (lam last) * signCoeff (lam j₀) = -1; simp [hl, hj₀]
  obtain ⟨k, hk⟩ := hk_ex
  set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 2) ↦ |lam j|
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ abs_pos.mpr (hlam j)
  have hμ_le : ∀ j : Fin (n + 2), μ ≤ |lam j| := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  let a : Fin (n + 1) → ℝ := fun i ↦ if i = k then μ / 4 else μ / (16 * ((n + 1 : ℕ) : ℝ))
  let b : Fin (n + 1) → ℝ := fun i ↦ if i = k then μ / 2 else μ / (8 * ((n + 1 : ℕ) : ℝ))
  have ha_pos : ∀ i : Fin (n + 1), 0 < a i := fun i ↦ by dsimp [a]; split_ifs <;> positivity
  have hab : ∀ i : Fin (n + 1), a i < b i := fun i ↦ by
    dsimp [a, b]; split_ifs
    · linarith
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact div_lt_div_of_pos_left hμ_pos (by positivity) (by linarith)
  have hb_le_μ : ∀ i : Fin (n + 1), b i ≤ μ := fun i ↦ by
    dsimp [b]; split_ifs
    · linarith
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact (div_le_self hμ_pos.le (by linarith)).trans (by linarith)
  let Q : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun i : Fin (n + 1) ↦ Set.Icc (a i) (b i)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_fin : volume Q < ⊤ := by
    dsimp [Q]; rw [MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hvol_pos : 0 < volume.real Q := by
    dsimp [Q]; rw [Measure.real_def, MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_pos fun i _ ↦ by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i).le)]; linarith [hab i]
  have hslice_bds : ∀ {βtilde : ℝ}, |βtilde| ≤ μ / 16 → ∀ β ∈ Q,
      β ∈ singularSliceDomain lam βtilde ∧ μ / 16 ≤ βtilde - ∑ i : Fin (n + 1), σ i * β i ∧
        βtilde - ∑ i : Fin (n + 1), σ i * β i ≤ μ := by
    intro βtilde hbt β hβ
    have htail_abs : |∑ i ∈ Finset.univ.erase k, σ i * β i| ≤ μ / 8 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hcard : (Finset.univ.erase k).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel]
      have hterm : ∀ i ∈ Finset.univ.erase k, |σ i * β i| ≤ μ / (8 * ((n + 1 : ℕ) : ℝ)) :=
        fun i hi ↦ by
          have hne : i ≠ k := Finset.ne_of_mem_erase hi
          have hσ_abs : |σ i| = 1 := by
            rcases lt_or_gt_of_ne (hlam last) with hl | hl <;>
              rcases lt_or_gt_of_ne (hlam i.castSucc) with hi' | hi' <;> simp [σ, hl, hi']
          rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg ((ha_pos i).le.trans (hβ i trivial).1)]
          exact (hβ i trivial).2.trans (by simp [b, hne])
      refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, hcard, nsmul_eq_mul]
      calc (n : ℝ) * (μ / (8 * ((n + 1 : ℕ) : ℝ)))
          ≤ ((n + 1 : ℕ) : ℝ) * (μ / (8 * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
        _ = μ / 8 := by field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ σ i * β i)
      (Finset.mem_univ k)).symm
    have htb := abs_le.mp htail_abs; have hbt' := abs_le.mp hbt
    have hbk := hβ k trivial; simp only [a, b, ↓reduceIte] at hbk
    have hval : βtilde - ∑ i : Fin (n + 1), σ i * β i =
        βtilde + β k - ∑ i ∈ Finset.univ.erase k, σ i * β i := by rw [hsplit, hk]; ring
    rw [singularSliceDomain_of_one_le hs1]
    refine ⟨⟨fun i ↦ ⟨(ha_pos i).le.trans (hβ i trivial).1,
        (hβ i trivial).2.trans ((hb_le_μ i).trans (hμ_le i.castSucc))⟩, ?_⟩,
      by rw [hval]; linarith [hbk.1, htb.2, hbt'.1], by rw [hval]; linarith [hbk.2, htb.1, hbt'.2]⟩
    change βtilde - ∑ i : Fin (n + 1), σ i * β i ∈ Set.Icc 0 |lam last|
    rw [hval]
    exact ⟨by linarith [hbk.1, htb.2, hbt'.1], (by linarith [hbk.2, htb.1, hbt'.2] :
      βtilde + β k - ∑ i ∈ Finset.univ.erase k, σ i * β i ≤ μ).trans (hμ_le last)⟩
  set c_low : ℝ := μ ^ (1 / θ - 1) * (μ ^ (n + 1)) ^ (1 / θ - 1)
  have hc_low_pos : 0 < c_low := by positivity
  have hlow_on : ∀ {βtilde : ℝ}, |βtilde| ≤ μ / 16 → ∀ β ∈ Q,
      c_low ≤ singularSliceIntegrand θ lam βtilde β := fun {βtilde} hbt β hβ ↦ by
    obtain ⟨hβ_dom, hl_ge, hl_le_μ⟩ := hslice_bds hbt β hβ
    rw [singularSliceDomain_of_one_le hs1] at hβ_dom
    rw [singularSliceIntegrand_of_one_le hs1]
    have hlast_eq : (⟨n + 2 - 1, by omega⟩ : Fin (n + 2)) = last := Fin.ext rfl
    have hprod_pos : 0 < ∏ i : Fin (n + 1), β i :=
      Finset.prod_pos fun i _ ↦ (ha_pos i).trans_le (hβ i trivial).1
    have hprod_le : ∏ i : Fin (n + 1), β i ≤ μ ^ (n + 1) :=
      (finset_prod_le_prod_of_nonneg Finset.univ (fun i _ ↦ (hβ_dom.1 i).1)
        (fun i _ ↦ (hβ i trivial).2.trans (hb_le_μ i))).trans_eq (by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl)
    have hexp_neg : 1 / θ - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one hθ0).mpr hθ1.le)
    have hσ_sum : (∑ i : Fin (n + 1), signCoeff (lam ⟨n + 2 - 1, by omega⟩) *
        signCoeff (lam ⟨i.val, by omega⟩) * β i) = ∑ i : Fin (n + 1), σ i * β i := rfl
    have hl_pos : 0 < βtilde - ∑ i : Fin (n + 1),
        signCoeff (lam ⟨n + 2 - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i := by
      rw [hσ_sum]; exact lt_of_lt_of_le (by positivity : (0 : ℝ) < μ / 16) hl_ge
    have hl_le : βtilde - ∑ i : Fin (n + 1),
        signCoeff (lam ⟨n + 2 - 1, by omega⟩) * signCoeff (lam ⟨i.val, by omega⟩) * β i ≤ μ := by
      rw [hσ_sum]; exact hl_le_μ
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hl_pos hl_le hexp_neg)
      (Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le hexp_neg)
      (Real.rpow_nonneg (pow_nonneg hμ_pos.le (n + 1)) (1 / θ - 1))
      (Real.rpow_nonneg hl_pos.le (1 / θ - 1))
  have hae := ae_integrableOn_singularSliceIntegrand hθ1 lam
  have hseq_ex : ∀ k : ℕ, ∃ βtilde : ℝ,
      |βtilde| < min (μ / 16) (1 / ((k : ℝ) + 1)) ∧
        volume.real Q * c_low ≤ singularSliceIntegral θ lam βtilde := fun k ↦ by
    set δ : ℝ := min (μ / 16) (1 / ((k : ℝ) + 1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hne : (Set.Ioo (-δ) δ ∩ {βtilde : ℝ |
        IntegrableOn (singularSliceIntegrand θ lam βtilde)
          (singularSliceDomain lam βtilde)}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Set.Ioo (-δ) δ ⊆ {βtilde : ℝ |
          IntegrableOn (singularSliceIntegrand θ lam βtilde)
            (singularSliceDomain lam βtilde)}ᶜ := fun x hx hmem ↦
        Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hmem⟩
      have h0 : volume (Set.Ioo (-δ) δ) = 0 :=
        le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le
      rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_eq_zero] at h0; linarith
    obtain ⟨βtilde, hβ_Ioo, hβ_int⟩ := hne
    have hβ_abs : |βtilde| < δ := abs_lt.mpr hβ_Ioo
    have hbt : |βtilde| ≤ μ / 16 := hβ_abs.le.trans (min_le_left _ _)
    have hnn_dom : ∀ β ∈ singularSliceDomain lam βtilde,
        0 ≤ singularSliceIntegrand θ lam βtilde β := fun β hβ ↦ by
      rw [singularSliceDomain_of_one_le hs1] at hβ; rw [singularSliceIntegrand_of_one_le hs1]
      exact mul_nonneg (Real.rpow_nonneg hβ.2.1 _)
        (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (hβ.1 i).1) _)
    refine ⟨βtilde, hβ_abs, ?_⟩; rw [singularSliceIntegral_def]
    calc volume.real Q * c_low = ∫ _β in Q, c_low := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ β in Q, singularSliceIntegrand θ lam βtilde β :=
          setIntegral_mono_on (integrableOn_const hQ_fin.ne)
            (hβ_int.mono_set fun β hβ ↦ (hslice_bds hbt β hβ).1) hQ_meas (hlow_on hbt)
      _ ≤ ∫ β in singularSliceDomain lam βtilde, singularSliceIntegrand θ lam βtilde β :=
          setIntegral_mono_set hβ_int (ae_restrict_of_forall_mem
            (measurableSet_singularSliceDomain hs1 lam βtilde) hnn_dom)
            (Filter.Eventually.of_forall fun _ h ↦ (hslice_bds hbt _ h).1)
  choose βseq hβ_abs hβ_low using hseq_ex
  have hβ_tend0 : Tendsto βseq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _)
      (fun k ↦ (hβ_abs k).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [singularConstC_def]
  exact (mul_pos hvol_pos hc_low_pos).trans_le (ge_of_tendsto
    ((continuous_singularSliceIntegral hθ hs hlam).continuousAt.tendsto.comp hβ_tend0)
    (Filter.Eventually.of_forall hβ_low))

/-- Positivity `(6.16)` of the leading singular integral factor
$\Omega(s, \theta; \boldsymbol{\lambda}) > 0$. -/
theorem singularIntegralFactor_pos {s : ℕ} {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ))
    {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0) :
    0 < singularIntegralFactor θ lam := by
  have hθ0 : 0 < θ := by linarith
  rw [singularIntegralFactor_def]
  exact mul_pos (mul_pos (pow_pos (one_div_pos.mpr hθ0) s)
    (Real.rpow_pos_of_pos (abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i)) _))
    (singularConstC_pos hθ hs hlam hsig)

/-! ### Part 6: Truncation Counterexample for `(6.9)` -/

/-- Counterexample showing that the `[0, |\lambda_s|]`-truncated slice `truncatedSingularSlice`
defined in `(6.9)` does **not** satisfy Lemma 6.1 uniformly for $|\widetilde{\beta}| <
\tau P^{-\theta}$: for $\widetilde{\beta} = -(\tau / 2) P^{-\theta} < 0$ we have
$\Psi(\widetilde{\beta}) = 0$ while $\Psi(0) = C(s, \theta; \boldsymbol{\lambda}) > 0$. -/
theorem not_truncatedSingularSlice_lipschitz {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0)
    (hsig : ∃ i j : Fin s, 0 < lam i ∧ lam j < 0) {τ : ℝ} (hτ : 0 < τ) :
    ¬ (∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ βtilde : ℝ, |βtilde| < τ * P ^ (-θ) →
      |truncatedSingularSlice θ lam βtilde - truncatedSingularSlice θ lam 0| ≤
        C * τ * P ^ (-θ)) := by
  have hθ0 : 0 < θ := by linarith
  have hs1 : 1 ≤ s := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hc_pos : 0 < singularConstC θ lam := singularConstC_pos hθ hs hlam hsig
  rintro ⟨C, P₀, hC, hP₀, hbound⟩
  set P : ℝ := max P₀ (max 1 ((2 * C * τ / singularConstC θ lam) ^ (1 / θ) + 1))
  have hP_pos : 0 < P := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hP_rpow : 2 * C * τ / singularConstC θ lam < P ^ θ := by
    have hr := Real.rpow_lt_rpow
      (x := (2 * C * τ / singularConstC θ lam) ^ (1 / θ)) (y := P) (by positivity)
      ((lt_add_one _).trans_le ((le_max_right (1 : ℝ) _).trans (le_max_right P₀ _))) hθ0
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ0.ne', Real.rpow_one] at hr
  set βtilde : ℝ := -(τ / 2) * P ^ (-θ)
  have hβ_neg : βtilde < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (half_pos hτ)) (by positivity)
  have hβ_lt : |βtilde| < τ * P ^ (-θ) := by
    dsimp [βtilde]
    rw [abs_mul, abs_neg, abs_of_pos (half_pos hτ), abs_of_pos (Real.rpow_pos_of_pos hP_pos _)]
    linarith [Real.rpow_pos_of_pos hP_pos (-θ), mul_pos hτ (Real.rpow_pos_of_pos hP_pos (-θ))]
  have htrunc_neg : truncatedSingularSlice θ lam βtilde = 0 := by
    rw [truncatedSingularSlice_of_one_le hs1, ite_eq_right_iff]
    exact fun hm ↦ absurd hm.1 (not_le_of_gt hβ_neg)
  have htrunc_zero : truncatedSingularSlice θ lam 0 = singularConstC θ lam := by
    rw [truncatedSingularSlice_of_one_le hs1, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl,
      abs_nonneg _⟩ h), singularConstC_def]
  have hbd := hbound P (le_max_left _ _) βtilde hβ_lt
  rw [htrunc_neg, htrunc_zero, zero_sub, abs_neg, abs_of_pos hc_pos] at hbd
  have hlt_c : C * τ * P ^ (-θ) < singularConstC θ lam := by
    rw [Real.rpow_neg hP_pos.le]
    have hmul : C * τ * (P ^ θ)⁻¹ < C * τ * (singularConstC θ lam / (2 * C * τ)) := by
      refine mul_lt_mul_of_pos_left ?_ (mul_pos hC hτ)
      rw [← one_div, div_lt_div_iff₀ (Real.rpow_pos_of_pos hP_pos θ) (by positivity), one_mul,
        ← div_lt_iff₀' hc_pos]
      exact hP_rpow
    calc _ < C * τ * (singularConstC θ lam / (2 * C * τ)) := hmul
      _ = singularConstC θ lam / 2 := by field_simp [hC.ne', hτ.ne']
      _ < singularConstC θ lam := half_lt_self hc_pos
  linarith

/-- Concrete non-vacuous witness of `not_truncatedSingularSlice_lipschitz` at
$\theta = 5/2$, $s = 6$, $\boldsymbol{\lambda} = (1, -1, -1, -1, -1, -1)$, and $\tau = 1$. -/
theorem truncatedSingularSlice_counterexample_concrete :
    let lam : Fin 6 → ℝ := fun i ↦ if i = 0 then 1 else -1
    0 < singularConstC (5 / 2) lam ∧
      ¬ (∃ C P₀ : ℝ, 0 < C ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ βtilde : ℝ,
        |βtilde| < P ^ (-(5 / 2 : ℝ)) →
          |truncatedSingularSlice (5 / 2) lam βtilde -
            truncatedSingularSlice (5 / 2) lam 0| ≤ C * P ^ (-(5 / 2 : ℝ))) := by
  intro lam
  have hlam : ∀ i : Fin 6, lam i ≠ 0 := fun i ↦ by dsimp [lam]; split_ifs <;> norm_num
  have hsig : ∃ i j : Fin 6, 0 < lam i ∧ lam j < 0 := ⟨0, 1, by simp [lam], by simp [lam]⟩
  refine ⟨singularConstC_pos (by norm_num) (by norm_num) hlam hsig, ?_⟩
  simpa using not_truncatedSingularSlice_lipschitz (by norm_num : (2 : ℝ) < 5 / 2)
    (by norm_num : 2 * (5 / 2 : ℝ) < (6 : ℝ)) hlam hsig one_pos

end Papers.arxiv_2107_14536
