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

public import Papers.arxiv_2107_14536.SingularSliceFourier

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Major-Arc Singular Integral Asymptotics (Sections 6–7)

Formalization of the exact Fubini evaluation and asymptotic expansion of the major-arc singular
integral against Freeman's smooth box-majorant and box-minorant kernels for Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, under
standard Lean axioms:

1. **Exact Fubini evaluation**: `integral_prod_oscApprox_mul_freemanKernel` expresses the
   full-line oscillatory integral of $\prod_{i=1}^s \upsilon(\lambda_i \alpha; P) e(-\alpha L)
   K(\alpha; h, a, b)$ in terms of `singularSliceIntegral` and `freemanFourier`.
2. **Transition-zone and Lipschitz slice estimate**:
   `abs_integral_singularSlice_mul_freemanFourier_sub_le` evaluates the
   $\widetilde{\beta}$-integral against the Freeman Fourier plateau with error
   $O(\tau P^{-\theta} / \log P + \tau (\tau + |L|) P^{-2\theta})$.
3. **Major-arc asymptotic**: explicit finite-$P$ bounds
   (`norm_integral_prod_oscApprox_mul_freemanKernel_sub_le`,
   `norm_setIntegral_majorArc_prod_freemanKernel_sub_le`) and the $o(P^{s - \theta})$ limit
   `tendsto_majorArc_prod_fracExpSum_div_pow` for both `freemanLowerKernel` and
   `freemanUpperKernel`.

## Main declarations

- `Papers.«arxiv-2107.14536».integral_prod_oscApprox_mul_freemanKernel`.
- `Papers.«arxiv-2107.14536».abs_integral_singularSlice_mul_freemanFourier_sub_le`.
- `Papers.«arxiv-2107.14536».norm_integral_prod_oscApprox_mul_freemanKernel_sub_le`.
- `Papers.«arxiv-2107.14536».norm_setIntegral_majorArc_prod_freemanKernel_sub_le`.
- `Papers.«arxiv-2107.14536».tendsto_majorArc_prod_fracExpSum_div_pow`.

## Source correspondence

- `main.tex` (`\label{eq2.6.5}`–`\label{eq2.6.6}`,
  `\label{eq2.6.12}`–`\label{eq2.6.15}`, `\label{eq2.7.1}`–`\label{eq2.7.3}`).

## Formalization notes

None. (The untruncated `singularSliceIntegral` is used throughout; see
`README.md#formalization-notes` for the `(2.6.9)` truncation erratum.)
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Part 1: Exact Fubini evaluation of the full-line oscillatory singular integral -/

/-- Exact Fubini evaluation `(2.6.12)` of the full-line oscillatory integral against Freeman's
kernel $K(\alpha; h, a, b)$ for $1 \le h$, $\theta > 2$, $s > 2\theta$, nonzero $\lambda_i \ne 0$,
$0 < a < b$, and $P \ge 0$. -/
theorem integral_prod_oscApprox_mul_freemanKernel {s h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {P : ℝ} (hP : 0 ≤ P) (L : ℝ) :
    ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
        (freemanKernel h a b α : ℂ) =
      (((P / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ)) *
        ∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
          freemanFourier h a b
            (P ^ θ * signCoeff (lam ⟨s - 1,
              Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) *
              βtilde - L) : ℝ) : ℂ) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ
  have hs1 : 1 ≤ s := Nat.cast_pos (α := ℝ).mp (by linarith)
  set last : Fin s := ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩
  set σs : ℝ := signCoeff (lam last)
  set c_P : ℝ := (P / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ))
  let F : ℝ → ℝ → ℂ := fun α βtilde ↦
    (singularSliceIntegral θ lam βtilde : ℂ) *
      (CircleMethod.stdExp ((P ^ θ * σs * βtilde - L) * α) * (freemanKernel h a b α : ℂ))
  have hrew : ∀ α : ℝ,
      (∏ i : Fin s, oscApprox θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
          (freemanKernel h a b α : ℂ) =
        (c_P : ℂ) * ∫ βtilde : ℝ, F α βtilde := fun α ↦ by
    rw [prod_oscApprox_eq_fourier_singularSliceIntegral hs1 hθ1 hlam hP α, mul_assoc, mul_assoc]
    congr 1
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun βtilde ↦ ?_)
    dsimp only [F]
    rw [mul_assoc ((singularSliceIntegral θ lam βtilde : ℂ)),
      ← mul_assoc (CircleMethod.stdExp _), ← CircleMethod.stdExp_add]
    congr 2; congr 1; ring
  have hΨ_cont : Continuous (singularSliceIntegral θ lam) :=
    continuous_singularSliceIntegral hθ hs hlam
  have hF_cont : Continuous (Function.uncurry F) :=
    (Complex.continuous_ofReal.comp (hΨ_cont.comp continuous_snd)).mul
      ((CircleMethod.continuous_stdExp.comp
        (((continuous_const.mul continuous_snd).sub continuous_const).mul continuous_fst)).mul
        (Complex.continuous_ofReal.comp ((continuous_freemanKernel h a b).comp continuous_fst)))
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) :=
    ((integrable_freemanKernel hh ha hab).norm.mul_prod
      (integrable_singularSliceIntegral hθ hs hlam).norm).mono'
      hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        change ‖F p.1 p.2‖ ≤ ‖freemanKernel h a b p.1‖ * ‖singularSliceIntegral θ lam p.2‖
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_real, CircleMethod.norm_stdExp, one_mul,
          Complex.norm_real, mul_comm])
  simp_rw [hrew, integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ βtilde : ℝ,
      ∫ α : ℝ, F α βtilde =
        ((singularSliceIntegral θ lam βtilde *
          freemanFourier h a b (P ^ θ * σs * βtilde - L) : ℝ) : ℂ) := fun βtilde ↦ by
    dsimp only [F]
    rw [integral_const_mul, freemanKernel_fourier, ← Complex.ofReal_mul]
  simp_rw [hinner, integral_complex_ofReal, ← Complex.ofReal_mul]

/-! ### Part 2: Asymptotic evaluation of the slice-kernel Fourier integral -/

private lemma tau_log_bounds {τ P : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P) :
    1 < Real.log P ∧ 0 < τ / Real.log P ∧ τ / Real.log P < τ := by
  have hlog : 1 < Real.log P := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hP
  exact ⟨hlog, div_pos hτ (zero_lt_one.trans hlog), div_lt_self hτ hlog⟩

private lemma freeman_param_valid {τ P a b : ℝ} (hτ : 0 < τ) (hP : Real.exp 1 < P)
    (hab_case : (a = τ - τ / Real.log P ∧ b = τ) ∨ (a = τ ∧ b = τ + τ / Real.log P)) :
    0 < a ∧ a < b ∧ b ≤ 2 * τ := by
  obtain ⟨_, hdiv_pos, hdiv_lt⟩ := tau_log_bounds hτ hP
  rcases hab_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨sub_pos.mpr hdiv_lt, by linarith, by linarith⟩
  · exact ⟨hτ, by linarith, by linarith⟩

/-- Asymptotic evaluation `(2.6.13)`–`(2.6.15)` of the $\widetilde{\beta}$-integral against
`freemanFourier h a b` in both the lower (`a = τ - τ / log P, b = τ`) and upper
(`a = τ, b = τ + τ / log P`) Freeman regimes for $P > e$. -/
theorem abs_integral_singularSlice_mul_freemanFourier_sub_le {s h : ℕ} (hh : 1 ≤ h)
    {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (L : ℝ) {P : ℝ},
      Real.exp 1 < P → ∀ {a b : ℝ},
        ((a = τ - τ / Real.log P ∧ b = τ) ∨ (a = τ ∧ b = τ + τ / Real.log P)) →
        |(∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
            freemanFourier h a b
              (P ^ θ * signCoeff (lam ⟨s - 1,
                Nat.sub_lt (Nat.cast_pos (α := ℝ).mp (by linarith)) zero_lt_one⟩) *
                βtilde - L)) -
          2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ)| ≤
          C₁ * (τ * P ^ (-θ) / Real.log P) + C₂ * τ * (τ + |L|) * P ^ (-(2 * θ)) := by
  have hs1 : 1 ≤ s := Nat.cast_pos (α := ℝ).mp (by linarith)
  set last : Fin s := ⟨s - 1, Nat.sub_lt hs1 zero_lt_one⟩
  set σs : ℝ := signCoeff (lam last)
  have hσs_sq : σs ^ 2 = 1 := signCoeff_sq_of_ne_zero (hlam last)
  have hσs_abs : |σs| = 1 := abs_signCoeff_of_ne_zero (hlam last)
  obtain ⟨M₀, hM₀_pos, hΨ_le⟩ := exists_singularSliceIntegral_le hθ hs hlam
  obtain ⟨C₀, hC₀_pos, hΨ_lip⟩ := abs_singularSliceIntegral_sub_zero_le hθ hs hlam
  have hΨ_int := integrable_singularSliceIntegral hθ hs hlam
  have hΨ_cont := continuous_singularSliceIntegral hθ hs hlam
  refine ⟨4 * M₀, 2 * C₀, by positivity, by positivity,
    fun {τ} hτ L {P} hP {a b} hab_case ↦ ?_⟩
  obtain ⟨ha, hab, _⟩ := freeman_param_valid hτ hP hab_case
  obtain ⟨hlog, hδ_pos, _⟩ := tau_log_bounds hτ hP
  have hP_pos : 0 < P := (Real.exp_pos 1).trans hP
  have hPθ_pos : 0 < P ^ θ := Real.rpow_pos_of_pos hP_pos θ
  have hP_negθ_pos : 0 < P ^ (-θ) := Real.rpow_pos_of_pos hP_pos (-θ)
  have hPθ_inv : (P ^ θ)⁻¹ = P ^ (-θ) := (Real.rpow_neg hP_pos.le θ).symm
  set β₀ : ℝ := σs * L * P ^ (-θ)
  set δ_log : ℝ := τ / Real.log P
  set r_box : ℝ := τ * P ^ (-θ)
  have hr_pos : 0 < r_box := mul_pos hτ hP_negθ_pos
  have hphase_eq : ∀ βtilde : ℝ, P ^ θ * σs * βtilde - L = P ^ θ * σs * (βtilde - β₀) :=
    fun βtilde ↦ by
      dsimp only [β₀]
      calc P ^ θ * σs * βtilde - L
          = P ^ θ * σs * βtilde - σs ^ 2 * (P ^ θ * P ^ (-θ)) * L := by
            rw [hσs_sq, ← Real.rpow_add hP_pos, add_neg_cancel, Real.rpow_zero, one_mul, one_mul]
        _ = P ^ θ * σs * (βtilde - σs * L * P ^ (-θ)) := by ring
  have hphase_abs : ∀ βtilde : ℝ, |P ^ θ * σs * βtilde - L| = P ^ θ * |βtilde - β₀| :=
    fun βtilde ↦ by
      rw [hphase_eq, abs_mul, abs_mul, abs_of_pos hPθ_pos, hσs_abs, mul_one]
  set I_box : Set ℝ := Set.Ioo (β₀ - r_box) (β₀ + r_box)
  have hind_eq : ∀ βtilde : ℝ,
      singularSliceIntegral θ lam βtilde * boxIndicator τ (P ^ θ * σs * βtilde - L) =
        I_box.indicator (singularSliceIntegral θ lam) βtilde := fun βtilde ↦ by
    rw [boxIndicator_def, hphase_abs]
    have hiff : P ^ θ * |βtilde - β₀| < τ ↔ βtilde ∈ I_box := by
      rw [Set.mem_Ioo, ← lt_div_iff₀' hPθ_pos, div_eq_mul_inv, hPθ_inv]
      dsimp only [r_box]
      exact ⟨fun h ↦ ⟨by linarith [abs_lt.mp h], by linarith [abs_lt.mp h]⟩,
        fun h ↦ abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    split_ifs with hlt
    · rw [mul_one, Set.indicator_of_mem (hiff.mp hlt)]
    · rw [mul_zero, Set.indicator_of_notMem (mt hiff.mpr hlt)]
  have hbox_int : Integrable (I_box.indicator (singularSliceIntegral θ lam)) :=
    hΨ_int.indicator measurableSet_Ioo
  have hψ_cont : Continuous (freemanFourier h a b) := by
    rw [funext (freemanFourier_def h a b)]
    exact Real.continuous_realFourier (integrable_freemanKernel hh ha hab)
  have hψ_int : Integrable (fun βtilde : ℝ ↦
      singularSliceIntegral θ lam βtilde * freemanFourier h a b (P ^ θ * σs * βtilde - L)) :=
    (hΨ_int.bdd_mul (hψ_cont.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun βtilde ↦ by
        obtain ⟨h0, h1⟩ := freemanFourier_mem_Icc hh ha hab (P ^ θ * σs * βtilde - L)
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1)).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hsand := fun βtilde : ℝ ↦
    freemanLowerUpperFourier_sandwich hh hτ hP (P ^ θ * σs * βtilde - L)
  set S_trans : Set ℝ :=
    Set.Icc (β₀ - (τ + δ_log) * P ^ (-θ)) (β₀ - (τ - δ_log) * P ^ (-θ)) ∪
    Set.Icc (β₀ + (τ - δ_log) * P ^ (-θ)) (β₀ + (τ + δ_log) * P ^ (-θ))
  have hS_meas : MeasurableSet S_trans := measurableSet_Icc.union measurableSet_Icc
  have hS_vol : volume.real S_trans ≤ 4 * δ_log * P ^ (-θ) := by
    have hle1 : β₀ - (τ + δ_log) * P ^ (-θ) ≤ β₀ - (τ - δ_log) * P ^ (-θ) := by
      nlinarith [hδ_pos, hP_negθ_pos]
    have hle2 : β₀ + (τ - δ_log) * P ^ (-θ) ≤ β₀ + (τ + δ_log) * P ^ (-θ) := by
      nlinarith [hδ_pos, hP_negθ_pos]
    calc volume.real S_trans
        ≤ volume.real (Set.Icc (β₀ - (τ + δ_log) * P ^ (-θ)) (β₀ - (τ - δ_log) * P ^ (-θ))) +
            volume.real (Set.Icc (β₀ + (τ - δ_log) * P ^ (-θ)) (β₀ + (τ + δ_log) * P ^ (-θ))) :=
          measureReal_union_le _ _
      _ = ((β₀ - (τ - δ_log) * P ^ (-θ)) - (β₀ - (τ + δ_log) * P ^ (-θ))) +
            ((β₀ + (τ + δ_log) * P ^ (-θ)) - (β₀ + (τ - δ_log) * P ^ (-θ))) := by
          rw [Real.volume_real_Icc_of_le hle1, Real.volume_real_Icc_of_le hle2]
      _ = 4 * δ_log * P ^ (-θ) := by ring
  have hS_fin : volume S_trans < ⊤ := by
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩) <;>
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let diff : ℝ → ℝ := fun βtilde ↦
    singularSliceIntegral θ lam βtilde *
      (freemanFourier h a b (P ^ θ * σs * βtilde - L) -
        boxIndicator τ (P ^ θ * σs * βtilde - L))
  have hdiff_zero : ∀ βtilde ∉ S_trans, diff βtilde = 0 := fun βtilde hnot ↦ by
    have hfar : δ_log < |(|P ^ θ * σs * βtilde - L| - τ)| := by
      by_contra hle; push Not at hle
      have hbd := abs_le.mp hle
      rw [hphase_abs] at hbd
      have hlo : (τ - δ_log) * P ^ (-θ) ≤ |βtilde - β₀| := by
        rw [← hPθ_inv, ← div_eq_mul_inv, div_le_iff₀' hPθ_pos]; linarith
      have hhi : |βtilde - β₀| ≤ (τ + δ_log) * P ^ (-θ) := by
        rw [← hPθ_inv, ← div_eq_mul_inv, le_div_iff₀' hPθ_pos]; linarith
      apply hnot
      rcases le_or_gt βtilde β₀ with hle_β | hgt_β
      · rw [abs_of_nonpos (sub_nonpos.mpr hle_β)] at hlo hhi
        exact Or.inl ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (sub_pos.mpr hgt_β)] at hlo hhi
        exact Or.inr ⟨by linarith, by linarith⟩
    have hfar_eq := (hsand βtilde).2.2.2.2 hfar
    dsimp only [diff]
    rcases hab_case with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
    · rw [ha_eq, hb_eq, hfar_eq.1, sub_self, mul_zero]
    · rw [ha_eq, hb_eq, hfar_eq.2, sub_self, mul_zero]
  have hdiff_bd : ∀ βtilde ∈ S_trans, ‖diff βtilde‖ ≤ M₀ := fun βtilde _ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (singularSliceIntegral_nonneg hs1 θ lam βtilde)]
    have hψ_diff : |freemanFourier h a b (P ^ θ * σs * βtilde - L) -
        boxIndicator τ (P ^ θ * σs * βtilde - L)| ≤ 1 := by
      rcases hab_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hsand βtilde).2.2.1
      · exact (hsand βtilde).2.2.2.1
    calc singularSliceIntegral θ lam βtilde *
          |freemanFourier h a b (P ^ θ * σs * βtilde - L) -
            boxIndicator τ (P ^ θ * σs * βtilde - L)|
        ≤ M₀ * 1 := mul_le_mul (hΨ_le βtilde) hψ_diff (abs_nonneg _) hM₀_pos.le
      _ = M₀ := mul_one _
  have hstep1 : |∫ βtilde : ℝ, diff βtilde| ≤ 4 * M₀ * (τ * P ^ (-θ) / Real.log P) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdiff_zero, ← Real.norm_eq_abs]
    calc ‖∫ βtilde in S_trans, diff βtilde‖
        ≤ M₀ * volume.real S_trans := norm_setIntegral_le_of_norm_le_const hS_fin hdiff_bd
      _ ≤ M₀ * (4 * δ_log * P ^ (-θ)) := mul_le_mul_of_nonneg_left hS_vol hM₀_pos.le
      _ = 4 * M₀ * (τ * P ^ (-θ) / Real.log P) := by dsimp only [δ_log]; ring
  have hIbox_vol : volume.real I_box = 2 * τ * P ^ (-θ) := by
    rw [Real.volume_real_Ioo]
    have heq : (β₀ + r_box) - (β₀ - r_box) = 2 * r_box := by ring
    rw [heq, max_eq_left (by positivity : 0 ≤ 2 * r_box)]
    dsimp only [r_box]; ring
  have hIbox_fin : volume I_box < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hstep2 :
      |(∫ βtilde in I_box, singularSliceIntegral θ lam βtilde) -
          2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ)| ≤
        2 * C₀ * τ * (τ + |L|) * P ^ (-(2 * θ)) := by
    have hconst_int : 2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ) =
        ∫ _βtilde in I_box, singularSliceIntegral θ lam 0 := by
      rw [setIntegral_const, smul_eq_mul, hIbox_vol]; ring
    rw [hconst_int, ← integral_sub (hΨ_int.integrableOn) (integrableOn_const hIbox_fin.ne),
      ← Real.norm_eq_abs]
    have hpt_lip : ∀ βtilde ∈ I_box,
        ‖singularSliceIntegral θ lam βtilde - singularSliceIntegral θ lam 0‖ ≤
          C₀ * (τ + |L|) * P ^ (-θ) := fun βtilde hβ ↦ by
      rw [Set.mem_Ioo] at hβ
      have hdiff_lt : |βtilde - β₀| ≤ r_box := (abs_lt.mpr ⟨by linarith, by linarith⟩).le
      have hβ₀_abs : |β₀| = |L| * P ^ (-θ) := by
        dsimp only [β₀]
        rw [abs_mul, abs_mul, hσs_abs, one_mul, abs_of_pos hP_negθ_pos]
      have hβ_le : |βtilde| ≤ (τ + |L|) * P ^ (-θ) := by
        calc |βtilde| = |(βtilde - β₀) + β₀| := by ring_nf
          _ ≤ |βtilde - β₀| + |β₀| := abs_add_le _ _
          _ ≤ r_box + |L| * P ^ (-θ) := add_le_add hdiff_lt hβ₀_abs.le
          _ = (τ + |L|) * P ^ (-θ) := by dsimp only [r_box]; ring
      rw [Real.norm_eq_abs]
      exact (hΨ_lip βtilde).trans
        ((mul_le_mul_of_nonneg_left hβ_le hC₀_pos.le).trans_eq (by ring))
    calc ‖∫ βtilde in I_box,
            (singularSliceIntegral θ lam βtilde - singularSliceIntegral θ lam 0)‖
        ≤ C₀ * (τ + |L|) * P ^ (-θ) * volume.real I_box :=
          norm_setIntegral_le_of_norm_le_const hIbox_fin hpt_lip
      _ = 2 * C₀ * τ * (τ + |L|) * (P ^ (-θ) * P ^ (-θ)) := by rw [hIbox_vol]; ring
      _ = 2 * C₀ * τ * (τ + |L|) * P ^ (-(2 * θ)) := by
          rw [← Real.rpow_add hP_pos, show -θ + -θ = -(2 * θ) by ring]
  have hsplit_int :
      (∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
          freemanFourier h a b (P ^ θ * σs * βtilde - L)) -
        2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ) =
      (∫ βtilde : ℝ, diff βtilde) +
        ((∫ βtilde in I_box, singularSliceIntegral θ lam βtilde) -
          2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ)) := by
    have hbox_int' : Integrable (fun βtilde : ℝ ↦
        singularSliceIntegral θ lam βtilde * boxIndicator τ (P ^ θ * σs * βtilde - L)) :=
      hbox_int.congr (Filter.Eventually.of_forall fun βtilde ↦ (hind_eq βtilde).symm)
    have hdiff_eq : ∫ βtilde : ℝ, diff βtilde =
        (∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
          freemanFourier h a b (P ^ θ * σs * βtilde - L)) -
          ∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
            boxIndicator τ (P ^ θ * σs * βtilde - L) := by
      rw [← integral_sub hψ_int hbox_int']
      refine integral_congr_ae (Filter.Eventually.of_forall fun βtilde ↦ ?_)
      dsimp only [diff]; ring
    have hind_int :
        ∫ βtilde : ℝ, singularSliceIntegral θ lam βtilde *
            boxIndicator τ (P ^ θ * σs * βtilde - L) =
          ∫ βtilde in I_box, singularSliceIntegral θ lam βtilde := by
      simp_rw [hind_eq]
      exact integral_indicator measurableSet_Ioo
    linarith
  rw [hsplit_int]
  exact (abs_add_le _ _).trans (add_le_add hstep1 hstep2)

/-! ### Part 3: Major-arc oscillatory and exponential-sum asymptotics -/

private lemma measurableSet_majorArc (θ P : ℝ) : MeasurableSet (majorArc θ P) := by
  rw [majorArc_def]; exact (isOpen_lt continuous_abs continuous_const).measurableSet

/-- Explicit finite-$P$ bound for the full-line oscillatory singular integral against
`freemanKernel h a b` in both the lower and upper Freeman regimes. -/
theorem norm_integral_prod_oscApprox_mul_freemanKernel_sub_le {s h : ℕ} (hh : 1 ≤ h)
    {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (L : ℝ) {P : ℝ},
      Real.exp 1 < P → ∀ {a b : ℝ},
        ((a = τ - τ / Real.log P ∧ b = τ) ∨ (a = τ ∧ b = τ + τ / Real.log P)) →
        ‖(∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * CircleMethod.stdExp (-α * L) *
              (freemanKernel h a b α : ℂ)) -
            ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ ≤
          C₁ * τ * P ^ ((s : ℝ) - θ) / Real.log P +
            C₂ * τ * (τ + |L|) * P ^ ((s : ℝ) - 2 * θ) := by
  have hθ_pos : 0 < θ := by linarith
  set c_lam : ℝ := (1 / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ))
  have hc_lam_pos : 0 < c_lam := mul_pos (pow_pos (one_div_pos.mpr hθ_pos) s)
    (Real.rpow_pos_of_pos (abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam i)) _)
  obtain ⟨D₁, D₂, hD₁, hD₂, hslice⟩ :=
    abs_integral_singularSlice_mul_freemanFourier_sub_le hh (hθ := hθ) hs hlam
  refine ⟨c_lam * D₁, c_lam * D₂, mul_pos hc_lam_pos hD₁, mul_pos hc_lam_pos hD₂,
    fun {τ} hτ L {P} hP {a b} hab_case ↦ ?_⟩
  obtain ⟨ha, hab, _⟩ := freeman_param_valid hτ hP hab_case
  have hP_pos : 0 < P := (Real.exp_pos 1).trans hP
  rw [integral_prod_oscApprox_mul_freemanKernel hh hθ hs hlam ha hab hP_pos.le L,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hcoeff : (P / θ) ^ s * |∏ i : Fin s, lam i| ^ (-(1 / θ)) = c_lam * P ^ (s : ℝ) := by
    rw [div_eq_mul_one_div, mul_pow, Real.rpow_natCast]
    dsimp only [c_lam]; ring
  have htarg : 2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) =
      c_lam * P ^ (s : ℝ) * (2 * τ * singularSliceIntegral θ lam 0 * P ^ (-θ)) := by
    rw [singularIntegralFactor_def, singularConstC_def]
    change 2 * τ * (c_lam * singularSliceIntegral θ lam 0) * P ^ ((s : ℝ) - θ) = _
    have hpow : P ^ ((s : ℝ) - θ) = P ^ (s : ℝ) * P ^ (-θ) := by
      rw [← Real.rpow_add hP_pos, sub_eq_add_neg]
    rw [hpow]; ring
  rw [hcoeff, htarg, ← mul_sub, abs_mul, abs_of_pos (mul_pos hc_lam_pos (by positivity))]
  have hbd := mul_le_mul_of_nonneg_left (hslice hτ L hP hab_case)
    (mul_pos hc_lam_pos (Real.rpow_pos_of_pos hP_pos (s : ℝ))).le
  refine hbd.trans_eq ?_
  have h1 : P ^ (s : ℝ) * P ^ (-θ) = P ^ ((s : ℝ) - θ) := by
    rw [← Real.rpow_add hP_pos, sub_eq_add_neg]
  have h2 : P ^ (s : ℝ) * P ^ (-(2 * θ)) = P ^ ((s : ℝ) - 2 * θ) := by
    rw [← Real.rpow_add hP_pos, sub_eq_add_neg]
  calc c_lam * P ^ (s : ℝ) *
        (D₁ * (τ * P ^ (-θ) / Real.log P) + D₂ * τ * (τ + |L|) * P ^ (-(2 * θ)))
      = (c_lam * D₁) * τ * (P ^ (s : ℝ) * P ^ (-θ)) / Real.log P +
          (c_lam * D₂) * τ * (τ + |L|) * (P ^ (s : ℝ) * P ^ (-(2 * θ))) := by ring
    _ = c_lam * D₁ * τ * P ^ ((s : ℝ) - θ) / Real.log P +
          c_lam * D₂ * τ * (τ + |L|) * P ^ ((s : ℝ) - 2 * θ) := by rw [h1, h2]

/-- Explicit finite-$P$ major-arc asymptotic error bound for
$\prod_{i=1}^s f(\lambda_i \alpha; P)$ against `freemanKernel h a b` in both the lower and
upper Freeman regimes. -/
theorem norm_setIntegral_majorArc_prod_freemanKernel_sub_le {s h : ℕ} (hh : 1 ≤ h)
    {θ : ℝ} (hθ : 2 < θ) (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ∃ C₁ C₂ C₃ C₄ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ (L : ℝ) {P : ℝ}, Real.exp 1 < P → ∀ {a b : ℝ},
        ((a = τ - τ / Real.log P ∧ b = τ) ∨ (a = τ ∧ b = τ + τ / Real.log P)) →
        ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
              CircleMethod.stdExp (-α * L) * (freemanKernel h a b α : ℂ)) -
            ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ ≤
          C₁ * τ * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
            C₂ * τ * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) +
            C₃ * τ * P ^ ((s : ℝ) - θ) / Real.log P +
            C₄ * τ * (τ + |L|) * P ^ ((s : ℝ) - 2 * θ) := by
  have hθ1 : 1 < θ := one_lt_two.trans hθ
  obtain ⟨C_rep, hC_rep, hrep⟩ := norm_setIntegral_majorArc_prod_sub_sharp_le hθ hs hlam
  obtain ⟨C_tail, hC_tail, htail⟩ :=
    norm_setIntegral_compl_majorArc_prod_le hθ1 (by linarith) hlam
  obtain ⟨C₃, C₄, hC₃, hC₄, hosc_bd⟩ :=
    norm_integral_prod_oscApprox_mul_freemanKernel_sub_le hh hθ hs hlam
  refine ⟨4 * C_rep, 4 * C_tail, C₃, C₄, by positivity, by positivity, hC₃, hC₄,
    fun {τ} hτ L {P} hP {a b} hab_case ↦ ?_⟩
  obtain ⟨ha, hab, hb_le⟩ := freeman_param_valid hτ hP hab_case
  have hP1 : 1 ≤ P := (Real.one_le_exp zero_le_one).trans hP.le
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  let K : ℝ → ℂ := fun α ↦ CircleMethod.stdExp (-α * L) * (freemanKernel h a b α : ℂ)
  have hK_cont : Continuous K :=
    (CircleMethod.continuous_stdExp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_freemanKernel h a b))
  have hKC : ∀ α : ℝ, ‖K α‖ ≤ 4 * τ := fun α ↦ by
    dsimp only [K]
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_freemanKernel_le_two_mul ha hab α).trans (by linarith)
  have hrep_P := hrep hP1 hK_cont.aestronglyMeasurable hKC
  have htail_P := htail hP1 hK_cont.aestronglyMeasurable hKC
  have hosc_P := hosc_bd hτ L hP hab_case
  have hfull_int := integrable_prod_oscApprox_mul hθ1 (by linarith) hlam hP0
    hK_cont.aestronglyMeasurable hKC
  have hcompl := integral_add_compl (measurableSet_majorArc θ P) hfull_int
  have hI_M_sub :
      (∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) -
        (∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) =
      -(∫ α in (majorArc θ P)ᶜ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α) := by
    rw [← hcompl]; ring
  have hrew_frac :
      ∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanKernel h a b α : ℂ) =
        ∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α :=
    setIntegral_congr_fun (measurableSet_majorArc θ P) fun _ _ ↦ mul_assoc _ _ _
  have hrew_osc :
      ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanKernel h a b α : ℂ) =
        ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  rw [hrew_frac]; rw [hrew_osc] at hosc_P
  set A := ∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) * K α
  set B := ∫ α in majorArc θ P, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α
  set C := ∫ α : ℝ, (∏ i : Fin s, oscApprox θ P (lam i * α)) * K α
  set T : ℂ := ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)
  have htri : ‖A - T‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - T‖ := by
    calc ‖A - T‖ = ‖(A - B) + (B - C) + (C - T)‖ := by ring_nf
      _ ≤ ‖(A - B) + (B - C)‖ + ‖C - T‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - T‖ := add_le_add (norm_add_le _ _) le_rfl
  have hBC :
      ‖B - C‖ ≤ C_tail * (4 * τ) * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) := by
    rw [hI_M_sub, norm_neg]; exact htail_P
  refine htri.trans (add_le_add (add_le_add hrep_P hBC) hosc_P |>.trans_eq (by ring))

private lemma tendsto_majorArc_prod_kernel_div_pow {s h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (L : ℝ) (a b : ℝ → ℝ)
    (hab_ev : ∀ P : ℝ, Real.exp 1 < P →
      (a P = τ - τ / Real.log P ∧ b P = τ) ∨ (a P = τ ∧ b P = τ + τ / Real.log P)) :
    Tendsto (fun P : ℝ ↦
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanKernel h (a P) (b P) α : ℂ)) -
        ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ /
          P ^ ((s : ℝ) - θ)) atTop (𝓝 0) := by
  have hθ_pos : 0 < θ := by linarith
  obtain ⟨C₁, C₂, C₃, C₄, hC₁, hC₂, hC₃, hC₄, hbd⟩ :=
    norm_setIntegral_majorArc_prod_freemanKernel_sub_le hh hθ hs hlam
  have hδ_lt1 : arcDelta0 θ < 1 := by
    rw [arcDelta0_def]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he1 : 0 < 1 - arcDelta0 θ := sub_pos.mpr hδ_lt1
  have he2 : 0 < arcDelta0 θ * ((s : ℝ) / θ - 1) :=
    mul_pos (arcDelta0_pos θ) (sub_pos.mpr ((one_lt_div hθ_pos).mpr (by linarith)))
  let g : ℝ → ℝ := fun P ↦
    (C₁ * τ) * P ^ (-(1 - arcDelta0 θ)) +
      (C₂ * τ) * P ^ (-(arcDelta0 θ * ((s : ℝ) / θ - 1))) +
      (C₃ * τ) * (Real.log P)⁻¹ +
      (C₄ * τ * (τ + |L|)) * P ^ (-θ)
  have hg_tend : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun P : ℝ ↦ (C₁ * τ) * P ^ (-(1 - arcDelta0 θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop he1).const_mul (C₁ * τ)
    have ht2 : Tendsto (fun P : ℝ ↦ (C₂ * τ) * P ^ (-(arcDelta0 θ * ((s : ℝ) / θ - 1))))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop he2).const_mul (C₂ * τ)
    have ht3 : Tendsto (fun P : ℝ ↦ (C₃ * τ) * (Real.log P)⁻¹) atTop (𝓝 0) := by
      simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (C₃ * τ)
    have ht4 : Tendsto (fun P : ℝ ↦ (C₄ * τ * (τ + |L|)) * P ^ (-θ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hθ_pos).const_mul (C₄ * τ * (τ + |L|))
    simpa [g] using ((ht1.add ht2).add ht3).add ht4
  refine squeeze_zero' ?_ ?_ hg_tend
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
    exact div_nonneg (norm_nonneg _)
      (Real.rpow_pos_of_pos ((Real.exp_pos 1).trans hP) _).le
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with P hP
  have hP_pos : 0 < P := (Real.exp_pos 1).trans hP
  have hpow_pos : 0 < P ^ ((s : ℝ) - θ) := Real.rpow_pos_of_pos hP_pos _
  refine (div_le_div_of_nonneg_right (hbd hτ L hP (hab_ev P hP)) hpow_pos.le).trans_eq ?_
  have hdiv1 : P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) / P ^ ((s : ℝ) - θ) =
      P ^ (-(1 - arcDelta0 θ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le, ← Real.rpow_add hP_pos]
    congr 1; ring
  have hdiv2 : P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) / P ^ ((s : ℝ) - θ) =
      P ^ (-(arcDelta0 θ * ((s : ℝ) / θ - 1))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le, ← Real.rpow_add hP_pos]
    congr 1; ring
  have hdiv4 : P ^ ((s : ℝ) - 2 * θ) / P ^ ((s : ℝ) - θ) = P ^ (-θ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le, ← Real.rpow_add hP_pos]
    congr 1; ring
  calc (C₁ * τ * P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) +
          C₂ * τ * P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) +
          C₃ * τ * P ^ ((s : ℝ) - θ) / Real.log P +
          C₄ * τ * (τ + |L|) * P ^ ((s : ℝ) - 2 * θ)) / P ^ ((s : ℝ) - θ)
      = (C₁ * τ) * (P ^ ((s : ℝ) - θ - 1 + arcDelta0 θ) / P ^ ((s : ℝ) - θ)) +
          (C₂ * τ) * (P ^ ((s : ℝ) - θ - arcDelta0 θ * ((s : ℝ) / θ - 1)) /
            P ^ ((s : ℝ) - θ)) +
          (C₃ * τ) * (Real.log P)⁻¹ * (P ^ ((s : ℝ) - θ) / P ^ ((s : ℝ) - θ)) +
          (C₄ * τ * (τ + |L|)) * (P ^ ((s : ℝ) - 2 * θ) / P ^ ((s : ℝ) - θ)) := by ring
    _ = g P := by
        rw [hdiv1, hdiv2, div_self hpow_pos.ne', mul_one, hdiv4]

/-- Major-arc asymptotic `(2.7.1)`–`(2.7.3)`: for $1 \le h$, $\theta > 2$, $s > 2\theta$,
nonzero $\lambda_i \ne 0$, $\tau > 0$, and $L \in \mathbb{R}$, both the lower and upper
Freeman major-arc integrals equal $2 \tau \Omega(s, \theta; \boldsymbol{\lambda}) P^{s - \theta}
+ o(P^{s - \theta})$ as $P \to \infty$. -/
theorem tendsto_majorArc_prod_fracExpSum_div_pow {s h : ℕ} (hh : 1 ≤ h) {θ : ℝ} (hθ : 2 < θ)
    (hs : 2 * θ < (s : ℝ)) {lam : Fin s → ℝ} (hlam : ∀ i, lam i ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (L : ℝ) :
    Tendsto (fun P : ℝ ↦
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanLowerKernel h τ P α : ℂ)) -
        ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ /
          P ^ ((s : ℝ) - θ)) atTop (𝓝 0) ∧
    Tendsto (fun P : ℝ ↦
      ‖(∫ α in majorArc θ P, (∏ i : Fin s, fracExpSum θ P (lam i * α)) *
          CircleMethod.stdExp (-α * L) * (freemanUpperKernel h τ P α : ℂ)) -
        ((2 * τ * singularIntegralFactor θ lam * P ^ ((s : ℝ) - θ) : ℝ) : ℂ)‖ /
          P ^ ((s : ℝ) - θ)) atTop (𝓝 0) := by
  simp_rw [freemanLowerKernel_def, freemanUpperKernel_def]
  exact ⟨tendsto_majorArc_prod_kernel_div_pow hh hθ hs hlam hτ L
      (fun P ↦ τ - τ / Real.log P) (fun _ ↦ τ) (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩),
    tendsto_majorArc_prod_kernel_div_pow hh hθ hs hlam hτ L
      (fun _ ↦ τ) (fun P ↦ τ + τ / Real.log P) (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩)⟩

end Papers.arxiv_2107_14536
