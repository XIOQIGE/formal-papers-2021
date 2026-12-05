module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.BvpEquivalence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Integral Operators and Kernel Bounds

Constructs the continuous Fredholm integral operators and establishes the sharp Green's kernel
integral estimates used in Section 3 of Faouzi Haddouchi, *Existence results for a generalized
fractional boundary value problem in $b$-metric space* (`arXiv:2106.00045v1`), working over
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_00045.bvp_mu_pos`.
- `Papers.arxiv_2106_00045.integral_sub_rpow_deriv`,
  `Papers.arxiv_2106_00045.bvp_kernel_sup_integral_bound`.
- `Papers.arxiv_2106_00045.bvpOperator`, `Papers.arxiv_2106_00045.bvpOperator_apply`,
  `Papers.arxiv_2106_00045.bvpOperator_apply_eq_restrict`.
- `Papers.arxiv_2106_00045.bvpNonnegOperator`,
  `Papers.arxiv_2106_00045.bvpNonnegOperator_apply`,
  `Papers.arxiv_2106_00045.bvpNonnegOperator_apply_eq_restrict`.

## Source correspondence

- `main.tex`, Section 3 (`arXiv:2106.00045v1`):
  - `\eqref{eq3.1}`: `Papers.arxiv_2106_00045.bvpOperator`,
    `Papers.arxiv_2106_00045.bvpNonnegOperator`.
  - Kernel integral evaluation and uniform operator estimate:
    `Papers.arxiv_2106_00045.integral_sub_rpow_deriv`,
    `Papers.arxiv_2106_00045.bvp_kernel_sup_integral_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_00045

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

section Operators

/-- Positivity of the boundary determinant constant $\mu = (\alpha - 1) \varphi'(1)
[\Phi(1)]^{\alpha - 2} - \beta [\Phi(\eta)]^{\alpha - 1}$ when
$\beta < (\alpha - 1) \varphi'(1) [\Phi(1)]^{\alpha - 2} / [\Phi(\eta)]^{\alpha - 1}$. -/
lemma bvp_mu_pos {φ : ℝ → ℝ} {α β η : ℝ}
    (hφ : IsPsiScale φ 0 1) (hη : η ∈ Ioc 0 1)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1)) :
    0 < muConst φ α β η := by
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
  have hΦη_pos : 0 < phiShift φ η := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc hη_cc hη.1)
  have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos hΦη_pos _)).mp hβ_lt
  rw [muConst_def]
  exact sub_pos.mpr hlt

private lemma greensFun_integral_continuousOn {φ : ℝ → ℝ} {α β η : ℝ} {h : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hh : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * h s)
      (Icc 0 1) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_mem : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : EqOn clamp id (Icc (0 : ℝ) 1) := fun x hx ↦ by
    simp [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ greensFun φ α β η (clamp p.1) (clamp p.2)) := by
    have h1 := lem1_4_continuousOn hφ hα hη (β := β)
    have hp : Continuous (fun p : ℝ × ℝ ↦ (clamp p.1, clamp p.2)) :=
      (hclamp_cont.comp continuous_fst).prodMk (hclamp_cont.comp continuous_snd)
    exact h1.comp_continuous hp fun p ↦ ⟨hclamp_mem p.1, hclamp_mem p.2⟩
  have hd_cont : Continuous (fun s : ℝ ↦ deriv φ (clamp s)) :=
    hφ.continuousOn_deriv.comp_continuous hclamp_cont hclamp_mem
  have hh_cont : Continuous (fun s : ℝ ↦ h (clamp s)) :=
    hh.comp_continuous hclamp_cont hclamp_mem
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦
      greensFun φ α β η (clamp p.1) (clamp p.2) * deriv φ (clamp p.2) * h (clamp p.2)) :=
    (hG_cont.mul (hd_cont.comp continuous_snd)).mul (hh_cont.comp continuous_snd)
  have hI_cont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..1,
      greensFun φ α β η (clamp t) (clamp s) * deriv φ (clamp s) * h (clamp s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 1
  refine hI_cont.continuousOn.congr fun t ht ↦ ?_
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [hclamp_eq ht, hclamp_eq hs, id_eq, id_eq]

/-- Fundamental theorem of calculus evaluation of the Green's kernel bound integral:
for `IsPsiScale φ 0 1` and $\alpha > 2$,
$\int_0^1 (\varphi(1) - \varphi(s))^{\alpha - 2} \varphi'(s)\,ds =
\frac{1}{\alpha - 1} [\Phi(1)]^{\alpha - 1}$. -/
theorem integral_sub_rpow_deriv {φ : ℝ → ℝ} {α : ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) :
    (∫ s in (0 : ℝ)..1, (φ 1 - φ s) ^ (α - 2) * deriv φ s) =
      (1 / (α - 1)) * (phiShift φ 1) ^ (α - 1) := by
  have hα1 : 0 < α - 1 := by linarith
  have hα2 : 0 < α - 2 := by linarith
  have hcont : ContinuousOn (fun s ↦ (φ 1 - φ s) ^ (α - 2) * deriv φ s) (Icc 0 1) :=
    ((continuousOn_const.sub hφ.continuousOn).rpow_const fun _ _ ↦ Or.inr hα2.le).mul
      hφ.continuousOn_deriv
  have hint : IntervalIntegrable (fun s ↦ (φ 1 - φ s) ^ (α - 2) * deriv φ s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hcont.integrableOn_Icc
  let F : ℝ → ℝ := fun s ↦ -(1 / (α - 1)) * (φ 1 - φ s) ^ (α - 1)
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    continuousOn_const.mul
      ((continuousOn_const.sub hφ.continuousOn).rpow_const fun _ _ ↦ Or.inr hα1.le)
  have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F ((φ 1 - φ s) ^ (α - 2) * deriv φ s) s := by
    intro s hs
    have hpos : 0 < φ 1 - φ s :=
      sub_pos.mpr (hφ.strictMonoOn (Ioo_subset_Icc_self hs) ⟨zero_le_one, le_rfl⟩ hs.2)
    have hφ_da : HasDerivAt φ (deriv φ s) s := hφ.hasDerivAt_of_mem_Ioo hs
    have h_sub : HasDerivAt (fun x : ℝ ↦ φ 1 - φ x) (-deriv φ s) s :=
      ((hasDerivAt_const s (φ 1)).sub hφ_da).congr_deriv (by ring)
    have h_pow : HasDerivAt (fun x : ℝ ↦ (φ 1 - φ x) ^ (α - 1))
        ((α - 1) * (φ 1 - φ s) ^ (α - 2) * (-deriv φ s)) s := by
      have h := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hpos.ne')).comp s h_sub
      simpa only [Function.comp_def, show α - 1 - 1 = α - 2 by ring] using h
    have h_mul := h_pow.const_mul (-(1 / (α - 1)))
    refine h_mul.congr_deriv ?_
    have hαne : α - 1 ≠ 0 := hα1.ne'
    field_simp [hαne]
  have ha : Tendsto F (𝓝[>] 0) (nhds (F 0)) :=
    (hF_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsGT zero_lt_one) Ico_subset_Icc_self))
  have hb : Tendsto F (𝓝[<] 1) (nhds (F 1)) :=
    (hF_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsLT zero_lt_one) Ioc_subset_Icc_self))
  have heq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint ha hb
  rw [heq]
  dsimp only [F]
  rw [sub_self, Real.zero_rpow hα1.ne', mul_zero, zero_sub]
  simp only [phiShift_def, neg_mul, neg_neg]

/-- Uniform kernel integral estimate: for any continuous $F$ on $[0, 1]$ bounded in absolute value
by $M$,
$\bigl|\int_0^1 \mathcal{G}(t, s) \varphi'(s) F(s)\,ds\bigr| \le
\frac{[\Phi(1)]^{\alpha - 1} \varphi'(1)}{\mu \Gamma(\alpha)} M$ for every $t \in [0, 1]$. -/
lemma bvp_kernel_sup_integral_bound {φ : ℝ → ℝ} {α β η : ℝ}
    (hφ : IsPsiScale φ 0 1) (hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1)
    (hα_lo : 2 < α) (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 1)) {M : ℝ}
    (hF_bound : ∀ s ∈ Icc (0 : ℝ) 1, |F s| ≤ M)
    (t : Icc (0 : ℝ) 1) :
    |∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s * F s| ≤
      ((phiShift φ 1) ^ (α - 1) * deriv φ 1 / (muConst φ α β η * Real.Gamma α)) * M := by
  have hμ_pos : 0 < muConst φ α β η := bvp_mu_pos hφ hη hβ_lt
  have hGam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hden_pos : 0 < muConst φ α β η * Real.Gamma α := mul_pos hμ_pos hGam_pos
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t.1 s) (Icc 0 1) :=
    (lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩
  have hint_lhs : IntervalIntegrable
      (fun s ↦ greensFun φ α β η t.1 s * deriv φ s * F s) volume 0 1 := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ?_
    exact ((hG_cont.mul hφ.continuousOn_deriv).mul hF_cont).integrableOn_Icc
  have hcont_rhs : ContinuousOn
      (fun s ↦ ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
          (muConst φ α β η * Real.Gamma α)) * deriv φ s * M)
      (Icc 0 1) := by
    have hpow : ContinuousOn (fun s ↦ (φ 1 - φ s) ^ (α - 2)) (Icc 0 1) :=
      (continuousOn_const.sub hφ.continuousOn).rpow_const fun _ _ ↦ Or.inr (by linarith)
    exact ((continuousOn_const.mul hpow).div_const _).mul hφ.continuousOn_deriv |>.mul
      continuousOn_const
  have hint_rhs : IntervalIntegrable
      (fun s ↦ ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
          (muConst φ α β η * Real.Gamma α)) * deriv φ s * M)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hcont_rhs.integrableOn_Icc
  have hnorm_le :
      ‖∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s * F s‖ ≤
        ∫ s in (0 : ℝ)..1, ‖greensFun φ α β η t.1 s * deriv φ s * F s‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have habs_int :
      (∫ s in (0 : ℝ)..1, |greensFun φ α β η t.1 s * deriv φ s * F s|) ≤
        ∫ s in (0 : ℝ)..1,
          ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
            (muConst φ α β η * Real.Gamma α)) * deriv φ s * M := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs.norm hint_rhs fun s hs ↦ ?_
    have hG_nn : 0 ≤ greensFun φ α β η t.1 s :=
      lem1_4_nonneg hφ hα_lo hη hβ0 hβ_lt t.2 hs
    have hG_le : greensFun φ α β η t.1 s ≤
        (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) / (muConst φ α β η * Real.Gamma α) :=
      lem1_4_le hφ hφ_ran hα_lo hη hβ0 hβ_lt t.2 hs
    have hd_nn : 0 ≤ deriv φ s := (hφ.deriv_pos s hs).le
    rw [abs_mul, abs_mul, abs_of_nonneg hG_nn, abs_of_nonneg hd_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hG_le hd_nn) (hF_bound s hs) (abs_nonneg _)
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (hφ.deriv_pos 1 h1_cc).le)
        (Real.rpow_nonneg (sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs h1_cc hs.2)) _))
        hden_pos.le) hd_nn)
  have hcalc :
      (∫ s in (0 : ℝ)..1,
        ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
          (muConst φ α β η * Real.Gamma α)) * deriv φ s * M) =
      ((phiShift φ 1) ^ (α - 1) * deriv φ 1 / (muConst φ α β η * Real.Gamma α)) * M := by
    have hfactor : EqOn
        (fun s ↦ ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
          (muConst φ α β η * Real.Gamma α)) * deriv φ s * M)
        (fun s ↦ (((α - 1) * deriv φ 1 * M) / (muConst φ α β η * Real.Gamma α)) *
          ((φ 1 - φ s) ^ (α - 2) * deriv φ s))
        (Icc 0 1) := fun s _ ↦ by ring
    have heq_int :
        (∫ s in (0 : ℝ)..1,
          ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) /
            (muConst φ α β η * Real.Gamma α)) * deriv φ s * M) =
        ∫ s in (0 : ℝ)..1,
          (((α - 1) * deriv φ 1 * M) / (muConst φ α β η * Real.Gamma α)) *
            ((φ 1 - φ s) ^ (α - 2) * deriv φ s) :=
      intervalIntegral.integral_congr fun s hs ↦
        hfactor (by rwa [uIcc_of_le zero_le_one] at hs)
    rw [heq_int, intervalIntegral.integral_const_mul, integral_sub_rpow_deriv hφ hα_lo]
    have hαne : α - 1 ≠ 0 := by linarith
    field_simp [hαne, hden_pos.ne']
  simpa only [Real.norm_eq_abs] using (hnorm_le.trans habs_int).trans_eq hcalc

/-- Fredholm integral operator $\mathcal{A} : C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$
given by $(\mathcal{A} u)(t) = \int_0^1 \mathcal{G}(t, s) \varphi'(s) f(s, u(s))\,ds$ for
$u \in C([0, 1], \mathbb{R})$ and $f \in C([0, 1] \times \mathbb{R}, \mathbb{R})$. -/
noncomputable def bvpOperator {φ : ℝ → ℝ} {α : ℝ} (β : ℝ) {η : ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..1,
      greensFun φ α β η t.1 s * deriv φ s * f s (u ⟨max 0 (min 1 s),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩), by
    let clamp : ℝ → Icc (0 : ℝ) 1 := fun s ↦
      ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hh_cont : ContinuousOn (fun s : ℝ ↦ f s (u (clamp s))) (Icc 0 1) :=
      hf.comp (continuousOn_id.prodMk (u.continuous.comp hclamp_cont).continuousOn)
        fun s hs ↦ ⟨hs, mem_univ _⟩
    have hI := greensFun_integral_continuousOn (φ := φ) (α := α) (β := β) (η := η)
      hφ hα hη hh_cont
    rw [continuousOn_iff_continuous_domRestrict] at hI
    exact hI⟩

/-- Evaluation formula for `bvpOperator` on $[0, 1]$. -/
@[simp, grind =]
lemma bvpOperator_apply {φ : ℝ → ℝ} {α : ℝ} (β : ℝ) {η : ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    bvpOperator β hφ hα hη hf u t =
      ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s *
        f s (u ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) := by
  rw [bvpOperator]
  rfl

/-- Evaluation of `bvpOperator` rewritten in terms of the zero-extension of $u$ from $[0, 1]$ to
$\mathbb{R}$. -/
lemma bvpOperator_apply_eq_restrict {φ : ℝ → ℝ} {α : ℝ} (β : ℝ) {η : ℝ}
    {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ univ))
    (u : C(Icc (0 : ℝ) 1, ℝ)) (t : Icc (0 : ℝ) 1) :
    bvpOperator β hφ hα hη hf u t =
      ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s *
        f s (Function.extend Subtype.val u (fun _ ↦ 0) s) := by
  rw [bvpOperator_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hclamp : max 0 (min 1 s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hext : Function.extend Subtype.val u (fun _ ↦ 0) s = u ⟨s, hs⟩ :=
    Subtype.val_injective.extend_apply u (fun _ ↦ 0) ⟨s, hs⟩
  rw [hext]
  simp_rw [hclamp]

/-- Nonnegative-cone integral operator induced by `bvpOperator` when $f \ge 0$ on
$[0, 1] \times [0, \infty)$ and $0 \le \beta < (\alpha - 1) \varphi'(1)
\frac{[\Phi(1)]^{\alpha - 2}}{[\Phi(\eta)]^{\alpha - 1}}$. -/
noncomputable def bvpNonnegOperator {φ : ℝ → ℝ} {α β η : ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
    (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y)
    (u : {u : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ u t}) :
    {u : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ u t} :=
  ⟨⟨fun t ↦ ∫ s in (0 : ℝ)..1,
      greensFun φ α β η t.1 s * deriv φ s * f s (u.1 ⟨max 0 (min 1 s),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩), by
    let clamp : ℝ → Icc (0 : ℝ) 1 := fun s ↦
      ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hh_cont : ContinuousOn (fun s : ℝ ↦ f s (u.1 (clamp s))) (Icc 0 1) :=
      hf_cont.comp (continuousOn_id.prodMk (u.1.continuous.comp hclamp_cont).continuousOn)
        fun s hs ↦ ⟨hs, u.2 (clamp s)⟩
    have hI := greensFun_integral_continuousOn (φ := φ) (α := α) (β := β) (η := η)
      hφ hα hη hh_cont
    rw [continuousOn_iff_continuous_domRestrict] at hI
    exact hI⟩, by
    intro t
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    have hG_nn := lem1_4_nonneg hφ hα hη hβ0 hβ_lt t.2 hs
    have hd_nn := (hφ.deriv_pos s hs).le
    have hf_nonneg := hf_nn s hs
      (u.1 ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
      (u.2 ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩)
    exact mul_nonneg (mul_nonneg hG_nn hd_nn) hf_nonneg⟩

/-- Evaluation formula for `bvpNonnegOperator` on $[0, 1]$. -/
@[simp, grind =]
lemma bvpNonnegOperator_apply {φ : ℝ → ℝ} {α β η : ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
    (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y)
    (u : {u : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ u t}) (t : Icc (0 : ℝ) 1) :
    (bvpNonnegOperator hφ hα hη hβ0 hβ_lt hf_cont hf_nn u).1 t =
      ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s *
        f s (u.1 ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) := by
  rw [bvpNonnegOperator]
  rfl

/-- Evaluation of `bvpNonnegOperator` rewritten in terms of the zero-extension of $u$ from
$[0, 1]$ to $\mathbb{R}$. -/
lemma bvpNonnegOperator_apply_eq_restrict {φ : ℝ → ℝ} {α β η : ℝ} {f : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
    (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y)
    (u : {u : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ u t}) (t : Icc (0 : ℝ) 1) :
    (bvpNonnegOperator hφ hα hη hβ0 hβ_lt hf_cont hf_nn u).1 t =
      ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s *
        f s (Function.extend Subtype.val u.1 (fun _ ↦ 0) s) := by
  rw [bvpNonnegOperator_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hclamp : max 0 (min 1 s) = s := by
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hext : Function.extend Subtype.val u.1 (fun _ ↦ 0) s = u.1 ⟨s, hs⟩ :=
    Subtype.val_injective.extend_apply u.1 (fun _ ↦ 0) ⟨s, hs⟩
  rw [hext]
  simp_rw [hclamp]

end Operators

end Papers.arxiv_2106_00045
