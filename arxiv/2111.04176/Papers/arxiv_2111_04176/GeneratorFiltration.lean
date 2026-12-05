module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Elin, Fiana Jacobzon, Nikola Tuneski,
   "The Fekete--Szeg\"{o} problem and filtration of generators", arXiv:2111.04176,
   https://arxiv.org/abs/2111.04176. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.HolomorphicSemigroup.Filtration
public import Papers.arxiv_2111_04176.PreliminariesAndStratification

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.UnivalentFunctions.BriotBouquet
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Generator Filtrations $M_{\alpha,1-\alpha}$, Sharp Fekete–Szegö Bounds, and Conjecture 1

This module formalizes Sections 4 and 5 (`\label{sect-our_class}` and `\label{sect-quest}`) of
Mark Elin, Fiana Jacobzon, and Nikola Tuneski, *The Fekete–Szegö problem and filtration of
generators* (`arXiv:2111.04176v1`, public domain `CC0 1.0`), inside
`namespace Papers.arxiv_2111_04176`:

1. **Section 4 setup and Marx–Strohhäcker inclusion**: `isInFiltrationClass_sub_one_right_iff`
   characterizing $M_{\alpha, 1-\alpha}$, the convex-combination inclusion
   `filtrationClass_zero_one_subset_sub_one_right` ($S^*(1/2) \subseteq M_{\alpha, 1-\alpha}$ for
   $0 \le \alpha \le 1$), and counterexamples outside $[0, 1]$ witnessed by $z(1 - z^2)^{-1/2}$.
2. **Theorem 4.1**: monotonicity
   `filtrationClass_sub_one_right_mono` ($M_{\alpha, 1-\alpha} \subseteq M_{\alpha_1, 1-\alpha_1}$
   for $\alpha < \alpha_1 \le 1$) proved via first-order Miller–Mocanu subordination, together with
   the counterexample `not_filtrationClass_one_zero_subset_three_halves` at $\alpha_1 = 3/2 > 1$.
3. **Theorem 4.2**:
   - Generator inclusion `filtrationClass_sub_one_right_subset_generator` ($M_{\alpha, 1-\alpha}
     \subseteq \mathcal{G}$ for $\frac{1}{2} \le \alpha < 2$).
   - Part (i): `IsInFiltrationClass.one_sub_inv_two_mul_lt_re_dslope` ($\mathrm{Re}(f(z)/z) >
     1 - \frac{1}{2\alpha}$ for $\frac{1}{2} < \alpha \le 1$) and exponential semigroup decay
     `IsInFiltrationClass.norm_semigroupOfCaratheodory_le` ($\|\varphi_t(z)\| \le
     \exp(\frac{1 - 2\alpha}{2\alpha} t) \|z\|$).
   - Part (ii): `isGeneratorFiltration_filtrationClass_sub_one_right` ($\{M_{\alpha, 1-\alpha}\}_{
     \alpha \in [1/2, 1]}$ is a generator filtration), `filtrationClass_one_zero_eq_and_ssubset`
     ($M_{1, 0} = \mathcal{A}_{1/2} \subsetneq \mathcal{G}$), Briot–Bouquet extremal construction
     `briotBouquetSubOneRightExtremal`, attainment
     `exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq`, and the sharp supremum
     `sSup_norm_feketeSzego_filtrationClass_sub_one_right`
     ($\sup_{f \in M_{\alpha, 1-\alpha}} |\Phi_\lambda(f)| = \max(\frac{1}{2-\alpha},
     |1 - \lambda|)$).
4. **Section 5: open questions and unconditional proof of Conjecture 1**:
   known generator-inclusion regions `filtrationClass_subset_generator_known_regions` (Open
   Question 4) and `PaperConjectureOne` (`paperConjectureOne`), proving strictness of both
   filtrations $\{M_{0, \beta}\}_{\beta \in [0, 1]}$ and
   $\{M_{\alpha, 1-\alpha}\}_{\alpha \in [1/2, 1]}$ via their sharp Fekete–Szegö suprema at
   $\lambda = 1$.

## Main declarations

- `isInFiltrationClass_sub_one_right_iff`, `filtrationClass_zero_one_subset_sub_one_right`,
  `not_filtrationClass_zero_one_subset_three_halves`,
  `not_filtrationClass_zero_one_subset_neg_one`
- `filtrationClass_sub_one_right_mono`, `not_filtrationClass_one_zero_subset_three_halves`
- `filtrationClass_sub_one_right_subset_generator`,
  `IsInFiltrationClass.one_sub_inv_two_mul_lt_re_dslope`,
  `IsInfinitesimalGeneratorOf.norm_apply_le_exp_of_re_dslope_ge`,
  `IsInFiltrationClass.norm_semigroupOfCaratheodory_le`,
  `isGeneratorFiltration_filtrationClass_sub_one_right`,
  `filtrationClass_one_zero_eq_and_ssubset`, `briotBouquetSubOneRightExtremal`,
  `exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq`,
  `sSup_norm_feketeSzego_filtrationClass_sub_one_right`
- `filtrationClass_zero_left_subset_generator`,
  `isGeneratorFiltration_filtrationClass_zero_left`,
  `filtrationClass_subset_generator_known_regions`, `PaperConjectureOne`, `paperConjectureOne`

## Source correspondence

In `main.tex` (`arXiv:2111.04176v1`):

- Section 4, eq. (4.1) (`\label{g-alpha}`, `main.tex` lines 697–710):
  `isInFiltrationClass_sub_one_right_iff`, `IsInFiltrationClass.re_sub_one_right_gt`,
  `filtrationClass_zero_one_subset_sub_one_right`,
  `not_filtrationClass_zero_one_subset_three_halves`,
  `not_filtrationClass_zero_one_subset_neg_one`.
- Section 4, Theorem 4.1 (`\label{filtration-alpha}`, `main.tex` lines 712–756):
  `IsInFiltrationClass.one_half_lt_re_dslope_of_le_one`, `filtrationClass_sub_one_right_mono`,
  `not_filtrationClass_one_zero_subset_three_halves`.
- Section 4, Theorem 4.2 (`\label{M-alp-1-alp}`, `main.tex` lines 760–810):
  `filtrationClass_sub_one_right_subset_generator`,
  `IsInFiltrationClass.one_sub_inv_two_mul_lt_re_dslope`,
  `IsInfinitesimalGeneratorOf.norm_apply_le_exp_of_re_dslope_ge`,
  `IsInFiltrationClass.norm_semigroupOfCaratheodory_le`,
  `IsInFiltrationClass.norm_semigroupOfCaratheodory_le_of_pos`,
  `IsInFiltrationClass.norm_apply_le_of_isInfinitesimalGeneratorOf`,
  `isGeneratorFiltration_filtrationClass_sub_one_right`,
  `filtrationClass_one_zero_eq_and_ssubset`, `briotBouquetSubOneRightExtremal`,
  `briotBouquetSubOneRightExtremal_spec`,
  `exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq`,
  `bddAbove_norm_feketeSzego_filtrationClass_sub_one_right`,
  `sSup_norm_feketeSzego_filtrationClass_sub_one_right`.
- Section 5 (`\label{sect-quest}`, `main.tex` lines 816–855):
  `filtrationClass_zero_left_subset_generator`,
  `isGeneratorFiltration_filtrationClass_zero_left`,
  `filtrationClass_subset_generator_known_regions`, `PaperConjectureOne`, `paperConjectureOne`.

## Formalization Notes

1. **Section 4 Marx–Strohhäcker remark (`main.tex` line 709) and Theorem 4.1
   (`\label{filtration-alpha}`, `main.tex` lines 712–756)**:
   - On line 709, combining $\mathrm{Re}(f(z)/z) > 1/2$ and $\mathrm{Re}(z f'(z)/f(z)) > 1/2$
     into $\mathrm{Re}\, g_{\alpha, 1-\alpha}(z) > 1/2$ requires both weights $\alpha$ and
     $1 - \alpha$ to be nonnegative ($0 \le \alpha \le 1$, proved in
     `filtrationClass_zero_one_subset_sub_one_right`).
     For $\alpha < 0$ or $1 < \alpha < 2$, the odd starlike function $f(z) = z(1 - z^2)^{-1/2} \in
     S^*(1/2) = M_{0,1}$ fails to lie in $M_{\alpha, 1-\alpha}$: at $\alpha = -1$ and
     $z = \frac{7}{10} + \frac{7}{10}i \in \mathbb{D}$, $\mathrm{Re}\, g_{-1, 2}(f)(z) < 1/2$
     (`not_filtrationClass_zero_one_subset_neg_one`), and at $\alpha = 3/2$ and $z = 19/20 \in
     \mathbb{D}$, $\mathrm{Re}\, g_{3/2, -1/2}(f)(z) < 0 < 1/2$
     (`not_filtrationClass_zero_one_subset_three_halves`).
   - In Theorem 4.1, eq. (4.3) divides by
     $\alpha$ (which vanishes when $\alpha = 0 < \alpha_1$), and lines 744–753 replace $z_0$ by an
     arbitrary $z \in \mathbb{D}$ to conclude $f \in S^*(1/2) \subset M_{\alpha_1, 1-\alpha_1}$.
     For $\alpha < \alpha_1 \le 1$ (covering the entire range $[1/2, 1]$ used in Theorem 4.2(ii)),
     the inclusion $M_{\alpha, 1-\alpha} \subseteq M_{\alpha_1, 1-\alpha_1}$ holds unconditionally
     (`filtrationClass_sub_one_right_mono`), whereas for $\alpha_1 > 1$ it fails: $f(z) =
     z(1 - z^2)^{-1/2} \in S^*(1/2) \subseteq M_{1, 0}$ does not belong to $M_{3/2, -1/2}$
     (`not_filtrationClass_one_zero_subset_three_halves`).
-/

public section
noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2111_04176

private lemma taylorCoeffZero_two (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

/-! ### 1. Section 4 setup and Marx–Strohhäcker inclusion -/

section SectionFourSetup

/-- Characterization of `IsInFiltrationClass α (1 - α) f` (`\label{g-alpha}`, eq. (4.1)):
$f \in \mathcal{A}$, `dslope f 0 z ≠ 0` on `Metric.ball 0 1` whenever `1 - α ≠ 0`, and
`1 / 2 < (α * dslope f 0 z + (1 - α) * logDerivNormalized f z).re` on `Metric.ball 0 1`. -/
theorem isInFiltrationClass_sub_one_right_iff {α : ℝ} {f : ℂ → ℂ} :
    IsInFiltrationClass α (1 - α) f ↔
      IsNormalizedAnalytic f ∧
        (1 - α ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (1 / 2 : ℝ) <
            ((α : ℂ) * dslope f 0 z + ((1 - α : ℝ) : ℂ) * logDerivNormalized f z).re := by
  have hhalf : (α + (1 - α)) / 2 = (1 / 2 : ℝ) := by ring
  rw [isInFiltrationClass_iff]
  refine ⟨fun ⟨hf, hd, _, hre⟩ ↦ ⟨hf, hd, fun z hz ↦ ?_⟩,
    fun ⟨hf, hd, hre⟩ ↦ ⟨hf, hd, fun h ↦ absurd (by ring) h, fun z hz ↦ ?_⟩⟩
  · have h1 := hre z hz
    rw [filtrationDiffOp_sub_one_right, hhalf] at h1
    exact h1
  · rw [filtrationDiffOp_sub_one_right, hhalf]
    exact hre z hz

/-- Pointwise half-plane inequality on `Metric.ball 0 1` for `IsInFiltrationClass α (1 - α) f`. -/
theorem IsInFiltrationClass.re_sub_one_right_gt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α (1 - α) f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) <
      ((α : ℂ) * dslope f 0 z + ((1 - α : ℝ) : ℂ) * logDerivNormalized f z).re :=
  (isInFiltrationClass_sub_one_right_iff.mp hf).2.2 z hz

/-- **Marx–Strohhäcker convex-combination inclusion (`main.tex` line 709, repaired range):**
for every $0 \le \alpha \le 1$, $S^*(1/2) = M_{0, 1} \subseteq M_{\alpha, 1-\alpha}$. -/
theorem filtrationClass_zero_one_subset_sub_one_right {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    filtrationClass 0 1 ⊆ filtrationClass α (1 - α) := by
  intro f hf
  rw [mem_filtrationClass_iff, isInFiltrationClass_zero_one_iff] at hf
  rw [mem_filtrationClass_iff, isInFiltrationClass_sub_one_right_iff]
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mp hf.1, fun _ ↦ hf.2.1, fun z hz ↦ ?_⟩
  have h1 : 1 / 2 < (dslope f 0 z).re := hf.one_half_lt_re_dslope hz
  have h2 : 1 / 2 < (logDerivNormalized f z).re := hf.2.2 z hz
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp; linarith
  · have hsum : α * (dslope f 0 z).re + (1 - α) * (logDerivNormalized f z).re - 1 / 2 =
        α * ((dslope f 0 z).re - 1 / 2) + (1 - α) * ((logDerivNormalized f z).re - 1 / 2) := by
      ring
    have hp1 := mul_pos hα_pos (sub_pos.mpr h1)
    have hp2 := mul_nonneg (sub_nonneg.mpr hα1) (sub_nonneg.mpr h2.le)
    rw [← sub_pos, hsum]; linarith

private lemma odd_starlike_half_vals {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let f : ℂ → ℂ := fun w : ℂ ↦ w * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))
    dslope f 0 z = (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) ∧
      logDerivNormalized f z = (1 - z ^ 2)⁻¹ ∧
      (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) ≠ 0 ∧
      0 < ((1 - z ^ 2) ^ (-(1 / 2 : ℂ))).re ∧
      ((1 - z ^ 2) ^ (-(1 / 2 : ℂ))) ^ 2 = (1 - z ^ 2)⁻¹ := by
  intro f
  have hfS := isStarlikeOfOrder_half_mul_one_sub_sq_cpow
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hfS.1
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsq_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have h1z2_ne : 1 - z ^ 2 ≠ 0 := (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
  have hslit : 1 - z ^ 2 ∈ slitPlane :=
    one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (mem_ball_zero_iff.mpr hsq_lt))
  have hd_eq : Set.EqOn (dslope f 0) (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(1 / 2 : ℂ)))
      (Metric.ball 0 1) := fun w _ ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [hfA.dslope_zero]; simp
    · rw [hfA.dslope_eq_div hw0]; exact mul_div_cancel_left₀ _ hw0
  have hq_ne : (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) ≠ 0 := by
    have h := hfS.2.1 z hz; rwa [hd_eq hz] at h
  have hlog : logDerivNormalized f z = (1 - z ^ 2)⁻¹ := by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
      (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ sq _)).const_sub 1 |>.congr_deriv (by ring)
    have hq_d : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(1 / 2 : ℂ)))
        (z * ((1 - z ^ 2) ^ (-(1 / 2 : ℂ)) * (1 - z ^ 2)⁻¹)) z := by
      refine (hsub.cpow_const (c := -(1 / 2 : ℂ)) hslit).congr_deriv ?_
      rw [show -(1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) + (-1 : ℂ) by ring, cpow_add _ _ h1z2_ne,
        cpow_neg_one]; ring
    rw [logDerivNormalized_def, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hq_d.deriv]
    field_simp [hq_ne, h1z2_ne]; ring
  have hre_pos : 0 < ((1 - z ^ 2) ^ (-(1 / 2 : ℂ))).re := by
    have hre1 := hfS.one_half_lt_re_dslope hz
    rw [hd_eq hz] at hre1; linarith
  have hsq_eq : ((1 - z ^ 2) ^ (-(1 / 2 : ℂ))) ^ 2 = (1 - z ^ 2)⁻¹ := by
    rw [sq, ← cpow_add _ _ h1z2_ne,
      show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring, cpow_neg_one]
  exact ⟨hd_eq hz, hlog, hq_ne, hre_pos, hsq_eq⟩

/-- **Sharpness counterexample at $\alpha = 3/2 \in (1, 2)$ (`main.tex` line 709):**
the odd starlike function $f(z) = z (1 - z^2)^{-1/2} \in S^*(1/2) = M_{0,1}$ fails to belong to
$M_{3/2, -1/2}$ (since $\mathrm{Re}\, g_{3/2, -1/2}(f)(19/20) < 0 < 1/2$). -/
theorem not_filtrationClass_zero_one_subset_three_halves :
    ¬ (filtrationClass 0 1 ⊆ filtrationClass (3 / 2) (1 - 3 / 2)) := by
  intro hsub
  let f : ℂ → ℂ := fun w : ℂ ↦ w * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))
  have hf_mem : f ∈ filtrationClass 0 1 :=
    mem_filtrationClass_iff.mpr (isInFiltrationClass_zero_one_iff.mpr
      isStarlikeOfOrder_half_mul_one_sub_sq_cpow)
  have hz : ((19 / 20 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hre := (mem_filtrationClass_iff.mp (hsub hf_mem)).re_sub_one_right_gt hz
  obtain ⟨hd, hlog, _, hq_pos, hq_sq⟩ := odd_starlike_half_vals hz
  rw [hd, hlog] at hre
  set q : ℂ := (1 - (((19 / 20 : ℝ) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ))
  have him_zero : q.im = 0 := by
    have him := congrArg im hq_sq
    have hval : (1 - (((19 / 20 : ℝ) : ℂ)) ^ 2)⁻¹ = ((400 / 39 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [sq, mul_im, hval, ofReal_im] at him
    exact (mul_eq_zero.mp (show 2 * q.re * q.im = 0 by linarith)).resolve_left (by linarith)
  have hq_re_sq : q.re ^ 2 = 400 / 39 := by
    have hre_sq := congrArg re hq_sq
    have hval : (1 - (((19 / 20 : ℝ) : ℂ)) ^ 2)⁻¹ = ((400 / 39 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [sq, mul_re, him_zero, hval, ofReal_re] at hre_sq; linarith
  have hinv_re : ((1 - (((19 / 20 : ℝ) : ℂ)) ^ 2)⁻¹).re = 400 / 39 := by
    have hval : (1 - (((19 / 20 : ℝ) : ℂ)) ^ 2)⁻¹ = ((400 / 39 : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hval, ofReal_re]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hinv_re] at hre
  nlinarith [sq_nonneg (q.re - 300 / 39)]

/-- **Sharpness counterexample at $\alpha = -1 < 0$ (`main.tex` line 709):**
the odd starlike function $f(z) = z (1 - z^2)^{-1/2} \in S^*(1/2) = M_{0,1}$ fails to belong to
$M_{-1, 2}$ (at $z = \frac{7}{10} + \frac{7}{10} i \in \mathbb{D}$,
$\mathrm{Re}\, g_{-1, 2}(f)(z) < 1/2$). -/
theorem not_filtrationClass_zero_one_subset_neg_one :
    ¬ (filtrationClass 0 1 ⊆ filtrationClass (-1) (1 - (-1))) := by
  intro hsub
  let f : ℂ → ℂ := fun w : ℂ ↦ w * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))
  have hf_mem : f ∈ filtrationClass 0 1 :=
    mem_filtrationClass_iff.mpr (isInFiltrationClass_zero_one_iff.mpr
      isStarlikeOfOrder_half_mul_one_sub_sq_cpow)
  let z₀ : ℂ := (7 / 10 : ℂ) + (7 / 10 : ℂ) * I
  have hz₀_ns : normSq z₀ = 49 / 50 := by
    simp only [z₀, normSq_apply, add_re, add_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat,
      mul_re, mul_im, I_re, I_im]; norm_num
  have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 := by rw [← normSq_eq_norm_sq, hz₀_ns]; norm_num
    nlinarith [norm_nonneg z₀]
  have hre := (mem_filtrationClass_iff.mp (hsub hf_mem)).re_sub_one_right_gt hz₀
  obtain ⟨hd, hlog, _, hq_pos, hq_sq⟩ := odd_starlike_half_vals hz₀
  rw [hd, hlog] at hre
  set q : ℂ := (1 - z₀ ^ 2) ^ (-(1 / 2 : ℂ))
  have hinv_val : (1 - z₀ ^ 2)⁻¹ = (2500 / 4901 : ℂ) + (2450 / 4901 : ℂ) * I := by
    have h1 : 1 - z₀ ^ 2 = (1 : ℂ) - (49 / 50 : ℂ) * I := by
      dsimp only [z₀]; linear_combination -(49 / 100 : ℂ) * I_sq
    rw [h1]
    refine inv_eq_of_mul_eq_one_right ?_
    ring_nf; rw [I_sq]; norm_num
  have hq_re_him : q.re ^ 2 - q.im ^ 2 = 2500 / 4901 ∧ 2 * q.re * q.im = 2450 / 4901 := by
    have hr := congrArg re hq_sq; have hi := congrArg im hq_sq
    rw [sq, mul_re, hinv_val] at hr; rw [sq, mul_im, hinv_val] at hi
    simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat,
      mul_re, mul_im, I_re, I_im] at hr hi
    exact ⟨by linarith, by linarith⟩
  have hq_gt : (3 / 4 : ℝ) < q.re := by
    by_contra hle; push Not at hle
    have h1 : q.re ^ 2 ≤ 9 / 16 := by nlinarith [hq_pos]
    have h2 : (2 * q.re * q.im) ^ 2 = 4 * q.re ^ 2 * (q.re ^ 2 - 2500 / 4901) := by
      have hsub_im : q.im ^ 2 = q.re ^ 2 - 2500 / 4901 := by linarith [hq_re_him.1]
      linear_combination 4 * q.re ^ 2 * hsub_im
    rw [hq_re_him.2] at h2
    nlinarith [sq_nonneg q.re]
  have hinv_re : ((1 - z₀ ^ 2)⁻¹).re = 2500 / 4901 := by
    rw [hinv_val]; simp
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hinv_re] at hre
  linarith

end SectionFourSetup

/-! ### 2. Theorem 4.1: Monotonicity of $M_{\alpha, 1-\alpha}$ for $\alpha < \alpha_1 \le 1$ -/

section FiltrationMonotonicity

private lemma ofReal_div_mul_I_add_one_re_le_neg_half {ρ σ : ℝ} (hσ : σ ≤ -(1 + ρ ^ 2) / 2) :
    ((σ : ℂ) / ((ρ : ℂ) * I + 1)).re ≤ -(1 / 2) := by
  have hden_ne : (ρ : ℂ) * I + 1 ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp at this
  have h1ρ_pos : (0 : ℝ) < 1 + ρ ^ 2 := by positivity
  have h1ρ_ne : ((1 + ρ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1ρ_pos.ne'
  have hdiv : (σ : ℂ) / ((ρ : ℂ) * I + 1) =
      ((σ / (1 + ρ ^ 2) : ℝ) : ℂ) * (1 - (ρ : ℂ) * I) := by
    rw [div_eq_iff hden_ne, ofReal_div]
    apply mul_left_cancel₀ h1ρ_ne
    calc ((1 + ρ ^ 2 : ℝ) : ℂ) * (σ : ℂ)
        = (σ : ℂ) * ((1 - (ρ : ℂ) * I) * ((ρ : ℂ) * I + 1)) := by
            push_cast; linear_combination (σ : ℂ) * (ρ : ℂ) ^ 2 * I_sq
      _ = ((1 + ρ ^ 2 : ℝ) : ℂ) * ((σ : ℂ) / ((1 + ρ ^ 2 : ℝ) : ℂ) *
            (1 - (ρ : ℂ) * I) * ((ρ : ℂ) * I + 1)) := by field_simp [h1ρ_ne]
  rw [hdiv]
  simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im, sub_re, sub_im,
    zero_mul, mul_zero, sub_zero, mul_one]
  exact (div_le_iff₀ h1ρ_pos).mpr (by linarith)

/-- First-order Miller–Mocanu half-plane property: for every $\alpha < 1$, every function
$f \in M_{\alpha, 1-\alpha}$ satisfies $\mathrm{Re}(\mathrm{dslope}\ f\ 0\ z) > 1 / 2$ on
`Metric.ball 0 1` (so $M_{\alpha, 1-\alpha} \subseteq \mathcal{A}_{1/2} = M_{1, 0}$). -/
theorem IsInFiltrationClass.one_half_lt_re_dslope_of_le_one {α : ℝ} (hα : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsInFiltrationClass α (1 - α) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (dslope f 0 z).re := by
  rcases eq_or_lt_of_le hα with rfl | hα_lt
  · exact (isInFiltrationClass_one_zero_iff.mp (by simpa using hf)).one_half_lt_re_dslope hz
  · have h1α : 0 < 1 - α := sub_pos.mpr hα_lt
    have hfA := hf.isNormalizedAnalytic
    have hd_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope f 0 w ≠ 0 :=
      (isInFiltrationClass_sub_one_right_iff.mp hf).2.1 h1α.ne'
    let p : ℂ → ℂ := fun w ↦ 2 * dslope f 0 w - 1
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      (hfA.differentiableOn_dslope.const_mul 2).sub (differentiableOn_const 1)
    have hp0 : p 0 = 1 := by simp only [p]; rw [hfA.dslope_zero]; norm_num
    have hp_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (p w).re := by
      refine re_pos_of_millerMocanu_firstOrder hp_diff hp0 (Ω := {w : ℂ | 0 < w.re})
        (ψ := fun u v _ ↦ ((α / 2 : ℝ) : ℂ) * u + (((1 - α) / 2 : ℝ) : ℂ) +
          ((1 - α : ℝ) : ℂ) * (v / (u + 1))) ?_ ?_
      · intro ρ σ hσ _ _ hmem
        have hle := ofReal_div_mul_I_add_one_re_le_neg_half hσ
        simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
          zero_mul, sub_zero] at hmem
        nlinarith
      · intro w hw
        have hd_at := (hfA.differentiableOn_dslope.differentiableAt
          (isOpen_ball.mem_nhds hw)).hasDerivAt
        have hdp : deriv p w = 2 * deriv (dslope f 0) w := ((hd_at.const_mul 2).sub_const 1).deriv
        have hp1 : p w + 1 = 2 * dslope f 0 w := by dsimp only [p]; ring
        have hdw := hd_ne w hw
        have hψ_eq : ((α / 2 : ℝ) : ℂ) * p w + (((1 - α) / 2 : ℝ) : ℂ) +
            ((1 - α : ℝ) : ℂ) * (w * deriv p w / (p w + 1)) =
            ((α : ℂ) * dslope f 0 w + ((1 - α : ℝ) : ℂ) * logDerivNormalized f w) - 1 / 2 := by
          rw [hp1, hdp, logDerivNormalized_def]
          have hq : w * (2 * deriv (dslope f 0) w) / (2 * dslope f 0 w) =
              w * deriv (dslope f 0) w / dslope f 0 w := by field_simp [hdw]
          rw [hq]; dsimp only [p]; push_cast; ring
        simp only [Set.mem_ofPred_eq, hψ_eq, sub_re, div_ofNat_re, one_re]
        linarith [hf.re_sub_one_right_gt hw]
    have hpz := hp_pos z hz
    simp only [p, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hpz
    linarith

/-- **Theorem 4.1 (`\label{filtration-alpha}`, sharp parameter range):**
for $\alpha < \alpha_1 \le 1$, $M_{\alpha, 1-\alpha} \subseteq M_{\alpha_1, 1-\alpha_1}$. -/
theorem filtrationClass_sub_one_right_mono {α α₁ : ℝ} (hα : α < α₁) (hα₁ : α₁ ≤ 1) :
    filtrationClass α (1 - α) ⊆ filtrationClass α₁ (1 - α₁) := by
  intro f hf
  rw [mem_filtrationClass_iff] at hf ⊢
  have h1α : 0 < 1 - α := by linarith
  have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_ne
  rw [isInFiltrationClass_sub_one_right_iff]
  refine ⟨hf.isNormalizedAnalytic, fun _ ↦ (isInFiltrationClass_sub_one_right_iff.mp hf).2.1 h1α_ne,
    fun z hz ↦ ?_⟩
  have hcomb : ((α₁ : ℂ) * dslope f 0 z + ((1 - α₁ : ℝ) : ℂ) * logDerivNormalized f z) - 1 / 2 =
      (((1 - α₁) / (1 - α) : ℝ) : ℂ) *
        (((α : ℂ) * dslope f 0 z + ((1 - α : ℝ) : ℂ) * logDerivNormalized f z) - 1 / 2) +
      (((α₁ - α) / (1 - α) : ℝ) : ℂ) * (dslope f 0 z - 1 / 2) := by
    rw [ofReal_div, ofReal_div]; field_simp [h1αc]; push_cast; ring
  have hre := congrArg re hcomb
  simp only [sub_re, add_re, re_ofReal_mul, div_ofNat_re, one_re] at hre
  have hg_pos :
      0 < ((α : ℂ) * dslope f 0 z + ((1 - α : ℝ) : ℂ) * logDerivNormalized f z).re - 1 / 2 :=
    sub_pos.mpr (hf.re_sub_one_right_gt hz)
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hg_pos
  have hd_pos : 0 < (dslope f 0 z).re - 1 / 2 :=
    sub_pos.mpr (hf.one_half_lt_re_dslope_of_le_one (by linarith) hz)
  have hc1 : 0 ≤ (1 - α₁) / (1 - α) := div_nonneg (sub_nonneg.mpr hα₁) h1α.le
  have hc2 : 0 < (α₁ - α) / (1 - α) := div_pos (sub_pos.mpr hα) h1α
  have hp1 := mul_nonneg hc1 hg_pos.le
  have hp2 := mul_pos hc2 hd_pos
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [← sub_pos, hre]
  linarith

/-- **Sharpness counterexample to Theorem 4.1 above $\alpha_1 = 1$:**
$M_{1, 0} \not\subseteq M_{3/2, -1/2}$, witnessed by $f(z) = z (1 - z^2)^{-1/2} \in S^*(1/2)
\subseteq M_{1, 0}$. -/
theorem not_filtrationClass_one_zero_subset_three_halves :
    ¬ (filtrationClass 1 (1 - 1) ⊆ filtrationClass (3 / 2) (1 - 3 / 2)) := by
  intro hsub
  exact not_filtrationClass_zero_one_subset_three_halves
    ((filtrationClass_zero_one_subset_sub_one_right zero_le_one le_rfl).trans hsub)

end FiltrationMonotonicity

/-! ### 3. Theorem 4.2: Generator inclusion, semigroup decay, and sharp Fekete–Szegö bounds -/

section TheoremFourTwo

/-- **Theorem 4.2 (`\label{M-alp-1-alp}`, generator inclusion):**
for every $\alpha \in [\frac{1}{2}, 2)$, $M_{\alpha, 1-\alpha} \subseteq \mathcal{G}$. -/
theorem filtrationClass_sub_one_right_subset_generator {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α < 2) :
    filtrationClass α (1 - α) ⊆ {f | IsNormalizedGenerator f} := by
  intro f hf
  rw [mem_filtrationClass_iff] at hf
  rw [Set.mem_ofPred_eq]
  rcases eq_or_ne α 1 with rfl | hα_ne
  · exact IsHalfRealPartAnalytic.isNormalizedGenerator
      (isInFiltrationClass_one_zero_iff.mp (by simpa using hf))
  · have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα_ne.symm
    have hfA := hf.isNormalizedAnalytic
    have hd_ne := (isInFiltrationClass_sub_one_right_iff.mp hf).2.1 h1α
    rw [isNormalizedGenerator_iff]
    refine ⟨hfA, isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hfA.differentiableOn_dslope, fun z hz ↦ ?_⟩, hfA.dslope_zero⟩⟩
    suffices hall : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 w).re from (hall z hz).le
    by_contra hnot
    obtain ⟨z₀, ρ, σ, _, _, hz₀, _, _, hpz₀, hzdp, _, _, _⟩ :=
      exists_millerMocanu_boundary_point hfA.differentiableOn_dslope hfA.dslope_zero hnot
    have hρ_ne : ρ ≠ 0 := fun hρ0 ↦ hd_ne z₀ hz₀ (by rw [hpz₀, hρ0]; simp)
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ_ne
    have hlog_z₀ : logDerivNormalized f z₀ = 1 + (σ : ℂ) / ((ρ : ℂ) * I) := by
      rw [logDerivNormalized_def, hpz₀, hzdp]
    have hgt := hf.re_sub_one_right_gt hz₀
    rw [hpz₀, hlog_z₀] at hgt
    have hdiv_re : ((σ : ℂ) / ((ρ : ℂ) * I)).re = 0 := by
      rw [show (σ : ℂ) / ((ρ : ℂ) * I) = ((-(σ / ρ) : ℝ) : ℂ) * I by
        push_cast; field_simp [hρc, I_ne_zero]; linear_combination (σ : ℂ) * I_sq]
      simp
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, one_re, hdiv_re] at hgt
    linarith

/-- **Theorem 4.2(i) (`main.tex` line 789, Miller–Mocanu half-plane bound):**
for $\frac{1}{2} < \alpha \le 1$ and $f \in M_{\alpha, 1-\alpha}$,
$1 - \frac{1}{2\alpha} < \mathrm{Re}(\mathrm{dslope}\ f\ 0\ z)$ throughout `Metric.ball 0 1`. -/
theorem IsInFiltrationClass.one_sub_inv_two_mul_lt_re_dslope {α : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInFiltrationClass α (1 - α) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - 1 / (2 * α) < (dslope f 0 z).re := by
  have hα_pos : 0 < α := by linarith
  have h2α_pos : 0 < 2 * α - 1 := by linarith
  have hα_ne : (2 * α : ℝ) ≠ 0 := (by linarith : (2 * α : ℝ) ≠ 0)
  have hfA := hf.isNormalizedAnalytic
  have hd_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, dslope f 0 w ≠ 0 := fun w hw h0 ↦ by
    have hgt := hf.one_half_lt_re_dslope_of_le_one hα2 hw
    rw [h0, zero_re] at hgt; linarith
  let p : ℂ → ℂ := fun w ↦ ((2 * α : ℝ) : ℂ) * dslope f 0 w - ((2 * α - 1 : ℝ) : ℂ)
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hfA.differentiableOn_dslope.const_mul ((2 * α : ℝ) : ℂ)).sub (differentiableOn_const _)
  have hp0 : p 0 = 1 := by
    dsimp only [p]; rw [hfA.dslope_zero]; push_cast; ring
  have hp_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (p w).re := by
    refine re_pos_of_millerMocanu_firstOrder hp_diff hp0 (Ω := {w : ℂ | 0 < w.re})
      (ψ := fun u v _ ↦ (1 / 2 : ℂ) * u +
        ((1 - α : ℝ) : ℂ) * (v / (u + ((2 * α - 1 : ℝ) : ℂ)))) ?_ ?_
    · intro ρ σ hσ _ _ hmem
      have hden_ne : (ρ : ℂ) * I + ((2 * α - 1 : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg re h0; simp at this; linarith
      have hd_pos : (0 : ℝ) < (2 * α - 1) ^ 2 + ρ ^ 2 := by positivity
      have hdc_ne : (((2 * α - 1) ^ 2 + ρ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd_pos.ne'
      have hdiv : (σ : ℂ) / ((ρ : ℂ) * I + ((2 * α - 1 : ℝ) : ℂ)) =
          ((σ / ((2 * α - 1) ^ 2 + ρ ^ 2) : ℝ) : ℂ) *
            (((2 * α - 1 : ℝ) : ℂ) - (ρ : ℂ) * I) := by
        rw [div_eq_iff hden_ne, ofReal_div]
        apply mul_left_cancel₀ hdc_ne
        calc (((2 * α - 1) ^ 2 + ρ ^ 2 : ℝ) : ℂ) * (σ : ℂ)
            = (σ : ℂ) * ((((2 * α - 1 : ℝ) : ℂ) - (ρ : ℂ) * I) *
                ((ρ : ℂ) * I + ((2 * α - 1 : ℝ) : ℂ))) := by
                push_cast; linear_combination (σ : ℂ) * (ρ : ℂ) ^ 2 * I_sq
          _ = (((2 * α - 1) ^ 2 + ρ ^ 2 : ℝ) : ℂ) *
                ((σ : ℂ) / (((2 * α - 1) ^ 2 + ρ ^ 2 : ℝ) : ℂ) *
                  (((2 * α - 1 : ℝ) : ℂ) - (ρ : ℂ) * I) *
                  ((ρ : ℂ) * I + ((2 * α - 1 : ℝ) : ℂ))) := by field_simp [hdc_ne]
      simp only [Set.mem_ofPred_eq, hdiv, add_re, mul_re, div_ofNat_re, one_re, div_ofNat_im,
        one_im, zero_div, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, zero_mul, mul_zero,
        sub_zero, mul_one] at hmem
      have hσ_neg : σ < 0 := by nlinarith [sq_nonneg ρ]
      have hfrac_neg : σ / ((2 * α - 1) ^ 2 + ρ ^ 2) < 0 := div_neg_of_neg_of_pos hσ_neg hd_pos
      nlinarith [sub_nonneg.mpr hα2, mul_neg_of_neg_of_pos hfrac_neg h2α_pos]
    · intro w hw
      have hd_at := (hfA.differentiableOn_dslope.differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdp : deriv p w = ((2 * α : ℝ) : ℂ) * deriv (dslope f 0) w :=
        ((hd_at.const_mul ((2 * α : ℝ) : ℂ)).sub_const _).deriv
      have hp1 : p w + ((2 * α - 1 : ℝ) : ℂ) = ((2 * α : ℝ) : ℂ) * dslope f 0 w := by
        dsimp only [p]; ring
      have hdw := hd_ne w hw
      have h2αc : ((2 * α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα_ne
      have hψ_eq : (1 / 2 : ℂ) * p w +
          ((1 - α : ℝ) : ℂ) * (w * deriv p w / (p w + ((2 * α - 1 : ℝ) : ℂ))) =
          ((α : ℂ) * dslope f 0 w + ((1 - α : ℝ) : ℂ) * logDerivNormalized f w) - 1 / 2 := by
        rw [hp1, hdp, logDerivNormalized_def]
        have hq : w * (((2 * α : ℝ) : ℂ) * deriv (dslope f 0) w) /
            (((2 * α : ℝ) : ℂ) * dslope f 0 w) =
            w * deriv (dslope f 0) w / dslope f 0 w := by field_simp [h2αc, hdw]
        rw [hq]; dsimp only [p]; push_cast; ring
      simp only [Set.mem_ofPred_eq, hψ_eq, sub_re, div_ofNat_re, one_re]
      linarith [hf.re_sub_one_right_gt hw]
  have hpz := hp_pos z hz
  simp only [p, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hpz
  have hdiv : 1 - 1 / (2 * α) = (2 * α - 1) / (2 * α) := by field_simp [hα_ne]
  rw [hdiv, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * α)]
  linarith

/-- **Exponential semigroup growth decay from a uniform lower bound on `Re(f(w)/w)`
([BCDES, Proposition 2.7]):** if `f` generates a holomorphic semigroup `φ` on `Metric.ball 0 1`,
`f 0 = 0`, and `c ≤ (dslope f 0 w).re` for all `w ∈ Metric.ball 0 1`, then
`‖φ t z‖ ≤ Real.exp (-c * t) * ‖z‖` for all `z ∈ Metric.ball 0 1` and `0 ≤ t`. -/
theorem IsInfinitesimalGeneratorOf.norm_apply_le_exp_of_re_dslope_ge
    {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} (hφ : IsInfinitesimalGeneratorOf f φ) (hf0 : f 0 = 0)
    {c : ℝ} (hc : ∀ w ∈ Metric.ball (0 : ℂ) 1, c ≤ (dslope f 0 w).re)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t z‖ ≤ Real.exp (-c * t) * ‖z‖ := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s) * ‖φ s z‖ ^ 2
  have hEd_within : ∀ s ≥ 0, HasDerivWithinAt E
      (Real.exp (2 * c * s) * (2 * c * ‖φ s z‖ ^ 2 - 2 * ‖φ s z‖ ^ 2 * (dslope f 0 (φ s z)).re))
      (Set.Ici 0) s := fun s hs ↦ by
    have hd1 : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (2 * c * r))
        (Real.exp (2 * c * s) * (2 * c)) (Set.Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp.hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun r : ℝ ↦ ‖φ r z‖ ^ 2)
        (-(2 * ‖φ s z‖ ^ 2 * (dslope f 0 (φ s z)).re)) (Set.Ici 0) s := by
      refine (hasDerivWithinAt_norm_sq (hφ.hasDerivWithinAt hz hs)).congr_deriv ?_
      have hfs : f (φ s z) = φ s z * dslope f 0 (φ s z) := by
        have h := sub_smul_dslope f 0 (φ s z)
        rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h; exact h.symm
      have huu : starRingEnd ℂ (φ s z) * φ s z = ((‖φ s z‖ ^ 2 : ℝ) : ℂ) := by
        rw [conj_mul']; push_cast; rfl
      have hmul : starRingEnd ℂ (φ s z) * -f (φ s z) =
          -(((‖φ s z‖ ^ 2 : ℝ) : ℂ) * dslope f 0 (φ s z)) := by
        rw [hfs]; linear_combination -dslope f 0 (φ s z) * huu
      rw [hmul, neg_re, re_ofReal_mul]; ring
    exact (hd1.mul hd2).congr_deriv (by ring)
  have hEd_pos : ∀ s > 0, HasDerivAt E
      (Real.exp (2 * c * s) * (2 * c * ‖φ s z‖ ^ 2 - 2 * ‖φ s z‖ ^ 2 * (dslope f 0 (φ s z)).re))
      s := fun s hs ↦ (hEd_within s hs.le).hasDerivAt (Ici_mem_nhds hs)
  have hE_anti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (hEd_within s hs).continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hEd_pos s hs).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hEd_pos s hs).deriv]
        have hw := hc (φ s z) (hφ.isHolomorphicSemigroup.mem_ball hs.le hz)
        nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg ‖φ s z‖), Real.exp_pos (2 * c * s)]
  have hle : E t ≤ E 0 := hE_anti (le_refl 0) ht ht
  dsimp only [E] at hle
  rw [mul_zero, Real.exp_zero, one_mul, hφ.isHolomorphicSemigroup.zero_apply hz] at hle
  have hsq : ‖φ t z‖ ^ 2 ≤ (Real.exp (-c * t) * ‖z‖) ^ 2 := by
    calc ‖φ t z‖ ^ 2 = Real.exp (-(2 * c * t)) * (Real.exp (2 * c * t) * ‖φ t z‖ ^ 2) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(2 * c * t)) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = (Real.exp (-c * t) * ‖z‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
  nlinarith [norm_nonneg (φ t z), mul_nonneg (Real.exp_pos (-c * t)).le (norm_nonneg z)]

/-- **Theorem 4.2(i) (`\label{M-alp-1-alp}`, `main.tex` line 764):**
for $\frac{1}{2} \le \alpha \le 1$, $f \in M_{\alpha, 1-\alpha}$, $z \in \mathbb{D}$, and $t \ge 0$,
the generated semigroup $\varphi_t = \mathrm{semigroupOfCaratheodory}(\mathrm{dslope}\ f\ 0)_t$
satisfies $\|\varphi_t(z)\| \le e^{\frac{1 - 2\alpha}{2\alpha} t} \|z\|$. -/
theorem IsInFiltrationClass.norm_semigroupOfCaratheodory_le {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInFiltrationClass α (1 - α) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖semigroupOfCaratheodory (dslope f 0) t z‖ ≤
      Real.exp ((1 - 2 * α) / (2 * α) * t) * ‖z‖ := by
  have hg : IsNormalizedGenerator f :=
    filtrationClass_sub_one_right_subset_generator hα1 (by linarith)
      (mem_filtrationClass_iff.mpr hf)
  have hgen := hg.isInfinitesimalGeneratorOf_semigroupOfCaratheodory
  have hα_pos : 0 < α := by linarith
  have hα_ne : (2 * α : ℝ) ≠ 0 := (by linarith : (2 * α : ℝ) ≠ 0)
  have hneg : -(1 - 1 / (2 * α)) = (1 - 2 * α) / (2 * α) := by field_simp [hα_ne]; ring
  rw [← hneg]
  refine IsInfinitesimalGeneratorOf.norm_apply_le_exp_of_re_dslope_ge hgen
    hf.isNormalizedAnalytic.map_zero (fun w hw ↦ ?_) hz ht
  rcases eq_or_lt_of_le hα1 with rfl | hα_gt
  · have hnn := (isCaratheodoryOnDisc_iff.mp
      (isNormalizedCaratheodory_iff.mp hg.isNormalizedCaratheodory_dslope).1).2 w hw
    linarith
  · exact (hf.one_sub_inv_two_mul_lt_re_dslope hα_gt hα2 hw).le

/-- Strict-time (`0 < t`) form of `IsInFiltrationClass.norm_semigroupOfCaratheodory_le` matching
`main.tex` line 764. -/
theorem IsInFiltrationClass.norm_semigroupOfCaratheodory_le_of_pos {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInFiltrationClass α (1 - α) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 < t) :
    ‖semigroupOfCaratheodory (dslope f 0) t z‖ ≤
      Real.exp ((1 - 2 * α) / (2 * α) * t) * ‖z‖ :=
  hf.norm_semigroupOfCaratheodory_le hα1 hα2 hz ht.le

/-- **Theorem 4.2(i) for an arbitrary semigroup `φ` generated by `f`:**
for $\frac{1}{2} \le \alpha \le 1$, $f \in M_{\alpha, 1-\alpha}$, and
`IsInfinitesimalGeneratorOf f φ`,
$\|\varphi_t(z)\| \le e^{\frac{1 - 2\alpha}{2\alpha} t} \|z\|$. -/
theorem IsInFiltrationClass.norm_apply_le_of_isInfinitesimalGeneratorOf {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) {f : ℂ → ℂ} (hf : IsInFiltrationClass α (1 - α) f)
    {φ : ℝ → ℂ → ℂ} (hφ : IsInfinitesimalGeneratorOf f φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t z‖ ≤ Real.exp ((1 - 2 * α) / (2 * α) * t) * ‖z‖ := by
  have hg : IsNormalizedGenerator f :=
    filtrationClass_sub_one_right_subset_generator hα1 (by linarith)
      (mem_filtrationClass_iff.mpr hf)
  rw [eq_semigroupOfCaratheodory_of_isInfinitesimalGeneratorOf hg hφ ht hz]
  exact hf.norm_semigroupOfCaratheodory_le hα1 hα2 hz ht

/-- **Theorem 4.2(ii) (`\label{M-alp-1-alp}`, filtration property):**
the family $\{M_{\alpha, 1-\alpha}\}_{\alpha \in [1/2, 1]}$ is a generator filtration of
$\mathcal{G}$. -/
theorem isGeneratorFiltration_filtrationClass_sub_one_right :
    IsGeneratorFiltration (Set.Icc (1 / 2 : ℝ) 1) (fun α ↦ filtrationClass α (1 - α)) := by
  refine isGeneratorFiltration_iff.mpr ⟨isConnected_Icc (by norm_num), fun α hα f hf ↦ ?_,
    fun α₁ α₂ hα₁ hα₂ hle ↦ ?_⟩
  · exact filtrationClass_sub_one_right_subset_generator hα.1 (by linarith [hα.2]) hf
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · exact filtrationClass_sub_one_right_mono hlt hα₂.2

/-- **Theorem 4.2(ii) (`main.tex` line 767):**
$M_{1, 0} = \mathcal{A}_{1/2} \subsetneq \mathcal{G}$. -/
theorem filtrationClass_one_zero_eq_and_ssubset :
    filtrationClass 1 (1 - 1) = {f | IsHalfRealPartAnalytic f} ∧
      filtrationClass 1 (1 - 1) ⊂ {f | IsNormalizedGenerator f} := by
  rw [sub_self]
  exact ⟨filtrationClass_one_zero, filtrationClass_one_zero_ssubset_generator⟩

/-- The Briot–Bouquet extremal function $f^{(2)}(z) = z q^{(2)}(z) \in M_{\alpha, 1-\alpha}$
($\frac{1}{2} \le \alpha < 1$) solving $g_{\alpha, 1-\alpha}(f^{(2)})(z) = \frac{1}{1 - z^2}$
(`main.tex` lines 800–809). -/
noncomputable def briotBouquetSubOneRightExtremal (α : ℝ) (z : ℂ) : ℂ :=
  z * briotBouquetDiscSol ((α / (1 - α) : ℝ) : ℂ) 0
    (fun w : ℂ ↦ 1 + ((1 / α : ℝ) : ℂ) * (w ^ 2 / (1 - w ^ 2))) z

/-- Properties of `briotBouquetSubOneRightExtremal α` for $\frac{1}{2} \le \alpha < 1$:
membership in $M_{\alpha, 1-\alpha}$, Taylor coefficients $a_2 = 0$ and $a_3 = 1/(2 - \alpha)$, and
Fekete–Szegö value $\Phi_\lambda(f^{(2)}) = 1 / (2 - \alpha)$. -/
theorem briotBouquetSubOneRightExtremal_spec {α : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α < 1) :
    let f := briotBouquetSubOneRightExtremal α
    IsInFiltrationClass α (1 - α) f ∧
      taylorCoeffZero f 2 = 0 ∧
      taylorCoeffZero f 3 = ((1 / (2 - α) : ℝ) : ℂ) ∧
      ∀ lam : ℂ, feketeSzego f lam = ((1 / (2 - α) : ℝ) : ℂ) := by
  intro f
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα2
  have h2α_pos : 0 < 2 - α := by linarith
  let β : ℂ := ((α / (1 - α) : ℝ) : ℂ)
  have hβ_ne : β ≠ 0 := ofReal_ne_zero.mpr (div_pos hα_pos h1α_pos).ne'
  let h : ℂ → ℂ := fun w : ℂ ↦ 1 + ((1 / α : ℝ) : ℂ) * (w ^ 2 / (1 - w ^ 2))
  have h1z2_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ^ 2 ≠ 0 := fun w hw ↦ by
    have hw_lt := mem_ball_zero_iff.mp hw
    have hsq_lt : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_const _).mul
      ((differentiableOn_id.pow 2).div ((differentiableOn_const 1).sub (differentiableOn_id.pow 2))
        h1z2_ne))
  have hP_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (β * h w + 0).re := fun w hw ↦ by
    have hw2_mem : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    have hrew : β * h w + 0 = (((1 - α)⁻¹ : ℝ) : ℂ) *
        ((((α - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * cayleyCaratheodoryKernel (w ^ 2))) := by
      dsimp only [β, h]; rw [cayleyCaratheodoryKernel_apply]; push_cast
      field_simp [h1α_pos.ne', hα_pos.ne', h1z2_ne w hw]; ring
    rw [hrew, re_ofReal_mul, add_re, ofReal_re, mul_re, div_ofNat_re, one_re, div_ofNat_im,
      one_im, zero_div, zero_mul, sub_zero]
    exact mul_pos (inv_pos.mpr h1α_pos) (by
      linarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem])
  obtain ⟨hq_sol, _⟩ := briotBouquetDiscSol_spec hβ_ne hh_diff hP_pos
  let q : ℂ → ℂ := briotBouquetDiscSol β 0 h
  have hq0 : q 0 = 1 := by
    dsimp only [q]
    have h0 : h 0 = 1 := by simp [h]
    exact hq_sol.map_zero.trans h0
  have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := fun w hw hq0' ↦ by
    have hden := hq_sol.denom_ne_zero hw
    change β * q w + 0 ≠ 0 at hden
    rw [hq0', mul_zero, add_zero] at hden; exact hden rfl
  have hf_eq : f = fun w : ℂ ↦ w * q w := rfl
  have hf_d0 : HasDerivAt f 1 0 := by
    have hq_at : HasDerivAt q (deriv q 0) 0 :=
      (hq_sol.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    simpa [hf_eq, hq0] using (hasDerivAt_id' (0 : ℂ)).fun_mul hq_at
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hq_sol.differentiableOn, by simp [hf_eq],
      hf_d0.deriv⟩
  have hd_eq : Set.EqOn (dslope f 0) q (Metric.ball 0 1) := fun w _ ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [hfA.dslope_zero, hq0]
    · rw [hfA.dslope_eq_div hw0, hf_eq]; exact mul_div_cancel_left₀ _ hw0
  have hg_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      filtrationDiffOp α (1 - α) f w = (1 - w ^ 2)⁻¹ := fun w hw ↦ by
    have hode : q w + w * deriv q w / (β * q w + 0) = h w := hq_sol.ode_eq hw
    rw [add_zero] at hode
    have hlog : logDerivNormalized f w = 1 + w * deriv q w / q w := by
      rw [logDerivNormalized_def, hd_eq hw,
        (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq]
    rw [filtrationDiffOp_sub_one_right, hd_eq hw, hlog]
    have hqw := hq_ne w hw; have h1w := h1z2_ne w hw
    have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα_pos.ne'
    have h1αc : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α_pos.ne'
    dsimp only [β, h] at hode
    generalize q w = qw at hqw hode ⊢
    generalize deriv q w = dqw at hode ⊢
    rw [ofReal_div, ofReal_sub, ofReal_div] at hode
    rw [ofReal_sub]
    field_simp [hqw, h1w, hαc, h1αc] at hode ⊢
    push_cast at hode ⊢
    linear_combination hode
  have hf_mem : IsInFiltrationClass α (1 - α) f := by
    rw [isInFiltrationClass_sub_one_right_iff]
    refine ⟨hfA, fun _ w hw ↦ hd_eq hw ▸ hq_ne w hw, fun w hw ↦ ?_⟩
    rw [← filtrationDiffOp_sub_one_right, hg_eq w hw]
    have hrew : (1 - w ^ 2)⁻¹ = (1 / 2 : ℂ) * (1 + cayleyCaratheodoryKernel (w ^ 2)) := by
      rw [cayleyCaratheodoryKernel_apply]; field_simp [h1z2_ne w hw]; ring
    have hw2_mem : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    rw [hrew, mul_re, div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero,
      add_re, one_re]
    linarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem]
  have hinv_d : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun u : ℂ ↦ (1 - u ^ 2)⁻¹) (2 * w * ((1 - w ^ 2) ^ 2)⁻¹) w := fun w hw ↦ by
    have hp := ((hasDerivAt_id' w).fun_mul (hasDerivAt_id' w)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)
    have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (-2 * w) w :=
      (hp.const_sub 1).congr_deriv (by ring)
    exact (hsub.fun_inv (h1z2_ne w hw)).congr_deriv (by ring)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev_g : filtrationDiffOp α (1 - α) f =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ (1 - w ^ 2)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hg_eq
  have ht1 : taylorCoeffZero (filtrationDiffOp α (1 - α) f) 1 = 0 := by
    rw [taylorCoeffZero_one, hev_g.deriv_eq, (hinv_d 0 h0).deriv]; norm_num
  have ht2 : taylorCoeffZero (filtrationDiffOp α (1 - α) f) 2 = 1 := by
    have hsq_d0 : HasDerivAt (fun z : ℂ ↦ ((1 - z ^ 2) ^ 2)⁻¹) 0 0 :=
      (((hinv_d 0 h0).fun_mul (hinv_d 0 h0)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [← inv_pow, sq])).congr_deriv (by norm_num)
    have hev_d : deriv (fun u : ℂ ↦ (1 - u ^ 2)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ 2 * w * ((1 - w ^ 2) ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw ↦ (hinv_d w hw).deriv
    have hd2_eq : deriv (deriv (fun u : ℂ ↦ (1 - u ^ 2)⁻¹)) 0 = 2 := by
      rw [hev_d.deriv_eq]
      exact (((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_mul hsq_d0).deriv.trans (by norm_num)
    rw [taylorCoeffZero_two, hev_g.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
      hd2_eq]; norm_num
  have ha2 : taylorCoeffZero f 2 = 0 := by
    have hc1 := taylorCoeffZero_filtrationDiffOp_one α (1 - α) hfA
    rw [ht1, show ((2 - α - (1 - α) : ℝ) : ℂ) = 1 by push_cast; ring, one_mul] at hc1
    exact hc1.symm
  have ha3 : taylorCoeffZero f 3 = ((1 / (2 - α) : ℝ) : ℂ) := by
    have hc2 := taylorCoeffZero_filtrationDiffOp_two α (1 - α) hfA
    rw [ht2, ha2, zero_pow two_ne_zero, mul_zero, sub_zero,
      show ((6 - 5 * α - 4 * (1 - α) : ℝ) : ℂ) = ((2 - α : ℝ) : ℂ) by push_cast; ring] at hc2
    have h2αc : ((2 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h2α_pos.ne'
    rw [ofReal_div, ofReal_one]; exact eq_div_of_mul_eq h2αc (by linear_combination -hc2)
  refine ⟨hf_mem, ha2, ha3, fun lam ↦ ?_⟩
  rw [feketeSzego_apply, ha2, ha3]; ring

/-- **Theorem 4.2(ii) (`\label{M-alp-1-alp}`, attainment):**
for every $\frac{1}{2} \le \alpha \le 1$ and $\lambda \in \mathbb{C}$, there exists
$f \in M_{\alpha, 1-\alpha}$ attaining
$\|\Phi_\lambda(f)\| = \max\left(\frac{1}{2 - \alpha}, |1 - \lambda|\right)$. -/
theorem exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (lam : ℂ) :
    ∃ f : ℂ → ℂ, IsInFiltrationClass α (1 - α) f ∧
      ‖feketeSzego f lam‖ = max (1 / (2 - α)) ‖1 - lam‖ := by
  by_cases hcase : ‖1 - lam‖ ≤ 1 / (2 - α)
  · rcases eq_or_lt_of_le hα2 with rfl | hα_lt
    · refine ⟨fun z : ℂ ↦ z / (1 - z ^ 2), ?_, ?_⟩
      · have hmem : (fun z : ℂ ↦ z / (1 - z ^ 2)) ∈ filtrationClass 1 (1 - 1) := by
          rw [filtrationClass_one_zero_eq_and_ssubset.1]
          exact isHalfRealPartAnalytic_div_one_sub_sq
        exact mem_filtrationClass_iff.mp hmem
      · rw [feketeSzego_div_one_sub_sq, norm_one, max_eq_left (by norm_num at hcase ⊢; linarith)]
        norm_num
    · obtain ⟨hf_mem, _, _, hfs⟩ := briotBouquetSubOneRightExtremal_spec hα1 hα_lt
      refine ⟨briotBouquetSubOneRightExtremal α, hf_mem, ?_⟩
      rw [hfs lam, norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith)),
        max_eq_left hcase]
  · push Not at hcase
    refine ⟨fun z : ℂ ↦ z / (1 - z), ?_, ?_⟩
    · have hf01 : (fun z : ℂ ↦ z / (1 - z)) ∈ filtrationClass 0 1 :=
        mem_filtrationClass_iff.mpr (isInFiltrationClass_zero_one_iff.mpr
          isStarlikeOfOrder_half_div_one_sub)
      exact mem_filtrationClass_iff.mp
        (filtrationClass_zero_one_subset_sub_one_right (by linarith) hα2 hf01)
    · rw [feketeSzego_div_one_sub, max_eq_right hcase.le]

/-- Boundedness above of `{‖feketeSzego f lam‖ | f ∈ filtrationClass α (1 - α)}` for `α ≤ 1`. -/
theorem bddAbove_norm_feketeSzego_filtrationClass_sub_one_right {α : ℝ}
    (hα2 : α ≤ 1) (lam : ℂ) :
    BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' filtrationClass α (1 - α)) := by
  refine ⟨max (1 / (2 - α)) ‖1 - lam‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hle := (mem_filtrationClass_iff.mp hf).norm_feketeSzego_le (by linarith) (by linarith) lam
  rwa [filtrationFeketeBound_sub_one_right] at hle

/-- **Theorem 4.2(ii) (`\label{M-alp-1-alp}`, sharp Fekete–Szegö supremum):**
for every $\frac{1}{2} \le \alpha \le 1$ and $\lambda \in \mathbb{C}$,
$$\sup_{f \in M_{\alpha, 1-\alpha}} |\Phi_\lambda(f)| =
  \max\left(\frac{1}{2 - \alpha}, |1 - \lambda|\right).$$ -/
theorem sSup_norm_feketeSzego_filtrationClass_sub_one_right {α : ℝ}
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) (lam : ℂ) :
    sSup ((fun f ↦ ‖feketeSzego f lam‖) '' filtrationClass α (1 - α)) =
      max (1 / (2 - α)) ‖1 - lam‖ := by
  obtain ⟨f₀, hf₀, heq₀⟩ := exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq hα1 hα2 lam
  refine le_antisymm
    (csSup_le ⟨‖feketeSzego f₀ lam‖, f₀, mem_filtrationClass_iff.mpr hf₀, rfl⟩ ?_)
    (heq₀ ▸ le_csSup (bddAbove_norm_feketeSzego_filtrationClass_sub_one_right hα2 lam)
      ⟨f₀, mem_filtrationClass_iff.mpr hf₀, rfl⟩)
  rintro _ ⟨f, hf, rfl⟩
  have hle := (mem_filtrationClass_iff.mp hf).norm_feketeSzego_le (by linarith) (by linarith) lam
  rwa [filtrationFeketeBound_sub_one_right] at hle

end TheoremFourTwo

/-! ### 4. Section 5: Open questions and unconditional proof of Conjecture 1 -/

section OpenQuestionsAndConjecture

private lemma one_add_mul_deriv2_div_eq_logDerivNormalized_add {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z * deriv (deriv f) z / deriv f z =
      logDerivNormalized f z + z * deriv (logDerivNormalized f) z / logDerivNormalized f z := by
  let d : ℂ → ℂ := dslope f 0
  let L : ℂ → ℂ := logDerivNormalized f
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hf.differentiableOn hd
  have hdf_eq : Set.EqOn (deriv f) (fun w ↦ d w * L w) (Metric.ball 0 1) := fun w hw ↦ by
    have hmul : f = fun u ↦ u * d u := funext hf.eq_mul_dslope
    have hd1 : deriv f w = d w + w * deriv d w := by
      rw [hmul]
      exact (((hasDerivAt_id' w).fun_mul
        (hd_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_deriv
        (by ring)).deriv
    rw [hd1]; dsimp only [L, d]; rw [logDerivNormalized_def]; field_simp [hd w hw]
  have hLz_ne : L z ≠ 0 := fun hL0 ↦ hdf z hz (by rw [hdf_eq hz]; dsimp only; rw [hL0, mul_zero])
  have hd_at := (hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hL_at := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd2f : deriv (deriv f) z = deriv d z * L z + d z * deriv L z :=
    (hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq.trans
      (hd_at.fun_mul hL_at).deriv
  rw [hd2f, hdf_eq hz]; dsimp only
  have hdz : d z ≠ 0 := hd z hz
  have hL_def : z * deriv d z / d z = L z - 1 := by
    dsimp only [L]; rw [logDerivNormalized_def]; ring
  have h1 : 1 + z * (deriv d z * L z + d z * deriv L z) / (d z * L z) =
      (1 + z * deriv d z / d z) + z * deriv L z / L z := by
    field_simp [hdz, hLz_ne]; ring
  rw [h1, hL_def]; ring

private lemma isInFiltrationClass_zero_left_isStarlikeOfOrder_half {β : ℝ} (hβ : β ≤ 1)
    {f : ℂ → ℂ} (hf : IsInFiltrationClass 0 β f) : IsStarlikeOfOrder (1 / 2) f := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_lt
  · exact isInFiltrationClass_zero_one_iff.mp hf
  · rcases eq_or_ne β 0 with rfl | hβ_ne
    · exact IsConvexAnalytic.isStarlikeOfOrder_half (isInFiltrationClass_zero_zero_iff.mp hf)
    · have hfA := hf.isNormalizedAnalytic
      have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
      have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
        fun z hz ↦ hf.dslope_ne_zero hβ_ne hz
      have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 :=
        fun z hz ↦ hf.deriv_ne_zero (by linarith) hz
      let L : ℂ → ℂ := logDerivNormalized f
      have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
        differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
          hfA.differentiableOn hd_ne
      let p : ℂ → ℂ := fun w ↦ 2 * L w - 1
      have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
        (hL_diff.const_mul 2).sub (differentiableOn_const 1)
      have hp0 : p 0 = 1 := by simp [p, L, logDerivNormalized_zero]; norm_num
      have hp_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (p w).re := by
        refine re_pos_of_millerMocanu_firstOrder hp_diff hp0 (Ω := {w : ℂ | 0 < w.re})
          (ψ := fun u v _ ↦ (1 / 2 : ℂ) * u + (((1 - β) / 2 : ℝ) : ℂ) +
            ((1 - β : ℝ) : ℂ) * (v / (u + 1))) ?_ ?_
        · intro ρ σ hσ _ _ hmem
          have hle := ofReal_div_mul_I_add_one_re_le_neg_half hσ
          simp only [Set.mem_ofPred_eq, add_re, mul_re, div_ofNat_re, one_re, div_ofNat_im,
            one_im, zero_div, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero] at hmem
          nlinarith
        · intro w hw
          have hL_at := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
          have hdp : deriv p w = 2 * deriv L w := ((hL_at.const_mul 2).sub_const 1).deriv
          have hp1 : p w + 1 = 2 * L w := by dsimp only [p]; ring
          have hLw : L w ≠ 0 := fun hL0 ↦ hdf_ne w hw (by
            have hmul : f = fun u ↦ u * dslope f 0 u := funext hfA.eq_mul_dslope
            have hd1 : deriv f w = dslope f 0 w + w * deriv (dslope f 0) w := by
              conv_lhs => rw [hmul]
              exact (((hasDerivAt_id' w).fun_mul (hfA.differentiableOn_dslope.differentiableAt
                (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_deriv (by ring)).deriv
            have hL0' : 1 + w * deriv (dslope f 0) w / dslope f 0 w = 0 := hL0
            have hdz := hd_ne w hw
            field_simp [hdz] at hL0'; rw [hd1]; linear_combination hL0')
          have hψ_eq : (1 / 2 : ℂ) * p w + (((1 - β) / 2 : ℝ) : ℂ) +
              ((1 - β : ℝ) : ℂ) * (w * deriv p w / (p w + 1)) =
              filtrationDiffOp 0 β f w - ((0 + β) / 2 : ℝ) := by
            rw [hp1, hdp, filtrationDiffOp_zero_left,
              one_add_mul_deriv2_div_eq_logDerivNormalized_add hfA hd_ne hdf_ne hw]
            have hq : w * (2 * deriv L w) / (2 * L w) = w * deriv L w / L w := by field_simp [hLw]
            rw [hq]; dsimp only [L, p]; push_cast; ring
          simp only [Set.mem_ofPred_eq, hψ_eq, sub_re, ofReal_re]
          linarith [hf.re_filtrationDiffOp_gt hw]
      rw [isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
      refine ⟨hfA, hd_ne, fun z hz ↦ ?_⟩
      have hpz := hp_pos z hz
      simp only [p, L, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hpz
      linarith

/-- **Lemma 1.2 (`\label{lemm-star}`, `main.tex` line 841):**
for every $\beta \le 1$, $M_{0, \beta} \subseteq \mathcal{G}$. -/
theorem filtrationClass_zero_left_subset_generator {β : ℝ} (hβ : β ≤ 1) :
    filtrationClass 0 β ⊆ {f | IsNormalizedGenerator f} := fun _ hf ↦
  IsHalfRealPartAnalytic.isNormalizedGenerator
    (isInFiltrationClass_zero_left_isStarlikeOfOrder_half hβ
      (mem_filtrationClass_iff.mp hf)).isHalfRealPartAnalytic

/-- **Theorem 3.2 (`\label{th-1-sharp}`, `main.tex` line 657, filtration property):**
the family $\{M_{0, \beta}\}_{\beta \in [0, 1]}$ is a generator filtration of $\mathcal{G}$. -/
theorem isGeneratorFiltration_filtrationClass_zero_left :
    IsGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun β ↦ filtrationClass 0 β) := by
  refine isGeneratorFiltration_iff.mpr ⟨isConnected_Icc zero_le_one,
    fun β hβ _ hf ↦ filtrationClass_zero_left_subset_generator hβ.2 hf,
    fun β₁ β₂ hβ₁ hβ₂ hle f hf ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hf
  · rw [mem_filtrationClass_iff] at hf ⊢
    have hfS := isInFiltrationClass_zero_left_isStarlikeOfOrder_half hβ₁.2 hf
    rcases eq_or_lt_of_le hβ₂.2 with rfl | hβ₂_lt
    · exact isInFiltrationClass_zero_one_iff.mpr hfS
    · have hfA := hf.isNormalizedAnalytic
      have h1β₁ : 0 < 1 - β₁ := by linarith
      have h1β₁_ne : 1 - β₁ ≠ 0 := h1β₁.ne'
      have h1β₁c : ((1 - β₁ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1β₁_ne
      rw [isInFiltrationClass_iff]
      refine ⟨hfA, fun _ ↦ hfS.2.1, fun _ z hz ↦ hf.deriv_ne_zero (by linarith) hz,
        fun z hz ↦ ?_⟩
      have hcomb : filtrationDiffOp 0 β₂ f z - ((0 + β₂) / 2 : ℝ) =
          (((1 - β₂) / (1 - β₁) : ℝ) : ℂ) *
            (filtrationDiffOp 0 β₁ f z - ((0 + β₁) / 2 : ℝ)) +
          (((β₂ - β₁) / (1 - β₁) : ℝ) : ℂ) * (logDerivNormalized f z - 1 / 2) := by
        rw [filtrationDiffOp_zero_left, filtrationDiffOp_zero_left]
        generalize logDerivNormalized f z = Lz
        generalize 1 + z * deriv (deriv f) z / deriv f z = Cz
        push_cast at h1β₁c ⊢; field_simp [h1β₁c]; ring
      have hre := congrArg re hcomb
      simp only [sub_re, add_re, re_ofReal_mul, ofReal_re, div_ofNat_re, one_re] at hre
      have hg_pos : 0 < (filtrationDiffOp 0 β₁ f z).re - (0 + β₁) / 2 :=
        sub_pos.mpr (hf.re_filtrationDiffOp_gt hz)
      have hL_pos : 0 < (logDerivNormalized f z).re - 1 / 2 := sub_pos.mpr (hfS.2.2 z hz)
      have hc1 : 0 < (1 - β₂) / (1 - β₁) := div_pos (sub_pos.mpr hβ₂_lt) h1β₁
      have hc2 : 0 < (β₂ - β₁) / (1 - β₁) := div_pos (sub_pos.mpr hlt) h1β₁
      have hp1 := mul_pos hc1 hg_pos
      have hp2 := mul_pos hc2 hL_pos
      linarith

/-- **Section 5, Open Question 4 summary (`main.tex` lines 841–844):**
all three known parameter regions where $M_{\alpha, \beta} \subseteq \mathcal{G}$:
(1) $\alpha = 0, \beta \le 1$;
(2) $\beta = 1 - \alpha, \frac{1}{2} \le \alpha < 2$;
(3) general $(\alpha, \beta)$ with $g_{\alpha, \beta}(\mathbb{D}) \subseteq
\mathrm{sharpStratificationRegion}\ \alpha\ \beta$ (the repaired form of Corollary 2.1). -/
theorem filtrationClass_subset_generator_known_regions :
    (∀ β : ℝ, β ≤ 1 → filtrationClass 0 β ⊆ {f | IsNormalizedGenerator f}) ∧
      (∀ α : ℝ, 1 / 2 ≤ α → α < 2 →
        filtrationClass α (1 - α) ⊆ {f | IsNormalizedGenerator f}) ∧
      (∀ α β : ℝ,
        {f ∈ filtrationClass α β |
          ∀ z ∈ Metric.ball (0 : ℂ) 1,
            filtrationDiffOp α β f z ∈ sharpStratificationRegion α β} ⊆
          {f | IsNormalizedGenerator f}) :=
  ⟨fun _ hβ ↦ filtrationClass_zero_left_subset_generator hβ,
    fun _ hα1 hα2 ↦ filtrationClass_sub_one_right_subset_generator hα1 hα2,
    fun _ _ _ ⟨hf, hmem⟩ ↦
      isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion
        (mem_filtrationClass_iff.mp hf).isNormalizedAnalytic
        (isInFiltrationClass_iff.mp (mem_filtrationClass_iff.mp hf)).2.1 hmem⟩

private lemma exists_mem_filtrationClass_zero_left_norm_feketeSzego_one_eq
    {β : ℝ} (hβ1 : 0 ≤ β) (hβ2 : β ≤ 1) :
    ∃ f : ℂ → ℂ, f ∈ filtrationClass 0 β ∧
      ‖feketeSzego f 1‖ = (2 - β) / (6 - 4 * β) := by
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_pos
  · refine ⟨fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)), ?_, ?_⟩
    · rw [mem_filtrationClass_iff, isInFiltrationClass_zero_zero_iff]
      exact isConvexAnalytic_half_log_add_div_sub
    · rw [feketeSzego_half_log_add_div_sub, norm_div, norm_one, Complex.norm_ofNat]
      norm_num
  · rcases eq_or_lt_of_le hβ2 with rfl | hβ_lt
    · refine ⟨fun z : ℂ ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ)), ?_, ?_⟩
      · rw [mem_filtrationClass_iff, isInFiltrationClass_zero_one_iff]
        exact isStarlikeOfOrder_half_mul_one_sub_sq_cpow
      · rw [feketeSzego_mul_one_sub_sq_cpow, norm_div, norm_one, Complex.norm_ofNat]
        norm_num
    · have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ_lt
      have h6_4β : 0 < 6 - 4 * β := by linarith
      let β_bb : ℂ := (((1 - β)⁻¹ : ℝ) : ℂ)
      have hβ_bb_ne : β_bb ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr h1β_pos).ne'
      let h : ℂ → ℂ := fun w : ℂ ↦
        ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * cayleyCaratheodoryKernel (w ^ 2)
      have h1z2_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ^ 2 ≠ 0 := fun w hw ↦ by
        have hw_lt := mem_ball_zero_iff.mp hw
        have hsq_lt : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
        exact (isUnit_one_sub_of_norm_lt_one hsq_lt).ne_zero
      have hh_eq : ∀ w : ℂ, h w =
          ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * ((1 + w ^ 2) / (1 - w ^ 2)) := fun w ↦ by
        dsimp only [h]; rw [cayleyCaratheodoryKernel_apply]
      have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
        ((differentiableOn_const _).add ((differentiableOn_const _).mul
          (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).div
            ((differentiableOn_const 1).sub (differentiableOn_id.pow 2)) h1z2_ne))).congr
          fun w _ ↦ hh_eq w
      have hP_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (β_bb * h w + 0).re := fun w hw ↦ by
        have hw2_mem : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
        rw [add_zero, re_ofReal_mul]
        refine mul_pos (inv_pos.mpr h1β_pos) ?_
        dsimp only [h]; rw [add_re, ofReal_re, re_ofReal_mul]
        nlinarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem]
      obtain ⟨hq_sol, _⟩ := briotBouquetDiscSol_spec hβ_bb_ne hh_diff hP_pos
      let q : ℂ → ℂ := briotBouquetDiscSol β_bb 0 h
      have hq0 : q 0 = 1 := by
        dsimp only [q]
        have h0 : h 0 = 1 := by
          dsimp only [h]; rw [sq, mul_zero, cayleyCaratheodoryKernel_zero]; push_cast; ring
        exact hq_sol.map_zero.trans h0
      have hq_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w ≠ 0 := fun w hw hq0' ↦ by
        have hden := hq_sol.denom_ne_zero hw
        change β_bb * q w + 0 ≠ 0 at hden
        rw [hq0', mul_zero, add_zero] at hden; exact hden rfl
      let u : ℂ → ℂ := dslope q 0
      have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
        (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
          hq_sol.differentiableOn
      let f : ℂ → ℂ := fun z : ℂ ↦ z * Complex.exp (Complex.wedgeIntegral 0 z u)
      have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          HasDerivAt f (Complex.exp (Complex.wedgeIntegral 0 z u) * q z) z := fun z hz ↦ by
        have hd := (hasDerivAt_id' z).mul
          (hu_diff.isConservativeOn.hasDerivAt_wedgeIntegral hu_diff.continuousOn hz).cexp
        refine hd.congr_deriv ?_
        have hslope := sub_smul_dslope q 0 z
        rw [sub_zero, smul_eq_mul, hq0] at hslope
        have h1zu : 1 + z * u z = q z := by dsimp only [u]; linear_combination hslope
        rw [← h1zu]; ring
      have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
        ⟨fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt,
          by simp [f], by simpa [f, hq0, Complex.wedgeIntegral] using
            (hf_d 0 (mem_ball_self one_pos)).deriv⟩
      have hd_eq : Set.EqOn (dslope f 0) (fun z : ℂ ↦ Complex.exp (Complex.wedgeIntegral 0 z u))
          (Metric.ball 0 1) := fun z _ ↦ by
        by_cases hz0 : z = 0
        · subst hz0; rw [hfA.dslope_zero]; simp [Complex.wedgeIntegral]
        · rw [hfA.dslope_eq_div hz0]; dsimp only [f]; exact mul_div_cancel_left₀ _ hz0
      have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
        rw [hd_eq hz]; exact Complex.exp_ne_zero _
      have hL_eq : Set.EqOn (logDerivNormalized f) q (Metric.ball 0 1) := fun z hz ↦ by
        have hderiv : deriv (dslope f 0) z =
            Complex.exp (Complex.wedgeIntegral 0 z u) * u z := by
          rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
          exact (hu_diff.isConservativeOn.hasDerivAt_wedgeIntegral
            hu_diff.continuousOn hz).cexp.deriv
        rw [logDerivNormalized_def, hd_eq hz, hderiv]
        have hexp_ne := Complex.exp_ne_zero (Complex.wedgeIntegral 0 z u)
        have hslope := sub_smul_dslope q 0 z
        rw [sub_zero, smul_eq_mul, hq0] at hslope
        field_simp [hexp_ne]; dsimp only [u]; linear_combination hslope
      have hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦ by
        rw [(hf_d z hz).deriv]
        exact mul_ne_zero (Complex.exp_ne_zero _) (hq_ne z hz)
      have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, filtrationDiffOp 0 β f z = h z := fun z hz ↦ by
        have hode : q z + z * deriv q z / (β_bb * q z + 0) = h z := hq_sol.ode_eq hz
        rw [add_zero] at hode
        rw [filtrationDiffOp_zero_left,
          one_add_mul_deriv2_div_eq_logDerivNormalized_add hfA hd_ne hdf_ne hz,
          hL_eq hz, (hL_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
        have hqw := hq_ne z hz
        have h1βc : ((1 - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1β_pos.ne'
        dsimp only [β_bb, h] at hode ⊢
        generalize q z = qz at hqw hode ⊢
        generalize deriv q z = dqz at hode ⊢
        rw [ofReal_inv, ofReal_sub] at hode
        field_simp [hqw, h1βc] at hode ⊢
        push_cast at hode ⊢
        linear_combination hode
      have hf_mem : f ∈ filtrationClass 0 β := by
        rw [mem_filtrationClass_iff, isInFiltrationClass_iff]
        refine ⟨hfA, fun _ ↦ hd_ne, fun _ ↦ hdf_ne, fun z hz ↦ ?_⟩
        rw [hg_eq z hz]
        have hw2_mem : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
        dsimp only [h]; rw [zero_add, add_re, ofReal_re, re_ofReal_mul]
        nlinarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw2_mem]
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hev_g : filtrationDiffOp 0 β f =ᶠ[𝓝 (0 : ℂ)] h :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hg_eq
      have hinv_d : ∀ w ∈ Metric.ball (0 : ℂ) 1,
          HasDerivAt (fun x : ℂ ↦ (1 - x ^ 2)⁻¹) (2 * w * ((1 - w ^ 2) ^ 2)⁻¹) w := fun w hw ↦ by
        have hp := ((hasDerivAt_id' w).fun_mul (hasDerivAt_id' w)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ sq _)
        have hsub : HasDerivAt (fun x : ℂ ↦ 1 - x ^ 2) (-2 * w) w :=
          (hp.const_sub 1).congr_deriv (by ring)
        exact (hsub.fun_inv (h1z2_ne w hw)).congr_deriv (by ring)
      have hh_eq' : ∀ w ∈ Metric.ball (0 : ℂ) 1, h w =
          ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * (2 * (1 - w ^ 2)⁻¹ - 1) := fun w hw ↦ by
        rw [hh_eq]; field_simp [h1z2_ne w hw]; ring
      have hev_hh : h =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
          ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * (2 * (1 - w ^ 2)⁻¹ - 1) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hh_eq'
      have ht1 : taylorCoeffZero (filtrationDiffOp 0 β f) 1 = 0 := by
        rw [taylorCoeffZero_one, hev_g.deriv_eq, hev_hh.deriv_eq,
          (((((hinv_d 0 h0).const_mul 2).sub_const 1).const_mul
            ((1 - β / 2 : ℝ) : ℂ)).const_add ((β / 2 : ℝ) : ℂ)).deriv]
        norm_num
      have ht2 : taylorCoeffZero (filtrationDiffOp 0 β f) 2 = ((2 - β : ℝ) : ℂ) := by
        have hsq_d0 : HasDerivAt (fun x : ℂ ↦ ((1 - x ^ 2) ^ 2)⁻¹) 0 0 :=
          (((hinv_d 0 h0).fun_mul (hinv_d 0 h0)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by rw [← inv_pow, sq])).congr_deriv (by norm_num)
        have hev_dh : deriv h =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦
            ((1 - β / 2 : ℝ) : ℂ) * (2 * (2 * w * ((1 - w ^ 2) ^ 2)⁻¹)) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun w hw ↦ by
            have hev_w : h =ᶠ[𝓝 w] fun x : ℂ ↦
                ((β / 2 : ℝ) : ℂ) + ((1 - β / 2 : ℝ) : ℂ) * (2 * (1 - x ^ 2)⁻¹ - 1) :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hh_eq'
            rw [hev_w.deriv_eq]
            exact (((((hinv_d w hw).const_mul 2).sub_const 1).const_mul
              ((1 - β / 2 : ℝ) : ℂ)).const_add ((β / 2 : ℝ) : ℂ)).deriv
        have hddh : deriv (deriv h) 0 = ((1 - β / 2 : ℝ) : ℂ) * 4 := by
          rw [hev_dh.deriv_eq,
            (((((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_mul hsq_d0).const_mul 2).const_mul
              ((1 - β / 2 : ℝ) : ℂ)).deriv]
          ring
        rw [taylorCoeffZero_two, hev_g.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one,
          hddh]; push_cast; ring
      have ha2 : taylorCoeffZero f 2 = 0 := by
        have hc1 := taylorCoeffZero_filtrationDiffOp_one 0 β hfA
        have h2β_ne : ((2 - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
        rw [ht1] at hc1; push_cast at h2β_ne hc1
        exact mul_left_cancel₀ h2β_ne (by linear_combination -hc1)
      have ha3 : taylorCoeffZero f 3 = (((2 - β) / (6 - 4 * β) : ℝ) : ℂ) := by
        have hc2 := taylorCoeffZero_filtrationDiffOp_two 0 β hfA
        have h64_ne : ((6 - 4 * β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h6_4β.ne'
        rw [ht2, ha2] at hc2; rw [ofReal_div]; push_cast at h64_ne hc2 ⊢
        exact eq_div_of_mul_eq h64_ne (by linear_combination -hc2)
      refine ⟨f, hf_mem, ?_⟩
      rw [feketeSzego_apply, ha2, ha3, zero_pow two_ne_zero, mul_zero, sub_zero, norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith) h6_4β.le)]

/-- **Conjecture 1 (`main.tex` lines 852–854):**
both generator filtrations $\{M_{0, \beta}\}_{\beta \in [0, 1]}$ and
$\{M_{\alpha, 1-\alpha}\}_{\alpha \in [1/2, 1]}$ are strict generator filtrations. -/
def PaperConjectureOne : Prop :=
  IsStrictGeneratorFiltration (Set.Icc (0 : ℝ) 1) (fun β ↦ filtrationClass 0 β) ∧
    IsStrictGeneratorFiltration (Set.Icc (1 / 2 : ℝ) 1) (fun α ↦ filtrationClass α (1 - α))

/-- **Unconditional resolution of Conjecture 1 (`main.tex` lines 852–854):**
comparing the sharp Fekete–Szegö suprema at $\lambda = 1$ proves strict inclusion along both
families $\{M_{0, \beta}\}_{\beta \in [0, 1]}$ and
$\{M_{\alpha, 1-\alpha}\}_{\alpha \in [1/2, 1]}$. -/
theorem paperConjectureOne : PaperConjectureOne := by
  refine ⟨isStrictGeneratorFiltration_iff.mpr
      ⟨isGeneratorFiltration_filtrationClass_zero_left, fun β₁ β₂ hβ₁ hβ₂ hlt ↦ ?_⟩,
    isStrictGeneratorFiltration_iff.mpr
      ⟨isGeneratorFiltration_filtrationClass_sub_one_right, fun α₁ α₂ hα₁ hα₂ hlt ↦ ?_⟩⟩
  · refine ssubset_iff_subset_ne.mpr
      ⟨isGeneratorFiltration_filtrationClass_zero_left.mono hβ₁ hβ₂ hlt.le, fun heq ↦ ?_⟩
    obtain ⟨f₂, hf₂, hnorm₂⟩ :=
      exists_mem_filtrationClass_zero_left_norm_feketeSzego_one_eq hβ₂.1 hβ₂.2
    have hle₁ := (mem_filtrationClass_iff.mp (heq ▸ hf₂)).norm_feketeSzego_le
      (by linarith [hβ₁.2]) (by linarith [hβ₁.2]) 1
    rw [filtrationFeketeBound_zero_left, sub_self, norm_zero,
      max_eq_left (div_nonneg (by linarith [hβ₁.2]) (by linarith [hβ₁.2])), hnorm₂] at hle₁
    have hd₁ : 0 < 6 - 4 * β₁ := by linarith [hβ₁.2]
    have hd₂ : 0 < 6 - 4 * β₂ := by linarith [hβ₂.2]
    rw [div_le_div_iff₀ hd₂ hd₁] at hle₁
    nlinarith
  · refine ssubset_iff_subset_ne.mpr
      ⟨isGeneratorFiltration_filtrationClass_sub_one_right.mono hα₁ hα₂ hlt.le, fun heq ↦ ?_⟩
    obtain ⟨f₂, hf₂, hnorm₂⟩ :=
      exists_isInFiltrationClass_sub_one_right_norm_feketeSzego_eq hα₂.1 hα₂.2 1
    have hle₁ := (mem_filtrationClass_iff.mp
      (heq ▸ (mem_filtrationClass_iff.mpr hf₂))).norm_feketeSzego_le
      (by linarith [hα₁.2]) (by linarith [hα₁.2]) 1
    rw [filtrationFeketeBound_sub_one_right, sub_self, norm_zero,
      max_eq_left (div_nonneg zero_le_one (by linarith [hα₁.2])), hnorm₂, sub_self, norm_zero,
      max_eq_left (div_nonneg zero_le_one (by linarith [hα₂.2]))] at hle₁
    have hd₁ : 0 < 2 - α₁ := by linarith [hα₁.2]
    have hd₂ : 0 < 2 - α₂ := by linarith [hα₂.2]
    rw [div_le_div_iff₀ hd₂ hd₁] at hle₁
    nlinarith

end OpenQuestionsAndConjecture

end Papers.arxiv_2111_04176
