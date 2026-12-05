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

public import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
public import PaperLib.Dynamics.HolomorphicSemigroup.Generator

import PaperLib.Analysis.UnivalentFunctions.BriotBouquet
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Preliminaries and Fekete–Szegö Stratification of Filtration Classes

This module formalizes Sections 1 and 2 of Mark Elin, Fiana Jacobzon, and Nikola Tuneski,
*The Fekete–Szegö problem and filtration of generators* (`arXiv:2111.04176v1`, public domain
`CC0 1.0`), inside `namespace Papers.arxiv_2111_04176`:

1. **Section 1 preliminaries, Marx–Strohhäcker proper hierarchy, and logarithmic generator**:
   the strict chain $\mathcal{C} \subsetneq S^*(1/2) \subsetneq \mathcal{A}_{1/2} \subsetneq
   \mathcal{G}$ with explicit separating witnesses, the Noshiro–Warschawski generator inclusion
   $\mathcal{R} \subseteq \mathcal{G}$, and the univalent logarithmic generator
   $f(z) = -z - 2 \log(1 - z)$.
2. **Section 2 nonlinear differential operator and guarded filtration classes**:
   `filtrationDiffOp` ($g_{\alpha,\beta}$ in eq. (2.1)), `IsInFiltrationClass`, and
   `filtrationClass` ($M_{\alpha,\beta}$ in Definition 2.1), non-emptiness iff
   $\alpha + \beta < 2$, and exact characterizations at $(1, 0)$, $(0, 1)$, and $(0, 0)$.
3. **Section 2 differential-subordination regions, counterexamples, and sharp repaired criteria**:
   `stratificationCutPos`, `stratificationCutNeg`, and `stratificationRegion`
   ($\Delta_1, \Delta_2, \Delta$), Remark 2.1 ($1 \in \Delta$), `scaledKoebeFiveSevenths`
   ($z / (1 - \frac{5}{7} z)^2$) refuting both $\alpha \ge 0$ and $\alpha < 0$ branches of the
   paper's range and half-plane criteria, and the sharp region `sharpStratificationRegion` with
   repaired generator sufficiency theorems
   `isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion` and
   `isNormalizedGenerator_of_add_eq_one_re_gt`.
4. **Fekete–Szegö stratification over $M_{\alpha,\beta}$**:
   `filtrationFeketeBound` ($\mu(\alpha, \beta) = \frac{2 - \alpha - \beta}{6 - 5\alpha -
   4\beta}$), Taylor coefficient formulas for $g_{\alpha,\beta}$ at the origin, the upper bound
   `IsInFiltrationClass.norm_feketeSzego_le`, and the level-ray equation through $(-2, 4)$.

## Main declarations

- `IsConvexAnalytic.isStarlikeOfOrder_half`, `IsHalfRealPartAnalytic.isNormalizedGenerator`,
  `isConvexAnalytic_ssubset_isStarlikeOfOrder_half`,
  `isStarlikeOfOrder_half_ssubset_isHalfRealPartAnalytic`,
  `isHalfRealPartAnalytic_ssubset_isNormalizedGenerator`
- `IsNoshiroWarschawski.isNormalizedGenerator`, `negIdSubTwoLogOneSub`,
  `isNoshiroWarschawski_negIdSubTwoLogOneSub`, `isSchlicht_negIdSubTwoLogOneSub`,
  `isNormalizedGenerator_negIdSubTwoLogOneSub`
- `filtrationDiffOp`, `IsInFiltrationClass`, `filtrationClass`,
  `filtrationClass_eq_empty_iff`, `filtrationClass_one_zero`,
  `filtrationClass_one_zero_ssubset_generator`, `filtrationClass_zero_one`,
  `filtrationClass_zero_zero`
- `stratificationCutPos`, `stratificationCutNeg`, `stratificationRegion`,
  `one_mem_stratificationRegion_iff`, `scaledKoebeFiveSevenths`,
  `not_isNormalizedGenerator_scaledKoebeFiveSevenths`,
  `scaledKoebeFiveSevenths_counterexample_pos`, `scaledKoebeFiveSevenths_counterexample_neg`,
  `sharpStratificationRegion`,
  `isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion`,
  `isNormalizedGenerator_of_add_eq_one_re_gt`
- `filtrationFeketeBound`, `taylorCoeffZero_filtrationDiffOp_one`,
  `taylorCoeffZero_filtrationDiffOp_two`, `IsInFiltrationClass.norm_feketeSzego_le`,
  `filtrationFeketeBound_eq_iff`

## Source correspondence

In `main.tex` (`arXiv:2111.04176v1`):

- Section 1, eqs. (1.1)–(1.2):
  `Complex.sSup_norm_feketeSzego_isConvexAnalytic`,
  `Complex.sSup_norm_feketeSzego_isStarlikeOfOrder_half`,
  `Complex.sSup_norm_feketeSzego_isHalfRealPartAnalytic`, and
  `Complex.IsNormalizedAnalytic.norm_feketeSzego_localInvZero` (imported from
  `PaperLib.Analysis.UnivalentFunctions.FeketeSzego`).
- Section 1, Cauchy problem (1.3), Theorem 1.1 (`\label{teorA}`, eq. (1.4)
  `\label{b-p}`), and Definition 1.1: `Complex.IsInfinitesimalGeneratorOf`,
  `Complex.isInfinitesimalGenerator_iff_exists_hasBerksonPortaRepr`,
  `Complex.IsNormalizedGenerator`, `Complex.isNormalizedGenerator_tfae`,
  `Complex.IsGeneratorFiltration`, and `Complex.IsStrictGeneratorFiltration` (in
  `PaperLib.Dynamics.HolomorphicSemigroup.Generator`).
- Section 1, Marx–Strohhäcker proper hierarchy (`main.tex` line 238):
  `IsConvexAnalytic.isStarlikeOfOrder_half`, `IsHalfRealPartAnalytic.isNormalizedGenerator`,
  `isConvexAnalytic_subset_isStarlikeOfOrder_half`,
  `isConvexAnalytic_ssubset_isStarlikeOfOrder_half`,
  `isStarlikeOfOrder_half_subset_isHalfRealPartAnalytic`,
  `isStarlikeOfOrder_half_ssubset_isHalfRealPartAnalytic`,
  `isHalfRealPartAnalytic_subset_isNormalizedGenerator`,
  `isHalfRealPartAnalytic_ssubset_isNormalizedGenerator`.
- Section 1, logarithmic generator example (`main.tex` lines 242–248):
  `IsNoshiroWarschawski.isNormalizedGenerator`, `negIdSubTwoLogOneSub`,
  `deriv_negIdSubTwoLogOneSub`, `isNoshiroWarschawski_negIdSubTwoLogOneSub`,
  `isSchlicht_negIdSubTwoLogOneSub`, `isNormalizedGenerator_negIdSubTwoLogOneSub`.
- Section 1, Lemmas 1.1–1.5: `Complex.re_pos_of_millerMocanu_secondOrder`,
  `Complex.exists_isBriotBouquetDiscSol`, `Complex.IsBriotBouquetDiscSol.injOn_of_convex_image`,
  `Complex.re_gt_iff_isSchwarzMap_cayley`, `Complex.re_gt_iff_isSchwarzMap_cayley_of_im_zero`,
  `Complex.IsSchwarzMap.norm_taylorCoeffZero_two_le`,
  `Complex.IsSchwarzMap.norm_taylorCoeffZero_two_sub_mul_sq_le`, and `Complex.jacks_lemma`.
- Section 2, eq. (2.1): `filtrationDiffOp`, `filtrationDiffOp_zero`,
  `filtrationDiffOp_id`, `filtrationDiffOp_eq_punctured`, `differentiableOn_filtrationDiffOp`,
  `filtrationDiffOp_one_zero`, `filtrationDiffOp_zero_one`, `filtrationDiffOp_zero_zero`,
  `filtrationDiffOp_zero_left`, `filtrationDiffOp_sub_one_right`.
- Section 2, Theorem 2.1, Remark 2.1 (`main.tex` lines 419–422), and
  Corollary 2.1: `stratificationCutPos`, `stratificationCutNeg`,
  `stratificationRegion`, `one_mem_stratificationRegion_iff`,
  `re_gt_mem_stratificationRegion_of_nonneg`, `re_lt_mem_stratificationRegion_of_neg`,
  counterexamples `scaledKoebeFiveSevenths_counterexample_pos`,
  `scaledKoebeFiveSevenths_counterexample_neg`,
  `scaledKoebeFiveSevenths_counterexample_add_one_pos`,
  `scaledKoebeFiveSevenths_counterexample_add_one_neg`, and sharp repaired criteria
  `sharpStratificationRegion`, `one_mem_sharpStratificationRegion_iff`,
  `isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion`,
  `isNormalizedGenerator_of_add_eq_one_re_gt`,
  `exists_re_filtrationDiffOp_gt_of_add_eq_one_iff`.
- Section 2, Definition 2.1 and bullet properties (`main.tex` lines 441–454):
  `IsInFiltrationClass`, `filtrationClass`, `filtrationClass_eq_empty_iff`,
  `isInFiltrationClass_id_of_lt_two`, `isInFiltrationClass_one_zero_iff`,
  `filtrationClass_one_zero`, `filtrationClass_one_zero_ssubset_generator`,
  `isNormalizedGenerator_and_not_mem_filtrationClass_one_zero`,
  `isInFiltrationClass_zero_one_iff`, `filtrationClass_zero_one`,
  `isInFiltrationClass_zero_zero_iff`, `filtrationClass_zero_zero`.
- Section 2, Theorem 2.2 and level-set remark (`main.tex` lines 461–495):
  `filtrationFeketeBound`, `filtrationFeketeBound_pos`, `taylorCoeffZero_filtrationDiffOp_one`,
  `taylorCoeffZero_filtrationDiffOp_two`, `IsInFiltrationClass.norm_feketeSzego_le`,
  `filtrationFeketeBound_eq_iff`.

## Formalization Notes

1. **Lemma 1.3 (`\label{lemm-Psi}`, `main.tex` lines 309–315)**: the equivalence between
   $\mathrm{Re}\, g(z) > \gamma$ on $\mathbb{D}$ and membership of the Cayley quotient in $\Omega$
   requires $\gamma < \mathrm{Re}\, g(0)$ and complex conjugation $\overline{g(0)}$ in the
   denominator $g(z) - 2\gamma + \overline{g(0)}$ when $g(0) \notin \mathbb{R}$ (in the paper's
   applications $g(0) = 1$, where $\overline{g(0)} = g(0)$). Counterexamples and the repaired
   equivalence are provided by `Complex.isSchwarzMap_cayley_neg_two_add_and_re_le`,
   `Complex.re_pos_add_I_and_not_isSchwarzMap_unconjugated_cayley`, and
   `Complex.re_gt_iff_isSchwarzMap_cayley` in `PaperLib.Analysis.UnivalentFunctions.FeketeSzego`.
2. **Theorem 2.1 (`\label{thm-N1}`, `main.tex` lines 344–417) and Corollary 2.1 (`\label{cor-M-g}`,
   `main.tex` lines 427–432)**: in line 376 of the proof of Theorem 2.1, the ratio of real and
   imaginary parts is inverted and $\mu + 2\sigma$ is treated as fixed rather than varying over
   $(-\infty, \sigma]$. Consequently, neither Theorem 2.1 nor Corollary 2.1 holds as stated: the
   scaled Koebe function $f(z) = z / (1 - \frac{5}{7} z)^2 \in \mathcal{A} \setminus \mathcal{G}$
   has nonvanishing $f(z)/z$ and $f'(z)$ on $\mathbb{D}$ yet satisfies both the half-plane condition
   of Corollary 2.1 and $g_{\alpha,\beta}(\mathbb{D}) \subseteq \Delta$ of Theorem 2.1 for
   $(\alpha, \beta) = (4, -4)$ ($\alpha \ge 0$, $\beta < \alpha$, $1 - \alpha - \beta = 1$),
   $(\alpha, \beta) = (-4, 6)$ ($\alpha < 0$, $\alpha < \beta$, $1 - \alpha - \beta = -1$),
   $(\alpha, \beta) = (2, -1)$ ($\alpha + \beta = 1$, $\alpha > 1$), and
   $(\alpha, \beta) = (-2, 3)$ ($\alpha + \beta = 1$, $\alpha < 0$). The exact Miller–Mocanu
   admissible region is formalized in `sharpStratificationRegion` and proved sufficient in
   `isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion`, yielding the
   repaired half-plane criterion `isNormalizedGenerator_of_add_eq_one_re_gt` for
   $\alpha + \beta = 1$ with $\frac{1}{2} < \alpha \le 1$.
3. **Second bullet after Definition 2.1 (`main.tex` line 452 vs Theorem 4.2(ii) line 767)**:
   at $(\alpha, \beta) = (1, 0)$, Definition 2.1 gives
   $M_{1,0} = \{f \in \mathcal{A} : \mathrm{Re}(f(z)/z) > 1/2\} = \mathcal{A}_{1/2}$, which is a
   proper subclass of $\mathcal{G}$ (`filtrationClass_one_zero` and
   `filtrationClass_one_zero_ssubset_generator`, witnessed by
   $z \mapsto z(1 + z)/(1 - z) \in \mathcal{G} \setminus M_{1,0}$ in
   `isNormalizedGenerator_and_not_mem_filtrationClass_one_zero`), matching Theorem 4.2(ii)
   (`main.tex` line 767) rather than the typo $M_{1,0} = \mathcal{G}$ on line 452. In the proof of
   Theorem 2.2 (`main.tex` lines 477–490), the second Taylor coefficient of $\omega$ is
   $\mu^{-1}(a_3 - a_2^2)$ rather than $\mu(a_3 - a_2^2)$; the two reciprocal factors cancel so the
   statement of Theorem 2.2 holds unchanged.
-/

public section
noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2111_04176

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

/-! ### 1. Section 1 preliminaries: Marx–Strohhäcker proper hierarchy and logarithmic generator -/

section Preliminaries

private lemma hasDerivAt_and_deriv2_of_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z = dslope f 0 z + z * deriv (dslope f 0) z ∧
      deriv (deriv f) z = 2 * deriv (dslope f 0) z + z * deriv (deriv (dslope f 0)) z := by
  let p : ℂ → ℂ := dslope f 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hd1_eq : Set.EqOn (deriv f) (fun w ↦ p w + w * deriv p w) (Metric.ball 0 1) := fun w hw ↦ by
    have hmul : f = fun u ↦ u * p u := funext hf.eq_mul_dslope
    have hd : HasDerivAt f (p w + w * deriv p w) w := by
      rw [hmul]
      exact ((hasDerivAt_id' w).fun_mul
        (hp_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).congr_deriv (by ring)
    exact hd.deriv
  have hp1 := (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hp2 := ((hp_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  refine ⟨hd1_eq hz, ?_⟩
  rw [(hd1_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
    (hp1.fun_add ((hasDerivAt_id' z).fun_mul hp2)).deriv]; ring

/-- **Marx–Strohhäcker inclusion $\mathcal{C} \subseteq S^*(1/2)$.** Every normalized analytic
convex function on `Metric.ball (0 : ℂ) 1` is starlike of order `1 / 2`. -/
theorem IsConvexAnalytic.isStarlikeOfOrder_half {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder (1 / 2) f := by
  have hfA := hf.isNormalizedAnalytic
  have hinj := hf.isSchlicht.injOn
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
    · rw [hfA.dslope_eq_div hz0]
      exact div_ne_zero (fun hfz ↦ hz0 (hinj hz (mem_ball_self one_pos)
        (hfz.trans hfA.map_zero.symm))) hz0
  let q : ℂ → ℂ := logDerivNormalized f
  have hq_diff := differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
    hfA.differentiableOn hd_ne
  have hdf_eq : Set.EqOn (deriv f) (fun z ↦ dslope f 0 z * q z) (Metric.ball 0 1) := fun z hz ↦ by
    rw [(hasDerivAt_and_deriv2_of_dslope hfA hz).1]; dsimp only [q]
    rw [logDerivNormalized_def]; field_simp [hd_ne z hz]
  let p : ℂ → ℂ := fun z ↦ 2 * q z - 1
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hq_diff.const_mul 2).sub (differentiableOn_const 1)
  have hp0 : p 0 = 1 := by simp [p, q, logDerivNormalized_zero]; norm_num
  have hp_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
    refine re_pos_of_millerMocanu_firstOrder hp_diff hp0
      (Ω := {w : ℂ | 0 < w.re}) (ψ := fun u v _ ↦ (u + 1) / 2 + v / (u + 1)) ?_ ?_
    · intro ρ σ hσ _ _ hmem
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
      simp only [Set.mem_ofPred_eq, hdiv, add_re, div_ofNat_re, mul_re, ofReal_re, ofReal_im,
        I_re, I_im, one_re, one_im, sub_re, sub_im] at hmem
      have hle : σ / (1 + ρ ^ 2) ≤ -(1 / 2) := (div_le_iff₀ h1ρ_pos).mpr (by linarith)
      linarith
    · intro z hz
      have hqz_ne : q z ≠ 0 := fun hq0 ↦ hf.deriv_ne_zero hz (by
        rw [hdf_eq hz]; dsimp only; rw [hq0, mul_zero])
      have hd_at := (hfA.differentiableOn_dslope.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hq_at := (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hd2f : deriv (deriv f) z = deriv (dslope f 0) z * q z + dslope f 0 z * deriv q z :=
        (hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq.trans
          (hd_at.fun_mul hq_at).deriv
      have hdp : deriv p z = 2 * deriv q z := ((hq_at.const_mul 2).sub_const 1).deriv
      have hψ_eq : (p z + 1) / 2 + z * deriv p z / (p z + 1) =
          1 + z * deriv (deriv f) z / deriv f z := by
        have hp1 : p z + 1 = 2 * q z := by dsimp only [p]; ring
        have hd_z := hd_ne z hz
        have h1 : (2 * q z) / 2 + z * (2 * deriv q z) / (2 * q z) =
            q z + z * deriv q z / q z := by field_simp [hqz_ne]
        have h2 : 1 + z * (deriv (dslope f 0) z * q z + dslope f 0 z * deriv q z) /
              (dslope f 0 z * q z) =
            (1 + z * deriv (dslope f 0) z / dslope f 0 z) + z * deriv q z / q z := by
          field_simp [hqz_ne, hd_z]; ring
        rw [hp1, hdp, h1, hd2f, hdf_eq hz]; dsimp only; rw [h2, ← logDerivNormalized_def]
      simp only [Set.mem_ofPred_eq, hψ_eq]
      exact hf.re_one_add_mul_deriv_div_pos hz
  rw [isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
  refine ⟨hfA, hd_ne, fun z hz ↦ ?_⟩
  have hz_pos := hp_pos z hz
  simp only [p, q, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hz_pos
  linarith

/-- Every function in `Complex.IsHalfRealPartAnalytic` ($\mathcal{A}_{1/2}$) belongs to
`Complex.IsNormalizedGenerator` ($\mathcal{G}$). -/
theorem IsHalfRealPartAnalytic.isNormalizedGenerator {f : ℂ → ℂ} (hf : IsHalfRealPartAnalytic f) :
    IsNormalizedGenerator f :=
  isNormalizedGenerator_iff.mpr ⟨hf.isNormalizedAnalytic, isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hf.isNormalizedAnalytic.differentiableOn_dslope,
      fun _ hz ↦ by linarith [hf.one_half_lt_re_dslope hz]⟩,
      hf.isNormalizedAnalytic.dslope_zero⟩⟩

/-- Every function in `Complex.IsNoshiroWarschawski` ($\mathcal{R}$, normalized analytic with
$\mathrm{Re}\, f'(z) > 0$ on `Metric.ball 0 1`) is a normalized infinitesimal generator. -/
theorem IsNoshiroWarschawski.isNormalizedGenerator {f : ℂ → ℂ} (hf : IsNoshiroWarschawski f) :
    IsNormalizedGenerator f :=
  isNormalizedGenerator_iff.mpr
    ⟨(isNoshiroWarschawski_iff.mp hf).1, hf.isNormalizedCaratheodory_dslope⟩

/-- Explicit witness $f(z) = z(1 + z)/(1 - z)$ belonging to `Complex.IsNormalizedGenerator` but not
to `Complex.IsHalfRealPartAnalytic` (since $f(-1/2)/(-1/2) = 1/3 < 1/2$). -/
theorem isNormalizedGenerator_mul_add_div_sub_and_not_isHalfRealPartAnalytic :
    IsNormalizedGenerator (fun z : ℂ ↦ z * (1 + z) / (1 - z)) ∧
      ¬ IsHalfRealPartAnalytic (fun z : ℂ ↦ z * (1 + z) / (1 - z)) := by
  let f : ℂ → ℂ := fun z ↦ z * (1 + z) / (1 - z)
  have hker := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hker_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hker).1).1
  have hf_eq : Set.EqOn (fun z : ℂ ↦ z * cayleyCaratheodoryKernel z) f (Metric.ball 0 1) :=
    fun z _ ↦ by simp only [f, cayleyCaratheodoryKernel_apply, mul_div_assoc]
  have hf_d0 : HasDerivAt (fun z : ℂ ↦ z * cayleyCaratheodoryKernel z) 1 0 :=
    ((hasDerivAt_id' (0 : ℂ)).fun_mul (hker_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).congr_deriv
      (by simp [cayleyCaratheodoryKernel_apply])
  have hfA : IsNormalizedAnalytic f :=
    (isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hker_diff, by simp, hf_d0.deriv⟩).congr
      hf_eq
  refine ⟨(isNormalizedGenerator_iff_re_div_pos hfA).mpr fun z hz ↦ ?_, fun hhalf ↦ ?_⟩
  · have hdiv : f z / z = cayleyCaratheodoryKernel z := by
      simp only [f, cayleyCaratheodoryKernel_apply]
      rw [div_right_comm, mul_div_cancel_left₀ _ hz.2]
    rw [hdiv]; exact hker.re_pos hz.1
  · have hm : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hgt := (isHalfRealPartAnalytic_iff_re_div_gt.mp hhalf).2 (-1 / 2) hm (by norm_num)
    have hval : f (-1 / 2) / (-1 / 2 : ℂ) = (1 / 3 : ℂ) := by dsimp only [f]; norm_num
    rw [hval] at hgt; norm_num at hgt

/-- Set inclusion $\{f \mid \mathrm{IsConvexAnalytic}\ f\} \subseteq
\{f \mid \mathrm{IsStarlikeOfOrder}\ (1 / 2)\ f\}$. -/
theorem isConvexAnalytic_subset_isStarlikeOfOrder_half :
    {f | IsConvexAnalytic f} ⊆ {f | IsStarlikeOfOrder (1 / 2) f} :=
  fun _ hf ↦ IsConvexAnalytic.isStarlikeOfOrder_half hf

/-- Strict Marx–Strohhäcker inclusion $\mathcal{C} \subsetneq S^*(1/2)$, separated via the
Keogh–Merkes Fekete–Szegö bound at $\lambda = 1$ by $z \mapsto z (1 - z^2)^{-1/2}$. -/
theorem isConvexAnalytic_ssubset_isStarlikeOfOrder_half :
    {f | IsConvexAnalytic f} ⊂ {f | IsStarlikeOfOrder (1 / 2) f} := by
  refine ssubset_iff_subset_not_subset.mpr ⟨isConvexAnalytic_subset_isStarlikeOfOrder_half, ?_⟩
  intro hsub
  have hle := (hsub isStarlikeOfOrder_half_mul_one_sub_sq_cpow).norm_feketeSzego_le 1
  rw [feketeSzego_mul_one_sub_sq_cpow] at hle; norm_num at hle

/-- Set inclusion $\{f \mid \mathrm{IsStarlikeOfOrder}\ (1 / 2)\ f\} \subseteq
\{f \mid \mathrm{IsHalfRealPartAnalytic}\ f\}$. -/
theorem isStarlikeOfOrder_half_subset_isHalfRealPartAnalytic :
    {f | IsStarlikeOfOrder (1 / 2) f} ⊆ {f | IsHalfRealPartAnalytic f} :=
  fun _ hf ↦ hf.isHalfRealPartAnalytic

/-- Strict Marx–Strohhäcker inclusion $S^*(1/2) \subsetneq \mathcal{A}_{1/2}$, separated via the
Keogh–Merkes Fekete–Szegö bound at $\lambda = 1$ by $z \mapsto z / (1 - z^2)$. -/
theorem isStarlikeOfOrder_half_ssubset_isHalfRealPartAnalytic :
    {f | IsStarlikeOfOrder (1 / 2) f} ⊂ {f | IsHalfRealPartAnalytic f} := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨isStarlikeOfOrder_half_subset_isHalfRealPartAnalytic, fun hsub ↦ ?_⟩
  have hle := (hsub isHalfRealPartAnalytic_div_one_sub_sq).norm_feketeSzego_half_le 1
  rw [feketeSzego_div_one_sub_sq] at hle; norm_num at hle

/-- Set inclusion $\{f \mid \mathrm{IsHalfRealPartAnalytic}\ f\} \subseteq
\{f \mid \mathrm{IsNormalizedGenerator}\ f\}$. -/
theorem isHalfRealPartAnalytic_subset_isNormalizedGenerator :
    {f | IsHalfRealPartAnalytic f} ⊆ {f | IsNormalizedGenerator f} :=
  fun _ hf ↦ IsHalfRealPartAnalytic.isNormalizedGenerator hf

/-- Strict inclusion $\mathcal{A}_{1/2} \subsetneq \mathcal{G}$, separated by
$z \mapsto z(1 + z)/(1 - z)$. -/
theorem isHalfRealPartAnalytic_ssubset_isNormalizedGenerator :
    {f | IsHalfRealPartAnalytic f} ⊂ {f | IsNormalizedGenerator f} := by
  refine ssubset_iff_subset_not_subset.mpr
    ⟨isHalfRealPartAnalytic_subset_isNormalizedGenerator, fun hsub ↦ ?_⟩
  obtain ⟨hg, hnh⟩ := isNormalizedGenerator_mul_add_div_sub_and_not_isHalfRealPartAnalytic
  exact hnh (hsub hg)

/-- The normalized logarithmic example $f(z) = -z - 2 \log(1 - z)$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def negIdSubTwoLogOneSub (z : ℂ) : ℂ := -z - 2 * Complex.log (1 - z)
theorem negIdSubTwoLogOneSub_def :
    negIdSubTwoLogOneSub = fun z : ℂ ↦ -z - 2 * Complex.log (1 - z) := by
  ext z; rw [negIdSubTwoLogOneSub]
@[simp, grind =] theorem negIdSubTwoLogOneSub_apply (z : ℂ) :
    negIdSubTwoLogOneSub z = -z - 2 * Complex.log (1 - z) := by rw [negIdSubTwoLogOneSub]

/-- Complex derivative `HasDerivAt` of `Complex.negIdSubTwoLogOneSub` on `Metric.ball (0 : ℂ) 1`.
-/
theorem hasDerivAt_negIdSubTwoLogOneSub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt negIdSubTwoLogOneSub ((1 + z) / (1 - z)) z := by
  have hslit : 1 - z ∈ slitPlane :=
    one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne hz)
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero hslit
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z :=
    ((hasDerivAt_log hslit).comp z hsub).congr_deriv (by ring)
  exact ((hasDerivAt_id' z).neg.sub (hlog.const_mul 2)).congr_deriv (by field_simp [h1z]; ring)

/-- On `Metric.ball (0 : ℂ) 1`, the derivative of $f(z) = -z - 2 \log(1 - z)$ is $(1 + z)/(1 - z)$.
-/
theorem deriv_negIdSubTwoLogOneSub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv negIdSubTwoLogOneSub z = (1 + z) / (1 - z) :=
  (hasDerivAt_negIdSubTwoLogOneSub hz).deriv

/-- `negIdSubTwoLogOneSub` belongs to `Complex.IsNoshiroWarschawski`. -/
theorem isNoshiroWarschawski_negIdSubTwoLogOneSub :
    IsNoshiroWarschawski negIdSubTwoLogOneSub := by
  rw [isNoshiroWarschawski_iff_deriv_re_pos, isNormalizedAnalytic_iff]
  refine ⟨⟨fun _ hz ↦ (hasDerivAt_negIdSubTwoLogOneSub hz).differentiableAt.differentiableWithinAt,
    by simp, by rw [deriv_negIdSubTwoLogOneSub (mem_ball_self one_pos)]; norm_num⟩, fun z hz ↦ ?_⟩
  rw [deriv_negIdSubTwoLogOneSub hz]
  simpa [cayleyCaratheodoryKernel_apply] using
    isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- `negIdSubTwoLogOneSub` is univalent (`Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`.
-/
theorem isSchlicht_negIdSubTwoLogOneSub : IsSchlicht negIdSubTwoLogOneSub :=
  isNoshiroWarschawski_negIdSubTwoLogOneSub.isSchlicht

/-- `negIdSubTwoLogOneSub` is a normalized infinitesimal generator on
`Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedGenerator_negIdSubTwoLogOneSub :
    IsNormalizedGenerator negIdSubTwoLogOneSub :=
  IsNoshiroWarschawski.isNormalizedGenerator isNoshiroWarschawski_negIdSubTwoLogOneSub

end Preliminaries

/-! ### 2. Nonlinear differential operator and guarded filtration classes -/

section FiltrationOperatorAndClass

/-- The nonlinear second-order differential operator
$$g_{\alpha,\beta}(f)(z) = \alpha \frac{f(z)}{z} + \beta \frac{z f'(z)}{f(z)} +
  (1 - \alpha - \beta)\left(1 + \frac{z f''(z)}{f'(z)}\right),$$
formulated via `dslope f 0` and `Complex.logDerivNormalized f` so the removable singularity at
$z = 0$ evaluates cleanly to $1$ for every $f \in \mathcal{A}$. -/
noncomputable def filtrationDiffOp (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (α : ℂ) * dslope f 0 z + (β : ℂ) * logDerivNormalized f z +
    ((1 - α - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z)
theorem filtrationDiffOp_def (α β : ℝ) (f : ℂ → ℂ) :
    filtrationDiffOp α β f = fun z ↦
      (α : ℂ) * dslope f 0 z + (β : ℂ) * logDerivNormalized f z +
        ((1 - α - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) := by
  ext z; rw [filtrationDiffOp]
@[simp, grind =] theorem filtrationDiffOp_apply (α β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp α β f z =
      (α : ℂ) * dslope f 0 z + (β : ℂ) * logDerivNormalized f z +
        ((1 - α - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) := by
  rw [filtrationDiffOp]

/-- Congruence of `Complex.filtrationDiffOp` under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem filtrationDiffOp_congr (α β : ℝ) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    filtrationDiffOp α β f₁ z = filtrationDiffOp α β f₂ z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_eq : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
    · rw [dslope_of_ne _ hw0, dslope_of_ne _ hw0, slope_def_field, slope_def_field, heq hw, heq h0]
  have hdf1 : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
    fun w hw ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
  have hdf2 : deriv (deriv f₁) z = deriv (deriv f₂) z :=
    (hdf1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hlog : logDerivNormalized f₁ z = logDerivNormalized f₂ z := by
    rw [logDerivNormalized_def, logDerivNormalized_def, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  simp only [filtrationDiffOp_apply, hd_eq hz, hlog, hdf1 hz, hdf2]

/-- For every normalized analytic function `f`, `filtrationDiffOp α β f 0 = 1`. -/
theorem filtrationDiffOp_zero (α β : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    filtrationDiffOp α β f 0 = 1 := by
  rw [filtrationDiffOp_apply, hf.dslope_zero, logDerivNormalized_zero]; push_cast; ring

/-- On the identity map `id`, `filtrationDiffOp α β id z = 1` for all `α β : ℝ` and `z : ℂ`. -/
theorem filtrationDiffOp_id (α β : ℝ) (z : ℂ) : filtrationDiffOp α β id z = 1 := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have hdslope : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact isNormalizedAnalytic_id.dslope_zero
    · rw [isNormalizedAnalytic_id.dslope_eq_div hw]; exact div_self hw
  rw [filtrationDiffOp_apply, logDerivNormalized_def, hdslope, hd, deriv_const]; push_cast; ring

/-- Away from `0` and zeros of `f`, `filtrationDiffOp α β f z` coincides with the literal quotient
formula $\alpha \frac{f(z)}{z} + \beta \frac{z f'(z)}{f(z)} +
(1 - \alpha - \beta)(1 + \frac{z f''(z)}{f'(z)})$. -/
theorem filtrationDiffOp_eq_punctured (α β : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz_mem : z ∈ Metric.ball (0 : ℂ) 1) (hz : z ≠ 0) (hfz : f z ≠ 0) :
    filtrationDiffOp α β f z =
      (α : ℂ) * (f z / z) + (β : ℂ) * (z * deriv f z / f z) +
        ((1 - α - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) := by
  rw [filtrationDiffOp_apply, hf.dslope_eq_div hz,
    logDerivNormalized_eq_mul_deriv_div
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz_mem)) hf.map_zero hz hfz]

/-- Holomorphicity of `Complex.filtrationDiffOp α β f` on `Metric.ball (0 : ℂ) 1` when active
denominators do not vanish. -/
theorem differentiableOn_filtrationDiffOp {α β : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hdslope : β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hderiv : 1 - α - β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    DifferentiableOn ℂ (filtrationDiffOp α β f) (Metric.ball 0 1) := by
  have h2 : DifferentiableOn ℂ (fun z ↦ (β : ℂ) * logDerivNormalized f z) (Metric.ball 0 1) := by
    by_cases hβ : β = 0
    · subst hβ; simp
    · exact (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
        hf.differentiableOn (hdslope hβ)).const_mul (β : ℂ)
  have h3 : DifferentiableOn ℂ
      (fun z ↦ ((1 - α - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z))
      (Metric.ball 0 1) := by
    by_cases hγ : 1 - α - β = 0
    · rw [hγ, ofReal_zero]; simp
    · have hdf := hf.differentiableOn.deriv isOpen_ball
      exact ((differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_id.mul (hdf.deriv isOpen_ball)).div hdf (hderiv hγ))).const_mul _
  exact ((hf.differentiableOn_dslope.const_mul (α : ℂ)).add h2).add h3

/-- At $(\alpha, \beta) = (1, 0)$, `filtrationDiffOp 1 0 f z = dslope f 0 z`. -/
theorem filtrationDiffOp_one_zero (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp 1 0 f z = dslope f 0 z := by rw [filtrationDiffOp_apply]; norm_num

/-- At $(\alpha, \beta) = (0, 1)$, `filtrationDiffOp 0 1 f z = logDerivNormalized f z`. -/
theorem filtrationDiffOp_zero_one (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp 0 1 f z = logDerivNormalized f z := by rw [filtrationDiffOp_apply]; norm_num

/-- At $(\alpha, \beta) = (0, 0)$,
`filtrationDiffOp 0 0 f z = 1 + z * deriv (deriv f) z / deriv f z`. -/
theorem filtrationDiffOp_zero_zero (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp 0 0 f z = 1 + z * deriv (deriv f) z / deriv f z := by
  rw [filtrationDiffOp_apply]; norm_num

/-- At $\alpha = 0$, `filtrationDiffOp 0 β f` reduces to Mocanu's $(1 - \beta)$-convex combination.
-/
theorem filtrationDiffOp_zero_left (β : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp 0 β f z =
      (β : ℂ) * logDerivNormalized f z +
        ((1 - β : ℝ) : ℂ) * (1 + z * deriv (deriv f) z / deriv f z) := by
  rw [filtrationDiffOp_apply]; push_cast; ring

/-- Along $\beta = 1 - \alpha$, `filtrationDiffOp α (1 - α) f` reduces to the first-order
combination of `dslope f 0` and `logDerivNormalized f`. -/
theorem filtrationDiffOp_sub_one_right (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    filtrationDiffOp α (1 - α) f z =
      (α : ℂ) * dslope f 0 z + ((1 - α : ℝ) : ℂ) * logDerivNormalized f z := by
  rw [filtrationDiffOp_apply]; push_cast; ring

/-- Domain-guarded membership predicate for $M_{\alpha,\beta}$ on `Metric.ball (0 : ℂ) 1`:
$f \in \mathcal{A}$, active denominators of $g_{\alpha,\beta}$ are nonvanishing on
`Metric.ball 0 1`, and $\mathrm{Re}\, g_{\alpha,\beta}(f)(z) > (\alpha + \beta)/2$ on
`Metric.ball 0 1`. -/
def IsInFiltrationClass (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    (1 - α - β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (α + β) / 2 < (filtrationDiffOp α β f z).re
theorem isInFiltrationClass_def (α β : ℝ) (f : ℂ → ℂ) :
    IsInFiltrationClass α β f =
      (IsNormalizedAnalytic f ∧
        (β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        (1 - α - β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (α + β) / 2 < (filtrationDiffOp α β f z).re) := by
  rw [IsInFiltrationClass]
@[simp, grind =] theorem isInFiltrationClass_iff {α β : ℝ} {f : ℂ → ℂ} :
    IsInFiltrationClass α β f ↔
      IsNormalizedAnalytic f ∧
        (β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        (1 - α - β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (α + β) / 2 < (filtrationDiffOp α β f z).re := by
  rw [IsInFiltrationClass]

/-- The two-parameter filtration class $M_{\alpha,\beta}$ as a subset of `ℂ → ℂ`. -/
def filtrationClass (α β : ℝ) : Set (ℂ → ℂ) := {f | IsInFiltrationClass α β f}
theorem filtrationClass_def (α β : ℝ) :
    filtrationClass α β = {f | IsInFiltrationClass α β f} := by rw [filtrationClass]
@[simp, grind =] theorem mem_filtrationClass_iff {α β : ℝ} {f : ℂ → ℂ} :
    f ∈ filtrationClass α β ↔ IsInFiltrationClass α β f := by
  rw [filtrationClass, Set.mem_ofPred_eq]

/-- Every `f` in `Complex.IsInFiltrationClass α β` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsInFiltrationClass.isNormalizedAnalytic {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) : IsNormalizedAnalytic f := hf.1

/-- Nonvanishing of `dslope f 0` on `Metric.ball 0 1` when `β ≠ 0`. -/
theorem IsInFiltrationClass.dslope_ne_zero {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) (hβ : β ≠ 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.1 hβ z hz

/-- Nonvanishing of `deriv f` on `Metric.ball 0 1` when `1 - α - β ≠ 0`. -/
theorem IsInFiltrationClass.deriv_ne_zero {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) (hγ : 1 - α - β ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.2.1 hγ z hz

/-- Half-plane inequality `(α + β) / 2 < (filtrationDiffOp α β f z).re` on `Metric.ball 0 1`. -/
theorem IsInFiltrationClass.re_filtrationDiffOp_gt {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (α + β) / 2 < (filtrationDiffOp α β f z).re := hf.2.2.2 z hz

/-- Holomorphicity of `filtrationDiffOp α β f` on `Metric.ball 0 1` for `f` in
`IsInFiltrationClass α β`. -/
theorem IsInFiltrationClass.differentiableOn_filtrationDiffOp {α β : ℝ} {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) :
    DifferentiableOn ℂ (filtrationDiffOp α β f) (Metric.ball 0 1) :=
  Papers.arxiv_2111_04176.differentiableOn_filtrationDiffOp hf.1 hf.2.1 hf.2.2.1

/-- Evaluating `filtrationDiffOp α β f 0 = 1` shows that `IsInFiltrationClass α β f` forces
`α + β < 2`. -/
theorem IsInFiltrationClass.add_lt_two {α β : ℝ} {f : ℂ → ℂ} (hf : IsInFiltrationClass α β f) :
    α + β < 2 := by
  have h0 := hf.re_filtrationDiffOp_gt (mem_ball_self one_pos)
  rw [filtrationDiffOp_zero α β hf.isNormalizedAnalytic, one_re] at h0; linarith

/-- Membership in `Complex.IsInFiltrationClass α β` is invariant under agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsInFiltrationClass.congr {α β : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsInFiltrationClass α β f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsInFiltrationClass α β f₂ := by
  refine ⟨hf.1.congr heq, fun hβ z hz ↦ ?_, fun hγ z hz ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hz0 : z = 0
    · subst hz0; rw [(hf.1.congr heq).dslope_zero]; exact one_ne_zero
    · rw [(hf.1.congr heq).dslope_eq_div hz0, ← heq hz, ← hf.1.dslope_eq_div hz0]
      exact hf.dslope_ne_zero hβ hz
  · rw [← (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact hf.deriv_ne_zero hγ hz
  · rw [← filtrationDiffOp_congr α β heq hz]; exact hf.re_filtrationDiffOp_gt hz

/-- Whenever `α + β < 2`, the identity map belongs to `Complex.IsInFiltrationClass α β`. -/
theorem isInFiltrationClass_id_of_lt_two {α β : ℝ} (h : α + β < 2) :
    IsInFiltrationClass α β id := by
  have hdslope : ∀ z : ℂ, dslope (id : ℂ → ℂ) 0 z = 1 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact isNormalizedAnalytic_id.dslope_zero
    · rw [isNormalizedAnalytic_id.dslope_eq_div hz]; exact div_self hz
  refine ⟨isNormalizedAnalytic_id, fun _ z _ ↦ by rw [hdslope z]; exact one_ne_zero,
    fun _ z _ ↦ by rw [deriv_id]; exact one_ne_zero, fun z _ ↦ ?_⟩
  rw [filtrationDiffOp_id, one_re]; linarith

/-- When `2 ≤ α + β`, the filtration class `filtrationClass α β` is empty. -/
theorem filtrationClass_eq_empty_of_two_le {α β : ℝ} (h : 2 ≤ α + β) :
    filtrationClass α β = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hf ↦ not_lt_of_ge h hf.add_lt_two

/-- Exact emptiness characterization: `filtrationClass α β = ∅` if and only if `2 ≤ α + β`. -/
theorem filtrationClass_eq_empty_iff {α β : ℝ} :
    filtrationClass α β = ∅ ↔ 2 ≤ α + β :=
  ⟨fun he ↦ le_of_not_gt fun hlt ↦ Set.eq_empty_iff_forall_notMem.mp he id
    (isInFiltrationClass_id_of_lt_two hlt), filtrationClass_eq_empty_of_two_le⟩

/-- At $(\alpha, \beta) = (1, 0)$, `IsInFiltrationClass 1 0` coincides with
`Complex.IsHalfRealPartAnalytic` ($\mathcal{A}_{1/2}$). -/
theorem isInFiltrationClass_one_zero_iff {f : ℂ → ℂ} :
    IsInFiltrationClass 1 0 f ↔ IsHalfRealPartAnalytic f := by
  rw [isInFiltrationClass_iff, isHalfRealPartAnalytic_iff]
  refine ⟨fun ⟨hf, _, _, hre⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩, fun ⟨hf, hre⟩ ↦
    ⟨hf, fun h ↦ absurd rfl h, fun h ↦ absurd (by ring) h, fun z hz ↦ ?_⟩⟩
  · have h1 := hre z hz; rw [filtrationDiffOp_one_zero] at h1; linarith
  · rw [filtrationDiffOp_one_zero]; linarith [hre z hz]

/-- Set identity $M_{1,0} = \mathcal{A}_{1/2}$. -/
theorem filtrationClass_one_zero :
    filtrationClass 1 0 = {f | IsHalfRealPartAnalytic f} :=
  Set.ext fun _ ↦ isInFiltrationClass_one_zero_iff

/-- Explicit witness $f(z) = z(1 + z)/(1 - z)$ belonging to $\mathcal{G}$ (`IsNormalizedGenerator`)
but not to $M_{1,0}$ (`filtrationClass 1 0`). -/
theorem isNormalizedGenerator_and_not_mem_filtrationClass_one_zero :
    IsNormalizedGenerator (fun z : ℂ ↦ z * (1 + z) / (1 - z)) ∧
      (fun z : ℂ ↦ z * (1 + z) / (1 - z)) ∉ filtrationClass 1 0 := by
  rw [mem_filtrationClass_iff, isInFiltrationClass_one_zero_iff]
  exact isNormalizedGenerator_mul_add_div_sub_and_not_isHalfRealPartAnalytic

/-- Strict inclusion $M_{1,0} \subsetneq \mathcal{G}$. -/
theorem filtrationClass_one_zero_ssubset_generator :
    filtrationClass 1 0 ⊂ {f | IsNormalizedGenerator f} := by
  rw [filtrationClass_one_zero]; exact isHalfRealPartAnalytic_ssubset_isNormalizedGenerator

/-- At $(\alpha, \beta) = (0, 1)$, `IsInFiltrationClass 0 1` coincides with
`Complex.IsStarlikeOfOrder (1 / 2)` ($S^*(1/2)$). -/
theorem isInFiltrationClass_zero_one_iff {f : ℂ → ℂ} :
    IsInFiltrationClass 0 1 f ↔ IsStarlikeOfOrder (1 / 2) f := by
  rw [isInFiltrationClass_iff, isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
  refine ⟨fun ⟨hf, hd, _, hre⟩ ↦ ⟨hf, hd one_ne_zero, fun z hz ↦ ?_⟩,
    fun ⟨hf, hd, hre⟩ ↦ ⟨hf, fun _ ↦ hd, fun h ↦ absurd (by ring) h, fun z hz ↦ ?_⟩⟩
  · have h1 := hre z hz; rw [filtrationDiffOp_zero_one] at h1; linarith
  · rw [filtrationDiffOp_zero_one]; linarith [hre z hz]

/-- Set identity $M_{0,1} = S^*(1/2)$. -/
theorem filtrationClass_zero_one :
    filtrationClass 0 1 = {f | IsStarlikeOfOrder (1 / 2) f} :=
  Set.ext fun _ ↦ isInFiltrationClass_zero_one_iff

/-- At $(\alpha, \beta) = (0, 0)$, `IsInFiltrationClass 0 0` coincides with
`Complex.IsConvexAnalytic` ($\mathcal{C}$). -/
theorem isInFiltrationClass_zero_zero_iff {f : ℂ → ℂ} :
    IsInFiltrationClass 0 0 f ↔ IsConvexAnalytic f := by
  rw [isInFiltrationClass_iff, isConvexAnalytic_iff]
  refine ⟨fun ⟨hf, _, hd, hre⟩ ↦ ⟨hf, hd (by norm_num), fun z hz ↦ ?_⟩,
    fun ⟨hf, hd, hre⟩ ↦ ⟨hf, fun h ↦ absurd rfl h, fun _ ↦ hd, fun z hz ↦ ?_⟩⟩
  · have h1 := hre z hz; rw [filtrationDiffOp_zero_zero] at h1; linarith
  · rw [filtrationDiffOp_zero_zero]; linarith [hre z hz]

/-- Set identity $M_{0,0} = \mathcal{C}$. -/
theorem filtrationClass_zero_zero :
    filtrationClass 0 0 = {f | IsConvexAnalytic f} :=
  Set.ext fun _ ↦ isInFiltrationClass_zero_zero_iff

end FiltrationOperatorAndClass

/-! ### 3. Cut regions, scaled Koebe counterexamples, and sharp repaired criteria -/

section StratificationRegionsAndCounterexamples

/-- The left hyperbolic cut $\Delta_1 = \{w : \mathrm{Re}\, w \le 1 + \beta - \alpha,\
(\mathrm{Im}\, w)^2 \le (\mathrm{Re}\, w - 1 - \beta)^2 - \alpha^2\}$. -/
def stratificationCutPos (α β : ℝ) : Set ℂ :=
  {w : ℂ | w.re ≤ 1 + β - α ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2}
theorem stratificationCutPos_def (α β : ℝ) :
    stratificationCutPos α β =
      {w : ℂ | w.re ≤ 1 + β - α ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2} := by
  rw [stratificationCutPos]
@[simp, grind =] theorem mem_stratificationCutPos_iff {α β : ℝ} {w : ℂ} :
    w ∈ stratificationCutPos α β ↔
      w.re ≤ 1 + β - α ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2 := by
  rw [stratificationCutPos, Set.mem_ofPred_eq]

/-- The right hyperbolic cut $\Delta_2 = \{w : 1 + \beta - \alpha \le \mathrm{Re}\, w,\
(\mathrm{Im}\, w)^2 \le (\mathrm{Re}\, w - 1 - \beta)^2 - \alpha^2\}$. -/
def stratificationCutNeg (α β : ℝ) : Set ℂ :=
  {w : ℂ | 1 + β - α ≤ w.re ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2}
theorem stratificationCutNeg_def (α β : ℝ) :
    stratificationCutNeg α β =
      {w : ℂ | 1 + β - α ≤ w.re ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2} := by
  rw [stratificationCutNeg]
@[simp, grind =] theorem mem_stratificationCutNeg_iff {α β : ℝ} {w : ℂ} :
    w ∈ stratificationCutNeg α β ↔
      1 + β - α ≤ w.re ∧ w.im ^ 2 ≤ (w.re - 1 - β) ^ 2 - α ^ 2 := by
  rw [stratificationCutNeg, Set.mem_ofPred_eq]

/-- The region $\Delta = \mathbb{C} \setminus \Delta_1$ (for $0 \le \alpha$) or
$\mathbb{C} \setminus \Delta_2$ (for $\alpha < 0$). -/
def stratificationRegion (α β : ℝ) : Set ℂ :=
  if 0 ≤ α then (stratificationCutPos α β)ᶜ else (stratificationCutNeg α β)ᶜ
theorem stratificationRegion_def (α β : ℝ) :
    stratificationRegion α β =
      if 0 ≤ α then (stratificationCutPos α β)ᶜ else (stratificationCutNeg α β)ᶜ := by
  rw [stratificationRegion]
@[simp, grind =] theorem mem_stratificationRegion_iff {α β : ℝ} {w : ℂ} :
    w ∈ stratificationRegion α β ↔
      if 0 ≤ α then w ∉ stratificationCutPos α β else w ∉ stratificationCutNeg α β := by
  rw [stratificationRegion_def]; split_ifs <;> rfl

/-- Necessary and sufficient condition for $1 \in \Delta$: either $0 \le \alpha$ and
$\beta < \alpha$, or $\alpha < 0$ and $\alpha < \beta$. -/
theorem one_mem_stratificationRegion_iff {α β : ℝ} :
    (1 : ℂ) ∈ stratificationRegion α β ↔ (0 ≤ α ∧ β < α) ∨ (α < 0 ∧ α < β) := by
  rw [mem_stratificationRegion_iff]
  split_ifs with hα
  · rw [mem_stratificationCutPos_iff, not_and_or, not_le]; simp only [one_re, one_im]
    refine ⟨fun h ↦ Or.inl ⟨hα, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h1 | h2 <;> [linarith; nlinarith]
    · rcases h with ⟨_, hlt⟩ | ⟨hneg, _⟩ <;> [exact Or.inl (by linarith); linarith]
  · push Not at hα
    rw [mem_stratificationCutNeg_iff, not_and_or, not_le]; simp only [one_re, one_im]
    refine ⟨fun h ↦ Or.inr ⟨hα, ?_⟩, fun h ↦ ?_⟩
    · rcases h with h1 | h2 <;> [linarith; nlinarith]
    · rcases h with ⟨hnn, _⟩ | ⟨_, hlt⟩ <;> [linarith; exact Or.inl (by linarith)]

/-- When `0 ≤ α`, `{w | 1 + β - α < w.re}` is contained in `stratificationRegion α β`. -/
theorem re_gt_mem_stratificationRegion_of_nonneg {α β : ℝ} (hα : 0 ≤ α) {w : ℂ}
    (hw : 1 + β - α < w.re) : w ∈ stratificationRegion α β := by
  rw [mem_stratificationRegion_iff]; split_ifs; rw [mem_stratificationCutPos_iff]
  exact fun ⟨hle, _⟩ ↦ not_lt_of_ge hle hw

/-- When `α < 0`, `{w | w.re < 1 + β - α}` is contained in `stratificationRegion α β`. -/
theorem re_lt_mem_stratificationRegion_of_neg {α β : ℝ} (hα : α < 0) {w : ℂ}
    (hw : w.re < 1 + β - α) : w ∈ stratificationRegion α β := by
  rw [mem_stratificationRegion_iff]; split_ifs with hnn
  · linarith
  · rw [mem_stratificationCutNeg_iff]; exact fun ⟨hle, _⟩ ↦ not_lt_of_ge hle hw

/-- The scaled Koebe function $f(z) = z / (1 - \frac{5}{7} z)^2$ on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def scaledKoebeFiveSevenths (z : ℂ) : ℂ := z / (1 - (5 / 7 : ℂ) * z) ^ 2
theorem scaledKoebeFiveSevenths_def :
    scaledKoebeFiveSevenths = fun z : ℂ ↦ z / (1 - (5 / 7 : ℂ) * z) ^ 2 := by
  ext z; rw [scaledKoebeFiveSevenths]
@[simp, grind =] theorem scaledKoebeFiveSevenths_apply (z : ℂ) :
    scaledKoebeFiveSevenths z = z / (1 - (5 / 7 : ℂ) * z) ^ 2 := by rw [scaledKoebeFiveSevenths]

private lemma inv_one_sub_disc_five_sevenths {w : ℂ} (hw : ‖w‖ < 5 / 7) :
    1 - w ≠ 0 ∧ ‖(1 - w)⁻¹ - (49 / 24 : ℂ)‖ < 35 / 24 ∧
      ((1 - w)⁻¹).im ^ 2 < -(((1 - w)⁻¹).re) ^ 2 + 49 / 12 * ((1 - w)⁻¹).re - 49 / 24 ∧
      ((1 - w)⁻¹).re < 7 / 2 := by
  have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (hw.trans (by norm_num))).ne_zero
  have hns_w : normSq w < 25 / 49 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hdiff : (1 - w)⁻¹ - (49 / 24 : ℂ) = (49 * w - 25) / (24 * (1 - w)) := by
    field_simp [h1w]; ring
  have hns_diff : 35 ^ 2 * normSq (1 - w) - normSq (49 * w - 25) = 24 * (25 - 49 * normSq w) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, re_ofNat, im_ofNat]
    ring
  have hns_lt : normSq ((1 - w)⁻¹ - (49 / 24 : ℂ)) < (35 / 24) ^ 2 := by
    rw [hdiff, map_div₀, map_mul, show normSq (24 : ℂ) = 576 by norm_num,
      div_lt_iff₀ (mul_pos (by norm_num) (normSq_pos.mpr h1w))]; nlinarith
  have hnorm_lt : ‖(1 - w)⁻¹ - (49 / 24 : ℂ)‖ < 35 / 24 := by
    rw [normSq_eq_norm_sq] at hns_lt; nlinarith [norm_nonneg ((1 - w)⁻¹ - (49 / 24 : ℂ))]
  have him_sq : ((1 - w)⁻¹).im ^ 2 <
      -(((1 - w)⁻¹).re) ^ 2 + 49 / 12 * ((1 - w)⁻¹).re - 49 / 24 := by
    simp only [normSq_apply, sub_re, sub_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat,
      zero_div, sub_zero] at hns_lt; nlinarith
  have hre_lt : ((1 - w)⁻¹).re < 7 / 2 := by
    have hre := (re_le_norm _).trans_lt hnorm_lt
    simp only [sub_re, div_ofNat_re, re_ofNat] at hre; linarith
  exact ⟨h1w, hnorm_lt, him_sq, hre_lt⟩

private lemma scaledKoebeFiveSevenths_jet {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt scaledKoebeFiveSevenths
        ((1 + (5 / 7 : ℂ) * z) / (1 - (5 / 7 : ℂ) * z) ^ 3) z ∧
      dslope scaledKoebeFiveSevenths 0 z = ((1 - (5 / 7 : ℂ) * z)⁻¹) ^ 2 ∧
      logDerivNormalized scaledKoebeFiveSevenths z = 2 * (1 - (5 / 7 : ℂ) * z)⁻¹ - 1 ∧
      1 + z * deriv (deriv scaledKoebeFiveSevenths) z / deriv scaledKoebeFiveSevenths z =
        3 * (1 - (5 / 7 : ℂ) * z)⁻¹ - (1 + (5 / 7 : ℂ) * z)⁻¹ - 1 := by
  have hw_norm : ∀ y ∈ Metric.ball (0 : ℂ) 1, ‖(5 / 7 : ℂ) * y‖ < 5 / 7 := fun y hy ↦ by
    rw [norm_mul, show ‖(5 / 7 : ℂ)‖ = 5 / 7 by norm_num]
    nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
  have h1w : ∀ y ∈ Metric.ball (0 : ℂ) 1, 1 - (5 / 7 : ℂ) * y ≠ 0 :=
    fun y hy ↦ (inv_one_sub_disc_five_sevenths (hw_norm y hy)).1
  have h1pw : ∀ y ∈ Metric.ball (0 : ℂ) 1, 1 + (5 / 7 : ℂ) * y ≠ 0 := fun y hy ↦ by
    simpa [sub_neg_eq_add] using (inv_one_sub_disc_five_sevenths
      (w := -((5 / 7 : ℂ) * y)) (by rw [norm_neg]; exact hw_norm y hy)).1
  have hu_d : ∀ y ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun x : ℂ ↦ (1 - (5 / 7 : ℂ) * x)⁻¹)
        ((5 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 2) y := fun y hy ↦
    ((by simpa using ((hasDerivAt_id' y).const_mul (5 / 7 : ℂ)).const_sub 1 :
      HasDerivAt (fun x : ℂ ↦ 1 - (5 / 7 : ℂ) * x) (-(5 / 7 : ℂ)) y).fun_inv
      (h1w y hy)).congr_deriv (by rw [inv_pow]; ring)
  have hu2_d : ∀ y ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun x : ℂ ↦ (1 - (5 / 7 : ℂ) * x)⁻¹ ^ 2)
        ((10 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 3) y := fun y hy ↦
    ((hu_d y hy).pow 2).congr_deriv (by ring)
  have hf_eq : scaledKoebeFiveSevenths = fun x : ℂ ↦ x * (1 - (5 / 7 : ℂ) * x)⁻¹ ^ 2 :=
    funext fun x ↦ by rw [scaledKoebeFiveSevenths_apply, div_eq_mul_inv, inv_pow]
  have hf_d : ∀ y ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt scaledKoebeFiveSevenths
        ((1 + (5 / 7 : ℂ) * y) / (1 - (5 / 7 : ℂ) * y) ^ 3) y := fun y hy ↦ by
    have hmul : HasDerivAt scaledKoebeFiveSevenths
        (1 * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 2 +
          y * ((10 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 3)) y := by
      rw [hf_eq]; exact (hasDerivAt_id' y).fun_mul (hu2_d y hy)
    refine hmul.congr_deriv ?_
    have hlin : 1 * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 2 +
        y * ((10 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 3) =
        (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 2 + 2 * ((5 / 7 : ℂ) * y) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 3 := by
      ring
    rw [hlin]; have hne := h1w y hy
    generalize (5 / 7 : ℂ) * y = wy at hne ⊢
    rw [inv_pow, inv_pow]; field_simp [hne]; ring
  have hd_eq : Set.EqOn (dslope scaledKoebeFiveSevenths 0)
      (fun y ↦ (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 2) (Metric.ball 0 1) := fun y _ ↦ by
    by_cases hy0 : y = 0
    · subst hy0; rw [dslope_same, (hf_d 0 (mem_ball_self one_pos)).deriv]; norm_num
    · rw [dslope_of_ne _ hy0, slope_def_field, hf_eq]; dsimp only
      rw [zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hy0]
  have hlog : logDerivNormalized scaledKoebeFiveSevenths z =
      2 * (1 - (5 / 7 : ℂ) * z)⁻¹ - 1 := by
    rw [logDerivNormalized_def, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, (hu2_d z hz).deriv]
    dsimp only
    have hlin : z * ((10 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 3) =
        2 * ((5 / 7 : ℂ) * z) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 3 := by ring
    rw [hlin]; have hne := h1w z hz
    generalize (5 / 7 : ℂ) * z = wz at hne ⊢
    rw [inv_pow, inv_pow]; field_simp [hne]; ring
  have hdf_eq : Set.EqOn (deriv scaledKoebeFiveSevenths)
      (fun y ↦ (1 + (5 / 7 : ℂ) * y) * (1 - (5 / 7 : ℂ) * y)⁻¹ ^ 3) (Metric.ball 0 1) :=
    fun y hy ↦ (hf_d y hy).deriv.trans (by rw [div_eq_mul_inv, ← inv_pow])
  have hu3_d : HasDerivAt (fun x : ℂ ↦ (1 - (5 / 7 : ℂ) * x)⁻¹ ^ 3)
      ((15 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 4) z :=
    ((hu_d z hz).pow 3).congr_deriv (by ring)
  have h1pw_d : HasDerivAt (fun x : ℂ ↦ 1 + (5 / 7 : ℂ) * x) (5 / 7 : ℂ) z := by
    simpa using ((hasDerivAt_id' z).const_mul (5 / 7 : ℂ)).const_add 1
  have hd2f : deriv (deriv scaledKoebeFiveSevenths) z =
      (5 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 3 +
        (1 + (5 / 7 : ℂ) * z) * ((15 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 4) :=
    (hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq.trans
      (h1pw_d.fun_mul hu3_d).deriv
  refine ⟨hf_d z hz, hd_eq hz, hlog, ?_⟩
  rw [hd2f, hdf_eq hz]; dsimp only
  have hlin2 : z * ((5 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 3 +
      (1 + (5 / 7 : ℂ) * z) * ((15 / 7 : ℂ) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 4)) =
      ((5 / 7 : ℂ) * z) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 3 +
        3 * ((5 / 7 : ℂ) * z) * (1 + (5 / 7 : ℂ) * z) * (1 - (5 / 7 : ℂ) * z)⁻¹ ^ 4 := by ring
  rw [hlin2]; have h1z := h1w z hz; have h1pz := h1pw z hz
  generalize (5 / 7 : ℂ) * z = wz at h1z h1pz ⊢
  rw [inv_pow, inv_pow]; field_simp [h1z, h1pz]; ring

/-- `Complex.scaledKoebeFiveSevenths` belongs to `Complex.IsNormalizedAnalytic`, with nonvanishing
`dslope` and `deriv` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedAnalytic_scaledKoebeFiveSevenths :
    IsNormalizedAnalytic scaledKoebeFiveSevenths ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope scaledKoebeFiveSevenths 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv scaledKoebeFiveSevenths z ≠ 0 := by
  have hw_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(5 / 7 : ℂ) * z‖ < 5 / 7 := fun z hz ↦ by
    rw [norm_mul, show ‖(5 / 7 : ℂ)‖ = 5 / 7 by norm_num]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  refine ⟨isNormalizedAnalytic_iff.mpr
    ⟨fun _ hz ↦ (scaledKoebeFiveSevenths_jet hz).1.differentiableAt.differentiableWithinAt,
      by simp [scaledKoebeFiveSevenths_apply],
      by simpa using (scaledKoebeFiveSevenths_jet (mem_ball_self one_pos)).1.deriv⟩,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [(scaledKoebeFiveSevenths_jet hz).2.1]
    exact pow_ne_zero 2 (inv_ne_zero (inv_one_sub_disc_five_sevenths (hw_norm z hz)).1)
  · rw [(scaledKoebeFiveSevenths_jet hz).1.deriv]
    have h1w := (inv_one_sub_disc_five_sevenths (hw_norm z hz)).1
    have h1pw : 1 + (5 / 7 : ℂ) * z ≠ 0 := by
      simpa [sub_neg_eq_add] using (inv_one_sub_disc_five_sevenths
        (w := -((5 / 7 : ℂ) * z)) (by rw [norm_neg]; exact hw_norm z hz)).1
    exact div_ne_zero h1pw (pow_ne_zero 3 h1w)

/-- `Complex.scaledKoebeFiveSevenths` is NOT a normalized infinitesimal generator: at
$z_0 = \frac{71}{100} + \frac{7}{10} i \in B(0, 1)$, $\mathrm{Re}(f(z_0)/z_0) < 0$. -/
theorem not_isNormalizedGenerator_scaledKoebeFiveSevenths :
    ¬ IsNormalizedGenerator scaledKoebeFiveSevenths := by
  intro hg
  let z₀ : ℂ := (71 / 100 : ℂ) + (7 / 10 : ℂ) * I
  have hz₀_ns : normSq z₀ = 9941 / 10000 := by
    simp only [z₀, normSq_apply, add_re, add_im, div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat,
      mul_re, mul_im, I_re, I_im]; norm_num
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 := by rw [← normSq_eq_norm_sq, hz₀_ns]; norm_num
    nlinarith [norm_nonneg z₀]
  have hz₀_ne : z₀ ≠ 0 := normSq_pos.mp (by rw [hz₀_ns]; norm_num)
  have hpos := hg.re_div_pos hz₀_mem hz₀_ne
  have hsq_val : (1 - (5 / 7 : ℂ) * z₀) ^ 2 = -(139 / 19600 : ℂ) - (69 / 140 : ℂ) * I := by
    dsimp only [z₀]; linear_combination (1 / 4 : ℂ) * I_sq
  have hdiv : scaledKoebeFiveSevenths z₀ / z₀ = ((1 - (5 / 7 : ℂ) * z₀) ^ 2)⁻¹ := by
    rw [scaledKoebeFiveSevenths_apply, div_right_comm, div_self hz₀_ne, one_div]
  rw [hdiv, hsq_val, inv_re] at hpos
  exact not_le_of_gt hpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (normSq_nonneg _))

private lemma filtrationDiffOp_scaledKoebeFiveSevenths_re_bounds (α β : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ x y v : ℝ,
      (filtrationDiffOp α β scaledKoebeFiveSevenths z).re =
        α * (x ^ 2 - y ^ 2) + β * (2 * x - 1) + (1 - α - β) * (3 * x - v - 1) ∧
      y ^ 2 < -x ^ 2 + 49 / 12 * x - 49 / 24 ∧ v < 7 / 2 := by
  have hw : ‖(5 / 7 : ℂ) * z‖ < 5 / 7 := by
    rw [norm_mul, show ‖(5 / 7 : ℂ)‖ = 5 / 7 by norm_num]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  obtain ⟨_, hd, hlog, hconv⟩ := scaledKoebeFiveSevenths_jet hz
  obtain ⟨_, _, hu_im, _⟩ := inv_one_sub_disc_five_sevenths hw
  obtain ⟨_, _, _, hv_re⟩ := inv_one_sub_disc_five_sevenths
    (w := -((5 / 7 : ℂ) * z)) (by rw [norm_neg]; exact hw)
  refine ⟨((1 - (5 / 7 : ℂ) * z)⁻¹).re, ((1 - (5 / 7 : ℂ) * z)⁻¹).im,
    ((1 + (5 / 7 : ℂ) * z)⁻¹).re, ?_, hu_im, by simpa [sub_neg_eq_add] using hv_re⟩
  rw [filtrationDiffOp_apply, hd, hlog, hconv]
  simp only [sq, add_re, sub_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, one_re,
    zero_mul, sub_zero]

/-- **Counterexample to the $\alpha \ge 0$ branch ($\alpha = 4, \beta = -4$,
$1 - \alpha - \beta = 1 \ne 0$).** `scaledKoebeFiveSevenths` satisfies all standing and nonvanishing
assumptions, $1 + \beta - \alpha < \mathrm{Re}\, g_{4,-4}(z)$, and
$g_{4,-4}(z) \in \mathrm{stratificationRegion}\ 4\ (-4)$ on `Metric.ball 0 1`, yet is not a
generator. -/
theorem scaledKoebeFiveSevenths_counterexample_pos :
    IsNormalizedAnalytic scaledKoebeFiveSevenths ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope scaledKoebeFiveSevenths 0 z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv scaledKoebeFiveSevenths z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + (-4 : ℝ) - 4 < (filtrationDiffOp 4 (-4) scaledKoebeFiveSevenths z).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        filtrationDiffOp 4 (-4) scaledKoebeFiveSevenths z ∈ stratificationRegion 4 (-4)) ∧
      ¬ IsNormalizedGenerator scaledKoebeFiveSevenths := by
  obtain ⟨hfA, hd, hdf⟩ := isNormalizedAnalytic_scaledKoebeFiveSevenths
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (-4 : ℝ) - 4 < (filtrationDiffOp 4 (-4) scaledKoebeFiveSevenths z).re := fun z hz ↦ by
    obtain ⟨x, y, v, heq, hy, hv⟩ := filtrationDiffOp_scaledKoebeFiveSevenths_re_bounds 4 (-4) hz
    rw [heq]; nlinarith [sq_nonneg (x - 4 / 3)]
  exact ⟨hfA, hd, hdf, hre,
    fun z hz ↦ re_gt_mem_stratificationRegion_of_nonneg (by norm_num) (hre z hz),
    not_isNormalizedGenerator_scaledKoebeFiveSevenths⟩

/-- **Counterexample to the $\alpha < 0$ branch ($\alpha = -4, \beta = 6$,
$1 - \alpha - \beta = -1 \ne 0$).** `scaledKoebeFiveSevenths` satisfies all standing and
nonvanishing assumptions, $\mathrm{Re}\, g_{-4,6}(z) < 1 + \beta - \alpha$, and
$g_{-4,6}(z) \in \mathrm{stratificationRegion}\ (-4)\ 6$ on `Metric.ball 0 1`, yet is not a
generator. -/
theorem scaledKoebeFiveSevenths_counterexample_neg :
    IsNormalizedAnalytic scaledKoebeFiveSevenths ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope scaledKoebeFiveSevenths 0 z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv scaledKoebeFiveSevenths z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (filtrationDiffOp (-4) 6 scaledKoebeFiveSevenths z).re < 1 + 6 - (-4 : ℝ)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        filtrationDiffOp (-4) 6 scaledKoebeFiveSevenths z ∈ stratificationRegion (-4) 6) ∧
      ¬ IsNormalizedGenerator scaledKoebeFiveSevenths := by
  obtain ⟨hfA, hd, hdf⟩ := isNormalizedAnalytic_scaledKoebeFiveSevenths
  have hre : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (filtrationDiffOp (-4) 6 scaledKoebeFiveSevenths z).re < 1 + 6 - (-4 : ℝ) := fun z hz ↦ by
    obtain ⟨x, y, v, heq, hy, hv⟩ := filtrationDiffOp_scaledKoebeFiveSevenths_re_bounds (-4) 6 hz
    rw [heq]; nlinarith [sq_nonneg (x - 19 / 12)]
  exact ⟨hfA, hd, hdf, hre,
    fun z hz ↦ re_lt_mem_stratificationRegion_of_neg (by norm_num) (hre z hz),
    not_isNormalizedGenerator_scaledKoebeFiveSevenths⟩

/-- **Counterexample along $\alpha + \beta = 1$ with $\alpha > 1$ ($\alpha = 2, \beta = -1$).** -/
theorem scaledKoebeFiveSevenths_counterexample_add_one_pos :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (-1 : ℝ) - 2 < (filtrationDiffOp 2 (-1) scaledKoebeFiveSevenths z).re) ∧
      ¬ IsNormalizedGenerator scaledKoebeFiveSevenths := by
  refine ⟨fun z hz ↦ ?_, not_isNormalizedGenerator_scaledKoebeFiveSevenths⟩
  obtain ⟨x, y, _, heq, hy, _⟩ := filtrationDiffOp_scaledKoebeFiveSevenths_re_bounds 2 (-1) hz
  rw [heq]; nlinarith [sq_nonneg (x - 61 / 48)]

/-- **Counterexample along $\alpha + \beta = 1$ with $\alpha < 0$ ($\alpha = -2, \beta = 3$).** -/
theorem scaledKoebeFiveSevenths_counterexample_add_one_neg :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      (filtrationDiffOp (-2) 3 scaledKoebeFiveSevenths z).re < 1 + 3 - (-2 : ℝ)) ∧
      ¬ IsNormalizedGenerator scaledKoebeFiveSevenths := by
  refine ⟨fun z hz ↦ ?_, not_isNormalizedGenerator_scaledKoebeFiveSevenths⟩
  obtain ⟨x, y, _, heq, hy, _⟩ := filtrationDiffOp_scaledKoebeFiveSevenths_re_bounds (-2) 3 hz
  rw [heq]; nlinarith [sq_nonneg (x - 85 / 48)]

/-- The sharp Miller–Mocanu admissible region for `Complex.filtrationDiffOp α β`:
- for $0 < 1 - \alpha - \beta$:
  $\{w : \mathrm{Re}\, w < 2 - 2\alpha,\ \mathrm{Re}\, w < 2,\
  (\mathrm{Im}\, w)^2 < (\mathrm{Re}\, w - 2)(\mathrm{Re}\, w - 2 + 2\alpha)\}$;
- for $1 - \alpha - \beta < 0$:
  $\{w : 2 - 2\alpha < \mathrm{Re}\, w,\ 2 < \mathrm{Re}\, w,\
  (\mathrm{Im}\, w)^2 < (\mathrm{Re}\, w - 2)(\mathrm{Re}\, w - 2 + 2\alpha)\}$;
- for $1 - \alpha - \beta = 0$:
  $\{w : \mathrm{Re}\, w \ne 1 - \alpha \lor (\mathrm{Im}\, w)^2 < 1 - \alpha^2\}$. -/
def sharpStratificationRegion (α β : ℝ) : Set ℂ :=
  if 0 < 1 - α - β then
    {w : ℂ | w.re < 2 - 2 * α ∧ w.re < 2 ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)}
  else if 1 - α - β < 0 then
    {w : ℂ | 2 - 2 * α < w.re ∧ 2 < w.re ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)}
  else
    {w : ℂ | w.re ≠ 1 - α ∨ w.im ^ 2 < 1 - α ^ 2}
theorem sharpStratificationRegion_def (α β : ℝ) :
    sharpStratificationRegion α β =
      if 0 < 1 - α - β then
        {w : ℂ | w.re < 2 - 2 * α ∧ w.re < 2 ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)}
      else if 1 - α - β < 0 then
        {w : ℂ | 2 - 2 * α < w.re ∧ 2 < w.re ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)}
      else
        {w : ℂ | w.re ≠ 1 - α ∨ w.im ^ 2 < 1 - α ^ 2} := by rw [sharpStratificationRegion]
@[simp, grind =] theorem mem_sharpStratificationRegion_iff {α β : ℝ} {w : ℂ} :
    w ∈ sharpStratificationRegion α β ↔
      if 0 < 1 - α - β then
        w.re < 2 - 2 * α ∧ w.re < 2 ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)
      else if 1 - α - β < 0 then
        2 - 2 * α < w.re ∧ 2 < w.re ∧ w.im ^ 2 < (w.re - 2) * (w.re - 2 + 2 * α)
      else
        w.re ≠ 1 - α ∨ w.im ^ 2 < 1 - α ^ 2 := by
  rw [sharpStratificationRegion_def]; split_ifs <;> rw [Set.mem_ofPred_eq]

/-- Exact parameter characterization of `(1 : ℂ) ∈ sharpStratificationRegion α β` (non-vacuity on
`id`): either `α + β < 1` and `α < 1 / 2`, or `α + β = 1`. -/
theorem one_mem_sharpStratificationRegion_iff {α β : ℝ} :
    (1 : ℂ) ∈ sharpStratificationRegion α β ↔ (α + β < 1 ∧ α < 1 / 2) ∨ α + β = 1 := by
  rw [mem_sharpStratificationRegion_iff]; split_ifs with hpos hneg
  · simp only [one_re, one_im]; constructor <;> intro h <;>
      [exact Or.inl ⟨by linarith, by linarith⟩;
       (rcases h with ⟨_, hα⟩ | heq <;> [exact ⟨by linarith, by norm_num, by linarith⟩; linarith])]
  · simp only [one_re, one_im]; constructor
    · rintro ⟨_, h2, _⟩; norm_num at h2
    · rintro (⟨hlt, _⟩ | heq) <;> linarith
  · have heq : α + β = 1 := by linarith
    simp only [one_re, one_im, heq, or_true, iff_true]
    by_cases hα0 : α = 0
    · subst hα0; exact Or.inr (by norm_num)
    · exact Or.inl fun h1 ↦ hα0 (by linarith)

/-- **Sharp repaired differential-subordination criterion for normalized generators.** If
`IsNormalizedAnalytic f`, `(β ≠ 0 → dslope f 0 z ≠ 0)` on `Metric.ball (0 : ℂ) 1`, and
`filtrationDiffOp α β f` maps `Metric.ball 0 1` into `Complex.sharpStratificationRegion α β`, then
`IsNormalizedGenerator f`. -/
theorem isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion {α β : ℝ}
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hdslope : β ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      filtrationDiffOp α β f z ∈ sharpStratificationRegion α β) :
    IsNormalizedGenerator f := by
  rw [isNormalizedGenerator_iff]
  refine ⟨hf, isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨hf.differentiableOn_dslope, fun z hz ↦ ?_⟩, hf.dslope_zero⟩⟩
  suffices hall : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 w).re from (hall z hz).le
  by_contra hnot
  obtain ⟨z₀, ρ, σ, μ, ν, hz₀, _, _, hpz₀, hzdp, hz2ddp, hσ, hσμ⟩ :=
    exists_millerMocanu_boundary_point hf.differentiableOn_dslope hf.dslope_zero hnot
  obtain ⟨hdf_z₀, hd2f_z₀⟩ := hasDerivAt_and_deriv2_of_dslope hf hz₀
  have hσ_neg : σ < 0 := by nlinarith [sq_nonneg ρ]
  have hden_ne : (σ : ℂ) + (ρ : ℂ) * I ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0; simp at hre; linarith
  have hdf_eq : deriv f z₀ = (σ : ℂ) + (ρ : ℂ) * I := by rw [hdf_z₀, hpz₀, hzdp, add_comm]
  have hzf2_eq : z₀ * deriv (deriv f) z₀ = ((2 * σ + μ : ℝ) : ℂ) + (ν : ℂ) * I := by
    calc z₀ * deriv (deriv f) z₀
        = 2 * (z₀ * deriv (dslope f 0) z₀) + z₀ ^ 2 * deriv (deriv (dslope f 0)) z₀ := by
            rw [hd2f_z₀]; ring
      _ = ((2 * σ + μ : ℝ) : ℂ) + (ν : ℂ) * I := by rw [hzdp, hz2ddp]; push_cast; ring
  let q : ℝ := if β = 0 then 0 else β * σ / ρ
  have hρ_ne_of_β : β ≠ 0 → ρ ≠ 0 := fun hβ hρ0 ↦ hdslope hβ z₀ hz₀ (by rw [hpz₀, hρ0]; simp)
  have hβ_term : (β : ℂ) * logDerivNormalized f z₀ = (β : ℂ) - (q : ℂ) * I := by
    by_cases hβ : β = 0
    · simp [q, hβ]
    · have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hρ_ne_of_β hβ)
      simp only [q, hβ, ↓reduceIte, logDerivNormalized_def, hpz₀, hzdp, ofReal_div, ofReal_mul]
      field_simp [hρc, I_ne_zero]; linear_combination (β : ℂ) * (σ : ℂ) * I_sq
  have hqρ : q * ρ = β * σ := by
    by_cases hβ : β = 0
    · simp [q, hβ]
    · simp only [q, hβ, ↓reduceIte]; exact div_mul_cancel₀ _ (hρ_ne_of_β hβ)
  set w : ℂ := filtrationDiffOp α β f z₀
  have hw_decomp : w - ((1 - α : ℝ) : ℂ) - ((α * ρ - q : ℝ) : ℂ) * I =
      ((1 - α - β : ℝ) : ℂ) * ((((2 * σ + μ : ℝ) : ℂ) + (ν : ℂ) * I) /
        ((σ : ℂ) + (ρ : ℂ) * I)) := by
    dsimp only [w]; rw [filtrationDiffOp_apply, hpz₀, hβ_term, hzf2_eq, hdf_eq]; push_cast; ring
  have hw_mul : (w - ((1 - α : ℝ) : ℂ) - ((α * ρ - q : ℝ) : ℂ) * I) * ((σ : ℂ) + (ρ : ℂ) * I) =
      ((1 - α - β : ℝ) : ℂ) * (((2 * σ + μ : ℝ) : ℂ) + (ν : ℂ) * I) := by
    rw [hw_decomp, mul_div_assoc', div_mul_cancel₀ _ hden_ne]
  have hw_re_rel : (w.re - 2 + 2 * α) * σ - w.im * ρ + α * ρ ^ 2 = (1 - α - β) * (σ + μ) := by
    have hre := congrArg re hw_mul
    simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one] at hre
    linarith [hqρ]
  have hw_mem := mem_sharpStratificationRegion_iff.mp (hmem z₀ hz₀)
  split_ifs at hw_mem with hpos hneg
  · obtain ⟨hre1, hre2, him_sq⟩ := hw_mem
    have h1 : (1 - α - β) * (σ + μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hσμ
    have h2 : (2 - 2 * α - w.re) * ((1 + ρ ^ 2) / 2) ≤ (w.re - 2 + 2 * α) * σ := by nlinarith
    have h3 : ((2 - w.re) / 2) * ρ ^ 2 - w.im * ρ + (2 - 2 * α - w.re) / 2 ≤ 0 := by linarith
    nlinarith [sq_nonneg ((2 - w.re) * ρ - w.im)]
  · obtain ⟨hre1, hre2, him_sq⟩ := hw_mem
    have h1 : 0 ≤ (1 - α - β) * (σ + μ) := mul_nonneg_of_nonpos_of_nonpos hneg.le hσμ
    have h2 : (w.re - 2 + 2 * α) * σ ≤ -(w.re - 2 + 2 * α) * ((1 + ρ ^ 2) / 2) := by nlinarith
    have h3 : 0 ≤ -((w.re - 2) / 2) * ρ ^ 2 - w.im * ρ - (w.re - 2 + 2 * α) / 2 := by linarith
    nlinarith [sq_nonneg ((w.re - 2) * ρ + w.im)]
  · have hγ0 : 1 - α - β = 0 := by linarith
    have hw_zero : w = ((1 - α : ℝ) : ℂ) + ((α * ρ - q : ℝ) : ℂ) * I := by
      rw [hγ0, ofReal_zero, zero_mul] at hw_decomp; linear_combination hw_decomp
    have hw_re : w.re = 1 - α := by simp [hw_zero]
    have hw_im : w.im = α * ρ - q := by simp [hw_zero]
    rcases hw_mem with hne_re | him_lt
    · exact hne_re hw_re
    · change w.im ^ 2 < 1 - α ^ 2 at him_lt
      have hα_sq : α ^ 2 < 1 := by nlinarith [sq_nonneg w.im]
      have h1_sub_α : 0 < 1 - α := by nlinarith [sq_nonneg (α - 1)]
      have h1_add_α : 0 < 1 + α := by nlinarith [sq_nonneg (α + 1)]
      have hβ_eq : β = 1 - α := by linarith
      have hρ_sq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero (hρ_ne_of_β (by linarith))
      have him_ρ : w.im * ρ = α * ρ ^ 2 - (1 - α) * σ := by
        rw [hw_im]; linear_combination -hqρ - σ * hβ_eq
      have him_lb : ((1 + α) * ρ ^ 2 + (1 - α)) / 2 ≤ w.im * ρ := by nlinarith
      have hpos_lb : 0 < ((1 + α) * ρ ^ 2 + (1 - α)) / 2 := by nlinarith
      have hsq_ge : (((1 + α) * ρ ^ 2 + (1 - α)) / 2) ^ 2 ≤ w.im ^ 2 * ρ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (((1 + α) * ρ ^ 2 - (1 - α)) / 2)]

/-- **Repaired half-plane generator criterion along $\alpha + \beta = 1$.** When `α + β = 1` and
`α ≤ 1` (with `1 / 2 < α` forced automatically by evaluation at `z = 0`), if
`IsNormalizedAnalytic f`, `(α ≠ 1 → dslope f 0 z ≠ 0)` on `Metric.ball 0 1`, and
`1 + β - α < (filtrationDiffOp α β f z).re` on `Metric.ball 0 1`, then `IsNormalizedGenerator f`.
-/
theorem isNormalizedGenerator_of_add_eq_one_re_gt {α β : ℝ} (hab : α + β = 1) (hα_le : α ≤ 1)
    {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hdslope : α ≠ 1 → ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + β - α < (filtrationDiffOp α β f z).re) :
    IsNormalizedGenerator f := by
  refine isNormalizedGenerator_of_filtrationDiffOp_mem_sharpStratificationRegion (α := α) (β := β)
    hf (fun hβ ↦ hdslope fun hα1 ↦ hβ (by linarith)) fun z hz ↦ ?_
  rw [mem_sharpStratificationRegion_iff]; split_ifs with hpos hneg
  · linarith
  · linarith
  · exact Or.inl (by linarith [hre z hz])

/-- Non-vacuity characterization along `α + β = 1`: there exists `f ∈ IsNormalizedAnalytic`
satisfying `1 + (1 - α) - α < (filtrationDiffOp α (1 - α) f z).re` on `Metric.ball 0 1` if and only
if `1 / 2 < α`. -/
theorem exists_re_filtrationDiffOp_gt_of_add_eq_one_iff {α : ℝ} :
    (∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + (1 - α) - α < (filtrationDiffOp α (1 - α) f z).re) ↔
      1 / 2 < α := by
  refine ⟨fun ⟨f, hf, hre⟩ ↦ ?_, fun hα ↦ ⟨id, isNormalizedAnalytic_id, fun z _ ↦ ?_⟩⟩
  · have h0 := hre 0 (mem_ball_self one_pos)
    rw [filtrationDiffOp_zero _ _ hf, one_re] at h0; linarith
  · rw [filtrationDiffOp_id, one_re]; linarith

end StratificationRegionsAndCounterexamples

/-! ### 4. Fekete–Szegö stratification over $M_{\alpha,\beta}$ -/

section FeketeSzegoStratification

/-- The Fekete–Szegö stratification parameter
$\mu(\alpha, \beta) = \frac{2 - \alpha - \beta}{6 - 5\alpha - 4\beta}$. -/
noncomputable def filtrationFeketeBound (α β : ℝ) : ℝ :=
  (2 - α - β) / (6 - 5 * α - 4 * β)
theorem filtrationFeketeBound_def (α β : ℝ) :
    filtrationFeketeBound α β = (2 - α - β) / (6 - 5 * α - 4 * β) := by rw [filtrationFeketeBound]

/-- Along $\alpha = 0$, `filtrationFeketeBound 0 β = (2 - β) / (6 - 4 * β)`. -/
theorem filtrationFeketeBound_zero_left (β : ℝ) :
    filtrationFeketeBound 0 β = (2 - β) / (6 - 4 * β) := by rw [filtrationFeketeBound_def]; ring

/-- Along $\beta = 1 - \alpha$, `filtrationFeketeBound α (1 - α) = 1 / (2 - α)`. -/
theorem filtrationFeketeBound_sub_one_right (α : ℝ) :
    filtrationFeketeBound α (1 - α) = 1 / (2 - α) := by rw [filtrationFeketeBound_def]; ring

@[simp] theorem filtrationFeketeBound_zero_zero : filtrationFeketeBound 0 0 = 1 / 3 := by
  rw [filtrationFeketeBound_def]; norm_num
@[simp] theorem filtrationFeketeBound_zero_one : filtrationFeketeBound 0 1 = 1 / 2 := by
  rw [filtrationFeketeBound_def]; norm_num
@[simp] theorem filtrationFeketeBound_one_zero : filtrationFeketeBound 1 0 = 1 := by
  rw [filtrationFeketeBound_def]; norm_num

/-- Positivity of `filtrationFeketeBound α β` in the sector `α + β < 2` and `5 * α + 4 * β < 6`. -/
theorem filtrationFeketeBound_pos {α β : ℝ} (h₁ : α + β < 2) (h₂ : 5 * α + 4 * β < 6) :
    0 < filtrationFeketeBound α β := by
  rw [filtrationFeketeBound_def]; exact div_pos (by linarith) (by linarith)

private lemma log_quotient_jet_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 1) :
    AnalyticAt ℂ (fun z ↦ 1 + z * deriv u z / u z) 0 ∧
      deriv (fun z ↦ 1 + z * deriv u z / u z) 0 = deriv u 0 ∧
      deriv (deriv (fun z ↦ 1 + z * deriv u z / u z)) 0 =
        2 * deriv (deriv u) 0 - 2 * deriv u 0 ^ 2 := by
  let Q : ℂ → ℂ := fun z ↦ 1 + z * deriv u z / u z
  have hQ_an : AnalyticAt ℂ Q 0 :=
    analyticAt_const.add ((analyticAt_id.mul hu.deriv).div hu (by simp [hu0]))
  have hQ0 : Q 0 = 1 := by simp [Q]
  have hu_ne : ∀ᶠ z in 𝓝 (0 : ℂ), u z ≠ 0 := hu.continuousAt.eventually_ne (by simp [hu0])
  have hrel : (fun z ↦ (Q z - 1) * u z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv u z := by
    filter_upwards [hu_ne] with z hne
    dsimp only [Q]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hne]
  have hd_rel : (fun z ↦ deriv Q z * u z + (Q z - 1) * deriv u z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv u z + z * deriv (deriv u) z := by
    filter_upwards [hQ_an.eventually_analyticAt, hu.eventually_analyticAt, hrel.eventuallyEq_nhds]
      with z hQz huz heq
    have hL := ((hQz.differentiableAt.hasDerivAt.sub_const 1).fun_mul
      huz.differentiableAt.hasDerivAt).deriv
    have hR := ((hasDerivAt_id' z).fun_mul huz.deriv.differentiableAt.hasDerivAt).deriv
    simpa [one_mul] using hL.symm.trans (heq.deriv_eq.trans hR)
  have hdQ0 : deriv Q 0 = deriv u 0 := by
    have h1 := hd_rel.self_of_nhds
    simp only [hu0, hQ0, sub_self, mul_one, zero_mul, add_zero] at h1; exact h1
  have hddQ0 : deriv (deriv Q) 0 = 2 * deriv (deriv u) 0 - 2 * deriv u 0 ^ 2 := by
    have hL := ((hQ_an.deriv.differentiableAt.hasDerivAt.fun_mul hu.differentiableAt.hasDerivAt).add
      ((hQ_an.differentiableAt.hasDerivAt.sub_const 1).fun_mul
        hu.deriv.differentiableAt.hasDerivAt)).deriv
    have hR := (hu.deriv.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' (0 : ℂ)).fun_mul hu.deriv.deriv.differentiableAt.hasDerivAt)).deriv
    have hEq := hL.symm.trans (hd_rel.deriv_eq.trans hR)
    simp only [hu0, hQ0, hdQ0, sub_self, one_mul, mul_one, zero_mul, add_zero] at hEq
    linear_combination hEq
  exact ⟨hQ_an, hdQ0, hddQ0⟩

private lemma filtrationDiffOp_jet_zero (α β : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (filtrationDiffOp α β f) 0 = ((2 - α - β : ℝ) : ℂ) * taylorCoeffZero f 2 ∧
      deriv (deriv (filtrationDiffOp α β f)) 0 / 2 =
        ((6 - 5 * α - 4 * β : ℝ) : ℂ) * taylorCoeffZero f 3 -
          ((4 - 4 * α - 3 * β : ℝ) : ℂ) * taylorCoeffZero f 2 ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  let d : ℂ → ℂ := dslope f 0; let h : ℂ → ℂ := deriv f
  have hd_an : AnalyticAt ℂ d 0 := hf.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hh_an : AnalyticAt ℂ h 0 :=
    (hf.differentiableOn.deriv isOpen_ball).analyticAt (isOpen_ball.mem_nhds h0)
  obtain ⟨hq_an, hdq0, hddq0⟩ := log_quotient_jet_zero hd_an hf.dslope_zero
  obtain ⟨hc_an, hdc0, hddc0⟩ := log_quotient_jet_zero hh_an hf.deriv_zero
  have hdd0 : deriv d 0 = taylorCoeffZero f 2 := by
    rw [← hf.taylorCoeffZero_dslope 1, taylorCoeffZero_one]
  have hddd0 : deriv (deriv d) 0 = 2 * taylorCoeffZero f 3 := by
    have h2 := hf.taylorCoeffZero_dslope 2
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one] at h2; linear_combination 2 * h2
  have hdh0 : deriv h 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hddh0 : deriv (deriv h) 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ' (n := 2), iteratedDeriv_succ, iteratedDeriv_one]
    ring
  let q : ℂ → ℂ := logDerivNormalized f; let c : ℂ → ℂ := fun z ↦ 1 + z * deriv h z / h z
  have hq_an' : AnalyticAt ℂ q 0 := hq_an
  have hG_eq : filtrationDiffOp α β f =
      fun z ↦ (α : ℂ) * d z + (β : ℂ) * q z + ((1 - α - β : ℝ) : ℂ) * c z :=
    filtrationDiffOp_def α β f
  have hdG_ev : deriv (filtrationDiffOp α β f) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (α : ℂ) * deriv d z + (β : ℂ) * deriv q z + ((1 - α - β : ℝ) : ℂ) * deriv c z := by
    filter_upwards [hd_an.eventually_analyticAt, hq_an'.eventually_analyticAt,
      hc_an.eventually_analyticAt] with z hdz hqz hcz
    rw [hG_eq]
    exact (((hdz.differentiableAt.hasDerivAt.const_mul (α : ℂ)).add
      (hqz.differentiableAt.hasDerivAt.const_mul (β : ℂ))).add
        (hcz.differentiableAt.hasDerivAt.const_mul ((1 - α - β : ℝ) : ℂ))).deriv
  have hdG0 : deriv (filtrationDiffOp α β f) 0 = ((2 - α - β : ℝ) : ℂ) * taylorCoeffZero f 2 := by
    rw [hdG_ev.self_of_nhds]
    change (α : ℂ) * deriv d 0 + (β : ℂ) * deriv (fun z ↦ 1 + z * deriv d z / d z) 0 +
      ((1 - α - β : ℝ) : ℂ) * deriv c 0 = _
    rw [hdq0, hdc0, hdd0, hdh0]; push_cast; ring
  have hddG0 : deriv (deriv (filtrationDiffOp α β f)) 0 =
      (α : ℂ) * deriv (deriv d) 0 + (β : ℂ) * deriv (deriv q) 0 +
        ((1 - α - β : ℝ) : ℂ) * deriv (deriv c) 0 := by
    rw [hdG_ev.deriv_eq]
    exact (((hd_an.deriv.differentiableAt.hasDerivAt.const_mul (α : ℂ)).add
      (hq_an'.deriv.differentiableAt.hasDerivAt.const_mul (β : ℂ))).add
        (hc_an.deriv.differentiableAt.hasDerivAt.const_mul ((1 - α - β : ℝ) : ℂ))).deriv
  refine ⟨hdG0, ?_⟩
  rw [hddG0]
  change ((α : ℂ) * deriv (deriv d) 0 +
    (β : ℂ) * deriv (deriv (fun z ↦ 1 + z * deriv d z / d z)) 0 +
    ((1 - α - β : ℝ) : ℂ) * deriv (deriv c) 0) / 2 = _
  rw [hddq0, hddc0, hdd0, hddd0, hdh0, hddh0]; push_cast; ring

/-- First Taylor coefficient at `0` of `filtrationDiffOp α β f` for `IsNormalizedAnalytic f`:
`taylorCoeffZero (filtrationDiffOp α β f) 1 = (2 - α - β) * taylorCoeffZero f 2`. -/
theorem taylorCoeffZero_filtrationDiffOp_one (α β : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (filtrationDiffOp α β f) 1 =
      ((2 - α - β : ℝ) : ℂ) * taylorCoeffZero f 2 := by
  rw [taylorCoeffZero_one, (filtrationDiffOp_jet_zero α β hf).1]

/-- Second Taylor coefficient at `0` of `filtrationDiffOp α β f` for `IsNormalizedAnalytic f`:
`taylorCoeffZero (filtrationDiffOp α β f) 2 =
(6 - 5 * α - 4 * β) * a_3 - (4 - 4 * α - 3 * β) * a_2 ^ 2`. -/
theorem taylorCoeffZero_filtrationDiffOp_two (α β : ℝ) {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (filtrationDiffOp α β f) 2 =
      ((6 - 5 * α - 4 * β : ℝ) : ℂ) * taylorCoeffZero f 3 -
        ((4 - 4 * α - 3 * β : ℝ) : ℂ) * taylorCoeffZero f 2 ^ 2 := by
  rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one,
    (filtrationDiffOp_jet_zero α β hf).2]

/-- **Fekete–Szegö stratification bound over $M_{\alpha,\beta}$.** Whenever `α + β < 2` and
`5 * α + 4 * β < 6`, every `f` in `Complex.IsInFiltrationClass α β` satisfies
`‖feketeSzego f lam‖ ≤ max (filtrationFeketeBound α β) ‖1 - lam‖` for all `lam : ℂ`. -/
theorem IsInFiltrationClass.norm_feketeSzego_le {α β : ℝ}
    (h₁ : α + β < 2) (h₂ : 5 * α + 4 * β < 6) {f : ℂ → ℂ}
    (hf : IsInFiltrationClass α β f) (lam : ℂ) :
    ‖feketeSzego f lam‖ ≤ max (filtrationFeketeBound α β) ‖1 - lam‖ := by
  set g : ℂ → ℂ := filtrationDiffOp α β f; set γ : ℝ := (α + β) / 2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.differentiableOn_filtrationDiffOp
  have hg0 : g 0 = 1 := filtrationDiffOp_zero α β hf.isNormalizedAnalytic
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith
  let ω : ℂ → ℂ := fun z ↦ (g z - 1) / (g z + 1 - 2 * (γ : ℂ))
  have hω : IsSchwarzMap ω :=
    ((re_gt_iff_isSchwarzMap_cayley_of_im_zero hg_diff (by rw [hg0, one_re]; exact hγ_lt)
      (by rw [hg0, one_im])).mp fun _ hz ↦ hf.re_filtrationDiffOp_gt hz).congr fun _ _ ↦ by
        dsimp only [ω]; rw [hg0]; congr 1; ring
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_cayley_one_two hg_diff hg0 hγ_lt
  have hden : 2 * (1 - (γ : ℂ)) = ((2 - α - β : ℝ) : ℂ) := by dsimp [γ]; push_cast; ring
  have hnum_ne : ((2 - α - β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hden_ne : ((6 - 5 * α - 4 * β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hb1 : taylorCoeffZero ω 1 = taylorCoeffZero f 2 := by
    dsimp only [ω]
    rw [hc1, hden, taylorCoeffZero_filtrationDiffOp_one α β hf.isNormalizedAnalytic,
      mul_div_cancel_left₀ _ hnum_ne]
  set μ : ℝ := filtrationFeketeBound α β
  have hμ_pos : 0 < μ := filtrationFeketeBound_pos h₁ h₂
  have hμ_ne : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ_pos.ne'
  have hb2 : taylorCoeffZero ω 2 =
      (μ : ℂ)⁻¹ * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
    dsimp only [ω, μ]
    rw [hc2, hden, taylorCoeffZero_filtrationDiffOp_one α β hf.isNormalizedAnalytic,
      taylorCoeffZero_filtrationDiffOp_two α β hf.isNormalizedAnalytic, filtrationFeketeBound_def,
      ofReal_div]
    field_simp [hnum_ne, hden_ne]; push_cast; ring
  have hrew : feketeSzego f lam =
      (μ : ℂ) * (taylorCoeffZero ω 2 - (μ : ℂ)⁻¹ * (lam - 1) * taylorCoeffZero ω 1 ^ 2) := by
    rw [feketeSzego_apply, hb1, hb2]; field_simp [hμ_ne]; ring
  have hbound := hω.norm_taylorCoeffZero_two_sub_mul_sq_le ((μ : ℂ)⁻¹ * (lam - 1))
  have hsnorm : ‖(μ : ℂ)⁻¹ * (lam - 1)‖ = μ⁻¹ * ‖1 - lam‖ := by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hμ_pos.le, norm_sub_rev]
  have hmax : μ * max 1 (μ⁻¹ * ‖1 - lam‖) = max μ ‖1 - lam‖ := by
    rw [mul_max_of_nonneg _ _ hμ_pos.le, mul_one, mul_inv_cancel_left₀ hμ_pos.ne']
  rw [hrew, norm_mul, norm_real, Real.norm_of_nonneg hμ_pos.le, ← hmax, ← hsnorm]
  exact mul_le_mul_of_nonneg_left hbound hμ_pos.le

/-- Level-set ray characterization of `filtrationFeketeBound α β = μ` away from the singular line
`5 * α + 4 * β = 6`: every level set lies on a line through `(-2, 4)`. -/
theorem filtrationFeketeBound_eq_iff {α β μ : ℝ} (h : 5 * α + 4 * β ≠ 6) :
    filtrationFeketeBound α β = μ ↔ (1 - 5 * μ) * (α + 2) + (1 - 4 * μ) * (β - 4) = 0 := by
  have hden : 6 - 5 * α - 4 * β ≠ 0 := fun h0 ↦ h (by linarith)
  rw [filtrationFeketeBound_def, div_eq_iff hden]
  constructor <;> intro heq <;> linarith

end FeketeSzegoStratification

end Papers.arxiv_2111_04176
