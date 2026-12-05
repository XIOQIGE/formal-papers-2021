/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2107_11315.WeightedBergman

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Analytic Besov Spaces $B^q(\mathbb{D})$ and Sharp Inclusion into the Bloch Space

Formalizes the analytic Besov spaces $B^q(\mathbb{D})$ ($1 \le q < \infty$) on
`Metric.ball (0 : ℂ) 1` and determines the exact operator norms and extremal functions for the
continuous inclusions $B^q(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$.

## Main declarations

* `Papers.arxiv_2107_11315.InBesovQ`,
  `Papers.arxiv_2107_11315.besovDerivBergman`,
  `Papers.arxiv_2107_11315.besovDerivNorm`,
  `Papers.arxiv_2107_11315.besovNormOne`,
  `Papers.arxiv_2107_11315.besovNormTwo`,
  `Papers.arxiv_2107_11315.besovNormTwo_le_besovNormOne`,
  `Papers.arxiv_2107_11315.besovNormOne_le_rpow_mul_besovNormTwo`,
  `Papers.arxiv_2107_11315.besovNormTwo_eq_besovNormOne_iff`,
  `Papers.arxiv_2107_11315.besovNormOne_eq_rpow_mul_besovNormTwo_iff`:
  analytic Besov spaces $B^q(\mathbb{D})$ ($q > 1$), the derivative Bergman element
  `besovDerivBergman` in `Complex.NormalizedWeightedBergmanSpace q (q - 2)`, the two equivalent
  Besov norms $\|f\|_{B^q, 1}$ and $\|f\|_{B^q, 2}$, and their sharp equivalence inequalities with
  equality characterizations.
* `Papers.arxiv_2107_11315.satisfiesBlochBound_of_inBesovQ`,
  `Papers.arxiv_2107_11315.toBlochOfInBesovQ`,
  `Papers.arxiv_2107_11315.tendsto_one_sub_sq_mul_norm_deriv_of_inBesovQ`:
  continuous embedding $B^q(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$ and little Bloch
  vanishing $B^q(\mathbb{D}) \subset \mathscr{B}_0(\mathbb{D})$ for $q > 1$.
* `Papers.arxiv_2107_11315.IsBesovOneAtomSeries`,
  `Papers.arxiv_2107_11315.InBesovOne`,
  `Papers.arxiv_2107_11315.besovOneNorm`,
  `Papers.arxiv_2107_11315.differentiableOn_of_inBesovOne`,
  `Papers.arxiv_2107_11315.norm_apply_le_besovOneNorm`,
  `Papers.arxiv_2107_11315.inBesovOne_diskMoebius`,
  `Papers.arxiv_2107_11315.besovOneNorm_diskMoebius`,
  `Papers.arxiv_2107_11315.besovOneNorm_const_mul`,
  `Papers.arxiv_2107_11315.besovOneNorm_eq_zero_iff`:
  the minimal Möbius-invariant Besov space $B^1(\mathbb{D})$, infimal $\ell^1$ atomic norm,
  holomorphicity, $H^\infty$ domination, unit norm of disc automorphisms, and non-degeneracy.
* `Papers.arxiv_2107_11315.satisfiesBlochBound_of_forall_norm_le`,
  `Papers.arxiv_2107_11315.norm_bloch_le_two_mul_supNorm`,
  `Papers.arxiv_2107_11315.toBlochOfInBesovOne`:
  Schwarz–Pick Bloch bound $\|f\|_{\mathscr{B}} \le 2 \|f\|_\infty$ and embedding
  $B^1(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$.
* `Papers.arxiv_2107_11315.extremalLinear`,
  `Papers.arxiv_2107_11315.extremalMobius`,
  `Papers.arxiv_2107_11315.norm_toBlochOfInBesovQ_le_besovNormOne`,
  `Papers.arxiv_2107_11315.norm_toBlochOfInBesovQ_le_besovNormTwo`,
  `Papers.arxiv_2107_11315.eq_extremal_of_norm_bloch_eq_besovNormOne`,
  `Papers.arxiv_2107_11315.eq_extremal_of_norm_bloch_eq_besovNormTwo`,
  `Papers.arxiv_2107_11315.norm_bloch_eq_besovNormOne_extremalLinear`,
  `Papers.arxiv_2107_11315.norm_bloch_eq_besovNormOne_extremalMobius`,
  `Papers.arxiv_2107_11315.norm_bloch_eq_besovNormTwo_extremalLinear_iff`,
  `Papers.arxiv_2107_11315.norm_bloch_eq_besovNormTwo_extremalMobius_iff`:
  sharp inclusion bounds $\|f\|_{\mathscr{B}} \le \|f\|_{B^q, 1}$ and
  $\|f\|_{\mathscr{B}} \le 2^{(q-1)/q} \|f\|_{B^q, 2}$ for $q > 1$, classification of extremal
  functions $f_0$ and $f_\zeta$, and exact norm-attainment conditions.
* `Papers.arxiv_2107_11315.norm_toBlochOfInBesovOne_le`,
  `Papers.arxiv_2107_11315.sharp_norm_bloch_besovOneNorm`,
  `Papers.arxiv_2107_11315.sSup_norm_bloch_besovOneNorm_eq_two`,
  `Papers.arxiv_2107_11315.eq_zero_of_norm_bloch_eq_two_mul_besovOneNorm`:
  sharp bound $\|f\|_{\mathscr{B}} \le 2 \|f\|_{B^1}$, asymptotic sharpness along
  $\varphi_{1 - 1/k}$ ($k \ge 1$), and non-existence of non-zero extremal functions in
  $B^1(\mathbb{D})$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`):
  - Besov space definitions (Section 1, Introduction; Eq. (1.1)):
    `InBesovQ`, `besovDerivBergman`, `besovDerivNorm`, `besovNormOne`, `besovNormTwo`,
    `besovNormTwo_le_besovNormOne`, `besovNormOne_le_rpow_mul_besovNormTwo`,
    `IsBesovOneAtomSeries`, `InBesovOne`, `besovOneNorm`.
  - Sharp norm of $B^q \subset \mathscr{B}$ (Section 2, Proposition 2.1 and Remark 2.2):
    `norm_toBlochOfInBesovQ_le_besovNormOne`, `norm_toBlochOfInBesovQ_le_besovNormTwo`,
    `eq_extremal_of_norm_bloch_eq_besovNormOne`, `eq_extremal_of_norm_bloch_eq_besovNormTwo`,
    `norm_toBlochOfInBesovOne_le`, `sharp_norm_bloch_besovOneNorm`,
    `eq_zero_of_norm_bloch_eq_two_mul_besovOneNorm`,
    `norm_bloch_eq_besovNormOne_extremalLinear`, `norm_bloch_eq_besovNormOne_extremalMobius`,
    `norm_bloch_eq_besovNormTwo_extremalLinear_iff`,
    `norm_bloch_eq_besovNormTwo_extremalMobius_iff`, `norm_bloch_le_two_mul_supNorm`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2107_11315

/-! ### 1. Analytic Besov Spaces $B^q(\mathbb{D})$ ($q > 1$) and Little Bloch Vanishing -/

section BesovQ

/-- Membership of `f : ℂ → ℂ` in the analytic Besov space $B^q(\mathbb{D})$ ($q > 1$):
`1 < q`, holomorphicity on `Metric.ball (0 : ℂ) 1`, and finite `L^q(dA_{q-2})` integral of
`deriv f`. -/
def InBesovQ (q : ℝ) (f : ℂ → ℂ) : Prop :=
  1 < q ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow q (deriv f z)
      ∂Complex.normalizedWeightedDiskAreaMeasure (q - 2) < ⊤

/-- Definitional characterization of `InBesovQ`. -/
theorem inBesovQ_iff (q : ℝ) (f : ℂ → ℂ) :
    InBesovQ q f ↔
      1 < q ∧ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
        ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow q (deriv f z)
          ∂Complex.normalizedWeightedDiskAreaMeasure (q - 2) < ⊤ :=
  Iff.rfl

/-- For `hf : InBesovQ q f`, the derivative `deriv f` as an element of
`Complex.NormalizedWeightedBergmanSpace q (q - 2)`. -/
def besovDerivBergman {q : ℝ} {f : ℂ → ℂ} (hf : InBesovQ q f) :
    Complex.NormalizedWeightedBergmanSpace q (q - 2) :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn q (q - 2) (deriv f)
    (hf.2.1.analyticOnNhd isOpen_ball).deriv.differentiableOn hf.2.2

/-- Definitional expansion of `besovDerivBergman`. -/
theorem besovDerivBergman_def {q : ℝ} {f : ℂ → ℂ} (hf : InBesovQ q f) (z : ℂ) :
    besovDerivBergman hf z = (ball (0 : ℂ) 1).indicator (deriv f) z := by
  rw [besovDerivBergman, Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_def]

/-- Evaluation of `besovDerivBergman hf` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem besovDerivBergman_apply_of_mem {q : ℝ} {f : ℂ → ℂ} (hf : InBesovQ q f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    besovDerivBergman hf z = deriv f z :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem q (q - 2) (deriv f)
    (hf.2.1.analyticOnNhd isOpen_ball).deriv.differentiableOn hf.2.2 hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `besovDerivBergman hf` vanishes. -/
theorem besovDerivBergman_apply_of_notMem {q : ℝ} {f : ℂ → ℂ} (hf : InBesovQ q f)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    besovDerivBergman hf z = 0 :=
  Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_notMem q (q - 2) (deriv f)
    (hf.2.1.analyticOnNhd isOpen_ball).deriv.differentiableOn hf.2.2 hz

/-- The weighted Bergman norm $\|f'\|_{A_{q-2}^q}$ for `f : ℂ → ℂ` (taken as `0` when
`¬InBesovQ q f`). -/
def besovDerivNorm (q : ℝ) (f : ℂ → ℂ) : ℝ := by
  classical exact if h : InBesovQ q f then ‖besovDerivBergman h‖ else 0

/-- Definitional formula for `besovDerivNorm`. -/
theorem besovDerivNorm_def (q : ℝ) (f : ℂ → ℂ) :
    besovDerivNorm q f =
      (by classical exact if h : InBesovQ q f then ‖besovDerivBergman h‖ else 0) := by
  rw [besovDerivNorm]

/-- Evaluation of `besovDerivNorm` when `hf : InBesovQ q f`. -/
@[simp]
theorem besovDerivNorm_of_inBesovQ {q : ℝ} {f : ℂ → ℂ} (hf : InBesovQ q f) :
    besovDerivNorm q f = ‖besovDerivBergman hf‖ := by
  rw [besovDerivNorm]
  exact dite_eq_left hf

/-- Evaluation of `besovDerivNorm` when `hf : ¬InBesovQ q f`. -/
@[simp]
theorem besovDerivNorm_of_not_inBesovQ {q : ℝ} {f : ℂ → ℂ} (hf : ¬InBesovQ q f) :
    besovDerivNorm q f = 0 := by
  rw [besovDerivNorm]
  exact dite_eq_right hf

/-- Nonnegativity of `besovDerivNorm`. -/
theorem besovDerivNorm_nonneg (q : ℝ) (f : ℂ → ℂ) : 0 ≤ besovDerivNorm q f := by
  rw [besovDerivNorm]
  split_ifs with h
  · exact (besovDerivBergman h).norm_nonneg
  · exact le_rfl

/-- First Besov norm $\|f\|_{B^q, 1} = |f(0)| + \|f'\|_{A_{q-2}^q}$ for $q > 1$. -/
def besovNormOne (q : ℝ) (f : ℂ → ℂ) : ℝ :=
  ‖f 0‖ + besovDerivNorm q f

/-- Definitional formula for `besovNormOne`. -/
theorem besovNormOne_def (q : ℝ) (f : ℂ → ℂ) :
    besovNormOne q f = ‖f 0‖ + besovDerivNorm q f := by
  rw [besovNormOne]

/-- Second Besov norm $\|f\|_{B^q, 2} = (|f(0)|^q + \|f'\|_{A_{q-2}^q}^q)^{1/q}$ for $q > 1$. -/
def besovNormTwo (q : ℝ) (f : ℂ → ℂ) : ℝ :=
  (‖f 0‖ ^ q + besovDerivNorm q f ^ q) ^ (1 / q)

/-- Definitional formula for `besovNormTwo`. -/
theorem besovNormTwo_def (q : ℝ) (f : ℂ → ℂ) :
    besovNormTwo q f = (‖f 0‖ ^ q + besovDerivNorm q f ^ q) ^ (1 / q) := by
  rw [besovNormTwo]

/-- Nonnegativity of `besovNormOne`. -/
theorem besovNormOne_nonneg (q : ℝ) (f : ℂ → ℂ) : 0 ≤ besovNormOne q f :=
  add_nonneg (norm_nonneg _) (besovDerivNorm_nonneg _ _)

/-- Nonnegativity of `besovNormTwo`. -/
theorem besovNormTwo_nonneg (q : ℝ) (f : ℂ → ℂ) : 0 ≤ besovNormTwo q f :=
  Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (besovDerivNorm_nonneg _ _) _)) _

/-- Raising `besovNormTwo q f` to the `q`-th power recovers
`‖f 0‖ ^ q + besovDerivNorm q f ^ q` whenever `q ≠ 0`. -/
theorem besovNormTwo_rpow_eq {q : ℝ} (hq : q ≠ 0) (f : ℂ → ℂ) :
    besovNormTwo q f ^ q = ‖f 0‖ ^ q + besovDerivNorm q f ^ q := by
  have hnn : 0 ≤ ‖f 0‖ ^ q + besovDerivNorm q f ^ q :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (besovDerivNorm_nonneg _ _) _)
  rw [besovNormTwo_def, ← Real.rpow_mul hnn, one_div_mul_cancel hq, Real.rpow_one]

private lemma rpow_add_rpow_le_add_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hq0.ne']
  · have ha1 : a / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have hb1 : b / (a + b) ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
    have h1 := Real.rpow_le_self_of_le_one (div_nonneg ha hab_pos.le) ha1 hq
    have h2 := Real.rpow_le_self_of_le_one (div_nonneg hb hab_pos.le) hb1 hq
    rw [Real.div_rpow ha hab_pos.le] at h1
    rw [Real.div_rpow hb hab_pos.le] at h2
    have hsum : (a ^ q + b ^ q) / (a + b) ^ q ≤ 1 := by
      rw [add_div]; linarith [show a / (a + b) + b / (a + b) = 1 by field_simp [hab_pos.ne']]
    exact (div_le_one (Real.rpow_pos_of_pos hab_pos q)).mp hsum

private lemma two_rpow_sub_one_mul_two {q : ℝ} : (2 : ℝ) ^ (q - 1) * 2 = 2 ^ q := by
  have h1 : (2 : ℝ) ^ (q - 1) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ q := by
    rw [← Real.rpow_add two_pos, sub_add_cancel]
  simpa using h1

private lemma rpow_rpow_one_div {x q : ℝ} (hx : 0 ≤ x) (hq : q ≠ 0) :
    (x ^ q) ^ (1 / q) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hq, Real.rpow_one]

private lemma rpow_one_div_rpow {x q : ℝ} (hx : 0 ≤ x) (hq : q ≠ 0) :
    (x ^ (1 / q)) ^ q = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hq, Real.rpow_one]

/-- Lower equivalence between the two $B^q$ norms for `1 < q`:
`besovNormTwo q f ≤ besovNormOne q f`. -/
theorem besovNormTwo_le_besovNormOne {q : ℝ} (hq : 1 < q) (f : ℂ → ℂ) :
    besovNormTwo q f ≤ besovNormOne q f := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpow : besovNormTwo q f ^ q ≤ besovNormOne q f ^ q := by
    rw [besovNormTwo_rpow_eq hq0.ne', besovNormOne_def]
    exact rpow_add_rpow_le_add_rpow (norm_nonneg _) (besovDerivNorm_nonneg _ _) hq.le
  exact (Real.rpow_le_rpow_iff (besovNormTwo_nonneg q f) (besovNormOne_nonneg q f) hq0).mp hpow

private lemma add_le_rpow_mul_add_rpow_rpow {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 < q) :
    a + b ≤ 2 ^ ((q - 1) / q) * (a ^ q + b ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrhs_nn : 0 ≤ 2 ^ ((q - 1) / q) * (a ^ q + b ^ q) ^ (1 / q) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) _)
  have hjensen : ((a + b) / 2) ^ q ≤ (a ^ q + b ^ q) / 2 := by
    have hc := (convexOn_rpow hq.le).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul, div_eq_mul_inv, mul_add, add_mul, mul_comm] using hc
  have hpow : (a + b) ^ q ≤ (2 ^ ((q - 1) / q) * (a ^ q + b ^ q) ^ (1 / q)) ^ q := by
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) _),
      ← Real.rpow_mul zero_le_two, div_mul_cancel₀ (q - 1) hq0.ne',
      rpow_one_div_rpow (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) hq0.ne']
    rw [Real.div_rpow (add_nonneg ha hb) zero_le_two,
      div_le_div_iff₀ (Real.rpow_pos_of_pos two_pos q) two_pos] at hjensen
    nlinarith [two_rpow_sub_one_mul_two (q := q), Real.rpow_nonneg (add_nonneg ha hb) q,
      add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)]
  exact (Real.rpow_le_rpow_iff (add_nonneg ha hb) hrhs_nn hq0).mp hpow

private lemma rpow_add_rpow_rpow_eq_add_iff {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 < q) :
    (a ^ q + b ^ q) ^ (1 / q) = a + b ↔ a = 0 ∨ b = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨fun heq ↦ ?_, fun h0 ↦ ?_⟩
  · have hpow : a ^ q + b ^ q = (a + b) ^ q := by
      rw [← heq, rpow_one_div_rpow
        (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) hq0.ne']
    by_contra! hne
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne.1)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hne.2)
    have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
    have h1 := Real.rpow_lt_self_of_lt_one (div_pos ha_pos hab_pos)
      ((div_lt_one hab_pos).mpr (by linarith)) hq
    have h2 := Real.rpow_lt_self_of_lt_one (div_pos hb_pos hab_pos)
      ((div_lt_one hab_pos).mpr (by linarith)) hq
    rw [Real.div_rpow ha hab_pos.le] at h1
    rw [Real.div_rpow hb hab_pos.le] at h2
    have hsum : (a ^ q + b ^ q) / (a + b) ^ q < 1 := by
      rw [add_div]; linarith [show a / (a + b) + b / (a + b) = 1 by field_simp [hab_pos.ne']]
    rw [hpow, div_self (Real.rpow_pos_of_pos hab_pos q).ne'] at hsum
    exact lt_irrefl 1 hsum
  · rcases h0 with rfl | rfl
    · rw [Real.zero_rpow hq0.ne', zero_add, zero_add, rpow_rpow_one_div hb hq0.ne']
    · rw [Real.zero_rpow hq0.ne', add_zero, add_zero, rpow_rpow_one_div ha hq0.ne']

private lemma add_eq_rpow_mul_add_rpow_rpow_iff {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 1 < q) :
    a + b = 2 ^ ((q - 1) / q) * (a ^ q + b ^ q) ^ (1 / q) ↔ a = b := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩
  · by_contra hne
    have hstrict := (strictConvexOn_rpow hq).2 ha hb hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    have hstrict' : ((a + b) / 2) ^ q < (a ^ q + b ^ q) / 2 := by
      convert hstrict using 2 <;> ring
    rw [Real.div_rpow (add_nonneg ha hb) zero_le_two,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos two_pos q) two_pos] at hstrict'
    have hpow_lt : (a + b) ^ q < 2 ^ (q - 1) * (a ^ q + b ^ q) := by
      nlinarith [two_rpow_sub_one_mul_two (q := q), Real.rpow_nonneg (add_nonneg ha hb) q,
        add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)]
    have hpow_eq := congrArg (fun x : ℝ ↦ x ^ q) heq
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) _),
      ← Real.rpow_mul zero_le_two, div_mul_cancel₀ (q - 1) hq0.ne',
      rpow_one_div_rpow (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) hq0.ne']
      at hpow_eq
    linarith
  · subst hab
    have h2 : (2 : ℝ) ^ ((q - 1) / q) * (2 : ℝ) ^ (1 / q) = 2 := by
      rw [← Real.rpow_add two_pos,
        show (q - 1) / q + 1 / q = 1 by field_simp [hq0.ne']; ring, Real.rpow_one]
    calc a + a = 2 * a := by ring
      _ = (2 : ℝ) ^ ((q - 1) / q) * ((2 : ℝ) ^ (1 / q) * a) := by rw [← mul_assoc, h2]
      _ = (2 : ℝ) ^ ((q - 1) / q) * ((2 * a ^ q) ^ (1 / q)) := by
            rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg ha q), rpow_rpow_one_div ha hq0.ne']
      _ = (2 : ℝ) ^ ((q - 1) / q) * (a ^ q + a ^ q) ^ (1 / q) := by rw [← two_mul]

/-- Upper equivalence between the two $B^q$ norms for `1 < q`:
`besovNormOne q f ≤ 2 ^ ((q - 1) / q) * besovNormTwo q f`. -/
theorem besovNormOne_le_rpow_mul_besovNormTwo {q : ℝ} (hq : 1 < q) (f : ℂ → ℂ) :
    besovNormOne q f ≤ 2 ^ ((q - 1) / q) * besovNormTwo q f :=
  add_le_rpow_mul_add_rpow_rpow (norm_nonneg _) (besovDerivNorm_nonneg _ _) hq

/-- Equality characterization for `besovNormTwo q f = besovNormOne q f` (`1 < q`): equality holds
if and only if `f 0 = 0` or `besovDerivNorm q f = 0`. -/
theorem besovNormTwo_eq_besovNormOne_iff {q : ℝ} (hq : 1 < q) (f : ℂ → ℂ) :
    besovNormTwo q f = besovNormOne q f ↔
      f 0 = 0 ∨ besovDerivNorm q f = 0 := by
  rw [besovNormTwo_def, besovNormOne_def,
    rpow_add_rpow_rpow_eq_add_iff (norm_nonneg _) (besovDerivNorm_nonneg _ _) hq, norm_eq_zero]

/-- Equality characterization for `besovNormOne q f = 2 ^ ((q - 1) / q) * besovNormTwo q f`
(`1 < q`): equality holds if and only if `‖f 0‖ = besovDerivNorm q f`. -/
theorem besovNormOne_eq_rpow_mul_besovNormTwo_iff {q : ℝ} (hq : 1 < q) (f : ℂ → ℂ) :
    besovNormOne q f = 2 ^ ((q - 1) / q) * besovNormTwo q f ↔
      ‖f 0‖ = besovDerivNorm q f :=
  add_eq_rpow_mul_add_rpow_rpow_iff (norm_nonneg _) (besovDerivNorm_nonneg _ _) hq

private lemma one_sub_sq_mul_norm_deriv_le_of_inBesovQ {q : ℝ} (hq : 1 < q) {f : ℂ → ℂ}
    (hf : InBesovQ q f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ besovDerivNorm q f := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hpt := bergman_pointwise_bound hq0 hα hz (besovDerivBergman hf)
  have hexp : (q - 2 + 2) / q = 1 := by field_simp [hq0.ne']; ring
  rw [besovDerivBergman_apply_of_mem hf hz, ← besovDerivNorm_of_inBesovQ hf, hexp,
    Real.rpow_one, le_div_iff₀ h1z, mul_comm] at hpt
  exact hpt

/-- Every function in $B^q(\mathbb{D})$ ($q > 1$) satisfies a uniform Bloch bound on
`Metric.ball (0 : ℂ) 1`. -/
theorem satisfiesBlochBound_of_inBesovQ {q : ℝ} (hq : 1 < q) {f : ℂ → ℂ} (hf : InBesovQ q f) :
    Complex.SatisfiesBlochBound f :=
  ⟨besovDerivNorm q f, fun _ hz ↦ one_sub_sq_mul_norm_deriv_le_of_inBesovQ hq hf hz⟩

/-- Canonical embedding of a function `f ∈ B^q` ($q > 1$) into `Complex.DiskBlochSpace`. -/
def toBlochOfInBesovQ (q : ℝ) (hq : 1 < q) (f : ℂ → ℂ) (hf : InBesovQ q f) :
    Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn f hf.2.1 (satisfiesBlochBound_of_inBesovQ hq hf)

/-- Definitional expansion of `toBlochOfInBesovQ`. -/
theorem toBlochOfInBesovQ_def (q : ℝ) (hq : 1 < q) (f : ℂ → ℂ) (hf : InBesovQ q f) :
    toBlochOfInBesovQ q hq f hf =
      Complex.DiskBlochSpace.mkOfDifferentiableOn f ((inBesovQ_iff q f).mp hf).2.1
        (satisfiesBlochBound_of_inBesovQ hq hf) := by
  rw [toBlochOfInBesovQ]

/-- Evaluation of `toBlochOfInBesovQ q hq f hf` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem toBlochOfInBesovQ_apply_of_mem (q : ℝ) (hq : 1 < q) (f : ℂ → ℂ) (hf : InBesovQ q f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    toBlochOfInBesovQ q hq f hf z = f z :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem f hf.2.1
    (satisfiesBlochBound_of_inBesovQ hq hf) hz

/-- Derivative of `toBlochOfInBesovQ q hq f hf` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem deriv_toBlochOfInBesovQ_of_mem (q : ℝ) (hq : 1 < q) (f : ℂ → ℂ) (hf : InBesovQ q f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (toBlochOfInBesovQ q hq f hf) z = deriv f z :=
  Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem f hf.2.1
    (satisfiesBlochBound_of_inBesovQ hq hf) hz

/-- The Bloch seminorm of `toBlochOfInBesovQ q hq f hf` is bounded by `besovDerivNorm q f`. -/
theorem seminorm_toBlochOfInBesovQ_le {q : ℝ} (hq : 1 < q) {f : ℂ → ℂ} (hf : InBesovQ q f) :
    (toBlochOfInBesovQ q hq f hf).seminorm ≤ besovDerivNorm q f := by
  rw [(toBlochOfInBesovQ q hq f hf).seminorm_le_iff]
  intro z hz
  rw [deriv_toBlochOfInBesovQ_of_mem q hq f hf hz]
  exact one_sub_sq_mul_norm_deriv_le_of_inBesovQ hq hf hz

private def normalizedBergmanToDiskWeightedBergman {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (g : Complex.NormalizedWeightedBergmanSpace p α) :
    Complex.DiskWeightedBergmanSpace p α :=
  Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn p α g g.differentiableOn <| by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
    have hα : -1 < α := Fact.out
    have hint_w : Integrable (fun z ↦ ‖g z‖ ^ p) (Complex.weightedDiskAreaMeasure α) :=
      (integrable_normalizedWeightedDiskAreaMeasure_iff hα).mp
        (integrable_norm_rpow_of_normalizedBergman hp0 g)
    have hmeas := Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
      (α := α) g.differentiableOn.continuousOn
    exact (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).mp
      (hint_w.congr (Eventually.of_forall fun z ↦ by rw [ENNReal.toReal_ofReal hp0.le]))

/-- Little Bloch vanishing $B^q(\mathbb{D}) \subset \mathscr{B}_0(\mathbb{D})$ ($q > 1$):
`(1 - ‖z‖ ^ 2) * ‖deriv f z‖ → 0` as `‖z‖ → 1⁻`. -/
theorem tendsto_one_sub_sq_mul_norm_deriv_of_inBesovQ {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f) :
    ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1,
      ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → (1 - ‖z‖ ^ 2) * ‖deriv f z‖ < ε := by
  intro ε hε
  let _ : Fact (1 ≤ q) := ⟨hq.le⟩
  let _ : Fact (-1 < q - 2) := ⟨by linarith⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  have hα1 : 0 < (q - 2) + 1 := by linarith
  let G : Complex.DiskWeightedBergmanSpace q (q - 2) :=
    normalizedBergmanToDiskWeightedBergman (besovDerivBergman hf)
  have hG_apply : ∀ z ∈ ball (0 : ℂ) 1, G z = deriv f z := fun z hz ↦ by
    dsimp only [G, normalizedBergmanToDiskWeightedBergman]
    rw [Complex.DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
      besovDerivBergman_apply_of_mem hf hz]
  let cα : ℝ := ((q - 2) + 1) ^ (1 / q)
  have hcα_pos : 0 < cα := Real.rpow_pos_of_pos hα1 _
  obtain ⟨P, hP_ball, hP_span⟩ := Metric.dense_iff.mp
    (Complex.DiskWeightedBergmanSpace.dense_span_monomial (p := q) (α := q - 2))
    G ((ε / 2) / cα) (div_pos (half_pos hε) hcα_pos)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hP_ball
  obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_span
  have hP_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖P z‖ ≤ M := by
    refine ⟨∑ n ∈ c.support, ‖c n‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z hz ↦ ?_⟩
    rw [← hc_eq, Finsupp.sum]
    have heval : ∀ t : Finset ℕ,
        (∑ n ∈ t, c n • Complex.DiskWeightedBergmanSpace.monomial q (q - 2) n) z =
          ∑ n ∈ t, c n * z ^ n := by
      intro t
      classical
      induction t using Finset.induction with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.sum_insert hat, Finset.sum_insert hat,
          Complex.DiskWeightedBergmanSpace.add_apply,
          Complex.DiskWeightedBergmanSpace.smul_apply,
          Complex.DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz, ih]
    rw [heval]
    refine (norm_sum_le c.support _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
  obtain ⟨M, hM0, hP_le⟩ := hP_bdd
  let r : ℝ := max (1 / 2) (1 - (ε / 2) / (2 * (M + 1)))
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (sub_lt_self 1 (div_pos (half_pos hε) (by linarith)))
  refine ⟨r, ⟨hr0, hr1⟩, fun z hz hzr ↦ ?_⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  let GP : Complex.DiskWeightedBergmanSpace q (q - 2) := G - P
  have hGP_apply : ∀ w ∈ ball (0 : ℂ) 1, GP w = deriv f w - P w := fun w hw ↦ by
    dsimp only [GP]
    rw [Complex.DiskWeightedBergmanSpace.sub_apply, hG_apply w hw]
  have hGP_lint : ∫⁻ w in ball (0 : ℂ) 1, Complex.guardedEnormRpow q (GP w)
      ∂Complex.normalizedWeightedDiskAreaMeasure (q - 2) < ⊤ :=
    lintegral_guardedEnormRpow_lt_top_of_integrable hq0
      ((integrable_normalizedWeightedDiskAreaMeasure_iff hα).mpr GP.integrable_norm_rpow)
  let GP_n : Complex.NormalizedWeightedBergmanSpace q (q - 2) :=
    Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn q (q - 2) GP
      GP.differentiableOn hGP_lint
  have hGP_n_apply : ∀ w ∈ ball (0 : ℂ) 1, GP_n w = GP w := fun w hw ↦
    Complex.NormalizedWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem q (q - 2) GP
      GP.differentiableOn hGP_lint hw
  have hberg_eq : ‖GP_n‖ = cα * ‖GP‖ :=
    norm_normalizedBergman_eq_mul_diskWeightedBergmanNorm GP_n GP hGP_n_apply
  have hterm1 : (1 - ‖z‖ ^ 2) * ‖deriv f z - P z‖ < ε / 2 := by
    have hpt := bergman_pointwise_bound hq0 hα hz GP_n
    have hexp : (q - 2 + 2) / q = 1 := by field_simp [hq0.ne']; ring
    rw [hGP_n_apply z hz, hGP_apply z hz, hexp, Real.rpow_one, le_div_iff₀ h1z, mul_comm] at hpt
    calc (1 - ‖z‖ ^ 2) * ‖deriv f z - P z‖
        ≤ ‖GP_n‖ := hpt
      _ = cα * ‖GP‖ := hberg_eq
      _ < cα * ((ε / 2) / cα) := mul_lt_mul_of_pos_left hP_ball hcα_pos
      _ = ε / 2 := mul_div_cancel₀ _ hcα_pos.ne'
  have hterm2 : (1 - ‖z‖ ^ 2) * ‖P z‖ ≤ ε / 2 := by
    have h1r : 1 - r ≤ (ε / 2) / (2 * (M + 1)) := by
      have hle := le_max_right (1 / 2 : ℝ) (1 - (ε / 2) / (2 * (M + 1)))
      dsimp only [r] at hzr ⊢; linarith
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - r) := by
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    calc (1 - ‖z‖ ^ 2) * ‖P z‖ ≤ (2 * (1 - r)) * (M + 1) :=
          mul_le_mul h1z_le ((hP_le z hz).trans (by linarith)) (norm_nonneg _) (by linarith)
      _ ≤ (2 * ((ε / 2) / (2 * (M + 1)))) * (M + 1) := by gcongr
      _ = ε / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
  have htri : ‖deriv f z‖ ≤ ‖deriv f z - P z‖ + ‖P z‖ := by
    simpa using norm_add_le (deriv f z - P z) (P z)
  nlinarith [mul_le_mul_of_nonneg_left htri h1z.le]

/-- Every `f ∈ B^q` ($q > 1$) attains its Bloch seminorm at some interior point
`ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_max_one_sub_sq_mul_norm_deriv_of_inBesovQ {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f) :
    ∃ ζ ∈ ball (0 : ℂ) 1,
      (1 - ‖ζ‖ ^ 2) * ‖deriv f ζ‖ = (toBlochOfInBesovQ q hq f hf).seminorm := by
  let B := toBlochOfInBesovQ q hq f hf
  rcases B.seminorm_nonneg.eq_or_lt with h0 | hpos
  · refine ⟨0, mem_ball_self one_pos, le_antisymm ?_ ?_⟩
    · have hle := B.one_sub_sq_mul_norm_deriv_le_seminorm (mem_ball_self one_pos)
      rwa [deriv_toBlochOfInBesovQ_of_mem q hq f hf (mem_ball_self one_pos)] at hle
    · rw [← h0]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  · obtain ⟨r, ⟨hr0, hr1⟩, hr_small⟩ :=
      tendsto_one_sub_sq_mul_norm_deriv_of_inBesovQ hq hf (B.seminorm / 2) (half_pos hpos)
    have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv f z‖) (closedBall (0 : ℂ) r) :=
      ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.mul
        ((hf.2.1.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.mono
          (closedBall_subset_ball hr1)))
    obtain ⟨ζ, hζ_cl, hζ_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨0, mem_closedBall_self hr0.le⟩ hcont
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hζ_cl
    refine ⟨ζ, hζ_ball, le_antisymm ?_ ?_⟩
    · have hle := B.one_sub_sq_mul_norm_deriv_le_seminorm hζ_ball
      rwa [deriv_toBlochOfInBesovQ_of_mem q hq f hf hζ_ball] at hle
    · have hall : ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) * ‖deriv B z‖ ≤
            max ((1 - ‖ζ‖ ^ 2) * ‖deriv f ζ‖) (B.seminorm / 2) := by
        intro z hz
        rw [deriv_toBlochOfInBesovQ_of_mem q hq f hf hz]
        by_cases hzr : ‖z‖ ≤ r
        · exact (hζ_max (mem_closedBall_zero_iff.mpr hzr)).trans (le_max_left _ _)
        · push Not at hzr
          exact (hr_small z hz hzr.le).le.trans (le_max_right _ _)
      have hsup : B.seminorm ≤ max ((1 - ‖ζ‖ ^ 2) * ‖deriv f ζ‖) (B.seminorm / 2) :=
        (B.seminorm_le_iff).mpr hall
      rcases le_max_iff.mp hsup with hle | hbad
      · exact hle
      · linarith

end BesovQ

/-! ### 2. Analytic Besov Space $B^1(\mathbb{D})$ -/

section BesovOne

/-- Atomic Möbius series representation $f(z) = \sum_{k=0}^\infty b_k \varphi_{a_k}(z)$ on
`Metric.ball (0 : ℂ) 1` with $\{a_k\} \subset \mathbb{D}$ and $\{b_k\} \in \ell^1$. -/
def IsBesovOneAtomSeries (f : ℂ → ℂ) (a : ℕ → ℂ) (b : ℕ → ℂ) : Prop :=
  (∀ k, a k ∈ ball (0 : ℂ) 1) ∧
    Summable (fun k ↦ ‖b k‖) ∧
    ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ b k * Complex.diskMoebius (a k) z) (f z)

/-- Definitional characterization of `IsBesovOneAtomSeries`. -/
theorem isBesovOneAtomSeries_iff (f : ℂ → ℂ) (a : ℕ → ℂ) (b : ℕ → ℂ) :
    IsBesovOneAtomSeries f a b ↔
      (∀ k, a k ∈ ball (0 : ℂ) 1) ∧
        Summable (fun k ↦ ‖b k‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k ↦ b k * Complex.diskMoebius (a k) z) (f z) :=
  Iff.rfl

/-- Membership of `f : ℂ → ℂ` in the minimal Möbius-invariant Besov space $B^1(\mathbb{D})$. -/
def InBesovOne (f : ℂ → ℂ) : Prop :=
  ∃ a b, IsBesovOneAtomSeries f a b

/-- Definitional characterization of `InBesovOne`. -/
theorem inBesovOne_iff (f : ℂ → ℂ) :
    InBesovOne f ↔ ∃ a b, IsBesovOneAtomSeries f a b :=
  Iff.rfl

/-- The $B^1(\mathbb{D})$ norm
$\|f\|_{B^1} = \inf \{ \|\{b_k\}\|_{\ell^1} :
f(z) = \sum_{k=0}^\infty b_k \varphi_{a_k}(z) \}$. -/
def besovOneNorm (f : ℂ → ℂ) : ℝ :=
  sInf { S : ℝ | ∃ a b, IsBesovOneAtomSeries f a b ∧ S = ∑' k, ‖b k‖ }

/-- Definitional formula for `besovOneNorm`. -/
theorem besovOneNorm_def (f : ℂ → ℂ) :
    besovOneNorm f = sInf { S : ℝ | ∃ a b, IsBesovOneAtomSeries f a b ∧ S = ∑' k, ‖b k‖ } := by
  rw [besovOneNorm]

/-- Nonnegativity of `besovOneNorm`. -/
theorem besovOneNorm_nonneg (f : ℂ → ℂ) : 0 ≤ besovOneNorm f := by
  by_cases h : InBesovOne f
  · obtain ⟨a, b, hab⟩ := h
    exact le_csInf ⟨∑' k, ‖b k‖, a, b, hab, rfl⟩ fun _ ⟨_, _, _, hS⟩ ↦
      hS ▸ tsum_nonneg fun _ ↦ norm_nonneg _
  · have hemp : { S : ℝ | ∃ a b, IsBesovOneAtomSeries f a b ∧ S = ∑' k, ‖b k‖ } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, b, hab, _⟩ ↦ h ⟨a, b, hab⟩
    rw [besovOneNorm_def, hemp, Real.sInf_empty]

/-- Upper bound `besovOneNorm f ≤ ∑' k, ‖b k‖` for any valid atomic representation. -/
theorem besovOneNorm_le_tsum {f : ℂ → ℂ} {a b : ℕ → ℂ} (h : IsBesovOneAtomSeries f a b) :
    besovOneNorm f ≤ ∑' k, ‖b k‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hS⟩ ↦ hS ▸ tsum_nonneg fun _ ↦ norm_nonneg _⟩ ⟨a, b, h, rfl⟩

/-- Every function in $B^1(\mathbb{D})$ is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_of_inBesovOne {f : ℂ → ℂ} (hf : InBesovOne f) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := by
  obtain ⟨a, b, ha, hb, hsum⟩ := hf
  have hterm_diff : ∀ k : ℕ,
      DifferentiableOn ℂ (fun z ↦ b k * Complex.diskMoebius (a k) z) (ball (0 : ℂ) 1) :=
    fun k ↦ (differentiableOn_const (b k)).mul (Complex.differentiableOn_diskMoebius (ha k))
  have hunif : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, b k * Complex.diskMoebius (a k) z)
      (fun z ↦ ∑' k, b k * Complex.diskMoebius (a k) z) atTop (ball (0 : ℂ) 1) :=
    tendstoUniformlyOn_tsum_nat hb fun k z hz ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebius (ha k) hz)).le
  have hdiff_tsum := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun k _ ↦ hterm_diff k) isOpen_ball
  exact hdiff_tsum.congr fun z hz ↦ (hsum z hz).tsum_eq.symm

/-- Sharp sup-norm domination $\|f\|_\infty \le \|f\|_{B^1}$ for $f \in B^1(\mathbb{D})$. -/
theorem norm_apply_le_besovOneNorm {f : ℂ → ℂ} (hf : InBesovOne f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ besovOneNorm f := by
  obtain ⟨a₀, b₀, hab₀⟩ := hf
  refine le_csInf ⟨∑' k, ‖b₀ k‖, a₀, b₀, hab₀, rfl⟩ ?_
  rintro S ⟨a, b, ⟨ha, hb, hsum⟩, rfl⟩
  have hsumm_term : Summable (fun k ↦ ‖b k * Complex.diskMoebius (a k) z‖) :=
    hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebius (ha k) hz)).le
  rw [← (hsum z hz).tsum_eq]
  exact (norm_tsum_le_tsum_norm hsumm_term).trans (hsumm_term.tsum_le_tsum (fun k ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (mem_ball_zero_iff.mp (Complex.mapsTo_ball_diskMoebius (ha k) hz)).le) hb)

/-- Every disc automorphism $\varphi_a$ ($a \in \mathbb{D}$) belongs to $B^1(\mathbb{D})$. -/
theorem inBesovOne_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    InBesovOne (Complex.diskMoebius a) := by
  refine ⟨fun _ ↦ a, fun k ↦ if k = 0 then 1 else 0, fun _ ↦ ha, ?_, fun z _ ↦ ?_⟩
  · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h0 ↦ hk (Finset.mem_singleton.mpr h0)
    simp [hk0]
  · have hfn : (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * Complex.diskMoebius a z) =
        fun k : ℕ ↦ if k = 0 then Complex.diskMoebius a z else 0 := by
      ext k; split_ifs <;> simp
    rw [hfn]
    exact hasSum_ite_eq 0 (Complex.diskMoebius a z)

/-- Every disc automorphism $\varphi_a$ ($a \in \mathbb{D}$) has unit $B^1$-norm:
`besovOneNorm (Complex.diskMoebius a) = 1`. -/
theorem besovOneNorm_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    besovOneNorm (Complex.diskMoebius a) = 1 := by
  have hub : besovOneNorm (Complex.diskMoebius a) ≤ 1 := by
    have hseries : IsBesovOneAtomSeries (Complex.diskMoebius a) (fun _ ↦ a)
        (fun k ↦ if k = 0 then 1 else 0) :=
      ⟨fun _ ↦ ha, summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ by
        have hk0 : k ≠ 0 := fun h0 ↦ hk (Finset.mem_singleton.mpr h0)
        simp [hk0], fun z _ ↦ by
        have hfn : (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * Complex.diskMoebius a z) =
            fun k : ℕ ↦ if k = 0 then Complex.diskMoebius a z else 0 := by
          ext k; split_ifs <;> simp
        rw [hfn]
        exact hasSum_ite_eq 0 (Complex.diskMoebius a z)⟩
    calc besovOneNorm (Complex.diskMoebius a)
        ≤ ∑' k : ℕ, ‖if k = 0 then (1 : ℂ) else 0‖ := besovOneNorm_le_tsum hseries
      _ = ∑' k : ℕ, if k = 0 then (1 : ℝ) else 0 := by
          congr 1; ext k; split_ifs <;> simp
      _ = 1 := tsum_ite_eq (0 : ℕ) (fun _ : ℕ ↦ (1 : ℝ))
  have hlb : 1 ≤ besovOneNorm (Complex.diskMoebius a) := by
    let u : ℂ := if a = 0 then 1 else -a / ((‖a‖ : ℝ) : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; split_ifs with ha0
      · simp
      · rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg a),
          div_self (norm_ne_zero_iff.mpr ha0)]
    have hu_conj : star a * u = -((‖a‖ : ℝ) : ℂ) := by
      dsimp only [u]; split_ifs with ha0
      · simp [ha0]
      · have hnr : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
        have hconj : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        calc star a * (-a / ((‖a‖ : ℝ) : ℂ))
            = -(star a * a) / ((‖a‖ : ℝ) : ℂ) := by ring
          _ = -((‖a‖ ^ 2 : ℝ) : ℂ) / ((‖a‖ : ℝ) : ℂ) := by rw [hconj]
          _ = -((‖a‖ : ℝ) : ℂ) := by push_cast; field_simp [hnr]
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      dsimp only [r]; have hn : (0 : ℝ) < n + 2 := by positivity
      rw [sub_pos, div_lt_one hn]; linarith
    have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
      dsimp only [r]; have hn : (0 : ℝ) < n + 2 := by positivity
      linarith [div_pos one_pos hn]
    have hseq_le :
        ∀ n : ℕ, (‖a‖ + r n) / (1 + ‖a‖ * r n) ≤ besovOneNorm (Complex.diskMoebius a) := by
      intro n
      have hzn_mem : ((r n : ℝ) : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, hu_norm, mul_one]
        exact hr_lt n
      have hnum_norm : ‖a - ((r n : ℝ) : ℂ) * u‖ = ‖a‖ + r n := by
        dsimp only [u]; split_ifs with ha0
        · simp [ha0, abs_of_pos (hr_pos n)]
        · have hnr : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
          have heq : a - ((r n : ℝ) : ℂ) * (-a / ((‖a‖ : ℝ) : ℂ)) =
              (a / ((‖a‖ : ℝ) : ℂ)) * (((‖a‖ + r n : ℝ) : ℂ)) := by
            push_cast; field_simp [hnr]; ring
          rw [heq, norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg a),
            div_self (norm_ne_zero_iff.mpr ha0), one_mul,
            Complex.norm_of_nonneg (add_nonneg (norm_nonneg a) (hr_pos n).le)]
      have hden_norm : ‖1 - star a * (((r n : ℝ) : ℂ) * u)‖ = 1 + ‖a‖ * r n := by
        have heq : 1 - star a * (((r n : ℝ) : ℂ) * u) = ((1 + ‖a‖ * r n : ℝ) : ℂ) := by
          calc 1 - star a * (((r n : ℝ) : ℂ) * u)
              = 1 - ((r n : ℝ) : ℂ) * (star a * u) := by ring
            _ = 1 - ((r n : ℝ) : ℂ) * (-((‖a‖ : ℝ) : ℂ)) := by rw [hu_conj]
            _ = ((1 + ‖a‖ * r n : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.norm_of_nonneg
          (add_nonneg zero_le_one (mul_nonneg (norm_nonneg a) (hr_pos n).le))]
      have hev := norm_apply_le_besovOneNorm (inBesovOne_diskMoebius ha) hzn_mem
      rw [Complex.diskMoebius_def, norm_div, hnum_norm, hden_norm] at hev
      exact hev
    have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa [r] using tendsto_const_nhds.sub h0
    have hlim : Tendsto (fun n : ℕ ↦ (‖a‖ + r n) / (1 + ‖a‖ * r n)) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (‖a‖ + r n) / (1 + ‖a‖ * r n)) atTop
          (𝓝 ((‖a‖ + 1) / (1 + ‖a‖ * 1))) :=
        (tendsto_const_nhds.add hr_lim).div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul hr_lim)) (by linarith [norm_nonneg a])
      rwa [mul_one, add_comm 1 ‖a‖, div_self (by linarith [norm_nonneg a])] at h1
    exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hseq_le
  exact le_antisymm hub hlb

/-- Positive homogeneity of `besovOneNorm` under complex scalar multiplication:
`besovOneNorm (fun z ↦ c * f z) = ‖c‖ * besovOneNorm f`. -/
theorem besovOneNorm_const_mul (c : ℂ) (f : ℂ → ℂ) :
    besovOneNorm (fun z ↦ c * f z) = ‖c‖ * besovOneNorm f := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, norm_zero]
    refine le_antisymm ?_ (besovOneNorm_nonneg _)
    have h0 : IsBesovOneAtomSeries (fun _ : ℂ ↦ (0 : ℂ)) (fun _ ↦ 0) (fun _ ↦ 0) :=
      ⟨fun _ ↦ mem_ball_self one_pos, by simp, fun _ _ ↦ by simp⟩
    exact (besovOneNorm_le_tsum h0).trans_eq (by simp)
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hiff : ∀ a b : ℕ → ℂ,
        IsBesovOneAtomSeries (fun z ↦ c * f z) a b ↔
          IsBesovOneAtomSeries f a (fun k ↦ c⁻¹ * b k) := by
      intro a b
      refine ⟨fun ⟨ha, hb, hsum⟩ ↦ ⟨ha, ?_, fun z hz ↦ ?_⟩,
        fun ⟨ha, hb, hsum⟩ ↦ ⟨ha, ?_, fun z hz ↦ ?_⟩⟩
      · simpa only [norm_mul] using hb.mul_left ‖c⁻¹‖
      · simpa [mul_assoc, inv_mul_cancel_left₀ hc] using (hsum z hz).mul_left c⁻¹
      · have hnorm : (fun k ↦ ‖b k‖) = fun k ↦ ‖c‖ * ‖c⁻¹ * b k‖ := by
          ext k; rw [norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        rw [hnorm]; exact hb.mul_left ‖c‖
      · simpa [mul_assoc, mul_inv_cancel_left₀ hc] using (hsum z hz).mul_left c
    by_cases hf : InBesovOne f
    · obtain ⟨a₀, b₀, hab₀⟩ := hf
      have hne_f : { S : ℝ | ∃ a b, IsBesovOneAtomSeries f a b ∧ S = ∑' k, ‖b k‖ }.Nonempty :=
        ⟨∑' k, ‖b₀ k‖, a₀, b₀, hab₀, rfl⟩
      have hcf : InBesovOne (fun z ↦ c * f z) :=
        ⟨a₀, fun k ↦ c * b₀ k, (hiff a₀ (fun k ↦ c * b₀ k)).mpr (by
          simpa [inv_mul_cancel_left₀ hc] using hab₀)⟩
      obtain ⟨a₁, b₁, hab₁⟩ := hcf
      have hne_cf :
          { S : ℝ | ∃ a b, IsBesovOneAtomSeries (fun z ↦ c * f z) a b ∧
            S = ∑' k, ‖b k‖ }.Nonempty :=
        ⟨∑' k, ‖b₁ k‖, a₁, b₁, hab₁, rfl⟩
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hc_pos]
        refine le_csInf hne_f ?_
        rintro S ⟨a, b, hab, rfl⟩
        rw [div_le_iff₀' hc_pos]
        have hab' : IsBesovOneAtomSeries (fun z ↦ c * f z) a (fun k ↦ c * b k) :=
          (hiff a (fun k ↦ c * b k)).mpr (by simpa [inv_mul_cancel_left₀ hc] using hab)
        exact (besovOneNorm_le_tsum hab').trans_eq (by
          simp_rw [norm_mul]; exact tsum_mul_left)
      · refine le_csInf hne_cf ?_
        rintro S ⟨a, b, hab, rfl⟩
        have hab' := (hiff a b).mp hab
        have htsum : ∑' k, ‖b k‖ = ‖c‖ * ∑' k, ‖c⁻¹ * b k‖ := by
          rw [← tsum_mul_left]
          congr 1; ext k
          rw [norm_mul, norm_inv, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        rw [htsum]
        exact mul_le_mul_of_nonneg_left (besovOneNorm_le_tsum hab') hc_pos.le
    · have hemp_f : { S : ℝ | ∃ a b, IsBesovOneAtomSeries f a b ∧ S = ∑' k, ‖b k‖ } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, b, hab, _⟩ ↦ hf ⟨a, b, hab⟩
      have hemp_cf :
          { S : ℝ | ∃ a b, IsBesovOneAtomSeries (fun z ↦ c * f z) a b ∧ S = ∑' k, ‖b k‖ } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨a, b, hab, _⟩ ↦
          hf ⟨a, fun k ↦ c⁻¹ * b k, (hiff a b).mp hab⟩
      simp [besovOneNorm_def, hemp_f, hemp_cf]

/-- Non-degeneracy of `besovOneNorm` on $B^1(\mathbb{D})$: for `hf : InBesovOne f`,
`besovOneNorm f = 0` holds if and only if `f` vanishes identically on `Metric.ball (0 : ℂ) 1`. -/
theorem besovOneNorm_eq_zero_iff {f : ℂ → ℂ} (hf : InBesovOne f) :
    besovOneNorm f = 0 ↔ ∀ z ∈ ball (0 : ℂ) 1, f z = 0 := by
  refine ⟨fun h0 z hz ↦ norm_eq_zero.mp (le_antisymm
    ((norm_apply_le_besovOneNorm hf hz).trans_eq h0) (norm_nonneg _)), fun h0 ↦ ?_⟩
  refine le_antisymm ?_ (besovOneNorm_nonneg f)
  have hser : IsBesovOneAtomSeries f (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun _ ↦ mem_ball_self one_pos, by simp, fun z hz ↦ by rw [h0 z hz]; simp⟩
  exact (besovOneNorm_le_tsum hser).trans_eq (by simp)

end BesovOne

/-!
### 3. Schwarz–Pick Bloch Bound (Remark 2.2(2)) and Inclusion $B^1 \hookrightarrow \mathscr{B}$
-/

section BoundedBloch

private lemma one_sub_sq_mul_norm_deriv_le_of_forall_norm_le {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpos : 0 < M + ε := by linarith
  let gε : ℂ → ℂ := fun w ↦ g w / ((M + ε : ℝ) : ℂ)
  have hgε_diff : DifferentiableOn ℂ gε (ball (0 : ℂ) 1) :=
    hg_diff.div_const ((M + ε : ℝ) : ℂ)
  have hgε_maps : MapsTo gε (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hpos.le, div_lt_one hpos]
    linarith [h w hw]
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hgε_diff hgε_maps hz
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h1g : 0 < 1 - ‖gε z‖ ^ 2 := by
    nlinarith [norm_nonneg (gε z), mem_ball_zero_iff.mp (hgε_maps hz)]
  rw [div_le_div_iff₀ h1g h1z, one_mul] at hsp
  have h1 : (1 - ‖z‖ ^ 2) * ‖deriv gε z‖ ≤ 1 := by nlinarith [norm_nonneg (gε z)]
  rw [show deriv gε z = deriv g z / ((M + ε : ℝ) : ℂ) by simp [gε, div_eq_mul_inv],
    norm_div, Complex.norm_of_nonneg hpos.le, mul_div_assoc', div_le_one hpos] at h1
  exact h1

/-- Infinitesimal Schwarz–Pick bound for bounded holomorphic functions on `Metric.ball (0 : ℂ) 1`:
if `g` is holomorphic on `ball 0 1` and `‖g z‖ ≤ M` (`0 ≤ M`), then
`(1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ M` for all `z ∈ ball 0 1`. -/
theorem satisfiesBlochBound_of_forall_norm_le {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    Complex.SatisfiesBlochBound g :=
  ⟨M, fun _ hz ↦ one_sub_sq_mul_norm_deriv_le_of_forall_norm_le hg_diff hM h hz⟩

/-- Classical Bloch–$H^\infty$ norm bound (`Remark 2.2(2)`): if `g` is holomorphic on
`Metric.ball (0 : ℂ) 1` and bounded by `M ≥ 0`, then its Bloch norm satisfies
`‖g‖_{\mathscr{B}} ≤ 2 M`. -/
theorem norm_bloch_le_two_mul_supNorm {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M) :
    ‖Complex.DiskBlochSpace.mkOfDifferentiableOn g hg_diff
      (satisfiesBlochBound_of_forall_norm_le hg_diff hM h)‖ ≤ 2 * M := by
  let B := Complex.DiskBlochSpace.mkOfDifferentiableOn g hg_diff
    (satisfiesBlochBound_of_forall_norm_le hg_diff hM h)
  have h0 : ‖B 0‖ ≤ M := by
    rw [Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos)]
    exact h 0 (mem_ball_self one_pos)
  have hsem : B.seminorm ≤ M := (B.seminorm_le_iff).mpr fun z hz ↦ by
    rw [Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz]
    exact one_sub_sq_mul_norm_deriv_le_of_forall_norm_le hg_diff hM h hz
  rw [B.norm_eq_norm_zero_add_seminorm]
  linarith

/-- Every function in $B^1(\mathbb{D})$ satisfies a uniform Bloch bound on
`Metric.ball (0 : ℂ) 1`. -/
theorem satisfiesBlochBound_of_inBesovOne {f : ℂ → ℂ} (hf : InBesovOne f) :
    Complex.SatisfiesBlochBound f :=
  satisfiesBlochBound_of_forall_norm_le (differentiableOn_of_inBesovOne hf)
    (besovOneNorm_nonneg f) fun _ hz ↦ norm_apply_le_besovOneNorm hf hz

/-- Canonical embedding of `f ∈ B^1` into `Complex.DiskBlochSpace`. -/
def toBlochOfInBesovOne (f : ℂ → ℂ) (hf : InBesovOne f) : Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn f (differentiableOn_of_inBesovOne hf)
    (satisfiesBlochBound_of_inBesovOne hf)

/-- Definitional expansion of `toBlochOfInBesovOne`. -/
theorem toBlochOfInBesovOne_def (f : ℂ → ℂ) (hf : InBesovOne f) :
    toBlochOfInBesovOne f hf =
      Complex.DiskBlochSpace.mkOfDifferentiableOn f (differentiableOn_of_inBesovOne hf)
        (satisfiesBlochBound_of_inBesovOne hf) := by
  rw [toBlochOfInBesovOne]

/-- Evaluation of `toBlochOfInBesovOne f hf` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem toBlochOfInBesovOne_apply_of_mem (f : ℂ → ℂ) (hf : InBesovOne f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    toBlochOfInBesovOne f hf z = f z :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem f (differentiableOn_of_inBesovOne hf)
    (satisfiesBlochBound_of_inBesovOne hf) hz

/-- Derivative of `toBlochOfInBesovOne f hf` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem deriv_toBlochOfInBesovOne_of_mem (f : ℂ → ℂ) (hf : InBesovOne f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (toBlochOfInBesovOne f hf) z = deriv f z :=
  Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem f (differentiableOn_of_inBesovOne hf)
    (satisfiesBlochBound_of_inBesovOne hf) hz

end BoundedBloch

/-!
### 4. Extremal Forms, Sharp Inclusion Norms, and Rigidity (Proposition 2.1 & Remark 2.2)
-/

section PropositionAndRemark

/-- Linear extremal function $f_0(z) = \alpha_0 z + \beta_0$ for the inclusion
$B^q(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$ ($q > 1$). -/
def extremalLinear (α₀ β₀ z : ℂ) : ℂ :=
  α₀ * z + β₀

/-- Definitional formula for `extremalLinear`. -/
theorem extremalLinear_def (α₀ β₀ z : ℂ) :
    extremalLinear α₀ β₀ z = α₀ * z + β₀ := by
  rw [extremalLinear]

/-- Evaluation of `extremalLinear`. -/
@[simp]
theorem extremalLinear_apply (α₀ β₀ z : ℂ) :
    extremalLinear α₀ β₀ z = α₀ * z + β₀ := by
  rw [extremalLinear]

/-- Möbius extremal function
$f_\zeta(z) = \gamma \frac{1 - |\zeta|^2}{\overline{\zeta}} (1 - \overline{\zeta} z)^{-1}
+ \delta$ ($0 < |\zeta| < 1$) for $B^q(\mathbb{D}) \hookrightarrow \mathscr{B}(\mathbb{D})$
($q > 1$). -/
def extremalMobius (ζ γ δ z : ℂ) : ℂ :=
  γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ) * (1 - star ζ * z)⁻¹ + δ

/-- Definitional formula for `extremalMobius`. -/
theorem extremalMobius_def (ζ γ δ z : ℂ) :
    extremalMobius ζ γ δ z =
      γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ) * (1 - star ζ * z)⁻¹ + δ := by
  rw [extremalMobius]

/-- Evaluation of `extremalMobius`. -/
@[simp]
theorem extremalMobius_apply (ζ γ δ z : ℂ) :
    extremalMobius ζ γ δ z =
      γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ) * (1 - star ζ * z)⁻¹ + δ := by
  rw [extremalMobius]

private lemma hasDerivAt_extremalLinear (α₀ β₀ z : ℂ) :
    HasDerivAt (extremalLinear α₀ β₀) α₀ z := by
  convert ((hasDerivAt_id z).const_mul α₀).add_const β₀ using 1
  · ext x; simp [extremalLinear]
  · ring

private lemma deriv_extremalLinear_eq (α₀ β₀ z : ℂ) :
    deriv (extremalLinear α₀ β₀) z = α₀ :=
  (hasDerivAt_extremalLinear α₀ β₀ z).deriv

private lemma hasDerivAt_extremalMobius {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0)
    (γ δ : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (extremalMobius ζ γ δ)
      (γ * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / (1 - star ζ * z) ^ 2) z := by
  have hden := Complex.one_sub_star_mul_ne_zero_of_mem_ball hζ hz
  have hstar_ne : star ζ ≠ 0 := star_ne_zero.mpr hζ0
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - star ζ * w) (-star ζ) z := by
    simpa using ((hasDerivAt_id z).const_mul (star ζ)).const_sub (1 : ℂ)
  have hd_inv := hd_sub.fun_inv hden
  have hd_full := (hd_inv.const_mul (γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ))).add_const δ
  convert hd_full using 1
  · ext x; simp only [extremalMobius]
  · field_simp [hstar_ne, hden]

private lemma deriv_extremalMobius_eq {q : ℝ} (hq : 1 < q) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hζ0 : ζ ≠ 0) (γ δ : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (extremalMobius ζ γ δ) z =
      (γ * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ)) *
        bergmanPointwiseKernel (zero_lt_one.trans hq) (by linarith : -1 < q - 2) hζ z := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  rw [(hasDerivAt_extremalMobius hζ hζ0 γ δ hz).deriv]
  have hexp : ((-(2 * ((q - 2) + 2) / q) : ℝ) : ℂ) = (-2 : ℤ) := by
    have hr : -(2 * ((q - 2) + 2) / q) = (-2 : ℝ) := by field_simp [hq0.ne']; ring
    rw [hr]; norm_cast
  rw [bergmanPointwiseKernel_apply_of_mem hq0 hα hζ hz, hexp, Complex.cpow_intCast, zpow_neg, sq,
    div_eq_mul_inv]
  rfl

/-- Every linear extremal function `extremalLinear α₀ β₀` belongs to $B^q(\mathbb{D})$
(`1 < q`). -/
theorem inBesovQ_extremalLinear {q : ℝ} (hq : 1 < q) (α₀ β₀ : ℂ) :
    InBesovQ q (extremalLinear α₀ β₀) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let _ : Fact (-1 < q - 2) := ⟨by linarith⟩
  refine ⟨hq, fun z _ ↦
    (hasDerivAt_extremalLinear α₀ β₀ z).differentiableAt.differentiableWithinAt, ?_⟩
  have hfn : deriv (extremalLinear α₀ β₀) = fun _ ↦ α₀ := funext (deriv_extremalLinear_eq α₀ β₀)
  rw [hfn]
  exact lintegral_guardedEnormRpow_lt_top_of_integrable hq0 (integrable_const _)

private lemma besovDerivNorm_extremalLinear {q : ℝ} (hq : 1 < q) (α₀ β₀ : ℂ) :
    besovDerivNorm q (extremalLinear α₀ β₀) = ‖α₀‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  have hin := inBesovQ_extremalLinear hq α₀ β₀
  rw [besovDerivNorm_of_inBesovQ hin]
  have heq : besovDerivBergman hin = normalizedBergmanConst hα α₀ :=
    Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
      rw [besovDerivBergman_apply_of_mem hin hz, deriv_extremalLinear_eq,
        normalizedBergmanConst_apply_of_mem hα α₀ hz]
  rw [heq, norm_normalizedBergmanConst hq0 hα α₀]

/-- Every Möbius extremal function `extremalMobius ζ γ δ` (`ζ ∈ ball 0 1`, `ζ ≠ 0`) belongs
to $B^q(\mathbb{D})$ (`1 < q`). -/
theorem inBesovQ_extremalMobius {q : ℝ} (hq : 1 < q)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (γ δ : ℂ) :
    InBesovQ q (extremalMobius ζ γ δ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  let c : ℂ := γ * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ)
  let g : Complex.NormalizedWeightedBergmanSpace q (q - 2) :=
    c • bergmanPointwiseKernel hq0 hα hζ
  refine ⟨hq, fun z hz ↦
      (hasDerivAt_extremalMobius hζ hζ0 γ δ hz).differentiableAt.differentiableWithinAt, ?_⟩
  have hcongr : ∫⁻ z in ball (0 : ℂ) 1,
        Complex.guardedEnormRpow q (deriv (extremalMobius ζ γ δ) z)
          ∂Complex.normalizedWeightedDiskAreaMeasure (q - 2) =
      ∫⁻ z in ball (0 : ℂ) 1, Complex.guardedEnormRpow q (g z)
        ∂Complex.normalizedWeightedDiskAreaMeasure (q - 2) := by
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [deriv_extremalMobius_eq hq hζ hζ0 γ δ hz,
      Complex.NormalizedWeightedBergmanSpace.smul_apply]
  rw [hcongr]
  exact (setLIntegral_le_lintegral _ _).trans_lt g.lintegral_lt_top

private lemma besovDerivNorm_extremalMobius {q : ℝ} (hq : 1 < q)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (γ δ : ℂ) :
    besovDerivNorm q (extremalMobius ζ γ δ) = ‖γ‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hin := inBesovQ_extremalMobius hq hζ hζ0 γ δ
  rw [besovDerivNorm_of_inBesovQ hin]
  let c : ℂ := γ * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ)
  have heq : besovDerivBergman hin = c • bergmanPointwiseKernel hq0 hα hζ :=
    Complex.NormalizedWeightedBergmanSpace.ext fun z hz ↦ by
      rw [besovDerivBergman_apply_of_mem hin hz, deriv_extremalMobius_eq hq hζ hζ0 γ δ hz,
        Complex.NormalizedWeightedBergmanSpace.smul_apply]
  rw [heq, Complex.NormalizedWeightedBergmanSpace.norm_smul,
    norm_bergmanPointwiseKernel hq0 hα hζ]
  have hexp : -(((q - 2) + 2) / q) = -1 := by field_simp [hq0.ne']; ring
  rw [hexp, Real.rpow_neg_one, norm_mul, Complex.norm_of_nonneg h1ζ.le, mul_assoc,
    mul_inv_cancel₀ h1ζ.ne', mul_one]

/-- **Proposition 2.1(1), first bound**: $\|f\|_{\mathscr{B}} \le \|f\|_{B^q, 1}$ for all
$f \in B^q(\mathbb{D})$ ($q > 1$). -/
theorem norm_toBlochOfInBesovQ_le_besovNormOne {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f) :
    ‖toBlochOfInBesovQ q hq f hf‖ ≤ besovNormOne q f := by
  let B := toBlochOfInBesovQ q hq f hf
  rw [B.norm_eq_norm_zero_add_seminorm,
    toBlochOfInBesovQ_apply_of_mem q hq f hf (mem_ball_self one_pos), besovNormOne_def]
  linarith [seminorm_toBlochOfInBesovQ_le hq hf]

/-- **Proposition 2.1(1), second bound**: $\|f\|_{\mathscr{B}} \le 2^{(q-1)/q} \|f\|_{B^q, 2}$
for all $f \in B^q(\mathbb{D})$ ($q > 1$). -/
theorem norm_toBlochOfInBesovQ_le_besovNormTwo {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f) :
    ‖toBlochOfInBesovQ q hq f hf‖ ≤ 2 ^ ((q - 1) / q) * besovNormTwo q f :=
  (norm_toBlochOfInBesovQ_le_besovNormOne hq hf).trans
    (besovNormOne_le_rpow_mul_besovNormTwo hq f)

private lemma eq_extremal_of_seminorm_eq_bergmanNorm {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f)
    (hsem : (toBlochOfInBesovQ q hq f hf).seminorm = besovDerivNorm q f) :
    (∃ α₀ β₀ : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = extremalLinear α₀ β₀ z) ∨
      (∃ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 ∧ ∃ γ δ : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
        f z = extremalMobius ζ γ δ z) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα : -1 < q - 2 := by linarith
  obtain ⟨ζ, hζ, hζ_max⟩ := exists_max_one_sub_sq_mul_norm_deriv_of_inBesovQ hq hf
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hpt_eq :
      ‖besovDerivBergman hf ζ‖ =
        ‖besovDerivBergman hf‖ / (1 - ‖ζ‖ ^ 2) ^ ((q - 2 + 2) / q) := by
    have hexp : (q - 2 + 2) / q = 1 := by field_simp [hq0.ne']; ring
    rw [besovDerivBergman_apply_of_mem hf hζ, ← besovDerivNorm_of_inBesovQ hf, hexp,
      Real.rpow_one, eq_div_iff h1ζ.ne', mul_comm]
    exact hζ_max.trans hsem
  obtain ⟨c, hc⟩ := (bergman_pointwise_eq_iff hq0 hα hζ (besovDerivBergman hf)).mp hpt_eq
  have hc_deriv : ∀ w ∈ ball (0 : ℂ) 1,
      deriv f w = c * bergmanPointwiseKernel hq0 hα hζ w := fun w hw ↦ by
    have hcongr := congrArg (fun g : Complex.NormalizedWeightedBergmanSpace q (q - 2) ↦ g w) hc
    rw [besovDerivBergman_apply_of_mem hf hw,
      Complex.NormalizedWeightedBergmanSpace.smul_apply] at hcongr
    exact hcongr
  by_cases hζ0 : ζ = 0
  · subst hζ0
    refine Or.inl ⟨c, f 0, fun z hz ↦ ?_⟩
    have hdiff : DifferentiableOn ℂ (fun w ↦ f w - extremalLinear c (f 0) w) (ball (0 : ℂ) 1) :=
      hf.2.1.sub fun w _ ↦
        (hasDerivAt_extremalLinear c (f 0) w).differentiableAt.differentiableWithinAt
    have hderiv0 : ∀ w ∈ ball (0 : ℂ) 1,
        deriv (fun u ↦ f u - extremalLinear c (f 0) u) w = 0 := by
      intro w hw
      rw [deriv_fun_sub (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hw))
        (hasDerivAt_extremalLinear c (f 0) w).differentiableAt, hc_deriv w hw,
        deriv_extremalLinear_eq, bergmanPointwiseKernel_apply_of_mem hq0 hα hζ hw]
      simp
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hdiff hderiv0 hz (mem_ball_self one_pos)
    simp only [extremalLinear, mul_zero, zero_add, sub_self, sub_eq_zero] at hconst
    exact hconst
  · let γ : ℂ := c / ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ)
    let δ : ℂ := f 0 - γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ)
    have h1ζ_c : ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ζ.ne'
    refine Or.inr ⟨ζ, hζ, hζ0, γ, δ, fun z hz ↦ ?_⟩
    have hdiff : DifferentiableOn ℂ (fun w ↦ f w - extremalMobius ζ γ δ w) (ball (0 : ℂ) 1) :=
      hf.2.1.sub fun w hw ↦
        (hasDerivAt_extremalMobius hζ hζ0 γ δ hw).differentiableAt.differentiableWithinAt
    have hderiv0 : ∀ w ∈ ball (0 : ℂ) 1, deriv (fun u ↦ f u - extremalMobius ζ γ δ u) w = 0 := by
      intro w hw
      rw [deriv_fun_sub (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hw))
        (hasDerivAt_extremalMobius hζ hζ0 γ δ hw).differentiableAt, hc_deriv w hw,
        deriv_extremalMobius_eq hq hζ hζ0 γ δ hw]
      have hγ_cancel : γ * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) = c := div_mul_cancel₀ c h1ζ_c
      rw [hγ_cancel, sub_self]
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hdiff hderiv0 hz (mem_ball_self one_pos)
    have hat0 : f 0 - extremalMobius ζ γ δ 0 = 0 := by
      simp [extremalMobius, δ]
    rw [hat0, sub_eq_zero] at hconst
    exact hconst

/-- **Proposition 2.1(1), extremal classification for $\|f\|_{B^q, 1}$**: if `1 < q` and
`‖toBlochOfInBesovQ q hq f hf‖ = besovNormOne q f`, then `f` agrees on `Metric.ball (0 : ℂ) 1`
with `extremalLinear α₀ β₀` or `extremalMobius ζ γ δ` (`ζ ≠ 0`). -/
theorem eq_extremal_of_norm_bloch_eq_besovNormOne {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f)
    (heq : ‖toBlochOfInBesovQ q hq f hf‖ = besovNormOne q f) :
    (∃ α₀ β₀ : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = extremalLinear α₀ β₀ z) ∨
      (∃ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 ∧ ∃ γ δ : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
        f z = extremalMobius ζ γ δ z) := by
  let B := toBlochOfInBesovQ q hq f hf
  rw [B.norm_eq_norm_zero_add_seminorm,
    toBlochOfInBesovQ_apply_of_mem q hq f hf (mem_ball_self one_pos), besovNormOne_def] at heq
  exact eq_extremal_of_seminorm_eq_bergmanNorm hq hf (add_left_cancel heq)

/-- **Proposition 2.1(1), extremal classification for $\|f\|_{B^q, 2}$**: if `1 < q` and
`‖toBlochOfInBesovQ q hq f hf‖ = 2 ^ ((q - 1) / q) * besovNormTwo q f`, then `f` agrees on
`Metric.ball (0 : ℂ) 1` with `extremalLinear α₀ β₀` or `extremalMobius ζ γ δ` (`ζ ≠ 0`). -/
theorem eq_extremal_of_norm_bloch_eq_besovNormTwo {q : ℝ} (hq : 1 < q)
    {f : ℂ → ℂ} (hf : InBesovQ q f)
    (heq : ‖toBlochOfInBesovQ q hq f hf‖ = 2 ^ ((q - 1) / q) * besovNormTwo q f) :
    (∃ α₀ β₀ : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = extremalLinear α₀ β₀ z) ∨
      (∃ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 ∧ ∃ γ δ : ℂ, ∀ z ∈ ball (0 : ℂ) 1,
        f z = extremalMobius ζ γ δ z) := by
  have heq1 : ‖toBlochOfInBesovQ q hq f hf‖ = besovNormOne q f :=
    le_antisymm (norm_toBlochOfInBesovQ_le_besovNormOne hq hf)
      (heq.symm ▸ besovNormOne_le_rpow_mul_besovNormTwo hq f)
  exact eq_extremal_of_norm_bloch_eq_besovNormOne hq hf heq1

/-- **Remark 2.2(1), first part (linear case)**: `‖f_0‖_{\mathscr{B}} = \|f_0\|_{B^q, 1}` for
every choice of $\alpha_0, \beta_0 \in \mathbb{C}$ and $q > 1$. -/
theorem norm_bloch_eq_besovNormOne_extremalLinear {q : ℝ} (hq : 1 < q) (α₀ β₀ : ℂ) :
    ‖toBlochOfInBesovQ q hq (extremalLinear α₀ β₀) (inBesovQ_extremalLinear hq α₀ β₀)‖ =
      besovNormOne q (extremalLinear α₀ β₀) := by
  let B := toBlochOfInBesovQ q hq (extremalLinear α₀ β₀) (inBesovQ_extremalLinear hq α₀ β₀)
  refine le_antisymm (norm_toBlochOfInBesovQ_le_besovNormOne hq _) ?_
  have hsem : ‖α₀‖ ≤ B.seminorm := by
    have h0 := B.one_sub_sq_mul_norm_deriv_le_seminorm (mem_ball_self one_pos)
    rw [deriv_toBlochOfInBesovQ_of_mem _ _ _ _ (mem_ball_self one_pos),
      deriv_extremalLinear_eq] at h0
    simpa using h0
  rw [B.norm_eq_norm_zero_add_seminorm,
    toBlochOfInBesovQ_apply_of_mem _ _ _ _ (mem_ball_self one_pos), besovNormOne_def,
    besovDerivNorm_extremalLinear hq α₀ β₀]
  linarith

/-- **Remark 2.2(1), first part (Möbius case)**:
`‖f_\zeta‖_{\mathscr{B}} = \|f_\zeta\|_{B^q, 1}` for every $\zeta \in \mathbb{D} \setminus \{0\}$,
$\gamma, \delta \in \mathbb{C}$, and $q > 1$. -/
theorem norm_bloch_eq_besovNormOne_extremalMobius {q : ℝ} (hq : 1 < q)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (γ δ : ℂ) :
    ‖toBlochOfInBesovQ q hq (extremalMobius ζ γ δ)
      (inBesovQ_extremalMobius hq hζ hζ0 γ δ)‖ = besovNormOne q (extremalMobius ζ γ δ) := by
  let B := toBlochOfInBesovQ q hq (extremalMobius ζ γ δ) (inBesovQ_extremalMobius hq hζ hζ0 γ δ)
  refine le_antisymm (norm_toBlochOfInBesovQ_le_besovNormOne hq _) ?_
  have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hsem : ‖γ‖ ≤ B.seminorm := by
    have hζ_le := B.one_sub_sq_mul_norm_deriv_le_seminorm hζ
    rw [deriv_toBlochOfInBesovQ_of_mem _ _ _ _ hζ,
      (hasDerivAt_extremalMobius hζ hζ0 γ δ hζ).deriv] at hζ_le
    have hden : 1 - star ζ * ζ = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : star ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hconj]; push_cast; ring
    rw [hden, norm_div, norm_mul, Complex.norm_of_nonneg h1ζ.le, norm_pow,
      Complex.norm_of_nonneg h1ζ.le] at hζ_le
    have hcancel : (1 - ‖ζ‖ ^ 2) * (‖γ‖ * (1 - ‖ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) ^ 2) = ‖γ‖ := by
      field_simp [h1ζ.ne']
    rwa [hcancel] at hζ_le
  rw [B.norm_eq_norm_zero_add_seminorm,
    toBlochOfInBesovQ_apply_of_mem _ _ _ _ (mem_ball_self one_pos), besovNormOne_def,
    besovDerivNorm_extremalMobius hq hζ hζ0 γ δ]
  linarith

/-- **Remark 2.2(1), second part (linear case)**:
`‖f_0‖_{\mathscr{B}} = 2^{(q-1)/q} \|f_0\|_{B^q, 2}` holds if and only if `‖α₀‖ = ‖β₀‖`. -/
theorem norm_bloch_eq_besovNormTwo_extremalLinear_iff {q : ℝ} (hq : 1 < q) (α₀ β₀ : ℂ) :
    ‖toBlochOfInBesovQ q hq (extremalLinear α₀ β₀) (inBesovQ_extremalLinear hq α₀ β₀)‖ =
      2 ^ ((q - 1) / q) * besovNormTwo q (extremalLinear α₀ β₀) ↔ ‖α₀‖ = ‖β₀‖ := by
  rw [norm_bloch_eq_besovNormOne_extremalLinear hq α₀ β₀,
    besovNormOne_eq_rpow_mul_besovNormTwo_iff hq,
    besovDerivNorm_extremalLinear hq α₀ β₀]
  simp [extremalLinear, eq_comm]

/-- **Remark 2.2(1), second part (Möbius case)**:
`‖f_\zeta‖_{\mathscr{B}} = 2^{(q-1)/q} \|f_\zeta\|_{B^q, 2}` holds if and only if
`‖γ‖ = ‖γ * ((1 - ‖ζ‖ ^ 2) / star ζ) + δ‖`. -/
theorem norm_bloch_eq_besovNormTwo_extremalMobius_iff {q : ℝ} (hq : 1 < q)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0) (γ δ : ℂ) :
    ‖toBlochOfInBesovQ q hq (extremalMobius ζ γ δ) (inBesovQ_extremalMobius hq hζ hζ0 γ δ)‖ =
      2 ^ ((q - 1) / q) * besovNormTwo q (extremalMobius ζ γ δ) ↔
      ‖γ‖ = ‖γ * (((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) / star ζ) + δ‖ := by
  rw [norm_bloch_eq_besovNormOne_extremalMobius hq hζ hζ0 γ δ,
    besovNormOne_eq_rpow_mul_besovNormTwo_iff hq,
    besovDerivNorm_extremalMobius hq hζ hζ0 γ δ]
  simp [extremalMobius, eq_comm]

/-- **Proposition 2.1(2), sharp upper bound**: $\|f\|_{\mathscr{B}} \le 2 \|f\|_{B^1}$ for all
$f \in B^1(\mathbb{D})$. -/
theorem norm_toBlochOfInBesovOne_le {f : ℂ → ℂ} (hf : InBesovOne f) :
    ‖toBlochOfInBesovOne f hf‖ ≤ 2 * besovOneNorm f :=
  norm_bloch_le_two_mul_supNorm (differentiableOn_of_inBesovOne hf) (besovOneNorm_nonneg f)
    fun _ hz ↦ norm_apply_le_besovOneNorm hf hz

/-- **Proposition 2.1(2), asymptotic sharpness**: along the sequence of automorphisms
$\varphi_{a_k}$ with $a_k = 1 - k^{-1} \in \mathbb{D}$ ($k \ge 1$), one has
$\|\varphi_{a_k}\|_{B^1} = 1$ and $\|\varphi_{a_k}\|_{\mathscr{B}} = 2 - k^{-1}$. -/
theorem sharp_norm_bloch_besovOneNorm {k : ℕ} (hk : 1 ≤ k) :
    let a : ℂ := ((1 - 1 / (k : ℝ) : ℝ) : ℂ)
    ∃ ha : a ∈ ball (0 : ℂ) 1,
      besovOneNorm (Complex.diskMoebius a) = 1 ∧
        ‖toBlochOfInBesovOne (Complex.diskMoebius a) (inBesovOne_diskMoebius ha)‖ =
          2 - 1 / (k : ℝ) := by
  intro a
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nn : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk_pos).mpr hk_ge)
  have hr_lt : 1 - 1 / (k : ℝ) < 1 := sub_lt_self 1 (div_pos one_pos hk_pos)
  have ha : a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_nn]; exact hr_lt
  refine ⟨ha, besovOneNorm_diskMoebius ha, ?_⟩
  let B := toBlochOfInBesovOne (Complex.diskMoebius a) (inBesovOne_diskMoebius ha)
  have hB0 : ‖B 0‖ = 1 - 1 / (k : ℝ) := by
    rw [toBlochOfInBesovOne_apply_of_mem _ _ (mem_ball_self one_pos),
      Complex.diskMoebius_apply_zero]
    exact Complex.norm_of_nonneg hr_nn
  have hsem : B.seminorm = 1 := by
    refine le_antisymm ((B.seminorm_le_iff).mpr fun z hz ↦ ?_) ?_
    · rw [deriv_toBlochOfInBesovOne_of_mem _ _ hz, deriv_diskMoebius ha hz]
      have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_ball_zero_iff.mp ha]
      rw [norm_div, norm_neg, Complex.norm_of_nonneg h1a.le, norm_pow]
      have hden := Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hz
      have hid := Complex.one_sub_norm_diskMoebius_sq hden
      have hsq_nn : 0 ≤ ‖Complex.diskMoebius a z‖ ^ 2 := sq_nonneg _
      have heq : (1 - ‖z‖ ^ 2) * ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) =
          1 - ‖Complex.diskMoebius a z‖ ^ 2 := by
        rw [hid]; ring
      rw [heq]; linarith
    · have ha_le := B.one_sub_sq_mul_norm_deriv_le_seminorm ha
      rw [deriv_toBlochOfInBesovOne_of_mem _ _ ha, deriv_diskMoebius ha ha] at ha_le
      have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a, mem_ball_zero_iff.mp ha]
      have hden : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
        have hconj : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hconj]; push_cast; ring
      rw [hden, norm_div, norm_neg, Complex.norm_of_nonneg h1a.le, norm_pow,
        Complex.norm_of_nonneg h1a.le] at ha_le
      have hcancel : (1 - ‖a‖ ^ 2) * ((1 - ‖a‖ ^ 2) / (1 - ‖a‖ ^ 2) ^ 2) = 1 := by
        field_simp [h1a.ne']
      rwa [hcancel] at ha_le
  rw [B.norm_eq_norm_zero_add_seminorm, hB0, hsem]
  ring

/-- Exact operator norm $\|I_{B^1 \to \mathscr{B}}\| = 2$ as the supremum of $\|f\|_{\mathscr{B}}$
over the closed unit ball $\{f \in B^1 : \|f\|_{B^1} \le 1\}$. -/
theorem sSup_norm_bloch_besovOneNorm_eq_two :
    sSup { x : ℝ | ∃ (f : ℂ → ℂ) (hf : InBesovOne f),
      besovOneNorm f ≤ 1 ∧ x = ‖toBlochOfInBesovOne f hf‖ } = 2 := by
  let S : Set ℝ := { x : ℝ | ∃ (f : ℂ → ℂ) (hf : InBesovOne f),
    besovOneNorm f ≤ 1 ∧ x = ‖toBlochOfInBesovOne f hf‖ }
  have hne : S.Nonempty := by
    obtain ⟨ha, h1, _⟩ := sharp_norm_bloch_besovOneNorm (k := 1) le_rfl
    exact ⟨_, Complex.diskMoebius _, inBesovOne_diskMoebius ha, h1.le, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, hf, hle, rfl⟩
    linarith [norm_toBlochOfInBesovOne_le hf]
  refine le_antisymm (csSup_le hne fun _ ⟨f, hf, hle, hx⟩ ↦ by
    linarith [norm_toBlochOfInBesovOne_le hf]) ?_
  have hseq_mem : ∀ k : ℕ, 2 - 1 / ((k : ℝ) + 1) ≤ sSup S := fun k ↦ by
    obtain ⟨ha, h1, h2⟩ := sharp_norm_bloch_besovOneNorm (k := k + 1) (Nat.succ_pos k)
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hmem := le_csSup hbdd ⟨Complex.diskMoebius _, inBesovOne_diskMoebius ha, h1.le, rfl⟩
    calc 2 - 1 / ((k : ℝ) + 1)
        = 2 - 1 / ((k + 1 : ℕ) : ℝ) := by rw [hcast]
      _ = ‖toBlochOfInBesovOne (Complex.diskMoebius _) (inBesovOne_diskMoebius ha)‖ := h2.symm
      _ ≤ sSup S := hmem
  have hlim : Tendsto (fun k : ℕ ↦ 2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  exact le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hseq_mem

/-- **Proposition 2.1(2), non-existence of extremal functions**: if `hf : InBesovOne f` and
`‖toBlochOfInBesovOne f hf‖ = 2 * besovOneNorm f`, then `f` vanishes identically on
`Metric.ball (0 : ℂ) 1`. -/
theorem eq_zero_of_norm_bloch_eq_two_mul_besovOneNorm {f : ℂ → ℂ} (hf : InBesovOne f)
    (heq : ‖toBlochOfInBesovOne f hf‖ = 2 * besovOneNorm f) :
    ∀ z ∈ ball (0 : ℂ) 1, f z = 0 := by
  by_cases hnorm0 : besovOneNorm f = 0
  · exact (besovOneNorm_eq_zero_iff hf).mp hnorm0
  · exfalso
    have hM_pos : 0 < besovOneNorm f := lt_of_le_of_ne (besovOneNorm_nonneg f) (Ne.symm hnorm0)
    let B := toBlochOfInBesovOne f hf
    have h0_le : ‖B 0‖ ≤ besovOneNorm f := by
      rw [toBlochOfInBesovOne_apply_of_mem f hf (mem_ball_self one_pos)]
      exact norm_apply_le_besovOneNorm hf (mem_ball_self one_pos)
    have hsem_le : B.seminorm ≤ besovOneNorm f := (B.seminorm_le_iff).mpr fun z hz ↦ by
      rw [deriv_toBlochOfInBesovOne_of_mem f hf hz]
      exact one_sub_sq_mul_norm_deriv_le_of_forall_norm_le (differentiableOn_of_inBesovOne hf)
        (besovOneNorm_nonneg f) (fun _ hw ↦ norm_apply_le_besovOneNorm hf hw) hz
    rw [B.norm_eq_norm_zero_add_seminorm] at heq
    have hf0_eq : ‖f 0‖ = besovOneNorm f := by
      rw [toBlochOfInBesovOne_apply_of_mem f hf (mem_ball_self one_pos)] at h0_le heq
      linarith
    have hsem_eq : B.seminorm = besovOneNorm f := by linarith
    have hconst : EqOn f (fun _ ↦ f 0) (ball (0 : ℂ) 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (differentiableOn_of_inBesovOne hf)
        (mem_ball_self zero_lt_one)
        fun z hz ↦ (norm_apply_le_besovOneNorm hf hz).trans_eq hf0_eq.symm
    have hsem_zero : B.seminorm = 0 := le_antisymm ((B.seminorm_le_iff).mpr fun z hz ↦ by
      rw [deriv_toBlochOfInBesovOne_of_mem f hf hz]
      have hderiv0 : deriv f z = 0 := by
        have hev : f =ᶠ[𝓝 z] fun _ ↦ f 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hconst⟩
        rw [hev.deriv_eq]; simp
      simp [hderiv0]) B.seminorm_nonneg
    linarith

end PropositionAndRemark

end Papers.arxiv_2107_11315
