module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Flux-Gap Concavity and Tight Interval Bounds for Auxiliary `z` Variables

Formalization under standard Lean axioms of the flux-gap concavity analysis and tight interval
bound construction for the auxiliary composition-gap variables $z_j^{\mathrm{in}} =
y_j^{\mathrm{in}} - x_j^{\mathrm{in}}$ and $z_j^{\mathrm{out}} = y_j^{\mathrm{out}} -
x_j^{\mathrm{out}}$ in Jose Adrian Chavez Velasco, Radhakrishna Tumbalam Gooty, Mohit
Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane Cascades for Gaseous and Liquid
Mixtures via MINLP* (`arXiv:2102.05226v1`, Section 3.2 and Section 4.4).

## Main declarations

- **Flux-gap properties & partial-fraction equivalence**:
  - `Papers.«arxiv-2102.05226».fluxGapFactor_zero`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_one`,
    `Papers.«arxiv-2102.05226».fluxGap_zero`,
    `Papers.«arxiv-2102.05226».fluxGap_one`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_nonneg`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_pos`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_eq_partialFrac`,
    `Papers.«arxiv-2102.05226».fluxGap_eq_partialFrac`.
- **Second-derivative concavity & unique maximizer on $[0, 1]$**:
  - `Papers.«arxiv-2102.05226».hasDerivAt_fluxGapFactor`,
    `Papers.«arxiv-2102.05226».hasDerivAt_deriv_fluxGapFactor`,
    `Papers.«arxiv-2102.05226».concaveOn_fluxGapFactor`,
    `Papers.«arxiv-2102.05226».strictConcaveOn_fluxGapFactor`,
    `Papers.«arxiv-2102.05226».concaveOn_fluxGap`.
  - `Papers.«arxiv-2102.05226».fluxGapMaxArg_mem_Ioo`,
    `Papers.«arxiv-2102.05226».fluxGapMaxArg_mem_Icc`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_deriv_pos`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_deriv_zero`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_deriv_neg`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_strictMonoOn_left`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_strictAntiOn_right`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_at_maxArg`,
    `Papers.«arxiv-2102.05226».fluxGap_at_maxArg`,
    `Papers.«arxiv-2102.05226».fluxGapFactor_le_maxArg`,
    `Papers.«arxiv-2102.05226».isMaxOn_fluxGapFactor`.
- **Exact interval bounds for auxiliary `z` variables**:
  - `Papers.«arxiv-2102.05226».zLowerBound_le_fluxGap`,
    `Papers.«arxiv-2102.05226».zLowerBound_pos`,
    `Papers.«arxiv-2102.05226».fluxGap_le_zUpperBound`,
    `Papers.«arxiv-2102.05226».zLowerBound_attained`,
    `Papers.«arxiv-2102.05226».zUpperBound_attained`,
    `Papers.«arxiv-2102.05226».isLeast_fluxGap_zLowerBound`,
    `Papers.«arxiv-2102.05226».isGreatest_fluxGap_zUpperBound`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 3 (`\label{genfluxrel_2}`, `\label{eq:flux-rel-feed}`, `\label{eq:flux-rel-ret}`),
  Section 3.2 (line 293), and Appendix A.1 (`\label{sec:flux-reformulation}`):
  `fluxGapFactor_eq_partialFrac`, `fluxGap_eq_partialFrac`, `fluxGapFactor_nonneg`,
  `fluxGapFactor_pos`.
- Section 4.4, lines 799–800 (concavity on $[0, 1]$, vanishing at $y = 0$ and $y = 1$, and unique
  maximum at $y = (S - \sqrt{S}) / (S - 1)$ with value $k (\sqrt{S} - 1)^2$):
  `fluxGapFactor_zero`, `fluxGapFactor_one`, `hasDerivAt_fluxGapFactor`,
  `hasDerivAt_deriv_fluxGapFactor`, `concaveOn_fluxGapFactor`, `strictConcaveOn_fluxGapFactor`,
  `fluxGapMaxArg_mem_Ioo`, `fluxGapFactor_at_maxArg`, `fluxGapFactor_le_maxArg`,
  `isMaxOn_fluxGapFactor`.
- Section 4.4, lines 748 and 801–816 (`\label{eq:z-bounds}`, `\label{Zin_lb}`, `\label{Zout_lb}`,
  `\label{Zin_ub}`, `\label{Zout_ub}`): `zUpperBound_of_yUp_le`, `zUpperBound_of_mem_Icc`,
  `zUpperBound_of_le_yLo`, `zLowerBound_le_fluxGap`, `zLowerBound_pos`, `fluxGap_le_zUpperBound`,
  `zLowerBound_attained`, `zUpperBound_attained`, `isLeast_fluxGap_zLowerBound`,
  `isGreatest_fluxGap_zUpperBound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Flux-gap properties and partial-fraction equivalence -/

section FluxGap

private lemma sub_mul_pos_of_le_one {S y : ℝ} (hS : 1 < S) (hy1 : y ≤ 1) :
    0 < S - (S - 1) * y := by
  have h1 : 0 ≤ (S - 1) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- The normalized flux-gap factor vanishes at $y = 0$. -/
theorem fluxGapFactor_zero (S : ℝ) : fluxGapFactor S 0 = 0 := by
  simp

/-- The normalized flux-gap factor vanishes at $y = 1$. -/
theorem fluxGapFactor_one (S : ℝ) : fluxGapFactor S 1 = 0 := by
  simp

/-- The scaled flux gap vanishes at $y = 0$. -/
theorem fluxGap_zero (S k : ℝ) : fluxGap S k 0 = 0 := by
  simp

/-- The scaled flux gap vanishes at $y = 1$. -/
theorem fluxGap_one (S k : ℝ) : fluxGap S k 1 = 0 := by
  simp

/-- For selectivity $S > 1$ and $y \in [0, 1]$, the normalized flux-gap factor is nonnegative. -/
theorem fluxGapFactor_nonneg {S y : ℝ} (hS : 1 < S) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ fluxGapFactor S y := by
  rw [fluxGapFactor_apply]
  refine div_nonneg (mul_nonneg (sq_nonneg (S - 1)) (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))) ?_
  exact (sub_mul_pos_of_le_one hS hy.2).le

/-- For selectivity $S > 1$ and $y \in (0, 1)$, the normalized flux-gap factor is strictly
positive. -/
theorem fluxGapFactor_pos {S y : ℝ} (hS : 1 < S) (hy : y ∈ Set.Ioo 0 1) :
    0 < fluxGapFactor S y := by
  rw [fluxGapFactor_apply]
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  refine div_pos (mul_pos (sq_pos_of_ne_zero hS1) (mul_pos hy.1 (sub_pos.mpr hy.2))) ?_
  exact sub_mul_pos_of_le_one hS hy.2.le

/-- For selectivity $S > 1$, nonnegative $k \ge 0$, and $y \in [0, 1]$, `fluxGap S k y` is
nonnegative. -/
theorem fluxGap_nonneg {S k y : ℝ} (hS : 1 < S) (hk : 0 ≤ k) (hy : y ∈ Set.Icc 0 1) :
    0 ≤ fluxGap S k y :=
  mul_nonneg hk (fluxGapFactor_nonneg hS hy)

/-- For selectivity $S > 1$, positive $k > 0$, and $y \in (0, 1)$, `fluxGap S k y` is strictly
positive. -/
theorem fluxGap_pos {S k y : ℝ} (hS : 1 < S) (hk : 0 < k) (hy : y ∈ Set.Ioo 0 1) :
    0 < fluxGap S k y :=
  mul_pos hk (fluxGapFactor_pos hS hy)

/-- Partial-fraction decomposition of `fluxGapFactor S y` whenever $S - (S - 1) y \neq 0$. -/
theorem fluxGapFactor_eq_partialFrac {S y : ℝ} (hD : S - (S - 1) * y ≠ 0) :
    fluxGapFactor S y = 1 + (S - 1) * y - S / (S - (S - 1) * y) := by
  rw [fluxGapFactor_apply]
  field_simp [hD]
  ring

/-- Partial-fraction decomposition of `fluxGap S k y` into
$k (1 + (S - 1) y - S / (S - (S - 1) y))$ whenever $S - (S - 1) y \neq 0$. -/
theorem fluxGap_eq_partialFrac {S y : ℝ} (k : ℝ) (hD : S - (S - 1) * y ≠ 0) :
    fluxGap S k y = k * (1 + (S - 1) * y - S / (S - (S - 1) * y)) := by
  rw [fluxGap_apply, fluxGapFactor_eq_partialFrac hD]

end FluxGap

/-! ### 2. First and second derivatives, concavity, and unique maximizer on `[0, 1]` -/

section ConcavityAndMaximizer

private lemma isOpen_denom_ne_zero (S : ℝ) : IsOpen {z : ℝ | S - (S - 1) * z ≠ 0} :=
  isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))

private lemma hasDerivAt_denom (S y : ℝ) :
    HasDerivAt (fun z ↦ S - (S - 1) * z) (-(S - 1)) y := by
  simpa using ((hasDerivAt_id y).const_mul (S - 1)).const_sub S

/-- First derivative of `fluxGapFactor S` at any point $y$ with $S - (S - 1) y \neq 0$. -/
theorem hasDerivAt_fluxGapFactor {S y : ℝ} (hD : S - (S - 1) * y ≠ 0) :
    HasDerivAt (fluxGapFactor S) ((S - 1) * (1 - S / (S - (S - 1) * y) ^ 2)) y := by
  have hmem : {z : ℝ | S - (S - 1) * z ≠ 0} ∈ nhds y :=
    (isOpen_denom_ne_zero S).mem_nhds hD
  have heq : fluxGapFactor S =ᶠ[nhds y]
      fun z ↦ 1 + (S - 1) * z - S * (S - (S - 1) * z)⁻¹ := by
    filter_upwards [hmem] with z hz
    rw [fluxGapFactor_eq_partialFrac hz, div_eq_mul_inv]
  have hlin : HasDerivAt (fun z ↦ 1 + (S - 1) * z) (S - 1) y := by
    simpa using ((hasDerivAt_id y).const_mul (S - 1)).const_add 1
  have hinv : HasDerivAt (fun z ↦ S * (S - (S - 1) * z)⁻¹)
      (S * ((S - 1) / (S - (S - 1) * y) ^ 2)) y := by
    have h1 := ((hasDerivAt_denom S y).inv hD).const_mul S
    simpa [neg_neg] using h1
  have hsub := hlin.sub hinv
  have hval : S - 1 - S * ((S - 1) / (S - (S - 1) * y) ^ 2) =
      (S - 1) * (1 - S / (S - (S - 1) * y) ^ 2) := by
    ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq heq

/-- Pointwise formula for `deriv (fluxGapFactor S) y` whenever $S - (S - 1) y \neq 0$. -/
theorem deriv_fluxGapFactor {S y : ℝ} (hD : S - (S - 1) * y ≠ 0) :
    deriv (fluxGapFactor S) y = (S - 1) * (1 - S / (S - (S - 1) * y) ^ 2) :=
  (hasDerivAt_fluxGapFactor hD).deriv

/-- Second derivative of `fluxGapFactor S` at any point $y$ with $S - (S - 1) y \neq 0$. -/
theorem hasDerivAt_deriv_fluxGapFactor {S y : ℝ} (hD : S - (S - 1) * y ≠ 0) :
    HasDerivAt (deriv (fluxGapFactor S))
      (-2 * S * (S - 1) ^ 2 / (S - (S - 1) * y) ^ 3) y := by
  have hmem : {z : ℝ | S - (S - 1) * z ≠ 0} ∈ nhds y :=
    (isOpen_denom_ne_zero S).mem_nhds hD
  have heq : deriv (fluxGapFactor S) =ᶠ[nhds y]
      fun z ↦ (S - 1) * (1 - S * ((S - (S - 1) * z) ^ 2)⁻¹) := by
    filter_upwards [hmem] with z hz
    rw [deriv_fluxGapFactor hz, div_eq_mul_inv]
  have hsq_ne : (S - (S - 1) * y) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hsq : HasDerivAt (fun z ↦ (S - (S - 1) * z) ^ 2)
      (2 * (S - (S - 1) * y) ^ 1 * -(S - 1)) y :=
    (hasDerivAt_denom S y).pow 2
  have hinv : HasDerivAt (fun z ↦ ((S - (S - 1) * z) ^ 2)⁻¹)
      (-(2 * (S - (S - 1) * y) ^ 1 * -(S - 1)) / ((S - (S - 1) * y) ^ 2) ^ 2) y :=
    hsq.inv hsq_ne
  have hmain := (((hasDerivAt_const y (1 : ℝ)).sub (hinv.const_mul S)).const_mul (S - 1))
  have hval : (S - 1) * (0 - S * (-(2 * (S - (S - 1) * y) ^ 1 * -(S - 1)) /
        ((S - (S - 1) * y) ^ 2) ^ 2)) =
      -2 * S * (S - 1) ^ 2 / (S - (S - 1) * y) ^ 3 := by
    field_simp [hD]
    ring
  rw [hval] at hmain
  exact hmain.congr_of_eventuallyEq heq

private lemma continuousOn_fluxGapFactor_of_le_one {S : ℝ} (hS : 1 < S) :
    ContinuousOn (fluxGapFactor S) {y : ℝ | y ≤ 1} := fun _ hy ↦
  (hasDerivAt_fluxGapFactor (sub_mul_pos_of_le_one hS hy).ne').continuousAt.continuousWithinAt

/-- For selectivity $S > 1$, `fluxGapFactor S` is concave on $[0, 1]$. -/
theorem concaveOn_fluxGapFactor {S : ℝ} (hS : 1 < S) :
    ConcaveOn ℝ (Set.Icc 0 1) (fluxGapFactor S) := by
  have hcont : ContinuousOn (fluxGapFactor S) (Set.Icc 0 1) :=
    (continuousOn_fluxGapFactor_of_le_one hS).mono fun _ hy ↦ hy.2
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hcont
    (f' := deriv (fluxGapFactor S))
    (f'' := fun y ↦ -2 * S * (S - 1) ^ 2 / (S - (S - 1) * y) ^ 3) ?_ ?_ ?_
  · intro y hy
    have hD : 0 < S - (S - 1) * y := sub_mul_pos_of_le_one hS (interior_subset hy).2
    have hd := hasDerivAt_fluxGapFactor hD.ne'
    rw [hd.deriv]
    exact hd.hasDerivWithinAt
  · intro y hy
    have hD : 0 < S - (S - 1) * y := sub_mul_pos_of_le_one hS (interior_subset hy).2
    exact (hasDerivAt_deriv_fluxGapFactor hD.ne').hasDerivWithinAt
  · intro y hy
    have hD : 0 < S - (S - 1) * y := sub_mul_pos_of_le_one hS (interior_subset hy).2
    have hnum : -2 * S * (S - 1) ^ 2 ≤ 0 := by
      have hpos : 0 ≤ 2 * S * (S - 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg (S - 1))
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (pow_pos hD 3).le

/-- For selectivity $S > 1$, `fluxGapFactor S` is strictly concave on $[0, 1]$. -/
theorem strictConcaveOn_fluxGapFactor {S : ℝ} (hS : 1 < S) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (fluxGapFactor S) := by
  have hcont : ContinuousOn (fluxGapFactor S) (Set.Icc 0 1) :=
    (continuousOn_fluxGapFactor_of_le_one hS).mono fun _ hy ↦ hy.2
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hcont fun y hy ↦ ?_
  have hD : 0 < S - (S - 1) * y := sub_mul_pos_of_le_one hS (interior_subset hy).2
  change deriv (deriv (fluxGapFactor S)) y < 0
  rw [(hasDerivAt_deriv_fluxGapFactor hD.ne').deriv]
  have hpos : 0 < 2 * S * (S - 1) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hS.ne'))
  have hneg : -2 * S * (S - 1) ^ 2 < 0 := by linarith
  exact div_neg_of_neg_of_pos hneg (pow_pos hD 3)

/-- For selectivity $S > 1$ and $k \ge 0$, `fluxGap S k` is concave on $[0, 1]$. -/
theorem concaveOn_fluxGap {S k : ℝ} (hS : 1 < S) (hk : 0 ≤ k) :
    ConcaveOn ℝ (Set.Icc 0 1) (fluxGap S k) := by
  rw [fluxGap_def]
  exact (concaveOn_fluxGapFactor hS).smul hk

private lemma one_lt_sqrt_of_one_lt {S : ℝ} (hS : 1 < S) : 1 < Real.sqrt S := by
  simpa using Real.sqrt_lt_sqrt zero_le_one hS

private lemma denom_at_fluxGapMaxArg {S : ℝ} (hS : 1 < S) :
    S - (S - 1) * fluxGapMaxArg S = Real.sqrt S := by
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  rw [fluxGapMaxArg_apply, mul_div_cancel₀ _ hS1]
  ring

/-- Simplified rationalized form $\sqrt{S} / (\sqrt{S} + 1)$ of `fluxGapMaxArg S` for $S > 1$. -/
theorem fluxGapMaxArg_eq_sqrt_div {S : ℝ} (hS : 1 < S) :
    fluxGapMaxArg S = Real.sqrt S / (Real.sqrt S + 1) := by
  have hS0 : 0 ≤ S := by linarith
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  have hrt : 1 < Real.sqrt S := one_lt_sqrt_of_one_lt hS
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  have hadd : Real.sqrt S + 1 ≠ 0 := by linarith
  rw [fluxGapMaxArg_apply]
  field_simp [hS1, hadd]
  nlinarith

/-- For selectivity $S > 1$, the maximizer `fluxGapMaxArg S` lies strictly inside $(0, 1)$. -/
theorem fluxGapMaxArg_mem_Ioo {S : ℝ} (hS : 1 < S) :
    fluxGapMaxArg S ∈ Set.Ioo 0 1 := by
  have hrt : 1 < Real.sqrt S := one_lt_sqrt_of_one_lt hS
  rw [fluxGapMaxArg_eq_sqrt_div hS, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- For selectivity $S > 1$, `fluxGapMaxArg S` belongs to $[0, 1]$. -/
theorem fluxGapMaxArg_mem_Icc {S : ℝ} (hS : 1 < S) :
    fluxGapMaxArg S ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (fluxGapMaxArg_mem_Ioo hS)

/-- For $S > 1$ and $y < \mathrm{fluxGapMaxArg}(S)$, the derivative of `fluxGapFactor S` at $y$ is
strictly positive. -/
theorem fluxGapFactor_deriv_pos {S y : ℝ} (hS : 1 < S) (hy : y < fluxGapMaxArg S) :
    0 < deriv (fluxGapFactor S) y := by
  have hS0 : 0 ≤ S := by linarith
  have hrt : 1 < Real.sqrt S := one_lt_sqrt_of_one_lt hS
  have hmul : (S - 1) * y < (S - 1) * fluxGapMaxArg S :=
    mul_lt_mul_of_pos_left hy (sub_pos.mpr hS)
  have hD_gt : Real.sqrt S < S - (S - 1) * y := by
    linarith [denom_at_fluxGapMaxArg hS]
  have hD_pos : 0 < S - (S - 1) * y := by linarith
  have hsq_gt : S < (S - (S - 1) * y) ^ 2 := by
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
    nlinarith
  rw [deriv_fluxGapFactor hD_pos.ne']
  refine mul_pos (sub_pos.mpr hS) ?_
  have hdiv : S / (S - (S - 1) * y) ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hD_pos)).mpr hsq_gt
  linarith

/-- For $S > 1$, the derivative of `fluxGapFactor S` vanishes at `fluxGapMaxArg S`. -/
theorem fluxGapFactor_deriv_zero {S : ℝ} (hS : 1 < S) :
    deriv (fluxGapFactor S) (fluxGapMaxArg S) = 0 := by
  have hS0 : 0 ≤ S := by linarith
  have hrt : 1 < Real.sqrt S := one_lt_sqrt_of_one_lt hS
  have hD : S - (S - 1) * fluxGapMaxArg S = Real.sqrt S := denom_at_fluxGapMaxArg hS
  have hD_ne : S - (S - 1) * fluxGapMaxArg S ≠ 0 := by linarith
  rw [deriv_fluxGapFactor hD_ne, hD, Real.sq_sqrt hS0, div_self (by linarith), sub_self, mul_zero]

/-- For $S > 1$ and $\mathrm{fluxGapMaxArg}(S) < y \le 1$, the derivative of `fluxGapFactor S` at
$y$ is strictly negative. -/
theorem fluxGapFactor_deriv_neg {S y : ℝ} (hS : 1 < S) (hy : fluxGapMaxArg S < y) (hy1 : y ≤ 1) :
    deriv (fluxGapFactor S) y < 0 := by
  have hS0 : 0 ≤ S := by linarith
  have hD_pos : 0 < S - (S - 1) * y := sub_mul_pos_of_le_one hS hy1
  have hmul : (S - 1) * fluxGapMaxArg S < (S - 1) * y :=
    mul_lt_mul_of_pos_left hy (sub_pos.mpr hS)
  have hD_lt : S - (S - 1) * y < Real.sqrt S := by
    linarith [denom_at_fluxGapMaxArg hS]
  have hsq_lt : (S - (S - 1) * y) ^ 2 < S := by
    have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
    nlinarith
  rw [deriv_fluxGapFactor hD_pos.ne']
  refine mul_neg_of_pos_of_neg (sub_pos.mpr hS) ?_
  have hdiv : 1 < S / (S - (S - 1) * y) ^ 2 := (one_lt_div (sq_pos_of_pos hD_pos)).mpr hsq_lt
  linarith

/-- For $S > 1$, `fluxGapFactor S` is strictly increasing on $[0, \mathrm{fluxGapMaxArg}(S)]$. -/
theorem fluxGapFactor_strictMonoOn_left {S : ℝ} (hS : 1 < S) :
    StrictMonoOn (fluxGapFactor S) (Set.Icc 0 (fluxGapMaxArg S)) := by
  have hmax : fluxGapMaxArg S ∈ Set.Ioo 0 1 := fluxGapMaxArg_mem_Ioo hS
  have hcont : ContinuousOn (fluxGapFactor S) (Set.Icc 0 (fluxGapMaxArg S)) :=
    (continuousOn_fluxGapFactor_of_le_one hS).mono fun _ hy ↦ hy.2.trans hmax.2.le
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (fluxGapMaxArg S)) hcont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  exact fluxGapFactor_deriv_pos hS hy.2

/-- For $S > 1$, `fluxGapFactor S` is strictly decreasing on $[\mathrm{fluxGapMaxArg}(S), 1]$. -/
theorem fluxGapFactor_strictAntiOn_right {S : ℝ} (hS : 1 < S) :
    StrictAntiOn (fluxGapFactor S) (Set.Icc (fluxGapMaxArg S) 1) := by
  have hcont : ContinuousOn (fluxGapFactor S) (Set.Icc (fluxGapMaxArg S) 1) :=
    (continuousOn_fluxGapFactor_of_le_one hS).mono fun _ hy ↦ hy.2
  refine strictAntiOn_of_deriv_neg (convex_Icc (fluxGapMaxArg S) 1) hcont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  exact fluxGapFactor_deriv_neg hS hy.1 hy.2.le

/-- Value of `fluxGapFactor S` at `fluxGapMaxArg S` equals $(\sqrt{S} - 1)^2$ for $S > 1$. -/
theorem fluxGapFactor_at_maxArg {S : ℝ} (hS : 1 < S) :
    fluxGapFactor S (fluxGapMaxArg S) = (Real.sqrt S - 1) ^ 2 := by
  have hS0 : 0 ≤ S := by linarith
  have hrt : 1 < Real.sqrt S := one_lt_sqrt_of_one_lt hS
  have hS1 : S - 1 ≠ 0 := sub_ne_zero.mpr hS.ne'
  have hrt_ne : Real.sqrt S ≠ 0 := by linarith
  have hD : S - (S - 1) * fluxGapMaxArg S = Real.sqrt S := denom_at_fluxGapMaxArg hS
  have hD_ne : S - (S - 1) * fluxGapMaxArg S ≠ 0 := by linarith
  rw [fluxGapFactor_eq_partialFrac hD_ne, hD]
  rw [fluxGapMaxArg_apply, mul_div_cancel₀ _ hS1]
  have hdiv : S / Real.sqrt S = Real.sqrt S := by
    field_simp [hrt_ne]
    exact (Real.sq_sqrt hS0).symm
  rw [hdiv]
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0
  linarith

/-- Sharp upper bound `fluxGapFactor S y ≤ (√S - 1) ^ 2` for all $y \in [0, 1]$ when $S > 1$. -/
theorem fluxGapFactor_le_maxArg {S y : ℝ} (hS : 1 < S) (hy : y ∈ Set.Icc 0 1) :
    fluxGapFactor S y ≤ (Real.sqrt S - 1) ^ 2 := by
  have hmax : fluxGapMaxArg S ∈ Set.Ioo 0 1 := fluxGapMaxArg_mem_Ioo hS
  rw [← fluxGapFactor_at_maxArg hS]
  rcases le_total y (fluxGapMaxArg S) with hle | hge
  · exact (fluxGapFactor_strictMonoOn_left hS).monotoneOn ⟨hy.1, hle⟩ ⟨hmax.1.le, le_rfl⟩ hle
  · exact (fluxGapFactor_strictAntiOn_right hS).antitoneOn ⟨le_rfl, hmax.2.le⟩ ⟨hge, hy.2⟩ hge

/-- Strict uniqueness of the maximizer `fluxGapMaxArg S` on $[0, 1]$ for $S > 1$. -/
theorem fluxGapFactor_lt_maxArg {S y : ℝ} (hS : 1 < S) (hy : y ∈ Set.Icc 0 1)
    (hne : y ≠ fluxGapMaxArg S) :
    fluxGapFactor S y < (Real.sqrt S - 1) ^ 2 := by
  have hmax : fluxGapMaxArg S ∈ Set.Ioo 0 1 := fluxGapMaxArg_mem_Ioo hS
  rw [← fluxGapFactor_at_maxArg hS]
  rcases hne.lt_or_gt with hlt | hgt
  · exact fluxGapFactor_strictMonoOn_left hS ⟨hy.1, hlt.le⟩ ⟨hmax.1.le, le_rfl⟩ hlt
  · exact fluxGapFactor_strictAntiOn_right hS ⟨le_rfl, hmax.2.le⟩ ⟨hgt.le, hy.2⟩ hgt

/-- `fluxGapMaxArg S` is a global maximizer of `fluxGapFactor S` on $[0, 1]$ for $S > 1$. -/
theorem isMaxOn_fluxGapFactor {S : ℝ} (hS : 1 < S) :
    IsMaxOn (fluxGapFactor S) (Set.Icc 0 1) (fluxGapMaxArg S) := fun y hy ↦ by
  rw [fluxGapFactor_at_maxArg hS]
  exact fluxGapFactor_le_maxArg hS hy

/-- Value of `fluxGap S k` at `fluxGapMaxArg S` equals $k (\sqrt{S} - 1)^2$ for $S > 1$. -/
theorem fluxGap_at_maxArg {S : ℝ} (k : ℝ) (hS : 1 < S) :
    fluxGap S k (fluxGapMaxArg S) = k * (Real.sqrt S - 1) ^ 2 := by
  rw [fluxGap_apply, fluxGapFactor_at_maxArg hS]

/-- Upper bound `fluxGap S k y ≤ k * (√S - 1) ^ 2` for $S > 1$, $k \ge 0$, and $y \in [0, 1]$. -/
theorem fluxGap_le_maxArg {S k y : ℝ} (hS : 1 < S) (hk : 0 ≤ k) (hy : y ∈ Set.Icc 0 1) :
    fluxGap S k y ≤ k * (Real.sqrt S - 1) ^ 2 :=
  mul_le_mul_of_nonneg_left (fluxGapFactor_le_maxArg hS hy) hk

end ConcavityAndMaximizer

/-! ### 3. Exact interval bounds for auxiliary `z` variables -/

section IntervalBounds

/-- Left-branch evaluation of `zUpperBound` when $y^{\mathrm{up}} \le \mathrm{fluxGapMaxArg}(S)$. -/
theorem zUpperBound_of_yUp_le {S yUp : ℝ} (kUp yLo : ℝ) (h : yUp ≤ fluxGapMaxArg S) :
    zUpperBound S kUp yLo yUp = fluxGap S kUp yUp := by
  rw [zUpperBound_apply]
  split_ifs
  rfl

/-- Interior-maximizer branch evaluation of `zUpperBound` when
$\mathrm{fluxGapMaxArg}(S) \in [y^{\mathrm{lo}}, y^{\mathrm{up}}]$ and $S > 1$. -/
theorem zUpperBound_of_mem_Icc {S yLo yUp : ℝ} (kUp : ℝ) (hS : 1 < S)
    (h : fluxGapMaxArg S ∈ Set.Icc yLo yUp) :
    zUpperBound S kUp yLo yUp = kUp * (Real.sqrt S - 1) ^ 2 := by
  rw [zUpperBound_apply]
  split_ifs with h1 h2
  · have heq : yUp = fluxGapMaxArg S := le_antisymm h1 h.2
    rw [heq, fluxGap_at_maxArg kUp hS]
  · have heq : yLo = fluxGapMaxArg S := le_antisymm h.1 h2
    rw [heq, fluxGap_at_maxArg kUp hS]
  · rfl

/-- Right-branch evaluation of `zUpperBound` when $\mathrm{fluxGapMaxArg}(S) \le y^{\mathrm{lo}}
\le y^{\mathrm{up}}$. -/
theorem zUpperBound_of_le_yLo {S yLo yUp : ℝ} (kUp : ℝ) (h : fluxGapMaxArg S ≤ yLo)
    (hyLoUp : yLo ≤ yUp) :
    zUpperBound S kUp yLo yUp = fluxGap S kUp yLo := by
  rw [zUpperBound_apply]
  split_ifs with h1
  · have heq : yUp = yLo := le_antisymm (h1.trans h) hyLoUp
    rw [heq]
  · rfl

/-- Soundness of `zLowerBound`: for $S > 1$, $0 \le k^{\mathrm{lo}} \le k$, and $y \in
[y^{\mathrm{lo}}, y^{\mathrm{up}}] \subseteq [0, 1]$,
`zLowerBound S kLo yLo yUp ≤ fluxGap S k y`. -/
theorem zLowerBound_le_fluxGap {S kLo k yLo yUp y : ℝ} (hS : 1 < S) (hkLo : 0 ≤ kLo)
    (hk : kLo ≤ k) (hyLo : 0 ≤ yLo) (hyUp : yUp ≤ 1) (hy : y ∈ Set.Icc yLo yUp) :
    zLowerBound S kLo yLo yUp ≤ fluxGap S k y := by
  have hyLo_mem : yLo ∈ Set.Icc 0 1 := ⟨hyLo, (hy.1.trans hy.2).trans hyUp⟩
  have hyUp_mem : yUp ∈ Set.Icc 0 1 := ⟨hyLo.trans (hy.1.trans hy.2), hyUp⟩
  have hy_mem : y ∈ Set.Icc 0 1 := ⟨hyLo.trans hy.1, hy.2.trans hyUp⟩
  have hmin : zLowerBound S kLo yLo yUp ≤ fluxGap S kLo y :=
    (concaveOn_fluxGap hS hkLo).min_le_of_mem_Icc hyLo_mem hyUp_mem hy
  exact hmin.trans (mul_le_mul_of_nonneg_right hk (fluxGapFactor_nonneg hS hy_mem))

/-- Strict positivity of `zLowerBound`: when $S > 1$, $k^{\mathrm{lo}} > 0$, and both endpoints
$y^{\mathrm{lo}}, y^{\mathrm{up}}$ lie strictly in $(0, 1)$, `0 < zLowerBound S kLo yLo yUp`. -/
theorem zLowerBound_pos {S kLo yLo yUp : ℝ} (hS : 1 < S) (hkLo : 0 < kLo)
    (hyLo : yLo ∈ Set.Ioo 0 1) (hyUp : yUp ∈ Set.Ioo 0 1) :
    0 < zLowerBound S kLo yLo yUp := by
  rw [zLowerBound_apply, lt_min_iff]
  exact ⟨fluxGap_pos hS hkLo hyLo, fluxGap_pos hS hkLo hyUp⟩

/-- Soundness of `zUpperBound`: for $S > 1$, $k \le k^{\mathrm{up}}$ with $0 \le k^{\mathrm{up}}$,
and $y \in [y^{\mathrm{lo}}, y^{\mathrm{up}}] \subseteq [0, 1]$,
`fluxGap S k y ≤ zUpperBound S kUp yLo yUp`. -/
theorem fluxGap_le_zUpperBound {S k kUp yLo yUp y : ℝ} (hS : 1 < S) (hkUp : 0 ≤ kUp)
    (hk : k ≤ kUp) (hyLo : 0 ≤ yLo) (hyUp : yUp ≤ 1) (hy : y ∈ Set.Icc yLo yUp) :
    fluxGap S k y ≤ zUpperBound S kUp yLo yUp := by
  have hy_mem : y ∈ Set.Icc 0 1 := ⟨hyLo.trans hy.1, hy.2.trans hyUp⟩
  have hk_step : fluxGap S k y ≤ fluxGap S kUp y :=
    mul_le_mul_of_nonneg_right hk (fluxGapFactor_nonneg hS hy_mem)
  refine hk_step.trans ?_
  rw [zUpperBound_apply]
  split_ifs with h1 h2
  · have hf : fluxGapFactor S y ≤ fluxGapFactor S yUp :=
      (fluxGapFactor_strictMonoOn_left hS).monotoneOn ⟨hy_mem.1, hy.2.trans h1⟩
        ⟨hyLo.trans (hy.1.trans hy.2), h1⟩ hy.2
    exact mul_le_mul_of_nonneg_left hf hkUp
  · have hf : fluxGapFactor S y ≤ fluxGapFactor S yLo :=
      (fluxGapFactor_strictAntiOn_right hS).antitoneOn
        ⟨h2, (hy.1.trans hy.2).trans hyUp⟩ ⟨h2.trans hy.1, hy_mem.2⟩ hy.1
    exact mul_le_mul_of_nonneg_left hf hkUp
  · exact fluxGap_le_maxArg hS hkUp hy_mem

/-- Attainment of `zLowerBound`: on any nonempty interval $[y^{\mathrm{lo}}, y^{\mathrm{up}}]$,
`zLowerBound S kLo yLo yUp` is attained by `fluxGap S kLo` at an endpoint. -/
theorem zLowerBound_attained (S kLo : ℝ) {yLo yUp : ℝ} (hyLoUp : yLo ≤ yUp) :
    ∃ y ∈ Set.Icc yLo yUp, fluxGap S kLo y = zLowerBound S kLo yLo yUp := by
  rw [zLowerBound_apply]
  rcases min_choice (fluxGap S kLo yLo) (fluxGap S kLo yUp) with h | h
  · exact ⟨yLo, ⟨le_rfl, hyLoUp⟩, h.symm⟩
  · exact ⟨yUp, ⟨hyLoUp, le_rfl⟩, h.symm⟩

/-- Attainment of `zUpperBound`: for $S > 1$ and any nonempty interval $[y^{\mathrm{lo}},
y^{\mathrm{up}}]$, `zUpperBound S kUp yLo yUp` is attained by `fluxGap S kUp` in
$[y^{\mathrm{lo}}, y^{\mathrm{up}}]$. -/
theorem zUpperBound_attained {S : ℝ} (kUp : ℝ) {yLo yUp : ℝ} (hS : 1 < S) (hyLoUp : yLo ≤ yUp) :
    ∃ y ∈ Set.Icc yLo yUp, fluxGap S kUp y = zUpperBound S kUp yLo yUp := by
  rw [zUpperBound_apply]
  split_ifs with h1 h2
  · exact ⟨yUp, ⟨hyLoUp, le_rfl⟩, rfl⟩
  · exact ⟨yLo, ⟨le_rfl, hyLoUp⟩, rfl⟩
  · refine ⟨fluxGapMaxArg S, ⟨not_le.mp h2 |>.le, not_le.mp h1 |>.le⟩, ?_⟩
    exact fluxGap_at_maxArg kUp hS

/-- Consistency `zLowerBound S kLo yLo yUp ≤ zUpperBound S kUp yLo yUp` on any nonempty subinterval
$[y^{\mathrm{lo}}, y^{\mathrm{up}}] \subseteq [0, 1]$ with $0 \le k^{\mathrm{lo}} \le
k^{\mathrm{up}}$ and $S > 1$. -/
theorem zLowerBound_le_zUpperBound {S kLo kUp yLo yUp : ℝ} (hS : 1 < S) (hkLo : 0 ≤ kLo)
    (hk : kLo ≤ kUp) (hyLo : 0 ≤ yLo) (hyLoUp : yLo ≤ yUp) (hyUp : yUp ≤ 1) :
    zLowerBound S kLo yLo yUp ≤ zUpperBound S kUp yLo yUp :=
  (zLowerBound_le_fluxGap hS hkLo le_rfl hyLo hyUp ⟨le_rfl, hyLoUp⟩).trans
    (fluxGap_le_zUpperBound hS (hkLo.trans hk) hk hyLo hyUp ⟨le_rfl, hyLoUp⟩)

/-- `zLowerBound S kLo yLo yUp` is the exact minimum (`IsLeast`) of `(k, y) ↦ fluxGap S k y` over
$[k^{\mathrm{lo}}, k^{\mathrm{up}}] \times [y^{\mathrm{lo}}, y^{\mathrm{up}}]$ when $S > 1$,
$0 \le k^{\mathrm{lo}} \le k^{\mathrm{up}}$, and $0 \le y^{\mathrm{lo}} \le y^{\mathrm{up}}
\le 1$. -/
theorem isLeast_fluxGap_zLowerBound {S kLo kUp yLo yUp : ℝ} (hS : 1 < S) (hkLo : 0 ≤ kLo)
    (hk : kLo ≤ kUp) (hyLo : 0 ≤ yLo) (hyLoUp : yLo ≤ yUp) (hyUp : yUp ≤ 1) :
    IsLeast ((fun p : ℝ × ℝ ↦ fluxGap S p.1 p.2) '' (Set.Icc kLo kUp ×ˢ Set.Icc yLo yUp))
      (zLowerBound S kLo yLo yUp) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hval⟩ := zLowerBound_attained S kLo hyLoUp
    exact ⟨(kLo, y), ⟨⟨le_rfl, hk⟩, hy⟩, hval⟩
  · rintro _ ⟨⟨k, y⟩, ⟨hk_mem, hy_mem⟩, rfl⟩
    exact zLowerBound_le_fluxGap hS hkLo hk_mem.1 hyLo hyUp hy_mem

/-- `zUpperBound S kUp yLo yUp` is the exact maximum (`IsGreatest`) of `(k, y) ↦ fluxGap S k y`
over $[k^{\mathrm{lo}}, k^{\mathrm{up}}] \times [y^{\mathrm{lo}}, y^{\mathrm{up}}]$ when $S > 1$,
$0 \le k^{\mathrm{up}}$, $k^{\mathrm{lo}} \le k^{\mathrm{up}}$, and
$0 \le y^{\mathrm{lo}} \le y^{\mathrm{up}} \le 1$. -/
theorem isGreatest_fluxGap_zUpperBound {S kLo kUp yLo yUp : ℝ} (hS : 1 < S) (hkUp : 0 ≤ kUp)
    (hk : kLo ≤ kUp) (hyLo : 0 ≤ yLo) (hyLoUp : yLo ≤ yUp) (hyUp : yUp ≤ 1) :
    IsGreatest ((fun p : ℝ × ℝ ↦ fluxGap S p.1 p.2) '' (Set.Icc kLo kUp ×ˢ Set.Icc yLo yUp))
      (zUpperBound S kUp yLo yUp) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hval⟩ := zUpperBound_attained kUp hS hyLoUp
    exact ⟨(kUp, y), ⟨⟨hk, le_rfl⟩, hy⟩, hval⟩
  · rintro _ ⟨⟨k, y⟩, ⟨hk_mem, hy_mem⟩, rfl⟩
    exact fluxGap_le_zUpperBound hS hkUp hk_mem.2 hyLo hyUp hy_mem

end IntervalBounds

end Papers.arxiv_2102_05226
