module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar and Hailiang Liu,
"Global dynamics of the Euler-alignment system with weakly singular kernel",
arXiv:2110.10314 (v1), https://arxiv.org/abs/2110.10314.
Original paper copyright (c) 2021 Manas Bhatnagar and Hailiang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2110_10314.LevelSetOpt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fractional Interaction Kernel on the Unit Torus

Exact evaluation of the superlevel-set density bound `β` for the weakly singular fractional
kernel `ψ(x) = |x|^{-α}` (`0 < α < 1`) on the periodic domain `UnitAddCircle`, covering the
abstract optimization identity for `C₀ > 2^α / (1 - α)` (`β = 0`), the realizable periodic tail
regime `0 < C₀ ≤ 2^α / (1 - α)` (`k₀`, unique minimizer `k*`, and closed-form `β`), and the
specialization `α = 1/2` (`β = 16 M / C₀²`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10314.fractionalTorusKernel`,
  `Papers.arxiv_2110_10314.integrable_fractionalTorusKernel`,
  `Papers.arxiv_2110_10314.not_memLp_top_fractionalTorusKernel`,
  `Papers.arxiv_2110_10314.integral_fractionalTorusKernel`,
  `Papers.arxiv_2110_10314.lpNorm_one_fractionalTorusKernel`
* `Papers.arxiv_2110_10314.superlevelSet_fractionalTorusKernel_ae_eq_univ`,
  `Papers.arxiv_2110_10314.setIntegral_superlevelSet_fractionalTorusKernel_of_le`,
  `Papers.arxiv_2110_10314.superlevelSet_fractionalTorusKernel_ae_eq_norm_le`,
  `Papers.arxiv_2110_10314.setIntegral_superlevelSet_fractionalTorusKernel_of_ge`
* `Papers.arxiv_2110_10314.densityBeta_fractionalTorusKernel_of_gt`,
  `Papers.arxiv_2110_10314.densityBetaInf_fractionalTorusKernel_of_gt`,
  `Papers.arxiv_2110_10314.max_densityBeta_fractionalTorusKernel_of_gt`
* `Papers.arxiv_2110_10314.fractionalThresholdK0`,
  `Papers.arxiv_2110_10314.fractionalOptKStar`,
  `Papers.arxiv_2110_10314.fractionalOptBeta`,
  `Papers.arxiv_2110_10314.superlevelThreshold_fractionalTorusKernel`,
  `Papers.arxiv_2110_10314.hasDerivAt_densityBoundQuotient_fractionalOptKStar`,
  `Papers.arxiv_2110_10314.densityBoundQuotient_fractionalOptKStar_lt`,
  `Papers.arxiv_2110_10314.densityBoundQuotient_fractionalOptKStar_le`,
  `Papers.arxiv_2110_10314.densityBoundQuotient_fractionalOptKStar_eq`,
  `Papers.arxiv_2110_10314.densityBeta_fractionalTorusKernel_of_le`
* `Papers.arxiv_2110_10314.fractionalOptBeta_half`,
  `Papers.arxiv_2110_10314.densityBeta_fractionalTorusKernel_half`,
  `Papers.arxiv_2110_10314.max_densityBeta_fractionalTorusKernel_half`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`), Section 4 (``,
  lines 573–651):
  * Kernel `ψ(x) = |x|^{-α}` (`0 < α < 1`) on `𝕋 = (-1/2, 1/2]` and `‖ψ‖₁ = 2^α / (1 - α)`
    (line 588).
  * Case 1 (`C₀ > 2^α / (1 - α)`): abstract optimization evaluation `β = 0` (line 590; periodic
    PDE data always satisfy `C₀ ≤ ‖ψ‖₁`, see `README.md` `## Formalization Notes` §2).
  * Case 2 (`0 < C₀ ≤ 2^α / (1 - α)`): superlevel set `A_k = {x : |x| ≤ k^{-1/α}}`, tail
    integral `2 k^{1 - 1/α} / (1 - α)`, critical threshold `k₀ = (2 / (C₀ (1 - α)))^{α/(1 - α)}`,
    unique minimizer `k* = (2 / (C₀ α (1 - α)))^{α/(1 - α)}` with `dβ/dk(k*) = 0`, and optimal
    value `β = (2 / α)^{α/(1 - α)} M / (C₀ (1 - α))^{1/(1 - α)}` (lines 592–622).
  * Special case `α = 1/2`: `β = 16 M / C₀²` (lines 646–649).

## Formalization notes

* For `X = 𝕋`, `1`-periodicity forces `C₀ ≤ 2^α / (1 - α)` for every periodic datum with
  `0 ≤ ρ₀, 0 ≤ G₀`, so the `Case 1` formulas in Part 3 hold strictly as evaluations of
  `densityBeta` / `densityBetaInf` on free parameters `(M, C₀)` (see `README.md`
  `## Formalization Notes` §2).
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Part 1. Fractional kernel `|x|^{-α}` on `UnitAddCircle` -/

section FractionalKernelDef

/-- Weakly singular fractional interaction kernel `ψ(z) = ‖z‖ ^ (-α)` (vanishing at `z = 0`) on
the periodic domain `UnitAddCircle`. -/
noncomputable def fractionalTorusKernel (α : ℝ) (z : UnitAddCircle) : ℝ :=
  if z = 0 then 0 else ‖z‖ ^ (-α)

theorem fractionalTorusKernel_def (α : ℝ) :
    fractionalTorusKernel α = fun z : UnitAddCircle ↦ if z = 0 then 0 else ‖z‖ ^ (-α) := by
  rfl

@[simp, grind =]
theorem fractionalTorusKernel_apply (α : ℝ) (z : UnitAddCircle) :
    fractionalTorusKernel α z = if z = 0 then 0 else ‖z‖ ^ (-α) := by rfl

/-- Pointwise nonnegativity of `fractionalTorusKernel α` on `UnitAddCircle`. -/
theorem fractionalTorusKernel_nonneg (α : ℝ) (z : UnitAddCircle) :
    0 ≤ fractionalTorusKernel α z := by
  rw [fractionalTorusKernel_apply]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg z) _

private lemma ae_ne_zero_unitAddCircle : ∀ᵐ z : UnitAddCircle ∂volume, z ≠ 0 := by
  rw [ae_iff]; simp

private lemma fractionalTorusKernel_ae_eq (α : ℝ) :
    fractionalTorusKernel α =ᵐ[volume] fun z : UnitAddCircle ↦ ‖z‖ ^ (-α) := by
  filter_upwards [ae_ne_zero_unitAddCircle] with z hz
  simp only [fractionalTorusKernel_apply, hz, ↓reduceIte]

private lemma two_mul_half_rpow_one_sub (α : ℝ) :
    2 * (1 / 2 : ℝ) ^ (1 - α) = (2 : ℝ) ^ α := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
    ← Real.rpow_mul zero_le_two, show (-1 : ℝ) * (1 - α) = α - 1 by ring,
    show (2 : ℝ) * (2 : ℝ) ^ (α - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (α - 1) by norm_num,
    ← Real.rpow_add zero_lt_two, show (1 : ℝ) + (α - 1) = α by ring]

/-- Haar integrability of `fractionalTorusKernel α` on `UnitAddCircle` for `α < 1`. -/
theorem integrable_fractionalTorusKernel {α : ℝ} (hα : α < 1) :
    Integrable (fractionalTorusKernel α) (volume : Measure UnitAddCircle) := by
  obtain ⟨hint, _⟩ :=
    setIntegral_norm_rpow_neg_unitAddCircle (s := α) (r := 1 / 2) hα (by norm_num) le_rfl
  rw [norm_le_half_eq_univ_unitAddCircle, integrableOn_univ] at hint
  exact hint.congr (fractionalTorusKernel_ae_eq α).symm

/-- For `0 < α`, `fractionalTorusKernel α` is unbounded near `0` and fails to lie in
`L^∞(UnitAddCircle)`. -/
theorem not_memLp_top_fractionalTorusKernel {α : ℝ} (hα : 0 < α) :
    ¬ MemLp (fractionalTorusKernel α) ∞ (volume : Measure UnitAddCircle) :=
  not_memLp_top_of_norm_rpow_neg_le_unitAddCircle (c := 1) (s := α) (r₀ := 1 / 2)
    zero_lt_one hα (by norm_num) fun z hz _ ↦ by
      simp only [fractionalTorusKernel_apply, hz, ↓reduceIte, one_mul, le_refl]

/-- Exact total Haar mass `(∫ z : UnitAddCircle, fractionalTorusKernel α z) = 2 ^ α / (1 - α)` for
`α < 1`. -/
theorem integral_fractionalTorusKernel {α : ℝ} (hα : α < 1) :
    (∫ z : UnitAddCircle, fractionalTorusKernel α z) = (2 : ℝ) ^ α / (1 - α) := by
  obtain ⟨_, hval⟩ :=
    setIntegral_norm_rpow_neg_unitAddCircle (s := α) (r := 1 / 2) hα (by norm_num) le_rfl
  rw [norm_le_half_eq_univ_unitAddCircle, setIntegral_univ] at hval
  rw [integral_congr_ae (fractionalTorusKernel_ae_eq α), hval, two_mul_half_rpow_one_sub]

/-- Exact `L¹` norm `lpNorm (fractionalTorusKernel α) 1 volume = 2 ^ α / (1 - α)` for `α < 1`. -/
theorem lpNorm_one_fractionalTorusKernel {α : ℝ} (hα : α < 1) :
    lpNorm (fractionalTorusKernel α) 1 (volume : Measure UnitAddCircle) =
      (2 : ℝ) ^ α / (1 - α) := by
  rw [MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg (integrable_fractionalTorusKernel hα)
    (Filter.Eventually.of_forall (fractionalTorusKernel_nonneg α)),
    integral_fractionalTorusKernel hα]

end FractionalKernelDef

/-! ### Part 2. Superlevel sets and tail integrals of `fractionalTorusKernel` -/

section FractionalSuperlevel

private lemma two_rpow_le_norm_rpow_neg {α : ℝ} (hα : 0 < α) {z : UnitAddCircle} (hz : z ≠ 0) :
    (2 : ℝ) ^ α ≤ ‖z‖ ^ (-α) := by
  have hz_half : ‖z‖ ≤ (1 / 2 : ℝ) := by
    have : z ∈ {w : UnitAddCircle | ‖w‖ ≤ (1 / 2 : ℝ)} := by
      rw [norm_le_half_eq_univ_unitAddCircle]; trivial
    exact this
  have hhalf_eq : (1 / 2 : ℝ) ^ (-α) = (2 : ℝ) ^ α := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (-1 : ℝ) * (-α) = α by ring]
  exact hhalf_eq ▸ Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) hz_half
    (neg_nonpos.mpr hα.le)

/-- For `0 < α` and `k ≤ 2 ^ α`, the superlevel set `{z : UnitAddCircle | k ≤ ψ z}` agrees almost
everywhere with `univ`. -/
theorem superlevelSet_fractionalTorusKernel_ae_eq_univ {α k : ℝ} (hα : 0 < α) (hk : k ≤ 2 ^ α) :
    MeasureTheory.superlevelSet (fractionalTorusKernel α) k =ᵐ[volume]
      (univ : Set UnitAddCircle) := by
  rw [ae_eq_univ]
  filter_upwards [ae_ne_zero_unitAddCircle] with z hz
  rw [MeasureTheory.mem_superlevelSet_iff, fractionalTorusKernel_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hz]
  exact hk.trans (two_rpow_le_norm_rpow_neg hα hz)

/-- For `0 < α < 1` and `k ≤ 2 ^ α`, the superlevel tail integral equals the full `L¹` norm
`2 ^ α / (1 - α)`. -/
theorem setIntegral_superlevelSet_fractionalTorusKernel_of_le {α k : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hk : k ≤ 2 ^ α) :
    (∫ z in MeasureTheory.superlevelSet (fractionalTorusKernel α) k,
      fractionalTorusKernel α z) = (2 : ℝ) ^ α / (1 - α) := by
  rw [setIntegral_congr_set (superlevelSet_fractionalTorusKernel_ae_eq_univ hα₀ hk),
    setIntegral_univ, integral_fractionalTorusKernel hα₁]

/-- For `0 < α` and `2 ^ α ≤ k`, the superlevel set `{z : UnitAddCircle | k ≤ ψ z}` agrees almost
everywhere with the norm ball `{z : UnitAddCircle | ‖z‖ ≤ k ^ (-1 / α)}`. -/
theorem superlevelSet_fractionalTorusKernel_ae_eq_norm_le {α k : ℝ} (hα : 0 < α)
    (hk : (2 : ℝ) ^ α ≤ k) :
    MeasureTheory.superlevelSet (fractionalTorusKernel α) k =ᵐ[volume]
      {z : UnitAddCircle | ‖z‖ ≤ k ^ (-1 / α)} := by
  have hk_pos : 0 < k := (Real.rpow_pos_of_pos zero_lt_two α).trans_le hk
  have hinv1 : (k ^ (-1 / α)) ^ (-α) = k := by
    rw [← Real.rpow_mul hk_pos.le, show (-1 / α) * (-α) = 1 by field_simp [hα.ne'],
      Real.rpow_one]
  filter_upwards [ae_ne_zero_unitAddCircle] with z hz
  refine ⟨fun hmem ↦ ?_, fun hle ↦ ?_⟩
  · rw [MeasureTheory.mem_superlevelSet_iff, fractionalTorusKernel_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hz] at hmem
    have hinv2 : (‖z‖ ^ (-α)) ^ (-1 / α) = ‖z‖ := by
      rw [← Real.rpow_mul (norm_nonneg z), show (-α) * (-1 / α) = 1 by field_simp [hα.ne'],
        Real.rpow_one]
    change ‖z‖ ≤ k ^ (-1 / α)
    rw [← hinv2]
    exact Real.rpow_le_rpow_of_nonpos hk_pos hmem
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  · rw [MeasureTheory.mem_superlevelSet_iff, fractionalTorusKernel_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hz, ← hinv1]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) hle (neg_nonpos.mpr hα.le)

/-- Exact superlevel tail integral `2 * k ^ (1 - 1 / α) / (1 - α)` for `0 < α < 1` and
`2 ^ α ≤ k`. -/
theorem setIntegral_superlevelSet_fractionalTorusKernel_of_ge {α k : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hk : (2 : ℝ) ^ α ≤ k) :
    (∫ z in MeasureTheory.superlevelSet (fractionalTorusKernel α) k,
      fractionalTorusKernel α z) = 2 * k ^ (1 - 1 / α) / (1 - α) := by
  have hk_pos : 0 < k := (Real.rpow_pos_of_pos zero_lt_two α).trans_le hk
  let r : ℝ := k ^ (-1 / α)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hk_pos.le _
  have hr₁ : r ≤ 1 / 2 := by
    have hhalf : ((2 : ℝ) ^ α) ^ (-1 / α) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two, show α * (-1 / α) = -1 by field_simp [hα₀.ne'],
        Real.rpow_neg_one, one_div]
    exact hhalf ▸ Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two α) hk
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα₀.le)
  obtain ⟨_, hval⟩ := setIntegral_norm_rpow_neg_unitAddCircle hα₁ hr₀ hr₁
  have hpow : r ^ (1 - α) = k ^ (1 - 1 / α) := by
    dsimp only [r]
    rw [← Real.rpow_mul hk_pos.le,
      show (-1 / α) * (1 - α) = 1 - 1 / α by field_simp [hα₀.ne']; ring]
  rw [setIntegral_congr_set (superlevelSet_fractionalTorusKernel_ae_eq_norm_le hα₀ hk),
    setIntegral_congr_ae (measurableSet_norm_le_unitAddCircle r)
      (g := fun z : UnitAddCircle ↦ ‖z‖ ^ (-α))
      (by filter_upwards [ae_ne_zero_unitAddCircle] with z hz _
          simp only [fractionalTorusKernel_apply, hz, ↓reduceIte]),
    hval, hpow]

end FractionalSuperlevel

/-! ### Part 3. Case 1: Subcritical-mass regime `C₀ > 2 ^ α / (1 - α)` -/

section CaseOne

/-- Case 1 (`C₀ > 2 ^ α / (1 - α)`): `densityBeta` vanishes identically (`β = 0`). -/
theorem densityBeta_fractionalTorusKernel_of_gt {α M C₀ : ℝ} (hα : α < 1)
    (hC₀ : (2 : ℝ) ^ α / (1 - α) < C₀) :
    densityBeta (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ = 0 :=
  densityBeta_of_lt ((lpNorm_one_fractionalTorusKernel hα).symm ▸ hC₀)

/-- Case 1 (`C₀ > 2 ^ α / (1 - α)` and `0 ≤ M`): `densityBetaInf` vanishes identically (`β = 0`). -/
theorem densityBetaInf_fractionalTorusKernel_of_gt {α M C₀ : ℝ} (hα : α < 1) (hM : 0 ≤ M)
    (hC₀ : (2 : ℝ) ^ α / (1 - α) < C₀) :
    densityBetaInf (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ = 0 :=
  densityBetaInf_eq_zero_of_lt (integrable_fractionalTorusKernel hα)
    (Filter.Eventually.of_forall (fractionalTorusKernel_nonneg α)) hM
    ((lpNorm_one_fractionalTorusKernel hα).symm ▸ hC₀)

/-- Maximum-principle corollary in Case 1: when `C₀ > 2 ^ α / (1 - α)` and `0 ≤ ρ₀Norm`,
`max ρ₀Norm β = ρ₀Norm`. -/
theorem max_densityBeta_fractionalTorusKernel_of_gt {α M C₀ ρ₀Norm : ℝ} (hα : α < 1)
    (hρ : 0 ≤ ρ₀Norm) (hC₀ : (2 : ℝ) ^ α / (1 - α) < C₀) :
    max ρ₀Norm (densityBeta (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀) =
      ρ₀Norm := by
  rw [densityBeta_fractionalTorusKernel_of_gt hα hC₀, max_eq_left hρ]

end CaseOne

/-! ### Part 4. Case 2: Critical threshold `k₀`, minimizer `k*`, and optimal `β` -/

section CaseTwo

/-- Critical superlevel cut height `k₀ = (2 / (C₀ * (1 - α))) ^ (α / (1 - α))` at which the tail
integral of `fractionalTorusKernel α` equals `C₀`. -/
noncomputable def fractionalThresholdK0 (α C₀ : ℝ) : ℝ :=
  (2 / (C₀ * (1 - α))) ^ (α / (1 - α))

theorem fractionalThresholdK0_def (α C₀ : ℝ) :
    fractionalThresholdK0 α C₀ = (2 / (C₀ * (1 - α))) ^ (α / (1 - α)) := by rfl

@[simp, grind =]
theorem fractionalThresholdK0_apply (α C₀ : ℝ) :
    fractionalThresholdK0 α C₀ = (2 / (C₀ * (1 - α))) ^ (α / (1 - α)) := by rfl

/-- Unique interior minimizer `k* = (2 / (C₀ * α * (1 - α))) ^ (α / (1 - α))` of the density
bound quotient for `fractionalTorusKernel α`. -/
noncomputable def fractionalOptKStar (α C₀ : ℝ) : ℝ :=
  (2 / (C₀ * α * (1 - α))) ^ (α / (1 - α))

theorem fractionalOptKStar_def (α C₀ : ℝ) :
    fractionalOptKStar α C₀ = (2 / (C₀ * α * (1 - α))) ^ (α / (1 - α)) := by rfl

@[simp, grind =]
theorem fractionalOptKStar_apply (α C₀ : ℝ) :
    fractionalOptKStar α C₀ = (2 / (C₀ * α * (1 - α))) ^ (α / (1 - α)) := by rfl

/-- Closed-form optimal density bound
`β = (2 / α) ^ (α / (1 - α)) * M / (C₀ * (1 - α)) ^ (1 / (1 - α))` for `fractionalTorusKernel α`. -/
noncomputable def fractionalOptBeta (α M C₀ : ℝ) : ℝ :=
  (2 / α) ^ (α / (1 - α)) * M / (C₀ * (1 - α)) ^ (1 / (1 - α))

theorem fractionalOptBeta_def (α M C₀ : ℝ) :
    fractionalOptBeta α M C₀ =
      (2 / α) ^ (α / (1 - α)) * M / (C₀ * (1 - α)) ^ (1 / (1 - α)) := by rfl

@[simp, grind =]
theorem fractionalOptBeta_apply (α M C₀ : ℝ) :
    fractionalOptBeta α M C₀ =
      (2 / α) ^ (α / (1 - α)) * M / (C₀ * (1 - α)) ^ (1 / (1 - α)) := by rfl

/-- Strict positivity of `fractionalThresholdK0 α C₀` for `α < 1` and `0 < C₀`. -/
theorem fractionalThresholdK0_pos {α C₀ : ℝ} (hα₁ : α < 1) (hC₀ : 0 < C₀) :
    0 < fractionalThresholdK0 α C₀ :=
  Real.rpow_pos_of_pos (div_pos two_pos (mul_pos hC₀ (sub_pos.mpr hα₁))) _

/-- Strict positivity of `fractionalOptKStar α C₀` for `0 < α < 1` and `0 < C₀`. -/
theorem fractionalOptKStar_pos {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hC₀ : 0 < C₀) :
    0 < fractionalOptKStar α C₀ :=
  Real.rpow_pos_of_pos (div_pos two_pos (mul_pos (mul_pos hC₀ hα₀) (sub_pos.mpr hα₁))) _

/-- In Case 2 (`0 < C₀ ≤ 2 ^ α / (1 - α)`), `2 ^ α ≤ fractionalThresholdK0 α C₀`. -/
theorem two_rpow_le_fractionalThresholdK0 {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    (2 : ℝ) ^ α ≤ fractionalThresholdK0 α C₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hprod : C₀ * (1 - α) ≤ (2 : ℝ) ^ α := (le_div_iff₀ h1α).mp hC₀_le
  have hdiv : (2 : ℝ) ^ (1 - α) ≤ 2 / (C₀ * (1 - α)) := by
    have h2 : (2 : ℝ) ^ (1 - α) = 2 / (2 : ℝ) ^ α := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    rw [h2]; exact div_le_div_of_nonneg_left zero_le_two (mul_pos hC₀_pos h1α) hprod
  have hpow : ((2 : ℝ) ^ (1 - α)) ^ (α / (1 - α)) = (2 : ℝ) ^ α := by
    rw [← Real.rpow_mul zero_le_two, show (1 - α) * (α / (1 - α)) = α by field_simp [h1α.ne']]
  rw [fractionalThresholdK0_apply, ← hpow]
  exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) hdiv (div_nonneg hα₀.le h1α.le)

/-- Strict inequality `fractionalThresholdK0 α C₀ < fractionalOptKStar α C₀` for `0 < α < 1` and
`0 < C₀`. -/
theorem fractionalThresholdK0_lt_fractionalOptKStar {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 < C₀) :
    fractionalThresholdK0 α C₀ < fractionalOptKStar α C₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hbase : 2 / (C₀ * (1 - α)) < 2 / (C₀ * α * (1 - α)) := by
    refine div_lt_div_of_pos_left two_pos (mul_pos (mul_pos hC₀ hα₀) h1α) ?_
    nlinarith [mul_pos hC₀ h1α]
  exact Real.rpow_lt_rpow (div_nonneg zero_le_two (mul_nonneg hC₀.le h1α.le)) hbase
    (div_pos hα₀ h1α)

private lemma fractionalThresholdK0_rpow_one_sub_inv {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 < C₀) :
    (fractionalThresholdK0 α C₀) ^ (1 - 1 / α) = C₀ * (1 - α) / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hb : 0 ≤ 2 / (C₀ * (1 - α)) := div_nonneg zero_le_two (mul_nonneg hC₀.le h1α.le)
  rw [fractionalThresholdK0_apply, ← Real.rpow_mul hb,
    show (α / (1 - α)) * (1 - 1 / α) = -1 by field_simp [hα₀.ne', h1α.ne']; ring,
    Real.rpow_neg_one, inv_div]

private lemma fractionalOptKStar_rpow_one_sub_inv {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀ : 0 < C₀) :
    (fractionalOptKStar α C₀) ^ (1 - 1 / α) = C₀ * α * (1 - α) / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hb : 0 ≤ 2 / (C₀ * α * (1 - α)) :=
    div_nonneg zero_le_two (mul_nonneg (mul_nonneg hC₀.le hα₀.le) h1α.le)
  rw [fractionalOptKStar_apply, ← Real.rpow_mul hb,
    show (α / (1 - α)) * (1 - 1 / α) = -1 by field_simp [hα₀.ne', h1α.ne']; ring,
    Real.rpow_neg_one, inv_div]

/-- Exact superlevel tail integral `∫_{ψ ≥ k₀} ψ = C₀` at `k₀ = fractionalThresholdK0 α C₀`. -/
theorem setIntegral_superlevelSet_fractionalThresholdK0 {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    (∫ z in MeasureTheory.superlevelSet (fractionalTorusKernel α) (fractionalThresholdK0 α C₀),
      fractionalTorusKernel α z) = C₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  rw [setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁
    (two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le),
    fractionalThresholdK0_rpow_one_sub_inv hα₀ hα₁ hC₀_pos]
  field_simp [h1α.ne']

/-- Exact admissible cut-height set `(k₀, +∞)` for `fractionalTorusKernel α` in Case 2. -/
theorem admissibleSet_fractionalTorusKernel_eq_Ioi {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    {k : ℝ | 0 ≤ k ∧
      (∫ z in MeasureTheory.superlevelSet (fractionalTorusKernel α) k,
        fractionalTorusKernel α z) < C₀} =
      Ioi (fractionalThresholdK0 α C₀) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hexp_neg : 1 - 1 / α < 0 := by rw [sub_neg, one_lt_div hα₀]; exact hα₁
  have hk₀_pos : 0 < fractionalThresholdK0 α C₀ := fractionalThresholdK0_pos hα₁ hC₀_pos
  have hk₀_ge : (2 : ℝ) ^ α ≤ fractionalThresholdK0 α C₀ :=
    two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le
  ext k
  simp only [Set.mem_ofPred_eq, mem_Ioi]
  rcases le_or_gt k ((2 : ℝ) ^ α) with hk_le | hk_gt
  · rw [setIntegral_superlevelSet_fractionalTorusKernel_of_le hα₀ hα₁ hk_le]
    exact ⟨fun ⟨_, hlt⟩ ↦ absurd hlt (not_lt_of_ge hC₀_le),
      fun hgt ↦ absurd (hk₀_ge.trans_lt hgt) (not_lt_of_ge hk_le)⟩
  · have hk_pos : 0 < k := (Real.rpow_pos_of_pos zero_lt_two α).trans hk_gt
    rw [setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁ hk_gt.le]
    have hC₀_eq : C₀ = 2 * (fractionalThresholdK0 α C₀) ^ (1 - 1 / α) / (1 - α) := by
      rw [fractionalThresholdK0_rpow_one_sub_inv hα₀ hα₁ hC₀_pos]; field_simp [h1α.ne']
    constructor
    · rintro ⟨_, hlt⟩
      rw [hC₀_eq, div_lt_div_iff_of_pos_right h1α, mul_lt_mul_iff_right₀ two_pos] at hlt
      by_contra! hle
      exact not_lt_of_ge
        (Real.rpow_le_rpow_of_nonpos hk_pos hle hexp_neg.le) hlt
    · intro hgt
      refine ⟨hk_pos.le, ?_⟩
      rw [hC₀_eq, div_lt_div_iff_of_pos_right h1α, mul_lt_mul_iff_right₀ two_pos]
      exact Real.rpow_lt_rpow_of_neg hk₀_pos hgt hexp_neg

/-- Exact superlevel cut threshold `superlevelThreshold = fractionalThresholdK0 α C₀` in Case 2. -/
theorem superlevelThreshold_fractionalTorusKernel {α C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    MeasureTheory.superlevelThreshold (volume : Measure UnitAddCircle)
      (fractionalTorusKernel α) C₀ = fractionalThresholdK0 α C₀ := by
  rw [MeasureTheory.superlevelThreshold_def,
    admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le, csInf_Ioi]

/-- Exact derivative of `densityBoundQuotient volume (fractionalTorusKernel α) M C₀` on
`(k₀, +∞)` in Case 2. -/
theorem hasDerivAt_densityBoundQuotient_fractionalTorusKernel {α M C₀ k : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α))
    (hk : k ∈ Ioi (fractionalThresholdK0 α C₀)) :
    HasDerivAt
      (densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀)
      (M * (C₀ - (2 / (α * (1 - α))) * k ^ (1 - 1 / α)) /
        (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α)) ^ 2) k := by
  have hk₀_ge : (2 : ℝ) ^ α ≤ fractionalThresholdK0 α C₀ :=
    two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le
  have hk_gt : fractionalThresholdK0 α C₀ < k := hk
  have hk_pos : 0 < k := (fractionalThresholdK0_pos hα₁ hC₀_pos).trans hk_gt
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hden_pos : 0 < C₀ - 2 * k ^ (1 - 1 / α) / (1 - α) := by
    have hadm :=
      ((Set.ext_iff.mp (admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le) k).mpr
        hk).2
    rw [setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁
      (hk₀_ge.trans hk_gt.le)] at hadm
    exact sub_pos.mpr hadm
  let g : ℝ → ℝ := fun u ↦ M * u / (C₀ - 2 * u ^ (1 - 1 / α) / (1 - α))
  have hpow_deriv : HasDerivAt (fun u : ℝ ↦ u ^ (1 - 1 / α))
      ((1 - 1 / α) * k ^ ((1 - 1 / α) - 1)) k :=
    Real.hasDerivAt_rpow_const (Or.inl hk_pos.ne')
  have hden_deriv : HasDerivAt (fun u : ℝ ↦ C₀ - 2 * u ^ (1 - 1 / α) / (1 - α))
      (-(2 * ((1 - 1 / α) * k ^ ((1 - 1 / α) - 1)) / (1 - α))) k :=
    ((hasDerivAt_const k C₀).sub ((hpow_deriv.const_mul 2).div_const (1 - α))).congr_deriv
      (zero_sub _)
  have hg_deriv : HasDerivAt g
      ((M * 1 * (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α)) -
        (M * k) * (-(2 * ((1 - 1 / α) * k ^ ((1 - 1 / α) - 1)) / (1 - α)))) /
        (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α)) ^ 2) k :=
    ((hasDerivAt_id k).const_mul M).div hden_deriv hden_pos.ne'
  have hcongr : ∀ᶠ u in 𝓝 k,
      densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ u =
        g u := by
    filter_upwards [Ioi_mem_nhds hk_gt] with u hu
    rw [densityBoundQuotient_apply,
      setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁
        (hk₀_ge.trans (le_of_lt hu))]
  refine (hg_deriv.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hkp : k * k ^ ((1 - 1 / α) - 1) = k ^ (1 - 1 / α) := by
    calc
      k * k ^ ((1 - 1 / α) - 1) = k ^ (1 : ℝ) * k ^ ((1 - 1 / α) - 1) := by rw [Real.rpow_one]
      _ = k ^ (1 + ((1 - 1 / α) - 1)) := (Real.rpow_add hk_pos _ _).symm
      _ = k ^ (1 - 1 / α) := by ring_nf
  have hnum : M * 1 * (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α)) -
      (M * k) * (-(2 * ((1 - 1 / α) * k ^ ((1 - 1 / α) - 1)) / (1 - α))) =
      M * (C₀ - (2 / (α * (1 - α))) * k ^ (1 - 1 / α)) := by
    calc
      M * 1 * (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α)) -
          (M * k) * (-(2 * ((1 - 1 / α) * k ^ ((1 - 1 / α) - 1)) / (1 - α)))
        = M * (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α) +
            2 * (1 - 1 / α) * (k * k ^ ((1 - 1 / α) - 1)) / (1 - α)) := by ring
      _ = M * (C₀ - 2 * k ^ (1 - 1 / α) / (1 - α) +
            2 * (1 - 1 / α) * k ^ (1 - 1 / α) / (1 - α)) := by rw [hkp]
      _ = M * (C₀ - (2 / (α * (1 - α))) * k ^ (1 - 1 / α)) := by
            field_simp [hα₀.ne', h1α.ne']; ring
  rw [hnum]

/-- First-order optimality condition `(d/dk)(densityBoundQuotient)(k*) = 0` at
`k* = fractionalOptKStar α C₀`. -/
theorem hasDerivAt_densityBoundQuotient_fractionalOptKStar {α M C₀ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    HasDerivAt
      (densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀)
      0 (fractionalOptKStar α C₀) := by
  have hkstar_mem : fractionalOptKStar α C₀ ∈ Ioi (fractionalThresholdK0 α C₀) :=
    fractionalThresholdK0_lt_fractionalOptKStar hα₀ hα₁ hC₀_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  refine (hasDerivAt_densityBoundQuotient_fractionalTorusKernel hα₀ hα₁ hC₀_pos hC₀_le
    hkstar_mem).congr_deriv ?_
  rw [fractionalOptKStar_rpow_one_sub_inv hα₀ hα₁ hC₀_pos]
  have hzero : C₀ - (2 / (α * (1 - α))) * (C₀ * α * (1 - α) / 2) = 0 := by
    field_simp [hα₀.ne', h1α.ne']; ring
  rw [hzero, mul_zero, zero_div]

/-- Strict global minimality of `k* = fractionalOptKStar α C₀` on `(k₀, +∞)` when `0 < M`. -/
theorem densityBoundQuotient_fractionalOptKStar_lt {α M C₀ k : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hM : 0 < M) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α))
    (hk : k ∈ Ioi (fractionalThresholdK0 α C₀)) (hne : k ≠ fractionalOptKStar α C₀) :
    densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀
        (fractionalOptKStar α C₀) <
      densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ k := by
  let q := densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀
  let k₀ := fractionalThresholdK0 α C₀
  let kstar := fractionalOptKStar α C₀
  have hk₀_pos : 0 < k₀ := fractionalThresholdK0_pos hα₁ hC₀_pos
  have hkstar_pos : 0 < kstar := fractionalOptKStar_pos hα₀ hα₁ hC₀_pos
  have hk₀_lt_kstar : k₀ < kstar := fractionalThresholdK0_lt_fractionalOptKStar hα₀ hα₁ hC₀_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hexp_neg : 1 - 1 / α < 0 := by rw [sub_neg, one_lt_div hα₀]; exact hα₁
  have hC₀_star : C₀ = (2 / (α * (1 - α))) * kstar ^ (1 - 1 / α) := by
    dsimp only [kstar]
    rw [fractionalOptKStar_rpow_one_sub_inv hα₀ hα₁ hC₀_pos]
    field_simp [hα₀.ne', h1α.ne']
  have hderiv : ∀ u ∈ Ioi k₀, HasDerivAt q
      (M * (C₀ - (2 / (α * (1 - α))) * u ^ (1 - 1 / α)) /
        (C₀ - 2 * u ^ (1 - 1 / α) / (1 - α)) ^ 2) u :=
    fun u hu ↦ hasDerivAt_densityBoundQuotient_fractionalTorusKernel hα₀ hα₁ hC₀_pos hC₀_le hu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub := Convex.image_sub_lt_mul_sub_of_deriv_lt (convex_Ioc k₀ kstar)
      (fun u hu ↦ (hderiv u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hderiv u
          (interior_subset (s := Ioc k₀ kstar) hu).1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        rw [(hderiv u hu.1).deriv]
        have hden_sq : 0 < (C₀ - 2 * u ^ (1 - 1 / α) / (1 - α)) ^ 2 := by
          refine sq_pos_of_pos (sub_pos.mpr ?_)
          have hadm :=
            ((Set.ext_iff.mp (admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le)
              u).mpr hu.1).2
          rwa [setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁
            ((two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le).trans hu.1.le)] at hadm
        have hnum_neg : C₀ - (2 / (α * (1 - α))) * u ^ (1 - 1 / α) < 0 := by
          rw [hC₀_star]
          have hpow_lt : kstar ^ (1 - 1 / α) < u ^ (1 - 1 / α) :=
            Real.rpow_lt_rpow_of_neg (hk₀_pos.trans hu.1) hu.2 hexp_neg
          nlinarith [div_pos two_pos (mul_pos hα₀ h1α)]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hM hnum_neg) hden_sq)
      k ⟨hk, hlt.le⟩ kstar ⟨hk₀_lt_kstar, le_rfl⟩ hlt
    simpa [q, kstar, densityBoundQuotient_apply] using hsub
  · have hsub := Convex.mul_sub_lt_image_sub_of_lt_deriv (convex_Ici kstar)
      (fun u hu ↦ (hderiv u (hk₀_lt_kstar.trans_le hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hderiv u
          (hk₀_lt_kstar.trans_le
            (interior_subset (s := Ici kstar) hu))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        rw [(hderiv u (hk₀_lt_kstar.trans hu)).deriv]
        have hden_sq : 0 < (C₀ - 2 * u ^ (1 - 1 / α) / (1 - α)) ^ 2 := by
          refine sq_pos_of_pos (sub_pos.mpr ?_)
          have hu_gt : k₀ < u := hk₀_lt_kstar.trans hu
          have hadm :=
            ((Set.ext_iff.mp (admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le)
              u).mpr hu_gt).2
          rwa [setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁
            ((two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le).trans hu_gt.le)] at hadm
        have hnum_pos : 0 < C₀ - (2 / (α * (1 - α))) * u ^ (1 - 1 / α) := by
          rw [hC₀_star]
          have hpow_lt : u ^ (1 - 1 / α) < kstar ^ (1 - 1 / α) :=
            Real.rpow_lt_rpow_of_neg hkstar_pos hu hexp_neg
          nlinarith [div_pos two_pos (mul_pos hα₀ h1α)]
        exact div_pos (mul_pos hM hnum_pos) hden_sq)
      kstar le_rfl k hgt.le hgt
    simpa [q, kstar, densityBoundQuotient_apply] using hsub

/-- Global minimality of `k* = fractionalOptKStar α C₀` on `(k₀, +∞)` for all `0 ≤ M`. -/
theorem densityBoundQuotient_fractionalOptKStar_le {α M C₀ k : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hM : 0 ≤ M) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α))
    (hk : k ∈ Ioi (fractionalThresholdK0 α C₀)) :
    densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀
        (fractionalOptKStar α C₀) ≤
      densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ k := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · simp [densityBoundQuotient_apply]
  · rcases eq_or_ne k (fractionalOptKStar α C₀) with rfl | hne
    · exact le_rfl
    · exact (densityBoundQuotient_fractionalOptKStar_lt hα₀ hα₁ hM_pos hC₀_pos hC₀_le hk hne).le

/-- Exact value of `densityBoundQuotient` at `k* = fractionalOptKStar α C₀`. -/
theorem densityBoundQuotient_fractionalOptKStar_eq {α M C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀
        (fractionalOptKStar α C₀) =
      fractionalOptBeta α M C₀ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hkstar_ge : (2 : ℝ) ^ α ≤ fractionalOptKStar α C₀ :=
    (two_rpow_le_fractionalThresholdK0 hα₀ hα₁ hC₀_pos hC₀_le).trans
      (fractionalThresholdK0_lt_fractionalOptKStar hα₀ hα₁ hC₀_pos).le
  rw [densityBoundQuotient_apply,
    setIntegral_superlevelSet_fractionalTorusKernel_of_ge hα₀ hα₁ hkstar_ge,
    fractionalOptKStar_rpow_one_sub_inv hα₀ hα₁ hC₀_pos]
  have hden : C₀ - 2 * (C₀ * α * (1 - α) / 2) / (1 - α) = C₀ * (1 - α) := by
    field_simp [h1α.ne']
  rw [hden, fractionalOptKStar_apply, fractionalOptBeta_apply]
  have hsplit : 2 / (C₀ * α * (1 - α)) = (2 / α) * (C₀ * (1 - α))⁻¹ := by
    field_simp [hα₀.ne', hC₀_pos.ne', h1α.ne']
  have hC1α_pos : 0 < C₀ * (1 - α) := mul_pos hC₀_pos h1α
  rw [hsplit, Real.mul_rpow (div_nonneg zero_le_two hα₀.le) (inv_nonneg.mpr hC1α_pos.le),
    Real.inv_rpow hC1α_pos.le]
  have hexp : (C₀ * (1 - α)) ^ (α / (1 - α)) * (C₀ * (1 - α)) =
      (C₀ * (1 - α)) ^ (1 / (1 - α)) := by
    calc
      (C₀ * (1 - α)) ^ (α / (1 - α)) * (C₀ * (1 - α))
        = (C₀ * (1 - α)) ^ (α / (1 - α)) * (C₀ * (1 - α)) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (C₀ * (1 - α)) ^ (α / (1 - α) + 1) := (Real.rpow_add hC1α_pos _ _).symm
      _ = (C₀ * (1 - α)) ^ (1 / (1 - α)) := by congr 1; field_simp [h1α.ne']; ring
  calc
    M * ((2 / α) ^ (α / (1 - α)) * ((C₀ * (1 - α)) ^ (α / (1 - α)))⁻¹) / (C₀ * (1 - α))
      = (2 / α) ^ (α / (1 - α)) * M / ((C₀ * (1 - α)) ^ (α / (1 - α)) * (C₀ * (1 - α))) := by
          field_simp
    _ = (2 / α) ^ (α / (1 - α)) * M / (C₀ * (1 - α)) ^ (1 / (1 - α)) := by rw [hexp]

/-- Case 2 (`0 < C₀ ≤ 2 ^ α / (1 - α)`): exact evaluation of `densityBeta` for
`fractionalTorusKernel α`. -/
theorem densityBeta_fractionalTorusKernel_of_le {α M C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hM : 0 ≤ M) (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ α / (1 - α)) :
    densityBeta (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀ =
      fractionalOptBeta α M C₀ := by
  have hnot_lt : ¬ lpNorm (fractionalTorusKernel α) 1 (volume : Measure UnitAddCircle) < C₀ := by
    rw [lpNorm_one_fractionalTorusKernel hα₁]; exact not_lt_of_ge hC₀_le
  rw [densityBeta_of_not_lt_of_not_memLp_top hnot_lt (not_memLp_top_fractionalTorusKernel hα₀),
    densityBetaInf_def, admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le]
  let q := densityBoundQuotient (volume : Measure UnitAddCircle) (fractionalTorusKernel α) M C₀
  have hkstar_mem : fractionalOptKStar α C₀ ∈ Ioi (fractionalThresholdK0 α C₀) :=
    fractionalThresholdK0_lt_fractionalOptKStar hα₀ hα₁ hC₀_pos
  have hval := densityBoundQuotient_fractionalOptKStar_eq (M := M) hα₀ hα₁ hC₀_pos hC₀_le
  refine le_antisymm ?_ ?_
  · rw [← hval]
    exact csInf_le ⟨0, fun _ ⟨k, hk, heq⟩ ↦ heq ▸
      densityBoundQuotient_nonneg hM
        ((fractionalThresholdK0_pos hα₁ hC₀_pos).trans hk).le
        ((Set.ext_iff.mp (admissibleSet_fractionalTorusKernel_eq_Ioi hα₀ hα₁ hC₀_pos hC₀_le)
          k).mpr hk).2⟩ ⟨fractionalOptKStar α C₀, hkstar_mem, rfl⟩
  · refine le_csInf ⟨q (fractionalOptKStar α C₀), ⟨fractionalOptKStar α C₀, hkstar_mem, rfl⟩⟩ ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [← hval]
    exact densityBoundQuotient_fractionalOptKStar_le hα₀ hα₁ hM hC₀_pos hC₀_le hk

end CaseTwo

/-! ### Part 5. Special case `α = 1 / 2` (`β = 16 M / C₀²`) -/

section HalfPower

/-- Specialization `fractionalOptBeta (1 / 2) M C₀ = 16 * M / C₀ ^ 2` for `0 < C₀`. -/
theorem fractionalOptBeta_half {M C₀ : ℝ} (hC₀ : 0 < C₀) :
    fractionalOptBeta (1 / 2) M C₀ = 16 * M / C₀ ^ 2 := by
  rw [fractionalOptBeta_apply]
  have h1 : (2 / (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) / (1 - 1 / 2 : ℝ)) = 4 := by
    norm_num
  have h2 : (C₀ * (1 - 1 / 2 : ℝ)) ^ (1 / (1 - 1 / 2 : ℝ)) = C₀ ^ 2 / 4 := by
    rw [show (1 / (1 - 1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]; ring
  rw [h1, h2]
  field_simp [hC₀.ne']; ring

/-- Exact density bound `densityBeta = 16 * M / C₀ ^ 2` for `α = 1 / 2` in Case 2. -/
theorem densityBeta_fractionalTorusKernel_half {M C₀ : ℝ} (hM : 0 ≤ M) (hC₀_pos : 0 < C₀)
    (hC₀_le : C₀ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2)) :
    densityBeta (volume : Measure UnitAddCircle) (fractionalTorusKernel (1 / 2)) M C₀ =
      16 * M / C₀ ^ 2 :=
  (densityBeta_fractionalTorusKernel_of_le (by norm_num) (by norm_num) hM hC₀_pos hC₀_le).trans
    (fractionalOptBeta_half hC₀_pos)

/-- Uniform density bound threshold `max ρ₀Norm β = max ρ₀Norm (16 * M / C₀ ^ 2)` for `α = 1 / 2`
in Case 2. -/
theorem max_densityBeta_fractionalTorusKernel_half {M C₀ ρ₀Norm : ℝ} (hM : 0 ≤ M)
    (hC₀_pos : 0 < C₀) (hC₀_le : C₀ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) / (1 - 1 / 2)) :
    max ρ₀Norm
        (densityBeta (volume : Measure UnitAddCircle) (fractionalTorusKernel (1 / 2)) M C₀) =
      max ρ₀Norm (16 * M / C₀ ^ 2) := by
  rw [densityBeta_fractionalTorusKernel_half hM hC₀_pos hC₀_le]

end HalfPower

end Papers.arxiv_2110_10314
