module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_01850.LinearStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Limiting Straight-Line Orbits, Locus $\mathbf{L}$, and Position Exchange Near $\mathbf{DZ}$

Analytical classification of affine (straight-line) solutions $u_*(t) = k_1 t + k_2$ of the scalar
state-dependent delay differential equation $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$
studied by Humphries, Krauskopf, Ruschel, and Sieber (`arXiv:2110.01850v3`), singular-perturbation
rescaling $v(s) = \alpha u(s / \alpha)$ as $\alpha \to 0$, two-branch geometry of the straight-line
locus $\mathbf{L}$, and the relative position exchange between $\mathbf{L}$ and the principal Hopf
curve $\mathbf{H}$ near $\mathbf{DZ} = (1, -1)$ across the critical state-dependence delay
$b = 1 / 3$, formalized under standard Lean axioms.

## Main declarations

* Straight-line consistency equation and non-constant affine orbit classification:
  `isSDDDESol_affine_iff`,
  `straightLineBeta`, `straightLineBeta_def`, `straightLineBeta_apply`,
  `straightLineBeta_zero_delay`, `straightLineBeta_one_left`,
  `straightLineBeta_zero_left`,
  `straightLineSlope`, `straightLineSlope_def`, `straightLineSlope_apply`,
  `straightLineSlope_zero_delay`, `straightLineSlope_one_left`,
  `straightLineSlope_zero_left`, `straightLineSlope_eq_one_add_div`,
  `isSDDDESol_affine_ne_zero_iff`,
  `straightLineSlope_and_lag_monotone_iff`,
  `straightLineSlope_and_lag_monotone_ne_zero_iff`,
  `straightLine_causal_delay_iff`,
  `not_forall_affine_causal_delay_of_ne_zero`.
* Singular-perturbation rescaling and singular $\alpha = 0$ limit:
  `isSDDDESol_iff_singular_rescaled`, `isSDDDESol_iff_singular_rescaled_mul`,
  `singular_limit_unit_slope_sol`.
* Straight-line locus $\mathbf{L}$, printed-inequality discrepancy, and two-branch decomposition:
  `printedStraightLineLocus`, `printedStraightLineLocus_def`,
  `mem_printedStraightLineLocus_iff`,
  `straightLineLocus`, `straightLineLocus_def`, `mem_straightLineLocus_iff`,
  `straightLineLocus_zero`,
  `erratum_printedStraightLineLocus_collapse`,
  `erratum_printedStraightLineLocus_half_witness`,
  `straightLineLocus_eq_union`, `doubleZeroPoint_mem_straightLineLocus`,
  `corner_mem_straightLineLocus`.
* Relative position exchange of $\mathbf{L}$ and $\mathbf{H}$ near $\mathbf{DZ}$ across $b = 1 / 3$:
  `hasDerivAt_straightLineBeta`, `strictMonoOn_straightLineSlopeAtDZ`,
  `straightLineSlopeAtDZ_eq_half_iff`,
  `straightLineBeta_above_hayesLowerBound_of_lt_third`,
  `straightLineBeta_lt_hayesLowerBound_of_third_lt`,
  `straightLineBeta_tangent_and_above_at_third`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`),
  Sections 2.3.3 and 3.2.
- Section 2.3.3 and Eq. (8):
  `isSDDDESol_affine_iff`, `straightLineBeta`, `straightLineSlope`,
  `straightLineSlope_eq_one_add_div`, `isSDDDESol_affine_ne_zero_iff`,
  `straightLineSlope_and_lag_monotone_iff`, `straightLine_causal_delay_iff`,
  `not_forall_affine_causal_delay_of_ne_zero`.
- Eq. (9):
  `isSDDDESol_iff_singular_rescaled`, `isSDDDESol_iff_singular_rescaled_mul`,
  `singular_limit_unit_slope_sol`.
- Eq. (10):
  `printedStraightLineLocus`, `straightLineLocus`, `straightLineLocus_zero`,
  `erratum_printedStraightLineLocus_collapse`,
  `erratum_printedStraightLineLocus_half_witness`, `straightLineLocus_eq_union`,
  `doubleZeroPoint_mem_straightLineLocus`, `corner_mem_straightLineLocus`.
- Section 3.2:
  `hasDerivAt_straightLineBeta`, `strictMonoOn_straightLineSlopeAtDZ`,
  `straightLineSlopeAtDZ_eq_half_iff`,
  `straightLineBeta_above_hayesLowerBound_of_lt_third`,
  `straightLineBeta_lt_hayesLowerBound_of_third_lt`,
  `straightLineBeta_tangent_and_above_at_third`.

See `README.md#formalization-notes` for source formula notes and counterexamples.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter Metric ODE Real Set
open scoped Topology

/-! ### 1. Straight-Line Orbit Consistency and Non-Constant Classification -/

section StraightLineClassification

/-- Substituting the affine ansatz $u(t) = k_1 t + k_2$ into
$u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ is equivalent to the pointwise consistency
identity $k_1 (1 + \beta (1 - k_1 b)) = (k_1 t + k_2) (\alpha + \beta (1 - k_1))$ for all
$t \in \mathbb{R}$. -/
theorem isSDDDESol_affine_iff (α β b k₁ k₂ : ℝ) :
    IsSDDDESol α β b (fun t ↦ k₁ * t + k₂) ↔
      ∀ t : ℝ, k₁ * (1 + β * (1 - k₁ * b)) = (k₁ * t + k₂) * (α + β * (1 - k₁)) := by
  rw [isSDDDESol_iff]
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ k₁ * s + k₂) k₁ t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul k₁).add_const k₂
  constructor
  · intro hsol t
    have heq := (hd t).unique (hsol t)
    linear_combination heq
  · intro hcons t
    refine (hd t).congr_deriv ?_
    linear_combination hcons t

/-- Feedback parameter $\beta_*(\alpha, b) = -(1 - \alpha b) / (1 - b)$ along the non-constant
straight-line solution family for $b \ne 1$. -/
noncomputable def straightLineBeta (α b : ℝ) : ℝ := -(1 - α * b) / (1 - b)

lemma straightLineBeta_def (α b : ℝ) : straightLineBeta α b = -(1 - α * b) / (1 - b) := by rfl

lemma straightLineBeta_apply (α b : ℝ) :
    straightLineBeta α b = -(1 - α * b) / (1 - b) := by rfl

@[simp] theorem straightLineBeta_zero_delay (α : ℝ) :
    straightLineBeta α 0 = -1 := by
  rw [straightLineBeta_def]; ring

/-- At $\alpha = 1$ with $b \ne 1$, `straightLineBeta 1 b` evaluates to $-1$. -/
theorem straightLineBeta_one_left {b : ℝ} (hb : b ≠ 1) :
    straightLineBeta 1 b = -1 := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [straightLineBeta_def]
  field_simp [h1b]

@[simp] theorem straightLineBeta_zero_left (b : ℝ) :
    straightLineBeta 0 b = -1 / (1 - b) := by
  rw [straightLineBeta_def]; ring

/-- Slope $k_*(\alpha, b) = (1 - \alpha) / (1 - \alpha b)$ of the non-constant straight-line
solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$. -/
noncomputable def straightLineSlope (α b : ℝ) : ℝ := (1 - α) / (1 - α * b)

lemma straightLineSlope_def (α b : ℝ) : straightLineSlope α b = (1 - α) / (1 - α * b) := by rfl

lemma straightLineSlope_apply (α b : ℝ) :
    straightLineSlope α b = (1 - α) / (1 - α * b) := by rfl

@[simp] theorem straightLineSlope_zero_delay (α : ℝ) :
    straightLineSlope α 0 = 1 - α := by
  rw [straightLineSlope_def]; ring

/-- At $\alpha = 1$ with $b \ne 1$, `straightLineSlope 1 b` evaluates to $0$. -/
theorem straightLineSlope_one_left {b : ℝ} (hb : b ≠ 1) :
    straightLineSlope 1 b = 0 := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [straightLineSlope_def]
  field_simp [h1b]
  ring

@[simp] theorem straightLineSlope_zero_left (b : ℝ) :
    straightLineSlope 0 b = 1 := by
  rw [straightLineSlope_def]; ring

/-- Algebraic relation $k_*(\alpha, b) = 1 + \alpha / \beta_*(\alpha, b)$ when $b \ne 1$ and
$1 - \alpha b \ne 0$. -/
theorem straightLineSlope_eq_one_add_div {α b : ℝ} (hb : b ≠ 1) (hαb : 1 - α * b ≠ 0) :
    straightLineSlope α b = 1 + α / straightLineBeta α b := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [straightLineSlope_def, straightLineBeta_def]
  have hβ : -(1 - α * b) / (1 - b) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hαb) h1b
  field_simp [h1b, hαb, hβ]
  ring

/-- Complete classification of non-constant affine global solutions $u(t) = k_1 t + k_2$
($k_1 \ne 0$) of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ when $b \ne 1$: such a solution
exists for arbitrary offset $k_2 \in \mathbb{R}$ if and only if $\alpha \ne 1$,
$1 - \alpha b \ne 0$, $\beta = \beta_*(\alpha, b)$, and $k_1 = k_*(\alpha, b)$. -/
theorem isSDDDESol_affine_ne_zero_iff {α β b k₁ : ℝ} (hb : b ≠ 1) (hk₁ : k₁ ≠ 0) (k₂ : ℝ) :
    IsSDDDESol α β b (fun t ↦ k₁ * t + k₂) ↔
      α ≠ 1 ∧ 1 - α * b ≠ 0 ∧ β = straightLineBeta α b ∧ k₁ = straightLineSlope α b := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  rw [isSDDDESol_affine_iff, straightLineBeta_def, straightLineSlope_def]
  constructor
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    have hdiff : k₁ * (α + β * (1 - k₁)) = 0 := by linear_combination h0 - h1
    have he2 : α + β * (1 - k₁) = 0 := (mul_eq_zero.mp hdiff).resolve_left hk₁
    rw [he2, mul_zero] at h0
    have he1 : 1 + β * (1 - k₁ * b) = 0 := (mul_eq_zero.mp h0).resolve_left hk₁
    have hβ_ne : β ≠ 0 := fun hβ0 ↦ by rw [hβ0] at he1; norm_num at he1
    have hlin_β : (1 - α * b) + β * (1 - b) = 0 := by linear_combination he1 - b * he2
    have hαb : 1 - α * b ≠ 0 := by
      intro hzero
      rw [hzero, zero_add] at hlin_β
      exact mul_ne_zero hβ_ne h1b hlin_β
    have hβ_eq : β = -(1 - α * b) / (1 - b) := by
      field_simp [h1b]
      linarith
    have hlin_k₁ : (1 - α * b) * k₁ = 1 - α := by
      linear_combination (1 - b) * he2 + (k₁ - 1) * hlin_β
    have hα1 : α ≠ 1 := fun hα_eq ↦
      mul_ne_zero hαb hk₁ (by linarith [hlin_k₁] : (1 - α * b) * k₁ = 0)
    have hk₁_eq : k₁ = (1 - α) / (1 - α * b) := by
      field_simp [hαb]
      linarith [hlin_k₁]
    exact ⟨hα1, hαb, hβ_eq, hk₁_eq⟩
  · rintro ⟨-, hαb, rfl, rfl⟩ t
    have he1 : 1 + -(1 - α * b) / (1 - b) * (1 - (1 - α) / (1 - α * b) * b) = 0 := by
      field_simp [h1b, hαb]; ring
    have he2 : α + -(1 - α * b) / (1 - b) * (1 - (1 - α) / (1 - α * b)) = 0 := by
      field_simp [h1b, hαb]; ring
    rw [he1, he2, mul_zero, mul_zero]

/-- For $b \in [0, 1)$ and $1 - \alpha b \ne 0$, simultaneous nonnegativity of the straight-line
slope $k_*(\alpha, b) \ge 0$ and the lag-argument derivative
$\frac{d}{dt}(t - 1 - u_*(t - b)) = 1 - k_*(\alpha, b) \ge 0$ holds if and only if
$\alpha \in [0, 1]$. -/
theorem straightLineSlope_and_lag_monotone_iff {α b : ℝ} (hb : b ∈ Set.Ico 0 1)
    (hαb : 1 - α * b ≠ 0) :
    0 ≤ straightLineSlope α b ∧ 0 ≤ 1 - straightLineSlope α b ↔ α ∈ Set.Icc 0 1 := by
  rw [straightLineSlope_def]
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  have h1m : 1 - (1 - α) / (1 - α * b) = α * (1 - b) / (1 - α * b) := by
    field_simp [hαb]; ring
  rw [h1m]
  constructor
  · rintro ⟨hk_nn, hlag_nn⟩
    rcases lt_or_gt_of_ne hαb with hneg | hpos
    · have hα_gt1 : 1 < α := by nlinarith [hb.1, hb.2]
      have hnum_pos : 0 < α * (1 - b) := mul_pos (by linarith) h1b_pos
      have hdiv_neg : α * (1 - b) / (1 - α * b) < 0 := div_neg_of_pos_of_neg hnum_pos hneg
      linarith
    · rw [div_nonneg_iff] at hk_nn hlag_nn
      have hα_le : α ≤ 1 := by
        rcases hk_nn with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
      have hα_nn : 0 ≤ α := by
        rcases hlag_nn with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact nonneg_of_mul_nonneg_left h1 h1b_pos
        · linarith
      exact ⟨hα_nn, hα_le⟩
  · rintro ⟨hα0, hα1⟩
    have hpos : 0 < 1 - α * b := by nlinarith [hb.1, hb.2]
    exact ⟨div_nonneg (by linarith) hpos.le,
      div_nonneg (mul_nonneg hα0 h1b_pos.le) hpos.le⟩

/-- Combined non-degeneracy and monotonicity equivalence for $b \in [0, 1)$: the denominator
$1 - \alpha b$ is nonzero with $0 \le k_*(\alpha, b) \le 1$ if and only if $\alpha \in [0, 1]$. -/
theorem straightLineSlope_and_lag_monotone_ne_zero_iff {α b : ℝ} (hb : b ∈ Set.Ico 0 1) :
    1 - α * b ≠ 0 ∧ 0 ≤ straightLineSlope α b ∧ 0 ≤ 1 - straightLineSlope α b ↔
      α ∈ Set.Icc 0 1 := by
  constructor
  · rintro ⟨hαb, hmono⟩
    exact (straightLineSlope_and_lag_monotone_iff hb hαb).mp hmono
  · intro hα
    have hαb : 1 - α * b ≠ 0 := by
      have hpos : 0 < 1 - α * b := by nlinarith [hα.1, hα.2, hb.1, hb.2]
      exact hpos.ne'
    exact ⟨hαb, (straightLineSlope_and_lag_monotone_iff hb hαb).mpr hα⟩

/-- For $\alpha \in [0, 1)$ and $b \in [0, 1)$, the state-dependent delay
$1 + u_*(t - b) = 1 + (k_*(\alpha, b)(t - b) + k_2)$ along a non-constant straight-line solution is
nonnegative at time $t$ if and only if $t \ge b - (1 + k_2) / k_*(\alpha, b)$. -/
theorem straightLine_causal_delay_iff {α b k₂ t : ℝ} (hα : α ∈ Set.Ico 0 1)
    (hb : b ∈ Set.Ico 0 1) :
    0 ≤ 1 + (straightLineSlope α b * (t - b) + k₂) ↔
      b - (1 + k₂) / straightLineSlope α b ≤ t := by
  have hden : 0 < 1 - α * b := by nlinarith [hα.1, hα.2, hb.1, hb.2]
  have hk_pos : 0 < straightLineSlope α b := by
    rw [straightLineSlope_def]
    exact div_pos (sub_pos.mpr hα.2) hden
  have h1 : b - (1 + k₂) / straightLineSlope α b ≤ t ↔
      b - t ≤ (1 + k₂) / straightLineSlope α b :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, le_div_iff₀ hk_pos]
  have h2 : (b - t) * straightLineSlope α b = -(straightLineSlope α b * (t - b)) := by ring
  rw [h2]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- No non-constant affine function $u(t) = k_1 t + k_2$ ($k_1 \ne 0$) can maintain nonnegative
state-dependent delay $1 + u(t - b) \ge 0$ (nor $1 - u(t - b) \ge 0$) for all $t \in \mathbb{R}$. -/
theorem not_forall_affine_causal_delay_of_ne_zero {k₁ : ℝ} (hk₁ : k₁ ≠ 0) (b k₂ : ℝ) :
    (¬ ∀ t : ℝ, 0 ≤ 1 + (k₁ * (t - b) + k₂)) ∧
      ¬ ∀ t : ℝ, 0 ≤ 1 - (k₁ * (t - b) + k₂) := by
  constructor
  · intro hall
    have hval := hall (b - (k₂ + 2) / k₁)
    have hsimp : k₁ * ((b - (k₂ + 2) / k₁) - b) + k₂ = -2 := by field_simp [hk₁]; ring
    linarith
  · intro hall
    have hval := hall (b + (2 - k₂) / k₁)
    have hsimp : k₁ * ((b + (2 - k₂) / k₁) - b) + k₂ = 2 := by field_simp [hk₁]; ring
    linarith

end StraightLineClassification

/-! ### 2. Singular-Perturbation Rescaling as $\alpha \to 0$ -/

section SingularRescaling

/-- Singular-perturbation rescaling equivalence for $\alpha \ne 0$: setting
$u(t) = v(\alpha t) / \alpha$ transforms $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ into the
singularly perturbed equation $\alpha v'(s) = \alpha v(s) + \beta v(s - \alpha - v(s - \alpha b))$
for all $s \in \mathbb{R}$. -/
theorem isSDDDESol_iff_singular_rescaled {α β b : ℝ} (hα : α ≠ 0) (v : ℝ → ℝ) :
    IsSDDDESol α β b (fun t ↦ v (α * t) / α) ↔
      ∀ s : ℝ, ∃ v' : ℝ, HasDerivAt v v' s ∧
        α * v' = α * v s + β * v (s - α - v (s - α * b)) := by
  rw [isSDDDESol_iff]
  constructor
  · intro hu s
    let u : ℝ → ℝ := fun t ↦ v (α * t) / α
    have hfun : (fun r ↦ α * u (r / α)) = v := by
      ext r
      dsimp only [u]
      rw [mul_div_cancel₀ r hα, mul_div_cancel₀ _ hα]
    have hd_inner : HasDerivAt (fun r : ℝ ↦ r / α) α⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const α⁻¹
    have hd_comp : HasDerivAt (fun r ↦ α * u (r / α))
        (α * ((α * u (s / α) + β * u (s / α - 1 - u (s / α - b))) * α⁻¹)) s :=
      ((Function.comp_def u (fun r : ℝ ↦ r / α)) ▸ (hu (s / α)).comp s hd_inner).const_mul α
    rw [hfun] at hd_comp
    refine ⟨α * u (s / α) + β * u (s / α - 1 - u (s / α - b)), ?_, ?_⟩
    · refine hd_comp.congr_deriv ?_
      calc α * ((α * u (s / α) + β * u (s / α - 1 - u (s / α - b))) * α⁻¹)
        _ = (α * α⁻¹) * (α * u (s / α) + β * u (s / α - 1 - u (s / α - b))) := by ring
        _ = α * u (s / α) + β * u (s / α - 1 - u (s / α - b)) := by
            rw [mul_inv_cancel₀ hα, one_mul]
    · have hus : α * u (s / α) = v s := by
        dsimp only [u]; rw [mul_div_cancel₀ s hα, mul_div_cancel₀ _ hα]
      have husb : u (s / α - b) = v (s - α * b) / α := by
        dsimp only [u]
        have harg : α * (s / α - b) = s - α * b := by field_simp [hα]
        rw [harg]
      have hudel : α * u (s / α - 1 - u (s / α - b)) = v (s - α - v (s - α * b)) := by
        rw [husb]
        dsimp only [u]
        have harg : α * (s / α - 1 - v (s - α * b) / α) = s - α - v (s - α * b) := by
          field_simp [hα]
        rw [harg, mul_div_cancel₀ _ hα]
      calc α * (α * u (s / α) + β * u (s / α - 1 - u (s / α - b)))
        _ = α * (α * u (s / α)) + β * (α * u (s / α - 1 - u (s / α - b))) := by ring
        _ = α * v s + β * v (s - α - v (s - α * b)) := by rw [hus, hudel]
  · intro hv t
    obtain ⟨v', hdv, heq⟩ := hv (α * t)
    have hd_comp : HasDerivAt (fun x ↦ v (α * x)) (v' * α) t :=
      (Function.comp_def v (fun x : ℝ ↦ α * x)) ▸
        hdv.comp t (((hasDerivAt_id t).const_mul α).congr_deriv (mul_one α))
    have hd_u : HasDerivAt (fun x ↦ v (α * x) / α) ((v' * α) / α) t := hd_comp.div_const α
    refine hd_u.congr_deriv ?_
    rw [mul_div_cancel_right₀ v' hα]
    have harg1 : α * t - α * b = α * (t - b) := by ring
    have harg2 : α * t - α - v (α * (t - b)) = α * (t - 1 - v (α * (t - b)) / α) := by
      field_simp [hα]
    rw [harg1, harg2] at heq
    refine mul_left_cancel₀ hα ?_
    calc α * v'
      _ = α * v (α * t) + β * v (α * (t - 1 - v (α * (t - b)) / α)) := heq
      _ = α * (α * (v (α * t) / α) + β * (v (α * (t - 1 - v (α * (t - b)) / α)) / α)) := by
          have h1 : α * (v (α * t) / α) = v (α * t) := mul_div_cancel₀ _ hα
          have h2 : α * (v (α * (t - 1 - v (α * (t - b)) / α)) / α) =
              v (α * (t - 1 - v (α * (t - b)) / α)) := mul_div_cancel₀ _ hα
          linear_combination -α * h1 - β * h2

/-- Companion singular-perturbation equivalence expressed directly in terms of $u$ via
$v(s) = \alpha u(s / \alpha)$ for $\alpha \ne 0$. -/
theorem isSDDDESol_iff_singular_rescaled_mul {α β b : ℝ} (hα : α ≠ 0) (u : ℝ → ℝ) :
    IsSDDDESol α β b u ↔
      ∀ s : ℝ, ∃ v' : ℝ, HasDerivAt (fun r ↦ α * u (r / α)) v' s ∧
        α * v' = α * (α * u (s / α)) +
          β * (α * u ((s - α - α * u ((s - α * b) / α)) / α)) := by
  have hfun : (fun t ↦ (α * u (α * t / α)) / α) = u := by
    ext t
    rw [mul_div_cancel_left₀ t hα, mul_div_cancel_left₀ (u t) hα]
  conv_lhs => rw [← hfun]
  exact isSDDDESol_iff_singular_rescaled hα (fun r ↦ α * u (r / α))

/-- At the singular limit $\alpha = 0$ of the rescaled state-dependent equation
$0 = \beta v(s - v(s))$, the unit-slope straight-line function $v_*(t) = t$ satisfies the reduced
algebraic equation identically for all $\beta, s \in \mathbb{R}$. -/
theorem singular_limit_unit_slope_sol (β s : ℝ) :
    (0 : ℝ) = β * (fun t : ℝ ↦ t) (s - (fun t : ℝ ↦ t) s) := by ring

end SingularRescaling

/-! ### 3. Locus $\mathbf{L}$: Printed-Inequality Discrepancy and Two-Branch Decomposition -/

section StraightLineLocus

/-- Literally printed straight-line locus
$\{(\alpha, \beta) \in \mathbb{R}^2 : \alpha (\beta + (1 - \alpha b)/(1 - b)) = 0,\;
0 \le \alpha \le 1,\; \beta \le -1 / (1 - b)\}$. -/
def printedStraightLineLocus (b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧ p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -1 / (1 - b)}

lemma printedStraightLineLocus_def (b : ℝ) :
    printedStraightLineLocus b =
      {p | p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧
        p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -1 / (1 - b)} := by rfl

@[simp] lemma mem_printedStraightLineLocus_iff {b : ℝ} {p : ℝ × ℝ} :
    p ∈ printedStraightLineLocus b ↔
      p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧
        p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -1 / (1 - b) := by rfl

/-- Repaired straight-line locus
$\mathbf{L} = \{(\alpha, \beta) \in \mathbb{R}^2 : \alpha (\beta + (1 - \alpha b)/(1 - b)) = 0,\;
0 \le \alpha \le 1,\; \beta \le -(1 - \alpha b) / (1 - b)\}$ capturing both the slanted
straight-line branch and the singular $\alpha = 0$ half-line. -/
def straightLineLocus (b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧
    p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -(1 - p.1 * b) / (1 - b)}

lemma straightLineLocus_def (b : ℝ) :
    straightLineLocus b =
      {p | p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧
        p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -(1 - p.1 * b) / (1 - b)} := by rfl

@[simp] lemma mem_straightLineLocus_iff {b : ℝ} {p : ℝ × ℝ} :
    p ∈ straightLineLocus b ↔
      p.1 * (p.2 + (1 - p.1 * b) / (1 - b)) = 0 ∧
        p.1 ∈ Set.Icc 0 1 ∧ p.2 ≤ -(1 - p.1 * b) / (1 - b) := by rfl

/-- At instantaneous state dependence $b = 0$, `straightLineLocus 0` and
`printedStraightLineLocus 0` coincide. -/
@[simp] theorem straightLineLocus_zero :
    straightLineLocus 0 = printedStraightLineLocus 0 := by
  ext p
  simp

/-- **Discrepancy collapse theorem**: for every $b \in (0, 1)$, the inequality
$\beta \le -1 / (1 - b)$ in `printedStraightLineLocus b` eliminates all $\alpha \in (0, 1]$ along
$\beta = -(1 - \alpha b) / (1 - b)$, collapsing `printedStraightLineLocus b` to the vertical
half-line $\{\alpha = 0,\; \beta \le -1 / (1 - b)\}$. -/
theorem erratum_printedStraightLineLocus_collapse {b : ℝ} (hb : b ∈ Set.Ioo 0 1) :
    printedStraightLineLocus b = {p | p.1 = 0 ∧ p.2 ≤ -1 / (1 - b)} := by
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  ext p
  simp only [mem_printedStraightLineLocus_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmul, hα, hβ⟩
    refine ⟨?_, hβ⟩
    rcases mul_eq_zero.mp hmul with hα0 | hline
    · exact hα0
    · have h1 : p.2 * (1 - b) ≤ -1 := (le_div_iff₀ h1b_pos).mp hβ
      have h2 : p.2 * (1 - b) + (1 - p.1 * b) = 0 := by
        field_simp [h1b_pos.ne'] at hline
        linarith
      nlinarith [hb.1, hα.1]
  · rintro ⟨hα0, hβ⟩
    rw [hα0]
    exact ⟨by ring, ⟨le_rfl, zero_le_one⟩, hβ⟩

/-- **Concrete discrepancy counterexample at $b = 1 / 2$**: for $(\alpha, \beta) = (1 / 2, -3 / 2)$
(satisfying $\alpha + \beta = -1 < 0$ and $b = 1 / 2 \in (0, 1)$), $u_*(t) = \frac{2}{3} t$ is a
genuine non-constant straight-line solution of $u'(t) = \alpha u(t) + \beta u(t - 1 - u(t - b))$ and
$(1 / 2, -3 / 2)$ belongs to `straightLineLocus (1 / 2)` whereas $(1 / 2, -3 / 2)$ does not belong
to `printedStraightLineLocus (1 / 2)`. -/
theorem erratum_printedStraightLineLocus_half_witness :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
      (1 / 2 : ℝ) + (-3 / 2 : ℝ) < 0 ∧
      IsSDDDESol (1 / 2) (-3 / 2) (1 / 2) (fun t ↦ (2 / 3 : ℝ) * t) ∧
      ((1 / 2 : ℝ), (-3 / 2 : ℝ)) ∈ straightLineLocus (1 / 2) ∧
      ((1 / 2 : ℝ), (-3 / 2 : ℝ)) ∉ printedStraightLineLocus (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · have hsol := (isSDDDESol_affine_iff (1 / 2) (-3 / 2) (1 / 2) (2 / 3) 0).mpr fun t ↦ by ring
    simpa only [add_zero] using hsol
  · rw [mem_straightLineLocus_iff]
    norm_num
  · rw [mem_printedStraightLineLocus_iff]
    norm_num

/-- Two-branch decomposition of `straightLineLocus b` for $b \ne 1$ into the slanted straight-line
segment $\{(\alpha, \beta_*(\alpha, b)) : \alpha \in [0, 1]\}$ and the vertical singular half-line
$\{(0, \beta) : \beta \le -1 / (1 - b)\}$. -/
theorem straightLineLocus_eq_union {b : ℝ} (_hb : b ≠ 1) :
    straightLineLocus b =
      (fun α ↦ (α, straightLineBeta α b)) '' Set.Icc 0 1 ∪
        {p | p.1 = 0 ∧ p.2 ≤ -1 / (1 - b)} := by
  ext p
  simp only [mem_straightLineLocus_iff, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmul, hα, hβ⟩
    rcases mul_eq_zero.mp hmul with hα0 | hline
    · right
      rw [hα0] at hβ
      exact ⟨hα0, by simpa [neg_div] using hβ⟩
    · left
      refine ⟨p.1, hα, Prod.ext rfl ?_⟩
      dsimp only
      rw [straightLineBeta_def, neg_div]
      linarith
  · rintro (⟨α, hα, rfl⟩ | ⟨hα0, hβ⟩)
    · rw [straightLineBeta_def]
      exact ⟨by ring, hα, le_rfl⟩
    · rw [hα0]
      exact ⟨by ring, ⟨le_rfl, zero_le_one⟩, by simpa [neg_div] using hβ⟩

/-- For $b \in [0, 1)$, the double-zero bifurcation point $\mathbf{DZ} = (1, -1)$ lies on
`straightLineLocus b`. -/
theorem doubleZeroPoint_mem_straightLineLocus {b : ℝ} (hb : b ∈ Set.Ico 0 1) :
    doubleZeroPoint ∈ straightLineLocus b := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.2.ne'
  rw [mem_straightLineLocus_iff, doubleZeroPoint_fst, doubleZeroPoint_snd]
  have hquot1 : (1 - 1 * b) / (1 - b) = 1 := by field_simp [h1b]
  have hquot2 : -(1 - 1 * b) / (1 - b) = -1 := by field_simp [h1b]
  rw [hquot1, hquot2]
  norm_num

/-- For $b \ne 1$, the corner point $(0, -1 / (1 - b))$ lies in the intersection of the slanted
straight-line segment and the vertical singular half-line of `straightLineLocus b`. -/
theorem corner_mem_straightLineLocus {b : ℝ} (_hb : b ≠ 1) :
    ((0 : ℝ), -1 / (1 - b)) ∈
      (fun α ↦ (α, straightLineBeta α b)) '' Set.Icc 0 1 ∩
        {p | p.1 = 0 ∧ p.2 ≤ -1 / (1 - b)} := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨rfl, le_rfl⟩⟩
  simp only [straightLineBeta_zero_left]

end StraightLineLocus

/-! ### 4. Relative Position Exchange of $\mathbf{L}$ and $\mathbf{H}$ Near $\mathbf{DZ}$ -/

section PositionExchangeNearDZ

/-- For $b \ne 1$, the derivative of $\alpha \mapsto \beta_*(\alpha, b)$ with respect to $\alpha$
equals the straight-line locus slope $b / (1 - b)$. -/
theorem hasDerivAt_straightLineBeta (α : ℝ) {b : ℝ} (_hb : b ≠ 1) :
    HasDerivAt (fun a ↦ straightLineBeta a b) (b / (1 - b)) α := by
  have hd1 : HasDerivAt (fun a : ℝ ↦ 1 - a * b) (0 - 1 * b) α :=
    (hasDerivAt_const α (1 : ℝ)).sub ((hasDerivAt_id α).mul_const b)
  have hd : HasDerivAt (fun a : ℝ ↦ -(1 - a * b) / (1 - b)) (-(0 - 1 * b) / (1 - b)) α :=
    hd1.fun_neg.div_const (1 - b)
  exact (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ straightLineBeta_def a b)).congr_deriv (by ring)

/-- The slope $b \mapsto b / (1 - b)$ of the slanted segment of $\mathbf{L}$ is strictly increasing
on $[0, 1)$. -/
theorem strictMonoOn_straightLineSlopeAtDZ :
    StrictMonoOn (fun b : ℝ ↦ b / (1 - b)) (Set.Ico 0 1) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  have h1 : 0 < 1 - b₁ := sub_pos.mpr hb₁.2
  have h2 : 0 < 1 - b₂ := sub_pos.mpr hb₂.2
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- For $b \ne 1$, the slope $b / (1 - b)$ of $\mathbf{L}$ equals the tangent slope $1 / 2$ of the
principal Hopf curve $\mathbf{H}$ at $\mathbf{DZ}$ if and only if $b = 1 / 3$. -/
theorem straightLineSlopeAtDZ_eq_half_iff {b : ℝ} (hb : b ≠ 1) :
    b / (1 - b) = 1 / 2 ↔ b = 1 / 3 := by
  have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  constructor
  · intro h
    field_simp [h1b] at h
    linarith
  · rintro rfl
    norm_num

private lemma straightLineBeta_third_asymptotics :
    Tendsto (fun α ↦ (straightLineBeta α (1 / 3) - hayesLowerBound α) / (1 - α))
      (𝓝[<] 1) (𝓝 0) ∧
      ∃ δ ∈ Set.Ioo 0 1, ∀ α ∈ Set.Ioo (1 - δ) 1,
        hayesLowerBound α < straightLineBeta α (1 / 3) := by
  obtain ⟨C, hC_pos, htaylor⟩ := exists_hayesHopfCurve_taylor_four
  let θ_max : ℝ := min (1 / 2) (1 / (360 * (C + 1)))
  have hθ_max_pos : 0 < θ_max := lt_min (by norm_num) (by positivity)
  have hcont1 : ContinuousWithinAt hayesTheta (Set.Iic 1) 1 :=
    continuousOn_hayesTheta 1 le_rfl
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont1.eventually (Iio_mem_nhds (by rw [hayesTheta_one]; exact hθ_max_pos)))
  let δ : ℝ := min (1 / 2) (r / 2)
  have hδ_mem : δ ∈ Set.Ioo 0 1 :=
    ⟨lt_min (by norm_num) (half_pos hr_pos), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hquartic : ∀ α ∈ Set.Ioo (1 - δ) 1,
      hayesLowerBound α < straightLineBeta α (1 / 3) ∧
        |(straightLineBeta α (1 / 3) - hayesLowerBound α) / (1 - α)| ≤
          6 * hayesTheta α ^ 2 := by
    intro α hα
    let θ : ℝ := hayesTheta α
    have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := hayesTheta_mem_Ioo hα.2
    have hθ_pos : 0 < θ := hθ_Ioo.1
    have hdist : α ∈ Metric.ball 1 r ∩ Set.Iic 1 := by
      refine ⟨?_, hα.2.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hα.2)]
      have hd2 : δ ≤ r / 2 := min_le_right _ _
      linarith [hα.1]
    have hθ_lt_max : θ < θ_max := hr_ball hdist
    have hθ_lt_half : θ < 1 / 2 := hθ_lt_max.trans_le (min_le_left _ _)
    have hθ_lt_C : θ < 1 / (360 * (C + 1)) := hθ_lt_max.trans_le (min_le_right _ _)
    have hCθ : C * θ ≤ 1 / 360 := by
      have hmul : θ * (360 * (C + 1)) < 1 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 360 * (C + 1))).mp hθ_lt_C
      nlinarith [hθ_pos]
    rcases htaylor θ ⟨by linarith, by linarith⟩ with ⟨hE1_raw, hE2_raw⟩
    rw [hayesHopfCurve_hayesTheta hα.2, abs_of_pos hθ_pos] at hE1_raw hE2_raw
    dsimp only at hE1_raw hE2_raw
    let E₁ : ℝ := α - (1 - θ ^ 2 / 3 - θ ^ 4 / 45)
    let E₂ : ℝ := hayesLowerBound α - (-1 - θ ^ 2 / 6 - 7 * θ ^ 4 / 360)
    have hθ4_pos : 0 < θ ^ 4 := pow_pos hθ_pos 4
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
    have hθ5_le : θ ^ 5 ≤ θ ^ 4 := by
      calc θ ^ 5 = θ ^ 4 * θ := by ring
        _ ≤ θ ^ 4 * 1 := by gcongr; linarith
        _ = θ ^ 4 := mul_one _
    have hCθ6 : C * θ ^ 6 ≤ θ ^ 4 / 360 := by
      calc C * θ ^ 6 = (C * θ) * θ ^ 5 := by ring
        _ ≤ (1 / 360) * θ ^ 4 := mul_le_mul hCθ hθ5_le (pow_nonneg hθ_pos.le 5) (by norm_num)
        _ = θ ^ 4 / 360 := by ring
    have hE1 : -(θ ^ 4 / 360) ≤ E₁ ∧ E₁ ≤ θ ^ 4 / 360 := abs_le.mp (hE1_raw.trans hCθ6)
    have hE2 : -(θ ^ 4 / 360) ≤ E₂ ∧ E₂ ≤ θ ^ 4 / 360 := abs_le.mp (hE2_raw.trans hCθ6)
    have hdiff_eq : straightLineBeta α (1 / 3) - hayesLowerBound α =
        θ ^ 4 / 120 + E₁ / 2 - E₂ := by
      rw [straightLineBeta_def]
      dsimp only [E₁, E₂]
      ring
    have hdiff_pos : 0 < straightLineBeta α (1 / 3) - hayesLowerBound α := by
      rw [hdiff_eq]
      linarith [hE1.1, hE2.2, hθ4_pos]
    have hdiff_up : straightLineBeta α (1 / 3) - hayesLowerBound α ≤ θ ^ 4 := by
      rw [hdiff_eq]
      linarith [hE1.2, hE2.1, hθ4_pos]
    have h1mα_ge : θ ^ 2 / 6 ≤ 1 - α := by
      have hθ4_le : θ ^ 4 ≤ θ ^ 2 / 4 := by
        calc θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
          _ ≤ θ ^ 2 * ((1 / 2 : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hθ_lt_half.le) hθ2_pos.le
          _ = θ ^ 2 / 4 := by ring
      have hexp : 1 - α = θ ^ 2 / 3 + θ ^ 4 / 45 - E₁ := by dsimp only [E₁]; ring
      rw [hexp]
      linarith [hE1.2, hθ4_pos]
    refine ⟨sub_pos.mp hdiff_pos, ?_⟩
    rw [abs_div, abs_of_pos hdiff_pos, abs_of_pos (sub_pos.mpr hα.2)]
    rw [div_le_iff₀ (sub_pos.mpr hα.2)]
    calc straightLineBeta α (1 / 3) - hayesLowerBound α
      _ ≤ θ ^ 4 := hdiff_up
      _ = 6 * θ ^ 2 * (θ ^ 2 / 6) := by ring
      _ ≤ 6 * θ ^ 2 * (1 - α) :=
          mul_le_mul_of_nonneg_left h1mα_ge (by positivity)
  refine ⟨?_, δ, hδ_mem, fun α hα ↦ (hquartic α hα).1⟩
  have hθ_tend : Tendsto hayesTheta (𝓝[<] 1) (𝓝 0) := by
    simpa only [hayesTheta_one] using
      hcont1.tendsto.mono_left (nhdsWithin_mono 1 fun _ hx ↦ le_of_lt hx)
  have hsq_tend : Tendsto (fun α ↦ 6 * hayesTheta α ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hθ_tend.pow 2).const_mul 6
  refine squeeze_zero_norm' ?_ hsq_tend
  filter_upwards [Ioo_mem_nhdsLT (by linarith [hδ_mem.1] : 1 - δ < 1)] with α hα
  rw [Real.norm_eq_abs]
  exact (hquartic α hα).2

/-- For $b \in [0, 1 / 3)$, the straight-line segment $(\alpha, \beta_*(\alpha, b))$ lies strictly
above the principal Hopf curve $\mathbf{H}$ and inside `linearStabilityRegion` for all $\alpha < 1$
sufficiently close to $1$. -/
theorem straightLineBeta_above_hayesLowerBound_of_lt_third {b : ℝ}
    (hb : b ∈ Set.Ico 0 (1 / 3)) :
    ∃ δ ∈ Set.Ioo 0 1, ∀ α ∈ Set.Ioo (1 - δ) 1,
      hayesLowerBound α < straightLineBeta α b ∧
        (α, straightLineBeta α b) ∈ linearStabilityRegion := by
  obtain ⟨δ, hδ_mem, habove_third⟩ := straightLineBeta_third_asymptotics.2
  have h1b_pos : 0 < 1 - b := by linarith [hb.2]
  refine ⟨δ, hδ_mem, fun α hα ↦ ?_⟩
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hgt_third : straightLineBeta α (1 / 3) ≤ straightLineBeta α b := by
    have hdiff : straightLineBeta α b - straightLineBeta α (1 / 3) =
        (1 - 3 * b) * (1 - α) / (2 * (1 - b)) := by
      rw [straightLineBeta_def, straightLineBeta_def]
      field_simp [h1b_pos.ne']
      ring
    have hnn : 0 ≤ (1 - 3 * b) * (1 - α) / (2 * (1 - b)) :=
      div_nonneg (mul_nonneg (by linarith [hb.2]) h1mα_pos.le) (by positivity)
    linarith
  have hlow : hayesLowerBound α < straightLineBeta α b :=
    (habove_third α hα).trans_le hgt_third
  have hup : straightLineBeta α b < -α := by
    have hdiff : -α - straightLineBeta α b = (1 - α) / (1 - b) := by
      rw [straightLineBeta_def]
      field_simp [h1b_pos.ne']
      ring
    have hpos : 0 < (1 - α) / (1 - b) := div_pos h1mα_pos h1b_pos
    linarith
  exact ⟨hlow, mem_linearStabilityRegion_iff.mpr ⟨hα.2, hlow, hup⟩⟩

/-- For $b \in (1 / 3, 1)$, the straight-line segment $(\alpha, \beta_*(\alpha, b))$ lies strictly
below the principal Hopf curve $\mathbf{H}$ for all $\alpha < 1$ sufficiently close to $1$. -/
theorem straightLineBeta_lt_hayesLowerBound_of_third_lt {b : ℝ}
    (hb : b ∈ Set.Ioo (1 / 3) 1) :
    ∃ δ ∈ Set.Ioo 0 1, ∀ α ∈ Set.Ioo (1 - δ) 1,
      straightLineBeta α b < hayesLowerBound α := by
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb.2
  let κ : ℝ := (3 * b - 1) / (2 * (1 - b))
  have hκ_pos : 0 < κ := div_pos (by linarith [hb.1]) (by positivity)
  have htend_third := straightLineBeta_third_asymptotics.1
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend_third.eventually (Iio_mem_nhds hκ_pos))
  let δ : ℝ := min (1 / 2) (r / 2)
  have hδ_mem : δ ∈ Set.Ioo 0 1 :=
    ⟨lt_min (by norm_num) (half_pos hr_pos), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨δ, hδ_mem, fun α hα ↦ ?_⟩
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα.2
  have hmem : α ∈ Metric.ball 1 r ∩ Set.Iio 1 := by
    refine ⟨?_, hα.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hα.2)]
    have hd2 : δ ≤ r / 2 := min_le_right _ _
    linarith [hα.1]
  have hquot_lt : (straightLineBeta α (1 / 3) - hayesLowerBound α) / (1 - α) < κ := hr_ball hmem
  have hnum_lt : straightLineBeta α (1 / 3) - hayesLowerBound α < κ * (1 - α) :=
    (div_lt_iff₀ h1mα_pos).mp hquot_lt
  have hshift : straightLineBeta α (1 / 3) - straightLineBeta α b = κ * (1 - α) := by
    rw [straightLineBeta_def, straightLineBeta_def]
    dsimp only [κ]
    field_simp [h1b_pos.ne']
    ring
  linarith

/-- At the critical state-dependence delay $b = 1 / 3$, the straight-line segment
$\beta_*(\alpha, 1 / 3)$ is tangent to the principal Hopf curve $\mathbf{H}$ as $\alpha \to 1^-$ and
still lies strictly above $\mathbf{H}$ (by $+\theta^4 / 120 + O(\theta^6)$) for $\alpha < 1$ close
to $1$. -/
theorem straightLineBeta_tangent_and_above_at_third :
    Tendsto (fun α ↦ (straightLineBeta α (1 / 3) - hayesLowerBound α) / (1 - α))
      (𝓝[<] 1) (𝓝 0) ∧
      ∃ δ ∈ Set.Ioo 0 1, ∀ α ∈ Set.Ioo (1 - δ) 1,
        hayesLowerBound α < straightLineBeta α (1 / 3) :=
  straightLineBeta_third_asymptotics

end PositionExchangeNearDZ

end Papers.arxiv_2110_01850
