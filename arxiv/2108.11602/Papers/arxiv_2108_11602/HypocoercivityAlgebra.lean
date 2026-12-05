module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ModeOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Modewise Hypocoercivity Algebra, Weighted Integration by Parts, and Static Dissipation

Mode-by-mode hypocoercivity parameters, time-weighted quadratic functional, coercivity estimates,
weighted integration-by-parts identities via rational spatial saturation, stream-function
commutators, static generator derivative identities, the five-term dissipation decomposition,
repaired dissipation inequalities, and static counterexample witnesses on `ModeL2` under standard
Lean axioms (`arXiv:2108.11602`).

## Main declarations and source correspondence

- Parameters `\eqref{condizioni}` (ll. 193–197): `hypoAlpha`, `hypoBeta`, `hypoGamma`,
  `SatisfiesHypoParamConds`, `satisfiesHypoParamConds_of_lt`,
  `SatisfiesHypoParamConds.thirty_six_mul_beta_lt_alpha`
- Functional `\eqref{functional}` and coercivity `(200)`, `(292)`, `(296)` (ll. 188–201, 288–298):
  `modeGradNormSq`, `modeStreamGradDxNormSq`, `modeCrossInner`, `modeHypoFunctional`,
  `abs_two_mul_beta_modeCrossInner_le`, `modeHypoFunctional_ge_intermediate`,
  `modeHypoFunctional_ge_coercive`, `modeHypoFunctional_modeConj_of_domain`
- Weighted IBP, commutators `(334)`–`(338)`, and Prop. 2.3 (`\label{derivat}`, `(271)`–`(280)`):
  `two_mul_re_inner_modeDerivY_mul_of_contDiff_bounded`, `memModeY_modeDerivY`,
  `inner_modeDerivY_modeMulY`, `two_mul_re_inner_modeDerivY_modeMulY`,
  `inner_modeMulY2_modeDerivY2`, `two_mul_re_inner_modeMulY2_modeMulY_modeDerivY`,
  `mode_commutator_stream_eq`, `modeStreamGradDxNormSq_le`, `inner_modeStreamGrad_eq`,
  `static_deriv_norm_sq`, `static_deriv_grad_sq`, `static_deriv_cross`,
  `static_deriv_weight_stream`, `static_deriv_modeHypoFunctional`
- Five-term split `(301)`–`(344)`, Theorem 2.1 (`\label{thm hypo}`, `(204)`, `(234)`), and errata
  repairs/counterexamples: `modeHypoTermI1`–`modeHypoTermI5`, `modeHypoDerivRHS`,
  `modeHypoDerivRHS_eq_sum_I`, `modeHypoTermI1_le`–`modeHypoTermI5_le_repaired`,
  `modeHypoDerivRHS_le` (fixing missing $\nu$ in `(204)`), `modeChirpedGaussian`,
  `modeHypoTermI4_gt_unrepaired` ($\alpha - 16\beta$ vs $\alpha - 4\beta$ in `(330)`),
  `modeHypoTermI5_gt_undivided` ($1/3$ factor in `(342)`).
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

/-! ### 1. Hypocoercivity Parameters -/

/-- Quadratic hypocoercivity weight $\alpha(\varepsilon) = \varepsilon^2$. -/
def hypoAlpha (ε : ℝ) : ℝ := ε ^ 2
lemma hypoAlpha_def : hypoAlpha = fun ε : ℝ ↦ ε ^ 2 := by rfl
@[simp, grind =] theorem hypoAlpha_apply (ε : ℝ) : hypoAlpha ε = ε ^ 2 := by rfl
/-- Cubic hypocoercivity cross-weight $\beta(\varepsilon) = \varepsilon^3$. -/
def hypoBeta (ε : ℝ) : ℝ := ε ^ 3
lemma hypoBeta_def : hypoBeta = fun ε : ℝ ↦ ε ^ 3 := by rfl
@[simp, grind =] theorem hypoBeta_apply (ε : ℝ) : hypoBeta ε = ε ^ 3 := by rfl
/-- Quartic hypocoercivity moment-stream weight $\gamma(\varepsilon) = 16 \varepsilon^4$. -/
def hypoGamma (ε : ℝ) : ℝ := 16 * ε ^ 4
lemma hypoGamma_def : hypoGamma = fun ε : ℝ ↦ 16 * ε ^ 4 := by rfl
@[simp, grind =] theorem hypoGamma_apply (ε : ℝ) : hypoGamma ε = 16 * ε ^ 4 := by rfl

/-- Admissibility conditions on the hypocoercivity parameters $(\alpha, \beta, \gamma)$. -/
def SatisfiesHypoParamConds (α β γ : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧ 0 < γ ∧ α < 1 / 2 ∧ 16 * β ^ 2 ≤ α * γ ∧
    2 * α ^ 2 < β ∧ β < (1 / 4) * α ∧ 9 * γ < 4 * β
@[simp, grind =] lemma satisfiesHypoParamConds_iff (α β γ : ℝ) :
    SatisfiesHypoParamConds α β γ ↔ 0 < α ∧ 0 < β ∧ 0 < γ ∧ α < 1 / 2 ∧ 16 * β ^ 2 ≤ α * γ ∧
      2 * α ^ 2 < β ∧ β < (1 / 4) * α ∧ 9 * γ < 4 * β := by rfl

/-- Every $\varepsilon \in (0, 1/36)$ gives admissible $(\alpha,\beta,\gamma)$. -/
theorem satisfiesHypoParamConds_of_lt {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 36) :
    SatisfiesHypoParamConds (hypoAlpha ε) (hypoBeta ε) (hypoGamma ε) := by
  rw [satisfiesHypoParamConds_iff, hypoAlpha_apply, hypoBeta_apply, hypoGamma_apply]
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε3 : 0 < ε ^ 3 := by positivity
  exact ⟨hε2, hε3, by positivity, by nlinarith, by ring_nf; exact le_rfl,
    by nlinarith, by nlinarith, by nlinarith⟩

/-- Any admissible parameter triple $(\alpha, \beta, \gamma)$ satisfies $36 \beta < \alpha$. -/
theorem SatisfiesHypoParamConds.thirty_six_mul_beta_lt_alpha {α β γ : ℝ}
    (h : SatisfiesHypoParamConds α β γ) : 36 * β < α := by
  rw [satisfiesHypoParamConds_iff] at h; obtain ⟨hα, hβ, _, _, h16, _, _, h9⟩ := h
  have hstep : 144 * β ^ 2 < 4 * α * β := calc
    144 * β ^ 2 = 9 * (16 * β ^ 2) := by ring
    _ ≤ 9 * (α * γ) := by linarith
    _ = α * (9 * γ) := by ring
    _ < α * (4 * β) := mul_lt_mul_of_pos_left h9 hα
    _ = 4 * α * β := by ring
  nlinarith

/-- Any admissible parameter triple $(\alpha, \beta, \gamma)$ satisfies $16 \beta < \alpha$. -/
theorem SatisfiesHypoParamConds.sixteen_mul_beta_lt_alpha {α β γ : ℝ}
    (h : SatisfiesHypoParamConds α β γ) : 16 * β < α := by
  have h36 := h.thirty_six_mul_beta_lt_alpha; rw [satisfiesHypoParamConds_iff] at h; linarith

/-! ### 2. Modewise Hypocoercivity Functional and Coercivity -/

/-- Modewise squared gradient norm $\|\nabla_j w\|^2 = j^2 \|w\|^2 + \|\partial_y w\|^2$. -/
def modeGradNormSq (j : ℤ) (w : ModeL2) : ℝ := (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2
lemma modeGradNormSq_def (j : ℤ) (w : ModeL2) :
    modeGradNormSq j w = (j : ℝ) ^ 2 * ‖w‖ ^ 2 + ‖modeDerivY w‖ ^ 2 := by rfl
@[simp] theorem modeGradNormSq_zero (j : ℤ) : modeGradNormSq j 0 = 0 := by
  simp [modeGradNormSq_def]
@[simp] theorem modeGradNormSq_zero_mode (w : ModeL2) :
    modeGradNormSq 0 w = ‖modeDerivY w‖ ^ 2 := by simp [modeGradNormSq_def]
theorem modeGradNormSq_nonneg (j : ℤ) (w : ModeL2) : 0 ≤ modeGradNormSq j w := by
  rw [modeGradNormSq_def]; positivity
theorem modeGradNormSq_modeConj {j : ℤ} {w : ModeL2} (hw : MemModeH1 w) :
    modeGradNormSq (-j) (modeConj w) = modeGradNormSq j w := by
  rw [modeGradNormSq_def, modeGradNormSq_def, modeDerivY_modeConj hw]; simp

/-- Modewise squared norm of $\nabla_j \partial_x \psi_j$. -/
def modeStreamGradDxNormSq (j : ℤ) (w : ModeL2) : ℝ :=
  (j : ℝ) ^ 2 * (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2)
lemma modeStreamGradDxNormSq_def (j : ℤ) (w : ModeL2) :
    modeStreamGradDxNormSq j w =
      (j : ℝ) ^ 2 * (‖modeStreamDx j w‖ ^ 2 + ‖modeStreamDy j w‖ ^ 2) := by rfl
@[simp] theorem modeStreamGradDxNormSq_zero (j : ℤ) : modeStreamGradDxNormSq j 0 = 0 := by
  simp [modeStreamGradDxNormSq_def]
@[simp] theorem modeStreamGradDxNormSq_zero_mode (w : ModeL2) :
    modeStreamGradDxNormSq 0 w = 0 := by simp [modeStreamGradDxNormSq_def]
theorem modeStreamGradDxNormSq_nonneg (j : ℤ) (w : ModeL2) : 0 ≤ modeStreamGradDxNormSq j w := by
  rw [modeStreamGradDxNormSq_def]; positivity
theorem modeStreamGradDxNormSq_le_norm_sq (j : ℤ) (w : ModeL2) :
    modeStreamGradDxNormSq j w ≤ ‖w‖ ^ 2 := by
  by_cases hj : j = 0; · subst hj; simp
  · rw [modeStreamGradDxNormSq_def]; exact norm_modeStreamGrad_sq_le hj w
theorem modeStreamGradDxNormSq_modeConj (j : ℤ) (w : ModeL2) :
    modeStreamGradDxNormSq (-j) (modeConj w) = modeStreamGradDxNormSq j w := by
  rw [modeStreamGradDxNormSq_def, modeStreamGradDxNormSq_def, modeStreamDx_modeConj, neg_neg,
    modeStreamDy_neg_mode, modeStreamDy_modeConj]; simp

/-- Modewise cross inner product $\mathrm{Re}\,\langle \partial_y w, i j y w \rangle$. -/
def modeCrossInner (j : ℤ) (w : ModeL2) : ℝ :=
  (⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re
lemma modeCrossInner_def (j : ℤ) (w : ModeL2) :
    modeCrossInner j w = (⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re := by rfl
@[simp] theorem modeCrossInner_zero (j : ℤ) : modeCrossInner j 0 = 0 := by
  simp [modeCrossInner_def]
@[simp] theorem modeCrossInner_zero_mode (w : ModeL2) : modeCrossInner 0 w = 0 := by
  simp [modeCrossInner_def]
private lemma norm_I_mul_intCast_smul (j : ℤ) (u : ModeL2) :
    ‖(Complex.I * (j : ℂ)) • u‖ = |(j : ℝ)| * ‖u‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]

/-- Cauchy–Schwarz bound $|\mathrm{modeCrossInner}\;j\;w| \le \|\partial_y w\| |j| \|y w\|$. -/
theorem abs_modeCrossInner_le (j : ℤ) (w : ModeL2) :
    |modeCrossInner j w| ≤ ‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖) := by
  rw [modeCrossInner_def, ← norm_I_mul_intCast_smul]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
theorem modeCrossInner_modeConj {j : ℤ} {w : ModeL2} (hw : MemModeH1 w)
    (hy : j ≠ 0 → MemModeY w) : modeCrossInner (-j) (modeConj w) = modeCrossInner j w := by
  by_cases hj : j = 0; · subst hj; simp
  · rw [modeCrossInner_def, modeCrossInner_def, modeDerivY_modeConj hw, modeMulY_modeConj (hy hj)]
    have hsmul : (Complex.I * ((-j : ℤ) : ℂ)) • modeConj (modeMulY w) =
        modeConj ((Complex.I * (j : ℂ)) • modeMulY w) := by rw [modeConj_smul_complex]; simp
    rw [hsmul, inner_modeConj, ← inner_conj_symm, Complex.conj_re]

/-- Time-weighted hypocoercivity functional on horizontal mode $j \in \mathbb{Z}$. -/
def modeHypoFunctional (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  (1 / 2) * ‖w‖ ^ 2 + (1 / 2) * α * ν * t * modeGradNormSq j w +
    2 * β * ν * t ^ 2 * modeCrossInner j w +
    (1 / 2) * γ * ν * t ^ 3 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w)
lemma modeHypoFunctional_def (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoFunctional α β γ ν t j w =
      (1 / 2) * ‖w‖ ^ 2 + (1 / 2) * α * ν * t * modeGradNormSq j w +
        2 * β * ν * t ^ 2 * modeCrossInner j w +
        (1 / 2) * γ * ν * t ^ 3 *
          ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by rfl
@[simp] theorem modeHypoFunctional_zero_time (α β γ ν : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoFunctional α β γ ν 0 j w = (1 / 2) * ‖w‖ ^ 2 := by simp [modeHypoFunctional_def]
@[simp] theorem modeHypoFunctional_zero (α β γ ν t : ℝ) (j : ℤ) :
    modeHypoFunctional α β γ ν t j 0 = 0 := by simp [modeHypoFunctional_def]

/-- Young inequality bound on the cross term $2\beta t^2 \mathrm{modeCrossInner}$. -/
theorem abs_two_mul_beta_modeCrossInner_le {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (j : ℤ) (w : ModeL2) :
    |2 * β * t ^ 2 * modeCrossInner j w| ≤ (α * t / 4) * ‖modeDerivY w‖ ^ 2 +
      (4 * β ^ 2 * t ^ 3 / α) * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) := by
  have h1 : |2 * β * t ^ 2 * modeCrossInner j w| ≤
      2 * β * t ^ 2 * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_modeCrossInner_le j w) (by positivity)
  have hsq : 0 ≤ t * (α * ‖modeDerivY w‖ - 4 * β * t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 :=
    mul_nonneg ht (sq_nonneg _)
  have hdiff : 4 * α * ((α * t / 4) * ‖modeDerivY w‖ ^ 2 +
      (4 * β ^ 2 * t ^ 3 / α) * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * t ^ 2 * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖))) =
      t * (α * ‖modeDerivY w‖ - 4 * β * t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 := by
    field_simp [hα.ne']
    linear_combination -16 * β ^ 2 * t ^ 3 * ‖modeMulY w‖ ^ 2 * sq_abs (j : ℝ)
  exact h1.trans (by nlinarith)

/-- Intermediate lower bound on `modeHypoFunctional` prior to $16\beta^2 \le \alpha\gamma$. -/
theorem modeHypoFunctional_ge_intermediate {α β γ ν t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) :
    modeHypoFunctional α β γ ν t j w ≥
      (1 / 2) * ‖w‖ ^ 2 + (1 / 4) * α * ν * t * modeGradNormSq j w +
        (1 / 2) * (γ - 8 * β ^ 2 / α) * ν * t ^ 3 *
          ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by
  have habs := mul_le_mul_of_nonneg_left (abs_two_mul_beta_modeCrossInner_le hα hβ ht j w) hν
  have hneg := neg_abs_le (2 * β * t ^ 2 * modeCrossInner j w)
  rw [show 4 * β ^ 2 * t ^ 3 / α = 4 * (β ^ 2 / α) * t ^ 3 by ring] at habs
  have hcross : -(ν * ((α * t / 4) * ‖modeDerivY w‖ ^ 2 +
      (4 * (β ^ 2 / α) * t ^ 3) * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2))) ≤
      2 * β * ν * t ^ 2 * modeCrossInner j w := by nlinarith
  have hβ2α : 0 ≤ (β ^ 2 / α) * ν * t ^ 3 * modeStreamGradDxNormSq j w := by
    have := modeStreamGradDxNormSq_nonneg j w; positivity
  have hgrad_extra : 0 ≤ (1 / 4) * α * ν * t * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by positivity
  rw [modeHypoFunctional_def, modeGradNormSq_def, show 8 * β ^ 2 / α = 8 * (β ^ 2 / α) by ring]
  linarith

/-- Coercivity lower bound for `modeHypoFunctional` under `SatisfiesHypoParamConds`. -/
theorem modeHypoFunctional_ge_coercive {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) :
    modeHypoFunctional α β γ ν t j w ≥
      (1 / 2) * ‖w‖ ^ 2 + (1 / 4) * α * ν * t * modeGradNormSq j w +
        (1 / 4) * γ * ν * t ^ 3 *
          ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨hα, hβ, _, _, h16, _, _, _⟩ := hcond
  have hint := modeHypoFunctional_ge_intermediate (γ := γ) hα hβ.le hν ht j w
  have hγ : γ / 2 ≤ γ - 8 * β ^ 2 / α := by
    rw [le_sub_iff_add_le, div_add_div _ _ two_ne_zero hα.ne', div_le_iff₀ (by positivity)]
    linarith
  have hnonneg : 0 ≤ ν * t ^ 3 *
      ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by
    have := modeStreamGradDxNormSq_nonneg j w; positivity
  linarith [mul_le_mul_of_nonneg_right hγ hnonneg]

/-- Conjugation symmetry of `modeHypoFunctional` between modes $j$ and $-j$. -/
theorem modeHypoFunctional_modeConj (α β γ ν t : ℝ) {j : ℤ} {w : ModeL2}
    (hw : MemModeH1 w) (hy : j ≠ 0 → MemModeY w) :
    modeHypoFunctional α β γ ν t (-j) (modeConj w) = modeHypoFunctional α β γ ν t j w := by
  have hy_norm : ((-j : ℤ) : ℝ) ^ 2 * ‖modeMulY (modeConj w)‖ ^ 2 =
      (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
    by_cases hj : j = 0; · subst hj; simp
    · rw [modeMulY_modeConj (hy hj)]; simp
  rw [modeHypoFunctional_def, modeHypoFunctional_def, norm_modeConj, modeGradNormSq_modeConj hw,
    modeCrossInner_modeConj hw hy, hy_norm, modeStreamGradDxNormSq_modeConj]

/-- Conjugation symmetry of `modeHypoFunctional` on `MemModePoiseuilleDomain j`. -/
theorem modeHypoFunctional_modeConj_of_domain (α β γ ν t : ℝ) {j : ℤ} {w : ModeL2}
    (hw : MemModePoiseuilleDomain j w) :
    modeHypoFunctional α β γ ν t (-j) (modeConj w) = modeHypoFunctional α β γ ν t j w :=
  modeHypoFunctional_modeConj α β γ ν t (memModeH1_of_memModeH2 hw.1)
    (fun hj ↦ memModeY_of_memModeY2 (hw.2 hj))

/-! ### 3. Weighted Integration by Parts, Stream Commutators, and Static Generator Identities -/

private lemma re_inner_comm (u v : ModeL2) : (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := by
  rw [← inner_conj_symm v, Complex.conj_re]
private lemma inner_eq_integral_real_mul (u v φv : ModeL2) {φ : ℝ → ℝ}
    (hφv : (φv : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (φ y : ℂ) * v y) :
    ⟪u, φv⟫_ℂ = ∫ y : ℝ, ((φ y : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae (hφv.mono fun y hy ↦ ?_)
  dsimp only; rw [hy, RCLike.inner_apply, RCLike.inner_apply]; ring
private def modeMulBounded (χ : ℝ → ℝ) (hχ : Continuous χ) {M : ℝ}
    (hM : ∀ y : ℝ, |χ y| ≤ M) (w : ModeL2) : ModeL2 :=
  (memLp_ofReal_mul_of_bounded hχ.aestronglyMeasurable hM w).toLp _
private lemma coeFn_modeMulBounded (χ : ℝ → ℝ) (hχ : Continuous χ) {M : ℝ}
    (hM : ∀ y : ℝ, |χ y| ≤ M) (w : ModeL2) :
    (modeMulBounded χ hχ hM w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * w y :=
  (memLp_ofReal_mul_of_bounded hχ.aestronglyMeasurable hM w).coeFn_toLp
private lemma inner_modeDerivY_mul_of_contDiff_bounded {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ_bdd : ∃ M : ℝ, ∀ y : ℝ, |χ y| ≤ M ∧ |deriv χ y| ≤ M) {u v χv χdv : ModeL2}
    (hu : MemModeH1 u) (hv : MemModeH1 v)
    (hχv : (χv : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * v y)
    (hχdv : (χdv : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * modeDerivY v y) :
    ⟪modeDerivY u, χv⟫_ℂ + ⟪u, χdv⟫_ℂ = -∫ y : ℝ, ((deriv χ y : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ := by
  obtain ⟨hχv_h1, hdχv⟩ := memModeH1_mul_of_contDiff_bounded hχ hχ_bdd hv hχv
  have hint1 := (L2.integrable_inner (𝕜 := ℂ) u (modeDerivY χv)).neg
  have hint2 := L2.integrable_inner (𝕜 := ℂ) u χdv
  rw [inner_modeDerivY_left hu hχv_h1, L2.inner_def u (modeDerivY χv), L2.inner_def u χdv,
    ← integral_neg]
  change (∫ y : ℝ, (-fun a ↦ ⟪u a, modeDerivY χv a⟫_ℂ) y) + ∫ y : ℝ, ⟪u y, χdv y⟫_ℂ = _
  rw [← integral_add hint1 hint2, ← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [hdχv, hχdv] with y h1 h2
  dsimp only [Pi.neg_apply, Pi.add_apply]; rw [h1, h2]; simp only [RCLike.inner_apply]; ring
/-- Integration-by-parts identity for $u \in H^1(\mathbb{R})$ against a bounded $C^1$ real
multiplier $\chi$. -/
theorem two_mul_re_inner_modeDerivY_mul_of_contDiff_bounded {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ_bdd : ∃ M : ℝ, ∀ y : ℝ, |χ y| ≤ M ∧ |deriv χ y| ≤ M) {u χu : ModeL2}
    (hu : MemModeH1 u) (hχu : (χu : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ (χ y : ℂ) * u y) :
    2 * (⟪modeDerivY u, χu⟫_ℂ).re = -∫ y : ℝ, deriv χ y * ‖u y‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hχ_bdd
  let χdu := modeMulBounded χ hχ.continuous (fun y ↦ (hM y).1) (modeDerivY u)
  have hχdu := coeFn_modeMulBounded χ hχ.continuous (fun y ↦ (hM y).1) (modeDerivY u)
  have hibp := inner_modeDerivY_mul_of_contDiff_bounded hχ ⟨M, hM⟩ hu hu hχu hχdu
  have hsymm : ⟪u, χdu⟫_ℂ = starRingEnd ℂ ⟪modeDerivY u, χu⟫_ℂ := by
    rw [inner_conj_symm, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hχdu, hχu] with y h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  have hre := congrArg Complex.re hibp
  rw [hsymm, Complex.add_re, Complex.conj_re, Complex.neg_re] at hre
  have huu := L2.integrable_inner (𝕜 := ℂ) u u
  have hint_c : Integrable (fun y : ℝ ↦ ((deriv χ y : ℝ) : ℂ) * ⟪u y, u y⟫_ℂ) volume :=
    (huu.norm.const_mul M).mono'
      (((Complex.continuous_ofReal.comp (hχ.continuous_deriv le_rfl)).aestronglyMeasurable).mul
        huu.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM y).2 (norm_nonneg _))
  have hre_int : (∫ y : ℝ, ((deriv χ y : ℝ) : ℂ) * ⟪u y, u y⟫_ℂ).re =
      ∫ y : ℝ, deriv χ y * ‖u y‖ ^ 2 := by
    change Complex.reCLM (∫ y : ℝ, ((deriv χ y : ℝ) : ℂ) * ⟪u y, u y⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]; norm_cast
  linarith
private def satY (n : ℕ) (y : ℝ) : ℝ := y / (1 + (y / ((n : ℝ) + 1)) ^ 2)
private lemma satY_denom_ge_one (n : ℕ) (y : ℝ) : 1 ≤ 1 + (y / ((n : ℝ) + 1)) ^ 2 :=
  le_add_of_nonneg_right (sq_nonneg _)
private lemma satY_denom_pos (n : ℕ) (y : ℝ) : 0 < 1 + (y / ((n : ℝ) + 1)) ^ 2 :=
  lt_of_lt_of_le zero_lt_one (satY_denom_ge_one n y)
private lemma contDiff_satY (n : ℕ) : ContDiff ℝ 1 (satY n) := by
  unfold satY
  exact contDiff_id.div (contDiff_const.add ((contDiff_id.div_const ((n : ℝ) + 1)).pow 2))
    fun y ↦ (satY_denom_pos n y).ne'
private lemma hasDerivAt_satY (n : ℕ) (y : ℝ) :
    HasDerivAt (satY n)
      ((1 - (y / ((n : ℝ) + 1)) ^ 2) / (1 + (y / ((n : ℝ) + 1)) ^ 2) ^ 2) y := by
  set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
  have hden : 0 < 1 + (y / R) ^ 2 := satY_denom_pos n y
  have hd_in : HasDerivAt (fun z : ℝ ↦ 1 + (z / R) ^ 2) (2 * (y / R) * (1 / R)) y :=
    ((((hasDerivAt_id' y).div_const R).pow 2).const_add (1 : ℝ)).congr_deriv (by simp [pow_one])
  exact (((hasDerivAt_id' y).div hd_in hden.ne').congr_of_eventuallyEq
    (.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hR.ne', hden.ne']; ring)
private lemma deriv_satY (n : ℕ) (y : ℝ) :
    deriv (satY n) y = (1 - (y / ((n : ℝ) + 1)) ^ 2) / (1 + (y / ((n : ℝ) + 1)) ^ 2) ^ 2 :=
  (hasDerivAt_satY n y).deriv
private lemma abs_satY_le_abs (n : ℕ) (y : ℝ) : |satY n y| ≤ |y| := by
  unfold satY; rw [abs_div, abs_of_pos (satY_denom_pos n y)]
  exact div_le_self (abs_nonneg y) (satY_denom_ge_one n y)
private lemma abs_satY_le_bound (n : ℕ) (y : ℝ) : |satY n y| ≤ (n : ℝ) + 1 := by
  set R : ℝ := (n : ℝ) + 1; have hR : 0 < R := by positivity
  unfold satY; change |y / (1 + (y / R) ^ 2)| ≤ R
  rw [abs_div, abs_of_pos (satY_denom_pos n y), div_le_iff₀ (satY_denom_pos n y)]
  have hs : |y / R| ≤ 1 + (y / R) ^ 2 := by nlinarith [sq_nonneg (|y / R| - 1), sq_abs (y / R)]
  have hy : |y| = R * |y / R| := by rw [abs_div, abs_of_pos hR, mul_div_cancel₀ _ hR.ne']
  nlinarith
private lemma abs_deriv_satY_le_one (n : ℕ) (y : ℝ) : |deriv (satY n) y| ≤ 1 := by
  have hpos : 0 < (1 + (y / ((n : ℝ) + 1)) ^ 2) ^ 2 := pow_pos (satY_denom_pos n y) 2
  rw [deriv_satY, abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg (y / ((n : ℝ) + 1))]
private lemma satY_bounded (n : ℕ) :
    ∃ M : ℝ, ∀ y : ℝ, |satY n y| ≤ M ∧ |deriv (satY n) y| ≤ M :=
  ⟨(n : ℝ) + 1, fun y ↦ ⟨abs_satY_le_bound n y,
    (abs_deriv_satY_le_one n y).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩
private lemma tendsto_satY_sq_div (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (y / ((n : ℝ) + 1)) ^ 2) atTop (nhds (0 ^ 2)) :=
  (tendsto_const_nhds.div_atTop
    (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)).pow 2
private lemma tendsto_satY (y : ℝ) : Tendsto (fun n : ℕ ↦ satY n y) atTop (nhds y) := by
  nth_rw 2 [show y = y / (1 + 0 ^ 2) by ring]
  exact (((tendsto_const_nhds (x := y)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_satY_sq_div y)) (by norm_num)).congr
    fun _ ↦ rfl)
private lemma tendsto_deriv_satY (y : ℝ) :
    Tendsto (fun n : ℕ ↦ deriv (satY n) y) atTop (nhds 1) := by
  rw [show (1 : ℝ) = (1 - 0 ^ 2) / (1 + 0 ^ 2) ^ 2 by norm_num]
  exact ((((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_satY_sq_div y)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_satY_sq_div y)).pow 2) (by norm_num)).congr
    fun n ↦ (deriv_satY n y).symm)
private lemma integrable_norm_mul_norm (u v : ModeL2) :
    Integrable (fun y : ℝ ↦ ‖u y‖ * ‖v y‖) volume :=
  (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
private lemma integrable_sq_norm_mode (w : ModeL2) :
    Integrable (fun y : ℝ ↦ ‖w y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
private lemma norm_sq_mode_eq_integral (w : ModeL2) : ‖w‖ ^ 2 = ∫ y : ℝ, ‖w y‖ ^ 2 := by
  have h := L2.integrable_inner (𝕜 := ℂ) w w
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w, L2.inner_def]
  change Complex.reCLM (∫ y : ℝ, ⟪w y, w y⟫_ℂ) = _; rw [← Complex.reCLM.integral_comp_comm h]
  exact integral_congr_ae (.of_forall fun y ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (w y))
private lemma tendsto_integral_real_mul_complex {α : ℕ → ℝ → ℝ} {α₀ g : ℝ → ℝ} {F : ℝ → ℂ}
    (hα_cont : ∀ n : ℕ, Continuous (α n)) (hF_meas : AEStronglyMeasurable F volume)
    (hg_int : Integrable (fun y : ℝ ↦ g y * ‖F y‖) volume)
    (hdom : ∀ n : ℕ, ∀ᵐ y ∂volume, |α n y| * ‖F y‖ ≤ g y * ‖F y‖)
    (hlim : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ α n y) atTop (nhds (α₀ y))) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, ((α n y : ℝ) : ℂ) * F y) atTop
      (nhds (∫ y : ℝ, ((α₀ y : ℝ) : ℂ) * F y)) := by
  refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ g y * ‖F y‖)
    (fun n ↦ ((Complex.continuous_ofReal.comp (hα_cont n)).aestronglyMeasurable).mul hF_meas)
    hg_int (fun n ↦ ?_) (.of_forall fun y ↦ ?_)
  · filter_upwards [hdom n] with y hy; rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact ((Complex.continuous_ofReal.tendsto (α₀ y)).comp (hlim y)).mul tendsto_const_nhds
private lemma tendsto_inner_satY_right (u : ModeL2) {v : ModeL2} (hv : MemModeY v) :
    Tendsto (fun n : ℕ ↦ ⟪u,
        modeMulBounded (satY n) (contDiff_satY n).continuous (abs_satY_le_bound n) v⟫_ℂ)
      atTop (nhds ⟪u, modeMulY v⟫_ℂ) := by
  have huv := L2.integrable_inner (𝕜 := ℂ) u v
  simp_rw [inner_eq_integral_real_mul u v _
    (coeFn_modeMulBounded (satY _) (contDiff_satY _).continuous (abs_satY_le_bound _) v),
    inner_eq_integral_real_mul u v _ (coeFn_modeMulY hv)]
  refine tendsto_integral_real_mul_complex (fun n ↦ (contDiff_satY n).continuous)
    huv.aestronglyMeasurable
    ((integrable_norm_mul_norm u (modeMulY v)).mono'
      (continuous_abs.aestronglyMeasurable.mul huv.aestronglyMeasurable.norm) ?_)
    (fun n ↦ .of_forall fun y ↦ mul_le_mul_of_nonneg_right (abs_satY_le_abs n y) (norm_nonneg _))
    tendsto_satY
  filter_upwards [coeFn_modeMulY hv] with y hy
  rw [Real.norm_of_nonneg (by positivity), hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_inner_le_norm (𝕜 := ℂ) (u y) (v y), abs_nonneg y]
private lemma tendsto_integral_deriv_satY_sq_norm (w : ModeL2) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, deriv (satY n) y * ‖w y‖ ^ 2) atTop (nhds (‖w‖ ^ 2)) := by
  rw [norm_sq_mode_eq_integral w]
  refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ ‖w y‖ ^ 2)
    (fun n ↦ (((contDiff_satY n).continuous_deriv le_rfl).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable w).norm.pow 2))
    (integrable_sq_norm_mode w) (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w y‖)]
    exact (mul_le_mul_of_nonneg_right (abs_deriv_satY_le_one n y) (sq_nonneg _)).trans_eq
      (one_mul _)
  · simpa using (tendsto_deriv_satY y).mul tendsto_const_nhds
private lemma deriv_satY_sq (n : ℕ) (y : ℝ) :
    deriv (fun z : ℝ ↦ satY n z ^ 2) y = 2 * satY n y * deriv (satY n) y := by
  have hd : HasDerivAt (fun z : ℝ ↦ satY n z ^ 2) (2 * satY n y ^ 1 * deriv (satY n) y) y := by
    rw [deriv_satY]; exact (hasDerivAt_satY n y).pow 2
  simpa using hd.deriv
private lemma abs_satY_sq_le_bound (n : ℕ) (y : ℝ) :
    |satY n y ^ 2| ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_satY_le_bound n y) 2, sq_nonneg ((n : ℝ) + 1)]
private lemma satY_sq_bounded (n : ℕ) :
    ∃ M : ℝ, ∀ y : ℝ, |satY n y ^ 2| ≤ M ∧ |deriv (fun z : ℝ ↦ satY n z ^ 2) y| ≤ M := by
  set R : ℝ := (n : ℝ) + 1; have hR1 : 1 ≤ R := by dsimp [R]; linarith
  refine ⟨2 * R ^ 2, fun y ↦ ⟨abs_satY_sq_le_bound n y, ?_⟩⟩
  rw [deriv_satY_sq, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
  have hprod : |satY n y| * |deriv (satY n) y| ≤ R * 1 :=
    mul_le_mul (abs_satY_le_bound n y) (abs_deriv_satY_le_one n y) (abs_nonneg _) (by positivity)
  nlinarith
private lemma integrable_satY_sq_norm (u : ModeL2) (n : ℕ) :
    Integrable (fun y : ℝ ↦ satY n y ^ 2 * ‖u y‖ ^ 2) volume :=
  ((integrable_sq_norm_mode u).const_mul (2 * ((n : ℝ) + 1) ^ 2)).mono'
    ((((contDiff_satY n).pow 2).continuous.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable u).norm.pow 2)) (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (abs_satY_sq_le_bound n y)) (sq_nonneg _))
private lemma ibp_satY_sq {w : ModeL2} (hw2 : MemModeH2 w) (n : ℕ) :
    ⟪modeDerivY2 w, modeMulBounded (fun z ↦ satY n z ^ 2)
        ((contDiff_satY n).pow 2).continuous (abs_satY_sq_le_bound n) w⟫_ℂ +
      ((∫ y : ℝ, satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2 : ℝ) : ℂ) =
      -∫ y : ℝ, ((2 * satY n y * deriv (satY n) y : ℝ) : ℂ) * ⟪modeDerivY w y, w y⟫_ℂ := by
  have ⟨hw1, hdw1⟩ := memModeH2_iff_memModeH1_modeDerivY.mp hw2
  let hc := ((contDiff_satY n).pow 2).continuous; let hM := abs_satY_sq_le_bound n
  have hibp := inner_modeDerivY_mul_of_contDiff_bounded ((contDiff_satY n).pow 2)
    (satY_sq_bounded n) hdw1 hw1 (coeFn_modeMulBounded (fun z ↦ satY n z ^ 2) hc hM w)
    (coeFn_modeMulBounded (fun z ↦ satY n z ^ 2) hc hM (modeDerivY w))
  rw [← modeDerivY2_eq_modeDerivY_modeDerivY hw2] at hibp
  have hmid : ⟪modeDerivY w, modeMulBounded (fun z ↦ satY n z ^ 2) hc hM (modeDerivY w)⟫_ℂ =
      ((∫ y : ℝ, satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]; change _ = Complex.ofRealCLM (∫ y : ℝ, satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2)
    rw [← Complex.ofRealCLM.integral_comp_comm (integrable_satY_sq_norm (modeDerivY w) n)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modeMulBounded (fun z ↦ satY n z ^ 2) hc hM (modeDerivY w)] with y hy
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    rw [hy, ← smul_eq_mul, inner_smul_right_eq_smul, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]; push_cast; ring
  rw [hmid] at hibp; refine hibp.trans ?_
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [deriv_satY_sq]
private lemma tendsto_integral_two_satY_deriv {u v : ModeL2} (hv : MemModeY v) :
    Tendsto (fun n : ℕ ↦
      -∫ y : ℝ, ((2 * satY n y * deriv (satY n) y : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ)
      atTop (nhds (-2 * ⟪u, modeMulY v⟫_ℂ)) := by
  have huv := L2.integrable_inner (𝕜 := ℂ) u v
  have hgoal : -2 * ⟪u, modeMulY v⟫_ℂ = -∫ y : ℝ, ((2 * y * 1 : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ := by
    rw [inner_eq_integral_real_mul u v _ (coeFn_modeMulY hv), neg_mul, ← integral_const_mul]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; push_cast; ring
  rw [hgoal]
  refine (tendsto_integral_real_mul_complex (g := fun y : ℝ ↦ 2 * |y|)
    (fun n ↦ (continuous_const.mul (contDiff_satY n).continuous).mul
      ((contDiff_satY n).continuous_deriv le_rfl)) huv.aestronglyMeasurable
    (((integrable_norm_mul_norm u (modeMulY v)).const_mul 2).mono'
      (((continuous_const.mul continuous_abs).aestronglyMeasurable).mul
        huv.aestronglyMeasurable.norm) ?_) (fun n ↦ .of_forall fun y ↦ ?_)
    (fun y ↦ (((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_satY y)).mul
      (tendsto_deriv_satY y)).congr fun _ ↦ rfl)).neg
  · filter_upwards [coeFn_modeMulY hv] with y hy
    rw [Real.norm_of_nonneg (by positivity), hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) (u y) (v y), abs_nonneg y]
  · rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    have hp : |satY n y| * |deriv (satY n) y| ≤ |y| * 1 :=
      mul_le_mul (abs_satY_le_abs n y) (abs_deriv_satY_le_one n y) (abs_nonneg _) (abs_nonneg y)
    linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg ⟪u y, v y⟫_ℂ)]
/-- Interpolation: $w \in H^2 \cap L^2(y^2\,dy)$ implies $y\partial_y w \in L^2$. -/
theorem memModeY_modeDerivY {w : ModeL2} (hw2 : MemModeH2 w) (hy2 : MemModeY2 w) :
    MemModeY (modeDerivY w) := by
  have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
  let L : ℝ := (-2 * ⟪modeDerivY w, modeMulY w⟫_ℂ).re
  let C : ℝ := ‖modeDerivY2 w‖ * ‖modeMulY2 w‖ + (L + 1)
  have htend := (Complex.continuous_re.tendsto _).comp
    (tendsto_integral_two_satY_deriv (u := modeDerivY w) hy1)
  have hev : ∀ᶠ n : ℕ in atTop, ∫ y : ℝ, satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2 ≤ C := by
    refine (htend.eventually (ge_mem_nhds (lt_add_one L))).mono fun n hn ↦ ?_
    have hre := congrArg Complex.re (ibp_satY_sq hw2 n)
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    let hc := ((contDiff_satY n).pow 2).continuous
    let ψw := modeMulBounded (fun z ↦ satY n z ^ 2) hc (abs_satY_sq_le_bound n) w
    have hcs : -(⟪modeDerivY2 w, ψw⟫_ℂ).re ≤ ‖modeDerivY2 w‖ * ‖ψw‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hnorm : ‖ψw‖ ≤ ‖modeMulY2 w‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [coeFn_modeMulBounded (fun z ↦ satY n z ^ 2) hc (abs_satY_sq_le_bound n) w,
        coeFn_modeMulY2 hy2] with y h1 h2
      rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow,
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (abs_satY_le_abs n y) 2) (norm_nonneg _)
    have hbd1 := hcs.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    dsimp only [Function.comp_apply] at hn; dsimp only [C]; linarith
  have hmeas_ydw : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) * modeDerivY w y) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  rw [memModeY_iff, memLp_two_iff_integrable_sq_norm hmeas_ydw]; refine ⟨hmeas_ydw.norm.pow 2, ?_⟩
  have hfatou : (∫⁻ y : ℝ, ‖(y : ℂ) * modeDerivY w y‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal C := by
    have hpt : ∀ y : ℝ, ‖(y : ℂ) * modeDerivY w y‖ₑ ^ (2 : ℝ) =
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2))
          atTop := fun y ↦ by
      have hconv := ENNReal.tendsto_ofReal
        (((tendsto_satY y).pow 2).mul (tendsto_const_nhds (x := ‖modeDerivY w y‖ ^ 2)))
      rw [hconv.liminf_eq, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hpt]
    refine (lintegral_liminf_le' (f := fun n y ↦
      ENNReal.ofReal (satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2)) fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((contDiff_satY n).continuous.pow 2).aemeasurable).mul
          ((Lp.aestronglyMeasurable (modeDerivY w)).norm.pow 2).aemeasurable)).trans ?_
    refine liminf_le_of_frequently_le' ((hev.mono fun n hn ↦ ?_).frequently)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_satY_sq_norm (modeDerivY w) n)
      (.of_forall fun y ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hn
  exact (lintegral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ← ENNReal.rpow_two])).trans_lt (hfatou.trans_lt ENNReal.ofReal_lt_top)
/-- First-moment integration by parts:
$\langle\partial_y u, y v\rangle = -\langle u, v\rangle - \langle u, y\partial_y v\rangle$. -/
theorem inner_modeDerivY_modeMulY {u v : ModeL2} (hu1 : MemModeH1 u) (hv1 : MemModeH1 v)
    (hvy : MemModeY v) (hdvy : MemModeY (modeDerivY v)) :
    ⟪modeDerivY u, modeMulY v⟫_ℂ = -⟪u, v⟫_ℂ - ⟪u, modeMulY (modeDerivY v)⟫_ℂ := by
  have huv := L2.integrable_inner (𝕜 := ℂ) u v
  have hseq : ∀ n : ℕ, ⟪modeDerivY u,
        modeMulBounded (satY n) (contDiff_satY n).continuous (abs_satY_le_bound n) v⟫_ℂ +
      ⟪u, modeMulBounded (satY n) (contDiff_satY n).continuous
        (abs_satY_le_bound n) (modeDerivY v)⟫_ℂ =
      -∫ y : ℝ, ((deriv (satY n) y : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ := fun n ↦
    inner_modeDerivY_mul_of_contDiff_bounded (contDiff_satY n) (satY_bounded n) hu1 hv1
      (coeFn_modeMulBounded _ _ _ v) (coeFn_modeMulBounded _ _ _ (modeDerivY v))
  have hlim3 : Tendsto (fun n : ℕ ↦ -∫ y : ℝ, ((deriv (satY n) y : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ)
      atTop (nhds (-⟪u, v⟫_ℂ)) := by
    rw [show ⟪u, v⟫_ℂ = ∫ y : ℝ, ((1 : ℝ) : ℂ) * ⟪u y, v y⟫_ℂ by rw [L2.inner_def]; simp]
    exact (tendsto_integral_real_mul_complex
      (fun n ↦ (contDiff_satY n).continuous_deriv le_rfl) huv.aestronglyMeasurable
      (huv.norm.congr (.of_forall fun y ↦ by dsimp only; rw [one_mul]))
      (fun n ↦ .of_forall fun y ↦
        mul_le_mul_of_nonneg_right (abs_deriv_satY_le_one n y) (norm_nonneg _))
      tendsto_deriv_satY).neg
  linear_combination tendsto_nhds_unique
    ((tendsto_inner_satY_right (modeDerivY u) hvy).add (tendsto_inner_satY_right u hdvy))
    (hlim3.congr fun n ↦ (hseq n).symm)
/-- Product rule for multiplication by $y$: $\partial_y (y w) = w + y \partial_y w$. -/
theorem memModeH1_modeMulY {w : ModeL2} (hw1 : MemModeH1 w) (hwy : MemModeY w)
    (hdwy : MemModeY (modeDerivY w)) :
    MemModeH1 (modeMulY w) ∧ modeDerivY (modeMulY w) = w + modeMulY (modeDerivY w) := by
  rw [memModeH1_iff_weakDeriv]; intro φ
  have h := congrArg (starRingEnd ℂ) (inner_modeDerivY_modeMulY
    (memModeH1_of_memModeH2 (memModeH2_schwartz φ)) hw1 hwy hdwy)
  rwa [sub_eq_add_neg, ← neg_add, map_neg, map_add, inner_conj_symm, inner_conj_symm,
    inner_conj_symm, ← inner_add_left] at h
/-- Quadratic first-moment IBP: $2\,\mathrm{Re}\,\langle \partial_y w, y w \rangle = -\|w\|^2$. -/
theorem two_mul_re_inner_modeDerivY_modeMulY {w : ModeL2} (hw1 : MemModeH1 w) (hwy : MemModeY w) :
    2 * (⟪modeDerivY w, modeMulY w⟫_ℂ).re = -‖w‖ ^ 2 := by
  have hseq : ∀ n : ℕ, 2 * (⟪modeDerivY w,
      modeMulBounded (satY n) (contDiff_satY n).continuous (abs_satY_le_bound n) w⟫_ℂ).re =
      -∫ y : ℝ, deriv (satY n) y * ‖w y‖ ^ 2 := fun n ↦
    two_mul_re_inner_modeDerivY_mul_of_contDiff_bounded (contDiff_satY n) (satY_bounded n) hw1
      (coeFn_modeMulBounded _ _ _ w)
  have hlimL := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((Complex.continuous_re.tendsto _).comp (tendsto_inner_satY_right (modeDerivY w) hwy))
  exact tendsto_nhds_unique hlimL
    (((tendsto_integral_deriv_satY_sq_norm w).neg).congr fun n ↦ (hseq n).symm)
/-- Second-moment integration by parts: $\langle y^2 w, \partial_y^2 w \rangle =
-2 \langle y w, \partial_y w \rangle - \|y \partial_y w\|^2$. -/
theorem inner_modeMulY2_modeDerivY2 {w : ModeL2} (hw2 : MemModeH2 w) (hy2 : MemModeY2 w) :
    ⟪modeMulY2 w, modeDerivY2 w⟫_ℂ =
      -2 * ⟪modeMulY w, modeDerivY w⟫_ℂ - ((‖modeMulY (modeDerivY w)‖ ^ 2 : ℝ) : ℂ) := by
  have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
  have hdwy : MemModeY (modeDerivY w) := memModeY_modeDerivY hw2 hy2
  have hd2w_w := L2.integrable_inner (𝕜 := ℂ) (modeDerivY2 w) w
  have hlim1 : Tendsto (fun n : ℕ ↦ ⟪modeDerivY2 w,
      modeMulBounded (fun z ↦ satY n z ^ 2) ((contDiff_satY n).pow 2).continuous
        (abs_satY_sq_le_bound n) w⟫_ℂ)
      atTop (nhds ⟪modeDerivY2 w, modeMulY2 w⟫_ℂ) := by
    have hy2_ae : (modeMulY2 w : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ ((y ^ 2 : ℝ) : ℂ) * w y :=
      (coeFn_modeMulY2 hy2).mono fun y hy ↦ by rw [hy]; push_cast; rfl
    simp_rw [inner_eq_integral_real_mul (modeDerivY2 w) w _
      (coeFn_modeMulBounded (fun z ↦ satY _ z ^ 2) ((contDiff_satY _).pow 2).continuous
        (abs_satY_sq_le_bound _) w), inner_eq_integral_real_mul (modeDerivY2 w) w _ hy2_ae]
    refine tendsto_integral_real_mul_complex (fun n ↦ ((contDiff_satY n).pow 2).continuous)
      hd2w_w.aestronglyMeasurable
      ((integrable_norm_mul_norm (modeDerivY2 w) (modeMulY2 w)).mono'
        ((continuous_pow 2).aestronglyMeasurable.mul hd2w_w.aestronglyMeasurable.norm) ?_)
      (fun n ↦ .of_forall fun y ↦ mul_le_mul_of_nonneg_right
        (by rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (satY n y), ← sq_abs y]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_satY_le_abs n y) 2) (norm_nonneg _))
      (fun y ↦ (tendsto_satY y).pow 2)
    filter_upwards [coeFn_modeMulY2 hy2] with y hy
    rw [Real.norm_of_nonneg (by positivity), hy, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) (modeDerivY2 w y) (w y), sq_nonneg y]
  have hlim2 : Tendsto (fun n : ℕ ↦
      ((∫ y : ℝ, satY n y ^ 2 * ‖modeDerivY w y‖ ^ 2 : ℝ) : ℂ))
      atTop (nhds ((‖modeMulY (modeDerivY w)‖ ^ 2 : ℝ) : ℂ)) := by
    have hgoal : ∫ y : ℝ, ‖modeMulY (modeDerivY w) y‖ ^ 2 =
        ∫ y : ℝ, y ^ 2 * ‖modeDerivY w y‖ ^ 2 :=
      integral_congr_ae ((coeFn_modeMulY hdwy).mono fun y hy ↦ by
        dsimp only; rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [norm_sq_mode_eq_integral (modeMulY (modeDerivY w)), hgoal]
    refine tendsto_integral_of_dominated_convergence
      (fun y : ℝ ↦ ‖modeMulY (modeDerivY w) y‖ ^ 2)
      (fun n ↦ (((contDiff_satY n).continuous.pow 2).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable _).norm.pow 2))
      (integrable_sq_norm_mode (modeMulY (modeDerivY w)))
      (fun n ↦ ?_) (.of_forall fun y ↦ ((tendsto_satY y).pow 2).mul tendsto_const_nhds)
    filter_upwards [coeFn_modeMulY hdwy] with y hy
    rw [Real.norm_of_nonneg (by positivity), hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, ← sq_abs (satY n y)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_satY_le_abs n y) 2) (sq_nonneg _)
  have hsum := tendsto_nhds_unique (hlim1.add hlim2)
    ((tendsto_integral_two_satY_deriv (u := modeDerivY w) hy1).congr
      fun n ↦ (ibp_satY_sq hw2 n).symm)
  have hconj := congrArg (starRingEnd ℂ) hsum
  simp only [map_add, inner_conj_symm, Complex.conj_ofReal, map_neg, map_mul, map_ofNat] at hconj
  linear_combination hconj

private lemma re_inner_modeMulY2_self {w : ModeL2} (hy2 : MemModeY2 w) :
    (⟪modeMulY2 w, w⟫_ℂ).re = ‖modeMulY w‖ ^ 2 := by
  have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
  have hint := L2.integrable_inner (𝕜 := ℂ) (modeMulY2 w) w
  rw [L2.inner_def, norm_sq_mode_eq_integral (modeMulY w)]
  change Complex.reCLM (∫ y : ℝ, ⟪modeMulY2 w y, w y⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm hint]; refine integral_congr_ae ?_
  filter_upwards [coeFn_modeMulY2 hy2, coeFn_modeMulY hy1] with y h2 h1
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [h2, h1, RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm : w y * starRingEnd ℂ (w y) = ((‖w y‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']; norm_cast
  calc (w y * ((y : ℂ) ^ 2 * starRingEnd ℂ (w y))).re
      = ((y : ℂ) ^ 2 * (w y * starRingEnd ℂ (w y))).re := by ring_nf
    _ = ((((y ^ 2 * ‖w y‖ ^ 2 : ℝ)) : ℂ)).re := by rw [hnorm]; push_cast; rfl
    _ = y ^ 2 * ‖w y‖ ^ 2 := Complex.ofReal_re _

/-- Cubic spatial weight integration by parts:
$2\,\mathrm{Re}\,\langle y^2 w, y \partial_y w \rangle = -3 \|y w\|^2$. -/
theorem two_mul_re_inner_modeMulY2_modeMulY_modeDerivY {w : ModeL2} (hw1 : MemModeH1 w)
    (hy2 : MemModeY2 w) (hdwy : MemModeY (modeDerivY w)) :
    2 * (⟪modeMulY2 w, modeMulY (modeDerivY w)⟫_ℂ).re = -3 * ‖modeMulY w‖ ^ 2 := by
  have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
  obtain ⟨hyw1, hdyw⟩ := memModeH1_modeMulY hw1 hy1 hdwy
  have hy_yw : MemModeY (modeMulY w) := hy2.ae_eq <| by
    filter_upwards [coeFn_modeMulY hy1] with y hy; rw [hy]; ring
  have hyy_eq : modeMulY (modeMulY w) = modeMulY2 w := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeMulY hy_yw, coeFn_modeMulY hy1, coeFn_modeMulY2 hy2]
      with y h1 h2 h3
    rw [h1, h2, h3]; ring
  have hibp := two_mul_re_inner_modeDerivY_modeMulY hyw1 hy_yw
  rw [hdyw, hyy_eq, inner_add_left, Complex.add_re, re_inner_comm w, re_inner_modeMulY2_self hy2,
    re_inner_comm (modeMulY (modeDerivY w))] at hibp
  linarith

private lemma inner_I_mul_smul_both (j : ℤ) (u v : ModeL2) :
    ⟪(Complex.I * (j : ℂ)) • u, (Complex.I * (j : ℂ)) • v⟫_ℂ =
      (((j : ℝ) ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right]
  simp only [map_mul, Complex.conj_I, map_intCast, Complex.ofReal_pow, Complex.ofReal_intCast]
  linear_combination -((j : ℂ) ^ 2 * ⟪u, v⟫_ℂ) * Complex.I_mul_I
private lemma re_inner_I_mul_smul_both (j : ℤ) (u v : ModeL2) :
    (⟪(Complex.I * (j : ℂ)) • u, (Complex.I * (j : ℂ)) • v⟫_ℂ).re =
      (j : ℝ) ^ 2 * (⟪u, v⟫_ℂ).re := by
  rw [inner_I_mul_smul_both, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Stream-function spatial commutator identity for $j \ne 0$ and $y w \in L^2(\mathbb{R})$. -/
theorem mode_commutator_stream_eq {j : ℤ} (hj : j ≠ 0) {w : ModeL2} (hy : MemModeY w) :
    (⟪(Complex.I * (j : ℂ)) • modeStreamDy j w, (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re =
      -(1 / 2) * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 +
        (1 / 2) * (j : ℝ) ^ 2 * ‖modeStreamDx j w‖ ^ 2 := by
  rw [re_inner_I_mul_smul_both]
  let ψ := invModeLaplacian j w; let v := modeStreamDy j w
  have hψ2 : MemModeH2 ψ := memModeH2_invModeLaplacian hj w
  have hψ1 : MemModeH1 ψ := memModeH1_of_memModeH2 hψ2
  have hv1 : MemModeH1 v := memModeH1_modeStreamDy hj w
  have hdψ : modeDerivY ψ = v := modeDerivY_invModeLaplacian_eq_modeStreamDy hj w
  have hw_eq : w = -((j : ℂ) ^ 2) • ψ + modeDerivY v := by
    have hlap := (modeLaplacian_invModeLaplacian hj w).symm
    rwa [modeLaplacian_def, modeDerivY2_eq_modeDerivY_modeDerivY hψ2, hdψ] at hlap
  have hseq : ∀ n : ℕ, (⟪v,
      modeMulBounded (satY n) (contDiff_satY n).continuous (abs_satY_le_bound n) w⟫_ℂ).re =
      (1 / 2) * (j : ℝ) ^ 2 * (∫ y : ℝ, deriv (satY n) y * ‖ψ y‖ ^ 2) -
        (1 / 2) * (∫ y : ℝ, deriv (satY n) y * ‖v y‖ ^ 2) := fun n ↦ by
    let hc := (contDiff_satY n).continuous; let hM := abs_satY_le_bound n
    let χw := modeMulBounded (satY n) hc hM w; let χψ := modeMulBounded (satY n) hc hM ψ
    let χv := modeMulBounded (satY n) hc hM v
    let χdv := modeMulBounded (satY n) hc hM (modeDerivY v)
    have hdecomp : χw = -(((j : ℝ) ^ 2 : ℝ) : ℂ) • χψ + χdv := Lp.ext_iff.mpr <| by
      filter_upwards [coeFn_modeMulBounded (satY n) hc hM w,
        Lp.coeFn_add (-(((j : ℝ) ^ 2 : ℝ) : ℂ) • χψ) χdv,
        Lp.coeFn_smul (-(((j : ℝ) ^ 2 : ℝ) : ℂ)) χψ, coeFn_modeMulBounded (satY n) hc hM ψ,
        coeFn_modeMulBounded (satY n) hc hM (modeDerivY v),
        hw_eq ▸ Lp.coeFn_add (-((j : ℂ) ^ 2) • ψ) (modeDerivY v),
        Lp.coeFn_smul (-((j : ℂ) ^ 2)) ψ] with y h1 h2 h3 h4 h5 h6 h7
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6, Pi.add_apply,
        h7, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hibp_ψ := two_mul_re_inner_modeDerivY_mul_of_contDiff_bounded (contDiff_satY n)
      (satY_bounded n) hψ1 (coeFn_modeMulBounded (satY n) hc hM ψ)
    have hibp_v := two_mul_re_inner_modeDerivY_mul_of_contDiff_bounded (contDiff_satY n)
      (satY_bounded n) hv1 (coeFn_modeMulBounded (satY n) hc hM v)
    have hv_symm : (⟪v, χdv⟫_ℂ).re = (⟪modeDerivY v, χv⟫_ℂ).re := by
      have hc_eq : ⟪v, χdv⟫_ℂ = starRingEnd ℂ ⟪modeDerivY v, χv⟫_ℂ := by
        rw [inner_conj_symm, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [coeFn_modeMulBounded (satY n) hc hM (modeDerivY v),
          coeFn_modeMulBounded (satY n) hc hM v] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
      rw [hc_eq, Complex.conj_re]
    rw [hdψ] at hibp_ψ; change (⟪v, χw⟫_ℂ).re = _
    rw [hdecomp, inner_add_right, inner_smul_right, Complex.add_re, hv_symm]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    dsimp only [χψ, χv]
    linear_combination -(1 / 2) * (j : ℝ) ^ 2 * hibp_ψ + (1 / 2) * hibp_v
  have hlimL := (Complex.continuous_re.tendsto _).comp (tendsto_inner_satY_right v hy)
  have hlimR := ((tendsto_const_nhds (x := (1 / 2) * (j : ℝ) ^ 2)).mul
      (tendsto_integral_deriv_satY_sq_norm ψ)).sub
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_integral_deriv_satY_sq_norm v))
  have hval := tendsto_nhds_unique hlimL (hlimR.congr fun n ↦ (hseq n).symm)
  have hdx : ‖modeStreamDx j w‖ ^ 2 = (j : ℝ) ^ 2 * ‖ψ‖ ^ 2 := by
    change ‖(Complex.I * (j : ℂ)) • ψ‖ ^ 2 = _; rw [norm_I_mul_intCast_smul, mul_pow, sq_abs]
  change (j : ℝ) ^ 2 * (⟪v, modeMulY w⟫_ℂ).re =
    -(1 / 2) * (j : ℝ) ^ 2 * ‖v‖ ^ 2 + (1 / 2) * (j : ℝ) ^ 2 * ‖modeStreamDx j w‖ ^ 2
  rw [hval, hdx]; ring

/-- Elliptic-moment stream gradient bound:
$\|\nabla_j \partial_x \psi_j\|^2 \le j^2 \|y w\|^2 + 3 j^2 \|\partial_y \Delta_j^{-1} w\|^2$. -/
theorem modeStreamGradDxNormSq_le (j : ℤ) {w : ModeL2} (hy : j ≠ 0 → MemModeY w) :
    modeStreamGradDxNormSq j w ≤
      (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 3 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 := by
  by_cases hj : j = 0; · subst hj; simp
  · have hcomm := mode_commutator_stream_eq hj (hy hj)
    let a := (Complex.I * (j : ℂ)) • modeStreamDy j w
    let b := (Complex.I * (j : ℂ)) • modeMulY w
    have hcs : (⟪a, b⟫_ℂ).re ≤ (1 / 2) * ‖a‖ ^ 2 + (1 / 2) * ‖b‖ ^ 2 := by
      have h1 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm a b))
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have ha : ‖a‖ ^ 2 = (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 := by
      dsimp [a]; rw [norm_I_mul_intCast_smul, mul_pow, sq_abs]
    have hb : ‖b‖ ^ 2 = (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
      dsimp [b]; rw [norm_I_mul_intCast_smul, mul_pow, sq_abs]
    dsimp only [a, b] at hcs; rw [ha, hb] at hcs; rw [modeStreamGradDxNormSq_def]; linarith

/-- Bilinear Plancherel identity for the Biot–Savart gradient ($j \ne 0$). -/
theorem inner_modeStreamGrad_eq {j : ℤ} (hj : j ≠ 0) (u v : ModeL2) :
    ⟪modeStreamDx j u, modeStreamDx j v⟫_ℂ + ⟪modeStreamDy j u, modeStreamDy j v⟫_ℂ =
      -⟪u, invModeLaplacian j v⟫_ℂ := by
  have hint1 := L2.integrable_inner (𝕜 := ℂ) (modeFourier (modeStreamDx j u))
    (modeFourier (modeStreamDx j v))
  have hint2 := L2.integrable_inner (𝕜 := ℂ) (modeFourier (modeStreamDy j u))
    (modeFourier (modeStreamDy j v))
  rw [← modeFourier.inner_map_map (modeStreamDx j u),
    ← modeFourier.inner_map_map (modeStreamDy j u),
    ← modeFourier.inner_map_map u (invModeLaplacian j v), L2.inner_def, L2.inner_def,
    L2.inner_def, ← integral_add hint1 hint2, ← integral_neg]; refine integral_congr_ae ?_
  filter_upwards [coeFn_modeFourier_modeStreamDx hj u, coeFn_modeFourier_modeStreamDx hj v,
    coeFn_modeFourier_modeStreamDy hj u, coeFn_modeFourier_modeStreamDy hj v,
    coeFn_modeFourier_invModeLaplacian hj v] with ξ hdxu hdxv hdyu hdyv hinv
  rw [hdxu, hdxv, hdyu, hdyv, hinv]
  have hden : (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj))
      (sq_nonneg (2 * Real.pi * ξ))).ne'
  simp only [RCLike.inner_apply, map_mul, map_neg, Complex.conj_I, map_intCast,
    Complex.conj_ofReal, map_inv₀, map_ofNat]
  have hnum : (-(Complex.I * (j : ℂ))) * (Complex.I * (j : ℂ)) +
      (-(2 * Real.pi * Complex.I * (ξ : ℂ))) * (2 * Real.pi * Complex.I * (ξ : ℂ)) =
      (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((j : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2) * Complex.I_mul_I
  calc _ = ((-(Complex.I * (j : ℂ))) * (Complex.I * (j : ℂ)) +
              (-(2 * Real.pi * Complex.I * (ξ : ℂ))) * (2 * Real.pi * Complex.I * (ξ : ℂ))) *
            (((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ *
            ((((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹ * modeFourier v ξ *
              starRingEnd ℂ (modeFourier u ξ)) := by ring
    _ = -(-((((j : ℝ) ^ 2 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)⁻¹) * modeFourier v ξ *
            starRingEnd ℂ (modeFourier u ξ)) := by
      rw [hnum, mul_inv_cancel₀ hden, one_mul]; ring

private lemma inner_modeLaplacian_symm (j : ℤ) {u v : ModeL2}
    (hu : MemModeH2 u) (hv : MemModeH2 v) :
    ⟪modeLaplacian j u, v⟫_ℂ = ⟪u, modeLaplacian j v⟫_ℂ := by
  rw [inner_modeLaplacian_left j hu (memModeH1_of_memModeH2 hv),
    ← inner_conj_symm u (modeLaplacian j v),
    inner_modeLaplacian_left j hv (memModeH1_of_memModeH2 hu)]; simp [inner_conj_symm]

private lemma inner_invModeLaplacian_modeLaplacian_self {j : ℤ} (hj : j ≠ 0) {w : ModeL2}
    (hw : MemModeH2 w) :
    ⟪invModeLaplacian j w, modeLaplacian j w⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_modeLaplacian_symm j (memModeH2_invModeLaplacian hj w) hw,
    modeLaplacian_invModeLaplacian hj w, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]; norm_cast

/-- First static generator identity:
$\mathrm{Re}\,\langle \mathcal{L}_{\nu, j} w, w \rangle = -\nu \|\nabla_j w\|^2$. -/
theorem static_deriv_norm_sq (ν : ℝ) {j : ℤ} {w : ModeL2} (hw : MemModePoiseuilleDomain j w) :
    (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re = -ν * modeGradNormSq j w := by
  rw [re_inner_modePoiseuilleApply_self ν hw, modeGradNormSq_def]

/-- Second static generator identity for the gradient norm term. -/
theorem static_deriv_grad_sq (ν : ℝ) {j : ℤ} {w : ModeL2} (hw : MemModePoiseuilleDomain j w)
    (hdotw : MemModePoiseuilleDomain j (modePoiseuilleApply ν j w)) :
    (j : ℝ) ^ 2 * (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re +
        (⟪modeDerivY (modePoiseuilleApply ν j w), modeDerivY w⟫_ℂ).re =
      -ν * ‖modeLaplacian j w‖ ^ 2 - 2 * modeCrossInner j w := by
  set dotw := modePoiseuilleApply ν j w
  have hlap_lhs : (j : ℝ) ^ 2 * (⟪dotw, w⟫_ℂ).re + (⟪modeDerivY dotw, modeDerivY w⟫_ℂ).re =
      -(⟪dotw, modeLaplacian j w⟫_ℂ).re := by
    have h1 := congrArg Complex.re
      (inner_modeLaplacian_left j hw.1 (memModeH1_of_memModeH2 hdotw.1))
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_inner_comm (modeLaplacian j w),
      re_inner_comm w, re_inner_comm (modeDerivY w)] at h1
    linarith
  rw [hlap_lhs]; dsimp only [dotw]
  rw [modePoiseuilleApply_def, inner_add_left, inner_sub_left,
    inner_smul_left (modeLaplacian j w) _ (ν : ℂ), inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, inner_smul_left (modeStreamDx j w) _ (2 : ℂ)]
  have hstream : (⟪modeStreamDx j w, modeLaplacian j w⟫_ℂ).re = 0 := by
    by_cases hj : j = 0; · subst hj; simp
    · change (⟪(Complex.I * (j : ℂ)) • invModeLaplacian j w, modeLaplacian j w⟫_ℂ).re = 0
      rw [inner_smul_left, inner_invModeLaplacian_modeLaplacian_self hj hw.1]
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
  have hadv : (⟪(Complex.I * (j : ℂ)) • modeMulY2 w, modeLaplacian j w⟫_ℂ).re =
      -2 * modeCrossInner j w := by
    by_cases hj : j = 0; · subst hj; simp
    · rw [modeLaplacian_def, inner_add_right, inner_smul_right, Complex.add_re]
      have h0 : (-(j : ℂ) ^ 2 * ⟪(Complex.I * (j : ℂ)) • modeMulY2 w, w⟫_ℂ).re = 0 := by
        have hcast : (-(j : ℂ) ^ 2 : ℂ) = ((-((j : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          re_inner_I_mul_modeMulY2_self j (hw.2 hj), mul_zero]
      rw [h0, zero_add, inner_smul_left, inner_modeMulY2_modeDerivY2 hw.1 (hw.2 hj)]
      have hcross : ((-Complex.I * (j : ℂ)) * (-2 * ⟪modeMulY w, modeDerivY w⟫_ℂ -
          ((‖modeMulY (modeDerivY w)‖ ^ 2 : ℝ) : ℂ))).re =
          -2 * (⟪(Complex.I * (j : ℂ)) • modeMulY w, modeDerivY w⟫_ℂ).re := by
        rw [inner_smul_left]
        simp only [map_mul, Complex.conj_I, map_intCast, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
          Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]; ring
      simp only [map_mul, Complex.conj_I, map_intCast]
      rw [hcross, re_inner_comm _ (modeDerivY w), modeCrossInner_def]
  have hsq_re : (((‖modeLaplacian j w‖ : ℂ) ^ 2)).re = ‖modeLaplacian j w‖ ^ 2 ∧
      (((‖modeLaplacian j w‖ : ℂ) ^ 2)).im = 0 := by
    rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_ofReal,
    Complex.ofReal_re, Complex.ofReal_im, map_ofNat, Complex.re_ofNat, Complex.im_ofNat,
    hsq_re.1, hsq_re.2, zero_mul, mul_zero, sub_zero, hstream, hadv]; ring

/-- Third static generator identity for the cross inner product. -/
theorem static_deriv_cross (ν : ℝ) {j : ℤ} {w : ModeL2} (hw : MemModePoiseuilleDomain j w)
    (hdotw : MemModePoiseuilleDomain j (modePoiseuilleApply ν j w)) :
    (⟪modeDerivY (modePoiseuilleApply ν j w), (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re +
        (⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY (modePoiseuilleApply ν j w)⟫_ℂ).re =
      -2 * (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 - 4 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 -
        2 * ν * (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re := by
  by_cases hj : j = 0; · subst hj; simp
  · set dotw := modePoiseuilleApply ν j w
    have hw1 : MemModeH1 w := memModeH1_of_memModeH2 hw.1
    have hy2 : MemModeY2 w := hw.2 hj
    have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
    have hdwy : MemModeY (modeDerivY w) := memModeY_modeDerivY hw.1 hy2
    have hdot1 : MemModeH1 dotw := memModeH1_of_memModeH2 hdotw.1
    have hdoty : MemModeY dotw := memModeY_of_memModeY2 (hdotw.2 hj)
    have hterm1 : (⟪modeDerivY dotw, (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re =
        -(⟪dotw, (Complex.I * (j : ℂ)) • w⟫_ℂ).re -
          (⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re := by
      rw [inner_smul_right, inner_modeDerivY_modeMulY hdot1 hw1 hy1 hdwy,
        inner_smul_right, inner_smul_right]
      have halg : (Complex.I * (j : ℂ)) * (-⟪dotw, w⟫_ℂ - ⟪dotw, modeMulY (modeDerivY w)⟫_ℂ) =
          -(Complex.I * (j : ℂ) * ⟪dotw, w⟫_ℂ) -
            Complex.I * (j : ℂ) * ⟪dotw, modeMulY (modeDerivY w)⟫_ℂ := by ring
      rw [halg, Complex.sub_re, Complex.neg_re]
    have hterm2 : (⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY dotw⟫_ℂ).re =
        -(⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re := by
      have hmul_symm : ⟪modeDerivY w, modeMulY dotw⟫_ℂ = ⟪modeMulY (modeDerivY w), dotw⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [coeFn_modeMulY hdoty, coeFn_modeMulY hdwy] with y h1 h2
        rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
      have hc : ⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY dotw⟫_ℂ =
          -starRingEnd ℂ ⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ := by
        rw [inner_smul_right, hmul_symm, inner_smul_right, map_mul,
          ← inner_conj_symm (modeMulY (modeDerivY w)) dotw]
        simp only [map_mul, Complex.conj_I, map_intCast]; ring
      rw [hc, Complex.neg_re, Complex.conj_re]
    rw [hterm1, hterm2, show -(⟪dotw, (Complex.I * (j : ℂ)) • w⟫_ℂ).re -
        (⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re +
        -(⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re =
        -(⟪dotw, (Complex.I * (j : ℂ)) • w⟫_ℂ).re -
          2 * (⟪dotw, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re by ring]
    dsimp only [dotw]; rw [modePoiseuilleApply_def]
    have hvisc_w : (⟪(ν : ℂ) • modeLaplacian j w, (Complex.I * (j : ℂ)) • w⟫_ℂ).re = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_modeLaplacian_self j hw.1]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hadv1 : (⟪(Complex.I * (j : ℂ)) • modeMulY2 w, (Complex.I * (j : ℂ)) • w⟫_ℂ).re =
        (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
      rw [re_inner_I_mul_smul_both, re_inner_modeMulY2_self hy2]
    have hadv2 : 2 * (⟪(Complex.I * (j : ℂ)) • modeMulY2 w,
        (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re =
        -3 * (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 := by
      rw [re_inner_I_mul_smul_both]
      linear_combination (j : ℝ) ^ 2 * two_mul_re_inner_modeMulY2_modeMulY_modeDerivY hw1 hy2 hdwy
    have hstr : -2 * (⟪modeStreamDx j w, (Complex.I * (j : ℂ)) • w⟫_ℂ).re -
        4 * (⟪modeStreamDx j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re =
        -4 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 := by
      let ψ := invModeLaplacian j w
      have hψ1 : MemModeH1 ψ := memModeH1_of_memModeH2 (memModeH2_invModeLaplacian hj w)
      have hs1 : (⟪modeStreamDx j w, (Complex.I * (j : ℂ)) • w⟫_ℂ).re =
          (j : ℝ) ^ 2 * (⟪ψ, w⟫_ℂ).re := re_inner_I_mul_smul_both j ψ w
      have hs2 : (⟪modeStreamDx j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re =
          (j : ℝ) ^ 2 * (⟪ψ, modeMulY (modeDerivY w)⟫_ℂ).re :=
        re_inner_I_mul_smul_both j ψ (modeMulY (modeDerivY w))
      have hibp := congrArg Complex.re (inner_modeDerivY_modeMulY hψ1 hw1 hy1 hdwy)
      rw [modeDerivY_invModeLaplacian_eq_modeStreamDy hj w, Complex.sub_re,
        Complex.neg_re] at hibp
      have hψw : (j : ℝ) ^ 2 * (⟪ψ, w⟫_ℂ).re =
          -(j : ℝ) ^ 2 * ‖modeStreamDx j w‖ ^ 2 - (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2 := by
        have hgrad := congrArg Complex.re (inner_modeStreamGrad_eq hj w w)
        simp only [Complex.add_re, Complex.neg_re, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hgrad
        dsimp only [ψ]; rw [re_inner_comm (invModeLaplacian j w)]
        linear_combination (j : ℝ) ^ 2 * hgrad
      have hcomm := mode_commutator_stream_eq hj hy1
      rw [re_inner_I_mul_smul_both] at hcomm
      rw [hs1, hs2]; dsimp only [ψ] at hibp
      linear_combination -4 * (j : ℝ) ^ 2 * hibp + 2 * hψw + 4 * hcomm
    simp only [inner_add_left, inner_sub_left,
      inner_smul_left (modeLaplacian j w) _ (ν : ℂ),
      inner_smul_left (modeStreamDx j w) _ (2 : ℂ),
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, map_ofNat, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hvisc_w ⊢
    linarith

/-- Fourth static generator identity for the spatial moment and stream gradient terms. -/
theorem static_deriv_weight_stream (ν : ℝ) {j : ℤ} {w : ModeL2} (hw : MemModePoiseuilleDomain j w)
    (hdotw : MemModePoiseuilleDomain j (modePoiseuilleApply ν j w)) :
    (j : ℝ) ^ 2 * (⟪modeMulY (modePoiseuilleApply ν j w), modeMulY w⟫_ℂ).re +
        2 * (j : ℝ) ^ 2 *
          ((⟪modeStreamDx j (modePoiseuilleApply ν j w), modeStreamDx j w⟫_ℂ).re +
            (⟪modeStreamDy j (modePoiseuilleApply ν j w), modeStreamDy j w⟫_ℂ).re) =
      -ν * (j : ℝ) ^ 2 * ‖w‖ ^ 2 -
        ν * (j : ℝ) ^ 2 *
          ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2) := by
  by_cases hj : j = 0; · subst hj; simp
  · set dotw := modePoiseuilleApply ν j w
    have hy2 : MemModeY2 w := hw.2 hj
    have hy1 : MemModeY w := memModeY_of_memModeY2 hy2
    have hdoty : MemModeY dotw := memModeY_of_memModeY2 (hdotw.2 hj)
    have hmul_eq : ⟪modeMulY dotw, modeMulY w⟫_ℂ = ⟪dotw, modeMulY2 w⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_modeMulY hdoty, coeFn_modeMulY hy1, coeFn_modeMulY2 hy2]
        with y h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    have hstr_eq := congrArg Complex.re (inner_modeStreamGrad_eq hj dotw w)
    rw [Complex.add_re, Complex.neg_re] at hstr_eq
    set z : ModeL2 := modeMulY2 w - (2 : ℂ) • invModeLaplacian j w
    have hlhs : (j : ℝ) ^ 2 * (⟪modeMulY dotw, modeMulY w⟫_ℂ).re + 2 * (j : ℝ) ^ 2 *
          ((⟪modeStreamDx j dotw, modeStreamDx j w⟫_ℂ).re +
            (⟪modeStreamDy j dotw, modeStreamDy j w⟫_ℂ).re) =
        (j : ℝ) ^ 2 * (⟪dotw, z⟫_ℂ).re := by
      dsimp only [z]; rw [hmul_eq, hstr_eq, inner_sub_right, inner_smul_right, Complex.sub_re,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]; ring
    rw [hlhs]
    have hdot_eq : dotw = (ν : ℂ) • modeLaplacian j w - (Complex.I * (j : ℂ)) • z := by
      dsimp only [dotw, z]; rw [modePoiseuilleApply_def, smul_sub]
      change _ = (ν : ℂ) • modeLaplacian j w - ((Complex.I * (j : ℂ)) • modeMulY2 w -
        (Complex.I * (j : ℂ)) • (2 : ℂ) • invModeLaplacian j w)
      rw [smul_comm (Complex.I * (j : ℂ)) (2 : ℂ) (invModeLaplacian j w)]
      change _ = (ν : ℂ) • modeLaplacian j w -
        ((Complex.I * (j : ℂ)) • modeMulY2 w - (2 : ℂ) • modeStreamDx j w)
      abel
    have hskew_z : (⟪(Complex.I * (j : ℂ)) • z, z⟫_ℂ).re = 0 := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow]
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hdot_eq, inner_sub_left, inner_smul_left, Complex.sub_re, hskew_z, sub_zero,
      Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    dsimp only [z]
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    have hlap_inv : (⟪modeLaplacian j w, invModeLaplacian j w⟫_ℂ).re = ‖w‖ ^ 2 := by
      rw [re_inner_comm, inner_invModeLaplacian_modeLaplacian_self hj hw.1, Complex.ofReal_re]
    have hlap_y2 : (⟪modeLaplacian j w, modeMulY2 w⟫_ℂ).re =
        ‖w‖ ^ 2 - (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 - ‖modeMulY (modeDerivY w)‖ ^ 2 := by
      rw [re_inner_comm, modeLaplacian_def, inner_add_right, inner_smul_right, Complex.add_re]
      have hcast : (-(j : ℂ) ^ 2 : ℂ) = ((-((j : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_inner_modeMulY2_self hy2]
      have hibp2 := congrArg Complex.re (inner_modeMulY2_modeDerivY2 hw.1 hy2)
      have hibp1 := two_mul_re_inner_modeDerivY_modeMulY (memModeH1_of_memModeH2 hw.1) hy1
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
        re_inner_comm (modeMulY w)] at hibp2
      linarith
    rw [hlap_inv, hlap_y2]; ring

/-! ### 4. Five-Term Dissipation Split, Repaired Bounds, and Static Counterexamples -/

/-- First hypocoercivity dissipation piece $I_1$ on mode $j$. -/
def modeHypoTermI1 (α γ ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  (-(ν / 2) + α * ν) * modeGradNormSq j w - γ * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 * ‖w‖ ^ 2)
lemma modeHypoTermI1_def (α γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI1 α γ ν t j w = (-(ν / 2) + α * ν) * modeGradNormSq j w -
      γ * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by rfl
/-- Second hypocoercivity dissipation piece $I_2$ on mode $j$. -/
def modeHypoTermI2 (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  -α * ν ^ 2 * t * ‖modeLaplacian j w‖ ^ 2 - 4 * β * ν ^ 2 * t ^ 2 *
      (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re -
    γ * ν ^ 2 * t ^ 3 *
      ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2))
lemma modeHypoTermI2_def (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI2 α β γ ν t j w = -α * ν ^ 2 * t * ‖modeLaplacian j w‖ ^ 2 -
      4 * β * ν ^ 2 * t ^ 2 *
        (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re -
      γ * ν ^ 2 * t ^ 3 *
        ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2)) := by rfl
/-- Third hypocoercivity dissipation piece $I_3$ on mode $j$. -/
def modeHypoTermI3 (α β ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  -(ν / 2) * modeGradNormSq j w - 2 * α * ν * t * modeCrossInner j w -
    β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
    2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2)
lemma modeHypoTermI3_def (α β ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI3 α β ν t j w = -(ν / 2) * modeGradNormSq j w -
      2 * α * ν * t * modeCrossInner j w - β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by rfl
/-- Fourth hypocoercivity dissipation piece $I_4$ on mode $j$. -/
def modeHypoTermI4 (α β ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  -(ν * α / 2) * modeGradNormSq j w + 4 * β * ν * t * modeCrossInner j w -
    β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
    2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2)
lemma modeHypoTermI4_def (α β ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI4 α β ν t j w = -(ν * α / 2) * modeGradNormSq j w +
      4 * β * ν * t * modeCrossInner j w - β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by rfl
/-- Fifth hypocoercivity dissipation piece $I_5$ on mode $j$. -/
def modeHypoTermI5 (β γ ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  -2 * ν * β * t ^ 2 *
      ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) +
    (3 / 2) * γ * ν * t ^ 2 *
      ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w)
lemma modeHypoTermI5_def (β γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI5 β γ ν t j w = -2 * ν * β * t ^ 2 *
        ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) +
      (3 / 2) * γ * ν * t ^ 2 *
        ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by rfl
/-- Modewise formal time-derivative expression for `modeHypoFunctional`. -/
def modeHypoDerivRHS (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) : ℝ :=
  -ν * modeGradNormSq j w + (α * ν / 2) * modeGradNormSq j w +
    α * ν * t * (-ν * ‖modeLaplacian j w‖ ^ 2 - 2 * modeCrossInner j w) +
    4 * β * t * ν * modeCrossInner j w + 2 * β * ν * t ^ 2 *
      (-2 * ν * (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re -
        2 * (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 - 4 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) +
    (3 / 2) * γ * t ^ 2 * ν * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) +
    γ * ν * t ^ 3 *
      (-ν * (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2) -
        ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2))
lemma modeHypoDerivRHS_def (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoDerivRHS α β γ ν t j w = -ν * modeGradNormSq j w + (α * ν / 2) * modeGradNormSq j w +
      α * ν * t * (-ν * ‖modeLaplacian j w‖ ^ 2 - 2 * modeCrossInner j w) +
      4 * β * t * ν * modeCrossInner j w + 2 * β * ν * t ^ 2 *
        (-2 * ν * (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re -
          2 * (j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 - 4 * (j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) +
      (3 / 2) * γ * t ^ 2 * ν *
        ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) +
      γ * ν * t ^ 3 *
        (-ν * (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2) -
          ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2)) := by rfl
/-- Exact algebraic decomposition $\Phi_j'(t) = I_1 + I_2 + I_3 + I_4 + I_5$. -/
theorem modeHypoDerivRHS_eq_sum_I (α β γ ν t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoDerivRHS α β γ ν t j w = modeHypoTermI1 α γ ν t j w + modeHypoTermI2 α β γ ν t j w +
      modeHypoTermI3 α β ν t j w + modeHypoTermI4 α β ν t j w + modeHypoTermI5 β γ ν t j w := by
  rw [modeHypoDerivRHS_def, modeHypoTermI1_def, modeHypoTermI2_def, modeHypoTermI3_def,
    modeHypoTermI4_def, modeHypoTermI5_def]; ring
/-- Static generator formula for the formal time derivative of `modeHypoFunctional`. -/
theorem static_deriv_modeHypoFunctional (α β γ ν t : ℝ) {j : ℤ} {w : ModeL2}
    (hw : MemModePoiseuilleDomain j w)
    (hdotw : MemModePoiseuilleDomain j (modePoiseuilleApply ν j w)) :
    (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re + (1 / 2) * α * ν * modeGradNormSq j w +
        α * ν * t * ((j : ℝ) ^ 2 * (⟪modePoiseuilleApply ν j w, w⟫_ℂ).re +
          (⟪modeDerivY (modePoiseuilleApply ν j w), modeDerivY w⟫_ℂ).re) +
        4 * β * ν * t * modeCrossInner j w + 2 * β * ν * t ^ 2 *
          ((⟪modeDerivY (modePoiseuilleApply ν j w), (Complex.I * (j : ℂ)) • modeMulY w⟫_ℂ).re +
            (⟪modeDerivY w, (Complex.I * (j : ℂ)) • modeMulY (modePoiseuilleApply ν j w)⟫_ℂ).re) +
        (3 / 2) * γ * ν * t ^ 2 *
          ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) +
        γ * ν * t ^ 3 *
          ((j : ℝ) ^ 2 * (⟪modeMulY (modePoiseuilleApply ν j w), modeMulY w⟫_ℂ).re +
            2 * (j : ℝ) ^ 2 *
              ((⟪modeStreamDx j (modePoiseuilleApply ν j w), modeStreamDx j w⟫_ℂ).re +
                (⟪modeStreamDy j (modePoiseuilleApply ν j w), modeStreamDy j w⟫_ℂ).re)) =
      modeHypoDerivRHS α β γ ν t j w := by
  rw [static_deriv_grad_sq ν hw hdotw, static_deriv_norm_sq ν hw, static_deriv_cross ν hw hdotw,
    static_deriv_weight_stream ν hw hdotw, modeHypoDerivRHS_def]; ring
/-- Upper bound on $I_1$ when $\alpha < 1/2$ and $\nu \ge 0$. -/
theorem modeHypoTermI1_le {α β γ ν : ℝ} (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 ≤ ν)
    (t : ℝ) (j : ℤ) (w : ModeL2) :
    modeHypoTermI1 α γ ν t j w ≤ -γ * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by
  rw [satisfiesHypoParamConds_iff] at hcond
  have hle := mul_nonpos_of_nonpos_of_nonneg (show -(ν / 2) + α * ν ≤ 0 by nlinarith)
    (modeGradNormSq_nonneg j w)
  rw [modeHypoTermI1_def]; linarith
/-- Young inequality bound on $I_2$. -/
theorem modeHypoTermI2_le {α β γ : ℝ} (hcond : SatisfiesHypoParamConds α β γ) (ν : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) :
    modeHypoTermI2 α β γ ν t j w ≤ -(1 / 2) * α * ν ^ 2 * t * ‖modeLaplacian j w‖ ^ 2 -
      (γ - 8 * β ^ 2 / α) * ν ^ 2 * t ^ 3 *
        ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2)) := by
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨hα, hβ, _, _, _, _, _, _⟩ := hcond
  set L : ℝ := ‖modeLaplacian j w‖; set D : ℝ := |(j : ℝ)| * ‖modeMulY (modeDerivY w)‖
  have h1 : -(⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re ≤
      L * D := by
    have h := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (modeLaplacian j w) ((Complex.I * (j : ℂ)) • modeMulY (modeDerivY w))))
    rwa [norm_I_mul_intCast_smul] at h
  have hc : 0 ≤ 4 * β * ν ^ 2 * t ^ 2 := by positivity
  have hcs : -4 * β * ν ^ 2 * t ^ 2 *
      (⟪modeLaplacian j w, (Complex.I * (j : ℂ)) • modeMulY (modeDerivY w)⟫_ℂ).re ≤
      4 * β * ν ^ 2 * t ^ 2 * (L * D) := by nlinarith
  have hsq : 0 ≤ ν ^ 2 * t * (α * L - 4 * β * t * D) ^ 2 := by positivity
  have hid : 2 * α * ((1 / 2) * α * ν ^ 2 * t * L ^ 2 +
      (8 * β ^ 2 / α) * ν ^ 2 * t ^ 3 * D ^ 2 - 4 * β * ν ^ 2 * t ^ 2 * (L * D)) =
      ν ^ 2 * t * (α * L - 4 * β * t * D) ^ 2 := by field_simp [hα.ne']; ring
  have hyoung : 4 * β * ν ^ 2 * t ^ 2 * (L * D) ≤
      (1 / 2) * α * ν ^ 2 * t * L ^ 2 + (8 * β ^ 2 / α) * ν ^ 2 * t ^ 3 * D ^ 2 := by nlinarith
  have hD2 : D ^ 2 ≤
      (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2) := by
    dsimp only [D]; rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg ((j : ℝ) ^ 2), sq_nonneg ‖modeMulY w‖]
  have hD2_mul := mul_le_mul_of_nonneg_left hD2
    (show 0 ≤ (8 * β ^ 2 / α) * ν ^ 2 * t ^ 3 by positivity)
  rw [modeHypoTermI2_def]; dsimp only [L] at hcs hyoung; linarith
/-- Nonpositivity of $I_2$ under `SatisfiesHypoParamConds` and $t \ge 0$. -/
theorem modeHypoTermI2_nonpos {α β γ : ℝ} (hcond : SatisfiesHypoParamConds α β γ) (ν : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) : modeHypoTermI2 α β γ ν t j w ≤ 0 := by
  have hle := modeHypoTermI2_le hcond ν ht j w
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨hα, _, _, _, h16, _, _, _⟩ := hcond
  have hγ : 0 ≤ γ - 8 * β ^ 2 / α := by rw [sub_nonneg, div_le_iff₀ hα]; nlinarith
  have h1 : 0 ≤ (1 / 2) * α * ν ^ 2 * t * ‖modeLaplacian j w‖ ^ 2 := by positivity
  have h2 : 0 ≤ (γ - 8 * β ^ 2 / α) * ν ^ 2 * t ^ 3 *
      ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + ‖modeMulY (modeDerivY w)‖ ^ 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hγ (sq_nonneg ν)) (by positivity)) (by positivity)
  linarith
/-- Young inequality bound on $I_3$. -/
theorem modeHypoTermI3_le {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 ≤ ν)
    (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) :
    modeHypoTermI3 α β ν t j w ≤ -(ν / 2) * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) -
      (β - 2 * α ^ 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨hα, _, _, _, _, _, _, _⟩ := hcond
  have hcs : -2 * α * ν * t * modeCrossInner j w ≤
      2 * α * ν * t * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖)) :=
    (by ring : -2 * α * ν * t * modeCrossInner j w = (2 * α * ν * t) * (-modeCrossInner j w)) ▸
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_modeCrossInner_le j w)) (by positivity)
  have hsq : 0 ≤ (ν / 2) * (‖modeDerivY w‖ - 2 * α * t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 := by
    positivity
  have hid : (-(ν / 2) * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) -
      (β - 2 * α ^ 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2)) - modeHypoTermI3 α β ν t j w =
      (ν / 2) * (‖modeDerivY w‖ - 2 * α * t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 +
        (2 * α * ν * t * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖)) -
          (-2 * α * ν * t * modeCrossInner j w)) := by
    rw [modeHypoTermI3_def, modeGradNormSq_def]
    linear_combination -2 * α ^ 2 * ν * t ^ 2 * ‖modeMulY w‖ ^ 2 * sq_abs (j : ℝ)
  linarith
/-- Nonpositivity of $I_3$ under `SatisfiesHypoParamConds`, $\nu \ge 0$, and $t \ge 0$. -/
theorem modeHypoTermI3_nonpos {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) : modeHypoTermI3 α β ν t j w ≤ 0 := by
  have hle := modeHypoTermI3_le hcond hν ht j w
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨_, hβ, _, _, _, h2α, _, _⟩ := hcond
  have h1 : 0 ≤ (ν / 2) * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by positivity
  have h2 : 0 ≤ (β - 2 * α ^ 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hν) (sq_nonneg t)) (by positivity)
  have h3 : 0 ≤ 2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by positivity
  linarith
/-- Repaired Young inequality bound on $I_4$ with $\alpha - 16\beta$. -/
theorem modeHypoTermI4_le_repaired {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) :
    modeHypoTermI4 α β ν t j w ≤ -(ν / 2) * (α - 16 * β) * modeGradNormSq j w -
      (β / 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨_, hβ, _, _, _, _, _, _⟩ := hcond
  have hcs : 4 * β * ν * t * modeCrossInner j w ≤
      4 * β * ν * t * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖)) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_modeCrossInner_le j w)) (by positivity)
  have hsq : 0 ≤ (β / 2) * ν * (4 * ‖modeDerivY w‖ - t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 := by
    positivity
  have hextra : 0 ≤ 8 * β * ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by positivity
  have hid : (-(ν / 2) * (α - 16 * β) * modeGradNormSq j w -
      (β / 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) -
      2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2)) - modeHypoTermI4 α β ν t j w =
      8 * β * ν * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) +
        (β / 2) * ν * (4 * ‖modeDerivY w‖ - t * |(j : ℝ)| * ‖modeMulY w‖) ^ 2 +
        (4 * β * ν * t * (‖modeDerivY w‖ * (|(j : ℝ)| * ‖modeMulY w‖)) -
          4 * β * ν * t * modeCrossInner j w) := by
    rw [modeHypoTermI4_def, modeGradNormSq_def]
    linear_combination -(β / 2) * ν * t ^ 2 * ‖modeMulY w‖ ^ 2 * sq_abs (j : ℝ)
  linarith
/-- Nonpositivity of $I_4$ under `SatisfiesHypoParamConds` (using $16\beta < \alpha$). -/
theorem modeHypoTermI4_nonpos {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) (w : ModeL2) : modeHypoTermI4 α β ν t j w ≤ 0 := by
  have hle := modeHypoTermI4_le_repaired hcond hν ht j w
  have h16 := hcond.sixteen_mul_beta_lt_alpha
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨_, hβ, _, _, _, _, _, _⟩ := hcond
  have h1 : 0 ≤ (ν / 2) * (α - 16 * β) * modeGradNormSq j w :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (modeGradNormSq_nonneg j w)
  have h2 : 0 ≤ (β / 2) * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2) := by positivity
  have h3 : 0 ≤ 2 * β * ν * t ^ 2 * ((j : ℝ) ^ 2 * ‖modeStreamDy j w‖ ^ 2) := by positivity
  linarith
/-- Repaired elliptic-commutator bound on $I_5$ with the sharp $1/3$ factor. -/
theorem modeHypoTermI5_le_repaired {α β γ ν : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (t : ℝ) (j : ℤ) {w : ModeL2} (hy : j ≠ 0 → MemModeY w) :
    modeHypoTermI5 β γ ν t j w ≤ -(1 / 3) * (2 * β - (9 / 2) * γ) * ν * t ^ 2 *
      ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) := by
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨_, hβ, _, _, _, _, _, _⟩ := hcond
  have hstr := mul_le_mul_of_nonneg_left (modeStreamGradDxNormSq_le j hy)
    (show 0 ≤ (4 / 3) * β * ν * t ^ 2 by positivity)
  rw [modeHypoTermI5_def]; linarith
/-- Nonpositivity of $I_5$ under `SatisfiesHypoParamConds` and $\nu \ge 0$. -/
theorem modeHypoTermI5_nonpos {α β γ ν : ℝ} (hcond : SatisfiesHypoParamConds α β γ) (hν : 0 ≤ ν)
    (t : ℝ) (j : ℤ) {w : ModeL2} (hy : j ≠ 0 → MemModeY w) :
    modeHypoTermI5 β γ ν t j w ≤ 0 := by
  have hle := modeHypoTermI5_le_repaired hcond hν t j hy
  rw [satisfiesHypoParamConds_iff] at hcond; obtain ⟨_, _, _, _, _, _, _, h9⟩ := hcond
  have := modeStreamGradDxNormSq_nonneg j w
  have hnonneg : 0 ≤ (1 / 3) * (2 * β - (9 / 2) * γ) * ν * t ^ 2 *
      ((j : ℝ) ^ 2 * ‖modeMulY w‖ ^ 2 + 2 * modeStreamGradDxNormSq j w) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hν)
      (sq_nonneg t)) (by positivity)
  linarith
/-- Static modewise hypocoercivity dissipation bound assuming $y w \in L^2$ for $j \ne 0$. -/
theorem modeHypoDerivRHS_le_of_memModeY {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (j : ℤ) {w : ModeL2} (hy : j ≠ 0 → MemModeY w) :
    modeHypoDerivRHS α β γ ν t j w ≤ -γ * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) := by
  rw [modeHypoDerivRHS_eq_sum_I]
  linarith [modeHypoTermI1_le hcond hν t j w, modeHypoTermI2_nonpos hcond ν ht j w,
    modeHypoTermI3_nonpos hcond hν ht j w, modeHypoTermI4_nonpos hcond hν ht j w,
    modeHypoTermI5_nonpos hcond hν t j hy]
/-- Static modewise hypocoercivity dissipation bound on `MemModePoiseuilleDomain j`. -/
theorem modeHypoDerivRHS_le {α β γ ν t : ℝ} (hcond : SatisfiesHypoParamConds α β γ)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) {j : ℤ} {w : ModeL2} (hw : MemModePoiseuilleDomain j w) :
    modeHypoDerivRHS α β γ ν t j w ≤ -γ * ν ^ 2 * t ^ 3 * ((j : ℝ) ^ 2 * ‖w‖ ^ 2) :=
  modeHypoDerivRHS_le_of_memModeY hcond hν ht j (fun hj ↦ memModeY_of_memModeY2 (hw.2 hj))
private def gaussProfile (b : ℝ) (y : ℝ) : ℂ :=
  Complex.exp ((((-1 : ℂ) + (b : ℂ) * Complex.I) / 2) * (y : ℂ) ^ 2)
private lemma gaussProfile_zero (y : ℝ) : gaussProfile 0 y = (Real.exp (-(y ^ 2) / 2) : ℂ) := by
  unfold gaussProfile; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
private lemma norm_gaussProfile (b : ℝ) (y : ℝ) :
    ‖gaussProfile b y‖ = Real.exp (-(y ^ 2) / 2) := by
  unfold gaussProfile
  rw [show (((-1 : ℂ) + (b : ℂ) * Complex.I) / 2) * (y : ℂ) ^ 2 =
      ((-(y ^ 2) / 2 : ℝ) : ℂ) + ((b * y ^ 2 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
private lemma contDiff_gaussProfile (b : ℝ) : ContDiff ℝ 1 (gaussProfile b) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))
private lemma deriv_gaussProfile (b : ℝ) (y : ℝ) : deriv (gaussProfile b) y =
    ((-1 : ℂ) + (b : ℂ) * Complex.I) * ((y : ℂ) * gaussProfile b y) := by
  set c : ℂ := (-1 : ℂ) + (b : ℂ) * Complex.I
  have hin : HasDerivAt (fun z : ℝ ↦ (c / 2) * (z : ℂ) ^ 2) (c * (y : ℂ)) y :=
    ((((hasDerivAt_id' y).ofReal_comp).pow 2).const_mul (c / 2)).congr_deriv
      (by simp [pow_one]; ring)
  exact (((Complex.hasDerivAt_exp _).comp y hin).congr_deriv (by unfold gaussProfile; ring)).deriv
private lemma integrable_gaussProfile (b : ℝ) : Integrable (gaussProfile b) volume :=
  (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by positivity)).mono'
    (contDiff_gaussProfile b).continuous.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [norm_gaussProfile]; exact le_of_eq (by congr 1; ring))
private lemma memLp_gaussProfile (b : ℝ) : MemLp (gaussProfile b) 2 volume :=
  (Lp.memLp modeGaussian).mono (contDiff_gaussProfile b).continuous.aestronglyMeasurable <| by
    filter_upwards [coeFn_modeGaussian] with y hy
    rw [hy, norm_gaussProfile, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
private def modeGauss (b : ℝ) : ModeL2 := (memLp_gaussProfile b).toLp (gaussProfile b)
private lemma coeFn_modeGauss (b : ℝ) : (modeGauss b : ℝ → ℂ) =ᵐ[volume] gaussProfile b :=
  (memLp_gaussProfile b).coeFn_toLp
private lemma modeGauss_zero_eq : modeGauss 0 = modeGaussian := Lp.ext_iff.mpr <| by
  filter_upwards [coeFn_modeGauss 0, coeFn_modeGaussian] with y h1 h2
  rw [h1, h2, gaussProfile_zero]
private lemma norm_modeGauss (b : ℝ) : ‖modeGauss b‖ = ‖modeGaussian‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) <| by
    filter_upwards [coeFn_modeGauss b, coeFn_modeGaussian] with y h1 h2
    rw [h1, h2, norm_gaussProfile, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
private lemma memModeY2_modeGauss (b : ℝ) : MemModeY2 (modeGauss b) :=
  memModeY2_modeGaussian.mono
    ((Complex.continuous_ofReal.pow 2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) <| by
    filter_upwards [coeFn_modeGauss b, coeFn_modeGaussian] with y h1 h2
    rw [h1, h2, norm_mul, norm_mul, norm_gaussProfile, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
private lemma norm_modeMulY_modeGauss (b : ℝ) :
    ‖modeMulY (modeGauss b)‖ = ‖modeMulY modeGaussian‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) <| by
    filter_upwards [coeFn_modeMulY (memModeY_of_memModeY2 (memModeY2_modeGauss b)),
      coeFn_modeMulY (memModeY_of_memModeY2 memModeY2_modeGaussian),
      coeFn_modeGauss b, coeFn_modeGaussian] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4, norm_mul, norm_mul, norm_gaussProfile, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
private lemma memModeH1_modeGauss (b : ℝ) :
    MemModeH1 (modeGauss b) ∧
      modeDerivY (modeGauss b) = ((-1 : ℂ) + (b : ℂ) * Complex.I) • modeMulY (modeGauss b) := by
  set c : ℂ := (-1 : ℂ) + (b : ℂ) * Complex.I
  have hy1 : MemModeY (modeGauss b) := memModeY_of_memModeY2 (memModeY2_modeGauss b)
  have hdf1 : Integrable (deriv (gaussProfile b)) volume :=
    ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 4 by positivity)).const_mul ‖c‖).mono'
      (((contDiff_gaussProfile b).continuous_deriv le_rfl).aestronglyMeasurable)
      (.of_forall fun y ↦ by
        rw [deriv_gaussProfile, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_gaussProfile]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
        have hyle : |y| ≤ Real.exp (y ^ 2 / 4) := by
          linarith [sq_nonneg (|y| / 2 - 1), sq_abs y, Real.add_one_le_exp (y ^ 2 / 4)]
        exact (mul_le_mul_of_nonneg_right hyle (Real.exp_nonneg _)).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring))
  have hdf2 : MemLp (deriv (gaussProfile b)) 2 volume :=
    (hy1.const_mul c).ae_eq <| by
      filter_upwards [coeFn_modeGauss b] with y hy; rw [hy, deriv_gaussProfile]
  have h1 := memModeH1_of_contDiff (contDiff_gaussProfile b) (integrable_gaussProfile b)
    (memLp_gaussProfile b) hdf1 hdf2
  have hd := modeDerivY_of_contDiff (contDiff_gaussProfile b) (integrable_gaussProfile b)
    (memLp_gaussProfile b) hdf1 hdf2
  refine ⟨h1, hd.trans (Lp.ext_iff.mpr ?_)⟩
  filter_upwards [hdf2.coeFn_toLp, Lp.coeFn_smul c (modeMulY (modeGauss b)),
    coeFn_modeMulY hy1, coeFn_modeGauss b] with y h_df h_sm h_y h_g
  rw [h_df, h_sm, Pi.smul_apply, smul_eq_mul, h_y, h_g, deriv_gaussProfile]
private lemma memModePoiseuilleDomain_modeGauss (b : ℝ) (j : ℤ) :
    MemModePoiseuilleDomain j (modeGauss b) := by
  set c : ℂ := (-1 : ℂ) + (b : ℂ) * Complex.I
  obtain ⟨hh1, hd⟩ := memModeH1_modeGauss b
  have hy2 := memModeY2_modeGauss b; have hy1 := memModeY_of_memModeY2 hy2
  have hdy : MemModeY (modeDerivY (modeGauss b)) := (hy2.const_mul c).ae_eq <| by
    filter_upwards [hd ▸ Lp.coeFn_smul c (modeMulY (modeGauss b)),
      coeFn_modeMulY hy1] with y h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]; ring
  exact ⟨memModeH2_iff_memModeH1_modeDerivY.mpr
    ⟨hh1, hd ▸ memModeH1_smul c (memModeH1_modeMulY hh1 hy1 hdy).1⟩, fun _ ↦ hy2⟩
/-- Chirped Gaussian mode $y \mapsto \exp((-1 + 3i) y^2 / 2)$ in `ModeL2`. -/
def modeChirpedGaussian : ModeL2 := modeGauss 3
theorem coeFn_modeChirpedGaussian :
    (modeChirpedGaussian : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ Complex.exp ((((-1 : ℂ) + 3 * Complex.I) / 2) * (y : ℂ) ^ 2) := by
  rw [modeChirpedGaussian]
  exact (coeFn_modeGauss 3).mono fun y hy ↦ by rw [hy]; unfold gaussProfile; push_cast; rfl
theorem modeChirpedGaussian_ne_zero : modeChirpedGaussian ≠ 0 := by
  rw [← norm_ne_zero_iff, modeChirpedGaussian, norm_modeGauss]
  exact norm_ne_zero_iff.mpr modeGaussian_ne_zero
theorem memModePoiseuilleDomain_modeChirpedGaussian (j : ℤ) :
    MemModePoiseuilleDomain j modeChirpedGaussian := memModePoiseuilleDomain_modeGauss 3 j
private lemma norm_modeMulY_modeGaussian_sq :
    ‖modeMulY modeGaussian‖ ^ 2 = (1 / 2) * ‖modeGaussian‖ ^ 2 := by
  have hd : modeDerivY modeGaussian = -modeMulY modeGaussian := by
    have h := (memModeH1_modeGauss 0).2; rw [modeGauss_zero_eq] at h; simpa using h
  have hibp := two_mul_re_inner_modeDerivY_modeMulY
    (memModeH1_of_memModeH2 memModeH2_modeGaussian) (memModeY_of_memModeY2 memModeY2_modeGaussian)
  rw [hd, inner_neg_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hibp; linarith
/-- Static counterexample on `modeChirpedGaussian` showing that the un-repaired $\alpha - 4\beta$
bound for $I_4$ fails strictly at $t = 4$, $j = 1$. -/
theorem modeHypoTermI4_gt_unrepaired (α : ℝ) {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) :
    modeHypoTermI4 α β ν 4 1 modeChirpedGaussian >
      -(ν / 2) * (α - 4 * β) * modeGradNormSq 1 modeChirpedGaussian -
        (β / 2) * ν * 4 ^ 2 * ((1 : ℝ) ^ 2 * ‖modeMulY modeChirpedGaussian‖ ^ 2) -
        2 * β * ν * 4 ^ 2 * ((1 : ℝ) ^ 2 * ‖modeStreamDy 1 modeChirpedGaussian‖ ^ 2) := by
  have hnorm : ‖modeChirpedGaussian‖ = ‖modeGaussian‖ := norm_modeGauss 3
  have hynorm : ‖modeMulY modeChirpedGaussian‖ ^ 2 = (1 / 2) * ‖modeGaussian‖ ^ 2 := by
    rw [modeChirpedGaussian, norm_modeMulY_modeGauss 3, norm_modeMulY_modeGaussian_sq]
  have hd : modeDerivY modeChirpedGaussian =
      ((-1 : ℂ) + 3 * Complex.I) • modeMulY modeChirpedGaussian := by
    simpa [modeChirpedGaussian] using (memModeH1_modeGauss 3).2
  have hc10 : ‖(-1 : ℂ) + 3 * Complex.I‖ ^ 2 = 10 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hdnorm : ‖modeDerivY modeChirpedGaussian‖ ^ 2 = 5 * ‖modeGaussian‖ ^ 2 := by
    rw [hd, norm_smul, mul_pow, hynorm, hc10]; ring
  have hcross : modeCrossInner 1 modeChirpedGaussian = (3 / 2) * ‖modeGaussian‖ ^ 2 := by
    rw [modeCrossInner_def, hd, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    simp only [Int.cast_one, mul_one, map_add, map_neg, map_one, map_mul, Complex.conj_I,
      map_ofNat, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    rw [hynorm]; ring
  have hg_pos : 0 < ‖modeGaussian‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr modeGaussian_ne_zero)
  have hpos : 0 < 8 * β * ν * ‖modeGaussian‖ ^ 2 := by positivity
  rw [modeHypoTermI4_def, modeGradNormSq_def, Int.cast_one, hnorm, hdnorm, hcross, hynorm]
  linarith
private lemma norm_modeLaplacian_one_modeGaussian_sq :
    ‖modeLaplacian 1 modeGaussian‖ ^ 2 = (11 / 4) * ‖modeGaussian‖ ^ 2 := by
  have hg2 := memModeH2_modeGaussian; have hg1 := memModeH1_of_memModeH2 hg2
  have hy2 := memModeY2_modeGaussian; have hy1 := memModeY_of_memModeY2 hy2
  have hd : modeDerivY modeGaussian = -modeMulY modeGaussian := by
    have h := (memModeH1_modeGauss 0).2; rw [modeGauss_zero_eq] at h; simpa using h
  have hdy : MemModeY (modeDerivY modeGaussian) := memModeY_modeDerivY hg2 hy2
  obtain ⟨hy_h1, hdy_eq⟩ := memModeH1_modeMulY hg1 hy1 hdy
  have hyy : modeMulY (-modeMulY modeGaussian) = -modeMulY2 modeGaussian := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_modeMulY (hd ▸ hdy), Lp.coeFn_neg (modeMulY modeGaussian),
      coeFn_modeMulY hy1, Lp.coeFn_neg (modeMulY2 modeGaussian), coeFn_modeMulY2 hy2]
      with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.neg_apply, h3, h4, Pi.neg_apply, h5]; ring
  have hd2 : modeDerivY2 modeGaussian = modeMulY2 modeGaussian - modeGaussian := by
    rw [modeDerivY2_eq_modeDerivY_modeDerivY hg2, hd, modeDerivY_neg hy_h1, hdy_eq, hd, hyy]; abel
  have hcub := two_mul_re_inner_modeMulY2_modeMulY_modeDerivY hg1 hy2 hdy
  rw [hd, hyy, inner_neg_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hcub
  have hy2_norm : ‖modeMulY2 modeGaussian‖ ^ 2 = (3 / 4) * ‖modeGaussian‖ ^ 2 := by
    linarith [norm_modeMulY_modeGaussian_sq]
  have hd2_norm : ‖modeDerivY2 modeGaussian‖ ^ 2 = (3 / 4) * ‖modeGaussian‖ ^ 2 := by
    rw [hd2, norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, re_inner_modeMulY2_self hy2]
    linarith [norm_modeMulY_modeGaussian_sq, hy2_norm]
  rw [norm_modeLaplacian_sq 1 hg2, Int.cast_one, hd, norm_neg, norm_modeMulY_modeGaussian_sq,
    hd2_norm]; ring
/-- Static counterexample on `modeGaussian` showing that the undivided inequality for $I_5$ fails
strictly for all $\varepsilon \in (0, 2/165)$, $\nu > 0$, $t \ne 0$ at $j = 1$. -/
theorem modeHypoTermI5_gt_undivided {ε ν t : ℝ} (hε0 : 0 < ε) (hε : ε < 2 / 165) (hν : 0 < ν)
    (ht : t ≠ 0) :
    modeHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t 1 modeGaussian >
      -(2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
        ((1 : ℝ) ^ 2 * ‖modeMulY modeGaussian‖ ^ 2 +
          2 * modeStreamGradDxNormSq 1 modeGaussian) := by
  set g := modeGaussian
  have hdx_ge : (4 / 11) * ‖g‖ ^ 2 ≤ ‖modeStreamDx 1 g‖ ^ 2 := by
    have hinv := congrArg Complex.re
      (inner_invModeLaplacian_modeLaplacian_self (j := 1) one_ne_zero memModeH2_modeGaussian)
    rw [Complex.ofReal_re] at hinv
    have hcs : ‖g‖ ^ 2 ≤ ‖invModeLaplacian 1 g‖ * ‖modeLaplacian 1 g‖ := by
      rw [← hinv]
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    have hdx_eq : ‖modeStreamDx 1 g‖ = ‖invModeLaplacian 1 g‖ := by
      change ‖(Complex.I * ((1 : ℤ) : ℂ)) • invModeLaplacian 1 g‖ = _
      rw [norm_I_mul_intCast_smul, Int.cast_one, abs_one, one_mul]
    rw [← hdx_eq] at hcs
    have hsq := pow_le_pow_left₀ (sq_nonneg ‖g‖) hcs 2
    rw [mul_pow, norm_modeLaplacian_one_modeGaussian_sq] at hsq
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr modeGaussian_ne_zero)
    nlinarith
  have hgrad_le : ‖modeMulY g‖ ^ 2 + 2 * modeStreamGradDxNormSq 1 g ≤ (5 / 2) * ‖g‖ ^ 2 := by
    linarith [norm_modeMulY_modeGaussian_sq, modeStreamGradDxNormSq_le_norm_sq 1 g]
  have hdiff : modeHypoTermI5 (hypoBeta ε) (hypoGamma ε) ν t 1 g -
      (-(2 * hypoBeta ε - (9 / 2) * hypoGamma ε) * ν * t ^ 2 *
        ((1 : ℝ) ^ 2 * ‖modeMulY g‖ ^ 2 + 2 * modeStreamGradDxNormSq 1 g)) =
      ν * t ^ 2 * (4 * hypoBeta ε * ‖modeStreamDx 1 g‖ ^ 2 -
        3 * hypoGamma ε * (‖modeMulY g‖ ^ 2 + 2 * modeStreamGradDxNormSq 1 g)) := by
    rw [modeHypoTermI5_def, modeStreamGradDxNormSq_def, Int.cast_one]; ring
  have hβ : 0 < hypoBeta ε := by rw [hypoBeta_apply]; positivity
  have hγ : 0 < hypoGamma ε := by rw [hypoGamma_apply]; positivity
  have hbrack : (16 / 11 * hypoBeta ε - 15 / 2 * hypoGamma ε) * ‖g‖ ^ 2 ≤
      4 * hypoBeta ε * ‖modeStreamDx 1 g‖ ^ 2 -
        3 * hypoGamma ε * (‖modeMulY g‖ ^ 2 + 2 * modeStreamGradDxNormSq 1 g) := by nlinarith
  have hcoef : 0 < 16 / 11 * hypoBeta ε - 15 / 2 * hypoGamma ε := by
    rw [hypoBeta_apply, hypoGamma_apply,
      show 16 / 11 * ε ^ 3 - 15 / 2 * (16 * ε ^ 4) = ε ^ 3 * (16 / 11 - 120 * ε) by ring]
    exact mul_pos (by positivity) (by linarith)
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr modeGaussian_ne_zero)
  have hnt : 0 < ν * t ^ 2 := mul_pos hν (sq_pos_of_ne_zero ht)
  have hpos := mul_pos hnt (mul_pos hcoef hg_pos)
  linarith [mul_le_mul_of_nonneg_left hbrack hnt.le]

end Papers.arxiv_2108_11602
