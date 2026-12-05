module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Smooth Plurisubharmonic Cutoff Perturbation on Product Domains

This module formalizes the smooth cutoff perturbation lemma from Section 3 of Tobias Harz,
"On smoothing of plurisubharmonic functions on unbounded domains" (`arXiv:2104.14448`):

1. **Glaeser's inequality on `[0, ∞)`**
   (`Papers.arxiv_2104_14448.sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one`): for any `C^∞`
   function `lam : ℝ → ℝ` on `[0, ∞)` taking values in `[0, 1]` with `{t ≥ 0 | 0 < lam t} = [0, 1)`
   and `lam ≡ 1` near `0`, there exists `L > 0` such that `(deriv lam t) ^ 2 ≤ L * lam t` for all
   `t ≥ 0`. This holds unconditionally via second-order Taylor expansion (Glaeser's inequality),
   avoiding any L'Hospital oscillation issues near `1`.
2. **Smooth cutoff existence**
   (`Papers.arxiv_2104_14448.exists_smooth_cutoff_unitInterval`): explicit construction of a
   smooth cutoff `lam : ℝ → ℝ` satisfying the lemma's hypotheses via `Real.smoothTransition`.
3. **Product-domain plurisubharmonic perturbation**
   (`Papers.arxiv_2104_14448.exists_const_psh_and_strictlyPsh_cutoff_prod` and
   `Papers.arxiv_2104_14448.exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod`):
   for any complex inner product space `W`, any smooth cutoff `lam` as above, and every `R > 0`,
   there exists `C > 0` such that `S (z₁, z') = lam (‖z₁‖ ^ 2) * ‖z'‖ ^ 2 + C * ‖z₁‖ ^ 2` is smooth
   on `ℂ × W`, plurisubharmonic on `ℂ × B(0, R)`, and strictly plurisubharmonic at every point of
   `𝔻 × B(0, R)` (and in the `Complex.IsStrictlyPlurisubharmonicOn` perturbation sense when `W` is
   finite-dimensional).

## Main declarations

* `Papers.arxiv_2104_14448.sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one`: Glaeser's
  inequality `(deriv lam t) ^ 2 ≤ L * lam t` for smooth nonnegative cutoffs supported in `[0, 1]`.
* `Papers.arxiv_2104_14448.exists_smooth_cutoff_unitInterval`: existence of a smooth cutoff
  `lam : ℝ → ℝ` with values in `[0, 1]`, `{lam > 0} ∩ [0, ∞) = [0, 1)`, and `lam ≡ 1` near `0`.
* `Papers.arxiv_2104_14448.exists_const_psh_and_strictlyPsh_cutoff_prod`: the Section 3 smooth
  perturbation lemma for `S (z₁, z') = lam (‖z₁‖ ^ 2) * ‖z'‖ ^ 2 + C * ‖z₁‖ ^ 2` on `ℂ × W`
  (pointwise Levi-form strict plurisubharmonicity).
* `Papers.arxiv_2104_14448.exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod`:
  finite-dimensional corollary giving `Complex.IsStrictlyPlurisubharmonicOn` on `𝔻 × B(0, R)`.

## Source correspondence

In `main.tex` (Section 3, lines 385–427):

* Smooth cutoff `λ : [0, ∞) → [0, 1]` with `{λ > 0} = [0, 1)` and `λ ≡ 1` near `0`:
  `Papers.arxiv_2104_14448.exists_smooth_cutoff_unitInterval`.
* Unnumbered Lemma at the end of Section 3 (lines 396–427):
  `Papers.arxiv_2104_14448.exists_const_psh_and_strictlyPsh_cutoff_prod` and
  `Papers.arxiv_2104_14448.exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod`, using
  `Papers.arxiv_2104_14448.sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

/-! ### Smooth extension and Glaeser's inequality on `[0, ∞)` -/

section CutoffExtension

/-- Extend a function `lam : ℝ → ℝ` by `1` on `(-∞, 0)`. When `lam` is `C^∞` on `[0, ∞)` and
equals `1` on `[0, δ)` for some `δ > 0`, this extension is globally `C^∞` on `ℝ`. -/
private noncomputable def extendCutoff (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 1 else lam t

private lemma extendCutoff_eq_of_nonneg {lam : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    extendCutoff lam t = lam t :=
  ite_eq_right (not_lt.2 ht)

private lemma extendCutoff_eventuallyEq_one {lam : ℝ → ℝ} {δ : ℝ}
    (h1 : ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) {t : ℝ} (ht : t < δ) :
    extendCutoff lam =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  unfold extendCutoff
  split_ifs with hs0
  · rfl
  · exact h1 s ⟨not_lt.1 hs0, hs⟩

private lemma extendCutoff_eventuallyEq_self {lam : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    extendCutoff lam =ᶠ[𝓝 t] lam := by
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact extendCutoff_eq_of_nonneg hs.le

private lemma contDiff_extendCutoff {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) :
    ContDiff ℝ (⊤ : ℕ∞) (extendCutoff lam) := by
  obtain ⟨δ, hδ, h1⟩ := hone
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t δ with ht | ht
  · exact contDiffAt_const.congr_of_eventuallyEq (extendCutoff_eventuallyEq_one h1 ht)
  · have ht0 : 0 < t := hδ.trans_le ht
    have hlam_at : ContDiffAt ℝ (⊤ : ℕ∞) lam t :=
      hsmooth.contDiffAt (mem_of_superset (Ioi_mem_nhds ht0) Ioi_subset_Ici_self)
    exact hlam_at.congr_of_eventuallyEq (extendCutoff_eventuallyEq_self ht0)

private lemma extendCutoff_nonneg {lam : ℝ → ℝ}
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 ≤ extendCutoff lam t := by
  unfold extendCutoff
  split_ifs with ht
  · exact zero_le_one
  · exact (hrange t (not_lt.1 ht)).1

private lemma extendCutoff_eq_zero_of_one_le {lam : ℝ → ℝ}
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1) {t : ℝ} (ht : 1 ≤ t) :
    extendCutoff lam t = 0 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [extendCutoff_eq_of_nonneg ht0]
  have hge : 0 ≤ lam t := (hrange t ht0).1
  have hnotpos : ¬ 0 < lam t := by
    rw [hpos t ht0]
    exact not_lt.2 ht
  exact le_antisymm (not_lt.1 hnotpos) hge

private lemma deriv_extendCutoff_eq_zero_of_one_le {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    deriv (extendCutoff lam) t = 0 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (extendCutoff lam) := contDiff_extendCutoff hsmooth hone
  have hcont : Continuous (deriv (extendCutoff lam)) :=
    (hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
  have hgt : ∀ s : ℝ, 1 < s → deriv (extendCutoff lam) s = 0 := fun s hs ↦ by
    have heq : extendCutoff lam =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact extendCutoff_eq_zero_of_one_le hrange hpos hy.le
    rw [heq.deriv_eq, deriv_const]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hlim : Tendsto (deriv (extendCutoff lam)) (𝓝[>] (1 : ℝ))
        (𝓝 (deriv (extendCutoff lam) 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (deriv (extendCutoff lam)) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' <|
        eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦ (hgt s hs).symm)
    exact tendsto_nhds_unique hlim hlim0
  · exact hgt t hlt

private lemma iteratedDeriv_two_extendCutoff_eq_zero_of_one_le {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1)
    {t : ℝ} (ht : 1 ≤ t) :
    iteratedDeriv 2 (extendCutoff lam) t = 0 := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (extendCutoff lam) := contDiff_extendCutoff hsmooth hone
  have hcont : Continuous (iteratedDeriv 2 (extendCutoff lam)) :=
    (hcd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_iteratedDeriv 2 le_rfl
  have hgt : ∀ s : ℝ, 1 < s → iteratedDeriv 2 (extendCutoff lam) s = 0 := fun s hs ↦ by
    have heq : deriv (extendCutoff lam) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact deriv_extendCutoff_eq_zero_of_one_le hsmooth hrange hpos hone hy.le
    rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, deriv_const]
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hlim : Tendsto (iteratedDeriv 2 (extendCutoff lam)) (𝓝[>] (1 : ℝ))
        (𝓝 (iteratedDeriv 2 (extendCutoff lam) 1)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0 : Tendsto (iteratedDeriv 2 (extendCutoff lam)) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' <|
        eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦ (hgt s hs).symm)
    exact tendsto_nhds_unique hlim hlim0
  · exact hgt t hlt

private lemma sq_deriv_extendCutoff_le {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, (deriv (extendCutoff lam) t) ^ 2 ≤ L * extendCutoff lam t := by
  let g : ℝ → ℝ := extendCutoff lam
  have hcd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_extendCutoff hsmooth hone
  have hcd2 : ContDiff ℝ 2 g := hcd.of_le (by simp)
  have hcont2 : Continuous (iteratedDeriv 2 g) := hcd2.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont2.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ y : ℝ, |iteratedDeriv 2 g y| ≤ M := fun y ↦ by
    by_cases hy0 : y ≤ 0
    · obtain ⟨δ, hδ, h1⟩ := hone
      have hd1 : deriv g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (hy0.trans_lt hδ)] with s hs
        rw [(extendCutoff_eventuallyEq_one h1 hs).deriv_eq, deriv_const]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, deriv_const, abs_zero]
      exact hM_pos.le
    · by_cases hy1 : 1 ≤ y
      · rw [iteratedDeriv_two_extendCutoff_eq_zero_of_one_le hsmooth hrange hpos hone hy1,
          abs_zero]
        exact hM_pos.le
      · have hyIcc : y ∈ Icc (0 : ℝ) 2 :=
          ⟨le_of_not_ge hy0, (lt_of_not_ge hy1).le.trans (by norm_num)⟩
        have hbd : |iteratedDeriv 2 g y| ≤ M₀ := by
          simpa [Real.norm_eq_abs] using hM₀ y hyIcc
        exact hbd.trans (le_max_left _ _)
  refine ⟨2 * M, by positivity, fun t ↦ ?_⟩
  change (deriv g t) ^ 2 ≤ (2 * M) * g t
  by_cases hd0 : deriv g t = 0
  · rw [hd0, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (extendCutoff_nonneg hrange t)
  · let h : ℝ := -deriv g t / M
    have hh_ne : h ≠ 0 := div_ne_zero (neg_ne_zero.2 hd0) hM_pos.ne'
    have htx : t ≠ t + h := fun heq ↦ hh_ne (by linarith)
    have htaylor := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 1) htx
      hcd2.contDiffOn
    obtain ⟨ξ, _, hrem⟩ := htaylor
    have ht1 : taylorWithinEval g 1 (uIcc t (t + h)) t (t + h) = g t + deriv g t * h := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have hdw : derivWithin g (uIcc t (t + h)) t = deriv g t :=
        ((hcd2.differentiable (by norm_num)).differentiableAt.hasDerivAt.hasDerivWithinAt
          ).derivWithin (uniqueDiffOn_uIcc htx t left_mem_uIcc)
      simp [iteratedDerivWithin_one, hdw]
      ring
    rw [ht1] at hrem
    have hrem' : g (t + h) = g t + deriv g t * h + iteratedDeriv 2 g ξ * h ^ 2 / 2 := by
      have hfac : (2 : ℕ).factorial = 2 := by norm_num
      have hsub : t + h - t = h := by ring
      rw [hsub, hfac] at hrem
      push_cast at hrem
      linarith
    have hg_nonneg : 0 ≤ g (t + h) := extendCutoff_nonneg hrange (t + h)
    have hupper : iteratedDeriv 2 g ξ * h ^ 2 / 2 ≤ M * h ^ 2 / 2 := by
      have hle : iteratedDeriv 2 g ξ ≤ M := (le_abs_self _).trans (hM_bound ξ)
      have hsq : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    have hstep : 0 ≤ g t + deriv g t * h + M * h ^ 2 / 2 := by linarith
    have halg : g t + deriv g t * h + M * h ^ 2 / 2 = g t - (deriv g t) ^ 2 / (2 * M) := by
      dsimp only [h]
      field_simp [hM_pos.ne']
      ring
    rw [halg] at hstep
    have hdiv : (deriv g t) ^ 2 / (2 * M) ≤ g t := by linarith
    have hmul : (deriv g t) ^ 2 ≤ g t * (2 * M) :=
      (div_le_iff₀ (show (0 : ℝ) < 2 * M by positivity)).1 hdiv
    linarith

/-- **Glaeser's inequality for smooth cutoffs on `[0, ∞)`.** If `lam : ℝ → ℝ` is `C^∞` on `[0, ∞)`
with values in `[0, 1]`, `{t ≥ 0 | 0 < lam t} = [0, 1)`, and `lam ≡ 1` near `0`, then there exists
`L > 0` such that `(deriv lam t) ^ 2 ≤ L * lam t` for every `t ≥ 0`. -/
theorem sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ Ici (0 : ℝ), (deriv lam t) ^ 2 ≤ L * lam t := by
  obtain ⟨L, hL, hbound⟩ := sq_deriv_extendCutoff_le hsmooth hrange hpos hone
  refine ⟨L, hL, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨δ, hδ, h1⟩ := hone
    by_cases hd : DifferentiableAt ℝ lam 0
    · have hdw : derivWithin lam (Ici 0) 0 = 0 := by
        have heq : lam =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ico_mem_nhdsGE hδ] with s hs
          exact h1 s hs
        have hhd : HasDerivWithinAt lam 0 (Ici 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).congr_of_eventuallyEq
            heq (h1 0 ⟨le_rfl, hδ⟩)
        exact hhd.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
      have hd0 : deriv lam 0 = 0 := by
        rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici), hdw]
      rw [hd0, zero_pow two_ne_zero]
      exact mul_nonneg hL.le (hrange 0 le_rfl).1
    · rw [deriv_zero_of_not_differentiableAt hd, zero_pow two_ne_zero]
      exact mul_nonneg hL.le (hrange 0 le_rfl).1
  · have hdeq : deriv (extendCutoff lam) t = deriv lam t :=
      (extendCutoff_eventuallyEq_self ht_pos).deriv_eq
    have hval : extendCutoff lam t = lam t := extendCutoff_eq_of_nonneg ht
    simpa only [hdeq, hval] using hbound t

end CutoffExtension

/-! ### Explicit smooth cutoff function on `[0, ∞)` -/

/-- **Existence of a smooth cutoff function on `[0, ∞)`.** There exists a `C^∞` function
`lam : ℝ → ℝ` such that `lam t ∈ [0, 1]` for all `t ≥ 0`, `{t ≥ 0 | 0 < lam t} = [0, 1)`, and
`lam ≡ 1` on `[0, 1 / 2)`. -/
theorem exists_smooth_cutoff_unitInterval :
    ∃ lam : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) lam ∧
      (∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) := by
  refine ⟨fun t ↦ Real.smoothTransition (2 * (1 - t)), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  · intro t _
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t _
    constructor
    · intro hpos
      by_contra! hge
      have hzero : Real.smoothTransition (2 * (1 - t)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      linarith
    · intro hlt
      exact Real.smoothTransition.pos_of_pos (by linarith)
  · refine ⟨1 / 2, by norm_num, fun t ht ↦ ?_⟩
    exact Real.smoothTransition.one_of_one_le (by linarith [ht.2])

/-! ### Levi form of the product-domain cutoff perturbation -/

section SmoothPerturbation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma fderiv_norm_sq_complex_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x v : E) :
    fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) x v = 2 * (⟪x, v⟫_ℂ).re := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [fderiv_norm_sq_apply]
  simp [real_inner_eq_re_inner]

private lemma fderiv_norm_sq_fst_apply (z ξ : ℂ × W) :
    fderiv ℝ (fun p : ℂ × W ↦ ‖p.1‖ ^ 2) z ξ = 2 * (⟪z.1, ξ.1⟫_ℂ).re := by
  have hd : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z.1) z.1 :=
    ((contDiff_norm_sq (n := 1) ℂ).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun p : ℂ × W ↦ ‖p.1‖ ^ 2)
      ((fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z.1).comp (ContinuousLinearMap.fst ℝ ℂ W)) z :=
    hd.comp z (ContinuousLinearMap.fst ℝ ℂ W).hasFDerivAt
  rw [hcomp.fderiv]
  exact fderiv_norm_sq_complex_apply z.1 ξ.1

private lemma fderiv_norm_sq_snd_apply (z ξ : ℂ × W) :
    fderiv ℝ (fun p : ℂ × W ↦ ‖p.2‖ ^ 2) z ξ = 2 * (⟪z.2, ξ.2⟫_ℂ).re := by
  have hd : HasFDerivAt (fun w : W ↦ ‖w‖ ^ 2) (fderiv ℝ (fun w : W ↦ ‖w‖ ^ 2) z.2) z.2 :=
    ((contDiff_norm_sq (n := 1) ℂ).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun p : ℂ × W ↦ ‖p.2‖ ^ 2)
      ((fderiv ℝ (fun w : W ↦ ‖w‖ ^ 2) z.2).comp (ContinuousLinearMap.snd ℝ ℂ W)) z :=
    hd.comp z (ContinuousLinearMap.snd ℝ ℂ W).hasFDerivAt
  rw [hcomp.fderiv]
  exact fderiv_norm_sq_complex_apply z.2 ξ.2

private lemma extendRCLike_fderiv_norm_sq_fst_apply (z ξ : ℂ × W) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun p : ℂ × W ↦ ‖p.1‖ ^ 2) z) ξ =
      2 * ⟪z.1, ξ.1⟫_ℂ := by
  apply Complex.ext
  · simp [StrongDual.extendRCLike_apply, fderiv_norm_sq_fst_apply]
  · simp only [StrongDual.extendRCLike_apply, RCLike.I_to_complex, Complex.coe_algebraMap,
      sub_im, mul_im, I_re, I_im, zero_mul, one_mul, add_zero, ofReal_im, ofReal_re, zero_sub,
      re_ofNat, im_ofNat]
    rw [fderiv_norm_sq_fst_apply]
    have hsmul : (I • ξ).1 = I • ξ.1 := rfl
    rw [hsmul, inner_smul_right]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    ring

private lemma extendRCLike_fderiv_norm_sq_snd_apply (z ξ : ℂ × W) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun p : ℂ × W ↦ ‖p.2‖ ^ 2) z) ξ =
      2 * ⟪z.2, ξ.2⟫_ℂ := by
  apply Complex.ext
  · simp [StrongDual.extendRCLike_apply, fderiv_norm_sq_snd_apply]
  · simp only [StrongDual.extendRCLike_apply, RCLike.I_to_complex, Complex.coe_algebraMap,
      sub_im, mul_im, I_re, I_im, zero_mul, one_mul, add_zero, ofReal_im, ofReal_re, zero_sub,
      re_ofNat, im_ofNat]
    rw [fderiv_norm_sq_snd_apply]
    have hsmul : (I • ξ).2 = I • ξ.2 := rfl
    rw [hsmul, inner_smul_right]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub]
    ring

private lemma leviForm_norm_sq_fst (z ξ : ℂ × W) :
    TauCeti.leviForm (fun p : ℂ × W ↦ ‖p.1‖ ^ 2) z ξ ξ = ((‖ξ.1‖ ^ 2 : ℝ) : ℂ) := by
  have hcomp : (fun p : ℂ × W ↦ ‖p.1‖ ^ 2) =
      (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ (ContinuousLinearMap.fst ℂ ℂ W) := rfl
  rw [hcomp, TauCeti.leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt
    (ContinuousLinearMap.fst ℂ ℂ W).contDiff.contDiffAt,
    (ContinuousLinearMap.fst ℂ ℂ W).hasFDerivAt.fderiv]
  simp [TauCeti.leviForm_norm_sq, inner_self_eq_norm_sq_to_K, ← ofReal_pow]

private lemma leviForm_norm_sq_snd (z ξ : ℂ × W) :
    TauCeti.leviForm (fun p : ℂ × W ↦ ‖p.2‖ ^ 2) z ξ ξ = ((‖ξ.2‖ ^ 2 : ℝ) : ℂ) := by
  have hcomp : (fun p : ℂ × W ↦ ‖p.2‖ ^ 2) =
      (fun w : W ↦ ‖w‖ ^ 2) ∘ (ContinuousLinearMap.snd ℂ ℂ W) := rfl
  rw [hcomp, TauCeti.leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt
    (ContinuousLinearMap.snd ℂ ℂ W).contDiff.contDiffAt,
    (ContinuousLinearMap.snd ℂ ℂ W).hasFDerivAt.fderiv]
  simp [TauCeti.leviForm_norm_sq, inner_self_eq_norm_sq_to_K, ← ofReal_pow]

private lemma extendRCLike_fderiv_scalar_comp_fst {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (z ξ : ℂ × W) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun p : ℂ × W ↦ g (‖p.1‖ ^ 2)) z) ξ =
      ((deriv g (‖z.1‖ ^ 2) : ℝ) : ℂ) * (2 * ⟪z.1, ξ.1⟫_ℂ) := by
  let q : ℂ × W → ℝ := fun p ↦ ‖p.1‖ ^ 2
  have hq : HasFDerivAt q (fderiv ℝ q z) z :=
    (((contDiff_norm_sq (n := 1) ℂ).comp (ContinuousLinearMap.fst ℝ ℂ W).contDiff).differentiable
      one_ne_zero |>.differentiableAt).hasFDerivAt
  have hg' : HasDerivAt g (deriv g (q z)) (q z) :=
    ((hg.differentiable (by norm_num)).differentiableAt (x := q z)).hasDerivAt
  have hfd : fderiv ℝ (g ∘ q) z = deriv g (q z) • fderiv ℝ q z :=
    (hg'.comp_hasFDerivAt z hq).fderiv
  change StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (g ∘ q) z) ξ = _
  rw [hfd]
  have hsmul : StrongDual.extendRCLike (𝕜 := ℂ) (deriv g (q z) • fderiv ℝ q z) ξ =
      ((deriv g (q z) : ℝ) : ℂ) * StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ q z) ξ := by
    rw [StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply]
    simp only [smul_apply, smul_eq_mul, map_mul, Complex.coe_algebraMap]
    ring
  rw [hsmul, extendRCLike_fderiv_norm_sq_fst_apply]

private lemma re_leviForm_perturbation {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (C : ℝ) (z ξ : ℂ × W) :
    (TauCeti.leviForm (fun p : ℂ × W ↦ g (‖p.1‖ ^ 2) * ‖p.2‖ ^ 2 + C * ‖p.1‖ ^ 2) z ξ ξ).re =
      ((iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2)) * ‖z.2‖ ^ 2 + C) *
          ‖ξ.1‖ ^ 2 +
        2 * deriv g (‖z.1‖ ^ 2) * (conj (⟪z.1, ξ.1⟫_ℂ) * ⟪z.2, ξ.2⟫_ℂ).re +
        g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by
  let q1 : ℂ × W → ℝ := fun p ↦ ‖p.1‖ ^ 2
  let q2 : ℂ × W → ℝ := fun p ↦ ‖p.2‖ ^ 2
  let f1 : ℂ × W → ℝ := g ∘ q1
  have hq1 : ContDiffAt ℝ 2 q1 z :=
    ((contDiff_norm_sq ℂ).comp (ContinuousLinearMap.fst ℝ ℂ W).contDiff).contDiffAt
  have hq2 : ContDiffAt ℝ 2 q2 z :=
    ((contDiff_norm_sq ℂ).comp (ContinuousLinearMap.snd ℝ ℂ W).contDiff).contDiffAt
  have hf1 : ContDiffAt ℝ 2 f1 z := hg.contDiffAt.comp z hq1
  have hmul_c2 : ContDiffAt ℝ 2 (f1 * q2) z := hf1.mul hq2
  have hC : ContDiffAt ℝ 2 (C • q1) z := hq1.const_smul C
  have hfun : (fun p : ℂ × W ↦ g (‖p.1‖ ^ 2) * ‖p.2‖ ^ 2 + C * ‖p.1‖ ^ 2) =
      f1 * q2 + C • q1 := rfl
  have hf1_ext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f1 z) ξ =
      ((deriv g (‖z.1‖ ^ 2) : ℝ) : ℂ) * (2 * ⟪z.1, ξ.1⟫_ℂ) :=
    extendRCLike_fderiv_scalar_comp_fst hg z ξ
  rw [hfun, TauCeti.leviForm_add hmul_c2 hC]
  simp only [LinearMap.add_apply, add_re, TauCeti.leviForm_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [TauCeti.leviForm_mul_apply hf1 hq2 ξ ξ,
    TauCeti.leviForm_scalar_comp_apply hg.contDiffAt hq1 ξ ξ,
    leviForm_norm_sq_fst z ξ, leviForm_norm_sq_snd z ξ,
    extendRCLike_fderiv_norm_sq_fst_apply z ξ,
    extendRCLike_fderiv_norm_sq_snd_apply z ξ,
    hf1_ext]
  have hnorm_inner : conj (⟪z.1, ξ.1⟫_ℂ) * ⟪z.1, ξ.1⟫_ℂ = ((‖z.1‖ ^ 2 * ‖ξ.1‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']
    have hni : ‖⟪z.1, ξ.1⟫_ℂ‖ = ‖z.1‖ * ‖ξ.1‖ := by
      simp [mul_comm]
    rw [hni]
    push_cast
    ring
  have hconj_cross :
      (conj (⟪z.2, ξ.2⟫_ℂ) * ⟪z.1, ξ.1⟫_ℂ).re = (conj (⟪z.1, ξ.1⟫_ℂ) * ⟪z.2, ξ.2⟫_ℂ).re := by
    have := conj_re (conj (⟪z.1, ξ.1⟫_ℂ) * ⟪z.2, ξ.2⟫_ℂ)
    rw [map_mul, conj_conj, mul_comm] at this
    exact this
  simp only [f1, q1, q2, Function.comp_apply, map_mul, conj_ofReal, map_ofNat]
  have h1 :
      (2 : ℂ) * conj ⟪z.1, ξ.1⟫_ℂ * ((2 : ℂ) * ⟪z.1, ξ.1⟫_ℂ) =
        ((4 * ‖z.1‖ ^ 2 * ‖ξ.1‖ ^ 2 : ℝ) : ℂ) := by
    calc
      (2 : ℂ) * conj ⟪z.1, ξ.1⟫_ℂ * ((2 : ℂ) * ⟪z.1, ξ.1⟫_ℂ)
        = (4 : ℂ) * (conj (⟪z.1, ξ.1⟫_ℂ) * ⟪z.1, ξ.1⟫_ℂ) := by ring
      _ = ((4 * ‖z.1‖ ^ 2 * ‖ξ.1‖ ^ 2 : ℝ) : ℂ) := by
            rw [hnorm_inner]; push_cast; ring
  rw [h1]
  let d1 : ℝ := deriv g (‖z.1‖ ^ 2)
  have hcross :
      ((4 : ℂ)⁻¹ *
        ((d1 : ℂ) * ((2 : ℂ) * conj ⟪z.1, ξ.1⟫_ℂ) * ((2 : ℂ) * ⟪z.2, ξ.2⟫_ℂ) +
          (2 : ℂ) * conj ⟪z.2, ξ.2⟫_ℂ *
            ((d1 : ℂ) * ((2 : ℂ) * ⟪z.1, ξ.1⟫_ℂ)))).re =
        2 * d1 * (conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re := by
    have hsimp :
        (4 : ℂ)⁻¹ *
          ((d1 : ℂ) * ((2 : ℂ) * conj ⟪z.1, ξ.1⟫_ℂ) * ((2 : ℂ) * ⟪z.2, ξ.2⟫_ℂ) +
            (2 : ℂ) * conj ⟪z.2, ξ.2⟫_ℂ *
              ((d1 : ℂ) * ((2 : ℂ) * ⟪z.1, ξ.1⟫_ℂ))) =
          (d1 : ℂ) *
            (conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ + conj ⟪z.2, ξ.2⟫_ℂ * ⟪z.1, ξ.1⟫_ℂ) := by
      ring
    rw [hsimp, re_ofReal_mul, add_re, hconj_cross]
    ring
  have hinv4 : (4 : ℂ)⁻¹ * ((4 * ‖z.1‖ ^ 2 * ‖ξ.1‖ ^ 2 : ℝ) : ℂ) =
      ((‖z.1‖ ^ 2 * ‖ξ.1‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hinv4]
  simp only [add_re, hcross, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, d1]
  ring

/-- **Smooth cutoff perturbation lemma on product domains.** Let `W` be a complex inner product
space and let `lam : ℝ → ℝ` be `C^∞` on `[0, ∞)` with values in `[0, 1]`,
`{t ≥ 0 | 0 < lam t} = [0, 1)`, and `lam ≡ 1` near `0`. Then for every `R > 0`, there exists
`C > 0` such that the function `S (z₁, z') = lam (‖z₁‖ ^ 2) * ‖z'‖ ^ 2 + C * ‖z₁‖ ^ 2` is smooth
(`C^∞`) on `ℂ × W`, plurisubharmonic on `ℂ × ball 0 R`, and strictly plurisubharmonic at every
point of `ball 0 1 ×ˢ ball 0 R`. -/
theorem exists_const_psh_and_strictlyPsh_cutoff_prod {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      let S : ℂ × W → ℝ := fun z ↦ lam (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2
      ContDiff ℝ (⊤ : ℕ∞) S ∧
      IsPlurisubharmonicOn (fun z ↦ (S z : EReal)) (univ ×ˢ ball (0 : W) R) ∧
      ∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : W) R, TauCeti.IsStrictlyPlurisubharmonicAt S z := by
  let g : ℝ → ℝ := extendCutoff lam
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_extendCutoff hsmooth hone
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by simp)
  have hS_eq : ∀ C : ℝ,
      (fun z : ℂ × W ↦ lam (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2) =
        fun z : ℂ × W ↦ g (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2 := fun C ↦ by
    funext z
    dsimp only [g]
    rw [extendCutoff_eq_of_nonneg (sq_nonneg ‖z.1‖)]
  obtain ⟨L, hL, hGlaeser⟩ := sq_deriv_extendCutoff_le hsmooth hrange hpos hone
  have hcont_coeff : Continuous (fun t : ℝ ↦ iteratedDeriv 2 g t * t + deriv g t) :=
    ((hg_c2.continuous_iteratedDeriv 2 le_rfl).mul continuous_id).add
      ((hg_c2.of_le one_le_two).continuous_deriv le_rfl)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_coeff.continuousOn
  let K : ℝ := max K₀ 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  let C : ℝ := K * R ^ 2 + 2 * R ^ 2 * L + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  let S : ℂ × W → ℝ := fun z ↦ g (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := by
    have hq1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ × W ↦ ‖z.1‖ ^ 2) :=
      (contDiff_norm_sq ℂ).comp (ContinuousLinearMap.fst ℝ ℂ W).contDiff
    have hq2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ × W ↦ ‖z.2‖ ^ 2) :=
      (contDiff_norm_sq ℂ).comp (ContinuousLinearMap.snd ℝ ℂ W).contDiff
    exact ((hg_smooth.comp hq1).mul hq2).add (contDiff_const.mul hq1)
  have hlevi_lb : ∀ z ∈ (univ : Set ℂ) ×ˢ ball (0 : W) R, ∀ ξ : ℂ × W,
      ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 ≤
        (TauCeti.leviForm S z ξ ξ).re := fun z hz ξ ↦ by
    rw [re_leviForm_perturbation hg_c2 C z ξ]
    by_cases hz1 : 1 ≤ ‖z.1‖ ^ 2
    · have hg0 : g (‖z.1‖ ^ 2) = 0 := extendCutoff_eq_zero_of_one_le hrange hpos hz1
      have hd1 : deriv g (‖z.1‖ ^ 2) = 0 :=
        deriv_extendCutoff_eq_zero_of_one_le hsmooth hrange hpos hone hz1
      have hd2 : iteratedDeriv 2 g (‖z.1‖ ^ 2) = 0 :=
        iteratedDeriv_two_extendCutoff_eq_zero_of_one_le hsmooth hrange hpos hone hz1
      rw [hg0, hd1, hd2]
      simp only [zero_mul, add_zero, zero_add, mul_zero]
      have hC_ge : 1 ≤ C := by dsimp only [C]; nlinarith
      nlinarith [sq_nonneg ‖ξ.1‖]
    · have hz1_lt : ‖z.1‖ ^ 2 < 1 := lt_of_not_ge hz1
      have hz1_le : ‖z.1‖ ≤ 1 := by
        nlinarith [norm_nonneg z.1]
      have hz2_lt : ‖z.2‖ < R := by simpa [mem_ball_zero_iff] using hz.2
      have hcoeff_k0 : |iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2)| ≤ K₀ := by
        simpa [Real.norm_eq_abs] using hK₀ (‖z.1‖ ^ 2) ⟨sq_nonneg _, hz1_lt.le⟩
      have hcoeff_abs : |iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2)| ≤ K :=
        hcoeff_k0.trans (le_max_left _ _)
      have hcoeff_ge : -K ≤ iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2) :=
        (abs_le.1 hcoeff_abs).1
      have hterm1 : -K * R ^ 2 ≤
          (iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2)) * ‖z.2‖ ^ 2 := by
        have hz2_sq : ‖z.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z.2]
        nlinarith [sq_nonneg ‖z.2‖]
      have hinner_bound : |(conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re| ≤
          ‖z.1‖ * ‖z.2‖ * ‖ξ.1‖ * ‖ξ.2‖ := by
        calc
          |(conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re|
            ≤ ‖conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ‖ := abs_re_le_norm _
          _ = ‖⟪z.1, ξ.1⟫_ℂ‖ * ‖⟪z.2, ξ.2⟫_ℂ‖ := by rw [norm_mul, norm_conj]
          _ ≤ (‖z.1‖ * ‖ξ.1‖) * (‖z.2‖ * ‖ξ.2‖) :=
              mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ‖z.1‖ * ‖z.2‖ * ‖ξ.1‖ * ‖ξ.2‖ := by ring
      have hcross_abs :
          |2 * deriv g (‖z.1‖ ^ 2) * (conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re| ≤
            2 * R * |deriv g (‖z.1‖ ^ 2)| * ‖ξ.1‖ * ‖ξ.2‖ := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h12 : ‖z.1‖ * ‖z.2‖ ≤ R := by nlinarith [norm_nonneg z.1, norm_nonneg z.2]
        have hmul1 : 2 * |deriv g (‖z.1‖ ^ 2)| * |(conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re| ≤
            2 * |deriv g (‖z.1‖ ^ 2)| * (‖z.1‖ * ‖z.2‖ * ‖ξ.1‖ * ‖ξ.2‖) :=
          mul_le_mul_of_nonneg_left hinner_bound (by positivity)
        have hmul2 : 2 * |deriv g (‖z.1‖ ^ 2)| * (‖z.1‖ * ‖z.2‖ * ‖ξ.1‖ * ‖ξ.2‖) ≤
            2 * |deriv g (‖z.1‖ ^ 2)| * (R * ‖ξ.1‖ * ‖ξ.2‖) := by
          gcongr
        nlinarith
      have hgl : (deriv g (‖z.1‖ ^ 2)) ^ 2 ≤ L * g (‖z.1‖ ^ 2) := hGlaeser (‖z.1‖ ^ 2)
      have hgl_sqrt : |deriv g (‖z.1‖ ^ 2)| ≤ Real.sqrt L * Real.sqrt (g (‖z.1‖ ^ 2)) := by
        rw [← Real.sqrt_mul hL.le, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hgl
      have hcross_amgm :
          2 * R * |deriv g (‖z.1‖ ^ 2)| * ‖ξ.1‖ * ‖ξ.2‖ ≤
            2 * R ^ 2 * L * ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by
        have hstep1 :
            2 * R * |deriv g (‖z.1‖ ^ 2)| * ‖ξ.1‖ * ‖ξ.2‖ ≤
              2 * R * (Real.sqrt L * Real.sqrt (g (‖z.1‖ ^ 2))) * ‖ξ.1‖ * ‖ξ.2‖ := by
          gcongr
        have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
        have hsqg : Real.sqrt (g (‖z.1‖ ^ 2)) ^ 2 = g (‖z.1‖ ^ 2) :=
          Real.sq_sqrt (extendCutoff_nonneg hrange _)
        have hident :
            (2 * R * Real.sqrt L * ‖ξ.1‖ - Real.sqrt (g (‖z.1‖ ^ 2)) * ‖ξ.2‖) ^ 2 / 2 =
              2 * R ^ 2 * Real.sqrt L ^ 2 * ‖ξ.1‖ ^ 2 +
                (1 / 2 : ℝ) * Real.sqrt (g (‖z.1‖ ^ 2)) ^ 2 * ‖ξ.2‖ ^ 2 -
                2 * R * (Real.sqrt L * Real.sqrt (g (‖z.1‖ ^ 2))) * ‖ξ.1‖ * ‖ξ.2‖ := by
          ring
        rw [hsqL, hsqg] at hident
        have hstep2 :
            2 * R * (Real.sqrt L * Real.sqrt (g (‖z.1‖ ^ 2))) * ‖ξ.1‖ * ‖ξ.2‖ ≤
              2 * R ^ 2 * L * ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by
          have hsq_nonneg :
              0 ≤ (2 * R * Real.sqrt L * ‖ξ.1‖ - Real.sqrt (g (‖z.1‖ ^ 2)) * ‖ξ.2‖) ^ 2 / 2 := by
            positivity
          linarith
        exact hstep1.trans hstep2
      have hcross_ge :
          -(2 * R ^ 2 * L * ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2) ≤
            2 * deriv g (‖z.1‖ ^ 2) * (conj ⟪z.1, ξ.1⟫_ℂ * ⟪z.2, ξ.2⟫_ℂ).re := by
        linarith [(abs_le.1 hcross_abs).1, hcross_amgm]
      have hC_term :
          (2 * R ^ 2 * L + 1) * ‖ξ.1‖ ^ 2 ≤
            ((iteratedDeriv 2 g (‖z.1‖ ^ 2) * ‖z.1‖ ^ 2 + deriv g (‖z.1‖ ^ 2)) * ‖z.2‖ ^ 2 + C) *
              ‖ξ.1‖ ^ 2 := by
        dsimp only [C]
        nlinarith [sq_nonneg ‖ξ.1‖]
      linarith
  have hS_psh : IsPlurisubharmonicOn (fun z ↦ (S z : EReal)) (univ ×ˢ ball (0 : W) R) := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg
      (isOpen_univ.prod isOpen_ball) (hS_smooth.of_le (by simp)).contDiffOn).2 fun z hz ξ ↦ ?_
    have hlb := hlevi_lb z hz ξ
    have hg0 : 0 ≤ g (‖z.1‖ ^ 2) := extendCutoff_nonneg hrange (‖z.1‖ ^ 2)
    have hnonneg : 0 ≤ ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by positivity
    exact hnonneg.trans hlb
  have hS_strict :
      ∀ z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : W) R, TauCeti.IsStrictlyPlurisubharmonicAt S z := by
    intro z hz
    rw [TauCeti.isStrictlyPlurisubharmonicAt_iff]
    intro ξ hξ
    have hz_prod : z ∈ (univ : Set ℂ) ×ˢ ball (0 : W) R := ⟨mem_univ _, hz.2⟩
    have hlb := hlevi_lb z hz_prod ξ
    have hz1_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.1 hz.1
    have hz1_sq : ‖z.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg z.1]
    have hg_pos : 0 < g (‖z.1‖ ^ 2) := by
      dsimp only [g]
      rw [extendCutoff_eq_of_nonneg (sq_nonneg ‖z.1‖), hpos (‖z.1‖ ^ 2) (sq_nonneg _)]
      exact hz1_sq
    have hpos_sum : 0 < ‖ξ.1‖ ^ 2 + (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by
      by_cases hξ1 : ξ.1 = 0
      · have hξ2 : ξ.2 ≠ 0 := fun h2 ↦ hξ (Prod.ext hξ1 h2)
        have hξ2_pos : 0 < ‖ξ.2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ2)
        have hterm2 : 0 < (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by positivity
        nlinarith [sq_nonneg ‖ξ.1‖]
      · have hξ1_pos : 0 < ‖ξ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hξ1)
        have hterm2 : 0 ≤ (1 / 2 : ℝ) * g (‖z.1‖ ^ 2) * ‖ξ.2‖ ^ 2 := by positivity
        linarith
    exact hpos_sum.trans_le hlb
  have hS_coe_eq : (fun z : ℂ × W ↦ ((lam (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ (S z : EReal) := congrArg (fun f : ℂ × W → ℝ ↦ fun z ↦ (f z : EReal)) (hS_eq C)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rwa [hS_eq C]
  · rwa [hS_coe_eq]
  · rwa [hS_eq C]

/-- **Perturbation strict plurisubharmonicity on product domains.** When `W` is finite-dimensional
over `ℂ`, the smooth cutoff perturbation `S (z₁, z') = lam (‖z₁‖ ^ 2) * ‖z'‖ ^ 2 + C * ‖z₁‖ ^ 2`
from `Papers.arxiv_2104_14448.exists_const_psh_and_strictlyPsh_cutoff_prod` is strictly
plurisubharmonic in the compactly supported perturbation sense
(`Complex.IsStrictlyPlurisubharmonicOn`) on `ball 0 1 ×ˢ ball 0 R`. -/
theorem exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod [FiniteDimensional ℂ W]
    {lam : ℝ → ℝ}
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0))
    (hrange : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1)
    (hone : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      let S : ℂ × W → ℝ := fun z ↦ lam (‖z.1‖ ^ 2) * ‖z.2‖ ^ 2 + C * ‖z.1‖ ^ 2
      ContDiff ℝ (⊤ : ℕ∞) S ∧
      IsPlurisubharmonicOn (fun z ↦ (S z : EReal)) (univ ×ˢ ball (0 : W) R) ∧
      IsStrictlyPlurisubharmonicOn (fun z ↦ (S z : EReal))
        (ball (0 : ℂ) 1 ×ˢ ball (0 : W) R) := by
  obtain ⟨C, hC_pos, hS_smooth, hS_psh, hS_strict⟩ :=
    exists_const_psh_and_strictlyPsh_cutoff_prod (W := W) hsmooth hrange hpos hone hR
  refine ⟨C, hC_pos, hS_smooth, hS_psh, ?_⟩
  exact isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt
    (isOpen_ball.prod isOpen_ball)
    ⟨(0, 0), mem_ball_self zero_lt_one, mem_ball_self hR⟩
    (hS_smooth.of_le (by simp)).contDiffOn hS_strict

end SmoothPerturbation

end Papers.arxiv_2104_14448
