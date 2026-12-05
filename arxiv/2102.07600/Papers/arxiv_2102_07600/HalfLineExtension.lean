module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Half-Line `C^1` and `C^2` Taylor Extensions

Linear `C^1` and quadratic `C^2` Taylor extensions of functions from `[σ₀, ∞)` to `ℝ`, together
with derivative identities and uniform derivative bounds used to build global d'Alembert wave
extensions.

## Main declarations

- `Papers.«arxiv-2102.07600».extendHalfLineC1`: `C^1` linear Taylor extension from `[σ₀, ∞)` to
  `ℝ`.
- `Papers.«arxiv-2102.07600».contDiff_extendHalfLineC1`,
  `Papers.«arxiv-2102.07600».exists_extendHalfLineC1_deriv_bound`: `C^1` regularity and uniform
  derivative bound on `[σ₀ - δ, ∞)`.
- `Papers.«arxiv-2102.07600».extendHalfLineC2`: `C^2` quadratic Taylor extension from `[σ₀, ∞)` to
  `ℝ`.
- `Papers.«arxiv-2102.07600».contDiff_extendHalfLineC2`,
  `Papers.«arxiv-2102.07600».exists_extendHalfLineC2_deriv_bounds`: `C^2` regularity and uniform
  strict `(η, N₁)` derivative bounds on `[σ₀ - δ, ∞)`.

## Source correspondence

- Half-line `C^1` and `C^2` initial-data extensions:
  `LongMotionSLStrings2.tex`, Section 3.2 (proof of Theorem
  `\label{p:wellposedness}`).

## Formalization notes

None.
-/

open Filter Set Topology

namespace Papers.arxiv_2102_07600

public section

/-- `C^1` linear Taylor extension of `g : ℝ → ℝ` from `[σ₀, ∞)` to `ℝ`. -/
noncomputable def extendHalfLineC1 (g : ℝ → ℝ) (σ₀ s : ℝ) : ℝ :=
  if σ₀ ≤ s then g s else g σ₀ + derivWithin g (Set.Ici σ₀) σ₀ * (s - σ₀)

/-- Unfolding lemma for `extendHalfLineC1`. -/
theorem extendHalfLineC1_def (g : ℝ → ℝ) (σ₀ s : ℝ) :
    extendHalfLineC1 g σ₀ s =
      if σ₀ ≤ s then g s else g σ₀ + derivWithin g (Set.Ici σ₀) σ₀ * (s - σ₀) := (rfl)

@[simp]
theorem extendHalfLineC1_of_ge (g : ℝ → ℝ) {σ₀ s : ℝ} (hs : σ₀ ≤ s) :
    extendHalfLineC1 g σ₀ s = g s := by
  simp [extendHalfLineC1_def, hs]

/-- Formula for the `C^1` half-line extension strictly to the left of `σ₀`. -/
theorem extendHalfLineC1_of_lt (g : ℝ → ℝ) {σ₀ s : ℝ} (hs : s < σ₀) :
    extendHalfLineC1 g σ₀ s = g σ₀ + derivWithin g (Set.Ici σ₀) σ₀ * (s - σ₀) := by
  simp [extendHalfLineC1_def, not_le.mpr hs]

private theorem hasDerivAt_extendHalfLineC1 {g : ℝ → ℝ} {σ₀ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀)) (s : ℝ) :
    HasDerivAt (extendHalfLineC1 g σ₀)
      (if σ₀ ≤ s then derivWithin g (Set.Ici σ₀) s else derivWithin g (Set.Ici σ₀) σ₀) s := by
  set d₀ : ℝ := derivWithin g (Set.Ici σ₀) σ₀
  rcases lt_trichotomy s σ₀ with hlt | heq | hgt
  · simp only [ite_eq_right hlt.not_ge]
    have hp : HasDerivAt (fun x ↦ g σ₀ + d₀ * (x - σ₀)) d₀ s := by
      simpa using (((hasDerivAt_id s).sub_const σ₀).const_mul d₀).const_add (g σ₀)
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact extendHalfLineC1_of_lt g hx
  · subst heq
    simp only [le_refl, ite_true]
    have hg_diff : DifferentiableWithinAt ℝ g (Set.Ici s) s :=
      hg.differentiableOn one_ne_zero s Set.self_mem_Ici
    have hpos : HasDerivWithinAt (extendHalfLineC1 g s) d₀ (Set.Ici s) s :=
      hg_diff.hasDerivWithinAt.congr (fun x hx ↦ extendHalfLineC1_of_ge g hx)
        (extendHalfLineC1_of_ge g le_rfl)
    have hneg_p : HasDerivWithinAt (fun x ↦ g s + d₀ * (x - s)) d₀ (Set.Iic s) s := by
      simpa using
        ((((hasDerivWithinAt_id s (Set.Iic s)).sub_const s).const_mul d₀).const_add
          (g s))
    have hneg : HasDerivWithinAt (extendHalfLineC1 g s) d₀ (Set.Iic s) s := by
      refine hneg_p.congr (fun x hx ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · exact extendHalfLineC1_of_lt g hlt
    simpa only [Set.Ici_union_Iic, hasDerivWithinAt_univ] using hpos.union hneg
  · simp only [ite_eq_left hgt.le]
    have hnhds : Set.Ici σ₀ ∈ 𝓝 s := Ici_mem_nhds hgt
    have hg_at : DifferentiableAt ℝ g s :=
      (hg.differentiableOn one_ne_zero s hgt.le).differentiableAt hnhds
    have hdeq : deriv g s = derivWithin g (Set.Ici σ₀) s := (derivWithin_of_mem_nhds hnhds).symm
    refine (hdeq ▸ hg_at.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact extendHalfLineC1_of_ge g hx.le

private theorem continuousOn_derivWithin_Ici {g : ℝ → ℝ} {σ₀ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀)) :
    ContinuousOn (derivWithin g (Set.Ici σ₀)) (Set.Ici σ₀) := by
  have hfd : ContDiffOn ℝ 0 (fderivWithin ℝ g (Set.Ici σ₀)) (Set.Ici σ₀) := by
    have h1 : (1 : WithTop ℕ∞) = (0 : ℕ) + 1 := by norm_num
    rw [h1] at hg
    exact hg.fderivWithin (uniqueDiffOn_Ici σ₀) (by norm_num)
  have hev : ContinuousOn (fun s ↦ fderivWithin ℝ g (Set.Ici σ₀) s 1) (Set.Ici σ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hfd.continuousOn
  refine hev.congr fun s hs ↦ ?_
  have hdiff : DifferentiableWithinAt ℝ g (Set.Ici σ₀) s :=
    hg.differentiableOn one_ne_zero s hs
  have h1 : HasDerivWithinAt (fun x ↦ g x) (fderivWithin ℝ g (Set.Ici σ₀) s 1) (Set.Ici σ₀) s :=
    hdiff.hasFDerivWithinAt.hasDerivWithinAt
  exact (h1.derivWithin (uniqueDiffOn_Ici σ₀ s hs)).symm

/-- If `g` is `C^1` on `[σ₀, ∞)`, then `extendHalfLineC1 g σ₀` is `C^1` on `ℝ`. -/
theorem contDiff_extendHalfLineC1 {g : ℝ → ℝ} {σ₀ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀)) :
    ContDiff ℝ 1 (extendHalfLineC1 g σ₀) := by
  have hdiff : Differentiable ℝ (extendHalfLineC1 g σ₀) := fun s ↦
    (hasDerivAt_extendHalfLineC1 hg s).differentiableAt
  have hderiv_eq : deriv (extendHalfLineC1 g σ₀) =
      fun s ↦ if σ₀ ≤ s then derivWithin g (Set.Ici σ₀) s else derivWithin g (Set.Ici σ₀) σ₀ :=
    funext fun s ↦ (hasDerivAt_extendHalfLineC1 hg s).deriv
  have hcont_deriv : Continuous (deriv (extendHalfLineC1 g σ₀)) := by
    rw [hderiv_eq, continuous_iff_continuousAt]
    have hright : ContinuousOn (derivWithin g (Set.Ici σ₀)) (Set.Ici σ₀) :=
      continuousOn_derivWithin_Ici hg
    intro s
    rcases lt_trichotomy s σ₀ with hlt | heq | hgt
    · have hc : ContinuousAt (fun _ : ℝ ↦ derivWithin g (Set.Ici σ₀) σ₀) s := continuousAt_const
      refine hc.congr ?_
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [not_le.mpr hx]
    · subst heq
      have hc_r : ContinuousWithinAt
          (fun x ↦ if s ≤ x then derivWithin g (Set.Ici s) x else derivWithin g (Set.Ici s) s)
          (Set.Ici s) s := by
        refine (hright s Set.self_mem_Ici).congr (fun x hx ↦ ?_) (by simp)
        exact ite_eq_left hx
      have hc_l : ContinuousWithinAt
          (fun x ↦ if s ≤ x then derivWithin g (Set.Ici s) x else derivWithin g (Set.Ici s) s)
          (Set.Iic s) s := by
        refine (continuousWithinAt_const (b := derivWithin g (Set.Ici s) s)).congr
          (fun x hx ↦ ?_) (by simp)
        rcases eq_or_lt_of_le hx with rfl | hlt
        · simp
        · simp [not_le.mpr hlt]
      simpa only [Set.Ici_union_Iic, continuousWithinAt_univ] using hc_r.union hc_l
    · have hnhds : Set.Ici σ₀ ∈ 𝓝 s := Ici_mem_nhds hgt
      have hc : ContinuousAt (derivWithin g (Set.Ici σ₀)) s := (hright s hgt.le).continuousAt hnhds
      refine hc.congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [hx.le]
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, contDiff_zero.mpr hcont_deriv⟩

/-- Derivative of `extendHalfLineC1 g σ₀` on `[σ₀, ∞)`. -/
theorem deriv_extendHalfLineC1_of_ge {g : ℝ → ℝ} {σ₀ s : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀)) (hs : σ₀ ≤ s) :
    deriv (extendHalfLineC1 g σ₀) s = derivWithin g (Set.Ici σ₀) s := by
  simpa [hs] using (hasDerivAt_extendHalfLineC1 hg s).deriv

/-- Derivative of `extendHalfLineC1 g σ₀` on `(-∞, σ₀)`. -/
theorem deriv_extendHalfLineC1_of_lt {g : ℝ → ℝ} {σ₀ s : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀)) (hs : s < σ₀) :
    deriv (extendHalfLineC1 g σ₀) s = derivWithin g (Set.Ici σ₀) σ₀ := by
  simpa [not_le.mpr hs] using (hasDerivAt_extendHalfLineC1 hg s).deriv

/-- Boundedness of `deriv (extendHalfLineC1 g σ₀)` on `[σ₀ - δ, ∞)` when `g'(∞) = ζ`. -/
theorem exists_extendHalfLineC1_deriv_bound {g : ℝ → ℝ} {σ₀ ζ δ : ℝ}
    (hg : ContDiffOn ℝ 1 g (Set.Ici σ₀))
    (hlim : Filter.Tendsto (derivWithin g (Set.Ici σ₀)) Filter.atTop (nhds ζ))
    (hδ : 0 ≤ δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Ici (σ₀ - δ), |deriv (extendHalfLineC1 g σ₀) s| ≤ B := by
  have hev : ∀ᶠ s in Filter.atTop, |derivWithin g (Set.Ici σ₀) s - ζ| < 1 :=
    hlim.eventually (Metric.ball_mem_nhds ζ one_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max σ₀ R₀
  have hR_ge_σ₀ : σ₀ ≤ R := le_max_left σ₀ R₀
  have hcont : Continuous (deriv (extendHalfLineC1 g σ₀)) :=
    (contDiff_extendHalfLineC1 hg).continuous_deriv le_rfl
  have hcomp : IsCompact (Set.Icc (σ₀ - δ) R) := isCompact_Icc
  have hne : (Set.Icc (σ₀ - δ) R).Nonempty := ⟨σ₀ - δ, le_rfl, by linarith⟩
  obtain ⟨s₀, _, hs₀⟩ := hcomp.exists_isMaxOn hne hcont.abs.continuousOn
  set M₀ : ℝ := |deriv (extendHalfLineC1 g σ₀) s₀|
  refine ⟨max M₀ (|ζ| + 1), le_trans (abs_nonneg _) (le_max_left _ _), fun s hs ↦ ?_⟩
  rcases le_or_gt s R with hs_le | hs_gt
  · have hle : |deriv (extendHalfLineC1 g σ₀) s| ≤ M₀ :=
      isMaxOn_iff.mp hs₀ s ⟨hs, hs_le⟩
    exact le_trans hle (le_max_left _ _)
  · have hs_ge_σ₀ : σ₀ ≤ s := le_trans hR_ge_σ₀ hs_gt.le
    rw [deriv_extendHalfLineC1_of_ge hg hs_ge_σ₀]
    have hlt := hR₀ s (le_trans (le_max_right σ₀ R₀) hs_gt.le)
    have htri : |derivWithin g (Set.Ici σ₀) s| ≤ |derivWithin g (Set.Ici σ₀) s - ζ| + |ζ| := by
      simpa [sub_add_cancel] using abs_add_le (derivWithin g (Set.Ici σ₀) s - ζ) ζ
    exact le_trans (by linarith) (le_max_right _ _)

/-- `C^2` quadratic Taylor extension of `f : ℝ → ℝ` from `[σ₀, ∞)` to `ℝ`. -/
noncomputable def extendHalfLineC2 (f : ℝ → ℝ) (σ₀ s : ℝ) : ℝ :=
  if σ₀ ≤ s then f s
  else f σ₀ + derivWithin f (Set.Ici σ₀) σ₀ * (s - σ₀) +
    (1 / 2 : ℝ) * derivWithin (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) σ₀ * (s - σ₀) ^ 2

/-- Unfolding lemma for `extendHalfLineC2`. -/
theorem extendHalfLineC2_def (f : ℝ → ℝ) (σ₀ s : ℝ) :
    extendHalfLineC2 f σ₀ s =
      if σ₀ ≤ s then f s
      else f σ₀ + derivWithin f (Set.Ici σ₀) σ₀ * (s - σ₀) +
        (1 / 2 : ℝ) * derivWithin (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) σ₀ *
          (s - σ₀) ^ 2 := (rfl)

@[simp]
theorem extendHalfLineC2_of_ge (f : ℝ → ℝ) {σ₀ s : ℝ} (hs : σ₀ ≤ s) :
    extendHalfLineC2 f σ₀ s = f s := by
  simp [extendHalfLineC2_def, hs]

/-- Formula for the `C^2` half-line extension strictly to the left of `σ₀`. -/
theorem extendHalfLineC2_of_lt (f : ℝ → ℝ) {σ₀ s : ℝ} (hs : s < σ₀) :
    extendHalfLineC2 f σ₀ s =
      f σ₀ + derivWithin f (Set.Ici σ₀) σ₀ * (s - σ₀) +
        (1 / 2 : ℝ) * derivWithin (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) σ₀ *
          (s - σ₀) ^ 2 := by
  simp [extendHalfLineC2_def, not_le.mpr hs]

/-- If `f` is `C^2` on `[σ₀, ∞)`, then `derivWithin f (Set.Ici σ₀)` is `C^1` on `[σ₀, ∞)`. -/
theorem contDiffOn_derivWithin_Ici_of_two {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) :
    ContDiffOn ℝ 1 (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) := by
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ f (Set.Ici σ₀)) (Set.Ici σ₀) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    rw [h2] at hf
    exact hf.fderivWithin (uniqueDiffOn_Ici σ₀) (by norm_num)
  have hev : ContDiffOn ℝ 1 (fun s ↦ fderivWithin ℝ f (Set.Ici σ₀) s 1) (Set.Ici σ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hfd
  refine hev.congr fun s hs ↦ ?_
  have hdiff : DifferentiableWithinAt ℝ f (Set.Ici σ₀) s :=
    hf.differentiableOn two_ne_zero s hs
  have h1 : HasDerivWithinAt f (fderivWithin ℝ f (Set.Ici σ₀) s 1) (Set.Ici σ₀) s :=
    hdiff.hasFDerivWithinAt.hasDerivWithinAt
  exact (h1.derivWithin (uniqueDiffOn_Ici σ₀ s hs)).symm

private theorem hasDerivAt_extendHalfLineC2 {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) (s : ℝ) :
    HasDerivAt (extendHalfLineC2 f σ₀)
      (extendHalfLineC1 (derivWithin f (Set.Ici σ₀)) σ₀ s) s := by
  set d₁ : ℝ := derivWithin f (Set.Ici σ₀) σ₀
  set d₂ : ℝ := derivWithin (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) σ₀
  rcases lt_trichotomy s σ₀ with hlt | heq | hgt
  · rw [extendHalfLineC1_of_lt _ hlt]
    have hp : HasDerivAt (fun x ↦ f σ₀ + d₁ * (x - σ₀) + (1 / 2 : ℝ) * d₂ * (x - σ₀) ^ 2)
        (d₁ + d₂ * (s - σ₀)) s := by
      have h1 : HasDerivAt (fun x ↦ f σ₀ + d₁ * (x - σ₀)) d₁ s := by
        simpa using (((hasDerivAt_id s).sub_const σ₀).const_mul d₁).const_add (f σ₀)
      have h2 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * d₂ * (x - σ₀) ^ 2) (d₂ * (s - σ₀)) s := by
        have hsq : HasDerivAt (fun x ↦ (x - σ₀) ^ 2) (2 * (s - σ₀) ^ 1 * 1) s :=
          ((hasDerivAt_id s).sub_const σ₀).pow 2
        have hmul := hsq.const_mul ((1 / 2 : ℝ) * d₂)
        convert hmul using 1
        ring
      exact h1.add h2
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact extendHalfLineC2_of_lt f hx
  · subst heq
    rw [extendHalfLineC1_of_ge _ le_rfl]
    have hf_diff : DifferentiableWithinAt ℝ f (Set.Ici s) s :=
      hf.differentiableOn two_ne_zero s Set.self_mem_Ici
    have hpos : HasDerivWithinAt (extendHalfLineC2 f s) d₁ (Set.Ici s) s :=
      hf_diff.hasDerivWithinAt.congr (fun x hx ↦ extendHalfLineC2_of_ge f hx)
        (extendHalfLineC2_of_ge f le_rfl)
    have hneg_p : HasDerivWithinAt
        (fun x ↦ f s + d₁ * (x - s) + (1 / 2 : ℝ) * d₂ * (x - s) ^ 2) d₁ (Set.Iic s) s := by
      have h1 : HasDerivWithinAt (fun x ↦ f s + d₁ * (x - s)) d₁ (Set.Iic s) s := by
        simpa using
          ((((hasDerivWithinAt_id s (Set.Iic s)).sub_const s).const_mul d₁).const_add (f s))
      have h2 : HasDerivWithinAt (fun x ↦ (1 / 2 : ℝ) * d₂ * (x - s) ^ 2) 0 (Set.Iic s) s := by
        have hsq : HasDerivWithinAt (fun x ↦ (x - s) ^ 2) (2 * (s - s) ^ 1 * 1) (Set.Iic s) s :=
          ((hasDerivWithinAt_id s (Set.Iic s)).sub_const s).pow 2
        simpa using hsq.const_mul ((1 / 2 : ℝ) * d₂)
      exact (h1.fun_add h2).congr_deriv (by ring)
    have hneg : HasDerivWithinAt (extendHalfLineC2 f s) d₁ (Set.Iic s) s := by
      refine hneg_p.congr (fun x hx ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · exact extendHalfLineC2_of_lt f hlt
    simpa only [Set.Ici_union_Iic, hasDerivWithinAt_univ] using hpos.union hneg
  · rw [extendHalfLineC1_of_ge _ hgt.le]
    have hnhds : Set.Ici σ₀ ∈ 𝓝 s := Ici_mem_nhds hgt
    have hf_at : DifferentiableAt ℝ f s :=
      (hf.differentiableOn two_ne_zero s hgt.le).differentiableAt hnhds
    have hdeq : deriv f s = derivWithin f (Set.Ici σ₀) s := (derivWithin_of_mem_nhds hnhds).symm
    refine (hdeq ▸ hf_at.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    exact extendHalfLineC2_of_ge f hx.le

/-- If `f` is `C^2` on `[σ₀, ∞)`, then `extendHalfLineC2 f σ₀` is `C^2` on `ℝ`. -/
theorem contDiff_extendHalfLineC2 {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) :
    ContDiff ℝ 2 (extendHalfLineC2 f σ₀) := by
  have hdiff : Differentiable ℝ (extendHalfLineC2 f σ₀) := fun s ↦
    (hasDerivAt_extendHalfLineC2 hf s).differentiableAt
  have hderiv_eq : deriv (extendHalfLineC2 f σ₀) =
      extendHalfLineC1 (derivWithin f (Set.Ici σ₀)) σ₀ :=
    funext fun s ↦ (hasDerivAt_extendHalfLineC2 hf s).deriv
  have hf₁ : ContDiffOn ℝ 1 (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) :=
    contDiffOn_derivWithin_Ici_of_two hf
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hderiv_eq ▸ contDiff_extendHalfLineC1 hf₁⟩

/-- First derivative of `extendHalfLineC2 f σ₀` equals `extendHalfLineC1` of `f'`. -/
theorem deriv_extendHalfLineC2 {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) (s : ℝ) :
    deriv (extendHalfLineC2 f σ₀) s = extendHalfLineC1 (derivWithin f (Set.Ici σ₀)) σ₀ s :=
  (hasDerivAt_extendHalfLineC2 hf s).deriv

/-- First derivative of `extendHalfLineC2 f σ₀` on `[σ₀, ∞)`. -/
theorem deriv_extendHalfLineC2_of_ge {f : ℝ → ℝ} {σ₀ s : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) (hs : σ₀ ≤ s) :
    deriv (extendHalfLineC2 f σ₀) s = derivWithin f (Set.Ici σ₀) s := by
  rw [deriv_extendHalfLineC2 hf s, extendHalfLineC1_of_ge _ hs]

/-- Second derivative of `extendHalfLineC2 f σ₀` on `[σ₀, ∞)`. -/
theorem deriv_deriv_extendHalfLineC2_of_ge {f : ℝ → ℝ} {σ₀ s : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀)) (hs : σ₀ ≤ s) :
    deriv (deriv (extendHalfLineC2 f σ₀)) s =
      derivWithin (derivWithin f (Set.Ici σ₀)) (Set.Ici σ₀) s := by
  have hderiv_eq : deriv (extendHalfLineC2 f σ₀) =
      extendHalfLineC1 (derivWithin f (Set.Ici σ₀)) σ₀ :=
    funext (deriv_extendHalfLineC2 hf)
  rw [hderiv_eq]
  exact deriv_extendHalfLineC1_of_ge (contDiffOn_derivWithin_Ici_of_two hf) hs

/-- Uniform derivative bounds on `[σ₀ - δ, ∞)` for `extendHalfLineC2 f σ₀` when `f'` lies strictly
in `(η, N₁)` on `[σ₀, ∞)` and tends to `τ ∈ (η, N₁)`. -/
theorem exists_extendHalfLineC2_deriv_bounds {f : ℝ → ℝ} {σ₀ η τ N₁ : ℝ}
    (hη : η < τ) (hN₁ : τ < N₁)
    (hf : ContDiffOn ℝ 2 f (Set.Ici σ₀))
    (hbounds : ∀ s ∈ Set.Ici σ₀, η < derivWithin f (Set.Ici σ₀) s ∧
      derivWithin f (Set.Ici σ₀) s < N₁)
    (hlim : Filter.Tendsto (derivWithin f (Set.Ici σ₀)) Filter.atTop (nhds τ)) :
    ∃ δ > 0, ∃ m M : ℝ, η < m ∧ M < N₁ ∧
      ∀ s ∈ Set.Ici (σ₀ - δ),
        m ≤ deriv (extendHalfLineC2 f σ₀) s ∧ deriv (extendHalfLineC2 f σ₀) s ≤ M := by
  set F' : ℝ → ℝ := deriv (extendHalfLineC2 f σ₀)
  have hcont : Continuous F' := (contDiff_extendHalfLineC2 hf).continuous_deriv (by norm_num)
  have hσ₀_bounds : η < F' σ₀ ∧ F' σ₀ < N₁ := by
    simpa [F', deriv_extendHalfLineC2_of_ge hf le_rfl] using hbounds σ₀ Set.self_mem_Ici
  have hnhds : F' ⁻¹' Set.Ioo η N₁ ∈ 𝓝 σ₀ :=
    hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hσ₀_bounds.1 hσ₀_bounds.2)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_ball⟩
  set δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ_pos
  set gap : ℝ := min (τ - η) (N₁ - τ) / 2
  have hgap : 0 < gap := half_pos (lt_min (sub_pos.mpr hη) (sub_pos.mpr hN₁))
  have hev : ∀ᶠ s in Filter.atTop, |derivWithin f (Set.Ici σ₀) s - τ| < gap :=
    hlim.eventually (Metric.ball_mem_nhds τ hgap)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max σ₀ R₀
  have hcomp : IsCompact (Set.Icc (σ₀ - δ') R) := isCompact_Icc
  have hne : (Set.Icc (σ₀ - δ') R).Nonempty :=
    ⟨σ₀ - δ', le_rfl, by linarith [le_max_left σ₀ R₀]⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hs_range : ∀ s ∈ Set.Icc (σ₀ - δ') R, η < F' s ∧ F' s < N₁ := by
    intro s hs
    rcases le_or_gt σ₀ s with hs_ge | hs_lt
    · simpa [F', deriv_extendHalfLineC2_of_ge hf hs_ge] using hbounds s hs_ge
    · have hdist : dist s σ₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have hs1 : σ₀ - δ / 2 ≤ s := hs.1
        linarith
      exact hδ_ball hdist
  have hmin_gt : η < F' s_min := (hs_range s_min hs_min_mem).1
  have hmax_lt : F' s_max < N₁ := (hs_range s_max hs_max_mem).2
  set m : ℝ := min (F' s_min) (τ - gap)
  set M : ℝ := max (F' s_max) (τ + gap)
  have hm_gt : η < m :=
    lt_min hmin_gt (by dsimp only [gap]; linarith [min_le_left (τ - η) (N₁ - τ)])
  have hM_lt : M < N₁ :=
    max_lt hmax_lt (by dsimp only [gap]; linarith [min_le_right (τ - η) (N₁ - τ)])
  refine ⟨δ', hδ', m, M, hm_gt, hM_lt, fun s hs ↦ ?_⟩
  rcases le_or_gt s R with hs_le | hs_gt
  · have hmem : s ∈ Set.Icc (σ₀ - δ') R := ⟨hs, hs_le⟩
    exact ⟨le_trans (min_le_left _ _) (isMinOn_iff.mp hs_min s hmem),
      le_trans (isMaxOn_iff.mp hs_max s hmem) (le_max_left _ _)⟩
  · have hs_ge_σ₀ : σ₀ ≤ s := le_trans (le_max_left σ₀ R₀) hs_gt.le
    have hs_ge_R₀ : R₀ ≤ s := le_trans (le_max_right σ₀ R₀) hs_gt.le
    have hlt_gap := (abs_lt.mp (hR₀ s hs_ge_R₀))
    have hFeq : F' s = derivWithin f (Set.Ici σ₀) s := deriv_extendHalfLineC2_of_ge hf hs_ge_σ₀
    rw [hFeq]
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

end

end Papers.arxiv_2102_07600
