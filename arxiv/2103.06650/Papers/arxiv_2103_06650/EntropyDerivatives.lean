module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Time Derivatives, Monotonicity, and Spatial Identities for Rényi Entropy Power

First and second time derivatives, first-order monotonicity, and second-order spatial identities
for Rényi differential entropy and generalized Rényi entropy power along regular solutions of the
nonlinear heat equation `\partial_t u = \Delta(u^p)` on `\mathbb{R}^n` (Sections 2.1 and 2.4):
- Spatial `C^4` slice regularity (`slice_contDiff_of_regular`), strict positivity of `\int u^p`
  (`integral_rpow_pos_of_regular`), and dominated differentiation under the integral sign
  (`hasDerivAt_integral_rpow`, `hasDerivAt_integral_scoreTime`).
- First and second time derivatives of `renyiDiffEntropy p (u t)` (`hasDerivAt_renyiDiffEntropy`,
  `hasDerivAt_deriv_renyiDiffEntropy`, `hasDerivAt_deriv_renyiDiffEntropy_integral`,
  `\eqref{dh1}` and `\eqref{dh2}`).
- First-order spatial integration by parts (`integral_rpow_sub_one_mul_laplacian_rpow_eq_neg_sum`)
  and monotonicity `\frac{\mathrm{d}}{\mathrm{d}t} H_p(u(t)) \ge 0` and
  `\frac{\mathrm{d}}{\mathrm{d}t} N_p(u(t)) \ge 0` (`deriv_renyiDiffEntropy_nonneg`,
  `hasDerivAt_genRenyiEntropyPower`, `deriv_genRenyiEntropyPower_nonneg`,
  `differentiableOn_genRenyiEntropyPower`, `continuousOn_genRenyiEntropyPower`; Section 2.1,
  `main.tex` line 375).
- Symmetry of the Laplacian under second-order integration by parts
  (`integral_rpow_sub_one_mul_laplacian_rpow`,
  `integral_rpow_sub_one_mul_laplacian_rpow_of_regular`, `\eqref{T1}`) and the `L^2`
  Cauchy–Schwarz bound (`sq_integral_laplacian_rpow_sub_one_mul_le`,
  `sq_integral_laplacian_rpow_sub_one_mul_le_of_regular`, `\eqref{T2}`).
- Second time derivative of `genRenyiEntropyPower μ p (u t)`
  (`hasDerivAt_deriv_genRenyiEntropyPower`, `\eqref{dN2}`), auxiliary density `f2nDensity`, and the
  upper bound `I_{2,n}(t) \le (\int u^p)^{-1} \int F_{2,n}` (`i2n_le_integral_f2n`, `\eqref{T33}`).

## Main declarations

- `Papers.arxiv_2103_06650.slice_contDiff_of_regular`,
  `Papers.arxiv_2103_06650.integral_rpow_pos_of_regular`,
  `Papers.arxiv_2103_06650.hasDerivAt_integral_rpow`,
  `Papers.arxiv_2103_06650.hasDerivAt_integral_scoreTime`.
- `Papers.arxiv_2103_06650.hasDerivAt_renyiDiffEntropy`,
  `Papers.arxiv_2103_06650.hasDerivAt_deriv_renyiDiffEntropy`,
  `Papers.arxiv_2103_06650.hasDerivAt_deriv_renyiDiffEntropy_integral`.
- `Papers.arxiv_2103_06650.integral_rpow_sub_one_mul_laplacian_rpow_eq_neg_sum`,
  `Papers.arxiv_2103_06650.deriv_renyiDiffEntropy_nonneg`,
  `Papers.arxiv_2103_06650.hasDerivAt_genRenyiEntropyPower`,
  `Papers.arxiv_2103_06650.deriv_genRenyiEntropyPower_nonneg`,
  `Papers.arxiv_2103_06650.differentiableOn_genRenyiEntropyPower`,
  `Papers.arxiv_2103_06650.continuousOn_genRenyiEntropyPower`.
- `Papers.arxiv_2103_06650.integral_rpow_sub_one_mul_laplacian_rpow`,
  `Papers.arxiv_2103_06650.integral_rpow_sub_one_mul_laplacian_rpow_of_regular`,
  `Papers.arxiv_2103_06650.sq_integral_laplacian_rpow_sub_one_mul_le`,
  `Papers.arxiv_2103_06650.sq_integral_laplacian_rpow_sub_one_mul_le_of_regular`.
- `Papers.arxiv_2103_06650.hasDerivAt_deriv_genRenyiEntropyPower`,
  `Papers.arxiv_2103_06650.f2nDensity`, `Papers.arxiv_2103_06650.i2n_le_integral_f2n`.

## Source correspondence

- `arXiv:2103.06650v1`, Section 2.1 (`main.tex` line 375):
  `deriv_renyiDiffEntropy_nonneg`, `hasDerivAt_genRenyiEntropyPower`,
  `deriv_genRenyiEntropyPower_nonneg`.
- `arXiv:2103.06650v1`, Section 2.4, `\eqref{dh1}`--`\eqref{dh2}`:
  `hasDerivAt_renyiDiffEntropy`, `hasDerivAt_deriv_renyiDiffEntropy`,
  `hasDerivAt_deriv_renyiDiffEntropy_integral`.
- `arXiv:2103.06650v1`, Section 2.4, `\eqref{T1}`--`\eqref{T2}`:
  `integral_rpow_sub_one_mul_laplacian_rpow_of_regular`,
  `sq_integral_laplacian_rpow_sub_one_mul_le_of_regular`.
- `arXiv:2103.06650v1`, Section 2.4, `\eqref{dN2}` and `\eqref{T33}`:
  `hasDerivAt_deriv_genRenyiEntropyPower`, `f2nDensity`, `i2n_le_integral_f2n`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_06650

section SolutionRegularity

private lemma contDiff_rpow_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ m f) (hf_pos : ∀ x, 0 < f x) (q : ℝ) :
    ContDiff ℝ m (fun x ↦ (f x) ^ q) :=
  ((contDiffOn_id (s := {y : ℝ | y ≠ 0})).rpow_const_of_ne (p := q) fun _ hx ↦ hx).comp_contDiff
    hf fun x ↦ (hf_pos x).ne'

private lemma integral_finset_sum_of_integrable {ι : Type*} (s : Finset ι)
    {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (f : ι → E → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hmain : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a s)
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_insert ha]
        have hadd : (fun x ↦ f a x + ∑ i ∈ s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := rfl
        rw [hadd]
        exact hint_a.add hint_s
      · simp only [Finset.sum_insert ha]
        rw [integral_add hint_a hint_s, heq_s]
  exact hmain.2

/-- Every positive-time spatial slice `u t` of a regular nonlinear heat solution is `C^4` on
`ℝⁿ`. -/
theorem slice_contDiff_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 4 (u t) := by
  have hcomp : u t = Function.uncurry u ∘ fun x ↦ (t, x) := rfl
  rw [hcomp]
  exact hu.contDiffOn.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, trivial⟩

/-- At every fixed spatial point `x ∈ ℝⁿ` and time `t > 0`, `s ↦ u s x` is `C^4` at `t`. -/
theorem time_contDiffAt_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ 4 (fun s ↦ u s x) t := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) := ⟨ht, trivial⟩
  have hcd : ContDiffAt ℝ 4 (Function.uncurry u) (t, x) :=
    hu.contDiffOn.contDiffAt (hopen.mem_nhds hmem)
  exact hcd.comp t (contDiffAt_id.prodMk contDiffAt_const)

/-- Pointwise nonlinear heat equation `∂_t u(t, x) = Δ(u(t)^p)(x)` for `t > 0`. -/
theorem deriv_time_eq_laplacian_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ u s x) t = Δ (fun y ↦ (u t y) ^ p) x :=
  (hu.isSolution t ht x).deriv

/-- For any regular nonlinear heat solution `u` and `t > 0`, the `p`-th power integral
`∫ x, (u t x)^p` is strictly positive. -/
theorem integral_rpow_pos_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    0 < ∫ x, (u t x) ^ p := by
  have hcont : Continuous (fun x ↦ (u t x) ^ p) :=
    (contDiff_rpow_of_pos (slice_contDiff_of_regular hu ht) (hu.pos t ht) p).continuous
  refine (integral_pos_iff_support_of_nonneg
    (fun x ↦ Real.rpow_nonneg (hu.pos t ht x).le p) (hu.integrableRpow t ht)).2 ?_
  exact (isOpen_ne_fun hcont continuous_const).measure_pos volume
    ⟨0, (Real.rpow_pos_of_pos (hu.pos t ht 0) p).ne'⟩

/-- Differentiation under the integral sign for `s ↦ ∫ x, (u s x)^p` at `t > 0`. -/
theorem hasDerivAt_integral_rpow {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, (u s x) ^ p)
      (p * ∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) t := by
  obtain ⟨ε, B₁, _, hε_pos, hε_lt, hB₁_int, _, hdom⟩ := hu.dominatedDeriv t ht
  have hsub : ∀ s ∈ Metric.ball t ε, 0 < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    linarith [hs.1]
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ (u s x) ^ p) volume := by
    filter_upwards [Metric.ball_mem_nhds t hε_pos] with s hs
    exact (hu.integrableRpow s (hsub s hs)).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable
      (fun x ↦ p * (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) volume := by
    have h := (hu.integrableScoreTime t ht).const_mul p
    refine h.aestronglyMeasurable.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    ring
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r ↦ (u r x) ^ p)
        (p * (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) s := by
    refine ae_of_all _ fun x s hs ↦ ?_
    have hs_pos := hsub s hs
    have hd : HasDerivAt (fun r ↦ u r x) (deriv (fun r ↦ u r x) s) s :=
      ((time_contDiffAt_of_regular hu hs_pos x).differentiableAt (by decide)).hasDerivAt
    exact (hd.rpow_const (p := p) (Or.inl (hu.pos s hs_pos x).ne')).congr_deriv (by ring)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε_pos) hmeas (hu.integrableRpow t ht) hF'meas
    (ae_of_all _ fun x s hs ↦ (hdom s hs x).1) hB₁_int hdiff
  have hrew : (∫ x, p * (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) =
      p * ∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hrew] at hmain
  exact hmain.2

/-- Differentiation under the integral sign for `s ↦ ∫ x, u(s, x)^{p-1} ∂_t u(s, x)` at
`t > 0`. -/
theorem hasDerivAt_integral_scoreTime {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s)
      (∫ x, deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t) t := by
  obtain ⟨ε, _, B₂, hε_pos, _, _, hB₂_int, hdom⟩ := hu.dominatedDeriv t ht
  have hsub : ∀ s ∈ Metric.ball t ε, 0 < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    linarith [hs.1]
  have hmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) volume := by
    filter_upwards [Metric.ball_mem_nhds t hε_pos] with s hs
    exact (hu.integrableScoreTime s (hsub s hs)).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ Metric.ball t ε,
      HasDerivAt (fun r ↦ (u r x) ^ (p - 1) * deriv (fun q ↦ u q x) r)
        (deriv (fun q ↦ (u q x) ^ (p - 1) * deriv (fun r ↦ u r x) q) s) s := by
    refine ae_of_all _ fun x s hs ↦ ?_
    have hs_pos := hsub s hs
    have hcd : ContDiffAt ℝ 4 (fun r ↦ u r x) s := time_contDiffAt_of_regular hu hs_pos x
    have hd1 : DifferentiableAt ℝ (fun r ↦ (u r x) ^ (p - 1)) s :=
      (hcd.differentiableAt (by decide)).rpow_const (Or.inl (hu.pos s hs_pos x).ne')
    have hd2 : DifferentiableAt ℝ (deriv (fun r ↦ u r x)) s := by
      have hev : deriv (fun r ↦ u r x) =ᶠ[𝓝 s] fun r ↦ fderiv ℝ (fun q ↦ u q x) r 1 := by
        filter_upwards [Ioi_mem_nhds hs_pos] with r hr
        exact ((time_contDiffAt_of_regular hu hr x).differentiableAt
          (by decide)).hasFDerivAt.hasDerivAt.deriv
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hcd.fderiv_right (m := 3) (by decide)).clm_apply contDiffAt_const).differentiableAt
        (by decide)
    exact (hd1.mul hd2).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t hε_pos) hmeas (hu.integrableScoreTime t ht)
    (hu.integrableSecondScoreTime t ht).aestronglyMeasurable
    (ae_of_all _ fun x s hs ↦ (hdom s hs x).2) hB₂_int hdiff).2

end SolutionRegularity

section EntropyDerivatives

/-- First time derivative of Rényi differential entropy (`\eqref{dh1}`):
`d/dt H_p(u(t)) = (p / (1 - p)) * (∫ u(t)^{p-1} Δ(u(t)^p)) / (∫ u(t)^p)`. -/
theorem hasDerivAt_renyiDiffEntropy {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ renyiDiffEntropy p (u s))
      ((p / (1 - p)) *
        ((∫ x, (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x) /
          ∫ x, (u t x) ^ p)) t := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hpos := integral_rpow_pos_of_regular hu ht
  have hd_int := hasDerivAt_integral_rpow hu ht
  have hfun : (fun s ↦ renyiDiffEntropy p (u s)) =
      fun s ↦ (1 - p)⁻¹ * Real.log (∫ x, (u s x) ^ p) :=
    funext fun s ↦ renyiDiffEntropy_of_ne_one hp (u s)
  rw [hfun]
  refine ((hd_int.log hpos.ne').const_mul (1 - p)⁻¹).congr_deriv ?_
  have h_ut : (∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) =
      ∫ x, (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [deriv_time_eq_laplacian_of_regular hu ht x])
  rw [h_ut]
  field_simp [h1p, hpos.ne']

/-- Second time derivative of Rényi differential entropy (`\eqref{dh2}`, differentiated under the
integral sign). -/
theorem hasDerivAt_deriv_renyiDiffEntropy {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ renyiDiffEntropy p (u r)) s)
      ((p / (1 - p)) *
        (((∫ x, deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t) *
            (∫ x, (u t x) ^ p) -
          p * (∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) ^ 2) /
          (∫ x, (u t x) ^ p) ^ 2)) t := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hpos := integral_rpow_pos_of_regular hu ht
  let num : ℝ → ℝ := fun s ↦ ∫ x, (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s
  let den : ℝ → ℝ := fun s ↦ ∫ x, (u s x) ^ p
  have hev : (fun s ↦ deriv (fun r ↦ renyiDiffEntropy p (u r)) s) =ᶠ[𝓝 t]
      fun s ↦ (p / (1 - p)) * (num s / den s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hd := hasDerivAt_renyiDiffEntropy hp hu hs
    rw [hd.deriv]
    dsimp only [num, den]
    have h_us : (∫ x, (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) =
        ∫ x, (u s x) ^ (p - 1) * Δ (fun y ↦ (u s y) ^ p) x :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [deriv_time_eq_laplacian_of_regular hu hs x])
    rw [h_us]
  have hnum_d : HasDerivAt num
      (∫ x, deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t) t :=
    hasDerivAt_integral_scoreTime hu ht
  have hden_d : HasDerivAt den (p * num t) t := hasDerivAt_integral_rpow hu ht
  have hquot : HasDerivAt (fun s ↦ (p / (1 - p)) * (num s / den s))
      ((p / (1 - p)) *
        (((∫ x, deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t) * den t -
          num t * (p * num t)) / den t ^ 2)) t :=
    (hnum_d.div hden_d hpos.ne').const_mul (p / (1 - p))
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [num, den]
  field_simp [h1p, hpos.ne']

/-- Second time derivative of Rényi differential entropy in the outer-derivative form of
`\eqref{dh2}`, with `d/dt (∫ u^{p-1} ∂_t u)` in the numerator. -/
theorem hasDerivAt_deriv_renyiDiffEntropy_integral {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ renyiDiffEntropy p (u r)) s)
      ((p / (1 - p)) *
        ((deriv (fun s ↦ ∫ x, (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t *
            (∫ x, (u t x) ^ p) -
          p * (∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) ^ 2) /
          (∫ x, (u t x) ^ p) ^ 2)) t := by
  rw [(hasDerivAt_integral_scoreTime hu ht).deriv]
  exact hasDerivAt_deriv_renyiDiffEntropy hp hu ht

end EntropyDerivatives

section SpatialIdentitiesAndMonotonicity

/-- First-order spatial integration by parts for `∫ u(t)^{p-1} Δ(u(t)^p)`:
`∫ u(t)^{p-1} Δ(u(t)^p) = - ∑_i ∫ ∂_i(u(t)^{p-1}) ∂_i(u(t)^p)`. -/
theorem integral_rpow_sub_one_mul_laplacian_rpow_eq_neg_sum {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    (∫ x, (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x) =
      - ∑ i : Fin n, ∫ x,
        fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_apply (i : Fin n) : b i = EuclideanSpace.single i 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hslice := slice_contDiff_of_regular hu ht
  have hpos := hu.pos t ht
  have hfp_cd : ContDiff ℝ 4 (fun y ↦ (u t y) ^ p) :=
    contDiff_rpow_of_pos hslice hpos p
  have hfpm1_cd : ContDiff ℝ 4 (fun y ↦ (u t y) ^ (p - 1)) :=
    contDiff_rpow_of_pos hslice hpos (p - 1)
  have hlap_p (x : EuclideanSpace ℝ (Fin n)) :
      (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x =
        ∑ i : Fin n, (u t x) ^ (p - 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (u t z) ^ p) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hfp_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hb_apply]
  simp_rw [hlap_p]
  rw [integral_finset_sum_of_integrable Finset.univ _
    fun i _ ↦ (hu.integrableSecondOrderIBP t ht i).2.1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp := hu.integrableSecondOrderIBP t ht i
  have hstep := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hibp.1 hibp.2.1 hibp.2.2.1
    (fun x _ ↦ (hfpm1_cd.differentiable (by decide)) x)
    (fun x _ ↦ ((hfp_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x).clm_apply
      (differentiableAt_const _))
  linarith

/-- Monotonicity of Rényi differential entropy along the nonlinear heat flow: for `p ≠ 1` and
`t > 0`, `0 ≤ d/dt H_p(u(t))`. -/
theorem deriv_renyiDiffEntropy_nonneg {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (fun s ↦ renyiDiffEntropy p (u s)) t := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hslice := slice_contDiff_of_regular hu ht
  have hpos := hu.pos t ht
  have hint_pos := integral_rpow_pos_of_regular hu ht
  rw [(hasDerivAt_renyiDiffEntropy hp hu ht).deriv,
    integral_rpow_sub_one_mul_laplacian_rpow_eq_neg_sum hu ht]
  have hrew :
      (p / (1 - p)) *
        ((- ∑ i : Fin n, ∫ x,
          fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1)) /
          ∫ x, (u t x) ^ p) =
      (∑ i : Fin n, (-(p / (1 - p))) * ∫ x,
          fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1)) /
        ∫ x, (u t x) ^ p := by
    rw [← Finset.mul_sum]
    ring
  rw [hrew]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) hint_pos.le
  rw [← integral_const_mul]
  refine integral_nonneg fun x ↦ ?_
  have hdf : DifferentiableAt ℝ (u t) x := (hslice.differentiable (by decide)) x
  have hd_pm1 :
      fderiv ℝ (fun y ↦ (u t y) ^ (p - 1)) x (EuclideanSpace.single i 1) =
        (p - 1) * (u t x) ^ ((p - 1) - 1) * fderiv ℝ (u t) x (EuclideanSpace.single i 1) := by
    rw [(hdf.hasFDerivAt.rpow_const (p := p - 1) (Or.inl (hpos x).ne')).fderiv]
    simp only [smul_apply, smul_eq_mul]
  have hd_p :
      fderiv ℝ (fun y ↦ (u t y) ^ p) x (EuclideanSpace.single i 1) =
        p * (u t x) ^ (p - 1) * fderiv ℝ (u t) x (EuclideanSpace.single i 1) := by
    rw [(hdf.hasFDerivAt.rpow_const (p := p) (Or.inl (hpos x).ne')).fderiv]
    simp only [smul_apply, smul_eq_mul]
  dsimp only
  rw [hd_pm1, hd_p]
  have hcancel : -(p / (1 - p)) *
      (((p - 1) * (u t x) ^ ((p - 1) - 1) * fderiv ℝ (u t) x (EuclideanSpace.single i 1)) *
        (p * (u t x) ^ (p - 1) * fderiv ℝ (u t) x (EuclideanSpace.single i 1))) =
      p ^ 2 * (u t x) ^ ((p - 1) - 1) * (u t x) ^ (p - 1) *
        (fderiv ℝ (u t) x (EuclideanSpace.single i 1)) ^ 2 := by
    field_simp [h1p]
    ring
  rw [hcancel]
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (sq_nonneg p) (Real.rpow_nonneg (hpos x).le _))
      (Real.rpow_nonneg (hpos x).le _))
    (sq_nonneg _)

/-- First time derivative of generalized Rényi entropy power `N_p(u(t)) = exp((μ / n) H_p(u(t)))`
for `1 ≤ n`, `p ≠ 1`, and `t > 0`. -/
theorem hasDerivAt_genRenyiEntropyPower {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≠ 1)
    (μ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ genRenyiEntropyPower μ p (u s))
      ((μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        deriv (fun r ↦ renyiDiffEntropy p (u r)) t) t := by
  let c : ℝ := μ / (n : ℝ)
  have hfun : (fun s ↦ genRenyiEntropyPower μ p (u s)) =
      fun s ↦ Real.exp (c * renyiDiffEntropy p (u s)) :=
    funext fun s ↦ genRenyiEntropyPower_of_pos (by omega) μ p (u s)
  rw [hfun]
  have hdH : HasDerivAt (fun r ↦ renyiDiffEntropy p (u r))
      (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) t :=
    (hasDerivAt_renyiDiffEntropy hp hu ht).differentiableAt.hasDerivAt
  refine ((hdH.const_mul c).exp).congr_deriv ?_
  ring

/-- Monotonicity of generalized Rényi entropy power (`main.tex` line 375): for `1 ≤ n`, `p ≠ 1`,
`0 ≤ μ`, and `t > 0`, `0 ≤ d/dt N_p(u(t))`. -/
theorem deriv_genRenyiEntropyPower_nonneg {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ}
    (hp : p ≠ 1) (hμ : 0 ≤ μ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    0 ≤ deriv (fun s ↦ genRenyiEntropyPower μ p (u s)) t := by
  rw [(hasDerivAt_genRenyiEntropyPower hn hp μ hu ht).deriv]
  exact mul_nonneg
    (mul_nonneg (div_nonneg hμ (Nat.cast_nonneg n)) (Real.exp_pos _).le)
    (deriv_renyiDiffEntropy_nonneg hp hu ht)

/-- `s ↦ genRenyiEntropyPower μ p (u s)` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_genRenyiEntropyPower {n : ℕ} {p : ℝ} (hp : p ≠ 1) (μ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) :
    DifferentiableOn ℝ (fun s ↦ genRenyiEntropyPower μ p (u s)) (Ioi 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : (fun s ↦ genRenyiEntropyPower μ p (u s)) = fun _ ↦ 0 :=
      funext fun s ↦ by simp [genRenyiEntropyPower_def]
    rw [hzero]
    exact differentiableOn_const 0
  · exact fun t ht ↦
      (hasDerivAt_genRenyiEntropyPower hn_pos hp μ hu ht).differentiableAt.differentiableWithinAt

/-- `s ↦ genRenyiEntropyPower μ p (u s)` is continuous on `(0, ∞)`. -/
theorem continuousOn_genRenyiEntropyPower {n : ℕ} {p : ℝ} (hp : p ≠ 1) (μ : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) :
    ContinuousOn (fun s ↦ genRenyiEntropyPower μ p (u s)) (Ioi 0) :=
  (differentiableOn_genRenyiEntropyPower hp μ hu).continuousOn

/-- Symmetry of the Laplacian under integration by parts (`\eqref{T1}`):
`∫ f^{p-1} Δ(f^p) = ∫ Δ(f^{p-1}) f^p`. -/
theorem integral_rpow_sub_one_mul_laplacian_rpow {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f) (hf_pos : ∀ x, 0 < f x)
    (hibp1 : ∀ i : Fin n,
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ (f y) ^ p) x (EuclideanSpace.single i 1)) volume ∧
      Integrable (fun x ↦
        (f x) ^ (p - 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (f z) ^ p) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1)) volume ∧
      Integrable (fun x ↦
        (f x) ^ (p - 1) * fderiv ℝ (fun y ↦ (f y) ^ p) x (EuclideanSpace.single i 1)) volume)
    (hibp2 : ∀ i : Fin n,
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (f z) ^ (p - 1)) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) * (f x) ^ p) volume ∧
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ (f y) ^ p) x (EuclideanSpace.single i 1)) volume ∧
      Integrable (fun x ↦
        fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x (EuclideanSpace.single i 1) * (f x) ^ p) volume) :
    (∫ x, (f x) ^ (p - 1) * Δ (fun y ↦ (f y) ^ p) x) =
      ∫ x, Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ p := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb_apply (i : Fin n) : b i = EuclideanSpace.single i 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hfp_cd : ContDiff ℝ 4 (fun y ↦ (f y) ^ p) :=
    contDiff_rpow_of_pos hf hf_pos p
  have hfpm1_cd : ContDiff ℝ 4 (fun y ↦ (f y) ^ (p - 1)) :=
    contDiff_rpow_of_pos hf hf_pos (p - 1)
  have hlap_p (x : EuclideanSpace ℝ (Fin n)) :
      (f x) ^ (p - 1) * Δ (fun y ↦ (f y) ^ p) x =
        ∑ i : Fin n, (f x) ^ (p - 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (f z) ^ p) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hfp_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hb_apply]
  have hlap_pm1 (x : EuclideanSpace ℝ (Fin n)) :
      Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ p =
        ∑ i : Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (f z) ^ (p - 1)) y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single i 1) * (f x) ^ p := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hfpm1_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hb_apply]
  simp_rw [hlap_p, hlap_pm1]
  rw [integral_finset_sum_of_integrable Finset.univ _ fun i _ ↦ (hibp1 i).2.1,
    integral_finset_sum_of_integrable Finset.univ _ fun i _ ↦ (hibp2 i).1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hibp1 i).1 (hibp1 i).2.1 (hibp1 i).2.2
    (fun x _ ↦ (hfpm1_cd.differentiable (by decide)) x)
    (fun x _ ↦ ((hfp_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x).clm_apply
      (differentiableAt_const _))
  have hstep2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hibp2 i).1 (hibp2 i).2.1 (hibp2 i).2.2
    (fun x _ ↦ ((hfpm1_cd.fderiv_right (m := 3) (by decide)).differentiable (by decide) x).clm_apply
      (differentiableAt_const _))
    (fun x _ ↦ (hfp_cd.differentiable (by decide)) x)
  linarith

/-- Symmetry of the Laplacian (`\eqref{T1}`) along a regular nonlinear heat solution `u` at
`t > 0`. -/
theorem integral_rpow_sub_one_mul_laplacian_rpow_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    (∫ x, (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x) =
      ∫ x, Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ p :=
  integral_rpow_sub_one_mul_laplacian_rpow (slice_contDiff_of_regular hu ht) (hu.pos t ht)
    (fun i ↦
      let h := hu.integrableSecondOrderIBP t ht i
      ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun i ↦
      let h := hu.integrableSecondOrderIBP t ht i
      ⟨h.2.2.2.1, h.1, h.2.2.2.2⟩)

/-- Cauchy–Schwarz inequality for `Δ(f^{p-1}) f^p` (`\eqref{T2}`):
`(∫ Δ(f^{p-1}) f^p)^2 ≤ (∫ f^p) * (∫ (Δ(f^{p-1}))^2 f^p)`. -/
theorem sq_integral_laplacian_rpow_sub_one_mul_le {n : ℕ} {p : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hmem1 : MemLp (fun x ↦ (f x) ^ (p / 2)) 2 volume)
    (hmem2 : MemLp (fun x ↦ Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ (p / 2)) 2 volume) :
    (∫ x, Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ p) ^ 2 ≤
      (∫ x, (f x) ^ p) * ∫ x, (Δ (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 * (f x) ^ p := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
  have hpow (x : EuclideanSpace ℝ (Fin n)) : ((f x) ^ (p / 2)) ^ 2 = (f x) ^ p := by
    rw [← Real.rpow_natCast ((f x) ^ (p / 2)) 2, ← Real.rpow_mul (hf_nn x)]
    congr 1
    ring
  have hlhs : (∫ x, (f x) ^ (p / 2) *
      (Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ (p / 2))) =
      ∫ x, Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ p := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    calc
      (f x) ^ (p / 2) * (Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ (p / 2))
          = Δ (fun y ↦ (f y) ^ (p - 1)) x * ((f x) ^ (p / 2)) ^ 2 := by ring
      _ = Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ p := by rw [hpow x]
  have hrhs1 : (∫ x, ((f x) ^ (p / 2)) ^ 2) = ∫ x, (f x) ^ p :=
    integral_congr_ae (ae_of_all _ hpow)
  have hrhs2 : (∫ x, (Δ (fun y ↦ (f y) ^ (p - 1)) x * (f x) ^ (p / 2)) ^ 2) =
      ∫ x, (Δ (fun y ↦ (f y) ^ (p - 1)) x) ^ 2 * (f x) ^ p := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [mul_pow, hpow x]
  rwa [hlhs, hrhs1, hrhs2] at hcs

/-- Cauchy–Schwarz inequality (`\eqref{T2}`) along a regular nonlinear heat solution `u` at
`t > 0`. -/
theorem sq_integral_laplacian_rpow_sub_one_mul_le_of_regular {n : ℕ} {p : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    (∫ x, Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ p) ^ 2 ≤
      (∫ x, (u t x) ^ p) * ∫ x, (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p := by
  have hslice := slice_contDiff_of_regular hu ht
  have hpos := hu.pos t ht
  have hpow (x : EuclideanSpace ℝ (Fin n)) : ((u t x) ^ (p / 2)) ^ 2 = (u t x) ^ p := by
    rw [← Real.rpow_natCast ((u t x) ^ (p / 2)) 2, ← Real.rpow_mul (hpos x).le]
    congr 1
    ring
  have hcont_half : Continuous (fun x ↦ (u t x) ^ (p / 2)) :=
    (contDiff_rpow_of_pos hslice hpos (p / 2)).continuous
  have hcont_lap : Continuous (Δ (fun y ↦ (u t y) ^ (p - 1))) :=
    ((contDiff_rpow_of_pos hslice hpos (p - 1)).of_le (by decide)).continuous_laplacian
  have hmem1 : MemLp (fun x ↦ (u t x) ^ (p / 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hcont_half.aestronglyMeasurable]
    simpa [hpow] using hu.integrableRpow t ht
  have hcont_prod :
      Continuous (fun x ↦ Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ (p / 2)) :=
    hcont_lap.mul hcont_half
  have hmem2 :
      MemLp (fun x ↦ Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ (p / 2)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hcont_prod.aestronglyMeasurable]
    have hsq :
        (fun x ↦ (Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ (p / 2)) ^ 2) =
          fun x ↦ (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p :=
      funext fun x ↦ by rw [mul_pow, hpow x]
    rw [hsq]
    exact hu.integrableLaplacianRpowSq t ht
  exact sq_integral_laplacian_rpow_sub_one_mul_le (fun x ↦ (hpos x).le) hmem1 hmem2

end SpatialIdentitiesAndMonotonicity

section EntropyPowerEvolution

/-- Second time derivative of generalized entropy power `N_p(u(t)) = exp((μ / n) H_p(u(t)))`
(`\eqref{dN2}`): `d²/dt² N_p(u(t)) = (μ / n) exp((μ / n) H_p(u(t))) I_{2,n}(t)`. -/
theorem hasDerivAt_deriv_genRenyiEntropyPower {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≠ 1)
    (μ : ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s)
      ((μ / (n : ℝ)) * Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p (u t)) *
        (deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t +
          (μ / (n : ℝ)) * (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) ^ 2)) t := by
  let c : ℝ := μ / (n : ℝ)
  have hev : (fun s ↦ deriv (fun r ↦ genRenyiEntropyPower μ p (u r)) s) =ᶠ[𝓝 t]
      fun s ↦ c * Real.exp (c * renyiDiffEntropy p (u s)) *
        deriv (fun r ↦ renyiDiffEntropy p (u r)) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_genRenyiEntropyPower hn hp μ hu hs).deriv
  have hdH0 : HasDerivAt (fun r ↦ renyiDiffEntropy p (u r))
      (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) t :=
    (hasDerivAt_renyiDiffEntropy hp hu ht).differentiableAt.hasDerivAt
  have hdH1 : HasDerivAt (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r)
      (deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t) t :=
    (hasDerivAt_deriv_renyiDiffEntropy hp hu ht).differentiableAt.hasDerivAt
  have hd_prod : HasDerivAt
      (fun s ↦ c * Real.exp (c * renyiDiffEntropy p (u s)) *
        deriv (fun r ↦ renyiDiffEntropy p (u r)) s)
      (c * Real.exp (c * renyiDiffEntropy p (u t)) *
        (deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t +
          c * (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) ^ 2)) t := by
    have hd_exp : HasDerivAt (fun s ↦ c * Real.exp (c * renyiDiffEntropy p (u s)))
        (c * (c * Real.exp (c * renyiDiffEntropy p (u t)) *
          deriv (fun r ↦ renyiDiffEntropy p (u r)) t)) t := by
      refine (((hdH0.const_mul c).exp).const_mul c).congr_deriv ?_
      ring
    refine (hd_exp.mul hdH1).congr_deriv ?_
    ring
  exact hd_prod.congr_of_eventuallyEq hev

/-- Auxiliary density `F_{2,n}` in `\eqref{T33}` before expanding
`\partial_t (u^{p-1} \partial_t u)`. -/
def f2nDensity {n : ℕ} (p μ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
      (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p +
    (p / (1 - p)) * deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t

theorem f2nDensity_def {n : ℕ} (p μ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    f2nDensity p μ u t x =
      ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) *
          (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p +
        (p / (1 - p)) * deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t := rfl

/-- Upper bound `I_{2,n}(t) ≤ (∫ u(t)^p)⁻¹ ∫ F_{2,n}(t, x) dx` under `p ≥ 1 - μ / n`
(`\eqref{T33}`). -/
theorem i2n_le_integral_f2n {n : ℕ} (hn : 1 ≤ n) {p μ : ℝ} (hp : p ≠ 1)
    (hpmu : p ≥ 1 - μ / (n : ℝ)) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsRegularNonlinearHeatSolution n p u) {t : ℝ} (ht : 0 < t) :
    deriv (fun r ↦ deriv (fun q ↦ renyiDiffEntropy p (u q)) r) t +
        (μ / (n : ℝ)) * (deriv (fun r ↦ renyiDiffEntropy p (u r)) t) ^ 2 ≤
      (∫ x, (u t x) ^ p)⁻¹ * ∫ x, f2nDensity p μ u t x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hpos := integral_rpow_pos_of_regular hu ht
  have hT1 := integral_rpow_sub_one_mul_laplacian_rpow_of_regular hu ht
  have hT2 := sq_integral_laplacian_rpow_sub_one_mul_le_of_regular hu ht
  have hint_sq := hu.integrableLaplacianRpowSq t ht
  rw [(hasDerivAt_renyiDiffEntropy hp hu ht).deriv,
    (hasDerivAt_deriv_renyiDiffEntropy hp hu ht).deriv]
  have h_ut : (∫ x, (u t x) ^ (p - 1) * deriv (fun r ↦ u r x) t) =
      ∫ x, (u t x) ^ (p - 1) * Δ (fun y ↦ (u t y) ^ p) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [deriv_time_eq_laplacian_of_regular hu ht x])
  rw [h_ut, hT1]
  set A := ∫ x, Δ (fun y ↦ (u t y) ^ (p - 1)) x * (u t x) ^ p
  set B := ∫ x, (u t x) ^ p
  set C := ∫ x, deriv (fun s ↦ (u s x) ^ (p - 1) * deriv (fun r ↦ u r x) s) t
  set D := ∫ x, (Δ (fun y ↦ (u t y) ^ (p - 1)) x) ^ 2 * (u t x) ^ p
  have hcoeff_nn : 0 ≤ (μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2) := by
    have hnum : 0 ≤ μ - (n : ℝ) * (1 - p) := by
      have h1 : 1 - μ / (n : ℝ) ≤ p := hpmu
      rw [sub_le_iff_le_add] at h1
      have h2 : 1 - p ≤ μ / (n : ℝ) := by linarith
      rw [le_div_iff₀ hn_pos] at h2
      linarith
    exact div_nonneg (mul_nonneg hnum (sq_nonneg p)) (by positivity)
  have halg1 :
      (p / (1 - p)) * ((C * B - p * A ^ 2) / B ^ 2) +
          (μ / (n : ℝ)) * ((p / (1 - p)) * (A / B)) ^ 2 =
        ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * (A ^ 2 / B ^ 2) +
          (p / (1 - p)) * (C / B) := by
    field_simp [hn_pos.ne', h1p, hpos.ne']
    ring
  have hcs_div : A ^ 2 / B ^ 2 ≤ D / B := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    calc
      A ^ 2 * B ≤ (B * D) * B := mul_le_mul_of_nonneg_right hT2 hpos.le
      _ = D * B ^ 2 := by ring
  have hint_f2n : (∫ x, f2nDensity p μ u t x) =
      ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * D +
        (p / (1 - p)) * C := by
    simp_rw [f2nDensity_def, mul_assoc]
    rw [integral_add
        (hint_sq.const_mul ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)))
        ((hu.integrableSecondScoreTime t ht).const_mul (p / (1 - p))),
      integral_const_mul, integral_const_mul]
  rw [halg1, hint_f2n]
  calc
    ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * (A ^ 2 / B ^ 2) +
        (p / (1 - p)) * (C / B)
        ≤ ((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * (D / B) +
            (p / (1 - p)) * (C / B) := by
          gcongr
    _ = B⁻¹ *
          (((μ - (n : ℝ) * (1 - p)) * p ^ 2 / ((n : ℝ) * (1 - p) ^ 2)) * D +
            (p / (1 - p)) * C) := by
          field_simp [hpos.ne']

end EntropyPowerEvolution

end Papers.arxiv_2103_06650
