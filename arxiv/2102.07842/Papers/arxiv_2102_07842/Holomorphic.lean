module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Matt Hohertz, "An extension of the Geometric Modulus Principle to holomorphic and harmonic
functions", arXiv:2102.07842 (GeoMod-2021Mar.tex), https://arxiv.org/abs/2102.07842.
Original paper copyright (c) 2021 Matt Hohertz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2102_07842.Defs

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Polynomial

/-!
# Geometric Modulus Principle for Polynomials and Holomorphic Functions

Formalization of Kalantari's Geometric Modulus Principle for nonconstant polynomials and Hohertz's
extension to nonconstant holomorphic functions (`arXiv:2102.07842`, Introduction and Section 1).

Given `p : ℂ → ℂ` holomorphic near `z₀ : ℂ` and not locally constant at `z₀`, let
`k = firstNonzeroDerivOrder p z₀ ≥ 1` be the least positive order with `p^{(k)}(z₀) ≠ 0`, and let
`F_θ(t) = radialModulusSq p z₀ θ t = ‖p (z₀ + t e^{i θ})‖²`. Then `F_θ` is real-analytic at `0`,
all derivatives `F_θ^{(ℓ)}(0)` for `1 ≤ ℓ < k` vanish, and if `r e^{i α}` is a polar representation
of `\overline{p(z₀)} p^{(k)}(z₀)`, then `F_θ^{(k)}(0) = 2 r cos(α + k θ)`. Consequently:
- If `p(z₀) = 0`, every angle is an argument of modulus ascent (`C_a(p, z₀) = [0, 2π)`,
  `C_d(p, z₀) = ∅`).
- If `p(z₀) ≠ 0`, the `k` open sectors where `cos(α + k θ) > 0` consist of arguments of modulus
  ascent and the `k` alternating open sectors where `cos(α + k θ) < 0` consist of arguments of
  modulus descent; in particular both `C_a(p, z₀)` and `C_d(p, z₀)` are nonempty.
- For a nonconstant polynomial `p : Polynomial ℂ`, `F_θ` is real-analytic on `ℝ` and unbounded as
  `t → +∞`, so it is never locally constant at `0`; thus every boundary angle is also either an
  argument of ascent or an argument of descent, and `C_a(p, z₀)` and `C_d(p, z₀)` form a disjoint
  partition of `[0, 2π)`.

## Main declarations

- **Holomorphic germs, radial analyticity, and real higher-derivative sign tests**:
  - `Papers.arxiv_2102_07842.analyticAt_radialModulusSq_of_eventually_differentiableAt`,
    `Papers.arxiv_2102_07842.analyticAt_radialModulusSq`.
  - `Papers.arxiv_2102_07842.exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst`.
  - `Papers.arxiv_2102_07842.exists_Ioo_lt_of_iteratedDeriv_pos`,
    `Papers.arxiv_2102_07842.exists_Ioo_gt_of_iteratedDeriv_neg`.
- **Radial modulus derivative formulas**:
  - `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_eq_zero_of_lt`,
    `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_zero_eq_two_mul_re`,
    `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_zero`.
  - `Papers.arxiv_2102_07842.polynomial_natDegree_pos_iff_forall_ne_C`,
    `Papers.arxiv_2102_07842.not_eventuallyConst_eval_iff_natDegree_pos`,
    `Papers.arxiv_2102_07842.not_eventuallyConst_eval_of_natDegree_pos`,
    `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_polynomial_zero`.
- **Extended Geometric Modulus Principle and boundary-ray analysis**:
  - `Papers.arxiv_2102_07842.isModulusAscentArg_of_eq_zero`,
    `Papers.arxiv_2102_07842.modulusAscentCone_eq_Ico_of_eq_zero`,
    `Papers.arxiv_2102_07842.modulusDescentCone_eq_empty_of_eq_zero`.
  - `Papers.arxiv_2102_07842.isModulusAscentArg_of_inAscentSector`,
    `Papers.arxiv_2102_07842.isModulusDescentArg_of_inDescentSector`.
  - `isModulusAscentArg_or_isModulusDescentArg_iff_not_eventuallyEq_radialModulusSq`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`.
  - `Papers.arxiv_2102_07842.nonempty_modulusAscentCone_of_not_eventuallyConst`,
    `Papers.arxiv_2102_07842.nonempty_modulusDescentCone_of_ne_zero`,
    `Papers.arxiv_2102_07842.extended_geometric_modulus_principle`.
  - `Papers.arxiv_2102_07842.not_isModulusAscentArg_or_descentArg_exp_I_mul_zero`,
    `Papers.arxiv_2102_07842.not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic`.
- **Geometric Modulus Principle for polynomials**:
  - `Papers.arxiv_2102_07842.not_eventuallyEq_radialModulusSq_polynomial`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_polynomial`,
    `Papers.arxiv_2102_07842.modulusAscentCone_union_modulusDescentCone_polynomial`,
    `Papers.arxiv_2102_07842.geometric_modulus_principle_polynomial`.
- **Worked lemniscate example (`f(z) = (1 - e^{i π / 4} z³)⁻¹` at `z₀ = 0`)**:
  - `Papers.arxiv_2102_07842.lemniscateExampleOmega`,
    `Papers.arxiv_2102_07842.lemniscateExampleFun`,
    `Papers.arxiv_2102_07842.firstNonzeroDerivOrder_lemniscateExampleFun_zero`,
    `Papers.arxiv_2102_07842.conj_zero_mul_iteratedDeriv_three_lemniscateExampleFun_zero`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_lemniscateExampleFun_zero_iff`,
    `Papers.arxiv_2102_07842.isModulusDescentArg_lemniscateExampleFun_zero_iff`,
    `Papers.arxiv_2102_07842.modulusAscentCone_lemniscateExampleFun_zero`.

## Source correspondence

- `GeoMod-2021Mar.tex` (`arXiv:2102.07842`):
  - Introduction, `` (lines 54–63):
    `Papers.arxiv_2102_07842.geometric_modulus_principle_polynomial`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_polynomial`,
    `Papers.arxiv_2102_07842.modulusAscentCone_union_modulusDescentCone_polynomial`.
  - Introduction, `` (lines 65–82):
    `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_polynomial_zero`.
  - Section 1, `` (lines 89–98):
    `Papers.arxiv_2102_07842.iteratedDeriv_radialModulusSq_zero`.
  - Section 1, `` (lines 100–105):
    `Papers.arxiv_2102_07842.extended_geometric_modulus_principle`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_of_inAscentSector`,
    `Papers.arxiv_2102_07842.isModulusDescentArg_of_inDescentSector`,
    `Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`,
    `Papers.arxiv_2102_07842.not_isModulusAscentArg_or_descentArg_exp_I_mul_zero`,
    `Papers.arxiv_2102_07842.not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic`.
  - Section 1, Example (lines 106–117): `Papers.arxiv_2102_07842.lemniscateExampleOmega`,
    `Papers.arxiv_2102_07842.lemniscateExampleFun`,
    `Papers.arxiv_2102_07842.modulusAscentCone_lemniscateExampleFun_zero`.

## Formalization Notes

In `GeoMod-2021Mar.tex` (`arXiv:2102.07842`), ``
(lines 100–105) states that in `` the hypothesis that `p` is a nonconstant polynomial
may be relaxed to `p` being nonconstant and holomorphic near `z₀`. The final sentence of
`` asserts that a boundary angle between two adjacent sectors is either an argument
of ascent or an argument of descent. While this boundary dichotomy holds for every nonconstant
polynomial (`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_polynomial`), for a
general nonconstant holomorphic function the real-analytic squared modulus
`F_θ(t) = ‖p(z₀ + t e^{i θ})‖²` can be constant along a boundary ray even when `p` itself is not
locally constant: for the nonconstant entire function `p(z) = e^{i z}` at `z₀ = 0`
(`p(0) = 1 ≠ 0`, `k = 1`, `α = π / 2`), the boundary angle `θ = 0` satisfies
`‖p(t e^{i · 0})‖ = ‖e^{i t}‖ = 1 = ‖p(0)‖` for all `t ∈ ℝ`, so `θ = 0` is neither an argument of
ascent nor an argument of descent and `C_a(p, 0) ∪ C_d(p, 0) ≠ [0, 2π)`
(`Papers.arxiv_2102_07842.not_isModulusAscentArg_or_descentArg_exp_I_mul_zero`,
`Papers.arxiv_2102_07842.not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic`). All
other assertions of `` — the zero case `p(z₀) = 0`, the `2k` alternating open
ascent and descent sectors of angular width `π / k`, and the nonemptiness of the ascent cone used in
Section 3 — hold unconditionally (`Papers.arxiv_2102_07842.extended_geometric_modulus_principle`,
`Papers.arxiv_2102_07842.nonempty_modulusAscentCone_of_not_eventuallyConst`), and along an
arbitrary ray `F_θ` satisfies the sharp trichotomy
`Papers.arxiv_2102_07842.isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07842

open Complex

/-! ### 1. Holomorphic germs, radial analyticity, and real higher-derivative sign tests -/

private lemma analyticAt_iteratedDeriv {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {f : 𝕜 → F} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) :
    ∀ n : ℕ, AnalyticAt 𝕜 (iteratedDeriv n f) x
  | 0 => by simpa only [iteratedDeriv_zero] using hf
  | n + 1 => by
    rw [iteratedDeriv_succ]
    exact (analyticAt_iteratedDeriv hf n).deriv

private lemma eventuallyEq_iff_forall_iteratedDeriv_eq_zero {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {x₀ : 𝕜} (hf : AnalyticAt 𝕜 f x₀) :
    (f =ᶠ[nhds x₀] fun _ ↦ f x₀) ↔ ∀ ℓ ≥ 1, iteratedDeriv ℓ f x₀ = 0 := by
  let g : 𝕜 → 𝕜 := fun x ↦ -f x₀ + f x
  have hg : AnalyticAt 𝕜 g x₀ := analyticAt_const.add hf
  have hfeq : (f =ᶠ[nhds x₀] fun _ ↦ f x₀) ↔ ∀ᶠ x in nhds x₀, g x = 0 :=
    Filter.eventually_congr <| Filter.Eventually.of_forall fun x ↦ by
      dsimp only [g]
      exact ⟨fun h ↦ by rw [h, neg_add_cancel], fun h ↦ eq_of_sub_eq_zero (by rwa [sub_eq_neg_add])⟩
  rw [hfeq, ← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge]
  simp_rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg]
  constructor
  · intro h ℓ hℓ
    have h0 : iteratedDeriv ℓ g x₀ = 0 := h (ℓ + 1) ℓ (Nat.lt_succ_self ℓ)
    rwa [iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega)) (-f x₀)] at h0
  · intro h n i _
    rcases i with _ | i
    · simp [g]
    · rw [iteratedDeriv_const_add (Nat.succ_pos i) (-f x₀)]
      exact h (i + 1) (Nat.succ_le_succ (Nat.zero_le i))

private lemma radialModulusSq_eq_re_conj_mul (p : ℂ → ℂ) (z₀ : ℂ) (θ t : ℝ) :
    radialModulusSq p z₀ θ t =
      (starRingEnd ℂ (p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))) *
        p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))).re := by
  rw [radialModulusSq_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma analyticAt_ray {p : ℂ → ℂ} {z₀ : ℂ} {θ t₀ : ℝ}
    (hp_holo : ∀ᶠ z in nhds (z₀ + ↑t₀ * Complex.exp (↑θ * Complex.I)), DifferentiableAt ℂ p z) :
    AnalyticAt ℝ (fun t : ℝ ↦ p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))) t₀ := by
  let γ : ℝ → ℂ := fun t ↦ z₀ + Complex.ofRealCLM t * Complex.exp (↑θ * Complex.I)
  have hp_an : AnalyticAt ℂ p (γ t₀) :=
    analyticAt_iff_eventually_differentiableAt.mpr hp_holo
  have hp_real : AnalyticAt ℝ p (γ t₀) := hp_an.restrictScalars
  have hγ : AnalyticAt ℝ γ t₀ :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt t₀).mul analyticAt_const)
  exact hp_real.comp hγ

/-- If `p : ℂ → ℂ` is complex-differentiable in a neighborhood of `z₀ + t₀ e^{i θ}`, then the
radial squared modulus `radialModulusSq p z₀ θ` is real-analytic at `t₀`. -/
theorem analyticAt_radialModulusSq_of_eventually_differentiableAt {p : ℂ → ℂ} {z₀ : ℂ}
    {θ t₀ : ℝ}
    (hp_holo : ∀ᶠ z in nhds (z₀ + ↑t₀ * Complex.exp (↑θ * Complex.I)), DifferentiableAt ℂ p z) :
    AnalyticAt ℝ (radialModulusSq p z₀ θ) t₀ := by
  let g : ℝ → ℂ := fun t ↦ p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))
  have hg : AnalyticAt ℝ g t₀ := analyticAt_ray hp_holo
  have hconj : AnalyticAt ℝ (fun t : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g t)) t₀ :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt (g t₀)).comp hg
  let G : ℝ → ℂ := fun t ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g t) * g t
  have hprod : AnalyticAt ℝ G t₀ := hconj.mul hg
  have hre : AnalyticAt ℝ (fun t : ℝ ↦ Complex.reCLM (G t)) t₀ :=
    (Complex.reCLM.analyticAt (G t₀)).comp hprod
  have heq : radialModulusSq p z₀ θ = fun t : ℝ ↦ Complex.reCLM (G t) :=
    funext (radialModulusSq_eq_re_conj_mul p z₀ θ)
  rwa [heq]

/-- If `p : ℂ → ℂ` is complex-differentiable in a neighborhood of `z₀`, then the radial squared
modulus `radialModulusSq p z₀ θ` is real-analytic at `0`. -/
theorem analyticAt_radialModulusSq {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z) :
    AnalyticAt ℝ (radialModulusSq p z₀ θ) 0 := by
  apply analyticAt_radialModulusSq_of_eventually_differentiableAt
  simpa using hp_holo

/-- A function `p : ℂ → ℂ` that is holomorphic near `z₀` has at least one nonvanishing derivative
of order `≥ 1` at `z₀` if and only if `p` is not locally constant at `z₀`. -/
theorem exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst {p : ℂ → ℂ} {z₀ : ℂ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z) :
    (∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0) ↔ ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀) := by
  have hp_an : AnalyticAt ℂ p z₀ := analyticAt_iff_eventually_differentiableAt.mpr hp_holo
  rw [eventuallyEq_iff_forall_iteratedDeriv_eq_zero hp_an]
  push Not
  rfl

/-- Real higher-derivative sign test at `0` (strict local increase on `(0, tStar)`): if `H : ℝ → ℝ`
is `C^m` at `0` (`m ≥ 1`), all derivatives of orders `1 ≤ ℓ < m` at `0` vanish, and
`0 < iteratedDeriv m H 0`, then `H 0 < H t` for all sufficiently small `t > 0`. -/
theorem exists_Ioo_lt_of_iteratedDeriv_pos {H : ℝ → ℝ} {m : ℕ}
    (hH : ContDiffAt ℝ m H 0) (hm : 1 ≤ m)
    (hzero : ∀ ℓ, 1 ≤ ℓ → ℓ < m → iteratedDeriv ℓ H 0 = 0)
    (hpos : 0 < iteratedDeriv m H 0) :
    ∃ tStar > 0, ∀ t ∈ Set.Ioo 0 tStar, H 0 < H t := by
  induction m, hm using Nat.le_induction generalizing H with
  | base =>
    rw [iteratedDeriv_one] at hpos
    have hderiv_cont : ContinuousAt (deriv H) 0 :=
      (hH.derivWithin (m := 0) (by norm_num)).continuousAt
    have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < deriv H t := hderiv_cont.eventually (lt_mem_nhds hpos)
    have hev_cd : ∀ᶠ t in nhds (0 : ℝ), ContDiffAt ℝ (1 : ℕ) H t := hH.eventually (by simp)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_cd)
    refine ⟨r / 2, half_pos hr_pos, ?_⟩
    have hmono : StrictMonoOn H (Set.Icc 0 (r / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (r / 2)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hdist : dist t 0 < r := by
          rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2]
        exact (hr hdist).2.continuousAt.continuousWithinAt
      · rw [interior_Icc] at ht
        have hdist : dist t 0 < r := by
          rw [Real.dist_0_eq_abs, abs_of_pos ht.1]; linarith [ht.2]
        exact (hr hdist).1
    intro t ht
    exact hmono ⟨le_rfl, (half_pos hr_pos).le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  | succ k hk ih =>
    have hd_cd : ContDiffAt ℝ k (deriv H) 0 := hH.derivWithin (by norm_cast)
    have hd_zero : ∀ ℓ, 1 ≤ ℓ → ℓ < k → iteratedDeriv ℓ (deriv H) 0 = 0 := by
      intro ℓ h1 hlt
      rw [← iteratedDeriv_succ']
      exact hzero (ℓ + 1) (by omega) (by omega)
    have hd_pos : 0 < iteratedDeriv k (deriv H) 0 := by
      rwa [← iteratedDeriv_succ']
    obtain ⟨t₁, ht₁_pos, ht₁⟩ := ih hd_cd hd_zero hd_pos
    have hd0 : deriv H 0 = 0 := by
      rw [← iteratedDeriv_one]
      exact hzero 1 le_rfl (by omega)
    have hev_cd : ∀ᶠ t in nhds (0 : ℝ), ContDiffAt ℝ (k + 1 : ℕ) H t := hH.eventually (by simp)
    obtain ⟨t₂, ht₂_pos, ht₂⟩ := Metric.eventually_nhds_iff.mp hev_cd
    let δ : ℝ := min t₁ t₂ / 2
    have hδ_pos : 0 < δ := half_pos (lt_min ht₁_pos ht₂_pos)
    refine ⟨δ, hδ_pos, ?_⟩
    have hmono : StrictMonoOn H (Set.Icc 0 δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hdist : dist t 0 < t₂ := by
          rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
          have hht2 : t ≤ min t₁ t₂ / 2 := ht.2
          linarith [min_le_right t₁ t₂]
        exact (ht₂ hdist).continuousAt.continuousWithinAt
      · rw [interior_Icc] at ht
        have hht2 : t < min t₁ t₂ / 2 := ht.2
        have hlt₁ : t < t₁ := by linarith [min_le_left t₁ t₂]
        have hgt := ht₁ t ⟨ht.1, hlt₁⟩
        rwa [hd0] at hgt
    intro t ht
    exact hmono ⟨le_rfl, hδ_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1

/-- Real higher-derivative sign test at `0` (strict local decrease on `(0, tStar)`): if `H : ℝ → ℝ`
is `C^m` at `0` (`m ≥ 1`), all derivatives of orders `1 ≤ ℓ < m` at `0` vanish, and
`iteratedDeriv m H 0 < 0`, then `H t < H 0` for all sufficiently small `t > 0`. -/
theorem exists_Ioo_gt_of_iteratedDeriv_neg {H : ℝ → ℝ} {m : ℕ}
    (hH : ContDiffAt ℝ m H 0) (hm : 1 ≤ m)
    (hzero : ∀ ℓ, 1 ≤ ℓ → ℓ < m → iteratedDeriv ℓ H 0 = 0)
    (hneg : iteratedDeriv m H 0 < 0) :
    ∃ tStar > 0, ∀ t ∈ Set.Ioo 0 tStar, H t < H 0 := by
  have hpos : 0 < iteratedDeriv m (-H) 0 := by
    rw [iteratedDeriv_neg, neg_pos]
    exact hneg
  have hzero' : ∀ ℓ, 1 ≤ ℓ → ℓ < m → iteratedDeriv ℓ (-H) 0 = 0 := by
    intro ℓ h1 hlt
    rw [iteratedDeriv_neg, hzero ℓ h1 hlt, neg_zero]
  obtain ⟨tStar, htStar, h⟩ := exists_Ioo_lt_of_iteratedDeriv_pos hH.neg hm hzero' hpos
  exact ⟨tStar, htStar, fun t ht ↦ neg_lt_neg_iff.mp (h t ht)⟩

/-! ### 2. Radial modulus derivative formulas for holomorphic functions -/

private lemma iteratedDeriv_comp_continuousLinearMap_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) {h : ℝ → ℂ} (hh : AnalyticAt ℝ h 0) (n : ℕ) :
    iteratedDeriv n (fun t ↦ L (h t)) 0 = L (iteratedDeriv n h 0) := by
  suffices ∀ᶠ t in nhds (0 : ℝ), iteratedDeriv n (fun s ↦ L (h s)) t = L (iteratedDeriv n h t) from
    this.self_of_nhds
  have hev_an : ∀ᶠ t in nhds (0 : ℝ), AnalyticAt ℝ h t := hh.eventually_analyticAt
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun _ ↦ by simp only [iteratedDeriv_zero]
  | succ n ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih, hev_an] with t ht han
    have hcongr : iteratedDeriv (n + 1) (fun s ↦ L (h s)) t =
        deriv (fun s ↦ L (iteratedDeriv n h s)) t := by
      rw [iteratedDeriv_succ]
      exact Filter.EventuallyEq.deriv_eq ht
    rw [hcongr, iteratedDeriv_succ]
    have han_n : AnalyticAt ℝ (iteratedDeriv n h) t := analyticAt_iteratedDeriv han n
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n h) t := han_n.differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv

private lemma iteratedDeriv_ray_zero {p : ℂ → ℂ} {z₀ w : ℂ} (hp : AnalyticAt ℂ p z₀) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ p (z₀ + ↑t * w)) 0 = w ^ n * iteratedDeriv n p z₀ := by
  suffices ∀ᶠ t in nhds (0 : ℝ),
      iteratedDeriv n (fun u : ℝ ↦ p (z₀ + ↑u * w)) t =
        w ^ n * iteratedDeriv n p (z₀ + ↑t * w) by
    simpa using this.self_of_nhds
  have hcont : Continuous (fun t : ℝ ↦ z₀ + ↑t * w) := by fun_prop
  have htend : Filter.Tendsto (fun t : ℝ ↦ z₀ + ↑t * w) (nhds 0) (nhds z₀) := by
    simpa using hcont.tendsto 0
  have hev_an : ∀ᶠ t in nhds (0 : ℝ), AnalyticAt ℂ p (z₀ + ↑t * w) :=
    htend.eventually hp.eventually_analyticAt
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun _ ↦ by simp
  | succ n ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih, hev_an] with t ht han
    have hcongr : iteratedDeriv (n + 1) (fun u : ℝ ↦ p (z₀ + ↑u * w)) t =
        deriv (fun u : ℝ ↦ w ^ n * iteratedDeriv n p (z₀ + ↑u * w)) t := by
      rw [iteratedDeriv_succ]
      exact Filter.EventuallyEq.deriv_eq ht
    rw [hcongr, iteratedDeriv_succ]
    have hray : HasDerivAt (fun s : ℝ ↦ z₀ + ↑s * w) w t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℝ) t := (hasDerivAt_id t).ofReal_comp
      simpa using (h1.mul_const w).const_add z₀
    have hp_n : HasDerivAt (iteratedDeriv n p) (deriv (iteratedDeriv n p) (z₀ + ↑t * w))
        (z₀ + ↑t * w) :=
      (analyticAt_iteratedDeriv han n).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedDeriv n p (z₀ + ↑s * w))
        (w * deriv (iteratedDeriv n p) (z₀ + ↑t * w)) t := by
      simpa only [Function.comp_def, smul_eq_mul] using HasDerivAt.scomp t hp_n hray
    have hmul := (hcomp.const_mul (w ^ n)).deriv
    rw [hmul, ← mul_assoc, ← pow_succ]

private lemma iteratedDeriv_radialModulusSq_eq_re_sum {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z) (n : ℕ) :
    iteratedDeriv n (radialModulusSq p z₀ θ) 0 =
      (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) *
          starRingEnd ℂ (Complex.exp (↑θ * Complex.I) ^ i * iteratedDeriv i p z₀) *
          (Complex.exp (↑θ * Complex.I) ^ (n - i) * iteratedDeriv (n - i) p z₀)).re := by
  let w : ℂ := Complex.exp (↑θ * Complex.I)
  let g : ℝ → ℂ := fun t ↦ p (z₀ + ↑t * w)
  have hp_an : AnalyticAt ℂ p z₀ := analyticAt_iff_eventually_differentiableAt.mpr hp_holo
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_ray (by simpa using hp_holo)
  have hconj_an : AnalyticAt ℝ (fun t ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (g t)) 0 :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt (g 0)).comp hg_an
  have hconj_an' : AnalyticAt ℝ (fun t ↦ starRingEnd ℂ (g t)) 0 := hconj_an
  have hprod_an : AnalyticAt ℝ (fun t ↦ starRingEnd ℂ (g t) * g t) 0 := hconj_an'.mul hg_an
  have heq : radialModulusSq p z₀ θ = fun t ↦ Complex.reCLM (starRingEnd ℂ (g t) * g t) :=
    funext (radialModulusSq_eq_re_conj_mul p z₀ θ)
  rw [heq, iteratedDeriv_comp_continuousLinearMap_zero Complex.reCLM hprod_an n]
  change (iteratedDeriv n (fun t ↦ starRingEnd ℂ (g t) * g t) 0).re = _
  rw [iteratedDeriv_fun_mul hconj_an'.contDiffAt hg_an.contDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconj_i : iteratedDeriv i (fun t ↦ starRingEnd ℂ (g t)) 0 =
      starRingEnd ℂ (iteratedDeriv i g 0) :=
    iteratedDeriv_comp_continuousLinearMap_zero (Complex.conjCLE : ℂ →L[ℝ] ℂ) hg_an i
  rw [hconj_i, iteratedDeriv_ray_zero hp_an i, iteratedDeriv_ray_zero hp_an (n - i)]

/-- For `p : ℂ → ℂ` holomorphic near `z₀`, every positive-order derivative of
`radialModulusSq p z₀ θ` at `0` of order strictly below `firstNonzeroDerivOrder p z₀` vanishes. -/
theorem iteratedDeriv_radialModulusSq_eq_zero_of_lt {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ} {ℓ : ℕ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hℓ : 1 ≤ ℓ) (hlt : ℓ < firstNonzeroDerivOrder p z₀) :
    iteratedDeriv ℓ (radialModulusSq p z₀ θ) 0 = 0 := by
  rw [iteratedDeriv_radialModulusSq_eq_re_sum hp_holo ℓ]
  suffices ∑ i ∈ Finset.range (ℓ + 1),
      (ℓ.choose i : ℂ) *
        starRingEnd ℂ (Complex.exp (↑θ * Complex.I) ^ i * iteratedDeriv i p z₀) *
        (Complex.exp (↑θ * Complex.I) ^ (ℓ - i) * iteratedDeriv (ℓ - i) p z₀) = 0 by
    rw [this, Complex.zero_re]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rcases eq_or_ne i 0 with rfl | hi_ne
  · rw [Nat.sub_zero, iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder hℓ hlt]
    simp
  · rw [iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder (by omega) (by omega)]
    simp

/-- For a non-locally-constant function `p : ℂ → ℂ` holomorphic near `z₀`, the derivative of
`radialModulusSq p z₀ θ` at `0` of order `k = firstNonzeroDerivOrder p z₀` equals
`2 * Re(\overline{p(z₀)} p^{(k)}(z₀) e^{i k θ})`. -/
theorem iteratedDeriv_radialModulusSq_zero_eq_two_mul_re {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) :
    iteratedDeriv (firstNonzeroDerivOrder p z₀) (radialModulusSq p z₀ θ) 0 =
      2 * (starRingEnd ℂ (p z₀) *
        iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀ *
        Complex.exp (↑(firstNonzeroDerivOrder p z₀) * ↑θ * Complex.I)).re := by
  set k := firstNonzeroDerivOrder p z₀
  have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
    (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
  have hk : 1 ≤ k := one_le_firstNonzeroDerivOrder hex
  rw [iteratedDeriv_radialModulusSq_eq_re_sum hp_holo k]
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) *
        starRingEnd ℂ (Complex.exp (↑θ * Complex.I) ^ i * iteratedDeriv i p z₀) *
        (Complex.exp (↑θ * Complex.I) ^ (k - i) * iteratedDeriv (k - i) p z₀) =
      starRingEnd ℂ (p z₀) * iteratedDeriv k p z₀ * Complex.exp (↑k * ↑θ * Complex.I) +
        starRingEnd ℂ
          (starRingEnd ℂ (p z₀) * iteratedDeriv k p z₀ * Complex.exp (↑k * ↑θ * Complex.I)) := by
    rw [Finset.sum_range_succ]
    have hhead : ∑ i ∈ Finset.range k,
        (k.choose i : ℂ) *
          starRingEnd ℂ (Complex.exp (↑θ * Complex.I) ^ i * iteratedDeriv i p z₀) *
          (Complex.exp (↑θ * Complex.I) ^ (k - i) * iteratedDeriv (k - i) p z₀) =
        starRingEnd ℂ (p z₀) * iteratedDeriv k p z₀ * Complex.exp (↑k * ↑θ * Complex.I) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hm, Finset.sum_range_succ']
      have hmid : ∑ j ∈ Finset.range m,
          ((m + 1).choose (j + 1) : ℂ) *
            starRingEnd ℂ (Complex.exp (↑θ * Complex.I) ^ (j + 1) * iteratedDeriv (j + 1) p z₀) *
            (Complex.exp (↑θ * Complex.I) ^ (m + 1 - (j + 1)) *
              iteratedDeriv (m + 1 - (j + 1)) p z₀) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hz : iteratedDeriv (j + 1) p z₀ = 0 :=
          iteratedDeriv_eq_zero_of_lt_firstNonzeroDerivOrder (Nat.succ_pos j) (by omega)
        simp [hz]
      rw [hmid, zero_add, ← hm]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, iteratedDeriv_zero,
        Nat.sub_zero, ← Complex.exp_nat_mul, ← mul_assoc (k : ℂ)]
      ring
    rw [hhead]
    congr 1
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, iteratedDeriv_zero,
      ← Complex.exp_nat_mul, ← mul_assoc (k : ℂ), map_mul, starRingEnd_self_apply]
    ring
  rw [hsum, Complex.add_re, Complex.conj_re]
  ring

/-- For a non-locally-constant function `p : ℂ → ℂ` holomorphic near `z₀`, if
`r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` where `k = firstNonzeroDerivOrder p z₀`, then the `k`-th
derivative of `radialModulusSq p z₀ θ` at `0` equals `2 r cos(α + k θ)`. -/
theorem iteratedDeriv_radialModulusSq_zero {p : ℂ → ℂ} {z₀ : ℂ} {θ r α : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀))
    (hpolar : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
      starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀) :
    iteratedDeriv (firstNonzeroDerivOrder p z₀) (radialModulusSq p z₀ θ) 0 =
      2 * r * Real.cos (α + (firstNonzeroDerivOrder p z₀ : ℝ) * θ) := by
  rw [iteratedDeriv_radialModulusSq_zero_eq_two_mul_re hp_holo hp_nc, ← hpolar]
  have hexp : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) *
      Complex.exp (↑(firstNonzeroDerivOrder p z₀) * ↑θ * Complex.I) =
      (r : ℂ) * Complex.exp (↑(α + (firstNonzeroDerivOrder p z₀ : ℝ) * θ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  ring

/-! ### 3. Radial modulus derivative formula for polynomials -/

/-- A polynomial `p : Polynomial R` over a semiring `R` has positive `natDegree` if and only if it
is not equal to any constant polynomial `Polynomial.C c`. -/
theorem polynomial_natDegree_pos_iff_forall_ne_C {R : Type*} [Semiring R]
    {p : Polynomial R} :
    0 < p.natDegree ↔ ∀ c : R, p ≠ Polynomial.C c := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Polynomial.natDegree_eq_zero]
  push Not
  exact forall_congr' fun _ ↦ ne_comm

/-- The evaluation map `fun z ↦ p.eval z` of a complex polynomial `p : Polynomial ℂ` is not locally
constant at `z₀` if and only if `0 < p.natDegree`. -/
theorem not_eventuallyConst_eval_iff_natDegree_pos {p : Polynomial ℂ} {z₀ : ℂ} :
    ¬ ((fun z ↦ p.eval z) =ᶠ[nhds z₀] fun _ ↦ p.eval z₀) ↔ 0 < p.natDegree := by
  constructor
  · intro hnc
    by_contra hdeg
    push Not at hdeg
    rw [Nat.le_zero] at hdeg
    let c : ℂ := p.coeff 0
    have hpC : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    apply hnc
    exact Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hpC, Polynomial.eval_C, Polynomial.eval_C]
  · intro hp hev
    have han_p : AnalyticOnNhd ℂ (fun z ↦ p.eval z) Set.univ :=
      analyticOnNhd_univ_iff_differentiable.mpr p.differentiable
    have han_c : AnalyticOnNhd ℂ (fun _ : ℂ ↦ p.eval z₀) Set.univ := fun _ _ ↦ analyticAt_const
    have heq := han_p.eqOn_of_preconnected_of_eventuallyEq han_c isPreconnected_univ
      (Set.mem_univ z₀) hev
    have hpC : p = Polynomial.C (p.eval z₀) :=
      Polynomial.funext fun z ↦ by simpa using heq (Set.mem_univ z)
    exact polynomial_natDegree_pos_iff_forall_ne_C.mp hp (p.eval z₀) hpC

/-- If `p : Polynomial ℂ` has positive `natDegree`, then `fun z ↦ p.eval z` is not locally constant
at any point `z₀ : ℂ`. -/
theorem not_eventuallyConst_eval_of_natDegree_pos {p : Polynomial ℂ} {z₀ : ℂ}
    (hp : 0 < p.natDegree) :
    ¬ ((fun z ↦ p.eval z) =ᶠ[nhds z₀] fun _ ↦ p.eval z₀) :=
  not_eventuallyConst_eval_iff_natDegree_pos.mpr hp

/-- For a complex polynomial `p : Polynomial ℂ` of positive degree, if
`r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` where `k` is the order of the first nonvanishing
positive-order derivative of `p` at `z₀`, then the `k`-th derivative of
`radialModulusSq (fun z ↦ p.eval z) z₀ θ` at `0` equals `2 r cos(α + k θ)`. -/
theorem iteratedDeriv_radialModulusSq_polynomial_zero {p : Polynomial ℂ} {z₀ : ℂ} {θ r α : ℝ}
    (hp : 0 < p.natDegree)
    (hpolar : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
      starRingEnd ℂ (p.eval z₀) *
        iteratedDeriv (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀) (fun z ↦ p.eval z) z₀) :
    iteratedDeriv (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀)
      (radialModulusSq (fun z ↦ p.eval z) z₀ θ) 0 =
      2 * r * Real.cos (α + (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀ : ℝ) * θ) :=
  iteratedDeriv_radialModulusSq_zero
    (Filter.Eventually.of_forall fun z ↦ p.differentiable z)
    (not_eventuallyConst_eval_of_natDegree_pos hp) hpolar

/-! ### 4. Extended Geometric Modulus Principle and sharp boundary analysis -/

/-- At a zero `p z₀ = 0` of a non-locally-constant function `p : ℂ → ℂ` holomorphic near `z₀`,
every real angle `θ` is an argument of modulus ascent. -/
theorem isModulusAscentArg_of_eq_zero {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ = 0) :
    IsModulusAscentArg p z₀ θ := by
  have hp_an : AnalyticAt ℂ p z₀ := analyticAt_iff_eventually_differentiableAt.mpr hp_holo
  rcases hp_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    apply hp_nc
    exact hzero.mono fun z hz ↦ by rw [hz, hp₀]
  · rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨tStar, htStar, hball⟩ := Metric.eventually_nhds_iff.mp hne
    rw [isModulusAscentArg_iff]
    refine ⟨tStar, htStar, fun t ht ↦ ?_⟩
    rw [hp₀, norm_zero, norm_pos_iff]
    have hdist : dist (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) z₀ < tStar := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ht.2
    have hne_z₀ : z₀ + ↑t * Complex.exp (↑θ * Complex.I) ≠ z₀ := by
      intro heq
      have hmul : (t : ℂ) * Complex.exp (↑θ * Complex.I) = 0 := by
        calc
          (t : ℂ) * Complex.exp (↑θ * Complex.I) =
              (z₀ + ↑t * Complex.exp (↑θ * Complex.I)) - z₀ := by ring
          _ = z₀ - z₀ := by rw [heq]
          _ = 0 := sub_self z₀
      rcases mul_eq_zero.mp hmul with ht0 | hexp0
      · exact ht.1.ne' (Complex.ofReal_eq_zero.mp ht0)
      · exact Complex.exp_ne_zero _ hexp0
    exact hball hdist hne_z₀

/-- At a zero `p z₀ = 0` of a non-locally-constant function `p : ℂ → ℂ` holomorphic near `z₀`,
the cone of modulus ascent equals `[0, 2π)`. -/
theorem modulusAscentCone_eq_Ico_of_eq_zero {p : ℂ → ℂ} {z₀ : ℂ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ = 0) :
    modulusAscentCone p z₀ = Set.Ico 0 (2 * Real.pi) := by
  ext θ
  simp [isModulusAscentArg_of_eq_zero hp_holo hp_nc hp₀]

/-- At any zero `p z₀ = 0` of `p : ℂ → ℂ`, the cone of modulus descent is empty. -/
theorem modulusDescentCone_eq_empty_of_eq_zero {p : ℂ → ℂ} {z₀ : ℂ} (hp₀ : p z₀ = 0) :
    modulusDescentCone p z₀ = ∅ := by
  ext θ
  simp only [mem_modulusDescentCone_iff, isModulusDescentArg_iff, hp₀, norm_zero,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨tStar, htStar, h⟩
  exact absurd (h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩) (not_lt_of_ge (norm_nonneg _))

private lemma radius_pos_of_polar {p : ℂ → ℂ} {z₀ : ℂ} {r α : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ ≠ 0) (hr : 0 ≤ r)
    (hpolar : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
      starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀) :
    0 < r := by
  have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
    (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
  have hconj_ne : starRingEnd ℂ (p z₀) ≠ 0 := by simpa using star_ne_zero.mpr hp₀
  have hrhs_ne : starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀ ≠ 0 :=
    mul_ne_zero hconj_ne (iteratedDeriv_firstNonzeroDerivOrder_ne_zero hex)
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hrhs_ne
    rw [← hpolar, hr0, Complex.ofReal_zero, zero_mul]
  exact lt_of_le_of_ne hr hr_ne.symm

/-- At a point where `p z₀ ≠ 0` for a non-locally-constant function `p : ℂ → ℂ` holomorphic near
`z₀`, every angle `θ` in an open ascent sector for phase `α` and order
`k = firstNonzeroDerivOrder p z₀` (where `r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` with `0 ≤ r`)
is an argument of modulus ascent. -/
theorem isModulusAscentArg_of_inAscentSector {p : ℂ → ℂ} {z₀ : ℂ} {θ r α : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ ≠ 0) (hr : 0 ≤ r)
    (hpolar : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
      starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀)
    (hsec : InAscentSector α (firstNonzeroDerivOrder p z₀) θ) :
    IsModulusAscentArg p z₀ θ := by
  set k := firstNonzeroDerivOrder p z₀
  have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
    (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
  have hk : 1 ≤ k := one_le_firstNonzeroDerivOrder hex
  have hr_pos : 0 < r := radius_pos_of_polar hp_holo hp_nc hp₀ hr hpolar
  have hcos_pos : 0 < Real.cos (α + (k : ℝ) * θ) := (inAscentSector_iff_cos_pos hk).mp hsec
  have hF_cd : ContDiffAt ℝ k (radialModulusSq p z₀ θ) 0 :=
    (analyticAt_radialModulusSq hp_holo).contDiffAt
  have hF_pos : 0 < iteratedDeriv k (radialModulusSq p z₀ θ) 0 := by
    rw [iteratedDeriv_radialModulusSq_zero hp_holo hp_nc hpolar]
    positivity
  rw [isModulusAscentArg_iff_radialModulusSq]
  exact exists_Ioo_lt_of_iteratedDeriv_pos hF_cd hk
    (fun ℓ h1 hlt ↦ iteratedDeriv_radialModulusSq_eq_zero_of_lt hp_holo h1 hlt) hF_pos

/-- At a point where `p z₀ ≠ 0` for a non-locally-constant function `p : ℂ → ℂ` holomorphic near
`z₀`, every angle `θ` in an open descent sector for phase `α` and order
`k = firstNonzeroDerivOrder p z₀` (where `r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` with `0 ≤ r`)
is an argument of modulus descent. -/
theorem isModulusDescentArg_of_inDescentSector {p : ℂ → ℂ} {z₀ : ℂ} {θ r α : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ ≠ 0) (hr : 0 ≤ r)
    (hpolar : (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
      starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀)
    (hsec : InDescentSector α (firstNonzeroDerivOrder p z₀) θ) :
    IsModulusDescentArg p z₀ θ := by
  set k := firstNonzeroDerivOrder p z₀
  have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
    (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
  have hk : 1 ≤ k := one_le_firstNonzeroDerivOrder hex
  have hr_pos : 0 < r := radius_pos_of_polar hp_holo hp_nc hp₀ hr hpolar
  have hcos_neg : Real.cos (α + (k : ℝ) * θ) < 0 := (inDescentSector_iff_cos_neg hk).mp hsec
  have hF_cd : ContDiffAt ℝ k (radialModulusSq p z₀ θ) 0 :=
    (analyticAt_radialModulusSq hp_holo).contDiffAt
  have hF_neg : iteratedDeriv k (radialModulusSq p z₀ θ) 0 < 0 := by
    rw [iteratedDeriv_radialModulusSq_zero hp_holo hp_nc hpolar]
    exact mul_neg_of_pos_of_neg (by positivity) hcos_neg
  rw [isModulusDescentArg_iff_radialModulusSq]
  exact exists_Ioo_gt_of_iteratedDeriv_neg hF_cd hk
    (fun ℓ h1 hlt ↦ iteratedDeriv_radialModulusSq_eq_zero_of_lt hp_holo h1 hlt) hF_neg

/-- For `p : ℂ → ℂ` holomorphic near `z₀`, an angle `θ` is an argument of modulus ascent or an
argument of modulus descent if and only if `radialModulusSq p z₀ θ` is not locally constant at
`0`. -/
theorem isModulusAscentArg_or_isModulusDescentArg_iff_not_eventuallyEq_radialModulusSq
    {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z) :
    IsModulusAscentArg p z₀ θ ∨ IsModulusDescentArg p z₀ θ ↔
      ¬ (radialModulusSq p z₀ θ =ᶠ[nhds 0] fun _ ↦ radialModulusSq p z₀ θ 0) := by
  let H := radialModulusSq p z₀ θ
  have hH_an : AnalyticAt ℝ H 0 := analyticAt_radialModulusSq hp_holo
  constructor
  · intro hor hev
    obtain ⟨δ, hδ, hconst⟩ := Metric.eventually_nhds_iff.mp hev
    rcases hor with ha | hd
    · obtain ⟨tStar, htStar, hlt⟩ := isModulusAscentArg_iff_radialModulusSq.mp ha
      let t := min tStar δ / 2
      have ht_pos : 0 < t := half_pos (lt_min htStar hδ)
      have h1 : H 0 < H t := hlt t ⟨ht_pos, by dsimp only [t]; linarith [min_le_left tStar δ]⟩
      have h2 : H t = H 0 := hconst (by
        rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
        dsimp only [t]; linarith [min_le_right tStar δ])
      exact lt_irrefl _ (h2 ▸ h1)
    · obtain ⟨tStar, htStar, hgt⟩ := isModulusDescentArg_iff_radialModulusSq.mp hd
      let t := min tStar δ / 2
      have ht_pos : 0 < t := half_pos (lt_min htStar hδ)
      have h1 : H t < H 0 := hgt t ⟨ht_pos, by dsimp only [t]; linarith [min_le_left tStar δ]⟩
      have h2 : H t = H 0 := hconst (by
        rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
        dsimp only [t]; linarith [min_le_right tStar δ])
      exact lt_irrefl _ (h2 ▸ h1)
  · intro hnc
    have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ H 0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnc ((eventuallyEq_iff_forall_iteratedDeriv_eq_zero hH_an).mpr hall)
    let m : ℕ := sInf {ℓ : ℕ | 1 ≤ ℓ ∧ iteratedDeriv ℓ H 0 ≠ 0}
    obtain ⟨ℓ₀, hℓ₀1, hℓ₀ne⟩ := hex
    have hm_mem : 1 ≤ m ∧ iteratedDeriv m H 0 ≠ 0 :=
      Nat.sInf_mem (s := {ℓ : ℕ | 1 ≤ ℓ ∧ iteratedDeriv ℓ H 0 ≠ 0}) ⟨ℓ₀, hℓ₀1, hℓ₀ne⟩
    have hm_low : ∀ ℓ, 1 ≤ ℓ → ℓ < m → iteratedDeriv ℓ H 0 = 0 := by
      intro ℓ h1 hlt
      by_contra hne
      exact Nat.notMem_of_lt_sInf hlt ⟨h1, hne⟩
    rcases lt_or_gt_of_ne hm_mem.2 with hneg | hpos
    · exact Or.inr (isModulusDescentArg_iff_radialModulusSq.mpr
        (exists_Ioo_gt_of_iteratedDeriv_neg hH_an.contDiffAt hm_mem.1 hm_low hneg))
    · exact Or.inl (isModulusAscentArg_iff_radialModulusSq.mpr
        (exists_Ioo_lt_of_iteratedDeriv_pos hH_an.contDiffAt hm_mem.1 hm_low hpos))

/-- Sharp radial trichotomy for a function `p : ℂ → ℂ` holomorphic near `z₀`: along every ray `θ`,
either `θ` is an argument of modulus ascent, `θ` is an argument of modulus descent, or
`‖p (z₀ + t e^{i θ})‖ = ‖p z₀‖` for all sufficiently small `t > 0`. -/
theorem isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq
    {p : ℂ → ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z) :
    IsModulusAscentArg p z₀ θ ∨ IsModulusDescentArg p z₀ θ ∨
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ = ‖p z₀‖ := by
  by_cases hconst : radialModulusSq p z₀ θ =ᶠ[nhds 0] fun _ ↦ radialModulusSq p z₀ θ 0
  · refine Or.inr (Or.inr ?_)
    obtain ⟨tStar, htStar, hball⟩ := Metric.eventually_nhds_iff.mp hconst
    refine ⟨tStar, htStar, fun t ht ↦ ?_⟩
    have hsq : radialModulusSq p z₀ θ t = radialModulusSq p z₀ θ 0 := by
      apply hball
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      exact ht.2
    rw [radialModulusSq_apply, radialModulusSq_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rcases (isModulusAscentArg_or_isModulusDescentArg_iff_not_eventuallyEq_radialModulusSq
        hp_holo).mpr hconst with ha | hd
    · exact Or.inl ha
    · exact Or.inr (Or.inl hd)

/-- Every function `p : ℂ → ℂ` that is holomorphic near `z₀` and not locally constant at `z₀` has a
nonempty cone of modulus ascent at `z₀`. -/
theorem nonempty_modulusAscentCone_of_not_eventuallyConst {p : ℂ → ℂ} {z₀ : ℂ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) :
    (modulusAscentCone p z₀).Nonempty := by
  by_cases hp₀ : p z₀ = 0
  · rw [modulusAscentCone_eq_Ico_of_eq_zero hp_holo hp_nc hp₀]
    exact ⟨0, Set.left_mem_Ico.mpr Real.two_pi_pos⟩
  · set k := firstNonzeroDerivOrder p z₀
    have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
      (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
    have hk : 1 ≤ k := one_le_firstNonzeroDerivOrder hex
    let w : ℂ := starRingEnd ℂ (p z₀) * iteratedDeriv k p z₀
    obtain ⟨θ, hθIco, hsec⟩ := exists_mem_Ico_inAscentSector w.arg hk
    exact ⟨θ, mem_modulusAscentCone_iff.mpr ⟨isModulusAscentArg_of_inAscentSector hp_holo hp_nc hp₀
      (norm_nonneg w) (Complex.norm_mul_exp_arg_mul_I w) hsec, hθIco⟩⟩

/-- At any point where `p z₀ ≠ 0`, a non-locally-constant function `p : ℂ → ℂ` holomorphic near
`z₀` has a nonempty cone of modulus descent. -/
theorem nonempty_modulusDescentCone_of_ne_zero {p : ℂ → ℂ} {z₀ : ℂ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) (hp₀ : p z₀ ≠ 0) :
    (modulusDescentCone p z₀).Nonempty := by
  set k := firstNonzeroDerivOrder p z₀
  have hex : ∃ ℓ ≥ 1, iteratedDeriv ℓ p z₀ ≠ 0 :=
    (exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst hp_holo).mpr hp_nc
  have hk : 1 ≤ k := one_le_firstNonzeroDerivOrder hex
  let w : ℂ := starRingEnd ℂ (p z₀) * iteratedDeriv k p z₀
  obtain ⟨θ, hθIco, hsec⟩ := exists_mem_Ico_inDescentSector w.arg hk
  exact ⟨θ, mem_modulusDescentCone_iff.mpr ⟨isModulusDescentArg_of_inDescentSector hp_holo hp_nc hp₀
    (norm_nonneg w) (Complex.norm_mul_exp_arg_mul_I w) hsec, hθIco⟩⟩

/-- **Extended Geometric Modulus Principle** for a non-locally-constant function `p : ℂ → ℂ`
holomorphic near `z₀`:
1. If `p z₀ = 0`, then `modulusAscentCone p z₀ = [0, 2π)` and `modulusDescentCone p z₀ = ∅`.
2. If `p z₀ ≠ 0` and `r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` (`0 ≤ r`,
   `k = firstNonzeroDerivOrder p z₀`), then every angle in an open ascent sector is an argument of
   modulus ascent and every angle in an open descent sector is an argument of modulus descent.
3. Every angle `θ` is an argument of modulus ascent, an argument of modulus descent, or satisfies
   `‖p (z₀ + t e^{i θ})‖ = ‖p z₀‖` for all sufficiently small `t > 0`. -/
theorem extended_geometric_modulus_principle {p : ℂ → ℂ} {z₀ : ℂ}
    (hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ p z)
    (hp_nc : ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀)) :
    (p z₀ = 0 →
      modulusAscentCone p z₀ = Set.Ico 0 (2 * Real.pi) ∧ modulusDescentCone p z₀ = ∅) ∧
    (∀ {r α : ℝ}, p z₀ ≠ 0 → 0 ≤ r →
      (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
        starRingEnd ℂ (p z₀) * iteratedDeriv (firstNonzeroDerivOrder p z₀) p z₀ →
      (∀ θ : ℝ, InAscentSector α (firstNonzeroDerivOrder p z₀) θ → IsModulusAscentArg p z₀ θ) ∧
      (∀ θ : ℝ, InDescentSector α (firstNonzeroDerivOrder p z₀) θ →
        IsModulusDescentArg p z₀ θ)) ∧
    (∀ θ : ℝ, IsModulusAscentArg p z₀ θ ∨ IsModulusDescentArg p z₀ θ ∨
      ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioo 0 tStar,
        ‖p (z₀ + ↑t * Complex.exp (↑θ * Complex.I))‖ = ‖p z₀‖) :=
  ⟨fun hp₀ ↦ ⟨modulusAscentCone_eq_Ico_of_eq_zero hp_holo hp_nc hp₀,
      modulusDescentCone_eq_empty_of_eq_zero hp₀⟩,
    fun hp₀ hr hpolar ↦ ⟨fun _ ↦ isModulusAscentArg_of_inAscentSector hp_holo hp_nc hp₀ hr hpolar,
      fun _ ↦ isModulusDescentArg_of_inDescentSector hp_holo hp_nc hp₀ hr hpolar⟩,
    fun _ ↦ isModulusAscentArg_or_isModulusDescentArg_or_eventually_norm_eq hp_holo⟩

/-- Boundary-ray counterexample for general holomorphic functions: the nonconstant entire function
`p(z) = e^{i z}` satisfies `p(0) = 1 ≠ 0`, `firstNonzeroDerivOrder p 0 = 1`, and polar relation
`1 · e^{i (π / 2)} = \overline{p(0)} p'(0)` with sector boundary angle `θ = 0`, yet `θ = 0` is
neither an argument of modulus ascent nor an argument of modulus descent at `0`, so
`modulusAscentCone p 0 ∪ modulusDescentCone p 0 ≠ [0, 2π)`. -/
theorem not_isModulusAscentArg_or_descentArg_exp_I_mul_zero :
    let p : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
    Differentiable ℂ p ∧
      ¬ (p =ᶠ[nhds 0] fun _ ↦ p 0) ∧
      p 0 ≠ 0 ∧
      firstNonzeroDerivOrder p 0 = 1 ∧
      (1 : ℂ) * Complex.exp (↑(Real.pi / 2) * Complex.I) =
        starRingEnd ℂ (p 0) * iteratedDeriv 1 p 0 ∧
      IsSectorBoundary (Real.pi / 2) 1 0 ∧
      (¬ IsModulusAscentArg p 0 0 ∧ ¬ IsModulusDescentArg p 0 0) ∧
      modulusAscentCone p 0 ∪ modulusDescentCone p 0 ≠ Set.Ico 0 (2 * Real.pi) := by
  intro p
  have hp_diff : Differentiable ℂ p := by dsimp only [p]; fun_prop
  have hp_deriv1 : iteratedDeriv 1 p 0 = Complex.I := by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt p (Complex.exp (Complex.I * 0) * Complex.I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).cexp)
    rw [hd.deriv, mul_zero, Complex.exp_zero, one_mul]
  have hp_nc : ¬ (p =ᶠ[nhds 0] fun _ ↦ p 0) := by
    rw [← exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst
      (Filter.Eventually.of_forall fun z ↦ hp_diff z)]
    exact ⟨1, le_rfl, by rw [hp_deriv1]; exact Complex.I_ne_zero⟩
  have hp₀ : p 0 ≠ 0 := Complex.exp_ne_zero _
  have hk : firstNonzeroDerivOrder p 0 = 1 := by
    rw [firstNonzeroDerivOrder_eq_iff le_rfl]
    exact ⟨by rw [hp_deriv1]; exact Complex.I_ne_zero, fun ℓ h1 hlt ↦ by omega⟩
  have hpolar : (1 : ℂ) * Complex.exp (↑(Real.pi / 2) * Complex.I) =
      starRingEnd ℂ (p 0) * iteratedDeriv 1 p 0 := by
    rw [one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      hp_deriv1]
    simp [p]
  have hbdy : IsSectorBoundary (Real.pi / 2) 1 0 := by
    rw [isSectorBoundary_iff_cos_eq_zero le_rfl]
    simp [Real.cos_pi_div_two]
  have hnorm_eq : ∀ t : ℝ, ‖p (0 + ↑t * Complex.exp (↑(0 : ℝ) * Complex.I))‖ = ‖p 0‖ := by
    intro t
    have hexp : p (0 + ↑t * Complex.exp (↑(0 : ℝ) * Complex.I)) = Complex.exp (↑t * Complex.I) := by
      dsimp only [p]
      simp [mul_comm]
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
    simp [p]
  have hnot_asc : ¬ IsModulusAscentArg p 0 0 := by
    rw [isModulusAscentArg_iff]
    rintro ⟨tStar, htStar, h⟩
    have hlt := h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩
    rw [hnorm_eq] at hlt
    exact lt_irrefl _ hlt
  have hnot_desc : ¬ IsModulusDescentArg p 0 0 := by
    rw [isModulusDescentArg_iff]
    rintro ⟨tStar, htStar, h⟩
    have hlt := h (tStar / 2) ⟨half_pos htStar, half_lt_self htStar⟩
    rw [hnorm_eq] at hlt
    exact lt_irrefl _ hlt
  have hne_union : modulusAscentCone p 0 ∪ modulusDescentCone p 0 ≠ Set.Ico 0 (2 * Real.pi) := by
    intro heq
    have hmem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩
    rw [← heq, Set.mem_union, mem_modulusAscentCone_iff, mem_modulusDescentCone_iff] at hmem
    rcases hmem with ⟨ha, _⟩ | ⟨hd, _⟩
    · exact hnot_asc ha
    · exact hnot_desc hd
  exact ⟨hp_diff, hp_nc, hp₀, hk, hpolar, hbdy, ⟨hnot_asc, hnot_desc⟩, hne_union⟩

/-- Refutation of the boundary-angle dichotomy for general nonconstant entire functions: it is
false that every non-locally-constant entire function `p : ℂ → ℂ` satisfies
`IsModulusAscentArg p z₀ θ ∨ IsModulusDescentArg p z₀ θ` for every real angle `θ`. -/
theorem not_forall_isModulusAscentArg_or_isModulusDescentArg_of_analytic :
    ¬ (∀ (p : ℂ → ℂ) (z₀ : ℂ), Differentiable ℂ p → ¬ (p =ᶠ[nhds z₀] fun _ ↦ p z₀) →
      ∀ θ : ℝ, IsModulusAscentArg p z₀ θ ∨ IsModulusDescentArg p z₀ θ) := by
  intro hall
  obtain ⟨hp_diff, hp_nc, _, _, _, _, ⟨hnot_asc, hnot_desc⟩, _⟩ :=
    not_isModulusAscentArg_or_descentArg_exp_I_mul_zero
  rcases hall (fun z ↦ Complex.exp (Complex.I * z)) 0 hp_diff hp_nc 0 with hasc | hdesc
  · exact hnot_asc hasc
  · exact hnot_desc hdesc

/-! ### 5. Geometric Modulus Principle for polynomials -/

/-- For a complex polynomial `p : Polynomial ℂ` of positive degree, `radialModulusSq` along any ray
`θ` from any basepoint `z₀` is never locally constant at `0`. -/
theorem not_eventuallyEq_radialModulusSq_polynomial {p : Polynomial ℂ} {z₀ : ℂ} {θ : ℝ}
    (hp : 0 < p.natDegree) :
    ¬ (radialModulusSq (fun z ↦ p.eval z) z₀ θ =ᶠ[nhds 0]
      fun _ ↦ radialModulusSq (fun z ↦ p.eval z) z₀ θ 0) := by
  intro hev
  let F := radialModulusSq (fun z ↦ p.eval z) z₀ θ
  have hF_an : AnalyticOnNhd ℝ F Set.univ := fun t _ ↦
    analyticAt_radialModulusSq_of_eventually_differentiableAt
      (Filter.Eventually.of_forall fun z ↦ p.differentiable z)
  have hc_an : AnalyticOnNhd ℝ (fun _ : ℝ ↦ F 0) Set.univ := fun _ _ ↦ analyticAt_const
  have heq := hF_an.eqOn_of_preconnected_of_eventuallyEq hc_an isPreconnected_univ
    (Set.mem_univ 0) hev
  let γ : ℝ → ℂ := fun t ↦ z₀ + ↑t * Complex.exp (↑θ * Complex.I)
  have hγ_norm : Filter.Tendsto (fun t : ℝ ↦ ‖γ t‖) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [Filter.eventually_atTop]
    refine ⟨max 0 (B + ‖z₀‖), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htB : B + ‖z₀‖ ≤ t := le_trans (le_max_right _ _) ht
    have htri : t ≤ ‖γ t‖ + ‖z₀‖ := by
      calc
        t = ‖(t : ℂ) * Complex.exp (↑θ * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        _ = ‖γ t - z₀‖ := by dsimp only [γ]; rw [add_sub_cancel_left]
        _ ≤ ‖γ t‖ + ‖z₀‖ := norm_sub_le _ _
    linarith
  have hp_tend : Filter.Tendsto (fun t : ℝ ↦ ‖p.eval (γ t)‖) Filter.atTop Filter.atTop :=
    p.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hp) hγ_norm
  obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hp_tend (‖p.eval z₀‖ + 1)).exists
  have hFt : F t = F 0 := heq (Set.mem_univ t)
  dsimp only [F] at hFt
  rw [radialModulusSq_apply, radialModulusSq_zero] at hFt
  have hnorm_eq : ‖p.eval (γ t)‖ = ‖p.eval z₀‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hFt
  linarith

/-- For a complex polynomial `p : Polynomial ℂ` of positive degree and any basepoint `z₀ : ℂ`,
every real angle `θ` — including every sector boundary angle — is either an argument of modulus
ascent or an argument of modulus descent. -/
theorem isModulusAscentArg_or_isModulusDescentArg_polynomial {p : Polynomial ℂ}
    (hp : 0 < p.natDegree) (z₀ : ℂ) (θ : ℝ) :
    IsModulusAscentArg (fun z ↦ p.eval z) z₀ θ ∨ IsModulusDescentArg (fun z ↦ p.eval z) z₀ θ :=
  (isModulusAscentArg_or_isModulusDescentArg_iff_not_eventuallyEq_radialModulusSq
    (Filter.Eventually.of_forall fun z ↦ p.differentiable z)).mpr
    (not_eventuallyEq_radialModulusSq_polynomial hp)

/-- For a complex polynomial `p : Polynomial ℂ` of positive degree and any basepoint `z₀ : ℂ`, the
cones of modulus ascent and modulus descent union to `[0, 2π)`. -/
theorem modulusAscentCone_union_modulusDescentCone_polynomial {p : Polynomial ℂ}
    (hp : 0 < p.natDegree) (z₀ : ℂ) :
    modulusAscentCone (fun z ↦ p.eval z) z₀ ∪ modulusDescentCone (fun z ↦ p.eval z) z₀ =
      Set.Ico 0 (2 * Real.pi) := by
  ext θ
  simp only [Set.mem_union, mem_modulusAscentCone_iff, mem_modulusDescentCone_iff]
  constructor
  · rintro (⟨_, hIco⟩ | ⟨_, hIco⟩) <;> exact hIco
  · intro hIco
    rcases isModulusAscentArg_or_isModulusDescentArg_polynomial hp z₀ θ with ha | hd
    · exact Or.inl ⟨ha, hIco⟩
    · exact Or.inr ⟨hd, hIco⟩

/-- **Geometric Modulus Principle** for a complex polynomial `p : Polynomial ℂ` of positive degree:
1. If `p.eval z₀ = 0`, then `modulusAscentCone (fun z ↦ p.eval z) z₀ = [0, 2π)` and
   `modulusDescentCone (fun z ↦ p.eval z) z₀ = ∅`.
2. If `p.eval z₀ ≠ 0` and `r e^{i α} = \overline{p(z₀)} p^{(k)}(z₀)` (`0 ≤ r`,
   `k = firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀`), then every angle in an open ascent sector is
   an argument of modulus ascent and every angle in an open descent sector is an argument of modulus
   descent.
3. Every angle `θ : ℝ` (including every boundary angle between sectors) is either an argument of
   modulus ascent or an argument of modulus descent.
4. `modulusAscentCone` and `modulusDescentCone` form a disjoint partition of `[0, 2π)`. -/
theorem geometric_modulus_principle_polynomial {p : Polynomial ℂ} (hp : 0 < p.natDegree)
    (z₀ : ℂ) :
    (p.eval z₀ = 0 →
      modulusAscentCone (fun z ↦ p.eval z) z₀ = Set.Ico 0 (2 * Real.pi) ∧
      modulusDescentCone (fun z ↦ p.eval z) z₀ = ∅) ∧
    (∀ {r α : ℝ}, p.eval z₀ ≠ 0 → 0 ≤ r →
      (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I) =
        starRingEnd ℂ (p.eval z₀) *
          iteratedDeriv (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀) (fun z ↦ p.eval z) z₀ →
      (∀ θ : ℝ, InAscentSector α (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀) θ →
        IsModulusAscentArg (fun z ↦ p.eval z) z₀ θ) ∧
      (∀ θ : ℝ, InDescentSector α (firstNonzeroDerivOrder (fun z ↦ p.eval z) z₀) θ →
        IsModulusDescentArg (fun z ↦ p.eval z) z₀ θ)) ∧
    (∀ θ : ℝ, IsModulusAscentArg (fun z ↦ p.eval z) z₀ θ ∨
      IsModulusDescentArg (fun z ↦ p.eval z) z₀ θ) ∧
    Disjoint (modulusAscentCone (fun z ↦ p.eval z) z₀)
      (modulusDescentCone (fun z ↦ p.eval z) z₀) ∧
    modulusAscentCone (fun z ↦ p.eval z) z₀ ∪ modulusDescentCone (fun z ↦ p.eval z) z₀ =
      Set.Ico 0 (2 * Real.pi) := by
  have hp_holo : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ (fun z ↦ p.eval z) z :=
    Filter.Eventually.of_forall fun z ↦ p.differentiable z
  have hp_nc := not_eventuallyConst_eval_of_natDegree_pos (z₀ := z₀) hp
  exact ⟨fun hp₀ ↦ ⟨modulusAscentCone_eq_Ico_of_eq_zero hp_holo hp_nc hp₀,
      modulusDescentCone_eq_empty_of_eq_zero hp₀⟩,
    fun hp₀ hr hpolar ↦ ⟨fun _ ↦ isModulusAscentArg_of_inAscentSector hp_holo hp_nc hp₀ hr hpolar,
      fun _ ↦ isModulusDescentArg_of_inDescentSector hp_holo hp_nc hp₀ hr hpolar⟩,
    isModulusAscentArg_or_isModulusDescentArg_polynomial hp z₀,
    disjoint_modulusAscentCone_modulusDescentCone _ z₀,
    modulusAscentCone_union_modulusDescentCone_polynomial hp z₀⟩

/-! ### 6. Worked lemniscate example: `f(z) = (1 - e^{i π / 4} z³)⁻¹` at `z₀ = 0` -/

/-- The unit-modulus phase constant `ω = e^{i π / 4}` in the worked rational lemniscate example. -/
noncomputable def lemniscateExampleOmega : ℂ :=
  Complex.exp (↑(Real.pi / 4) * Complex.I)

/-- The rational holomorphic function `f(z) = (1 - ω z³)⁻¹` with `ω = e^{i π / 4}` from the worked
lemniscate example. -/
noncomputable def lemniscateExampleFun (z : ℂ) : ℂ :=
  (1 - lemniscateExampleOmega * z ^ 3)⁻¹

/-- Definitional unfolding of `lemniscateExampleOmega`. -/
theorem lemniscateExampleOmega_def :
    lemniscateExampleOmega = Complex.exp (↑(Real.pi / 4) * Complex.I) := rfl

/-- Function-level definitional unfolding of `lemniscateExampleFun`. -/
theorem lemniscateExampleFun_def :
    lemniscateExampleFun = fun z : ℂ ↦ (1 - lemniscateExampleOmega * z ^ 3)⁻¹ := rfl

/-- Pointwise evaluation of `lemniscateExampleFun`. -/
@[simp, grind =]
theorem lemniscateExampleFun_apply (z : ℂ) :
    lemniscateExampleFun z = (1 - lemniscateExampleOmega * z ^ 3)⁻¹ := rfl

/-- `lemniscateExampleOmega` has unit modulus. -/
@[simp]
theorem norm_lemniscateExampleOmega : ‖lemniscateExampleOmega‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

/-- `lemniscateExampleOmega` is nonzero. -/
@[simp]
theorem lemniscateExampleOmega_ne_zero : lemniscateExampleOmega ≠ 0 :=
  Complex.exp_ne_zero _

/-- Evaluation of `lemniscateExampleFun` at `0`. -/
theorem lemniscateExampleFun_zero : lemniscateExampleFun 0 = 1 := by
  simp

private lemma one_sub_lemniscateExampleOmega_mul_pow_three_ne_zero {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - lemniscateExampleOmega * z ^ 3 ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  intro heq
  have hnorm : ‖lemniscateExampleOmega * z ^ 3‖ = 1 := by
    rw [(sub_eq_zero.mp heq).symm, norm_one]
  rw [norm_mul, norm_lemniscateExampleOmega, one_mul, norm_pow] at hnorm
  have hlt : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  linarith

/-- `lemniscateExampleFun` is complex-differentiable on the open unit disc
`Metric.ball 0 1`. -/
theorem differentiableOn_lemniscateExampleFun_ball :
    DifferentiableOn ℂ lemniscateExampleFun (Metric.ball 0 1) := by
  intro z hz
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - lemniscateExampleOmega * w ^ 3) z := by fun_prop
  exact (hden.inv (one_sub_lemniscateExampleOmega_mul_pow_three_ne_zero hz)).differentiableWithinAt

/-- `lemniscateExampleFun` is complex-differentiable in a neighborhood of `0`. -/
theorem eventually_differentiableAt_lemniscateExampleFun_zero :
    ∀ᶠ z in nhds (0 : ℂ), DifferentiableAt ℂ lemniscateExampleFun z := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hden : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - lemniscateExampleOmega * w ^ 3) z := by fun_prop
  exact hden.inv (one_sub_lemniscateExampleOmega_mul_pow_three_ne_zero hz)

private lemma iteratedDeriv_lemniscateExampleFun_zero_of_le_five {n : ℕ} (hn : n ≤ 5) :
    iteratedDeriv n lemniscateExampleFun 0 =
      iteratedDeriv n (fun z : ℂ ↦ 1 + lemniscateExampleOmega * z ^ 3) 0 := by
  let g : ℂ → ℂ := fun z ↦ 1 + lemniscateExampleOmega * z ^ 3
  let R : ℂ → ℂ := fun z ↦ z ^ 6 * (lemniscateExampleOmega ^ 2 * lemniscateExampleFun z)
  have hev : lemniscateExampleFun =ᶠ[nhds 0] fun z ↦ g z + R z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hne := one_sub_lemniscateExampleOmega_mul_pow_three_ne_zero hz
    dsimp only [g, R]
    rw [lemniscateExampleFun_apply]
    field_simp [hne]
    ring
  have hf_an : AnalyticAt ℂ lemniscateExampleFun 0 :=
    analyticAt_iff_eventually_differentiableAt.mpr
      eventually_differentiableAt_lemniscateExampleFun_zero
  have hg_an : AnalyticAt ℂ g 0 := by dsimp only [g]; fun_prop
  have hR_an : AnalyticAt ℂ R 0 := by
    dsimp only [R]
    exact ((analyticAt_id.pow 6).mul (analyticAt_const.mul hf_an))
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_add hg_an.contDiffAt hR_an.contDiffAt]
  suffices iteratedDeriv n R 0 = 0 by rw [this, add_zero]
  have hpow_cd : ContDiffAt ℂ n (fun z : ℂ ↦ z ^ 6) 0 := (analyticAt_id.pow 6).contDiffAt
  have htail_cd : ContDiffAt ℂ n (fun z : ℂ ↦ lemniscateExampleOmega ^ 2 * lemniscateExampleFun z)
      0 := (analyticAt_const.mul hf_an).contDiffAt
  dsimp only [R]
  rw [iteratedDeriv_fun_mul hpow_cd htail_cd]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpow0 : iteratedDeriv i (fun z : ℂ ↦ z ^ 6) 0 = 0 := by
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
  rw [hpow0, mul_zero, zero_mul]

private lemma iteratedDeriv_three_lemniscateExampleFun_zero :
    iteratedDeriv 3 lemniscateExampleFun 0 = 6 * lemniscateExampleOmega := by
  rw [iteratedDeriv_lemniscateExampleFun_zero_of_le_five (by omega),
    iteratedDeriv_const_add (by omega) 1,
    iteratedDeriv_const_mul_field lemniscateExampleOmega (fun z : ℂ ↦ z ^ 3)]
  simp only [iteratedDeriv_fun_pow_zero, ↓reduceIte, Nat.factorial]
  norm_num
  ring

/-- `lemniscateExampleFun` is not locally constant at `0`. -/
theorem not_eventuallyConst_lemniscateExampleFun_zero :
    ¬ (lemniscateExampleFun =ᶠ[nhds 0] fun _ ↦ lemniscateExampleFun 0) := by
  rw [← exists_iteratedDeriv_ne_zero_iff_not_eventuallyConst
    eventually_differentiableAt_lemniscateExampleFun_zero]
  refine ⟨3, by omega, ?_⟩
  rw [iteratedDeriv_three_lemniscateExampleFun_zero]
  exact mul_ne_zero (by norm_num) lemniscateExampleOmega_ne_zero

/-- At `z₀ = 0`, the first nonvanishing derivative order of `lemniscateExampleFun` is `3`. -/
@[simp]
theorem firstNonzeroDerivOrder_lemniscateExampleFun_zero :
    firstNonzeroDerivOrder lemniscateExampleFun 0 = 3 := by
  rw [firstNonzeroDerivOrder_eq_iff (by omega)]
  refine ⟨?_, fun ℓ h1 hlt ↦ ?_⟩
  · rw [iteratedDeriv_three_lemniscateExampleFun_zero]
    exact mul_ne_zero (by norm_num) lemniscateExampleOmega_ne_zero
  · rw [iteratedDeriv_lemniscateExampleFun_zero_of_le_five (by omega),
      iteratedDeriv_const_add (by omega) 1,
      iteratedDeriv_const_mul_field lemniscateExampleOmega (fun z : ℂ ↦ z ^ 3),
      iteratedDeriv_pow, zero_pow (by omega), mul_zero, mul_zero]

/-- At `z₀ = 0`, `\overline{f(0)} f^{(3)}(0) = 6 ω` for `f = lemniscateExampleFun`. -/
theorem conj_zero_mul_iteratedDeriv_three_lemniscateExampleFun_zero :
    starRingEnd ℂ (lemniscateExampleFun 0) * iteratedDeriv 3 lemniscateExampleFun 0 =
      6 * lemniscateExampleOmega := by
  rw [lemniscateExampleFun_zero, map_one, one_mul, iteratedDeriv_three_lemniscateExampleFun_zero]

private lemma isModulusDescentArg_lemniscateExampleFun_zero_of_cos_nonpos {θ : ℝ}
    (hcos : Real.cos (Real.pi / 4 + 3 * θ) ≤ 0) :
    IsModulusDescentArg lemniscateExampleFun 0 θ := by
  rw [isModulusDescentArg_iff]
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  rw [lemniscateExampleFun_zero, norm_one, zero_add, lemniscateExampleFun_apply, norm_inv]
  have hw_eq : lemniscateExampleOmega * (↑t * Complex.exp (↑θ * Complex.I)) ^ 3 =
      ↑(t ^ 3) * Complex.exp (↑(Real.pi / 4 + 3 * θ) * Complex.I) := by
    rw [lemniscateExampleOmega_def, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  let u : ℂ := Complex.exp (↑(Real.pi / 4 + 3 * θ) * Complex.I)
  have hu_re : u.re = Real.cos (Real.pi / 4 + 3 * θ) := Complex.exp_ofReal_mul_I_re _
  have hu_norm : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hnorm1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 4 + 3 * θ)
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
  have hden_sq :
      1 < ‖1 - lemniscateExampleOmega * (↑t * Complex.exp (↑θ * Complex.I)) ^ 3‖ ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_sub]
    have hexpand : (1 - t ^ 3 * u.re) * (1 - t ^ 3 * u.re) + -(t ^ 3 * u.im) * -(t ^ 3 * u.im) =
        1 - 2 * t ^ 3 * u.re + t ^ 6 * (u.re ^ 2 + u.im ^ 2) := by ring
    rw [hexpand, hu_norm, mul_one, hu_re]
    have ht3_pos : 0 < t ^ 3 := pow_pos ht.1 3
    have ht6_pos : 0 < t ^ 6 := pow_pos ht.1 6
    have hnonneg : 0 ≤ -2 * t ^ 3 * Real.cos (Real.pi / 4 + 3 * θ) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hcos
    linarith
  have hden_gt : 1 < ‖1 - lemniscateExampleOmega * (↑t * Complex.exp (↑θ * Complex.I)) ^ 3‖ := by
    nlinarith [norm_nonneg (1 - lemniscateExampleOmega * (↑t * Complex.exp (↑θ * Complex.I)) ^ 3)]
  exact inv_lt_one_of_one_lt₀ hden_gt

/-- At `z₀ = 0`, an angle `θ : ℝ` is an argument of modulus ascent of `lemniscateExampleFun` if
and only if `θ` lies in an open ascent sector `InAscentSector (π / 4) 3 θ`. -/
theorem isModulusAscentArg_lemniscateExampleFun_zero_iff {θ : ℝ} :
    IsModulusAscentArg lemniscateExampleFun 0 θ ↔ InAscentSector (Real.pi / 4) 3 θ := by
  constructor
  · intro ha
    by_contra hnot
    have hcos : Real.cos (Real.pi / 4 + (3 : ℕ) * θ) ≤ 0 :=
      le_of_not_gt ((inAscentSector_iff_cos_pos (by omega)).not.mp hnot)
    rw [Nat.cast_ofNat] at hcos
    exact ha.not_isModulusDescentArg
      (isModulusDescentArg_lemniscateExampleFun_zero_of_cos_nonpos hcos)
  · intro hsec
    have hpolar : ((6 : ℝ) : ℂ) * Complex.exp (↑(Real.pi / 4) * Complex.I) =
        starRingEnd ℂ (lemniscateExampleFun 0) *
          iteratedDeriv (firstNonzeroDerivOrder lemniscateExampleFun 0) lemniscateExampleFun 0 := by
      rw [firstNonzeroDerivOrder_lemniscateExampleFun_zero,
        conj_zero_mul_iteratedDeriv_three_lemniscateExampleFun_zero, lemniscateExampleOmega_def]
      norm_cast
    exact isModulusAscentArg_of_inAscentSector
      eventually_differentiableAt_lemniscateExampleFun_zero
      not_eventuallyConst_lemniscateExampleFun_zero
      (by simp) (by positivity) hpolar
      (by rwa [firstNonzeroDerivOrder_lemniscateExampleFun_zero])

/-- At `z₀ = 0`, an angle `θ : ℝ` is an argument of modulus descent of `lemniscateExampleFun` if
and only if `θ` does not lie in an open ascent sector `InAscentSector (π / 4) 3 θ` (in particular,
all six boundary rays in `[0, 2π)` are arguments of modulus descent). -/
theorem isModulusDescentArg_lemniscateExampleFun_zero_iff {θ : ℝ} :
    IsModulusDescentArg lemniscateExampleFun 0 θ ↔ ¬ InAscentSector (Real.pi / 4) 3 θ := by
  constructor
  · intro hd ha
    exact hd.not_isModulusAscentArg (isModulusAscentArg_lemniscateExampleFun_zero_iff.mpr ha)
  · intro hnot
    have hcos : Real.cos (Real.pi / 4 + (3 : ℕ) * θ) ≤ 0 :=
      le_of_not_gt ((inAscentSector_iff_cos_pos (by omega)).not.mp hnot)
    rw [Nat.cast_ofNat] at hcos
    exact isModulusDescentArg_lemniscateExampleFun_zero_of_cos_nonpos hcos

/-- Exact cone of modulus ascent of `f(z) = (1 - e^{i π / 4} z³)⁻¹` at `z₀ = 0` in `[0, 2π)`:
`[0, π / 12) ∪ (5π / 12, 3π / 4) ∪ (13π / 12, 17π / 12) ∪ (7π / 4, 2π)`. -/
theorem modulusAscentCone_lemniscateExampleFun_zero :
    modulusAscentCone lemniscateExampleFun 0 =
      Set.Ico 0 (Real.pi / 12) ∪ Set.Ioo (5 * Real.pi / 12) (3 * Real.pi / 4) ∪
        Set.Ioo (13 * Real.pi / 12) (17 * Real.pi / 12) ∪
        Set.Ioo (7 * Real.pi / 4) (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  ext θ
  rw [mem_modulusAscentCone_iff, isModulusAscentArg_lemniscateExampleFun_zero_iff,
    inAscentSector_iff]
  simp only [Nat.cast_ofNat, Set.mem_union, Set.mem_Ico, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨m, hleft, hright⟩, h0, h2pi⟩
    have hl' : -Real.pi / 4 + (m : ℝ) * (2 * Real.pi / 3) < θ := by linarith
    have hr' : θ < Real.pi / 12 + (m : ℝ) * (2 * Real.pi / 3) := by linarith
    have hm_ge : (0 : ℤ) ≤ m := by
      by_contra hlt
      have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have : (m : ℝ) * (2 * Real.pi / 3) ≤ (-1 : ℝ) * (2 * Real.pi / 3) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
      linarith
    have hm_le : m ≤ 3 := by
      by_contra hgt
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
      have : (4 : ℝ) * (2 * Real.pi / 3) ≤ (m : ℝ) * (2 * Real.pi / 3) :=
        mul_le_mul_of_nonneg_right hm4 (by positivity)
      linarith
    obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    · refine Or.inl (Or.inl (Or.inl ⟨h0, ?_⟩)); push_cast at hr'; linarith
    · refine Or.inl (Or.inl (Or.inr ⟨?_, ?_⟩)) <;> (push_cast at hl' hr'; linarith)
    · refine Or.inl (Or.inr ⟨?_, ?_⟩) <;> (push_cast at hl' hr'; linarith)
    · refine Or.inr ⟨?_, h2pi⟩; push_cast at hl'; linarith
  · intro hmem
    rcases hmem with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨⟨0, by push_cast; linarith, by push_cast; linarith⟩, h1, by linarith⟩
    · exact ⟨⟨1, by push_cast; linarith, by push_cast; linarith⟩, by linarith, by linarith⟩
    · exact ⟨⟨2, by push_cast; linarith, by push_cast; linarith⟩, by linarith, by linarith⟩
    · exact ⟨⟨3, by push_cast; linarith, by push_cast; linarith⟩, by linarith, h2⟩

end Papers.arxiv_2102_07842
