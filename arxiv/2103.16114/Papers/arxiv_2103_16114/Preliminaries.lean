module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wangjin Yao, Liping Dong, and Jing Zeng,
   "Variational approach to the existence of solutions for non-instantaneous impulsive
   differential equations with perturbation", arXiv:2103.16114 (v1),
   https://arxiv.org/abs/2103.16114. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import PaperLib.Analysis.Sobolev.IntervalDirichlet
public import Papers.arxiv_2103_16114.NonlinearGrowth

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Banach Mountain Pass Theorem, Dirichlet Eigenvalue Problem, and Sobolev Embedding Estimates

Formalization of the bounded-value Palais–Smale compactness condition, the Banach-space Mountain
Pass theorem, the weak and classical one-dimensional homogeneous Dirichlet eigenvalue problems on
$[0, T]$ with sharp Poincaré inequalities, the supremum embedding constant $\beta$, impulse-jump
and subinterval perturbation estimates, and the perturbation smallness condition `(H3)` for
`main.tex` (`arXiv:2103.16114v1`), proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2103_16114.IsBoundedPalaisSmale`, `isBoundedPalaisSmale_def`,
  `isBoundedPalaisSmale_iff`, `isBoundedPalaisSmale_iff_isPalaisSmale`: bounded-value
  Palais–Smale compactness condition and its equivalence with the levelwise global Palais–Smale
  condition `TauCeti.IsPalaisSmale`.
* `Papers.arxiv_2103_16114.mountain_pass_theorem`: Banach-space Mountain Pass theorem for
  $C^1$ functionals satisfying `IsBoundedPalaisSmale` at minimax level
  `TauCeti.originMountainPassLevel`.
* `Papers.arxiv_2103_16114.IsDirichletEigenvalue`, `isDirichletEigenvalue_def`,
  `isDirichletEigenvalue_iff`, `IsClassicalDirichletEigenvalue`,
  `isClassicalDirichletEigenvalue_def`, `isClassicalDirichletEigenvalue_iff`,
  `isLeast_dirichletEigenvalue`, `isLeast_classicalDirichletEigenvalue`,
  `poincare_inequality_d1p0`, `poincare_inequality_w1p0`: weak $H_0^1(0, T)$ and classical
  $C^2([0, T])$ formulations of the Dirichlet eigenvalue problem $-u'' = \lambda u$ with
  $u(0) = u(T) = 0$, identification of the least eigenvalue $\lambda_1 = (\pi / T)^2$
  (`Sobolev.dirichletPrincipalEigenvalue 0 T`), and the sharp Poincaré inequalities.
* `Papers.arxiv_2103_16114.embeddingConst`, `embeddingConst_def`, `embeddingConst_pos`,
  `embeddingConst_eq_sqrt_mul`, `norm_intervalRepresentativeL_le_embeddingConst`,
  `norm_w1p0_intervalRepresentativeL_le_embeddingConst`,
  `abs_sub_intervalRepresentativeL_le_two_embeddingConst`, `abs_sum_impulse_jump_le`:
  embedding constant $\beta = (T \lambda_1)^{-1/2} + T^{1/2} = \sqrt{T}(\pi^{-1} + 1)$,
  $H_0^1(0, T) \hookrightarrow C([0, T])$ norm and oscillation bounds, and impulse-jump sum bound.
* `Papers.arxiv_2103_16114.norm_sq_lp_Ioo_eq_intervalIntegral`,
  `abs_subinterval_perturbation_integral_le`, `perturbationThreshold`,
  `perturbationThreshold_def`, `AssumptionH3`, `assumptionH3_def`, `assumptionH3_iff`,
  `assumptionH3_iff_exists`, `sum_range_abs_impulse_eq_Icc`: $L^2(0, T)$ interval-integral norm
  identity, Cauchy–Schwarz subinterval perturbation estimate, explicit threshold $M$, and
  perturbation smallness assumption `(H3)`.

## Source correspondence

* Section 1 (`main.tex`, lines 210–216, 227–230): Dirichlet
  eigenvalue problem `(1.3)` (`IsDirichletEigenvalue`, `IsClassicalDirichletEigenvalue`,
  `isLeast_dirichletEigenvalue`, `isLeast_classicalDirichletEigenvalue`), perturbation threshold
  $M$ (`perturbationThreshold`), and assumption `(H3)` (`AssumptionH3`, `assumptionH3_iff_exists`,
  `sum_range_abs_impulse_eq_Icc`).
* Section 2 (`main.tex`, lines 244–275, 321–325, 377–380, 460):
  Definition 2.1 (`IsBoundedPalaisSmale`, `isBoundedPalaisSmale_iff_isPalaisSmale`),
  Theorem 2.2 (`mountain_pass_theorem`; note that line 257 writes $C([0, T], E)$
  with an unbound parameter $T$ in a typographical slip for the unit-interval path space
  $C([0, 1], E)$ matching $\max_{s \in [0, 1]} I(g(s))$ on line 256 and Rabinowitz [14],
  Theorem 2.2, modeled by `TauCeti.originMountainPassPaths e`), the Poincaré inequality on
  lines 260–261 (`poincare_inequality_d1p0`, `poincare_inequality_w1p0`), the $L^2$ norm identity
  on line 267 (`norm_sq_lp_Ioo_eq_intervalIntegral`), the supremum bound `(2.1)`
  (`embeddingConst`, `norm_intervalRepresentativeL_le_embeddingConst`,
  `norm_w1p0_intervalRepresentativeL_le_embeddingConst`), the oscillation bound `(2.6)`
  (`abs_sub_intervalRepresentativeL_le_two_embeddingConst`), the impulse-jump bound `(2.8)`
  (`abs_sum_impulse_jump_le`), and the subinterval perturbation estimate
  (`abs_subinterval_perturbation_integral_le`).

## Formalization Notes

* Typographical note on Theorem 2.2 (`main.tex`, line 257 of `arXiv:2103.16114v1`): the
  admissible path family is printed as $\Gamma = \{g \in C([0, T], E) \mid g(0) = 0,\, g(1) = e\}$
  with an unbound symbol $T$ in the general Banach-space theorem statement, whereas line 256 takes
  $\max_{s \in [0, 1]} I(g(s))$ and the cited source (Rabinowitz [14], Theorem 2.2) uses
  $C([0, 1], E)$. In `mountain_pass_theorem`, the minimax value is taken over the unit-interval
  path space `TauCeti.originMountainPassPaths e` (`TauCeti.originMountainPassLevel I e`).
-/

public section

open Bornology Filter Function MeasureTheory Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2103_16114

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Bounded-value Palais–Smale condition and Banach Mountain Pass theorem -/

/-- Bounded-value Palais–Smale compactness condition on a real normed space $E$: every sequence
$u : \mathbb{N} \to E$ along which $I \circ u$ is bounded in $\mathbb{R}$ and $I'(u_k) \to 0$ in
the dual operator norm admits a convergent subsequence in $E$. -/
@[expose, nolint defsWithUnderscore]
def IsBoundedPalaisSmale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E → ℝ) : Prop :=
  ∀ u : ℕ → E, Bornology.IsBounded (Set.range (I ∘ u)) →
    Filter.Tendsto (fun k ↦ fderiv ℝ I (u k)) Filter.atTop (𝓝 0) →
    ∃ u_star : E, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Filter.Tendsto (u ∘ σ) Filter.atTop (𝓝 u_star)

/-- Definitional unfolding of `IsBoundedPalaisSmale`. -/
theorem isBoundedPalaisSmale_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : E → ℝ) :
    IsBoundedPalaisSmale I =
      (∀ u : ℕ → E, Bornology.IsBounded (Set.range (I ∘ u)) →
        Filter.Tendsto (fun k ↦ fderiv ℝ I (u k)) Filter.atTop (𝓝 0) →
        ∃ u_star : E, ∃ σ : ℕ → ℕ,
          StrictMono σ ∧ Filter.Tendsto (u ∘ σ) Filter.atTop (𝓝 u_star)) := rfl

@[simp, grind =]
theorem isBoundedPalaisSmale_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : E → ℝ} :
    IsBoundedPalaisSmale I ↔
      ∀ u : ℕ → E, Bornology.IsBounded (Set.range (I ∘ u)) →
        Filter.Tendsto (fun k ↦ fderiv ℝ I (u k)) Filter.atTop (𝓝 0) →
        ∃ u_star : E, ∃ σ : ℕ → ℕ,
          StrictMono σ ∧ Filter.Tendsto (u ∘ σ) Filter.atTop (𝓝 u_star) := Iff.rfl

/-- Equivalence between the bounded-value Palais–Smale condition `IsBoundedPalaisSmale` and the
global levelwise Palais–Smale condition `TauCeti.IsPalaisSmale` on any real normed space. -/
theorem isBoundedPalaisSmale_iff_isPalaisSmale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : E → ℝ} : IsBoundedPalaisSmale I ↔ TauCeti.IsPalaisSmale I := by
  rw [isBoundedPalaisSmale_iff, TauCeti.isPalaisSmale_iff]
  refine ⟨fun h c ↦ TauCeti.isPalaisSmaleAt_iff.mpr fun u hu ↦
    h u (Metric.isBounded_range_of_tendsto (I ∘ u) hu.tendsto_apply) hu.tendsto_fderiv,
    fun hps u hbdd hfd ↦ ?_⟩
  obtain ⟨c, -, φ, hφ, hlim_c⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  have hps_sub : TauCeti.IsPalaisSmaleSeqAt I c (u ∘ φ) :=
    TauCeti.isPalaisSmaleSeqAt_iff.mpr
      ⟨hlim_c, tendsto_zero_iff_norm_tendsto_zero.mp (hfd.comp hφ.tendsto_atTop)⟩
  obtain ⟨u_star, ψ, hψ, hlim_u⟩ := TauCeti.isPalaisSmaleAt_iff.mp (hps c) (u ∘ φ) hps_sub
  exact ⟨u_star, φ ∘ ψ, hφ.comp hψ, hlim_u⟩

/-- **Banach-space Mountain Pass theorem.** Let $E$ be a real Banach space and let
$I \in C^1(E, \mathbb{R})$ satisfy `IsBoundedPalaisSmale I` with $I(0) = 0$. If there exist
$\rho > 0$, $\alpha > 0$, and $e \in E \setminus B_\rho(0)$ such that $I(u) \ge \alpha$ whenever
$\|u\| = \rho$ and $I(e) \le 0$, then the minimax level
$c = \inf_{\gamma \in \Gamma} \sup_{s \in [0, 1]} I(\gamma(s))$ satisfies $c \ge \alpha$ and is
attained at a critical point $u \in E \setminus \{0, e\}$ with $I(u) = c$ and $I'(u) = 0$. -/
theorem mountain_pass_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {I : E → ℝ} (hI : ContDiff ℝ 1 I) (hps : IsBoundedPalaisSmale I)
    (hI0 : I 0 = 0) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hsphere : ∀ u ∈ Metric.sphere (0 : E) ρ, α ≤ I u) {e : E}
    (he_out : e ∈ (Metric.ball (0 : E) ρ)ᶜ) (he_le : I e ≤ 0) :
    α ≤ TauCeti.originMountainPassLevel I e ∧
      ∃ u : E, u ≠ 0 ∧ u ≠ e ∧ I u = TauCeti.originMountainPassLevel I e ∧ fderiv ℝ I u = 0 := by
  have hle : ρ ≤ ‖e‖ := by simpa [Metric.mem_ball, dist_zero_right] using he_out
  have hlt : ρ < ‖e‖ := lt_of_le_of_ne hle fun heq ↦ by
    linarith [hsphere e (by simp [heq.symm])]
  have hmp : TauCeti.HasMountainPassGeometry I e ρ α :=
    TauCeti.hasMountainPassGeometry_iff.mpr
      ⟨hρ, hα, hlt, hI0.le, he_le, fun u hu ↦ hsphere u (by simp [hu])⟩
  exact ⟨hmp.le_mountainPassLevel hI.continuous,
    hmp.exists_critical_point_of_isPalaisSmale hI
      (isBoundedPalaisSmale_iff_isPalaisSmale.mp hps)⟩

/-! ### 2. Homogeneous Dirichlet eigenvalue problem and Poincaré inequalities -/

section DirichletEigenvalues

local instance instIsFiniteMeasureRestrictIooPrelim {T : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma intervalRepresentativeL_intervalGradientCLE {T : ℝ} (hT : 0 < T)
    (u : TauCeti.W1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) :
    TauCeti.D1p0.intervalRepresentativeL hT
      (TauCeti.W1p0.intervalGradientCLE (by norm_num) hT u) =
      TauCeti.W1p.intervalRepresentativeL hT (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) := by
  rw [TauCeti.D1p0.intervalRepresentativeL_def]
  simp

/-- Weak formulation of the one-dimensional homogeneous Dirichlet eigenvalue problem
$-u'' = \lambda u$ on $(0, T)$ ($T > 0$) with $u(0) = u(T) = 0$: there exists a nonzero
$u \in W_0^{1,2}(0, T)$ satisfying
$\int_0^T u'(\tau) v'(\tau)\,d\tau = \lambda \int_0^T u(\tau) v(\tau)\,d\tau$ for every
$v \in W_0^{1,2}(0, T)$. -/
@[expose, nolint defsWithUnderscore]
def IsDirichletEigenvalue {T : ℝ} (hT : 0 < T) (lam : ℝ) : Prop :=
  ∃ u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2, u ≠ 0 ∧
    ∀ v : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
      (∫ τ in (0 : ℝ)..T,
        TauCeti.W1p.gradient (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ *
          TauCeti.W1p.gradient
            (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ) =
      lam * ∫ τ in (0 : ℝ)..T,
        TauCeti.W1p.intervalRepresentativeL hT
          (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 T hT.le τ) *
        TauCeti.W1p.intervalRepresentativeL hT
          (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 T hT.le τ)

/-- Definitional unfolding of `IsDirichletEigenvalue`. -/
theorem isDirichletEigenvalue_def {T : ℝ} (hT : 0 < T) (lam : ℝ) :
    IsDirichletEigenvalue hT lam =
      (∃ u : TauCeti.W1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2, u ≠ 0 ∧
        ∀ v : TauCeti.W1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2,
          (∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ) =
          lam * ∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.intervalRepresentativeL hT (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
              (projIcc 0 T hT.le τ) *
            TauCeti.W1p.intervalRepresentativeL hT (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
              (projIcc 0 T hT.le τ)) := rfl

@[simp↓, grind =]
theorem isDirichletEigenvalue_iff {T : ℝ} {hT : 0 < T} {lam : ℝ} :
    IsDirichletEigenvalue hT lam ↔
      ∃ u : TauCeti.W1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2, u ≠ 0 ∧
        ∀ v : TauCeti.W1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2,
          (∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ) =
          lam * ∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.intervalRepresentativeL hT (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
              (projIcc 0 T hT.le τ) *
            TauCeti.W1p.intervalRepresentativeL hT (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
              (projIcc 0 T hT.le τ) := Iff.rfl

/-- Classical $C^2([0, T])$ formulation of the one-dimensional homogeneous Dirichlet eigenvalue
problem $-u''(\tau) = \lambda u(\tau)$ on $[0, T]$ with $u(0) = u(T) = 0$ and $u$ not identically
zero on $[0, T]$. -/
@[expose, nolint defsWithUnderscore]
def IsClassicalDirichletEigenvalue (T lam : ℝ) : Prop :=
  ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
    (∃ τ ∈ Set.Icc 0 T, u τ ≠ 0) ∧
    u 0 = 0 ∧ u T = 0 ∧
    ∀ τ ∈ Set.Icc 0 T, -derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) τ = lam * u τ

/-- Definitional unfolding of `IsClassicalDirichletEigenvalue`. -/
theorem isClassicalDirichletEigenvalue_def (T lam : ℝ) :
    IsClassicalDirichletEigenvalue T lam =
      (∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
        (∃ τ ∈ Set.Icc 0 T, u τ ≠ 0) ∧
        u 0 = 0 ∧ u T = 0 ∧
        ∀ τ ∈ Set.Icc 0 T,
          -derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) τ = lam * u τ) := rfl

@[simp, grind =]
theorem isClassicalDirichletEigenvalue_iff {T lam : ℝ} :
    IsClassicalDirichletEigenvalue T lam ↔
      ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
        (∃ τ ∈ Set.Icc 0 T, u τ ≠ 0) ∧
        u 0 = 0 ∧ u T = 0 ∧
        ∀ τ ∈ Set.Icc 0 T,
          -derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) τ = lam * u τ := Iff.rfl

/-- The principal Dirichlet eigenvalue $\lambda_1 = (\pi / T)^2$
(`Sobolev.dirichletPrincipalEigenvalue 0 T`) is the least weak Dirichlet eigenvalue on $(0, T)$
for every $T > 0$. -/
theorem isLeast_dirichletEigenvalue {T : ℝ} (hT : 0 < T) :
    IsLeast {lam : ℝ | IsDirichletEigenvalue hT lam}
      (Sobolev.dirichletPrincipalEigenvalue 0 T) := by
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, isDirichletEigenvalue_iff]
    let e := TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hT
    let s := TauCeti.D1p0.dirichletSineMode hT
    refine ⟨e.symm s, fun h0 ↦ TauCeti.D1p0.dirichletSineMode_ne_zero hT
      (e.symm.injective (h0.trans (map_zero e.symm).symm)), fun v ↦ ?_⟩
    let gv := e v
    let φ : ℝ → ℝ := fun τ ↦ (Real.pi / T) * Real.cos (Real.pi * τ / T)
    have hφ_cd : ContDiff ℝ 1 φ := by dsimp [φ]; fun_prop
    have hφ_deriv : ∀ τ : ℝ,
        deriv φ τ = -(Real.pi / T) ^ 2 * Real.sin (Real.pi * τ / T) := fun τ ↦ by
      have hlin : HasDerivAt (fun x ↦ Real.pi * x / T) (Real.pi / T) τ := by
        simpa [mul_div_assoc] using ((hasDerivAt_id τ).const_mul Real.pi).div_const T
      exact (((Real.hasDerivAt_cos _).comp τ hlin).const_mul (Real.pi / T)).deriv.trans (by ring)
    have hgv_int : IntervalIntegrable (gv : ℝ → ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        ((Lp.memLp (gv : Lp ℝ 2 (volume.restrict (Ioo 0 T)))).integrable one_le_two)
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      hT.le hφ_cd hgv_int
    rw [TauCeti.D1p0.intervalIntegral_eq_zero hT.le gv, smul_zero, zero_sub] at hibp
    have hlhs : (∫ τ in (0 : ℝ)..T,
          TauCeti.W1p.gradient (e.symm s : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
            TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ) =
        ∫ τ in (0 : ℝ)..T, φ τ * (gv : ℝ → ℝ) τ := by
      rw [TauCeti.W1p0.gradient_intervalGradientCLE_symm,
        ← TauCeti.W1p0.coe_intervalGradientCLE (by norm_num) hT v,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.D1p0.coe_dirichletSineMode_ae hT] with τ hτ
      simp only [s, gv, e, φ, hτ, sub_zero]
    have hrhs : (∫ τ in (0 : ℝ)..T, deriv φ τ • ∫ r in (0 : ℝ)..τ, (gv : ℝ → ℝ) r) =
        -(Sobolev.dirichletPrincipalEigenvalue 0 T * ∫ τ in (0 : ℝ)..T,
          TauCeti.W1p.intervalRepresentativeL hT
            (e.symm s : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) (projIcc 0 T hT.le τ) *
          TauCeti.W1p.intervalRepresentativeL hT
            (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) (projIcc 0 T hT.le τ)) := by
      rw [← intervalRepresentativeL_intervalGradientCLE hT (e.symm s),
        ← intervalRepresentativeL_intervalGradientCLE hT v, e.apply_symm_apply,
        Sobolev.dirichletPrincipalEigenvalue_def, sub_zero,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hT.le] at hτ
      rw [hφ_deriv τ, smul_eq_mul, projIcc_of_mem hT.le hτ,
        ← TauCeti.D1p0.intervalRepresentativeL_apply hT gv ⟨τ, hτ⟩,
        TauCeti.D1p0.intervalRepresentativeL_dirichletSineMode hT ⟨τ, hτ⟩]
      simp only [gv, e, sub_zero]
      ring
    simp only [smul_eq_mul] at hibp hrhs
    linarith [hlhs, hrhs, hibp]
  · intro lam hlam
    obtain ⟨u, hu_ne, hweak⟩ := isDirichletEigenvalue_iff.mp hlam
    let g := TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hT u
    have hg_ne : g ≠ 0 :=
      (TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hT).map_ne_zero_iff.mpr
        hu_ne
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have htest := hweak u
    simp only [← sq, ← TauCeti.W1p0.coe_intervalGradientCLE (by norm_num) hT u,
      ← intervalRepresentativeL_intervalGradientCLE hT u] at htest
    rw [← TauCeti.D1p0.norm_sq_eq_intervalIntegral hT.le g] at htest
    set J : ℝ := ∫ τ in (0 : ℝ)..T,
      (TauCeti.D1p0.intervalRepresentativeL hT g (projIcc 0 T hT.le τ)) ^ 2
    have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
    have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn fun hJ0 ↦ by
      rw [← hJ0, mul_zero] at htest; linarith
    have hpoinc := TauCeti.D1p0.integral_intervalRepresentativeL_sq_le_poincare hT g
    have hlam₁_pos := Sobolev.dirichletPrincipalEigenvalue_pos hT
    have hmul : Sobolev.dirichletPrincipalEigenvalue 0 T * J ≤ lam * J := by
      have h1 := mul_le_mul_of_nonneg_left hpoinc hlam₁_pos.le
      rw [← mul_assoc, mul_one_div_cancel hlam₁_pos.ne', one_mul, htest] at h1
      exact h1
    exact le_of_mul_le_mul_right hmul hJ_pos

private lemma pos_intervalIntegral_of_continuousOn_nonneg {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ τ ∈ Icc 0 T, 0 ≤ f τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc 0 T) (hf_pos : 0 < f τ₀) :
    0 < ∫ τ in (0 : ℝ)..T, f τ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_cont τ₀ hτ₀) (f τ₀ / 2)
    (half_pos hf_pos)
  let c : ℝ := max 0 (τ₀ - δ / 2)
  let d : ℝ := min T (τ₀ + δ / 2)
  have h0c : 0 ≤ c := le_max_left _ _
  have hdT : d ≤ T := min_le_left _ _
  have hcd : c < d := lt_min (max_lt hT (by linarith [hτ₀.2])) (max_lt (by linarith [hτ₀.1])
    (by linarith))
  have hsub : ∀ τ ∈ Icc c d, f τ₀ / 2 ≤ f τ := fun τ hτ ↦ by
    have hdist : dist τ τ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right 0 (τ₀ - δ / 2)],
        by linarith [hτ.2, min_le_right T (τ₀ + δ / 2)]⟩
    have hlt := hδ ⟨h0c.trans hτ.1, hτ.2.trans hdT⟩ hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hint : IntegrableOn f (Ioc 0 T) volume :=
    hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hle : ∫ τ in c..d, f τ ≤ ∫ τ in (0 : ℝ)..T, f τ := by
    rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ hf_nn τ (Ioc_subset_Icc_self hτ))
      (Ioc_subset_Ioc h0c hdT).eventuallySubset
  have hI2 : (d - c) * (f τ₀ / 2) ≤ ∫ τ in c..d, f τ := by
    have hm := intervalIntegral.integral_mono_on hcd.le (intervalIntegrable_const (μ := volume))
      ((hf_cont.mono (Icc_subset_Icc h0c hdT)).intervalIntegrable_of_Icc hcd.le) hsub
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [mul_pos (sub_pos.mpr hcd) (half_pos hf_pos)]

/-- The principal Dirichlet eigenvalue $\lambda_1 = (\pi / T)^2$
(`Sobolev.dirichletPrincipalEigenvalue 0 T`) is the least classical $C^2([0, T])$ Dirichlet
eigenvalue on $[0, T]$ for every $T > 0$. -/
theorem isLeast_classicalDirichletEigenvalue {T : ℝ} (hT : 0 < T) :
    IsLeast {lam : ℝ | IsClassicalDirichletEigenvalue T lam}
      (Sobolev.dirichletPrincipalEigenvalue 0 T) := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, isClassicalDirichletEigenvalue_iff]
    let u : ℝ → ℝ := fun τ ↦ Real.sin (Real.pi * τ / T)
    let u₁ : ℝ → ℝ := fun τ ↦ (Real.pi / T) * Real.cos (Real.pi * τ / T)
    have hlin : ∀ τ : ℝ, HasDerivAt (fun x ↦ Real.pi * x / T) (Real.pi / T) τ := fun τ ↦ by
      simpa [mul_div_assoc] using ((hasDerivAt_id τ).const_mul Real.pi).div_const T
    have hu_der : ∀ τ : ℝ, HasDerivAt u (u₁ τ) τ := fun τ ↦
      ((Real.hasDerivAt_sin _).comp τ (hlin τ)).congr_deriv (by dsimp [u₁]; ring)
    have hu₁_der : ∀ τ : ℝ, HasDerivAt u₁ (-(Real.pi / T) ^ 2 * u τ) τ := fun τ ↦
      (((Real.hasDerivAt_cos _).comp τ (hlin τ)).const_mul (Real.pi / T)).congr_deriv
        (by dsimp [u]; ring)
    have hdu_eq : EqOn (derivWithin u (Icc 0 T)) u₁ (Icc 0 T) := fun τ hτ ↦
      (hu_der τ).hasDerivWithinAt.derivWithin (huniq τ hτ)
    refine ⟨u, (by dsimp [u]; fun_prop : ContDiff ℝ 2 u).contDiffOn,
      ⟨T / 2, ⟨by positivity, by linarith⟩, ?_⟩, by simp [u], ?_, fun τ hτ ↦ ?_⟩
    · dsimp [u]
      rw [show Real.pi * (T / 2) / T = Real.pi / 2 by field_simp [hT.ne'], Real.sin_pi_div_two]
      exact one_ne_zero
    · dsimp [u]; rw [mul_div_cancel_right₀ Real.pi hT.ne', Real.sin_pi]
    · have hd2 : derivWithin (derivWithin u (Icc 0 T)) (Icc 0 T) τ =
          -(Real.pi / T) ^ 2 * u τ :=
        ((hu₁_der τ).hasDerivWithinAt.congr hdu_eq (hdu_eq hτ)).derivWithin (huniq τ hτ)
      rw [hd2, Sobolev.dirichletPrincipalEigenvalue_def, sub_zero]
      ring
  · intro lam hlam
    obtain ⟨u, hu_c2, ⟨τ₀, hτ₀, hu_ne⟩, hu0, huT, heq⟩ :=
      isClassicalDirichletEigenvalue_iff.mp hlam
    let u₁ : ℝ → ℝ := derivWithin u (Icc 0 T)
    let u₂ : ℝ → ℝ := derivWithin u₁ (Icc 0 T)
    have hu_c1 : ContDiffOn ℝ 1 u (Icc 0 T) := hu_c2.of_le (by norm_num)
    have hu₁_c1 : ContDiffOn ℝ 1 u₁ (Icc 0 T) := hu_c2.derivWithin huniq (by norm_num)
    have hu_cont : ContinuousOn u (Icc 0 T) := hu_c1.continuousOn
    have hu₁_cont : ContinuousOn u₁ (Icc 0 T) := hu₁_c1.continuousOn
    have hprod_der : ∀ τ ∈ Ioo 0 T,
        HasDerivAt (fun x ↦ u x * u₁ x) ((u₁ τ) ^ 2 - lam * (u τ) ^ 2) τ := fun τ hτ ↦ by
      have hnhds : Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      have hd1 : HasDerivAt u (u₁ τ) τ := by
        rw [show u₁ τ = deriv u τ from derivWithin_of_mem_nhds hnhds]
        exact (((hu_c1 τ (Ioo_subset_Icc_self hτ)).contDiffAt hnhds).differentiableAt
          one_ne_zero).hasDerivAt
      have hd2 : HasDerivAt u₁ (u₂ τ) τ := by
        rw [show u₂ τ = deriv u₁ τ from derivWithin_of_mem_nhds hnhds]
        exact (((hu₁_c1 τ (Ioo_subset_Icc_self hτ)).contDiffAt hnhds).differentiableAt
          one_ne_zero).hasDerivAt
      have hu₂_eq : u₂ τ = -(lam * u τ) := neg_eq_iff_eq_neg.mp (heq τ (Ioo_subset_Icc_self hτ))
      exact (hd1.mul hd2).congr_deriv (by rw [hu₂_eq]; ring)
    have hcont_rhs : ContinuousOn (fun τ ↦ (u₁ τ) ^ 2 - lam * (u τ) ^ 2) (Icc 0 T) :=
      (hu₁_cont.pow 2).sub (continuousOn_const.mul (hu_cont.pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hu_cont.mul hu₁_cont) hprod_der (hcont_rhs.intervalIntegrable_of_Icc hT.le)
    simp only [Pi.mul_apply, hu0, huT, zero_mul, sub_self] at hftc
    have hi1 : IntervalIntegrable (fun y ↦ u₁ y ^ 2) volume 0 T :=
      (hu₁_cont.pow 2).intervalIntegrable_of_Icc hT.le
    have hi2 : IntervalIntegrable (fun y ↦ lam * u y ^ 2) volume 0 T :=
      (continuousOn_const.mul (hu_cont.pow 2)).intervalIntegrable_of_Icc hT.le
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    have hderiv_eq : (∫ τ in (0 : ℝ)..T, (u₁ τ) ^ 2) = ∫ τ in (0 : ℝ)..T, (deriv u τ) ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [show u₁ τ = deriv u τ from derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
    have hrayleigh : (∫ τ in (0 : ℝ)..T, (deriv u τ) ^ 2) = lam * ∫ τ in (0 : ℝ)..T, (u τ) ^ 2 := by
      linarith
    have hpoinc := Sobolev.integral_sq_le_poincare_of_contDiffOn hT hu_c1 hu0 huT
    rw [hrayleigh] at hpoinc
    have hJ_pos : 0 < ∫ τ in (0 : ℝ)..T, (u τ) ^ 2 :=
      pos_intervalIntegral_of_continuousOn_nonneg hT (hu_cont.pow 2)
        (fun τ _ ↦ sq_nonneg (u τ)) hτ₀ (sq_pos_of_ne_zero hu_ne)
    have hlam₁_pos := Sobolev.dirichletPrincipalEigenvalue_pos hT
    have hmul : Sobolev.dirichletPrincipalEigenvalue 0 T * (∫ τ in (0 : ℝ)..T, (u τ) ^ 2) ≤
        lam * ∫ τ in (0 : ℝ)..T, (u τ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpoinc hlam₁_pos.le
      rw [← mul_assoc, mul_one_div_cancel hlam₁_pos.ne', one_mul] at h1
      exact h1
    exact le_of_mul_le_mul_right hmul hJ_pos

/-- **Sharp one-dimensional Poincaré inequality on `D^{1,2}_0(0, T)`.** For $T > 0$ and
$u \in D_0^{1,2}(0, T)$,
$\int_0^T |u(\tau)|^2\,d\tau \le \lambda_1^{-1} \int_0^T |u'(\tau)|^2\,d\tau$ with
$\lambda_1 = (\pi / T)^2$. -/
theorem poincare_inequality_d1p0 {T : ℝ} (hT : 0 < T)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    (∫ τ in (0 : ℝ)..T,
      (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ)) ^ 2) ≤
    (1 / Sobolev.dirichletPrincipalEigenvalue 0 T) *
      ∫ τ in (0 : ℝ)..T, ((u : ℝ → ℝ) τ) ^ 2 := by
  rw [← TauCeti.D1p0.norm_sq_eq_intervalIntegral hT.le u]
  exact TauCeti.D1p0.integral_intervalRepresentativeL_sq_le_poincare hT u

/-- **Sharp one-dimensional Poincaré inequality on `W^{1,2}_0(0, T)`.** For $T > 0$ and
$u \in W_0^{1,2}(0, T)$,
$\int_0^T |u(\tau)|^2\,d\tau \le \lambda_1^{-1} \int_0^T |u'(\tau)|^2\,d\tau$ with
$\lambda_1 = (\pi / T)^2$. -/
theorem poincare_inequality_w1p0 {T : ℝ} (hT : 0 < T)
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    (∫ τ in (0 : ℝ)..T,
      (TauCeti.W1p.intervalRepresentativeL hT
        (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
        (Set.projIcc 0 T hT.le τ)) ^ 2) ≤
    (1 / Sobolev.dirichletPrincipalEigenvalue 0 T) *
      ∫ τ in (0 : ℝ)..T,
        (TauCeti.W1p.gradient
          (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ) ^ 2 := by
  have h := poincare_inequality_d1p0 hT (TauCeti.W1p0.intervalGradientCLE (by norm_num) hT u)
  rwa [intervalRepresentativeL_intervalGradientCLE hT u,
    TauCeti.W1p0.coe_intervalGradientCLE (by norm_num) hT u] at h

end DirichletEigenvalues

/-! ### 3. Embedding constant $\beta$, uniform/impulse/perturbation estimates, and `(H3)` -/

/-- Supremum Sobolev embedding constant $\beta = (T \lambda_1)^{-1/2} + T^{1/2}$ on $[0, T]$,
where $\lambda_1 = (\pi / T)^2$ is `Sobolev.dirichletPrincipalEigenvalue 0 T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def embeddingConst (T : ℝ) : ℝ :=
  (T * Sobolev.dirichletPrincipalEigenvalue 0 T) ^ (-(1 / 2 : ℝ)) + T ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `embeddingConst`. -/
theorem embeddingConst_def (T : ℝ) :
    embeddingConst T =
      (T * Sobolev.dirichletPrincipalEigenvalue 0 T) ^ (-(1 / 2 : ℝ)) + T ^ (1 / 2 : ℝ) := rfl

/-- Strict positivity of `embeddingConst T` for $T > 0$. -/
theorem embeddingConst_pos {T : ℝ} (hT : 0 < T) : 0 < embeddingConst T := by
  rw [embeddingConst_def]
  exact add_pos (Real.rpow_pos_of_pos (mul_pos hT (Sobolev.dirichletPrincipalEigenvalue_pos hT)) _)
    (Real.rpow_pos_of_pos hT _)

/-- Closed-form identity $\beta = \sqrt{T}\,(\pi^{-1} + 1)$ for $T > 0$. -/
theorem embeddingConst_eq_sqrt_mul {T : ℝ} (hT : 0 < T) :
    embeddingConst T = Real.sqrt T * ((Real.pi)⁻¹ + 1) := by
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  let q : ℝ := Real.pi / Real.sqrt T
  have hq_pos : 0 < q := div_pos Real.pi_pos hsqrt_pos
  have hprod : T * Sobolev.dirichletPrincipalEigenvalue 0 T = q ^ (2 : ℝ) := by
    rw [Sobolev.dirichletPrincipalEigenvalue_def, sub_zero, Real.rpow_two]
    simp only [q, div_pow, Real.sq_sqrt hT.le]
    field_simp [hT.ne']
  rw [embeddingConst_def, hprod, ← Real.rpow_mul hq_pos.le,
    show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← Real.sqrt_eq_rpow]
  dsimp only [q]
  rw [inv_div]
  ring

/-- Uniform supremum bound $\|u\|_\infty \le \beta \|u\|$ on $D_0^{1,2}(0, T)$ for $T > 0$. -/
theorem norm_intervalRepresentativeL_le_embeddingConst {T : ℝ} (hT : 0 < T)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    ‖TauCeti.D1p0.intervalRepresentativeL hT u‖ ≤ embeddingConst T * ‖u‖ := by
  have hsharp := TauCeti.D1p0.norm_intervalRepresentativeL_le hT u
  rw [sub_zero] at hsharp
  refine hsharp.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  rw [embeddingConst_eq_sqrt_mul hT]
  nlinarith [inv_nonneg.mpr Real.pi_pos.le, Real.sqrt_nonneg T]

/-- Uniform supremum bound $\|u\|_\infty \le \beta \|u'\|_{L^2}$ on $W_0^{1,2}(0, T)$ ($T > 0$). -/
theorem norm_w1p0_intervalRepresentativeL_le_embeddingConst {T : ℝ} (hT : 0 < T)
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    ‖TauCeti.W1p.intervalRepresentativeL hT
      (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)‖ ≤
    embeddingConst T * ‖TauCeti.W1p0.intervalGradientCLE (by norm_num) hT u‖ := by
  rw [← intervalRepresentativeL_intervalGradientCLE hT u]
  exact norm_intervalRepresentativeL_le_embeddingConst hT _

/-- Pointwise oscillation bound $|u(x) - u(y)| \le 2 \beta \|u\|$ for all $x, y \in [0, T]$ and
$u \in D_0^{1,2}(0, T)$ ($T > 0$). -/
theorem abs_sub_intervalRepresentativeL_le_two_embeddingConst {T : ℝ} (hT : 0 < T)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) (x y : Set.Icc 0 T) :
    |TauCeti.D1p0.intervalRepresentativeL hT u x -
      TauCeti.D1p0.intervalRepresentativeL hT u y| ≤
    2 * embeddingConst T * ‖u‖ := by
  let f := TauCeti.D1p0.intervalRepresentativeL hT u
  have hx : |f x| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm x
  have hy : |f y| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm y
  have hfn : ‖f‖ ≤ embeddingConst T * ‖u‖ := norm_intervalRepresentativeL_le_embeddingConst hT u
  linarith [abs_sub (f x) (f y)]

/-- Impulse-jump linear functional bound
$\bigl|\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) u(t_i)\bigr| \le
\bigl(\sum_{i=1}^N |\alpha_{i-1} - \alpha_i|\bigr) \beta \|u\|$ on $D_0^{1,2}(0, T)$ ($T > 0$). -/
theorem abs_sum_impulse_jump_le (N : ℕ) {T : ℝ} (hT : 0 < T) (t αImp : ℕ → ℝ)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    |∑ i ∈ Finset.Icc 1 N,
      (αImp (i - 1) - αImp i) *
        TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t i))| ≤
    (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ‖u‖ := by
  let f := TauCeti.D1p0.intervalRepresentativeL hT u
  calc
    |∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) * f (projIcc 0 T hT.le (t i))|
        ≤ ∑ i ∈ Finset.Icc 1 N, |(αImp (i - 1) - αImp i) * f (projIcc 0 T hT.le (t i))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i| * ‖f‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm (projIcc 0 T hT.le (t i))) (abs_nonneg _)
    _ = (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * (embeddingConst T * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_intervalRepresentativeL_le_embeddingConst hT u)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) * embeddingConst T * ‖u‖ := by ring

/-- Interval-integral representation $\|p\|_{L^2(0, T)}^2 = \int_0^T |p(\tau)|^2\,d\tau$ for
$0 \le T$ and $p \in L^2(0, T)$. -/
theorem norm_sq_lp_Ioo_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    ‖p‖ ^ 2 = ∫ τ in (0 : ℝ)..T, ((p : ℝ → ℝ) τ) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq p, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Subinterval Cauchy–Schwarz and oscillation bound: for an impulsive partition `hpart` of
$[0, T]$, $p \in L^2(0, T)$, $u \in D_0^{1,2}(0, T)$, and $i \le N$,
$\bigl|\int_{s_i}^{t_{i+1}} p(\tau)\,(u(\tau) - u(t_{i+1}))\,d\tau\bigr| \le
2 \beta \|u\| \sqrt{t_{i+1} - s_i}\,\|p\|_{L^2(0, T)}$. -/
theorem abs_subinterval_perturbation_integral_le {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) {i : ℕ} (hi : i ≤ N) :
    |∫ τ in Set.Ioc (s i) (t (i + 1)),
      (p : ℝ → ℝ) τ *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
          (Set.projIcc 0 T hpart.horizon_pos.le τ) -
         TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
          (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1))))| ≤
    2 * embeddingConst T * ‖u‖ * Real.sqrt (t (i + 1) - s i) * ‖p‖ := by
  let J : Set ℝ := Ioo (s i) (t (i + 1))
  let w : ℝ → ℝ := fun τ ↦
    TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u (projIcc 0 T hpart.horizon_pos.le τ) -
      TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
        (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))
  have hw_le : ∀ τ : ℝ, |w τ| ≤ 2 * embeddingConst T * ‖u‖ := fun τ ↦
    abs_sub_intervalRepresentativeL_le_two_embeddingConst hpart.horizon_pos u _ _
  have hC_nn : 0 ≤ 2 * embeddingConst T * ‖u‖ :=
    mul_nonneg (mul_nonneg zero_le_two (embeddingConst_pos hpart.horizon_pos).le) (norm_nonneg u)
  have hp_J : MemLp (p : ℝ → ℝ) 2 (volume.restrict J) :=
    (Lp.memLp p).mono_measure (Measure.restrict_mono (hpart.Ioo_subset hi) le_rfl)
  have : IsFiniteMeasure (volume.restrict J) := Real.isFiniteMeasure_restrict_Ioo (s i) (t (i + 1))
  let g : Lp ℝ 2 (volume.restrict J) := hp_J.toLp (p : ℝ → ℝ)
  have hg_norm : ‖g‖ ≤ ‖p‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp p).eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono (hpart.Ioo_subset hi) le_rfl))
  have hcs := Lp.integral_norm_le_mul_norm g
  rw [Measure.restrict_apply_univ, show 1 - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr (hpart.s_lt_t_succ hi)).le] at hcs
  have hp_l1 : ∫ τ in J, ‖(p : ℝ → ℝ) τ‖ ≤ Real.sqrt (t (i + 1) - s i) * ‖p‖ :=
    (integral_congr_ae (hp_J.coeFn_toLp.mono fun _ hτ ↦ congrArg norm hτ.symm)).trans_le
      (hcs.trans (mul_le_mul_of_nonneg_left hg_norm (Real.sqrt_nonneg _)))
  rw [integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  calc
    ‖∫ τ in J, (p : ℝ → ℝ) τ * w τ‖
        ≤ ∫ τ in J, ‖(p : ℝ → ℝ) τ * w τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in J, ‖(p : ℝ → ℝ) τ‖ * (2 * embeddingConst T * ‖u‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hp_J.integrable one_le_two).norm).mul_const _) (Eventually.of_forall fun τ ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_eq_abs (w τ)]
        exact mul_le_mul_of_nonneg_left (hw_le τ) (norm_nonneg _)
    _ = (∫ τ in J, ‖(p : ℝ → ℝ) τ‖) * (2 * embeddingConst T * ‖u‖) := integral_mul_const _ _
    _ ≤ (Real.sqrt (t (i + 1) - s i) * ‖p‖) * (2 * embeddingConst T * ‖u‖) :=
        mul_le_mul_of_nonneg_right hp_l1 hC_nn
    _ = 2 * embeddingConst T * ‖u‖ * Real.sqrt (t (i + 1) - s i) * ‖p‖ := by ring

/-- Explicit perturbation threshold
$M = \frac{1}{8\beta^2} - \frac{1}{2}\sum_{i=1}^N |\alpha_{i-1} - \alpha_i| -
\sum_{i=0}^N \int_{s_i}^{t_{i+1}} M_i(\tau)\,d\tau$ in assumption `(H3)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbationThreshold (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) : ℝ :=
  (1 : ℝ) / (8 * (embeddingConst T) ^ 2) -
    (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) -
    ∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)), unitSphereMax (F i) τ

/-- Definitional unfolding of `perturbationThreshold`. -/
theorem perturbationThreshold_def (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ) :
    perturbationThreshold N T s t αImp F =
      (1 : ℝ) / (8 * (embeddingConst T) ^ 2) -
        (1 / 2 : ℝ) * (∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i|) -
        ∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)), unitSphereMax (F i) τ := rfl

/-- Perturbation smallness assumption `(H3)`:
$\sum_{i=0}^N \sqrt{t_{i+1} - s_i}\,\|p\|_{L^2(0, T)} < M$, where $M$ is
`perturbationThreshold N T s t αImp F`. -/
@[expose, nolint defsWithUnderscore]
def AssumptionH3 (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) : Prop :=
  (∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) <
    perturbationThreshold N T s t αImp F

/-- Definitional unfolding of `AssumptionH3`. -/
theorem assumptionH3_def (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    AssumptionH3 N T s t αImp F p =
      ((∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) <
        perturbationThreshold N T s t αImp F) := rfl

@[simp, grind =]
theorem assumptionH3_iff {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ} {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} :
    AssumptionH3 N T s t αImp F p ↔
      (∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) <
        perturbationThreshold N T s t αImp F := Iff.rfl

/-- Equivalence between `AssumptionH3` and the existentially phrased form
$\exists M \in \mathbb{R},\; M = \mathrm{perturbationThreshold} \land
\sum_{i=0}^N \sqrt{t_{i+1} - s_i}\,\|p\|_{L^2} < M$. -/
theorem assumptionH3_iff_exists {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ} {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} :
    AssumptionH3 N T s t αImp F p ↔
      ∃ M : ℝ, M = perturbationThreshold N T s t αImp F ∧
        (∑ i ∈ Finset.range (N + 1), Real.sqrt (t (i + 1) - s i) * ‖p‖) < M :=
  ⟨fun h ↦ ⟨perturbationThreshold N T s t αImp F, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩

/-- Reindexing of the absolute impulse-jump sum from zero-based `Finset.range N` (subtraction-free)
to one-based `Finset.Icc 1 N`. -/
theorem sum_range_abs_impulse_eq_Icc (N : ℕ) (αImp : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, |αImp j - αImp (j + 1)|) =
      ∑ i ∈ Finset.Icc 1 N, |αImp (i - 1) - αImp i| := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, Finset.mem_range.mp hj⟩
  · exact fun _ _ _ _ h ↦ Nat.succ.inj h
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [Nat.add_sub_cancel]

end Papers.arxiv_2103_16114

end
