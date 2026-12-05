module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.IteratedLog
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Definitions and Notation for Complex Hyperbolic Dulac Germs

This module defines the foundational geometric, asymptotic, and analytic objects from Sections 2.1,
2.2, and 3.1 of *Linearization of complex hyperbolic Dulac germs* (`arXiv:2109.00284`).

## Main declarations

* `Papers.arxiv_2109_00284.rightHalfPlane`: the open right half-plane $\mathbb{C}^+$.
* `Papers.arxiv_2109_00284.RiemannLogSurface`, `Papers.arxiv_2109_00284.logChart`,
  `Papers.arxiv_2109_00284.expNegChart`: the Riemann surface of the logarithm
  $\widetilde{\mathbb{C}}$ and its global logarithmic chart $-\log : \widetilde{\mathbb{C}} \to
  \mathbb{C}$.
* `Papers.arxiv_2109_00284.stdQuadMap`, `Papers.arxiv_2109_00284.stdQuadDomain`,
  `Papers.arxiv_2109_00284.domainTail`, `Papers.arxiv_2109_00284.stdQuadGerm`: standard
  quadratic domains $\mathcal{R}_C$ and their germs $(\mathcal{R}_C)_R$.
* `Papers.arxiv_2109_00284.domainFilter`: the uniform filter $\Re(\zeta) \to +\infty$ within a
  domain $D \subseteq \mathbb{C}$.
* `Papers.arxiv_2109_00284.ComplexDulacSeries`, `Papers.arxiv_2109_00284.HasDulacExpansionOn`,
  `Papers.arxiv_2109_00284.IsComplexDulacGerm`, `Papers.arxiv_2109_00284.IsRealDulacGerm`:
  complex and real Dulac series and germs.
* `Papers.arxiv_2109_00284.decayBound`, `Papers.arxiv_2109_00284.driftLower`,
  `Papers.arxiv_2109_00284.driftUpper`, `Papers.arxiv_2109_00284.complexIteratedLog`,
  `Papers.arxiv_2109_00284.complexLogScale`: logarithmic comparison scales
  $M_{\varepsilon, k}$, $\rho^\pm_{\beta, \varepsilon, k}$, and $\boldsymbol{L}_k$.
* `Papers.arxiv_2109_00284.IsLowerMap`, `Papers.arxiv_2109_00284.IsUpperMap`,
  `Papers.arxiv_2109_00284.IsLowerUpperPair`, `Papers.arxiv_2109_00284.stripDomain`,
  `Papers.arxiv_2109_00284.IsTypeDomain`, `Papers.arxiv_2109_00284.IsAdmissibleDomain`,
  `Papers.arxiv_2109_00284.maximalTypeDomain`, `Papers.arxiv_2109_00284.maximalInvariantSub`,
  `Papers.arxiv_2109_00284.shiftBox`: admissible $(\beta, \varepsilon, k)$-domains and
  maximal invariant subdomains.

## Source correspondence

* Section 2.1 (`main.tex`, lines 246–388).
* Section 2.2 (`main.tex`, lines 391–422).
* Section 3.1 & Notation (`main.tex`, lines 472–544, 696–710).

## Formalization notes

None in definitions; see `README.md#formalization-notes` for Theorem A (ii) left-boundary
precision.
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2109_00284

/-! ### 1. Right Half-Plane, Riemann Surface of the Logarithm, and Standard Quadratic Domains -/

/-- The open right half-plane $\mathbb{C}^+ = \{\zeta \in \mathbb{C} : \Re(\zeta) > 0\}$. -/
def rightHalfPlane : Set ℂ :=
  {ζ : ℂ | 0 < ζ.re}

/-- Definitional formula for `rightHalfPlane`. -/
theorem rightHalfPlane_def : rightHalfPlane = {ζ : ℂ | 0 < ζ.re} := by
  unfold rightHalfPlane
  rfl

/-- Membership characterization for `rightHalfPlane`. -/
@[simp]
theorem mem_rightHalfPlane_iff {ζ : ℂ} : ζ ∈ rightHalfPlane ↔ 0 < ζ.re := by
  rw [rightHalfPlane_def]; rfl

/-- `rightHalfPlane` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := by
  rw [rightHalfPlane_def]
  exact isOpen_lt continuous_const continuous_re

/-- `rightHalfPlane` is convex in `ℂ`. -/
theorem convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  rw [rightHalfPlane_def, convex_iff_forall_pos]
  intro x hx y hy a b ha hb _
  change 0 < (a • x + b • y).re
  simp only [add_re, real_smul, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  exact add_pos (mul_pos ha hx) (mul_pos hb hy)

/-- `rightHalfPlane` is preconnected in `ℂ`. -/
theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  convex_rightHalfPlane.isPreconnected

/-- The Riemann surface of the logarithm $\widetilde{\mathbb{C}} = \mathbb{R}_{>0} \times
\mathbb{R}$ with polar coordinates `(radius, arg)` representing $r e^{i\theta}$. -/
@[ext]
structure RiemannLogSurface where
  /-- Positive modulus $r > 0$. -/
  radius : ℝ
  /-- Positivity of the modulus. -/
  radius_pos : 0 < radius
  /-- Real argument $\theta \in \mathbb{R}$. -/
  arg : ℝ

/-- The global logarithmic chart $-\log : \widetilde{\mathbb{C}} \to \mathbb{C}$ mapping
`(r, θ)` to `-\log r - i θ`. -/
def logChart (z : RiemannLogSurface) : ℂ :=
  (-Real.log z.radius : ℂ) - (z.arg : ℂ) * Complex.I

/-- Definitional formula for `logChart`. -/
theorem logChart_def (z : RiemannLogSurface) :
    logChart z = (-Real.log z.radius : ℂ) - (z.arg : ℂ) * Complex.I := by
  unfold logChart; rfl

/-- The inverse chart $\mathbb{C} \to \widetilde{\mathbb{C}}$ mapping $\zeta$ to
`(\exp(-\Re\zeta), -\Im\zeta)`. -/
def expNegChart (ζ : ℂ) : RiemannLogSurface where
  radius := Real.exp (-ζ.re)
  radius_pos := Real.exp_pos _
  arg := -ζ.im

/-- Definitional formula for `expNegChart`. -/
theorem expNegChart_radius (ζ : ℂ) : (expNegChart ζ).radius = Real.exp (-ζ.re) := by
  unfold expNegChart; rfl

/-- Argument coordinate of `expNegChart`. -/
theorem expNegChart_arg (ζ : ℂ) : (expNegChart ζ).arg = -ζ.im := by
  unfold expNegChart; rfl

/-- `logChart` is a left inverse to `expNegChart`. -/
@[simp]
theorem logChart_expNegChart (ζ : ℂ) : logChart (expNegChart ζ) = ζ := by
  rw [logChart_def, expNegChart_radius, expNegChart_arg, Real.log_exp]
  apply Complex.ext <;> simp

/-- `expNegChart` is a left inverse to `logChart`. -/
@[simp]
theorem expNegChart_logChart (z : RiemannLogSurface) : expNegChart (logChart z) = z := by
  apply RiemannLogSurface.ext
  · rw [expNegChart_radius, logChart_def]
    simp [Real.exp_log z.radius_pos]
  · rw [expNegChart_arg, logChart_def]
    simp

/-- Analyticity of a map $\widetilde{f} : \widetilde{\mathbb{C}} \to \widetilde{\mathbb{C}}$ on a
subset $\widetilde{A} \subseteq \widetilde{\mathbb{C}}$, defined via its $\zeta$-chart
conjugate. -/
def AnalyticOnLogSurface (f : RiemannLogSurface → RiemannLogSurface)
    (A : Set RiemannLogSurface) : Prop :=
  AnalyticOnNhd ℂ (fun ζ ↦ logChart (f (expNegChart ζ))) (logChart '' A)

/-- Definitional characterization of `AnalyticOnLogSurface`. -/
theorem analyticOnLogSurface_def (f : RiemannLogSurface → RiemannLogSurface)
    (A : Set RiemannLogSurface) :
    AnalyticOnLogSurface f A ↔
      AnalyticOnNhd ℂ (fun ζ ↦ logChart (f (expNegChart ζ))) (logChart '' A) := by
  unfold AnalyticOnLogSurface; rfl

/-- The holomorphic map $\kappa_C(\zeta) = \zeta + C (\zeta + 1)^{1/2}$ defining the standard
quadratic domain $\mathcal{R}_C$. -/
def stdQuadMap (C : ℝ) (ζ : ℂ) : ℂ :=
  ζ + (C : ℂ) * (ζ + 1) ^ (1 / 2 : ℂ)

/-- Definitional formula for `stdQuadMap`. -/
theorem stdQuadMap_def (C : ℝ) (ζ : ℂ) :
    stdQuadMap C ζ = ζ + (C : ℂ) * (ζ + 1) ^ (1 / 2 : ℂ) := by
  unfold stdQuadMap; rfl

/-- The standard quadratic domain $\mathcal{R}_C = \kappa_C(\mathbb{C}^+)$ for $C > 0$. -/
def stdQuadDomain (C : ℝ) : Set ℂ :=
  stdQuadMap C '' rightHalfPlane

/-- Definitional formula for `stdQuadDomain`. -/
theorem stdQuadDomain_def (C : ℝ) :
    stdQuadDomain C = stdQuadMap C '' rightHalfPlane := by
  unfold stdQuadDomain; rfl

/-- Explicit vertical half-width function bounding $\mathcal{R}_C$:
`x ↦ (2 * x / C ^ 2 + 1) * √(x ^ 2 - C ^ 2)`. -/
def stdQuadHalfWidth (C x : ℝ) : ℝ :=
  (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2)

/-- Definitional formula for `stdQuadHalfWidth`. -/
theorem stdQuadHalfWidth_def (C x : ℝ) :
    stdQuadHalfWidth C x = (2 * x / C ^ 2 + 1) * Real.sqrt (x ^ 2 - C ^ 2) := by
  unfold stdQuadHalfWidth; rfl

/-- The tail truncation $D_R = D \cap \{\zeta \in \mathbb{C} : R \le \Re(\zeta)\}$. -/
def domainTail (D : Set ℂ) (R : ℝ) : Set ℂ :=
  D ∩ {ζ : ℂ | R ≤ ζ.re}

/-- Definitional formula for `domainTail`. -/
theorem domainTail_def (D : Set ℂ) (R : ℝ) :
    domainTail D R = D ∩ {ζ : ℂ | R ≤ ζ.re} := by
  unfold domainTail; rfl

/-- Membership characterization for `domainTail`. -/
@[simp]
theorem mem_domainTail_iff {D : Set ℂ} {R : ℝ} {ζ : ℂ} :
    ζ ∈ domainTail D R ↔ ζ ∈ D ∧ R ≤ ζ.re := by
  rw [domainTail_def]; rfl

/-- Double tail truncation collapses to the larger threshold. -/
@[simp]
theorem domainTail_domainTail (D : Set ℂ) (R₁ R₂ : ℝ) :
    domainTail (domainTail D R₁) R₂ = domainTail D (max R₁ R₂) := by
  ext ζ
  simp only [mem_domainTail_iff, max_le_iff]
  exact ⟨fun ⟨⟨hD, h1⟩, h2⟩ ↦ ⟨hD, h1, h2⟩, fun ⟨hD, h1, h2⟩ ↦ ⟨⟨hD, h1⟩, h2⟩⟩

/-- A germ $(\mathcal{R}_C)_R = \mathcal{R}_C \cap ([R, +\infty) \times \mathbb{R})$ of the
standard quadratic domain $\mathcal{R}_C$. -/
def stdQuadGerm (C R : ℝ) : Set ℂ :=
  domainTail (stdQuadDomain C) R

/-- Definitional formula for `stdQuadGerm`. -/
theorem stdQuadGerm_def (C R : ℝ) :
    stdQuadGerm C R = domainTail (stdQuadDomain C) R := by
  unfold stdQuadGerm; rfl

/-- Membership characterization for `stdQuadGerm`. -/
@[simp]
theorem mem_stdQuadGerm_iff {C R : ℝ} {ζ : ℂ} :
    ζ ∈ stdQuadGerm C R ↔ ζ ∈ stdQuadDomain C ∧ R ≤ ζ.re := by
  rw [stdQuadGerm_def, mem_domainTail_iff]

/-- The uniform filter as $\Re(\zeta) \to +\infty$ within a subset $D \subseteq \mathbb{C}$. -/
def domainFilter (D : Set ℂ) : Filter ℂ :=
  comap Complex.re atTop ⊓ 𝓟 D

/-- Definitional formula for `domainFilter`. -/
theorem domainFilter_def (D : Set ℂ) :
    domainFilter D = comap Complex.re atTop ⊓ 𝓟 D := by
  unfold domainFilter; rfl

/-- Characterization of eventual properties along `domainFilter D`. -/
theorem eventually_domainFilter_iff {D : Set ℂ} {P : ℂ → Prop} :
    (∀ᶠ ζ in domainFilter D, P ζ) ↔ ∃ R : ℝ, ∀ ζ ∈ D, R ≤ ζ.re → P ζ := by
  rw [domainFilter_def, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    rcases eventually_atTop.mp h with ⟨R, hR⟩
    exact ⟨R, fun ζ hζD hζR ↦ hR ζ.re hζR ζ rfl hζD⟩
  · rintro ⟨R, hR⟩
    filter_upwards [eventually_ge_atTop R] with b hb ζ hζeq hζD
    exact hR ζ hζD (hζeq ▸ hb)

/-- Monotonicity of `domainFilter` under set inclusion. -/
theorem domainFilter_mono {D₁ D₂ : Set ℂ} (h : D₁ ⊆ D₂) :
    domainFilter D₁ ≤ domainFilter D₂ := by
  rw [domainFilter_def, domainFilter_def]
  exact inf_le_inf_left _ (principal_mono.mpr h)

/-! ### 2. Complex and Real Dulac Series and Germs -/

/-- A complex Dulac series
$\widehat{f} = \alpha \zeta + \beta + \sum_{i=1}^\infty P_i(\zeta)\exp(-\alpha_i \zeta)$
with $\alpha > 0$, $\beta \in \mathbb{C}$, $P_i \in \mathbb{C}[\zeta]$, and exponents
$\alpha_i > 0$ contained in a finitely generated sub-semigroup of $(\mathbb{R}_{>0}, +)$. -/
@[ext]
structure ComplexDulacSeries where
  /-- Leading linear coefficient $\alpha > 0$. -/
  linCoeff : ℝ
  /-- Strict positivity of the linear coefficient. -/
  linCoeff_pos : 0 < linCoeff
  /-- Constant term $\beta \in \mathbb{C}$. -/
  constCoeff : ℂ
  /-- Polynomial coefficient $P_\alpha \in \mathbb{C}[\zeta]$ at exponent $\alpha$. -/
  polyCoeff : ℝ → Polynomial ℂ
  /-- Existence of a finite set of strictly positive generators whose additive sub-semigroup
  contains the support of `polyCoeff`. -/
  exists_finset_gens : ∃ S : Finset ℝ, (∀ g ∈ S, 0 < g) ∧
    ∀ α : ℝ, polyCoeff α ≠ 0 → α ∈ AddSubsemigroup.closure (S : Set ℝ)

namespace ComplexDulacSeries

/-- Positivity of every exponent in the support of a `ComplexDulacSeries`. -/
theorem pos_of_polyCoeff_ne_zero (s : ComplexDulacSeries) {α : ℝ} (hα : s.polyCoeff α ≠ 0) :
    0 < α := by
  rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩
  have hmem := hSmem α hα
  clear hα
  induction hmem using AddSubsemigroup.closure_induction with
  | mem x hx => exact hSpos x hx
  | add x y _ _ hx hy => exact add_pos hx hy

/-- Every finitely generated sub-semigroup of $(\mathbb{R}_{>0}, +)$ has finite intersection
with $(-\infty, \nu]$. -/
theorem finite_closure_le {S : Finset ℝ} (hS : ∀ g ∈ S, 0 < g) (ν : ℝ) :
    {α : ℝ | α ∈ AddSubsemigroup.closure (S : Set ℝ) ∧ α ≤ ν}.Finite := by
  classical
  by_cases hSne : S.Nonempty
  · have hmin_pos : 0 < S.inf' hSne id := by
      rcases Finset.exists_mem_eq_inf' hSne id with ⟨g, hg, heq⟩
      rw [heq]
      exact hS g hg
    let m : ℝ := S.inf' hSne id
    let N : ℕ := Nat.floor (max ν 0 / m) + 1
    have hm_le : ∀ g ∈ S, m ≤ g := fun g hg ↦ Finset.inf'_le id hg
    have hsub : {α : ℝ | α ∈ AddSubsemigroup.closure (S : Set ℝ) ∧ α ≤ ν} ⊆
        (fun c : S → Fin N ↦ ∑ g : S, (c g : ℕ) • (g : ℝ)) '' Set.univ := by
      rintro α ⟨hα, hαν⟩
      have hrep : ∃ c : S → ℕ, (∃ g : S, 0 < c g) ∧ ∑ g : S, (c g) • (g : ℝ) = α := by
        clear hαν
        induction hα using AddSubsemigroup.closure_induction with
        | mem x hx =>
          refine ⟨fun g ↦ if (g : ℝ) = x then 1 else 0, ⟨⟨x, hx⟩, by simp⟩, ?_⟩
          rw [Finset.sum_eq_single ⟨x, hx⟩]
          · simp
          · intro b _ hb
            have hbne : (b : ℝ) ≠ x := fun heq ↦ hb (Subtype.ext heq)
            simp [hbne]
          · simp
        | add x y _ _ hx hy =>
          rcases hx with ⟨c₁, ⟨g₁, hg₁⟩, rfl⟩
          rcases hy with ⟨c₂, ⟨g₂, hg₂⟩, rfl⟩
          refine ⟨c₁ + c₂, ⟨g₁, by dsimp; omega⟩, ?_⟩
          simp [add_smul, Finset.sum_add_distrib]
      rcases hrep with ⟨c, _, hceq⟩
      have hc_lt : ∀ g : S, c g < N := by
        intro g
        have hle_sum : (c g : ℝ) * m ≤ ∑ k : S, (c k : ℝ) * (k : ℝ) := by
          have hsingle : (c g : ℝ) * (g : ℝ) ≤ ∑ k : S, (c k : ℝ) * (k : ℝ) :=
            Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
              (hS k.1 k.2).le) (Finset.mem_univ g)
          exact (mul_le_mul_of_nonneg_left (hm_le g.1 g.2) (Nat.cast_nonneg _)).trans hsingle
        have hsum_eq : ∑ k : S, (c k : ℝ) * (k : ℝ) = α := by
          simpa [nsmul_eq_mul] using hceq
        have hcm : (c g : ℝ) * m ≤ max ν 0 :=
          hle_sum.trans (hsum_eq ▸ (hαν.trans (le_max_left ν 0)))
        have hcg_le : (c g : ℝ) ≤ max ν 0 / m := (le_div_iff₀ hmin_pos).mpr hcm
        exact Nat.lt_of_le_of_lt (Nat.le_floor hcg_le) (Nat.lt_succ_self _)
      refine ⟨fun g ↦ ⟨c g, hc_lt g⟩, Set.mem_univ _, ?_⟩
      simpa using hceq
    exact ((Set.finite_univ : (Set.univ : Set (S → Fin N)).Finite).image _).subset hsub
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    refine Set.finite_empty.subset fun α hα ↦ ?_
    have hmem : α ∈ AddSubsemigroup.closure ((∅ : Finset ℝ) : Set ℝ) := hα.1
    clear hα
    induction hmem using AddSubsemigroup.closure_induction with
    | mem x hx => simp at hx
    | add _ _ _ _ hx _ => exact hx

/-- For any $\nu \in \mathbb{R}$, only finitely many exponents $\alpha \le \nu$ appear in a
`ComplexDulacSeries`. -/
theorem finite_support_le (s : ComplexDulacSeries) (ν : ℝ) :
    {α : ℝ | s.polyCoeff α ≠ 0 ∧ α ≤ ν}.Finite := by
  rcases s.exists_finset_gens with ⟨S, hSpos, hSmem⟩
  exact (finite_closure_le hSpos ν).subset fun α ⟨hα, hαν⟩ ↦ ⟨hSmem α hα, hαν⟩

/-- The finite `Finset` of active exponents $\alpha \le \nu$ of a `ComplexDulacSeries`. -/
def supportLE (s : ComplexDulacSeries) (ν : ℝ) : Finset ℝ :=
  (s.finite_support_le ν).toFinset

/-- Membership characterization for `ComplexDulacSeries.supportLE`. -/
@[simp]
theorem mem_supportLE_iff {s : ComplexDulacSeries} {ν α : ℝ} :
    α ∈ s.supportLE ν ↔ s.polyCoeff α ≠ 0 ∧ α ≤ ν := by
  unfold supportLE
  exact Set.Finite.mem_toFinset _

/-- Evaluation of the truncation of `s : ComplexDulacSeries` up to exponent $\nu$:
$\alpha \zeta + \beta + \sum_{\gamma \le \nu} P_\gamma(\zeta) \exp(-\gamma \zeta)$. -/
def evalTrunc (s : ComplexDulacSeries) (ν : ℝ) (ζ : ℂ) : ℂ :=
  (s.linCoeff : ℂ) * ζ + s.constCoeff +
    ∑ α ∈ s.supportLE ν, (s.polyCoeff α).eval ζ * Complex.exp (-(α : ℂ) * ζ)

/-- Definitional formula for `ComplexDulacSeries.evalTrunc`. -/
theorem evalTrunc_def (s : ComplexDulacSeries) (ν : ℝ) (ζ : ℂ) :
    s.evalTrunc ν ζ = (s.linCoeff : ℂ) * ζ + s.constCoeff +
      ∑ α ∈ s.supportLE ν, (s.polyCoeff α).eval ζ * Complex.exp (-(α : ℂ) * ζ) := by
  unfold evalTrunc; rfl

/-- Evaluation of `evalTrunc` at any $\nu \le 0$ equals the affine leading part
$\alpha \zeta + \beta$. -/
theorem evalTrunc_of_nonpos (s : ComplexDulacSeries) {ν : ℝ} (hν : ν ≤ 0) (ζ : ℂ) :
    s.evalTrunc ν ζ = (s.linCoeff : ℂ) * ζ + s.constCoeff := by
  have hempty : s.supportLE ν = ∅ := by
    ext α
    simp only [mem_supportLE_iff, Finset.notMem_empty, iff_false, not_and]
    intro hα hαν
    linarith [s.pos_of_polyCoeff_ne_zero hα]
  rw [evalTrunc_def, hempty, Finset.sum_empty, add_zero]

/-- A `ComplexDulacSeries` is *parabolic* if $\alpha = 1$ and $\beta = 0$. -/
def IsParabolic (s : ComplexDulacSeries) : Prop :=
  s.linCoeff = 1 ∧ s.constCoeff = 0

/-- Definitional characterization of `ComplexDulacSeries.IsParabolic`. -/
theorem isParabolic_iff {s : ComplexDulacSeries} :
    s.IsParabolic ↔ s.linCoeff = 1 ∧ s.constCoeff = 0 := by
  unfold IsParabolic; rfl

/-- A `ComplexDulacSeries` is *hyperbolic* if $\alpha = 1$ and $\Re(\beta) \ne 0$. -/
def IsHyperbolic (s : ComplexDulacSeries) : Prop :=
  s.linCoeff = 1 ∧ s.constCoeff.re ≠ 0

/-- Definitional characterization of `ComplexDulacSeries.IsHyperbolic`. -/
theorem isHyperbolic_iff {s : ComplexDulacSeries} :
    s.IsHyperbolic ↔ s.linCoeff = 1 ∧ s.constCoeff.re ≠ 0 := by
  unfold IsHyperbolic; rfl

/-- A `ComplexDulacSeries` is *hyperbolic on $\mathbb{C}^+$* if $\alpha = 1$ and $\Re(\beta) > 0$.
-/
def IsHyperbolicPos (s : ComplexDulacSeries) : Prop :=
  s.linCoeff = 1 ∧ 0 < s.constCoeff.re

/-- Definitional characterization of `ComplexDulacSeries.IsHyperbolicPos`. -/
theorem isHyperbolicPos_iff {s : ComplexDulacSeries} :
    s.IsHyperbolicPos ↔ s.linCoeff = 1 ∧ 0 < s.constCoeff.re := by
  unfold IsHyperbolicPos; rfl

/-- A `ComplexDulacSeries` is *real* if $\beta \in \mathbb{R}_{\ge 0}$ and all polynomial
coefficients $P_\alpha$ have real coefficients. -/
def IsReal (s : ComplexDulacSeries) : Prop :=
  s.constCoeff.im = 0 ∧ 0 ≤ s.constCoeff.re ∧
    ∀ α : ℝ, ∀ n : ℕ, ((s.polyCoeff α).coeff n).im = 0

/-- Definitional characterization of `ComplexDulacSeries.IsReal`. -/
theorem isReal_iff {s : ComplexDulacSeries} :
    s.IsReal ↔ s.constCoeff.im = 0 ∧ 0 ≤ s.constCoeff.re ∧
      ∀ α : ℝ, ∀ n : ℕ, ((s.polyCoeff α).coeff n).im = 0 := by
  unfold IsReal; rfl

end ComplexDulacSeries

/-- `f : ℂ → ℂ` has `s : ComplexDulacSeries` as its uniform Dulac asymptotic expansion on
`D : Set ℂ` as $\Re(\zeta) \to +\infty$. -/
def HasDulacExpansionOn (f : ℂ → ℂ) (s : ComplexDulacSeries) (D : Set ℂ) : Prop :=
  ∀ ν : ℝ, 0 < ν →
    (fun ζ ↦ f ζ - s.evalTrunc ν ζ) =o[domainFilter D] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ)

/-- Definitional characterization of `HasDulacExpansionOn`. -/
theorem hasDulacExpansionOn_iff {f : ℂ → ℂ} {s : ComplexDulacSeries} {D : Set ℂ} :
    HasDulacExpansionOn f s D ↔
      ∀ ν : ℝ, 0 < ν →
        (fun ζ ↦ f ζ - s.evalTrunc ν ζ) =o[domainFilter D] fun ζ ↦ Complex.exp (-(ν : ℂ) * ζ) := by
  unfold HasDulacExpansionOn; rfl

/-- `f` is a *complex Dulac germ* on the standard quadratic domain $\mathcal{R}_C$ if $C > 0$,
$f$ is holomorphic on $\mathcal{R}_C$, and $f$ admits a uniform complex Dulac asymptotic expansion
on $\mathcal{R}_C$. -/
def IsComplexDulacGerm (f : ℂ → ℂ) (C : ℝ) : Prop :=
  0 < C ∧ AnalyticOnNhd ℂ f (stdQuadDomain C) ∧
    ∃ s : ComplexDulacSeries, HasDulacExpansionOn f s (stdQuadDomain C)

/-- Definitional characterization of `IsComplexDulacGerm`. -/
theorem isComplexDulacGerm_iff {f : ℂ → ℂ} {C : ℝ} :
    IsComplexDulacGerm f C ↔
      0 < C ∧ AnalyticOnNhd ℂ f (stdQuadDomain C) ∧
        ∃ s : ComplexDulacSeries, HasDulacExpansionOn f s (stdQuadDomain C) := by
  unfold IsComplexDulacGerm; rfl

/-- `f` is a *real Dulac germ* (almost regular germ) on $\mathcal{R}_C$ per the literal condition
that `f` maps $\mathcal{R}_C \cap \{\Im \zeta = 0\}$ into itself. -/
def IsRealDulacGerm (f : ℂ → ℂ) (C : ℝ) : Prop :=
  IsComplexDulacGerm f C ∧
    MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0})

/-- Definitional characterization of `IsRealDulacGerm`. -/
theorem isRealDulacGerm_iff {f : ℂ → ℂ} {C : ℝ} :
    IsRealDulacGerm f C ↔
      IsComplexDulacGerm f C ∧
        MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0})
          (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) := by
  unfold IsRealDulacGerm; rfl

/-- `f` is a *real-axis preserving Dulac germ* on $\mathcal{R}_C$ if it is a complex Dulac germ on
$\mathcal{R}_C$ and maps $\mathcal{R}_C \cap \{\Im \zeta = 0\}$ into $\{\Im \zeta = 0\}$. -/
def IsRealAxisDulacGerm (f : ℂ → ℂ) (C : ℝ) : Prop :=
  IsComplexDulacGerm f C ∧
    MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0}

/-- Definitional characterization of `IsRealAxisDulacGerm`. -/
theorem isRealAxisDulacGerm_iff {f : ℂ → ℂ} {C : ℝ} :
    IsRealAxisDulacGerm f C ↔
      IsComplexDulacGerm f C ∧
        MapsTo f (stdQuadDomain C ∩ {ζ : ℂ | ζ.im = 0}) {ζ : ℂ | ζ.im = 0} := by
  unfold IsRealAxisDulacGerm; rfl

/-- `f` is *tangent to the identity* ($\varphi(\zeta) = \zeta + o(1)$) uniformly on `D` as
$\Re(\zeta) \to +\infty$. -/
def IsTangentToIdOn (f : ℂ → ℂ) (D : Set ℂ) : Prop :=
  (fun ζ ↦ f ζ - ζ) =o[domainFilter D] (fun _ : ℂ ↦ (1 : ℝ))

/-- Definitional characterization of `IsTangentToIdOn`. -/
theorem isTangentToIdOn_iff {f : ℂ → ℂ} {D : Set ℂ} :
    IsTangentToIdOn f D ↔ (fun ζ ↦ f ζ - ζ) =o[domainFilter D] (fun _ : ℂ ↦ (1 : ℝ)) := by
  unfold IsTangentToIdOn; rfl

/-- `f` is a *parabolic germ* on `D` in the iteration-theory sense: tangent to the identity and
having no finite-order iterate equal to the identity on `D`. -/
def IsParabolicGermOn (f : ℂ → ℂ) (D : Set ℂ) : Prop :=
  IsTangentToIdOn f D ∧ ∀ q : ℕ, 1 ≤ q → ¬ EqOn (f^[q]) id D

/-- Definitional characterization of `IsParabolicGermOn`. -/
theorem isParabolicGermOn_iff {f : ℂ → ℂ} {D : Set ℂ} :
    IsParabolicGermOn f D ↔ IsTangentToIdOn f D ∧ ∀ q : ℕ, 1 ≤ q → ¬ EqOn (f^[q]) id D := by
  unfold IsParabolicGermOn; rfl

/-- `f` is *hyperbolic* with shift $\beta \in \mathbb{C}^+$ on `D`:
$f(\zeta) = \zeta + \beta + o(1)$ uniformly on `D` as $\Re(\zeta) \to +\infty$. -/
def IsHyperbolicOn (f : ℂ → ℂ) (β : ℂ) (D : Set ℂ) : Prop :=
  0 < β.re ∧ (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter D] (fun _ : ℂ ↦ (1 : ℝ))

/-- Definitional characterization of `IsHyperbolicOn`. -/
theorem isHyperbolicOn_iff {f : ℂ → ℂ} {β : ℂ} {D : Set ℂ} :
    IsHyperbolicOn f β D ↔
      0 < β.re ∧ (fun ζ ↦ f ζ - (ζ + β)) =o[domainFilter D] (fun _ : ℂ ↦ (1 : ℝ)) := by
  unfold IsHyperbolicOn; rfl

/-! ### 3. Logarithmic Comparison Scales and Admissible Domains -/

/-- The logarithmic comparison bound
$M_{\varepsilon, k}(x) = (x \log x \cdots (\log^{\circ k} x)^{1+\varepsilon})^{-1}$. -/
def decayBound (ε : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (x * Real.iteratedLogProduct k x * (Real.iteratedLog k x) ^ ε)⁻¹

/-- Definitional formula for `decayBound`. -/
theorem decayBound_def (ε : ℝ) (k : ℕ) (x : ℝ) :
    decayBound ε k x = (x * Real.iteratedLogProduct k x * (Real.iteratedLog k x) ^ ε)⁻¹ := by
  unfold decayBound; rfl

/-- Order-zero specialization `decayBound ε 0 x = (x * x ^ ε)⁻¹`. -/
@[simp]
theorem decayBound_zero (ε x : ℝ) :
    decayBound ε 0 x = (x * x ^ ε)⁻¹ := by
  rw [decayBound_def]
  simp

/-- Lower drift bound $\rho^-_{\beta, \varepsilon, k}(x) = \Re(\beta) - M_{\varepsilon, k}(x)$. -/
def driftLower (β : ℂ) (ε : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  β.re - decayBound ε k x

/-- Definitional formula for `driftLower`. -/
theorem driftLower_def (β : ℂ) (ε : ℝ) (k : ℕ) (x : ℝ) :
    driftLower β ε k x = β.re - decayBound ε k x := by
  unfold driftLower; rfl

/-- Upper drift bound $\rho^+_{\beta, \varepsilon, k}(x) = \Re(\beta) + M_{\varepsilon, k}(x)$. -/
def driftUpper (β : ℂ) (ε : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  β.re + decayBound ε k x

/-- Definitional formula for `driftUpper`. -/
theorem driftUpper_def (β : ℂ) (ε : ℝ) (k : ℕ) (x : ℝ) :
    driftUpper β ε k x = β.re + decayBound ε k x := by
  unfold driftUpper; rfl

/-- The iterated principal complex logarithm $\boldsymbol{L}_0(\zeta) = \zeta$,
$\boldsymbol{L}_{k+1}(\zeta) = \log(\boldsymbol{L}_k(\zeta))$. -/
def complexIteratedLog : ℕ → ℂ → ℂ
  | 0, ζ => ζ
  | k + 1, ζ => Complex.log (complexIteratedLog k ζ)

/-- Base case `complexIteratedLog 0 ζ = ζ`. -/
@[simp]
theorem complexIteratedLog_zero (ζ : ℂ) : complexIteratedLog 0 ζ = ζ := by
  rw [complexIteratedLog.eq_1]

/-- Recursive step `complexIteratedLog (k + 1) ζ = Complex.log (complexIteratedLog k ζ)`. -/
@[simp]
theorem complexIteratedLog_succ (k : ℕ) (ζ : ℂ) :
    complexIteratedLog (k + 1) ζ = Complex.log (complexIteratedLog k ζ) := by
  rw [complexIteratedLog.eq_2]

/-- Order-one specialization `complexIteratedLog 1 ζ = Complex.log ζ`. -/
theorem complexIteratedLog_one (ζ : ℂ) : complexIteratedLog 1 ζ = Complex.log ζ := by
  simp

/-- The complex logarithmic comparison gauge
$\zeta^{-1} \boldsymbol{L}_1^{-1} \cdots \boldsymbol{L}_k^{-(1+\varepsilon)}$. -/
def complexLogScale (ε : ℝ) (k : ℕ) (ζ : ℂ) : ℂ :=
  (∏ j ∈ Finset.range k, (complexIteratedLog j ζ)⁻¹) *
    (complexIteratedLog k ζ) ^ (-(1 + ε : ℝ) : ℂ)

/-- Definitional formula for `complexLogScale`. -/
theorem complexLogScale_def (ε : ℝ) (k : ℕ) (ζ : ℂ) :
    complexLogScale ε k ζ =
      (∏ j ∈ Finset.range k, (complexIteratedLog j ζ)⁻¹) *
        (complexIteratedLog k ζ) ^ (-(1 + ε : ℝ) : ℂ) := by
  unfold complexLogScale; rfl

/-- Order-zero specialization `complexLogScale ε 0 ζ = ζ ^ (-(1 + ε : ℝ) : ℂ)`. -/
@[simp]
theorem complexLogScale_zero (ε : ℝ) (ζ : ℂ) :
    complexLogScale ε 0 ζ = ζ ^ (-(1 + ε : ℝ) : ℂ) := by
  rw [complexLogScale_def]
  simp

/-- Threshold admissibility of `t` for $(\beta, \varepsilon, k)$:
`exp^{\circ k}(0) < t`, $\rho^-_{\beta, \varepsilon, k} > 0$, and
$|\Im(\beta)| - M_{\varepsilon, k} > 0$ on $[t, \infty)$ when $\Im(\beta) \ne 0$. -/
def IsValidThreshold (β : ℂ) (ε : ℝ) (k : ℕ) (t : ℝ) : Prop :=
  Real.iteratedExp k 0 < t ∧
    (∀ x ≥ t, 0 < driftLower β ε k x) ∧
    (0 < β.im → ∀ x ≥ t, 0 < β.im - decayBound ε k x) ∧
    (β.im < 0 → ∀ x ≥ t, 0 < -β.im - decayBound ε k x)

/-- Definitional characterization of `IsValidThreshold`. -/
theorem isValidThreshold_iff {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} :
    IsValidThreshold β ε k t ↔
      Real.iteratedExp k 0 < t ∧
        (∀ x ≥ t, 0 < driftLower β ε k x) ∧
        (0 < β.im → ∀ x ≥ t, 0 < β.im - decayBound ε k x) ∧
        (β.im < 0 → ∀ x ≥ t, 0 < -β.im - decayBound ε k x) := by
  unfold IsValidThreshold; rfl

/-- Lower boundary map of type $(\beta, \varepsilon, k)$ on $[t, +\infty)$. -/
def IsLowerMap (β : ℂ) (ε : ℝ) (k : ℕ) (t : ℝ) (h : ℝ → ℝ) : Prop :=
  IsValidThreshold β ε k t ∧
    if 0 < β.im then
      AntitoneOn h (Set.Ici t) ∨
        (MonotoneOn h (Set.Ici t) ∧
          ∀ x ≥ t, h (x + driftUpper β ε k x) - h x ≤ β.im - decayBound ε k x)
    else
      AntitoneOn h (Set.Ici t) ∧
        ∀ x ≥ t, h (x + driftLower β ε k x) - h x ≤ β.im - decayBound ε k x

/-- Definitional characterization of `IsLowerMap`. -/
theorem isLowerMap_iff {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {h : ℝ → ℝ} :
    IsLowerMap β ε k t h ↔
      IsValidThreshold β ε k t ∧
        if 0 < β.im then
          AntitoneOn h (Set.Ici t) ∨
            (MonotoneOn h (Set.Ici t) ∧
              ∀ x ≥ t, h (x + driftUpper β ε k x) - h x ≤ β.im - decayBound ε k x)
        else
          AntitoneOn h (Set.Ici t) ∧
            ∀ x ≥ t, h (x + driftLower β ε k x) - h x ≤ β.im - decayBound ε k x := by
  unfold IsLowerMap; rfl

/-- Upper boundary map of type $(\beta, \varepsilon, k)$ on $[t, +\infty)$. -/
def IsUpperMap (β : ℂ) (ε : ℝ) (k : ℕ) (t : ℝ) (h : ℝ → ℝ) : Prop :=
  IsValidThreshold β ε k t ∧
    if β.im < 0 then
      MonotoneOn h (Set.Ici t) ∨
        (AntitoneOn h (Set.Ici t) ∧
          ∀ x ≥ t, β.im + decayBound ε k x ≤ h (x + driftUpper β ε k x) - h x)
    else
      MonotoneOn h (Set.Ici t) ∧
        ∀ x ≥ t, β.im + decayBound ε k x ≤ h (x + driftLower β ε k x) - h x

/-- Definitional characterization of `IsUpperMap`. -/
theorem isUpperMap_iff {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {h : ℝ → ℝ} :
    IsUpperMap β ε k t h ↔
      IsValidThreshold β ε k t ∧
        if β.im < 0 then
          MonotoneOn h (Set.Ici t) ∨
            (AntitoneOn h (Set.Ici t) ∧
              ∀ x ≥ t, β.im + decayBound ε k x ≤ h (x + driftUpper β ε k x) - h x)
        else
          MonotoneOn h (Set.Ici t) ∧
            ∀ x ≥ t, β.im + decayBound ε k x ≤ h (x + driftLower β ε k x) - h x := by
  unfold IsUpperMap; rfl

/-- A lower-upper pair `(hl, hu)` of type $(\beta, \varepsilon, k)$ on $[t, +\infty)$. -/
def IsLowerUpperPair (β : ℂ) (ε : ℝ) (k : ℕ) (t : ℝ) (hl hu : ℝ → ℝ) : Prop :=
  IsLowerMap β ε k t hl ∧ IsUpperMap β ε k t hu ∧ ∀ x ≥ t, hl x < hu x

/-- Definitional characterization of `IsLowerUpperPair`. -/
theorem isLowerUpperPair_iff {β : ℂ} {ε : ℝ} {k : ℕ} {t : ℝ} {hl hu : ℝ → ℝ} :
    IsLowerUpperPair β ε k t hl hu ↔
      IsLowerMap β ε k t hl ∧ IsUpperMap β ε k t hu ∧ ∀ x ≥ t, hl x < hu x := by
  unfold IsLowerUpperPair; rfl

/-- The strip domain $D_{h_l, h_u} = \{\zeta \in \mathbb{C}^+ : t \le \Re(\zeta),\ h_l(\Re\zeta) <
\Im(\zeta) < h_u(\Re\zeta)\}$. -/
def stripDomain (t : ℝ) (hl hu : ℝ → ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.re ∧ t ≤ ζ.re ∧ hl ζ.re < ζ.im ∧ ζ.im < hu ζ.re}

/-- Definitional formula for `stripDomain`. -/
theorem stripDomain_def (t : ℝ) (hl hu : ℝ → ℝ) :
    stripDomain t hl hu = {ζ : ℂ | 0 < ζ.re ∧ t ≤ ζ.re ∧ hl ζ.re < ζ.im ∧ ζ.im < hu ζ.re} := by
  unfold stripDomain; rfl

/-- Membership characterization for `stripDomain`. -/
@[simp]
theorem mem_stripDomain_iff {t : ℝ} {hl hu : ℝ → ℝ} {ζ : ℂ} :
    ζ ∈ stripDomain t hl hu ↔ 0 < ζ.re ∧ t ≤ ζ.re ∧ hl ζ.re < ζ.im ∧ ζ.im < hu ζ.re := by
  rw [stripDomain_def]; rfl

/-- A domain of type $(\beta, \varepsilon, k)$ is a nonempty union of sets `stripDomain t hl hu`
for lower-upper pairs `(hl, hu)` of type $(\beta, \varepsilon, k)$. -/
def IsTypeDomain (β : ℂ) (ε : ℝ) (k : ℕ) (D : Set ℂ) : Prop :=
  ∃ ℱ : Set (Set ℂ), ℱ.Nonempty ∧
    (∀ S ∈ ℱ, ∃ t hl hu, IsLowerUpperPair β ε k t hl hu ∧ S = stripDomain t hl hu) ∧
    D = ⋃₀ ℱ

/-- Definitional characterization of `IsTypeDomain`. -/
theorem isTypeDomain_iff {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} :
    IsTypeDomain β ε k D ↔
      ∃ ℱ : Set (Set ℂ), ℱ.Nonempty ∧
        (∀ S ∈ ℱ, ∃ t hl hu, IsLowerUpperPair β ε k t hl hu ∧ S = stripDomain t hl hu) ∧
        D = ⋃₀ ℱ := by
  unfold IsTypeDomain; rfl

/-- An admissible domain of type $(\beta, \varepsilon, k)$ is a subset of $\mathbb{C}$ containing a
domain of type $(\beta, \varepsilon, k)$. -/
def IsAdmissibleDomain (β : ℂ) (ε : ℝ) (k : ℕ) (D : Set ℂ) : Prop :=
  ∃ E ⊆ D, IsTypeDomain β ε k E

/-- Definitional characterization of `IsAdmissibleDomain`. -/
theorem isAdmissibleDomain_iff {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} :
    IsAdmissibleDomain β ε k D ↔ ∃ E ⊆ D, IsTypeDomain β ε k E := by
  unfold IsAdmissibleDomain; rfl

/-- The maximal subdomain $\overline{D}$ of type $(\beta, \varepsilon, k)$ inside `D`. -/
def maximalTypeDomain (β : ℂ) (ε : ℝ) (k : ℕ) (D : Set ℂ) : Set ℂ :=
  ⋃₀ {E : Set ℂ | E ⊆ D ∧ IsTypeDomain β ε k E}

/-- Membership characterization for `maximalTypeDomain`. -/
theorem mem_maximalTypeDomain_iff {β : ℂ} {ε : ℝ} {k : ℕ} {D : Set ℂ} {ζ : ℂ} :
    ζ ∈ maximalTypeDomain β ε k D ↔ ∃ E ⊆ D, IsTypeDomain β ε k E ∧ ζ ∈ E := by
  unfold maximalTypeDomain
  simp [and_assoc]

/-- The maximal $f$-invariant subset $D^f$ of `D`. -/
def maximalInvariantSub (f : ℂ → ℂ) (D : Set ℂ) : Set ℂ :=
  ⋃₀ {E : Set ℂ | E ⊆ D ∧ MapsTo f E E}

/-- Membership characterization for `maximalInvariantSub`. -/
theorem mem_maximalInvariantSub_iff {f : ℂ → ℂ} {D : Set ℂ} {ζ : ℂ} :
    ζ ∈ maximalInvariantSub f D ↔ ∃ E ⊆ D, MapsTo f E E ∧ ζ ∈ E := by
  unfold maximalInvariantSub
  simp [and_assoc]

/-- The maximal $f$-invariant subset is itself $f$-invariant. -/
theorem mapsTo_maximalInvariantSub (f : ℂ → ℂ) (D : Set ℂ) :
    MapsTo f (maximalInvariantSub f D) (maximalInvariantSub f D) := by
  rintro ζ hζ
  rw [mem_maximalInvariantSub_iff] at hζ ⊢
  rcases hζ with ⟨E, hED, hEf, hζE⟩
  exact ⟨E, hED, hEf, hEf hζE⟩

/-- Any $f$-invariant subset of `D` is contained in `maximalInvariantSub f D`. -/
theorem subset_maximalInvariantSub {f : ℂ → ℂ} {D E : Set ℂ} (hED : E ⊆ D)
    (hEf : MapsTo f E E) : E ⊆ maximalInvariantSub f D :=
  fun _ hζ ↦ mem_maximalInvariantSub_iff.mpr ⟨E, hED, hEf, hζ⟩

/-- The shift comparison box $\mathcal{S}_{\beta, \varepsilon, k}(\zeta)$ from the proof of
Proposition `prop:invariance of D`. -/
def shiftBox (β : ℂ) (ε : ℝ) (k : ℕ) (ζ : ℂ) : Set ℂ :=
  {w : ℂ |
    ζ.re + driftLower β ε k ζ.re ≤ w.re ∧ w.re ≤ ζ.re + driftUpper β ε k ζ.re ∧
    ζ.im + β.im - decayBound ε k ζ.re ≤ w.im ∧ w.im ≤ ζ.im + β.im + decayBound ε k ζ.re}

/-- Definitional formula for `shiftBox`. -/
theorem shiftBox_def (β : ℂ) (ε : ℝ) (k : ℕ) (ζ : ℂ) :
    shiftBox β ε k ζ =
      {w : ℂ |
        ζ.re + driftLower β ε k ζ.re ≤ w.re ∧ w.re ≤ ζ.re + driftUpper β ε k ζ.re ∧
        ζ.im + β.im - decayBound ε k ζ.re ≤ w.im ∧
        w.im ≤ ζ.im + β.im + decayBound ε k ζ.re} := by
  unfold shiftBox; rfl

/-- Membership characterization for `shiftBox`. -/
@[simp]
theorem mem_shiftBox_iff {β : ℂ} {ε : ℝ} {k : ℕ} {ζ w : ℂ} :
    w ∈ shiftBox β ε k ζ ↔
      ζ.re + driftLower β ε k ζ.re ≤ w.re ∧ w.re ≤ ζ.re + driftUpper β ε k ζ.re ∧
      ζ.im + β.im - decayBound ε k ζ.re ≤ w.im ∧ w.im ≤ ζ.im + β.im + decayBound ε k ζ.re := by
  rw [shiftBox_def]; rfl

end Papers.arxiv_2109_00284
