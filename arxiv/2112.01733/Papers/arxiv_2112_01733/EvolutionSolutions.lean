/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.AccretiveOperator.StrongSolution
public import Papers.arxiv_2112_01733.ComponentDomain

import PaperLib.Analysis.Semigroups.AccretiveOperator.CrandallLiggett
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cauchy Problem Solutions, Theorem 2, Continuity Regularity, and Applications

Formalizes Section 1 Theorem 2 (`\label{thm:main2}`), Section 3 (`\label{eq:C-D}`,
`\label{def:epsilon-discretization}`–`\label{def:classical_solution}`), and Section 4.2
(`\label{prop:continuity}`, `\label{cor:application}`, and the Concluding Remark on finite graphs,
Lipschitz nonlinearities, bounded-below measures, and the porous medium equation $m \ge 1$) of
Davide Bianchi, Alberto G. Setti, and Radosław K. Wojciechowski, *The generalized porous medium
equation on graphs: existence and uniqueness of solutions with $\ell^1$ data*
(`arXiv:2112.01733v2`).

In `\label{thm:main2}`, `GPME.exists_continuous_modulus_of_isMildSolutionOn` furnishes a single
$\varepsilon$-independent continuous modulus $\delta$ with $\delta(0) = 0$; in the Concluding
Remark, `(H2)` with $\phi(0) = 0$ and local Lipschitz continuity on each $[-R, R]$ implies
$\Phi(\ell^1(X, \mu)) \subseteq \ell^1(X, \mu)$ directly.

## Main declarations

- **Full operator & Section 3 compatibility**: `GPME.gpmeFullOp`,
  `GPME.exists_gpme_sampledEpsDiscretization`, `GPME.gpme_classicalOn_isStrongOn`,
  `GPME.gpme_strongOn_isMildOn`, `GPME.gpme_classicalOn_isMildOn`, and global counterparts.
- **Theorem 2 (`\label{thm:main2}`)**: `GPME.exists_continuous_modulus_of_isMildSolutionOn`,
  `GPME.gpme_contraction_on`, `GPME.thm_main2_on`, `GPME.gpme_contraction_global`,
  `GPME.thm_main2_global`.
- **Regularity & applications (`\label{prop:continuity}`, `\label{cor:application}`)**:
  `GPME.prop_continuity_on`, `GPME.prop_continuity_global`, `GPME.nemytskiiLp`,
  `GPME.cor_application_on`, `GPME.cor_application_global`,
  `GPME.finite_gpme_existsUnique_globalClassical`, `GPME.lipschitzWith_nemytskiiLp`,
  `GPME.continuous_nemytskiiLp_of_lowerBound_localLipschitz`,
  `GPME.pme_lowerBound_bddRelDeg_existsUnique_globalClassical`,
  `GPME.natRay_pme_globalClassical_witness`, `GPME.starGeom_pme_not_continuous_nemytskii_witness`.

## Source correspondence

Corresponds to `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
Section 1 (`\label{thm:main2}`), Section 3 (`\label{eq:C-D}`, `\label{def:epsilon-discretization}`–
`\label{def:classical_solution}`), and Section 4.2 (`\label{prop:continuity}`,
`\label{cor:application}`, Concluding Remark `lines 1795–1803`).

## References

- D. Bianchi, A. G. Setti, and R. K. Wojciechowski, *The generalized porous medium equation on
  graphs: existence and uniqueness of solutions with $\ell^1$ data*, Calc. Var. Partial
  Differential Equations 61 (2022), Art. 171, `arXiv:2112.01733v2`.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*, Springer,
  2021.
- V. Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer, 2010.
-/

@[expose] public section

open WeightedGraph AccretiveOperator MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_01733.GPME

/-! ### Full GPME Operator, Monotonicity Lifting, and Section 3 Compatibility -/

section FullOperatorAndLifting

variable {X : Type*}

/-- The maximal GPME operator $\mathcal{L} = \Delta \Phi$ on $\ell^1(X, \mu)$ restricted to its
natural domain $\mathrm{dom}(\mathcal{L}) = \{u \in \ell^1(X, \mu) \mid \Phi u \in
\mathrm{dom}(\Delta),\ \Delta \Phi u \in \ell^1(X, \mu)\}$ (`lines 1094–1097`). -/
noncomputable def gpmeFullOp (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    WeightedLp μ hμ 1 → Set (WeightedLp μ hμ 1) :=
  gpmePartialOp w κ μ hμ φ {u | InGpmeDomain w κ μ hμ φ u}

lemma gpmeFullOp_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmeFullOp w κ μ hμ φ = gpmePartialOp w κ μ hμ φ {u | InGpmeDomain w κ μ hμ φ u} :=
  rfl

@[simp, grind =]
lemma mem_gpmeFullOp_iff {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ}
    {u z : WeightedLp μ hμ 1} :
    z ∈ gpmeFullOp w κ μ hμ φ u ↔
      InGpmeDomain w κ μ hμ φ u ∧ z = gpmeOp w κ μ hμ φ u := by
  simp [gpmeFullOp_def, mem_gpmePartialOp_iff]

@[simp, grind =]
lemma dom_gpmeFullOp (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    AccretiveOperator.dom (gpmeFullOp w κ μ hμ φ) = {u | InGpmeDomain w κ μ hμ φ u} := by
  rw [gpmeFullOp_def, gpmePartialOp_def, AccretiveOperator.dom_ofPartFun]

/-- Density of $\mathrm{dom}(\mathcal{L})$ in $\ell^1(X, \mu)$ when $\phi(0) = 0$. -/
theorem closure_dom_gpmeFullOp_eq_univ {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    closure (AccretiveOperator.dom (gpmeFullOp w κ μ hμ φ)) = Set.univ := by
  rw [dom_gpmeFullOp]
  exact closure_inGpmeDomain_eq_univ hw κ hμ hφ0

/-- Set inclusion $\mathcal{L}|_\Omega \subseteq \mathcal{L}$ of graphs in $\ell^1(X, \mu)$. -/
theorem gpmeMainOmega_partialOp_sub {w : X → X → ℝ} (hw : IsGraphWeight w) (κ μ : X → ℝ)
    (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) (u : WeightedLp μ hμ 1) :
    gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ) u ⊆ gpmeFullOp w κ μ hμ φ u := by
  intro z hz
  rw [mem_gpmePartialOp_iff] at hz
  exact mem_gpmeFullOp_iff.mpr ⟨gpmeMainOmega_subset_inGpmeDomain hw κ μ hμ φ hz.1, hz.2⟩

/-- On a finite graph, the global approximating domain $\Omega$ equals $\ell^1(X, \mu)$. -/
theorem gpmeMainOmega_eq_univ_of_finite [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmeMainOmega hw κ μ hμ φ = Set.univ := by
  ext u
  simp only [mem_gpmeMainOmega_iff, Set.mem_univ, iff_true]
  refine ⟨inGpmeDomain_of_fintype w κ μ hμ φ u, fun C ↦ ?_⟩
  rw [mem_compOmega_iff, gpmeOmegaFilter_eq_of_finite]
  exact inGpmeDomain_of_fintype _ _ _ _ _ (restrictWeightedLp μ hμ C.supp u)

/-- On a finite graph, $\mathcal{L}|_\Omega = \mathcal{L}$. -/
theorem gpmePartialOp_mainOmega_eq_gpmeFullOp_of_finite [Finite X] {w : X → X → ℝ}
    (hw : IsGraphWeight w) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ) :
    gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ) = gpmeFullOp w κ μ hμ φ := by
  rw [gpmeMainOmega_eq_univ_of_finite hw κ μ hμ φ, gpmeFullOp_def]
  congr 1
  ext u
  simp [inGpmeDomain_of_fintype]

private lemma isImplicitEulerChain_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} {u_disc : Fin (n + 1) → E}
    (h : IsImplicitEulerChain A f_disc t u_disc) :
    IsImplicitEulerChain B f_disc t u_disc := fun i ↦
  let ⟨v, hv, hstep⟩ := h i
  ⟨v, hAB _ hv, hstep⟩

private lemma isMildSolutionOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (h : IsMildSolutionOn A f T u₀ u) :
    IsMildSolutionOn B f T u₀ u :=
  ⟨h.continuousOn, h.initial, fun _ hε ↦
    let ⟨n, t, f_disc, u_disc, hdisc, hu0, hchain, happ⟩ := h.approx hε
    ⟨n, t, f_disc, u_disc, hdisc, hu0, isImplicitEulerChain_mono hAB hchain, happ⟩⟩

private lemma isSampledMildSolutionOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (h : IsSampledMildSolutionOn A f T u₀ u) :
    IsSampledMildSolutionOn B f T u₀ u :=
  ⟨h.continuousOn, h.initial, fun _ hε ↦
    let ⟨n, t, f_disc, u_disc, hsol, happ⟩ := h.2.2 hε
    ⟨n, t, f_disc, u_disc, ⟨hsol.1, hsol.2.1, isImplicitEulerChain_mono hAB hsol.2.2⟩, happ⟩⟩

private lemma dom_mono_sub {E : Type*} {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) :
    AccretiveOperator.dom A ⊆ AccretiveOperator.dom B := by
  rintro x ⟨v, hv⟩
  exact ⟨v, hAB x hv⟩

private lemma isStrongSolutionOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (h : IsStrongSolutionOn A f T u₀ u) :
    IsStrongSolutionOn B f T u₀ u :=
  let ⟨u', hw, hae⟩ := h.exists_weakDeriv
  ⟨fun _ hr ↦ closure_mono (dom_mono_sub hAB) (h.mem_closure_dom hr),
    h.continuousOn, h.initial, u', hw, hae.mono fun _ hr ↦ hAB _ hr⟩

private lemma isClassicalSolutionOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Set E} (hAB : ∀ x, A x ⊆ B x) {f : ℝ → E} {T : ℝ} {u₀ : E} {u : ℝ → E}
    (h : IsClassicalSolutionOn A f T u₀ u) :
    IsClassicalSolutionOn B f T u₀ u :=
  ⟨fun _ hr ↦ closure_mono (dom_mono_sub hAB) (h.mem_closure_dom hr),
    h.continuousOn, h.initial, h.contDiffOn, fun _ hr ↦ hAB _ (h.mem_of_mem_Ioo hr)⟩

/-- **Remark 4** (`\label{rem:existence_discretization}`, `lines 1083–1085`): every
$f \in L^1([0, T]; \ell^1(X, \mu))$ ($0 < T$) admits a sampled $\varepsilon$-discretization for
every $\varepsilon > 0$. -/
theorem exists_gpme_sampledEpsDiscretization {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {f : ℝ → WeightedLp μ hμ 1} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hf : IntegrableOn f (Set.Icc 0 T)) :
    ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → WeightedLp μ hμ 1),
      0 < n ∧ IsSampledEpsDiscretization f T ε t f_disc :=
  exists_sampledEpsDiscretization hT hε hf

/-- Lifting mild solutions on `[0, T]` from $\mathcal{L}|_\Omega$ to $\mathcal{L}$. -/
theorem isMildSolutionOn_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {T : ℝ} {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsMildSolutionOn (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f T u₀ u) :
    IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  isMildSolutionOn_mono (gpmeMainOmega_partialOp_sub hw κ μ hμ φ) hu

/-- Lifting sampled mild solutions on `[0, T]` from $\mathcal{L}|_\Omega$ to $\mathcal{L}$. -/
theorem isSampledMildSolutionOn_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {T : ℝ} {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsSampledMildSolutionOn
      (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f T u₀ u) :
    IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  isSampledMildSolutionOn_mono (gpmeMainOmega_partialOp_sub hw κ μ hμ φ) hu

/-- Lifting global mild solutions on `[0, ∞)` from $\mathcal{L}|_\Omega$ to $\mathcal{L}$. -/
theorem isGlobalMildSolution_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalMildSolution (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f u₀ u) :
    IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u := fun _ ha ↦
  isMildSolutionOn_gpmeFullOp_of_mainOmega hw (hu ha)

/-- Lifting global sampled mild solutions on `[0, ∞)` from $\mathcal{L}|_\Omega$ to
$\mathcal{L}$. -/
theorem isGlobalSampledMildSolution_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalSampledMildSolution
      (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f u₀ u) :
    IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u := fun _ ha ↦
  isSampledMildSolutionOn_gpmeFullOp_of_mainOmega hw (hu ha)

/-- Lifting strong solutions on `[0, T]` from $\mathcal{L}|_\Omega$ to $\mathcal{L}$. -/
theorem isStrongSolutionOn_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {T : ℝ} {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsStrongSolutionOn (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f T u₀ u) :
    IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  isStrongSolutionOn_mono (gpmeMainOmega_partialOp_sub hw κ μ hμ φ) hu

/-- Lifting classical solutions on `[0, T]` from $\mathcal{L}|_\Omega$ to $\mathcal{L}$. -/
theorem isClassicalSolutionOn_gpmeFullOp_of_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1}
    {T : ℝ} {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsClassicalSolutionOn (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f T u₀ u) :
    IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  isClassicalSolutionOn_mono (gpmeMainOmega_partialOp_sub hw κ μ hμ φ) hu

/-- Section 3 compatibility (`lines 1153–1154`): every classical GPME solution on `[0, T]` is a
strong GPME solution on `[0, T]`. -/
theorem gpme_classicalOn_isStrongOn {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} {u₀ : WeightedLp μ hμ 1}
    {u : ℝ → WeightedLp μ hμ 1} (hu : IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) :
    IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  hu.isStrongSolutionOn

/-- Section 3 compatibility (`lines 1153–1154`): every global classical GPME solution on `[0, ∞)`
is a global strong GPME solution on `[0, ∞)`. -/
theorem gpme_globalClassical_isGlobalStrong {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} {u₀ : WeightedLp μ hμ 1}
    {u : ℝ → WeightedLp μ hμ 1} (hu : IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) :
    IsGlobalStrongSolution (gpmeFullOp w κ μ hμ φ) f u₀ u :=
  hu.isGlobalStrongSolution

/-- Section 3 compatibility (`lines 1153–1154`): every strong GPME solution on `[0, T]` with
integrable forcing $f$ is a mild GPME solution on `[0, T]`. -/
theorem gpme_strongOn_isMildOn {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) :
    IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  hu.isMildSolutionOn hT hf

/-- Section 3 compatibility (`lines 1153–1154`): every global strong GPME solution on `[0, ∞)`
with locally integrable forcing $f$ is a global mild GPME solution on `[0, ∞)`. -/
theorem gpme_globalStrong_isGlobalMild {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalStrongSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) :
    IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u :=
  hu.isGlobalMildSolution hf

/-- Section 3 compatibility (`lines 1153–1154`): every classical GPME solution on `[0, T]` with
integrable forcing $f$ is a mild GPME solution on `[0, T]`. -/
theorem gpme_classicalOn_isMildOn {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) :
    IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u :=
  hu.isMildSolutionOn hT hf

/-- Section 3 compatibility (`lines 1153–1154`): every global classical GPME solution on `[0, ∞)`
with locally integrable forcing $f$ is a global mild GPME solution on `[0, ∞)`. -/
theorem gpme_globalClassical_isGlobalMild {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}
    {φ : ℝ → ℝ} {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) :
    IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u :=
  hu.isGlobalMildSolution hf

end FullOperatorAndLifting

/-! ### Continuous Uniform Convergence Modulus and Theorem 2 (`\label{thm:main2}`) -/

section UniformModulusAndMain2

variable {X : Type*}

private lemma eulerChain_norm_le_of_zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Set E} (hA : IsAccretive A) (h0 : (0 : E) ∈ A 0) {n : ℕ} {f_disc : Fin n → E}
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) {u_disc : Fin (n + 1) → E}
    (hu : IsImplicitEulerChain A f_disc t u_disc) (k : Fin (n + 1)) :
    ‖u_disc k‖ ≤ ‖u_disc 0‖ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1),
      stepSize t i * ‖f_disc i‖ := by
  induction k using Fin.induction with
  | zero => simp
  | @succ j ih =>
    obtain ⟨v, hv, hstep⟩ := hu j
    have hpos : 0 < stepSize t j := stepSize_pos ht j
    have hres_u : u_disc j.succ + stepSize t j • v =
        u_disc j.castSucc + stepSize t j • f_disc j := by
      calc u_disc j.succ + stepSize t j • v
          = u_disc j.castSucc + ((u_disc j.succ - u_disc j.castSucc) + stepSize t j • v) := by
            abel
        _ = u_disc j.castSucc + stepSize t j • f_disc j := by rw [hstep]
    have hres := hA.norm_sub_le_of_resolvent (z₂ := 0) hpos.le hv h0 hres_u (by simp)
    rw [sub_zero, sub_zero] at hres
    have hstep_le : ‖u_disc j.succ‖ ≤ ‖u_disc j.castSucc‖ + stepSize t j * ‖f_disc j‖ := by
      calc ‖u_disc j.succ‖ ≤ ‖u_disc j.castSucc + stepSize t j • f_disc j‖ := hres
        _ ≤ ‖u_disc j.castSucc‖ + ‖stepSize t j • f_disc j‖ := norm_add_le _ _
        _ = ‖u_disc j.castSucc‖ + stepSize t j * ‖f_disc j‖ := by
            rw [norm_smul, Real.norm_of_nonneg hpos.le]
    have hfilter : Finset.univ.filter (fun i : Fin n ↦ i.1 < j.succ.1) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.castSucc.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc]
      exact ⟨fun hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim Or.inr (fun h ↦ Or.inl (Fin.ext h)),
        by rintro (rfl | hlt) <;> omega⟩
    rw [hfilter, Finset.sum_insert (by simp)]
    linarith

private lemma fin_sum_intervalIntegral {n : ℕ} {t : Fin (n + 1) → ℝ} {g : ℝ → ℝ}
    (hg : ∀ j k : Fin (n + 1), IntervalIntegrable g volume (t j) (t k)) :
    ∑ i : Fin n, ∫ τ in t i.castSucc..t i.succ, g τ = ∫ τ in t 0..t (Fin.last n), g τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih fun j k ↦ hg j.castSucc k.castSucc, Fin.castSucc_zero, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals (hg 0 (Fin.last n).castSucc)
      (hg (Fin.last n).castSucc (Fin.last (n + 1)))

private lemma epsApprox_norm_le_of_zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Set E} (hA : IsAccretive A) (h0 : (0 : E) ∈ A 0) {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {ε : ℝ} {u₀ : E} {n : ℕ}
    {t : Fin (n + 1) → ℝ} {f_disc : Fin n → E} {u_disc : Fin (n + 1) → E}
    (happrox : IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc)
    {r : ℝ} (hr : r ∈ Set.Icc 0 (t (Fin.last n))) :
    ‖piecewiseConstApprox t u_disc r‖ ≤ ‖u₀‖ + ε + ∫ τ in (0 : ℝ)..T, ‖f τ‖ := by
  have hdisc := happrox.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at hdisc
  obtain ⟨k, hk⟩ := piecewiseConstApprox_mem_range hdisc.1.2.1 u_disc (by rwa [hdisc.1.1])
  rw [← hk]
  have hchain := eulerChain_norm_le_of_zero_mem hA h0 hdisc.1.2.1 happrox.chain k
  rw [happrox.initial] at hchain
  have hf_ii : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf
  have hf_norm_ii : IntervalIntegrable (fun τ ↦ ‖f τ‖) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf.norm
  have ht_Icc : ∀ m : Fin (n + 1), t m ∈ Set.Icc 0 T := fun m ↦
    ⟨hdisc.1.1 ▸ hdisc.1.2.1.monotone (Fin.zero_le m),
      (hdisc.1.2.1.monotone (Fin.le_last m)).trans hdisc.1.2.2⟩
  have hterm : ∀ i : Fin n, stepSize t i * ‖f_disc i‖ ≤
      (∫ τ in t i.castSucc..t i.succ, ‖f τ - f_disc i‖) +
        ∫ τ in t i.castSucc..t i.succ, ‖f τ‖ := fun i ↦ by
    have hf_sub_ii : IntervalIntegrable f volume (t i.castSucc) (t i.succ) :=
      hf_ii.mono_set (Set.uIcc_of_le hT.le ▸ Set.uIcc_subset_Icc (ht_Icc _) (ht_Icc _))
    have hf_err_ii := (hf_sub_ii.sub (intervalIntegrable_const (c := f_disc i))).norm
    have hconst : stepSize t i * ‖f_disc i‖ = ∫ _ in t i.castSucc..t i.succ, ‖f_disc i‖ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, stepSize_apply]
    rw [hconst, ← intervalIntegral.integral_add hf_err_ii hf_sub_ii.norm]
    refine intervalIntegral.integral_mono_on (hdisc.1.2.1 (Fin.castSucc_lt_succ (i := i))).le
      intervalIntegrable_const (hf_err_ii.add hf_sub_ii.norm) fun τ _ ↦ ?_
    simpa using (norm_sub_le (f τ) (f τ - f_disc i)).trans_eq (by ring)
  have hsum_flt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1), stepSize t i * ‖f_disc i‖) ≤
        ∑ i : Fin n, stepSize t i * ‖f_disc i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
      mul_nonneg (stepSize_pos hdisc.1.2.1 i).le (norm_nonneg _)
  have hsum_term : ∑ i : Fin n, stepSize t i * ‖f_disc i‖ ≤
      (∑ i : Fin n, ∫ τ in t i.castSucc..t i.succ, ‖f τ - f_disc i‖) +
        ∑ i : Fin n, ∫ τ in t i.castSucc..t i.succ, ‖f τ‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hsum_f : (∑ i : Fin n, ∫ τ in t i.castSucc..t i.succ, ‖f τ‖) ≤ ∫ τ in (0 : ℝ)..T, ‖f τ‖ := by
    rw [fin_sum_intervalIntegral fun j k ↦ hf_norm_ii.mono_set
      (Set.uIcc_of_le hT.le ▸ Set.uIcc_subset_Icc (ht_Icc j) (ht_Icc k)), hdisc.1.1]
    exact intervalIntegral.integral_mono_interval (by simp)
      (hdisc.1.1 ▸ hdisc.1.2.1.monotone (Fin.zero_le _)) hdisc.1.2.2
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf_norm_ii
  linarith [hdisc.2.2.2]

/-- Existence of a single continuous modulus $\delta : \mathbb{R} \to [0, \infty)$ with
$\delta(0) = 0$ bounding $\|u(t) - u_\varepsilon(t)\| \le \delta(\varepsilon)$ on
$[0, T - \varepsilon]$ for every $\varepsilon > 0$ and every $\varepsilon$-approximate solution
$u_\varepsilon$ (`\eqref{uniform_limit}`, `lines 356–359`). -/
theorem exists_continuous_modulus_of_isMildSolutionOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Set E} (hA : IsAccretive A) (h0 : (0 : E) ∈ A 0)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} {u : ℝ → E} (hu : IsMildSolutionOn A f T u₀ u) :
    ∃ δ : ℝ → ℝ, Continuous δ ∧ δ 0 = 0 ∧ (∀ ε, 0 ≤ δ ε) ∧
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃n : ℕ⦄ ⦃t : Fin (n + 1) → ℝ⦄ ⦃f_disc : Fin n → E⦄
        ⦃u_disc : Fin (n + 1) → E⦄,
        IsEpsApproxSolutionOn A f T ε u₀ t f_disc u_disc →
        ∀ r ∈ Set.Icc 0 (T - ε), ‖u r - piecewiseConstApprox t u_disc r‖ ≤ δ ε := by
  choose d₀ hd₀_pos hd₀_bd using fun k : ℕ ↦
    tendsto_epsApprox_uniform hA hT hf hu ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  let d : ℕ → ℝ := Nat.rec (min (1 / 2) (d₀ 0)) fun k prev ↦ min (prev / 2) (d₀ (k + 1))
  have hd_pos : ∀ k : ℕ, 0 < d k := fun k ↦ by
    induction k with
    | zero => exact lt_min (by norm_num) (hd₀_pos 0)
    | succ k ih => exact lt_min (half_pos ih) (hd₀_pos (k + 1))
  have hd_le_d₀ : ∀ k : ℕ, d k ≤ d₀ k := fun k ↦ by cases k <;> exact min_le_right _ _
  have hd_le_pow : ∀ k : ℕ, d k ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => exact (min_le_left (1 / 2 : ℝ) (d₀ 0)).trans_eq (by norm_num)
    | succ k ih =>
      have h1 : d (k + 1) ≤ d k / 2 := min_le_left _ _
      linarith [show (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) / 2 by ring]
  have hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)) (fun k ↦ (hd_pos k).le) hd_le_pow
  obtain ⟨S_u, hSu⟩ := (isCompact_Icc.image_of_continuousOn hu.continuousOn.norm).bddAbove
  let M₀ : ℝ := max S_u 0 + ‖u₀‖ + ∫ τ in (0 : ℝ)..T, ‖f τ‖
  have hM₀_nn : 0 ≤ M₀ := by
    have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..T, ‖f τ‖ :=
      intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
    have hmax : 0 ≤ max S_u 0 := le_max_right _ _
    positivity
  let term : ℕ → ℝ → ℝ := fun k ε ↦ (1 / 2 : ℝ) ^ (k + 1) * min 1 (max 0 (ε / d (k + 1)))
  let δ : ℝ → ℝ := fun ε ↦ max 0 ε + M₀ * min 1 (max 0 (ε / d 0)) + ∑' k : ℕ, term k ε
  have hterm_nn : ∀ k ε, 0 ≤ term k ε := fun k ε ↦
    mul_nonneg (by positivity) (le_min zero_le_one (le_max_left _ _))
  have hterm_le : ∀ k ε, ‖term k ε‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ε ↦ by
    rw [Real.norm_of_nonneg (hterm_nn k ε)]
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hsum_term : ∀ ε : ℝ, Summable (fun k : ℕ ↦ term k ε) := fun ε ↦
    Summable.of_nonneg_of_le (hterm_nn · ε) (fun k ↦ by
      simpa [Real.norm_of_nonneg (hterm_nn k ε)] using hterm_le k ε) hsum_geom
  have hcont_δ : Continuous δ := ((continuous_const.max continuous_id).add (continuous_const.mul
    (continuous_const.min (continuous_const.max (continuous_id.div_const _))))).add
    (continuous_tsum (fun k ↦ by dsimp only [term]; fun_prop) hsum_geom hterm_le)
  have hδ_nn : ∀ ε, 0 ≤ δ ε := fun ε ↦
    add_nonneg (add_nonneg (le_max_left _ _)
      (mul_nonneg hM₀_nn (le_min zero_le_one (le_max_left _ _)))) (tsum_nonneg fun k ↦ hterm_nn k ε)
  refine ⟨δ, hcont_δ, by simp [δ, term], hδ_nn, fun ε hε n t f_disc u_disc happrox r hr ↦ ?_⟩
  have hdisc := happrox.isEpsDiscretization
  rw [isEpsDiscretization_iff, isPartition_iff] at hdisc
  have hr_last : r ∈ Set.Icc 0 (t (Fin.last n)) := ⟨hr.1, hr.2.trans (by linarith [hdisc.2.2.1])⟩
  rcases le_or_gt (d 0) ε with hge | hlt
  · have hdiv : 1 ≤ ε / d 0 := (one_le_div (hd_pos 0)).mpr hge
    have hmin1 : min 1 (max 0 (ε / d 0)) = 1 := by
      rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]
    have htsum_nn : 0 ≤ ∑' k : ℕ, term k ε := tsum_nonneg fun k ↦ hterm_nn k ε
    have hu_bd : ‖u r‖ ≤ max S_u 0 :=
      (hSu ⟨r, ⟨hr_last.1, hr_last.2.trans hdisc.1.2.2⟩, rfl⟩).trans (le_max_left _ _)
    have hpca_bd := epsApprox_norm_le_of_zero_mem hA h0 hT hf happrox hr_last
    have hdiff_bd : ‖u r - piecewiseConstApprox t u_disc r‖ ≤ M₀ + ε := by
      calc ‖u r - piecewiseConstApprox t u_disc r‖
          ≤ ‖u r‖ + ‖piecewiseConstApprox t u_disc r‖ := norm_sub_le _ _
        _ ≤ M₀ + ε := by dsimp [M₀]; linarith [hu_bd, hpca_bd]
    rw [show δ ε = max 0 ε + M₀ * min 1 (max 0 (ε / d 0)) + ∑' k : ℕ, term k ε from rfl, hmin1,
      max_eq_right hε.le, mul_one]
    linarith
  · have hex : ∃ j : ℕ, d (j + 1) ≤ ε :=
      ((hd_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).eventually (Iic_mem_nhds hε)).exists
    let : DecidablePred fun j : ℕ ↦ d (j + 1) ≤ ε := Classical.decPred _
    let k : ℕ := Nat.find hex
    have hε_lt_dk : ε < d k := by
      by_cases hk0 : k = 0
      · rw [hk0]; exact hlt
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hj]
        exact lt_of_not_ge (Nat.find_min hex (by dsimp [k] at hj; omega))
    have hclose := hd₀_bd k hε (hε_lt_dk.trans_le (hd_le_d₀ k)) happrox r hr_last
    have hdiv : 1 ≤ ε / d (k + 1) := (one_le_div (hd_pos (k + 1))).mpr (Nat.find_spec hex)
    have hterm_eq : term k ε = (1 / 2 : ℝ) ^ (k + 1) := by
      dsimp only [term]
      rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv, mul_one]
    have h1_nn : 0 ≤ max 0 ε := le_max_left _ _
    have h2_nn : 0 ≤ M₀ * min 1 (max 0 (ε / d 0)) :=
      mul_nonneg hM₀_nn (le_min zero_le_one (le_max_left _ _))
    calc ‖u r - piecewiseConstApprox t u_disc r‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := hclose.le
      _ ≤ ∑' j : ℕ, term j ε := hterm_eq ▸ (hsum_term ε).le_tsum k fun j _ ↦ hterm_nn j ε
      _ ≤ δ ε := by dsimp only [δ]; linarith

private lemma nonnegCone_add_smul {μ : X → ℝ} {hμ : ∀ x, 0 < μ x} ⦃x y : WeightedLp μ hμ 1⦄
    (hx : x ∈ WeightedLp.nonnegCone μ hμ 1) (hy : y ∈ WeightedLp.nonnegCone μ hμ 1)
    ⦃r : ℝ⦄ (hr : 0 < r) :
    x + r • y ∈ WeightedLp.nonnegCone μ hμ 1 := fun z ↦ by
  rw [WeightedLp.add_apply, WeightedLp.smul_apply]
  exact add_nonneg (hx z) (mul_nonneg hr.le (hy z))

private lemma nonposCone_add_smul {μ : X → ℝ} {hμ : ∀ x, 0 < μ x} ⦃x y : WeightedLp μ hμ 1⦄
    (hx : x ∈ WeightedLp.nonposCone μ hμ 1) (hy : y ∈ WeightedLp.nonposCone μ hμ 1)
    ⦃r : ℝ⦄ (hr : 0 < r) :
    x + r • y ∈ WeightedLp.nonposCone μ hμ 1 := fun z ↦ by
  rw [WeightedLp.add_apply, WeightedLp.smul_apply]
  exact add_nonpos (hx z) (mul_nonpos_of_nonneg_of_nonpos hr.le (hy z))

private lemma mem_closure_dom_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (u₀ : WeightedLp μ hμ 1) :
    u₀ ∈ closure
      (AccretiveOperator.dom (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ))) := by
  rw [gpmePartialOp_def, AccretiveOperator.dom_ofPartFun, closure_gpmeMainOmega_eq_univ hw κ hμ hφ0]
  trivial

/-- Nonnegative-cone specialization of Theorem 2 on `[0, T]` (`\label{thm:main2}`). -/
theorem thm_main2_nonneg_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {T : ℝ} (hT : 0 < T) {f : ℝ → WeightedLp μ hμ 1} (hf : IntegrableOn f (Set.Icc 0 T))
    (u₀ : WeightedLp μ hμ 1) (hu₀ : u₀ ∈ WeightedLp.nonnegCone μ hμ 1)
    (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonnegCone μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsSampledMildSolutionOn LΩ f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ r ∈ Set.Icc 0 T, u r ∈ WeightedLp.nonnegCone μ hμ 1) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsMildSolutionOn LΩ f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_C, hu_uniq⟩ := existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn
    (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
    (hasRangeConditionOn_gpmeMainOmega_nonnegCone hw hκ hμ hφ)
    nonnegCone_add_smul hT hf hu₀ (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀) hfC
  exact ⟨u, hu_s, isSampledMildSolutionOn_gpmeFullOp_of_mainOmega hw hu_s,
    fun r hr ↦ (WeightedLp.isClosed_nonnegCone (μ := μ) (hμ := hμ) (p := 1)).closure_eq ▸
      hu_C r hr,
    hu_uniq⟩

/-- Nonpositive-cone specialization of Theorem 2 on `[0, T]` (`\label{thm:main2}`). -/
theorem thm_main2_nonpos_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {T : ℝ} (hT : 0 < T) {f : ℝ → WeightedLp μ hμ 1} (hf : IntegrableOn f (Set.Icc 0 T))
    (u₀ : WeightedLp μ hμ 1) (hu₀ : u₀ ∈ WeightedLp.nonposCone μ hμ 1)
    (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonposCone μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsSampledMildSolutionOn LΩ f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ r ∈ Set.Icc 0 T, u r ∈ WeightedLp.nonposCone μ hμ 1) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsMildSolutionOn LΩ f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_C, hu_uniq⟩ := existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn
    (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
    (hasRangeConditionOn_gpmeMainOmega_nonposCone hw hκ hμ hφ)
    nonposCone_add_smul hT hf hu₀ (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀) hfC
  exact ⟨u, hu_s, isSampledMildSolutionOn_gpmeFullOp_of_mainOmega hw hu_s,
    fun r hr ↦ (WeightedLp.isClosed_nonposCone (μ := μ) (hμ := hμ) (p := 1)).closure_eq ▸
      hu_C r hr,
    hu_uniq⟩

/-- Sign-changing `(H1) ∨ (H2) ∨ (H3)` specialization of Theorem 2 on `[0, T]`. -/
theorem thm_main2_of_H1_or_H2_or_H3_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hH : (∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
      (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
        ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u)))
    {T : ℝ} (hT : 0 < T) {f : ℝ → WeightedLp μ hμ 1} (hf : IntegrableOn f (Set.Icc 0 T))
    (u₀ : WeightedLp μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsSampledMildSolutionOn LΩ f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsMildSolutionOn LΩ f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_uniq⟩ := existsUnique_sampledMildSolutionOn_of_isMAccretive
    (isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3 hw hκ hμ hφ hH) hT hf
    (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀)
  exact ⟨u, hu_s, isSampledMildSolutionOn_gpmeFullOp_of_mainOmega hw hu_s, hu_uniq⟩

/-- Bénilan integral contraction `\eqref{contraction_of_solutions}` for any pair of mild
solutions $(u_0, f)$ and $(\hat{u}_0, \hat{f})$ of $\mathcal{L}|_\Omega$ on $[0, T]$. -/
theorem gpme_contraction_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {T : ℝ} (hT : 0 < T) {f g : ℝ → WeightedLp μ hμ 1}
    (hf : IntegrableOn f (Set.Icc 0 T)) (hg : IntegrableOn g (Set.Icc 0 T))
    {u₀ v₀ : WeightedLp μ hμ 1} {u v : ℝ → WeightedLp μ hμ 1}
    (hu : IsMildSolutionOn (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f T u₀ u)
    (hv : IsMildSolutionOn (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) g T v₀ v)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (ht₁₂ : t₁ ≤ t₂) :
    ‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖ :=
  norm_sub_le_add_intervalIntegral_of_isMildSolutionOn
    (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ) hT hf hg hu hv ht₁ ht₂ ht₁₂

private lemma zero_mem_gpmePartialOp_mainOmega {w : X → X → ℝ} (hw : IsGraphWeight w) (κ : X → ℝ)
    {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    (0 : WeightedLp μ hμ 1) ∈
      gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ) 0 := by
  rw [mem_gpmePartialOp_iff]
  refine ⟨?_, (gpmeOp_zero hφ0).symm⟩
  simpa using ofFinsupp_mem_gpmeMainOmega hw κ hμ hφ0 (0 : X →₀ ℝ)

/-- **Theorem 2 on `[0, T]`** (`\label{thm:main2}`, `lines 341–366` and Section 4.2
`lines 1727–1757`): given $u_0 \in \ell^1(X, \mu)$ and $f \in L^1([0, T]; \ell^1(X, \mu))$,
under either (a) cone invariance ($u_0, f \ge 0$ or $u_0, f \le 0$ a.e.) or (b) any of `(H1)`,
`(H2)`, `(H3)`, there exists a sampled mild solution $u$ for $\mathcal{L}|_\Omega$ and
$\mathcal{L}$ on $[0, T]$, unique among all mild solutions for $\mathcal{L}|_\Omega$, admitting a
continuous uniform approximation modulus `\eqref{uniform_limit}`, satisfying Bénilan's integral
contraction `\eqref{contraction_of_solutions}`, and preserving the sign of $(u_0, f)$ in case (a).
-/
theorem thm_main2_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) {T : ℝ} (hT : 0 < T)
    {f : ℝ → WeightedLp μ hμ 1} (hf : IntegrableOn f (Set.Icc 0 T)) (u₀ : WeightedLp μ hμ 1)
    (hcond :
      (u₀ ∈ WeightedLp.nonnegCone μ hμ 1 ∧
        ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonnegCone μ hμ 1) ∨
      (u₀ ∈ WeightedLp.nonposCone μ hμ 1 ∧
        ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonposCone μ hμ 1) ∨
      (∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
      (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
        ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsSampledMildSolutionOn LΩ f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsMildSolutionOn LΩ f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) ∧
      (∃ δ : ℝ → ℝ, Continuous δ ∧ δ 0 = 0 ∧ (∀ ε, 0 ≤ δ ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃n : ℕ⦄ ⦃t : Fin (n + 1) → ℝ⦄
          ⦃f_disc : Fin n → WeightedLp μ hμ 1⦄ ⦃u_disc : Fin (n + 1) → WeightedLp μ hμ 1⦄,
          IsEpsApproxSolutionOn LΩ f T ε u₀ t f_disc u_disc →
          ∀ r ∈ Set.Icc 0 (T - ε), ‖u r - piecewiseConstApprox t u_disc r‖ ≤ δ ε) ∧
      (∀ ⦃g : ℝ → WeightedLp μ hμ 1⦄, IntegrableOn g (Set.Icc 0 T) →
        ∀ ⦃v₀ : WeightedLp μ hμ 1⦄ ⦃v : ℝ → WeightedLp μ hμ 1⦄,
        IsMildSolutionOn LΩ g T v₀ v → ∀ ⦃t₁ t₂ : ℝ⦄,
        t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → t₁ ≤ t₂ →
        ‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖) ∧
      ((u₀ ∈ WeightedLp.nonnegCone μ hμ 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonnegCone μ hμ 1) →
        ∀ r ∈ Set.Icc 0 T, u r ∈ WeightedLp.nonnegCone μ hμ 1) ∧
      ((u₀ ∈ WeightedLp.nonposCone μ hμ 1 ∧
          ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ WeightedLp.nonposCone μ hμ 1) →
        ∀ r ∈ Set.Icc 0 T, u r ∈ WeightedLp.nonposCone μ hμ 1) := by
  intro LΩ
  have hex : ∃ u : ℝ → WeightedLp μ hμ 1,
      IsSampledMildSolutionOn LΩ f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsMildSolutionOn LΩ f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
    rcases hcond with ⟨hu₀, hfC⟩ | ⟨hu₀, hfC⟩ | hH
    · obtain ⟨u, h1, h2, _, h4⟩ := thm_main2_nonneg_on hw hκ hμ hφ hT hf u₀ hu₀ hfC
      exact ⟨u, h1, h2, h4⟩
    · obtain ⟨u, h1, h2, _, h4⟩ := thm_main2_nonpos_on hw hκ hμ hφ hT hf u₀ hu₀ hfC
      exact ⟨u, h1, h2, h4⟩
    · exact thm_main2_of_H1_or_H2_or_H3_on hw hκ hμ hφ hH hT hf u₀
  obtain ⟨u, hu_om, hu_full, hu_uniq⟩ := hex
  refine ⟨u, hu_om, hu_full, hu_uniq,
    exists_continuous_modulus_of_isMildSolutionOn
      (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
      (zero_mem_gpmePartialOp_mainOmega hw κ hμ hφ.map_zero) hT hf hu_om.isMildSolutionOn,
    fun g hg v₀ v hv t₁ t₂ ht₁ ht₂ ht₁₂ ↦
      gpme_contraction_on hw hκ hμ hφ.strictMono hT hf hg hu_om.isMildSolutionOn hv ht₁ ht₂ ht₁₂,
    fun ⟨hu₀_nn, hf_nn⟩ r hr ↦ ?_, fun ⟨hu₀_np, hf_np⟩ r hr ↦ ?_⟩
  · obtain ⟨u', hu', _, hu'_nn, _⟩ := thm_main2_nonneg_on hw hκ hμ hφ hT hf u₀ hu₀_nn hf_nn
    exact hu_uniq u' hu'.isMildSolutionOn hr ▸ hu'_nn r hr
  · obtain ⟨u', hu', _, hu'_np, _⟩ := thm_main2_nonpos_on hw hκ hμ hφ hT hf u₀ hu₀_np hf_np
    exact hu_uniq u' hu'.isMildSolutionOn hr ▸ hu'_np r hr

/-- Nonnegative-cone specialization of Theorem 2 globally on `[0, ∞)` (`\label{thm:main2}`). -/
theorem thm_main2_nonneg_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (u₀ : WeightedLp μ hμ 1) (hu₀ : u₀ ∈ WeightedLp.nonnegCone μ hμ 1)
    (hfC : ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonnegCone μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalSampledMildSolution LΩ f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ r ≥ 0, u r ∈ WeightedLp.nonnegCone μ hμ 1) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsGlobalMildSolution LΩ f u₀ v → Set.EqOn v u (Set.Ici 0)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_C, _, hu_uniq⟩ := exists_globalSampledMildSolution_of_hasRangeConditionOn
    (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
    (hasRangeConditionOn_gpmeMainOmega_nonnegCone hw hκ hμ hφ)
    nonnegCone_add_smul hf hu₀ (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀) hfC
  exact ⟨u, hu_s, isGlobalSampledMildSolution_gpmeFullOp_of_mainOmega hw hu_s,
    fun r hr ↦ (WeightedLp.isClosed_nonnegCone (μ := μ) (hμ := hμ) (p := 1)).closure_eq ▸
      hu_C r hr,
    hu_uniq⟩

/-- Nonpositive-cone specialization of Theorem 2 globally on `[0, ∞)` (`\label{thm:main2}`). -/
theorem thm_main2_nonpos_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (u₀ : WeightedLp μ hμ 1) (hu₀ : u₀ ∈ WeightedLp.nonposCone μ hμ 1)
    (hfC : ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonposCone μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalSampledMildSolution LΩ f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ r ≥ 0, u r ∈ WeightedLp.nonposCone μ hμ 1) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsGlobalMildSolution LΩ f u₀ v → Set.EqOn v u (Set.Ici 0)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_C, _, hu_uniq⟩ := exists_globalSampledMildSolution_of_hasRangeConditionOn
    (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
    (hasRangeConditionOn_gpmeMainOmega_nonposCone hw hκ hμ hφ)
    nonposCone_add_smul hf hu₀ (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀) hfC
  exact ⟨u, hu_s, isGlobalSampledMildSolution_gpmeFullOp_of_mainOmega hw hu_s,
    fun r hr ↦ (WeightedLp.isClosed_nonposCone (μ := μ) (hμ := hμ) (p := 1)).closure_eq ▸
      hu_C r hr,
    hu_uniq⟩

/-- Sign-changing `(H1) ∨ (H2) ∨ (H3)` specialization of Theorem 2 globally on `[0, ∞)`. -/
theorem thm_main2_of_H1_or_H2_or_H3_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hH : (∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
      (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
        ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u)))
    {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (u₀ : WeightedLp μ hμ 1) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalSampledMildSolution LΩ f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsGlobalMildSolution LΩ f u₀ v → Set.EqOn v u (Set.Ici 0)) := by
  intro LΩ
  obtain ⟨u, hu_s, hu_uniq⟩ := existsUnique_globalSampledMildSolution_of_isMAccretive
    (isMAccretive_gpmePartialOp_mainOmega_of_H1_or_H2_or_H3 hw hκ hμ hφ hH) hf
    (mem_closure_dom_mainOmega hw κ hμ hφ.map_zero u₀)
  exact ⟨u, hu_s, isGlobalSampledMildSolution_gpmeFullOp_of_mainOmega hw hu_s, hu_uniq⟩

/-- Global Bénilan integral contraction `\eqref{contraction_of_solutions}` on `[0, ∞)`. -/
theorem gpme_contraction_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {f g : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (hg : ∀ a > 0, IntegrableOn g (Set.Icc 0 a))
    {u₀ v₀ : WeightedLp μ hμ 1} {u v : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalMildSolution (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) f u₀ u)
    (hv : IsGlobalMildSolution (gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)) g v₀ v)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    ‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖ := by
  have ha : 0 < t₂ + 1 := by linarith
  exact gpme_contraction_on hw hκ hμ hφ ha (hf _ ha) (hg _ ha) (hu ha) (hv ha)
    ⟨ht₁, by linarith⟩ ⟨ht₁.trans ht₁₂, by linarith⟩ ht₁₂

/-- **Theorem 2 globally on `[0, ∞)`** (`\label{thm:main2}`, `lines 341–366`, `1727–1757`):
for $u_0 \in \ell^1(X, \mu)$ and $f \in L^1_{\mathrm{loc}}([0, \infty); \ell^1(X, \mu))$, under
cone invariance or `(H1) ∨ (H2) ∨ (H3)`, yields global existence and uniqueness on $[0, \infty)$,
compact-interval uniform convergence moduli `\eqref{uniform_limit}`, global contraction
`\eqref{contraction_of_solutions}`, and global sign preservation in case (a). -/
theorem thm_main2_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) {f : ℝ → WeightedLp μ hμ 1}
    (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a)) (u₀ : WeightedLp μ hμ 1)
    (hcond :
      (u₀ ∈ WeightedLp.nonnegCone μ hμ 1 ∧
        ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonnegCone μ hμ 1) ∨
      (u₀ ∈ WeightedLp.nonposCone μ hμ 1 ∧
        ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonposCone μ hμ 1) ∨
      (∀ x, Finite ((supportGraph w hw).neighborSet x)) ∨
      (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ μ x) ∨
      (BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) ∧
        ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))) :
    let LΩ := gpmePartialOp w κ μ hμ φ (gpmeMainOmega hw κ μ hμ φ)
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalSampledMildSolution LΩ f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsGlobalMildSolution LΩ f u₀ v → Set.EqOn v u (Set.Ici 0)) ∧
      (∀ ⦃a : ℝ⦄, 0 < a → ∃ δ : ℝ → ℝ, Continuous δ ∧ δ 0 = 0 ∧ (∀ ε, 0 ≤ δ ε) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃n : ℕ⦄ ⦃t : Fin (n + 1) → ℝ⦄
          ⦃f_disc : Fin n → WeightedLp μ hμ 1⦄ ⦃u_disc : Fin (n + 1) → WeightedLp μ hμ 1⦄,
          IsEpsApproxSolutionOn LΩ f a ε u₀ t f_disc u_disc →
          ∀ r ∈ Set.Icc 0 (a - ε), ‖u r - piecewiseConstApprox t u_disc r‖ ≤ δ ε) ∧
      (∀ ⦃g : ℝ → WeightedLp μ hμ 1⦄, (∀ a > 0, IntegrableOn g (Set.Icc 0 a)) →
        ∀ ⦃v₀ : WeightedLp μ hμ 1⦄ ⦃v : ℝ → WeightedLp μ hμ 1⦄,
        IsGlobalMildSolution LΩ g v₀ v → ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
        ‖u t₂ - v t₂‖ ≤ ‖u t₁ - v t₁‖ + ∫ τ in t₁..t₂, ‖f τ - g τ‖) ∧
      ((u₀ ∈ WeightedLp.nonnegCone μ hμ 1 ∧
          ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonnegCone μ hμ 1) →
        ∀ r ≥ 0, u r ∈ WeightedLp.nonnegCone μ hμ 1) ∧
      ((u₀ ∈ WeightedLp.nonposCone μ hμ 1 ∧
          ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ WeightedLp.nonposCone μ hμ 1) →
        ∀ r ≥ 0, u r ∈ WeightedLp.nonposCone μ hμ 1) := by
  intro LΩ
  have hex : ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalSampledMildSolution LΩ f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1, IsGlobalMildSolution LΩ f u₀ v →
        Set.EqOn v u (Set.Ici 0)) := by
    rcases hcond with ⟨hu₀, hfC⟩ | ⟨hu₀, hfC⟩ | hH
    · obtain ⟨u, h1, h2, _, h4⟩ := thm_main2_nonneg_global hw hκ hμ hφ hf u₀ hu₀ hfC
      exact ⟨u, h1, h2, h4⟩
    · obtain ⟨u, h1, h2, _, h4⟩ := thm_main2_nonpos_global hw hκ hμ hφ hf u₀ hu₀ hfC
      exact ⟨u, h1, h2, h4⟩
    · exact thm_main2_of_H1_or_H2_or_H3_global hw hκ hμ hφ hH hf u₀
  obtain ⟨u, hu_om, hu_full, hu_uniq⟩ := hex
  refine ⟨u, hu_om, hu_full, hu_uniq, fun a ha ↦
    exists_continuous_modulus_of_isMildSolutionOn
      (isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ.strictMono)
      (zero_mem_gpmePartialOp_mainOmega hw κ hμ hφ.map_zero) ha (hf a ha)
      (hu_om ha).isMildSolutionOn,
    fun g hg v₀ v hv t₁ t₂ ht₁ ht₁₂ ↦
      gpme_contraction_global hw hκ hμ hφ.strictMono hf hg hu_om.isGlobalMildSolution hv ht₁ ht₁₂,
    fun ⟨hu₀_nn, hf_nn⟩ r hr ↦ ?_, fun ⟨hu₀_np, hf_np⟩ r hr ↦ ?_⟩
  · obtain ⟨u', hu', _, hu'_nn, _⟩ := thm_main2_nonneg_global hw hκ hμ hφ hf u₀ hu₀_nn hf_nn
    exact hu_uniq u' hu'.isGlobalMildSolution hr ▸ hu'_nn r hr
  · obtain ⟨u', hu', _, hu'_np, _⟩ := thm_main2_nonpos_global hw hκ hμ hφ hf u₀ hu₀_np hf_np
    exact hu_uniq u' hu'.isGlobalMildSolution hr ▸ hu'_np r hr

end UniformModulusAndMain2

/-! ### Continuity Regularity (`prop:continuity`, `cor:application`) and Concluding Remark -/

section RegularityAndApplications

variable {X : Type*}

/-- **Proposition 4.1** (`\label{prop:continuity}`, `lines 1761–1767`) on `[0, T]`: if
$\mathrm{dom}(\mathcal{L})$ is closed and $\mathcal{L}$ is continuous on
$\mathrm{dom}(\mathcal{L})$, then every mild GPME solution $u$ on $[0, T]$ ($0 < T$) with
$f \in L^1([0, T]; \ell^1(X, \mu))$ is a strong solution satisfying
$u(t) = u(0) - \int_0^t \mathcal{L} u(s)\,ds + \int_0^t f(s)\,ds$ for all $t \in [0, T]$; if
moreover $f \in C([0, T]; \ell^1(X, \mu))$ (or even continuous on $(0, T)$), then $u$ is a
classical solution. -/
theorem prop_continuity_on {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ}
    (hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u})
    (hL : ContinuousOn (gpmeOp w κ μ hμ φ) {u | InGpmeDomain w κ μ hμ φ u})
    {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) :
    IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u 0 - (∫ s in (0 : ℝ)..t, gpmeOp w κ μ hμ φ (u s)) + ∫ s in (0 : ℝ)..t, f s) ∧
      (ContinuousOn f (Set.Ioo 0 T) → IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) := by
  have hfull : gpmeFullOp w κ μ hμ φ =
      AccretiveOperator.ofPartFun {u | InGpmeDomain w κ μ hμ φ u} (gpmeOp w κ μ hμ φ) := rfl
  rw [hfull] at hu ⊢
  have heq := eq_add_intervalIntegral_sub_of_isMildSolutionOn_of_continuousOn hD hL hT hf hu
  have hu_D : ∀ s ∈ Set.Icc 0 T, u s ∈ {u | InGpmeDomain w κ μ hμ φ u} := fun s hs ↦ by
    have hmem := hu.mem_closure_dom hT s hs
    rwa [dom_ofPartFun, hD.closure_eq] at hmem
  have hLu_int : IntegrableOn (fun s ↦ gpmeOp w κ μ hμ φ (u s)) (Set.Icc 0 T) :=
    (hL.comp hu.continuousOn hu_D).integrableOn_compact isCompact_Icc
  refine ⟨isStrongSolutionOn_of_isMildSolutionOn_of_continuousOn hD hL hT hf hu, fun t ht ↦ ?_,
    fun hfc ↦ isClassicalSolutionOn_of_isMildSolutionOn_of_continuousOn hD hL hT hf hfc hu⟩
  have hf_ii : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf.mono_set (Set.Icc_subset_Icc_right ht.2))
  have hLu_ii : IntervalIntegrable (fun s ↦ gpmeOp w κ μ hμ φ (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hLu_int.mono_set (Set.Icc_subset_Icc_right ht.2))
  have h1 := heq t ht
  rw [intervalIntegral.integral_sub hf_ii hLu_ii] at h1
  rw [hu.initial, h1]
  abel

/-- Global `[0, ∞)` version of **Proposition 4.1** (`\label{prop:continuity}`). -/
theorem prop_continuity_global {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x} {φ : ℝ → ℝ}
    (hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u})
    (hL : ContinuousOn (gpmeOp w κ μ hμ φ) {u | InGpmeDomain w κ μ hμ φ u})
    {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : WeightedLp μ hμ 1} {u : ℝ → WeightedLp μ hμ 1}
    (hu : IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) :
    IsGlobalStrongSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ t ≥ 0,
        u t = u 0 - (∫ s in (0 : ℝ)..t, gpmeOp w κ μ hμ φ (u s)) + ∫ s in (0 : ℝ)..t, f s) ∧
      (ContinuousOn f (Set.Ioi 0) → IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) := by
  have hfull : gpmeFullOp w κ μ hμ φ =
      AccretiveOperator.ofPartFun {u | InGpmeDomain w κ μ hμ φ u} (gpmeOp w κ μ hμ φ) := rfl
  rw [hfull] at hu ⊢
  refine ⟨isGlobalStrongSolution_of_isGlobalMildSolution_of_continuousOn hD hL hf hu, fun t ht ↦ ?_,
    fun hfc ↦ isGlobalClassicalSolution_of_isGlobalMildSolution_of_continuousOn hD hL hf hfc hu⟩
  have ha : 0 < t + 1 := by linarith
  exact (prop_continuity_on hD hL ha (hf _ ha) (hu ha)).2.1 t ⟨ht, by linarith⟩

/-- Canonical Nemytskii operator $\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$ when
$\Phi(\ell^1(X, \mu)) \subseteq \ell^1(X, \mu)$. -/
noncomputable def nemytskiiLp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (u : WeightedLp μ hμ 1) : WeightedLp μ hμ 1 :=
  WeightedLp.ofMem hμ (nemytskii φ u) (hPhi u)

lemma nemytskiiLp_def {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (u : WeightedLp μ hμ 1) :
    nemytskiiLp hμ φ hPhi u = WeightedLp.ofMem hμ (nemytskii φ u) (hPhi u) := rfl

@[simp, grind =]
lemma coe_nemytskiiLp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (u : WeightedLp μ hμ 1) (x : X) :
    nemytskiiLp hμ φ hPhi u x = φ (u x) := by
  rw [nemytskiiLp_def, WeightedLp.coe_ofMem, nemytskii_apply]

private lemma bddAbove_weightedDeg_div_of_relNodeDegree {w : X → X → ℝ} {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ))) :
    BddAbove (Set.range fun x ↦ weightedDegree w x / μ x) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hle : weightedDegree w x / μ x ≤ relNodeDegree w κ μ x := by
    rw [relNodeDegree_def, nodeDegree_def]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hκ x)) (hμ x).le
  exact hle.trans (hM ⟨x, rfl⟩)

/-- **Corollary 4.2** (`\label{cor:application}`, `lines 1772–1793`, domain & continuity): if
$\sup_{x \in X} \mathrm{Deg}(x) < \infty$ and $\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$ is
continuous, then $\mathrm{dom}(\mathcal{L}) = \ell^1(X, \mu)$ and
$\mathcal{L} : \ell^1(X, \mu) \to \ell^1(X, \mu)$ is continuous. -/
theorem cor_application_dom_and_continuous {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ}
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ)))
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (hPhi_cont : Continuous (nemytskiiLp hμ φ hPhi)) :
    {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} = Set.univ ∧
      AccretiveOperator.dom (gpmeFullOp w κ μ hμ φ) = Set.univ ∧
      Continuous (gpmeOp w κ μ hμ φ) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ x, (weightedDegree w x + κ x) / μ x ≤ M := fun x ↦ by
    have h1 := hM₀ ⟨x, rfl⟩
    rw [relNodeDegree_def, nodeDegree_def] at h1
    exact h1.trans (le_max_left M₀ 0)
  let S := boundedSchrodingerCLM hw hκ hμ hM
  have hPhi_eq (u : WeightedLp μ hμ 1) : ⇑(nemytskiiLp hμ φ hPhi u) = nemytskii φ u :=
    funext (coe_nemytskiiLp hμ φ hPhi u)
  have hdom : ∀ u : WeightedLp μ hμ 1, InGpmeDomain w κ μ hμ φ u := fun u ↦ by
    have h1 := (memWeightedLp_one_weightedSchrodinger hw hκ hμ hM (nemytskiiLp hμ φ hPhi u)).1
    rw [hPhi_eq u] at h1
    exact ⟨inFormalDomain_of_memWeightedLp_one hw hκ hμ hM (hPhi u), h1⟩
  have hdom_univ : {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} = Set.univ := by
    ext u; simp [hdom u]
  have hop_eq : gpmeOp w κ μ hμ φ = fun u ↦ S (nemytskiiLp hμ φ hPhi u) := by
    ext u x
    rw [gpmeOp_apply_of_mem (hdom u), coe_boundedSchrodingerCLM, hPhi_eq u]
  refine ⟨hdom_univ, by rw [dom_gpmeFullOp, hdom_univ], ?_⟩
  rw [hop_eq]
  exact S.continuous.comp hPhi_cont

/-- When $\mathrm{dom}(\mathcal{L})$ is closed and $\mathcal{L}$ is continuous on
$\mathrm{dom}(\mathcal{L})$ (with $\phi(0) = 0$ and strictly increasing $\phi$), $\mathcal{L}$ on
$\mathrm{dom}(\mathcal{L}) = \ell^1(X, \mu)$ inherits accretivity from dense restriction
$\mathcal{L}|_\Omega$. -/
theorem isAccretive_gpmeFullOp_of_continuous {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) (hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u})
    (hL : ContinuousOn (gpmeOp w κ μ hμ φ) {u | InGpmeDomain w κ μ hμ φ u}) :
    IsAccretive (gpmeFullOp w κ μ hμ φ) := by
  have hD_univ : {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} = Set.univ := by
    rw [← hD.closure_eq, closure_inGpmeDomain_eq_univ hw κ hμ hφ0]
  have hL_cont : Continuous (gpmeOp w κ μ hμ φ) := by
    rwa [continuousOn_univ.symm, ← hD_univ]
  have hacc := isAccretive_gpmePartialOp_mainOmega hw hκ hμ hφ
  rw [gpmeFullOp_def, hD_univ, gpmePartialOp_def, AccretiveOperator.ofPartFun_univ,
    AccretiveOperator.isAccretive_ofFun_iff]
  intro u v t ht
  have hdense := closure_gpmeMainOmega_eq_univ hw κ hμ hφ0
  obtain ⟨uSeq, hu_om, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (gpmeMainOmega hw κ μ hμ φ) by rw [hdense]; trivial)
  obtain ⟨vSeq, hv_om, hv_lim⟩ := mem_closure_iff_seq_limit.mp
    (show v ∈ closure (gpmeMainOmega hw κ μ hμ φ) by rw [hdense]; trivial)
  have hLu := (hL_cont.continuousAt.tendsto).comp hu_lim
  have hLv := (hL_cont.continuousAt.tendsto).comp hv_lim
  refine le_of_tendsto_of_tendsto' (hu_lim.sub hv_lim).norm
    ((hu_lim.sub hv_lim).add (tendsto_const_nhds.smul (hLu.sub hLv))).norm fun n ↦ ?_
  exact hacc ((mem_gpmePartialOp_iff).mpr ⟨hu_om n, rfl⟩)
    ((mem_gpmePartialOp_iff).mpr ⟨hv_om n, rfl⟩) ht

/-- Under `IsFiltrationMap φ` and Corollary 4.2's hypotheses `(i)` and `(ii)`, the full GPME
operator $\mathcal{L}$ is $m$-accretive on $\ell^1(X, \mu)$ with
$\mathrm{dom}(\mathcal{L}) = \ell^1(X, \mu)$. -/
theorem isMAccretive_gpmeFullOp_of_bddRelDeg_continuous {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ)))
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (hPhi_cont : Continuous (nemytskiiLp hμ φ hPhi)) :
    IsMAccretive (gpmeFullOp w κ μ hμ φ) := by
  obtain ⟨hdom_univ, _, hcont⟩ :=
    cor_application_dom_and_continuous hw hκ hμ hbdd hPhi hPhi_cont
  have hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} := by
    rw [hdom_univ]; exact isClosed_univ
  refine ⟨isAccretive_gpmeFullOp_of_continuous hw hκ hμ hφ.strictMono hφ.map_zero hD
    hcont.continuousOn, fun lam hlam ↦ ?_⟩
  refine Set.Subset.antisymm (Set.subset_univ _) fun g _ ↦ ?_
  obtain ⟨u, ⟨hu_om, hu_sol, _⟩, _⟩ :=
    existsUnique_gpmeMainOmega_solve_of_bddDeg_nemytskii hw hκ hμ
      (bddAbove_weightedDeg_div_of_relNodeDegree hκ hμ hbdd) hφ hPhi hlam g
  exact ⟨u, gpmeOp w κ μ hμ φ u,
    gpmeMainOmega_partialOp_sub hw κ μ hμ φ u ((mem_gpmePartialOp_iff).mpr ⟨hu_om, rfl⟩), hu_sol⟩

/-- **Corollary 4.2 on `[0, T]`** (`\label{cor:application}`, `lines 1772–1793`): under
$\sup_X \mathrm{Deg} < \infty$ and continuous $\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$,
the full GPME Cauchy problem on $[0, T]$ ($0 < T$) has a unique mild = strong solution for every
$u_0 \in \ell^1(X, \mu)$ and $f \in L^1([0, T]; \ell^1(X, \mu))$ (classical whenever $f$ is
continuous). -/
theorem cor_application_on {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ)))
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (hPhi_cont : Continuous (nemytskiiLp hμ φ hPhi))
    {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    (u₀ : WeightedLp μ hμ 1) :
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ - (∫ s in (0 : ℝ)..t, gpmeOp w κ μ hμ φ (u s)) + ∫ s in (0 : ℝ)..t, f s) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) ∧
      (ContinuousOn f (Set.Ioo 0 T) →
        IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u) := by
  obtain ⟨hdom_univ, hdom_full, hcont⟩ :=
    cor_application_dom_and_continuous hw hκ hμ hbdd hPhi hPhi_cont
  have hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} := by
    rw [hdom_univ]; exact isClosed_univ
  have hmacc := isMAccretive_gpmeFullOp_of_bddRelDeg_continuous hw hκ hμ hφ hbdd hPhi hPhi_cont
  have hu₀_dom : u₀ ∈ closure (AccretiveOperator.dom (gpmeFullOp w κ μ hμ φ)) := by
    rw [hdom_full]; exact subset_closure trivial
  obtain ⟨u, hu_mild, hu_uniq⟩ :=
    existsUnique_sampledMildSolutionOn_of_isMAccretive hmacc hT hf hu₀_dom
  obtain ⟨hu_strong, hint_eq, hclass⟩ :=
    prop_continuity_on hD hcont.continuousOn hT hf hu_mild.isMildSolutionOn
  exact ⟨u, hu_strong, hu_mild, fun t ht ↦ by simpa [hu_mild.initial] using hint_eq t ht,
    hu_uniq, hclass⟩

/-- **Corollary 4.2 globally on `[0, ∞)`** (`\label{cor:application}`, `lines 1772–1793`). -/
theorem cor_application_global {w : X → X → ℝ} (hw : IsGraphWeight w) {κ μ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ)))
    (hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u))
    (hPhi_cont : Continuous (nemytskiiLp hμ φ hPhi))
    {f : ℝ → WeightedLp μ hμ 1} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    (u₀ : WeightedLp μ hμ 1) :
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalStrongSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ t ≥ 0,
        u t = u₀ - (∫ s in (0 : ℝ)..t, gpmeOp w κ μ hμ φ (u s)) + ∫ s in (0 : ℝ)..t, f s) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ v → Set.EqOn v u (Set.Ici 0)) ∧
      (ContinuousOn f (Set.Ioi 0) →
        IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ φ) f u₀ u) := by
  obtain ⟨hdom_univ, hdom_full, hcont⟩ :=
    cor_application_dom_and_continuous hw hκ hμ hbdd hPhi hPhi_cont
  have hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain w κ μ hμ φ u} := by
    rw [hdom_univ]; exact isClosed_univ
  have hmacc := isMAccretive_gpmeFullOp_of_bddRelDeg_continuous hw hκ hμ hφ hbdd hPhi hPhi_cont
  have hu₀_dom : u₀ ∈ closure (AccretiveOperator.dom (gpmeFullOp w κ μ hμ φ)) := by
    rw [hdom_full]; exact subset_closure trivial
  obtain ⟨u, hu_mild, hu_uniq⟩ :=
    existsUnique_globalSampledMildSolution_of_isMAccretive hmacc hf hu₀_dom
  obtain ⟨hu_strong, hint_eq, hclass⟩ :=
    prop_continuity_global hD hcont.continuousOn hf hu_mild.isGlobalMildSolution
  have hinit : u 0 = u₀ := (hu_mild zero_lt_one).initial
  exact ⟨u, hu_strong, hu_mild, fun t ht ↦ by simpa [hinit] using hint_eq t ht, hu_uniq, hclass⟩

/-! #### Concluding Remark (`lines 1795–1803`) -/

/-- On a finite graph, the relative degree $\mathrm{Deg}(x)$ is bounded above (`line 1796`). -/
theorem bddAbove_relNodeDegree_finite [Finite X] (w : X → X → ℝ) (κ μ : X → ℝ) :
    BddAbove (Set.range (relNodeDegree w κ μ)) :=
  (Set.finite_range _).bddAbove

/-- On a finite graph, any continuous $\phi : \mathbb{R} \to \mathbb{R}$ induces a continuous
Nemytskii operator $\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$ (`line 1796`). -/
theorem continuous_nemytskiiLp_of_finite [Finite X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (nemytskiiLp hμ φ fun u ↦ memWeightedLp_of_fintype μ 1 (nemytskii φ u)) := by
  let : Fintype X := Fintype.ofFinite X
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hf : Continuous (fun f : X → ℝ ↦ ∑ x : X, |φ (f x) - φ (u x)| * μ x) := by fun_prop
  have hg : Continuous (fun v : WeightedLp μ hμ 1 ↦ ∑ x : X, |φ (v x) - φ (u x)| * μ x) :=
    hf.comp (continuous_pi WeightedLp.continuous_apply)
  have hlim := (hg.continuousAt (x := u)).tendsto
  simp only [sub_self, abs_zero, zero_mul, Finset.sum_const_zero] at hlim
  refine hlim.congr fun v ↦ ?_
  rw [WeightedLp.norm_one_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [WeightedLp.sub_apply, coe_nemytskiiLp, coe_nemytskiiLp]

/-- Concluding Remark (`line 1796`): on any finite graph, if $f \in C([0, T]; \ell^1(X, \mu))$
($0 < T$), then Cauchy-GPME admits a unique classical (and mild/strong) solution on $[0, T]$. -/
theorem finite_gpme_existsUnique_classicalOn [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {f : ℝ → WeightedLp μ hμ 1} {T : ℝ} (hT : 0 < T) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (u₀ : WeightedLp μ hμ 1) :
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsClassicalSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      IsStrongSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      IsSampledMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsMildSolutionOn (gpmeFullOp w κ μ hμ φ) f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
  have hPhi := fun u : WeightedLp μ hμ 1 ↦ memWeightedLp_of_fintype μ 1 (nemytskii φ u)
  obtain ⟨u, hu_s, hu_m, _, hu_uniq, hu_c⟩ := cor_application_on hw hκ hμ hφ
    (bddAbove_relNodeDegree_finite w κ μ) hPhi (continuous_nemytskiiLp_of_finite hμ hφ.continuous)
    hT hf_cont.integrableOn_Icc u₀
  exact ⟨u, hu_c (hf_cont.mono Set.Ioo_subset_Icc_self), hu_s, hu_m, hu_uniq⟩

/-- Concluding Remark (`line 1796`): on any finite graph, if
$f \in C([0, \infty); \ell^1(X, \mu))$, then Cauchy-GPME admits a unique global classical
(and strong/mild) solution on $[0, \infty)$. -/
theorem finite_gpme_existsUnique_globalClassical [Finite X] {w : X → X → ℝ} (hw : IsGraphWeight w)
    {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ)
    {f : ℝ → WeightedLp μ hμ 1} (hf_cont : ContinuousOn f (Set.Ici 0))
    (u₀ : WeightedLp μ hμ 1) :
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      IsGlobalStrongSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsGlobalMildSolution (gpmeFullOp w κ μ hμ φ) f u₀ v → Set.EqOn v u (Set.Ici 0)) := by
  have hPhi := fun u : WeightedLp μ hμ 1 ↦ memWeightedLp_of_fintype μ 1 (nemytskii φ u)
  have hf_int : ∀ a > 0, IntegrableOn f (Set.Icc 0 a) := fun a _ ↦
    (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  obtain ⟨u, hu_s, hu_m, _, hu_uniq, hu_c⟩ := cor_application_global hw hκ hμ hφ
    (bddAbove_relNodeDegree_finite w κ μ) hPhi (continuous_nemytskiiLp_of_finite hμ hφ.continuous)
    hf_int u₀
  exact ⟨u, hu_c (hf_cont.mono Set.Ioi_subset_Ici_self), hu_s, hu_m, hu_uniq⟩

private lemma memWeightedLp_nemytskii_of_bound {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ}
    {L : ℝ≥0} {u : WeightedLp μ hμ 1} (hbd : ∀ x, |φ (u x)| ≤ (L : ℝ) * |u x|) :
    MemWeightedLp μ 1 (nemytskii φ u) := by
  rw [memWeightedLp_one_iff hμ]
  refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (abs_nonneg _) (hμ x).le) (fun x ↦ ?_)
    (u.summable_abs_mul.mul_left (L : ℝ))
  calc |nemytskii φ u x| * μ x = |φ (u x)| * μ x := rfl
    _ ≤ ((L : ℝ) * |u x|) * μ x := mul_le_mul_of_nonneg_right (hbd x) (hμ x).le
    _ = (L : ℝ) * (|u x| * μ x) := by ring

private lemma norm_sub_nemytskiiLp_le_of_bound {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ}
    {hPhi : ∀ u : WeightedLp μ hμ 1, MemWeightedLp μ 1 (nemytskii φ u)}
    {L : ℝ≥0} {u v : WeightedLp μ hμ 1} (hbd : ∀ x, |φ (u x) - φ (v x)| ≤ (L : ℝ) * |u x - v x|) :
    ‖nemytskiiLp hμ φ hPhi u - nemytskiiLp hμ φ hPhi v‖ ≤ (L : ℝ) * ‖u - v‖ := by
  rw [(nemytskiiLp hμ φ hPhi u - nemytskiiLp hμ φ hPhi v).norm_one_eq_tsum,
    (u - v).norm_one_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x ↦ ?_)
    (nemytskiiLp hμ φ hPhi u - nemytskiiLp hμ φ hPhi v).summable_abs_mul
    ((u - v).summable_abs_mul.mul_left (L : ℝ))
  rw [WeightedLp.sub_apply, WeightedLp.sub_apply, coe_nemytskiiLp, coe_nemytskiiLp]
  calc |φ (u x) - φ (v x)| * μ x ≤ ((L : ℝ) * |u x - v x|) * μ x :=
        mul_le_mul_of_nonneg_right (hbd x) (hμ x).le
    _ = (L : ℝ) * (|u x - v x| * μ x) := by ring

/-- Concluding Remark (`lines 1798–1799`): if $\phi$ is globally `L`-Lipschitz with $\phi(0) = 0$,
then $\Phi$ maps $\ell^1(X, \mu)$ into $\ell^1(X, \mu)$. -/
theorem memWeightedLp_nemytskii_of_lipschitzWith {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (hφ0 : φ 0 = 0)
    (u : WeightedLp μ hμ 1) :
    MemWeightedLp μ 1 (nemytskii φ u) :=
  memWeightedLp_nemytskii_of_bound hμ fun x ↦ by
    simpa [Real.dist_eq, hφ0] using hφ.dist_le_mul (u x) 0

/-- Concluding Remark (`lines 1798–1799`): global `L`-Lipschitz continuity of $\phi$ (with
$\phi(0) = 0$) makes $\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$ `L`-Lipschitz continuous. -/
theorem lipschitzWith_nemytskiiLp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hφ0 : φ 0 = 0) :
    LipschitzWith L (nemytskiiLp hμ φ (memWeightedLp_nemytskii_of_lipschitzWith hμ hφ hφ0)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    simpa only [dist_eq_norm] using norm_sub_nemytskiiLp_le_of_bound hμ fun x ↦ by
      simpa [Real.dist_eq] using hφ.dist_le_mul (u x) (v x)

/-- Continuity corollary of `lipschitzWith_nemytskiiLp`. -/
theorem continuous_nemytskiiLp_of_lipschitzWith {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (hφ0 : φ 0 = 0) :
    Continuous (nemytskiiLp hμ φ (memWeightedLp_nemytskii_of_lipschitzWith hμ hφ hφ0)) :=
  (lipschitzWith_nemytskiiLp hμ hφ hφ0).continuous

/-- Concluding Remark (`lines 1800–1803`): under `(H2)` ($\mu(x) \ge c > 0$), $\phi(0) = 0$,
and local Lipschitz continuity of $\phi$ on every $[-R, R]$, $\Phi$ automatically preserves
$\ell^1(X, \mu)$. -/
theorem memWeightedLp_nemytskii_of_lowerBound_localLipschitz {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_loc : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, LipschitzOnWith L φ (Set.Icc (-R) R))
    (u : WeightedLp μ hμ 1) :
    MemWeightedLp μ 1 (nemytskii φ u) := by
  let R : ℝ := ‖u‖ / c
  have hR : 0 ≤ R := div_nonneg (norm_nonneg u) hc.le
  obtain ⟨L, hL⟩ := hφ_loc R hR
  exact memWeightedLp_nemytskii_of_bound hμ fun x ↦ by
    simpa [Real.dist_eq, hφ0] using hL.dist_le_mul (u x)
      (abs_le.mp (WeightedLp.abs_apply_le_div_of_lowerBound hc hμ_ge u x)) 0 ⟨by linarith, hR⟩

/-- Concluding Remark (`lines 1800–1803`): under `(H2)` ($\mu(x) \ge c > 0$), $\phi(0) = 0$,
and local Lipschitz continuity of $\phi$ on every $[-R, R]$,
$\Phi : \ell^1(X, \mu) \to \ell^1(X, \mu)$ is continuous. -/
theorem continuous_nemytskiiLp_of_lowerBound_localLipschitz {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_loc : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, LipschitzOnWith L φ (Set.Icc (-R) R)) :
    Continuous (nemytskiiLp hμ φ
      (memWeightedLp_nemytskii_of_lowerBound_localLipschitz hμ hc hμ_ge hφ0 hφ_loc)) := by
  let Φ := nemytskiiLp hμ φ
    (memWeightedLp_nemytskii_of_lowerBound_localLipschitz hμ hc hμ_ge hφ0 hφ_loc)
  rw [continuous_iff_continuousAt]
  intro u
  let R : ℝ := (‖u‖ + 1) / c
  obtain ⟨L, hL⟩ := hφ_loc R (div_nonneg (by positivity) hc.le)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / ((L : ℝ) + 1)), by positivity, fun {v} hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
  have hv_le : ‖v‖ ≤ ‖u‖ + 1 :=
    (congrArg norm (show v = u + (v - u) by abel) ▸ norm_add_le u (v - u)).trans (by linarith)
  have hnorm_le : ‖Φ v - Φ u‖ ≤ (L : ℝ) * ‖v - u‖ :=
    norm_sub_nemytskiiLp_le_of_bound hμ fun x ↦ by
      simpa [Real.dist_eq] using hL.dist_le_mul (v x)
        (abs_le.mp ((WeightedLp.abs_apply_le_div_of_lowerBound hc hμ_ge v x).trans
          (div_le_div_of_nonneg_right hv_le hc.le))) (u x)
        (abs_le.mp ((WeightedLp.abs_apply_le_div_of_lowerBound hc hμ_ge u x).trans
          (div_le_div_of_nonneg_right (by linarith) hc.le)))
  have h2 : ‖v - u‖ < ε / ((L : ℝ) + 1) := hv.trans_le (min_le_right _ _)
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (L : ℝ) from L.coe_nonneg) with hL0 | hLpos
  · have hLz : L = 0 := NNReal.coe_eq_zero.mp hL0.symm
    subst hLz
    simpa using hnorm_le.trans_lt (by simpa using hε)
  · calc ‖Φ v - Φ u‖ ≤ (L : ℝ) * ‖v - u‖ := hnorm_le
      _ < (L : ℝ) * (ε / ((L : ℝ) + 1)) := mul_lt_mul_of_pos_left h2 hLpos
      _ = ε * ((L : ℝ) / ((L : ℝ) + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith)) hε.le
      _ = ε := mul_one ε

/-- Concluding Remark (`line 1800`): for $m \ge 1$, the porous medium nonlinearity
$\phi_m(s) = s |s|^{m - 1}$ is Lipschitz on every compact symmetric interval $[-R, R]$. -/
theorem lipschitzOnWith_pmeFiltration {m : ℝ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (pmeFiltration m) (Set.Icc (-R) R) := by
  let L : ℝ≥0 := ⟨m * R ^ (m - 1), by positivity⟩
  have hm_pos : 0 < m := by linarith
  have hnonneg_lip : LipschitzOnWith L (pmeFiltration m) (Set.Icc 0 R) := by
    refine (convex_Icc 0 R).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun s ↦ m * s ^ (m - 1)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · exact ((Real.hasDerivAt_rpow_const (Or.inr hm)).hasDerivWithinAt).congr
        (fun x hx ↦ pmeFiltration_of_nonneg hm_pos hx.1) (pmeFiltration_of_nonneg hm_pos hs.1)
    · have h1 : 0 ≤ m * s ^ (m - 1) := by positivity [hs.1]
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 (by linarith)) hm_pos.le
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  simp only [Real.dist_eq]
  have hIcc_pos : ∀ a b : ℝ, a ∈ Set.Icc 0 R → b ∈ Set.Icc 0 R →
      |pmeFiltration m a - pmeFiltration m b| ≤ (L : ℝ) * |a - b| := fun a b ha hb ↦ by
    simpa [Real.dist_eq] using hnonneg_lip.dist_le_mul a ha b hb
  have hcross : ∀ {a b : ℝ}, a ∈ Set.Icc 0 R → -b ∈ Set.Icc 0 R → b ≤ 0 →
      |pmeFiltration m a - pmeFiltration m b| ≤ (L : ℝ) * |a - b| := fun {a b} ha hb _ ↦ by
    have hpa := hIcc_pos a 0 ha ⟨le_rfl, hR⟩
    have hpb := hIcc_pos 0 (-b) ⟨le_rfl, hR⟩ hb
    rw [pmeFiltration_zero, sub_zero, sub_zero, abs_of_nonneg ha.1,
      abs_of_nonneg ((isFiltrationMap_pmeFiltration hm_pos).apply_nonneg_iff.mpr ha.1)] at hpa
    rw [pmeFiltration_zero, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hb.1] at hpb
    calc |pmeFiltration m a - pmeFiltration m b|
        = |pmeFiltration m a + pmeFiltration m (-b)| := by rw [pmeFiltration_neg]; ring_nf
      _ ≤ |pmeFiltration m a| + |pmeFiltration m (-b)| := abs_add_le _ _
      _ ≤ (L : ℝ) * a + (L : ℝ) * (-b) := by
          rw [abs_of_nonneg ((isFiltrationMap_pmeFiltration hm_pos).apply_nonneg_iff.mpr ha.1)]
          exact add_le_add hpa hpb
      _ = (L : ℝ) * |a - b| := by rw [abs_of_nonneg (by linarith [ha.1, hb.1])]; ring
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · exact hIcc_pos x y ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩
  · exact hcross ⟨hx0, hx.2⟩ ⟨neg_nonneg.mpr hy0, by linarith [hy.1]⟩ hy0
  · rw [abs_sub_comm (pmeFiltration m x), abs_sub_comm x y]
    exact hcross ⟨hy0, hy.2⟩ ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩ hx0
  · have h := hIcc_pos (-x) (-y) ⟨neg_nonneg.mpr hx0, by linarith [hx.1]⟩
      ⟨neg_nonneg.mpr hy0, by linarith [hy.1]⟩
    rw [pmeFiltration_neg, pmeFiltration_neg] at h
    rwa [show |-pmeFiltration m x - -pmeFiltration m y| = |pmeFiltration m x - pmeFiltration m y|
        by rw [← abs_neg]; congr 1; ring,
      show |-x - -y| = |x - y| by rw [← abs_neg]; congr 1; ring] at h

/-- Concluding Remark (`lines 1800–1803`): for the porous medium equation $\phi(s) = s |s|^{m - 1}$
with $m \ge 1$ on any graph satisfying $\sup_X \mathrm{Deg}(x) < \infty$ and
$\inf_X \mu(x) \ge c > 0$, every $u_0 \in \ell^1(X, \mu)$ and
$f \in C([0, \infty); \ell^1(X, \mu))$ yields a unique global classical (and strong/mild)
solution of the full GPME Cauchy problem on $[0, \infty)$. -/
theorem pme_lowerBound_bddRelDeg_existsUnique_globalClassical {w : X → X → ℝ}
    (hw : IsGraphWeight w) {κ μ : X → ℝ} (hκ : ∀ x, 0 ≤ κ x) (hμ : ∀ x, 0 < μ x)
    {c : ℝ} (hc : 0 < c) (hμ_ge : ∀ x, c ≤ μ x)
    (hbdd : BddAbove (Set.range (relNodeDegree w κ μ))) {m : ℝ} (hm : 1 ≤ m)
    {f : ℝ → WeightedLp μ hμ 1} (hf_cont : ContinuousOn f (Set.Ici 0))
    (u₀ : WeightedLp μ hμ 1) :
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalClassicalSolution (gpmeFullOp w κ μ hμ (pmeFiltration m)) f u₀ u ∧
      IsGlobalStrongSolution (gpmeFullOp w κ μ hμ (pmeFiltration m)) f u₀ u ∧
      IsGlobalSampledMildSolution (gpmeFullOp w κ μ hμ (pmeFiltration m)) f u₀ u ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsGlobalMildSolution (gpmeFullOp w κ μ hμ (pmeFiltration m)) f u₀ v →
        Set.EqOn v u (Set.Ici 0)) := by
  have hφ := isFiltrationMap_pmeFiltration (by linarith : 0 < m)
  have hloc (R : ℝ) (hR : 0 ≤ R) := lipschitzOnWith_pmeFiltration hm hR
  obtain ⟨u, hu_s, hu_m, _, hu_uniq, hu_c⟩ := cor_application_global hw hκ hμ hφ hbdd
    (memWeightedLp_nemytskii_of_lowerBound_localLipschitz hμ hc hμ_ge hφ.map_zero hloc)
    (continuous_nemytskiiLp_of_lowerBound_localLipschitz hμ hc hμ_ge hφ.map_zero hloc)
    (fun a _ ↦ (hf_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc) u₀
  exact ⟨u, hu_c (hf_cont.mono Set.Ioi_subset_Ici_self), hu_s, hu_m, hu_uniq⟩

end RegularityAndApplications

/-! ### Non-Vacuity, Non-Tautology, and Sharpness Witnesses -/

section Witnesses

private lemma bddAbove_relNodeDegree_rayUnit :
    BddAbove (Set.range (relNodeDegree rayUnitWeight (fun _ : ℕ ↦ 0) (fun _ : ℕ ↦ 1))) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨m, rfl⟩
  simp only [relNodeDegree_def, nodeDegree_def, add_zero, div_one, weightedDegree_def]
  rw [tsum_eq_sum (s := {m - 1, m + 1})]
  · calc ∑ n ∈ ({m - 1, m + 1} : Finset ℕ), rayUnitWeight m n
        ≤ ∑ _n ∈ ({m - 1, m + 1} : Finset ℕ), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ by rw [rayUnitWeight_def]; split_ifs <;> norm_num
      _ = (({m - 1, m + 1} : Finset ℕ).card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast Finset.card_le_two
  · intro n hn
    have hnot : ¬ (m + 1 = n ∨ n + 1 = m) := by rintro (h | h) <;> apply hn <;> simp <;> omega
    rw [rayUnitWeight_def]; simp [hnot]

/-- Positive existence, uniqueness, and nonnegativity witness on an infinite graph: on the
nearest-neighbor ray graph $\mathbb{N}$ with unit measure $\mu \equiv 1$, zero killing
$\kappa \equiv 0$, and porous medium nonlinearity $\phi_2(s) = s |s|$, starting from the point
mass $u_0 = \delta_0$ with zero forcing $f \equiv 0$, there exists a unique global classical (and
mild) solution $u$ on $[0, \infty)$, and $u(t, n) \ge 0$ for all $t \ge 0$ and $n \in \mathbb{N}$.
-/
theorem natRay_pme_globalClassical_witness :
    let μ : ℕ → ℝ := fun _ ↦ 1
    let hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
    let u₀ : WeightedLp μ hμ 1 := WeightedLp.single μ hμ 1 0 1
    ∃ u : ℝ → WeightedLp μ hμ 1,
      IsGlobalClassicalSolution
        (gpmeFullOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2)) (fun _ ↦ 0) u₀ u ∧
      u 0 = u₀ ∧
      (∀ t ≥ 0, ∀ n : ℕ, 0 ≤ u t n) ∧
      (∀ v : ℝ → WeightedLp μ hμ 1,
        IsGlobalMildSolution
          (gpmeFullOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2)) (fun _ ↦ 0) u₀ v →
        Set.EqOn v u (Set.Ici 0)) := by
  let μ : ℕ → ℝ := fun _ ↦ 1
  have hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
  let u₀ : WeightedLp μ hμ 1 := WeightedLp.single μ hμ 1 0 1
  have hφ := isFiltrationMap_pmeFiltration (m := 2) (by norm_num)
  have hf_int : ∀ a > 0, IntegrableOn (fun _ : ℝ ↦ (0 : WeightedLp μ hμ 1)) (Set.Icc 0 a) :=
    fun _ _ ↦ continuousOn_const.integrableOn_Icc
  obtain ⟨u, hu_c, _, _, hu_uniq⟩ :=
    pme_lowerBound_bddRelDeg_existsUnique_globalClassical isGraphWeight_rayUnitWeight
      (fun _ ↦ le_rfl) hμ zero_lt_one (fun _ ↦ le_rfl) bddAbove_relNodeDegree_rayUnit
      (by norm_num : (1 : ℝ) ≤ 2) continuousOn_const u₀
  have hu₀_nn : u₀ ∈ WeightedLp.nonnegCone μ hμ 1 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [u₀]
    · simp [u₀, WeightedLp.single_apply_of_ne _ hn]
  obtain ⟨u_pos, hu_pos_om, _, hu_pos_nn, _⟩ :=
    thm_main2_nonneg_global isGraphWeight_rayUnitWeight (fun _ ↦ le_rfl) hμ hφ hf_int u₀ hu₀_nn
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ n ↦ by simp)
  have heq_pos := hu_uniq u_pos
    (isGlobalMildSolution_gpmeFullOp_of_mainOmega isGraphWeight_rayUnitWeight
      hu_pos_om.isGlobalMildSolution)
  refine ⟨u, hu_c, hu_c.2.2.1, fun t ht n ↦ ?_, hu_uniq⟩
  rw [← heq_pos ht]
  exact hu_pos_nn t ht n

/-- Non-tautology witness: on $\mathbb{N}$ with unit measure and $\phi_2(s) = s |s|$, the
constant trajectory $v(t) \equiv u_0 = \delta_0$ is NOT a mild solution on $[0, 1]$ with zero
forcing, because $(\Delta \Phi \delta_0)(1) = -1 \neq 0$. -/
theorem natRay_not_mildSolution_single_witness :
    let μ : ℕ → ℝ := fun _ ↦ 1
    let hμ : ∀ n, 0 < μ n := fun _ ↦ zero_lt_one
    let u₀ : WeightedLp μ hμ 1 := WeightedLp.single μ hμ 1 0 1
    ¬ IsMildSolutionOn (gpmeFullOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2))
      (fun _ ↦ 0) 1 u₀ (fun _ ↦ u₀) := by
  intro μ hμ u₀ hv
  have hφ := isFiltrationMap_pmeFiltration (m := 2) (by norm_num)
  have hloc (R : ℝ) (hR : 0 ≤ R) := lipschitzOnWith_pmeFiltration (m := 2) (by norm_num) hR
  obtain ⟨hdom_univ, _, hcont⟩ := cor_application_dom_and_continuous isGraphWeight_rayUnitWeight
    (fun _ ↦ le_rfl) hμ bddAbove_relNodeDegree_rayUnit
    (memWeightedLp_nemytskii_of_lowerBound_localLipschitz hμ zero_lt_one (fun _ ↦ le_rfl)
      hφ.map_zero hloc)
    (continuous_nemytskiiLp_of_lowerBound_localLipschitz hμ zero_lt_one (fun _ ↦ le_rfl)
      hφ.map_zero hloc)
  have hD : IsClosed {u : WeightedLp μ hμ 1 | InGpmeDomain rayUnitWeight (fun _ ↦ 0) μ hμ
      (pmeFiltration 2) u} := by rw [hdom_univ]; exact isClosed_univ
  have hclass := (prop_continuity_on hD hcont.continuousOn zero_lt_one
    continuousOn_const.integrableOn_Icc hv).2.2 continuousOn_const
  have hmem := hclass.mem_of_mem_Ioo (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [deriv_const, sub_zero, mem_gpmeFullOp_iff] at hmem
  have hev : (0 : WeightedLp μ hμ 1) 1 =
      gpmeOp rayUnitWeight (fun _ ↦ 0) μ hμ (pmeFiltration 2) u₀ 1 :=
    congrArg (fun f : WeightedLp μ hμ 1 ↦ f 1) hmem.2
  rw [WeightedLp.zero_apply, gpmeOp_apply_of_mem hmem.1, weightedSchrodinger_def,
    formalSchrodinger_def, formalLaplacian_def, show μ 1 = 1 by rfl, zero_mul, add_zero, div_one,
    tsum_eq_sum (s := {0, 2})] at hev
  · have hu1 : u₀ 1 = 0 := by simp [u₀, WeightedLp.single_apply_of_ne _ (by norm_num : (1 : ℕ) ≠ 0)]
    have hu0 : u₀ 0 = 1 := by simp [u₀]
    have hu2 : u₀ 2 = 0 := by simp [u₀, WeightedLp.single_apply_of_ne _ (by norm_num : (2 : ℕ) ≠ 0)]
    have hw10 : rayUnitWeight 1 0 = 1 := by rw [rayUnitWeight_def]; simp
    have hw12 : rayUnitWeight 1 2 = 1 := by rw [rayUnitWeight_def]; simp
    simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 2), nemytskii_apply, hu1, hu0, hu2,
      hw10, hw12, pmeFiltration_zero,
      pmeFiltration_of_nonneg (by norm_num : (0 : ℝ) < 2) zero_le_one, Real.one_rpow] at hev
    norm_num at hev
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [rayUnitWeight_def]
    split_ifs with h
    · omega
    · exact zero_mul _

/-- Sharpness witness for the Concluding Remark (`lines 1800–1803`): on $\mathbb{N}$ with
geometric node measure $\mu(n) = 4^{-n}$ (which violates `(H2)`), the locally Lipschitz porous
medium nonlinearity $\phi_2(s) = s |s|$ fails $\Phi(\ell^1(\mathbb{N}, \mu)) \subseteq
\ell^1(\mathbb{N}, \mu)$ — exemplified by $u(n) = 2^n \in \ell^1(\mathbb{N}, \mu)$ with
$\phi_2(u(n)) \mu(n) = 1 \notin \ell^1(\mathbb{N})$. -/
theorem starGeom_pme_not_continuous_nemytskii_witness :
    let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
    let hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ μ n) ∧
    (∀ R : ℝ, 0 ≤ R → ∃ L : ℝ≥0, LipschitzOnWith L (pmeFiltration 2) (Set.Icc (-R) R)) ∧
    ∃ u : WeightedLp μ hμ 1, ¬ MemWeightedLp μ 1 (nemytskii (pmeFiltration 2) u) := by
  let μ : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) ^ n
  have hμ : ∀ n, 0 < μ n := fun n ↦ by positivity
  have hnot_lb : ¬ (∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ μ n) := by
    rintro ⟨c, hc, hge⟩
    have htend : Filter.Tendsto μ Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc)).exists
    linarith [hge n]
  let uRaw : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hu_mem : MemWeightedLp μ 1 uRaw := by
    rw [memWeightedLp_one_iff hμ]
    refine summable_geometric_two.congr fun n ↦ ?_
    dsimp only [uRaw, μ]
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    norm_num
  let u : WeightedLp μ hμ 1 := WeightedLp.ofMem hμ uRaw hu_mem
  have hnot_phi : ¬ MemWeightedLp μ 1 (nemytskii (pmeFiltration 2) u) := by
    rw [memWeightedLp_one_iff hμ]
    intro hs
    have h0 := hs.tendsto_atTop_zero
    have hev : ∀ n : ℕ, |nemytskii (pmeFiltration 2) u n| * μ n = 1 := fun n ↦ by
      rw [nemytskii_apply, WeightedLp.coe_ofMem]
      dsimp only [uRaw, μ]
      have hsq : ((2 : ℝ) ^ n) ^ (2 : ℝ) = (4 : ℝ) ^ n := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm,
          pow_mul]
        norm_num
      rw [pmeFiltration_of_nonneg (by norm_num) (by positivity), hsq, abs_of_nonneg (by positivity),
        ← mul_pow]
      norm_num
    simp_rw [hev] at h0
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)
  exact ⟨hnot_lb, fun _ hR ↦ lipschitzOnWith_pmeFiltration (by norm_num) hR, u, hnot_phi⟩

end Witnesses

end Papers.arxiv_2112_01733.GPME
