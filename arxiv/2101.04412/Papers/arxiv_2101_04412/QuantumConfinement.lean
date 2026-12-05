module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.DirectIntegralScheme
public import Papers.arxiv_2101_04412.FiberWeylBridge

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Quantum Confinement on the $\alpha$-Grushin Plane $M_\alpha$

This module formalizes Section 4 (*Quantum confinement on $M_\alpha$*) of Eugenio Pozzoli,
*Quantum confinement in $\alpha$-Grushin planes* (`arXiv:2101.04412v1`), proved under standard
Lean axioms.

Combining the constant-fiber direct integral characterization of essential self-adjointness
(Theorem 2 in `DirectIntegralScheme`) with the Weyl limit-point/limit-circle bridge
(`FiberWeylBridge`) and the explicit weighted $L^2$ endpoint classification
(`EndpointClassification`), we establish:

## Main results

* Five-regime fiber essential self-adjointness classification for $A_\alpha(\xi)$:
  `isEssentiallySelfAdjoint_grushinFiberOp_of_one_le`,
  `not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one`,
  `isEssentiallySelfAdjoint_grushinFiberOp_neg_one_iff`,
  `isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one_iff`, and
  `isEssentiallySelfAdjoint_grushinFiberOp_of_le_neg_three`, together with exact descriptions of
  the exceptional frequency sets.
* **Theorem 4** (quantum confinement on $M_\alpha$):
  `Papers.«arxiv-2101.04412».theorem_4_quantumConfinement_schrodinger`,
  `Papers.«arxiv-2101.04412».theorem_4_quantumConfinement_laplaceBeltrami`,
  `Papers.«arxiv-2101.04412».theorem_4_quantumConfinement_laplaceBeltramiHalfPlane`,
  `Papers.«arxiv-2101.04412».isSelfAdjoint_grushinDirectIntegralOp_iff_mem`,
  `Papers.«arxiv-2101.04412».theorem_4_quantumConfinement`, and
  `Papers.«arxiv-2101.04412».theorem_4_quantumConfinement_manifold`:
  $A_\alpha$ (and equivalently $\Delta_\alpha$ on $M_\alpha$) is essentially self-adjoint if and
  only if $\alpha \in (-\infty, -1) \cup [1, \infty)$, with the lack of essential self-adjointness
  for $\alpha \in [-1, 1)$ caused by all $\xi \in \mathbb{R}$ when $\alpha \in (-1, 1)$ and by
  $\xi \in (-1, 1)$ when $\alpha = -1$.
* Measure-zero exception remark for $\alpha \in (-3, -1)$:
  `Papers.«arxiv-2101.04412».remark_measureZero_exception_of_mem_Ioo_neg_three_neg_one`.
* Non-vacuity and concrete parameter witnesses across all five regimes
  ($\alpha \in \{1, 0, -1, -2, -3\}$) and nontriviality of the operator domains and Hilbert spaces.
-/

public section

open Complex MeasureTheory Set
open scoped ContDiff Distributions LinearPMap

noncomputable section

namespace Papers.arxiv_2101_04412

/-! ### 1. Five-Regime Fiber Essential Self-Adjointness Classification -/

/-- Regime 1: if $\alpha \ge 1$, then the fiber operator $A_\alpha(\xi)$ is essentially
self-adjoint for every $\xi \in \mathbb{R}$. -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_of_one_le {α : ℝ} (hα : 1 ≤ α) (ξ : ℝ) :
    (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).mpr
    (isBothEndpointsLimitPoint_of_one_le hα ξ)

/-- Regime 2: if $\alpha \in (-1, 1)$, then the fiber operator $A_\alpha(\xi)$ is not essentially
self-adjoint for any $\xi \in \mathbb{R}$. -/
theorem not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one {α : ℝ}
    (hα : α ∈ Ioo (-1) 1) (ξ : ℝ) :
    ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint := by
  rw [isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint]
  exact not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one hα ξ

/-- Regime 3: at the critical parameter $\alpha = -1$, the fiber operator $A_{-1}(\xi)$ is
essentially self-adjoint if and only if $\xi \notin (-1, 1)$. -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_neg_one_iff (ξ : ℝ) :
    (grushinFiberOp (-1) ξ).IsEssentiallySelfAdjoint ↔ ξ ∉ Ioo (-1) 1 :=
  (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint (-1) ξ).trans
    (isBothEndpointsLimitPoint_neg_one_iff ξ)

/-- Regime 4: if $\alpha \in (-3, -1)$, then the fiber operator $A_\alpha(\xi)$ is essentially
self-adjoint if and only if $\xi \neq 0$. -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one_iff {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) (ξ : ℝ) :
    (grushinFiberOp α ξ).IsEssentiallySelfAdjoint ↔ ξ ≠ 0 :=
  (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).trans
    (isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one_iff hα ξ)

/-- Regime 5: if $\alpha \le -3$, then the fiber operator $A_\alpha(\xi)$ is essentially
self-adjoint for every $\xi \in \mathbb{R}$. -/
theorem isEssentiallySelfAdjoint_grushinFiberOp_of_le_neg_three {α : ℝ} (hα : α ≤ -3) (ξ : ℝ) :
    (grushinFiberOp α ξ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).mpr
    (isBothEndpointsLimitPoint_of_le_neg_three hα ξ)

/-- When $\alpha \in (-1, 1)$, the set of frequencies $\xi \in \mathbb{R}$ for which
$A_\alpha(\xi)$ fails to be essentially self-adjoint is all of $\mathbb{R}$. -/
theorem setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one {α : ℝ}
    (hα : α ∈ Ioo (-1) 1) :
    {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = univ :=
  eq_univ_of_forall (not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one hα)

/-- At $\alpha = -1$, the set of frequencies $\xi \in \mathbb{R}$ for which $A_{-1}(\xi)$ fails
to be essentially self-adjoint is the open interval $(-1, 1)$. -/
theorem setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_neg_one :
    {ξ : ℝ | ¬ (grushinFiberOp (-1) ξ).IsEssentiallySelfAdjoint} = Ioo (-1) 1 := by
  ext ξ
  change ¬ (grushinFiberOp (-1) ξ).IsEssentiallySelfAdjoint ↔ ξ ∈ Ioo (-1) 1
  rw [isEssentiallySelfAdjoint_grushinFiberOp_neg_one_iff, not_not]

/-- When $\alpha \in (-3, -1)$, the only frequency $\xi \in \mathbb{R}$ for which $A_\alpha(\xi)$
fails to be essentially self-adjoint is $\xi = 0$. -/
theorem setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) :
    {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = {0} := by
  ext ξ
  change ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint ↔ ξ ∈ ({0} : Set ℝ)
  rw [isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one_iff hα, not_not,
    mem_singleton_iff]

/-- When $\alpha \in (-3, -1)$, the exceptional frequency set $\{0\}$ where $A_\alpha(\xi)$ is not
essentially self-adjoint has Lebesgue measure zero. -/
theorem volume_setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one
    {α : ℝ} (hα : α ∈ Ioo (-3) (-1)) :
    volume {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = 0 := by
  rw [setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one hα,
    measure_singleton]

/-- Almost every fiber operator $A_\alpha(\xi)$ is essentially self-adjoint if and only if
$\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem ae_isEssentiallySelfAdjoint_grushinFiberOp_iff (α : ℝ) :
    (∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) ↔
      α ∈ Iio (-1) ∪ Ici 1 := by
  have heq :
      (∀ᵐ ξ ∂(volume : Measure ℝ), (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) ↔
        (∀ᵐ ξ ∂(volume : Measure ℝ), IsBothEndpointsLimitPoint α ξ) := by
    refine ⟨fun h ↦ h.mono fun ξ hξ ↦ ?_, fun h ↦ h.mono fun ξ hξ ↦ ?_⟩
    · exact (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).mp hξ
    · exact (isEssentiallySelfAdjoint_grushinFiberOp_iff_isBothEndpointsLimitPoint α ξ).mpr hξ
  exact heq.trans (ae_isBothEndpointsLimitPoint_iff α)

/-! ### 2. Theorem 4: Quantum Confinement on $M_\alpha$ -/

/-- The constant-fiber direct integral operator $B_\alpha$ is self-adjoint if and only if
$\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem isSelfAdjoint_grushinDirectIntegralOp_iff_mem (α : ℝ) :
    IsSelfAdjoint (grushinDirectIntegralOp α) ↔ α ∈ Iio (-1) ∪ Ici 1 :=
  (isSelfAdjoint_grushinDirectIntegralOp_iff α).trans
    (ae_isEssentiallySelfAdjoint_grushinFiberOp_iff α)

/-- **Theorem 4 (Schrödinger representation)**: $A_\alpha$ is essentially self-adjoint if and only
if $\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem theorem_4_quantumConfinement_schrodinger (α : ℝ) :
    (grushinSchrodingerOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iio (-1) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_grushinSchrodingerOp_iff α).trans
    (ae_isEssentiallySelfAdjoint_grushinFiberOp_iff α)

/-- **Theorem 4 (Riemannian manifold representation)**: the minimal Laplace–Beltrami operator
$\Delta_\alpha$ on $L^2(M_\alpha)$ is essentially self-adjoint if and only if
$\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem theorem_4_quantumConfinement_laplaceBeltrami (α : ℝ) :
    (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iio (-1) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_grushinLaplaceBeltramiOp_iff_ae_fiber α).trans
    (ae_isEssentiallySelfAdjoint_grushinFiberOp_iff α)

/-- **Theorem 4 (weighted half-plane representation)**: the minimal Laplace–Beltrami operator
$\Delta_\alpha$ on $L^2(\mathbb{R}^+ \times \mathbb{R}, x^{-\alpha}\,\mathrm{d}x\,\mathrm{d}y)$ is
essentially self-adjoint if and only if $\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem theorem_4_quantumConfinement_laplaceBeltramiHalfPlane (α : ℝ) :
    (grushinLaplaceBeltramiHalfPlaneOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iio (-1) ∪ Ici 1 :=
  (isEssentiallySelfAdjoint_grushinLaplaceBeltramiHalfPlaneOp_iff_ae_fiber α).trans
    (ae_isEssentiallySelfAdjoint_grushinFiberOp_iff α)

/-- **Theorem 4**: full characterization of quantum confinement on $M_\alpha$ in terms of
$A_\alpha$ and the fiber operators $A_\alpha(\xi)$.
$A_\alpha$ is essentially self-adjoint if and only if $\alpha \in (-\infty, -1) \cup [1, \infty)$;
when $\alpha \in (-1, 1)$, all Fourier modes $\xi \in \mathbb{R}$ fail essential self-adjointness;
when $\alpha = -1$, precisely the Fourier modes $\xi \in (-1, 1)$ fail essential
self-adjointness. -/
theorem theorem_4_quantumConfinement (α : ℝ) :
    ((grushinSchrodingerOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iio (-1) ∪ Ici 1) ∧
    (α ∈ Ioo (-1) 1 → ∀ ξ : ℝ, ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) ∧
    (α = -1 → {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = Ioo (-1) 1) :=
  ⟨theorem_4_quantumConfinement_schrodinger α,
   fun hα ↦ not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one hα,
   fun hα ↦ hα ▸ setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_neg_one⟩

/-- **Theorem 4 (manifold version)**: full characterization of quantum confinement on $M_\alpha$
stated directly for the minimal Laplace–Beltrami operator $\Delta_\alpha$ on $L^2(M_\alpha)$. -/
theorem theorem_4_quantumConfinement_manifold (α : ℝ) :
    ((grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint ↔ α ∈ Iio (-1) ∪ Ici 1) ∧
    (α ∈ Ioo (-1) 1 → ∀ ξ : ℝ, ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint) ∧
    (α = -1 → {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = Ioo (-1) 1) :=
  ⟨theorem_4_quantumConfinement_laplaceBeltrami α,
   fun hα ↦ not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one hα,
   fun hα ↦ hα ▸ setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_neg_one⟩

/-- Remark following Theorem 4: when $\alpha \in (-3, -1)$, the unique Fourier mode where
$A_\alpha(\xi)$ fails to be essentially self-adjoint is $\xi = 0$, whose singleton $\{0\}$ has
Lebesgue measure zero and therefore does not prevent the self-adjointness of $B_\alpha$ or the
essential self-adjointness of $A_\alpha$ and $\Delta_\alpha$. -/
theorem remark_measureZero_exception_of_mem_Ioo_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) :
    {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = {0} ∧
    volume {ξ : ℝ | ¬ (grushinFiberOp α ξ).IsEssentiallySelfAdjoint} = 0 ∧
    IsSelfAdjoint (grushinDirectIntegralOp α) ∧
    (grushinSchrodingerOp α).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp α).IsEssentiallySelfAdjoint := by
  have hmem : α ∈ Iio (-1) ∪ Ici 1 := Or.inl hα.2
  exact ⟨setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one hα,
    volume_setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one hα,
    (isSelfAdjoint_grushinDirectIntegralOp_iff_mem α).mpr hmem,
    (theorem_4_quantumConfinement_schrodinger α).mpr hmem,
    (theorem_4_quantumConfinement_laplaceBeltrami α).mpr hmem⟩

/-! ### 3. Concrete Parameter Witnesses and Domain Nontriviality -/

/-- Witness in Regime 1 ($\alpha = 1$, standard Grushin half-plane): quantum confinement holds and
every fiber operator $A_1(\xi)$ is essentially self-adjoint. -/
theorem witness_alpha_one :
    (grushinSchrodingerOp 1).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp 1).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiHalfPlaneOp 1).IsEssentiallySelfAdjoint ∧
    IsSelfAdjoint (grushinDirectIntegralOp 1) ∧
    ∀ ξ : ℝ, (grushinFiberOp 1 ξ).IsEssentiallySelfAdjoint := by
  have hmem : (1 : ℝ) ∈ Iio (-1) ∪ Ici 1 := Or.inr le_rfl
  exact ⟨(theorem_4_quantumConfinement_schrodinger 1).mpr hmem,
    (theorem_4_quantumConfinement_laplaceBeltrami 1).mpr hmem,
    (theorem_4_quantumConfinement_laplaceBeltramiHalfPlane 1).mpr hmem,
    (isSelfAdjoint_grushinDirectIntegralOp_iff_mem 1).mpr hmem,
    isEssentiallySelfAdjoint_grushinFiberOp_of_one_le le_rfl⟩

/-- Witness in Regime 2 ($\alpha = 0$, Euclidean half-plane): the Euclidean Laplacian on
$C_c^\infty(\mathbb{R}^+ \times \mathbb{R})$ is not essentially self-adjoint, and every fiber
operator $A_0(\xi)$ fails to be essentially self-adjoint. -/
theorem witness_alpha_zero :
    ¬ (grushinSchrodingerOp 0).IsEssentiallySelfAdjoint ∧
    ¬ (grushinLaplaceBeltramiOp 0).IsEssentiallySelfAdjoint ∧
    ¬ (grushinLaplaceBeltramiHalfPlaneOp 0).IsEssentiallySelfAdjoint ∧
    ¬ IsSelfAdjoint (grushinDirectIntegralOp 0) ∧
    ∀ ξ : ℝ, ¬ (grushinFiberOp 0 ξ).IsEssentiallySelfAdjoint := by
  have hnot : (0 : ℝ) ∉ Iio (-1) ∪ Ici 1 := by
    simp only [mem_union, mem_Iio, mem_Ici, not_or, not_lt, not_le]
    norm_num
  have hIoo : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  exact ⟨mt (theorem_4_quantumConfinement_schrodinger 0).mp hnot,
    mt (theorem_4_quantumConfinement_laplaceBeltrami 0).mp hnot,
    mt (theorem_4_quantumConfinement_laplaceBeltramiHalfPlane 0).mp hnot,
    mt (isSelfAdjoint_grushinDirectIntegralOp_iff_mem 0).mp hnot,
    not_isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_one_one hIoo⟩

/-- Witness in Regime 3 ($\alpha = -1$, critical boundary): quantum confinement fails on $M_{-1}$,
with failing frequencies precisely $(-1, 1)$ (illustrated by $\xi = 0$ failing and $\xi = 1$
succeeding). -/
theorem witness_alpha_neg_one :
    ¬ (grushinSchrodingerOp (-1)).IsEssentiallySelfAdjoint ∧
    ¬ (grushinLaplaceBeltramiOp (-1)).IsEssentiallySelfAdjoint ∧
    ¬ IsSelfAdjoint (grushinDirectIntegralOp (-1)) ∧
    {ξ : ℝ | ¬ (grushinFiberOp (-1) ξ).IsEssentiallySelfAdjoint} = Ioo (-1) 1 ∧
    ¬ (grushinFiberOp (-1) 0).IsEssentiallySelfAdjoint ∧
    (grushinFiberOp (-1) 1).IsEssentiallySelfAdjoint := by
  have hnot : (-1 : ℝ) ∉ Iio (-1) ∪ Ici 1 := by
    simp only [mem_union, mem_Iio, mem_Ici, not_or, not_lt, not_le]
    norm_num
  refine ⟨mt (theorem_4_quantumConfinement_schrodinger (-1)).mp hnot,
    mt (theorem_4_quantumConfinement_laplaceBeltrami (-1)).mp hnot,
    mt (isSelfAdjoint_grushinDirectIntegralOp_iff_mem (-1)).mp hnot,
    setOf_not_isEssentiallySelfAdjoint_grushinFiberOp_neg_one, ?_, ?_⟩
  · rw [isEssentiallySelfAdjoint_grushinFiberOp_neg_one_iff, not_not]
    norm_num
  · rw [isEssentiallySelfAdjoint_grushinFiberOp_neg_one_iff]
    simp

/-- Witness in Regime 4 ($\alpha = -2$): quantum confinement holds on $M_{-2}$ and $B_{-2}$ is
self-adjoint even though the zero-frequency fiber operator $A_{-2}(0)$ is not essentially
self-adjoint. -/
theorem witness_alpha_neg_two :
    (grushinSchrodingerOp (-2)).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp (-2)).IsEssentiallySelfAdjoint ∧
    IsSelfAdjoint (grushinDirectIntegralOp (-2)) ∧
    ¬ (grushinFiberOp (-2) 0).IsEssentiallySelfAdjoint ∧
    ∀ ξ : ℝ, ξ ≠ 0 → (grushinFiberOp (-2) ξ).IsEssentiallySelfAdjoint := by
  have hIoo : (-2 : ℝ) ∈ Ioo (-3) (-1) := by norm_num
  have hrem := remark_measureZero_exception_of_mem_Ioo_neg_three_neg_one hIoo
  refine ⟨hrem.2.2.2.1, hrem.2.2.2.2, hrem.2.2.1, ?_, fun ξ hξ ↦ ?_⟩
  · rw [isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one_iff hIoo]
    simp
  · exact (isEssentiallySelfAdjoint_grushinFiberOp_of_mem_Ioo_neg_three_neg_one_iff hIoo ξ).mpr hξ

/-- Witness in Regime 5 ($\alpha = -3$): quantum confinement holds and every fiber operator
$A_{-3}(\xi)$ is essentially self-adjoint. -/
theorem witness_alpha_neg_three :
    (grushinSchrodingerOp (-3)).IsEssentiallySelfAdjoint ∧
    (grushinLaplaceBeltramiOp (-3)).IsEssentiallySelfAdjoint ∧
    IsSelfAdjoint (grushinDirectIntegralOp (-3)) ∧
    ∀ ξ : ℝ, (grushinFiberOp (-3) ξ).IsEssentiallySelfAdjoint := by
  have hmem : (-3 : ℝ) ∈ Iio (-1) ∪ Ici 1 := Or.inl (by norm_num)
  exact ⟨(theorem_4_quantumConfinement_schrodinger (-3)).mpr hmem,
    (theorem_4_quantumConfinement_laplaceBeltrami (-3)).mpr hmem,
    (isSelfAdjoint_grushinDirectIntegralOp_iff_mem (-3)).mpr hmem,
    isEssentiallySelfAdjoint_grushinFiberOp_of_le_neg_three le_rfl⟩

private def posRealBumpTest : 𝓓(grushinOpenPosReal, ℂ) :=
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  { toFun := fun x ↦ (b x : ℂ)
    contDiff' := Complex.ofRealCLM.contDiff.comp b.contDiff
    hasCompactSupport' := b.hasCompactSupport.comp_left Complex.ofReal_zero
    tsupport_subset' := by
      refine (tsupport_comp_subset Complex.ofReal_zero b).trans ?_
      rw [b.tsupport_eq]
      intro x hx
      change x ∈ grushinOpenPosReal
      rw [mem_grushinOpenPosReal_iff]
      have hx' : |x - 1| ≤ 1 / 2 := by
        simpa [b, Metric.mem_closedBall, Real.dist_eq] using hx
      linarith [(abs_le.mp hx').1] }

private lemma posRealBumpTest_ne_zero : posRealBumpTest ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1 : ℝ)
  have hb : (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hval : posRealBumpTest 1 = 1 := by
    change ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 : ℂ) = 1
    rw [hb, Complex.ofReal_one]
  rw [hval] at h1
  exact one_ne_zero h1

private def planeBumpTest : 𝓓(grushinPlaneOpen, ℂ) :=
  let bx : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let by_ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  { toFun := fun p ↦ (bx p.1 : ℂ) * (by_ p.2 : ℂ)
    contDiff' :=
      (Complex.ofRealCLM.contDiff.comp (bx.contDiff.comp contDiff_fst)).mul
        (Complex.ofRealCLM.contDiff.comp (by_.contDiff.comp contDiff_snd))
    hasCompactSupport' := by
      have hx_cs : HasCompactSupport (fun x : ℝ ↦ (bx x : ℂ)) :=
        bx.hasCompactSupport.comp_left Complex.ofReal_zero
      have hy_cs : HasCompactSupport (fun y : ℝ ↦ (by_ y : ℂ)) :=
        by_.hasCompactSupport.comp_left Complex.ofReal_zero
      refine IsCompact.of_isClosed_subset (hx_cs.prod hy_cs) isClosed_closure ?_
      refine closure_minimal (fun p hp ↦ ?_) (hx_cs.isClosed.prod hy_cs.isClosed)
      have h1 : (bx p.1 : ℂ) ≠ 0 := fun h ↦ hp (by simp [h])
      have h2 : (by_ p.2 : ℂ) ≠ 0 := fun h ↦ hp (by simp [h])
      exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
    tsupport_subset' := by
      have hx_cs : HasCompactSupport (fun x : ℝ ↦ (bx x : ℂ)) :=
        bx.hasCompactSupport.comp_left Complex.ofReal_zero
      have hy_cs : HasCompactSupport (fun y : ℝ ↦ (by_ y : ℂ)) :=
        by_.hasCompactSupport.comp_left Complex.ofReal_zero
      refine (closure_minimal (fun p hp ↦ ?_) (hx_cs.isClosed.prod hy_cs.isClosed)).trans ?_
      · have h1 : (bx p.1 : ℂ) ≠ 0 := fun h ↦ hp (by simp [h])
        have h2 : (by_ p.2 : ℂ) ≠ 0 := fun h ↦ hp (by simp [h])
        exact ⟨subset_tsupport _ h1, subset_tsupport _ h2⟩
      · intro p hp
        change p ∈ grushinPlaneOpen
        rw [mem_grushinPlaneOpen_iff]
        have hx_supp : p.1 ∈ tsupport (bx : ℝ → ℝ) :=
          tsupport_comp_subset Complex.ofReal_zero bx hp.1
        rw [bx.tsupport_eq] at hx_supp
        have hx' : |p.1 - 1| ≤ 1 / 2 := by
          simpa [bx, Metric.mem_closedBall, Real.dist_eq] using hx_supp
        linarith [(abs_le.mp hx').1] }

private lemma planeBumpTest_ne_zero : planeBumpTest ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))
  have hbx : (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hby : (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) 0 = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))
  have hval : planeBumpTest (1, 0) = 1 := by
    change ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (1 : ℝ)) 1 : ℂ) *
      ((⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) 0 : ℂ) = 1
    rw [hbx, hby, Complex.ofReal_one, one_mul]
  rw [hval] at h1
  exact one_ne_zero h1

/-- For every $(\alpha, \xi) \in \mathbb{R}^2$, the domain of the fiber operator $A_\alpha(\xi)$
contains a nonzero test function. -/
theorem exists_ne_zero_mem_grushinFiberOp_domain (α ξ : ℝ) :
    ∃ u ∈ (grushinFiberOp α ξ).domain, u ≠ 0 := by
  refine ⟨TestFunction.ambientToLp 2 (volume.restrict (Ioi (0 : ℝ))) posRealBumpTest,
    ambientToLp_mem_grushinFiberOp_domain α ξ posRealBumpTest, ?_⟩
  intro h
  have h0 : TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinOpenPosReal) (F := ℂ) 2
      (volume.restrict (Ioi (0 : ℝ))) 0 = 0 := map_zero _
  exact posRealBumpTest_ne_zero (injective_ambientToLp_posHalfLine (h.trans h0.symm))

/-- For every $\alpha \in \mathbb{R}$, the domain of the weighted half-plane Laplace–Beltrami
operator $\Delta_\alpha$ contains a nonzero test function. -/
theorem exists_ne_zero_mem_grushinLaplaceBeltramiHalfPlaneOp_domain (α : ℝ) :
    ∃ u ∈ (grushinLaplaceBeltramiHalfPlaneOp α).domain, u ≠ 0 := by
  refine ⟨grushinTestToLp α planeBumpTest,
    grushinTestToLp_mem_laplaceHalfPlaneDomain α planeBumpTest, ?_⟩
  intro h
  exact planeBumpTest_ne_zero
    (injective_grushinTestToLp α (h.trans (grushinTestToLp α).map_zero.symm))

/-- For every $\alpha \in \mathbb{R}$, the domain of the manifold Laplace–Beltrami operator
$\Delta_\alpha$ on $L^2(M_\alpha)$ contains a nonzero test function. -/
theorem exists_ne_zero_mem_grushinLaplaceBeltramiOp_domain (α : ℝ) :
    ∃ u ∈ (grushinLaplaceBeltramiOp α).domain, u ≠ 0 := by
  obtain ⟨v, hv_dom, hv_ne⟩ := exists_ne_zero_mem_grushinLaplaceBeltramiHalfPlaneOp_domain α
  refine ⟨(grushinManifoldToHalfPlaneL2 α).symm v, ?_, ?_⟩
  · rw [grushinLaplaceBeltramiOp_def]
    exact LinearPMap.map_mem_unitaryConj_domain (grushinManifoldToHalfPlaneL2 α).symm
      (grushinLaplaceBeltramiHalfPlaneOp α) ⟨v, hv_dom⟩
  · intro h
    exact hv_ne ((grushinManifoldToHalfPlaneL2 α).symm.injective (h.trans (map_zero _).symm))

/-- For every $\alpha \in \mathbb{R}$, the domain of the unitarily equivalent operator $A_\alpha$
contains a nonzero test vector. -/
theorem exists_ne_zero_mem_grushinSchrodingerOp_domain (α : ℝ) :
    ∃ u ∈ (grushinSchrodingerOp α).domain, u ≠ 0 := by
  refine ⟨grushinPartialFourierEquiv
      (TestFunction.ambientToLp 2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ))
        planeBumpTest),
    grushinSchrodingerOp_domain_mem α planeBumpTest, ?_⟩
  intro h
  have hflat : TestFunction.ambientToLp 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) planeBumpTest = 0 :=
    grushinPartialFourierEquiv.injective (h.trans (map_zero _).symm)
  have h0 : TestFunction.ambientToLp (n := (⊤ : ℕ∞)) (Ω := grushinPlaneOpen) (F := ℂ) 2
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) 0 = 0 := map_zero _
  exact planeBumpTest_ne_zero (injective_ambientToLp_grushinFlat (hflat.trans h0.symm))

/-- Joint non-vacuity of the Grushin operator framework for every $\alpha \in \mathbb{R}$: both
$L^2(M_\alpha)$ and $L^2(\mathbb{R}; L^2(\mathbb{R}^+))$ are nontrivial Hilbert spaces in which
the domains of $\Delta_\alpha$ and $A_\alpha$ are dense and contain nonzero test vectors. -/
theorem nonvacuity_grushinOperators (α : ℝ) :
    Nonempty (Nontrivial (GrushinManifoldL2 α)) ∧
    Nonempty (Nontrivial GrushinDirectIntL2) ∧
    Dense ((grushinLaplaceBeltramiOp α).domain : Set (GrushinManifoldL2 α)) ∧
    Dense ((grushinSchrodingerOp α).domain : Set GrushinDirectIntL2) ∧
    (∃ u ∈ (grushinLaplaceBeltramiOp α).domain, u ≠ 0) ∧
    (∃ u ∈ (grushinSchrodingerOp α).domain, u ≠ 0) := by
  obtain ⟨uM, huM_dom, huM_ne⟩ := exists_ne_zero_mem_grushinLaplaceBeltramiOp_domain α
  obtain ⟨uS, huS_dom, huS_ne⟩ := exists_ne_zero_mem_grushinSchrodingerOp_domain α
  exact ⟨⟨⟨uM, 0, huM_ne⟩⟩, ⟨⟨uS, 0, huS_ne⟩⟩,
    dense_grushinLaplaceBeltramiOp_domain α,
    dense_grushinSchrodingerOp_domain α,
    ⟨uM, huM_dom, huM_ne⟩,
    ⟨uS, huS_dom, huS_ne⟩⟩

end Papers.arxiv_2101_04412
