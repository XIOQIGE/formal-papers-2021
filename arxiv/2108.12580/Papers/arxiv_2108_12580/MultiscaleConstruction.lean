module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric T. Chung, Yalchin Efendiev, Wing Tat
   Leung, Wenyuan Li, "Contrast-independent partially explicit time discretizations for
   nonlinear multiscale problems", arXiv:2108.12580v1, https://arxiv.org/abs/2108.12580. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2108_12580.SplittingStability

/-!
# CEM Multiscale Space Constructions, Newton Systems, and Non-Vacuity (`arXiv:2108.12580v1`)

This module formalizes Section 6.1 (Construction of `V_{H,1}` via Constrained Energy Minimization
and construction of `V_{H,2}` in the `s`-orthogonal kernel `Ṽ`), Section 6.2 & Section 6.3
(Newton and Picard-Newton finite element matrix systems), a concrete intended-domain joint
non-vacuity theorem on `EuclideanSpace ℝ (Fin 2)`, and a concrete counterexample to the printed
Section 3 Backward Euler intermediate inequality (`paper5.tex`, line 393; see `README.md`,
`## Formalization Notes`) from:

* Eric T. Chung, Yalchin Efendiev, Wing Tat Leung, Wenyuan Li,
  *"Contrast-independent partially explicit time discretizations for nonlinear multiscale
  problems"*, `arXiv:2108.12580v1`.

## Main declarations

* `Papers.arxiv_2108_12580.IsCemAuxEigenpair`,
  `Papers.arxiv_2108_12580.IsAuxProjection`,
  `Papers.arxiv_2108_12580.cemTildeSpace`,
  `Papers.arxiv_2108_12580.ker_eq_cemTildeSpace_of_isAuxProjection`: Section 6.1.1 auxiliary
  spectral problem, `s`-orthogonal projection `Π : V → V_aux`, and kernel space
  `Ṽ = {v ∈ V : Π(v) = 0}` (`paper5.tex`, lines 740–779).
* `Papers.arxiv_2108_12580.IsCemBasisSolution`,
  `Papers.arxiv_2108_12580.cemBasisSolution_a_orthogonal_tilde`,
  `Papers.arxiv_2108_12580.cemBasisSolution_minimizes_quadraticEnergy`: Section 6.1.1 CEM
  saddle-point equations for `φ_j^{(i)} ∈ V(K_i⁺)`, `a`-orthogonality to `V(K_i⁺) ∩ Ṽ`, and
  constrained quadratic energy minimization (`paper5.tex`, lines 760–772).
* `Papers.arxiv_2108_12580.IsSecondAuxEigenpair`,
  `Papers.arxiv_2108_12580.IsSecondCemBasisSolution`,
  `Papers.arxiv_2108_12580.secondCemBasisSolution_mem_cemTildeSpace`,
  `Papers.arxiv_2108_12580.secondCemBasisSolution_span_le_cemTildeSpace`,
  `Papers.arxiv_2108_12580.secondCemBasisSolution_minimizes_quadraticEnergy`,
  `Papers.arxiv_2108_12580.cemBasisSolution_a_orthogonal_second`,
  `Papers.arxiv_2108_12580.cemSpan_disjoint_on_oversamp`: Section 6.1.2 construction of
  `V_{H,2}` (`\label{eq:spectralCEM2}`,
  lines 809–827), inclusion `V_{H,2} ⊆ Ṽ`, constrained energy minimization, and localized
  oversampling `a`-orthogonality and disjointness.
* `Papers.arxiv_2108_12580.feReconstruct`,
  `Papers.arxiv_2108_12580.feMassMatrix`,
  `Papers.arxiv_2108_12580.feStiffnessMatrix`,
  `Papers.arxiv_2108_12580.feReactionVec`,
  `Papers.arxiv_2108_12580.feReactionJac`,
  `Papers.arxiv_2108_12580.newtonResidualP`,
  `Papers.arxiv_2108_12580.newtonJacobianJP`,
  `Papers.arxiv_2108_12580.hasDerivAt_feReactionVec_coord`,
  `Papers.arxiv_2108_12580.hasDerivAt_newtonResidualP_coord`,
  `Papers.arxiv_2108_12580.newtonResidualP_eq_zero_iff_isBackwardEulerStep`,
  `Papers.arxiv_2108_12580.stateStiffnessMatrix`,
  `Papers.arxiv_2108_12580.picardNewtonResidualQ`,
  `Papers.arxiv_2108_12580.picardNewtonJacobianJQ`,
  `Papers.arxiv_2108_12580.picardNewtonResidualQ_eq_zero_iff_galerkin`: Section 6.2 and
  Section 6.3 Newton and Picard-Newton matrix formulations built on canonical
  `Matrix.gramMass` and `Matrix.galerkinStiffness` (`paper5.tex`, lines 849–873 and 1317–1335).
* `Papers.arxiv_2108_12580.exists_partiallyExplicit_nonvacuous_witness`: concrete
  intended-domain joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` inhabiting all
  hypotheses of Lemma 4.1 and Lemma 4.2 simultaneously.
* `Papers.arxiv_2108_12580.backwardEuler_line393_counterexample`: concrete counterexample on
  `EuclideanSpace ℝ (Fin 2)` refuting the printed Section 3 Backward Euler intermediate inequality
  (`paper5.tex`, line 393; see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2108_12580

open Set Matrix

open scoped InnerProductSpace

universe u v

/-! ### Section 6.1: CEM Construction of `V_{H,1}` and `V_{H,2}` -/

section CemConstruction

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Section 6.1.1 local auxiliary spectral problem** (`paper5.tex`, lines 740–742):
an eigenpair `(ψ_j^{(i)}, λ_j^{(i)}) ∈ V(K_i) × ℝ` satisfies
`a(ψ_j^{(i)}, v) = λ_j^{(i)} s_i(ψ_j^{(i)}, v)` for all `v ∈ V(K_i)`. -/
def IsCemAuxEigenpair (a s_i : V →L[ℝ] V →L[ℝ] ℝ) (V_Ki : Submodule ℝ V)
    (ψ : V) (lam : ℝ) : Prop :=
  ψ ∈ V_Ki ∧ ∀ v ∈ V_Ki, a ψ v = lam * s_i ψ v

/-- Unfolding lemma for `IsCemAuxEigenpair`. -/
theorem isCemAuxEigenpair_iff (a s_i : V →L[ℝ] V →L[ℝ] ℝ) (V_Ki : Submodule ℝ V)
    (ψ : V) (lam : ℝ) :
    IsCemAuxEigenpair a s_i V_Ki ψ lam ↔
      ψ ∈ V_Ki ∧ ∀ v ∈ V_Ki, a ψ v = lam * s_i ψ v := by
  rfl

/-- **Section 6.1.1 auxiliary `s`-orthogonal projection operator** `Π : V → V_aux`
(`paper5.tex`, lines 754–757): `P u ∈ V_aux` and `s(P u, v) = s(u, v)` for all `v ∈ V_aux`. -/
def IsAuxProjection (s : V →L[ℝ] V →L[ℝ] ℝ) (V_aux : Submodule ℝ V) (P : V →ₗ[ℝ] V) : Prop :=
  (∀ u : V, P u ∈ V_aux) ∧ ∀ u : V, ∀ v ∈ V_aux, s (P u) v = s u v

/-- Unfolding lemma for `IsAuxProjection`. -/
theorem isAuxProjection_iff (s : V →L[ℝ] V →L[ℝ] ℝ) (V_aux : Submodule ℝ V) (P : V →ₗ[ℝ] V) :
    IsAuxProjection s V_aux P ↔
      (∀ u : V, P u ∈ V_aux) ∧ ∀ u : V, ∀ v ∈ V_aux, s (P u) v = s u v := by
  rfl

/-- The **`s`-orthogonal kernel space** `Ṽ = {v ∈ V : ∀ ν ∈ V_aux, s(v, ν) = 0}`
(`paper5.tex`, Section 6.1.1, line 779). -/
def cemTildeSpace (s : V →L[ℝ] V →L[ℝ] ℝ) (V_aux : Submodule ℝ V) : Submodule ℝ V where
  carrier := {v : V | ∀ ν ∈ V_aux, s v ν = 0}
  zero_mem' := fun ν _ ↦ by simp
  add_mem' := fun {x y} hx hy ν hν ↦ by simp [hx ν hν, hy ν hν]
  smul_mem' := fun r {x} hx ν hν ↦ by simp [hx ν hν]

/-- Membership characterization for `cemTildeSpace`. -/
theorem mem_cemTildeSpace_iff (s : V →L[ℝ] V →L[ℝ] ℝ) (V_aux : Submodule ℝ V) (v : V) :
    v ∈ cemTildeSpace s V_aux ↔ ∀ ν ∈ V_aux, s v ν = 0 :=
  Iff.rfl

/-- Equivalence between `P v = 0` and membership in `cemTildeSpace s V_aux` (`paper5.tex`,
Section 6.1.1, line 779): if `P` is an `s`-orthogonal projection onto `V_aux` and `s` is
positive-definite on `V_aux`, then `{v ∈ V : P(v) = 0} = cemTildeSpace s V_aux`. -/
theorem ker_eq_cemTildeSpace_of_isAuxProjection {s : V →L[ℝ] V →L[ℝ] ℝ}
    {V_aux : Submodule ℝ V} {P : V →ₗ[ℝ] V}
    (hP : IsAuxProjection s V_aux P)
    (hs_pos : ∀ w ∈ V_aux, s w w = 0 → w = 0) (v : V) :
    P v = 0 ↔ v ∈ cemTildeSpace s V_aux := by
  rw [isAuxProjection_iff] at hP
  rw [mem_cemTildeSpace_iff]
  constructor
  · intro h0 ν hν
    rw [← hP.2 v ν hν, h0, map_zero, zero_apply]
  · intro hv
    apply hs_pos (P v) (hP.1 v)
    rw [hP.2 v (P v) (hP.1 v)]
    exact hv (P v) (hP.1 v)

/-- **Section 6.1.1 local CEM saddle-point system** (`paper5.tex`, lines 760–767):
for an auxiliary basis function `ψ_j^{(i)}`, the local CEM basis function `φ_j^{(i)} ∈ V(K_i⁺)` and
Lagrange multiplier `μ_j^{(i)} ∈ V_aux(K_i⁺)` satisfy
* `a(φ_j^{(i)}, v) + s(μ_j^{(i)}, v) = 0` for all `v ∈ V(K_i⁺)`,
* `s(φ_j^{(i)}, ν) = s(ψ_j^{(i)}, ν)` for all `ν ∈ V_aux(K_i⁺)`. -/
def IsCemBasisSolution (a s : V →L[ℝ] V →L[ℝ] ℝ) (V_oversamp V_aux : Submodule ℝ V)
    (ψ φ μ : V) : Prop :=
  φ ∈ V_oversamp ∧ μ ∈ V_aux ∧
    (∀ v ∈ V_oversamp, a φ v + s μ v = 0) ∧
    (∀ ν ∈ V_aux, s φ ν = s ψ ν)

/-- Unfolding lemma for `IsCemBasisSolution`. -/
theorem isCemBasisSolution_iff (a s : V →L[ℝ] V →L[ℝ] ℝ) (V_oversamp V_aux : Submodule ℝ V)
    (ψ φ μ : V) :
    IsCemBasisSolution a s V_oversamp V_aux ψ φ μ ↔
      φ ∈ V_oversamp ∧ μ ∈ V_aux ∧
        (∀ v ∈ V_oversamp, a φ v + s μ v = 0) ∧
        (∀ ν ∈ V_aux, s φ ν = s ψ ν) := by
  rfl

/-- Every CEM basis solution `φ` is `a`-orthogonal to `V(K_i⁺) ∩ Ṽ` (`paper5.tex`, Section 6.1,
lines 717–720 & 760–779): for all `w ∈ V(K_i⁺) ∩ Ṽ`, `a(φ, w) = 0`. -/
theorem cemBasisSolution_a_orthogonal_tilde {a s : V →L[ℝ] V →L[ℝ] ℝ}
    (hs_sym : ∀ u v : V, s u v = s v u)
    {V_oversamp V_aux : Submodule ℝ V} {ψ φ μ : V}
    (hsol : IsCemBasisSolution a s V_oversamp V_aux ψ φ μ)
    {w : V} (hw_over : w ∈ V_oversamp) (hw_tilde : w ∈ cemTildeSpace s V_aux) :
    a φ w = 0 := by
  rw [isCemBasisSolution_iff] at hsol
  rcases hsol with ⟨_, hμ, heq1, _⟩
  have h1 := heq1 w hw_over
  have h2 : s μ w = 0 := by
    rw [hs_sym μ w]
    exact (mem_cemTildeSpace_iff s V_aux w).mp hw_tilde μ hμ
  linarith

/-- **Constrained energy minimization optimality of CEM basis functions** (`paper5.tex`,
Section 6.1.1, lines 736–737 & 760–767): if `(φ, μ)` solves `IsCemBasisSolution`, then `φ`
minimizes the quadratic energy `quadraticEnergy a w = (1 / 2) * a(w, w)` over all
`w ∈ V(K_i⁺)` satisfying the constraint `∀ ν ∈ V_aux, s(w, ν) = s(ψ, ν)`. -/
theorem cemBasisSolution_minimizes_quadraticEnergy {a s : V →L[ℝ] V →L[ℝ] ℝ}
    (ha_sym : ∀ u v : V, a u v = a v u) (ha_nonneg : ∀ v : V, 0 ≤ a v v)
    (hs_sym : ∀ u v : V, s u v = s v u)
    {V_oversamp V_aux : Submodule ℝ V} {ψ φ μ : V}
    (hsol : IsCemBasisSolution a s V_oversamp V_aux ψ φ μ)
    {w : V} (hw_over : w ∈ V_oversamp) (hw_constr : ∀ ν ∈ V_aux, s w ν = s ψ ν) :
    quadraticEnergy a φ ≤ quadraticEnergy a w := by
  have hsol' := hsol
  rw [isCemBasisSolution_iff] at hsol'
  rcases hsol' with ⟨hφ_over, _, _, hφ_constr⟩
  have hdiff_over : w - φ ∈ V_oversamp := V_oversamp.sub_mem hw_over hφ_over
  have hdiff_tilde : w - φ ∈ cemTildeSpace s V_aux := by
    rw [mem_cemTildeSpace_iff]
    intro ν hν
    rw [map_sub, sub_apply, hw_constr ν hν, hφ_constr ν hν, sub_self]
  have horth : a φ (w - φ) = 0 :=
    cemBasisSolution_a_orthogonal_tilde hs_sym hsol hdiff_over hdiff_tilde
  have hdecomp : a w w = a φ φ + 2 * a φ (w - φ) + a (w - φ) (w - φ) := by
    have hw_eq : w = φ + (w - φ) := by abel
    conv_lhs => rw [hw_eq]
    simp only [map_add, add_apply, ha_sym (w - φ) φ]
    ring
  have hpos : 0 ≤ a (w - φ) (w - φ) := ha_nonneg (w - φ)
  simp only [quadraticEnergy_apply]
  linarith

/-- **Section 6.1.2 second auxiliary spectral problem** (`paper5.tex`, eq. (6.2), lines
812–816): an eigenpair
`(ξ_j^{(i)}, γ_j^{(i)}) ∈ (V(K_i) ∩ Ṽ) × ℝ` satisfies
`a(ξ_j^{(i)}, v) = γ_j^{(i)} (ξ_j^{(i)}, v)` for all `v ∈ V(K_i) ∩ Ṽ`. -/
def IsSecondAuxEigenpair (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (V_Ki V_tilde : Submodule ℝ V) (ξ : V) (γ_eig : ℝ) : Prop :=
  ξ ∈ V_Ki ∧ ξ ∈ V_tilde ∧
    ∀ v ∈ V_Ki, v ∈ V_tilde → a ξ v = γ_eig * ⟪ι ξ, ι v⟫_ℝ

/-- Unfolding lemma for `IsSecondAuxEigenpair`. -/
theorem isSecondAuxEigenpair_iff (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
    (V_Ki V_tilde : Submodule ℝ V) (ξ : V) (γ_eig : ℝ) :
    IsSecondAuxEigenpair ι a V_Ki V_tilde ξ γ_eig ↔
      ξ ∈ V_Ki ∧ ξ ∈ V_tilde ∧
        ∀ v ∈ V_Ki, v ∈ V_tilde → a ξ v = γ_eig * ⟪ι ξ, ι v⟫_ℝ := by
  rfl

/-- **Section 6.1.2 saddle-point system for `V_{H,2}` basis functions** (`paper5.tex`,
eqs. (6.3)–(6.5), lines 819–825):
for `ξ_j^{(i)} ∈ V_{aux,2}`, the basis function `ζ_j^{(i)} ∈ V(K_i⁺)` and multipliers
`μ_j^{(i),1} ∈ V_{aux,1}`, `μ_j^{(i),2} ∈ V_{aux,2}` satisfy
* `a(ζ_j^{(i)}, v) + s(μ_j^{(i),1}, v) + (μ_j^{(i),2}, v) = 0` for all `v ∈ V(K_i⁺)` (`eq:v2a`),
* `s(ζ_j^{(i)}, ν) = 0` for all `ν ∈ V_{aux,1}` (`eq:v2b`),
* `(ζ_j^{(i)}, ν) = (ξ_j^{(i)}, ν)` for all `ν ∈ V_{aux,2}` (`eq:v2c`). -/
def IsSecondCemBasisSolution (ι : V →L[ℝ] H) (a s : V →L[ℝ] V →L[ℝ] ℝ)
    (V_oversamp V_aux1 V_aux2 : Submodule ℝ V) (ξ ζ μ₁ μ₂ : V) : Prop :=
  ζ ∈ V_oversamp ∧ μ₁ ∈ V_aux1 ∧ μ₂ ∈ V_aux2 ∧
    (∀ v ∈ V_oversamp, a ζ v + s μ₁ v + ⟪ι μ₂, ι v⟫_ℝ = 0) ∧
    (∀ ν ∈ V_aux1, s ζ ν = 0) ∧
    (∀ ν ∈ V_aux2, ⟪ι ζ, ι ν⟫_ℝ = ⟪ι ξ, ι ν⟫_ℝ)

/-- Unfolding lemma for `IsSecondCemBasisSolution`. -/
theorem isSecondCemBasisSolution_iff (ι : V →L[ℝ] H) (a s : V →L[ℝ] V →L[ℝ] ℝ)
    (V_oversamp V_aux1 V_aux2 : Submodule ℝ V) (ξ ζ μ₁ μ₂ : V) :
    IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂ ↔
      ζ ∈ V_oversamp ∧ μ₁ ∈ V_aux1 ∧ μ₂ ∈ V_aux2 ∧
        (∀ v ∈ V_oversamp, a ζ v + s μ₁ v + ⟪ι μ₂, ι v⟫_ℝ = 0) ∧
        (∀ ν ∈ V_aux1, s ζ ν = 0) ∧
        (∀ ν ∈ V_aux2, ⟪ι ζ, ι ν⟫_ℝ = ⟪ι ξ, ι ν⟫_ℝ) := by
  rfl

/-- By constraint (6.4), every `V_{H,2}` basis function `ζ_j^{(i)}` belongs to
the `s`-orthogonal kernel `Ṽ = cemTildeSpace s V_{aux,1}` (`paper5.tex`, Section 6.1.2,
line 823). -/
theorem secondCemBasisSolution_mem_cemTildeSpace {ι : V →L[ℝ] H} {a s : V →L[ℝ] V →L[ℝ] ℝ}
    {V_oversamp V_aux1 V_aux2 : Submodule ℝ V} {ξ ζ μ₁ μ₂ : V}
    (hsol : IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂) :
    ζ ∈ cemTildeSpace s V_aux1 := by
  rw [isSecondCemBasisSolution_iff] at hsol
  exact hsol.2.2.2.2.1

/-- Consequently, the space `V_{H,2} = span{ζ_j^{(i)}}` (`paper5.tex`, line 827) is a subspace of
`Ṽ = cemTildeSpace s V_{aux,1}`. -/
theorem secondCemBasisSolution_span_le_cemTildeSpace {ι : V →L[ℝ] H} {a s : V →L[ℝ] V →L[ℝ] ℝ}
    {V_oversamp V_aux1 V_aux2 : Submodule ℝ V} {S₂ : Set V}
    (hS₂ : ∀ ζ ∈ S₂, ∃ ξ μ₁ μ₂,
      IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂) :
    Submodule.span ℝ S₂ ≤ cemTildeSpace s V_aux1 := by
  rw [Submodule.span_le]
  intro ζ hζ
  obtain ⟨ξ, μ₁, μ₂, hsol⟩ := hS₂ ζ hζ
  exact secondCemBasisSolution_mem_cemTildeSpace hsol

/-- **Constrained energy minimization optimality of `V_{H,2}` basis functions** (`paper5.tex`,
Section 6.1.2, eqs. (6.3)–(6.5), lines 819–827): every `ζ` solving `IsSecondCemBasisSolution`
minimizes the quadratic energy `quadraticEnergy a w = (1 / 2) * a(w, w)` over all
`w ∈ V(K_i⁺) ∩ Ṽ` satisfying `∀ ν ∈ V_{aux,2}, (w, ν) = (ξ, ν)`. -/
theorem secondCemBasisSolution_minimizes_quadraticEnergy {ι : V →L[ℝ] H}
    {a s : V →L[ℝ] V →L[ℝ] ℝ}
    (ha_sym : ∀ u v : V, a u v = a v u) (ha_nonneg : ∀ v : V, 0 ≤ a v v)
    (hs_sym : ∀ u v : V, s u v = s v u)
    {V_oversamp V_aux1 V_aux2 : Submodule ℝ V} {ξ ζ μ₁ μ₂ : V}
    (hsol : IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂)
    {w : V} (hw_over : w ∈ V_oversamp) (hw_tilde : w ∈ cemTildeSpace s V_aux1)
    (hw_constr2 : ∀ ν ∈ V_aux2, ⟪ι w, ι ν⟫_ℝ = ⟪ι ξ, ι ν⟫_ℝ) :
    quadraticEnergy a ζ ≤ quadraticEnergy a w := by
  rw [isSecondCemBasisSolution_iff] at hsol
  rcases hsol with ⟨hζ_over, hμ₁, hμ₂, heq1, hζ_tilde, hζ_constr2⟩
  have hdiff_over : w - ζ ∈ V_oversamp := V_oversamp.sub_mem hw_over hζ_over
  have hs_zero : s μ₁ (w - ζ) = 0 := by
    rw [hs_sym μ₁ (w - ζ), map_sub, sub_apply,
      (mem_cemTildeSpace_iff s V_aux1 w).mp hw_tilde μ₁ hμ₁, hζ_tilde μ₁ hμ₁, sub_self]
  have hinner_zero : ⟪ι μ₂, ι (w - ζ)⟫_ℝ = 0 := by
    rw [real_inner_comm (ι (w - ζ)) (ι μ₂), map_sub, inner_sub_left,
      hw_constr2 μ₂ hμ₂, hζ_constr2 μ₂ hμ₂, sub_self]
  have horth : a ζ (w - ζ) = 0 := by
    have h1 := heq1 (w - ζ) hdiff_over
    linarith
  have hdecomp : a w w = a ζ ζ + 2 * a ζ (w - ζ) + a (w - ζ) (w - ζ) := by
    have hw_eq : w = ζ + (w - ζ) := by abel
    conv_lhs => rw [hw_eq]
    simp only [map_add, add_apply, ha_sym (w - ζ) ζ]
    ring
  have hpos : 0 ≤ a (w - ζ) (w - ζ) := ha_nonneg (w - ζ)
  simp only [quadraticEnergy_apply]
  linarith

/-- **Localized oversampling `a`-orthogonality between `V_{H,1}` and `V_{H,2}` basis functions**
(`paper5.tex`, Section 6.1, lines 717–720, 760–767, 819–827): on a shared oversampling space
`V(K_i⁺)`, every first-type CEM basis function `φ ∈ V(K_i⁺)` (`IsCemBasisSolution`) and every
second-type basis function `ζ ∈ V(K_i⁺)` (`IsSecondCemBasisSolution`, satisfying `eq:v2b`) are
`a`-orthogonal: `a(φ, ζ) = 0`. -/
theorem cemBasisSolution_a_orthogonal_second {ι : V →L[ℝ] H} {a s : V →L[ℝ] V →L[ℝ] ℝ}
    (hs_sym : ∀ u v : V, s u v = s v u)
    {V_oversamp V_aux1 V_aux2 : Submodule ℝ V} {ψ φ μ ξ ζ μ₁ μ₂ : V}
    (hsol₁ : IsCemBasisSolution a s V_oversamp V_aux1 ψ φ μ)
    (hsol₂ : IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂) :
    a φ ζ = 0 := by
  have hζ_over : ζ ∈ V_oversamp := (isSecondCemBasisSolution_iff ..).mp hsol₂ |>.1
  have hζ_tilde : ζ ∈ cemTildeSpace s V_aux1 := secondCemBasisSolution_mem_cemTildeSpace hsol₂
  exact cemBasisSolution_a_orthogonal_tilde hs_sym hsol₁ hζ_over hζ_tilde

/-- **Localized oversampling direct-sum disjointness** (`paper5.tex`, Section 4, line 437 &
Section 6.1, lines 760–767, 819–827): on a shared oversampling space `V_oversamp`, if `a` is
coercive (`∀ v, c₀ * ‖v‖_V² ≤ a(v, v)` with `0 < c₀`), then the spans of first-type CEM basis
functions `S₁` and second-type basis functions `S₂` on `V_oversamp` intersect trivially:
`Disjoint (Submodule.span ℝ S₁) (Submodule.span ℝ S₂)`. -/
theorem cemSpan_disjoint_on_oversamp {ι : V →L[ℝ] H} {a s : V →L[ℝ] V →L[ℝ] ℝ}
    (hs_sym : ∀ u v : V, s u v = s v u)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (ha_coer : ∀ v : V, c₀ * ‖v‖ ^ 2 ≤ a v v)
    {V_oversamp V_aux1 V_aux2 : Submodule ℝ V} {S₁ S₂ : Set V}
    (hS₁ : ∀ φ ∈ S₁, ∃ ψ μ, IsCemBasisSolution a s V_oversamp V_aux1 ψ φ μ)
    (hS₂ : ∀ ζ ∈ S₂, ∃ ξ μ₁ μ₂,
      IsSecondCemBasisSolution ι a s V_oversamp V_aux1 V_aux2 ξ ζ μ₁ μ₂) :
    Disjoint (Submodule.span ℝ S₁) (Submodule.span ℝ S₂) := by
  have hS₂_over : Submodule.span ℝ S₂ ≤ V_oversamp := by
    rw [Submodule.span_le]
    intro ζ hζ
    obtain ⟨_, _, _, hsol₂⟩ := hS₂ ζ hζ
    exact (isSecondCemBasisSolution_iff ..).mp hsol₂ |>.1
  have hS₂_tilde : Submodule.span ℝ S₂ ≤ cemTildeSpace s V_aux1 :=
    secondCemBasisSolution_span_le_cemTildeSpace hS₂
  rw [Submodule.disjoint_def]
  intro v hv₁ hv₂
  have ha0 : a v v = 0 := by
    have hv₂_over : v ∈ V_oversamp := hS₂_over hv₂
    have hv₂_tilde : v ∈ cemTildeSpace s V_aux1 := hS₂_tilde hv₂
    have h_orth : ∀ w ∈ Submodule.span ℝ S₁, a w v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨ψ, μ, hsol₁⟩ := hS₁ φ hφ
        exact cemBasisSolution_a_orthogonal_tilde hs_sym hsol₁ hv₂_over hv₂_tilde
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [hx]
    exact h_orth v hv₁
  have hle : c₀ * ‖v‖ ^ 2 ≤ 0 := by linarith [ha_coer v]
  have hnorm0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₀
  have hv0 : ‖v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))
  exact norm_eq_zero.mp hv0

end CemConstruction

/-! ### Section 6.2 & Section 6.3: Newton and Picard-Newton Finite Element Matrix Systems -/

section NewtonDiscretization

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*} [Fintype I]

/-- Finite element basis expansion `u_h = ∑_i U_i φ_i` (`paper5.tex`, Section 6.2, line 855, and
Section 6.3, line 1322). -/
noncomputable def feReconstruct (φ : I → V) (U : I → ℝ) : V :=
  ∑ i : I, U i • φ i

/-- Evaluation of `feReconstruct`. -/
theorem feReconstruct_apply (φ : I → V) (U : I → ℝ) :
    feReconstruct φ U = ∑ i : I, U i • φ i := by
  rfl

/-- Every reconstructed finite element function `feReconstruct φ U` belongs to
`V_h = span{φ_i}`. -/
theorem feReconstruct_mem_span (φ : I → V) (U : I → ℝ) :
    feReconstruct φ U ∈ Submodule.span ℝ (Set.range φ) := by
  rw [feReconstruct_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Submodule.smul_mem _ (U i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Finite element **mass matrix** `M_{ij} = (φ_j, φ_i)` (`paper5.tex`, Section 6.2, line 855),
defined canonically via `Matrix.gramMass`. -/
noncomputable def feMassMatrix (ι : V →L[ℝ] H) (φ : I → V) : Matrix I I ℝ :=
  Matrix.gramMass ι.toLinearMap φ

omit [Fintype I] in
/-- Entrywise evaluation of `feMassMatrix`. -/
@[simp]
theorem feMassMatrix_apply (ι : V →L[ℝ] H) (φ : I → V) (i j : I) :
    feMassMatrix ι φ i j = ⟪ι (φ j), ι (φ i)⟫_ℝ :=
  Matrix.gramMass_apply ι.toLinearMap φ i j

/-- Finite element **stiffness matrix** `A_{ij} = a(φ_j, φ_i)` (`paper5.tex`, Section 6.2,
line 855), defined canonically via `Matrix.galerkinStiffness`. -/
def feStiffnessMatrix (a : V →L[ℝ] V →L[ℝ] ℝ) (φ : I → V) : Matrix I I ℝ :=
  Matrix.galerkinStiffness ((ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap) φ

omit [Fintype I] in
/-- Entrywise evaluation of `feStiffnessMatrix`. -/
@[simp]
theorem feStiffnessMatrix_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (φ : I → V) (i j : I) :
    feStiffnessMatrix a φ i j = a (φ j) (φ i) :=
  Matrix.galerkinStiffness_apply ((ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap) φ i j

/-- Nonlinear reaction load vector `𝒢_i(U) = (g(u_h(U)), φ_i)` (`paper5.tex`, Section 6.2,
line 865, and Section 6.3, line 1330). -/
noncomputable def feReactionVec (G : V → ℝ) (φ : I → V) (U : I → ℝ) : I → ℝ :=
  fun i ↦ varDeriv G (feReconstruct φ U) (φ i)

/-- Entrywise evaluation of `feReactionVec`. -/
@[simp]
theorem feReactionVec_apply (G : V → ℝ) (φ : I → V) (U : I → ℝ) (i : I) :
    feReactionVec G φ U i = varDeriv G (feReconstruct φ U) (φ i) := by
  rfl

/-- Nonlinear reaction Jacobian matrix `(J𝒢)_{ij}(U) = δ²G(u_h(U))(φ_j, φ_i)` (`paper5.tex`,
Section 6.2, line 871, and Section 6.3, line 1333). -/
noncomputable def feReactionJac (G : V → ℝ) (φ : I → V) (U : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ varHessian G (feReconstruct φ U) (φ j) (φ i)

/-- Entrywise evaluation of `feReactionJac`. -/
@[simp]
theorem feReactionJac_apply (G : V → ℝ) (φ : I → V) (U : I → ℝ) (i j : I) :
    feReactionJac G φ U i j = varHessian G (feReconstruct φ U) (φ j) (φ i) := by
  rfl

/-- **Section 6.2 Newton residual vector** `P(U^{n+1,m}_h) = M U^{n+1,m}_h + Δt A U^{n+1,m}_h +`
`Δt 𝒢(U^{n+1,m}_h) - M U^n_h` (`paper5.tex`, lines 859–861). -/
noncomputable def newtonResidualP (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (G : V → ℝ)
    (φ : I → V) (dt : ℝ) (U_curr U : I → ℝ) : I → ℝ :=
  feMassMatrix ι φ *ᵥ U + dt • (feStiffnessMatrix a φ *ᵥ U) +
    dt • feReactionVec G φ U - feMassMatrix ι φ *ᵥ U_curr

/-- Entrywise evaluation of `newtonResidualP`. -/
@[simp]
theorem newtonResidualP_apply (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (G : V → ℝ)
    (φ : I → V) (dt : ℝ) (U_curr U : I → ℝ) (i : I) :
    newtonResidualP ι a G φ dt U_curr U i =
      (feMassMatrix ι φ *ᵥ U) i + dt * (feStiffnessMatrix a φ *ᵥ U) i +
        dt * feReactionVec G φ U i - (feMassMatrix ι φ *ᵥ U_curr) i := by
  rfl

/-- **Section 6.2 Newton Jacobian matrix** `(JP)(U^{n+1,m}_h) = M + Δt A + Δt (J𝒢)(U^{n+1,m}_h)`
(`paper5.tex`, line 868). -/
noncomputable def newtonJacobianJP (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (G : V → ℝ)
    (φ : I → V) (dt : ℝ) (U : I → ℝ) : Matrix I I ℝ :=
  feMassMatrix ι φ + dt • feStiffnessMatrix a φ + dt • feReactionJac G φ U

/-- Entrywise evaluation of `newtonJacobianJP`. -/
@[simp]
theorem newtonJacobianJP_apply (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (G : V → ℝ)
    (φ : I → V) (dt : ℝ) (U : I → ℝ) (i j : I) :
    newtonJacobianJP ι a G φ dt U i j =
      feMassMatrix ι φ i j + dt * feStiffnessMatrix a φ i j + dt * feReactionJac G φ U i j := by
  rfl

private theorem feReconstruct_add_smul_single [DecidableEq I] (φ : I → V) (U : I → ℝ)
    (j : I) (t : ℝ) :
    feReconstruct φ (U + t • Pi.single j 1) = feReconstruct φ U + t • φ j := by
  simp only [feReconstruct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Section 6.2 reaction Jacobian identity** (`paper5.tex`, line 871, and Section 6.3, line
1333): for `C²` reaction energy `G`, the partial derivative of `𝒢_i(U) = (g(u_h(U)), φ_i)` with
respect to coordinate `U_j` equals `(J𝒢)_{ij}(U) = δ²G(u_h(U))(φ_j, φ_i)`. -/
theorem hasDerivAt_feReactionVec_coord [DecidableEq I] {G : V → ℝ} (hG : ContDiff ℝ 2 G)
    (φ : I → V) (U : I → ℝ) (i j : I) :
    HasDerivAt (fun t : ℝ ↦ feReactionVec G φ (U + t • Pi.single j 1) i)
      (feReactionJac G φ U i j) 0 := by
  have hfun :
      (fun t : ℝ ↦ feReactionVec G φ (U + t • Pi.single j 1) i) =
      fun t : ℝ ↦ fderiv ℝ G (feReconstruct φ U + t • φ j) (φ i) := by
    ext t
    rw [feReactionVec_apply, feReconstruct_add_smul_single, varDeriv_apply]
  rw [hfun, feReactionJac_apply, varHessian_apply]
  have hG' : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ G) (feReconstruct φ U + (0 : ℝ) • φ j) :=
    (hG'.differentiable (by decide)).differentiableAt
  have hseg : HasDerivAt (fun t : ℝ ↦ feReconstruct φ U + t • φ j) (φ j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (φ j)).const_add (feReconstruct φ U)
  have hcomp := hdiff'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hseg
  have happ := (ContinuousLinearMap.apply ℝ ℝ (φ i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  simpa [Function.comp_def] using happ

private theorem mulVec_add_smul_single [DecidableEq I] (A : Matrix I I ℝ) (U : I → ℝ)
    (i j : I) (t : ℝ) :
    (A *ᵥ (U + t • Pi.single j 1)) i = (A *ᵥ U) i + t * A i j := by
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [mulVec_single]

/-- **Section 6.2 Newton Jacobian identity** (`paper5.tex`, lines 868–871): for `C²` reaction
energy `G`, the partial derivative of the Newton residual component `P_i(U)` with respect to
coordinate `U_j` equals `(JP)_{ij}(U) = M_{ij} + Δt A_{ij} + Δt (J𝒢)_{ij}(U)`. -/
theorem hasDerivAt_newtonResidualP_coord [DecidableEq I] (ι : V →L[ℝ] H)
    (a : V →L[ℝ] V →L[ℝ] ℝ) {G : V → ℝ} (hG : ContDiff ℝ 2 G)
    (φ : I → V) (dt : ℝ) (U_curr U : I → ℝ) (i j : I) :
    HasDerivAt (fun t : ℝ ↦ newtonResidualP ι a G φ dt U_curr (U + t • Pi.single j 1) i)
      (newtonJacobianJP ι a G φ dt U i j) 0 := by
  have hfun :
      (fun t : ℝ ↦ newtonResidualP ι a G φ dt U_curr (U + t • Pi.single j 1) i) =
      fun t : ℝ ↦
        ((feMassMatrix ι φ *ᵥ U) i + t * feMassMatrix ι φ i j) +
        dt * ((feStiffnessMatrix a φ *ᵥ U) i + t * feStiffnessMatrix a φ i j) +
        dt * feReactionVec G φ (U + t • Pi.single j 1) i -
        (feMassMatrix ι φ *ᵥ U_curr) i := by
    ext t
    rw [newtonResidualP_apply, mulVec_add_smul_single, mulVec_add_smul_single]
  rw [hfun, newtonJacobianJP_apply]
  have hM : HasDerivAt (fun t : ℝ ↦ (feMassMatrix ι φ *ᵥ U) i + t * feMassMatrix ι φ i j)
      (feMassMatrix ι φ i j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (feMassMatrix ι φ i j)).const_add
      ((feMassMatrix ι φ *ᵥ U) i)
  have hA : HasDerivAt
      (fun t : ℝ ↦ dt * ((feStiffnessMatrix a φ *ᵥ U) i + t * feStiffnessMatrix a φ i j))
      (dt * feStiffnessMatrix a φ i j) 0 := by
    have hA0 : HasDerivAt (fun t : ℝ ↦ (feStiffnessMatrix a φ *ᵥ U) i +
        t * feStiffnessMatrix a φ i j) (feStiffnessMatrix a φ i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (feStiffnessMatrix a φ i j)).const_add
        ((feStiffnessMatrix a φ *ᵥ U) i)
    exact hA0.const_mul dt
  have hG' : HasDerivAt (fun t : ℝ ↦ dt * feReactionVec G φ (U + t • Pi.single j 1) i)
      (dt * feReactionJac G φ U i j) 0 :=
    (hasDerivAt_feReactionVec_coord hG φ U i j).const_mul dt
  exact ((hM.add hA).add hG').sub_const ((feMassMatrix ι φ *ᵥ U_curr) i)

private theorem mulVec_feMassMatrix_eq_inner (ι : V →L[ℝ] H) (φ : I → V) (U : I → ℝ) (i : I) :
    (feMassMatrix ι φ *ᵥ U) i = ⟪ι (feReconstruct φ U), ι (φ i)⟫_ℝ := by
  simp only [mulVec, dotProduct, feMassMatrix_apply, feReconstruct_apply, map_sum, map_smul,
    sum_inner, inner_smul_left, RCLike.conj_to_real, mul_comm]

private theorem mulVec_feStiffnessMatrix_eq_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (φ : I → V)
    (U : I → ℝ) (i : I) :
    (feStiffnessMatrix a φ *ᵥ U) i = a (feReconstruct φ U) (φ i) :=
  Matrix.mulVec_galerkinStiffness_apply
    ((ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap) φ U i

/-- **Equivalence between a zero of the Newton residual `P(U) = 0` and the implicit Backward Euler
finite element equation** (`paper5.tex`, Section 6.2, lines 850–866): for `Δt ≠ 0` and a
symmetric bilinear form `a`, `newtonResidualP ι a G φ dt U_curr U_next = 0` holds if and only if
`u_curr = feReconstruct φ U_curr` and `u_next = feReconstruct φ U_next` satisfy
`IsBackwardEulerStep ι (quadraticEnergy a) G (Submodule.span ℝ (Set.range φ)) dt u_curr u_next`. -/
theorem newtonResidualP_eq_zero_iff_isBackwardEulerStep {ι : V →L[ℝ] H}
    {a : V →L[ℝ] V →L[ℝ] ℝ} (hsym : ∀ u v : V, a u v = a v u) (G : V → ℝ)
    (φ : I → V) {dt : ℝ} (hdt : dt ≠ 0) (U_curr U_next : I → ℝ) :
    newtonResidualP ι a G φ dt U_curr U_next = 0 ↔
      IsBackwardEulerStep ι (quadraticEnergy a) G (Submodule.span ℝ (Set.range φ)) dt
        (feReconstruct φ U_curr) (feReconstruct φ U_next) := by
  let u_curr := feReconstruct φ U_curr
  let u_next := feReconstruct φ U_next
  rw [isBackwardEulerStep_iff]
  have hbasis_iff :
      (newtonResidualP ι a G φ dt U_curr U_next = 0) ↔
        ∀ i : I,
          ⟪(dt⁻¹) • ι (u_next - u_curr), ι (φ i)⟫_ℝ +
            (varDeriv (quadraticEnergy a) u_next (φ i) + varDeriv G u_next (φ i)) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [newtonResidualP_apply, Pi.zero_apply, mulVec_feMassMatrix_eq_inner,
      mulVec_feStiffnessMatrix_eq_apply, feReactionVec_apply, varDeriv_quadraticEnergy a hsym,
      map_sub, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    dsimp [u_curr, u_next]
    constructor
    · intro h
      have hdiv := congrArg (fun x ↦ dt⁻¹ * x) h
      rw [mul_zero] at hdiv
      calc
        dt⁻¹ * (⟪ι u_next, ι (φ i)⟫_ℝ - ⟪ι u_curr, ι (φ i)⟫_ℝ) +
            (a u_next (φ i) + varDeriv G u_next (φ i))
          = dt⁻¹ * (⟪ι u_next, ι (φ i)⟫_ℝ + dt * a u_next (φ i) +
              dt * varDeriv G u_next (φ i) - ⟪ι u_curr, ι (φ i)⟫_ℝ) := by
              field_simp [hdt]
              ring
        _ = 0 := hdiv
    · intro h
      have hmul := congrArg (fun x ↦ dt * x) h
      rw [mul_zero] at hmul
      calc
        ⟪ι u_next, ι (φ i)⟫_ℝ + dt * a u_next (φ i) +
            dt * varDeriv G u_next (φ i) - ⟪ι u_curr, ι (φ i)⟫_ℝ
          = dt * (dt⁻¹ * (⟪ι u_next, ι (φ i)⟫_ℝ - ⟪ι u_curr, ι (φ i)⟫_ℝ) +
              (a u_next (φ i) + varDeriv G u_next (φ i))) := by
              field_simp [hdt]
              ring
        _ = 0 := hmul
  rw [hbasis_iff]
  constructor
  · intro hbasis
    refine ⟨feReconstruct_mem_span φ U_curr, feReconstruct_mem_span φ U_next, ?_⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨i, rfl⟩
      exact hbasis i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, inner_add_right, map_add, map_add]
      linarith
    | smul r x _ hx =>
      have hmul := congrArg (fun z ↦ r * z) hx
      rw [map_smul, inner_smul_right, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
  · intro hstep i
    exact hstep.2.2 (φ i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Section 6.3 state-dependent nonlinear diffusion stiffness matrix**
`𝒜_{ij}(U) = ∫_Ω κ α(u_h(U)) ∇φ_j · ∇φ_i` (`paper5.tex`, line 1328), defined canonically via
`Matrix.galerkinStiffness`. -/
noncomputable def stateStiffnessMatrix (α_a : V → V →L[ℝ] V →L[ℝ] ℝ) (φ : I → V) (U : I → ℝ) :
    Matrix I I ℝ :=
  feStiffnessMatrix (α_a (feReconstruct φ U)) φ

/-- Entrywise evaluation of `stateStiffnessMatrix`. -/
@[simp]
theorem stateStiffnessMatrix_apply (α_a : V → V →L[ℝ] V →L[ℝ] ℝ) (φ : I → V)
    (U : I → ℝ) (i j : I) :
    stateStiffnessMatrix α_a φ U i j = α_a (feReconstruct φ U) (φ j) (φ i) :=
  feStiffnessMatrix_apply (α_a (feReconstruct φ U)) φ i j

/-- **Section 6.3 Picard-Newton residual vector**
`Q(U^{n+1,m}_h) = M U^{n+1,m}_h + Δt 𝒜(U^{n+1,m}_h) U^{n+1,m}_h - M U^n_h + Δt 𝒢(U^{n+1,m}_h)`
(`paper5.tex`, line 1325). -/
noncomputable def picardNewtonResidualQ (ι : V →L[ℝ] H) (α_a : V → V →L[ℝ] V →L[ℝ] ℝ)
    (G : V → ℝ) (φ : I → V) (dt : ℝ) (U_curr U : I → ℝ) : I → ℝ :=
  feMassMatrix ι φ *ᵥ U + dt • (stateStiffnessMatrix α_a φ U *ᵥ U) -
    feMassMatrix ι φ *ᵥ U_curr + dt • feReactionVec G φ U

/-- Entrywise evaluation of `picardNewtonResidualQ`. -/
@[simp]
theorem picardNewtonResidualQ_apply (ι : V →L[ℝ] H) (α_a : V → V →L[ℝ] V →L[ℝ] ℝ)
    (G : V → ℝ) (φ : I → V) (dt : ℝ) (U_curr U : I → ℝ) (i : I) :
    picardNewtonResidualQ ι α_a G φ dt U_curr U i =
      (feMassMatrix ι φ *ᵥ U) i + dt * (stateStiffnessMatrix α_a φ U *ᵥ U) i -
        (feMassMatrix ι φ *ᵥ U_curr) i + dt * feReactionVec G φ U i := by
  rfl

/-- **Section 6.3 Picard-Newton iteration matrix**
`(JQ)(U^{n+1,m}_h) = M + Δt 𝒜(U^{n+1,m}_h) + Δt (J𝒢)(U^{n+1,m}_h)` (`paper5.tex`, line 1331). -/
noncomputable def picardNewtonJacobianJQ (ι : V →L[ℝ] H) (α_a : V → V →L[ℝ] V →L[ℝ] ℝ)
    (G : V → ℝ) (φ : I → V) (dt : ℝ) (U : I → ℝ) : Matrix I I ℝ :=
  feMassMatrix ι φ + dt • stateStiffnessMatrix α_a φ U + dt • feReactionJac G φ U

/-- Entrywise evaluation of `picardNewtonJacobianJQ`. -/
@[simp]
theorem picardNewtonJacobianJQ_apply (ι : V →L[ℝ] H) (α_a : V → V →L[ℝ] V →L[ℝ] ℝ)
    (G : V → ℝ) (φ : I → V) (dt : ℝ) (U : I → ℝ) (i j : I) :
    picardNewtonJacobianJQ ι α_a G φ dt U i j =
      feMassMatrix ι φ i j + dt * stateStiffnessMatrix α_a φ U i j +
        dt * feReactionJac G φ U i j := by
  rfl

/-- Equivalence between `picardNewtonResidualQ = 0` and the nonlinear implicit Galerkin equation
of Section 6.3 (`paper5.tex`, lines 1318–1334). -/
theorem picardNewtonResidualQ_eq_zero_iff_galerkin {ι : V →L[ℝ] H}
    (α_a : V → V →L[ℝ] V →L[ℝ] ℝ) (G : V → ℝ) (φ : I → V)
    {dt : ℝ} (hdt : dt ≠ 0) (U_curr U_next : I → ℝ) :
    picardNewtonResidualQ ι α_a G φ dt U_curr U_next = 0 ↔
      let u_curr := feReconstruct φ U_curr
      let u_next := feReconstruct φ U_next
      ∀ v ∈ Submodule.span ℝ (Set.range φ),
        ⟪(dt⁻¹) • ι (u_next - u_curr), ι v⟫_ℝ +
          α_a u_next u_next v + varDeriv G u_next v = 0 := by
  dsimp only
  have hstiff : ∀ i : I,
      (stateStiffnessMatrix α_a φ U_next *ᵥ U_next) i =
        α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) := by
    intro i
    change (feStiffnessMatrix (α_a (feReconstruct φ U_next)) φ *ᵥ U_next) i =
      α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i)
    exact mulVec_feStiffnessMatrix_eq_apply (α_a (feReconstruct φ U_next)) φ U_next i
  have hbasis_iff :
      (picardNewtonResidualQ ι α_a G φ dt U_curr U_next = 0) ↔
        ∀ i : I,
          ⟪(dt⁻¹) • ι (feReconstruct φ U_next - feReconstruct φ U_curr), ι (φ i)⟫_ℝ +
            α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) +
            varDeriv G (feReconstruct φ U_next) (φ i) = 0 := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp only [picardNewtonResidualQ_apply, Pi.zero_apply, mulVec_feMassMatrix_eq_inner,
      hstiff, feReactionVec_apply, map_sub, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
    constructor
    · intro h
      have hdiv := congrArg (fun x ↦ dt⁻¹ * x) h
      rw [mul_zero] at hdiv
      calc
        dt⁻¹ * (⟪ι (feReconstruct φ U_next), ι (φ i)⟫_ℝ -
              ⟪ι (feReconstruct φ U_curr), ι (φ i)⟫_ℝ) +
            α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) +
            varDeriv G (feReconstruct φ U_next) (φ i)
          = dt⁻¹ * (⟪ι (feReconstruct φ U_next), ι (φ i)⟫_ℝ +
              dt * α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) -
              ⟪ι (feReconstruct φ U_curr), ι (φ i)⟫_ℝ +
              dt * varDeriv G (feReconstruct φ U_next) (φ i)) := by
              field_simp [hdt]
              ring
        _ = 0 := hdiv
    · intro h
      have hmul := congrArg (fun x ↦ dt * x) h
      rw [mul_zero] at hmul
      calc
        ⟪ι (feReconstruct φ U_next), ι (φ i)⟫_ℝ +
            dt * α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) -
            ⟪ι (feReconstruct φ U_curr), ι (φ i)⟫_ℝ +
            dt * varDeriv G (feReconstruct φ U_next) (φ i)
          = dt * (dt⁻¹ * (⟪ι (feReconstruct φ U_next), ι (φ i)⟫_ℝ -
                ⟪ι (feReconstruct φ U_curr), ι (φ i)⟫_ℝ) +
              α_a (feReconstruct φ U_next) (feReconstruct φ U_next) (φ i) +
              varDeriv G (feReconstruct φ U_next) (φ i)) := by
              field_simp [hdt]
              ring
        _ = 0 := hmul
  rw [hbasis_iff]
  constructor
  · intro hbasis v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨i, rfl⟩
      exact hbasis i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, inner_add_right, map_add, map_add]
      linarith
    | smul r x _ hx =>
      have hmul := congrArg (fun z ↦ r * z) hx
      rw [map_smul, inner_smul_right, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
  · intro hgal i
    exact hgal (φ i) (Submodule.subset_span ⟨i, rfl⟩)

end NewtonDiscretization

/-! ### Intended-Domain Joint Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- **Joint Non-Vacuity Theorem**: on the 2-dimensional real Hilbert space
`V = H = EuclideanSpace ℝ (Fin 2)` with `ι = id`, there exist non-trivial orthogonal multiscale
subspaces `V₁ = ℝ · e₁` and `V₂ = ℝ · e₂` (`V₁ ≠ ⊥`, `V₂ ≠ ⊥`, `V₁ ⊓ V₂ = ⊥`, `γ < 1`), smooth
coercive energy functionals `F(u) = (1 / 2) * ⟪u, u⟫` and `G(u) = (1 / 2) * ⟪u, u⟫` with strictly
positive parameters `c̄ = 1 > 0`, `B = 1 > 0`, `Δt = 1 / 4 > 0`, and a non-stationary state step
`u₁_next ≠ u₁_curr ∧ u₂_next ≠ u₂_curr` satisfying **all** standing assumptions of Section 2, the
partially explicit space-splitting scheme `IsPartiallyExplicitStep`, the stability condition
(4.2) of Lemma 4.2, and the resulting discrete energy decay inequality. -/
theorem exists_partiallyExplicit_nonvacuous_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let ι : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
    let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    let F : V → ℝ := quadraticEnergy a
    let G : V → ℝ := quadraticEnergy a
    let e₁ : V := EuclideanSpace.single 0 1
    let e₂ : V := EuclideanSpace.single 1 1
    let V_H : Submodule ℝ V := ⊤
    let V₁ : Submodule ℝ V := Submodule.span ℝ {e₁}
    let V₂ : Submodule ℝ V := Submodule.span ℝ {e₂}
    let c : V → ℝ := fun _ ↦ 1
    let C : V → ℝ := fun _ ↦ 1
    let b : V → ℝ := fun _ ↦ 1
    let bUnder : ℝ := 1
    let B : ℝ := 1
    let dt : ℝ := 1 / 4
    let u₁_prev : V := (2 : ℝ) • e₁
    let u₁_curr : V := (2 : ℝ) • e₁
    let u₁_next : V := ((6 : ℝ) / 5) • e₁
    let u₂_prev : V := (1 : ℝ) • e₂
    let u₂_curr : V := (1 : ℝ) • e₂
    let u₂_next : V := ((1 : ℝ) / 2) • e₂
    ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
    IsSecondVarLowerBounded F c ∧
    IsSecondVarUpperBounded F C ∧
    IsSecondVarL2LowerBounded ι G b bUnder ∧
    IsSecondVarL2UpperBounded ι G B ∧
    V₁ ≠ ⊥ ∧ V₂ ≠ ⊥ ∧ Disjoint V₁ V₂ ∧
    strengthenedCauchySchwarz ι V₁ V₂ < 1 ∧
    0 < infCoercivity V_H c ∧
    u₁_next ≠ u₁_curr ∧ u₂_next ≠ u₂_curr ∧
    IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next ∧
    ((supMixedHessianNorm F V_H V₂ ^ 2 / (2 * infCoercivity V_H c)) *
      subspaceInverseRatio ι V₂ +
      (1 + strengthenedCauchySchwarz ι V₁ V₂) * (B / 2) ≤
      (1 - strengthenedCauchySchwarz ι V₁ V₂) / dt) ∧
    splittingEnergy ι F G V₁ V₂ dt u₁_curr u₁_next u₂_curr u₂_next ≤
      splittingEnergy ι F G V₁ V₂ dt u₁_prev u₁_curr u₂_prev u₂_curr := by
  let V := EuclideanSpace ℝ (Fin 2)
  let ι : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
  let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let F : V → ℝ := quadraticEnergy a
  let G : V → ℝ := quadraticEnergy a
  let e₁ : V := EuclideanSpace.single 0 1
  let e₂ : V := EuclideanSpace.single 1 1
  let V_H : Submodule ℝ V := ⊤
  let V₁ : Submodule ℝ V := Submodule.span ℝ {e₁}
  let V₂ : Submodule ℝ V := Submodule.span ℝ {e₂}
  let c : V → ℝ := fun _ ↦ 1
  let C : V → ℝ := fun _ ↦ 1
  let b : V → ℝ := fun _ ↦ 1
  let bUnder : ℝ := 1
  let B : ℝ := 1
  let dt : ℝ := 1 / 4
  let u₁_prev : V := (2 : ℝ) • e₁
  let u₁_curr : V := (2 : ℝ) • e₁
  let u₁_next : V := ((6 : ℝ) / 5) • e₁
  let u₂_prev : V := (1 : ℝ) • e₂
  let u₂_curr : V := (1 : ℝ) • e₂
  let u₂_next : V := ((1 : ℝ) / 2) • e₂
  have hsym : ∀ u v : V, a u v = a v u := fun u v ↦ real_inner_comm v u
  have hF_cd : ContDiff ℝ 2 F := contDiff_quadraticEnergy a
  have hG_cd : ContDiff ℝ 2 G := contDiff_quadraticEnergy a
  have hF_low : IsSecondVarLowerBounded F c := by
    rw [isSecondVarLowerBounded_iff]
    refine ⟨fun _ ↦ zero_le_one, fun u v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym u, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      one_mul]
  have hF_up : IsSecondVarUpperBounded F C := by
    rw [isSecondVarUpperBounded_iff]
    refine ⟨fun _ ↦ zero_lt_one, fun u w v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym u, innerSL_apply_apply, one_mul, mul_comm ‖v‖ ‖w‖]
    exact abs_real_inner_le_norm w v
  have hG_low : IsSecondVarL2LowerBounded ι G b bUnder := by
    rw [isSecondVarL2LowerBounded_iff]
    refine ⟨fun _ ↦ by norm_num [b, bUnder], fun u v ↦ ?_⟩
    dsimp only [G, ι, b]
    rw [varHessian_quadraticEnergy a hsym u, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, one_mul]
  have hG_up : IsSecondVarL2UpperBounded ι G B := by
    rw [isSecondVarL2UpperBounded_iff]
    refine ⟨zero_lt_one, fun u w v ↦ ?_⟩
    dsimp only [G, ι, B]
    simp only [varHessian_quadraticEnergy a hsym u,
      ContinuousLinearMap.id_apply, one_mul]
    rw [innerSL_apply_apply, mul_comm ‖v‖ ‖w‖]
    exact abs_real_inner_le_norm w v
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [show e₁ = EuclideanSpace.single 0 (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
    simp
  have he₂_inner : ⟪e₂, e₂⟫_ℝ = 1 := by
    rw [show e₂ = EuclideanSpace.single 1 (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
    simp
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₁_inner]
    nlinarith [norm_nonneg e₁]
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₂_inner]
    nlinarith [norm_nonneg e₂]
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have : ‖e₁‖ = 0 := by simp [h0]
    linarith
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have : ‖e₂‖ = 0 := by simp [h0]
    linarith
  have horth_e : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [show e₁ = EuclideanSpace.single 0 (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
    simp [e₂]
  have horth_e' : ⟪e₂, e₁⟫_ℝ = 0 := by
    rw [real_inner_comm, horth_e]
  have horth_V : ∀ v₁ ∈ V₁, ∀ v₂ ∈ V₂, ⟪v₁, v₂⟫_ℝ = 0 := by
    intro v₁ hv₁ v₂ hv₂
    rw [Submodule.mem_span_singleton] at hv₁ hv₂
    rcases hv₁ with ⟨r₁, rfl⟩
    rcases hv₂ with ⟨r₂, rfl⟩
    rw [inner_smul_left, inner_smul_right, horth_e, mul_zero, mul_zero]
  have hV₁_ne : V₁ ≠ ⊥ := by
    intro hbot
    apply he₁_ne
    have : e₁ ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.subset_span (Set.mem_singleton e₁)
    exact (Submodule.mem_bot ℝ).mp this
  have hV₂_ne : V₂ ≠ ⊥ := by
    intro hbot
    apply he₂_ne
    have : e₂ ∈ (⊥ : Submodule ℝ V) := hbot ▸ Submodule.subset_span (Set.mem_singleton e₂)
    exact (Submodule.mem_bot ℝ).mp this
  have hdisj : Disjoint V₁ V₂ := by
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    exact inner_self_eq_zero.mp (horth_V v hv₁ v hv₂)
  have hγ_zero : strengthenedCauchySchwarz ι V₁ V₂ = 0 := by
    apply le_antisymm _ (strengthenedCauchySchwarz_nonneg ι V₁ V₂)
    rw [strengthenedCauchySchwarz_def]
    refine csSup_le ⟨0, 0, V₁.zero_mem, 0, V₂.zero_mem, by simp⟩ ?_
    rintro r ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    simp [ι, horth_V v₁ hv₁ v₂ hv₂]
  have hcBar_eq : infCoercivity V_H c = 1 := by
    rw [infCoercivity_def]
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact zero_le_one⟩ ⟨0, Submodule.mem_top, rfl⟩
    · refine le_csInf ⟨1, 0, Submodule.mem_top, rfl⟩ ?_
      rintro _ ⟨w, _, rfl⟩
      exact le_rfl
  have hC₂_le_one : ∀ ξ : V, mixedHessianNorm F V_H V₂ ξ ≤ 1 :=
    fun ξ ↦ mixedHessianNorm_le_of_upperBounded hF_up V_H V₂ ξ
  have hC₂_bdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨ξ, _, rfl⟩
    exact hC₂_le_one ξ
  have hC₂Bar_le : supMixedHessianNorm F V_H V₂ ≤ 1 := by
    rw [supMixedHessianNorm_def]
    refine csSup_le ⟨mixedHessianNorm F V_H V₂ 0, 0, Submodule.mem_top, rfl⟩ ?_
    rintro _ ⟨ξ, _, rfl⟩
    exact hC₂_le_one ξ
  have hC₂Bar_nonneg : 0 ≤ supMixedHessianNorm F V_H V₂ :=
    supMixedHessianNorm_nonneg hF_up V_H V₂ hC₂_bdd
  have hΛ₂_bdd : BddAbove {r : ℝ | ∃ v₂ ∈ V₂, r = ‖v₂‖ ^ 2 / ‖ι v₂‖ ^ 2} := by
    refine ⟨1, ?_⟩
    rintro r ⟨v₂, _, rfl⟩
    simp only [ι, ContinuousLinearMap.id_apply]
    by_cases h0 : ‖v₂‖ ^ 2 = 0
    · simp [h0]
    · rw [div_self h0]
  have hΛ₂_le : subspaceInverseRatio ι V₂ ≤ 1 := by
    rw [subspaceInverseRatio_def]
    refine csSup_le ⟨0, 0, V₂.zero_mem, by simp⟩ ?_
    rintro r ⟨v₂, _, rfl⟩
    simp only [ι, ContinuousLinearMap.id_apply]
    by_cases h0 : ‖v₂‖ ^ 2 = 0
    · simp [h0]
    · rw [div_self h0]
  have hΛ₂_nonneg : 0 ≤ subspaceInverseRatio ι V₂ :=
    subspaceInverseRatio_nonneg ι V₂ hΛ₂_bdd
  have hu₁_ne : u₁_next ≠ u₁_curr := by
    intro heq
    have h1 : ‖u₁_next - u₁_curr‖ = 0 := by simp [heq]
    have h2 : u₁_next - u₁_curr = (-(4 / 5 : ℝ)) • e₁ := by
      dsimp [u₁_next, u₁_curr]
      module
    rw [h2, norm_smul, he₁_norm, Real.norm_eq_abs] at h1
    norm_num at h1
  have hu₂_ne : u₂_next ≠ u₂_curr := by
    intro heq
    have h1 : ‖u₂_next - u₂_curr‖ = 0 := by simp [heq]
    have h2 : u₂_next - u₂_curr = (-(1 / 2 : ℝ)) • e₂ := by
      dsimp [u₂_next, u₂_curr]
      module
    rw [h2, norm_smul, he₂_norm, Real.norm_eq_abs] at h1
    norm_num at h1
  have hstep : IsPartiallyExplicitStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next := by
    rw [isPartiallyExplicitStep_iff]
    have he₁_mem : e₁ ∈ V₁ := Submodule.subset_span (Set.mem_singleton e₁)
    have he₂_mem : e₂ ∈ V₂ := Submodule.subset_span (Set.mem_singleton e₂)
    refine ⟨V₁.smul_mem 2 he₁_mem, V₁.smul_mem 2 he₁_mem, V₁.smul_mem (6 / 5) he₁_mem,
      V₂.smul_mem 1 he₂_mem, V₂.smul_mem 1 he₂_mem, V₂.smul_mem (1 / 2) he₂_mem, ?_, ?_⟩
    · intro v₁ hv₁
      rw [Submodule.mem_span_singleton] at hv₁
      rcases hv₁ with ⟨r, rfl⟩
      dsimp only [F, G]
      rw [varDeriv_quadraticEnergy a hsym, varDeriv_quadraticEnergy a hsym,
        innerSL_apply_apply, innerSL_apply_apply]
      simp only [u₁_curr, u₁_next, u₂_prev, u₂_curr, dt, ι,
        ContinuousLinearMap.id_apply, sub_self, smul_zero, add_zero, ← sub_smul,
        inner_add_left, inner_smul_left, inner_smul_right,
        he₁_inner, horth_e', RCLike.conj_to_real]
      ring
    · intro v₂ hv₂
      rw [Submodule.mem_span_singleton] at hv₂
      rcases hv₂ with ⟨r, rfl⟩
      dsimp only [F, G]
      rw [varDeriv_quadraticEnergy a hsym, varDeriv_quadraticEnergy a hsym,
        innerSL_apply_apply, innerSL_apply_apply]
      simp only [u₁_prev, u₁_curr, u₁_next, u₂_curr, u₂_next, dt, ι,
        ContinuousLinearMap.id_apply, sub_self, smul_zero, zero_add, ← sub_smul,
        inner_add_left, inner_smul_left, inner_smul_right,
        he₂_inner, horth_e, RCLike.conj_to_real]
      ring
  have hstab :
      (supMixedHessianNorm F V_H V₂ ^ 2 / (2 * infCoercivity V_H c)) *
          subspaceInverseRatio ι V₂ +
        (1 + strengthenedCauchySchwarz ι V₁ V₂) * (B / 2) ≤
      (1 - strengthenedCauchySchwarz ι V₁ V₂) / dt := by
    rw [hγ_zero, hcBar_eq]
    have hsq_le : supMixedHessianNorm F V_H V₂ ^ 2 ≤ 1 := by nlinarith
    dsimp [B, dt]
    nlinarith
  have hinj₂ : ∀ v₂ ∈ V₂, ι v₂ = 0 → v₂ = 0 := fun _ _ h ↦ h
  have hcBar_pos : 0 < infCoercivity V_H c := by linarith
  have hdt_pos : 0 < dt := by norm_num [dt]
  have henergy :=
    partiallyExplicit_splittingEnergy_le_lemma2 hF_cd hG_cd hF_low hF_up hG_up
      (le_top : V₁ ≤ V_H) (le_top : V₂ ≤ V_H) hinj₂ hcBar_pos hC₂_bdd hΛ₂_bdd hdt_pos hstab hstep
  refine ⟨hF_cd, hG_cd, hF_low, hF_up, hG_low, hG_up, hV₁_ne, hV₂_ne, hdisj, ?_, hcBar_pos,
    hu₁_ne, hu₂_ne, hstep, hstab, henergy⟩
  linarith

/-- **Counterexample to the printed Section 3 Backward Euler intermediate inequality**
(`paper5.tex`, Section 3, line 393; see `README.md`, `## Formalization Notes`): on
`V = H = EuclideanSpace ℝ (Fin 2)` with
`ι = id`, `F = G = quadraticEnergy (innerSL ℝ)`, `c = C = b ≡ 1`, `b̲ = B = Δt = 1`, `V_H = ⊤`,
`u_H^n = 3 e₁`, and `u_H^{n+1} = e₁`, all standing assumptions of Section 2, `0 < Δt`, `0 ≤ b̲`,
`Δt * b̲ ≤ 1`, and `IsBackwardEulerStep` hold simultaneously, yet the printed inequality
`(1 / Δt + b(u)) ‖u_H^{n+1} - u_H^n‖² + (F(u_H^{n+1}) - F(u_H^n)) + (G(u_H^{n+1}) - G(u_H^n))`
`+ (c(u) / 2) ‖u_H^{n+1} - u_H^n‖_V² ≤ 0` fails for every `u ∈ V` (the left-hand side equals `2`).
Restoring the dropped factor of `1 / 2` on `b` yields the sharp repaired inequality in
`backwardEuler_energy_dissipation_pointwise`. -/
theorem backwardEuler_line393_counterexample :
    let V := EuclideanSpace ℝ (Fin 2)
    let ι : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
    let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    let F : V → ℝ := quadraticEnergy a
    let G : V → ℝ := quadraticEnergy a
    let e₁ : V := EuclideanSpace.single 0 1
    let V_H : Submodule ℝ V := ⊤
    let c : V → ℝ := fun _ ↦ 1
    let C : V → ℝ := fun _ ↦ 1
    let b : V → ℝ := fun _ ↦ 1
    let bUnder : ℝ := 1
    let B : ℝ := 1
    let dt : ℝ := 1
    let u_curr : V := (3 : ℝ) • e₁
    let u_next : V := (1 : ℝ) • e₁
    ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧
    IsSecondVarLowerBounded F c ∧
    IsSecondVarUpperBounded F C ∧
    IsSecondVarL2LowerBounded ι G b bUnder ∧
    IsSecondVarL2UpperBounded ι G B ∧
    0 < dt ∧ 0 ≤ bUnder ∧ dt * bUnder ≤ 1 ∧
    IsBackwardEulerStep ι F G V_H dt u_curr u_next ∧
    ∀ u : V, ¬ ((1 / dt + b u) * ‖ι (u_next - u_curr)‖ ^ 2 +
      (F u_next - F u_curr) + (G u_next - G u_curr) +
      (c u / 2) * ‖u_next - u_curr‖ ^ 2 ≤ 0) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let ι : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
  let a : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let F : V → ℝ := quadraticEnergy a
  let G : V → ℝ := quadraticEnergy a
  let e₁ : V := EuclideanSpace.single 0 1
  let V_H : Submodule ℝ V := ⊤
  let c : V → ℝ := fun _ ↦ 1
  let C : V → ℝ := fun _ ↦ 1
  let b : V → ℝ := fun _ ↦ 1
  let bUnder : ℝ := 1
  let B : ℝ := 1
  let dt : ℝ := 1
  let u_curr : V := (3 : ℝ) • e₁
  let u_next : V := (1 : ℝ) • e₁
  have hsym : ∀ u v : V, a u v = a v u := fun u v ↦ real_inner_comm v u
  have hF_cd : ContDiff ℝ 2 F := contDiff_quadraticEnergy a
  have hG_cd : ContDiff ℝ 2 G := contDiff_quadraticEnergy a
  have hF_low : IsSecondVarLowerBounded F c := by
    rw [isSecondVarLowerBounded_iff]
    refine ⟨fun _ ↦ zero_le_one, fun u v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp [c]
  have hF_up : IsSecondVarUpperBounded F C := by
    rw [isSecondVarUpperBounded_iff]
    refine ⟨fun _ ↦ zero_lt_one, fun u w v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym, innerSL_apply_apply]
    simpa [C, mul_comm] using abs_real_inner_le_norm w v
  have hG_low : IsSecondVarL2LowerBounded ι G b bUnder := by
    rw [isSecondVarL2LowerBounded_iff]
    refine ⟨fun _ ↦ by norm_num [b, bUnder], fun u v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp [b, ι]
  have hG_up : IsSecondVarL2UpperBounded ι G B := by
    rw [isSecondVarL2UpperBounded_iff]
    refine ⟨by norm_num [B], fun u w v ↦ ?_⟩
    rw [varHessian_quadraticEnergy a hsym, innerSL_apply_apply]
    simpa [B, ι, mul_comm] using abs_real_inner_le_norm w v
  have he₁_inner : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [show e₁ = EuclideanSpace.single 0 (1 : ℝ) from rfl, EuclideanSpace.inner_single_left]
    simp
  have he₁_norm : ‖e₁‖ = 1 := by
    nlinarith [real_inner_self_eq_norm_sq e₁, norm_nonneg e₁, he₁_inner]
  have hstep : IsBackwardEulerStep ι F G V_H dt u_curr u_next := by
    rw [isBackwardEulerStep_iff]
    refine ⟨Submodule.mem_top, Submodule.mem_top, fun v _ ↦ ?_⟩
    dsimp only [F, G]
    rw [varDeriv_quadraticEnergy a hsym, innerSL_apply_apply]
    simp only [u_curr, u_next, dt, ι, ContinuousLinearMap.id_apply, ← sub_smul,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have hdiff : u_next - u_curr = (-2 : ℝ) • e₁ := by
    dsimp [u_next, u_curr]
    module
  have hdiff_norm : ‖u_next - u_curr‖ = 2 := by
    rw [hdiff, norm_smul, he₁_norm, Real.norm_eq_abs]
    norm_num
  have hF_next : F u_next = 1 / 2 := by
    dsimp only [F, a, u_next]
    rw [quadraticEnergy_apply, innerSL_apply_apply]
    simp only [one_smul, he₁_inner, mul_one]
  have hF_curr : F u_curr = 9 / 2 := by
    dsimp only [F, a, u_curr]
    rw [quadraticEnergy_apply, innerSL_apply_apply]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he₁_inner]
    norm_num
  refine ⟨hF_cd, hG_cd, hF_low, hF_up, hG_low, hG_up,
    by norm_num [dt], by norm_num [bUnder], by norm_num [dt, bUnder], hstep, fun u hle ↦ ?_⟩
  change (1 / dt + b u) * ‖ι (u_next - u_curr)‖ ^ 2 +
    (F u_next - F u_curr) + (G u_next - G u_curr) +
    (c u / 2) * ‖u_next - u_curr‖ ^ 2 ≤ 0 at hle
  have hG_next : G u_next = 1 / 2 := hF_next
  have hG_curr : G u_curr = 9 / 2 := hF_curr
  rw [show ι (u_next - u_curr) = u_next - u_curr from rfl, hdiff_norm,
    hF_next, hF_curr, hG_next, hG_curr] at hle
  norm_num [dt, b, c] at hle

end NonVacuityWitness

end Papers.arxiv_2108_12580
