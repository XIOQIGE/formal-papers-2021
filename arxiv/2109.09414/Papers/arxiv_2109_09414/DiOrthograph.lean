module

/- Source paper attribution (adapted work):
   Adapted from: Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić,
   and Svetlana Zhilina, "What does Birkhoff-James orthogonality know about the norm?",
   arXiv:2109.09414 (2021-09-20), https://arxiv.org/abs/2109.09414.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Projectivization.Frame

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Birkhoff–James Di-Orthograph of a Normed Space

This module formalizes Section 1 of Arambašić–Guterman–Kuzma–Rajić–Zhilina (*"What does
Birkhoff-James orthogonality know about the norm?"*, `arXiv:2109.09414`), defining the
**Birkhoff–James di-orthograph** `Papers.arxiv_2109_09414.diOrthograph 𝕜 X` on the projective
space `ℙ 𝕜 X` of lines in a seminormed space `X` over `𝕜`: a directed arc `p → q` holds
precisely when `IsBirkhoffOrthogonal 𝕜 p.rep q.rep`.

## Main declarations

* `Papers.arxiv_2109_09414.diOrthograph`, `Papers.arxiv_2109_09414.diOrthograph_def`,
  `Papers.arxiv_2109_09414.diOrthograph_adj`: definition and representative-level
  characterization of the di-orthograph on `ℙ 𝕜 X`.
* `Papers.arxiv_2109_09414.diOrthograph_adj_mk`,
  `Papers.arxiv_2109_09414.diOrthograph_adj_iff_forall_mem_submodule`: independence of
  representative vectors (homogeneity in both arguments) and full-line submodule
  characterization.
* `Papers.arxiv_2109_09414.diOrthograph_isLoopless`: absence of self-loops when `X` is a normed
  space.
* `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_toEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_apply`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_symm`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_def`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_toEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_apply`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_symm`: digraph isomorphisms
  induced by semilinear and linear bijective isometries.
* `Papers.arxiv_2109_09414.lineDualitySet`, `Papers.arxiv_2109_09414.lineDualitySet_def`,
  `Papers.arxiv_2109_09414.mem_lineDualitySet_iff`,
  `Papers.arxiv_2109_09414.mem_lineDualitySet_iff_exists_unit_dualitySet`,
  `Papers.arxiv_2109_09414.lineDualitySet_nonempty`,
  `Papers.arxiv_2109_09414.smul_mem_lineDualitySet`,
  `Papers.arxiv_2109_09414.diOrthograph_adj_iff_exists_lineDualitySet`: supporting functionals
  of projective lines, unimodular scaling invariance, and James's line criterion for
  `diOrthograph`.
* `Papers.arxiv_2109_09414.diOrthograph_adj_iff_inner_eq_zero`,
  `Papers.arxiv_2109_09414.diOrthograph_isSymmetric_of_innerProductSpace`,
  `Papers.arxiv_2109_09414.diOrthograph_pi_fin_two_adj_and_not_adj`,
  `Papers.arxiv_2109_09414.not_diOrthograph_isSymmetric_pi_fin_two`: inner-product symmetry and
  asymmetry witness on `(Fin 2 → 𝕜, ‖·‖_∞)` for any `RCLike 𝕜`.

## Source correspondence

Citing `BJDOG.tex` (Section 1,
`\section{Introduction and preliminaries}`, lines 110–179):

* Lines 110–116 (Birkhoff–James orthogonality over `𝔽 ∈ {ℝ, ℂ}` and equivalence with usual
  orthogonality in inner product spaces):
  `Papers.arxiv_2109_09414.diOrthograph_adj_iff_inner_eq_zero`,
  `Papers.arxiv_2109_09414.diOrthograph_isSymmetric_of_innerProductSpace`.
* Lines 126–128 (nonsymmetry witness in `(𝔽^2, ‖·‖_∞)` via `(1, 1) ⊥ (1, 0)` and
  `(1, 0) ̸⊥ (1, 1)`): `Papers.arxiv_2109_09414.diOrthograph_pi_fin_two_adj_and_not_adj`,
  `Papers.arxiv_2109_09414.not_diOrthograph_isSymmetric_pi_fin_two`.
* Lines 143–151 (projective di-orthograph `Γ̂(X)` on one-dimensional subspaces, well-definedness
  by homogeneity, absence of loops, and isometry-induced digraph isomorphisms):
  `Papers.arxiv_2109_09414.diOrthograph`, `Papers.arxiv_2109_09414.diOrthograph_def`,
  `Papers.arxiv_2109_09414.diOrthograph_adj`,
  `Papers.arxiv_2109_09414.diOrthograph_adj_mk`,
  `Papers.arxiv_2109_09414.diOrthograph_adj_iff_forall_mem_submodule`,
  `Papers.arxiv_2109_09414.diOrthograph_isLoopless`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_toEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_apply`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfSemilinearIsometryEquiv_symm`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_def`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_toEquiv`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_apply`,
  `Papers.arxiv_2109_09414.diOrthograph.isoOfLinearIsometryEquiv_symm`.
* Lines 170–179 (supporting functionals of a line `[x]`, unimodular scaling `μ f_x` with
  `|μ| = 1`, and James's line criterion `[x] → [y]`): `Papers.arxiv_2109_09414.lineDualitySet`,
  `Papers.arxiv_2109_09414.lineDualitySet_def`,
  `Papers.arxiv_2109_09414.mem_lineDualitySet_iff`,
  `Papers.arxiv_2109_09414.mem_lineDualitySet_iff_exists_unit_dualitySet`,
  `Papers.arxiv_2109_09414.lineDualitySet_nonempty`,
  `Papers.arxiv_2109_09414.smul_mem_lineDualitySet`,
  `Papers.arxiv_2109_09414.diOrthograph_adj_iff_exists_lineDualitySet`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2109_09414

open NormedSpace

/-! ### Definition, Well-Definedness, and Looplessness -/

section Basic

/-- The **Birkhoff–James di-orthograph** `Γ̂(X)` of a seminormed space `X` over a division
ring `𝕜`: vertices are one-dimensional subspaces `ℙ 𝕜 X`, with a directed arc `p → q` when
their representatives satisfy `IsBirkhoffOrthogonal 𝕜 p.rep q.rep`. -/
noncomputable def diOrthograph (𝕜 X : Type*) [DivisionRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] : Digraph (ℙ 𝕜 X) where
  Adj p q := IsBirkhoffOrthogonal 𝕜 p.rep q.rep

/-- Definitional unfolding of `Papers.arxiv_2109_09414.diOrthograph`. -/
lemma diOrthograph_def (𝕜 X : Type*) [DivisionRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X] :
    diOrthograph 𝕜 X = ⟨fun p q ↦ IsBirkhoffOrthogonal 𝕜 p.rep q.rep⟩ :=
  rfl

/-- Adjacency in `diOrthograph 𝕜 X` is Birkhoff–James orthogonality of chosen
representatives. -/
@[simp, grind =]
theorem diOrthograph_adj {𝕜 X : Type*} [DivisionRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    (p q : ℙ 𝕜 X) :
    (diOrthograph 𝕜 X).Adj p q ↔ IsBirkhoffOrthogonal 𝕜 p.rep q.rep :=
  Iff.rfl

/-- Well-definedness of `diOrthograph` adjacency on arbitrary nonzero line representatives:
`(diOrthograph 𝕜 X).Adj (mk 𝕜 u hu) (mk 𝕜 v hv) ↔ IsBirkhoffOrthogonal 𝕜 u v`. -/
theorem diOrthograph_adj_mk {𝕜 X : Type*} [NormedDivisionRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [NormSMulClass 𝕜 X] {u v : X} (hu : u ≠ 0) (hv : v ≠ 0) :
    (diOrthograph 𝕜 X).Adj (Projectivization.mk 𝕜 u hu) (Projectivization.mk 𝕜 v hv) ↔
      IsBirkhoffOrthogonal 𝕜 u v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 v hv
  rw [diOrthograph_adj, ← ha, ← hb, Units.smul_def, Units.smul_def,
    isBirkhoffOrthogonal_smul_left_iff a.ne_zero,
    isBirkhoffOrthogonal_smul_right_iff b.ne_zero]

/-- Two lines `p, q : ℙ 𝕜 X` form an arc `p → q` in `diOrthograph 𝕜 X` if and only if every
vector in the line `p.submodule` is Birkhoff–James orthogonal to every vector in
`q.submodule`. -/
theorem diOrthograph_adj_iff_forall_mem_submodule {𝕜 X : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X] (p q : ℙ 𝕜 X) :
    (diOrthograph 𝕜 X).Adj p q ↔
      ∀ u ∈ p.submodule, ∀ v ∈ q.submodule, IsBirkhoffOrthogonal 𝕜 u v := by
  constructor
  · intro hpq u hu v hv
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hu hv
    rcases hu with ⟨a, rfl⟩
    rcases hv with ⟨b, rfl⟩
    exact (diOrthograph_adj p q |>.mp hpq).smul a b
  · intro hall
    rw [diOrthograph_adj]
    refine hall p.rep ?_ q.rep ?_
    · rw [Projectivization.submodule_eq]
      exact Submodule.subset_span rfl
    · rw [Projectivization.submodule_eq]
      exact Submodule.subset_span rfl

/-- Over any normed space `X` (`‖x‖ = 0 → x = 0`), the di-orthograph `diOrthograph 𝕜 X` is
loopless: no line is Birkhoff–James orthogonal to itself. -/
theorem diOrthograph_isLoopless {𝕜 X : Type*} [DivisionRing 𝕜] [NormedAddCommGroup X]
    [Module 𝕜 X] : (diOrthograph 𝕜 X).IsLoopless := fun p hp ↦
  p.rep_ne_zero (isBirkhoffOrthogonal_self_iff_eq_zero.mp ((diOrthograph_adj p p).mp hp))

end Basic

/-! ### Functorial Isomorphisms under Semilinear and Linear Bijective Isometries -/

namespace diOrthograph

section Isomorphism

private lemma isBirkhoffOrthogonal_semilinearIsometryEquiv_iff {𝕜 X Y : Type*}
    [DivisionRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X] [SeminormedAddCommGroup Y]
    [Module 𝕜 Y] {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗᵢ[σ] Y) (x y : X) :
    IsBirkhoffOrthogonal 𝕜 (e x) (e y) ↔ IsBirkhoffOrthogonal 𝕜 x y := by
  simp only [isBirkhoffOrthogonal_def]
  constructor
  · intro h c
    have hc := h (σ c)
    rwa [← map_smulₛₗ e, ← map_add e, e.norm_map, e.norm_map] at hc
  · intro h c
    have hc := h (τ c)
    rw [← e.norm_map x, ← e.norm_map (x + τ c • y), map_add, map_smulₛₗ,
      RingHomInvPair.comp_apply_eq₂] at hc
    exact hc

/-- A `σ`-semilinear isometric equivalence `e : X ≃ₛₗᵢ[σ] Y` induces a digraph isomorphism
`(diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` given on vertices by
`Projectivization.semilinearMapEquiv e.toLinearEquiv`. -/
noncomputable def isoOfSemilinearIsometryEquiv {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : X ≃ₛₗᵢ[σ] Y) :
    (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y) where
  toEquiv := Projectivization.semilinearMapEquiv e.toLinearEquiv
  map_rel_iff' := fun {p q} ↦ by
    rw [← p.mk_rep, ← q.mk_rep,
      Projectivization.semilinearMapEquiv_mk, Projectivization.semilinearMapEquiv_mk,
      diOrthograph_adj_mk, diOrthograph_adj_mk]
    exact isBirkhoffOrthogonal_semilinearIsometryEquiv_iff e p.rep q.rep

/-- The underlying vertex bijection of `isoOfSemilinearIsometryEquiv e` is
`Projectivization.semilinearMapEquiv e.toLinearEquiv`. -/
@[simp]
theorem isoOfSemilinearIsometryEquiv_toEquiv {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : X ≃ₛₗᵢ[σ] Y) :
    (isoOfSemilinearIsometryEquiv e).toEquiv =
      Projectivization.semilinearMapEquiv e.toLinearEquiv :=
  rfl

/-- Evaluating `isoOfSemilinearIsometryEquiv e` at a line `p : ℙ 𝕜 X`. -/
@[simp]
theorem isoOfSemilinearIsometryEquiv_apply {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : X ≃ₛₗᵢ[σ] Y)
    (p : ℙ 𝕜 X) :
    isoOfSemilinearIsometryEquiv e p = Projectivization.semilinearMapEquiv e.toLinearEquiv p :=
  rfl

/-- The inverse digraph isomorphism of `isoOfSemilinearIsometryEquiv e` is
`isoOfSemilinearIsometryEquiv e.symm`. -/
@[simp]
theorem isoOfSemilinearIsometryEquiv_symm {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : X ≃ₛₗᵢ[σ] Y) :
    (isoOfSemilinearIsometryEquiv e).symm = isoOfSemilinearIsometryEquiv e.symm :=
  rfl

/-- A `𝕜`-linear isometric equivalence `e : X ≃ₗᵢ[𝕜] Y` induces a digraph isomorphism
`(diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y)` via `Projectivization.mapEquiv e.toLinearEquiv`. -/
noncomputable def isoOfLinearIsometryEquiv {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    (diOrthograph 𝕜 X).Iso (diOrthograph 𝕜 Y) :=
  isoOfSemilinearIsometryEquiv e

/-- Definitional unfolding of `isoOfLinearIsometryEquiv` in terms of
`isoOfSemilinearIsometryEquiv`. -/
theorem isoOfLinearIsometryEquiv_def {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    isoOfLinearIsometryEquiv e = isoOfSemilinearIsometryEquiv e :=
  rfl

/-- The underlying vertex bijection of `isoOfLinearIsometryEquiv e` is
`Projectivization.mapEquiv e.toLinearEquiv`. -/
@[simp]
theorem isoOfLinearIsometryEquiv_toEquiv {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    (isoOfLinearIsometryEquiv e).toEquiv = Projectivization.mapEquiv e.toLinearEquiv :=
  rfl

/-- Evaluating `isoOfLinearIsometryEquiv e` at a line `p : ℙ 𝕜 X`. -/
@[simp]
theorem isoOfLinearIsometryEquiv_apply {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y)
    (p : ℙ 𝕜 X) :
    isoOfLinearIsometryEquiv e p = Projectivization.mapEquiv e.toLinearEquiv p :=
  rfl

/-- The inverse digraph isomorphism of `isoOfLinearIsometryEquiv e` is
`isoOfLinearIsometryEquiv e.symm`. -/
@[simp]
theorem isoOfLinearIsometryEquiv_symm {𝕜 X Y : Type*} [NormedDivisionRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] [NormSMulClass 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [NormSMulClass 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) :
    (isoOfLinearIsometryEquiv e).symm = isoOfLinearIsometryEquiv e.symm :=
  rfl

end Isomorphism

end diOrthograph

/-! ### Supporting Functionals of Projective Lines -/

section LineDualitySet

private lemma unit_smul_mem_submodule {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℙ 𝕜 X} {x : X} (hx_mem : x ∈ p.submodule) (hx_ne : x ≠ 0) :
    ((‖x‖⁻¹ : ℝ) : 𝕜) • x ∈ p.submodule ∧ ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ = 1 := by
  refine ⟨p.submodule.smul_mem _ hx_mem, ?_⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]

/-- The set of **supporting functionals** of a projective line `p : ℙ 𝕜 X` over `RCLike 𝕜`:
continuous linear functionals `f : StrongDual 𝕜 X` with `‖f‖ = 1` such that `f x = ‖x‖` for
some nonzero vector `x ∈ p.submodule`. -/
def lineDualitySet (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (p : ℙ 𝕜 X) : Set (StrongDual 𝕜 X) :=
  {f : StrongDual 𝕜 X | ‖f‖ = 1 ∧ ∃ x ∈ p.submodule, x ≠ 0 ∧ f x = ‖x‖}

/-- Definitional unfolding of `Papers.arxiv_2109_09414.lineDualitySet`. -/
theorem lineDualitySet_def (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℙ 𝕜 X) :
    lineDualitySet 𝕜 p =
      {f : StrongDual 𝕜 X | ‖f‖ = 1 ∧ ∃ x ∈ p.submodule, x ≠ 0 ∧ f x = ‖x‖} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2109_09414.lineDualitySet`:
`f ∈ lineDualitySet 𝕜 p` if and only if `‖f‖ = 1` and `f x = ‖x‖` for some nonzero vector
`x ∈ p.submodule`. -/
@[simp, grind =]
theorem mem_lineDualitySet_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℙ 𝕜 X} {f : StrongDual 𝕜 X} :
    f ∈ lineDualitySet 𝕜 p ↔ ‖f‖ = 1 ∧ ∃ x ∈ p.submodule, x ≠ 0 ∧ f x = ‖x‖ :=
  Iff.rfl

/-- A functional `f : StrongDual 𝕜 X` lies in `lineDualitySet 𝕜 p` if and only if there is a
unit vector `x ∈ p.submodule` (`‖x‖ = 1`) such that `f ∈ TauCeti.dualitySet 𝕜 x`. -/
theorem mem_lineDualitySet_iff_exists_unit_dualitySet {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℙ 𝕜 X} {f : StrongDual 𝕜 X} :
    f ∈ lineDualitySet 𝕜 p ↔
      ∃ x ∈ p.submodule, ‖x‖ = 1 ∧ f ∈ TauCeti.dualitySet 𝕜 x := by
  rw [mem_lineDualitySet_iff]
  constructor
  · rintro ⟨hfn, x, hx_mem, hx_ne, hfx⟩
    obtain ⟨hu_mem, hu_norm⟩ := unit_smul_mem_submodule hx_mem hx_ne
    refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, hu_mem, hu_norm, ?_⟩
    rw [TauCeti.mem_dualitySet_iff, hu_norm, hfn]
    refine ⟨?_, rfl⟩
    rw [map_smul, smul_eq_mul, hfx, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), RCLike.ofReal_one, one_pow]
  · rintro ⟨x, hx_mem, hx_norm, hf_dual⟩
    rw [TauCeti.mem_dualitySet_iff, hx_norm] at hf_dual
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    refine ⟨hf_dual.2, x, hx_mem, hx_ne, ?_⟩
    simpa [hx_norm] using hf_dual.1

/-- Every projective line `p : ℙ 𝕜 X` in a normed space over `RCLike 𝕜` admits at least one
supporting functional in `lineDualitySet 𝕜 p`. -/
theorem lineDualitySet_nonempty (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℙ 𝕜 X) : (lineDualitySet 𝕜 p).Nonempty := by
  have hrep_mem : p.rep ∈ p.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span rfl
  obtain ⟨hu_mem, hu_norm⟩ := unit_smul_mem_submodule hrep_mem p.rep_ne_zero
  obtain ⟨f, hf_dual⟩ := TauCeti.dualitySet_nonempty 𝕜 (((‖p.rep‖⁻¹ : ℝ) : 𝕜) • p.rep)
  exact ⟨f, mem_lineDualitySet_iff_exists_unit_dualitySet.mpr ⟨_, hu_mem, hu_norm, hf_dual⟩⟩

/-- Unimodular scaling invariance of `lineDualitySet 𝕜 p`: if `f ∈ lineDualitySet 𝕜 p` and
`‖μ‖ = 1`, then `μ • f ∈ lineDualitySet 𝕜 p`. -/
theorem smul_mem_lineDualitySet {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℙ 𝕜 X} {f : StrongDual 𝕜 X} (hf : f ∈ lineDualitySet 𝕜 p)
    {μ : 𝕜} (hμ : ‖μ‖ = 1) : μ • f ∈ lineDualitySet 𝕜 p := by
  rw [mem_lineDualitySet_iff] at hf ⊢
  rcases hf with ⟨hfn, x, hxp, hx_ne, hfx⟩
  refine ⟨by rw [norm_smul, hμ, hfn, one_mul], star μ • x, p.submodule.smul_mem _ hxp, ?_, ?_⟩
  · have hstar_ne : star μ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_star, hμ]; exact one_ne_zero)
    exact smul_ne_zero hstar_ne hx_ne
  · calc
      (μ • f) (star μ • x) = (μ * star μ) * f x := by
        rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      _ = (1 : 𝕜) * ‖x‖ := by
        rw [RCLike.star_def, RCLike.mul_conj, hμ, RCLike.ofReal_one, one_pow, hfx]
      _ = ‖star μ • x‖ := by
        rw [one_mul, norm_smul, norm_star, hμ, one_mul]

/-- Line-duality criterion for `diOrthograph`: an arc `p → q` holds in `diOrthograph 𝕜 X`
over `RCLike 𝕜` if and only if some supporting functional `f ∈ lineDualitySet 𝕜 p` vanishes on
every vector of `q.submodule`. -/
theorem diOrthograph_adj_iff_exists_lineDualitySet {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p q : ℙ 𝕜 X) :
    (diOrthograph 𝕜 X).Adj p q ↔
      ∃ f ∈ lineDualitySet 𝕜 p, ∀ y ∈ q.submodule, f y = 0 := by
  constructor
  · intro hpq
    have hrep_mem : p.rep ∈ p.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.subset_span rfl
    obtain ⟨hu_mem, hu_norm⟩ := unit_smul_mem_submodule hrep_mem p.rep_ne_zero
    have hu_orth : IsBirkhoffOrthogonal 𝕜 (((‖p.rep‖⁻¹ : ℝ) : 𝕜) • p.rep) q.rep :=
      ((diOrthograph_adj p q).mp hpq).smul_left _
    obtain ⟨f, hf_dual, hfq⟩ := isBirkhoffOrthogonal_iff_exists_dualitySet.mp hu_orth
    refine ⟨f, mem_lineDualitySet_iff_exists_unit_dualitySet.mpr
      ⟨_, hu_mem, hu_norm, hf_dual⟩, ?_⟩
    intro y hy
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hy
    rcases hy with ⟨b, rfl⟩
    rw [map_smul, smul_eq_mul, hfq, mul_zero]
  · rintro ⟨f, hf, hker⟩
    obtain ⟨x, hx_mem, hx_norm, hf_dual⟩ :=
      mem_lineDualitySet_iff_exists_unit_dualitySet.mp hf
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact one_ne_zero)
    have hfq : f q.rep = 0 := hker q.rep (by
      rw [Projectivization.submodule_eq]
      exact Submodule.subset_span rfl)
    have hx_orth : IsBirkhoffOrthogonal 𝕜 x q.rep :=
      isBirkhoffOrthogonal_iff_exists_dualitySet.mpr ⟨f, hf_dual, hfq⟩
    rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hx_mem
    rcases hx_mem with ⟨a, rfl⟩
    have ha : a ≠ 0 := fun ha0 ↦ hx_ne (by simp [ha0])
    exact (diOrthograph_adj p q).mpr ((isBirkhoffOrthogonal_smul_left_iff ha).mp hx_orth)

end LineDualitySet

/-! ### Inner-Product Symmetry and `ℓ^∞₂` Asymmetry Witness -/

section SymmetryAndWitnesses

/-- In an inner product space `H` over `RCLike 𝕜`, adjacency in `diOrthograph 𝕜 H` holds if
and only if the representatives are inner-product orthogonal (`⟪p.rep, q.rep⟫_𝕜 = 0`). -/
theorem diOrthograph_adj_iff_inner_eq_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (p q : ℙ 𝕜 H) :
    (diOrthograph 𝕜 H).Adj p q ↔ ⟪p.rep, q.rep⟫_𝕜 = 0 :=
  isBirkhoffOrthogonal_iff_inner_eq_zero

/-- The di-orthograph `diOrthograph 𝕜 H` of any inner product space over `RCLike 𝕜` is
symmetric. -/
theorem diOrthograph_isSymmetric_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : (diOrthograph 𝕜 H).IsSymmetric := by
  intro p q hpq
  rw [diOrthograph_adj_iff_inner_eq_zero] at hpq ⊢
  rw [← inner_conj_symm, hpq, map_zero]

/-- Over any `RCLike 𝕜`, on `Fin 2 → 𝕜` equipped with the supremum norm, the lines spanned by
`![1, 1]` and `![1, 0]` satisfy `[1, 1] → [1, 0]` in `diOrthograph 𝕜 (Fin 2 → 𝕜)` while
`¬ ([1, 0] → [1, 1])`. -/
theorem diOrthograph_pi_fin_two_adj_and_not_adj (𝕜 : Type*) [RCLike 𝕜] :
    let x : Fin 2 → 𝕜 := ![1, 1]
    let y : Fin 2 → 𝕜 := ![1, 0]
    have hx : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
    have hy : y ≠ 0 := fun h ↦ by simpa [y] using congrFun h 0
    (diOrthograph 𝕜 (Fin 2 → 𝕜)).Adj
        (Projectivization.mk 𝕜 x hx) (Projectivization.mk 𝕜 y hy) ∧
      ¬ (diOrthograph 𝕜 (Fin 2 → 𝕜)).Adj
          (Projectivization.mk 𝕜 y hy) (Projectivization.mk 𝕜 x hx) := by
  intro x y hx hy
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [x]
    · simpa [x] using norm_le_pi_norm x 0
  have hy_norm : ‖y‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [y]
    · simpa [y] using norm_le_pi_norm y 0
  rw [diOrthograph_adj_mk, diOrthograph_adj_mk, isBirkhoffOrthogonal_def,
    isBirkhoffOrthogonal_def]
  refine ⟨fun c ↦ ?_, fun hyx ↦ ?_⟩
  · rw [hx_norm, show (1 : ℝ) = ‖(x + c • y) 1‖ by simp [x, y]]
    exact norm_le_pi_norm (x + c • y) 1
  · have hhalf := hyx (-(1 / 2 : 𝕜))
    rw [hy_norm] at hhalf
    have hle : ‖y + (-(1 / 2 : 𝕜)) • x‖ ≤ (1 : ℝ) / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      · have h0 : (y + (-(1 / 2 : 𝕜)) • x) 0 = ((1 / 2 : ℝ) : 𝕜) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, x, Matrix.cons_val_zero]
          push_cast
          ring
        change ‖(y + (-(1 / 2 : 𝕜)) • x) 0‖ ≤ (1 : ℝ) / 2
        rw [h0, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      · have h1 : (y + (-(1 / 2 : 𝕜)) • x) 1 = ((-((1 : ℝ) / 2) : ℝ) : 𝕜) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, x,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          push_cast
          ring
        change ‖(y + (-(1 / 2 : 𝕜)) • x) 1‖ ≤ (1 : ℝ) / 2
        rw [h1, RCLike.norm_ofReal, abs_neg, abs_of_nonneg (by positivity)]
    linarith

/-- Over any `RCLike 𝕜`, the di-orthograph `diOrthograph 𝕜 (Fin 2 → 𝕜)` of `Fin 2 → 𝕜`
equipped with the supremum norm is not symmetric. -/
theorem not_diOrthograph_isSymmetric_pi_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (diOrthograph 𝕜 (Fin 2 → 𝕜)).IsSymmetric := by
  intro hsymm
  obtain ⟨hadj, hnadj⟩ := diOrthograph_pi_fin_two_adj_and_not_adj 𝕜
  exact hnadj (hsymm hadj)

end SymmetryAndWitnesses

end Papers.arxiv_2109_09414
