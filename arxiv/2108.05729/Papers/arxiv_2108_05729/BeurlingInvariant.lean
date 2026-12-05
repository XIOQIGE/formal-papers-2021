/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Jaydeb Sarkar, "Model spaces
   invariant under composition operators", arXiv:2108.05729, https://arxiv.org/abs/2108.05729,
   DOI: https://doi.org/10.4153/s0008439522000236. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Fourier.HardyComposition
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.PSeries

/-!
# Beurling-Type Invariant Subspaces of Composition Operators

Foundational operator-theoretic and function-theoretic infrastructure for studying invariant and
reducing subspaces of composition operators on the Hardy space $H^2(\mathbb{D})$, formalizing the
preliminaries and Section 2 of P. Muthukumar and Jaydeb Sarkar,
*Model spaces invariant under composition operators* (`arXiv:2108.05729v1`).

## Main declarations

- `Papers.arxiv_2108_05729.operatorLat`, `Papers.arxiv_2108_05729.IsReducingSubspace`,
  `Papers.arxiv_2108_05729.mem_operatorLat_iff_orthogonal_adjoint`,
  `Papers.arxiv_2108_05729.isReducingSubspace_iff_mem_operatorLat_and_adjoint`: the lattice
  $\mathrm{Lat}\, T$ of closed $T$-invariant subspaces of a Hilbert space and reducing subspaces,
  together with orthogonal-adjoint duality.
- `Papers.arxiv_2108_05729.innerDiskFunction`, `Papers.arxiv_2108_05729.beurlingSubspace`,
  `Papers.arxiv_2108_05729.innerModelSpace`,
  `Papers.arxiv_2108_05729.mem_operatorLat_hardyShift_iff`,
  `Papers.arxiv_2108_05729.mem_operatorLat_hardyBackwardShift_iff`: holomorphic disk functions of
  boundary multipliers, Beurling subspaces $\theta H^2(\mathbb{D})$, general inner model spaces
  $\mathcal{Q}_\theta = (\theta H^2(\mathbb{D}))^\perp$, and Beurling's characterizations of
  $\mathrm{Lat}\, M_z$ and $\mathrm{Lat}\, M_z^*$.
- `Papers.arxiv_2108_05729.IsSchurOnDisk`, `Papers.arxiv_2108_05729.IsHardyTwoOnDisk`,
  `Papers.arxiv_2108_05729.isHardyTwoOnDisk_iff_exists_hardySpace`,
  `Papers.arxiv_2108_05729.isBoundedHolomorphicOn_ball_iff_exists_multiplier`,
  `Papers.arxiv_2108_05729.isSchurOnDisk_iff_exists_multiplier_norm_le_one`,
  `Papers.arxiv_2108_05729.HasHolomorphicQuotientIn`,
  `Papers.arxiv_2108_05729.hasHolomorphicQuotientIn_iff_eq_div_off_zeros`: disk function classes
  $\mathcal{S}(\mathbb{D}) \subsetneq H^\infty(\mathbb{D}) \subsetneq H^2(\mathbb{D})$, isometric
  identifications with boundary `TauCeti.HardySpace` and `TauCeti.hardyMultiplierAlgebra`, and
  holomorphic quotient membership on the open unit disk.
- `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_compositionOp_tfae`,
  `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_schur`,
  `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_boundedHolomorphic`,
  `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_hardyTwo`: equivalence between
  $C_\varphi$-invariance of $\theta H^2(\mathbb{D})$ and membership of
  $(\theta \circ \varphi) / \theta$ in $\mathcal{S}(\mathbb{D})$, $H^\infty(\mathbb{D})$, or
  $H^2(\mathbb{D})$.
- `Papers.arxiv_2108_05729.linearFractionalMap`,
  `Papers.arxiv_2108_05729.denom_ne_zero_of_mapsTo_linearFractionalMap_ball`,
  `Papers.arxiv_2108_05729.mapsTo_linearFractionalMap_ball_iff`,
  `Papers.arxiv_2108_05729.differentiableOn_linearFractionalMap_of_mapsTo_ball`: the algebraic
  disk self-map criterion $|b\overline{d} - a\overline{c}| + |ad - bc| \le |d|^2 - |c|^2$ for
  nonconstant linear fractional transformations.

## Source correspondence

- `main.tex` (`arXiv:2108.05729v1`):
  - Section 1 (`\label{Mjay2-sec2}`, lines 164–171, 215):
    `Papers.arxiv_2108_05729.innerDiskFunction`, `Papers.arxiv_2108_05729.beurlingSubspace`,
    `Papers.arxiv_2108_05729.innerModelSpace`, `Papers.arxiv_2108_05729.IsReducingSubspace`.
  - Section 1 (`\label{Mjay2-sec2}`, lines 228–231):
    `Papers.arxiv_2108_05729.linearFractionalMap`,
    `Papers.arxiv_2108_05729.denom_ne_zero_of_mapsTo_linearFractionalMap_ball`,
    `Papers.arxiv_2108_05729.mapsTo_linearFractionalMap_ball_iff`,
    `Papers.arxiv_2108_05729.differentiableOn_linearFractionalMap_of_mapsTo_ball`.
  - Section 2 (`\label{Sec: Beurling type}`, lines 246–261):
    `Papers.arxiv_2108_05729.IsHardyTwoOnDisk`, `Papers.arxiv_2108_05729.IsSchurOnDisk`,
    `Papers.arxiv_2108_05729.operatorLat`,
    `Papers.arxiv_2108_05729.mem_operatorLat_hardyShift_iff`,
    `Papers.arxiv_2108_05729.mem_operatorLat_hardyBackwardShift_iff`.
  - Theorem 2.1 (`\label{main}`, lines 265–285):
    `Papers.arxiv_2108_05729.HasHolomorphicQuotientIn`,
    `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_compositionOp_tfae`,
    `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_schur`,
    `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_boundedHolomorphic`,
    `Papers.arxiv_2108_05729.beurlingSubspace_mem_operatorLat_iff_hardyTwo`,
    `Papers.arxiv_2108_05729.exists_isBoundedHolomorphicOn_not_isSchurOnDisk`,
    `Papers.arxiv_2108_05729.exists_isHardyTwoOnDisk_not_isBoundedHolomorphicOn`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2108_05729

/-! ### Invariant and Reducing Subspaces on Hilbert Spaces -/

section OperatorLat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The lattice $\mathrm{Lat}\, T$ of closed $T$-invariant subspaces of a complex inner product
space $H$. -/
def operatorLat (T : H →L[ℂ] H) : Set (Submodule ℂ H) :=
  {S : Submodule ℂ H | IsClosed (S : Set H) ∧ ∀ x ∈ S, T x ∈ S}

/-- Explicit set-builder formula for `Papers.arxiv_2108_05729.operatorLat`. -/
theorem operatorLat_def (T : H →L[ℂ] H) :
    operatorLat T = {S : Submodule ℂ H | IsClosed (S : Set H) ∧ ∀ x ∈ S, T x ∈ S} := (rfl)

/-- Membership characterization for `Papers.arxiv_2108_05729.operatorLat`. -/
@[simp, grind =]
theorem mem_operatorLat_iff {T : H →L[ℂ] H} {S : Submodule ℂ H} :
    S ∈ operatorLat T ↔ IsClosed (S : Set H) ∧ ∀ x ∈ S, T x ∈ S := Iff.rfl

/-- The zero subspace belongs to $\mathrm{Lat}\, T$ for every bounded linear operator $T$. -/
theorem bot_mem_operatorLat (T : H →L[ℂ] H) : ⊥ ∈ operatorLat T := by
  have hbot : ((⊥ : Submodule ℂ H) : Set H) = {0} := by ext x; simp
  refine ⟨hbot ▸ isClosed_singleton, fun x hx ↦ ?_⟩
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

/-- The ambient space belongs to $\mathrm{Lat}\, T$ for every bounded linear operator $T$. -/
theorem top_mem_operatorLat (T : H →L[ℂ] H) : ⊤ ∈ operatorLat T := by
  have htop : ((⊤ : Submodule ℂ H) : Set H) = Set.univ := by ext x; simp
  exact ⟨htop ▸ isClosed_univ, fun _ _ ↦ Submodule.mem_top⟩

/-- The invariant subspace lattice of the identity operator consists of all closed subspaces. -/
theorem operatorLat_id :
    operatorLat (ContinuousLinearMap.id ℂ H) = {S : Submodule ℂ H | IsClosed (S : Set H)} := by
  ext S; simp

/-- A closed subspace $M \subseteq H$ is *reducing* for $T$ if both $M$ and $M^\perp$ belong to
$\mathrm{Lat}\, T$. -/
def IsReducingSubspace (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop :=
  M ∈ operatorLat T ∧ Mᗮ ∈ operatorLat T

/-- Explicit propositional formula for `Papers.arxiv_2108_05729.IsReducingSubspace`. -/
theorem isReducingSubspace_def (T : H →L[ℂ] H) (M : Submodule ℂ H) :
    IsReducingSubspace T M = (M ∈ operatorLat T ∧ Mᗮ ∈ operatorLat T) := (rfl)

/-- Definitional characterization of `Papers.arxiv_2108_05729.IsReducingSubspace`. -/
@[simp, grind =]
theorem isReducingSubspace_iff {T : H →L[ℂ] H} {M : Submodule ℂ H} :
    IsReducingSubspace T M ↔ M ∈ operatorLat T ∧ Mᗮ ∈ operatorLat T := Iff.rfl

/-- Every closed subspace reduces the identity operator, and conversely any subspace reducing the
identity operator is closed. -/
theorem isReducingSubspace_id {M : Submodule ℂ H} :
    IsReducingSubspace (ContinuousLinearMap.id ℂ H) M ↔ IsClosed (M : Set H) :=
  ⟨fun h ↦ h.1.1, fun hM ↦ ⟨⟨hM, fun _ hx ↦ hx⟩, ⟨M.isClosed_orthogonal, fun _ hx ↦ hx⟩⟩⟩

end OperatorLat

section OperatorLatComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal-adjoint duality for invariant subspaces on a Hilbert space: a closed subspace $S$
is $T$-invariant if and only if $S^\perp$ is $T^*$-invariant. -/
theorem mem_operatorLat_iff_orthogonal_adjoint (T : H →L[ℂ] H) {S : Submodule ℂ H}
    (hS : IsClosed (S : Set H)) :
    S ∈ operatorLat T ↔ Sᗮ ∈ operatorLat T.adjoint := by
  have : CompleteSpace S := hS.completeSpace_coe
  refine ⟨fun ⟨_, hinv⟩ ↦ ⟨S.isClosed_orthogonal, fun y hy ↦ ?_⟩,
    fun ⟨_, hinv⟩ ↦ ⟨hS, fun x hx ↦ ?_⟩⟩
  · rw [Submodule.mem_orthogonal] at hy ⊢
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hy (T x) (hinv x hx)
  · rw [← Submodule.orthogonal_orthogonal S, Submodule.mem_orthogonal]
    intro y hy
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal S _).mp (hinv y hy) x hx)

/-- On a Hilbert space, a closed subspace $M$ reduces $T$ if and only if $M$ is invariant under
both $T$ and $T^*$. -/
theorem isReducingSubspace_iff_mem_operatorLat_and_adjoint (T : H →L[ℂ] H) {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) :
    IsReducingSubspace T M ↔ M ∈ operatorLat T ∧ M ∈ operatorLat T.adjoint := by
  rw [isReducingSubspace_iff, mem_operatorLat_iff_orthogonal_adjoint T.adjoint hM,
    ContinuousLinearMap.adjoint_adjoint]

end OperatorLatComplete

/-! ### Inner Disk Functions, Beurling Subspaces, and Model Spaces -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ y,
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz,
    sub_self]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz a (TauCeti.hardyBasis 0) : TauCeti.HardySpace) : L2T) =ᵐ[μT]
      (a : UnitAddCircle → ℂ) := by
  rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a
      ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
    smul_eq_mul, mul_one]

private lemma toeplitz_one :
    TauCeti.toeplitz (1 : LinfT) = ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  rw [← Subalgebra.coe_one TauCeti.hardyMultiplierAlgebra, ← TauCeti.hardyMultiplierHom_apply,
    map_one, ContinuousLinearMap.one_def]

private lemma toeplitz_mul_of_mem {a b : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz (a * b) = (TauCeti.toeplitz a).comp (TauCeti.toeplitz b) := by
  have hab : a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : TauCeti.hardyMultiplierAlgebra) : LinfT) := rfl
  rw [hab, ← TauCeti.hardyMultiplierHom_apply, map_mul, ContinuousLinearMap.mul_def,
    TauCeti.hardyMultiplierHom_apply, TauCeti.hardyMultiplierHom_apply]

section InnerDiskFunction

/-- The holomorphic disk function on $B(0, 1)$ associated to a boundary symbol
$a \in L^\infty(\mathbb{T})$, defined as the disk function of $T_a e_0 \in H^2(\mathbb{T})$. -/
def innerDiskFunction (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : ℂ → ℂ :=
  (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction

/-- Explicit formula for `Papers.arxiv_2108_05729.innerDiskFunction`. -/
theorem innerDiskFunction_def (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerDiskFunction a = (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction := (rfl)

/-- `innerDiskFunction a` is analytic on the open unit disk $B(0, 1)$. -/
theorem analyticOnNhd_innerDiskFunction (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    AnalyticOnNhd ℂ (innerDiskFunction a) (Metric.ball (0 : ℂ) 1) :=
  (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).analyticOnNhd_diskFunction

/-- `innerDiskFunction a` is complex-differentiable on the open unit disk $B(0, 1)$. -/
theorem differentiableOn_innerDiskFunction (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    DifferentiableOn ℂ (innerDiskFunction a) (Metric.ball (0 : ℂ) 1) :=
  (analyticOnNhd_innerDiskFunction a).differentiableOn

/-- For an analytic multiplier $a \in H^\infty(\mathbb{T})$, the disk function of $T_a f$ on
$B(0, 1)$ is the pointwise product of `innerDiskFunction a` and `f.diskFunction`. -/
theorem diskFunction_toeplitz_eq_innerDiskFunction_mul
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz a f).diskFunction w = innerDiskFunction a w * f.diskFunction w :=
  TauCeti.diskFunction_toeplitz_apply ha f (mem_ball_zero_iff.mp hw)

/-- For $a \in H^\infty(\mathbb{T})$ and $w \in B(0, 1)$, `‖innerDiskFunction a w‖ ≤ ‖a‖`. -/
theorem norm_innerDiskFunction_le
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖innerDiskFunction a w‖ ≤ ‖a‖ :=
  TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le ha hw

/-- The disk function of an inner multiplier has modulus at most $1$ on $B(0, 1)$. -/
theorem norm_innerDiskFunction_le_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖innerDiskFunction θ w‖ ≤ 1 :=
  (norm_innerDiskFunction_le hθ.mem_hardyMultiplierAlgebra hw).trans_eq hθ.norm_eq_one

/-- Two analytic multipliers in $H^\infty(\mathbb{T})$ whose disk functions agree on $B(0, 1)$
are equal. -/
theorem eq_of_eqOn_innerDiskFunction
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra)
    (heq : Set.EqOn (innerDiskFunction a) (innerDiskFunction b) (Metric.ball (0 : ℂ) 1)) :
    a = b :=
  TauCeti.eq_of_eqOn_diskFunction_toeplitz ha hb heq

@[simp]
theorem innerDiskFunction_zero (w : ℂ) :
    innerDiskFunction (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) w = 0 := by
  simp [innerDiskFunction_def]

@[simp]
theorem innerDiskFunction_one (w : ℂ) :
    innerDiskFunction (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) w = 1 := by
  rw [innerDiskFunction_def, toeplitz_one, ContinuousLinearMap.id_apply,
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]

@[simp]
theorem innerDiskFunction_smul (c : ℂ) (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (w : ℂ) :
    innerDiskFunction (c • a) w = c * innerDiskFunction a w := by
  rw [innerDiskFunction_def, map_smul, smul_apply, TauCeti.HardySpace.diskFunction_smul,
    ← innerDiskFunction_def]

/-- Scaling the unit multiplier by $u \in S^1$ gives the constant disk function $u$. -/
theorem innerDiskFunction_circle_smul_one (u : Circle) (w : ℂ) :
    innerDiskFunction ((u : ℂ) • (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) w = u := by
  rw [innerDiskFunction_smul, innerDiskFunction_one, mul_one]

/-- Pointwise multiplicativity of `innerDiskFunction` on $B(0, 1)$ for analytic multipliers
$a, b \in H^\infty(\mathbb{T})$. -/
theorem innerDiskFunction_mul
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (a * b) w = innerDiskFunction a w * innerDiskFunction b w := by
  rw [innerDiskFunction_def, toeplitz_mul_of_mem ha hb, ContinuousLinearMap.comp_apply,
    diskFunction_toeplitz_eq_innerDiskFunction_mul ha _ hw, ← innerDiskFunction_def]

@[simp]
theorem innerDiskFunction_fourierLp_one (w : ℂ) :
    innerDiskFunction (fourierLp (T := 1) ∞ 1) w = w := by
  rw [innerDiskFunction_def, ← TauCeti.hardyShift_def, TauCeti.hardyShift_hardyBasis,
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]

/-- The disk function of the $n$-th Fourier monomial `fourierLp ∞ (n : ℤ)` is $w \mapsto w^n$. -/
theorem innerDiskFunction_fourierLp_natCast (n : ℕ) (w : ℂ) :
    innerDiskFunction (fourierLp (T := 1) ∞ (n : ℤ)) w = w ^ n := by
  rw [innerDiskFunction_def, ← TauCeti.hardyShift_pow, TauCeti.hardyShift_pow_hardyBasis,
    add_zero, TauCeti.HardySpace.diskFunction_hardyBasis]

/-- On $B(0, 1)$, the disk function of a boundary finite Blaschke multiplier coincides with
`Complex.finiteBlaschkeProd`. -/
theorem innerDiskFunction_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (TauCeti.blaschkeBoundaryMultiplier σ hσ) w =
      Complex.finiteBlaschkeProd σ w := by
  rw [innerDiskFunction_def, TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ _
      (mem_ball_zero_iff.mp hw),
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- For $a \in H^\infty(\mathbb{T})$ and $w \in B(0, 1)$, the adjoint Toeplitz operator $T_a^*$
scales the Szegő reproducing kernel $k_w$ by $\overline{\mathrm{innerDiskFunction}\, a\, w}$. -/
theorem adjoint_toeplitz_reproducingKernel_eq
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (ha : a ∈ TauCeti.hardyMultiplierAlgebra)
    (w : Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz a).adjoint (TauCeti.HardySpace.reproducingKernel w) =
      starRingEnd ℂ (innerDiskFunction a w) • TauCeti.HardySpace.reproducingKernel w :=
  TauCeti.adjoint_toeplitz_reproducingKernel ha w

/-- By the maximum modulus principle, if an inner multiplier $\theta$ attains modulus $1$ at an
interior point $w \in B(0, 1)$, then $\theta$ is a unimodular scalar multiple of $1$. -/
theorem eq_circle_smul_one_of_norm_innerDiskFunction_eq_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (hnorm : ‖innerDiskFunction θ w‖ = 1) :
    ∃ u : Circle, θ = (u : ℂ) • 1 := by
  have hmax : IsMaxOn (norm ∘ innerDiskFunction θ) (Metric.ball (0 : ℂ) 1) w := fun z hz ↦ by
    change ‖innerDiskFunction θ z‖ ≤ ‖innerDiskFunction θ w‖
    rw [hnorm]; exact norm_innerDiskFunction_le_one hθ hz
  have hconst := Complex.eq_const_of_exists_max (differentiableOn_innerDiskFunction θ) hw hmax
  let u : Circle := ⟨innerDiskFunction θ w, mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine ⟨u, eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
    (TauCeti.isInnerMultiplier_one.smul_circle u).mem_hardyMultiplierAlgebra fun z hz ↦ ?_⟩
  rw [hconst hz, Function.const_apply, innerDiskFunction_circle_smul_one]

/-- Every inner multiplier has at least one point in $B(0, 1)$ where its disk function is
nonzero. -/
theorem exists_mem_ball_innerDiskFunction_ne_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, innerDiskFunction θ w ≠ 0 := by
  by_contra! hzero
  have h0 : θ = 0 := eq_of_eqOn_innerDiskFunction hθ.mem_hardyMultiplierAlgebra
    (zero_mem TauCeti.hardyMultiplierAlgebra) fun w hw ↦ by
      rw [hzero w hw, innerDiskFunction_zero]
  exact TauCeti.not_isInnerMultiplier_zero (h0 ▸ hθ)

end InnerDiskFunction

section BeurlingAndModelSpaces

/-- The Beurling subspace $\theta H^2(\mathbb{T}) = \mathrm{ran}\, T_\theta$ associated to a
boundary symbol $\theta \in L^\infty(\mathbb{T})$. -/
def beurlingSubspace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ TauCeti.HardySpace :=
  (TauCeti.toeplitz θ).range

/-- Explicit formula for `Papers.arxiv_2108_05729.beurlingSubspace`. -/
theorem beurlingSubspace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    beurlingSubspace θ = (TauCeti.toeplitz θ).range := (rfl)

/-- Membership characterization for `Papers.arxiv_2108_05729.beurlingSubspace`. -/
@[simp, grind =]
theorem mem_beurlingSubspace_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : TauCeti.HardySpace} :
    f ∈ beurlingSubspace θ ↔ ∃ g : TauCeti.HardySpace, TauCeti.toeplitz θ g = f := Iff.rfl

/-- For an inner multiplier $\theta$, the Beurling subspace $\theta H^2$ is closed in
`TauCeti.HardySpace`. -/
theorem isClosed_beurlingSubspace {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) :
    IsClosed (beurlingSubspace θ : Set TauCeti.HardySpace) :=
  TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ

/-- Every Beurling subspace $\theta H^2$ of an inner multiplier $\theta$ belongs to
$\mathrm{Lat}\, M_z$. -/
theorem beurlingSubspace_mem_operatorLat_hardyShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    beurlingSubspace θ ∈ operatorLat TauCeti.hardyShift := by
  refine ⟨isClosed_beurlingSubspace hθ, fun f hf ↦ ?_⟩
  obtain ⟨g, rfl⟩ := mem_beurlingSubspace_iff.mp hf
  have hcomm : Commute (TauCeti.toeplitz θ) TauCeti.hardyShift := by
    rw [TauCeti.hardyShift_def]
    exact (TauCeti.commute_toeplitz_fourierLp_one_iff θ).mpr hθ.mem_hardyMultiplierAlgebra
  refine mem_beurlingSubspace_iff.mpr ⟨TauCeti.hardyShift g, ?_⟩
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using
    DFunLike.congr_fun hcomm.eq g

/-- For an inner multiplier $\theta$, $\theta H^2 = H^2$ if and only if $\theta$ is a unimodular
constant. -/
theorem beurlingSubspace_eq_top_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) :
    beurlingSubspace θ = ⊤ ↔ ∃ u : Circle, θ = (u : ℂ) • 1 := by
  constructor
  · intro htop
    obtain ⟨g, hg⟩ := mem_beurlingSubspace_iff.mp (htop ▸ Submodule.mem_top :
      TauCeti.hardyBasis 0 ∈ beurlingSubspace θ)
    have hgnorm : ‖g‖ = 1 := by
      rw [← TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ g, hg,
        TauCeti.hardyBasis.orthonormal.1 0]
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hmul : innerDiskFunction θ 0 * g.diskFunction 0 = 1 := by
      have := congrArg (fun f : TauCeti.HardySpace ↦ f.diskFunction 0) hg
      rwa [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra g h0_mem,
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero] at this
    have hprod_norm : ‖innerDiskFunction θ 0‖ * ‖g.diskFunction 0‖ = 1 := by
      simpa only [norm_mul, norm_one] using congrArg norm hmul
    have hg0_le : ‖g.diskFunction 0‖ ≤ 1 := by
      simpa [hgnorm] using g.norm_diskFunction_le (w := 0) (by simp)
    have hθ0_le : ‖innerDiskFunction θ 0‖ ≤ 1 := norm_innerDiskFunction_le_one hθ h0_mem
    have hθ0_eq : ‖innerDiskFunction θ 0‖ = 1 := by
      nlinarith [norm_nonneg (innerDiskFunction θ 0), norm_nonneg (g.diskFunction 0)]
    exact eq_circle_smul_one_of_norm_innerDiskFunction_eq_one hθ h0_mem hθ0_eq
  · rintro ⟨u, rfl⟩
    rw [eq_top_iff]
    intro f _
    have hu : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; simp
    refine mem_beurlingSubspace_iff.mpr ⟨(starRingEnd ℂ (u : ℂ)) • f,
      ext_diskFunction fun z hz ↦ ?_⟩
    rw [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra _ hz,
      innerDiskFunction_circle_smul_one, TauCeti.HardySpace.diskFunction_smul, ← mul_assoc,
      hu, one_mul]

/-- The model space $\mathcal{Q}_\theta = H^2 \ominus \theta H^2 = (\theta H^2)^\perp$ associated
to a boundary symbol $\theta \in L^\infty(\mathbb{T})$. -/
def innerModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ TauCeti.HardySpace :=
  (beurlingSubspace θ)ᗮ

/-- Explicit formula for `Papers.arxiv_2108_05729.innerModelSpace`. -/
theorem innerModelSpace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    innerModelSpace θ = (beurlingSubspace θ)ᗮ := (rfl)

/-- Membership characterization for `Papers.arxiv_2108_05729.innerModelSpace`. -/
@[simp, grind =]
theorem mem_innerModelSpace_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : TauCeti.HardySpace} :
    f ∈ innerModelSpace θ ↔ ∀ g : TauCeti.HardySpace, ⟪TauCeti.toeplitz θ g, f⟫_ℂ = 0 := by
  rw [innerModelSpace_def, Submodule.mem_orthogonal]
  exact ⟨fun h g ↦ h _ (mem_beurlingSubspace_iff.mpr ⟨g, rfl⟩),
    fun h _ hu ↦ by obtain ⟨g, rfl⟩ := mem_beurlingSubspace_iff.mp hu; exact h g⟩

/-- Every model space $\mathcal{Q}_\theta$ is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_innerModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed (innerModelSpace θ : Set TauCeti.HardySpace) :=
  (beurlingSubspace θ).isClosed_orthogonal

/-- For an inner multiplier $\theta$, the orthogonal complement of $\mathcal{Q}_\theta$ is the
Beurling subspace $\theta H^2$. -/
theorem orthogonal_innerModelSpace {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) :
    (innerModelSpace θ)ᗮ = beurlingSubspace θ := by
  have : CompleteSpace (beurlingSubspace θ) := (isClosed_beurlingSubspace hθ).completeSpace_coe
  exact Submodule.orthogonal_orthogonal (beurlingSubspace θ)

/-- For a finite Blaschke boundary multiplier, `innerModelSpace` coincides with
`TauCeti.modelSpace`. -/
theorem innerModelSpace_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    innerModelSpace (TauCeti.blaschkeBoundaryMultiplier σ hσ) = TauCeti.modelSpace σ hσ := by
  rw [innerModelSpace_def, beurlingSubspace_def, TauCeti.modelSpace_def]

/-- Every model space $\mathcal{Q}_\theta$ of an inner multiplier $\theta$ belongs to
$\mathrm{Lat}\, M_z^*$. -/
theorem innerModelSpace_mem_operatorLat_hardyBackwardShift
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    innerModelSpace θ ∈ operatorLat TauCeti.hardyBackwardShift := by
  rw [innerModelSpace_def, TauCeti.hardyBackwardShift_def,
    ← mem_operatorLat_iff_orthogonal_adjoint TauCeti.hardyShift (isClosed_beurlingSubspace hθ)]
  exact beurlingSubspace_mem_operatorLat_hardyShift hθ

/-- For an inner multiplier $\theta$, a bounded operator $T$ leaves $\mathcal{Q}_\theta$ invariant
if and only if $T^*$ leaves $\theta H^2$ invariant. -/
theorem innerModelSpace_mem_operatorLat_iff_beurlingSubspace_adjoint
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    innerModelSpace θ ∈ operatorLat T ↔ beurlingSubspace θ ∈ operatorLat T.adjoint := by
  rw [mem_operatorLat_iff_orthogonal_adjoint T (isClosed_innerModelSpace θ),
    orthogonal_innerModelSpace hθ]

/-- For an inner multiplier $\theta$, $\mathcal{Q}_\theta$ reduces $T$ if and only if both
$\mathcal{Q}_\theta$ and $\theta H^2$ belong to $\mathrm{Lat}\, T$. -/
theorem isReducingSubspace_innerModelSpace_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) :
    IsReducingSubspace T (innerModelSpace θ) ↔
      innerModelSpace θ ∈ operatorLat T ∧ beurlingSubspace θ ∈ operatorLat T := by
  rw [isReducingSubspace_iff, orthogonal_innerModelSpace hθ]

/-- For an inner multiplier $\theta$, the constant basis vector $e_0$ belongs to
$\mathcal{Q}_\theta$ if and only if $\theta$ vanishes at the origin. -/
theorem hardyBasis_zero_mem_innerModelSpace_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ) :
    TauCeti.hardyBasis 0 ∈ innerModelSpace θ ↔ innerDiskFunction θ 0 = 0 := by
  have hinner_zero (u : TauCeti.HardySpace) :
      ⟪u, TauCeti.hardyBasis 0⟫_ℂ = starRingEnd ℂ (u.diskFunction 0) := by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr,
      Nat.cast_zero, ← TauCeti.HardySpace.diskFunction_apply_zero]
  rw [mem_innerModelSpace_iff]
  refine ⟨fun h ↦ ?_, fun h0 g ↦ ?_⟩
  · have h0 := h (TauCeti.hardyBasis 0)
    rwa [hinner_zero, map_eq_zero, ← innerDiskFunction_def] at h0
  · rw [hinner_zero, map_eq_zero, diskFunction_toeplitz_eq_innerDiskFunction_mul
      hθ.mem_hardyMultiplierAlgebra g (mem_ball_self zero_lt_one), h0, zero_mul]

/-- For an inner multiplier $\theta$, $\mathcal{Q}_\theta = \{0\}$ if and only if $\theta$ is a
unimodular constant. -/
theorem innerModelSpace_eq_bot_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hθ : TauCeti.IsInnerMultiplier θ) :
    innerModelSpace θ = ⊥ ↔ ∃ u : Circle, θ = (u : ℂ) • 1 := by
  rw [← beurlingSubspace_eq_top_iff hθ]
  exact ⟨fun hbot ↦ by rw [← orthogonal_innerModelSpace hθ, hbot, Submodule.bot_orthogonal_eq_top],
    fun htop ↦ by rw [innerModelSpace_def, htop, Submodule.top_orthogonal_eq_bot]⟩

/-- If an inner multiplier $\theta$ vanishes at $w \in B(0, 1)$, then the Szegő reproducing kernel
$k_w$ lies in the model space $\mathcal{Q}_\theta$. -/
theorem reproducingKernel_mem_innerModelSpace_of_innerDiskFunction_eq_zero
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) (hw : innerDiskFunction θ w = 0) :
    TauCeti.HardySpace.reproducingKernel w ∈ innerModelSpace θ := by
  rw [mem_innerModelSpace_iff]
  intro g
  rw [← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
    diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra g w.2,
    hw, zero_mul, map_zero]

/-- **Beurling's characterization of $\mathrm{Lat}\, M_z$**: a closed subspace $S \subseteq H^2$ is
invariant under the forward shift if and only if $S = \{0\}$ or $S = \theta H^2$ for an inner
multiplier $\theta$. -/
theorem mem_operatorLat_hardyShift_iff {S : Submodule ℂ TauCeti.HardySpace} :
    S ∈ operatorLat TauCeti.hardyShift ↔
      S = ⊥ ∨ ∃ θ, TauCeti.IsInnerMultiplier θ ∧ S = beurlingSubspace θ := by
  refine ⟨fun ⟨hclosed, hinv⟩ ↦ ?_, ?_⟩
  · rcases eq_or_ne S ⊥ with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨θ, hθ, hrange⟩ :=
        TauCeti.exists_isInnerMultiplier_range_eq_of_hardyShift_invariant S hne hclosed hinv
      exact Or.inr ⟨θ, hθ, hrange.symm⟩
  · rintro (rfl | ⟨θ, hθ, rfl⟩)
    · exact bot_mem_operatorLat TauCeti.hardyShift
    · exact beurlingSubspace_mem_operatorLat_hardyShift hθ

/-- **Beurling's characterization of $\mathrm{Lat}\, M_z^*$**: a closed subspace
$Q \subseteq H^2$ is invariant under the backward shift if and only if $Q = H^2$ or
$Q = \mathcal{Q}_\theta$ for an inner multiplier $\theta$. -/
theorem mem_operatorLat_hardyBackwardShift_iff {Q : Submodule ℂ TauCeti.HardySpace} :
    Q ∈ operatorLat TauCeti.hardyBackwardShift ↔
      Q = ⊤ ∨ ∃ θ, TauCeti.IsInnerMultiplier θ ∧ Q = innerModelSpace θ := by
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · have : CompleteSpace Q := hQ.1.completeSpace_coe
    have hQ_orth : Qᗮ ∈ operatorLat TauCeti.hardyShift := by
      have h := (mem_operatorLat_iff_orthogonal_adjoint TauCeti.hardyBackwardShift hQ.1).mp hQ
      rwa [TauCeti.hardyBackwardShift_def, ContinuousLinearMap.adjoint_adjoint] at h
    rcases mem_operatorLat_hardyShift_iff.mp hQ_orth with hbot | ⟨θ, hθ, hrange⟩
    · left; rw [← Submodule.orthogonal_orthogonal Q, hbot, Submodule.bot_orthogonal_eq_top]
    · right; refine ⟨θ, hθ, ?_⟩
      rw [← Submodule.orthogonal_orthogonal Q, hrange, ← innerModelSpace_def]
  · rintro (rfl | ⟨θ, hθ, rfl⟩)
    · exact top_mem_operatorLat TauCeti.hardyBackwardShift
    · exact innerModelSpace_mem_operatorLat_hardyBackwardShift hθ

end BeurlingAndModelSpaces

/-! ### Disk Function Classes $\mathcal{S}(\mathbb{D})$, $H^\infty(\mathbb{D})$, $H^2(\mathbb{D})$
and Holomorphic Quotients -/

section DiskFunctionClasses

/-- A function $\psi : \mathbb{C} \to \mathbb{C}$ belongs to the *Schur class*
$\mathcal{S}(\mathbb{D})$ if it is holomorphic on $B(0, 1)$ and satisfies $\|\psi(z)\| \le 1$ for
all $z \in B(0, 1)$. -/
def IsSchurOnDisk (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1

/-- Explicit propositional formula for `Papers.arxiv_2108_05729.IsSchurOnDisk`. -/
theorem isSchurOnDisk_def (ψ : ℂ → ℂ) :
    IsSchurOnDisk ψ =
      (DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1) := (rfl)

/-- Definitional characterization of `Papers.arxiv_2108_05729.IsSchurOnDisk`. -/
@[simp, grind =]
theorem isSchurOnDisk_iff {ψ : ℂ → ℂ} :
    IsSchurOnDisk ψ ↔
      DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ 1 := Iff.rfl

/-- Every Schur-class function on $B(0, 1)$ is bounded holomorphic on $B(0, 1)$. -/
theorem IsSchurOnDisk.isBoundedHolomorphicOn {ψ : ℂ → ℂ} (hψ : IsSchurOnDisk ψ) :
    Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ :=
  Complex.isBoundedHolomorphicOn_iff.mpr ⟨hψ.1, 1, zero_le_one, hψ.2⟩

/-- A function $\psi : \mathbb{C} \to \mathbb{C}$ belongs to the disk Hardy class
$H^2(\mathbb{D})$ if it is holomorphic on $B(0, 1)$ and its squared circle means on $|z| = r$
are uniformly bounded for $0 \le r < 1$. -/
def IsHardyTwoOnDisk (ψ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 r ≤ M

/-- Explicit propositional formula for `Papers.arxiv_2108_05729.IsHardyTwoOnDisk`. -/
theorem isHardyTwoOnDisk_def (ψ : ℂ → ℂ) :
    IsHardyTwoOnDisk ψ =
      (DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 r ≤ M) := (rfl)

/-- Definitional characterization of `Papers.arxiv_2108_05729.IsHardyTwoOnDisk`. -/
@[simp, grind =]
theorem isHardyTwoOnDisk_iff {ψ : ℂ → ℂ} :
    IsHardyTwoOnDisk ψ ↔
      DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Ico (0 : ℝ) 1,
          Real.circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 r ≤ M := Iff.rfl

private lemma circleAverage_conj_pow_mul_pow {r : ℝ} (m n : ℕ) :
    circleAverage (fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) 0 r =
      if m = n then ((r ^ (2 * n) : ℝ) : ℂ) else 0 := by
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) 0 r]
  have hfun : (fun t : UnitAddCircle ↦
      starRingEnd ℂ (((r : ℂ) * (AddCircle.toCircle t : ℂ) + 0) ^ m) *
        ((r : ℂ) * (AddCircle.toCircle t : ℂ) + 0) ^ n) =
      fun t : UnitAddCircle ↦
        ((r ^ (m + n) : ℝ) : ℂ) * (fourier (T := 1) ((n : ℤ) - (m : ℤ)) t) := by
    funext t
    have htoC : (AddCircle.toCircle (((n : ℤ) - (m : ℤ)) • t) : ℂ) =
        (starRingEnd ℂ (AddCircle.toCircle t : ℂ)) ^ m * (AddCircle.toCircle t : ℂ) ^ n := by
      rw [sub_zsmul, natCast_zsmul, natCast_zsmul, AddCircle.toCircle_add, AddCircle.toCircle_neg,
        AddCircle.toCircle_nsmul, AddCircle.toCircle_nsmul, Circle.coe_mul, Circle.coe_inv_eq_conj,
        Circle.coe_pow, Circle.coe_pow, map_pow, mul_comm]
    rw [fourier_apply, htoC, add_zero, mul_pow, mul_pow, map_mul, map_pow, map_pow, conj_ofReal,
      Complex.ofReal_pow, pow_add]; ring
  rw [hfun, integral_const_mul]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, fourier_zero, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul, mul_one, ↓reduceIte, two_mul]
  · simp only [hmn, ↓reduceIte]
    have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
    have h1 := orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal 0 ((n : ℤ) - (m : ℤ))
    rw [ite_eq_right hne.symm, L2.inner_def] at h1
    have hae : (fun t : UnitAddCircle ↦
        ⟪(fourierBasis (T := 1) 0 : L2T) t,
          (fourierBasis (T := 1) ((n : ℤ) - (m : ℤ)) : L2T) t⟫_ℂ) =ᵐ[μT]
        fun t : UnitAddCircle ↦ fourier (T := 1) ((n : ℤ) - (m : ℤ)) t := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (fourier (T := 1) 0),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT
          (fourier (T := 1) ((n : ℤ) - (m : ℤ)))] with t ht0 ht1
      simp only [coe_fourierBasis, fourierLp, ht0, ht1, fourier_zero]
      rw [RCLike.inner_apply, map_one, mul_one]
    rw [(integral_congr_ae hae).symm.trans h1, mul_zero]

private lemma circleAverage_norm_sq_finset_sum (b : ℕ → ℂ) (N : ℕ) (r : ℝ) :
    circleAverage (fun z : ℂ ↦ ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2) 0 r =
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) := by
  have hint : CircleIntegrable
      (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) 0 r :=
    ContinuousOn.circleIntegrable' (by fun_prop)
  have hre : circleAverage (fun z : ℂ ↦ ‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2) 0 r =
      (circleAverage (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) 0 r).re := by
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using
      Complex.reCLM.circleAverage_comp_comm hint
  have hexp : (fun z : ℂ ↦ ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ)) =
      fun z : ℂ ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n) := by
    funext z
    rw [show ((‖∑ n ∈ Finset.range N, b n * z ^ n‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (∑ m ∈ Finset.range N, b m * z ^ m) *
          (∑ n ∈ Finset.range N, b n * z ^ n) by rw [conj_mul', ofReal_pow],
      map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
  rw [hre, hexp, circleAverage_fun_sum (fun m _ ↦ ContinuousOn.circleIntegrable' (by fun_prop))]
  have hinner : ∀ m ∈ Finset.range N,
      circleAverage (fun z : ℂ ↦ ∑ n ∈ Finset.range N,
        (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n)) 0 r =
      ((‖b m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) := fun m hm ↦ by
    rw [circleAverage_fun_sum (fun n _ ↦ ContinuousOn.circleIntegrable' (by fun_prop))]
    have hterm : ∀ n ∈ Finset.range N,
        circleAverage (fun z : ℂ ↦ (starRingEnd ℂ (b m) * b n) * (starRingEnd ℂ (z ^ m) * z ^ n))
          0 r = if m = n then ((‖b m‖ ^ 2 * r ^ (2 * m) : ℝ) : ℂ) else 0 := fun n _ ↦ by
      have hsmul := circleAverage_fun_smul (a := starRingEnd ℂ (b m) * b n)
        (f := fun z : ℂ ↦ starRingEnd ℂ (z ^ m) * z ^ n) (c := 0) (R := r)
      simp only [smul_eq_mul] at hsmul
      rw [hsmul, circleAverage_conj_pow_mul_pow m n]
      split_ifs with hmn
      · subst hmn; rw [conj_mul']; push_cast; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hm]
  rw [Finset.sum_congr rfl hinner, re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ ofReal_re _

private lemma hasSum_norm_sq_taylor_mul_pow_circleAverage
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖iteratedDeriv n ψ 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n))
      (circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 r) := by
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n ψ 0 / (n.factorial : ℂ)
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  obtain ⟨R, hr'R, hR1⟩ := exists_between hr'1
  have hr'pos : 0 < r' := hr0.trans_lt hrr'
  have hRpos : 0 < R := hr'pos.trans hr'R
  lift r' to ℝ≥0 using hr'pos.le
  lift R to ℝ≥0 using hRpos.le
  have hψ_ps := (hψ.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hRpos
  have h_unif := hψ_ps.tendstoUniformlyOn (r' := r') (by exact_mod_cast hr'R)
  have hpartial_eq (M : ℕ) (z : ℂ) :
      (cauchyPowerSeries ψ 0 R).partialSum M (z - 0) = ∑ n ∈ Finset.range M, b n * z ^ n := by
    rw [FormalMultilinearSeries.partialSum, sub_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : cauchyPowerSeries ψ 0 R n (fun _ ↦ 1) = b n := by
      have hfac := hψ_ps.factorial_smul (1 : ℂ) n
      rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
      simp only [b, nsmul_eq_mul] at hfac ⊢
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm]
      exact hfac
    have h2 := (cauchyPowerSeries ψ 0 R n).map_smul_univ (fun _ : Fin n ↦ z) (fun _ : Fin n ↦ 1)
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at h2
    rw [h2, h1, mul_comm]
  have h_unif_sphere : TendstoUniformlyOn (fun M z ↦ ∑ n ∈ Finset.range M, b n * z ^ n) ψ
      atTop (sphere 0 |r|) := by
    have hsub : sphere (0 : ℂ) |r| ⊆ Metric.ball 0 (r' : ℝ) := by
      rw [abs_of_nonneg hr0]; exact sphere_subset_ball hrr'
    exact ((h_unif.mono hsub).congr <| Eventually.of_forall fun M z _ ↦ by
      simpa only [sub_zero] using hpartial_eq M z).congr_right fun z _ ↦ by
        dsimp only; rw [zero_add]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity),
    show (fun M ↦ ∑ n ∈ Finset.range M, ‖b n‖ ^ 2 * r ^ (2 * n)) =
      fun M ↦ circleAverage (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2) 0 r from
        funext fun M ↦ (circleAverage_norm_sq_finset_sum b M r).symm]
  have hsp_sub : sphere (0 : ℂ) |r| ⊆ Metric.ball 0 1 := by
    rw [abs_of_nonneg hr0]; exact sphere_subset_ball hr1
  have hψ_cont : ContinuousOn ψ (sphere 0 |r|) := hψ.continuousOn.mono hsp_sub
  have hψ2_int : CircleIntegrable (fun z ↦ ‖ψ z‖ ^ 2) 0 r := (hψ_cont.norm.pow 2).circleIntegrable'
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) |r|).exists_bound_of_continuousOn hψ_cont
  have hC0 : 0 ≤ C := (norm_nonneg (ψ (circleMap 0 |r| 0))).trans
    (hC _ (circleMap_mem_sphere 0 (abs_nonneg r) 0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min 1 (ε / (2 * C + 2))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h_unif_sphere δ hδ] with M hM
  have hSM_int : CircleIntegrable (fun z ↦ ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2) 0 r :=
    ContinuousOn.circleIntegrable' (by fun_prop)
  rw [Real.dist_eq, ← circleAverage_fun_sub hSM_int hψ2_int]
  refine abs_circleAverage_le_circleAverage_abs.trans_lt ?_
  have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
      |‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖ψ z‖ ^ 2| ≤ δ * (2 * C + 1) := fun z hz ↦ by
    have hMz : ‖ψ z - ∑ n ∈ Finset.range M, b n * z ^ n‖ < δ := by
      simpa [dist_eq_norm] using hM z hz
    have hfz : ‖ψ z‖ ≤ C := hC z hz
    have hdn : |‖∑ n ∈ Finset.range M, b n * z ^ n‖ - ‖ψ z‖| ≤ δ := by
      rw [abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans hMz.le
    have hsn : ‖∑ n ∈ Finset.range M, b n * z ^ n‖ + ‖ψ z‖ ≤ 2 * C + 1 := by
      have : ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ≤ ‖ψ z‖ + δ := by
        linarith [(le_abs_self _).trans hdn]
      linarith [min_le_left (1 : ℝ) (ε / (2 * C + 2))]
    rw [show ‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖ψ z‖ ^ 2 =
        (‖∑ n ∈ Finset.range M, b n * z ^ n‖ - ‖ψ z‖) *
          (‖∑ n ∈ Finset.range M, b n * z ^ n‖ + ‖ψ z‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul hdn hsn (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ.le
  calc circleAverage (fun z ↦ |‖∑ n ∈ Finset.range M, b n * z ^ n‖ ^ 2 - ‖ψ z‖ ^ 2|) 0 r
      ≤ δ * (2 * C + 1) := circleAverage_mono_on_of_le_circle (hSM_int.sub hψ2_int).fun_abs hpt
    _ ≤ (ε / (2 * C + 2)) * (2 * C + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith

private lemma exists_hardySpace_and_norm_sq_le_of_circleAverage_le
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1)) {M : ℝ}
    (hM : ∀ r ∈ Set.Ico (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖ψ z‖ ^ 2) 0 r ≤ M) :
    ∃ f : TauCeti.HardySpace,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = ψ z) ∧ ‖f‖ ^ 2 ≤ M := by
  let b : ℕ → ℂ := fun n ↦ iteratedDeriv n ψ 0 / (n.factorial : ℂ)
  have hfin (N : ℕ) : ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ M := by
    have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) := by fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    exact (sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity)
      (hasSum_norm_sq_taylor_mul_pow_circleAverage hψ hr0.le hr1)).trans (hM r ⟨hr0.le, hr1⟩)
  have hsum : Summable fun n : ℕ ↦ ‖b n‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨b, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
  let f : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm seq
  refine ⟨f, fun z hz ↦ ?_, ?_⟩
  · rw [TauCeti.HardySpace.diskFunction_def]
    have hcoeff (n : ℕ) : fourierCoeff (f : L2T) (n : ℤ) = b n := by
      rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
    simp_rw [hcoeff]
    simpa only [b, sub_zero, div_eq_inv_mul] using Complex.taylorSeries_eq_on_ball' hz hψ
  · rw [LinearIsometryEquiv.norm_map]
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) seq
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]; exact hsum.tsum_le_of_sum_range_le hfin

private lemma circleAverage_norm_sq_diskFunction_le (f : TauCeti.HardySpace)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖f.diskFunction z‖ ^ 2) 0 r ≤ ‖f‖ ^ 2 := by
  have hcoeff (n : ℕ) :
      iteratedDeriv n f.diskFunction 0 / (n.factorial : ℂ) = TauCeti.hardyBasis.repr f n := by
    have h := TauCeti.HardySpace.inner_genSzegoKernel ⟨0, mem_ball_self zero_lt_one⟩ n f
    have hker : TauCeti.HardySpace.genSzegoKernel ⟨0, mem_ball_self zero_lt_one⟩ n =
        TauCeti.hardyBasis n := by
      apply TauCeti.hardyBasis.repr.injective; ext k
      rw [TauCeti.HardySpace.hardyBasis_repr_genSzegoKernel, HilbertBasis.repr_self,
        lp.single_apply]
      by_cases hkn : k < n
      · rw [ite_eq_left hkn, Pi.single_eq_of_ne (by omega)]
      · by_cases heq : k = n
        · subst heq; simp
        · rw [ite_eq_right hkn, Pi.single_eq_of_ne (by omega), map_zero, zero_pow (by omega),
            mul_zero]
    rw [hker, ← HilbertBasis.repr_apply_apply] at h
    rw [div_eq_inv_mul, ← h]
  have hhas := (hasSum_norm_sq_taylor_mul_pow_circleAverage f.differentiableOn_diskFunction
    hr0 hr1).congr_fun fun n ↦ by rw [hcoeff n]
  have hdom : Summable fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr f)).summable (by norm_num)
  have hnorm : ∑' n : ℕ, ‖TauCeti.hardyBasis.repr f n‖ ^ 2 = ‖f‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
    exact h.symm
  rw [← hhas.tsum_eq, ← hnorm]
  exact hhas.summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ hr0 hr1.le)) hdom

/-- A function $\psi : \mathbb{C} \to \mathbb{C}$ lies in `IsHardyTwoOnDisk` if and only if it
coincides on $B(0, 1)$ with `f.diskFunction` for some boundary vector $f \in H^2(\mathbb{T})$. -/
theorem isHardyTwoOnDisk_iff_exists_hardySpace {ψ : ℂ → ℂ} :
    IsHardyTwoOnDisk ψ ↔
      ∃ f : TauCeti.HardySpace, Set.EqOn f.diskFunction ψ (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun ⟨hψ, M, _, hM⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨f, hf, _⟩ := exists_hardySpace_and_norm_sq_le_of_circleAverage_le hψ hM
    exact ⟨f, hf⟩
  · refine ⟨f.differentiableOn_diskFunction.congr fun z hz ↦ (hf hz).symm,
      ‖f‖ ^ 2, sq_nonneg ‖f‖, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
    rw [Real.circleAverage_congr_sphere (f₂ := fun z ↦ ‖f.diskFunction z‖ ^ 2) fun z hz ↦ by
      dsimp only; rw [hf (sphere_subset_ball hr1 (abs_of_nonneg hr0 ▸ hz))]]
    exact circleAverage_norm_sq_diskFunction_le f hr0 hr1

private lemma exists_multiplier_and_norm_le_of_differentiableOn_norm_le
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hM0 : 0 ≤ M) (hMb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) :
    ∃ a ∈ TauCeti.hardyMultiplierAlgebra,
      ‖a‖ ≤ M ∧ Set.EqOn (innerDiskFunction a) ψ (Metric.ball (0 : ℂ) 1) := by
  have hex (g : TauCeti.HardySpace) :
      ∃ f : TauCeti.HardySpace,
        (∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = ψ z * g.diskFunction z) ∧
          ‖f‖ ≤ M * ‖g‖ := by
    obtain ⟨f, hf, hfnorm⟩ := exists_hardySpace_and_norm_sq_le_of_circleAverage_le
      (hψ.mul g.differentiableOn_diskFunction)
      fun r ⟨hr0, hr1⟩ ↦ by
        have hsp : sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
          rw [abs_of_nonneg hr0]; exact sphere_subset_ball hr1
        have hcont1 : ContinuousOn (fun z ↦ ‖ψ z * g.diskFunction z‖ ^ 2) (sphere 0 |r|) :=
          (((hψ.mul g.differentiableOn_diskFunction).continuousOn.mono hsp).norm).pow 2
        have hcont2 : ContinuousOn (fun z ↦ M ^ 2 * ‖g.diskFunction z‖ ^ 2) (sphere 0 |r|) :=
          continuousOn_const.mul
            (((g.differentiableOn_diskFunction.continuousOn.mono hsp).norm).pow 2)
        calc Real.circleAverage (fun z ↦ ‖ψ z * g.diskFunction z‖ ^ 2) 0 r
            ≤ Real.circleAverage (fun z ↦ M ^ 2 * ‖g.diskFunction z‖ ^ 2) 0 r :=
              circleAverage_mono hcont1.circleIntegrable' hcont2.circleIntegrable' fun z hz ↦ by
                rw [norm_mul, mul_pow]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) (hMb z (hsp hz)) 2) (sq_nonneg _)
          _ = M ^ 2 * Real.circleAverage (fun z ↦ ‖g.diskFunction z‖ ^ 2) 0 r := by
              simpa only [smul_eq_mul] using circleAverage_fun_smul (a := M ^ 2)
                (f := fun z ↦ ‖g.diskFunction z‖ ^ 2) (c := 0) (R := r)
          _ ≤ M ^ 2 * ‖g‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (circleAverage_norm_sq_diskFunction_le g hr0 hr1)
                (sq_nonneg M)
    refine ⟨f, hf, ?_⟩
    have hsq := Real.sqrt_le_sqrt hfnorm
    rwa [Real.sqrt_sq (norm_nonneg f), ← mul_pow,
      Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg g))] at hsq
  choose mulFn hmulFn_eq hmulFn_norm using hex
  let T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    LinearMap.mkContinuous
      { toFun := mulFn
        map_add' := fun x y ↦ ext_diskFunction fun z hz ↦ by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [TauCeti.HardySpace.diskFunction_add _ _ hz1, hmulFn_eq (x + y) z hz,
            hmulFn_eq x z hz, hmulFn_eq y z hz, TauCeti.HardySpace.diskFunction_add _ _ hz1,
            mul_add]
        map_smul' := fun c x ↦ ext_diskFunction fun z hz ↦ by
          rw [RingHom.id_apply, TauCeti.HardySpace.diskFunction_smul, hmulFn_eq (c • x) z hz,
            hmulFn_eq x z hz, TauCeti.HardySpace.diskFunction_smul, mul_left_comm] }
      M hmulFn_norm
  have hcomm : Commute T (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) := by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← TauCeti.hardyShift_def]
    ext1 g; refine ext_diskFunction fun z hz ↦ ?_
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    change (mulFn (TauCeti.hardyShift g)).diskFunction z =
      (TauCeti.hardyShift (mulFn g)).diskFunction z
    rw [hmulFn_eq _ z hz, TauCeti.diskFunction_hardyShift _ hz1,
      TauCeti.diskFunction_hardyShift _ hz1, hmulFn_eq _ z hz, mul_left_comm]
  obtain ⟨⟨a, ha⟩, haT, _⟩ := (TauCeti.existsUnique_toeplitz_eq_iff_commute T).mpr hcomm
  refine ⟨a, ha, ?_, fun z hz ↦ ?_⟩
  · rw [← TauCeti.norm_toeplitz a]
    change ‖TauCeti.toeplitz (⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra)‖ ≤ M
    rw [haT]; exact LinearMap.mkContinuous_norm_le _ hM0 _
  · change (TauCeti.toeplitz (⟨a, ha⟩ : TauCeti.hardyMultiplierAlgebra)
      (TauCeti.hardyBasis 0)).diskFunction z = ψ z
    rw [haT]
    change (mulFn (TauCeti.hardyBasis 0)).diskFunction z = ψ z
    rw [hmulFn_eq _ z hz, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- A function $\psi : \mathbb{C} \to \mathbb{C}$ is bounded holomorphic on $B(0, 1)$ if and only
if it coincides on $B(0, 1)$ with `innerDiskFunction a` for some analytic multiplier
$a \in H^\infty(\mathbb{T})$. -/
theorem isBoundedHolomorphicOn_ball_iff_exists_multiplier {ψ : ℂ → ℂ} :
    Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ ↔
      ∃ a ∈ TauCeti.hardyMultiplierAlgebra,
        Set.EqOn (innerDiskFunction a) ψ (Metric.ball (0 : ℂ) 1) := by
  rw [Complex.isBoundedHolomorphicOn_iff]
  refine ⟨fun ⟨hψ, M, hM0, hMb⟩ ↦ ?_, fun ⟨a, ha, heq⟩ ↦ ?_⟩
  · obtain ⟨a, ha, _, heq⟩ := exists_multiplier_and_norm_le_of_differentiableOn_norm_le hψ hM0 hMb
    exact ⟨a, ha, heq⟩
  · exact ⟨(differentiableOn_innerDiskFunction a).congr fun z hz ↦ (heq hz).symm,
      ‖a‖, norm_nonneg a, fun z hz ↦ heq hz ▸ norm_innerDiskFunction_le ha hz⟩

/-- A function $\psi : \mathbb{C} \to \mathbb{C}$ lies in the Schur class $\mathcal{S}(\mathbb{D})$
if and only if it coincides on $B(0, 1)$ with `innerDiskFunction a` for some
$a \in H^\infty(\mathbb{T})$ with $\|a\| \le 1$. -/
theorem isSchurOnDisk_iff_exists_multiplier_norm_le_one {ψ : ℂ → ℂ} :
    IsSchurOnDisk ψ ↔
      ∃ a ∈ TauCeti.hardyMultiplierAlgebra,
        ‖a‖ ≤ 1 ∧ Set.EqOn (innerDiskFunction a) ψ (Metric.ball (0 : ℂ) 1) := by
  rw [isSchurOnDisk_iff]
  exact ⟨fun ⟨hψ, hMb⟩ ↦ exists_multiplier_and_norm_le_of_differentiableOn_norm_le hψ zero_le_one
    hMb, fun ⟨a, ha, hnorm, heq⟩ ↦
      ⟨(differentiableOn_innerDiskFunction a).congr fun z hz ↦ (heq hz).symm,
        fun z hz ↦ heq hz ▸ (norm_innerDiskFunction_le ha hz).trans hnorm⟩⟩

/-- Every bounded holomorphic function on $B(0, 1)$ belongs to $H^2(\mathbb{D})$. -/
theorem isHardyTwoOnDisk_of_isBoundedHolomorphicOn {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ) :
    IsHardyTwoOnDisk ψ := by
  obtain ⟨a, _, heq⟩ := isBoundedHolomorphicOn_ball_iff_exists_multiplier.mp hψ
  exact isHardyTwoOnDisk_iff_exists_hardySpace.mpr ⟨TauCeti.toeplitz a (TauCeti.hardyBasis 0), heq⟩

/-- Strict inclusion $\mathcal{S}(\mathbb{D}) \subsetneq H^\infty(\mathbb{D})$: there exists a
bounded holomorphic function on $B(0, 1)$ that does not belong to the Schur class. -/
theorem exists_isBoundedHolomorphicOn_not_isSchurOnDisk :
    ∃ ψ : ℂ → ℂ, Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ ∧ ¬ IsSchurOnDisk ψ := by
  refine ⟨fun _ ↦ 2, Complex.isBoundedHolomorphicOn_const _ 2, fun ⟨_, hle⟩ ↦ ?_⟩
  have h := hle 0 (mem_ball_self zero_lt_one)
  norm_num at h

/-- Strict inclusion $H^\infty(\mathbb{D}) \subsetneq H^2(\mathbb{D})$: there exists a function in
$H^2(\mathbb{D})$ that is not bounded holomorphic on $B(0, 1)$. -/
theorem exists_isHardyTwoOnDisk_not_isBoundedHolomorphicOn :
    ∃ ψ : ℂ → ℂ,
      IsHardyTwoOnDisk ψ ∧ ¬ Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ := by
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1)⁻¹
  have hc_sum : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 := by
    have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.mpr one_lt_two
    refine ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ ?_
    have hcn : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    dsimp only [c]
    rw [hcn, norm_inv, Complex.norm_of_nonneg (Nat.cast_nonneg _), inv_pow]
  let seq : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨c, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hc_sum)⟩
  let f : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm seq
  refine ⟨f.diskFunction, isHardyTwoOnDisk_iff_exists_hardySpace.mpr ⟨f, Set.eqOn_refl _ _⟩,
    fun hbdd ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := hbdd.exists_norm_le
  have hharm_bdd (N : ℕ) : ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤ M := by
    have hcont : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * r ^ n := by
      fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * r ^ n)
        (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹)) := by
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
    have hsum_r : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * r ^ n :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_of_le_one_left (pow_nonneg hr0.le n)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg' (α := ℝ) n])))
        (summable_geometric_of_lt_one hr0.le hr1)
    have hval : f.diskFunction (r : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * r ^ n : ℝ) : ℂ) := by
      rw [TauCeti.HardySpace.diskFunction_def, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hfc : fourierCoeff (f : L2T) (n : ℤ) = c n := by
        rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
      rw [hfc]; dsimp only [c]; push_cast; rfl
    calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ * r ^ n
        ≤ ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * r ^ n :=
          sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity) hsum_r.hasSum
      _ = ‖f.diskFunction (r : ℂ)‖ := by
          rw [hval, Complex.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
      _ ≤ M := hM (r : ℂ) hr_ball
  have hsum_harm : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ))⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      summable_of_sum_range_le (fun _ ↦ by positivity) hharm_bdd
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum_harm)

/-- Holomorphic quotient membership on the open unit disk: `HasHolomorphicQuotientIn P F G` means
there exists a function $\psi : \mathbb{C} \to \mathbb{C}$ satisfying `P ψ` such that
$F(z) = G(z) \psi(z)$ for all $z \in B(0, 1)$, avoiding division-by-zero artifacts at the zeros of
$G$. -/
def HasHolomorphicQuotientIn (P : (ℂ → ℂ) → Prop) (F G : ℂ → ℂ) : Prop :=
  ∃ ψ : ℂ → ℂ, P ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = G z * ψ z

/-- Explicit propositional formula for `Papers.arxiv_2108_05729.HasHolomorphicQuotientIn`. -/
theorem hasHolomorphicQuotientIn_def (P : (ℂ → ℂ) → Prop) (F G : ℂ → ℂ) :
    HasHolomorphicQuotientIn P F G =
      (∃ ψ : ℂ → ℂ, P ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = G z * ψ z) := (rfl)

/-- Definitional characterization of `Papers.arxiv_2108_05729.HasHolomorphicQuotientIn`. -/
@[simp, grind =]
theorem hasHolomorphicQuotientIn_iff {P : (ℂ → ℂ) → Prop} {F G : ℂ → ℂ} :
    HasHolomorphicQuotientIn P F G ↔
      ∃ ψ : ℂ → ℂ, P ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = G z * ψ z := Iff.rfl

/-- By the principle of isolated zeros and continuity on $B(0, 1)$, if $G$ is analytic and not
identically zero on $B(0, 1)$, $F$ is continuous on $B(0, 1)$, and every $\psi$ satisfying $P$ is
continuous on $B(0, 1)$, then `HasHolomorphicQuotientIn P F G` is equivalent to the existence of
$\psi$ satisfying $P$ with $\psi(z) = F(z) / G(z)$ off the zero set of $G$. -/
theorem hasHolomorphicQuotientIn_iff_eq_div_off_zeros
    {P : (ℂ → ℂ) → Prop} {F G : ℂ → ℂ}
    (hF_cont : ContinuousOn F (Metric.ball (0 : ℂ) 1))
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1))
    (hG_ne : ∃ w ∈ Metric.ball (0 : ℂ) 1, G w ≠ 0)
    (hP_cont : ∀ ψ, P ψ → ContinuousOn ψ (Metric.ball (0 : ℂ) 1)) :
    HasHolomorphicQuotientIn P F G ↔
      ∃ ψ : ℂ → ℂ, P ψ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ≠ 0 → ψ z = F z / G z := by
  refine ⟨fun ⟨ψ, hP, heq⟩ ↦ ⟨ψ, hP, fun z hz hGz ↦ by rw [heq z hz, mul_div_cancel_left₀ _ hGz]⟩,
    fun ⟨ψ, hP, hdiv⟩ ↦ ⟨ψ, hP, fun z hz ↦ ?_⟩⟩
  rcases (hG_an z hz).eventually_eq_zero_or_eventually_ne_zero with hG_zero | hG_punc
  · obtain ⟨w, hw, hGw⟩ := hG_ne
    exact False.elim <| hGw <|
      hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
        hz hG_zero hw
  · have h_eq : F =ᶠ[𝓝[≠] z] fun u ↦ G u * ψ u := by
      filter_upwards [hG_punc,
        eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds hz)] with u hGu hu
      rw [hdiv u hu hGu, mul_div_cancel₀ _ hGu]
    have hF_lim : Tendsto F (𝓝[≠] z) (𝓝 (F z)) :=
      (hF_cont.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds
    have hGψ_lim : Tendsto (fun u ↦ G u * ψ u) (𝓝[≠] z) (𝓝 (G z * ψ z)) :=
      ((hG_an z hz).continuousAt.mul
        ((hP_cont ψ hP).continuousAt (isOpen_ball.mem_nhds hz))).tendsto.mono_left
          nhdsWithin_le_nhds
    exact tendsto_nhds_unique hF_lim (hGψ_lim.congr' h_eq.symm)

end DiskFunctionClasses

/-! ### Beurling-Type Invariant Subspaces of Composition Operators -/

section MainBeurlingComposition

/-- For an inner multiplier $\theta$ and a holomorphic self-map $\varphi$ of $B(0, 1)$, the
following are equivalent:
1. $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$;
2. $(\theta \circ \varphi) / \theta \in \mathcal{S}(\mathbb{D})$;
3. $(\theta \circ \varphi) / \theta \in H^\infty(\mathbb{D})$;
4. $(\theta \circ \varphi) / \theta \in H^2(\mathbb{D})$. -/
theorem beurlingSubspace_mem_operatorLat_compositionOp_tfae
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    List.TFAE
      [ beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps),
        HasHolomorphicQuotientIn IsSchurOnDisk (innerDiskFunction θ ∘ φ) (innerDiskFunction θ),
        HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
          (innerDiskFunction θ ∘ φ) (innerDiskFunction θ),
        HasHolomorphicQuotientIn IsHardyTwoOnDisk
          (innerDiskFunction θ ∘ φ) (innerDiskFunction θ) ] := by
  tfae_have 1 → 4 := fun hlat ↦ by
    have hmem : TauCeti.toeplitz θ (TauCeti.hardyBasis 0) ∈ beurlingSubspace θ :=
      mem_beurlingSubspace_iff.mpr ⟨TauCeti.hardyBasis 0, rfl⟩
    obtain ⟨g, hg⟩ := mem_beurlingSubspace_iff.mp (hlat.2 _ hmem)
    refine ⟨g.diskFunction, isHardyTwoOnDisk_iff_exists_hardySpace.mpr ⟨g, Set.eqOn_refl _ _⟩,
      fun z hz ↦ ?_⟩
    have h := congrArg (fun f : TauCeti.HardySpace ↦ f.diskFunction z) hg.symm
    rwa [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz, ← innerDiskFunction_def,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra g hz] at h
  tfae_have 4 → 2 := fun ⟨ψ, hψ_h2, hquot⟩ ↦ by
    obtain ⟨g, hg_eq⟩ := isHardyTwoOnDisk_iff_exists_hardySpace.mp hψ_h2
    let h : TauCeti.HardySpace :=
      TauCeti.HardySpace.compositionOp φ hφdiff hφmaps (TauCeti.toeplitz θ (TauCeti.hardyBasis 0))
    have hh_schur : IsSchurOnDisk h.diskFunction :=
      ⟨h.differentiableOn_diskFunction, fun z hz ↦ by
        rw [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz,
          ← innerDiskFunction_def]
        exact norm_innerDiskFunction_le_one hθ (hφmaps hz)⟩
    obtain ⟨b, hb_alg, hb_norm, hb_eq⟩ :=
      isSchurOnDisk_iff_exists_multiplier_norm_le_one.mp hh_schur
    have h_eq_tb : h = TauCeti.toeplitz b (TauCeti.hardyBasis 0) :=
      ext_diskFunction fun z hz ↦ (hb_eq hz).symm
    have h_eq_tθg : TauCeti.toeplitz θ g = h := ext_diskFunction fun z hz ↦ by
      rw [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra g hz,
        hg_eq hz, ← hquot z hz, Function.comp_apply, innerDiskFunction_def,
        TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz]
    have h_l2 : ((TauCeti.toeplitz θ g : TauCeti.HardySpace) : L2T) =
        ((TauCeti.toeplitz b (TauCeti.hardyBasis 0) : TauCeti.HardySpace) : L2T) :=
      congrArg Subtype.val (h_eq_tθg.trans h_eq_tb)
    have hb_ae_le : ∀ᵐ t ∂μT, ‖b t‖ ≤ 1 :=
      (Lp.ae_norm_le_norm_top b).mono fun t ht ↦ ht.trans hb_norm
    have hg_ae_le : ∀ᵐ t ∂μT, ‖(g : L2T) t‖ ≤ 1 := by
      have hθg_ae : ((TauCeti.toeplitz θ g : TauCeti.HardySpace) : L2T) =ᵐ[μT]
          fun t ↦ θ t * (g : L2T) t := by
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra]
        exact (Lp.multiplicationOperator_ae θ (g : L2T)).mono fun _ ht ↦
          ht.trans (smul_eq_mul _ _)
      have h_eq_ae : (fun t ↦ θ t * (g : L2T) t) =ᵐ[μT] (b : UnitAddCircle → ℂ) :=
        hθg_ae.symm.trans (h_l2 ▸ coe_toeplitz_hardyBasis_zero_ae hb_alg)
      filter_upwards [h_eq_ae, hθ.ae_norm_eq_one, hb_ae_le] with t heq hθ1 hb1
      have hnorm_eq : ‖(g : L2T) t‖ = ‖b t‖ := by
        simpa [norm_mul, hθ1] using congrArg norm heq
      exact hnorm_eq.trans_le hb1
    have hmem_inf : MemLp ((g : L2T) : UnitAddCircle → ℂ) ∞ μT :=
      memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 hg_ae_le
    let a : LinfT := hmem_inf.toLp ((g : L2T) : UnitAddCircle → ℂ)
    have ha_alg : a ∈ TauCeti.hardyMultiplierAlgebra :=
      (TauCeti.mem_hardyMultiplierAlgebra_iff a).mpr fun n hn ↦ by
        rw [fourierCoeff_congr_ae hmem_inf.coeFn_toLp]
        exact TauCeti.HardySpace.fourierCoeff_eq_zero g hn
    have ha_norm : ‖a‖ ≤ 1 := Lp.norm_top_le_of_ae_bound zero_le_one (by
      filter_upwards [hmem_inf.coeFn_toLp, hg_ae_le] with t ht1 ht2
      rwa [ht1])
    have ha_eq_g : TauCeti.toeplitz a (TauCeti.hardyBasis 0) = g := Subtype.ext <| Lp.ext <| by
      filter_upwards [coe_toeplitz_hardyBasis_zero_ae ha_alg, hmem_inf.coeFn_toLp] with t ht1 ht2
      exact ht1.trans ht2
    refine ⟨ψ, isSchurOnDisk_iff_exists_multiplier_norm_le_one.mpr ⟨a, ha_alg, ha_norm, ?_⟩, hquot⟩
    intro z hz
    rw [innerDiskFunction_def, ha_eq_g]
    exact hg_eq hz
  tfae_have 2 → 3 := fun ⟨ψ, hψ, hquot⟩ ↦ ⟨ψ, hψ.isBoundedHolomorphicOn, hquot⟩
  tfae_have 3 → 4 := fun ⟨ψ, hψ, hquot⟩ ↦ ⟨ψ, isHardyTwoOnDisk_of_isBoundedHolomorphicOn hψ, hquot⟩
  tfae_have 2 → 1 := fun ⟨ψ, hψ, hquot⟩ ↦ by
    obtain ⟨a, ha_alg, _, ha_eq⟩ := isSchurOnDisk_iff_exists_multiplier_norm_le_one.mp hψ
    refine ⟨isClosed_beurlingSubspace hθ, fun x hx ↦ ?_⟩
    obtain ⟨f, rfl⟩ := mem_beurlingSubspace_iff.mp hx
    refine mem_beurlingSubspace_iff.mpr
      ⟨TauCeti.toeplitz a (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps f),
        ext_diskFunction fun z hz ↦ ?_⟩
    rw [diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul ha_alg _ hz,
      TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz,
      TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz,
      diskFunction_toeplitz_eq_innerDiskFunction_mul hθ.mem_hardyMultiplierAlgebra f (hφmaps hz),
      ha_eq hz, ← mul_assoc, ← hquot z hz, Function.comp_apply]
  tfae_finish

/-- $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta \circ \varphi) / \theta \in \mathcal{S}(\mathbb{D})$. -/
theorem beurlingSubspace_mem_operatorLat_iff_schur
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      HasHolomorphicQuotientIn IsSchurOnDisk (innerDiskFunction θ ∘ φ) (innerDiskFunction θ) :=
  (beurlingSubspace_mem_operatorLat_compositionOp_tfae hθ hφdiff hφmaps).out 1 2

/-- $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta \circ \varphi) / \theta \in H^\infty(\mathbb{D})$. -/
theorem beurlingSubspace_mem_operatorLat_iff_boundedHolomorphic
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      HasHolomorphicQuotientIn (Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1))
        (innerDiskFunction θ ∘ φ) (innerDiskFunction θ) :=
  (beurlingSubspace_mem_operatorLat_compositionOp_tfae hθ hφdiff hφmaps).out 1 3

/-- $\theta H^2(\mathbb{D}) \in \mathrm{Lat}\, C_\varphi$ if and only if
$(\theta \circ \varphi) / \theta \in H^2(\mathbb{D})$. -/
theorem beurlingSubspace_mem_operatorLat_iff_hardyTwo
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : TauCeti.IsInnerMultiplier θ)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    beurlingSubspace θ ∈ operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      HasHolomorphicQuotientIn IsHardyTwoOnDisk
        (innerDiskFunction θ ∘ φ) (innerDiskFunction θ) :=
  (beurlingSubspace_mem_operatorLat_compositionOp_tfae hθ hφdiff hφmaps).out 1 4

end MainBeurlingComposition

/-! ### Linear Fractional Self-Maps of the Open Unit Disk -/

section LinearFractionalMap

private def invAddTwoSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

private lemma invAddTwoSeq_pos (n : ℕ) : 0 < invAddTwoSeq n := by
  dsimp [invAddTwoSeq]; positivity

private lemma invAddTwoSeq_lt_one (n : ℕ) : invAddTwoSeq n < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg' (α := ℝ) n])

private lemma tendsto_invAddTwoSeq : Tendsto invAddTwoSeq atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun n ↦ by simp only [invAddTwoSeq, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

/-- The planar linear fractional transformation $z \mapsto (a z + b) / (c z + d)$. -/
def linearFractionalMap (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

/-- Explicit function-level formula for `Papers.arxiv_2108_05729.linearFractionalMap`. -/
theorem linearFractionalMap_def (a b c d : ℂ) :
    linearFractionalMap a b c d = fun z ↦ (a * z + b) / (c * z + d) := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2108_05729.linearFractionalMap`. -/
@[simp, grind =]
theorem linearFractionalMap_apply (a b c d z : ℂ) :
    linearFractionalMap a b c d z = (a * z + b) / (c * z + d) := (rfl)

/-- A nondegenerate linear fractional transformation ($ad - bc \ne 0$) mapping $B(0, 1)$ into
$B(0, 1)$ has no poles in the closed unit disk $\overline{B}(0, 1)$. -/
theorem denom_ne_zero_of_mapsTo_linearFractionalMap_ball {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, c * z + d ≠ 0 := by
  intro z₀ hz₀ hden₀
  have hc_ne : c ≠ 0 := fun hc0 ↦ hdet (by simp [hc0, show d = 0 by simpa [hc0] using hden₀])
  have hnum_ne : a * z₀ + b ≠ 0 := fun hnum₀ ↦ hdet <| by
    have h : c * (a * z₀ + b) - a * (c * z₀ + d) = -(a * d - b * c) := by ring
    rw [hnum₀, hden₀, mul_zero, mul_zero, sub_zero, eq_comm, neg_eq_zero] at h
    exact h
  let u : ℕ → ℂ := fun n ↦
    if z₀ = 0 then (invAddTwoSeq n : ℂ) else ((1 - invAddTwoSeq n : ℝ) : ℂ) * z₀
  have hu_ball (n : ℕ) : u n ∈ Metric.ball (0 : ℂ) 1 := by
    dsimp only [u]; split_ifs with hz0
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg (invAddTwoSeq_pos n).le]
      exact invAddTwoSeq_lt_one n
    · rw [mem_ball_zero_iff, norm_mul,
        Complex.norm_of_nonneg (sub_pos.mpr (invAddTwoSeq_lt_one n)).le]
      calc (1 - invAddTwoSeq n) * ‖z₀‖
          ≤ (1 - invAddTwoSeq n) * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz₀)
              (sub_pos.mpr (invAddTwoSeq_lt_one n)).le
        _ < 1 := by linarith [invAddTwoSeq_pos n]
  have hu_ne (n : ℕ) : u n ≠ z₀ := by
    dsimp only [u]; split_ifs with hz0
    · rw [hz0]; exact Complex.ofReal_ne_zero.mpr (invAddTwoSeq_pos n).ne'
    · intro heq
      have h1 : (((1 - invAddTwoSeq n : ℝ) : ℂ) - 1) * z₀ = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith [invAddTwoSeq_pos n, Complex.ofReal_injective (sub_eq_zero.mp h2)]
      · exact hz0 h2
  have hu_lim : Tendsto u atTop (𝓝 z₀) := by
    dsimp only [u]; split_ifs with hz0
    · rw [hz0]; exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_invAddTwoSeq
    · have hsub : Tendsto (fun n ↦ 1 - invAddTwoSeq n) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_invAddTwoSeq
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).comp hsub).mul_const z₀
  have hineq (n : ℕ) : ‖a * u n + b‖ ≤ ‖c * u n + d‖ := by
    have hden_ne : c * u n + d ≠ 0 := by
      rw [show c * u n + d = c * (u n - z₀) + (c * z₀ + d) by ring, hden₀, add_zero]
      exact mul_ne_zero hc_ne (sub_ne_zero.mpr (hu_ne n))
    have hlt : ‖(a * u n + b) / (c * u n + d)‖ < 1 := mem_ball_zero_iff.mp (hmaps (hu_ball n))
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)] at hlt
    exact hlt.le
  have hle0 : ‖a * z₀ + b‖ ≤ ‖c * z₀ + d‖ :=
    le_of_tendsto_of_tendsto
      (((continuous_const.mul continuous_id).add continuous_const).norm.tendsto z₀ |>.comp hu_lim)
      (((continuous_const.mul continuous_id).add continuous_const).norm.tendsto z₀ |>.comp hu_lim)
      (Eventually.of_forall hineq)
  rw [hden₀, norm_zero] at hle0
  exact hnum_ne (norm_le_zero_iff.mp hle0)

private lemma norm_sq_conj_linear_sub (c d z : ℂ) :
    ‖starRingEnd ℂ d * z + starRingEnd ℂ c‖ ^ 2 - ‖c * z + d‖ ^ 2 =
      -(1 - ‖z‖ ^ 2) * (‖d‖ ^ 2 - ‖c‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma linearFractionalMap_sub_center (a b : ℂ) {c d z : ℂ}
    (hΔ : (‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) ≠ 0) (hden : c * z + d ≠ 0) :
    linearFractionalMap a b c d z -
        (b * starRingEnd ℂ d - a * starRingEnd ℂ c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) =
      ((a * d - b * c) * (starRingEnd ℂ d * z + starRingEnd ℂ c)) /
        (((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * (c * z + d)) := by
  have hΔc : ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hΔ_eq : ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) = d * starRingEnd ℂ d - c * starRingEnd ℂ c := by
    rw [Complex.mul_conj', Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_pow]
  rw [linearFractionalMap_apply, div_sub_div _ _ hden hΔc,
    div_eq_div_iff (mul_ne_zero hden hΔc) (mul_ne_zero hΔc hden), hΔ_eq]
  ring

/-- A nondegenerate linear fractional transformation $\varphi(z) = (az + b)/(cz + d)$
($ad - bc \ne 0$) maps $B(0, 1)$ into $B(0, 1)$ if and only if
$\|b\overline{d} - a\overline{c}\| + \|ad - bc\| \le \|d\|^2 - \|c\|^2$. -/
theorem mapsTo_linearFractionalMap_ball_iff {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) ↔
      ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  let A : ℂ := b * starRingEnd ℂ d - a * starRingEnd ℂ c
  let B : ℂ := a * d - b * c
  let Δ : ℝ := ‖d‖ ^ 2 - ‖c‖ ^ 2
  change Set.MapsTo (linearFractionalMap a b c d) (Metric.ball 0 1) (Metric.ball 0 1) ↔
    ‖A‖ + ‖B‖ ≤ Δ
  constructor
  · intro hmaps
    have hden_cl := denom_ne_zero_of_mapsTo_linearFractionalMap_ball hdet hmaps
    have hcd : ‖c‖ < ‖d‖ := by
      by_cases hc0 : c = 0
      · rw [hc0, norm_zero]
        exact norm_pos_iff.mpr (by simpa [hc0] using hden_cl 0 (mem_closedBall_self zero_le_one))
      · by_contra! hle
        exact hden_cl (-d / c) (by
          rw [mem_closedBall_zero_iff, norm_div, norm_neg]
          exact (div_le_one (norm_pos_iff.mpr hc0)).mpr hle)
          (by rw [mul_div_cancel₀ _ hc0, neg_add_cancel])
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; nlinarith [norm_nonneg c, norm_nonneg d]
    have hsphere_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖linearFractionalMap a b c d ζ‖ ≤ 1 := by
      intro ζ hζ
      have hsub : Tendsto (fun n ↦ 1 - invAddTwoSeq n) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_invAddTwoSeq
      have hζ_lim : Tendsto (fun n ↦ ((1 - invAddTwoSeq n : ℝ) : ℂ) * ζ) atTop (𝓝 ζ) := by
        simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
          ((Complex.continuous_ofReal.tendsto 1).comp hsub).mul_const ζ
      have hcont : ContinuousAt (linearFractionalMap a b c d) ζ :=
        ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
          (hden_cl ζ (sphere_subset_closedBall hζ))
      refine le_of_tendsto (hcont.norm.tendsto.comp hζ_lim) (Eventually.of_forall fun n ↦ ?_)
      refine (mem_ball_zero_iff.mp (hmaps ?_)).le
      rw [mem_ball_zero_iff, norm_mul, mem_sphere_zero_iff_norm.mp hζ, mul_one,
        Complex.norm_of_nonneg (sub_pos.mpr (invAddTwoSeq_lt_one n)).le]
      linarith [invAddTwoSeq_pos n]
    by_cases hA : A = 0
    · have h1_mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      have hden1 : c * 1 + d ≠ 0 := hden_cl 1 (sphere_subset_closedBall h1_mem)
      have hsub1 := linearFractionalMap_sub_center a b hΔ_pos.ne' hden1
      change linearFractionalMap a b c d 1 - A / (Δ : ℂ) =
        (B * (starRingEnd ℂ d * 1 + starRingEnd ℂ c)) / ((Δ : ℂ) * (c * 1 + d)) at hsub1
      rw [hA, zero_div, sub_zero] at hsub1
      have hnorm_eq : ‖starRingEnd ℂ d * 1 + starRingEnd ℂ c‖ = ‖c * 1 + d‖ := by
        rw [mul_one, mul_one, ← map_add, Complex.norm_conj, add_comm]
      have hle1 := hsphere_le 1 h1_mem
      rw [hsub1, norm_div, norm_mul, norm_mul, hnorm_eq, Complex.norm_of_nonneg hΔ_pos.le,
        mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hden1), div_le_one hΔ_pos] at hle1
      simpa [hA] using hle1
    · let η : ℂ := (A / (‖A‖ : ℂ)) * ((‖B‖ : ℂ) / B)
      have hη_norm : ‖η‖ = 1 := by
        dsimp only [η]
        rw [norm_mul, norm_div, norm_div, Complex.norm_of_nonneg (norm_nonneg A),
          Complex.norm_of_nonneg (norm_nonneg B), div_self (norm_ne_zero_iff.mpr hA),
          div_self (norm_ne_zero_iff.mpr hdet), mul_one]
      have hη_den : starRingEnd ℂ d - η * c ≠ 0 := fun h0 ↦ by
        have hd_eq : ‖starRingEnd ℂ d‖ = ‖η * c‖ := congrArg norm (sub_eq_zero.mp h0)
        rw [Complex.norm_conj, norm_mul, hη_norm, one_mul] at hd_eq
        exact hcd.ne' hd_eq
      let ζ : ℂ := (η * d - starRingEnd ℂ c) / (starRingEnd ℂ d - η * c)
      have hζ_sphere : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; dsimp only [ζ]
        have hη_conj : η * starRingEnd ℂ η = 1 := by rw [Complex.mul_conj', hη_norm]; simp
        have hnum_eq : η * d - starRingEnd ℂ c = η * starRingEnd ℂ (starRingEnd ℂ d - η * c) := by
          rw [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_sub,
            ← mul_assoc, hη_conj, one_mul]
        rw [norm_div, hnum_eq, norm_mul, Complex.norm_conj, hη_norm, one_mul,
          div_self (norm_ne_zero_iff.mpr hη_den)]
      have hden_ζ : c * ζ + d ≠ 0 := hden_cl ζ (sphere_subset_closedBall hζ_sphere)
      have hquot_ζ : (starRingEnd ℂ d * ζ + starRingEnd ℂ c) / (c * ζ + d) = η := by
        rw [div_eq_iff hden_ζ]
        linear_combination (mul_div_cancel₀ (η * d - starRingEnd ℂ c) hη_den)
      have hsub_ζ := linearFractionalMap_sub_center a b hΔ_pos.ne' hden_ζ
      change linearFractionalMap a b c d ζ - A / (Δ : ℂ) =
        (B * (starRingEnd ℂ d * ζ + starRingEnd ℂ c)) / ((Δ : ℂ) * (c * ζ + d)) at hsub_ζ
      have hBη : B * η = ((‖B‖ / ‖A‖ : ℝ) : ℂ) * A := by
        dsimp only [η]
        have hA_ne : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
        have hB_ne : B ≠ 0 := hdet
        push_cast; field_simp [hA_ne, hB_ne]
      have hval_ζ : linearFractionalMap a b c d ζ =
          (((‖A‖ + ‖B‖) / Δ : ℝ) : ℂ) * (A / (‖A‖ : ℂ)) := by
        rw [(div_mul_div_comm _ _ _ _).symm, hquot_ζ, div_mul_eq_mul_div, hBη,
          sub_eq_iff_eq_add] at hsub_ζ
        rw [hsub_ζ]
        have hA_ne : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
        have hΔ_ne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
        push_cast; field_simp [hA_ne, hΔ_ne]; ring
      have hle_ζ := hsphere_le ζ hζ_sphere
      rw [hval_ζ, norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg A),
        div_self (norm_ne_zero_iff.mpr hA), mul_one,
        Complex.norm_of_nonneg (div_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B)) hΔ_pos.le),
        div_le_one hΔ_pos] at hle_ζ
      exact hle_ζ
  · intro hineq z hz
    have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hdet
    have hΔ_pos : 0 < Δ := by linarith [norm_nonneg A]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hcd : ‖c‖ < ‖d‖ := by
      by_contra! hle
      have : Δ ≤ 0 := by dsimp [Δ]; nlinarith [norm_nonneg c, norm_nonneg d]
      linarith
    have hden : c * z + d ≠ 0 := fun h0 ↦ by
      have hd_eq : ‖d‖ = ‖c * z‖ := by rw [show d = -(c * z) by linear_combination h0, norm_neg]
      rw [norm_mul] at hd_eq
      nlinarith [norm_nonneg c, norm_nonneg z]
    have hratio_lt : ‖starRingEnd ℂ d * z + starRingEnd ℂ c‖ < ‖c * z + d‖ := by
      have hdiff := norm_sq_conj_linear_sub c d z
      have hpos : 0 < (1 - ‖z‖ ^ 2) * Δ := mul_pos (by nlinarith [norm_nonneg z]) hΔ_pos
      nlinarith [norm_nonneg (starRingEnd ℂ d * z + starRingEnd ℂ c), norm_nonneg (c * z + d)]
    have hsub := linearFractionalMap_sub_center a b hΔ_pos.ne' hden
    change linearFractionalMap a b c d z - A / (Δ : ℂ) =
      (B * (starRingEnd ℂ d * z + starRingEnd ℂ c)) / ((Δ : ℂ) * (c * z + d)) at hsub
    rw [mem_ball_zero_iff]
    calc ‖linearFractionalMap a b c d z‖
        ≤ ‖A / (Δ : ℂ)‖ + ‖linearFractionalMap a b c d z - A / (Δ : ℂ)‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ = ‖A‖ / Δ + (‖B‖ / Δ) * (‖starRingEnd ℂ d * z + starRingEnd ℂ c‖ / ‖c * z + d‖) := by
          rw [hsub, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hΔ_pos.le,
            div_mul_div_comm]
      _ < ‖A‖ / Δ + (‖B‖ / Δ) * 1 := by
          gcongr; exact (div_lt_one (norm_pos_iff.mpr hden)).mpr hratio_lt
      _ = (‖A‖ + ‖B‖) / Δ := by ring
      _ ≤ 1 := (div_le_one hΔ_pos).mpr hineq

/-- Any nondegenerate linear fractional self-map of $B(0, 1)$ is complex-differentiable on
$B(0, 1)$. -/
theorem differentiableOn_linearFractionalMap_of_mapsTo_ball {a b c d : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hmaps : Set.MapsTo (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (linearFractionalMap a b c d) (Metric.ball (0 : ℂ) 1) :=
  (((differentiableOn_const a).mul differentiableOn_id).add (differentiableOn_const b)).div
    (((differentiableOn_const c).mul differentiableOn_id).add (differentiableOn_const d))
    fun z hz ↦ denom_ne_zero_of_mapsTo_linearFractionalMap_ball hdet hmaps z
      (ball_subset_closedBall hz)

end LinearFractionalMap

end Papers.arxiv_2108_05729
