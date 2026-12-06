module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Sheng Soh, Antonios Varvitsiotis, "A
   Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations",
   arXiv:2106.00293 (v1), https://arxiv.org/abs/2106.00293. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.GeometricMean

import PaperLib.Analysis.Matrix.EpsteinConcavity
import PaperLib.Analysis.Matrix.VonNeumannTrace
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosDef

/-!
# Majorization-Minimization, Matrix Geometric Mean, and Lieb Domination

This module formalizes the foundational analytical ingredients for the Matrix Multiplicative Update
algorithm for positive semidefinite factorizations under standard Lean axioms:

1. **Majorization-Minimization (MM) Framework**: auxiliary majorizer families `IsMajorizerOn`,
   single-step descent inequalities under minimization or sufficient decrease of the majorizer,
   iterated monotonicity, and objective-value convergence when bounded below by zero.
2. **Real Positive-Definite Matrix Geometric Mean API**: specialized real symmetric / positive
   definite interface around `TauCeti.geometricMean`, covering the square-root sandwich formula,
   the Riccati equation $X C^{-1} X = D$ and its unique positive semidefinite / positive definite
   solutions, symmetry $C \# D = D \# C$, inversion $(C \# D)^{-1} = C^{-1} \# D^{-1}$, symmetric
   congruence equivariance, inverse-sandwich representation of $G \# B^{-1}$, and the commuting
   reduction $C \# D = C^{1/2} D^{1/2}$.
3. **Trace Cauchy-Schwarz, von Neumann Singular-Value Chain, and Lieb Concavity**: the symmetric
   trace Cauchy-Schwarz bound $(\mathrm{tr}(X Y))^2 \le \mathrm{tr}(X^2)\,\mathrm{tr}(Y^2)$ and its
   refinement through von Neumann's singular-value trace inequality, the square-root sandwich trace
   inequality $(\mathrm{tr}(A Z))^2 \le \mathrm{tr}(A)\,\mathrm{tr}(Z A^{1/2} Z A^{1/2})$, joint
   concavity of $(X, Y) \mapsto \mathrm{tr}(Z X^{1/2} Z Y^{1/2})$ from Lieb's concavity theorem at
   exponent $1 / 2$, and the identity-point domination bound.
4. **General Domination Lemma**: for positive definite matrices $A_k$ and $B$ and any symmetric
   matrix $Z$, setting $G = \sum_k \mathrm{tr}(A_k B)\,A_k$ and $W = G \# B^{-1}$ yields
   $\sum_k (\mathrm{tr}(A_k Z))^2 \le \mathrm{tr}(Z W Z W)$, deduced from the $B = I$ case by
   congruence scaling with $B^{1/2}$ and $B^{-1/2}$.

## Main declarations

- `Papers.arxiv_2106_00293.IsMajorizerOn`, `Papers.arxiv_2106_00293.IsMajorizerOn.mm_chain`,
  `Papers.arxiv_2106_00293.IsMajorizerOn.antitone_iterate_of_isMinOn`,
  `Papers.arxiv_2106_00293.IsMajorizerOn.exists_tendsto_iterate_of_nonneg`.
- `Papers.arxiv_2106_00293.geometricMean_eq_sqrt_sandwich`,
  `Papers.arxiv_2106_00293.isSymm_geometricMean`,
  `Papers.arxiv_2106_00293.posSemidef_geometricMean`,
  `Papers.arxiv_2106_00293.posDef_geometricMean`,
  `Papers.arxiv_2106_00293.geometricMean_mul_inv_mul_geometricMean`,
  `Papers.arxiv_2106_00293.eq_geometricMean_of_posSemidef_mul_inv_mul`,
  `Papers.arxiv_2106_00293.existsUnique_posDef_mul_inv_mul`,
  `Papers.arxiv_2106_00293.geometricMean_symm`, `Papers.arxiv_2106_00293.inv_geometricMean`,
  `Papers.arxiv_2106_00293.geometricMean_congruence_symm`,
  `Papers.arxiv_2106_00293.inv_geometricMean_eq_inv_sqrt_sandwich`,
  `Papers.arxiv_2106_00293.geometricMean_eq_sqrt_mul_sqrt_of_commute`.
- `Papers.arxiv_2106_00293.sq_trace_mul_le_sq_sum_mul_singularValues`,
  `Papers.arxiv_2106_00293.sq_sum_mul_singularValues_le_trace_sq_mul_trace_sq`,
  `Papers.arxiv_2106_00293.sq_trace_mul_le_trace_sq_mul_trace_sq`,
  `Papers.arxiv_2106_00293.trace_mul_sqrt_mul_sqrt_eq_trace_sq`,
  `Papers.arxiv_2106_00293.sq_trace_mul_le_trace_mul_trace_sqrt_sandwich`,
  `Papers.arxiv_2106_00293.sum_sq_trace_mul_le_sum_trace_mul_trace_sqrt_sandwich`,
  `Papers.arxiv_2106_00293.concaveOn_trace_mul_sqrt_mul_sqrt`,
  `Papers.arxiv_2106_00293.jointConcave_trace_mul_sqrt_mul_sqrt`,
  `Papers.arxiv_2106_00293.sum_trace_mul_trace_sqrt_sandwich_le`,
  `Papers.arxiv_2106_00293.domination_identity`.
- `Papers.arxiv_2106_00293.domination_general`,
  `Papers.arxiv_2106_00293.trace_mul_sum_trace_smul_le_trace_mul_geometricMean`,
  `Papers.arxiv_2106_00293.sub_trace_domination_nonneg`.

## Source correspondence

- `sec_framework_CURRENT.tex` (``, ``):
  `IsMajorizerOn` and MM monotonicity / convergence lemmas.
- `sec_framework_CURRENT.tex` (``, ``) and `sec_domination.tex`:
  real positive-definite geometric mean API around `TauCeti.geometricMean`.
- `sec_domination.tex` (``, ``, ``, ``,
  ``, ``, ``):
  von Neumann / Cauchy-Schwarz trace inequalities, Lieb square-root concavity, identity-case
  domination, and general congruence-scaled domination.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2106_00293

/-! ### 1. Majorization-Minimization (MM) Framework -/

section MMFramework

/-- A parameterized family of real-valued auxiliary functions `u : α → α → ℝ` majorizes an
objective `F : α → ℝ` on a domain `S : Set α` if `F y ≤ u x y` for all `x, y ∈ S` and `u x x = F x`
for all `x ∈ S`. -/
def IsMajorizerOn {α : Type*} (F : α → ℝ) (S : Set α) (u : α → α → ℝ) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, F y ≤ u x y) ∧ (∀ x ∈ S, u x x = F x)

/-- Definitional expansion of `IsMajorizerOn`. -/
theorem isMajorizerOn_def {α : Type*} (F : α → ℝ) (S : Set α) (u : α → α → ℝ) :
    IsMajorizerOn F S u ↔ (∀ x ∈ S, ∀ y ∈ S, F y ≤ u x y) ∧ (∀ x ∈ S, u x x = F x) :=
  Iff.rfl

/-- Characterization of `IsMajorizerOn` by global domination on `S` and tangent agreement on the
diagonal of `S`. -/
@[simp, grind =]
theorem isMajorizerOn_iff {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ} :
    IsMajorizerOn F S u ↔ (∀ x ∈ S, ∀ y ∈ S, F y ≤ u x y) ∧ (∀ x ∈ S, u x x = F x) :=
  Iff.rfl

/-- Upper-bound property of an MM auxiliary majorizer: `F y ≤ u x y` for `x, y ∈ S`. -/
theorem IsMajorizerOn.le {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    F y ≤ u x y :=
  hu.1 x hx y hy

/-- Tangent-touching property of an MM auxiliary majorizer: `u x x = F x` for `x ∈ S`. -/
theorem IsMajorizerOn.eq_self {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x : α} (hx : x ∈ S) :
    u x x = F x :=
  hu.2 x hx

/-- Restricting the domain `S` preserves `IsMajorizerOn`. -/
theorem IsMajorizerOn.mono {α : Type*} {F : α → ℝ} {S T : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) (hTS : T ⊆ S) :
    IsMajorizerOn F T u :=
  ⟨fun _ hx _ hy ↦ hu.le (hTS hx) (hTS hy), fun _ hx ↦ hu.eq_self (hTS hx)⟩

/-- General single-step MM chain of inequalities under sufficient decrease `u x_old x_new ≤
u x_old x_old` of the auxiliary function on `S`. -/
theorem IsMajorizerOn.mm_chain_of_le {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x_old x_new : α} (hold : x_old ∈ S) (hnew : x_new ∈ S)
    (hdec : u x_old x_new ≤ u x_old x_old) :
    F x_new ≤ u x_old x_new ∧ u x_old x_new ≤ u x_old x_old ∧ u x_old x_old = F x_old :=
  ⟨hu.le hold hnew, hdec, hu.eq_self hold⟩

/-- Objective monotonicity under sufficient decrease `u x_old x_new ≤ u x_old x_old` of an MM
auxiliary function on `S`. -/
theorem IsMajorizerOn.apply_le_of_le {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x_old x_new : α} (hold : x_old ∈ S) (hnew : x_new ∈ S)
    (hdec : u x_old x_new ≤ u x_old x_old) :
    F x_new ≤ F x_old :=
  (hu.le hold hnew).trans (hdec.trans_eq (hu.eq_self hold))

/-- Full single-step MM chain of inequalities when `x_new ∈ S` minimizes `u x_old` over `S`. -/
theorem IsMajorizerOn.mm_chain {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x_old x_new : α} (hold : x_old ∈ S) (hnew : x_new ∈ S)
    (hmin : IsMinOn (u x_old) S x_new) :
    F x_new ≤ u x_old x_new ∧ u x_old x_new ≤ u x_old x_old ∧ u x_old x_old = F x_old :=
  hu.mm_chain_of_le hold hnew (hmin hold)

/-- Objective monotonicity when `x_new ∈ S` minimizes `u x_old` over `S`. -/
theorem IsMajorizerOn.apply_le_of_isMinOn {α : Type*} {F : α → ℝ} {S : Set α} {u : α → α → ℝ}
    (hu : IsMajorizerOn F S u) {x_old x_new : α} (hold : x_old ∈ S) (hnew : x_new ∈ S)
    (hmin : IsMinOn (u x_old) S x_new) :
    F x_new ≤ F x_old :=
  hu.apply_le_of_le hold hnew (hmin hold)

private lemma iterate_mem_of_mapsTo {α : Type*} {S : Set α} {step : α → α}
    (hmap : Set.MapsTo step S S) {x₀ : α} (hx₀ : x₀ ∈ S) (t : ℕ) :
    step^[t] x₀ ∈ S :=
  hmap.iterate t hx₀

/-- Objective values along iterates of a step map `step` on `S` are nonincreasing whenever each
step satisfies `u x (step x) ≤ u x x`. -/
theorem IsMajorizerOn.antitone_iterate_of_le {α : Type*} {F : α → ℝ} {S : Set α}
    {u : α → α → ℝ} (hu : IsMajorizerOn F S u) {step : α → α} (hmap : Set.MapsTo step S S)
    (hdec : ∀ x ∈ S, u x (step x) ≤ u x x) {x₀ : α} (hx₀ : x₀ ∈ S) :
    Antitone (fun t : ℕ ↦ F (step^[t] x₀)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  have ht : step^[t] x₀ ∈ S := iterate_mem_of_mapsTo hmap hx₀ t
  exact hu.apply_le_of_le ht (hmap ht) (hdec _ ht)

/-- Objective values along iterates of an exact MM update map `step` (`IsMinOn (u x) S (step x)`)
are nonincreasing. -/
theorem IsMajorizerOn.antitone_iterate_of_isMinOn {α : Type*} {F : α → ℝ} {S : Set α}
    {u : α → α → ℝ} (hu : IsMajorizerOn F S u) {step : α → α} (hmap : Set.MapsTo step S S)
    (hmin : ∀ x ∈ S, IsMinOn (u x) S (step x)) {x₀ : α} (hx₀ : x₀ ∈ S) :
    Antitone (fun t : ℕ ↦ F (step^[t] x₀)) :=
  hu.antitone_iterate_of_le hmap (fun x hx ↦ hmin x hx hx) hx₀

/-- When `F` is nonnegative on `S` and `step` satisfies `u x (step x) ≤ u x x` on `S`, the
sequence of objective values `F (step^[t] x₀)` converges to a nonnegative limit. -/
theorem IsMajorizerOn.exists_tendsto_iterate_of_nonneg_of_le {α : Type*} {F : α → ℝ}
    {S : Set α} {u : α → α → ℝ} (hu : IsMajorizerOn F S u) {step : α → α}
    (hmap : Set.MapsTo step S S) (hdec : ∀ x ∈ S, u x (step x) ≤ u x x)
    (hnn : ∀ x ∈ S, 0 ≤ F x) {x₀ : α} (hx₀ : x₀ ∈ S) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦ F (step^[t] x₀)) atTop (𝓝 L) := by
  have hanti := hu.antitone_iterate_of_le hmap hdec hx₀
  have hbdd : BddBelow (Set.range fun t : ℕ ↦ F (step^[t] x₀)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hnn _ (iterate_mem_of_mapsTo hmap hx₀ t)
  have htend : Tendsto (fun t : ℕ ↦ F (step^[t] x₀)) atTop
      (𝓝 (⨅ t : ℕ, F (step^[t] x₀))) :=
    tendsto_atTop_ciInf hanti hbdd
  exact ⟨⨅ t : ℕ, F (step^[t] x₀),
    le_ciInf fun t ↦ hnn _ (iterate_mem_of_mapsTo hmap hx₀ t), htend⟩

/-- When `F` is nonnegative on `S` and `step` minimizes `u x` on `S` at each iterate, the sequence
of objective values `F (step^[t] x₀)` converges to a nonnegative limit. -/
theorem IsMajorizerOn.exists_tendsto_iterate_of_nonneg {α : Type*} {F : α → ℝ} {S : Set α}
    {u : α → α → ℝ} (hu : IsMajorizerOn F S u) {step : α → α} (hmap : Set.MapsTo step S S)
    (hmin : ∀ x ∈ S, IsMinOn (u x) S (step x)) (hnn : ∀ x ∈ S, 0 ≤ F x)
    {x₀ : α} (hx₀ : x₀ ∈ S) :
    ∃ L ≥ 0, Tendsto (fun t : ℕ ↦ F (step^[t] x₀)) atTop (𝓝 L) :=
  hu.exists_tendsto_iterate_of_nonneg_of_le hmap (fun x hx ↦ hmin x hx hx) hnn hx₀

end MMFramework

/-! ### 2. Real Positive-Definite Matrix Geometric Mean API -/

section GeometricMean

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Explicit square-root sandwich representation of the matrix geometric mean $C \# D =
C^{1/2} (C^{-1/2} D C^{-1/2})^{1/2} C^{1/2}$ for positive definite $C$. -/
theorem geometricMean_eq_sqrt_sandwich {C : Matrix κ κ ℝ} (hC : C.PosDef) (D : Matrix κ κ ℝ) :
    TauCeti.geometricMean C D =
      CFC.sqrt C * CFC.sqrt ((CFC.sqrt C)⁻¹ * D * (CFC.sqrt C)⁻¹) * CFC.sqrt C := by
  have hhalf := hC.weightedGeometricMean_half D
  rw [Matrix.weightedGeometricMean_def] at hhalf
  have hneg : C ^ (-(1 : ℝ) / 2) = (CFC.sqrt C)⁻¹ := by
    rw [CFC.sqrt_eq_rpow, Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow C (1 / 2) hC.isStrictlyPositive, neg_div]
  rw [← hhalf, hneg, ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow]

/-- For real square matrices `C` and `D`, `TauCeti.geometricMean C D` is always symmetric. -/
theorem isSymm_geometricMean (C D : Matrix κ κ ℝ) :
    (TauCeti.geometricMean C D).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp Matrix.isHermitian_geometricMean

/-- For real square matrices `C` and `D`, `TauCeti.geometricMean C D` is always positive
semidefinite. -/
theorem posSemidef_geometricMean (C D : Matrix κ κ ℝ) :
    (TauCeti.geometricMean C D).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg C D)

/-- The geometric mean of two positive definite real matrices is positive definite. -/
theorem posDef_geometricMean {C D : Matrix κ κ ℝ} (hC : C.PosDef) (hD : D.PosDef) :
    (TauCeti.geometricMean C D).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp <|
    (TauCeti.isStrictlyPositive_geometricMean_iff hC.isStrictlyPositive).mpr hD.isStrictlyPositive

/-- The matrix geometric mean $X = C \# D$ solves the algebraic Riccati equation
$X C^{-1} X = D$ for positive definite $C$ and positive semidefinite $D$. -/
theorem geometricMean_mul_inv_mul_geometricMean {C D : Matrix κ κ ℝ}
    (hC : C.PosDef) (hD : D.PosSemidef) :
    TauCeti.geometricMean C D * C⁻¹ * TauCeti.geometricMean C D = D := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean hC.isStrictlyPositive hD.nonneg

/-- Any positive semidefinite solution $X$ of the Riccati equation $X C^{-1} X = D$ (with $C$
positive definite) coincides with `TauCeti.geometricMean C D`. -/
theorem eq_geometricMean_of_posSemidef_mul_inv_mul {C D X : Matrix κ κ ℝ}
    (hC : C.PosDef) (hX : X.PosSemidef) (hricc : X * C⁻¹ * X = D) :
    X = TauCeti.geometricMean C D := by
  rw [Matrix.nonsing_inv_eq_ringInverse] at hricc
  exact TauCeti.eq_geometricMean_of_mul_ringInverse_mul hricc hC.isStrictlyPositive hX.nonneg

/-- For positive definite `C` and `D`, `TauCeti.geometricMean C D` is the unique positive definite
solution `X` of the Riccati equation `X * C⁻¹ * X = D`. -/
theorem existsUnique_posDef_mul_inv_mul {C D : Matrix κ κ ℝ} (hC : C.PosDef) (hD : D.PosDef) :
    ∃! X : Matrix κ κ ℝ, X.PosDef ∧ X * C⁻¹ * X = D := by
  refine ⟨TauCeti.geometricMean C D,
    ⟨posDef_geometricMean hC hD, geometricMean_mul_inv_mul_geometricMean hC hD.posSemidef⟩, ?_⟩
  rintro X ⟨hX, hricc⟩
  exact eq_geometricMean_of_posSemidef_mul_inv_mul hC hX.posSemidef hricc

/-- Symmetry of the matrix geometric mean in its two positive definite arguments:
$C \# D = D \# C$. -/
theorem geometricMean_symm {C D : Matrix κ κ ℝ} (hC : C.PosDef) (hD : D.PosDef) :
    TauCeti.geometricMean C D = TauCeti.geometricMean D C :=
  TauCeti.geometricMean_comm hC.isStrictlyPositive hD.isStrictlyPositive

/-- Inversion commutes with the matrix geometric mean on positive definite matrices:
$(C \# D)^{-1} = C^{-1} \# D^{-1}$. -/
theorem inv_geometricMean {C D : Matrix κ κ ℝ} (hC : C.PosDef) (hD : D.PosDef) :
    (TauCeti.geometricMean C D)⁻¹ = TauCeti.geometricMean C⁻¹ D⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse C,
    Matrix.nonsing_inv_eq_ringInverse D,
    TauCeti.geometricMean_ringInverse_ringInverse hC.isStrictlyPositive hD.isStrictlyPositive]

/-- Congruence equivariance of the matrix geometric mean under an invertible symmetric real matrix
`M`: $M (C \# D) M = (M C M) \# (M D M)$. -/
theorem geometricMean_congruence_symm {C D M : Matrix κ κ ℝ}
    (hC : C.PosDef) (hD : D.PosDef) (hM : M.IsSymm) (hMunit : IsUnit M) :
    M * TauCeti.geometricMean C D * M = TauCeti.geometricMean (M * C * M) (M * D * M) := by
  have hMH : Mᴴ = M := (Matrix.isHermitian_iff_isSymm.mpr hM).eq
  have hMCM : (M * C * M).PosDef := by
    have h := hC.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hMunit)
    simpa only [hMH] using h
  have hcong := hC.weightedGeometricMean_congruence hD hMunit (1 / 2 : ℝ)
  rwa [hMH, hC.weightedGeometricMean_half, hMCM.weightedGeometricMean_half] at hcong

/-- Explicit inverse-square-root sandwich representation for $G \# B^{-1}$ when $B$ and $G$ are
positive definite: $G \# B^{-1} = B^{-1/2} (B^{1/2} G B^{1/2})^{1/2} B^{-1/2}$. -/
theorem inv_geometricMean_eq_inv_sqrt_sandwich {B G : Matrix κ κ ℝ}
    (hB : B.PosDef) (hG : G.PosDef) :
    TauCeti.geometricMean G B⁻¹ =
      (CFC.sqrt B)⁻¹ * CFC.sqrt (CFC.sqrt B * G * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by
  rw [geometricMean_symm hG hB.inv, Matrix.nonsing_inv_eq_ringInverse B]
  exact hB.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt

/-- When a positive definite matrix `C` commutes with a positive semidefinite matrix `D`, their
matrix geometric mean reduces to the product of their square roots: $C \# D = C^{1/2} D^{1/2}$. -/
theorem geometricMean_eq_sqrt_mul_sqrt_of_commute {C D : Matrix κ κ ℝ}
    (hC : C.PosDef) (hD : D.PosSemidef) (hcomm : Commute C D) :
    TauCeti.geometricMean C D = CFC.sqrt C * CFC.sqrt D := by
  have hR_psd : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hS_psd : (CFC.sqrt D).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hcomm_RS : Commute (CFC.sqrt C) (CFC.sqrt D) := by
    rw [CFC.sqrt_eq_cfc (a := C), CFC.sqrt_eq_cfc (a := D)]
    exact ((Commute.cfc_nnreal hcomm _).symm.cfc_nnreal _).symm
  have hcomm_SC : Commute (CFC.sqrt D) C := by
    rw [CFC.sqrt_eq_cfc (a := D)]
    exact Commute.cfc_nnreal hcomm.symm _
  have hprod_psd : (CFC.sqrt C * CFC.sqrt D).PosSemidef := by
    have hcomm_Q : Commute (CFC.sqrt (CFC.sqrt D)) C := by
      rw [CFC.sqrt_eq_cfc (a := CFC.sqrt D)]
      exact Commute.cfc_nnreal hcomm_SC _
    have hcomm_QR : Commute (CFC.sqrt (CFC.sqrt D)) (CFC.sqrt C) := by
      rw [CFC.sqrt_eq_cfc (a := C)]
      exact (Commute.cfc_nnreal hcomm_Q.symm _).symm
    set Q := CFC.sqrt (CFC.sqrt D)
    have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    have hQQ : Q * Q = CFC.sqrt D := CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg
    have heq : CFC.sqrt C * CFC.sqrt D = Q * CFC.sqrt C * Qᴴ := by
      rw [hQ_psd.isHermitian.eq, ← hQQ, ← Matrix.mul_assoc, hcomm_QR.eq, Matrix.mul_assoc]
    exact heq ▸ hR_psd.mul_mul_conjTranspose_same Q
  symm
  refine eq_geometricMean_of_posSemidef_mul_inv_mul hC hprod_psd ?_
  have hCunit : IsUnit C := hC.isUnit
  let _ : Invertible C := hCunit.invertible
  have hRR : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hSS : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hcomm_SCinv : Commute (CFC.sqrt D) C⁻¹ := by
    calc CFC.sqrt D * C⁻¹
        = C⁻¹ * (C * CFC.sqrt D) * C⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
      _ = C⁻¹ * (CFC.sqrt D * C) * C⁻¹ := by rw [hcomm_SC.symm.eq]
      _ = C⁻¹ * CFC.sqrt D := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hRC : CFC.sqrt C * C⁻¹ * CFC.sqrt C = 1 := by
    have hcomm_RC : Commute (CFC.sqrt C) C := by
      rw [CFC.sqrt_eq_cfc (a := C)]
      exact Commute.cfc_nnreal (Commute.refl C) _
    have hcomm_RCinv : Commute (CFC.sqrt C) C⁻¹ := by
      calc CFC.sqrt C * C⁻¹
          = C⁻¹ * (C * CFC.sqrt C) * C⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = C⁻¹ * (CFC.sqrt C * C) * C⁻¹ := by rw [hcomm_RC.symm.eq]
        _ = C⁻¹ * CFC.sqrt C := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
                Matrix.mul_one]
    rw [hcomm_RCinv.eq, Matrix.mul_assoc, hRR, Matrix.inv_mul_of_invertible]
  calc (CFC.sqrt C * CFC.sqrt D) * C⁻¹ * (CFC.sqrt C * CFC.sqrt D)
      = CFC.sqrt C * (CFC.sqrt D * C⁻¹) * CFC.sqrt C * CFC.sqrt D := by
          simp only [Matrix.mul_assoc]
    _ = CFC.sqrt C * C⁻¹ * (CFC.sqrt D * CFC.sqrt C) * CFC.sqrt D := by
          rw [hcomm_SCinv.eq]; simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt C * C⁻¹ * CFC.sqrt C) * (CFC.sqrt D * CFC.sqrt D) := by
          rw [hcomm_RS.symm.eq]; simp only [Matrix.mul_assoc]
    _ = D := by rw [hRC, Matrix.one_mul, hSS]

end GeometricMean

/-! ### 3. Trace Cauchy-Schwarz, von Neumann Trace Chain, and Lieb Concavity -/

section TraceAndLieb

scoped instance (priority := low) instNonUnitalContinuousFunctionalCalculusMatrixReal
    {κ : Type*} [Fintype κ] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix κ κ ℝ) IsSelfAdjoint := by
  classical
  exact inferInstance

variable {κ : Type*} [Fintype κ]

private lemma sum_sq_singularValues_eq_trace_sq [DecidableEq κ] {X : Matrix κ κ ℝ}
    (hX : X.IsSymm) :
    ∑ i : Fin (Fintype.card κ), (Matrix.toEuclideanLin X).singularValues i ^ 2 =
      (X ^ 2).trace := by
  open scoped Matrix.Norms.Frobenius in
  let e := EuclideanSpace.basisFun κ ℝ
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ κ) = Fintype.card κ := finrank_euclideanSpace
  have hsum := (Matrix.toEuclideanLin X).sq_frobenius_apply_eq_sum_sq_singularValues
  have hF : ‖X‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ κ) (EuclideanSpace ℝ κ) (Matrix.toEuclideanLin X) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hnorm : ‖X‖ ^ 2 = (X ^ 2).trace := by
    rw [← real_inner_self_eq_norm_sq X, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hX.eq, sq]
  have hfin : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ κ)),
      (Matrix.toEuclideanLin X).singularValues i ^ 2 =
      ∑ i : Fin (Fintype.card κ), (Matrix.toEuclideanLin X).singularValues i ^ 2 :=
    Fintype.sum_equiv (Fin.castOrderIso hcard).toEquiv _ _ fun _ ↦ rfl
  rw [← hfin, ← hsum, ← hF, hnorm]

/-- First inequality in the singular-value von Neumann chain: for symmetric real matrices `X` and
`Y`, $(\mathrm{tr}(X Y))^2 \le (\sum_i \sigma_i(X)\,\sigma_i(Y))^2$. -/
theorem sq_trace_mul_le_sq_sum_mul_singularValues [DecidableEq κ] {X Y : Matrix κ κ ℝ}
    (hX : X.IsSymm) :
    (X * Y).trace ^ 2 ≤
      (∑ i : Fin (Fintype.card κ),
        (Matrix.toEuclideanLin X).singularValues i *
          (Matrix.toEuclideanLin Y).singularValues i) ^ 2 := by
  have hvn := Matrix.abs_trace_transpose_mul_le_sum_mul_singularValues X Y
  rw [hX.eq] at hvn
  have hsum_eq : ∑ i : Fin (min (Fintype.card κ) (Fintype.card κ)),
      (Matrix.toEuclideanLin X).singularValues i * (Matrix.toEuclideanLin Y).singularValues i =
      ∑ i : Fin (Fintype.card κ),
        (Matrix.toEuclideanLin X).singularValues i *
          (Matrix.toEuclideanLin Y).singularValues i :=
    Fintype.sum_equiv (Fin.castOrderIso (min_self (Fintype.card κ))).toEquiv _ _ fun _ ↦ rfl
  rw [hsum_eq] at hvn
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hvn 2

/-- Second inequality in the singular-value von Neumann chain: for symmetric real matrices `X` and
`Y`, $(\sum_i \sigma_i(X)\,\sigma_i(Y))^2 \le \mathrm{tr}(X^2)\,\mathrm{tr}(Y^2)$. -/
theorem sq_sum_mul_singularValues_le_trace_sq_mul_trace_sq [DecidableEq κ] {X Y : Matrix κ κ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) :
    (∑ i : Fin (Fintype.card κ),
        (Matrix.toEuclideanLin X).singularValues i *
          (Matrix.toEuclideanLin Y).singularValues i) ^ 2 ≤
      (X ^ 2).trace * (Y ^ 2).trace := by
  rw [← sum_sq_singularValues_eq_trace_sq hX, ← sum_sq_singularValues_eq_trace_sq hY]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card κ)))
    (fun i : Fin (Fintype.card κ) ↦ (Matrix.toEuclideanLin X).singularValues i)
    (fun i : Fin (Fintype.card κ) ↦ (Matrix.toEuclideanLin Y).singularValues i)

/-- Trace Cauchy-Schwarz inequality for symmetric real matrices:
$(\mathrm{tr}(X Y))^2 \le \mathrm{tr}(X^2)\,\mathrm{tr}(Y^2)$. -/
theorem sq_trace_mul_le_trace_sq_mul_trace_sq [DecidableEq κ] {X Y : Matrix κ κ ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) :
    (X * Y).trace ^ 2 ≤ (X ^ 2).trace * (Y ^ 2).trace :=
  (sq_trace_mul_le_sq_sum_mul_singularValues hX).trans
    (sq_sum_mul_singularValues_le_trace_sq_mul_trace_sq hX hY)

/-- Algebraic rewrite $(Z A^{1/2} Z A^{1/2}) = (Z A^{1/2})^2$ on traces. -/
theorem trace_mul_sqrt_mul_sqrt_eq_trace_sq [DecidableEq κ] (A Z : Matrix κ κ ℝ) :
    (Z * CFC.sqrt A * Z * CFC.sqrt A).trace = ((Z * CFC.sqrt A) ^ 2).trace := by
  rw [sq, Matrix.mul_assoc (Z * CFC.sqrt A) Z (CFC.sqrt A), ← Matrix.mul_assoc]

/-- Square-root sandwich trace inequality: for positive semidefinite `A` and symmetric `Z`,
$(\mathrm{tr}(A Z))^2 \le \mathrm{tr}(A)\,\mathrm{tr}(Z A^{1/2} Z A^{1/2})$. -/
theorem sq_trace_mul_le_trace_mul_trace_sqrt_sandwich {A Z : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hZ : Z.IsSymm) :
    (A * Z).trace ^ 2 ≤ A.trace * (Z * CFC.sqrt A * Z * CFC.sqrt A).trace := by
  classical
  let R : Matrix κ κ ℝ := CFC.sqrt A
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let Q : Matrix κ κ ℝ := CFC.sqrt R
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  have hQQ : Q * Q = R := CFC.sqrt_mul_sqrt_self R hR_psd.nonneg
  let Y : Matrix κ κ ℝ := Q * Z * Q
  have hY_symm : Y.IsSymm := by
    change (Q * Z * Q)ᵀ = Q * Z * Q
    rw [transpose_mul, transpose_mul, hQ_symm.eq, hZ.eq, Matrix.mul_assoc]
  have hQRQ : Q * R * Q = A := by
    calc Q * R * Q
        = Q * (Q * Q) * Q := by rw [← hQQ]
      _ = (Q * Q) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hQQ, hRR]
  have htr_XY : (R * Y).trace = (A * Z).trace := by
    change (R * (Q * Z * Q)).trace = (A * Z).trace
    calc (R * (Q * Z * Q)).trace
        = ((R * Q * Z) * Q).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q * R * Q) * Z).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (A * Z).trace := by rw [hQRQ]
  have htr_X2 : (R ^ 2).trace = A.trace := by rw [sq, hRR]
  have htr_Y2 : (Y ^ 2).trace = (Z * R * Z * R).trace := by
    change ((Q * Z * Q) ^ 2).trace = (Z * R * Z * R).trace
    calc ((Q * Z * Q) ^ 2).trace
        = ((Q * Z * (Q * Q) * Z) * Q).trace := by rw [sq]; simp only [Matrix.mul_assoc]
      _ = (((Q * Q) * Z * (Q * Q)) * Z).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * R * Z * R).trace := by
            rw [hQQ, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hcs := sq_trace_mul_le_trace_sq_mul_trace_sq hR_symm hY_symm
  rw [htr_XY, htr_X2, htr_Y2] at hcs
  exact hcs

/-- Summed square-root sandwich trace inequality over a finite index family `ι`:
$\sum_k (\mathrm{tr}(A_k Z))^2 \le
\sum_k \mathrm{tr}(A_k)\,\mathrm{tr}(Z A_k^{1/2} Z A_k^{1/2})$. -/
theorem sum_sq_trace_mul_le_sum_trace_mul_trace_sqrt_sandwich {ι : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosSemidef)
    {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    ∑ k, (A k * Z).trace ^ 2 ≤
      ∑ k, (A k).trace * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace :=
  Finset.sum_le_sum fun k _ ↦ sq_trace_mul_le_trace_mul_trace_sqrt_sandwich (hA k) hZ

/-- Explicit two-point joint concavity inequality for $(X, Y) \mapsto
\mathrm{tr}(Z X^{1/2} Z Y^{1/2})$ on positive definite real matrices, obtained from Lieb's power
concavity theorem at exponent $s = 1 / 2$. -/
theorem jointConcave_trace_mul_sqrt_mul_sqrt {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm)
    {X₁ X₂ Y₁ Y₂ : Matrix κ κ ℝ} (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (Z * CFC.sqrt X₁ * Z * CFC.sqrt Y₁).trace +
        b * (Z * CFC.sqrt X₂ * Z * CFC.sqrt Y₂).trace ≤
      (Z * CFC.sqrt (a • X₁ + b • X₂) * Z * CFC.sqrt (a • Y₁ + b • Y₂)).trace := by
  classical
  have hlieb := Matrix.jointConcave_re_trace_rpow_mul_rpow (𝕜 := ℝ) (n := κ) Z (s := 1 / 2)
    ⟨by norm_num, by norm_num⟩ hX₁ hX₂ hY₁ hY₂ ha hb hab
  have hZH : Zᴴ = Z := (Matrix.isHermitian_iff_isSymm.mpr hZ).eq
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hZH, h12, RCLike.re_to_real, RCLike.re_to_real, RCLike.re_to_real] at hlieb
  simpa only [CFC.sqrt_eq_rpow] using hlieb

/-- Joint concavity of `(X, Y) ↦ (Z * CFC.sqrt X * Z * CFC.sqrt Y).trace` on pairs of positive
definite real matrices for any symmetric `Z`. -/
theorem concaveOn_trace_mul_sqrt_mul_sqrt {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    ConcaveOn ℝ ({X : Matrix κ κ ℝ | X.PosDef} ×ˢ {Y : Matrix κ κ ℝ | Y.PosDef})
      (fun p : Matrix κ κ ℝ × Matrix κ κ ℝ ↦
        (Z * CFC.sqrt p.1 * Z * CFC.sqrt p.2).trace) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun ⟨_, _⟩ ⟨hX₁, hY₁⟩ ⟨_, _⟩ ⟨hX₂, hY₂⟩ _ _ ha hb hab ↦
      jointConcave_trace_mul_sqrt_mul_sqrt hZ hX₁ hX₂ hY₁ hY₂ ha hb hab⟩

private lemma sqrt_smul_posDef {M : Matrix κ κ ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c) :
    CFC.sqrt (c • M) = Real.sqrt c • CFC.sqrt M := by
  classical
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, Real.sqrt_eq_rpow, hM.smul_rpow hc]

private lemma posDef_trace_pos [Nonempty κ] {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  classical
  rw [hM.isHermitian.trace_eq_sum_eigenvalues]
  simpa using Finset.sum_pos (fun i _ ↦ hM.eigenvalues_pos i) Finset.univ_nonempty

/-- Finite weighted Jensen consequence of Lieb's square-root concavity: for positive definite
matrices $A_k$ and symmetric $Z$,
$\sum_k \mathrm{tr}(A_k)\,\mathrm{tr}(Z A_k^{1/2} Z A_k^{1/2}) \le
\mathrm{tr}(Z (\sum_k \mathrm{tr}(A_k) A_k)^{1/2} Z (\sum_k \mathrm{tr}(A_k) A_k)^{1/2})$. -/
theorem sum_trace_mul_trace_sqrt_sandwich_le {ι : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosDef) {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    ∑ k, (A k).trace * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace ≤
      (Z * CFC.sqrt (∑ k, (A k).trace • A k) * Z *
        CFC.sqrt (∑ k, (A k).trace • A k)).trace := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Subsingleton.elim (Z * _ * Z * _) 0]
  have htr_pos : ∀ k, 0 < (A k).trace := fun k ↦ posDef_trace_pos (hA k)
  let S : ℝ := ∑ k, (A k).trace
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ htr_pos k) Finset.univ_nonempty
  let w : ι → ℝ := fun k ↦ (A k).trace / S
  let X : ι → Matrix κ κ ℝ := fun k ↦ S • A k
  have hw_nn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k :=
    fun k _ ↦ div_nonneg (htr_pos k).le hS_pos.le
  have hw_sum : ∑ k ∈ (Finset.univ : Finset ι), w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hX_pd : ∀ k ∈ (Finset.univ : Finset ι), (X k).PosDef :=
    fun k _ ↦ (hA k).smul hS_pos
  have hdiag_conc : ConcaveOn ℝ {M : Matrix κ κ ℝ | M.PosDef}
      (fun M : Matrix κ κ ℝ ↦ (Z * CFC.sqrt M * Z * CFC.sqrt M).trace) := by
    refine ⟨TauCeti.convex_setOfPred_posDef, fun M₁ hM₁ M₂ hM₂ a b ha hb hab ↦ ?_⟩
    exact jointConcave_trace_mul_sqrt_mul_sqrt hZ hM₁ hM₂ hM₁ hM₂ ha hb hab
  have hjensen := hdiag_conc.le_map_sum hw_nn hw_sum hX_pd
  have hsum_wX : ∑ k, w k • X k = ∑ k, (A k).trace • A k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, X, smul_smul, div_mul_cancel₀ _ hS_pos.ne']
  have hlhs : ∑ k, w k • (Z * CFC.sqrt (X k) * Z * CFC.sqrt (X k)).trace =
      ∑ k, (A k).trace * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((A k).trace / S) * (Z * CFC.sqrt (S • A k) * Z * CFC.sqrt (S • A k)).trace =
      (A k).trace * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace
    rw [sqrt_smul_posDef (hA k) hS_pos]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    calc ((A k).trace / S) * (Real.sqrt S * (Real.sqrt S *
            (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace))
        = ((A k).trace / S * S) * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace := by
            rw [← mul_assoc (Real.sqrt S), Real.mul_self_sqrt hS_pos.le]; ring
      _ = (A k).trace * (Z * CFC.sqrt (A k) * Z * CFC.sqrt (A k)).trace := by
            rw [div_mul_cancel₀ _ hS_pos.ne']
  rwa [hsum_wX, hlhs] at hjensen

/-- Identity-point domination inequality ($B = I$): for positive definite matrices $A_k$ and any
symmetric matrix $Z$,
$\sum_k (\mathrm{tr}(A_k Z))^2 \le
\mathrm{tr}(Z (\sum_k \mathrm{tr}(A_k) A_k)^{1/2} Z (\sum_k \mathrm{tr}(A_k) A_k)^{1/2})$. -/
theorem domination_identity {ι : Type*} [Fintype ι]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosDef) {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    ∑ k, (A k * Z).trace ^ 2 ≤
      (Z * CFC.sqrt (∑ k, (A k).trace • A k) * Z *
        CFC.sqrt (∑ k, (A k).trace • A k)).trace :=
  (sum_sq_trace_mul_le_sum_trace_mul_trace_sqrt_sandwich (fun k ↦ (hA k).posSemidef) hZ).trans
    (sum_trace_mul_trace_sqrt_sandwich_le hA hZ)

end TraceAndLieb

/-! ### 4. General Domination Lemma -/

section GeneralDomination

private lemma posDef_sum_smul {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {M : ι → Matrix κ κ ℝ} (hM : ∀ k, (M k).PosDef) {c : ι → ℝ} (hc : ∀ k, 0 < c k) :
    (∑ k, c k • M k).PosDef := by
  have h1 : ∀ s : Finset ι, s.Nonempty → (∑ k ∈ s, c k • M k).PosDef := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton k =>
      simpa only [Finset.sum_singleton] using (hM k).smul (hc k)
    | cons k s hks hs ih =>
      rw [Finset.sum_cons]
      exact ((hM k).smul (hc k)).add ih
  exact h1 Finset.univ Finset.univ_nonempty

private lemma posDef_congr_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A M : Matrix κ κ ℝ} (hA : A.PosDef) (hM : M.IsSymm) (hMunit : IsUnit M) :
    (M * A * M).PosDef := by
  have hMH : Mᴴ = M := (Matrix.isHermitian_iff_isSymm.mpr hM).eq
  simpa only [hMH] using hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hMunit)

/-- **General Domination Lemma**: for any finite family of positive definite real matrices `A k`,
any positive definite real matrix `B`, and any symmetric real matrix `Z`, setting
$G = \sum_k \mathrm{tr}(A_k B)\,A_k$ and $W = G \# B^{-1}$ gives
$\sum_k (\mathrm{tr}(A_k Z))^2 \le \mathrm{tr}(Z (W Z W))$. -/
theorem domination_general {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosDef)
    {B : Matrix κ κ ℝ} (hB : B.PosDef)
    {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    let G := ∑ k, (A k * B).trace • A k
    let W := TauCeti.geometricMean G B⁻¹
    ∑ k, (A k * Z).trace ^ 2 ≤ (Z * (W * Z * W)).trace := by
  intro G W
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hG0 : G = 0 := by simp [G]
    have hW0 : W = 0 := by simp [W, hG0]
    simp [hW0]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [Subsingleton.elim (Z * (W * Z * W)) 0]
  let R : Matrix κ κ ℝ := CFC.sqrt B
  have hR_pd : R.PosDef := by
    change (CFC.sqrt B).PosDef
    rw [CFC.sqrt_eq_rpow]
    exact hB.rpow_posDef (1 / 2)
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_pd.isHermitian
  have hR_unit : IsUnit R := hR_pd.isUnit
  let _ : Invertible R := hR_unit.invertible
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hRinv_symm : R⁻¹.IsSymm := by
    change (R⁻¹)ᵀ = R⁻¹
    rw [Matrix.transpose_nonsing_inv, hR_symm.eq]
  let A' : ι → Matrix κ κ ℝ := fun k ↦ R * A k * R
  have hA'_pd : ∀ k, (A' k).PosDef := fun k ↦ posDef_congr_symm (hA k) hR_symm hR_unit
  have hA'_tr : ∀ k, (A' k).trace = (A k * B).trace := fun k ↦ by
    change (R * A k * R).trace = (A k * B).trace
    rw [Matrix.trace_mul_cycle, hRR, Matrix.trace_mul_comm]
  have hG_pd : G.PosDef := by
    refine posDef_sum_smul hA fun k ↦ ?_
    rw [← hA'_tr k]
    exact posDef_trace_pos (hA'_pd k)
  let M : Matrix κ κ ℝ := CFC.sqrt (∑ k, (A' k).trace • A' k)
  have hW_eq : W = R⁻¹ * M * R⁻¹ := by
    have hW0 : W = R⁻¹ * CFC.sqrt (R * G * R) * R⁻¹ :=
      inv_geometricMean_eq_inv_sqrt_sandwich hB hG_pd
    have hRGR : R * G * R = ∑ k, (A' k).trace • A' k := by
      simp only [G, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hA'_tr k]
    rw [hW0, hRGR]
  let Z' : Matrix κ κ ℝ := R⁻¹ * Z * R⁻¹
  have hZ'_symm : Z'.IsSymm := by
    change (R⁻¹ * Z * R⁻¹)ᵀ = R⁻¹ * Z * R⁻¹
    rw [transpose_mul, transpose_mul, hRinv_symm.eq, hZ.eq, Matrix.mul_assoc]
  have hlhs_eq : ∀ k, (A k * Z).trace = (A' k * Z').trace := fun k ↦ by
    change (A k * Z).trace = ((R * A k * R) * (R⁻¹ * Z * R⁻¹)).trace
    calc (A k * Z).trace
        = ((A k * (R * R⁻¹) * Z * R⁻¹) * R).trace := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_assoc,
              Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = ((R * A k * R) * (R⁻¹ * Z * R⁻¹)).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hrhs_eq : (Z' * M * Z' * M).trace = (Z * (W * Z * W)).trace := by
    rw [hW_eq]
    change ((R⁻¹ * Z * R⁻¹) * M * (R⁻¹ * Z * R⁻¹) * M).trace =
      (Z * ((R⁻¹ * M * R⁻¹) * Z * (R⁻¹ * M * R⁻¹))).trace
    calc ((R⁻¹ * Z * R⁻¹) * M * (R⁻¹ * Z * R⁻¹) * M).trace
        = (R⁻¹ * (Z * (R⁻¹ * M * R⁻¹ * Z * R⁻¹ * M))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Z * ((R⁻¹ * M * R⁻¹) * Z * (R⁻¹ * M * R⁻¹))).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hid := domination_identity hA'_pd hZ'_symm
  change ∑ k, (A' k * Z').trace ^ 2 ≤ (Z' * M * Z' * M).trace at hid
  simpa only [hlhs_eq, hrhs_eq] using hid

/-- Bilinear trace form of the General Domination Lemma:
$\mathrm{tr}(Z \sum_k \mathrm{tr}(A_k Z)\,A_k) \le \mathrm{tr}(Z (W Z W))$. -/
theorem trace_mul_sum_trace_smul_le_trace_mul_geometricMean
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosDef)
    {B : Matrix κ κ ℝ} (hB : B.PosDef)
    {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    let G := ∑ k, (A k * B).trace • A k
    let W := TauCeti.geometricMean G B⁻¹
    (Z * ∑ k, (A k * Z).trace • A k).trace ≤ (Z * (W * Z * W)).trace := by
  intro G W
  have hlhs : (Z * ∑ k, (A k * Z).trace • A k).trace = ∑ k, (A k * Z).trace ^ 2 := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Z (A k), sq]
  rw [hlhs]
  exact domination_general hA hB hZ

/-- Operator-positivity trace form of the General Domination Lemma:
$0 \le \mathrm{tr}(Z (W Z W - \sum_k \mathrm{tr}(A_k Z)\,A_k))$. -/
theorem sub_trace_domination_nonneg
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : ι → Matrix κ κ ℝ} (hA : ∀ k, (A k).PosDef)
    {B : Matrix κ κ ℝ} (hB : B.PosDef)
    {Z : Matrix κ κ ℝ} (hZ : Z.IsSymm) :
    let G := ∑ k, (A k * B).trace • A k
    let W := TauCeti.geometricMean G B⁻¹
    0 ≤ (Z * (W * Z * W - ∑ k, (A k * Z).trace • A k)).trace := by
  intro G W
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg]
  exact trace_mul_sum_trace_smul_le_trace_mul_geometricMean hA hB hZ

end GeneralDomination

end Papers.arxiv_2106_00293
