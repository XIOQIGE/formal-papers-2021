module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Gianluca Priori,
   Simone Sagratella, "On the solution of monotone nested variational inequalities",
   arXiv:2105.13463, https://arxiv.org/abs/2105.13463. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nested Variational Inequalities and the Projected Averaging Tikhonov Algorithm (PATA)

Core definitions and foundational properties for Lampariello, Priori, and Sagratella,
*On the solution of monotone nested variational inequalities* (`arXiv:2105.13463`, Sections 2–3).

## Main declarations

- `Papers.«arxiv-2105.13463».solSet`: lower-level variational inequality solution set
  $\mathrm{SOL}(F, Y)$.
- `Papers.«arxiv-2105.13463».IsNestedVISol`: nested variational inequality $\mathrm{VI}(G,
  \mathrm{SOL}(F, Y))$.
- `Papers.«arxiv-2105.13463».IsMonotonePlusOn`: monotone plus operator property on a set $Y$.
- `Papers.«arxiv-2105.13463».tikhonovOp`: Tikhonov regularized operator $\Phi_\tau(x) = F(x) +
  \tau^{-1} G(x)$.
- `Papers.«arxiv-2105.13463».opSupNorm`: uniform operator norm supremum $\sup_{y \in Y}
  \Vert\Psi(y)\Vert$.
- `Papers.«arxiv-2105.13463».IsApproxVISol` and `Papers.«arxiv-2105.13463».IsApproxDualVISol`:
  $\varepsilon$-approximate primal and dual variational inequality solution predicates.
- `Papers.«arxiv-2105.13463».naturalResidual`: natural residual merit function
  $U(x) = \Vert P_K(x - \Psi(x)) - x \Vert$.
- `Papers.«arxiv-2105.13463».PataIterate`, `Papers.«arxiv-2105.13463».pataSeq`, and
  `Papers.«arxiv-2105.13463».pataOuterSeq`: state evolution and outer sequence of the Projected
  Averaging Tikhonov Algorithm (Algorithm `al:algo`).

## Source correspondence

- `eq:VIbasic`, `eq:pureh`: `solSet`, `IsNestedVISol`, and convexity/compactness/nonemptiness
  properties of `solSet`.
- `sec:mot` (monotone plus): `IsMonotonePlusOn`.
- `sec:algo` (Tikhonov operator & bounds): `tikhonovOp`, `opSupNorm`, and Lipschitz/norm lemmas.
- `eq: inexact optimality`, `eq: subproblem inexact optimality dual`, `eq:meritU`, `eq:meritV`:
  `IsApproxVISol`, `IsApproxDualVISol`, `naturalResidual`.
- `al:algo`: `PataIterate`, `pataInit`, `pataNext`, `pataSeq`, `pataOuterSeq`.

## Formalization notes

None in this module; see `Papers/arxiv-2105.13463/README.md` (`## Formalization Notes`) for
constant adjustments in Theorems `th:ftermination` and `th:ftermination easy`.
-/

namespace Papers.arxiv_2105_13463

open Filter Topology

public section

section NormBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform operator norm supremum $\sup_{y \in Y} \Vert \Psi(y) \Vert$ over `Y`. -/
noncomputable def opSupNorm (Y : Set E) (Ψ : E → E) : ℝ :=
  sSup ((fun y ↦ ‖Ψ y‖) '' Y)

/-- Definitional unfolding of `opSupNorm`. -/
lemma opSupNorm_def (Y : Set E) (Ψ : E → E) :
    opSupNorm Y Ψ = sSup ((fun y ↦ ‖Ψ y‖) '' Y) := by
  rfl

/-- Pointwise bound `‖Ψ y‖ ≤ opSupNorm Y Ψ` on a compact set `Y` for continuous `Ψ`. -/
theorem norm_le_opSupNorm {Y : Set E} (hcomp : IsCompact Y) {Ψ : E → E}
    (hΨ : ContinuousOn Ψ Y) {y : E} (hy : y ∈ Y) :
    ‖Ψ y‖ ≤ opSupNorm Y Ψ := by
  have hbdd : BddAbove ((fun z ↦ ‖Ψ z‖) '' Y) :=
    (hcomp.image_of_continuousOn hΨ.norm).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- Nonnegativity of `opSupNorm Y Ψ` when `Y` is nonempty and compact and `Ψ` is continuous. -/
theorem opSupNorm_nonneg {Y : Set E} (hne : Y.Nonempty) (hcomp : IsCompact Y) {Ψ : E → E}
    (hΨ : ContinuousOn Ψ Y) : 0 ≤ opSupNorm Y Ψ := by
  obtain ⟨y₀, hy₀⟩ := hne
  exact (norm_nonneg (Ψ y₀)).trans (norm_le_opSupNorm hcomp hΨ hy₀)

/-- Diameter bound `‖v - y‖ ≤ Metric.diam Y` for points in a compact set `Y`. -/
theorem norm_sub_le_diam {Y : Set E} (hcomp : IsCompact Y) {v y : E} (hv : v ∈ Y) (hy : y ∈ Y) :
    ‖v - y‖ ≤ Metric.diam Y := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hcomp.isBounded hv hy

end NormBounds

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Solution set $\mathrm{SOL}(F, Y)$ of the lower-level variational inequality
`VI(Y, F)` (`eq:VIbasic`). -/
def solSet (Y : Set E) (F : E → E) : Set E :=
  {x : E | GameTheory.IsVariationalInequalitySol Y F x}

/-- Definitional unfolding of `solSet`. -/
lemma solSet_def (Y : Set E) (F : E → E) :
    solSet Y F = {x : E | GameTheory.IsVariationalInequalitySol Y F x} := by
  rfl

/-- Membership characterization of `solSet`. -/
@[simp, grind =]
lemma mem_solSet_iff {Y : Set E} {F : E → E} {x : E} :
    x ∈ solSet Y F ↔ GameTheory.IsVariationalInequalitySol Y F x := by
  rfl

/-- Every point of `solSet Y F` lies in `Y`. -/
lemma solSet_subset {Y : Set E} {F : E → E} : solSet Y F ⊆ Y := by
  intro _ hx
  exact hx.mem

/-- Under monotonicity and continuity of `F` on a convex set `Y`, `solSet Y F` is convex. -/
theorem solSet_convex {Y : Set E} (hconv : Convex ℝ Y) {F : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn Y F) (hcont : ContinuousOn F Y) :
    Convex ℝ (solSet Y F) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_solSet_iff, GameTheory.isVariationalInequalitySol_iff_minty hconv hmono hcont] at *
  refine ⟨hconv hx₁.1 hx₂.1 ha hb hab, fun y hy ↦ ?_⟩
  have hlin : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
    calc y - (a • x₁ + b • x₂)
        = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
      _ = a • (y - x₁) + b • (y - x₂) := by simp only [add_smul, smul_sub]; abel
  rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx₁.2 y hy)) (mul_nonneg hb (hx₂.2 y hy))

/-- When `Y` is compact and `F` is continuous on `Y`, `solSet Y F` is compact. -/
theorem solSet_isCompact {Y : Set E} (hcomp : IsCompact Y) {F : E → E}
    (hcont : ContinuousOn F Y) : IsCompact (solSet Y F) :=
  GameTheory.isCompact_setOf_isVariationalInequalitySol hcomp hcont

/-- In finite dimensions, `solSet Y F` is nonempty whenever `Y` is nonempty, compact, and
convex and `F` is continuous on `Y`. -/
theorem solSet_nonempty [FiniteDimensional ℝ E] {Y : Set E} (hne : Y.Nonempty)
    (hcomp : IsCompact Y) (hconv : Convex ℝ Y) {F : E → E} (hcont : ContinuousOn F Y) :
    (solSet Y F).Nonempty :=
  GameTheory.exists_isVariationalInequalitySol_of_compact_convex hne hcomp hconv hcont

/-- A point `x : E` solves the nested variational inequality $\mathrm{VI}(G, \mathrm{SOL}(F, Y))$
(`eq:pureh`). -/
def IsNestedVISol (Y : Set E) (F G : E → E) (x : E) : Prop :=
  GameTheory.IsVariationalInequalitySol (solSet Y F) G x

/-- Definitional unfolding of `IsNestedVISol`. -/
lemma isNestedVISol_def (Y : Set E) (F G : E → E) (x : E) :
    IsNestedVISol Y F G x = GameTheory.IsVariationalInequalitySol (solSet Y F) G x := by
  rfl

/-- Equivalence unfolding `IsNestedVISol`. -/
@[simp, grind =]
lemma isNestedVISol_iff {Y : Set E} {F G : E → E} {x : E} :
    IsNestedVISol Y F G x ↔ GameTheory.IsVariationalInequalitySol (solSet Y F) G x := by
  rfl

/-- An operator `G : E → E` is *monotone plus* on `Y` if it is monotone on `Y` and
$\langle G(x) - G(y), x - y \rangle = 0 \implies G(x) = G(y)$ for all $x, y \in Y$. -/
def IsMonotonePlusOn (Y : Set E) (G : E → E) : Prop :=
  GameTheory.IsMonotoneOperatorOn Y G ∧
    ∀ x ∈ Y, ∀ y ∈ Y, inner ℝ (G x - G y) (x - y) = 0 → G x = G y

/-- Definitional unfolding of `IsMonotonePlusOn`. -/
lemma isMonotonePlusOn_def (Y : Set E) (G : E → E) :
    IsMonotonePlusOn Y G = (GameTheory.IsMonotoneOperatorOn Y G ∧
      ∀ x ∈ Y, ∀ y ∈ Y, inner ℝ (G x - G y) (x - y) = 0 → G x = G y) := by
  rfl

/-- Equivalence unfolding `IsMonotonePlusOn`. -/
@[grind =]
lemma isMonotonePlusOn_iff {Y : Set E} {G : E → E} :
    IsMonotonePlusOn Y G ↔ GameTheory.IsMonotoneOperatorOn Y G ∧
      ∀ x ∈ Y, ∀ y ∈ Y, inner ℝ (G x - G y) (x - y) = 0 → G x = G y := by
  rfl

/-- The Tikhonov regularized operator $\Phi_\tau(x) = F(x) + \tau^{-1} G(x)$. -/
noncomputable def tikhonovOp (F G : E → E) (τ : ℝ) (x : E) : E :=
  F x + τ⁻¹ • G x

/-- Definitional unfolding of `tikhonovOp`. -/
lemma tikhonovOp_def (F G : E → E) (τ : ℝ) :
    tikhonovOp F G τ = fun x ↦ F x + τ⁻¹ • G x := by
  rfl

/-- Pointwise evaluation of `tikhonovOp`. -/
@[simp, grind =]
lemma tikhonovOp_apply (F G : E → E) (τ : ℝ) (x : E) :
    tikhonovOp F G τ x = F x + τ⁻¹ • G x := by
  rfl

/-- The Tikhonov operator `tikhonovOp F G τ` is monotone on `Y` whenever `F` and `G` are monotone
on `Y` and `0 ≤ τ`. -/
theorem isMonotoneOperatorOn_tikhonovOp {Y : Set E} {F G : E → E}
    (hF : GameTheory.IsMonotoneOperatorOn Y F) (hG : GameTheory.IsMonotoneOperatorOn Y G)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    GameTheory.IsMonotoneOperatorOn Y (tikhonovOp F G τ) := by
  intro x hx y hy
  have hsplit : tikhonovOp F G τ x - tikhonovOp F G τ y =
      (F x - F y) + τ⁻¹ • (G x - G y) := by
    simp only [tikhonovOp_apply, smul_sub]
    abel
  rw [hsplit, inner_add_left, real_inner_smul_left]
  exact add_nonneg (hF x hx y hy) (mul_nonneg (inv_nonneg.mpr hτ) (hG x hx y hy))

/-- Lipschitz bound on `tikhonovOp F G τ` over `Y` with constant `LF + LG` when `1 ≤ τ`. -/
theorem norm_tikhonovOp_sub_le_of_one_le {Y : Set E} {F G : E → E} {LF LG : ℝ}
    (hF : ∀ x ∈ Y, ∀ y ∈ Y, ‖F x - F y‖ ≤ LF * ‖x - y‖)
    (hG : ∀ x ∈ Y, ∀ y ∈ Y, ‖G x - G y‖ ≤ LG * ‖x - y‖)
    {τ : ℝ} (hτ : 1 ≤ τ) {x y : E} (hx : x ∈ Y) (hy : y ∈ Y) :
    ‖tikhonovOp F G τ x - tikhonovOp F G τ y‖ ≤ (LF + LG) * ‖x - y‖ := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hinv_le : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
  have hsplit : tikhonovOp F G τ x - tikhonovOp F G τ y =
      (F x - F y) + τ⁻¹ • (G x - G y) := by
    simp only [tikhonovOp_apply, smul_sub]
    abel
  calc ‖tikhonovOp F G τ x - tikhonovOp F G τ y‖
      ≤ ‖F x - F y‖ + ‖τ⁻¹ • (G x - G y)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = ‖F x - F y‖ + τ⁻¹ * ‖G x - G y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
    _ ≤ LF * ‖x - y‖ + 1 * (LG * ‖x - y‖) := by
        gcongr
        · exact hF x hx y hy
        · exact hG x hx y hy
    _ = (LF + LG) * ‖x - y‖ := by ring

/-- Continuity of `tikhonovOp F G τ` on `Y` from continuity of `F` and `G` on `Y`. -/
theorem continuousOn_tikhonovOp {Y : Set E} {F G : E → E}
    (hF : ContinuousOn F Y) (hG : ContinuousOn G Y) (τ : ℝ) :
    ContinuousOn (tikhonovOp F G τ) Y :=
  hF.add (continuousOn_const.smul hG)

/-- Uniform bound on `‖tikhonovOp F G τ y‖` over `Y` when `1 ≤ τ`. -/
theorem norm_tikhonovOp_le_of_one_le {Y : Set E} (hne : Y.Nonempty) (hcomp : IsCompact Y)
    {F G : E → E} (hF : ContinuousOn F Y) (hG : ContinuousOn G Y) {τ : ℝ} (hτ : 1 ≤ τ)
    {y : E} (hy : y ∈ Y) :
    ‖tikhonovOp F G τ y‖ ≤ opSupNorm Y F + opSupNorm Y G := by
  have hτ_pos : 0 < τ := zero_lt_one.trans_le hτ
  have hinv_le : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
  have hG_nonneg : 0 ≤ opSupNorm Y G := opSupNorm_nonneg hne hcomp hG
  calc ‖tikhonovOp F G τ y‖
      ≤ ‖F y‖ + ‖τ⁻¹ • G y‖ := norm_add_le _ _
    _ = ‖F y‖ + τ⁻¹ * ‖G y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
    _ ≤ opSupNorm Y F + 1 * opSupNorm Y G := by
        gcongr
        · exact norm_le_opSupNorm hcomp hF hy
        · exact norm_le_opSupNorm hcomp hG hy
    _ = opSupNorm Y F + opSupNorm Y G := by ring

/-- A point `x` is an `ε`-approximate primal solution of `VI(K, Ψ)` (`eq: inexact optimality`)
if `x ∈ K` and `-ε ≤ inner ℝ (Ψ x) (y - x)` for all `y ∈ K`. -/
def IsApproxVISol (K : Set E) (Ψ : E → E) (ε : ℝ) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ x) (y - x)

/-- Definitional unfolding of `IsApproxVISol`. -/
lemma isApproxVISol_def (K : Set E) (Ψ : E → E) (ε : ℝ) (x : E) :
    IsApproxVISol K Ψ ε x = (x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ x) (y - x)) := by
  rfl

/-- Logical equivalence unfolding `IsApproxVISol`. -/
@[grind =]
lemma isApproxVISol_iff {K : Set E} {Ψ : E → E} {ε : ℝ} {x : E} :
    IsApproxVISol K Ψ ε x ↔ x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ x) (y - x) := by
  rfl

/-- Membership extraction from `IsApproxVISol`. -/
lemma IsApproxVISol.mem {K : Set E} {Ψ : E → E} {ε : ℝ} {x : E}
    (h : IsApproxVISol K Ψ ε x) : x ∈ K := by
  exact h.1

/-- Variational inequality bound extraction from `IsApproxVISol`. -/
lemma IsApproxVISol.le_inner {K : Set E} {Ψ : E → E} {ε : ℝ} {x y : E}
    (h : IsApproxVISol K Ψ ε x) (hy : y ∈ K) : -ε ≤ inner ℝ (Ψ x) (y - x) := by
  exact h.2 y hy

/-- Zero-tolerance approximate primal VI solution coincides with exact VI solution. -/
theorem isApproxVISol_zero_iff {K : Set E} {Ψ : E → E} {x : E} :
    IsApproxVISol K Ψ 0 x ↔ GameTheory.IsVariationalInequalitySol K Ψ x := by
  simp [IsApproxVISol, GameTheory.isVariationalInequalitySol_iff]

/-- A point `x` is an `ε`-approximate dual solution of `VI(K, Ψ)`
(`eq: subproblem inexact optimality dual`) if `x ∈ K` and `-ε ≤ inner ℝ (Ψ y) (y - x)` for all
`y ∈ K`. -/
def IsApproxDualVISol (K : Set E) (Ψ : E → E) (ε : ℝ) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ y) (y - x)

/-- Definitional unfolding of `IsApproxDualVISol`. -/
lemma isApproxDualVISol_def (K : Set E) (Ψ : E → E) (ε : ℝ) (x : E) :
    IsApproxDualVISol K Ψ ε x = (x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ y) (y - x)) := by
  rfl

/-- Logical equivalence unfolding `IsApproxDualVISol`. -/
@[grind =]
lemma isApproxDualVISol_iff {K : Set E} {Ψ : E → E} {ε : ℝ} {x : E} :
    IsApproxDualVISol K Ψ ε x ↔ x ∈ K ∧ ∀ y ∈ K, -ε ≤ inner ℝ (Ψ y) (y - x) := by
  rfl

/-- Membership extraction from `IsApproxDualVISol`. -/
lemma IsApproxDualVISol.mem {K : Set E} {Ψ : E → E} {ε : ℝ} {x : E}
    (h : IsApproxDualVISol K Ψ ε x) : x ∈ K := by
  exact h.1

/-- Variational inequality bound extraction from `IsApproxDualVISol`. -/
lemma IsApproxDualVISol.le_inner {K : Set E} {Ψ : E → E} {ε : ℝ} {x y : E}
    (h : IsApproxDualVISol K Ψ ε x) (hy : y ∈ K) : -ε ≤ inner ℝ (Ψ y) (y - x) := by
  exact h.2 y hy

/-- For a monotone operator `Ψ` on `K`, every `ε`-approximate primal VI solution is also an
`ε`-approximate dual VI solution. -/
theorem IsApproxVISol.toDual {K : Set E} {Ψ : E → E}
    (hmono : GameTheory.IsMonotoneOperatorOn K Ψ) {ε : ℝ} {x : E}
    (hx : IsApproxVISol K Ψ ε x) : IsApproxDualVISol K Ψ ε x := by
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  have hm := hmono y hy x hx.1
  rw [inner_sub_left] at hm
  linarith [hx.2 y hy]

/-- Natural residual map $U(x) = \Vert P_K(x - \Psi(x)) - x \Vert$ (`eq:meritU`, `eq:meritV`). -/
noncomputable def naturalResidual (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (Ψ : E → E) (x : E) : ℝ :=
  ‖GameTheory.hilbertProjection K hne hcomp hconv (x - Ψ x) - x‖

/-- Definitional unfolding of `naturalResidual`. -/
lemma naturalResidual_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (Ψ : E → E) (x : E) :
    naturalResidual K hne hcomp hconv Ψ x =
      ‖GameTheory.hilbertProjection K hne hcomp hconv (x - Ψ x) - x‖ := by
  rfl

/-- Nonnegativity of `naturalResidual`. -/
lemma naturalResidual_nonneg (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (Ψ : E → E) (x : E) :
    0 ≤ naturalResidual K hne hcomp hconv Ψ x := by
  exact norm_nonneg _

/-- The natural residual vanishes at `x` if and only if `x` solves `VI(K, Ψ)`. -/
theorem naturalResidual_eq_zero_iff (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (Ψ : E → E) (x : E) :
    naturalResidual K hne hcomp hconv Ψ x = 0 ↔ GameTheory.IsVariationalInequalitySol K Ψ x := by
  rw [naturalResidual_def, norm_eq_zero, sub_eq_zero,
    GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv one_pos,
    one_smul]

/-- Iteration record of the Projected Averaging Tikhonov Algorithm (Algorithm `al:algo`),
storing current primal point $y^k$, averaged point $z^k$, outer counter $i_k$, restart index
$l_k$, full inner history $j \mapsto y^j$, and outer history $m \mapsto w^m$. -/
@[ext]
structure PataIterate (E : Type*) where
  /-- Current projected iterate $y^k$. -/
  y : E
  /-- Current weighted-average iterate $z^k$. -/
  z : E
  /-- Current outer iteration counter $i_k$. -/
  outerIdx : ℕ
  /-- Index $l_k$ of the start of the current inner subproblem cycle. -/
  restartIdx : ℕ
  /-- History of projected iterates $j \mapsto y^j$ for $j \le k$. -/
  yHist : ℕ → E
  /-- History of outer iterates $m \mapsto w^m$ for $m \le i_k$. -/
  wHist : ℕ → E

/-- Initial state $k = 0$ of PATA starting at $w^0 = z^0 = y^0 \in Y$ with $i = l = 0$. -/
@[expose] def pataInit (y₀ : E) : PataIterate E where
  y := y₀
  z := y₀
  outerIdx := 0
  restartIdx := 0
  yHist := fun _ ↦ y₀
  wHist := fun _ ↦ y₀

/-- One step $k \mapsto k + 1$ of PATA (Algorithm `al:algo`, steps `(S.1)`–`(S.4)`). -/
@[expose] noncomputable def pataNext (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (k : ℕ) (s : PataIterate E) : PataIterate E := by
  classical
  let εk := barEps s.outerIdx
  let τk := barTau s.outerIdx
  let yNext := GameTheory.hilbertProjection Y hne hcomp hconv
    (s.y - gamma (k - s.restartIdx) • tikhonovOp F G τk s.y)
  let yHistNext := Function.update s.yHist (k + 1) yNext
  let denom := ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx)
  let zNext := denom⁻¹ •
    ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) • yHistNext j
  exact if IsApproxVISol Y (tikhonovOp F G τk) εk zNext then
    { y := yNext
      z := zNext
      outerIdx := s.outerIdx + 1
      restartIdx := k + 1
      yHist := yHistNext
      wHist := Function.update s.wHist (s.outerIdx + 1) zNext }
  else
    { y := yNext
      z := zNext
      outerIdx := s.outerIdx
      restartIdx := s.restartIdx
      yHist := yHistNext
      wHist := s.wHist }

/-- Full PATA trajectory $k \mapsto (y^k, z^k, i_k, l_k, y^{\le k}, w^{\le i_k})$. -/
@[expose] noncomputable def pataSeq (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (y₀ : E) : ℕ → PataIterate E
  | 0 => pataInit y₀
  | k + 1 => pataNext Y hne hcomp hconv F G barEps barTau gamma k
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k)

/-- The outer sequence $\{w^m\}_{m \in \mathbb{N}}$ extracted from PATA whenever the outer counter
reaches $m$ (defaulting to $y_0$ if $m$ is never reached). -/
noncomputable def pataOuterSeq (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ)
    (y₀ : E) (m : ℕ) : E := by
  classical
  exact if h : ∃ k, m ≤ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx then
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (Nat.find h)).wHist m
  else y₀

/-- At $k = 0$, `pataSeq` equals `pataInit y₀`. -/
@[simp]
lemma pataSeq_zero (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) :
    pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ 0 = pataInit y₀ :=
  rfl

/-- Step recurrence for `pataSeq`. -/
lemma pataSeq_succ (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (k : ℕ) :
    pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1) =
      pataNext Y hne hcomp hconv F G barEps barTau gamma k
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k) :=
  rfl

/-- Every projected iterate $y^k$ of PATA lies in $Y$ whenever $y^0 \in Y$. -/
theorem pataSeq_y_mem (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) {y₀ : E}
    (hy₀ : y₀ ∈ Y) (k : ℕ) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y ∈ Y := by
  cases k with
  | zero => exact hy₀
  | succ k =>
    simp only [pataSeq_succ, pataNext]
    split_ifs <;> exact GameTheory.hilbertProjection_mem Y hne hcomp hconv _

/-- Invariant `restartIdx ≤ k` and `yHist j = (pataSeq ... j).y` for all `j ≤ k`. -/
theorem pataSeq_invariants (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) :
    ∀ k, (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).restartIdx ≤ k ∧
      ∀ j ≤ k, (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).yHist j =
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ j).y := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rfl
  | succ k ih =>
    obtain ⟨hl, hhist⟩ := ih
    simp only [pataSeq_succ, pataNext]
    split_ifs with htrig
    · refine ⟨le_rfl, fun j hj ↦ ?_⟩
      rcases Nat.of_le_succ hj with hjk | rfl
      · simp only [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hjk)), hhist j hjk]
      · simp only [Function.update_self, pataSeq_succ, pataNext]
        split_ifs
        rfl
    · refine ⟨Nat.le_succ_of_le hl, fun j hj ↦ ?_⟩
      rcases Nat.of_le_succ hj with hjk | rfl
      · simp only [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hjk)), hhist j hjk]
      · simp only [Function.update_self, pataSeq_succ, pataNext]
        split_ifs
        rfl

/-- Every averaged iterate $z^k$ of PATA lies in $Y$ whenever $y^0 \in Y$ and $\gamma^m > 0$. -/
theorem pataSeq_z_mem (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) {y₀ : E}
    (hy₀ : y₀ ∈ Y) (hgamma : ∀ m, 0 < gamma m) (k : ℕ) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).z ∈ Y := by
  cases k with
  | zero => exact hy₀
  | succ k =>
    have hl : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).restartIdx ≤ k + 1 :=
      Nat.le_succ_of_le
        (pataSeq_invariants Y hne hcomp hconv F G barEps barTau gamma y₀ k).1
    have hmem_comb : ∀ {s : PataIterate E} {f : ℕ → E},
        s.restartIdx ≤ k + 1 →
        (∀ j ∈ Finset.Icc s.restartIdx (k + 1), f j ∈ Y) →
        (∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx))⁻¹ •
          ∑ j ∈ Finset.Icc s.restartIdx (k + 1), gamma (j - s.restartIdx) • f j ∈ Y := by
      intro s f hsl hpts
      set I := Finset.Icc s.restartIdx (k + 1)
      set D := ∑ j ∈ I, gamma (j - s.restartIdx)
      have hD : 0 < D := Finset.sum_pos (fun j _ ↦ hgamma _) (Finset.nonempty_Icc.mpr hsl)
      have hsum_eq : D⁻¹ • ∑ j ∈ I, gamma (j - s.restartIdx) • f j =
          ∑ j ∈ I, (D⁻¹ * gamma (j - s.restartIdx)) • f j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_smul]
      rw [hsum_eq]
      refine hconv.sum_mem (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hD.le) (hgamma _).le) ?_ hpts
      rw [← Finset.mul_sum, inv_mul_cancel₀ hD.ne']
    have hpts : ∀ j ∈ Finset.Icc
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).restartIdx (k + 1),
        Function.update
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).yHist (k + 1)
          (GameTheory.hilbertProjection Y hne hcomp hconv
            ((pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y -
              gamma (k - (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).restartIdx) •
                tikhonovOp F G
                  (barTau (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx)
                  (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).y)) j ∈ Y := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rcases eq_or_ne j (k + 1) with rfl | hne_j
      · simp [GameTheory.hilbertProjection_mem]
      · rw [Function.update_of_ne hne_j,
          (pataSeq_invariants Y hne hcomp hconv F G barEps barTau gamma y₀ k).2 j
            (Nat.le_of_lt_succ (lt_of_le_of_ne hj.2 hne_j))]
        exact pataSeq_y_mem Y hne hcomp hconv F G barEps barTau gamma hy₀ j
    simp only [pataSeq_succ, pataNext]
    split_ifs <;> exact hmem_comb hl hpts

/-- Monotonicity of `outerIdx` along `pataSeq`. -/
theorem pataSeq_outerIdx_mono (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) :
    Monotone (fun k ↦ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  simp only [pataSeq_succ, pataNext]
  split_ifs <;> dsimp only <;> omega

/-- Whenever `outerIdx` advances at step `k`, `wHist (outerIdx k + 1)` equals `z (k + 1)` and
satisfies `IsApproxVISol Y (tikhonovOp F G (barTau (outerIdx k))) (barEps (outerIdx k))`. -/
theorem pataSeq_trigger_spec (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (k : ℕ)
    (hadv : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1) :
    let s := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k
    let s1 := pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)
    s1.wHist (s.outerIdx + 1) = s1.z ∧
      IsApproxVISol Y (tikhonovOp F G (barTau s.outerIdx)) (barEps s.outerIdx) s1.z := by
  dsimp only
  simp only [pataSeq_succ, pataNext] at hadv ⊢
  split_ifs at hadv ⊢ with htrig
  · exact ⟨by simp, htrig⟩
  · dsimp only at hadv; omega

/-- Stability of `wHist m` once `outerIdx ≥ m`. -/
theorem pataSeq_wHist_stable (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E)
    {m k₁ k₂ : ℕ} (hk₁ : m ≤ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k₁).outerIdx)
    (hk₁₂ : k₁ ≤ k₂) :
    (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k₂).wHist m =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k₁).wHist m := by
  induction k₂, hk₁₂ using Nat.le_induction with
  | base => rfl
  | succ k hk_le ih =>
    have hmon := pataSeq_outerIdx_mono Y hne hcomp hconv F G barEps barTau gamma y₀
    have hm_le : m ≤ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx :=
      hk₁.trans (hmon hk_le)
    rw [← ih]
    simp only [pataSeq_succ, pataNext]
    split_ifs with htrig
    · dsimp only
      rw [Function.update_of_ne]
      omega
    · rfl

/-- When `outerIdx` reaches `m + 1`, `pataOuterSeq ... (m + 1)` is an approximate primal solution
of the `m`-th Tikhonov subproblem. -/
theorem pataOuterSeq_spec (Y : Set E) (hne : Y.Nonempty) (hcomp : IsComplete Y)
    (hconv : Convex ℝ Y) (F G : E → E) (barEps barTau gamma : ℕ → ℝ) (y₀ : E) (m : ℕ)
    (hreach : ∃ k, m + 1 ≤ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx) :
    IsApproxVISol Y (tikhonovOp F G (barTau m)) (barEps m)
      (pataOuterSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (m + 1)) := by
  have hout : pataOuterSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (m + 1) =
      (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (Nat.find hreach)).wHist (m + 1) := by
    unfold pataOuterSeq
    exact dite_eq_left hreach
  rw [hout]
  generalize hk₀_def : Nat.find hreach = k₀
  have hk₀_ge : m + 1 ≤ (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k₀).outerIdx :=
    hk₀_def ▸ Nat.find_spec hreach
  cases k₀ with
  | zero =>
    rw [pataSeq_zero] at hk₀_ge
    dsimp [pataInit] at hk₀_ge
    omega
  | succ k =>
    have hlt : k < Nat.find hreach := hk₀_def ▸ Nat.lt_succ_self k
    have hk_lt : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx < m + 1 :=
      Nat.lt_of_not_ge (Nat.find_min hreach hlt)
    have hadv : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx =
        (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1 := by
      have hstep : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ (k + 1)).outerIdx ≤
          (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx + 1 := by
        simp only [pataSeq_succ, pataNext]
        split_ifs <;> dsimp only <;> omega
      omega
    have hm_eq : (pataSeq Y hne hcomp hconv F G barEps barTau gamma y₀ k).outerIdx = m := by
      omega
    obtain ⟨hw_eq, hspec⟩ :=
      pataSeq_trigger_spec Y hne hcomp hconv F G barEps barTau gamma y₀ k hadv
    rw [hm_eq] at hw_eq hspec
    rw [hw_eq]
    exact hspec

end BasicDefs

end

end Papers.arxiv_2105_13463
