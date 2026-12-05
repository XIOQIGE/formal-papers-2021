module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Papers.arxiv_2111_00409.QuadraticProgram

/-!
# Steady-State Constraint Set, Input Representers, and Main Infinite-Dimensional Optimization

This module formalizes the Hilbert-space steady-state constraint sets `𝒢_k([δ_low, δ_high])`
(both finite `ℝ` and extended-real `EReal` endpoints `-∞ ≤ δ_low ≤ δ_high ≤ +∞`) and their
non-emptiness, closedness, and convexity, the Riesz representer `φ_τ^u` of continuous linear
input-convolution functionals, the extended-real indicator formulation `𝒥(g)`, existence and
finite-dimensional reduction of solutions to the main infinite-dimensional regularized empirical
loss minimization problem (for convex strictly increasing `ρ`), uniqueness of the infinite-
dimensional minimizer (for strictly convex strictly increasing `ρ`), and the equality-constrained
quadratic estimation corollary (both unique `g⋆` and KKT Lagrange-multiplier existence without
linear independence, and the closed-form solution `closedFormGStar` under linear independence) from
Sections IV-C and IV-D and Appendices A-C–A-F of Mohammad Khosravi and Roy S. Smith,
*"Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain"*
(`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.steadyStateConstraintSet`,
  `Papers.arxiv_2111_00409.steadyStateConstraintSetEReal`,
  `Papers.arxiv_2111_00409.steadyStateWitness`,
  `Papers.arxiv_2111_00409.steadyStateConstraintSet_nonempty_isClosed_convex`, and
  `Papers.arxiv_2111_00409.steadyStateConstraintSetEReal_nonempty_isClosed_convex`: the finite and
  extended-real steady-state gain constraint sets `𝒢_k([δ_low, δ_high])`, the explicit feasibility
  witness `h = (δ / ⟪φ₀, k_τ⟫_H) k_τ`, and non-emptiness, closedness, and convexity.
* `Papers.arxiv_2111_00409.inputConvRep`, `Papers.arxiv_2111_00409.existsUnique_inputConvRep`,
  `Papers.arxiv_2111_00409.inputConvRep_apply`: the Riesz representer `φ_τ^u ∈ H` of any
  continuous linear functional `L : H →L[ℝ] ℝ` and its pointwise section evaluation formula.
* `Papers.arxiv_2111_00409.infiniteDimObjective`,
  `Papers.arxiv_2111_00409.infiniteDimObjectiveWithTopEReal`,
  `Papers.arxiv_2111_00409.exists_isMinOn_infiniteDimObjective_ereal`,
  `Papers.arxiv_2111_00409.existsUnique_isMinOn_infiniteDimObjective_ereal`,
  `Papers.arxiv_2111_00409.exists_isMinOn_infiniteDimObjective`,
  `Papers.arxiv_2111_00409.existsUnique_isMinOn_infiniteDimObjective`,
  `Papers.arxiv_2111_00409.exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective`, and
  `isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective`:
  the infinite-dimensional regularized empirical loss problem (for both `EReal` and finite `ℝ`
  endpoints), global existence and finite-dimensional convex-program equivalence for convex
  strictly increasing `ρ`, and uniqueness for strictly convex strictly increasing `ρ`.
* `Papers.arxiv_2111_00409.infiniteDimQuadObj`,
  `Papers.arxiv_2111_00409.existsUnique_isMinOn_infiniteDimQuadObj_and_kkt`,
  `Papers.arxiv_2111_00409.closedFormGStar`, and
  `Papers.arxiv_2111_00409.isMinOn_infiniteDimQuadObj_closedFormGStar`: unique global optimality
  and KKT characterization for the equality-constrained quadratic estimation problem (both without
  and with linear independence of `φ₀, …, φ_{n_D}`).

## Source correspondence

* `sec_04_MainOptimization.tex`, `\label{thm:G_nonempty_closed_convex}`
  (line 269; proof moved in `v2` to `sec_99_Appendix.tex`, line 348, with `\label{eqn:h_in_G}` and
  `\label{eqn:G_union}`): `steadyStateConstraintSet`, `steadyStateConstraintSetEReal`,
  `steadyStateWitness`, `steadyStateConstraintSet_eq_inter`,
  `steadyStateConstraintSetEReal_eq_inter`, `steadyStateConstraintSet_nonempty_isClosed_convex`,
  `steadyStateConstraintSetEReal_nonempty_isClosed_convex`.
* `sec_04_MainOptimization.tex`, lines
  288–304, and `sec_99_Appendix.tex`, line 380:
  `inputConvRep`, `inner_inputConvRep`, `existsUnique_inputConvRep`, `inputConvRep_apply`.
* `sec_04_MainOptimization.tex`, `\label{thm:main_thm}` (line 340;
  proof moved in `v2` to `sec_99_Appendix.tex`, line 390,
  with `\label{eqn:J}`), `\label{eqn:opt_dc_gain_2}`:
  `infiniteDimObjective`, `infiniteDimObjectiveWithTop`, `infiniteDimObjectiveWithTopEReal`,
  `exists_isMinOn_infiniteDimObjective_ereal`, `existsUnique_isMinOn_infiniteDimObjective_ereal`,
  `exists_isMinOn_infiniteDimObjective`, `existsUnique_isMinOn_infiniteDimObjective`,
  `exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective`,
  `isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective`.
* `sec_04_MainOptimization.tex`, `\label{cor:main_thm_SE}` (added in
  `v2` at line 377), and `sec_99_Appendix.tex`, line 526: `infiniteDimQuadObj`,
  `existsUnique_isMinOn_infiniteDimQuadObj_and_kkt`, `closedFormGStar`,
  `isMinOn_infiniteDimQuadObj_closedFormGStar`.

## Formalization notes

* **Section IV-D, Main Theorem (`sec_04_MainOptimization.tex`, lines 163–165 and 340–359;
  `sec_99_Appendix.tex`, line 414)**: The text assumes `ρ : ℝ₊ → ℝ₊` is
  convex and strictly increasing, states in the proof (`sec_99_Appendix.tex`, line 414) that
  `ℛ(g) = ρ(‖g‖_H)` is strictly convex, and concludes uniqueness of the minimizer `g⋆`. Existence
  of a minimizer `g⋆` and equivalence with the finite-dimensional convex program hold whenever
  `ρ : ℝ₊ → ℝ₊` is convex and strictly increasing (`exists_isMinOn_infiniteDimObjective`), whereas
  uniqueness of `g⋆` requires `ρ` to be strictly convex and strictly increasing
  (`existsUnique_isMinOn_infiniteDimObjective`), since `ρ(r) = r` admits multiple global
  minimizers under Huber loss (constructed in `DiscreteTimeConfig.lean`).
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix

/-! ### Section 1: Steady-State Gain Constraint Set `𝒢_k([δ_low, δ_high])` -/

section SteadyStateConstraintSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nI : ℕ}

/-- The steady-state gain constraint set
`𝒢_k([δ_low, δ_high]) = {g ∈ H | ⟪φ₀, g⟫_H ∈ [δ_low, δ_high]}`. -/
def steadyStateConstraintSet (φ₀ : H) (δ_low δ_high : ℝ) : Set H :=
  {g : H | ⟪φ₀, g⟫_ℝ ∈ Set.Icc δ_low δ_high}

/-- Definitional expansion of `steadyStateConstraintSet`. -/
theorem steadyStateConstraintSet_def (φ₀ : H) (δ_low δ_high : ℝ) :
    steadyStateConstraintSet φ₀ δ_low δ_high =
      {g : H | ⟪φ₀, g⟫_ℝ ∈ Set.Icc δ_low δ_high} := by rfl

@[simp, grind =]
theorem mem_steadyStateConstraintSet_iff (φ₀ : H) (δ_low δ_high : ℝ) (g : H) :
    g ∈ steadyStateConstraintSet φ₀ δ_low δ_high ↔
      ⟪φ₀, g⟫_ℝ ∈ Set.Icc δ_low δ_high := by rfl

/-- Decomposition of `steadyStateConstraintSet φ₀ δ_low δ_high` as the intersection of two closed
half-spaces `{g | δ_low ≤ ⟪φ₀, g⟫_H} ∩ {g | ⟪φ₀, g⟫_H ≤ δ_high}`. -/
theorem steadyStateConstraintSet_eq_inter (φ₀ : H) (δ_low δ_high : ℝ) :
    steadyStateConstraintSet φ₀ δ_low δ_high =
      {g : H | δ_low ≤ ⟪φ₀, g⟫_ℝ} ∩ {g : H | ⟪φ₀, g⟫_ℝ ≤ δ_high} := by
  ext g; simp [steadyStateConstraintSet, Set.mem_Icc]

/-- The extended-real steady-state gain constraint set
`𝒢_k([δ_low, δ_high]) = {g ∈ H | (⟪φ₀, g⟫_H : EReal) ∈ [δ_low, δ_high]}` allowing `⊥` (`-∞`) and
`⊤` (`+∞`) endpoints. -/
def steadyStateConstraintSetEReal (φ₀ : H) (δ_low δ_high : EReal) : Set H :=
  {g : H | (⟪φ₀, g⟫_ℝ : EReal) ∈ Set.Icc δ_low δ_high}

/-- Definitional expansion of `steadyStateConstraintSetEReal`. -/
theorem steadyStateConstraintSetEReal_def (φ₀ : H) (δ_low δ_high : EReal) :
    steadyStateConstraintSetEReal φ₀ δ_low δ_high =
      {g : H | (⟪φ₀, g⟫_ℝ : EReal) ∈ Set.Icc δ_low δ_high} := by rfl

@[simp, grind =]
theorem mem_steadyStateConstraintSetEReal_iff (φ₀ : H) (δ_low δ_high : EReal) (g : H) :
    g ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ↔
      (⟪φ₀, g⟫_ℝ : EReal) ∈ Set.Icc δ_low δ_high := by rfl

/-- For finite real endpoints, `steadyStateConstraintSetEReal` agrees with
`steadyStateConstraintSet`. -/
theorem steadyStateConstraintSetEReal_coe (φ₀ : H) (δ_low δ_high : ℝ) :
    steadyStateConstraintSetEReal φ₀ (δ_low : EReal) (δ_high : EReal) =
      steadyStateConstraintSet φ₀ δ_low δ_high := by
  ext g
  simp [steadyStateConstraintSetEReal_def, steadyStateConstraintSet_def]

/-- Decomposition of `steadyStateConstraintSetEReal φ₀ δ_low δ_high` as the intersection of two
closed half-spaces `{g | δ_low ≤ ⟪φ₀, g⟫_H} ∩ {g | ⟪φ₀, g⟫_H ≤ δ_high}`. -/
theorem steadyStateConstraintSetEReal_eq_inter (φ₀ : H) (δ_low δ_high : EReal) :
    steadyStateConstraintSetEReal φ₀ δ_low δ_high =
      {g : H | δ_low ≤ (⟪φ₀, g⟫_ℝ : EReal)} ∩
        {g : H | (⟪φ₀, g⟫_ℝ : EReal) ≤ δ_high} := by
  ext g; simp [steadyStateConstraintSetEReal_def, Set.mem_Icc]

/-- A parametric expansion `paramExpansion φ₀ φ x` belongs to
`steadyStateConstraintSet φ₀ δ_low δ_high` if and only if `x` belongs to
`finiteDimConstraintSet φ₀ φ δ_low δ_high`. -/
theorem paramExpansion_mem_steadyStateConstraintSet_iff (φ₀ : H) (φ : Fin nI → H)
    (δ_low δ_high : ℝ) (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ x ∈ steadyStateConstraintSet φ₀ δ_low δ_high ↔
      x ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high := by
  simp [steadyStateConstraintSet_def]

/-- A parametric expansion `paramExpansion φ₀ φ x` belongs to
`steadyStateConstraintSetEReal φ₀ δ_low δ_high` if and only if `x` belongs to
`finiteDimConstraintSetEReal φ₀ φ δ_low δ_high`. -/
theorem paramExpansion_mem_steadyStateConstraintSetEReal_iff (φ₀ : H) (φ : Fin nI → H)
    (δ_low δ_high : EReal) (x : Fin (nI + 1) → ℝ) :
    paramExpansion φ₀ φ x ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ↔
      x ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high := by
  simp [steadyStateConstraintSetEReal_def, finiteDimConstraintSetEReal_def]

/-- Orthogonal projection onto `representerSubspace (augBasis φ₀ φ)` preserves membership in
`steadyStateConstraintSet φ₀ δ_low δ_high`. -/
theorem representerProj_mem_steadyStateConstraintSet {φ₀ : H} (φ : Fin nI → H)
    {δ_low δ_high : ℝ} {g : H} (hg : g ∈ steadyStateConstraintSet φ₀ δ_low δ_high) :
    representerProj (augBasis φ₀ φ) g ∈ steadyStateConstraintSet φ₀ δ_low δ_high := by
  rw [mem_steadyStateConstraintSet_iff] at hg ⊢
  have hinner : ⟪φ₀, representerProj (augBasis φ₀ φ) g⟫_ℝ = ⟪φ₀, g⟫_ℝ := by
    simpa using inner_representerProj_eq (augBasis φ₀ φ) g 0
  rwa [hinner]

/-- Orthogonal projection onto `representerSubspace (augBasis φ₀ φ)` preserves membership in
`steadyStateConstraintSetEReal φ₀ δ_low δ_high`. -/
theorem representerProj_mem_steadyStateConstraintSetEReal {φ₀ : H} (φ : Fin nI → H)
    {δ_low δ_high : EReal} {g : H} (hg : g ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high) :
    representerProj (augBasis φ₀ φ) g ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high := by
  rw [mem_steadyStateConstraintSetEReal_iff] at hg ⊢
  have hinner : ⟪φ₀, representerProj (augBasis φ₀ φ) g⟫_ℝ = ⟪φ₀, g⟫_ℝ := by
    simpa using inner_representerProj_eq (augBasis φ₀ φ) g 0
  rwa [hinner]

/-- The explicit steady-state feasibility witness `h = (δ / ⟪φ₀, k_τ⟫_H) • k_τ ∈ H` achieving
`⟪φ₀, h⟫_H = δ` whenever `⟪φ₀, k_τ⟫_H ≠ 0`. -/
noncomputable def steadyStateWitness (φ₀ k_τ : H) (δ : ℝ) : H :=
  (δ / ⟪φ₀, k_τ⟫_ℝ) • k_τ

/-- Definitional expansion of `steadyStateWitness`. -/
theorem steadyStateWitness_def (φ₀ k_τ : H) (δ : ℝ) :
    steadyStateWitness φ₀ k_τ δ = (δ / ⟪φ₀, k_τ⟫_ℝ) • k_τ := by rfl

/-- When `⟪φ₀, k_τ⟫_H ≠ 0`, the witness `steadyStateWitness φ₀ k_τ δ` has steady-state gain `δ`. -/
@[simp, grind =]
theorem inner_steadyStateWitness {φ₀ k_τ : H} (hk : ⟪φ₀, k_τ⟫_ℝ ≠ 0) (δ : ℝ) :
    ⟪φ₀, steadyStateWitness φ₀ k_τ δ⟫_ℝ = δ := by
  rw [steadyStateWitness, real_inner_smul_right, div_mul_cancel₀ δ hk]

/-- When `δ ∈ [δ_low, δ_high]` and `⟪φ₀, k_τ⟫_H ≠ 0`, `steadyStateWitness φ₀ k_τ δ` belongs to
`steadyStateConstraintSet φ₀ δ_low δ_high`. -/
theorem steadyStateWitness_mem_steadyStateConstraintSet {φ₀ k_τ : H} {δ δ_low δ_high : ℝ}
    (hδ : δ ∈ Set.Icc δ_low δ_high) (hk : ⟪φ₀, k_τ⟫_ℝ ≠ 0) :
    steadyStateWitness φ₀ k_τ δ ∈ steadyStateConstraintSet φ₀ δ_low δ_high := by
  rwa [mem_steadyStateConstraintSet_iff, inner_steadyStateWitness hk]

/-- When `(δ : EReal) ∈ [δ_low, δ_high]` and `⟪φ₀, k_τ⟫_H ≠ 0`,
`steadyStateWitness φ₀ k_τ δ` belongs to `steadyStateConstraintSetEReal φ₀ δ_low δ_high`. -/
theorem steadyStateWitness_mem_steadyStateConstraintSetEReal {φ₀ k_τ : H} {δ : ℝ}
    {δ_low δ_high : EReal} (hδ : (δ : EReal) ∈ Set.Icc δ_low δ_high) (hk : ⟪φ₀, k_τ⟫_ℝ ≠ 0) :
    steadyStateWitness φ₀ k_τ δ ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high := by
  rwa [mem_steadyStateConstraintSetEReal_iff, inner_steadyStateWitness hk]

private lemma exists_real_mem_Icc_ereal {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    ∃ δ : ℝ, (δ : EReal) ∈ Set.Icc δ_low δ_high := by
  induction δ_low using EReal.rec with
  | bot =>
    induction δ_high using EReal.rec with
    | bot => exact absurd rfl hhigh
    | coe b => exact ⟨b, bot_le, le_rfl⟩
    | top => exact ⟨0, bot_le, le_top⟩
  | coe a =>
    exact ⟨a, le_rfl, hδ⟩
  | top => exact absurd rfl hlow

/-- If there exists `k_τ ∈ H` with non-zero steady-state gain `⟪φ₀, k_τ⟫_H ≠ 0` and
`δ_low ≤ δ_high`, then `steadyStateConstraintSet φ₀ δ_low δ_high` is non-empty. -/
theorem nonempty_steadyStateConstraintSet_of_exists_inner_ne_zero {φ₀ : H}
    (h : ∃ k_τ : H, ⟪φ₀, k_τ⟫_ℝ ≠ 0) {δ_low δ_high : ℝ} (hδ : δ_low ≤ δ_high) :
    (steadyStateConstraintSet φ₀ δ_low δ_high).Nonempty := by
  rcases h with ⟨k_τ, hk⟩
  exact ⟨steadyStateWitness φ₀ k_τ δ_low,
    steadyStateWitness_mem_steadyStateConstraintSet ⟨le_rfl, hδ⟩ hk⟩

/-- Whenever `φ₀ ≠ 0` and `δ_low ≤ δ_high`, `steadyStateConstraintSet φ₀ δ_low δ_high` is
non-empty. -/
theorem nonempty_steadyStateConstraintSet {φ₀ : H} (hφ₀ : φ₀ ≠ 0)
    {δ_low δ_high : ℝ} (hδ : δ_low ≤ δ_high) :
    (steadyStateConstraintSet φ₀ δ_low δ_high).Nonempty :=
  nonempty_steadyStateConstraintSet_of_exists_inner_ne_zero
    ⟨φ₀, inner_self_ne_zero.mpr hφ₀⟩ hδ

/-- Whenever `φ₀ ≠ 0` and `[δ_low, δ_high]` contains at least one real point
(`δ_low ≤ δ_high`, `δ_low ≠ ⊤`, `δ_high ≠ ⊥`),
`steadyStateConstraintSetEReal φ₀ δ_low δ_high` is non-empty. -/
theorem nonempty_steadyStateConstraintSetEReal {φ₀ : H} (hφ₀ : φ₀ ≠ 0)
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (steadyStateConstraintSetEReal φ₀ δ_low δ_high).Nonempty := by
  rcases exists_real_mem_Icc_ereal hδ hlow hhigh with ⟨δ, hδ_mem⟩
  exact ⟨steadyStateWitness φ₀ φ₀ δ,
    steadyStateWitness_mem_steadyStateConstraintSetEReal hδ_mem (inner_self_ne_zero.mpr hφ₀)⟩

/-- The steady-state constraint set `steadyStateConstraintSet φ₀ δ_low δ_high` is closed in `H`. -/
theorem isClosed_steadyStateConstraintSet (φ₀ : H) (δ_low δ_high : ℝ) :
    IsClosed (steadyStateConstraintSet φ₀ δ_low δ_high) :=
  isClosed_Icc.preimage (continuous_const.inner continuous_id)

/-- The extended-real steady-state constraint set
`steadyStateConstraintSetEReal φ₀ δ_low δ_high` is closed in `H`. -/
theorem isClosed_steadyStateConstraintSetEReal (φ₀ : H) (δ_low δ_high : EReal) :
    IsClosed (steadyStateConstraintSetEReal φ₀ δ_low δ_high) :=
  isClosed_Icc.preimage
    (EReal.continuous_coe_iff.mpr continuous_id |>.comp (continuous_const.inner continuous_id))

/-- The steady-state constraint set `steadyStateConstraintSet φ₀ δ_low δ_high` is convex in `H`. -/
theorem convex_steadyStateConstraintSet (φ₀ : H) (δ_low δ_high : ℝ) :
    Convex ℝ (steadyStateConstraintSet φ₀ δ_low δ_high) :=
  (convex_Icc δ_low δ_high).linear_preimage (innerₛₗ ℝ φ₀)

/-- The extended-real steady-state constraint set
`steadyStateConstraintSetEReal φ₀ δ_low δ_high` is convex in `H`. -/
theorem convex_steadyStateConstraintSetEReal {φ₀ : H} (δ_low δ_high : EReal)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    Convex ℝ (steadyStateConstraintSetEReal φ₀ δ_low δ_high) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_steadyStateConstraintSetEReal_iff, Set.mem_Icc] at hg₁ hg₂ ⊢
  have hin : ⟪φ₀, a • g₁ + b • g₂⟫_ℝ = a * ⟪φ₀, g₁⟫_ℝ + b * ⟪φ₀, g₂⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hin, EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  have hlow₁ : (a : EReal) * δ_low ≤ (a : EReal) * (⟪φ₀, g₁⟫_ℝ : EReal) :=
    mul_le_mul_of_nonneg_left hg₁.1 (by exact_mod_cast ha)
  have hlow₂ : (b : EReal) * δ_low ≤ (b : EReal) * (⟪φ₀, g₂⟫_ℝ : EReal) :=
    mul_le_mul_of_nonneg_left hg₂.1 (by exact_mod_cast hb)
  have hhigh₁ : (a : EReal) * (⟪φ₀, g₁⟫_ℝ : EReal) ≤ (a : EReal) * δ_high :=
    mul_le_mul_of_nonneg_left hg₁.2 (by exact_mod_cast ha)
  have hhigh₂ : (b : EReal) * (⟪φ₀, g₂⟫_ℝ : EReal) ≤ (b : EReal) * δ_high :=
    mul_le_mul_of_nonneg_left hg₂.2 (by exact_mod_cast hb)
  have h_ladd : δ_low ≤ (a : EReal) * δ_low + (b : EReal) * δ_low := by
    induction δ_low using EReal.rec with
    | bot =>
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [EReal.coe_zero, zero_mul, zero_add]
        rw [show b = 1 by linarith]; simp
      · rw [EReal.coe_mul_bot_of_pos ha_pos]; exact bot_le
    | coe r =>
      have hsum : a * r + b * r = r := by calc
        a * r + b * r = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hsum]
    | top => exact absurd rfl hlow
  have h_radd : (a : EReal) * δ_high + (b : EReal) * δ_high ≤ δ_high := by
    induction δ_high using EReal.rec with
    | bot => exact absurd rfl hhigh
    | coe r =>
      have hsum : a * r + b * r = r := by calc
        a * r + b * r = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, hsum]
    | top => exact le_top
  exact ⟨h_ladd.trans (add_le_add hlow₁ hlow₂), (add_le_add hhigh₁ hhigh₂).trans h_radd⟩

/-- Whenever `φ₀ ≠ 0` and `δ_low ≤ δ_high`, the steady-state constraint set
`steadyStateConstraintSet φ₀ δ_low δ_high` is a non-empty, closed, and convex subset of `H`. -/
theorem steadyStateConstraintSet_nonempty_isClosed_convex {φ₀ : H} (hφ₀ : φ₀ ≠ 0)
    {δ_low δ_high : ℝ} (hδ : δ_low ≤ δ_high) :
    (steadyStateConstraintSet φ₀ δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSet φ₀ δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSet φ₀ δ_low δ_high) :=
  ⟨nonempty_steadyStateConstraintSet hφ₀ hδ,
    isClosed_steadyStateConstraintSet φ₀ δ_low δ_high,
    convex_steadyStateConstraintSet φ₀ δ_low δ_high⟩

/-- Non-emptiness, closedness, and convexity of `steadyStateConstraintSetEReal φ₀ δ_low δ_high`
whenever `φ₀ ≠ 0` and `[δ_low, δ_high]` contains at least one real number (`δ_low ≤ δ_high`,
`δ_low ≠ ⊤`, `δ_high ≠ ⊥`). -/
theorem steadyStateConstraintSetEReal_nonempty_isClosed_convex {φ₀ : H} (hφ₀ : φ₀ ≠ 0)
    {δ_low δ_high : EReal} (hδ : δ_low ≤ δ_high) (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (steadyStateConstraintSetEReal φ₀ δ_low δ_high).Nonempty ∧
      IsClosed (steadyStateConstraintSetEReal φ₀ δ_low δ_high) ∧
      Convex ℝ (steadyStateConstraintSetEReal φ₀ δ_low δ_high) :=
  ⟨nonempty_steadyStateConstraintSetEReal hφ₀ hδ hlow hhigh,
    isClosed_steadyStateConstraintSetEReal φ₀ δ_low δ_high,
    convex_steadyStateConstraintSetEReal δ_low δ_high hlow hhigh⟩

end SteadyStateConstraintSet

/-! ### Section 2: Riesz Representer `φ_τ^u` of Continuous Linear Input Functionals -/

section InputConvolutionRepresenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz representer `φ_τ^u ∈ H` of a continuous linear input-convolution functional
`L : H →L[ℝ] ℝ`, defined via `(InnerProductSpace.toDual ℝ H).symm L`. -/
noncomputable def inputConvRep (L : H →L[ℝ] ℝ) : H :=
  (InnerProductSpace.toDual ℝ H).symm L

/-- Definitional expansion of `inputConvRep`. -/
theorem inputConvRep_def (L : H →L[ℝ] ℝ) :
    inputConvRep L = (InnerProductSpace.toDual ℝ H).symm L := by rfl

/-- Riesz representation identity `⟪inputConvRep L, g⟫_H = L g` for all `g ∈ H`. -/
@[simp, grind =]
theorem inner_inputConvRep (L : H →L[ℝ] ℝ) (g : H) :
    ⟪inputConvRep L, g⟫_ℝ = L g :=
  InnerProductSpace.toDual_symm_apply

/-- Every continuous linear functional `L : H →L[ℝ] ℝ` on a real Hilbert space `H` admits a unique
Riesz representer `φ ∈ H` such that `∀ g : H, L g = ⟪φ, g⟫_H`. -/
theorem existsUnique_inputConvRep (L : H →L[ℝ] ℝ) :
    ∃! φ : H, ∀ g : H, L g = ⟪φ, g⟫_ℝ := by
  refine ⟨inputConvRep L, fun g ↦ (inner_inputConvRep L g).symm, fun φ hφ ↦ ?_⟩
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [← hφ g, inner_inputConvRep]

/-- In a scalar RKHS `H` over `X`, the Riesz representer `inputConvRep L` of `L : H →L[ℝ] ℝ` is
given pointwise by applying `L` to the kernel section `rkhsSection H t`:
`(inputConvRep L)(t) = L (rkhsSection H t)`. -/
@[simp, grind =]
theorem inputConvRep_apply {X : Type*} [RKHS ℝ H X ℝ] (L : H →L[ℝ] ℝ) (t : X) :
    inputConvRep L t = L (rkhsSection H t) := by
  rw [← inner_rkhsSection (inputConvRep L) t, inner_inputConvRep]

end InputConvolutionRepresenter

/-! ### Section 3: Main Infinite-Dimensional Optimization Existence, Equivalence, and Uniqueness -/

section MainOptimizationEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nI : ℕ}

/-- The infinite-dimensional regularized empirical loss objective
`𝒥(g) = ℓ([⟪φ_i, g⟫_H]_{i=1}^{n_I}, y) + λ ρ(‖g‖_H)`. -/
def infiniteDimObjective (φ : Fin nI → H) (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ)
    (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ) (g : H) : ℝ :=
  ℓ (fun i ↦ ⟪φ i, g⟫_ℝ) y + lam * radialRegularizer ρ g

/-- Definitional expansion of `infiniteDimObjective`. -/
theorem infiniteDimObjective_def (φ : Fin nI → H) (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ)
    (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ) (g : H) :
    infiniteDimObjective φ ℓ y lam ρ g =
      ℓ (fun i ↦ ⟪φ i, g⟫_ℝ) y + lam * radialRegularizer ρ g := by rfl

/-- Extended-real unconstrained formulation `𝒥(g) = ℰ_ℓ(g) + λ ℛ(g) + δ_{𝒢_k([δ_low, δ_high])}(g)`
valued in `WithTop ℝ`, taking finite value `infiniteDimObjective` on `steadyStateConstraintSet` and
`⊤` (`+∞`) outside. -/
noncomputable def infiniteDimObjectiveWithTop (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (δ_low δ_high : ℝ) (g : H) : WithTop ℝ := by
  classical
  exact if g ∈ steadyStateConstraintSet φ₀ δ_low δ_high then
    (infiniteDimObjective φ ℓ y lam ρ g : WithTop ℝ)
  else ⊤

/-- Extended-real unconstrained formulation `𝒥(g)` with `EReal` steady-state endpoints
`-∞ ≤ δ_low ≤ δ_high ≤ +∞`. -/
noncomputable def infiniteDimObjectiveWithTopEReal (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (δ_low δ_high : EReal) (g : H) : WithTop ℝ := by
  classical
  exact if g ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high then
    (infiniteDimObjective φ ℓ y lam ρ g : WithTop ℝ)
  else ⊤

/-- Equivalence between constrained minimization of `infiniteDimObjective` over
`steadyStateConstraintSet φ₀ δ_low δ_high` and unconstrained minimization of
`infiniteDimObjectiveWithTop` over `H`. -/
theorem isMinOn_infiniteDimObjectiveWithTop_univ_iff {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {lam : ℝ} {ρ : ℝ → ℝ}
    {δ_low δ_high : ℝ} {gStar : H}
    (hg : gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high) :
    IsMinOn (infiniteDimObjectiveWithTop φ₀ φ ℓ y lam ρ δ_low δ_high) Set.univ gStar ↔
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSet φ₀ δ_low δ_high) gStar := by
  classical
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, infiniteDimObjectiveWithTop, hg,
    ↓reduceIte]
  refine ⟨fun h g hg' ↦ ?_, fun h g ↦ ?_⟩
  · have hle := h g
    simp only [hg', ↓reduceIte, WithTop.coe_le_coe] at hle
    exact hle
  · split_ifs with hg'
    · exact WithTop.coe_le_coe.mpr (h g hg')
    · exact le_top

/-- Equivalence between constrained minimization of `infiniteDimObjective` over
`steadyStateConstraintSetEReal φ₀ δ_low δ_high` and unconstrained minimization of
`infiniteDimObjectiveWithTopEReal` over `H`. -/
theorem isMinOn_infiniteDimObjectiveWithTopEReal_univ_iff {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {lam : ℝ} {ρ : ℝ → ℝ}
    {δ_low δ_high : EReal} {gStar : H}
    (hg : gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high) :
    IsMinOn (infiniteDimObjectiveWithTopEReal φ₀ φ ℓ y lam ρ δ_low δ_high) Set.univ gStar ↔
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar := by
  classical
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, infiniteDimObjectiveWithTopEReal, hg,
    ↓reduceIte]
  refine ⟨fun h g hg' ↦ ?_, fun h g ↦ ?_⟩
  · have hle := h g
    simp only [hg', ↓reduceIte, WithTop.coe_le_coe] at hle
    exact hle
  · split_ifs with hg'
    · exact WithTop.coe_le_coe.mpr (h g hg')
    · exact le_top

/-- Evaluating `infiniteDimObjective` on a parametric expansion `paramExpansion φ₀ φ x` yields the
finite-dimensional objective `finiteDimObjective φ₀ φ ℓ y lam ρ x`. -/
@[simp, grind =]
theorem infiniteDimObjective_paramExpansion (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (x : Fin (nI + 1) → ℝ) :
    infiniteDimObjective φ ℓ y lam ρ (paramExpansion φ₀ φ x) =
       finiteDimObjective φ₀ φ ℓ y lam ρ x :=
  (finiteDimObjective_eq_paramExpansion φ₀ φ ℓ y lam ρ x).symm

/-- `infiniteDimObjective` is an instance of the general representer objective `representerObj`
with generator family `augBasis φ₀ φ`. -/
theorem infiniteDimObjective_eq_representerObj (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) (lam : ℝ) (ρ : ℝ → ℝ)
    (g : H) :
    infiniteDimObjective φ ℓ y lam ρ g =
      representerObj (augBasis φ₀ φ)
        (fun z : Fin (nI + 1) → ℝ ↦ ℓ (fun i ↦ z i.succ) y)
        (fun r : ℝ ↦ lam * ρ r) g := by
  rw [infiniteDimObjective_def, representerObj_def, radialRegularizer_apply]
  simp

/-- If `0 ≤ lam` and `ρ` is non-decreasing on `[0, ∞)`, then orthogonal projection onto
`representerSubspace (augBasis φ₀ φ)` does not increase `infiniteDimObjective`. -/
theorem infiniteDimObjective_representerProj_le (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : ℝ → ℝ} (hρ : MonotoneOn ρ (Set.Ici 0)) (g : H) :
    infiniteDimObjective φ ℓ y lam ρ (representerProj (augBasis φ₀ φ) g) ≤
      infiniteDimObjective φ ℓ y lam ρ g := by
  rw [infiniteDimObjective_eq_representerObj φ₀,
    infiniteDimObjective_eq_representerObj φ₀ (g := g)]
  refine representerObj_representerProj_le (augBasis φ₀ φ) _ (fun r₁ hr₁ r₂ hr₂ hle ↦ ?_) g
  exact mul_le_mul_of_nonneg_left (hρ hr₁ hr₂ hle) hlam

/-- If `0 < lam`, `ρ` is strictly increasing on `[0, ∞)`, and
`g ∉ representerSubspace (augBasis φ₀ φ)`, then orthogonal projection onto
`representerSubspace (augBasis φ₀ φ)` strictly decreases `infiniteDimObjective`. -/
theorem infiniteDimObjective_representerProj_lt_of_notMem (φ₀ : H) (φ : Fin nI → H)
    (ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ) (y : Fin nI → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ : StrictMonoOn ρ (Set.Ici 0)) {g : H}
    (hg : g ∉ representerSubspace (augBasis φ₀ φ)) :
    infiniteDimObjective φ ℓ y lam ρ (representerProj (augBasis φ₀ φ) g) <
      infiniteDimObjective φ ℓ y lam ρ g := by
  rw [infiniteDimObjective_eq_representerObj φ₀,
    infiniteDimObjective_eq_representerObj φ₀ (g := g)]
  refine representerObj_representerProj_lt_of_notMem (augBasis φ₀ φ) _
    (fun r₁ hr₁ r₂ hr₂ hlt ↦ ?_) hg
  exact mul_lt_mul_of_pos_left (hρ hr₁ hr₂ hlt) hlam

private lemma convexOn_empiricalTerm (φ : Fin nI → H)
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y)) :
    ConvexOn ℝ Set.univ (fun g : H ↦ ℓ (fun i ↦ ⟪φ i, g⟫_ℝ) y) := by
  let L : H →ₗ[ℝ] (Fin nI → ℝ) := LinearMap.pi fun i ↦ innerₛₗ ℝ (φ i)
  exact hℓ.comp_linearMap L

/-- If `v ↦ ℓ v y` is convex on `ℝ^{n_I}`, `0 ≤ lam`, and `ρ` is convex and non-decreasing on
`[0, ∞)`, then `infiniteDimObjective φ ℓ y lam ρ` is convex on `H`. -/
theorem convexOn_infiniteDimObjective (φ : Fin nI → H)
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y)) {lam : ℝ} (hlam : 0 ≤ lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (infiniteDimObjective φ ℓ y lam ρ) :=
  (convexOn_empiricalTerm φ hℓ).add ((convexOn_radialRegularizer hρ_conv hρ_mono).smul hlam)

/-- If `v ↦ ℓ v y` is convex on `ℝ^{n_I}`, `0 < lam`, and `ρ` is strictly convex and strictly
increasing on `[0, ∞)`, then `infiniteDimObjective φ ℓ y lam ρ` is strictly convex on `H`. -/
theorem strictConvexOn_infiniteDimObjective (φ : Fin nI → H)
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y)) {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_sconv : StrictConvexOn ℝ (Set.Ici 0) ρ)
    (hρ_smono : StrictMonoOn ρ (Set.Ici 0)) :
    StrictConvexOn ℝ Set.univ (infiniteDimObjective φ ℓ y lam ρ) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h1 := (convexOn_empiricalTerm φ hℓ).2 hx hy (le_of_lt ha) (le_of_lt hb) hab
  have h2 := (strictConvexOn_radialRegularizer hρ_sconv hρ_smono).2 hx hy hxy ha hb hab
  simp only [infiniteDimObjective_def, smul_eq_mul] at h1 h2 ⊢
  have h2' :
      lam * radialRegularizer ρ (a • x + b • y) <
        a * (lam * radialRegularizer ρ x) + b * (lam * radialRegularizer ρ y) := by
    nlinarith
  linarith

/-- Under the strict convexity hypotheses of `strictConvexOn_infiniteDimObjective`, any two
minimizers `g₁, g₂` of `infiniteDimObjective φ ℓ y lam ρ` on a convex set `S ⊆ H` are equal. -/
theorem eq_of_isMinOn_infiniteDimObjective {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y)) {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_sconv : StrictConvexOn ℝ (Set.Ici 0) ρ)
    (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {S : Set H} (hS : Convex ℝ S) {g₁ g₂ : H} (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S)
    (hmin₁ : IsMinOn (infiniteDimObjective φ ℓ y lam ρ) S g₁)
    (hmin₂ : IsMinOn (infiniteDimObjective φ ℓ y lam ρ) S g₂) :
    g₁ = g₂ := by
  by_contra hne
  have hsc := strictConvexOn_infiniteDimObjective φ hℓ hlam hρ_sconv hρ_smono
  have hmid_mem : (1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂ ∈ S :=
    hS hg₁ hg₂ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 (by trivial : g₁ ∈ Set.univ) (by trivial : g₂ ∈ Set.univ) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle₁ : infiniteDimObjective φ ℓ y lam ρ g₁ ≤
      infiniteDimObjective φ ℓ y lam ρ ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂) :=
    hmin₁ hmid_mem
  have hle₂ : infiniteDimObjective φ ℓ y lam ρ g₂ ≤
      infiniteDimObjective φ ℓ y lam ρ ((1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂) :=
    hmin₂ hmid_mem
  linarith

/-- If `0 < lam`, `ρ` is strictly increasing on `[0, ∞)`, and `gStar` minimizes
`infiniteDimObjective φ ℓ y lam ρ` over `steadyStateConstraintSetEReal φ₀ δ_low δ_high`, then
`gStar` lies in `representerSubspace (augBasis φ₀ φ)`. -/
theorem mem_representerSubspace_of_isMinOn_infiniteDimObjective_ereal {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ : StrictMonoOn ρ (Set.Ici 0)) {δ_low δ_high : EReal} {gStar : H}
    (hg_mem : gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high)
    (hg_min : IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
      (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar) :
    gStar ∈ representerSubspace (augBasis φ₀ φ) := by
  by_contra hnotMem
  have hproj_mem :
      representerProj (augBasis φ₀ φ) gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high :=
    representerProj_mem_steadyStateConstraintSetEReal φ hg_mem
  have hle : infiniteDimObjective φ ℓ y lam ρ gStar ≤
      infiniteDimObjective φ ℓ y lam ρ (representerProj (augBasis φ₀ φ) gStar) :=
    hg_min hproj_mem
  have hlt : infiniteDimObjective φ ℓ y lam ρ (representerProj (augBasis φ₀ φ) gStar) <
      infiniteDimObjective φ ℓ y lam ρ gStar :=
    infiniteDimObjective_representerProj_lt_of_notMem φ₀ φ ℓ y hlam hρ hnotMem
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)

/-- If `0 < lam`, `ρ` is strictly increasing on `[0, ∞)`, and `gStar` minimizes
`infiniteDimObjective φ ℓ y lam ρ` over `steadyStateConstraintSet φ₀ δ_low δ_high`, then `gStar`
lies in `representerSubspace (augBasis φ₀ φ)`. -/
theorem mem_representerSubspace_of_isMinOn_infiniteDimObjective {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ : StrictMonoOn ρ (Set.Ici 0)) {δ_low δ_high : ℝ} {gStar : H}
    (hg_mem : gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high)
    (hg_min : IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
      (steadyStateConstraintSet φ₀ δ_low δ_high) gStar) :
    gStar ∈ representerSubspace (augBasis φ₀ φ) := by
  rw [← steadyStateConstraintSetEReal_coe] at hg_mem hg_min
  exact mem_representerSubspace_of_isMinOn_infiniteDimObjective_ereal hlam hρ hg_mem hg_min

/-- Forward direction of the extended-real infinite-to-finite-dimensional reduction for
`-∞ ≤ δ_low ≤ δ_high ≤ +∞`. -/
theorem exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective_ereal
    {φ₀ : H} {φ : Fin nI → H} {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    {lam : ℝ} (hlam : 0 < lam) {ρ : ℝ → ℝ} (hρ : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} {gStar : H}
    (hg_mem : gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high)
    (hg_min : IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
      (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar) :
    ∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
      gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar := by
  have hspan : gStar ∈ representerSubspace (augBasis φ₀ φ) :=
    mem_representerSubspace_of_isMinOn_infiniteDimObjective_ereal hlam hρ hg_mem hg_min
  rcases (mem_representerSubspace_augBasis_iff φ₀ φ gStar).mp hspan with ⟨xStar, rfl⟩
  have hx_mem : xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high :=
    (paramExpansion_mem_steadyStateConstraintSetEReal_iff φ₀ φ δ_low δ_high xStar).mp hg_mem
  refine ⟨xStar, hx_mem, rfl, ?_⟩
  rw [isMinOn_iff]
  intro x hx
  have hg_x : paramExpansion φ₀ φ x ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high :=
    (paramExpansion_mem_steadyStateConstraintSetEReal_iff φ₀ φ δ_low δ_high x).mpr hx
  have hle :
      infiniteDimObjective φ ℓ y lam ρ (paramExpansion φ₀ φ xStar) ≤
        infiniteDimObjective φ ℓ y lam ρ (paramExpansion φ₀ φ x) :=
    hg_min hg_x
  simpa only [infiniteDimObjective_paramExpansion] using hle

/-- Forward direction of the infinite-to-finite-dimensional reduction: if `0 < lam`, `ρ` is
strictly increasing on `[0, ∞)`, and `gStar` minimizes `infiniteDimObjective φ ℓ y lam ρ` over
`steadyStateConstraintSet φ₀ δ_low δ_high`, then there exists a feasible coefficient vector
`xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high` such that `gStar = paramExpansion φ₀ φ xStar`
and `xStar` minimizes `finiteDimObjective φ₀ φ ℓ y lam ρ` over
`finiteDimConstraintSet φ₀ φ δ_low δ_high`. -/
theorem exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ : StrictMonoOn ρ (Set.Ici 0)) {δ_low δ_high : ℝ} {gStar : H}
    (hg_mem : gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high)
    (hg_min : IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
      (steadyStateConstraintSet φ₀ δ_low δ_high) gStar) :
    ∃ xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high,
      gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSet φ₀ φ δ_low δ_high) xStar := by
  rw [← steadyStateConstraintSetEReal_coe] at hg_mem hg_min
  simpa only [finiteDimConstraintSetEReal_coe] using
    exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective_ereal hlam hρ hg_mem hg_min

/-- Converse direction of the extended-real infinite-to-finite-dimensional reduction for
`-∞ ≤ δ_low ≤ δ_high ≤ +∞`. -/
theorem isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective_ereal
    {φ₀ : H} {φ : Fin nI → H} {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {ρ : ℝ → ℝ} (hρ : MonotoneOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} {xStar : Fin (nI + 1) → ℝ}
    (hx_mem : xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high)
    (hx_min : IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
      (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar) :
    paramExpansion φ₀ φ xStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ∧
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) (paramExpansion φ₀ φ xStar) := by
  refine ⟨(paramExpansion_mem_steadyStateConstraintSetEReal_iff φ₀ φ δ_low δ_high xStar).mpr
    hx_mem, ?_⟩
  rw [isMinOn_iff]
  intro g hg
  have hproj_span : representerProj (augBasis φ₀ φ) g ∈ representerSubspace (augBasis φ₀ φ) :=
    representerProj_mem (augBasis φ₀ φ) g
  rcases (mem_representerSubspace_augBasis_iff φ₀ φ (representerProj (augBasis φ₀ φ) g)).mp
    hproj_span with ⟨x, hx_eq⟩
  have hproj_mem :
      representerProj (augBasis φ₀ φ) g ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high :=
    representerProj_mem_steadyStateConstraintSetEReal φ hg
  rw [hx_eq, paramExpansion_mem_steadyStateConstraintSetEReal_iff] at hproj_mem
  calc
    infiniteDimObjective φ ℓ y lam ρ (paramExpansion φ₀ φ xStar) =
        finiteDimObjective φ₀ φ ℓ y lam ρ xStar :=
      infiniteDimObjective_paramExpansion φ₀ φ ℓ y lam ρ xStar
    _ ≤ finiteDimObjective φ₀ φ ℓ y lam ρ x := hx_min hproj_mem
    _ = infiniteDimObjective φ ℓ y lam ρ (representerProj (augBasis φ₀ φ) g) := by
      rw [hx_eq, infiniteDimObjective_paramExpansion]
    _ ≤ infiniteDimObjective φ ℓ y lam ρ g :=
      infiniteDimObjective_representerProj_le φ₀ φ ℓ y hlam hρ g

/-- Converse direction of the infinite-to-finite-dimensional reduction: if `0 ≤ lam`, `ρ` is
non-decreasing on `[0, ∞)`, and `xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high` minimizes
`finiteDimObjective φ₀ φ ℓ y lam ρ` over `finiteDimConstraintSet φ₀ φ δ_low δ_high`, then
`gStar = paramExpansion φ₀ φ xStar` belongs to `steadyStateConstraintSet φ₀ δ_low δ_high` and
minimizes `infiniteDimObjective φ ℓ y lam ρ` over the entire infinite-dimensional constraint set
`steadyStateConstraintSet φ₀ δ_low δ_high`. -/
theorem isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective
    {φ₀ : H} {φ : Fin nI → H} {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {ρ : ℝ → ℝ} (hρ : MonotoneOn ρ (Set.Ici 0))
    {δ_low δ_high : ℝ} {xStar : Fin (nI + 1) → ℝ}
    (hx_mem : xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high)
    (hx_min : IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
      (finiteDimConstraintSet φ₀ φ δ_low δ_high) xStar) :
    paramExpansion φ₀ φ xStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high ∧
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSet φ₀ δ_low δ_high) (paramExpansion φ₀ φ xStar) := by
  rw [← finiteDimConstraintSetEReal_coe] at hx_mem hx_min
  simpa only [steadyStateConstraintSetEReal_coe] using
    isMinOn_infiniteDimObjective_paramExpansion_of_isMinOn_finiteDimObjective_ereal
      hlam hρ hx_mem hx_min

/-- Global existence and finite-dimensional reduction for the main infinite-dimensional estimation
problem with extended-real endpoints `-∞ ≤ δ_low ≤ δ_high ≤ +∞` (`δ_low ≠ ⊤`, `δ_high ≠ ⊥`):
for any lower-bounded convex loss `v ↦ ℓ v y` and any convex strictly increasing radial
regularizer `ρ : ℝ → ℝ` on `[0, ∞)`, whenever `φ₀ ≠ 0` and `0 < lam`, there exists a global
minimizer `gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high` and
`xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high` such that
`gStar = paramExpansion φ₀ φ xStar` and `xStar` minimizes `finiteDimObjective`. -/
theorem exists_isMinOn_infiniteDimObjective_ereal_of_bddBelow {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ v : Fin nI → ℝ, B ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    ∃ gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high,
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar ∧
      ∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar := by
  let W := representerSubspace (augBasis φ₀ φ)
  let S_W : Set W := {w : W | (w : H) ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high}
  let J_W : W → ℝ := fun w ↦ infiniteDimObjective φ ℓ y lam ρ (w : H)
  have hφ₀_inner : ⟪φ₀, φ₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hφ₀
  have hφ₀_mem_W : φ₀ ∈ W := by
    simpa using mem_representerSubspace_self (augBasis φ₀ φ) 0
  obtain ⟨δ₀, hδ₀_mem⟩ := exists_real_mem_Icc_ereal hδ hlow hhigh
  let w₀ : W := ⟨steadyStateWitness φ₀ φ₀ δ₀, W.smul_mem _ hφ₀_mem_W⟩
  have hw₀_mem : w₀ ∈ S_W :=
    steadyStateWitness_mem_steadyStateConstraintSetEReal hδ₀_mem hφ₀_inner
  have hS_closed : IsClosed S_W :=
    (isClosed_steadyStateConstraintSetEReal φ₀ δ_low δ_high).preimage continuous_subtype_val
  have hℓ_cont : Continuous (fun v : Fin nI → ℝ ↦ ℓ v y) :=
    hℓ_conv.locallyLipschitz.continuous
  have hJ_cont : Continuous J_W := by
    refine (hℓ_cont.comp (continuous_pi fun i ↦
      continuous_const.inner continuous_subtype_val)).add ?_
    exact continuous_const.mul
      ((continuous_radialRegularizer hρ_conv hρ_smono.monotoneOn).comp continuous_subtype_val)
  obtain ⟨hc_pos, hcoerc⟩ := coercive_of_convexOn_strictMonoOn_Ici hρ_conv hρ_smono
  set c := ρ 1 - ρ 0
  have hlamc_pos : 0 < lam * c := mul_pos hlam hc_pos
  let R : ℝ := max (max 1 ‖w₀‖) ((J_W w₀ - B - lam * ρ 0 + 1) / (lam * c))
  let K : Set W := S_W ∩ Metric.closedBall 0 R
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : W) R).inter_left hS_closed
  have hw₀_ball : w₀ ∈ Metric.closedBall (0 : W) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (le_max_right 1 ‖w₀‖) (le_max_left _ _)
  have hK_nonempty : K.Nonempty := ⟨w₀, hw₀_mem, hw₀_ball⟩
  obtain ⟨wStar, ⟨hwStar_S, _⟩, hwStar_minK⟩ :=
    hK_compact.exists_isMinOn hK_nonempty hJ_cont.continuousOn
  have hwStar_le_w₀ : J_W wStar ≤ J_W w₀ := hwStar_minK ⟨hw₀_mem, hw₀_ball⟩
  have hwStar_min_SW : ∀ w ∈ S_W, J_W wStar ≤ J_W w := by
    intro w hw
    by_cases hnorm : ‖w‖ ≤ R
    · exact hwStar_minK ⟨hw, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
    · have hgt : R < ‖w‖ := not_le.mp hnorm
      have h1_le : 1 ≤ ‖(w : H)‖ := by
        have h1 : 1 ≤ R := le_trans (le_max_left 1 ‖w₀‖) (le_max_left _ _)
        exact le_of_lt (lt_of_le_of_lt h1 (by simpa using hgt))
      have hρ_lb : ρ 0 + c * ‖w‖ ≤ ρ ‖(w : H)‖ := by simpa using hcoerc ‖(w : H)‖ h1_le
      have hdiv_lt : (J_W w₀ - B - lam * ρ 0 + 1) / (lam * c) < ‖w‖ :=
        lt_of_le_of_lt (le_max_right _ _) hgt
      have hmul_lt : J_W w₀ - B - lam * ρ 0 + 1 < lam * c * ‖w‖ := by
        have h := (div_lt_iff₀ hlamc_pos).mp hdiv_lt
        linarith
      have hJw_lb : B + lam * (ρ 0 + c * ‖w‖) ≤ J_W w := by
        change B + lam * (ρ 0 + c * ‖w‖) ≤
          ℓ (fun i ↦ ⟪φ i, (w : H)⟫_ℝ) y + lam * radialRegularizer ρ (w : H)
        rw [radialRegularizer_apply]
        exact add_le_add (hℓ_bdd _) (mul_le_mul_of_nonneg_left hρ_lb (le_of_lt hlam))
      linarith
  have hgStar_min :
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) (wStar : H) := by
    rw [isMinOn_iff]
    intro g hg
    let wg : W := ⟨representerProj (augBasis φ₀ φ) g, representerProj_mem (augBasis φ₀ φ) g⟩
    have hwg_S : wg ∈ S_W := representerProj_mem_steadyStateConstraintSetEReal φ hg
    exact le_trans (hwStar_min_SW wg hwg_S)
      (infiniteDimObjective_representerProj_le φ₀ φ ℓ y (le_of_lt hlam)
        hρ_smono.monotoneOn g)
  exact ⟨(wStar : H), hwStar_S, hgStar_min,
    exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective_ereal
      hlam hρ_smono hwStar_S hgStar_min⟩

/-- Global existence and finite-dimensional reduction for the main infinite-dimensional estimation
problem with finite endpoints `[δ_low, δ_high]`. -/
theorem exists_isMinOn_infiniteDimObjective_of_bddBelow {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ} {B : ℝ}
    (hℓ_bdd : ∀ v : Fin nI → ℝ, B ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : ℝ} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high) :
    ∃ gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high,
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSet φ₀ δ_low δ_high) gStar ∧
      ∃ xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSet φ₀ φ δ_low δ_high) xStar := by
  simpa only [steadyStateConstraintSetEReal_coe, finiteDimConstraintSetEReal_coe] using
    exists_isMinOn_infiniteDimObjective_ereal_of_bddBelow
      (δ_low := (δ_low : EReal)) (δ_high := (δ_high : EReal))
      hℓ_bdd hℓ_conv hlam hρ_conv hρ_smono hφ₀
      (EReal.coe_le_coe_iff.mpr hδ) (EReal.coe_ne_top δ_low) (EReal.coe_ne_bot δ_high)

/-- Global existence and finite-dimensional reduction for non-negative convex losses
`ℓ : ℝ^{n_I} × ℝ^{n_I} → ℝ₊`, convex strictly increasing radial regularizers `ρ` on `[0, ∞)`,
and extended-real endpoints `-∞ ≤ δ_low ≤ δ_high ≤ +∞` (`δ_low ≠ ⊤`, `δ_high ≠ ⊥`). -/
theorem exists_isMinOn_infiniteDimObjective_ereal {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ_nonneg : ∀ v : Fin nI → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    ∃ gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high,
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar ∧
      ∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar :=
  exists_isMinOn_infiniteDimObjective_ereal_of_bddBelow
    hℓ_nonneg hℓ_conv hlam hρ_conv hρ_smono hφ₀ hδ hlow hhigh

/-- Global existence and finite-dimensional reduction for non-negative convex losses
`ℓ : ℝ^{n_I} × ℝ^{n_I} → ℝ₊` and convex strictly increasing radial regularizers `ρ` on `[0, ∞)`. -/
theorem exists_isMinOn_infiniteDimObjective {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ_nonneg : ∀ v : Fin nI → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : ℝ} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high) :
    ∃ gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high,
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSet φ₀ δ_low δ_high) gStar ∧
      ∃ xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
        IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
          (finiteDimConstraintSet φ₀ φ δ_low δ_high) xStar :=
  exists_isMinOn_infiniteDimObjective_of_bddBelow hℓ_nonneg hℓ_conv hlam hρ_conv hρ_smono hφ₀ hδ

/-- Repaired Main Theorem for extended-real endpoints `-∞ ≤ δ_low ≤ δ_high ≤ +∞`
(`δ_low ≠ ⊤`, `δ_high ≠ ⊥`): existence, uniqueness (under strictly convex `ρ`), parametric
representer form, and finite-dimensional convex program equivalence. -/
theorem existsUnique_isMinOn_infiniteDimObjective_ereal {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ_nonneg : ∀ v : Fin nI → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_sconv : StrictConvexOn ℝ (Set.Ici 0) ρ)
    (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : EReal} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high)
    (hlow : δ_low ≠ ⊤) (hhigh : δ_high ≠ ⊥) :
    (∃! gStar : H,
      gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high ∧
        IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
          (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar) ∧
    ∀ gStar : H,
      gStar ∈ steadyStateConstraintSetEReal φ₀ δ_low δ_high →
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSetEReal φ₀ δ_low δ_high) gStar →
      ∃ xStar ∈ finiteDimConstraintSetEReal φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
          IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
            (finiteDimConstraintSetEReal φ₀ φ δ_low δ_high) xStar := by
  obtain ⟨gStar, hg_mem, hg_min, _⟩ :=
    exists_isMinOn_infiniteDimObjective_ereal
      hℓ_nonneg hℓ_conv hlam hρ_sconv.convexOn hρ_smono hφ₀ hδ hlow hhigh
  refine ⟨⟨gStar, ⟨hg_mem, hg_min⟩, fun g' ⟨hg'_mem, hg'_min⟩ ↦ ?_⟩,
    fun g hg hmin ↦ exists_paramExpansion_isMinOn_of_isMinOn_infiniteDimObjective_ereal
      hlam hρ_smono hg hmin⟩
  exact eq_of_isMinOn_infiniteDimObjective hℓ_conv hlam hρ_sconv hρ_smono
    (convex_steadyStateConstraintSetEReal δ_low δ_high hlow hhigh) hg'_mem hg_mem hg'_min hg_min

/-- Repaired Main Theorem (existence, uniqueness, parametric representer form, and finite-
dimensional convex program equivalence): when `v ↦ ℓ v y` is non-negative and convex on `ℝ^{n_I}`,
`0 < lam`, `ρ` is strictly convex and strictly increasing on `[0, ∞)`, `φ₀ ≠ 0`, and
`δ_low ≤ δ_high`, the infinite-dimensional optimization problem admits a **unique** minimizer
`gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high`, and `gStar = paramExpansion φ₀ φ xStar` for a
minimizer `xStar` of `finiteDimObjective` on `finiteDimConstraintSet`. -/
theorem existsUnique_isMinOn_infiniteDimObjective {φ₀ : H} {φ : Fin nI → H}
    {ℓ : (Fin nI → ℝ) → (Fin nI → ℝ) → ℝ} {y : Fin nI → ℝ}
    (hℓ_nonneg : ∀ v : Fin nI → ℝ, 0 ≤ ℓ v y)
    (hℓ_conv : ConvexOn ℝ Set.univ (fun v ↦ ℓ v y))
    {lam : ℝ} (hlam : 0 < lam)
    {ρ : ℝ → ℝ} (hρ_sconv : StrictConvexOn ℝ (Set.Ici 0) ρ)
    (hρ_smono : StrictMonoOn ρ (Set.Ici 0))
    {δ_low δ_high : ℝ} (hφ₀ : φ₀ ≠ 0) (hδ : δ_low ≤ δ_high) :
    (∃! gStar : H,
      gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high ∧
        IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
          (steadyStateConstraintSet φ₀ δ_low δ_high) gStar) ∧
    ∀ gStar : H,
      gStar ∈ steadyStateConstraintSet φ₀ δ_low δ_high →
      IsMinOn (infiniteDimObjective φ ℓ y lam ρ)
        (steadyStateConstraintSet φ₀ δ_low δ_high) gStar →
      ∃ xStar ∈ finiteDimConstraintSet φ₀ φ δ_low δ_high,
        gStar = paramExpansion φ₀ φ xStar ∧
          IsMinOn (finiteDimObjective φ₀ φ ℓ y lam ρ)
            (finiteDimConstraintSet φ₀ φ δ_low δ_high) xStar := by
  simpa only [steadyStateConstraintSetEReal_coe, finiteDimConstraintSetEReal_coe] using
    existsUnique_isMinOn_infiniteDimObjective_ereal
      (δ_low := (δ_low : EReal)) (δ_high := (δ_high : EReal))
      hℓ_nonneg hℓ_conv hlam hρ_sconv hρ_smono hφ₀
      (EReal.coe_le_coe_iff.mpr hδ) (EReal.coe_ne_top δ_low) (EReal.coe_ne_bot δ_high)

end MainOptimizationEquivalence

/-! ### Section 4: Equality-Constrained Quadratic Estimation Corollary -/

section QuadraticCorollary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {nI : ℕ}

/-- The infinite-dimensional squared-error quadratic objective
`∑_{i=1}^{n_I} (⟪φ_i, g⟫_H - y_i)² + λ ‖g‖_H²`. -/
def infiniteDimQuadObj (φ : Fin nI → H) (y : Fin nI → ℝ) (lam : ℝ) (g : H) : ℝ :=
  empiricalLossSq (fun i ↦ ⟪φ i, g⟫_ℝ) y + lam * ‖g‖ ^ 2

/-- Definitional expansion of `infiniteDimQuadObj`. -/
theorem infiniteDimQuadObj_def (φ : Fin nI → H) (y : Fin nI → ℝ) (lam : ℝ) (g : H) :
    infiniteDimQuadObj φ y lam g =
      empiricalLossSq (fun i ↦ ⟪φ i, g⟫_ℝ) y + lam * ‖g‖ ^ 2 := by rfl

/-- `infiniteDimQuadObj` is the specialization of `infiniteDimObjective` to `ℓ = empiricalLossSq`
and `ρ(r) = r²`. -/
theorem infiniteDimQuadObj_eq_infiniteDimObjective (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam : ℝ) (g : H) :
    infiniteDimQuadObj φ y lam g =
      infiniteDimObjective φ empiricalLossSq y lam (fun r ↦ r ^ 2) g := by
  simp [infiniteDimQuadObj_def, infiniteDimObjective_def]

private lemma infiniteDimQuadObj_eq_infiniteDimObjective_fun (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam : ℝ) :
    infiniteDimQuadObj φ y lam =
      infiniteDimObjective φ empiricalLossSq y lam (fun r ↦ r ^ 2) := by
  ext g
  exact infiniteDimQuadObj_eq_infiniteDimObjective φ y lam g

/-- Evaluating `infiniteDimQuadObj` on a parametric expansion `paramExpansion φ₀ φ x` yields the
finite-dimensional quadratic program objective `quadProgramObj φ₀ φ y lam x`. -/
@[simp, grind =]
theorem infiniteDimQuadObj_paramExpansion (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam : ℝ) (x : Fin (nI + 1) → ℝ) :
    infiniteDimQuadObj φ y lam (paramExpansion φ₀ φ x) =
      quadProgramObj φ₀ φ y lam x := by
  rw [infiniteDimQuadObj_def, quadProgramObj_def, inner_phi_paramExpansion,
    norm_paramExpansion_sq]

private lemma strictConvexOn_sq_Ici : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hne)
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
          (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  linarith

private lemma strictMonoOn_sq_Ici : StrictMonoOn (fun r : ℝ ↦ r ^ 2) (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hlt
  exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])

/-- Equality-constrained quadratic estimation corollary (first part, without assuming linear
independence of `φ₀, …, φ_{n_D}`): whenever `φ₀ ≠ 0` and `0 < lam`, the infinite-dimensional
quadratic program `min_{⟪φ₀, g⟫ = δ} (∑ (⟪φ_i, g⟫ - y_i)² + λ ‖g‖²)` admits a **unique** global
minimizer `gStar ∈ H`, and there exist `xStar ∈ ℝ^{n_I + 1}` and a Lagrange multiplier `γStar ∈ ℝ`
such that `gStar = paramExpansion φ₀ φ xStar` and `(xStar, γStar)` solves the KKT linear system
`SatisfiesKKT φ₀ φ y lam δ xStar γStar`. -/
theorem existsUnique_isMinOn_infiniteDimQuadObj_and_kkt {φ₀ : H} {φ : Fin nI → H}
    (y : Fin nI → ℝ) {lam : ℝ} (δ : ℝ) (hφ₀ : φ₀ ≠ 0) (hlam : 0 < lam) :
    ∃! gStar : H,
      ⟪φ₀, gStar⟫_ℝ = δ ∧
        IsMinOn (infiniteDimQuadObj φ y lam) {g : H | ⟪φ₀, g⟫_ℝ = δ} gStar ∧
        ∃ (xStar : Fin (nI + 1) → ℝ) (γStar : ℝ),
          gStar = paramExpansion φ₀ φ xStar ∧
            SatisfiesKKT φ₀ φ y lam δ xStar γStar := by
  have hset : steadyStateConstraintSet φ₀ δ δ = {g : H | ⟪φ₀, g⟫_ℝ = δ} := by
    ext g; simp [steadyStateConstraintSet_def]
  have hfin_set : finiteDimConstraintSet φ₀ φ δ δ = {x | firstColA0 φ₀ φ ⬝ᵥ x = δ} := by
    ext x; simp [finiteDimConstraintSet_def]
  obtain ⟨⟨gStar, ⟨hg_mem, hg_min⟩, hg_uniq⟩, hg_param⟩ :=
    existsUnique_isMinOn_infiniteDimObjective
      (φ₀ := φ₀) (φ := φ) (ℓ := empiricalLossSq) (y := y)
      (fun v ↦ empiricalLossSq_nonneg v y) (convexOn_empiricalLossSq y) hlam
      strictConvexOn_sq_Ici strictMonoOn_sq_Ici hφ₀ (le_rfl : δ ≤ δ)
  obtain ⟨xStar, hx_mem, rfl, hx_min⟩ := hg_param gStar hg_mem hg_min
  rw [hset] at hg_mem hg_min
  rw [hfin_set] at hx_mem
  rw [isMinOn_iff] at hx_min
  have hx_quad_min :
      IsMinOn (quadProgramObj φ₀ φ y lam) {x | firstColA0 φ₀ φ ⬝ᵥ x = δ} xStar := by
    rw [isMinOn_iff]
    intro x hx
    have hmem' : x ∈ finiteDimConstraintSet φ₀ φ δ δ := by rwa [hfin_set]
    have hle := hx_min x hmem'
    rwa [← infiniteDimObjective_paramExpansion, ← infiniteDimObjective_paramExpansion,
      ← infiniteDimQuadObj_eq_infiniteDimObjective, ← infiniteDimQuadObj_eq_infiniteDimObjective,
      infiniteDimQuadObj_paramExpansion, infiniteDimQuadObj_paramExpansion] at hle
  obtain ⟨γStar, hkkt⟩ :=
    exists_satisfiesKKT_of_isMinOn_quadProgramObj
      (firstColA0_ne_zero_of_phiZero_ne_zero hφ₀ φ) hx_mem hx_quad_min
  have hg_quad_min :
      IsMinOn (infiniteDimQuadObj φ y lam) {g : H | ⟪φ₀, g⟫_ℝ = δ}
        (paramExpansion φ₀ φ xStar) := by
    rwa [infiniteDimQuadObj_eq_infiniteDimObjective_fun]
  refine ⟨paramExpansion φ₀ φ xStar,
    ⟨hg_mem, hg_quad_min, ⟨xStar, γStar, rfl, hkkt⟩⟩, fun g' ⟨hg'_eq, hg'_min, _⟩ ↦ ?_⟩
  refine hg_uniq g' ⟨by rwa [hset], ?_⟩
  rwa [← infiniteDimQuadObj_eq_infiniteDimObjective_fun, hset]

/-- For `0 ≤ lam`, orthogonal projection onto `representerSubspace (augBasis φ₀ φ)` does not
increase `infiniteDimQuadObj`. -/
theorem infiniteDimQuadObj_representerProj_le (φ₀ : H) (φ : Fin nI → H)
    (y : Fin nI → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (g : H) :
    infiniteDimQuadObj φ y lam (representerProj (augBasis φ₀ φ) g) ≤
      infiniteDimQuadObj φ y lam g := by
  rw [infiniteDimQuadObj_def, infiniteDimQuadObj_def]
  have hinner : (fun i ↦ ⟪φ i, representerProj (augBasis φ₀ φ) g⟫_ℝ) =
      (fun i ↦ ⟪φ i, g⟫_ℝ) := by
    ext i
    simpa using inner_representerProj_eq (augBasis φ₀ φ) g i.succ
  rw [hinner]
  gcongr
  exact norm_representerProj_le (augBasis φ₀ φ) g

/-- For `0 < lam` and `g ∉ representerSubspace (augBasis φ₀ φ)`, orthogonal projection onto
`representerSubspace (augBasis φ₀ φ)` strictly decreases `infiniteDimQuadObj`. -/
theorem infiniteDimQuadObj_representerProj_lt_of_notMem (φ₀ : H) (φ : Fin nI → H)
    (y : Fin nI → ℝ) {lam : ℝ} (hlam : 0 < lam) {g : H}
    (hg : g ∉ representerSubspace (augBasis φ₀ φ)) :
    infiniteDimQuadObj φ y lam (representerProj (augBasis φ₀ φ) g) <
      infiniteDimQuadObj φ y lam g := by
  rw [infiniteDimQuadObj_def, infiniteDimQuadObj_def]
  have hinner : (fun i ↦ ⟪φ i, representerProj (augBasis φ₀ φ) g⟫_ℝ) =
      (fun i ↦ ⟪φ i, g⟫_ℝ) := by
    ext i
    simpa using inner_representerProj_eq (augBasis φ₀ φ) g i.succ
  rw [hinner]
  have hlt : ‖representerProj (augBasis φ₀ φ) g‖ < ‖g‖ :=
    norm_representerProj_lt_of_notMem hg
  have hsq : ‖representerProj (augBasis φ₀ φ) g‖ ^ 2 < ‖g‖ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  linarith [mul_lt_mul_of_pos_left hsq hlam]

/-- The closed-form optimal impulse response
`g⋆ = paramExpansion φ₀ φ (closedFormXStar φ₀ φ y lam δ)` in `H` for the equality-constrained
quadratic estimation problem. -/
noncomputable def closedFormGStar (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ)
    (lam δ : ℝ) : H :=
  paramExpansion φ₀ φ (closedFormXStar φ₀ φ y lam δ)

/-- Definitional expansion of `closedFormGStar`. -/
theorem closedFormGStar_def (φ₀ : H) (φ : Fin nI → H) (y : Fin nI → ℝ) (lam δ : ℝ) :
    closedFormGStar φ₀ φ y lam δ =
      paramExpansion φ₀ φ (closedFormXStar φ₀ φ y lam δ) := by rfl

/-- Equality-constrained quadratic estimation corollary (second part, with linear independence of
`augBasis φ₀ φ`): when `augBasis φ₀ φ` is linearly independent and `0 < lam`,
`closedFormGStar φ₀ φ y lam δ` satisfies `⟪φ₀, g⋆⟫_H = δ`, minimizes `infiniteDimQuadObj φ y lam`
over `{g : H | ⟪φ₀, g⟫_H = δ}`, and every feasible `g ≠ closedFormGStar φ₀ φ y lam δ` in `H` has
strictly larger objective value. -/
theorem isMinOn_infiniteDimQuadObj_closedFormGStar {φ₀ : H} {φ : Fin nI → H}
    (y : Fin nI → ℝ) {lam : ℝ} (δ : ℝ)
    (hli : LinearIndependent ℝ (augBasis φ₀ φ)) (hlam : 0 < lam) :
    ⟪φ₀, closedFormGStar φ₀ φ y lam δ⟫_ℝ = δ ∧
      IsMinOn (infiniteDimQuadObj φ y lam) {g : H | ⟪φ₀, g⟫_ℝ = δ}
        (closedFormGStar φ₀ φ y lam δ) ∧
      ∀ g : H, ⟪φ₀, g⟫_ℝ = δ → g ≠ closedFormGStar φ₀ φ y lam δ →
        infiniteDimQuadObj φ y lam (closedFormGStar φ₀ φ y lam δ) <
          infiniteDimQuadObj φ y lam g := by
  obtain ⟨hfeas_x, hmin_x, hstrict_x⟩ :=
    isMinOn_quadProgramObj_closedFormXStar y δ hli hlam
  have hfeas_g : ⟪φ₀, closedFormGStar φ₀ φ y lam δ⟫_ℝ = δ := by
    rw [closedFormGStar, inner_phiZero_paramExpansion, hfeas_x]
  have hle_on_subspace :
      ∀ g : H, ⟪φ₀, g⟫_ℝ = δ →
        infiniteDimQuadObj φ y lam (closedFormGStar φ₀ φ y lam δ) ≤
          infiniteDimQuadObj φ y lam (representerProj (augBasis φ₀ φ) g) := by
    intro g hg
    rcases (mem_representerSubspace_augBasis_iff φ₀ φ
      (representerProj (augBasis φ₀ φ) g)).mp (representerProj_mem (augBasis φ₀ φ) g) with
      ⟨x, hx_eq⟩
    have hx_feas : firstColA0 φ₀ φ ⬝ᵥ x = δ := by
      rw [← inner_phiZero_paramExpansion, ← hx_eq]
      have hinner := inner_representerProj_eq (augBasis φ₀ φ) g 0
      simp only [augBasis_zero] at hinner
      exact hinner.trans hg
    rw [closedFormGStar, hx_eq, infiniteDimQuadObj_paramExpansion,
      infiniteDimQuadObj_paramExpansion]
    exact hmin_x hx_feas
  refine ⟨hfeas_g, ?_, ?_⟩
  · rw [isMinOn_iff]
    intro g hg
    exact le_trans (hle_on_subspace g hg)
      (infiniteDimQuadObj_representerProj_le φ₀ φ y (le_of_lt hlam) g)
  · intro g hg hne
    by_cases hmem : g ∈ representerSubspace (augBasis φ₀ φ)
    · rcases (mem_representerSubspace_augBasis_iff φ₀ φ g).mp hmem with ⟨x, rfl⟩
      have hx_feas : firstColA0 φ₀ φ ⬝ᵥ x = δ := by
        rwa [← inner_phiZero_paramExpansion]
      have hx_ne : x ≠ closedFormXStar φ₀ φ y lam δ := by
        intro hxeq
        exact hne (by rw [closedFormGStar, hxeq])
      simpa only [closedFormGStar, infiniteDimQuadObj_paramExpansion] using
        hstrict_x x hx_feas hx_ne
    · exact lt_of_le_of_lt (hle_on_subspace g hg)
        (infiniteDimQuadObj_representerProj_lt_of_notMem φ₀ φ y hlam hmem)

end QuadraticCorollary

end Papers.arxiv_2111_00409
