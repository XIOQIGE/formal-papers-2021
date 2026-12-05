module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alka Arya, Shubham Singh, "A New Robust
   Network Slack Based Measure Model", arXiv:2110.11042, https://arxiv.org/abs/2110.11042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11042.Defs

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Robust Duality Bridges for Two-Stage SBM Uncertainty Sets

Constraint-wise robust counterpart equivalence bridges and algebraic affine linearization lemmas
linking the paper's uncertain two-stage Slack-Based Measure (SBM) constraints over ellipsoidal,
polyhedral, and symmetric budgeted uncertainty sets to tractable second-order cone and linear
reformulations.

## Main declarations

- **Affine constraint linearization**: `affine_neg_slack_constraint_eq`,
  `affine_pos_slack_constraint_eq`, `affine_scalar_mul_sub_eq`,
  `forall_mem_affine_uncertainty_le_iff_supportFun`.
- **Ellipsoidal duality bridge**: `ellipsoidalSet_nonempty_iff`, `ellipsoidalSet_zero`,
  `forall_mem_ellipsoidalSet_dotProduct_le_iff`,
  `forall_mem_ellipsoidalSet_add_dotProduct_le_iff`.
- **Polyhedral duality bridge & sharpness**: `forall_mem_polyhedralSet_add_dotProduct_le_iff`,
  `exists_polyhedral_unsound_without_nonneg`, `exists_polyhedral_empty_not_exists_dual`.
- **Symmetric budgeted duality bridge & sharpness**: `symmBudgetSet_nonempty_iff`,
  `symmBudgetSet_zero`, `forall_mem_symmBudgetSet_dotProduct_le_iff`,
  `forall_mem_symmBudgetSet_add_dotProduct_le_iff`, `exists_symmBudget_oneSided_unsound`.

## Source correspondence

Corresponds to the constraint-wise robust counterpart derivations in
`template.tex` (``, ``,
``, ``, ``, ``, ``,
``, ``).

## Formalization Notes

Documents and witnesses two dual-formulation errors in the source paper's robust counterparts:
1. Omitting multiplier nonnegativity and uncertainty-set nonemptiness in the polyhedral robust
   dual (`exists_polyhedral_unsound_without_nonneg`, `exists_polyhedral_empty_not_exists_dual`).
2. Omitting the negative-sign dual constraint `-c ℓ ≤ κ + μ ℓ` in the symmetric budgeted robust
   dual (`exists_symmBudget_oneSided_unsound`).
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix PaperLib.Optimization
open scoped BigOperators ENNReal

/-! ### 1. Affine Constraint Linearization -/

section AffineLinearization

/-- Algebraic linearization of an affine input-excess constraint with negative outer sign into
constant and perturbation dot-product terms. -/
theorem affine_neg_slack_constraint_eq {n L : ℕ} (p sMinus : ℝ) (x₀ lam : Fin n → ℝ)
    (xDev : Fin n → Fin L → ℝ) (k : Fin n) (ζ : Fin L → ℝ) :
    -(p * (x₀ k + xDev k ⬝ᵥ ζ) - (∑ j : Fin n, (x₀ j + xDev j ⬝ᵥ ζ) * lam j) - sMinus) =
      (-p * x₀ k + ∑ j : Fin n, x₀ j * lam j + sMinus) +
        (fun ℓ ↦ (∑ j : Fin n, xDev j ℓ * lam j) - p * xDev k ℓ) ⬝ᵥ ζ := by
  have hsum : (∑ j : Fin n, (x₀ j + xDev j ⬝ᵥ ζ) * lam j) =
      (∑ j : Fin n, x₀ j * lam j) + ∑ ℓ : Fin L, (∑ j : Fin n, xDev j ℓ * lam j) * ζ ℓ := by
    calc (∑ j : Fin n, (x₀ j + xDev j ⬝ᵥ ζ) * lam j)
        = (∑ j : Fin n, x₀ j * lam j) + ∑ j : Fin n, (xDev j ⬝ᵥ ζ) * lam j := by
            simp_rw [add_mul, Finset.sum_add_distrib]
      _ = (∑ j : Fin n, x₀ j * lam j) + ∑ j : Fin n, ∑ ℓ : Fin L, xDev j ℓ * lam j * ζ ℓ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = (∑ j : Fin n, x₀ j * lam j) + ∑ ℓ : Fin L, (∑ j : Fin n, xDev j ℓ * lam j) * ζ ℓ := by
            congr 1
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul]
  have hrhs : (fun ℓ ↦ (∑ j : Fin n, xDev j ℓ * lam j) - p * xDev k ℓ) ⬝ᵥ ζ =
      (∑ ℓ : Fin L, (∑ j : Fin n, xDev j ℓ * lam j) * ζ ℓ) - p * (xDev k ⬝ᵥ ζ) := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hsum, hrhs]
  ring

/-- Algebraic linearization of an affine intermediate/output shortfall constraint into
constant and perturbation dot-product terms. -/
theorem affine_pos_slack_constraint_eq {n L : ℕ} (p sInt : ℝ) (z₀ lam : Fin n → ℝ)
    (zDev : Fin n → Fin L → ℝ) (k : Fin n) (ζ : Fin L → ℝ) :
    p * (z₀ k + zDev k ⬝ᵥ ζ) - (∑ j : Fin n, (z₀ j + zDev j ⬝ᵥ ζ) * lam j) + sInt =
      (p * z₀ k - ∑ j : Fin n, z₀ j * lam j + sInt) +
        (fun ℓ ↦ p * zDev k ℓ - ∑ j : Fin n, zDev j ℓ * lam j) ⬝ᵥ ζ := by
  have hsum : (∑ j : Fin n, (z₀ j + zDev j ⬝ᵥ ζ) * lam j) =
      (∑ j : Fin n, z₀ j * lam j) + ∑ ℓ : Fin L, (∑ j : Fin n, zDev j ℓ * lam j) * ζ ℓ := by
    calc (∑ j : Fin n, (z₀ j + zDev j ⬝ᵥ ζ) * lam j)
        = (∑ j : Fin n, z₀ j * lam j) + ∑ j : Fin n, (zDev j ⬝ᵥ ζ) * lam j := by
            simp_rw [add_mul, Finset.sum_add_distrib]
      _ = (∑ j : Fin n, z₀ j * lam j) + ∑ j : Fin n, ∑ ℓ : Fin L, zDev j ℓ * lam j * ζ ℓ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = (∑ j : Fin n, z₀ j * lam j) + ∑ ℓ : Fin L, (∑ j : Fin n, zDev j ℓ * lam j) * ζ ℓ := by
            congr 1
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul]
  have hrhs : (fun ℓ ↦ p * zDev k ℓ - ∑ j : Fin n, zDev j ℓ * lam j) ⬝ᵥ ζ =
      p * (zDev k ⬝ᵥ ζ) - ∑ ℓ : Fin L, (∑ j : Fin n, zDev j ℓ * lam j) * ζ ℓ := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [hsum, hrhs]
  ring

/-- Algebraic linearization of an affine ratio-bound constraint `(d₀ + dDev ⬝ᵥ ζ) * v - s`. -/
theorem affine_scalar_mul_sub_eq {L : ℕ} (d₀ v s : ℝ) (dDev ζ : Fin L → ℝ) :
    (d₀ + dDev ⬝ᵥ ζ) * v - s = (d₀ * v - s) + (v • dDev) ⬝ᵥ ζ := by
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- General affine robust counterpart reformulation (`\eqref{ar3}` ↔ `\eqref{ar4}` in §2.6): for a
nonempty compact uncertainty set `Z ⊆ (Fin L → ℝ)`, the robust linear constraint
`∑ j, (a₀ j + aDev j ⬝ᵥ ξ) * x j ≤ b₀ + bDev ⬝ᵥ ξ` holds for all `ξ ∈ Z` if and only if
`∑ j, a₀ j * x j + δ*(c | Z) ≤ b₀` where `c ℓ = ∑ j, aDev j ℓ * x j - bDev ℓ`. -/
theorem forall_mem_affine_uncertainty_le_iff_supportFun {n L : ℕ}
    {Z : Set (Fin L → ℝ)} (hne : Z.Nonempty) (hcpt : IsCompact Z)
    (a₀ x : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (b₀ : ℝ) (bDev : Fin L → ℝ) :
    (∀ ξ ∈ Z, (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ξ) * x j) ≤ b₀ + bDev ⬝ᵥ ξ) ↔
      (∑ j : Fin n, a₀ j * x j) +
        RobustCounterpart.supportFun Z (fun ℓ ↦ (∑ j : Fin n, aDev j ℓ * x j) - bDev ℓ) ≤ b₀ := by
  let c : Fin L → ℝ := fun ℓ ↦ (∑ j : Fin n, aDev j ℓ * x j) - bDev ℓ
  have hlin (ξ : Fin L → ℝ) :
      (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ξ) * x j) - (b₀ + bDev ⬝ᵥ ξ) =
        ((∑ j : Fin n, a₀ j * x j) - b₀) + c ⬝ᵥ ξ := by
    have hsum : (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ξ) * x j) =
        (∑ j : Fin n, a₀ j * x j) + ∑ ℓ : Fin L, (∑ j : Fin n, aDev j ℓ * x j) * ξ ℓ := by
      calc (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ξ) * x j)
          = (∑ j : Fin n, a₀ j * x j) + ∑ j : Fin n, (aDev j ⬝ᵥ ξ) * x j := by
              simp_rw [add_mul, Finset.sum_add_distrib]
        _ = (∑ j : Fin n, a₀ j * x j) +
              ∑ j : Fin n, ∑ ℓ : Fin L, aDev j ℓ * x j * ξ ℓ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [dotProduct, Finset.sum_mul]
              refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
        _ = (∑ j : Fin n, a₀ j * x j) +
              ∑ ℓ : Fin L, (∑ j : Fin n, aDev j ℓ * x j) * ξ ℓ := by
              congr 1
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_mul]
    have hdot : c ⬝ᵥ ξ =
        (∑ ℓ : Fin L, (∑ j : Fin n, aDev j ℓ * x j) * ξ ℓ) - bDev ⬝ᵥ ξ := by
      simp only [c, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hsum, hdot]
    ring
  have hrew : (∀ ξ ∈ Z, (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ξ) * x j) ≤ b₀ + bDev ⬝ᵥ ξ) ↔
      (∀ ξ ∈ Z, c ⬝ᵥ ξ ≤ b₀ - ∑ j : Fin n, a₀ j * x j) := by
    refine forall₂_congr fun ξ _ ↦ ?_
    have := hlin ξ
    constructor <;> intro h <;> linarith
  have hbdd := RobustCounterpart.bddAbove_dotProduct_image_of_isCompact hcpt c
  rw [hrew, ← RobustCounterpart.supportFun_le_iff hne hbdd]
  constructor <;> intro h <;> linarith

end AffineLinearization

/-! ### 2. Ellipsoidal Uncertainty Duality Bridge -/

section EllipsoidalBridge

/-- The ellipsoidal uncertainty set `ellipsoidalSet L Ω` is nonempty if and only if `0 ≤ Ω`. -/
theorem ellipsoidalSet_nonempty_iff {L : ℕ} {Ω : ℝ} :
    (ellipsoidalSet L Ω).Nonempty ↔ 0 ≤ Ω := by
  constructor
  · rintro ⟨ζ, hζ⟩
    exact (Real.sqrt_nonneg _).trans (mem_ellipsoidalSet_iff.mp hζ)
  · intro hΩ
    refine ⟨0, ?_⟩
    simpa [mem_ellipsoidalSet_iff] using hΩ

/-- At radius `Ω = 0`, the ellipsoidal uncertainty set collapses to `{0}`. -/
theorem ellipsoidalSet_zero (L : ℕ) : ellipsoidalSet L 0 = {0} := by
  rw [ellipsoidalSet_def]
  exact RobustCounterpart.transformedLpBall_zero_eq_singleton (by simp)

/-- Ellipsoidal robust counterpart equivalence: for `0 ≤ Ω`, a linear constraint `c ⬝ᵥ ζ ≤ b`
holds over `ellipsoidalSet L Ω` if and only if `Ω * √(∑ ℓ, c ℓ ^ 2) ≤ b`. -/
theorem forall_mem_ellipsoidalSet_dotProduct_le_iff {L : ℕ} {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (c : Fin L → ℝ) (b : ℝ) :
    (∀ ζ ∈ ellipsoidalSet L Ω, c ⬝ᵥ ζ ≤ b) ↔ Ω * √(∑ ℓ : Fin L, c ℓ ^ 2) ≤ b := by
  let I : Matrix (Fin L) (Fin L) ℝ := 1
  have hI : IsUnit I.det := by simp [I]
  have hne : (ellipsoidalSet L Ω).Nonempty := ellipsoidalSet_nonempty_iff.mpr hΩ
  have hcpt : IsCompact (ellipsoidalSet L Ω) := by
    rw [ellipsoidalSet_def]
    exact RobustCounterpart.isCompact_transformedLpBall hI Ω
  have hbdd := RobustCounterpart.bddAbove_dotProduct_image_of_isCompact hcpt c
  rw [← RobustCounterpart.supportFun_le_iff hne hbdd, ellipsoidalSet_def,
    RobustCounterpart.supportFun_transformedLpBall_two hI hΩ c]
  have hnorm : ‖WithLp.toLp 2 (Iᵀ *ᵥ c)‖ = √(∑ ℓ : Fin L, c ℓ ^ 2) := by
    have hmul : Iᵀ *ᵥ c = c := by
      ext ℓ
      simp [I, Matrix.mulVec, Matrix.one_apply, dotProduct]
    rw [hmul, PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

/-- Affine form of the ellipsoidal robust counterpart equivalence for `a + c ⬝ᵥ ζ ≤ 0`. -/
theorem forall_mem_ellipsoidalSet_add_dotProduct_le_iff {L : ℕ} {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (a : ℝ) (c : Fin L → ℝ) :
    (∀ ζ ∈ ellipsoidalSet L Ω, a + c ⬝ᵥ ζ ≤ 0) ↔
      a + Ω * √(∑ ℓ : Fin L, c ℓ ^ 2) ≤ 0 := by
  have hrew : (∀ ζ ∈ ellipsoidalSet L Ω, a + c ⬝ᵥ ζ ≤ 0) ↔
      (∀ ζ ∈ ellipsoidalSet L Ω, c ⬝ᵥ ζ ≤ -a) :=
    forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith
  rw [hrew, forall_mem_ellipsoidalSet_dotProduct_le_iff hΩ c (-a)]
  constructor <;> intro h <;> linarith

end EllipsoidalBridge

/-! ### 3. Polyhedral Uncertainty Duality Bridge and Sharpness Witnesses -/

section PolyhedralBridge

/-- Polyhedral robust counterpart equivalence: assuming `polyhedralSet H q` is nonempty,
`a + c ⬝ᵥ ζ ≤ 0` holds for all `ζ ∈ polyhedralSet H q` if and only if there exists a nonnegative
dual vector `ν ≥ 0` with `Hᵀ *ᵥ ν + c = 0` and `a + q ⬝ᵥ ν ≤ 0`. -/
theorem forall_mem_polyhedralSet_add_dotProduct_le_iff {K L : ℕ}
    {H : Matrix (Fin K) (Fin L) ℝ} {q : Fin K → ℝ} (hne : (polyhedralSet H q).Nonempty)
    (a : ℝ) (c : Fin L → ℝ) :
    (∀ ζ ∈ polyhedralSet H q, a + c ⬝ᵥ ζ ≤ 0) ↔
      ∃ ν : Fin K → ℝ, (∀ r : Fin K, 0 ≤ ν r) ∧
        (∀ ℓ : Fin L, (∑ r : Fin K, H r ℓ * ν r) + c ℓ = 0) ∧
        a + ∑ r : Fin K, q r * ν r ≤ 0 := by
  rw [polyhedralSet_def] at hne ⊢
  have hrew : (∀ ζ ∈ matrixPolyhedron (-H) q, a + c ⬝ᵥ ζ ≤ 0) ↔
      (∀ ζ ∈ matrixPolyhedron (-H) q, c ⬝ᵥ ζ ≤ -a) :=
    forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith
  rw [hrew, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne c (-a)]
  refine exists_congr fun ν ↦ ?_
  have hnonneg : (0 : Fin K → ℝ) ≤ ν ↔ ∀ r : Fin K, 0 ≤ ν r := Pi.le_def
  have hlin : (-H)ᵀ *ᵥ ν = c ↔ ∀ ℓ : Fin L, (∑ r : Fin K, H r ℓ * ν r) + c ℓ = 0 := by
    rw [funext_iff]
    refine forall_congr' fun ℓ ↦ ?_
    simp only [mulVec, dotProduct, transpose_apply, Matrix.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  have hobj : ν ⬝ᵥ q ≤ -a ↔ a + ∑ r : Fin K, q r * ν r ≤ 0 := by
    simp only [dotProduct]
    have hcomm : ∑ r : Fin K, ν r * q r = ∑ r : Fin K, q r * ν r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hcomm]
    constructor <;> intro h <;> linarith
  exact and_congr hnonneg (and_congr hlin hobj)

/-- Concrete witness showing that omitting multiplier nonnegativity `0 ≤ ν` in the polyhedral
dual breaks soundness: an unconstrained `ν` satisfies `Hᵀ *ᵥ ν + c = 0` and `a + q ⬝ᵥ ν ≤ 0`
on a nonempty polyhedron where the primal inequality fails. -/
theorem exists_polyhedral_unsound_without_nonneg :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (a : ℝ) (c : Fin 2 → ℝ) (ν : Fin 2 → ℝ),
      (polyhedralSet H q).Nonempty ∧
      (∀ ℓ : Fin 2, (∑ r : Fin 2, H r ℓ * ν r) + c ℓ = 0) ∧
      a + ∑ r : Fin 2, q r * ν r ≤ 0 ∧
      ¬ (∀ ζ ∈ polyhedralSet H q, a + c ⬝ᵥ ζ ≤ 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else -1) else 0
  let q : Fin 2 → ℝ := fun _ ↦ 1
  let a : ℝ := 0
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let ν : Fin 2 → ℝ := fun r ↦ if r = 0 then -1 else 0
  refine ⟨H, q, a, c, ν, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, mem_polyhedralSet_iff.mpr fun r ↦ ?_⟩
    simp [q]
  · intro ℓ
    fin_cases ℓ <;> simp [H, c, ν]
  · simp [a, q, ν]
  · intro hrob
    let ζ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    have hζ : ζ ∈ polyhedralSet H q := by
      rw [mem_polyhedralSet_iff]
      intro r
      fin_cases r <;> simp [H, q, ζ, mulVec, dotProduct]
    have hle := hrob ζ hζ
    simp [a, c, ζ, dotProduct] at hle
    linarith

/-- Concrete witness lifting `Matrix.exists_forall_mem_matrixPolyhedron_not_exists_dual_of_empty`
to `polyhedralSet`: when `polyhedralSet H q = ∅`, the primal robust constraint holds vacuously
yet no dual multiplier `ν` exists. -/
theorem exists_polyhedral_empty_not_exists_dual :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 2 → ℝ) (a : ℝ) (c : Fin 2 → ℝ),
      polyhedralSet H q = ∅ ∧
      (∀ ζ ∈ polyhedralSet H q, a + c ⬝ᵥ ζ ≤ 0) ∧
      ¬ ∃ ν : Fin 2 → ℝ, (∀ r : Fin 2, 0 ≤ ν r) ∧
        (∀ ℓ : Fin 2, (∑ r : Fin 2, H r ℓ * ν r) + c ℓ = 0) ∧
        a + ∑ r : Fin 2, q r * ν r ≤ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -1
  let a : ℝ := 0
  let c : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hempty : polyhedralSet H q = ∅ := by
    ext ζ
    simp only [Set.mem_empty_iff_false, iff_false, mem_polyhedralSet_iff]
    intro hζ
    have h0 := hζ 0
    have h1 := hζ 1
    simp [H, q, mulVec, dotProduct] at h0 h1
    linarith
  refine ⟨H, q, a, c, hempty, ?_, ?_⟩
  · intro ζ hζ
    rw [hempty] at hζ
    exact False.elim (Set.notMem_empty ζ hζ)
  · rintro ⟨ν, _, hlin, _⟩
    have h1 := hlin 1
    simp [H, c] at h1

end PolyhedralBridge

/-! ### 4. Symmetric Budgeted Uncertainty Duality Bridge and Sharpness Witness -/

section SymmBudgetBridge

/-- The symmetric budgeted uncertainty set `symmBudgetSet L Γ` is nonempty iff `0 ≤ Γ`. -/
theorem symmBudgetSet_nonempty_iff {L : ℕ} {Γ : ℝ} :
    (symmBudgetSet L Γ).Nonempty ↔ 0 ≤ Γ := by
  constructor
  · rintro ⟨ζ, hζ⟩
    exact budgetPolytope_nonempty_iff.mp
      ⟨_, mem_symmBudgetSet_iff_abs_mem_budgetPolytope.mp hζ⟩
  · intro hΓ
    refine ⟨0, mem_symmBudgetSet_iff_abs_mem_budgetPolytope.mpr ?_⟩
    have h0 : (fun ℓ : Fin L ↦ |(0 : Fin L → ℝ) ℓ|) = 0 := by ext; simp
    rw [h0]
    exact zero_mem_budgetPolytope_iff.mpr hΓ

/-- At budget `Γ = 0`, the symmetric budgeted uncertainty set collapses to `{0}`. -/
theorem symmBudgetSet_zero (L : ℕ) : symmBudgetSet L 0 = {0} := by
  ext ζ
  rw [mem_symmBudgetSet_iff_abs_mem_budgetPolytope, budgetPolytope_zero,
    Set.mem_singleton_iff, Set.mem_singleton_iff, funext_iff, funext_iff]
  simp

/-- Symmetric Bertsimas–Sim robust counterpart equivalence: for `0 ≤ Γ`, `c ⬝ᵥ ζ ≤ b` holds
over `symmBudgetSet L Γ` if and only if there exist `κ ≥ 0` and `μ ≥ 0` satisfying both sign
bounds `c ℓ ≤ κ + μ ℓ` and `-c ℓ ≤ κ + μ ℓ` with `Γ * κ + ∑ ℓ, μ ℓ ≤ b`. -/
theorem forall_mem_symmBudgetSet_dotProduct_le_iff {L : ℕ} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (c : Fin L → ℝ) (b : ℝ) :
    (∀ ζ ∈ symmBudgetSet L Γ, c ⬝ᵥ ζ ≤ b) ↔
      ∃ (κ : ℝ) (μ : Fin L → ℝ), 0 ≤ κ ∧ (∀ ℓ : Fin L, 0 ≤ μ ℓ) ∧
        (∀ ℓ : Fin L, c ℓ ≤ κ + μ ℓ ∧ -c ℓ ≤ κ + μ ℓ) ∧
        Γ * κ + ∑ ℓ : Fin L, μ ℓ ≤ b := by
  classical
  constructor
  · intro hrob
    obtain ⟨δStar, hδStar_ext, κStar, μStar, hdual, heq⟩ :=
      exists_extremePoint_and_bertsimasSimDual_eq hΓ (fun ℓ ↦ |c ℓ|)
    have hδStar_mem : δStar ∈ budgetPolytope (Fin L) Γ :=
      extremePoints_subset hδStar_ext
    have hδStar_nonneg : ∀ ℓ : Fin L, 0 ≤ δStar ℓ := fun ℓ ↦
      ((mem_budgetPolytope_iff.mp hδStar_mem).1 ℓ).1
    let ζStar : Fin L → ℝ := fun ℓ ↦ if 0 ≤ c ℓ then δStar ℓ else -δStar ℓ
    have hζStar_abs : (fun ℓ ↦ |ζStar ℓ|) = δStar := by
      ext ℓ
      dsimp only [ζStar]
      split_ifs <;> simp [abs_of_nonneg (hδStar_nonneg ℓ)]
    have hζStar_mem : ζStar ∈ symmBudgetSet L Γ :=
      mem_symmBudgetSet_iff_abs_mem_budgetPolytope.mpr (hζStar_abs ▸ hδStar_mem)
    have hdot : c ⬝ᵥ ζStar = ∑ ℓ : Fin L, |c ℓ| * δStar ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [ζStar]
      split_ifs with hc
      · rw [abs_of_nonneg hc]
      · have hneg : c ℓ < 0 := lt_of_not_ge hc
        rw [abs_of_neg hneg]
        ring
    have hdual_le : Γ * κStar + ∑ ℓ : Fin L, μStar ℓ ≤ b := by
      rw [← heq, ← hdot]
      exact hrob ζStar hζStar_mem
    rw [isBertsimasSimDualFeasible_iff] at hdual
    refine ⟨κStar, μStar, hdual.1, hdual.2.1, fun ℓ ↦ ?_, hdual_le⟩
    have habs := hdual.2.2 ℓ
    rw [abs_le] at habs
    exact ⟨habs.2, by linarith [habs.1]⟩
  · rintro ⟨κ, μ, hκ, hμ, hc, hbound⟩ ζ hζ
    have hdual : IsBertsimasSimDualFeasible (fun ℓ ↦ |c ℓ|) κ μ := by
      rw [isBertsimasSimDualFeasible_iff]
      refine ⟨hκ, hμ, fun ℓ ↦ abs_le.mpr ⟨?_, (hc ℓ).1⟩⟩
      linarith [(hc ℓ).2]
    have hδ : (fun ℓ ↦ |ζ ℓ|) ∈ budgetPolytope (Fin L) Γ :=
      mem_symmBudgetSet_iff_abs_mem_budgetPolytope.mp hζ
    have hweak := bertsimasSim_weak_duality hδ hdual
    have hdot : c ⬝ᵥ ζ ≤ ∑ ℓ : Fin L, |c ℓ| * |ζ ℓ| := by
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      exact (le_abs_self (c ℓ * ζ ℓ)).trans_eq (abs_mul (c ℓ) (ζ ℓ))
    exact hdot.trans (hweak.trans hbound)

/-- Affine form of the symmetric budgeted robust counterpart equivalence for `a + c ⬝ᵥ ζ ≤ 0`. -/
theorem forall_mem_symmBudgetSet_add_dotProduct_le_iff {L : ℕ} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (a : ℝ) (c : Fin L → ℝ) :
    (∀ ζ ∈ symmBudgetSet L Γ, a + c ⬝ᵥ ζ ≤ 0) ↔
      ∃ (κ : ℝ) (μ : Fin L → ℝ), 0 ≤ κ ∧ (∀ ℓ : Fin L, 0 ≤ μ ℓ) ∧
        (∀ ℓ : Fin L, c ℓ ≤ κ + μ ℓ ∧ -c ℓ ≤ κ + μ ℓ) ∧
        a + Γ * κ + ∑ ℓ : Fin L, μ ℓ ≤ 0 := by
  have hrew : (∀ ζ ∈ symmBudgetSet L Γ, a + c ⬝ᵥ ζ ≤ 0) ↔
      (∀ ζ ∈ symmBudgetSet L Γ, c ⬝ᵥ ζ ≤ -a) :=
    forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith
  rw [hrew, forall_mem_symmBudgetSet_dotProduct_le_iff hΓ c (-a)]
  refine exists_congr fun κ ↦ exists_congr fun μ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Concrete `L = 1`, `Γ = 1` witness showing that omitting the negative-sign dual constraint
`-c ℓ ≤ κ + μ ℓ` breaks soundness for symmetric budget uncertainty sets. -/
theorem exists_symmBudget_oneSided_unsound :
    ∃ (a : ℝ) (c : Fin 1 → ℝ) (κ : ℝ) (μ : Fin 1 → ℝ),
      0 ≤ κ ∧ (∀ ℓ : Fin 1, 0 ≤ μ ℓ) ∧ (∀ ℓ : Fin 1, c ℓ ≤ κ + μ ℓ) ∧
      a + (1 : ℝ) * κ + ∑ ℓ : Fin 1, μ ℓ ≤ 0 ∧
      ¬ (∀ ζ ∈ symmBudgetSet 1 1, a + c ⬝ᵥ ζ ≤ 0) := by
  let a : ℝ := 0
  let c : Fin 1 → ℝ := fun _ ↦ -1
  let κ : ℝ := 0
  let μ : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨a, c, κ, μ, le_rfl, fun _ ↦ le_rfl, fun _ ↦ by norm_num [c, κ, μ],
    by simp [a, κ, μ], ?_⟩
  intro hrob
  let ζ : Fin 1 → ℝ := fun _ ↦ -1
  have hζ : ζ ∈ symmBudgetSet 1 1 := by
    rw [mem_symmBudgetSet_iff]
    refine ⟨fun _ ↦ by norm_num [ζ], ?_⟩
    simp [ζ]
  have hle := hrob ζ hζ
  simp [a, c, ζ, dotProduct] at hle
  linarith

end SymmBudgetBridge

end Papers.arxiv_2110_11042
