module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.PolyhedralUnion
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_07479.Defs

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Perturbed Linear Projection, Feasibility Detection, and Multiplier Step Subproblems for NPASA

Formalization of the general Hilbert-projection solver, the `O(1 / p)` feasibility-detection theory,
and the Multiplier Step subproblems 2a–2c for Phase Two of the Nonlinear Polyhedral Active Set
Algorithm (NPASA) of Diffenderfer and Hager (`arXiv:2107.07479v1`), proved under standard Lean
axioms:

1. **General perturbed linear projection**: unique primal-slack minimizer `perturbedGraphProj` and
   variational characterization `perturbedGraphProj_spec` via `GameTheory.hilbertProjection` on the
   scaled affine graph over any nonempty closed convex set.
2. **Infeasibility detection & `O(1 / p)` perturbed projection rate**: existence, polyhedrality,
   and Hilbert projection characterization of the minimal-residual set `minResidualSet` and limit
   point `wInf`; unique solvability and variational optimality of the penalty-perturbed projection
   problem on `feasiblePairSet`; global convergence `wp M c wBar p → wInf M c wBar` as `p → ∞`; and
   the sharp `O(1 / p)` rate via spectral diagonalization of the active-support Gram matrix.
3. **Multiplier step subproblems 2a, 2b, and 2c**: strict convexity and unique attainment of Dual
   Step 2a (`NLProblem.step2aSet`), piecewise-polyhedral quadratic attainment of Dual Step 2b
   (`NLProblem.step2bSet`), and compact attainment of Primal Step 2c (`NLProblem.step2cSet`).

## Main declarations

- `perturbedGraphProj`, `perturbedGraphProj_spec`: Hilbert-projection solver and optimality and
  uniqueness specification for slack-perturbed linear subproblems.
- `posOrthant`, `matrixCLM`, `minResidualSet`, `wInf`, `feasiblePairSet`, `perturbedProjObj`, `wp`,
  `yp`: carriers and primal-slack minimizers for infeasibility detection.
- `tendsto_norm_yp_sq`, `tendsto_wp_wInf`, `feasibility_detection_rate`, `isBigO_wp_sub_wInf`:
  asymptotic convergence and `O(1 / p)` convergence rate.
- `NLProblem.step2aObj`, `NLProblem.step2aSet`, `NLProblem.existsUnique_mem_step2aSet`,
  `NLProblem.norm_nu_eta_sq_le_of_mem_step2aSet`, `NLProblem.step2bSet`,
  `NLProblem.nonempty_step2bSet`, `NLProblem.step2cConstraint`, `NLProblem.step2cSet`,
  `NLProblem.nonempty_step2cSet`: Phase Two Multiplier Step subproblems and attainment.

## Source correspondence

- `\label{section:npasa-phase-two}`, `\label{subsec:infeas}`, `\label{Sprob}`, `\label{problemS}`,
  `\label{prob:Pp}`, `\label{POptCond}`, `\label{thm:feasibility-detection}`: `posOrthant`,
  `minResidualSet`, `wInf`, `feasiblePairSet`, `perturbedProjObj`, `wp`, `yp`,
  `inner_wInf_sub_nonneg`, `inner_wp_yp_opt_cond`, `tendsto_wp_wInf`,
  `feasibility_detection_rate`, `isBigO_wp_sub_wInf`.
- `\label{alg:cms}`, `\label{def:penalized-Lagrangian}`: `NLProblem.step2aObj`,
  `NLProblem.step2aSet`, `NLProblem.existsUnique_mem_step2aSet`, `NLProblem.step2bSet`,
  `NLProblem.nonempty_step2bSet`, `NLProblem.step2cConstraint`, `NLProblem.step2cSet`,
  `NLProblem.nonempty_step2cSet`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. General Perturbed Linear Projection via Hilbert Metric Projection -/

section PerturbedLinearProjection

private def sumPair {n k : ℕ} (w : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim w.ofLp y.ofLp)

private def fstSum {n k : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin k)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))

private def sndSum {n k : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ z.ofLp (Sum.inr j))

private lemma fstSum_sumPair {n k : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin k)) : fstSum (sumPair w y) = w := by ext i; rfl

private lemma sndSum_sumPair {n k : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin k)) : sndSum (sumPair w y) = y := by ext j; rfl

private lemma sumPair_fstSum_sndSum {n k : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin k)) :
    sumPair (fstSum z) (sndSum z) = z := by ext x; rcases x with i | j <;> rfl

private lemma sumPair_sub {n k : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    sumPair w₁ y₁ - sumPair w₂ y₂ = sumPair (w₁ - w₂) (y₁ - y₂) := by
  ext x; rcases x with i | j <;> rfl

private lemma inner_sumPair {n k : ℕ} (w₁ w₂ : EuclideanSpace ℝ (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    ⟪sumPair w₁ y₁, sumPair w₂ y₂⟫_ℝ = ⟪w₁, w₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type]; rfl

private lemma continuous_fstSum {n k : ℕ} :
    Continuous (fstSum : EuclideanSpace ℝ (Fin n ⊕ Fin k) → EuclideanSpace ℝ (Fin n)) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.symm.continuous.comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (Sum.inl i)).continuous)

private lemma continuous_sndSum {n k : ℕ} :
    Continuous (sndSum : EuclideanSpace ℝ (Fin n ⊕ Fin k) → EuclideanSpace ℝ (Fin k)) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv.symm.continuous.comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (Sum.inr j)).continuous)

private def scaledGraphSet {n k : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Set (EuclideanSpace ℝ (Fin n ⊕ Fin k)) :=
  {z | fstSum z ∈ K ∧ sndSum z = β • (c - L (fstSum z - wBar))}

private lemma mem_scaledGraphSet_sumPair {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k)} {wBar w : EuclideanSpace ℝ (Fin n)} {β : ℝ} (hw : w ∈ K) :
    sumPair w (β • (c - L (w - wBar))) ∈ scaledGraphSet K L c wBar β :=
  ⟨by simpa [fstSum_sumPair] using hw, by simp [fstSum_sumPair, sndSum_sumPair]⟩

private lemma nonempty_scaledGraphSet {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    (scaledGraphSet K L c wBar β).Nonempty :=
  let ⟨w₀, hw₀⟩ := hne; ⟨sumPair w₀ (β • (c - L (w₀ - wBar))), mem_scaledGraphSet_sumPair hw₀⟩

private lemma isClosed_scaledGraphSet {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsClosed (scaledGraphSet K L c wBar β) :=
  (hK.preimage continuous_fstSum).inter <| isClosed_eq continuous_sndSum <|
    (continuous_const (y := β)).smul
      (continuous_const.sub (L.continuous.comp (continuous_fstSum.sub continuous_const)))

private lemma convex_scaledGraphSet {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    Convex ℝ (scaledGraphSet K L c wBar β) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hfst : fstSum (a • z₁ + b • z₂) = a • fstSum z₁ + b • fstSum z₂ := by ext i; rfl
  have hsnd : sndSum (a • z₁ + b • z₂) = a • sndSum z₁ + b • sndSum z₂ := by ext j; rfl
  refine ⟨hfst ▸ hK hz₁.1 hz₂.1 ha hb hab, ?_⟩
  rw [hsnd, hz₁.2, hz₂.2, hfst]
  have hwBar : wBar = a • wBar + b • wBar := by rw [← add_smul, hab, one_smul]
  have hw : a • fstSum z₁ + b • fstSum z₂ - wBar =
      a • (fstSum z₁ - wBar) + b • (fstSum z₂ - wBar) := by
    conv_lhs => rw [hwBar]
    rw [smul_sub, smul_sub]; abel
  have hc : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
  rw [hw, map_add, map_smul, map_smul]
  conv_rhs => rw [hc]
  simp only [smul_sub, smul_add]; module

/-- Primal-slack solution `(w*, y*)` minimizing `‖w - wBar‖^2 + ‖y‖^2` over `w ∈ K` and
`y = β • (c - L (w - wBar))` via Hilbert metric projection onto the scaled affine graph. -/
def perturbedGraphProj {n k : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) :=
  let z := GameTheory.hilbertProjection (scaledGraphSet K L c wBar β)
    (nonempty_scaledGraphSet hne L c wBar β)
    (isClosed_scaledGraphSet hclosed L c wBar β).isComplete
    (convex_scaledGraphSet hconv L c wBar β) (sumPair wBar 0)
  (fstSum z, sndSum z)

/-- Feasibility, variational optimality, and strict uniqueness characterization of
`perturbedGraphProj`. -/
theorem perturbedGraphProj_spec {n k : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k)) (wBar : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    (perturbedGraphProj K hne hclosed hconv L c wBar β).1 ∈ K ∧
    (perturbedGraphProj K hne hclosed hconv L c wBar β).2 =
      β • (c - L ((perturbedGraphProj K hne hclosed hconv L c wBar β).1 - wBar)) ∧
    (∀ w ∈ K, ∀ y : EuclideanSpace ℝ (Fin k), y = β • (c - L (w - wBar)) →
      0 ≤ ⟪(perturbedGraphProj K hne hclosed hconv L c wBar β).1 - wBar,
            w - (perturbedGraphProj K hne hclosed hconv L c wBar β).1⟫_ℝ +
          ⟪(perturbedGraphProj K hne hclosed hconv L c wBar β).2,
            y - (perturbedGraphProj K hne hclosed hconv L c wBar β).2⟫_ℝ) ∧
    (∀ w ∈ K, ∀ y : EuclideanSpace ℝ (Fin k), y = β • (c - L (w - wBar)) →
      ‖(perturbedGraphProj K hne hclosed hconv L c wBar β).1 - wBar‖ ^ 2 +
          ‖(perturbedGraphProj K hne hclosed hconv L c wBar β).2‖ ^ 2 ≤
        ‖w - wBar‖ ^ 2 + ‖y‖ ^ 2 ∧
      (‖w - wBar‖ ^ 2 + ‖y‖ ^ 2 ≤
          ‖(perturbedGraphProj K hne hclosed hconv L c wBar β).1 - wBar‖ ^ 2 +
            ‖(perturbedGraphProj K hne hclosed hconv L c wBar β).2‖ ^ 2 →
        w = (perturbedGraphProj K hne hclosed hconv L c wBar β).1 ∧
          y = (perturbedGraphProj K hne hclosed hconv L c wBar β).2)) := by
  dsimp only [perturbedGraphProj]
  let S := scaledGraphSet K L c wBar β
  have hSne := nonempty_scaledGraphSet hne L c wBar β
  have hScpl := (isClosed_scaledGraphSet hclosed L c wBar β).isComplete
  have hSconv := convex_scaledGraphSet hconv L c wBar β
  let z₀ := sumPair wBar (0 : EuclideanSpace ℝ (Fin k))
  let zStar := GameTheory.hilbertProjection S hSne hScpl hSconv z₀
  have hzMem : zStar ∈ S := GameTheory.hilbertProjection_mem S hSne hScpl hSconv z₀
  have hvi_all : ∀ w ∈ K, ∀ y : EuclideanSpace ℝ (Fin k), y = β • (c - L (w - wBar)) →
      0 ≤ ⟪fstSum zStar - wBar, w - fstSum zStar⟫_ℝ + ⟪sndSum zStar, y - sndSum zStar⟫_ℝ := by
    intro w hw y hy
    have hz_mem : sumPair w y ∈ S := by rw [hy]; exact mem_scaledGraphSet_sumPair hw
    have hle := GameTheory.inner_hilbertProjection_le_zero hSne hScpl hSconv z₀ hz_mem
    have hdiff₁ : z₀ - zStar = sumPair (wBar - fstSum zStar) (-sndSum zStar) := by
      conv_lhs => rw [← sumPair_fstSum_sndSum zStar]; rw [sumPair_sub, zero_sub]
    have hdiff₂ : sumPair w y - zStar = sumPair (w - fstSum zStar) (y - sndSum zStar) := by
      conv_lhs => rw [← sumPair_fstSum_sndSum zStar]; rw [sumPair_sub]
    rw [hdiff₁, hdiff₂, inner_sumPair,
      show ⟪wBar - fstSum zStar, w - fstSum zStar⟫_ℝ =
        -⟪fstSum zStar - wBar, w - fstSum zStar⟫_ℝ by rw [← inner_neg_left, neg_sub],
      inner_neg_left] at hle
    linarith
  refine ⟨hzMem.1, hzMem.2, hvi_all, fun w hw y hy ↦ ?_⟩
  have hvi := hvi_all w hw y hy
  have hid₁ : ‖w - wBar‖ ^ 2 - ‖fstSum zStar - wBar‖ ^ 2 =
      2 * ⟪fstSum zStar - wBar, w - fstSum zStar⟫_ℝ + ‖w - fstSum zStar‖ ^ 2 := by
    rw [show w - wBar = (fstSum zStar - wBar) + (w - fstSum zStar) by abel, norm_add_sq_real]; ring
  have hid₂ : ‖y‖ ^ 2 - ‖sndSum zStar‖ ^ 2 =
      2 * ⟪sndSum zStar, y - sndSum zStar⟫_ℝ + ‖y - sndSum zStar‖ ^ 2 := by
    conv_lhs => rw [show y = sndSum zStar + (y - sndSum zStar) by abel]
    rw [norm_add_sq_real]; ring
  refine ⟨by linarith [sq_nonneg ‖w - fstSum zStar‖, sq_nonneg ‖y - sndSum zStar‖], fun hle ↦ ?_⟩
  have h0w : ‖w - fstSum zStar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w - fstSum zStar‖, sq_nonneg ‖y - sndSum zStar‖]
  have h0y : ‖y - sndSum zStar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖w - fstSum zStar‖, sq_nonneg ‖y - sndSum zStar‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0w)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0y))⟩

end PerturbedLinearProjection

/-! ### 2. Infeasibility Detection and `O(1 / p)` Perturbed Projection Rate -/

section FeasibilityDetection

/-- Nonnegative orthant `{w ∈ ℝ^n | w ≥ 0}` in `EuclideanSpace ℝ (Fin n)`. -/
def posOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i, 0 ≤ w i}

theorem posOrthant_def (n : ℕ) : posOrthant n = {w | ∀ i, 0 ≤ w i} := by rfl

@[simp, grind =]
theorem mem_posOrthant_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ posOrthant n ↔ ∀ i, 0 ≤ w i := by rfl

theorem posOrthant_eq_setOf_isNonnegVec (n : ℕ) :
    posOrthant n = {w : EuclideanSpace ℝ (Fin n) | IsNonnegVec w} := by ext w; simp

theorem zero_mem_posOrthant (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ posOrthant n :=
  fun _ ↦ le_rfl

theorem nonempty_posOrthant (n : ℕ) : (posOrthant n).Nonempty := ⟨0, zero_mem_posOrthant n⟩

/-- The nonnegative orthant `posOrthant n` is a convex polyhedron. -/
theorem isConvexPolyhedron_posOrthant (n : ℕ) : TauCeti.IsConvexPolyhedron (posOrthant n) := by
  rw [posOrthant_eq_setOf_isNonnegVec]; exact isConvexPolyhedron_setOf_isNonnegVec

theorem isClosed_posOrthant (n : ℕ) : IsClosed (posOrthant n) :=
  (isConvexPolyhedron_posOrthant n).isClosed

theorem convex_posOrthant (n : ℕ) : Convex ℝ (posOrthant n) :=
  (isConvexPolyhedron_posOrthant n).convex

/-- Continuous linear map on Euclidean spaces induced by a real matrix `M`. -/
def matrixCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by ext i; simp [Matrix.mulVec_smul] }

@[simp, grind =]
theorem matrixCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := by rfl

/-- Minimal-residual set `S = argmin_{w ≥ 0} ‖c - M(w - wBar)‖^2` for a linearized equality
constraint over the nonnegative orthant. -/
def minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w ∈ posOrthant n | ∀ u ∈ posOrthant n,
    ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2 ≤
      ‖c - WithLp.toLp 2 (M *ᵥ (u - wBar).ofLp)‖ ^ 2}

theorem minResidualSet_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    minResidualSet M c wBar = {w ∈ posOrthant n | ∀ u ∈ posOrthant n,
      ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2 ≤
        ‖c - WithLp.toLp 2 (M *ᵥ (u - wBar).ofLp)‖ ^ 2} := by rfl

@[simp, grind =]
theorem mem_minResidualSet_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin m)} {wBar w : EuclideanSpace ℝ (Fin n)} :
    w ∈ minResidualSet M c wBar ↔ w ∈ posOrthant n ∧ ∀ u ∈ posOrthant n,
      ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2 ≤
        ‖c - WithLp.toLp 2 (M *ᵥ (u - wBar).ofLp)‖ ^ 2 := by rfl

private lemma norm_res_eq_matrixCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar w : EuclideanSpace ℝ (Fin n)) :
    ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ = ‖matrixCLM M w - (c + matrixCLM M wBar)‖ := by
  rw [← matrixCLM_apply, map_sub, ← norm_neg]; congr 1; abel

theorem minResidualSet_eq_polyhedralLeastSquaresOptSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    minResidualSet M c wBar =
      TauCeti.polyhedralLeastSquaresOptSet (matrixCLM M) (c + matrixCLM M wBar) (posOrthant n) := by
  ext w
  simp only [mem_minResidualSet_iff, TauCeti.mem_polyhedralLeastSquaresOptSet_iff,
    norm_res_eq_matrixCLM]

/-- Attainment of the minimal-residual least-squares problem over `posOrthant n`, proved via
polyhedral quadratic attainment (`exists_isMinOn_quad_of_isConvexPolyhedron`). -/
theorem nonempty_minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    (minResidualSet M c wBar).Nonempty := by
  let A := matrixCLM M
  let b := c + A wBar
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪A u, A v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left])
      (fun r u v ↦ by simp [map_smul, inner_smul_left, smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [map_add, inner_add_right])
      (fun r u v ↦ by simp [map_smul, inner_smul_right, smul_eq_mul])
  let ℓ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ -2 * ⟪A u, b⟫_ℝ
      map_add' := fun u₁ u₂ ↦ by rw [map_add, inner_add_left]; ring
      map_smul' := fun r u ↦ by simp [map_smul, inner_smul_left, smul_eq_mul]; ring }
  have hquad : ∀ w : EuclideanSpace ℝ (Fin n),
      B w w + ℓ w + ‖b‖ ^ 2 = ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2 := fun w ↦ by
    rw [norm_res_eq_matrixCLM, norm_sub_sq_real]
    simp only [B, ℓ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
      real_inner_self_eq_norm_sq]; ring
  have hbdd : BddBelow ((fun x ↦ B x x + ℓ x + ‖b‖ ^ 2) '' posOrthant n) :=
    ⟨0, by rintro _ ⟨w, -, rfl⟩; dsimp only; rw [hquad w]; exact sq_nonneg _⟩
  obtain ⟨wStar, hwMem, hwMin⟩ :=
    Optimization.exists_isMinOn_quad_of_isConvexPolyhedron (isConvexPolyhedron_posOrthant n)
      (nonempty_posOrthant n) B ℓ (‖b‖ ^ 2) hbdd
  refine ⟨wStar, hwMem, fun u hu ↦ ?_⟩
  have hle : B wStar wStar + ℓ wStar + ‖b‖ ^ 2 ≤ B u u + ℓ u + ‖b‖ ^ 2 := hwMin hu
  rwa [hquad wStar, hquad u] at hle

theorem isConvexPolyhedron_minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsConvexPolyhedron (minResidualSet M c wBar) := by
  rw [minResidualSet_eq_polyhedralLeastSquaresOptSet]
  exact TauCeti.isConvexPolyhedron_polyhedralLeastSquaresOptSet (isConvexPolyhedron_posOrthant n)

theorem isClosed_minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    IsClosed (minResidualSet M c wBar) := (isConvexPolyhedron_minResidualSet M c wBar).isClosed

theorem convex_minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (minResidualSet M c wBar) := (isConvexPolyhedron_minResidualSet M c wBar).convex

/-- Unique minimum-norm-shift solution
`w_∞ = argmin_{w ∈ minResidualSet M c wBar} (1/2) ‖w - wBar‖^2`
defined via `GameTheory.hilbertProjection`. -/
def wInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (minResidualSet M c wBar) (nonempty_minResidualSet M c wBar)
    (isClosed_minResidualSet M c wBar).isComplete (convex_minResidualSet M c wBar) wBar

theorem wInf_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) :
    wInf M c wBar =
      GameTheory.hilbertProjection (minResidualSet M c wBar) (nonempty_minResidualSet M c wBar)
        (isClosed_minResidualSet M c wBar).isComplete (convex_minResidualSet M c wBar) wBar := by
  rfl

theorem wInf_mem_minResidualSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    wInf M c wBar ∈ minResidualSet M c wBar := by
  rw [wInf_def]; exact GameTheory.hilbertProjection_mem _ _ _ _ _

theorem wInf_mem_posOrthant {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    wInf M c wBar ∈ posOrthant n := (wInf_mem_minResidualSet M c wBar).1

/-- First-order variational optimality condition for `wInf`:
`0 ≤ ⟪wInf M c wBar - wBar, w - wInf M c wBar⟫` for every `w ∈ minResidualSet M c wBar`. -/
theorem inner_wInf_sub_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ minResidualSet M c wBar) :
    0 ≤ ⟪wInf M c wBar - wBar, w - wInf M c wBar⟫_ℝ := by
  have hle := GameTheory.inner_hilbertProjection_le_zero (nonempty_minResidualSet M c wBar)
    (isClosed_minResidualSet M c wBar).isComplete (convex_minResidualSet M c wBar) wBar hw
  rw [← wInf_def, show wBar - wInf M c wBar = -(wInf M c wBar - wBar) by abel,
    inner_neg_left] at hle
  linarith

/-- Variational uniqueness characterization of `wInf M c wBar`. -/
theorem eq_wInf_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar p : EuclideanSpace ℝ (Fin n)) :
    p = wInf M c wBar ↔
      p ∈ minResidualSet M c wBar ∧ ∀ w ∈ minResidualSet M c wBar, 0 ≤ ⟪p - wBar, w - p⟫_ℝ := by
  rw [wInf_def, GameTheory.eq_hilbertProjection_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [show wBar - p = -(p - wBar) by abel, inner_neg_left, neg_nonpos]

theorem norm_wInf_sub_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ minResidualSet M c wBar) :
    ‖wInf M c wBar - wBar‖ ≤ ‖w - wBar‖ := by
  have hvi := inner_wInf_sub_nonneg M c wBar hw
  have hsq : ‖wInf M c wBar - wBar‖ ^ 2 ≤ ‖w - wBar‖ ^ 2 := by
    rw [show w - wBar = (wInf M c wBar - wBar) + (w - wInf M c wBar) by abel, norm_add_sq_real]
    nlinarith [sq_nonneg ‖w - wInf M c wBar‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Feasible primal-slack set `F = {(w, y) ∈ ℝ^n × ℝ^m | M(w - wBar) + y = c ∧ w ≥ 0}`. -/
def feasiblePairSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {wy | WithLp.toLp 2 (M *ᵥ (wy.1 - wBar).ofLp) + wy.2 = c ∧ wy.1 ∈ posOrthant n}

theorem feasiblePairSet_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    feasiblePairSet M c wBar =
      {wy | WithLp.toLp 2 (M *ᵥ (wy.1 - wBar).ofLp) + wy.2 = c ∧ wy.1 ∈ posOrthant n} := by rfl

@[simp, grind =]
theorem mem_feasiblePairSet_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin m)} {wBar : EuclideanSpace ℝ (Fin n)}
    {wy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    wy ∈ feasiblePairSet M c wBar ↔
      WithLp.toLp 2 (M *ᵥ (wy.1 - wBar).ofLp) + wy.2 = c ∧ wy.1 ∈ posOrthant n := by rfl

theorem mem_feasiblePairSet_iff_eq_sub {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {c : EuclideanSpace ℝ (Fin m)} {wBar : EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    (w, y) ∈ feasiblePairSet M c wBar ↔
      y = c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp) ∧ w ∈ posOrthant n := by
  rw [mem_feasiblePairSet_iff]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩

/-- Penalty-perturbed projection objective `f_p(w, y) = (1/2) ‖w - wBar‖^2 + (p/2) ‖y‖^2`. -/
def perturbedProjObj {m n : ℕ} (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (wy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖wy.1 - wBar‖ ^ 2 + (p / 2) * ‖wy.2‖ ^ 2

theorem perturbedProjObj_def {m n : ℕ} (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (wy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    perturbedProjObj wBar p wy = (1 / 2 : ℝ) * ‖wy.1 - wBar‖ ^ 2 + (p / 2) * ‖wy.2‖ ^ 2 := by rfl

@[simp, grind =]
theorem perturbedProjObj_apply {m n : ℕ} (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    perturbedProjObj wBar p (w, y) = (1 / 2 : ℝ) * ‖w - wBar‖ ^ 2 + (p / 2) * ‖y‖ ^ 2 := by rfl

/-- Primal component `w_p` of the unique minimizer `(w_p, y_p)` of `perturbedProjObj wBar p` on
`feasiblePairSet M c wBar` for `p > 0` (taking value `wInf M c wBar` when `p ≤ 0`). -/
def wp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if 0 < p then
    (perturbedGraphProj (posOrthant n) (nonempty_posOrthant n) (isClosed_posOrthant n)
      (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).1
  else wInf M c wBar

theorem wp_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    wp M c wBar p =
      if 0 < p then
        (perturbedGraphProj (posOrthant n) (nonempty_posOrthant n) (isClosed_posOrthant n)
          (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).1
      else wInf M c wBar := by rfl

/-- Slack component `y_p = c - M(w_p - wBar)` of the unique minimizer `(w_p, y_p)` of
`perturbedProjObj wBar p` on `feasiblePairSet M c wBar`. -/
def yp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) : EuclideanSpace ℝ (Fin m) :=
  c - WithLp.toLp 2 (M *ᵥ (wp M c wBar p - wBar).ofLp)

theorem yp_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    yp M c wBar p = c - WithLp.toLp 2 (M *ᵥ (wp M c wBar p - wBar).ofLp) := by rfl

private lemma perturbedGraphProj_snd_eq_sqrt_smul_yp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    (perturbedGraphProj (posOrthant n) (nonempty_posOrthant n) (isClosed_posOrthant n)
      (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).2 =
      Real.sqrt p • yp M c wBar p := by
  have hspec := perturbedGraphProj_spec (nonempty_posOrthant n) (isClosed_posOrthant n)
    (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)
  rw [hspec.2.1, yp_def, wp_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, matrixCLM_apply]

theorem wp_mem_posOrthant {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    wp M c wBar p ∈ posOrthant n := by
  rw [wp_def]
  split_ifs with hp
  · exact (perturbedGraphProj_spec (nonempty_posOrthant n) (isClosed_posOrthant n)
      (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).1
  · exact wInf_mem_posOrthant M c wBar

theorem wp_yp_mem_feasiblePairSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) (p : ℝ) :
    (wp M c wBar p, yp M c wBar p) ∈ feasiblePairSet M c wBar :=
  (mem_feasiblePairSet_iff_eq_sub).mpr ⟨yp_def M c wBar p, wp_mem_posOrthant M c wBar p⟩

/-- First-order variational optimality condition for `(wp M c wBar p, yp M c wBar p)` on
`feasiblePairSet M c wBar` when `0 < p`:
`0 ≤ ⟪wp - wBar, w - wp⟫ + p * ⟪yp, y - yp⟫` for every `(w, y) ∈ feasiblePairSet M c wBar`. -/
theorem inner_wp_yp_opt_cond {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p)
    {wy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hwy : wy ∈ feasiblePairSet M c wBar) :
    0 ≤ ⟪wp M c wBar p - wBar, wy.1 - wp M c wBar p⟫_ℝ +
      p * ⟪yp M c wBar p, wy.2 - yp M c wBar p⟫_ℝ := by
  obtain ⟨hy_eq, hw_pos⟩ := (mem_feasiblePairSet_iff_eq_sub).mp (Prod.eta wy ▸ hwy)
  have hspec := perturbedGraphProj_spec (nonempty_posOrthant n) (isClosed_posOrthant n)
    (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)
  have hvi := hspec.2.2.1 wy.1 hw_pos (Real.sqrt p • wy.2)
    (by rw [hy_eq, matrixCLM_apply])
  have hwp : (perturbedGraphProj (posOrthant n) (nonempty_posOrthant n) (isClosed_posOrthant n)
      (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).1 = wp M c wBar p := by
    rw [wp_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  rw [hwp, perturbedGraphProj_snd_eq_sqrt_smul_yp M c wBar hp, ← smul_sub, inner_smul_left,
    inner_smul_right, conj_trivial, ← mul_assoc, ← sq, Real.sq_sqrt hp.le] at hvi
  exact hvi

/-- For `0 < p`, `(wp M c wBar p, yp M c wBar p)` is the unique global minimizer of
`perturbedProjObj wBar p` on `feasiblePairSet M c wBar`. -/
theorem isMinOn_perturbedProjObj_wp_yp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    IsMinOn (perturbedProjObj wBar p) (feasiblePairSet M c wBar)
      (wp M c wBar p, yp M c wBar p) ∧
      ∀ wy ∈ feasiblePairSet M c wBar,
        perturbedProjObj wBar p wy ≤
          perturbedProjObj wBar p (wp M c wBar p, yp M c wBar p) →
        wy = (wp M c wBar p, yp M c wBar p) := by
  have hspec := perturbedGraphProj_spec (nonempty_posOrthant n) (isClosed_posOrthant n)
    (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)
  have hwp : (perturbedGraphProj (posOrthant n) (nonempty_posOrthant n) (isClosed_posOrthant n)
      (convex_posOrthant n) (matrixCLM M) c wBar (Real.sqrt p)).1 = wp M c wBar p := by
    rw [wp_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
  have hnorm_smul (v : EuclideanSpace ℝ (Fin m)) : ‖Real.sqrt p • v‖ ^ 2 = p * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg p), mul_pow, Real.sq_sqrt hp.le]
  constructor
  · intro wy hwy
    obtain ⟨hy_eq, hw_pos⟩ := (mem_feasiblePairSet_iff_eq_sub).mp (Prod.eta wy ▸ hwy)
    have hm := (hspec.2.2.2 wy.1 hw_pos (Real.sqrt p • wy.2)
      (by rw [hy_eq, matrixCLM_apply])).1
    rw [hwp, perturbedGraphProj_snd_eq_sqrt_smul_yp M c wBar hp, hnorm_smul, hnorm_smul] at hm
    change (1 / 2 : ℝ) * ‖wp M c wBar p - wBar‖ ^ 2 + (p / 2) * ‖yp M c wBar p‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖wy.1 - wBar‖ ^ 2 + (p / 2) * ‖wy.2‖ ^ 2
    linarith
  · intro wy hwy hle
    obtain ⟨hy_eq, hw_pos⟩ := (mem_feasiblePairSet_iff_eq_sub).mp (Prod.eta wy ▸ hwy)
    have huniq := (hspec.2.2.2 wy.1 hw_pos (Real.sqrt p • wy.2)
      (by rw [hy_eq, matrixCLM_apply])).2
    rw [hwp, perturbedGraphProj_snd_eq_sqrt_smul_yp M c wBar hp, hnorm_smul, hnorm_smul] at huniq
    change (1 / 2 : ℝ) * ‖wy.1 - wBar‖ ^ 2 + (p / 2) * ‖wy.2‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖wp M c wBar p - wBar‖ ^ 2 + (p / 2) * ‖yp M c wBar p‖ ^ 2 at hle
    obtain ⟨hw_eq, _⟩ := huniq (by linarith)
    ext1
    · exact hw_eq
    · rw [hy_eq, hw_eq, ← yp_def]

/-- Uniform boundedness `‖wp M c wBar p - wBar‖ ≤ ‖wInf M c wBar - wBar‖` for all `0 < p`. -/
theorem norm_wp_sub_wBar_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) :
    ‖wp M c wBar p - wBar‖ ≤ ‖wInf M c wBar - wBar‖ := by
  let yInf := c - WithLp.toLp 2 (M *ᵥ (wInf M c wBar - wBar).ofLp)
  have hfeas : (wInf M c wBar, yInf) ∈ feasiblePairSet M c wBar :=
    (mem_feasiblePairSet_iff_eq_sub).mpr ⟨rfl, wInf_mem_posOrthant M c wBar⟩
  have hmin : perturbedProjObj wBar p (wp M c wBar p, yp M c wBar p) ≤
      perturbedProjObj wBar p (wInf M c wBar, yInf) :=
    (isMinOn_perturbedProjObj_wp_yp M c wBar hp).1 hfeas
  simp only [perturbedProjObj_apply] at hmin
  have hres : ‖yInf‖ ^ 2 ≤ ‖yp M c wBar p‖ ^ 2 :=
    (wInf_mem_minResidualSet M c wBar).2 (wp M c wBar p) (wp_mem_posOrthant M c wBar p)
  have hsq : ‖wp M c wBar p - wBar‖ ^ 2 ≤ ‖wInf M c wBar - wBar‖ ^ 2 := by
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Residual convergence `‖yp M c wBar p‖ ^ 2 → ‖c - M(wInf - wBar)‖ ^ 2` as `p → ∞`. -/
theorem tendsto_norm_yp_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p : ℝ ↦ ‖yp M c wBar p‖ ^ 2) atTop
      (𝓝 (‖c - WithLp.toLp 2 (M *ᵥ (wInf M c wBar - wBar).ofLp)‖ ^ 2)) := by
  let yInf := c - WithLp.toLp 2 (M *ᵥ (wInf M c wBar - wBar).ofLp)
  have hfeas : (wInf M c wBar, yInf) ∈ feasiblePairSet M c wBar :=
    (mem_feasiblePairSet_iff_eq_sub).mpr ⟨rfl, wInf_mem_posOrthant M c wBar⟩
  have hlow : ∀ᶠ p : ℝ in atTop, ‖yInf‖ ^ 2 ≤ ‖yp M c wBar p‖ ^ 2 :=
    Eventually.of_forall fun p ↦
      (wInf_mem_minResidualSet M c wBar).2 (wp M c wBar p) (wp_mem_posOrthant M c wBar p)
  have hhigh : ∀ᶠ p : ℝ in atTop,
      ‖yp M c wBar p‖ ^ 2 ≤ ‖yInf‖ ^ 2 + ‖wInf M c wBar - wBar‖ ^ 2 / p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hmin : perturbedProjObj wBar p (wp M c wBar p, yp M c wBar p) ≤
        perturbedProjObj wBar p (wInf M c wBar, yInf) :=
      (isMinOn_perturbedProjObj_wp_yp M c wBar hp).1 hfeas
    simp only [perturbedProjObj_apply] at hmin
    have hmul : p * (‖yp M c wBar p‖ ^ 2 - ‖yInf‖ ^ 2) ≤ ‖wInf M c wBar - wBar‖ ^ 2 := by
      nlinarith [sq_nonneg ‖wp M c wBar p - wBar‖]
    have hdiv := (le_div_iff₀' hp).mpr hmul
    linarith
  have hlim_rhs : Tendsto (fun p : ℝ ↦ ‖yInf‖ ^ 2 + ‖wInf M c wBar - wBar‖ ^ 2 / p) atTop
      (𝓝 (‖yInf‖ ^ 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim_rhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs hlow hhigh

private lemma two_mul_inner_sub_eq_norm_sq {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) :
    2 * ⟪a, a - b⟫_ℝ = (‖a‖ ^ 2 - ‖b‖ ^ 2) + ‖a - b‖ ^ 2 := by
  rw [norm_sub_sq_real a b, inner_sub_right, real_inner_self_eq_norm_sq]; ring

private lemma inner_wp_sub_wBar_nonneg_of_mem_minResidualSet {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin m))
    (wBar : EuclideanSpace ℝ (Fin n)) {p : ℝ} (hp : 0 < p) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ minResidualSet M c wBar) :
    0 ≤ ⟪wp M c wBar p - wBar, w - wp M c wBar p⟫_ℝ := by
  let y := c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)
  have hfeas : (w, y) ∈ feasiblePairSet M c wBar := (mem_feasiblePairSet_iff_eq_sub).mpr ⟨rfl, hw.1⟩
  have hvi := inner_wp_yp_opt_cond M c wBar hp hfeas
  have hres : ‖y‖ ^ 2 ≤ ‖yp M c wBar p‖ ^ 2 := hw.2 (wp M c wBar p) (wp_mem_posOrthant M c wBar p)
  have hid := two_mul_inner_sub_eq_norm_sq (yp M c wBar p) y
  have hpos_y : 0 ≤ ⟪yp M c wBar p, yp M c wBar p - y⟫_ℝ := by
    nlinarith [sq_nonneg ‖yp M c wBar p - y‖]
  have hneg_y : ⟪yp M c wBar p, y - yp M c wBar p⟫_ℝ =
      -⟪yp M c wBar p, yp M c wBar p - y⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  change 0 ≤ ⟪wp M c wBar p - wBar, w - wp M c wBar p⟫_ℝ +
    p * ⟪yp M c wBar p, y - yp M c wBar p⟫_ℝ at hvi
  rw [hneg_y, mul_neg] at hvi
  linarith [mul_nonneg hp.le hpos_y]

/-- Global convergence `wp M c wBar p → wInf M c wBar` as `p → ∞`. -/
theorem tendsto_wp_wInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    Tendsto (wp M c wBar) atTop (𝓝 (wInf M c wBar)) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hbad⟩ := hnot
  choose pSeq hpSeq_ge hpSeq_dist using fun k : ℕ ↦ hbad (max 1 (k : ℝ))
  have hpSeq_pos : ∀ k, 0 < pSeq k := fun k ↦
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 (k : ℝ)).trans (hpSeq_ge k))
  have hpSeq_atTop : Tendsto pSeq atTop atTop :=
    tendsto_atTop.mpr fun R ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge R
      exact eventually_atTop.mpr ⟨N, fun k hk ↦
        hN.trans ((Nat.cast_le.mpr hk).trans ((le_max_right 1 (k : ℝ)).trans (hpSeq_ge k)))⟩
  let R := ‖wInf M c wBar - wBar‖
  have hmem_ball : ∀ k : ℕ, wp M c wBar (pSeq k) ∈ Metric.closedBall wBar R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_wp_sub_wBar_le M c wBar (hpSeq_pos k)
  obtain ⟨wTilde, -, φ, hφ_mono, hw_conv⟩ :=
    (isCompact_closedBall wBar R).tendsto_subseq hmem_ball
  have hwTilde_pos : wTilde ∈ posOrthant n :=
    (isClosed_posOrthant n).mem_of_tendsto hw_conv
      (Eventually.of_forall fun k ↦ wp_mem_posOrthant M c wBar (pSeq (φ k)))
  have hres_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
      ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2) := by
    have heq : (fun w ↦ ‖c - WithLp.toLp 2 (M *ᵥ (w - wBar).ofLp)‖ ^ 2) =
        fun w ↦ ‖matrixCLM M w - (c + matrixCLM M wBar)‖ ^ 2 :=
      funext fun w ↦ by rw [norm_res_eq_matrixCLM]
    rw [heq]; exact (((matrixCLM M).continuous.sub continuous_const).norm.pow 2)
  have hres_lim₁ : Tendsto (fun k ↦ ‖yp M c wBar (pSeq (φ k))‖ ^ 2) atTop
      (𝓝 (‖c - WithLp.toLp 2 (M *ᵥ (wTilde - wBar).ofLp)‖ ^ 2)) :=
    (hres_cont.tendsto wTilde).comp hw_conv
  have hres_lim₂ : Tendsto (fun k ↦ ‖yp M c wBar (pSeq (φ k))‖ ^ 2) atTop
      (𝓝 (‖c - WithLp.toLp 2 (M *ᵥ (wInf M c wBar - wBar).ofLp)‖ ^ 2)) :=
    (tendsto_norm_yp_sq M c wBar).comp (hpSeq_atTop.comp hφ_mono.tendsto_atTop)
  have hres_eq : ‖c - WithLp.toLp 2 (M *ᵥ (wTilde - wBar).ofLp)‖ ^ 2 =
      ‖c - WithLp.toLp 2 (M *ᵥ (wInf M c wBar - wBar).ofLp)‖ ^ 2 :=
    tendsto_nhds_unique hres_lim₁ hres_lim₂
  have hwTilde_S : wTilde ∈ minResidualSet M c wBar :=
    ⟨hwTilde_pos, fun u hu ↦ by rw [hres_eq]; exact (wInf_mem_minResidualSet M c wBar).2 u hu⟩
  have hwTilde_eq : wTilde = wInf M c wBar := by
    rw [eq_wInf_iff]
    refine ⟨hwTilde_S, fun w hw ↦ ?_⟩
    have hlim_in : Tendsto (fun k ↦ ⟪wp M c wBar (pSeq (φ k)) - wBar,
        w - wp M c wBar (pSeq (φ k))⟫_ℝ) atTop (𝓝 ⟪wTilde - wBar, w - wTilde⟫_ℝ) :=
      (hw_conv.sub tendsto_const_nhds).inner (tendsto_const_nhds.sub hw_conv)
    exact ge_of_tendsto' hlim_in fun k ↦
      inner_wp_sub_wBar_nonneg_of_mem_minResidualSet M c wBar (hpSeq_pos (φ k)) hw
  rw [hwTilde_eq] at hw_conv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hw_conv ε hε_pos
  have hlt : dist (wp M c wBar (pSeq (φ N))) (wInf M c wBar) < ε := hN N le_rfl
  linarith [hpSeq_dist (φ N)]

/-- Active-support embedding of `EuclideanSpace ℝ I` into `EuclideanSpace ℝ (Fin n)`. -/
private def embedSupport {n : ℕ} (I : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ I}) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if hi : i ∈ I then u ⟨i, hi⟩ else 0)

private def restrictSupport {n : ℕ} (I : Finset (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ {i : Fin n // i ∈ I} :=
  WithLp.toLp 2 (fun j : {i : Fin n // i ∈ I} ↦ w j.1)

private lemma embedSupport_sub {n : ℕ} (I : Finset (Fin n))
    (u v : EuclideanSpace ℝ {i : Fin n // i ∈ I}) :
    embedSupport I u - embedSupport I v = embedSupport I (u - v) := by
  ext i; simp only [embedSupport, PiLp.sub_apply, WithLp.ofLp_toLp]
  split_ifs <;> ring

private lemma norm_embedSupport {n : ℕ} (I : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ I}) :
    ‖embedSupport I u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
  have hoff : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ I), ‖embedSupport I u i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [embedSupport, (Finset.mem_filter.mp hi).2]
  rw [hoff, add_zero]
  have hfilt : Finset.univ.filter (fun i ↦ i ∈ I) = I := by ext i; simp
  rw [hfilt]
  refine (Finset.sum_coe_sort I (fun i ↦ ‖embedSupport I u i‖ ^ 2)).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by simp [embedSupport, j.2]

private lemma inner_embedSupport_left {n : ℕ} (I : Finset (Fin n))
    (u : EuclideanSpace ℝ {i : Fin n // i ∈ I}) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪embedSupport I u, w⟫_ℝ = ⟪u, restrictSupport I w⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, embedSupport, restrictSupport, WithLp.ofLp_toLp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
  have hoff : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ I),
      w i * (if hi : i ∈ I then u ⟨i, hi⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [hoff, add_zero, show Finset.univ.filter (fun i ↦ i ∈ I) = I by ext i; simp]
  refine (Finset.sum_coe_sort I _).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

/-- Per-support asymptotic target vector `v_I` and error constant `c_I ≥ 0` obtained by
diagonalizing the symmetric positive semidefinite Gram matrix `M_Iᵀ * M_I`. -/
private lemma exists_support_target_and_bound {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) (I : Finset (Fin n)) :
    ∃ (vI : EuclideanSpace ℝ (Fin n)) (cI : ℝ), 0 ≤ cI ∧
      ∀ p : ℝ, 0 < p → Finset.univ.filter (fun i : Fin n ↦ 0 < wp M c wBar p i) = I →
        ‖wp M c wBar p - vI‖ ≤ cI / p := by
  let Itype := {i : Fin n // i ∈ I}
  let MI : Matrix (Fin m) Itype ℝ := fun r j ↦ M r j.1
  let SI : Matrix Itype Itype ℝ := MIᵀ * MI
  have hSHerm : SI.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let e : OrthonormalBasis Itype ℝ (EuclideanSpace ℝ Itype) := hSHerm.eigenvectorBasis
  let lam : Itype → ℝ := hSHerm.eigenvalues
  let bVec : EuclideanSpace ℝ (Fin m) := c + matrixCLM M wBar
  let rhsI : EuclideanSpace ℝ Itype := WithLp.toLp 2 (MIᵀ *ᵥ bVec.ofLp)
  let wBarI : EuclideanSpace ℝ Itype := restrictSupport I wBar
  let bCoord : Itype → ℝ := fun j ↦ ⟪e j, rhsI⟫_ℝ
  let dCoord : Itype → ℝ := fun j ↦ ⟪e j, wBarI⟫_ℝ
  let uInfCoord : Itype → ℝ := fun j ↦ if lam j = 0 then dCoord j else bCoord j / lam j
  let uInf : EuclideanSpace ℝ Itype := ∑ j : Itype, uInfCoord j • e j
  let vI : EuclideanSpace ℝ (Fin n) := embedSupport I uInf
  let cI : ℝ := ∑ j : Itype, if lam j = 0 then 0 else |dCoord j - bCoord j / lam j| / lam j
  have hlam_nn : ∀ j : Itype, 0 ≤ lam j := fun j ↦ by
    have heig := hSHerm.mulVec_eigenvectorBasis j
    have hnorm1 : (e j).ofLp ⬝ᵥ (e j).ofLp = 1 := by
      have h1 : ‖e j‖ ^ 2 = 1 := by rw [e.norm_eq_one j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq] using h1
    have hdot : (e j).ofLp ⬝ᵥ (SI *ᵥ (e j).ofLp) = (MI *ᵥ (e j).ofLp) ⬝ᵥ (MI *ᵥ (e j).ofLp) := by
      dsimp only [SI]; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hnn : 0 ≤ (MI *ᵥ (e j).ofLp) ⬝ᵥ (MI *ᵥ (e j).ofLp) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm1, mul_one] at hdot
    linarith
  have hbCoord_zero : ∀ j : Itype, lam j = 0 → bCoord j = 0 := fun j hj0 ↦ by
    have heig := hSHerm.mulVec_eigenvectorBasis j
    dsimp only [lam] at hj0
    rw [hj0, zero_smul] at heig
    have hMI0 : MI *ᵥ (e j).ofLp = 0 := by
      have hdot : (MI *ᵥ (e j).ofLp) ⬝ᵥ (MI *ᵥ (e j).ofLp) = 0 := by
        have h1 : (e j).ofLp ⬝ᵥ (SI *ᵥ (e j).ofLp) =
            (MI *ᵥ (e j).ofLp) ⬝ᵥ (MI *ᵥ (e j).ofLp) := by
          dsimp only [SI]; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        rw [← h1, heig, dotProduct_zero]
      ext r
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_self_nonneg ((MI *ᵥ (e j).ofLp) k)).mp hdot
      exact mul_self_eq_zero.mp (hall r (Finset.mem_univ r))
    dsimp only [bCoord, rhsI]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (MIᵀ *ᵥ bVec.ofLp) ⬝ᵥ (e j).ofLp = 0
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hMI0, zero_dotProduct]
  have hcI_nn : 0 ≤ cI := Finset.sum_nonneg fun j _ ↦ by
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (hlam_nn j)
  refine ⟨vI, cI, hcI_nn, fun p hp hI_eq ↦ ?_⟩
  let up : EuclideanSpace ℝ Itype := restrictSupport I (wp M c wBar p)
  have hwp_embed : embedSupport I up = wp M c wBar p := by
    ext i
    simp only [embedSupport, up, restrictSupport, WithLp.ofLp_toLp]
    split_ifs with hi
    · rfl
    · have hnot : ¬ 0 < wp M c wBar p i := by
        intro hpos
        exact hi (hI_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      exact le_antisymm (wp_mem_posOrthant M c wBar p i) (le_of_not_gt hnot)
  have hMI_mul : ∀ u : EuclideanSpace ℝ Itype,
      WithLp.toLp 2 (M *ᵥ (embedSupport I u).ofLp) = WithLp.toLp 2 (MI *ᵥ u.ofLp) := fun u ↦ by
    ext r
    simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, embedSupport]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ I)]
    have hoff : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ I),
        M r i * (if hi : i ∈ I then u ⟨i, hi⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hoff, add_zero, show Finset.univ.filter (fun i ↦ i ∈ I) = I by ext i; simp]
    refine (Finset.sum_coe_sort I _).symm.trans ?_
    exact Finset.sum_congr rfl fun j _ ↦ by simp [MI, j.2]
  have hgrad_zero : ∀ d : EuclideanSpace ℝ Itype,
      ⟪up - wBarI, d⟫_ℝ + p * ⟪WithLp.toLp 2 (SI *ᵥ up.ofLp) - rhsI, d⟫_ℝ = 0 := by
    intro d
    let Acoef : ℝ := ⟪up - wBarI, d⟫_ℝ +
      p * ⟪WithLp.toLp 2 (MI *ᵥ up.ofLp) - bVec, WithLp.toLp 2 (MI *ᵥ d.ofLp)⟫_ℝ
    let Bcoef : ℝ := (1 / 2 : ℝ) * ‖d‖ ^ 2 +
      (p / 2) * ‖(WithLp.toLp 2 (MI *ᵥ d.ofLp) : EuclideanSpace ℝ (Fin m))‖ ^ 2
    have hδ_ex : ∃ δ > 0, ∀ t : ℝ, |t| < δ → embedSupport I (up + t • d) ∈ posOrthant n := by
      by_cases hIne : I.Nonempty
      · have hposI : ∀ j : Itype, 0 < up j := fun j ↦ by
          have hj_mem : j.1 ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < wp M c wBar p i) :=
            hI_eq.symm ▸ j.2
          exact (Finset.mem_filter.mp hj_mem).2
        let boundD : ℝ := 1 + ‖d‖
        have hbD_pos : 0 < boundD := by linarith [norm_nonneg d]
        have hmin_pos : 0 < (Finset.univ : Finset Itype).inf'
            ⟨⟨hIne.choose, hIne.choose_spec⟩, Finset.mem_univ _⟩ up :=
          (Finset.lt_inf'_iff _).mpr fun j _ ↦ hposI j
        let δ := ((Finset.univ : Finset Itype).inf'
          ⟨⟨hIne.choose, hIne.choose_spec⟩, Finset.mem_univ _⟩ up) / boundD
        refine ⟨δ, div_pos hmin_pos hbD_pos, fun t ht i ↦ ?_⟩
        simp only [embedSupport, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs with hi
        · have hj_ge : δ * boundD ≤ up ⟨i, hi⟩ := by
            dsimp only [δ]; rw [div_mul_cancel₀ _ hbD_pos.ne']
            exact Finset.inf'_le up (Finset.mem_univ ⟨i, hi⟩)
          have hd_le : |d ⟨i, hi⟩| ≤ ‖d‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le d ⟨i, hi⟩
          have hprod : |t * d ⟨i, hi⟩| ≤ δ * boundD := by
            rw [abs_mul]
            exact mul_le_mul ht.le (by dsimp [boundD]; linarith) (abs_nonneg _)
              (div_pos hmin_pos hbD_pos).le
          linarith [neg_abs_le (t * d ⟨i, hi⟩)]
        · exact le_rfl
      · rw [Finset.not_nonempty_iff_eq_empty] at hIne
        refine ⟨1, zero_lt_one, fun t _ i ↦ ?_⟩
        simp [embedSupport, hIne]
    obtain ⟨δ, hδ_pos, hfeas_t⟩ := hδ_ex
    have hquad_ge : ∀ t : ℝ, |t| < δ → 0 ≤ t * Acoef + t ^ 2 * Bcoef := fun t ht ↦ by
      let wt := embedSupport I (up + t • d)
      let yt := c - WithLp.toLp 2 (M *ᵥ (wt - wBar).ofLp)
      have hmin : perturbedProjObj wBar p (wp M c wBar p, yp M c wBar p) ≤
          perturbedProjObj wBar p (wt, yt) :=
        (isMinOn_perturbedProjObj_wp_yp M c wBar hp).1
          ((mem_feasiblePairSet_iff_eq_sub).mpr ⟨rfl, hfeas_t t ht⟩)
      simp only [perturbedProjObj_apply] at hmin
      have hwt : wt - wBar = (wp M c wBar p - wBar) + t • embedSupport I d := by
        dsimp only [wt]
        have hadd : embedSupport I (up + t • d) = embedSupport I up + t • embedSupport I d := by
          ext i; simp only [embedSupport, WithLp.ofLp_toLp, PiLp.add_apply, PiLp.smul_apply]
          split_ifs <;> simp
        rw [hadd, hwp_embed]; abel
      have hyt : yt = yp M c wBar p - t • WithLp.toLp 2 (MI *ᵥ d.ofLp) := by
        dsimp only [yt]
        rw [hwt, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add, WithLp.ofLp_smul,
          Matrix.mulVec_smul, WithLp.toLp_smul, hMI_mul d, yp_def]; abel
      have hexp₁ : ‖wt - wBar‖ ^ 2 = ‖wp M c wBar p - wBar‖ ^ 2 +
          2 * t * ⟪up - wBarI, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
        rw [hwt, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_embedSupport]
        have hin : ⟪wp M c wBar p - wBar, embedSupport I d⟫_ℝ = ⟪up - wBarI, d⟫_ℝ := by
          rw [real_inner_comm, inner_embedSupport_left, real_inner_comm]
          rfl
        rw [hin]; ring
      have hexp₂ : ‖yt‖ ^ 2 = ‖yp M c wBar p‖ ^ 2 +
          2 * t * ⟪WithLp.toLp 2 (MI *ᵥ up.ofLp) - bVec, WithLp.toLp 2 (MI *ᵥ d.ofLp)⟫_ℝ +
          t ^ 2 * ‖(WithLp.toLp 2 (MI *ᵥ d.ofLp) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
        rw [hyt, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hyp_eq : yp M c wBar p = -(WithLp.toLp 2 (MI *ᵥ up.ofLp) - bVec) := by
          rw [yp_def, ← hwp_embed, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub, hMI_mul up]
          dsimp only [bVec]; rw [matrixCLM_apply]; abel
        rw [hyp_eq, inner_neg_left]; ring
      rw [hexp₁, hexp₂] at hmin
      dsimp only [Acoef, Bcoef]; linarith
    have hA0 : Acoef = 0 := by
      by_contra hAne
      let s : ℝ := min (δ / 2) (|Acoef| / (2 * (Bcoef + 1)))
      have hB_nn : 0 ≤ Bcoef := by dsimp only [Bcoef]; positivity
      have hs_pos : 0 < s := lt_min (half_pos hδ_pos) (div_pos (abs_pos.mpr hAne) (by positivity))
      have hsB : s * Bcoef < |Acoef| := by
        have h1 : s * (2 * (Bcoef + 1)) ≤ |Acoef| :=
          (le_div_iff₀ (by positivity)).mp (min_le_right (δ / 2) (|Acoef| / (2 * (Bcoef + 1))))
        nlinarith [abs_pos.mpr hAne]
      have hs_lt : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      rcases lt_trichotomy Acoef 0 with hneg | h0 | hpos
      · have hq := hquad_ge s (by rwa [abs_of_pos hs_pos])
        rw [abs_of_neg hneg] at hsB
        nlinarith
      · exact hAne h0
      · have hq := hquad_ge (-s) (by rwa [abs_neg, abs_of_pos hs_pos])
        rw [abs_of_pos hpos] at hsB
        nlinarith
    have hadj : ⟪WithLp.toLp 2 (MI *ᵥ up.ofLp) - bVec, WithLp.toLp 2 (MI *ᵥ d.ofLp)⟫_ℝ =
        ⟪WithLp.toLp 2 (SI *ᵥ up.ofLp) - rhsI, d⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      congr 1
      · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, star_trivial]
        change (MI *ᵥ d.ofLp) ⬝ᵥ (MI *ᵥ up.ofLp) = d.ofLp ⬝ᵥ (SI *ᵥ up.ofLp)
        symm
        dsimp only [SI]
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, star_trivial]
        change (MI *ᵥ d.ofLp) ⬝ᵥ bVec.ofLp = d.ofLp ⬝ᵥ (MIᵀ *ᵥ bVec.ofLp)
        rw [dotProduct_mulVec, vecMul_transpose]
    dsimp only [Acoef] at hA0
    rwa [hadj] at hA0
  have hcoord_eq : ∀ j : Itype, (p⁻¹ + lam j) * ⟪e j, up⟫_ℝ = bCoord j + p⁻¹ * dCoord j := by
    intro j
    have hg := hgrad_zero (e j)
    have hSej : ⟪WithLp.toLp 2 (SI *ᵥ up.ofLp), e j⟫_ℝ = lam j * ⟪e j, up⟫_ℝ := by
      have heig := hSHerm.mulVec_eigenvectorBasis j
      have hsymm : SIᵀ = SI := hSHerm
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change (e j).ofLp ⬝ᵥ (SI *ᵥ up.ofLp) = lam j * (up.ofLp ⬝ᵥ (e j).ofLp)
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, heig, smul_dotProduct, smul_eq_mul,
        dotProduct_comm]
    rw [inner_sub_left, inner_sub_left, hSej] at hg
    have hc1 : ⟪up, e j⟫_ℝ = ⟪e j, up⟫_ℝ := real_inner_comm (e j) up
    have hc2 : ⟪wBarI, e j⟫_ℝ = dCoord j := real_inner_comm (e j) wBarI
    have hc3 : ⟪rhsI, e j⟫_ℝ = bCoord j := real_inner_comm (e j) rhsI
    rw [hc1, hc2, hc3] at hg
    have hp_ne : p ≠ 0 := hp.ne'
    field_simp at hg ⊢
    linarith
  have hcoord_diff : ∀ j : Itype,
      |⟪e j, up⟫_ℝ - uInfCoord j| ≤
        (if lam j = 0 then 0 else |dCoord j - bCoord j / lam j| / lam j) / p := fun j ↦ by
    have heq := hcoord_eq j
    dsimp only [uInfCoord]
    split_ifs with hj0
    · rw [hj0, add_zero, hbCoord_zero j hj0, zero_add] at heq
      have hz : ⟪e j, up⟫_ℝ = dCoord j := mul_left_cancel₀ (inv_ne_zero hp.ne') heq
      rw [hz, sub_self, abs_zero, zero_div]
    · have hlam_pos : 0 < lam j := lt_of_le_of_ne (hlam_nn j) (Ne.symm hj0)
      have hden_pos : 0 < p⁻¹ + lam j := add_pos (inv_pos.mpr hp) hlam_pos
      have hrel : (p⁻¹ + lam j) * (⟪e j, up⟫_ℝ - bCoord j / lam j) =
          p⁻¹ * (dCoord j - bCoord j / lam j) := by
        have h1 : (p⁻¹ + lam j) * (bCoord j / lam j) = p⁻¹ * (bCoord j / lam j) + bCoord j := by
          rw [add_mul, mul_div_cancel₀ _ hj0]
        linarith
      have hval : ⟪e j, up⟫_ℝ - bCoord j / lam j =
          (p⁻¹ / (p⁻¹ + lam j)) * (dCoord j - bCoord j / lam j) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne', mul_comm, hrel]
      rw [hval, abs_mul, abs_of_pos (div_pos (inv_pos.mpr hp) hden_pos)]
      have hfrac : p⁻¹ / (p⁻¹ + lam j) ≤ p⁻¹ / lam j :=
        div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) hlam_pos (by linarith [inv_pos.mpr hp])
      calc (p⁻¹ / (p⁻¹ + lam j)) * |dCoord j - bCoord j / lam j|
          ≤ (p⁻¹ / lam j) * |dCoord j - bCoord j / lam j| :=
            mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
        _ = (|dCoord j - bCoord j / lam j| / lam j) / p := by ring
  have hup_decomp : up - uInf = ∑ j : Itype, (⟪e j, up⟫_ℝ - uInfCoord j) • e j := by
    conv_lhs => rw [← e.sum_repr' up]
    dsimp only [uInf]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  rw [← hwp_embed, embedSupport_sub, norm_embedSupport, hup_decomp]
  calc ‖∑ j : Itype, (⟪e j, up⟫_ℝ - uInfCoord j) • e j‖
      ≤ ∑ j : Itype, ‖(⟪e j, up⟫_ℝ - uInfCoord j) • e j‖ := norm_sum_le _ _
    _ = ∑ j : Itype, |⟪e j, up⟫_ℝ - uInfCoord j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, e.norm_eq_one j, mul_one]
    _ ≤ ∑ j : Itype,
          (if lam j = 0 then 0 else |dCoord j - bCoord j / lam j| / lam j) / p :=
        Finset.sum_le_sum fun j _ ↦ hcoord_diff j
    _ = cI / p := (Finset.sum_div _ _ _).symm

/-- **Feasibility detection rate**: the primal perturbed projection `wp M c wBar p` converges to
`wInf M c wBar` at rate `O(1 / p)`, i.e., there exists `C ≥ 0` such that
`‖wp M c wBar p - wInf M c wBar‖ ≤ C / p` for all `p ≥ 1`. -/
theorem feasibility_detection_rate {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 1 ≤ p → ‖wp M c wBar p - wInf M c wBar‖ ≤ C / p := by
  choose vFam cFam hcFam_nn hcFam_bound using
    fun I : Finset (Fin n) ↦ exists_support_target_and_bound M c wBar I
  let C₁ : ℝ := ∑ I : Finset (Fin n), cFam I
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun I _ ↦ hcFam_nn I
  let supp : ℝ → Finset (Fin n) := fun p ↦ Finset.univ.filter (fun i : Fin n ↦ 0 < wp M c wBar p i)
  have hbound_supp : ∀ p : ℝ, 0 < p → ‖wp M c wBar p - vFam (supp p)‖ ≤ C₁ / p := fun p hp ↦ by
    have hc_le : cFam (supp p) ≤ C₁ :=
      Finset.single_le_sum (fun I _ ↦ hcFam_nn I) (Finset.mem_univ (supp p))
    exact (hcFam_bound (supp p) p hp rfl).trans (div_le_div_of_nonneg_right hc_le hp.le)
  let bad : Finset (Finset (Fin n)) := Finset.univ.filter (fun I ↦ vFam I ≠ wInf M c wBar)
  have hex_P₀ : ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ p : ℝ, P₀ ≤ p → vFam (supp p) = wInf M c wBar := by
    by_cases hbad : bad.Nonempty
    · let δ : ℝ := bad.inf' hbad (fun I ↦ ‖vFam I - wInf M c wBar‖)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hbad).mpr fun I hI ↦
        norm_sub_pos_iff.mpr (Finset.mem_filter.mp hI).2
      obtain ⟨P₁, hP₁⟩ := Metric.tendsto_atTop.mp (tendsto_wp_wInf M c wBar) (δ / 2)
        (half_pos hδ_pos)
      let P₂ : ℝ := max 1 (2 * C₁ / δ + 1)
      refine ⟨max P₁ P₂, (le_max_left 1 _).trans (le_max_right P₁ P₂), fun p hp ↦ ?_⟩
      have hp_pos : 0 < p :=
        lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans ((le_max_right P₁ P₂).trans hp))
      have hp_gt : 2 * C₁ / δ < p := by
        linarith [(le_max_right 1 (2 * C₁ / δ + 1)).trans ((le_max_right P₁ P₂).trans hp)]
      have hCp_lt : C₁ / p < δ / 2 := by
        rw [div_lt_iff₀ hp_pos]
        have hm := (div_lt_iff₀ hδ_pos).mp hp_gt
        linarith
      have hwp_lt : ‖wp M c wBar p - wInf M c wBar‖ < δ / 2 := by
        simpa [dist_eq_norm] using hP₁ p ((le_max_left P₁ P₂).trans hp)
      have hv_lt : ‖vFam (supp p) - wInf M c wBar‖ < δ := by
        calc ‖vFam (supp p) - wInf M c wBar‖
            ≤ ‖vFam (supp p) - wp M c wBar p‖ + ‖wp M c wBar p - wInf M c wBar‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖wp M c wBar p - vFam (supp p)‖ + ‖wp M c wBar p - wInf M c wBar‖ := by
              rw [norm_sub_rev]
          _ < δ / 2 + δ / 2 :=
              add_lt_add ((hbound_supp p hp_pos).trans_lt hCp_lt) hwp_lt
          _ = δ := add_halves δ
      by_contra hne
      have hmem : supp p ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact (not_le_of_gt hv_lt) (Finset.inf'_le (fun I ↦ ‖vFam I - wInf M c wBar‖) hmem)
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      refine ⟨1, le_rfl, fun p _ ↦ ?_⟩
      by_contra hne
      have hmem : supp p ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hbad] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨P₀, hP₀_ge, hP₀_eq⟩ := hex_P₀
  let C : ℝ := max C₁ (2 * P₀ * ‖wInf M c wBar - wBar‖)
  have hC_nn : 0 ≤ C := hC₁_nn.trans (le_max_left _ _)
  refine ⟨C, hC_nn, fun p hp1 ↦ ?_⟩
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  by_cases hpP₀ : P₀ ≤ p
  · rw [← hP₀_eq p hpP₀]
    exact (hbound_supp p hp_pos).trans (div_le_div_of_nonneg_right (le_max_left _ _) hp_pos.le)
  · push Not at hpP₀
    have htri : ‖wp M c wBar p - wInf M c wBar‖ ≤ 2 * ‖wInf M c wBar - wBar‖ := by
      calc ‖wp M c wBar p - wInf M c wBar‖
          ≤ ‖wp M c wBar p - wBar‖ + ‖wBar - wInf M c wBar‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖wInf M c wBar - wBar‖ + ‖wInf M c wBar - wBar‖ := by
            rw [norm_sub_rev wBar]
            exact add_le_add (norm_wp_sub_wBar_le M c wBar hp_pos) le_rfl
        _ = 2 * ‖wInf M c wBar - wBar‖ := by ring
    calc ‖wp M c wBar p - wInf M c wBar‖
        ≤ 2 * ‖wInf M c wBar - wBar‖ := htri
      _ = (2 * p * ‖wInf M c wBar - wBar‖) / p := by field_simp [hp_pos.ne']
      _ ≤ (2 * P₀ * ‖wInf M c wBar - wBar‖) / p := by
          refine div_le_div_of_nonneg_right ?_ hp_pos.le
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ C / p := div_le_div_of_nonneg_right (le_max_right _ _) hp_pos.le

/-- Asymptotic `O(1 / p)` formulation of `feasibility_detection_rate` as `p → ∞`. -/
theorem isBigO_wp_sub_wInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (wBar : EuclideanSpace ℝ (Fin n)) :
    (fun p : ℝ ↦ wp M c wBar p - wInf M c wBar) =O[atTop] (fun p : ℝ ↦ 1 / p) := by
  obtain ⟨C, _, hC⟩ := feasibility_detection_rate M c wBar
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr hp_pos.le), mul_one_div]
  exact hC p hp

end FeasibilityDetection

/-! ### 3. Multiplier Step Subproblems 2a, 2b, and 2c -/

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Objective `E_{m,0}(z, ν, η) + γ (‖ν‖^2 + ‖η‖^2)` of Dual Step 2a in the Multiplier Step. -/
def step2aObj (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.errorMult0 z neh.1 neh.2 + γ * (‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2)

theorem step2aObj_def (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :
    P.step2aObj z γ neh = P.errorMult0 z neh.1 neh.2 + γ * (‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2) := by rfl

@[simp, grind =]
theorem step2aObj_apply (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (η : EuclideanSpace ℝ (Fin m)) :
    P.step2aObj z γ (ν, η) = P.errorMult0 z ν η + γ * (‖ν‖ ^ 2 + ‖η‖ ^ 2) := by rfl

/-- Solution set `argmin_{ν, η ≥ 0} (E_{m,0}(z, ν, η) + γ (‖ν‖^2 + ‖η‖^2))` of Dual Step 2a. -/
def step2aSet (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :=
  {neh | neh.2 ∈ posOrthant m ∧
    ∀ neh', neh'.2 ∈ posOrthant m → P.step2aObj z γ neh ≤ P.step2aObj z γ neh'}

theorem step2aSet_def (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    P.step2aSet z γ = {neh | neh.2 ∈ posOrthant m ∧
      ∀ neh', neh'.2 ∈ posOrthant m → P.step2aObj z γ neh ≤ P.step2aObj z γ neh'} := by rfl

@[simp, grind =]
theorem mem_step2aSet_iff (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    {neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)} :
    neh ∈ P.step2aSet z γ ↔ neh.2 ∈ posOrthant m ∧
      ∀ neh', neh'.2 ∈ posOrthant m → P.step2aObj z γ neh ≤ P.step2aObj z γ neh' := by rfl

private def pack2a {ℓ m : ℕ} (neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (ℓ + m)) :=
  WithLp.toLp 2 (fun k ↦ match finSumFinEquiv.symm k with
    | Sum.inl i => neh.1 i
    | Sum.inr j => neh.2 j)

private def unpack2a {ℓ m : ℕ} (w : EuclideanSpace ℝ (Fin (ℓ + m))) :
    EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) :=
  (WithLp.toLp 2 (fun i ↦ w (finSumFinEquiv (Sum.inl i))),
   WithLp.toLp 2 (fun j ↦ w (finSumFinEquiv (Sum.inr j))))

private lemma unpack2a_pack2a {ℓ m : ℕ}
    (neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)) :
    unpack2a (pack2a neh) = neh := by
  ext i <;> simp [unpack2a, pack2a]

private lemma norm_sq_unpack2a {ℓ m : ℕ} (w : EuclideanSpace ℝ (Fin (ℓ + m))) :
    ‖(unpack2a w).1‖ ^ 2 + ‖(unpack2a w).2‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin (ℓ + m), ‖w k‖ ^ 2 = ∑ x : Fin ℓ ⊕ Fin m, ‖w (finSumFinEquiv x)‖ ^ 2 :=
    (Equiv.sum_comp finSumFinEquiv (fun k ↦ ‖w k‖ ^ 2)).symm
  rw [hsum, Fintype.sum_sum_type]; rfl

/-- Unique solvability of Dual Step 2a for `z ∈ P.omega` and `0 < γ`. -/
theorem existsUnique_mem_step2aSet (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ P.omega) {γ : ℝ} (hγ : 0 < γ)
    (hf : DifferentiableAt ℝ P.f z) (hh : DifferentiableAt ℝ P.h z) :
    ∃! neh, neh ∈ P.step2aSet z γ := by
  let K : Set (EuclideanSpace ℝ (Fin (ℓ + m))) :=
    {w | ∀ j : Fin m, ⟪-EuclideanSpace.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ), w⟫_ℝ ≤ 0}
  have hK_poly : TauCeti.IsConvexPolyhedron K :=
    TauCeti.isConvexPolyhedron_halfspaceInter _ _
  have hmem_K : ∀ w : EuclideanSpace ℝ (Fin (ℓ + m)), w ∈ K ↔ (unpack2a w).2 ∈ posOrthant m := by
    intro w
    simp only [K, Set.mem_ofPred_eq, inner_neg_left, EuclideanSpace.inner_single_left, map_one,
      one_mul, neg_nonpos, mem_posOrthant_iff, unpack2a]
  have hK_ne : K.Nonempty := ⟨0, (hmem_K 0).mpr (mem_posOrthant_iff.mpr fun _ ↦ le_rfl)⟩
  let fstL : EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
    { toFun := fun w ↦ (unpack2a w).1
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let sndL : EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun w ↦ (unpack2a w).2
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  let L : EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w ↦ P.jacobianHTranspose z (fstL w) + WithLp.toLp 2 (P.Aᵀ *ᵥ (sndL w).ofLp)
      map_add' := fun u v ↦ by
        rw [map_add, map_add, P.jacobianHTranspose_add, WithLp.ofLp_add, Matrix.mulVec_add,
          WithLp.toLp_add]; abel
      map_smul' := fun c u ↦ by
        rw [map_smul, map_smul, P.jacobianHTranspose_smul, WithLp.ofLp_smul, Matrix.mulVec_smul,
          WithLp.toLp_smul, smul_add, RingHom.id_apply] }
  let B : EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪L u, L v⟫_ℝ + γ * ⟪u, v⟫_ℝ)
      (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left, inner_add_left]; ring)
      (fun c u v ↦ by simp [map_smul, inner_smul_left, smul_eq_mul]; ring)
      (fun u v₁ v₂ ↦ by rw [map_add, inner_add_right, inner_add_right]; ring)
      (fun c u v ↦ by simp [map_smul, inner_smul_right, smul_eq_mul]; ring)
  let ℓLin : EuclideanSpace ℝ (Fin (ℓ + m)) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ 2 * ⟪L u, ∇ P.f z⟫_ℝ - ⟪sndL u, P.r z⟫_ℝ
      map_add' := fun u₁ u₂ ↦ by rw [map_add, map_add, inner_add_left, inner_add_left]; ring
      map_smul' := fun c u ↦ by simp [map_smul, inner_smul_left, smul_eq_mul]; ring }
  have hquad : ∀ w : EuclideanSpace ℝ (Fin (ℓ + m)),
      B w w + ℓLin w + ‖∇ P.f z‖ ^ 2 = P.step2aObj z γ (unpack2a w) := fun w ↦ by
    rw [step2aObj_def, errorMult0_def, P.lagrangianGradX_eq _ _ hf hh]
    have hLw : ∇ P.f z + P.jacobianHTranspose z (unpack2a w).1 +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (unpack2a w).2.ofLp) = ∇ P.f z + L w := by
      change _ = ∇ P.f z + (P.jacobianHTranspose z (unpack2a w).1 +
        WithLp.toLp 2 (P.Aᵀ *ᵥ (unpack2a w).2.ofLp))
      abel
    rw [hLw]
    simp only [B, ℓLin, sndL, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (∇ P.f z), norm_sq_unpack2a]; ring
  have hbdd : BddBelow ((fun w ↦ B w w + ℓLin w + ‖∇ P.f z‖ ^ 2) '' K) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hwK, rfl⟩
    dsimp only; rw [hquad w, step2aObj_def]
    have hD0 : (z, (unpack2a w).1, (unpack2a w).2) ∈ P.domainD0 :=
      ⟨hz, mem_posOrthant_iff.mp ((hmem_K w).mp hwK)⟩
    exact add_nonneg (P.errorMult0_nonneg hD0) (by positivity)
  obtain ⟨wStar, hwK, hwMin⟩ :=
    Optimization.exists_isMinOn_quad_of_isConvexPolyhedron hK_poly hK_ne B ℓLin (‖∇ P.f z‖ ^ 2) hbdd
  have hex : unpack2a wStar ∈ P.step2aSet z γ := by
    refine ⟨(hmem_K wStar).mp hwK, fun neh' hneh' ↦ ?_⟩
    have hm : B wStar wStar + ℓLin wStar + ‖∇ P.f z‖ ^ 2 ≤
        B (pack2a neh') (pack2a neh') + ℓLin (pack2a neh') + ‖∇ P.f z‖ ^ 2 :=
      hwMin ((hmem_K (pack2a neh')).mpr (by rwa [unpack2a_pack2a]))
    rwa [hquad wStar, hquad (pack2a neh'), unpack2a_pack2a] at hm
  refine ⟨unpack2a wStar, hex, fun q hq ↦ ?_⟩
  let p := unpack2a wStar
  let mid : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) :=
    ((1 / 2 : ℝ) • (p.1 + q.1), (1 / 2 : ℝ) • (p.2 + q.2))
  have hmid_pos : mid.2 ∈ posOrthant m := mem_posOrthant_iff.mpr fun j ↦ by
    simp only [mid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linarith [mem_posOrthant_iff.mp hex.1 j, mem_posOrthant_iff.mp hq.1 j]
  have hgp := P.lagrangianGradX_eq p.1 p.2 hf hh
  have hgq := P.lagrangianGradX_eq q.1 q.2 hf hh
  have hgmid : P.lagrangianGradX z mid.1 mid.2 =
      (1 / 2 : ℝ) • (P.lagrangianGradX z p.1 p.2 + P.lagrangianGradX z q.1 q.2) := by
    rw [P.lagrangianGradX_eq mid.1 mid.2 hf hh, hgp, hgq]
    simp only [mid, P.jacobianHTranspose_smul, P.jacobianHTranspose_add, WithLp.ofLp_smul,
      WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add, WithLp.toLp_smul, WithLp.toLp_add]
    module
  have hpara : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)),
      ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := fun u v ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_add_sq_real, norm_sub_sq_real]
    ring
  have hmid_obj : P.step2aObj z γ mid ≤
      (1 / 2 : ℝ) * P.step2aObj z γ p + (1 / 2 : ℝ) * P.step2aObj z γ q -
        (γ / 4) * (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) := by
    simp only [step2aObj_def, errorMult0_def]
    rw [hgmid, hpara]
    have h1 := hpara p.1 q.1
    have h2 := hpara p.2 q.2
    have hin : ⟪mid.2, P.r z⟫_ℝ = (1 / 2 : ℝ) * ⟪p.2, P.r z⟫_ℝ + (1 / 2 : ℝ) * ⟪q.2, P.r z⟫_ℝ := by
      simp only [mid]; rw [inner_smul_left, inner_add_left, conj_trivial]; ring
    rw [hin]
    change _ ≤ _
    dsimp only [mid]
    rw [h1, h2]
    nlinarith [sq_nonneg ‖P.lagrangianGradX z p.1 p.2 - P.lagrangianGradX z q.1 q.2‖]
  have hp_le := hex.2 mid hmid_pos
  have hq_le := hq.2 mid hmid_pos
  have hdiff_zero : ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ 0 := by
    have hprod : (γ / 4) * (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod (by positivity)
  have h1 : ‖p.1 - q.1‖ ^ 2 = 0 := by linarith [sq_nonneg ‖p.1 - q.1‖, sq_nonneg ‖p.2 - q.2‖]
  have h2 : ‖p.2 - q.2‖ ^ 2 = 0 := by linarith [sq_nonneg ‖p.1 - q.1‖, sq_nonneg ‖p.2 - q.2‖]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))).symm

/-- Uniform dual norm bound `‖ν‖^2 + ‖η‖^2 ≤ γ⁻¹ * ‖∇f(z)‖^2` for any `(ν, η) ∈ P.step2aSet z γ`
when `z ∈ P.omega` and `0 < γ`. -/
theorem norm_nu_eta_sq_le_of_mem_step2aSet (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ P.omega) {γ : ℝ} (hγ : 0 < γ)
    {neh : EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)}
    (hmem : neh ∈ P.step2aSet z γ)
    (hf : DifferentiableAt ℝ P.f z) (hh : DifferentiableAt ℝ P.h z) :
    ‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2 ≤ γ⁻¹ * ‖∇ P.f z‖ ^ 2 := by
  have hle : P.step2aObj z γ neh ≤ P.step2aObj z γ (0, 0) :=
    hmem.2 (0, 0) (zero_mem_posOrthant m)
  have h0 : P.step2aObj z γ (0, 0) = ‖∇ P.f z‖ ^ 2 := by
    simp [step2aObj_apply, errorMult0_def, P.lagrangianGradX_eq 0 0 hf hh, Matrix.mulVec_zero,
      WithLp.toLp_zero]
  rw [h0, step2aObj_def] at hle
  have hD0 : (z, neh.1, neh.2) ∈ P.domainD0 := ⟨hz, mem_posOrthant_iff.mp hmem.1⟩
  have herr_nn := P.errorMult0_nonneg hD0
  have hmul : γ * (‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2) ≤ ‖∇ P.f z‖ ^ 2 := by linarith
  calc ‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2
      = γ⁻¹ * (γ * (‖neh.1‖ ^ 2 + ‖neh.2‖ ^ 2)) := by field_simp [hγ.ne']
    _ ≤ γ⁻¹ * ‖∇ P.f z‖ ^ 2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hγ.le)

/-- Solution set `argmin_{η ≥ 0} E_{m,1}(z, ν, η)` of Dual Step 2b in the Multiplier Step. -/
def step2bSet (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {η ∈ posOrthant m | ∀ η' ∈ posOrthant m, P.errorMult1 z ν η ≤ P.errorMult1 z ν η'}

theorem step2bSet_def (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) :
    P.step2bSet z ν =
      {η ∈ posOrthant m | ∀ η' ∈ posOrthant m, P.errorMult1 z ν η ≤ P.errorMult1 z ν η'} := by rfl

@[simp, grind =]
theorem mem_step2bSet_iff (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    {ν : EuclideanSpace ℝ (Fin ℓ)} {η : EuclideanSpace ℝ (Fin m)} :
    η ∈ P.step2bSet z ν ↔
      η ∈ posOrthant m ∧ ∀ η' ∈ posOrthant m, P.errorMult1 z ν η ≤ P.errorMult1 z ν η' := by rfl

/-- Attainment of Dual Step 2b over `posOrthant m`, proved by partitioning `posOrthant m` into
`2^m` convex polyhedra on each of which `E_{m,1}(z, ν, ·)` is a nonnegative quadratic. -/
theorem nonempty_step2bSet (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ))
    (hf : DifferentiableAt ℝ P.f z) (hh : DifferentiableAt ℝ P.h z) :
    (P.step2bSet z ν).Nonempty := by
  let g₀ := ∇ P.f z + P.jacobianHTranspose z ν
  let AT := matrixCLM P.Aᵀ
  let aVec (S : Finset (Fin m)) : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin m) :=
    Sum.elim (fun j ↦ -EuclideanSpace.single j (1 : ℝ))
      (fun j ↦ if j ∈ S then EuclideanSpace.single j (1 : ℝ) else -EuclideanSpace.single j (1 : ℝ))
  let bVal (S : Finset (Fin m)) : Fin m ⊕ Fin m → ℝ :=
    Sum.elim (fun _ ↦ 0) (fun j ↦ if j ∈ S then -P.r z j else P.r z j)
  let Q (S : Finset (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
    {η | ∀ idx : Fin m ⊕ Fin m, ⟪aVec S idx, η⟫_ℝ ≤ bVal S idx}
  have hQ_poly : ∀ S, TauCeti.IsConvexPolyhedron (Q S) :=
    fun S ↦ TauCeti.isConvexPolyhedron_halfspaceInter (aVec S) (bVal S)
  have hQ_mem_iff : ∀ (S : Finset (Fin m)) (η : EuclideanSpace ℝ (Fin m)),
      η ∈ Q S ↔ η ∈ posOrthant m ∧
        (∀ j, if j ∈ S then η j ≤ -P.r z j else -P.r z j ≤ η j) := fun S η ↦ by
    simp only [Q, Set.mem_ofPred_eq, Sum.forall, aVec, bVal, Sum.elim_inl, Sum.elim_inr,
      inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul, neg_nonpos,
      mem_posOrthant_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    split_ifs
    · simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    · simp only [inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcover : ∀ η ∈ posOrthant m, η ∈ Q (Finset.univ.filter (fun j ↦ η j ≤ -P.r z j)) := by
    intro η hη
    rw [hQ_mem_iff]
    refine ⟨hη, fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hj
    · exact hj
    · exact le_of_not_ge hj
  have hpiece_min : ∀ S : Finset (Fin m), (Q S).Nonempty →
      ∃ ηS ∈ Q S, ∀ η ∈ Q S, P.errorMult1 z ν ηS ≤ P.errorMult1 z ν η := fun S hSne ↦ by
    let B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun u v ↦ ⟪AT u, AT v⟫_ℝ + ∑ j ∈ S, u j * v j)
        (fun u₁ u₂ v ↦ by
          rw [map_add, inner_add_left]
          simp only [PiLp.add_apply, add_mul, Finset.sum_add_distrib]; ring)
        (fun c u v ↦ by
          simp only [map_smul, inner_smul_left, conj_trivial, smul_eq_mul, PiLp.smul_apply,
            mul_assoc, ← Finset.mul_sum]; ring)
        (fun u v₁ v₂ ↦ by
          rw [map_add, inner_add_right]
          simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]; ring)
        (fun c u v ↦ by
          simp only [map_smul, inner_smul_right, smul_eq_mul, PiLp.smul_apply]
          have hs : ∑ j ∈ S, u j * (c * v j) = c * ∑ j ∈ S, u j * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring)
    let ℓLin : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ 2 * ⟪AT u, g₀⟫_ℝ
        map_add' := fun u₁ u₂ ↦ by rw [map_add, inner_add_left]; ring
        map_smul' := fun c u ↦ by simp [map_smul, inner_smul_left, smul_eq_mul]; ring }
    let cS : ℝ := ‖g₀‖ ^ 2 + ∑ j ∈ Finset.univ.filter (· ∉ S), (-P.r z j) ^ 2
    have hquad : ∀ η ∈ Q S, B η η + ℓLin η + cS = P.errorMult1 z ν η := fun η hη ↦ by
      obtain ⟨_, hcond⟩ := (hQ_mem_iff S η).mp hη
      rw [errorMult1_def, P.lagrangianGradX_eq ν η hf hh, ← matrixCLM_apply]
      simp only [B, ℓLin, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hcomp : ‖compMin (-P.r z) η‖ ^ 2 =
          (∑ j ∈ S, η j * η j) + ∑ j ∈ Finset.univ.filter (· ∉ S), (-P.r z j) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        have hflt : Finset.univ.filter (· ∈ S) = S := by ext j; simp
        rw [hflt]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : η j ≤ -P.r z j := by simpa [hj] using hcond j
          rw [compMin_apply, PiLp.neg_apply, min_eq_right hle, Real.norm_eq_abs, sq_abs, sq]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hnot : j ∉ S := (Finset.mem_filter.mp hj).2
          have hle : -P.r z j ≤ η j := by simpa [hnot] using hcond j
          simp only [compMin_apply, PiLp.neg_apply, min_eq_left hle, Real.norm_eq_abs, sq_abs]
      have hg0_eq : ∇ P.f z + P.jacobianHTranspose z ν + matrixCLM P.Aᵀ η = g₀ + AT η := rfl
      rw [hg0_eq, hcomp, norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_comm g₀]
      dsimp only [cS]; ring
    have hbdd : BddBelow ((fun η ↦ B η η + ℓLin η + cS) '' Q S) :=
      ⟨0, by rintro _ ⟨η, hη, rfl⟩; dsimp only; rw [hquad η hη]; exact P.errorMult1_nonneg z ν η⟩
    obtain ⟨ηS, hηS, hminS⟩ :=
      Optimization.exists_isMinOn_quad_of_isConvexPolyhedron (hQ_poly S) hSne B ℓLin cS hbdd
    refine ⟨ηS, hηS, fun η hη ↦ ?_⟩
    have hm : B ηS ηS + ℓLin ηS + cS ≤ B η η + ℓLin η + cS := hminS hη
    rwa [hquad ηS hηS, hquad η hη] at hm
  classical
  let NeS : Finset (Finset (Fin m)) := Finset.univ.filter (fun S ↦ (Q S).Nonempty)
  have hNeS_ne : NeS.Nonempty :=
    ⟨Finset.univ.filter (fun j ↦ (0 : ℝ) ≤ -P.r z j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hcover 0 (zero_mem_posOrthant m)⟩⟩
  let cand (S : Finset (Fin m)) : EuclideanSpace ℝ (Fin m) :=
    if h : (Q S).Nonempty then (hpiece_min S h).choose else 0
  obtain ⟨SStar, hSStar_mem, hSStar_min⟩ :=
    Finset.exists_min_image NeS (fun S ↦ P.errorMult1 z ν (cand S)) hNeS_ne
  have hSStar_ne : (Q SStar).Nonempty := (Finset.mem_filter.mp hSStar_mem).2
  have hcand_spec := (hpiece_min SStar hSStar_ne).choose_spec
  have hcand_eq : cand SStar = (hpiece_min SStar hSStar_ne).choose :=
    dite_eq_left_of_eq_true (eq_true hSStar_ne)
  refine ⟨cand SStar, ((hQ_mem_iff SStar _).mp (hcand_eq.symm ▸ hcand_spec.1)).1, fun η hη ↦ ?_⟩
  let Sη := Finset.univ.filter (fun j ↦ η j ≤ -P.r z j)
  have hηQ : η ∈ Q Sη := hcover η hη
  have hSη_ne : (Q Sη).Nonempty := ⟨η, hηQ⟩
  have hSη_mem : Sη ∈ NeS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSη_ne⟩
  calc P.errorMult1 z ν (cand SStar)
      ≤ P.errorMult1 z ν (cand Sη) := hSStar_min Sη hSη_mem
    _ ≤ P.errorMult1 z ν η := by
        dsimp only [cand]; rw [dite_eq_left_of_eq_true (eq_true hSη_ne)]
        exact (hpiece_min Sη hSη_ne).choose_spec.2 η hηQ

/-- Linearized primal feasible set `{u ∈ Ω | ∇h(z)(u - z) = 0}` of Primal Step 2c. -/
def step2cConstraint (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ P.omega | P.jacobianH z (u - z) = 0}

theorem step2cConstraint_def (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) :
    P.step2cConstraint z = {u ∈ P.omega | P.jacobianH z (u - z) = 0} := by rfl

@[simp, grind =]
theorem mem_step2cConstraint_iff (P : NLProblem n ℓ m) {z u : EuclideanSpace ℝ (Fin n)} :
    u ∈ P.step2cConstraint z ↔ u ∈ P.omega ∧ P.jacobianH z (u - z) = 0 := by rfl

theorem self_mem_step2cConstraint (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ P.omega) : z ∈ P.step2cConstraint z :=
  ⟨hz, by simp [jacobianH_def]⟩

theorem isClosed_step2cConstraint (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n)) :
    IsClosed (P.step2cConstraint z) :=
  P.isClosed_omega.inter <|
    isClosed_eq ((fderiv ℝ P.h z).continuous.comp (continuous_id.sub continuous_const))
      continuous_const

/-- Solution set `argmin_{u ∈ step2cConstraint z} L_p^i(u, ν)` of Primal Step 2c. -/
def step2cSet (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (p : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u ∈ P.step2cConstraint z |
    ∀ u' ∈ P.step2cConstraint z,
      P.penalizedLagrangian p z u ν ≤ P.penalizedLagrangian p z u' ν}

theorem step2cSet_def (P : NLProblem n ℓ m) (z : EuclideanSpace ℝ (Fin n))
    (ν : EuclideanSpace ℝ (Fin ℓ)) (p : ℝ) :
    P.step2cSet z ν p = {u ∈ P.step2cConstraint z |
      ∀ u' ∈ P.step2cConstraint z,
        P.penalizedLagrangian p z u ν ≤ P.penalizedLagrangian p z u' ν} := by rfl

@[simp, grind =]
theorem mem_step2cSet_iff (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    {ν : EuclideanSpace ℝ (Fin ℓ)} {p : ℝ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ P.step2cSet z ν p ↔ u ∈ P.step2cConstraint z ∧
      ∀ u' ∈ P.step2cConstraint z,
        P.penalizedLagrangian p z u ν ≤ P.penalizedLagrangian p z u' ν := by rfl

/-- Attainment of Primal Step 2c when `P.omega` is compact, `z ∈ P.omega`, and `f, h` are
continuous on `P.omega`. -/
theorem nonempty_step2cSet (P : NLProblem n ℓ m) {z : EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact P.omega) (hz : z ∈ P.omega)
    (hf : ContinuousOn P.f P.omega) (hh : ContinuousOn P.h P.omega)
    (ν : EuclideanSpace ℝ (Fin ℓ)) (p : ℝ) :
    (P.step2cSet z ν p).Nonempty := by
  have hsub : P.step2cConstraint z ⊆ P.omega := fun _ hu ↦ hu.1
  have hK : IsCompact (P.step2cConstraint z) :=
    hcomp.of_isClosed_subset (P.isClosed_step2cConstraint z) hsub
  have hcont : ContinuousOn (fun u ↦ P.penalizedLagrangian p z u ν) (P.step2cConstraint z) := by
    refine ((hf.mono hsub).add (continuousOn_const.inner (hh.mono hsub))).add ?_
    exact continuousOn_const.mul ((((hh.mono hsub).sub continuousOn_const).norm).pow 2)
  exact hK.exists_isMinOn ⟨z, P.self_mem_step2cConstraint hz⟩ hcont

end NLProblem

end Papers.arxiv_2107_07479
