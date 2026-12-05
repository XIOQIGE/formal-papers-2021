module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Danyang Liu, Rong Hu, and Yaping Fang,
"Solvability of a Regular Polynomial Vector Optimization Problem without Convexity",
arXiv:2101.03739 (v1), https://arxiv.org/abs/2101.03739.
Original paper copyright (c) 2021 Danyang Liu, Rong Hu, and Yaping Fang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.PolynomialRecession
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Foundations for Regular Non-Convex Polynomial Vector Optimization

This module establishes the foundational definitions, carriers, and preliminary results for
Danyang Liu, Rong Hu, and Yaping Fang, *Solvability of a Regular Polynomial Vector Optimization
Problem without Convexity* (`arXiv:2101.03739v1`, compiled source
`polynomial-arxiv.tex`):

- **Evaluation and solution sets (§1)**: vector polynomial evaluation `evalVecPoly`, scalar
  solution sets `scalarSolSet` / `polyScalarSolSet`, Pareto efficient solution sets `paretoSolSet`,
  weak Pareto efficient solution sets `weakParetoSolSet`, negative-orthant characterizations,
  single-objective collapse (`s = 1`), and closedness of `weakParetoSolSet`.
- **Cones and asymptotic cones (§2)**: positive cones `IsPosCone`, sequential characterization of
  `asymptoticCone ℝ K`, closedness, cone property, idempotence, boundedness equivalence, and
  coincidence with `Set.recessionCone` plus `K + K_∞ = K` under closedness and convexity.
- **Vector recession polynomials (§2, Def. 2.1, Rem. 2.1)**: `vecRecessionPoly`, ray asymptotic
  limit `λ ↦ f_i(λ x) / λ^{d_i}`, positive-degree homogeneity and origin vanishing, and
  single-component collapse.
- **Lower boundedness, regularity, and scalarization (§2, Defs. 2.2–2.3, Rem. 2.2, Lem. 2.1)**:
  `IsVecBoundedBelowOn`, `IsWeaklyRegular`, `IsStronglyRegular`, `sublevelSection`, and
  positive-weight scalarization efficiency (`mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection`).
- **Weak vector complementarity and type $R_0$ (§3.2)**: `weakDualCone`, `gradVecPoly`,
  `wvcpSolSet`, and `IsWVCPTypeR0`.
- **Bounded-degree vector polynomial space and regularity loci (§4)**: `VecPolySpace`, `toVecPoly`,
  `ofVecPoly`, `stronglyRegularFamily`, `weaklyRegularFamily`, joint evaluation continuity, and
  eventual degree stabilization with coefficientwise recession-polynomial convergence.

## Main declarations

- `Papers.«arxiv-2101.03739».evalVecPoly`,
  `Papers.«arxiv-2101.03739».scalarSolSet`,
  `Papers.«arxiv-2101.03739».polyScalarSolSet`,
  `Papers.«arxiv-2101.03739».paretoSolSet`,
  `Papers.«arxiv-2101.03739».weakParetoSolSet`,
  `Papers.«arxiv-2101.03739».paretoSolSet_subset_weakParetoSolSet`,
  `Papers.«arxiv-2101.03739».isClosed_weakParetoSolSet`.
- `Papers.«arxiv-2101.03739».IsPosCone`,
  `Papers.«arxiv-2101.03739».mem_asymptoticCone_iff_seq`,
  `Papers.«arxiv-2101.03739».isClosed_and_isPosCone_asymptoticCone`,
  `Papers.«arxiv-2101.03739».asymptoticCone_idem`,
  `Papers.«arxiv-2101.03739».isBounded_iff_asymptoticCone_eq_zero`,
  `Papers.«arxiv-2101.03739».asymptoticCone_eq_recessionCone_of_convex`,
  `Papers.«arxiv-2101.03739».add_asymptoticCone_eq_self_of_convex`.
- `Papers.«arxiv-2101.03739».vecRecessionPoly`,
  `Papers.«arxiv-2101.03739».tendsto_evalVecPoly_div_pow_vecRecessionPoly`,
  `Papers.«arxiv-2101.03739».tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto`,
  `Papers.«arxiv-2101.03739».evalVecPoly_vecRecessionPoly_smul`,
  `Papers.«arxiv-2101.03739».evalVecPoly_vecRecessionPoly_zero`,
  `Papers.«arxiv-2101.03739».vecRecessionPoly_fin_one`.
- `Papers.«arxiv-2101.03739».IsVecBoundedBelowOn`,
  `Papers.«arxiv-2101.03739».isVecBoundedBelowOn_iff_forall_bddBelow`,
  `Papers.«arxiv-2101.03739».IsWeaklyRegular`,
  `Papers.«arxiv-2101.03739».IsStronglyRegular`,
  `Papers.«arxiv-2101.03739».IsStronglyRegular.isWeaklyRegular`,
  `Papers.«arxiv-2101.03739».isStronglyRegular_iff_isWeaklyRegular_fin_one`,
  `Papers.«arxiv-2101.03739».sublevelSection`,
  `Papers.«arxiv-2101.03739».mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection`.
- `Papers.«arxiv-2101.03739».weakDualCone`,
  `Papers.«arxiv-2101.03739».gradVecPoly`,
  `Papers.«arxiv-2101.03739».wvcpSolSet`,
  `Papers.«arxiv-2101.03739».IsWVCPTypeR0`.
- `Papers.«arxiv-2101.03739».VecPolySpace`,
  `Papers.«arxiv-2101.03739».toVecPoly`,
  `Papers.«arxiv-2101.03739».ofVecPoly`,
  `Papers.«arxiv-2101.03739».stronglyRegularFamily`,
  `Papers.«arxiv-2101.03739».weaklyRegularFamily`,
  `Papers.«arxiv-2101.03739».stronglyRegularFamily_subset_weaklyRegularFamily`,
  `Papers.«arxiv-2101.03739».tendsto_evalVecPoly_toVecPoly`,
  `Papers.«arxiv-2101.03739».eventually_totalDegree_eq_of_tendsto`,
  `Papers.«arxiv-2101.03739».tendsto_coeff_vecRecessionPoly_of_tendsto`,
  `Papers.«arxiv-2101.03739».tendsto_evalVecPoly_toVecPoly_div_pow_of_tendsto`,
  `Papers.«arxiv-2101.03739».tendsto_evalVecPoly_vecRecessionPoly_div_pow_of_tendsto`.

## Source correspondence

Anchored to `polynomial-arxiv.tex` (`arXiv:2101.03739v1`):

- §1 (lines 62–71): `evalVecPoly`, `scalarSolSet`, `polyScalarSolSet`, `paretoSolSet`,
  `weakParetoSolSet`, and solution-set characterizations.
- §2 (lines 78–82): `IsPosCone` and asymptotic cone preliminaries.
- §2 Definition 2.1 & Remark 2.1 (`\label{recpoly}`): `vecRecessionPoly` and limit/homogeneity
  properties.
- §2 Definition 2.2: `IsVecBoundedBelowOn` and `isVecBoundedBelowOn_iff_forall_bddBelow`.
- §2 Definition 2.3 & Remark 2.2: `IsWeaklyRegular`, `IsStronglyRegular`, and `s = 1` collapse.
- §2 Lemma 2.1 (`\label{scalars}`): `sublevelSection` and
  `mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection`.
- §3.2 (lines 253–257): `weakDualCone`, `gradVecPoly`, `wvcpSolSet`, `IsWVCPTypeR0`.
- §4 (lines 296–301): `VecPolySpace`, `toVecPoly`, `stronglyRegularFamily`, `weaklyRegularFamily`,
  and bounded-degree convergence lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2101_03739

open Filter Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Evaluation and solution sets (§1) -/

section EvaluationAndSolutionSets

/-- Evaluation of a vector polynomial `f : Fin s → MvPolynomial (Fin n) ℝ` at a point
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalVecPoly {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin s → ℝ :=
  fun i ↦ MvPolynomial.eval (WithLp.ofLp x) (f i)

/-- Definitional equality for `Papers.«arxiv-2101.03739».evalVecPoly`. -/
theorem evalVecPoly_def {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly f x = fun i ↦ MvPolynomial.eval (WithLp.ofLp x) (f i) := rfl

/-- Coordinate evaluation of `evalVecPoly`. -/
@[simp, grind =]
theorem evalVecPoly_apply {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    evalVecPoly f x i = MvPolynomial.eval (WithLp.ofLp x) (f i) := rfl

/-- Evaluation of any vector polynomial `f` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_evalVecPoly {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ) :
    Continuous (evalVecPoly f) :=
  continuous_pi fun i ↦ (MvPolynomial.differentiable_eval_euclidean (f i)).continuous

/-- Evaluation of any vector polynomial `f` is everywhere Fréchet differentiable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_evalVecPoly {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (evalVecPoly f) :=
  fun x ↦ differentiableAt_pi.mpr fun i ↦ MvPolynomial.differentiable_eval_euclidean (f i) x

/-- Evaluation of a sum of vector polynomials. -/
theorem evalVecPoly_add {n s : ℕ} (f g : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly (f + g) x = evalVecPoly f x + evalVecPoly g x := by
  ext i
  simp only [evalVecPoly_apply, Pi.add_apply, map_add]

/-- Evaluation of a difference of vector polynomials. -/
theorem evalVecPoly_sub {n s : ℕ} (f g : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly (f - g) x = evalVecPoly f x - evalVecPoly g x := by
  ext i
  simp only [evalVecPoly_apply, Pi.sub_apply, map_sub]

/-- Evaluation of a real scalar multiple of a vector polynomial. -/
theorem evalVecPoly_smul {n s : ℕ} (c : ℝ) (f : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly (c • f) x = c • evalVecPoly f x := by
  ext i
  simp only [evalVecPoly_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]

/-- Evaluation of the zero vector polynomial vanishes identically. -/
theorem evalVecPoly_zero {n s : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalVecPoly (0 : Fin s → MvPolynomial (Fin n) ℝ) x = 0 := by
  ext i
  simp only [evalVecPoly_apply, Pi.zero_apply, map_zero]

private lemma tendsto_euclidean_ofLp {n : ℕ} {α : Type*} {l : Filter α}
    {xSeq : α → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq l (𝓝 x)) :
    Tendsto (fun k ↦ WithLp.ofLp (xSeq k)) l (𝓝 (WithLp.ofLp x)) := by
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  filter_upwards [hx ε hε] with k hk
  exact (PiLp.dist_apply_le (xSeq k) x j).trans_lt hk

private lemma tendsto_euclidean_smul_ofLp {n : ℕ} {α : Type*} {l : Filter α}
    {t : α → ℝ} {xSeq : α → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto (fun k ↦ (t k)⁻¹ • xSeq k) l (𝓝 v)) :
    Tendsto (fun k ↦ (t k)⁻¹ • WithLp.ofLp (xSeq k)) l (𝓝 (WithLp.ofLp v)) :=
  (tendsto_euclidean_ofLp hx).congr fun k ↦ WithLp.ofLp_smul 2 (t k)⁻¹ (xSeq k)

/-- Solution set `SOL(K, g)` of minimizing a scalar function `g : E → ℝ` over `K : Set E`. -/
def scalarSolSet {E : Type*} (K : Set E) (g : E → ℝ) : Set E :=
  {x ∈ K | IsMinOn g K x}

/-- Definitional equality for `Papers.«arxiv-2101.03739».scalarSolSet`. -/
theorem scalarSolSet_def {E : Type*} (K : Set E) (g : E → ℝ) :
    scalarSolSet K g = {x ∈ K | IsMinOn g K x} := rfl

/-- Membership characterization for `scalarSolSet`. -/
@[simp, grind =]
theorem mem_scalarSolSet_iff {E : Type*} {K : Set E} {g : E → ℝ} {x : E} :
    x ∈ scalarSolSet K g ↔ x ∈ K ∧ IsMinOn g K x := Iff.rfl

/-- Every element of `scalarSolSet K g` belongs to `K`. -/
theorem scalarSolSet_subset {E : Type*} (K : Set E) (g : E → ℝ) : scalarSolSet K g ⊆ K :=
  fun _ hx ↦ hx.1

/-- Scalar polynomial solution set `SOL(K, p)` for `p : MvPolynomial (Fin n) ℝ` on
`K : Set (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def polyScalarSolSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  scalarSolSet K (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) p)

/-- Definitional equality for `Papers.«arxiv-2101.03739».polyScalarSolSet`. -/
theorem polyScalarSolSet_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) :
    polyScalarSolSet K p = scalarSolSet K (fun x ↦ MvPolynomial.eval (WithLp.ofLp x) p) := rfl

/-- Membership characterization for `polyScalarSolSet`. -/
@[simp, grind =]
theorem mem_polyScalarSolSet_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyScalarSolSet K p ↔
      x ∈ K ∧ IsMinOn (fun z ↦ MvPolynomial.eval (WithLp.ofLp z) p) K x :=
  Iff.rfl

/-- Coordinatewise inequality characterization for `polyScalarSolSet`. -/
theorem mem_polyScalarSolSet_iff_forall_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {p : MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyScalarSolSet K p ↔
      x ∈ K ∧ ∀ y ∈ K, MvPolynomial.eval (WithLp.ofLp x) p ≤ MvPolynomial.eval (WithLp.ofLp y) p :=
  Iff.rfl

/-- Every element of `polyScalarSolSet K p` belongs to `K`. -/
theorem polyScalarSolSet_subset {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) : polyScalarSolSet K p ⊆ K :=
  fun _ hx ↦ hx.1

/-- Pareto efficient solution set `SOL^s(K, f)` of `PVOP(K, f)`. -/
noncomputable def paretoSolSet {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K | Multiobjective.IsEfficient K (evalVecPoly f) x}

/-- Definitional equality for `Papers.«arxiv-2101.03739».paretoSolSet`. -/
theorem paretoSolSet_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) :
    paretoSolSet K f = {x ∈ K | Multiobjective.IsEfficient K (evalVecPoly f) x} := rfl

/-- Every Pareto efficient solution belongs to `K`. -/
theorem paretoSolSet_subset {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : paretoSolSet K f ⊆ K :=
  fun _ hx ↦ hx.1

/-- Weak Pareto efficient solution set `SOL^w(K, f)` of `PVOP(K, f)`. -/
noncomputable def weakParetoSolSet {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K | Multiobjective.IsWeaklyEfficient K (evalVecPoly f) x}

/-- Definitional equality for `Papers.«arxiv-2101.03739».weakParetoSolSet`. -/
theorem weakParetoSolSet_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) :
    weakParetoSolSet K f = {x ∈ K | Multiobjective.IsWeaklyEfficient K (evalVecPoly f) x} := rfl

/-- Every weakly Pareto efficient solution belongs to `K`. -/
theorem weakParetoSolSet_subset {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : weakParetoSolSet K f ⊆ K :=
  fun _ hx ↦ hx.1

/-- Coordinatewise characterization of Pareto efficiency `SOL^s(K, f)`. -/
@[simp, grind =]
theorem mem_paretoSolSet_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ paretoSolSet K f ↔
      xStar ∈ K ∧ ∀ x ∈ K,
        ¬ ((∀ i, evalVecPoly f x i ≤ evalVecPoly f xStar i) ∧
          ∃ i, evalVecPoly f x i < evalVecPoly f xStar i) := by
  rw [paretoSolSet_def, Set.mem_sep_iff, Multiobjective.isEfficient_iff]
  simp only [Pi.lt_def, Pi.le_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Negative-orthant characterization matching `f(x) - f(x^*) ∉ -ℝ^s_+ \ {0}`. -/
theorem mem_paretoSolSet_iff_sub_not_mem {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ paretoSolSet K f ↔
      xStar ∈ K ∧ ∀ x ∈ K,
        ¬ ((∀ i, evalVecPoly f x i - evalVecPoly f xStar i ≤ 0) ∧
          evalVecPoly f x - evalVecPoly f xStar ≠ 0) := by
  rw [mem_paretoSolSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  constructor
  · rintro ⟨hle, i, hlt⟩
    refine ⟨fun j ↦ sub_nonpos.mpr (hle j), fun hzero ↦ ?_⟩
    have h0 := congrFun hzero i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    exact hlt.ne h0
  · rintro ⟨hle_sub, hne⟩
    have hle : ∀ i, evalVecPoly f x i ≤ evalVecPoly f xStar i := fun i ↦ sub_nonpos.mp (hle_sub i)
    refine ⟨hle, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hne (funext fun i ↦ sub_eq_zero.mpr (le_antisymm (hle i) (hnot i)))

/-- Coordinatewise characterization of weak Pareto efficiency `SOL^w(K, f)`. -/
@[simp, grind =]
theorem mem_weakParetoSolSet_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ weakParetoSolSet K f ↔
      xStar ∈ K ∧ ∀ x ∈ K, ∃ i, evalVecPoly f xStar i ≤ evalVecPoly f x i := by
  rw [weakParetoSolSet_def, Set.mem_sep_iff, Multiobjective.isWeaklyEfficient_iff_exists_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Negative-interior-orthant characterization matching `f(x) - f(x^*) ∉ -int ℝ^s_+`. -/
theorem mem_weakParetoSolSet_iff_sub_not_mem {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ weakParetoSolSet K f ↔
      xStar ∈ K ∧ ∀ x ∈ K, ¬ ∀ i, evalVecPoly f x i - evalVecPoly f xStar i < 0 := by
  rw [mem_weakParetoSolSet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  simp only [sub_lt_zero, not_forall, not_lt]

/-- For `s ≥ 1` (`[NeZero s]`), every Pareto efficient solution is weakly Pareto efficient. -/
theorem paretoSolSet_subset_weakParetoSolSet {n s : ℕ} [NeZero s]
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : Fin s → MvPolynomial (Fin n) ℝ) :
    paretoSolSet K f ⊆ weakParetoSolSet K f := by
  intro x hx
  rw [mem_paretoSolSet_iff] at hx
  rw [mem_weakParetoSolSet_iff]
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  exact hx.2 y hy ⟨fun i ↦ (hnot i).le, 0, hnot 0⟩

/-- When `s = 1`, `SOL^s(K, f)` coincides with the scalar solution set `SOL(K, f 0)`. -/
theorem paretoSolSet_fin_one_eq_polyScalarSolSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin 1 → MvPolynomial (Fin n) ℝ) :
    paretoSolSet K f = polyScalarSolSet K (f 0) := by
  ext x
  rw [paretoSolSet_def, Set.mem_sep_iff,
    Multiobjective.isEfficient_iff_mem_and_isMinOn_of_subsingleton 0]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- When `s = 1`, `SOL^w(K, f)` coincides with the scalar solution set `SOL(K, f 0)`. -/
theorem weakParetoSolSet_fin_one_eq_polyScalarSolSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin 1 → MvPolynomial (Fin n) ℝ) :
    weakParetoSolSet K f = polyScalarSolSet K (f 0) := by
  ext x
  rw [weakParetoSolSet_def, Set.mem_sep_iff,
    Multiobjective.isWeaklyEfficient_iff_mem_and_isMinOn_of_subsingleton 0]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Any minimizer of a single component `f i` on `K` is weakly Pareto efficient for `f` on `K`. -/
theorem polyScalarSolSet_subset_weakParetoSolSet {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) (i : Fin s) :
    polyScalarSolSet K (f i) ⊆ weakParetoSolSet K f := by
  intro x hx
  rw [mem_polyScalarSolSet_iff] at hx
  rw [weakParetoSolSet_def, Set.mem_sep_iff]
  exact ⟨hx.1, Multiobjective.isWeaklyEfficient_of_isMinOn_coord i hx.1 hx.2⟩

/-- If `K` is closed, then the weak Pareto solution set `SOL^w(K, f)` is closed. -/
theorem isClosed_weakParetoSolSet {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (f : Fin s → MvPolynomial (Fin n) ℝ) :
    IsClosed (weakParetoSolSet K f) := by
  have heq : weakParetoSolSet K f =
      K ∩ ⋂ x ∈ K, ⋃ i : Fin s, {y | evalVecPoly f y i ≤ evalVecPoly f x i} := by
    ext y
    simp only [mem_weakParetoSolSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
  rw [heq]
  refine hK.inter (isClosed_biInter fun x _ ↦ isClosed_iUnion_of_finite fun i ↦ ?_)
  exact isClosed_le ((continuous_apply i).comp (continuous_evalVecPoly f)) continuous_const

end EvaluationAndSolutionSets

/-! ### Cones and asymptotic cones (§2) -/

section AsymptoticConePreliminaries

/-- A nonempty subset `C` is a positive cone if `t • x ∈ C` for every `x ∈ C` and `t > 0`. -/
def IsPosCone {E : Type*} [SMul ℝ E] (C : Set E) : Prop :=
  C.Nonempty ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C

/-- Definitional equality for `Papers.«arxiv-2101.03739».IsPosCone`. -/
theorem isPosCone_def {E : Type*} [SMul ℝ E] (C : Set E) :
    IsPosCone C = (C.Nonempty ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C) := rfl

/-- Logical characterization for `IsPosCone`. -/
@[simp, grind =]
theorem isPosCone_iff {E : Type*} [SMul ℝ E] {C : Set E} :
    IsPosCone C ↔ C.Nonempty ∧ ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C := Iff.rfl

/-- Sequential characterization of the asymptotic cone `K_∞` of `K ⊆ ℝ^n`. -/
theorem mem_asymptoticCone_iff_seq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ asymptoticCone ℝ K ↔
      ∃ (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)),
        (∀ k, 0 < t k) ∧ Tendsto t atTop atTop ∧ (∀ k, x k ∈ K) ∧
          Tendsto (fun k ↦ (t k)⁻¹ • x k) atTop (𝓝 v) :=
  Multiobjective.mem_asymptoticCone_iff_exists_seq

/-- For any nonempty set `K ⊆ ℝ^n`, its asymptotic cone `K_∞` is a closed positive cone. -/
theorem isClosed_and_isPosCone_asymptoticCone {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) :
    IsClosed (asymptoticCone ℝ K) ∧ IsPosCone (asymptoticCone ℝ K) :=
  ⟨isClosed_asymptoticCone, asymptoticCone_nonempty.mpr hKne,
    fun _ hx _ ht ↦ smul_mem_asymptoticCone ht.le hx⟩

/-- Idempotence of the asymptotic cone: `(K_∞)_∞ = K_∞`. -/
theorem asymptoticCone_idem {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    asymptoticCone ℝ (asymptoticCone ℝ K) = asymptoticCone ℝ K :=
  asymptoticCone_asymptoticCone K

/-- A nonempty subset `K ⊆ ℝ^n` is bounded if and only if `K_∞ = {0}`. -/
theorem isBounded_iff_asymptoticCone_eq_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) :
    Bornology.IsBounded K ↔ asymptoticCone ℝ K = {0} :=
  Multiobjective.isBounded_iff_asymptoticCone_eq_singleton_zero hKne

/-- For a nonempty closed convex set `K ⊆ ℝ^n`, `K_∞` is convex and equals
`Set.recessionCone ℝ K`. -/
theorem asymptoticCone_eq_recessionCone_of_convex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K) :
    Convex ℝ (asymptoticCone ℝ K) ∧
      asymptoticCone ℝ K = (Set.recessionCone ℝ K : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨hKconv.asymptoticCone, (hKconv.recessionCone_eq_asymptoticCone hKclosed hKne).symm⟩

/-- For a nonempty closed convex set `K ⊆ ℝ^n`, `K + K_∞ = K`. Convexity is essential here. -/
theorem add_asymptoticCone_eq_self_of_convex {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hKconv : Convex ℝ K) :
    K + asymptoticCone ℝ K = K := by
  ext y
  constructor
  · rw [Set.mem_add]
    rintro ⟨x, hx, v, hv, rfl⟩
    have hmem := hKconv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hKclosed zero_le_one hv hx
    simpa only [one_smul, vadd_eq_add, add_comm] using hmem
  · intro hy
    exact Set.mem_add.mpr ⟨y, hy, 0, zero_mem_asymptoticCone.mpr hKne, add_zero y⟩

end AsymptoticConePreliminaries

/-! ### Vector recession polynomials (§2, Definition 2.1, Remark 2.1) -/

section VectorRecessionPoly

/-- Vector recession polynomial `p^∞` of `p : Fin s → MvPolynomial (Fin n) ℝ`, defined
componentwise by taking the leading homogeneous part `MvPolynomial.recessionPoly (p i)`. -/
noncomputable def vecRecessionPoly {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ) :
    Fin s → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.recessionPoly (p i)

/-- Definitional equality for `Papers.«arxiv-2101.03739».vecRecessionPoly`. -/
theorem vecRecessionPoly_def {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ) :
    vecRecessionPoly p = fun i ↦ MvPolynomial.recessionPoly (p i) := rfl

/-- Component formula for `vecRecessionPoly`. -/
@[simp, grind =]
theorem vecRecessionPoly_apply {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ) (i : Fin s) :
    vecRecessionPoly p i = MvPolynomial.recessionPoly (p i) := rfl

/-- Total degree is preserved componentwise by `vecRecessionPoly`. -/
theorem totalDegree_vecRecessionPoly {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ) (i : Fin s) :
    (vecRecessionPoly p i).totalDegree = (p i).totalDegree := by
  rw [vecRecessionPoly_apply, MvPolynomial.totalDegree_recessionPoly]

/-- Adding a lower-degree perturbation preserves `vecRecessionPoly`. -/
theorem vecRecessionPoly_add_of_totalDegree_lt {n s : ℕ}
    {p q : Fin s → MvPolynomial (Fin n) ℝ} (h : ∀ i, (q i).totalDegree < (p i).totalDegree) :
    vecRecessionPoly (p + q) = vecRecessionPoly p := by
  funext i
  simp only [vecRecessionPoly_apply, Pi.add_apply]
  exact MvPolynomial.recessionPoly_add_of_totalDegree_lt (h i)

/-- Asymptotic ray limit defining `p^∞`: `p_i(λ x) / λ^{deg p_i} → p^∞_i(x)` as `λ → +∞`. -/
theorem tendsto_evalVecPoly_div_pow_vecRecessionPoly {n s : ℕ}
    (p : Fin s → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    Tendsto (fun lam : ℝ ↦ evalVecPoly p (lam • x) i / lam ^ (p i).totalDegree)
      atTop (𝓝 (evalVecPoly (vecRecessionPoly p) x i)) := by
  simpa only [evalVecPoly_apply, vecRecessionPoly_apply, WithLp.ofLp_smul] using
    MvPolynomial.tendsto_eval_smul_div_pow_recessionPoly (p i) (WithLp.ofLp x)

/-- General filter asymptotic limit for `vecRecessionPoly`: if `t → +∞` and `(t k)⁻¹ • xSeq k → v`,
then `evalVecPoly p (xSeq k) i / t k ^ (p i).totalDegree → evalVecPoly (vecRecessionPoly p) v i`. -/
theorem tendsto_evalVecPoly_div_pow_vecRecessionPoly_of_tendsto {n s : ℕ} {α : Type*}
    {l : Filter α} (p : Fin s → MvPolynomial (Fin n) ℝ) {t : α → ℝ}
    {xSeq : α → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (ht : Tendsto t l atTop) (hx : Tendsto (fun k ↦ (t k)⁻¹ • xSeq k) l (𝓝 v)) (i : Fin s) :
    Tendsto (fun k ↦ evalVecPoly p (xSeq k) i / t k ^ (p i).totalDegree) l
      (𝓝 (evalVecPoly (vecRecessionPoly p) v i)) := by
  simpa only [evalVecPoly_apply, vecRecessionPoly_apply] using
    MvPolynomial.tendsto_eval_div_pow_recessionPoly (p i) ht (tendsto_euclidean_smul_ofLp hx)

/-- Positive-degree homogeneity of `evalVecPoly (vecRecessionPoly f)` under scalar dilation. -/
theorem evalVecPoly_vecRecessionPoly_smul {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin s) :
    evalVecPoly (vecRecessionPoly f) (t • x) i =
      t ^ (f i).totalDegree * evalVecPoly (vecRecessionPoly f) x i := by
  simpa only [evalVecPoly_apply, vecRecessionPoly_apply, WithLp.ofLp_smul] using
    MvPolynomial.eval_recessionPoly_smul (f i) (WithLp.ofLp x) t

/-- Under `1 ≤ (f i).totalDegree`, the `i`-th component of `f^∞` vanishes at the origin. -/
theorem evalVecPoly_vecRecessionPoly_zero {n s : ℕ} {f : Fin s → MvPolynomial (Fin n) ℝ}
    {i : Fin s} (hd : 1 ≤ (f i).totalDegree) :
    evalVecPoly (vecRecessionPoly f) 0 i = 0 := by
  simpa only [evalVecPoly_apply, vecRecessionPoly_apply, WithLp.ofLp_zero] using
    MvPolynomial.eval_recessionPoly_zero hd

/-- When `s = 1`, `vecRecessionPoly p 0` reduces to the scalar recession polynomial of `p 0`. -/
theorem vecRecessionPoly_fin_one {n : ℕ} (p : Fin 1 → MvPolynomial (Fin n) ℝ) :
    vecRecessionPoly p 0 = MvPolynomial.recessionPoly (p 0) := rfl

end VectorRecessionPoly

/-! ### Boundedness from below, regularity, and scalarization (§2, Defs. 2.2–2.3, Lem. 2.1) -/

section BoundedBelowRegularityScalarization

/-- A map `h : E → (Fin s → ℝ)` is bounded from below on `K` if there exists `r : Fin s → ℝ`
such that `r i ≤ h x i` for all `x ∈ K` and `i : Fin s`. -/
def IsVecBoundedBelowOn {E : Type*} {s : ℕ} (K : Set E) (h : E → (Fin s → ℝ)) : Prop :=
  ∃ r : Fin s → ℝ, ∀ x ∈ K, ∀ i : Fin s, r i ≤ h x i

/-- Definitional equality for `Papers.«arxiv-2101.03739».IsVecBoundedBelowOn`. -/
theorem isVecBoundedBelowOn_def {E : Type*} {s : ℕ} (K : Set E) (h : E → (Fin s → ℝ)) :
    IsVecBoundedBelowOn K h = (∃ r : Fin s → ℝ, ∀ x ∈ K, ∀ i : Fin s, r i ≤ h x i) := rfl

/-- Logical characterization of `IsVecBoundedBelowOn`. -/
@[simp, grind =]
theorem isVecBoundedBelowOn_iff {E : Type*} {s : ℕ} {K : Set E} {h : E → (Fin s → ℝ)} :
    IsVecBoundedBelowOn K h ↔ ∃ r : Fin s → ℝ, ∀ x ∈ K, ∀ i : Fin s, r i ≤ h x i :=
  Iff.rfl

/-- Orthant-translation characterization `h(x) ∈ r + ℝ^s_+` for all `x ∈ K`. -/
theorem isVecBoundedBelowOn_iff_mem_add_nonnegOrthant {E : Type*} {s : ℕ} {K : Set E}
    {h : E → (Fin s → ℝ)} :
    IsVecBoundedBelowOn K h ↔
      ∃ r : Fin s → ℝ, ∀ x ∈ K, h x ∈ r +ᵥ {y : Fin s → ℝ | ∀ i, 0 ≤ y i} := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun x hx ↦ Set.mem_vadd_set.mpr ⟨h x - r, fun i ↦ sub_nonneg.mpr (hr x hx i), ?_⟩⟩
    ext i
    simp [vadd_eq_add]
  · rintro ⟨r, hr⟩
    refine ⟨r, fun x hx i ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := Set.mem_vadd_set.mp (hr x hx)
    have hi := congrFun hyx i
    simp only [vadd_eq_add, Pi.add_apply] at hi
    linarith [hy i]

/-- A vector function is bounded from below on `K` if and only if each component `x ↦ h x i` is
bounded from below on `K`. -/
theorem isVecBoundedBelowOn_iff_forall_bddBelow {E : Type*} {s : ℕ} {K : Set E}
    {h : E → (Fin s → ℝ)} :
    IsVecBoundedBelowOn K h ↔ ∀ i : Fin s, BddBelow ((fun x ↦ h x i) '' K) := by
  constructor
  · rintro ⟨r, hr⟩ i
    refine ⟨r i, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hr x hx i
  · intro hb
    have hex : ∀ i : Fin s, ∃ r_i : ℝ, ∀ x ∈ K, r_i ≤ h x i := fun i ↦ by
      obtain ⟨r_i, hr_i⟩ := hb i
      exact ⟨r_i, fun x hx ↦ hr_i ⟨x, hx, rfl⟩⟩
    choose r hr using hex
    exact ⟨r, fun x hx i ↦ hr i x hx⟩

/-- `PVOP(K, f)` is weakly regular if `SOL^s(K_∞, f^∞)` is bounded. -/
noncomputable def IsWeaklyRegular {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : Prop :=
  Bornology.IsBounded (paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f))

/-- Definitional equality for `Papers.«arxiv-2101.03739».IsWeaklyRegular`. -/
theorem isWeaklyRegular_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) :
    IsWeaklyRegular K f =
      Bornology.IsBounded (paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) := rfl

/-- Characterization of `IsWeaklyRegular`. -/
@[simp, grind =]
theorem isWeaklyRegular_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsWeaklyRegular K f ↔
      Bornology.IsBounded (paretoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :=
  Iff.rfl

/-- `PVOP(K, f)` is strongly regular if `SOL^w(K_∞, f^∞)` is bounded. -/
noncomputable def IsStronglyRegular {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : Prop :=
  Bornology.IsBounded (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f))

/-- Definitional equality for `Papers.«arxiv-2101.03739».IsStronglyRegular`. -/
theorem isStronglyRegular_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) :
    IsStronglyRegular K f =
      Bornology.IsBounded (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) := rfl

/-- Characterization of `IsStronglyRegular`. -/
@[simp, grind =]
theorem isStronglyRegular_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsStronglyRegular K f ↔
      Bornology.IsBounded (weakParetoSolSet (asymptoticCone ℝ K) (vecRecessionPoly f)) :=
  Iff.rfl

/-- For `s ≥ 1` (`[NeZero s]`), strong regularity implies weak regularity. -/
theorem IsStronglyRegular.isWeaklyRegular {n s : ℕ} [NeZero s]
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    (h : IsStronglyRegular K f) : IsWeaklyRegular K f :=
  h.subset (paretoSolSet_subset_weakParetoSolSet _ _)

/-- When `s = 1`, strong regularity and weak regularity coincide. -/
theorem isStronglyRegular_iff_isWeaklyRegular_fin_one {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin 1 → MvPolynomial (Fin n) ℝ} :
    IsStronglyRegular K f ↔ IsWeaklyRegular K f := by
  rw [isStronglyRegular_iff, isWeaklyRegular_iff,
    weakParetoSolSet_fin_one_eq_polyScalarSolSet,
    paretoSolSet_fin_one_eq_polyScalarSolSet]

/-- Sublevel section `G_{x₀} = {x ∈ K : f_i(x) ≤ f_i(x₀) ∀ i}` associated with a base point `x₀`. -/
noncomputable def sublevelSection {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K | ∀ i : Fin s, evalVecPoly f x i ≤ evalVecPoly f x₀ i}

/-- Definitional equality for `Papers.«arxiv-2101.03739».sublevelSection`. -/
theorem sublevelSection_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sublevelSection K f x₀ =
      {x ∈ K | ∀ i : Fin s, evalVecPoly f x i ≤ evalVecPoly f x₀ i} := rfl

/-- Membership characterization for `sublevelSection`. -/
@[simp, grind =]
theorem mem_sublevelSection_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sublevelSection K f x₀ ↔
      x ∈ K ∧ ∀ i : Fin s, evalVecPoly f x i ≤ evalVecPoly f x₀ i :=
  Iff.rfl

/-- Any point `x₀ ∈ K` belongs to its own sublevel section `G_{x₀}`. -/
theorem self_mem_sublevelSection {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (f : Fin s → MvPolynomial (Fin n) ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K) :
    x₀ ∈ sublevelSection K f x₀ :=
  ⟨hx₀, fun _ ↦ le_rfl⟩

/-- The sublevel section `G_{x₀}` is contained in `K`. -/
theorem sublevelSection_subset {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    sublevelSection K f x₀ ⊆ K :=
  fun _ hx ↦ hx.1

/-- If `K` is closed, then the sublevel section `G_{x₀}` is closed. -/
theorem isClosed_sublevelSection {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (f : Fin s → MvPolynomial (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (sublevelSection K f x₀) := by
  have heq : sublevelSection K f x₀ =
      K ∩ ⋂ i : Fin s, {x | evalVecPoly f x i ≤ evalVecPoly f x₀ i} := by
    ext x
    simp only [mem_sublevelSection_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine hK.inter (isClosed_iInter fun i ↦ ?_)
  exact isClosed_le ((continuous_apply i).comp (continuous_evalVecPoly f)) continuous_const

/-- Scalarization sufficiency on the sublevel section `G_{x₀}`: for strictly positive weights
`λ_j > 0`, every minimizer of `x ↦ ∑ j, λ_j f_j(x)` over `G_{x₀}` is Pareto efficient on `K`.
Feasibility `x₀ ∈ K` is only required to ensure `G_{x₀}` is nonempty via
`self_mem_sublevelSection`. -/
theorem mem_paretoSolSet_of_mem_scalarSolSet_sublevelSection {n s : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {f : Fin s → MvPolynomial (Fin n) ℝ}
    {lam : Fin s → ℝ} (hlam : ∀ j, 0 < lam j) {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ scalarSolSet (sublevelSection K f x₀)
      (fun x ↦ ∑ j : Fin s, lam j * evalVecPoly f x j)) :
    xStar ∈ paretoSolSet K f := by
  obtain ⟨⟨hxStarK, hxStar_le⟩, hmin⟩ := mem_scalarSolSet_iff.mp hxStar
  have hpareto_sec : Multiobjective.IsEfficient (sublevelSection K f x₀) (evalVecPoly f) xStar :=
    Multiobjective.isEfficient_of_isMinOn_weightedObj ⟨hxStarK, hxStar_le⟩ hlam
      fun x hx ↦ by simpa only [Multiobjective.weightedObj_apply] using hmin hx
  refine mem_paretoSolSet_iff.mpr ⟨hxStarK, fun x hxK ⟨hle, i₀, hlt⟩ ↦ ?_⟩
  have hx_sec : x ∈ sublevelSection K f x₀ :=
    ⟨hxK, fun i ↦ (hle i).trans (hxStar_le i)⟩
  have hlt_pi : evalVecPoly f x < evalVecPoly f xStar := Pi.lt_def.mpr ⟨hle, i₀, hlt⟩
  exact (Multiobjective.isEfficient_iff.mp hpareto_sec).2 x hx_sec hlt_pi

end BoundedBelowRegularityScalarization

/-! ### Weak vector complementarity and type `R₀` (§3.2) -/

section WeakVectorComplementarity

/-- Weak dual cone `C^{w+}_{ℝ^s_+}` of `C ⊆ ℝ^n`, consisting of bounded linear operators
`L : ℝ^n →L[ℝ] ℝ^s` satisfying `L x ∉ -int ℝ^s_+` for all `x ∈ C`. -/
def weakDualCone {n s : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin s → ℝ)) :=
  {L | ∀ x ∈ C, ¬ ∀ i : Fin s, L x i < 0}

/-- Definitional equality for `Papers.«arxiv-2101.03739».weakDualCone`. -/
theorem weakDualCone_def {n s : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    weakDualCone C = {L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin s → ℝ) |
      ∀ x ∈ C, ¬ ∀ i : Fin s, L x i < 0} := rfl

/-- Membership characterization for `weakDualCone`. -/
@[simp, grind =]
theorem mem_weakDualCone_iff {n s : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin s → ℝ)} :
    L ∈ weakDualCone C ↔ ∀ x ∈ C, ¬ ∀ i : Fin s, L x i < 0 := Iff.rfl

/-- Derivative/gradient operator `∇p(x) ∈ L(ℝ^n, ℝ^s)` of a vector polynomial `p` at `x`. -/
noncomputable def gradVecPoly {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin s → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) (p i)) x

/-- Definitional equality for `Papers.«arxiv-2101.03739».gradVecPoly`. -/
theorem gradVecPoly_def {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradVecPoly p x = ContinuousLinearMap.pi fun i ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp y) (p i)) x :=
  rfl

/-- Coordinatewise pairing formula for `gradVecPoly`. -/
@[simp, grind =]
theorem gradVecPoly_apply {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    (gradVecPoly p x) y i =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp z) (p i)) x y :=
  rfl

/-- `gradVecPoly p x` coincides with the total Fréchet derivative `fderiv ℝ (evalVecPoly p) x`. -/
theorem gradVecPoly_eq_fderiv {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradVecPoly p x = fderiv ℝ (evalVecPoly p) x := by
  have hderiv : HasFDerivAt (evalVecPoly p) (gradVecPoly p x) x :=
    hasFDerivAt_pi.mpr fun i ↦ (MvPolynomial.differentiable_eval_euclidean (p i) x).hasFDerivAt
  exact hderiv.fderiv.symm

/-- Inner-product gradient formula `(gradVecPoly p x) y i = ⟪∇ p_i(x), y⟫`. -/
theorem gradVecPoly_apply_eq_inner_gradient {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    (gradVecPoly p x) y i =
      inner ℝ (gradient (fun z : EuclideanSpace ℝ (Fin n) ↦
        MvPolynomial.eval (WithLp.ofLp z) (p i)) x) y := by
  rw [gradVecPoly_apply, inner_gradient_left]

/-- Euler homogeneity identity for `gradVecPoly (vecRecessionPoly p)`:
`(gradVecPoly p^∞ x) x i = deg(p_i) * p^∞_i(x)`. -/
theorem gradVecPoly_vecRecessionPoly_self {n s : ℕ} (p : Fin s → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin s) :
    (gradVecPoly (vecRecessionPoly p) x) x i =
      ((p i).totalDegree : ℝ) * evalVecPoly (vecRecessionPoly p) x i := by
  rw [gradVecPoly_apply, vecRecessionPoly_apply, MvPolynomial.fderiv_eval_recessionPoly_self,
    evalVecPoly_apply, vecRecessionPoly_apply]

/-- Solution set `SOL_{WVCP}(C, ∇p)` of the weak vector complementarity problem `WVCP(C, ∇p)`. -/
noncomputable def wvcpSolSet {n s : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : Fin s → MvPolynomial (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ C | gradVecPoly p x ∈ weakDualCone C ∧ ¬ ∀ i : Fin s, 0 < (gradVecPoly p x) x i}

/-- Definitional equality for `Papers.«arxiv-2101.03739».wvcpSolSet`. -/
theorem wvcpSolSet_def {n s : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : Fin s → MvPolynomial (Fin n) ℝ) :
    wvcpSolSet C p =
      {x ∈ C | gradVecPoly p x ∈ weakDualCone C ∧ ¬ ∀ i : Fin s, 0 < (gradVecPoly p x) x i} :=
  rfl

/-- Membership characterization for `wvcpSolSet`. -/
@[simp, grind =]
theorem mem_wvcpSolSet_iff {n s : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {p : Fin s → MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ wvcpSolSet C p ↔
      x ∈ C ∧ gradVecPoly p x ∈ weakDualCone C ∧ ¬ ∀ i : Fin s, 0 < (gradVecPoly p x) x i :=
  Iff.rfl

/-- Every solution of `WVCP(C, ∇p)` belongs to `C`. -/
theorem wvcpSolSet_subset {n s : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (p : Fin s → MvPolynomial (Fin n) ℝ) : wvcpSolSet C p ⊆ C :=
  fun _ hx ↦ hx.1

/-- `WVCP(K_∞, ∇f^∞)` is of type `R₀` if `SOL_{WVCP}(K_∞, ∇f^∞) = {0}`. -/
noncomputable def IsWVCPTypeR0 {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) : Prop :=
  wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}

/-- Definitional equality for `Papers.«arxiv-2101.03739».IsWVCPTypeR0`. -/
theorem isWVCPTypeR0_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin s → MvPolynomial (Fin n) ℝ) :
    IsWVCPTypeR0 K f = (wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0}) := rfl

/-- Characterization of `IsWVCPTypeR0`. -/
@[simp, grind =]
theorem isWVCPTypeR0_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : Fin s → MvPolynomial (Fin n) ℝ} :
    IsWVCPTypeR0 K f ↔ wvcpSolSet (asymptoticCone ℝ K) (vecRecessionPoly f) = {0} :=
  Iff.rfl

end WeakVectorComplementarity

/-! ### Bounded-degree vector polynomial space and regularity families (§4) -/

section BoundedDegreeVectorSpace

/-- Finite-dimensional Euclidean space `P_d = P_{d_1} × ⋯ × P_{d_s}` of vector polynomials
whose `i`-th component has total degree at most `d i`, equipped with the `ℓ₂` coefficient norm. -/
abbrev VecPolySpace (n : ℕ) {s : ℕ} (d : Fin s → ℕ) : Type :=
  PiLp 2 (fun i : Fin s ↦ MvPolynomial.BoundedDegreePoly (Fin n) (d i))

/-- Forgetful projection mapping `p : VecPolySpace n d` to `Fin s → MvPolynomial (Fin n) ℝ`. -/
noncomputable def toVecPoly {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) :
    Fin s → MvPolynomial (Fin n) ℝ :=
  fun i ↦ (WithLp.ofLp p i).toPoly

/-- Definitional equality for `Papers.«arxiv-2101.03739».toVecPoly`. -/
theorem toVecPoly_def {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) :
    toVecPoly p = fun i ↦ (WithLp.ofLp p i).toPoly := rfl

/-- Coordinate projection lemma for `toVecPoly`. -/
@[simp, grind =]
theorem toVecPoly_apply {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) (i : Fin s) :
    toVecPoly p i = (WithLp.ofLp p i).toPoly := rfl

/-- Componentwise degree bound on `toVecPoly p`. -/
theorem totalDegree_toVecPoly_le {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) (i : Fin s) :
    (toVecPoly p i).totalDegree ≤ d i :=
  (WithLp.ofLp p i).totalDegree_le

/-- `toVecPoly` is injective. -/
theorem toVecPoly_injective {n s : ℕ} {d : Fin s → ℕ} :
    Function.Injective (toVecPoly : VecPolySpace n d → Fin s → MvPolynomial (Fin n) ℝ) :=
  fun _ _ hpq ↦ PiLp.ext fun i ↦ MvPolynomial.BoundedDegreePoly.toPoly_injective (congrFun hpq i)

/-- `toVecPoly` vanishes on `0`. -/
@[simp, grind =]
theorem toVecPoly_zero {n s : ℕ} {d : Fin s → ℕ} :
    toVecPoly (0 : VecPolySpace n d) = 0 := by
  funext i
  simp only [toVecPoly_apply, PiLp.zero_apply, MvPolynomial.BoundedDegreePoly.toPoly_zero,
    Pi.zero_apply]

/-- `toVecPoly` preserves addition. -/
@[simp, grind =]
theorem toVecPoly_add {n s : ℕ} {d : Fin s → ℕ} (p q : VecPolySpace n d) :
    toVecPoly (p + q) = toVecPoly p + toVecPoly q := by
  funext i
  simp only [toVecPoly_apply, PiLp.add_apply, MvPolynomial.BoundedDegreePoly.toPoly_add,
    Pi.add_apply]

/-- `toVecPoly` preserves negation. -/
@[simp, grind =]
theorem toVecPoly_neg {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) :
    toVecPoly (-p) = -toVecPoly p := by
  funext i
  simp only [toVecPoly_apply, PiLp.neg_apply, MvPolynomial.BoundedDegreePoly.toPoly_neg,
    Pi.neg_apply]

/-- `toVecPoly` preserves subtraction. -/
@[simp, grind =]
theorem toVecPoly_sub {n s : ℕ} {d : Fin s → ℕ} (p q : VecPolySpace n d) :
    toVecPoly (p - q) = toVecPoly p - toVecPoly q := by
  funext i
  simp only [toVecPoly_apply, PiLp.sub_apply, MvPolynomial.BoundedDegreePoly.toPoly_sub,
    Pi.sub_apply]

/-- `toVecPoly` preserves real scalar multiplication. -/
@[simp, grind =]
theorem toVecPoly_smul {n s : ℕ} {d : Fin s → ℕ} (c : ℝ) (p : VecPolySpace n d) :
    toVecPoly (c • p) = c • toVecPoly p := by
  funext i
  simp only [toVecPoly_apply, PiLp.smul_apply, MvPolynomial.BoundedDegreePoly.toPoly_smul,
    Pi.smul_apply]

/-- Smart constructor embedding `f : Fin s → MvPolynomial (Fin n) ℝ` with
`∀ i, (f i).totalDegree ≤ d i` into `VecPolySpace n d`. -/
noncomputable def ofVecPoly {n s : ℕ} {d : Fin s → ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) : VecPolySpace n d :=
  WithLp.toLp 2 fun i ↦ MvPolynomial.BoundedDegreePoly.ofPoly (f i) (hf i)

/-- Definitional equality for `Papers.«arxiv-2101.03739».ofVecPoly`. -/
theorem ofVecPoly_def {n s : ℕ} {d : Fin s → ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) :
    ofVecPoly f hf =
      WithLp.toLp 2 fun i ↦ MvPolynomial.BoundedDegreePoly.ofPoly (f i) (hf i) :=
  rfl

/-- Applying `toVecPoly` after `ofVecPoly` recovers the original vector polynomial. -/
@[simp, grind =]
theorem toVecPoly_ofVecPoly {n s : ℕ} {d : Fin s → ℕ} (f : Fin s → MvPolynomial (Fin n) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) : toVecPoly (ofVecPoly f hf) = f := by
  funext i
  simp only [toVecPoly_apply, ofVecPoly_def, MvPolynomial.BoundedDegreePoly.toPoly_ofPoly]

/-- Round-trip identity for `ofVecPoly` and `toVecPoly`. -/
theorem ofVecPoly_toVecPoly {n s : ℕ} {d : Fin s → ℕ} (p : VecPolySpace n d) :
    ofVecPoly (toVecPoly p) (totalDegree_toVecPoly_le p) = p := rfl

/-- Family `GR^d_s` of strongly regular vector polynomials in `P_d` attaining degree `d i` in
every component `i`. -/
noncomputable def stronglyRegularFamily {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin s → ℕ) : Set (VecPolySpace n d) :=
  {p | (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsStronglyRegular K (toVecPoly p)}

/-- Definitional equality for `Papers.«arxiv-2101.03739».stronglyRegularFamily`. -/
theorem stronglyRegularFamily_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin s → ℕ) :
    stronglyRegularFamily K d =
      {p | (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsStronglyRegular K (toVecPoly p)} :=
  rfl

/-- Membership characterization for `stronglyRegularFamily`. -/
@[simp, grind =]
theorem mem_stronglyRegularFamily_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin s → ℕ} {p : VecPolySpace n d} :
    p ∈ stronglyRegularFamily K d ↔
      (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsStronglyRegular K (toVecPoly p) :=
  Iff.rfl

/-- Family `GR^d_w` of weakly regular vector polynomials in `P_d` attaining degree `d i` in
every component `i`. -/
noncomputable def weaklyRegularFamily {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin s → ℕ) : Set (VecPolySpace n d) :=
  {p | (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsWeaklyRegular K (toVecPoly p)}

/-- Definitional equality for `Papers.«arxiv-2101.03739».weaklyRegularFamily`. -/
theorem weaklyRegularFamily_def {n s : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin s → ℕ) :
    weaklyRegularFamily K d =
      {p | (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsWeaklyRegular K (toVecPoly p)} :=
  rfl

/-- Membership characterization for `weaklyRegularFamily`. -/
@[simp, grind =]
theorem mem_weaklyRegularFamily_iff {n s : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin s → ℕ} {p : VecPolySpace n d} :
    p ∈ weaklyRegularFamily K d ↔
      (∀ i, (toVecPoly p i).totalDegree = d i) ∧ IsWeaklyRegular K (toVecPoly p) :=
  Iff.rfl

/-- For `s ≥ 1` (`[NeZero s]`), `GR^d_s ⊆ GR^d_w`. -/
theorem stronglyRegularFamily_subset_weaklyRegularFamily {n s : ℕ} [NeZero s]
    (K : Set (EuclideanSpace ℝ (Fin n))) (d : Fin s → ℕ) :
    stronglyRegularFamily K d ⊆ weaklyRegularFamily K d :=
  fun _ hp ↦ ⟨hp.1, hp.2.isWeaklyRegular⟩

private lemma tendsto_ofLp_apply_of_tendsto {n s : ℕ} {d : Fin s → ℕ} {α : Type*}
    {l : Filter α} {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq l (𝓝 p)) (i : Fin s) :
    Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) := by
  rw [Metric.tendsto_nhds] at hp ⊢
  intro ε hε
  filter_upwards [hp ε hε] with k hk
  exact (PiLp.dist_apply_le (pSeq k) p i).trans_lt hk

/-- If `pSeq → p` in `VecPolySpace n d` and `xSeq → x` in `EuclideanSpace ℝ (Fin n)`, then
`evalVecPoly (toVecPoly (pSeq k)) (xSeq k) → evalVecPoly (toVecPoly p) x`. -/
theorem tendsto_evalVecPoly_toVecPoly {n s : ℕ} {d : Fin s → ℕ} {α : Type*} {l : Filter α}
    {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d} (hp : Tendsto pSeq l (𝓝 p))
    {xSeq : α → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : Tendsto xSeq l (𝓝 x)) :
    Tendsto (fun k ↦ evalVecPoly (toVecPoly (pSeq k)) (xSeq k)) l
      (𝓝 (evalVecPoly (toVecPoly p) x)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [evalVecPoly_apply]
  have hpi : Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) :=
    tendsto_ofLp_apply_of_tendsto hp i
  exact MvPolynomial.tendsto_eval_seq (fun k ↦ totalDegree_toVecPoly_le (pSeq k) i)
    (MvPolynomial.BoundedDegreePoly.tendsto_iff_coeff.mp hpi) (tendsto_euclidean_ofLp hx)

/-- If `pSeq → p` in `VecPolySpace n d` and every component of `p` attains the full degree `d i`,
then eventually every component of `pSeq k` also attains degree `d i`. -/
theorem eventually_totalDegree_eq_of_tendsto {n s : ℕ} {d : Fin s → ℕ} {α : Type*}
    {l : Filter α} {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq l (𝓝 p)) (hpdeg : ∀ i, (toVecPoly p i).totalDegree = d i) :
    ∀ᶠ k in l, ∀ i, (toVecPoly (pSeq k) i).totalDegree = d i := by
  rw [eventually_all]
  intro i
  have hpi : Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) :=
    tendsto_ofLp_apply_of_tendsto hp i
  have hmem : {q : MvPolynomial.BoundedDegreePoly (Fin n) (d i) | q.toPoly.totalDegree = d i} ∈
      𝓝 (WithLp.ofLp p i) :=
    MvPolynomial.BoundedDegreePoly.isOpen_totalDegree_eq.mem_nhds (hpdeg i)
  exact hpi.eventually hmem

private lemma vecRecessionPoly_toVecPoly_eq_homogeneousComponent {n s : ℕ} {d : Fin s → ℕ}
    (p : VecPolySpace n d) {i : Fin s} (hpdeg : (toVecPoly p i).totalDegree = d i) :
    vecRecessionPoly (toVecPoly p) i = MvPolynomial.homogeneousComponent (d i) (toVecPoly p i) := by
  rw [vecRecessionPoly_apply]
  exact MvPolynomial.BoundedDegreePoly.recessionPoly_eq_homogeneousComponent
    (WithLp.ofLp p i) hpdeg

/-- If `pSeq → p` in `VecPolySpace n d` and every component of `p` attains the full degree `d i`,
then `vecRecessionPoly (toVecPoly (pSeq k)) i` converges coefficientwise to
`vecRecessionPoly (toVecPoly p) i` for each component `i`. -/
theorem tendsto_coeff_vecRecessionPoly_of_tendsto {n s : ℕ} {d : Fin s → ℕ} {α : Type*}
    {l : Filter α} {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq l (𝓝 p)) (hpdeg : ∀ i, (toVecPoly p i).totalDegree = d i)
    (i : Fin s) (m : Fin n →₀ ℕ) :
    Tendsto (fun k ↦ (vecRecessionPoly (toVecPoly (pSeq k)) i).coeff m) l
      (𝓝 ((vecRecessionPoly (toVecPoly p) i).coeff m)) := by
  have hev : ∀ᶠ k in l, ∀ j, (toVecPoly (pSeq k) j).totalDegree = d j :=
    eventually_totalDegree_eq_of_tendsto hp hpdeg
  have hpi : Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) :=
    tendsto_ofLp_apply_of_tendsto hp i
  have hcoeff : Tendsto (fun k ↦ (toVecPoly (pSeq k) i).coeff m) l
      (𝓝 ((toVecPoly p i).coeff m)) :=
    (MvPolynomial.BoundedDegreePoly.tendsto_iff_coeff.mp hpi) m
  rw [vecRecessionPoly_toVecPoly_eq_homogeneousComponent p (hpdeg i),
    MvPolynomial.coeff_homogeneousComponent]
  have hlim : Tendsto (fun k ↦
      if m.degree = d i then (toVecPoly (pSeq k) i).coeff m else 0) l
      (𝓝 (if m.degree = d i then (toVecPoly p i).coeff m else 0)) := by
    split_ifs with hmd
    · exact hcoeff
    · exact tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hev] with k hk
  rw [vecRecessionPoly_toVecPoly_eq_homogeneousComponent (pSeq k) (hk i),
    MvPolynomial.coeff_homogeneousComponent]

/-- Joint asymptotic limit in `VecPolySpace n d`: if `pSeq → p`, every component of `p` attains
degree `d i`, `t → +∞`, and `(t k)⁻¹ • xSeq k → v`, then
`evalVecPoly (toVecPoly (pSeq k)) (xSeq k) i / t k ^ d i → evalVecPoly p^∞ v i`. -/
theorem tendsto_evalVecPoly_toVecPoly_div_pow_of_tendsto {n s : ℕ} {d : Fin s → ℕ} {α : Type*}
    {l : Filter α} {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq l (𝓝 p)) (hpdeg : ∀ i, (toVecPoly p i).totalDegree = d i)
    {t : α → ℝ} {xSeq : α → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (ht : Tendsto t l atTop) (hx : Tendsto (fun k ↦ (t k)⁻¹ • xSeq k) l (𝓝 v)) (i : Fin s) :
    Tendsto (fun k ↦ evalVecPoly (toVecPoly (pSeq k)) (xSeq k) i / t k ^ d i) l
      (𝓝 (evalVecPoly (vecRecessionPoly (toVecPoly p)) v i)) := by
  have hpi : Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) :=
    tendsto_ofLp_apply_of_tendsto hp i
  have hcoeff : ∀ m : Fin n →₀ ℕ,
      Tendsto (fun k ↦ (toVecPoly (pSeq k) i).coeff m) l (𝓝 ((toVecPoly p i).coeff m)) :=
    MvPolynomial.BoundedDegreePoly.tendsto_iff_coeff.mp hpi
  have hlim := MvPolynomial.tendsto_eval_div_pow_homogeneousComponent
    (fun k ↦ totalDegree_toVecPoly_le (pSeq k) i) hcoeff ht (tendsto_euclidean_smul_ofLp hx)
  simpa only [evalVecPoly_apply, vecRecessionPoly_toVecPoly_eq_homogeneousComponent p (hpdeg i)]
    using hlim

/-- Joint asymptotic limit of recession polynomials in `VecPolySpace n d`: if `pSeq → p`, every
component of `p` attains degree `d i`, `t → +∞`, and `(t k)⁻¹ • xSeq k → v`, then
`evalVecPoly (vecRecessionPoly (toVecPoly (pSeq k))) (xSeq k) i / t k ^ d i → evalVecPoly p^∞ v i`.
-/
theorem tendsto_evalVecPoly_vecRecessionPoly_div_pow_of_tendsto {n s : ℕ} {d : Fin s → ℕ}
    {α : Type*} {l : Filter α} {pSeq : α → VecPolySpace n d} {p : VecPolySpace n d}
    (hp : Tendsto pSeq l (𝓝 p)) (hpdeg : ∀ i, (toVecPoly p i).totalDegree = d i)
    {t : α → ℝ} {xSeq : α → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (ht : Tendsto t l atTop) (hx : Tendsto (fun k ↦ (t k)⁻¹ • xSeq k) l (𝓝 v)) (i : Fin s) :
    Tendsto
      (fun k ↦ evalVecPoly (vecRecessionPoly (toVecPoly (pSeq k))) (xSeq k) i / t k ^ d i) l
      (𝓝 (evalVecPoly (vecRecessionPoly (toVecPoly p)) v i)) := by
  have hev : ∀ᶠ k in l, ∀ j, (toVecPoly (pSeq k) j).totalDegree = d j :=
    eventually_totalDegree_eq_of_tendsto hp hpdeg
  have hpi : Tendsto (fun k ↦ WithLp.ofLp (pSeq k) i) l (𝓝 (WithLp.ofLp p i)) :=
    tendsto_ofLp_apply_of_tendsto hp i
  have hcoeff : ∀ m : Fin n →₀ ℕ,
      Tendsto (fun k ↦ (toVecPoly (pSeq k) i).coeff m) l (𝓝 ((toVecPoly p i).coeff m)) :=
    MvPolynomial.BoundedDegreePoly.tendsto_iff_coeff.mp hpi
  have hlim := MvPolynomial.tendsto_eval_homogeneousComponent_div_pow (d i) hcoeff ht
    (tendsto_euclidean_smul_ofLp hx)
  rw [← vecRecessionPoly_toVecPoly_eq_homogeneousComponent p (hpdeg i)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with k hk
  simp only [evalVecPoly_apply,
    vecRecessionPoly_toVecPoly_eq_homogeneousComponent (pSeq k) (hk i)]

end BoundedDegreeVectorSpace

end Papers.arxiv_2101_03739
