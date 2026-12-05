module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridha Moussa, James Tipton, "A Unified
   Approach to Computing the Zeros of Classical Orthogonal Polynomials", arXiv:2109.09184 (v1),
   https://arxiv.org/abs/2109.09184. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Papers.arxiv_2109_09184.Concavity
public import Papers.arxiv_2109_09184.Method

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Section 3 (Jacobi Polynomials) & Section 4 Newton Jacobian

Formalizes the Jacobi polynomial section (lines 71–113 of `body.tex`)
together with the Jacobi Newton-system Jacobian from Section 4 (`body.tex:213`) for all `α, β > -1`
and every degree `n : ℕ`:

1. **Ordered interval domain** (`jacobiDomain`): openness, convexity, nonemptiness, closure
   characterization `{x | Monotone x ∧ ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1}`, and compactness of the
   closure.
2. **Jacobi objectives and equilibrium system**: `jacobiEnergyObj`, `jacobiLogObj`,
   `jacobiElectrostaticEnergy`, and `jacobiEquilibriumSystem`, matching Equation `(4)` and
   `body.tex:87, 97, 99`.
3. **Sturm–Liouville equilibrium equations**: equivalence between the Proposition 1 polynomial
   equilibrium equation and Equation `(4)` (`jacobi_equilibrium_iff`), proving that the ordered
   Jacobi zeros `Polynomial.jacobiZero α β n` (and any `n` distinct roots of `jacobiPoly ℝ α β n`)
   lie in `jacobiDomain n` and solve `jacobiEquilibriumSystem α β n x = 0`.
4. **Regularity and boundary maximum**: `C²` smoothness on `jacobiDomain n`, positivity and
   `exp`/`log` bridge, continuity on `closure (jacobiDomain n)`, vanishing on
   `frontier (jacobiDomain n)`, and existence of an interior global maximizer of `jacobiEnergyObj`.
5. **Critical points and uniqueness**: equivalence between critical points of `jacobiEnergyObj` /
   `jacobiLogObj` in `jacobiDomain n` and solutions of Equation `(4)` (`Lemma 1`), strict
   concavity of `jacobiLogObj` and strict convexity of `jacobiElectrostaticEnergy` (`Lemma 2`),
   and the full characterization `jacobiZero_unique_critical_and_maximizer`.
6. **Newton Jacobian invertibility**: exact Jacobian matrix `-separatedHessian x d` (`d > 0`) of
   `jacobiEquilibriumSystem α β n` at any `x ∈ jacobiDomain n` (`body.tex:213`), proving `IsUnit`,
   nonzero determinant, and bijectivity of `mulVec`.

## Source correspondence

* `body.tex`, Section `Jacobi Polynomials` (lines 71–113) and
  Section 4 (`Examples`, line 213):
  - Eq. `(4)` (lines 80–84): `jacobiEquilibriumSystem`, `jacobi_equilibrium_iff`,
    `jacobiPoly_roots_satisfy_equilibrium`, `jacobiZero_satisfies_equilibrium`.
  - Objective `f` and domain `D_n` (lines 86–88): `jacobiDomain`, `jacobiEnergyObj`,
    `jacobiEnergyObj_pos_of_mem`, `continuousOn_jacobiEnergyObj_closure`,
    `jacobiEnergyObj_eq_zero_on_frontier`, `exists_isMaxOn_jacobiEnergyObj`.
  - `Lemma 1` (lines 90–101): `jacobiLogObj`, `fderiv_jacobiLogObj`, `fderiv_jacobiEnergyObj`,
    `fderiv_jacobiLogObj_eq_zero_iff`, `fderiv_jacobiEnergyObj_eq_zero_iff`.
  - `Lemma 2` (lines 103–113): `jacobiSlicePotential`, `strictConcaveOn_jacobiLogObj`,
    `strictConvexOn_jacobiElectrostaticEnergy`, `fderiv_fderiv_jacobiElectrostaticEnergy_apply`,
    `fderiv_fderiv_jacobiLogObj_apply`, `jacobiLogObj_critical_unique`,
    `jacobiZero_unique_critical_and_maximizer`.
  - Newton Jacobian (line 213): `hasFDerivAt_jacobiEquilibriumSystem`,
    `fderiv_jacobiEquilibriumSystem`, `jacobiEquilibriumSystem_jacobian_invertible`.

## Formalization Notes

* In `body.tex:80`, the source writes "the $n$ distinct zeros of $P_n^{(\beta,\alpha)}(x)$" with
  the parameters `α` and `β` transposed; the differential equation at `body.tex:77` and Eq. `(4)`
  at `body.tex:82–83` correspond to `P_n^{(\alpha,\beta)}(x)`, formalized here as
  `Polynomial.jacobiPoly ℝ α β n`.
* In `body.tex:92`, the source refers to `(1)` by typographical slip instead of `(4)`.
* The off-diagonal Hessian sign and summation errata in `body.tex:108–112` are corrected via
  `separatedHessian` from `Concavity.lean`.
-/

public section

open Filter Finset Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2109_09184

section Domain

/-- The open ordered simplex domain `{-1 < x₀ < ⋯ < x_{n-1} < 1}` in `Fin n → ℝ`. -/
def jacobiDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ k : Fin n, x k ∈ Set.Ioo (-1 : ℝ) 1}

/-- Definitional expansion of `jacobiDomain`. -/
theorem jacobiDomain_def (n : ℕ) :
    jacobiDomain n = {x | StrictMono x ∧ ∀ k : Fin n, x k ∈ Set.Ioo (-1 : ℝ) 1} :=
  (rfl)

/-- Membership characterization for `jacobiDomain`. -/
@[simp, grind =]
theorem mem_jacobiDomain {n : ℕ} {x : Fin n → ℝ} :
    x ∈ jacobiDomain n ↔ StrictMono x ∧ ∀ k : Fin n, x k ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [jacobiDomain_def, mem_ofPred]

/-- Every configuration in `jacobiDomain n` lies in `strictMonoSet n`. -/
theorem jacobiDomain_subset_strictMonoSet (n : ℕ) : jacobiDomain n ⊆ strictMonoSet n :=
  fun _ hx ↦ mem_strictMonoSet.mpr (mem_jacobiDomain.mp hx).1

/-- `jacobiDomain n` is open in `Fin n → ℝ`. -/
theorem isOpen_jacobiDomain (n : ℕ) : IsOpen (jacobiDomain n) := by
  have heq : jacobiDomain n =
      strictMonoSet n ∩ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) := by
    ext x
    simp [mem_jacobiDomain, Set.mem_pi]
  rw [heq]
  exact (isOpen_strictMonoSet n).inter (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)

/-- `jacobiDomain n` is convex in `Fin n → ℝ`. -/
theorem convex_jacobiDomain (n : ℕ) : Convex ℝ (jacobiDomain n) := by
  have heq : jacobiDomain n =
      strictMonoSet n ∩ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) := by
    ext x
    simp [mem_jacobiDomain, Set.mem_pi]
  rw [heq]
  exact (convex_strictMonoSet n).inter (convex_pi fun _ _ ↦ convex_Ioo (-1 : ℝ) 1)

/-- `jacobiDomain n` is nonempty for every `n : ℕ`, witnessed by equispaced points in `(-1, 1)`. -/
theorem nonempty_jacobiDomain (n : ℕ) : (jacobiDomain n).Nonempty := by
  refine ⟨fun k ↦ -1 + 2 * ((k : ℝ) + 1) / ((n : ℝ) + 1), mem_jacobiDomain.mpr ⟨?_, fun k ↦ ?_⟩⟩
  · intro i j hij
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hnum : 2 * ((i : ℝ) + 1) < 2 * ((j : ℝ) + 1) := by linarith
    have hdiv : 2 * ((i : ℝ) + 1) / ((n : ℝ) + 1) < 2 * ((j : ℝ) + 1) / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right hnum hden
    linarith
  · have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk0 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have hklt : (k : ℝ) + 1 < (n : ℝ) + 1 := by
      have : k.val < n := k.isLt
      exact_mod_cast Nat.succ_lt_succ this
    have hpos : 0 < 2 * ((k : ℝ) + 1) / ((n : ℝ) + 1) := div_pos hk0 hden
    have hlt2 : 2 * ((k : ℝ) + 1) / ((n : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact ⟨by linarith, by linarith⟩

/-- Closure characterization:
`closure (jacobiDomain n) = {x | Monotone x ∧ ∀ k : Fin n, x k ∈ Set.Icc (-1 : ℝ) 1}`. -/
theorem closure_jacobiDomain (n : ℕ) :
    closure (jacobiDomain n) = {x | Monotone x ∧ ∀ k : Fin n, x k ∈ Set.Icc (-1 : ℝ) 1} := by
  refine subset_antisymm ?_ ?_
  · have hclosed :
        IsClosed {x : Fin n → ℝ | Monotone x ∧ ∀ k : Fin n, x k ∈ Set.Icc (-1 : ℝ) 1} := by
      have heq : {x : Fin n → ℝ | Monotone x ∧ ∀ k : Fin n, x k ∈ Set.Icc (-1 : ℝ) 1} =
          {x : Fin n → ℝ | Monotone x} ∩ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
        ext x
        exact ⟨fun h ↦ ⟨h.1, fun k _ ↦ h.2 k⟩, fun h ↦ ⟨h.1, fun k ↦ h.2 k (Set.mem_univ k)⟩⟩
      rw [heq, ← closure_strictMonoSet n]
      exact isClosed_closure.inter (isClosed_set_pi fun _ _ ↦ isClosed_Icc)
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    rw [mem_jacobiDomain] at hx
    exact ⟨hx.1.monotone, fun k ↦ Set.Ioo_subset_Icc_self (hx.2 k)⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := nonempty_jacobiDomain n
    rw [mem_jacobiDomain] at hx₀
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδlt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h1δpos : 0 < 1 - δ := sub_pos.mpr hδlt
    let y : Fin n → ℝ := (1 - δ) • x + δ • x₀
    have hy : y ∈ jacobiDomain n := by
      rw [mem_jacobiDomain]
      refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hxi : x i ≤ x j := hx.1 hij.le
        have hx0i : x₀ i < x₀ j := hx₀.1 hij
        nlinarith
      · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hxk := hx.2 k
        have hx0k := hx₀.2 k
        exact ⟨by nlinarith [hxk.1, hx0k.1], by nlinarith [hxk.2, hx0k.2]⟩
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    have hsub : x - y = δ • (x - x₀) := by
      ext k
      simp only [y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm : ‖x - x₀‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      intro k
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have hxk := hx.2 k
      have hx0k := hx₀.2 k
      constructor <;> linarith [hxk.1, hxk.2, hx0k.1, hx0k.2]
    calc
      ‖x - y‖ = ‖δ • (x - x₀)‖ := by rw [hsub]
      _ = δ * ‖x - x₀‖ := by rw [norm_smul, Real.norm_of_nonneg hδpos.le]
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hnorm hδpos.le
      _ ≤ (ε / 4) * 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ < ε := by linarith

/-- The closure of `jacobiDomain n` is compact in `Fin n → ℝ`. -/
theorem isCompact_closure_jacobiDomain (n : ℕ) : IsCompact (closure (jacobiDomain n)) := by
  have hsub : closure (jacobiDomain n) ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [closure_jacobiDomain]
    intro x hx k _
    exact hx.2 k
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_closure hsub

end Domain

section Objectives

/-- The Jacobi electrostatic likelihood objective
`(∏ k, (1 - x k) ^ ((α + 1) / 2) * (1 + x k) ^ ((β + 1) / 2)) * ∏ i < j, (x j - x i)`. -/
noncomputable def jacobiEnergyObj (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ k : Fin n, (1 - x k) ^ ((α + 1) / 2) * (1 + x k) ^ ((β + 1) / 2)) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)

/-- Definitional expansion of `jacobiEnergyObj`. -/
theorem jacobiEnergyObj_def (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    jacobiEnergyObj α β n x =
      (∏ k : Fin n, (1 - x k) ^ ((α + 1) / 2) * (1 + x k) ^ ((β + 1) / 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i) :=
  (rfl)

/-- The logarithmic Jacobi objective
`(∑ k, ((α + 1) / 2 * Real.log (1 - x k) + (β + 1) / 2 * Real.log (1 + x k))) +
logRepulsionSum x`. -/
noncomputable def jacobiLogObj (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ((α + 1) / 2 * Real.log (1 - x k) + (β + 1) / 2 * Real.log (1 + x k))) +
    logRepulsionSum x

/-- Definitional expansion of `jacobiLogObj`. -/
theorem jacobiLogObj_def (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    jacobiLogObj α β n x =
      (∑ k : Fin n, ((α + 1) / 2 * Real.log (1 - x k) + (β + 1) / 2 * Real.log (1 + x k))) +
        logRepulsionSum x :=
  (rfl)

/-- The Jacobi electrostatic energy `-jacobiLogObj α β n x`. -/
noncomputable def jacobiElectrostaticEnergy (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  -jacobiLogObj α β n x

/-- Definitional expansion of `jacobiElectrostaticEnergy`. -/
theorem jacobiElectrostaticEnergy_def (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    jacobiElectrostaticEnergy α β n x = -jacobiLogObj α β n x :=
  (rfl)

/-- The nonlinear Jacobi electrostatic equilibrium system, whose `k`-th component is
`((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1) + ∑ j ∈ univ.erase k, 1 / (x k - x j)`. -/
noncomputable def jacobiEquilibriumSystem (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ ((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1) +
    ∑ j ∈ Finset.univ.erase k, 1 / (x k - x j)

/-- Definitional expansion of `jacobiEquilibriumSystem`. -/
theorem jacobiEquilibriumSystem_def (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    jacobiEquilibriumSystem α β n x = fun k ↦
      ((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1) +
        ∑ j ∈ Finset.univ.erase k, 1 / (x k - x j) :=
  (rfl)

/-- Coordinate evaluation of `jacobiEquilibriumSystem`. -/
@[simp, grind =]
theorem jacobiEquilibriumSystem_apply (α β : ℝ) (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    jacobiEquilibriumSystem α β n x k =
      ((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1) +
        ∑ j ∈ Finset.univ.erase k, 1 / (x k - x j) :=
  (rfl)

end Objectives

section EquilibriumEquations

/-- Algebraic equivalence between the Sturm–Liouville polynomial zero equation for Jacobi
polynomials and the logarithmic equilibrium equation `jacobiEquilibriumSystem α β n x k = 0` when
`x k ∈ (-1, 1)`. -/
theorem jacobi_equilibrium_iff (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n)
    (hx : x k ∈ Set.Ioo (-1 : ℝ) 1) :
    2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) + (β - α) -
        (α + β + 2) * x k = 0 ↔
      jacobiEquilibriumSystem α β n x k = 0 := by
  have hx1m : x k - 1 ≠ 0 := by linarith [hx.2]
  have hx1p : x k + 1 ≠ 0 := by linarith [hx.1]
  have hfac : 2 * (1 - x k ^ 2) ≠ 0 := by
    have h1 : 1 - x k ≠ 0 := by linarith [hx.2]
    have h2 : 1 + x k ≠ 0 := by linarith [hx.1]
    have hsq : 1 - x k ^ 2 = (1 - x k) * (1 + x k) := by ring
    rw [hsq]
    exact mul_ne_zero two_ne_zero (mul_ne_zero h1 h2)
  have hlin :
      2 * (1 - x k ^ 2) * (((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1)) =
        (β - α) - (α + β + 2) * x k := by
    field_simp [hx1m, hx1p]
    ring
  have hsum :
      2 * ∑ j ∈ Finset.univ.erase k, (1 - x k ^ 2) * (1 / (x k - x j)) =
        2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) := by
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [mul_one_div]
    congr 1
    ring
  have hid :
      2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) + (β - α) -
          (α + β + 2) * x k =
        2 * (1 - x k ^ 2) * jacobiEquilibriumSystem α β n x k := by
    calc
      2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) + (β - α) -
          (α + β + 2) * x k
          = (β - α) - (α + β + 2) * x k +
              2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) := by ring
      _ = 2 * (1 - x k ^ 2) * (((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1)) +
            2 * ∑ j ∈ Finset.univ.erase k, (1 - x k ^ 2) * (1 / (x k - x j)) := by
            rw [hlin, hsum]
      _ = 2 * (1 - x k ^ 2) * jacobiEquilibriumSystem α β n x k := by
            rw [jacobiEquilibriumSystem_apply, ← Finset.mul_sum]
            ring
  rw [hid, mul_eq_zero, or_iff_right hfac]

/-- The ordered Jacobi zeros `Polynomial.jacobiZero α β n` belong to `jacobiDomain n` for
`-1 < α` and `-1 < β`. -/
theorem jacobiZero_mem_jacobiDomain {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    Polynomial.jacobiZero α β n ∈ jacobiDomain n :=
  mem_jacobiDomain.mpr
    ⟨Polynomial.strictMono_jacobiZero hα hβ n, Polynomial.jacobiZero_mem_Ioo hα hβ n⟩

/-- Any injective tuple of `n` roots of `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) solves
`jacobiEquilibriumSystem α β n x = 0`. -/
theorem jacobiPoly_roots_satisfy_equilibrium {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroot : ∀ i : Fin n, (Polynomial.jacobiPoly ℝ α β n).eval (x i) = 0) :
    jacobiEquilibriumSystem α β n x = 0 := by
  ext k
  have hQ : C (-1 : ℝ) * X ^ 2 + C 0 * X + C 1 = 1 - X ^ 2 := by
    simp only [map_neg, map_one, map_zero, zero_mul, add_zero]
    ring
  have hL : C (-(α + β + 2)) * X + C (β - α) = C (β - α) - C (α + β + 2) * X := by
    rw [map_neg]
    ring
  have hode :
      (C (-1 : ℝ) * X ^ 2 + C 0 * X + C 1) * (jacobiPoly ℝ α β n).derivative.derivative +
        (C (-(α + β + 2)) * X + C (β - α)) * (jacobiPoly ℝ α β n).derivative +
        C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiPoly ℝ α β n = 0 := by
    rw [hQ, hL]
    exact Polynomial.jacobiPoly_ode ℝ α β n
  have heq := sturmLiouville_zeros_eq_of_roots
    (Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα hβ n) hx hroot
    (-1) 0 1 (-(α + β + 2)) (β - α) ((n : ℝ) * ((n : ℝ) + α + β + 1)) hode k
  have heq' :
      2 * ∑ j ∈ Finset.univ.erase k, (-(x k ^ 2) + 1) / (x k - x j) + (β - α) -
          (α + β + 2) * x k = 0 := by
    simpa only [neg_one_mul, one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg,
      add_sub_assoc] using heq
  have hmem : x k ∈ (Polynomial.jacobiPoly ℝ α β n).roots :=
    (Polynomial.mem_roots (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mpr (hroot k)
  have hxIoo : x k ∈ Set.Ioo (-1 : ℝ) 1 :=
    Polynomial.mem_Ioo_of_mem_roots_jacobiPoly hα hβ hmem
  exact (jacobi_equilibrium_iff α β x k hxIoo).mp heq'

/-- The ordered Jacobi zeros `Polynomial.jacobiZero α β n` solve
`jacobiEquilibriumSystem α β n (Polynomial.jacobiZero α β n) = 0` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_satisfies_equilibrium {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiEquilibriumSystem α β n (Polynomial.jacobiZero α β n) = 0 :=
  jacobiPoly_roots_satisfy_equilibrium hα hβ
    (Polynomial.strictMono_jacobiZero hα hβ n).injective
    (Polynomial.eval_jacobiZero hα hβ n)

end EquilibriumEquations

section RegularityAndMaximum

/-- `jacobiEnergyObj α β n x` is strictly positive on `jacobiDomain n`. -/
theorem jacobiEnergyObj_pos_of_mem {α β : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    0 < jacobiEnergyObj α β n x := by
  rw [mem_jacobiDomain] at hx
  rw [jacobiEnergyObj_def]
  refine mul_pos (Finset.prod_pos fun k _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith [(hx.2 k).2]) _)
      (Real.rpow_pos_of_pos (by linarith [(hx.2 k).1]) _)
  · exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx.1 (Finset.mem_filter.mp hj).2)

/-- On `jacobiDomain n`, `jacobiEnergyObj α β n x = Real.exp (jacobiLogObj α β n x)`. -/
theorem jacobiEnergyObj_eq_exp_jacobiLogObj {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    jacobiEnergyObj α β n x = Real.exp (jacobiLogObj α β n x) := by
  rw [mem_jacobiDomain] at hx
  rw [jacobiEnergyObj_def, jacobiLogObj_def, logRepulsionSum_def, Real.exp_add, Real.exp_sum,
    Real.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1k : 0 < 1 - x k := by linarith [(hx.2 k).2]
    have h1pk : 0 < 1 + x k := by linarith [(hx.2 k).1]
    rw [Real.exp_add, Real.rpow_def_of_pos h1k, Real.rpow_def_of_pos h1pk, mul_comm ((α + 1) / 2),
      mul_comm ((β + 1) / 2)]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact (Real.exp_log (sub_pos.mpr (hx.1 (Finset.mem_filter.mp hj).2))).symm

/-- On `jacobiDomain n`, `Real.log (jacobiEnergyObj α β n x) = jacobiLogObj α β n x`. -/
theorem log_jacobiEnergyObj_eq {α β : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    Real.log (jacobiEnergyObj α β n x) = jacobiLogObj α β n x := by
  rw [jacobiEnergyObj_eq_exp_jacobiLogObj hx, Real.log_exp]

/-- `jacobiLogObj α β n` is `C²` on `jacobiDomain n`. -/
theorem contDiffOn_jacobiLogObj (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (jacobiLogObj α β n) (jacobiDomain n) := by
  have h1 : ContDiffOn ℝ 2 (fun x : Fin n → ℝ ↦
      ∑ k : Fin n, ((α + 1) / 2 * Real.log (1 - x k) +
        (β + 1) / 2 * Real.log (1 + x k))) (jacobiDomain n) := by
    intro x hx
    rw [mem_jacobiDomain] at hx
    refine (ContDiffAt.sum fun k _ ↦ ?_).contDiffWithinAt
    have hproj : ContDiffAt ℝ 2 (fun y : Fin n → ℝ ↦ y k) x :=
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
    have h1k : 1 - x k ≠ 0 := by linarith [(hx.2 k).2]
    have h1pk : 1 + x k ≠ 0 := by linarith [(hx.2 k).1]
    exact (contDiffAt_const.mul ((contDiffAt_const.sub hproj).log h1k)).add
      (contDiffAt_const.mul ((contDiffAt_const.add hproj).log h1pk))
  exact h1.add ((contDiffOn_logRepulsionSum n).mono (jacobiDomain_subset_strictMonoSet n))

/-- `jacobiEnergyObj α β n` is `C²` on `jacobiDomain n`. -/
theorem contDiffOn_jacobiEnergyObj (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (jacobiEnergyObj α β n) (jacobiDomain n) := by
  have hexp : ContDiffOn ℝ 2 (fun x ↦ Real.exp (jacobiLogObj α β n x)) (jacobiDomain n) :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_jacobiLogObj α β n)
  exact hexp.congr fun _ hx ↦ jacobiEnergyObj_eq_exp_jacobiLogObj hx

/-- For `-1 < α` and `-1 < β`, `jacobiEnergyObj α β n` is continuous on `closure (jacobiDomain n)`.
-/
theorem continuousOn_jacobiEnergyObj_closure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ContinuousOn (jacobiEnergyObj α β n) (closure (jacobiDomain n)) := by
  have h1 : 0 < (α + 1) / 2 := by linarith
  have h2 : 0 < (β + 1) / 2 := by linarith
  refine Continuous.continuousOn ?_
  rw [show jacobiEnergyObj α β n = fun x : Fin n → ℝ ↦
      (∏ k : Fin n, (1 - x k) ^ ((α + 1) / 2) * (1 + x k) ^ ((β + 1) / 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i) from rfl]
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd Finset.univ fun k _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_const.sub (continuous_apply k)).rpow_const fun _ ↦ Or.inr h1.le
    · exact (continuous_const.add (continuous_apply k)).rpow_const fun _ ↦ Or.inr h2.le
  · exact continuous_finsetProd Finset.univ fun i _ ↦
      continuous_finsetProd _ fun j _ ↦ (continuous_apply j).sub (continuous_apply i)

/-- For `-1 < α` and `-1 < β`, `jacobiEnergyObj α β n` vanishes on `frontier (jacobiDomain n)`. -/
theorem jacobiEnergyObj_eq_zero_on_frontier {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ frontier (jacobiDomain n)) :
    jacobiEnergyObj α β n x = 0 := by
  have hcl : x ∈ closure (jacobiDomain n) := hx.1
  have hnot : x ∉ jacobiDomain n := by
    simpa only [(isOpen_jacobiDomain n).interior_eq] using hx.2
  rw [closure_jacobiDomain] at hcl
  rw [mem_jacobiDomain] at hnot
  rw [jacobiEnergyObj_def]
  by_cases hIoo : ∀ k : Fin n, x k ∈ Set.Ioo (-1 : ℝ) 1
  · have hnsm : ¬ StrictMono x := fun hsm ↦ hnot ⟨hsm, hIoo⟩
    have hex : ∃ i j : Fin n, i < j ∧ x i = x j := by
      by_contra hall
      push Not at hall
      refine hnsm fun i j hij ↦ lt_of_le_of_ne (hcl.1 hij.le) (hall i j hij)
    rcases hex with ⟨i, j, hij, heq⟩
    have hprod : ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (a < ·), (x b - x a) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) ?_
      linarith
    rw [hprod, mul_zero]
  · push Not at hIoo
    rcases hIoo with ⟨k, hk⟩
    have hcc := hcl.2 k
    have hterm : (1 - x k) ^ ((α + 1) / 2) * (1 + x k) ^ ((β + 1) / 2) = 0 := by
      rcases eq_or_lt_of_le hcc.1 with hneg | hgt
      · have hzero : 1 + x k = 0 := by linarith
        rw [hzero, Real.zero_rpow (by linarith), mul_zero]
      · have hge : 1 ≤ x k := by
          by_contra hlt
          push Not at hlt
          exact hk ⟨hgt, hlt⟩
        have hzero : 1 - x k = 0 := by linarith [hcc.2]
        rw [hzero, Real.zero_rpow (by linarith), zero_mul]
    have hprod : ∏ m : Fin n, (1 - x m) ^ ((α + 1) / 2) * (1 + x m) ^ ((β + 1) / 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hterm
    rw [hprod, zero_mul]

/-- For `-1 < α` and `-1 < β`, `jacobiEnergyObj α β n` attains a global maximum on
`closure (jacobiDomain n)` at an interior point `x ∈ jacobiDomain n`, which is a critical point. -/
theorem exists_isMaxOn_jacobiEnergyObj {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃ x ∈ jacobiDomain n,
      IsMaxOn (jacobiEnergyObj α β n) (closure (jacobiDomain n)) x ∧
        fderiv ℝ (jacobiEnergyObj α β n) x = 0 := by
  obtain ⟨x₀, hx₀⟩ := nonempty_jacobiDomain n
  obtain ⟨x, hxcl, hmax⟩ := (isCompact_closure_jacobiDomain n).exists_isMaxOn
    ⟨x₀, subset_closure hx₀⟩ (continuousOn_jacobiEnergyObj_closure hα hβ n)
  have hx : x ∈ jacobiDomain n := by
    by_contra hnot
    have hfr : x ∈ frontier (jacobiDomain n) :=
      ⟨hxcl, by rwa [(isOpen_jacobiDomain n).interior_eq]⟩
    have h0 : jacobiEnergyObj α β n x = 0 := jacobiEnergyObj_eq_zero_on_frontier hα hβ hfr
    have hpos : 0 < jacobiEnergyObj α β n x₀ := jacobiEnergyObj_pos_of_mem hx₀
    have hle : jacobiEnergyObj α β n x₀ ≤ jacobiEnergyObj α β n x := hmax (subset_closure hx₀)
    linarith
  have hloc : IsLocalMax (jacobiEnergyObj α β n) x := by
    refine Filter.Eventually.mono ((isOpen_jacobiDomain n).mem_nhds hx) fun y hy ↦ ?_
    exact hmax (subset_closure hy)
  exact ⟨x, hx, hmax, hloc.fderiv_eq_zero⟩

end RegularityAndMaximum

section CriticalPoints

private lemma hasFDerivAt_jacobiLogObj {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    HasFDerivAt (jacobiLogObj α β n)
      (∑ k : Fin n, jacobiEquilibriumSystem α β n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have hx_mem := mem_jacobiDomain.mp hx
  let ψ : Fin n → ℝ → ℝ := fun _ t ↦
    (α + 1) / 2 * Real.log (1 - t) + (β + 1) / 2 * Real.log (1 + t)
  have hψ : ∀ k : Fin n, HasDerivAt (ψ k)
      (((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1)) (x k) := fun k ↦ by
    have h1k : 1 - x k ≠ 0 := by linarith [(hx_mem.2 k).2]
    have h1pk : 1 + x k ≠ 0 := by linarith [(hx_mem.2 k).1]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (1 / (x k - 1)) (x k) := by
      refine ((Real.hasDerivAt_log h1k).comp (x k)
        ((hasDerivAt_id (x k)).const_sub 1)).congr_deriv ?_
      have hx1 : x k - 1 ≠ 0 := by linarith [(hx_mem.2 k).2]
      field_simp [h1k, hx1]
      ring
    have hd2 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (x k + 1)) (x k) := by
      refine ((Real.hasDerivAt_log h1pk).comp (x k)
        ((hasDerivAt_id (x k)).const_add 1)).congr_deriv ?_
      have hx1 : x k + 1 ≠ 0 := by linarith [(hx_mem.2 k).1]
      field_simp [h1pk, hx1]
      ring
    exact ((hd1.const_mul ((α + 1) / 2)).fun_add (hd2.const_mul ((β + 1) / 2))).congr_deriv
      (by simp [div_eq_mul_inv])
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ k : Fin n, ψ k (y k))
      (∑ k : Fin n, (((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1)) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    TauCeti.hasFDerivAt_sum_comp_eval hψ
  have hrep := hasFDerivAt_logRepulsionSum (jacobiDomain_subset_strictMonoSet n hx)
  have htot := hsum.fun_add hrep
  have heq : (∑ k : Fin n, (((α + 1) / 2) / (x k - 1) + ((β + 1) / 2) / (x k + 1)) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) + repulsionGrad x =
      ∑ k : Fin n, jacobiEquilibriumSystem α β n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
    rw [repulsionGrad_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, jacobiEquilibriumSystem_apply]
    simp_rw [one_div]
  rw [heq] at htot
  exact htot

/-- Exact Fréchet derivative of `jacobiLogObj α β n` at any `x ∈ jacobiDomain n`. -/
theorem fderiv_jacobiLogObj {α β : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    fderiv ℝ (jacobiLogObj α β n) x =
      ∑ k : Fin n, jacobiEquilibriumSystem α β n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) :=
  (hasFDerivAt_jacobiLogObj hx).fderiv

/-- Exact Fréchet derivative of `jacobiEnergyObj α β n` at any `x ∈ jacobiDomain n`. -/
theorem fderiv_jacobiEnergyObj {α β : ℝ} {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    fderiv ℝ (jacobiEnergyObj α β n) x =
      jacobiEnergyObj α β n x • fderiv ℝ (jacobiLogObj α β n) x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (jacobiLogObj α β n y))
      (Real.exp (jacobiLogObj α β n x) •
        ∑ k : Fin n, jacobiEquilibriumSystem α β n x k •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_exp (jacobiLogObj α β n x)).comp_hasFDerivAt x (hasFDerivAt_jacobiLogObj hx)
  have hev : (fun y ↦ Real.exp (jacobiLogObj α β n y)) =ᶠ[𝓝 x] jacobiEnergyObj α β n := by
    refine Filter.Eventually.mono ((isOpen_jacobiDomain n).mem_nhds hx) fun y hy ↦ ?_
    exact (jacobiEnergyObj_eq_exp_jacobiLogObj hy).symm
  have hf := (hcomp.congr_of_eventuallyEq hev.symm).fderiv
  rw [hf, fderiv_jacobiLogObj hx, jacobiEnergyObj_eq_exp_jacobiLogObj hx]

/-- A point `x ∈ jacobiDomain n` is a critical point of `jacobiLogObj α β n` if and only if
`jacobiEquilibriumSystem α β n x = 0`. -/
theorem fderiv_jacobiLogObj_eq_zero_iff {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    fderiv ℝ (jacobiLogObj α β n) x = 0 ↔ jacobiEquilibriumSystem α β n x = 0 := by
  classical
  rw [fderiv_jacobiLogObj hx]
  constructor
  · intro h
    ext k
    simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single k 1)
  · intro h
    ext v
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [congrFun h k, Pi.zero_apply, zero_mul]

/-- A point `x ∈ jacobiDomain n` is a critical point of `jacobiEnergyObj α β n` if and only if
`jacobiEquilibriumSystem α β n x = 0`. -/
theorem fderiv_jacobiEnergyObj_eq_zero_iff {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    fderiv ℝ (jacobiEnergyObj α β n) x = 0 ↔ jacobiEquilibriumSystem α β n x = 0 := by
  rw [fderiv_jacobiEnergyObj hx, smul_eq_zero, or_iff_right (jacobiEnergyObj_pos_of_mem hx).ne',
    fderiv_jacobiLogObj_eq_zero_iff hx]

end CriticalPoints

section ConcavityUniquenessAndJacobian

/-- External single-particle electrostatic slice potential
`-((α + 1) / 2 * Real.log (1 - t) + (β + 1) / 2 * Real.log (1 + t))`. -/
noncomputable def jacobiSlicePotential (α β t : ℝ) : ℝ :=
  -((α + 1) / 2 * Real.log (1 - t) + (β + 1) / 2 * Real.log (1 + t))

/-- Definitional expansion of `jacobiSlicePotential`. -/
theorem jacobiSlicePotential_def (α β t : ℝ) :
    jacobiSlicePotential α β t =
      -((α + 1) / 2 * Real.log (1 - t) + (β + 1) / 2 * Real.log (1 + t)) :=
  (rfl)

/-- Diagonal external-field curvature weight
`((α + 1) / 2) / (x k - 1) ^ 2 + ((β + 1) / 2) / (x k + 1) ^ 2` appearing in the Jacobi Hessian
and Newton Jacobian. -/
noncomputable def jacobiHessianDiag (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((α + 1) / 2) / (x k - 1) ^ 2 + ((β + 1) / 2) / (x k + 1) ^ 2

/-- Definitional expansion of `jacobiHessianDiag`. -/
theorem jacobiHessianDiag_def (α β : ℝ) {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    jacobiHessianDiag α β x k =
      ((α + 1) / 2) / (x k - 1) ^ 2 + ((β + 1) / 2) / (x k + 1) ^ 2 :=
  (rfl)

/-- Coordinate positivity of `jacobiHessianDiag α β x` when `-1 < α`, `-1 < β`, and
`x ∈ jacobiDomain n`. -/
theorem jacobiHessianDiag_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) (k : Fin n) :
    0 < jacobiHessianDiag α β x k := by
  have hx_mem := (mem_jacobiDomain.mp hx).2 k
  have ha : 0 < (α + 1) / 2 := by linarith
  have hb : 0 < (β + 1) / 2 := by linarith
  have h1 : 0 < (x k - 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hx_mem.2])
  have h2 : 0 < (x k + 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hx_mem.1])
  rw [jacobiHessianDiag_def]
  exact add_pos (div_pos ha h1) (div_pos hb h2)

private lemma contDiffAt_jacobiSlicePotential (α β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (jacobiSlicePotential α β) t := by
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
  have hfun : jacobiSlicePotential α β =
      fun s ↦ -((α + 1) / 2 * Real.log (1 - s) + (β + 1) / 2 * Real.log (1 + s)) := rfl
  rw [hfun]
  exact ((contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).log h1t)).add
    (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).log h1pt))).neg

private lemma hasDerivAt_jacobiSlicePotential (α β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (jacobiSlicePotential α β)
      (-(((α + 1) / 2) / (t - 1) + ((β + 1) / 2) / (t + 1))) t := by
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
  have ht1 : t - 1 ≠ 0 := by linarith [ht.2]
  have ht1p : t + 1 ≠ 0 := by linarith [ht.1]
  have hd1 : HasDerivAt (fun s ↦ Real.log (1 - s)) (1 / (t - 1)) t := by
    refine ((Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
    field_simp [h1t, ht1]
    ring
  have hd2 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (t + 1)) t := by
    refine ((Real.hasDerivAt_log h1pt).comp t ((hasDerivAt_id t).const_add 1)).congr_deriv ?_
    field_simp [h1pt, ht1p]
    ring
  have hfun : jacobiSlicePotential α β =
      fun s ↦ -((α + 1) / 2 * Real.log (1 - s) + (β + 1) / 2 * Real.log (1 + s)) := rfl
  rw [hfun]
  exact ((hd1.const_mul ((α + 1) / 2)).fun_add
    (hd2.const_mul ((β + 1) / 2))).fun_neg.congr_deriv (by simp [div_eq_mul_inv])

private lemma deriv_deriv_jacobiSlicePotential (α β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (deriv (jacobiSlicePotential α β)) t =
      ((α + 1) / 2) / (t - 1) ^ 2 + ((β + 1) / 2) / (t + 1) ^ 2 := by
  have hev : deriv (jacobiSlicePotential α β) =ᶠ[𝓝 t]
      fun s ↦ -(((α + 1) / 2) / (s - 1) + ((β + 1) / 2) / (s + 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hasDerivAt_jacobiSlicePotential α β hs).deriv
  have ht1 : t - 1 ≠ 0 := by linarith [ht.2]
  have ht1p : t + 1 ≠ 0 := by linarith [ht.1]
  have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1)⁻¹) (-((t - 1) ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht1).comp t ((hasDerivAt_id t).sub_const 1) |>.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (s + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t :=
    (hasDerivAt_inv ht1p).comp t ((hasDerivAt_id t).add_const 1) |>.congr_deriv (by simp)
  have hd : HasDerivAt (fun s ↦ -(((α + 1) / 2) / (s - 1) + ((β + 1) / 2) / (s + 1)))
      (((α + 1) / 2) / (t - 1) ^ 2 + ((β + 1) / 2) / (t + 1) ^ 2) t := by
    have hsm1 : HasDerivAt (fun s ↦ ((α + 1) / 2) * (s - 1)⁻¹)
        (((α + 1) / 2) * (-((t - 1) ^ 2)⁻¹)) t := hd1.const_mul _
    have hsm2 : HasDerivAt (fun s ↦ ((β + 1) / 2) * (s + 1)⁻¹)
        (((β + 1) / 2) * (-((t + 1) ^ 2)⁻¹)) t := hd2.const_mul _
    refine (hsm1.fun_add hsm2).fun_neg.congr_deriv ?_
    simp [div_eq_mul_inv]
    ring
  rw [hev.deriv_eq, hd.deriv]

private lemma jacobiElectrostaticEnergy_eq_separated (α β : ℝ) (n : ℕ) :
    jacobiElectrostaticEnergy α β n =
      fun x : Fin n → ℝ ↦ -logRepulsionSum x + ∑ k : Fin n, jacobiSlicePotential α β (x k) := by
  ext x
  rw [jacobiElectrostaticEnergy_def, jacobiLogObj_def]
  simp only [jacobiSlicePotential_def, Finset.sum_neg_distrib]
  ring

private lemma jacobi_separated_convexity {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ContDiffOn ℝ 2 (jacobiElectrostaticEnergy α β n) (jacobiDomain n) ∧
    (∀ x ∈ jacobiDomain n, fderiv ℝ (jacobiElectrostaticEnergy α β n) x =
      ∑ k : Fin n, (deriv (jacobiSlicePotential α β) (x k) -
        ∑ j ∈ Finset.univ.erase k, (x k - x j)⁻¹) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) ∧
    (∀ x ∈ jacobiDomain n, ∀ v w : Fin n → ℝ,
      fderiv ℝ (fderiv ℝ (jacobiElectrostaticEnergy α β n)) x v w =
        w ⬝ᵥ (separatedHessian x (jacobiHessianDiag α β x) *ᵥ v)) ∧
    StrictConvexOn ℝ (jacobiDomain n) (jacobiElectrostaticEnergy α β n) ∧
    StrictConcaveOn ℝ (jacobiDomain n) (jacobiLogObj α β n) := by
  have hsep := separatedLogRepulsion_strictConvexOn (isOpen_jacobiDomain n)
    (convex_jacobiDomain n) (jacobiDomain_subset_strictMonoSet n)
    (fun _ : Fin n ↦ jacobiSlicePotential α β)
    (fun x hx k ↦ contDiffAt_jacobiSlicePotential α β ((mem_jacobiDomain.mp hx).2 k))
    (fun x hx k ↦ by
      rw [deriv_deriv_jacobiSlicePotential α β ((mem_jacobiDomain.mp hx).2 k)]
      exact jacobiHessianDiag_pos hα hβ hx k)
  have hE : jacobiElectrostaticEnergy α β n =
      fun x : Fin n → ℝ ↦ -logRepulsionSum x + ∑ k : Fin n, jacobiSlicePotential α β (x k) :=
    jacobiElectrostaticEnergy_eq_separated α β n
  have hlog : jacobiLogObj α β n =
      fun x : Fin n → ℝ ↦ -(jacobiElectrostaticEnergy α β n x) := by
    ext x
    rw [jacobiElectrostaticEnergy_def, neg_neg]
  rw [← hE] at hsep
  refine ⟨hsep.1, hsep.2.1, fun x hx v w ↦ ?_, hsep.2.2.2.1, ?_⟩
  · rw [hsep.2.2.1 x hx v w]
    have hd : (fun k ↦ deriv (deriv (jacobiSlicePotential α β)) (x k)) =
        jacobiHessianDiag α β x := by
      ext k
      rw [deriv_deriv_jacobiSlicePotential α β ((mem_jacobiDomain.mp hx).2 k),
        jacobiHessianDiag_def]
    rw [hd]
  · simpa only [← hlog] using hsep.2.2.2.2

/-- For `-1 < α` and `-1 < β`, `jacobiLogObj α β n` is strictly concave on `jacobiDomain n`. -/
theorem strictConcaveOn_jacobiLogObj {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictConcaveOn ℝ (jacobiDomain n) (jacobiLogObj α β n) :=
  (jacobi_separated_convexity hα hβ n).2.2.2.2

/-- For `-1 < α` and `-1 < β`, `jacobiElectrostaticEnergy α β n` is strictly convex on
`jacobiDomain n`. -/
theorem strictConvexOn_jacobiElectrostaticEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictConvexOn ℝ (jacobiDomain n) (jacobiElectrostaticEnergy α β n) :=
  (jacobi_separated_convexity hα hβ n).2.2.2.1

/-- Exact bilinear Hessian formula for `jacobiElectrostaticEnergy α β n` via `separatedHessian`
when `-1 < α`, `-1 < β`, and `x ∈ jacobiDomain n`. -/
theorem fderiv_fderiv_jacobiElectrostaticEnergy_apply {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (jacobiElectrostaticEnergy α β n)) x v w =
      w ⬝ᵥ (separatedHessian x (jacobiHessianDiag α β x) *ᵥ v) :=
  (jacobi_separated_convexity hα hβ n).2.2.1 x hx v w

/-- Exact bilinear Hessian formula for `jacobiLogObj α β n` via `-separatedHessian` when `-1 < α`,
`-1 < β`, and `x ∈ jacobiDomain n`. -/
theorem fderiv_fderiv_jacobiLogObj_apply {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (jacobiLogObj α β n)) x v w =
      w ⬝ᵥ ((-separatedHessian x (jacobiHessianDiag α β x)) *ᵥ v) := by
  have hev : fderiv ℝ (jacobiLogObj α β n) =ᶠ[𝓝 x]
      fun y ↦ -fderiv ℝ (jacobiElectrostaticEnergy α β n) y := by
    filter_upwards [(isOpen_jacobiDomain n).mem_nhds hx] with y _
    have hfun : jacobiLogObj α β n = -jacobiElectrostaticEnergy α β n := by
      ext z
      rw [Pi.neg_apply, jacobiElectrostaticEnergy_def, neg_neg]
    rw [hfun, fderiv_neg]
  rw [hev.fderiv_eq, fderiv_fun_neg, neg_apply, neg_apply,
    fderiv_fderiv_jacobiElectrostaticEnergy_apply hα hβ hx v w, neg_mulVec, dotProduct_neg]

/-- For `-1 < α` and `-1 < β`, `jacobiLogObj α β n` has at most one critical point in
`jacobiDomain n`. -/
theorem jacobiLogObj_critical_unique {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x y : Fin n → ℝ} (hx : x ∈ jacobiDomain n) (hy : y ∈ jacobiDomain n)
    (hxf : fderiv ℝ (jacobiLogObj α β n) x = 0)
    (hyf : fderiv ℝ (jacobiLogObj α β n) y = 0) :
    x = y := by
  have hdiff : ∀ z ∈ jacobiDomain n, DifferentiableAt ℝ (jacobiLogObj α β n) z := fun z hz ↦
    (hasFDerivAt_jacobiLogObj hz).differentiableAt
  exact ((unique_max_of_strictConcaveOn (convex_jacobiDomain n)
    (strictConcaveOn_jacobiLogObj hα hβ n) hdiff hx hxf).2 y hy hyf).symm

/-- Complete uniqueness and optimization characterization of classical Jacobi zeros: for `-1 < α`
and `-1 < β`, `Polynomial.jacobiZero α β n` belongs to `jacobiDomain n`, is the unique critical
point of both `jacobiEnergyObj α β n` and `jacobiLogObj α β n` in `jacobiDomain n`, is the unique
solution in `jacobiDomain n` to `jacobiEquilibriumSystem α β n x = 0`, is the unique strict global
maximizer of both `jacobiLogObj α β n` and `jacobiEnergyObj α β n` on `jacobiDomain n`, and is the
unique strict global minimizer of `jacobiElectrostaticEnergy α β n` on `jacobiDomain n`. -/
theorem jacobiZero_unique_critical_and_maximizer {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    let z := Polynomial.jacobiZero α β n
    z ∈ jacobiDomain n ∧
      (fderiv ℝ (jacobiEnergyObj α β n) z = 0 ∧
        ∀ x ∈ jacobiDomain n, fderiv ℝ (jacobiEnergyObj α β n) x = 0 → x = z) ∧
      (fderiv ℝ (jacobiLogObj α β n) z = 0 ∧
        ∀ x ∈ jacobiDomain n, fderiv ℝ (jacobiLogObj α β n) x = 0 → x = z) ∧
      (jacobiEquilibriumSystem α β n z = 0 ∧
        ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem α β n x = 0 → x = z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z → jacobiLogObj α β n x < jacobiLogObj α β n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z → jacobiEnergyObj α β n x < jacobiEnergyObj α β n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiElectrostaticEnergy α β n z < jacobiElectrostaticEnergy α β n x) := by
  intro z
  have hz_dom : z ∈ jacobiDomain n := jacobiZero_mem_jacobiDomain hα hβ n
  have hz_eq : jacobiEquilibriumSystem α β n z = 0 := jacobiZero_satisfies_equilibrium hα hβ n
  have hz_log_crit : fderiv ℝ (jacobiLogObj α β n) z = 0 :=
    (fderiv_jacobiLogObj_eq_zero_iff hz_dom).mpr hz_eq
  have hz_energy_crit : fderiv ℝ (jacobiEnergyObj α β n) z = 0 :=
    (fderiv_jacobiEnergyObj_eq_zero_iff hz_dom).mpr hz_eq
  have hdiff : ∀ x ∈ jacobiDomain n, DifferentiableAt ℝ (jacobiLogObj α β n) x := fun x hx ↦
    (hasFDerivAt_jacobiLogObj hx).differentiableAt
  have hmax := unique_max_of_strictConcaveOn (convex_jacobiDomain n)
    (strictConcaveOn_jacobiLogObj hα hβ n) hdiff hz_dom hz_log_crit
  have huniq_energy : ∀ x ∈ jacobiDomain n, fderiv ℝ (jacobiEnergyObj α β n) x = 0 → x = z :=
    fun x hx hxc ↦ hmax.2 x hx
      ((fderiv_jacobiLogObj_eq_zero_iff hx).mpr ((fderiv_jacobiEnergyObj_eq_zero_iff hx).mp hxc))
  have huniq_eq : ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem α β n x = 0 → x = z :=
    fun x hx hxe ↦ hmax.2 x hx ((fderiv_jacobiLogObj_eq_zero_iff hx).mpr hxe)
  have hmax_energy : ∀ x ∈ jacobiDomain n, x ≠ z →
      jacobiEnergyObj α β n x < jacobiEnergyObj α β n z := fun x hx hne ↦ by
    rw [jacobiEnergyObj_eq_exp_jacobiLogObj hx, jacobiEnergyObj_eq_exp_jacobiLogObj hz_dom]
    exact Real.exp_lt_exp.mpr (hmax.1 x hx hne)
  have hmin_elec : ∀ x ∈ jacobiDomain n, x ≠ z →
      jacobiElectrostaticEnergy α β n z < jacobiElectrostaticEnergy α β n x := fun x hx hne ↦ by
    rw [jacobiElectrostaticEnergy_def, jacobiElectrostaticEnergy_def]
    exact neg_lt_neg (hmax.1 x hx hne)
  exact ⟨hz_dom, ⟨hz_energy_crit, huniq_energy⟩, ⟨hz_log_crit, hmax.2⟩,
    ⟨hz_eq, huniq_eq⟩, hmax.1, hmax_energy, hmin_elec⟩

/-- Exact Fréchet derivative of the Newton system map `jacobiEquilibriumSystem α β n` at any
`x ∈ jacobiDomain n`, given by the negative separated Hessian
`-separatedHessian x (jacobiHessianDiag α β x)`. -/
theorem hasFDerivAt_jacobiEquilibriumSystem {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    HasFDerivAt (jacobiEquilibriumSystem α β n)
      ((-separatedHessian x (jacobiHessianDiag α β x)).mulVecLin.toContinuousLinearMap) x := by
  have hx_mem := mem_jacobiDomain.mp hx
  refine hasFDerivAt_pi'' fun k ↦ ?_
  have hx1m : x k - 1 ≠ 0 := by linarith [(hx_mem.2 k).2]
  have hx1p : x k + 1 ≠ 0 := by linarith [(hx_mem.2 k).1]
  let pk : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ ((α + 1) / 2) / (y k - 1))
      ((-(((α + 1) / 2) / (x k - 1) ^ 2)) • pk) x := by
    have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y k - 1) pk x :=
      (hasFDerivAt_apply k x).sub_const 1
    have hinv := ((hasDerivAt_inv hx1m).comp_hasFDerivAt x hsub).const_mul ((α + 1) / 2)
    refine hinv.congr_fderiv ?_
    simp [pk, div_eq_mul_inv, smul_smul]
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ ((β + 1) / 2) / (y k + 1))
      ((-(((β + 1) / 2) / (x k + 1) ^ 2)) • pk) x := by
    have hadd : HasFDerivAt (fun y : Fin n → ℝ ↦ y k + 1) pk x :=
      (hasFDerivAt_apply k x).add_const 1
    have hinv := ((hasDerivAt_inv hx1p).comp_hasFDerivAt x hadd).const_mul ((β + 1) / 2)
    refine hinv.congr_fderiv ?_
    simp [pk, div_eq_mul_inv, smul_smul]
  have h3 : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase k, 1 / (y k - y j))
      (∑ j ∈ Finset.univ.erase k, (-((x k - x j) ^ 2)⁻¹) •
        (pk - (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    have hdiv : (fun y : Fin n → ℝ ↦ ∑ j ∈ Finset.univ.erase k, 1 / (y k - y j)) =
        fun y ↦ ∑ j ∈ Finset.univ.erase k, (y k - y j)⁻¹ := by
      simp only [one_div]
    rw [hdiv]
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hkj : x k - x j ≠ 0 :=
      sub_ne_zero.mpr (hx_mem.1.injective.ne (Finset.mem_erase.mp hj).1.symm)
    have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y k - y j)
        (pk - (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
      (hasFDerivAt_apply k x).sub (hasFDerivAt_apply j x)
    exact ((hasDerivAt_inv hkj).comp_hasFDerivAt x hsub).congr_fderiv (by simp)
  have htot := (h1.fun_add h2).fun_add h3
  have hfun : (fun y : Fin n → ℝ ↦
      ((α + 1) / 2) / (y k - 1) + ((β + 1) / 2) / (y k + 1) +
        ∑ j ∈ Finset.univ.erase k, 1 / (y k - y j)) =
      fun y ↦ jacobiEquilibriumSystem α β n y k := by
    ext y
    rw [jacobiEquilibriumSystem_apply]
  rw [hfun] at htot
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    Matrix.neg_mulVec, Pi.neg_apply, smul_eq_mul, pk]
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ separatedHessian x (jacobiHessianDiag α β x) k j * v j) (Finset.mem_univ k),
    separatedHessian_diag, jacobiHessianDiag_def]
  have hoff : (∑ j ∈ Finset.univ.erase k,
      separatedHessian x (jacobiHessianDiag α β x) k j * v j) =
      ∑ j ∈ Finset.univ.erase k, (-((x k - x j) ^ 2)⁻¹) * v j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [separatedHessian_of_ne x (jacobiHessianDiag α β x) (Finset.mem_erase.mp hj).1.symm]
  rw [hoff]
  simp_rw [add_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- Formula for `fderiv ℝ (jacobiEquilibriumSystem α β n) x` at any `x ∈ jacobiDomain n`. -/
theorem fderiv_jacobiEquilibriumSystem {α β : ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ jacobiDomain n) :
    fderiv ℝ (jacobiEquilibriumSystem α β n) x =
      (-separatedHessian x (jacobiHessianDiag α β x)).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_jacobiEquilibriumSystem hx).fderiv

/-- Newton Jacobian invertibility: for `-1 < α`, `-1 < β`, and any `x ∈ jacobiDomain n`, the
Jacobian of `jacobiEquilibriumSystem α β n` at `x` is
`-separatedHessian x (jacobiHessianDiag α β x)` with strictly positive diagonal weights
`jacobiHessianDiag α β x`, hence is a unit in `Matrix (Fin n) (Fin n) ℝ`, has nonzero
determinant, and acts bijectively via `mulVec`. -/
theorem jacobiEquilibriumSystem_jacobian_invertible {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    HasFDerivAt (jacobiEquilibriumSystem α β n)
      ((-separatedHessian x (jacobiHessianDiag α β x)).mulVecLin.toContinuousLinearMap) x ∧
      (∀ k : Fin n, 0 < jacobiHessianDiag α β x k) ∧
      IsUnit (-separatedHessian x (jacobiHessianDiag α β x)) ∧
      (-separatedHessian x (jacobiHessianDiag α β x)).det ≠ 0 ∧
      Function.Bijective (-separatedHessian x (jacobiHessianDiag α β x)).mulVec := by
  have hd : ∀ k : Fin n, 0 < jacobiHessianDiag α β x k := jacobiHessianDiag_pos hα hβ hx
  have hinv := separatedHessian_invertible x hd
  have hunit : IsUnit (-separatedHessian x (jacobiHessianDiag α β x)) := hinv.1.neg
  have hdet : (-separatedHessian x (jacobiHessianDiag α β x)).det ≠ 0 := by
    simpa [Matrix.det_neg] using hinv.2.1
  have hbij : Function.Bijective (-separatedHessian x (jacobiHessianDiag α β x)).mulVec := by
    have hneg : (-separatedHessian x (jacobiHessianDiag α β x)).mulVec =
        fun v ↦ -(separatedHessian x (jacobiHessianDiag α β x) *ᵥ v) := by
      ext v k
      simp [Matrix.neg_mulVec]
    rw [hneg]
    exact (Equiv.neg (Fin n → ℝ)).bijective.comp hinv.2.2
  exact ⟨hasFDerivAt_jacobiEquilibriumSystem hx, hd, hunit, hdet, hbij⟩

end ConcavityUniquenessAndJacobian

section NonVacuityWitness

/-- Non-vacuity witness for degree `n = 1` Legendre zeros (`α = β = 0`):
`Polynomial.jacobiZero 0 0 1` lies in `jacobiDomain 1`, annihilates
`jacobiEquilibriumSystem 0 0 1`, maximizes `jacobiEnergyObj 0 0 1` with value `1`, and has
invertible Newton Jacobian `-separatedHessian`. -/
theorem jacobi_legendre_one_witness :
    Polynomial.jacobiZero 0 0 1 ∈ jacobiDomain 1 ∧
      jacobiEquilibriumSystem 0 0 1 (Polynomial.jacobiZero 0 0 1) = 0 ∧
      jacobiEnergyObj 0 0 1 (Polynomial.jacobiZero 0 0 1) = 1 ∧
      (-separatedHessian (Polynomial.jacobiZero 0 0 1)
        (jacobiHessianDiag 0 0 (Polynomial.jacobiZero 0 0 1))).det ≠ 0 := by
  have hz : Polynomial.jacobiZero 0 0 1 = fun _ ↦ 0 := by
    ext k
    rw [Fin.eq_zero k]
    exact Polynomial.jacobiZero_legendre_one.1
  have hdom := jacobiZero_mem_jacobiDomain (α := 0) (β := 0) (by norm_num) (by norm_num) 1
  have heq := jacobiZero_satisfies_equilibrium (α := 0) (β := 0) (by norm_num) (by norm_num) 1
  have hinv := (jacobiEquilibriumSystem_jacobian_invertible (α := 0) (β := 0)
    (by norm_num) (by norm_num) hdom).2.2.2.1
  refine ⟨hdom, heq, ?_, hinv⟩
  rw [hz, jacobiEnergyObj_def]
  have hemp : ∀ i : Fin 1, Finset.univ.filter (i < ·) = ∅ := fun i ↦ by
    ext j
    simp [Fin.eq_zero i, Fin.eq_zero j]
  simp_rw [hemp]
  simp

end NonVacuityWitness

end Papers.arxiv_2109_09184

end
