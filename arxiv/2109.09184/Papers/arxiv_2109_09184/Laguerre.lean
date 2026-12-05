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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Papers.arxiv_2109_09184.Concavity
public import Papers.arxiv_2109_09184.Method

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Section 3 (Laguerre) & Section 4: Generalized Laguerre Zeros, Equilibrium, and Jacobian

Formalizes the "Laguerre Polynomials" subsection of Moussa and Tipton (`arXiv:2109.09184v1`,
`body.tex:153–189`) together with the Laguerre Newton-system Jacobian from Section 4
(`body.tex:213`):

1. **Ordered positive configuration domain** (`laguerreDomain`): openness, convexity, nonemptiness,
   and closure characterization `{x : Fin n → ℝ | Monotone x ∧ ∀ k, 0 ≤ x k}`.
2. **Laguerre energy objective and equilibrium system** (`laguerreEnergyObj`, `laguerreLogObj`,
   `laguerreElectrostaticEnergy`, `laguerreEquilibriumSystem`): equivalence
   (`laguerre_equilibrium_iff`) with the Sturm–Liouville zero equations from Proposition 1
   (`Eq. (6)`), and verification on every injective root family
   (`genLaguerre_roots_satisfy_equilibrium`) and on `Polynomial.genLaguerreZero α n`
   (`genLaguerreZero_satisfies_equilibrium`) for `-1 < α`.
3. **Analytic properties and global maximum attainment**: `C²` smoothness on `laguerreDomain n`,
   positivity inside `laguerreDomain n`, continuity on `closure (laguerreDomain n)`, vanishing on
   `frontier (laguerreDomain n)`, polynomial-times-exponential decay at infinity
   (`laguerreEnergyObj_le_norm_bound`), boundedness above, and existence of an interior global
   maximizer (`exists_isMaxOn_laguerreEnergyObj`).
4. **First-order characterization (`Lemma 1`)**: `fderiv_laguerreLogObj`,
   `fderiv_laguerreEnergyObj`, and equivalence between critical points in `laguerreDomain n` and
   solutions to `laguerreEquilibriumSystem α n x = 0`.
5. **Second-order strict concavity (`Lemma 2`), uniqueness punchline, and Newton Jacobian**:
   `laguerreSlicePotential`, exact Hessian formulas via `separatedHessian`, `StrictConcaveOn` for
   `laguerreLogObj α n`, `StrictConvexOn` for `laguerreElectrostaticEnergy α n`, existence and
   uniqueness of the critical point (`laguerreLogObj_critical_unique`), identification of
   `Polynomial.genLaguerreZero α n` as the unique critical point, equilibrium solution, strict
   maximizer, and strict minimizer (`genLaguerreZero_unique_critical_and_maximizer`), and
   invertibility of the Newton Jacobian (`hasFDerivAt_laguerreEquilibriumSystem`,
   `laguerreEquilibriumSystem_jacobian_invertible`).

## Source correspondence

* `body.tex`, `Laguerre Polynomials` (lines 153–189) and Section 4
  (line 213):
  - Eq. `(6)` & Proposition 1 application (lines 155–161): `laguerre_equilibrium_iff`,
    `genLaguerreZero_mem_laguerreDomain`, `genLaguerre_roots_satisfy_equilibrium`,
    `genLaguerreZero_satisfies_equilibrium`.
  - Energy objective `f` & interior maximum (lines 163–166): `laguerreDomain`, `laguerreEnergyObj`,
    `laguerreEnergyObj_pos_of_mem`, `continuousOn_laguerreEnergyObj_closure`,
    `laguerreEnergyObj_eq_zero_on_frontier`, `laguerreEnergyObj_le_norm_bound`,
    `bddAbove_laguerreEnergyObj_on_closure`, `exists_isMaxOn_laguerreEnergyObj`.
  - `Lemma 1` (lines 167–177): `laguerreLogObj`, `fderiv_laguerreLogObj`,
    `fderiv_laguerreEnergyObj`, `fderiv_laguerreLogObj_eq_zero_iff`,
    `fderiv_laguerreEnergyObj_eq_zero_iff`.
  - `Lemma 2` (lines 179–189): `laguerreSlicePotential`, `strictConcaveOn_laguerreLogObj`,
    `strictConvexOn_laguerreElectrostaticEnergy`, `fderiv_fderiv_laguerreLogObj_apply`,
    `fderiv_fderiv_laguerreElectrostaticEnergy_apply`, `laguerreLogObj_critical_unique`,
    `genLaguerreZero_unique_critical_and_maximizer`.
  - Section 4 Newton system Jacobian (line 213): `laguerreEquilibriumSystem`,
    `hasFDerivAt_laguerreEquilibriumSystem`, `laguerreEquilibriumSystem_jacobian_invertible`.

## Formalization Notes

Addresses the sign and spurious-summation erratum in the Laguerre `Lemma 2` Hessian proof
(`body.tex:184–188`): the paper writes the off-diagonal Hessian entry (`i ≠ j`) as
`-∑_{j ∈ J_k} (x_i - x_j)⁻² < 0` and claims negative definiteness from all entries being negative,
whereas the true off-diagonal Hessian entry of `ln f` is `+(x_i - x_j)⁻² > 0` and negative
definiteness of `∇² ln f` holds because `-(∇² ln f) = separatedHessian x d` (with
`d k = ((α + 1) / 2) / x k ^ 2 > 0` for `-1 < α`) is symmetric, has positive diagonal entries, and
is strictly row diagonally dominant. (The internal cross-reference slips `(3)` for `(6)` at
`body.tex:168` and swapped `(5)`/`(6)` at `body.tex:213` are also rectified.)
-/

public section

open Filter Finset Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2109_09184

section Domain

/-- The open ordered positive configuration domain `{x : Fin n → ℝ | StrictMono x ∧ ∀ k, 0 < x k}`
in `Fin n → ℝ`. -/
def laguerreDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ k : Fin n, 0 < x k}

/-- Definitional expansion of `laguerreDomain`. -/
theorem laguerreDomain_def (n : ℕ) :
    laguerreDomain n = {x | StrictMono x ∧ ∀ k : Fin n, 0 < x k} := by
  rw [laguerreDomain]

/-- Membership characterization for `laguerreDomain`. -/
@[simp, grind =]
theorem mem_laguerreDomain {n : ℕ} {x : Fin n → ℝ} :
    x ∈ laguerreDomain n ↔ StrictMono x ∧ ∀ k : Fin n, 0 < x k := by
  rw [laguerreDomain_def, mem_ofPred]

/-- `laguerreDomain n` is contained in `strictMonoSet n`. -/
theorem laguerreDomain_subset_strictMonoSet (n : ℕ) :
    laguerreDomain n ⊆ strictMonoSet n := fun _ hx ↦
  mem_strictMonoSet.mpr hx.1

/-- `laguerreDomain n` is open in `Fin n → ℝ`. -/
theorem isOpen_laguerreDomain (n : ℕ) : IsOpen (laguerreDomain n) := by
  have heq : laguerreDomain n = strictMonoSet n ∩ ⋂ k : Fin n, {x : Fin n → ℝ | 0 < x k} := by
    ext x
    simp only [mem_laguerreDomain, mem_inter_iff, mem_strictMonoSet, mem_iInter, mem_ofPred]
  rw [heq]
  exact (isOpen_strictMonoSet n).inter
    (isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_apply k))

/-- `laguerreDomain n` is convex in `Fin n → ℝ`. -/
theorem convex_laguerreDomain (n : ℕ) : Convex ℝ (laguerreDomain n) := by
  have hpos : Convex ℝ {x : Fin n → ℝ | ∀ k : Fin n, 0 < x k} := by
    intro x hx y hy a b ha hb hab k
    rcases eq_or_lt_of_le ha with rfl | ha0
    · rw [zero_add] at hab
      subst hab
      simp [hy k]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hx k, hy k]
  have heq : laguerreDomain n = strictMonoSet n ∩ {x : Fin n → ℝ | ∀ k : Fin n, 0 < x k} := by
    ext x
    simp only [mem_laguerreDomain, mem_inter_iff, mem_strictMonoSet, mem_ofPred]
  rw [heq]
  exact (convex_strictMonoSet n).inter hpos

/-- `laguerreDomain n` is nonempty for every `n : ℕ`, witnessed by `k ↦ (k : ℝ) + 1`. -/
theorem nonempty_laguerreDomain (n : ℕ) : (laguerreDomain n).Nonempty :=
  ⟨fun k : Fin n ↦ (k.val : ℝ) + 1,
    ⟨fun i j hij ↦ by
      have h : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      linarith, fun _ ↦ by positivity⟩⟩

/-- Closure characterization: `closure (laguerreDomain n) = {x | Monotone x ∧ ∀ k, 0 ≤ x k}`. -/
theorem closure_laguerreDomain (n : ℕ) :
    closure (laguerreDomain n) = {x : Fin n → ℝ | Monotone x ∧ ∀ k : Fin n, 0 ≤ x k} := by
  refine subset_antisymm ?_ ?_
  · have hclosed : IsClosed {x : Fin n → ℝ | Monotone x ∧ ∀ k : Fin n, 0 ≤ x k} := by
      have heq : {x : Fin n → ℝ | Monotone x ∧ ∀ k : Fin n, 0 ≤ x k} =
          {x : Fin n → ℝ | Monotone x} ∩ ⋂ k : Fin n, {x : Fin n → ℝ | 0 ≤ x k} := by
        ext x
        simp only [mem_ofPred, mem_inter_iff, mem_iInter]
      rw [heq, ← closure_strictMonoSet n]
      exact isClosed_closure.inter
        (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    exact closure_minimal (fun _ hx ↦ ⟨hx.1.monotone, fun k ↦ (hx.2 k).le⟩) hclosed
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * ((n : ℝ) + 1))
    have hδpos : 0 < δ := by positivity
    let y : Fin n → ℝ := fun k ↦ x k + δ * ((k.val : ℝ) + 1)
    have hy : y ∈ laguerreDomain n := by
      refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
      · have h1 : x i ≤ x j := hx.1 hij.le
        have h2 : (i.val : ℝ) + 1 < (j.val : ℝ) + 1 := by
          have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
          linarith
        dsimp only [y]
        nlinarith
      · dsimp only [y]
        have h0 : 0 ≤ x k := hx.2 k
        positivity
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2)).mpr ?_)
      (half_lt_self hε)
    intro k
    rw [Pi.sub_apply, Real.norm_eq_abs,
      show x k - y k = -(δ * ((k.val : ℝ) + 1)) by dsimp [y]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have hlt : k.val < n := k.isLt
      have : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
      linarith
    calc
      δ * ((k.val : ℝ) + 1) ≤ δ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hk hδpos.le
      _ = ε / 2 := by dsimp [δ]; field_simp

end Domain

section Objectives

/-- The generalized Laguerre energy objective function on `Fin n → ℝ`:
`(∏ i < j, (x j - x i)) * (∏ k, x k ^ ((α + 1) / 2)) * Real.exp (-(1 / 2) * ∑ k, x k)`. -/
noncomputable def laguerreEnergyObj (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
    (∏ k : Fin n, x k ^ ((α + 1) / 2)) *
    Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k)

/-- Definitional expansion of `laguerreEnergyObj`. -/
theorem laguerreEnergyObj_def (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreEnergyObj α n x =
      (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
        (∏ k : Fin n, x k ^ ((α + 1) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k) := by
  rw [laguerreEnergyObj]

/-- The logarithmic generalized Laguerre objective function on `Fin n → ℝ`:
`logRepulsionSum x + ∑ k, ((α + 1) / 2) * Real.log (x k) - (1 / 2) * ∑ k, x k`. -/
noncomputable def laguerreLogObj (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  logRepulsionSum x + ∑ k : Fin n, ((α + 1) / 2) * Real.log (x k) -
    (1 / 2 : ℝ) * ∑ k : Fin n, x k

/-- Definitional expansion of `laguerreLogObj`. -/
theorem laguerreLogObj_def (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreLogObj α n x =
      logRepulsionSum x + ∑ k : Fin n, ((α + 1) / 2) * Real.log (x k) -
        (1 / 2 : ℝ) * ∑ k : Fin n, x k := by
  rw [laguerreLogObj]

/-- The generalized Laguerre electrostatic energy `-laguerreLogObj α n x`. -/
noncomputable def laguerreElectrostaticEnergy (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  -laguerreLogObj α n x

/-- Definitional expansion of `laguerreElectrostaticEnergy`. -/
theorem laguerreElectrostaticEnergy_def (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreElectrostaticEnergy α n x = -laguerreLogObj α n x := by
  rw [laguerreElectrostaticEnergy]

/-- The generalized Laguerre equilibrium nonlinear system on `Fin n → ℝ`:
`k ↦ (∑ j ∈ Finset.univ.erase k, 1 / (x k - x j)) + ((α + 1) / 2) / x k - 1 / 2`. -/
noncomputable def laguerreEquilibriumSystem (α : ℝ) (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ j ∈ univ.erase k, 1 / (x k - x j)) + ((α + 1) / 2) / x k - 1 / 2

/-- Definitional expansion of `laguerreEquilibriumSystem`. -/
theorem laguerreEquilibriumSystem_def (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreEquilibriumSystem α n x = fun k ↦
      (∑ j ∈ univ.erase k, 1 / (x k - x j)) + ((α + 1) / 2) / x k - 1 / 2 := by
  funext k
  rw [laguerreEquilibriumSystem]

/-- Coordinate evaluation of `laguerreEquilibriumSystem α n x k`. -/
@[simp, grind =]
theorem laguerreEquilibriumSystem_apply (α : ℝ) (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    laguerreEquilibriumSystem α n x k =
      (∑ j ∈ univ.erase k, 1 / (x k - x j)) + ((α + 1) / 2) / x k - 1 / 2 := by
  rw [laguerreEquilibriumSystem]

end Objectives

section Equilibrium

/-- Algebraic equivalence between the Sturm–Liouville equilibrium equation for generalized Laguerre
polynomials and `laguerreEquilibriumSystem α n x k = 0` when all coordinates are positive. -/
theorem laguerre_equilibrium_iff (α : ℝ) {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k)
    (k : Fin n) :
    2 * ∑ j ∈ univ.erase k, x k / (x k - x j) + α + 1 - x k = 0 ↔
      laguerreEquilibriumSystem α n x k = 0 := by
  have hxk : x k ≠ 0 := (hx k).ne'
  have hsum : ∑ j ∈ univ.erase k, 2 * x k * (1 / (x k - x j)) =
      2 * ∑ j ∈ univ.erase k, x k / (x k - x j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ by ring
  have hid : 2 * ∑ j ∈ univ.erase k, x k / (x k - x j) + α + 1 - x k =
      2 * x k * laguerreEquilibriumSystem α n x k := by
    rw [laguerreEquilibriumSystem_apply, mul_sub, mul_add]
    conv_rhs => rw [mul_sum]
    rw [hsum]
    field_simp [hxk]
    ring
  rw [hid, mul_eq_zero]
  exact or_iff_right (mul_ne_zero two_ne_zero hxk)

/-- For `-1 < α`, the ordered zeros `Polynomial.genLaguerreZero α n` lie in `laguerreDomain n`. -/
theorem genLaguerreZero_mem_laguerreDomain {α : ℝ} (hα : -1 < α) (n : ℕ) :
    genLaguerreZero α n ∈ laguerreDomain n :=
  mem_laguerreDomain.mpr ⟨strictMono_genLaguerreZero hα n, genLaguerreZero_pos hα n⟩

/-- For `-1 < α`, any injective family `x : Fin n → ℝ` of roots of `Polynomial.genLaguerre ℝ α n`
solves `laguerreEquilibriumSystem α n x = 0`. -/
theorem genLaguerre_roots_satisfy_equilibrium {α : ℝ} (hα : -1 < α) {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, (genLaguerre ℝ α n).eval (x i) = 0) :
    laguerreEquilibriumSystem α n x = 0 := by
  funext k
  have hxpos : ∀ i, 0 < x i := fun i ↦
    pos_of_mem_roots_genLaguerre hα n
      ((mem_roots (genLaguerre_ne_zero ℝ α n)).mpr (hroot i))
  have hode : (C (0 : ℝ) * X ^ 2 + C 1 * X + C 0) *
        (genLaguerre ℝ α n).derivative.derivative +
      (C (-1 : ℝ) * X + C (α + 1)) * (genLaguerre ℝ α n).derivative +
      C (n : ℝ) * genLaguerre ℝ α n = 0 := by
    have h := genLaguerre_ode ℝ α n
    simp only [map_zero, zero_mul, map_one, one_mul, zero_add, add_zero, map_neg, neg_mul]
    rw [← h]
    ring
  have hprop := sturmLiouville_zeros_eq_of_roots (natDegree_genLaguerre ℝ α n) hx hroot
    0 1 0 (-1) (α + 1) n hode k
  have hclean : 2 * ∑ j ∈ univ.erase k, x k / (x k - x j) + α + 1 - x k = 0 := by
    have hsimp : (∑ j ∈ univ.erase k, (0 * x k ^ 2 + 1 * x k + 0) / (x k - x j)) =
        ∑ j ∈ univ.erase k, x k / (x k - x j) :=
      sum_congr rfl fun j _ ↦ by ring
    rw [hsimp] at hprop
    linarith
  exact (laguerre_equilibrium_iff α hxpos k).mp hclean

/-- For `-1 < α`, `Polynomial.genLaguerreZero α n` solves `laguerreEquilibriumSystem α n x = 0`. -/
theorem genLaguerreZero_satisfies_equilibrium {α : ℝ} (hα : -1 < α) (n : ℕ) :
    laguerreEquilibriumSystem α n (genLaguerreZero α n) = 0 :=
  genLaguerre_roots_satisfy_equilibrium hα (strictMono_genLaguerreZero hα n).injective
    (eval_genLaguerreZero hα n)

end Equilibrium

section GlobalMaximum

private lemma sum_card_filter_lt_eq (n : ℕ) :
    ((∑ i : Fin n, (univ.filter (i < ·)).card : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hcard : 2 * ∑ i : Fin n, (univ.filter (i < ·)).card = n * (n - 1) := by
    have hsum : ∀ i : Fin n, (univ.filter (i < ·)).card = n - 1 - i.val := fun i ↦ by
      have hbij : (univ.filter (i < ·)).card = (Finset.Ioo i.val n).card := by
        refine card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · exact Finset.mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
        · intro m hm
          obtain ⟨him, hmn⟩ := Finset.mem_Ioo.mp hm
          exact ⟨⟨m, hmn⟩, mem_filter.mpr ⟨mem_univ _, him⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]
      omega
    simp_rw [hsum]
    clear hsum
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun k ↦ m - k) (m + 1),
        show (∑ k ∈ range (m + 1), (m - k)) = ∑ k ∈ range (m + 1), (m + 1 - 1 - k) from rfl,
        Finset.sum_range_reflect (fun k ↦ k) (m + 1), mul_comm 2,
        Finset.sum_range_id_mul_two]
      simp only [Nat.add_sub_cancel]
  have hcast : ((2 * ∑ i : Fin n, (univ.filter (i < ·)).card : ℕ) : ℝ) =
      ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hcard
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel] at hcast
    push_cast at hcast ⊢
    linarith

/-- On `laguerreDomain n`, `laguerreEnergyObj α n` is strictly positive. -/
theorem laguerreEnergyObj_pos_of_mem (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) : 0 < laguerreEnergyObj α n x := by
  rw [laguerreEnergyObj_def]
  have h1 : 0 < ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i) :=
    prod_pos fun i _ ↦ prod_pos fun j hj ↦ sub_pos.mpr (hx.1 (mem_filter.mp hj).2)
  have h2 : 0 < ∏ k : Fin n, x k ^ ((α + 1) / 2) :=
    prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hx.2 k) _
  exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)

/-- On `laguerreDomain n`, `laguerreEnergyObj α n x = Real.exp (laguerreLogObj α n x)`. -/
theorem laguerreEnergyObj_eq_exp_laguerreLogObj (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    laguerreEnergyObj α n x = Real.exp (laguerreLogObj α n x) := by
  rw [laguerreEnergyObj_def, laguerreLogObj_def, logRepulsionSum_def, sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 2
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_sum]
    refine prod_congr rfl fun j hj ↦ ?_
    exact (Real.exp_log (sub_pos.mpr (hx.1 (mem_filter.mp hj).2))).symm
  · refine prod_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_def_of_pos (hx.2 k), mul_comm]
  · ring_nf

/-- On `laguerreDomain n`, `Real.log (laguerreEnergyObj α n x) = laguerreLogObj α n x`. -/
theorem log_laguerreEnergyObj_eq (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    Real.log (laguerreEnergyObj α n x) = laguerreLogObj α n x := by
  rw [laguerreEnergyObj_eq_exp_laguerreLogObj α hx, Real.log_exp]

/-- `laguerreLogObj α n` is `C²` on `laguerreDomain n`. -/
theorem contDiffOn_laguerreLogObj (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (laguerreLogObj α n) (laguerreDomain n) := by
  intro x hx
  have h1 : ContDiffAt ℝ 2 (logRepulsionSum (n := n)) x :=
    (contDiffOn_logRepulsionSum n).contDiffAt
      ((isOpen_strictMonoSet n).mem_nhds (laguerreDomain_subset_strictMonoSet n hx))
  have h2 : ContDiffAt ℝ 2
      (fun y : Fin n → ℝ ↦ ∑ k : Fin n, ((α + 1) / 2) * Real.log (y k)) x :=
    ContDiffAt.sum fun k _ ↦ by
      have hk : x k ≠ 0 := (hx.2 k).ne'
      have hproj : ContDiffAt ℝ 2 (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) x :=
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
      exact contDiffAt_const.mul (hproj.log hk)
  have h3 : ContDiffAt ℝ 2 (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, y k) x :=
    (contDiffAt_const.mul (ContDiffAt.sum fun k _ ↦
      (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt))
  exact ((h1.add h2).sub h3).contDiffWithinAt

/-- `laguerreEnergyObj α n` is `C²` on `laguerreDomain n`. -/
theorem contDiffOn_laguerreEnergyObj (α : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (laguerreEnergyObj α n) (laguerreDomain n) := by
  refine (Real.contDiff_exp.comp_contDiffOn (contDiffOn_laguerreLogObj α n)).congr ?_
  intro x hx
  exact laguerreEnergyObj_eq_exp_laguerreLogObj α hx

/-- For `-1 < α`, `laguerreEnergyObj α n` is continuous on `closure (laguerreDomain n)`. -/
theorem continuousOn_laguerreEnergyObj_closure {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (laguerreEnergyObj α n) (closure (laguerreDomain n)) := by
  have hp : 0 < (α + 1) / 2 := by linarith
  have hcont : Continuous (laguerreEnergyObj α n) := by
    have h1 : Continuous (fun x : Fin n → ℝ ↦
        ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) :=
      continuous_finsetProd _ fun i _ ↦
        continuous_finsetProd _ fun j _ ↦ (continuous_apply j).sub (continuous_apply i)
    have h2 : Continuous (fun x : Fin n → ℝ ↦ ∏ k : Fin n, x k ^ ((α + 1) / 2)) :=
      continuous_finsetProd _ fun k _ ↦
        (continuous_apply k).rpow_const fun _ ↦ Or.inr hp.le
    have h3 : Continuous (fun x : Fin n → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_apply k))
    rw [show laguerreEnergyObj α n =
        (fun x ↦ (∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i)) *
          (∏ k : Fin n, x k ^ ((α + 1) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k)) by
      funext x; rw [laguerreEnergyObj_def]]
    exact (h1.mul h2).mul h3
  exact hcont.continuousOn

/-- For `-1 < α`, `laguerreEnergyObj α n` vanishes identically on `frontier (laguerreDomain n)`. -/
theorem laguerreEnergyObj_eq_zero_on_frontier {α : ℝ} (hα : -1 < α) (n : ℕ)
    {x : Fin n → ℝ} (hx : x ∈ frontier (laguerreDomain n)) :
    laguerreEnergyObj α n x = 0 := by
  have hcl : Monotone x ∧ ∀ k : Fin n, 0 ≤ x k := by
    have hx1 : x ∈ closure (laguerreDomain n) := hx.1
    rwa [closure_laguerreDomain n, mem_ofPred] at hx1
  have hnot : ¬ (StrictMono x ∧ ∀ k : Fin n, 0 < x k) := by
    rw [← mem_laguerreDomain, ← (isOpen_laguerreDomain n).interior_eq]
    exact hx.2
  rw [laguerreEnergyObj_def]
  by_cases hmono : StrictMono x
  · have hnotpos : ¬ ∀ k : Fin n, 0 < x k := fun hk ↦ hnot ⟨hmono, hk⟩
    push Not at hnotpos
    obtain ⟨k, hk⟩ := hnotpos
    have hxk0 : x k = 0 := le_antisymm hk (hcl.2 k)
    have hpne : (α + 1) / 2 ≠ 0 := by linarith
    have hprod0 : ∏ m : Fin n, x m ^ ((α + 1) / 2) = 0 :=
      prod_eq_zero (mem_univ k) (by rw [hxk0, Real.zero_rpow hpne])
    rw [hprod0, mul_zero, zero_mul]
  · simp only [StrictMono] at hmono
    push Not at hmono
    obtain ⟨i, j, hij, hle⟩ := hmono
    have heq : x j - x i = 0 := sub_eq_zero.mpr (le_antisymm hle (hcl.1 hij.le))
    have hj_mem : j ∈ univ.filter (i < ·) := mem_filter.mpr ⟨mem_univ j, hij⟩
    have hinner : ∏ m ∈ univ.filter (i < ·), (x m - x i) = 0 :=
      prod_eq_zero hj_mem heq
    have houter : ∏ a : Fin n, ∏ m ∈ univ.filter (a < ·), (x m - x a) = 0 :=
      prod_eq_zero (mem_univ i) hinner
    rw [houter, zero_mul, zero_mul]

/-- For `-1 < α`, on `closure (laguerreDomain n)`, `laguerreEnergyObj α n x` is nonnegative and
bounded above by `‖x‖ ^ (n * (n - 1) / 2 + n * ((α + 1) / 2)) * Real.exp (-(1 / 2) * ‖x‖)`. -/
theorem laguerreEnergyObj_le_norm_bound {α : ℝ} (hα : -1 < α) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closure (laguerreDomain n)) :
    0 ≤ laguerreEnergyObj α n x ∧
      laguerreEnergyObj α n x ≤
        ‖x‖ ^ ((n : ℝ) * ((n : ℝ) - 1) / 2 + (n : ℝ) * ((α + 1) / 2)) *
          Real.exp (-(1 / 2 : ℝ) * ‖x‖) := by
  rw [closure_laguerreDomain n, mem_ofPred] at hx
  have hp : 0 < (α + 1) / 2 := by linarith
  have h1_nonneg : 0 ≤ ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i) :=
    prod_nonneg fun i _ ↦ prod_nonneg fun j hj ↦ sub_nonneg.mpr (hx.1 (mem_filter.mp hj).2.le)
  have h2_nonneg : 0 ≤ ∏ k : Fin n, x k ^ ((α + 1) / 2) :=
    prod_nonneg fun k _ ↦ Real.rpow_nonneg (hx.2 k) _
  have hnonneg : 0 ≤ laguerreEnergyObj α n x := by
    rw [laguerreEnergyObj_def]
    exact mul_nonneg (mul_nonneg h1_nonneg h2_nonneg) (Real.exp_pos _).le
  refine ⟨hnonneg, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg x) with hnorm0 | hnorm_pos
  · have hx0 : x = 0 := norm_eq_zero.mp hnorm0.symm
    cases n with
    | zero =>
      simp [laguerreEnergyObj_def, ← hnorm0]
    | succ m =>
      have hprod0 : ∏ k : Fin (m + 1), x k ^ ((α + 1) / 2) = 0 :=
        prod_eq_zero (mem_univ 0) (by simp [hx0, Real.zero_rpow hp.ne'])
      have hval0 : laguerreEnergyObj α (m + 1) x = 0 := by
        rw [laguerreEnergyObj_def, hprod0, mul_zero, zero_mul]
      rw [hval0]
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (Real.exp_pos _).le
  · have h1_le : ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i) ≤
        ‖x‖ ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      have hprod_le : ∏ i : Fin n, ∏ j ∈ univ.filter (i < ·), (x j - x i) ≤
          ∏ i : Fin n, ∏ _j ∈ univ.filter (i < ·), ‖x‖ := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ prod_nonneg fun j hj ↦
          sub_nonneg.mpr (hx.1 (mem_filter.mp hj).2.le)) fun i _ ↦ ?_
        refine Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (hx.1 (mem_filter.mp hj).2.le))
          fun j hj ↦ ?_
        have hxj : x j ≤ ‖x‖ := by
          have := norm_le_pi_norm x j
          rwa [Real.norm_eq_abs, abs_of_nonneg (hx.2 j)] at this
        linarith [hx.2 i]
      refine hprod_le.trans_eq ?_
      simp only [Finset.prod_const]
      rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast, sum_card_filter_lt_eq]
    have h2_le : ∏ k : Fin n, x k ^ ((α + 1) / 2) ≤ ‖x‖ ^ ((n : ℝ) * ((α + 1) / 2)) := by
      have hprod_le : ∏ k : Fin n, x k ^ ((α + 1) / 2) ≤
          ∏ _k : Fin n, ‖x‖ ^ ((α + 1) / 2) := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (hx.2 k) _) fun k _ ↦ ?_
        have hxk : x k ≤ ‖x‖ := by
          have := norm_le_pi_norm x k
          rwa [Real.norm_eq_abs, abs_of_nonneg (hx.2 k)] at this
        exact Real.rpow_le_rpow (hx.2 k) hxk hp.le
      refine hprod_le.trans_eq ?_
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg x), mul_comm]
    have hnorm_le_sum : ‖x‖ ≤ ∑ k : Fin n, x k := by
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun k _ ↦ hx.2 k)).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.2 k)]
      exact single_le_sum (fun i _ ↦ hx.2 i) (mem_univ k)
    have h3_le : Real.exp (-(1 / 2 : ℝ) * ∑ k : Fin n, x k) ≤
        Real.exp (-(1 / 2 : ℝ) * ‖x‖) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [laguerreEnergyObj_def, Real.rpow_add hnorm_pos]
    exact mul_le_mul (mul_le_mul h1_le h2_le h2_nonneg (Real.rpow_nonneg (norm_nonneg x) _))
      h3_le (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _)
        (Real.rpow_nonneg (norm_nonneg x) _))

private lemma exists_radius_laguerreEnergyObj_lt {α : ℝ} (hα : -1 < α) (n : ℕ) :
    let y₀ : Fin n → ℝ := fun k ↦ (k.val : ℝ) + 1
    ∃ R : ℝ, ‖y₀‖ ≤ R ∧ ∀ x ∈ closure (laguerreDomain n), R < ‖x‖ →
      laguerreEnergyObj α n x < laguerreEnergyObj α n y₀ := by
  intro y₀
  have hy₀_mem : y₀ ∈ laguerreDomain n :=
    mem_laguerreDomain.mpr ⟨fun i j hij ↦ by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [y₀]; linarith, fun _ ↦ by positivity⟩
  have hy₀_pos : 0 < laguerreEnergyObj α n y₀ := laguerreEnergyObj_pos_of_mem α hy₀_mem
  let p : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2 + (n : ℝ) * ((α + 1) / 2)
  have hlim : Tendsto (fun t : ℝ ↦ t ^ p * Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) := by
    simpa [p] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (1 / 2 : ℝ) (by norm_num)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hy₀_pos))
  refine ⟨max R₀ ‖y₀‖, le_max_right _ _, fun x hx hRx ↦ ?_⟩
  have hbd := (laguerreEnergyObj_le_norm_bound hα hx).2
  have hlt := hR₀ ‖x‖ ((le_max_left R₀ ‖y₀‖).trans hRx.le)
  exact hbd.trans_lt hlt

/-- For `-1 < α`, `laguerreEnergyObj α n` is bounded above on `closure (laguerreDomain n)`. -/
theorem bddAbove_laguerreEnergyObj_on_closure {α : ℝ} (hα : -1 < α) (n : ℕ) :
    BddAbove (laguerreEnergyObj α n '' closure (laguerreDomain n)) := by
  obtain ⟨R, hRy, hR⟩ := exists_radius_laguerreEnergyObj_lt hα n
  let y₀ : Fin n → ℝ := fun k ↦ (k.val : ℝ) + 1
  have hy₀_mem : y₀ ∈ laguerreDomain n :=
    mem_laguerreDomain.mpr ⟨fun i j hij ↦ by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [y₀]; linarith, fun _ ↦ by positivity⟩
  let K : Set (Fin n → ℝ) := closure (laguerreDomain n) ∩ Metric.closedBall 0 R
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hK_ne : K.Nonempty := ⟨y₀, subset_closure hy₀_mem, Metric.mem_closedBall.mpr (by simpa)⟩
  obtain ⟨x₀, _, hx₀max⟩ := hK_cpt.exists_isMaxOn hK_ne
    ((continuousOn_laguerreEnergyObj_closure hα n).mono inter_subset_left)
  refine ⟨laguerreEnergyObj α n x₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxR : ‖x‖ ≤ R
  · exact hx₀max ⟨hx, Metric.mem_closedBall.mpr (by simpa)⟩
  · have hlt := hR x hx (lt_of_not_ge hxR)
    have hy₀_le : laguerreEnergyObj α n y₀ ≤ laguerreEnergyObj α n x₀ :=
      hx₀max ⟨subset_closure hy₀_mem, Metric.mem_closedBall.mpr (by simpa)⟩
    exact hlt.le.trans hy₀_le

/-- For `-1 < α`, `laguerreEnergyObj α n` attains a global maximum on `closure (laguerreDomain n)`
at an interior point `x ∈ laguerreDomain n`, satisfying `fderiv ℝ (laguerreEnergyObj α n) x = 0`.
-/
theorem exists_isMaxOn_laguerreEnergyObj {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃ x ∈ laguerreDomain n,
      IsMaxOn (laguerreEnergyObj α n) (closure (laguerreDomain n)) x ∧
        fderiv ℝ (laguerreEnergyObj α n) x = 0 := by
  obtain ⟨R, hRy, hR⟩ := exists_radius_laguerreEnergyObj_lt hα n
  let y₀ : Fin n → ℝ := fun k ↦ (k.val : ℝ) + 1
  have hy₀_mem : y₀ ∈ laguerreDomain n :=
    mem_laguerreDomain.mpr ⟨fun i j hij ↦ by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [y₀]; linarith, fun _ ↦ by positivity⟩
  let K : Set (Fin n → ℝ) := closure (laguerreDomain n) ∩ Metric.closedBall 0 R
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 R).inter_left isClosed_closure
  have hK_ne : K.Nonempty := ⟨y₀, subset_closure hy₀_mem, Metric.mem_closedBall.mpr (by simpa)⟩
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_cpt.exists_isMaxOn hK_ne
    ((continuousOn_laguerreEnergyObj_closure hα n).mono inter_subset_left)
  have hx₀_global : IsMaxOn (laguerreEnergyObj α n) (closure (laguerreDomain n)) x₀ := by
    intro x hx
    by_cases hxR : ‖x‖ ≤ R
    · exact hx₀max ⟨hx, Metric.mem_closedBall.mpr (by simpa)⟩
    · have hlt := hR x hx (lt_of_not_ge hxR)
      have hy₀_le : laguerreEnergyObj α n y₀ ≤ laguerreEnergyObj α n x₀ :=
        hx₀max ⟨subset_closure hy₀_mem, Metric.mem_closedBall.mpr (by simpa)⟩
      exact hlt.le.trans hy₀_le
  have hx₀_dom : x₀ ∈ laguerreDomain n := by
    by_contra hx₀_not
    have hx₀_fr : x₀ ∈ frontier (laguerreDomain n) :=
      ⟨hx₀K.1, by rwa [(isOpen_laguerreDomain n).interior_eq]⟩
    have h0 := laguerreEnergyObj_eq_zero_on_frontier hα n hx₀_fr
    have hy₀_le : laguerreEnergyObj α n y₀ ≤ laguerreEnergyObj α n x₀ :=
      hx₀_global (subset_closure hy₀_mem)
    linarith [laguerreEnergyObj_pos_of_mem α hy₀_mem]
  have hloc : IsLocalMax (laguerreEnergyObj α n) x₀ :=
    hx₀_global.isLocalMax (mem_nhds_iff.mpr ⟨laguerreDomain n, subset_closure,
      isOpen_laguerreDomain n, hx₀_dom⟩)
  exact ⟨x₀, hx₀_dom, hx₀_global, hloc.fderiv_eq_zero⟩

end GlobalMaximum

section FirstOrderCritical

/-- Explicit Fréchet derivative of `laguerreLogObj α n` at `x ∈ laguerreDomain n`. -/
theorem fderiv_laguerreLogObj (α : ℝ) {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ laguerreDomain n) :
    fderiv ℝ (laguerreLogObj α n) x =
      ∑ k : Fin n, laguerreEquilibriumSystem α n x k •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
  have h1 := hasFDerivAt_logRepulsionSum (laguerreDomain_subset_strictMonoSet n hx)
  have h2 : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ k : Fin n, ((α + 1) / 2) * Real.log (y k))
      (∑ k : Fin n, (((α + 1) / 2) / x k) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hlog := ((Real.hasDerivAt_log (hx.2 k).ne').const_mul ((α + 1) / 2)).comp_hasFDerivAt x
      (hasFDerivAt_apply (𝕜 := ℝ) k x)
    refine hlog.congr_fderiv ?_
    ext v
    simp [div_eq_mul_inv]
  have h3 : HasFDerivAt (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * ∑ k : Fin n, y k)
      (∑ k : Fin n, (1 / 2 : ℝ) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ k : Fin n, (1 / 2 : ℝ) * y k)
        (∑ k : Fin n, (1 / 2 : ℝ) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      exact ((hasDerivAt_id (x k)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) k x) |>.congr_fderiv (by ext v; simp)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [mul_sum]
  have htot := (h1.fun_add h2).fun_sub h3
  rw [show laguerreLogObj α n = fun y ↦ logRepulsionSum y +
      (∑ k : Fin n, ((α + 1) / 2) * Real.log (y k)) -
      (1 / 2 : ℝ) * ∑ k : Fin n, y k by funext y; rw [laguerreLogObj_def]]
  rw [htot.fderiv, repulsionGrad_def, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← add_smul, ← sub_smul, laguerreEquilibriumSystem_apply]
  congr 1
  simp only [one_div]

/-- Explicit Fréchet derivative of `laguerreEnergyObj α n` at `x ∈ laguerreDomain n`. -/
theorem fderiv_laguerreEnergyObj (α : ℝ) {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ laguerreDomain n) :
    fderiv ℝ (laguerreEnergyObj α n) x =
      laguerreEnergyObj α n x • fderiv ℝ (laguerreLogObj α n) x := by
  have hev : laguerreEnergyObj α n =ᶠ[𝓝 x] fun y ↦ Real.exp (laguerreLogObj α n y) := by
    filter_upwards [(isOpen_laguerreDomain n).mem_nhds hx] with y hy
    exact laguerreEnergyObj_eq_exp_laguerreLogObj α hy
  have hdiff_log : DifferentiableAt ℝ (laguerreLogObj α n) x :=
    ((contDiffOn_laguerreLogObj α n).contDiffAt
      ((isOpen_laguerreDomain n).mem_nhds hx)).differentiableAt (by norm_num)
  have hexp : HasFDerivAt (fun y ↦ Real.exp (laguerreLogObj α n y))
      (Real.exp (laguerreLogObj α n x) • fderiv ℝ (laguerreLogObj α n) x) x :=
    (Real.hasDerivAt_exp (laguerreLogObj α n x)).comp_hasFDerivAt x hdiff_log.hasFDerivAt
  rw [hev.fderiv_eq, hexp.fderiv, ← laguerreEnergyObj_eq_exp_laguerreLogObj α hx]

/-- On `laguerreDomain n`, `x` is a critical point of `laguerreLogObj α n` if and only if
`laguerreEquilibriumSystem α n x = 0`. -/
theorem fderiv_laguerreLogObj_eq_zero_iff (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    fderiv ℝ (laguerreLogObj α n) x = 0 ↔ laguerreEquilibriumSystem α n x = 0 := by
  rw [fderiv_laguerreLogObj α hx]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by simp only [h, Pi.zero_apply, zero_smul,
    sum_const_zero]⟩
  simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single k 1)

/-- On `laguerreDomain n`, `x` is a critical point of `laguerreEnergyObj α n` if and only if
`laguerreEquilibriumSystem α n x = 0`. -/
theorem fderiv_laguerreEnergyObj_eq_zero_iff (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    fderiv ℝ (laguerreEnergyObj α n) x = 0 ↔ laguerreEquilibriumSystem α n x = 0 := by
  rw [fderiv_laguerreEnergyObj α hx, smul_eq_zero,
    or_iff_right (laguerreEnergyObj_pos_of_mem α hx).ne',
    fderiv_laguerreLogObj_eq_zero_iff α hx]

end FirstOrderCritical

section ConcavityAndJacobian

/-- One-dimensional external potential slice for the generalized Laguerre electrostatic energy:
`t ↦ (1 / 2) * t - ((α + 1) / 2) * Real.log t`. -/
noncomputable def laguerreSlicePotential (α t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t - ((α + 1) / 2) * Real.log t

/-- Definitional expansion of `laguerreSlicePotential`. -/
theorem laguerreSlicePotential_def (α t : ℝ) :
    laguerreSlicePotential α t = (1 / 2 : ℝ) * t - ((α + 1) / 2) * Real.log t := by
  rw [laguerreSlicePotential]

/-- Decomposition of `laguerreElectrostaticEnergy α n` into logarithmic repulsion plus separated
one-dimensional external potentials `laguerreSlicePotential α`. -/
theorem laguerreElectrostaticEnergy_eq_separated (α : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    laguerreElectrostaticEnergy α n x =
      -logRepulsionSum x + ∑ k : Fin n, laguerreSlicePotential α (x k) := by
  rw [laguerreElectrostaticEnergy_def, laguerreLogObj_def]
  simp_rw [laguerreSlicePotential_def, sum_sub_distrib, ← mul_sum]
  ring

private lemma contDiffAt_laguerreSlicePotential (α : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (laguerreSlicePotential α) t := by
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 / 2 : ℝ) * s) t :=
    contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ ((α + 1) / 2) * Real.log s) t :=
    contDiffAt_const.mul (contDiffAt_id.log ht.ne')
  change ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 / 2 : ℝ) * s - ((α + 1) / 2) * Real.log s) t
  exact h1.sub h2

private lemma secondDeriv_laguerreSlicePotential (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (laguerreSlicePotential α)) t = ((α + 1) / 2) / t ^ 2 := by
  have hev : deriv (laguerreSlicePotential α) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (1 / 2 : ℝ) - ((α + 1) / 2) * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u - ((α + 1) / 2) * Real.log u)
        ((1 / 2 : ℝ) - ((α + 1) / 2) * s⁻¹) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ ((α + 1) / 2) * Real.log u) (((α + 1) / 2) * s⁻¹) s :=
        (Real.hasDerivAt_log hs.ne').const_mul ((α + 1) / 2)
      exact h1.sub h2
    have hd' : HasDerivAt (laguerreSlicePotential α) ((1 / 2 : ℝ) - ((α + 1) / 2) * s⁻¹) s := by
      convert hd using 1
      funext u
      rw [laguerreSlicePotential_def]
    exact hd'.deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) - ((α + 1) / 2) * s⁻¹)
      (((α + 1) / 2) / t ^ 2) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hmul := (hinv.const_mul ((α + 1) / 2)).const_sub (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    ring
  rw [hev.deriv_eq, hd2.deriv]

/-- Fréchet derivative of `laguerreEquilibriumSystem α n` at `x ∈ laguerreDomain n`, given by
`-separatedHessian x (fun k ↦ ((α + 1) / 2) / x k ^ 2)`. -/
theorem hasFDerivAt_laguerreEquilibriumSystem (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    HasFDerivAt (laguerreEquilibriumSystem α n)
      (-separatedHessian x
        (fun k ↦ ((α + 1) / 2) / x k ^ 2)).mulVecLin.toContinuousLinearMap x := by
  let d : Fin n → ℝ := fun k ↦ ((α + 1) / 2) / x k ^ 2
  let J : Matrix (Fin n) (Fin n) ℝ := -separatedHessian x d
  let D : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun k ↦
    (∑ j ∈ univ.erase k, -((x k - x j) ^ 2)⁻¹ •
      ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
        (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))) -
    d k • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)
  have hpi : HasFDerivAt (laguerreEquilibriumSystem α n) (ContinuousLinearMap.pi D) x := by
    refine hasFDerivAt_pi'' fun k ↦ ?_
    have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j ∈ univ.erase k, 1 / (y k - y j))
        (∑ j ∈ univ.erase k, -((x k - x j) ^ 2)⁻¹ •
          ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
            (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
      simp_rw [one_div]
      refine HasFDerivAt.fun_sum fun j hj ↦ ?_
      have hkj : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.1.injective.ne (mem_erase.mp hj).1.symm)
      have hsub : HasFDerivAt (fun y : Fin n → ℝ ↦ y k - y j)
          ((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) -
            (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
        (hasFDerivAt_apply k x).sub (hasFDerivAt_apply j x)
      exact ((hasDerivAt_inv hkj).comp_hasFDerivAt x hsub).congr_fderiv (by simp)
    have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ ((α + 1) / 2) / y k)
        (-(d k) • (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
      have hxk : x k ≠ 0 := (hx.2 k).ne'
      have hinv := ((hasDerivAt_inv hxk).const_mul ((α + 1) / 2)).comp_hasFDerivAt x
        (hasFDerivAt_apply (𝕜 := ℝ) k x)
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
      · simp [div_eq_mul_inv]
      · ext v
        simp only [d, ContinuousLinearMap.proj_apply, neg_smul, neg_apply, smul_apply, smul_eq_mul]
        ring
    have h3 : HasFDerivAt (fun _ : Fin n → ℝ ↦ (1 / 2 : ℝ)) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (1 / 2 : ℝ) x
    have hsum := (h1.fun_add h2).fun_sub h3
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · exact (laguerreEquilibriumSystem_apply α n y k).symm
    · dsimp only [D]
      rw [sub_zero, ContinuousLinearMap.proj_pi, sub_eq_add_neg, neg_smul]
  have hclm : ContinuousLinearMap.pi D = J.mulVecLin.toContinuousLinearMap := by
    ext v k
    simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, J, neg_mulVec, Pi.neg_apply]
    rw [mulVec, dotProduct,
      ← add_sum_erase univ (fun j ↦ separatedHessian x d k j * v j) (mem_univ k),
      separatedHessian_diag]
    have hsum : (∑ j ∈ univ.erase k, separatedHessian x d k j * v j) =
        ∑ j ∈ univ.erase k, -((x k - x j) ^ 2)⁻¹ * v j :=
      sum_congr rfl fun j hj ↦ by
        rw [separatedHessian_of_ne x d (mem_erase.mp hj).1.symm]
    rw [hsum]
    dsimp only [D]
    simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hsplit : (∑ j ∈ univ.erase k, -((x k - x j) ^ 2)⁻¹ * (v k - v j)) =
        -(∑ j ∈ univ.erase k, ((x k - x j) ^ 2)⁻¹) * v k -
          ∑ j ∈ univ.erase k, -((x k - x j) ^ 2)⁻¹ * v j := by
      rw [neg_mul, sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    ring
  rwa [hclm] at hpi

/-- Second Fréchet derivative of `laguerreElectrostaticEnergy α n` evaluated bilinearly via
`separatedHessian`. -/
theorem fderiv_fderiv_laguerreElectrostaticEnergy_apply (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (laguerreElectrostaticEnergy α n)) x v w =
      w ⬝ᵥ (separatedHessian x (fun k ↦ ((α + 1) / 2) / x k ^ 2) *ᵥ v) := by
  let d : Fin n → ℝ := fun k ↦ ((α + 1) / 2) / x k ^ 2
  have hev : fderiv ℝ (laguerreElectrostaticEnergy α n) =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin n, (-laguerreEquilibriumSystem α n y k) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ) := by
    filter_upwards [(isOpen_laguerreDomain n).mem_nhds hx] with y hy
    rw [show laguerreElectrostaticEnergy α n = fun z ↦ -laguerreLogObj α n z by
      funext z; rw [laguerreElectrostaticEnergy_def]]
    rw [fderiv_fun_neg, fderiv_laguerreLogObj α hy, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ by rw [← neg_smul]
  have hF := hasFDerivAt_laguerreEquilibriumSystem α hx
  have hG : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ k : Fin n, (-laguerreEquilibriumSystem α n y k) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ))
      (∑ k : Fin n,
        (-((ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).comp
          ((-separatedHessian x d).mulVecLin.toContinuousLinearMap))).smulRight
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.smul_const ?_ _
    have hk := ((hasFDerivAt_apply (𝕜 := ℝ) k (laguerreEquilibriumSystem α n x)).comp x hF).fun_neg
    exact hk
  rw [hev.fderiv_eq, hG.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, neg_mulVec, Pi.neg_apply,
    neg_neg]
  rw [dotProduct]
  refine sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Second Fréchet derivative of `laguerreLogObj α n` evaluated bilinearly via
`-separatedHessian`. -/
theorem fderiv_fderiv_laguerreLogObj_apply (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) (v w : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ (laguerreLogObj α n)) x v w =
      w ⬝ᵥ (-separatedHessian x (fun k ↦ ((α + 1) / 2) / x k ^ 2) *ᵥ v) := by
  have heq : laguerreLogObj α n = fun y ↦ -laguerreElectrostaticEnergy α n y := by
    funext y
    rw [laguerreElectrostaticEnergy_def, neg_neg]
  have hneg : fderiv ℝ (laguerreLogObj α n) =ᶠ[𝓝 x]
      fun y ↦ -fderiv ℝ (laguerreElectrostaticEnergy α n) y :=
    Eventually.of_forall fun y ↦ by rw [heq, fderiv_fun_neg]
  rw [hneg.fderiv_eq, fderiv_fun_neg, neg_apply, neg_apply,
    fderiv_fderiv_laguerreElectrostaticEnergy_apply α hx, neg_mulVec, dotProduct_neg]

/-- For `-1 < α`, `laguerreElectrostaticEnergy α n` is strictly convex on `laguerreDomain n`. -/
theorem strictConvexOn_laguerreElectrostaticEnergy {α : ℝ} (hα : -1 < α) (n : ℕ) :
    StrictConvexOn ℝ (laguerreDomain n) (laguerreElectrostaticEnergy α n) := by
  have hsep := separatedLogRepulsion_strictConvexOn (isOpen_laguerreDomain n)
    (convex_laguerreDomain n) (laguerreDomain_subset_strictMonoSet n)
    (fun _ : Fin n ↦ laguerreSlicePotential α)
    (fun x hx k ↦ contDiffAt_laguerreSlicePotential α (hx.2 k))
    (fun x hx k ↦ by
      rw [secondDeriv_laguerreSlicePotential α (hx.2 k)]
      exact div_pos (by linarith) (sq_pos_of_pos (hx.2 k)))
  have hE : laguerreElectrostaticEnergy α n =
      fun x ↦ -logRepulsionSum x + ∑ k : Fin n, laguerreSlicePotential α (x k) :=
    funext (laguerreElectrostaticEnergy_eq_separated α n)
  rw [hE]
  exact hsep.2.2.2.1

/-- For `-1 < α`, `laguerreLogObj α n` is strictly concave on `laguerreDomain n`. -/
theorem strictConcaveOn_laguerreLogObj {α : ℝ} (hα : -1 < α) (n : ℕ) :
    StrictConcaveOn ℝ (laguerreDomain n) (laguerreLogObj α n) := by
  convert (strictConvexOn_laguerreElectrostaticEnergy hα n).neg using 1
  ext x
  rw [Pi.neg_apply, laguerreElectrostaticEnergy_def, neg_neg]

/-- For `-1 < α`, any two critical points of `laguerreLogObj α n` in `laguerreDomain n` coincide. -/
theorem eq_of_fderiv_laguerreLogObj_eq_zero {α : ℝ} (hα : -1 < α) {n : ℕ}
    {x y : Fin n → ℝ} (hx : x ∈ laguerreDomain n) (hy : y ∈ laguerreDomain n)
    (hfx : fderiv ℝ (laguerreLogObj α n) x = 0)
    (hfy : fderiv ℝ (laguerreLogObj α n) y = 0) : x = y := by
  have hdiff : ∀ z ∈ laguerreDomain n, DifferentiableAt ℝ (laguerreLogObj α n) z := fun z hz ↦
    ((contDiffOn_laguerreLogObj α n).contDiffAt
      ((isOpen_laguerreDomain n).mem_nhds hz)).differentiableAt (by norm_num)
  exact ((unique_max_of_strictConcaveOn (convex_laguerreDomain n)
    (strictConcaveOn_laguerreLogObj hα n) hdiff hy hfy).2 x hx hfx)

/-- For `-1 < α`, `laguerreLogObj α n` has a unique critical point in `laguerreDomain n`. -/
theorem laguerreLogObj_critical_unique {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃! x : Fin n → ℝ, x ∈ laguerreDomain n ∧ fderiv ℝ (laguerreLogObj α n) x = 0 := by
  obtain ⟨x, hx_dom, _, hcritE⟩ := exists_isMaxOn_laguerreEnergyObj hα n
  have hcritLog : fderiv ℝ (laguerreLogObj α n) x = 0 :=
    (fderiv_laguerreLogObj_eq_zero_iff α hx_dom).mpr
      ((fderiv_laguerreEnergyObj_eq_zero_iff α hx_dom).mp hcritE)
  exact ⟨x, ⟨hx_dom, hcritLog⟩, fun y ⟨hy_dom, hcrit_y⟩ ↦
    eq_of_fderiv_laguerreLogObj_eq_zero hα hy_dom hx_dom hcrit_y hcritLog⟩

/-- For `-1 < α`, `Polynomial.genLaguerreZero α n` is the unique critical point of both
`laguerreEnergyObj α n` and `laguerreLogObj α n` in `laguerreDomain n`, the unique solution in
`laguerreDomain n` to `laguerreEquilibriumSystem α n x = 0`, the unique strict global maximizer of
both `laguerreLogObj α n` and `laguerreEnergyObj α n` on `laguerreDomain n`, and the unique strict
global minimizer of `laguerreElectrostaticEnergy α n` on `laguerreDomain n`. -/
theorem genLaguerreZero_unique_critical_and_maximizer {α : ℝ} (hα : -1 < α) (n : ℕ) :
    genLaguerreZero α n ∈ laguerreDomain n ∧
      fderiv ℝ (laguerreEnergyObj α n) (genLaguerreZero α n) = 0 ∧
      fderiv ℝ (laguerreLogObj α n) (genLaguerreZero α n) = 0 ∧
      laguerreEquilibriumSystem α n (genLaguerreZero α n) = 0 ∧
      (∀ y ∈ laguerreDomain n,
        fderiv ℝ (laguerreEnergyObj α n) y = 0 → y = genLaguerreZero α n) ∧
      (∀ y ∈ laguerreDomain n,
        fderiv ℝ (laguerreLogObj α n) y = 0 → y = genLaguerreZero α n) ∧
      (∀ y ∈ laguerreDomain n,
        laguerreEquilibriumSystem α n y = 0 → y = genLaguerreZero α n) ∧
      (∀ y ∈ laguerreDomain n, y ≠ genLaguerreZero α n →
        laguerreLogObj α n y < laguerreLogObj α n (genLaguerreZero α n)) ∧
      (∀ y ∈ laguerreDomain n, y ≠ genLaguerreZero α n →
        laguerreEnergyObj α n y < laguerreEnergyObj α n (genLaguerreZero α n)) ∧
      (∀ y ∈ laguerreDomain n, y ≠ genLaguerreZero α n →
        laguerreElectrostaticEnergy α n (genLaguerreZero α n) <
          laguerreElectrostaticEnergy α n y) := by
  have hx_dom : genLaguerreZero α n ∈ laguerreDomain n := genLaguerreZero_mem_laguerreDomain hα n
  have heq : laguerreEquilibriumSystem α n (genLaguerreZero α n) = 0 :=
    genLaguerreZero_satisfies_equilibrium hα n
  have hcrit_log : fderiv ℝ (laguerreLogObj α n) (genLaguerreZero α n) = 0 :=
    (fderiv_laguerreLogObj_eq_zero_iff α hx_dom).mpr heq
  have hcrit_E : fderiv ℝ (laguerreEnergyObj α n) (genLaguerreZero α n) = 0 :=
    (fderiv_laguerreEnergyObj_eq_zero_iff α hx_dom).mpr heq
  have hdiff_log : ∀ y ∈ laguerreDomain n, DifferentiableAt ℝ (laguerreLogObj α n) y := fun y hy ↦
    ((contDiffOn_laguerreLogObj α n).contDiffAt
      ((isOpen_laguerreDomain n).mem_nhds hy)).differentiableAt (by norm_num)
  have hmax := unique_max_of_strictConcaveOn (convex_laguerreDomain n)
    (strictConcaveOn_laguerreLogObj hα n) hdiff_log hx_dom hcrit_log
  refine ⟨hx_dom, hcrit_E, hcrit_log, heq, ?_, hmax.2, ?_, hmax.1, ?_, ?_⟩
  · intro y hy hyc
    exact hmax.2 y hy
      ((fderiv_laguerreLogObj_eq_zero_iff α hy).mpr
        ((fderiv_laguerreEnergyObj_eq_zero_iff α hy).mp hyc))
  · intro y hy hyc
    exact hmax.2 y hy ((fderiv_laguerreLogObj_eq_zero_iff α hy).mpr hyc)
  · intro y hy hne
    rw [laguerreEnergyObj_eq_exp_laguerreLogObj α hy,
      laguerreEnergyObj_eq_exp_laguerreLogObj α hx_dom]
    exact Real.exp_lt_exp.mpr (hmax.1 y hy hne)
  · intro y hy hne
    rw [laguerreElectrostaticEnergy_def, laguerreElectrostaticEnergy_def]
    exact neg_lt_neg (hmax.1 y hy hne)

/-- For `-1 < α` and `x ∈ laguerreDomain n`, the Jacobian of `laguerreEquilibriumSystem α n` at
`x` equals `-separatedHessian x (fun k ↦ ((α + 1) / 2) / x k ^ 2)` and is invertible (`IsUnit`,
nonzero determinant, and bijective `mulVec`). -/
theorem laguerreEquilibriumSystem_jacobian_invertible {α : ℝ} (hα : -1 < α) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ laguerreDomain n) :
    let J : Matrix (Fin n) (Fin n) ℝ :=
      -separatedHessian x (fun k ↦ ((α + 1) / 2) / x k ^ 2)
    fderiv ℝ (laguerreEquilibriumSystem α n) x = J.mulVecLin.toContinuousLinearMap ∧
      IsUnit J ∧ J.det ≠ 0 ∧ Function.Bijective J.mulVec := by
  let d : Fin n → ℝ := fun k ↦ ((α + 1) / 2) / x k ^ 2
  let J : Matrix (Fin n) (Fin n) ℝ := -separatedHessian x d
  have hd : ∀ k : Fin n, 0 < d k := fun k ↦ div_pos (by linarith) (sq_pos_of_pos (hx.2 k))
  have hinv := separatedHessian_invertible x hd
  have hJ_unit : IsUnit J := hinv.1.neg
  have hJ_det : J.det ≠ 0 := isUnit_iff_ne_zero.mp (J.isUnit_iff_isUnit_det.mp hJ_unit)
  have hJ_bij : Function.Bijective J.mulVec :=
    ⟨mulVec_injective_iff_isUnit.mpr hJ_unit, mulVec_surjective_iff_isUnit.mpr hJ_unit⟩
  exact ⟨(hasFDerivAt_laguerreEquilibriumSystem α hx).fderiv, hJ_unit, hJ_det, hJ_bij⟩

end ConcavityAndJacobian

end Papers.arxiv_2109_09184

end
