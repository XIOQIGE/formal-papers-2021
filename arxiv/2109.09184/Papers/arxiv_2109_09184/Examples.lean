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

public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Papers.arxiv_2109_09184.Hermite
public import Papers.arxiv_2109_09184.Jacobi
public import Papers.arxiv_2109_09184.Laguerre

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 1 Orthogonality Bridges, Section 4 Specializations, and Errata Counterexamples

Completes the formalization of Moussa and Tipton (`arXiv:2109.09184v1`, `body.tex:8–15, 209–302`)
by bridging Section 1 ODE and whole-line orthogonality formulations, formalizing all seven classical
parameter families and Newton-step well-definedness from Section 4, providing `n ≥ 2` joint
non-vacuity witnesses, and recording compiling counterexamples for the compiled-source
discrepancies.

## Main declarations

* **Section 1 ODE and whole-line orthogonality bridges**:
  `jacobiWeightFull`, `jacobiWeightFull_def`, `jacobi_ode_and_orthogonality`,
  `hermite_ode_and_orthogonality`, `laguerreWeightFull`, `laguerreWeightFull_def`,
  `laguerre_ode_and_orthogonality`.
* **Section 4 Newton-step well-definedness**:
  `existsUnique_jacobi_newton_step`, `existsUnique_laguerre_newton_step`,
  `existsUnique_hermite_newton_step`.
* **Section 4 seven parameter specializations**:
  `generalJacobi_example_zeros`, `chebyshevT_eq_const_mul_jacobiPoly`,
  `chebyshevTZero_rev_eq_neg`, `chebyshevTZero_rev_eq_jacobiZero`,
  `chebyshevT_zeros_satisfy_equilibrium`, `gegenbauer_example_eq_jacobiPoly`,
  `gegenbauer_example_zeros`, `legendre_roots_satisfy_equilibrium`, `legendre_example_zeros`,
  `classicalLaguerre_roots_satisfy_equilibrium`, `classicalLaguerre_example_zeros`,
  `generalLaguerre_example_zeros`, `hermite_example_zeros`.
* **Non-vacuity witnesses (`n = 2`, `n = 20`, `n = 25`)**:
  `jacobi_legendre_two_witness`, `chebyshev_twenty_twentyfive_witness`,
  `laguerre_two_witness`, `hermite_two_witness`.
* **Errata counterexamples on genuine carriers**:
  `jacobi_swapped_param_counterexample`, `jacobiEquilibriumSystem_swapped_one_eq_zero_iff`,
  `fderiv_fderiv_jacobiLogObj_single_pos`, `jacobi_hessian_offDiag_pos_witness`,
  `fderiv_fderiv_laguerreLogObj_single_pos`, `laguerre_hessian_offDiag_pos_witness`,
  `fderiv_fderiv_hermiteLogObj_single_pos`.

## Source correspondence

* `body.tex`:
  - Section 1 (lines 8–14): `jacobi_ode_and_orthogonality`, `hermite_ode_and_orthogonality`,
    `laguerre_ode_and_orthogonality`.
  - Section 4 (lines 211–263): `existsUnique_*_newton_step`, `generalJacobi_example_zeros`,
    `chebyshevT_*`, `gegenbauer_example_*`, `legendre_*`, `classicalLaguerre_*`,
    `generalLaguerre_example_zeros`, `hermite_example_zeros`.

## Formalization Notes

* `body.tex:80` (parameter transposition): `jacobi_swapped_param_counterexample` exhibits `α = 1/4`,
  `β = 1/8`, `n = 1` where the root `1 / 19` of `P_1^{(β, α)}` fails Eq. `(4)` for `(α, β)`, and
  `jacobiEquilibriumSystem_swapped_one_eq_zero_iff` proves this discrepancy holds iff `α ≠ β`.
* `body.tex:108–112, 146–150, 184–188` (off-diagonal Hessian sign):
  `fderiv_fderiv_jacobiLogObj_single_pos`, `jacobi_hessian_offDiag_pos_witness`,
  `fderiv_fderiv_laguerreLogObj_single_pos`, `laguerre_hessian_offDiag_pos_witness`, and
  `fderiv_fderiv_hermiteLogObj_single_pos` prove that the off-diagonal Hessian entry
  `(i ≠ j)` of `ln f` is strictly positive, equal to `+(x i - x j)⁻² > 0`.
-/

public section

open Filter Finset Matrix MeasureTheory PaperLib.Polynomial Polynomial Set
open scoped Topology

namespace Papers.arxiv_2109_09184

section Section1Introduction

/-- Whole-line piecewise Jacobi weight function: `(1 - x) ^ α * (1 + x) ^ β` on `[-1, 1]` and
`0` outside `[-1, 1]`. -/
noncomputable def jacobiWeightFull (α β x : ℝ) : ℝ :=
  if x ∈ Set.Icc (-1 : ℝ) 1 then (1 - x) ^ α * (1 + x) ^ β else 0

/-- Definitional expansion of `jacobiWeightFull`. -/
theorem jacobiWeightFull_def (α β x : ℝ) :
    jacobiWeightFull α β x =
      if x ∈ Set.Icc (-1 : ℝ) 1 then (1 - x) ^ α * (1 + x) ^ β else 0 :=
  (rfl)

/-- Whole-line piecewise generalized Laguerre weight function: `x ^ α * Real.exp (-x)` on
`[0, ∞)` and `0` on `(-∞, 0)`. -/
noncomputable def laguerreWeightFull (α x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ α * Real.exp (-x) else 0

/-- Definitional expansion of `laguerreWeightFull`. -/
theorem laguerreWeightFull_def (α x : ℝ) :
    laguerreWeightFull α x = if 0 ≤ x then x ^ α * Real.exp (-x) else 0 :=
  (rfl)

/-- Jacobi Sturm–Liouville ODE and whole-line orthogonality: for `-1 < α` and `-1 < β`,
`jacobiPoly ℝ α β n` solves `(1 - X^2) y'' + (β - α - (α + β + 2) X) y' + n(n + α + β + 1) y = 0`
and distinct-degree polynomials (`m ≠ n`) are orthogonal over `(-∞, ∞)` against
`jacobiWeightFull α β`. -/
theorem jacobi_ode_and_orthogonality {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m n : ℕ)
    (hmn : m ≠ n) :
    ((1 - X ^ 2) * (jacobiPoly ℝ α β n).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (jacobiPoly ℝ α β n).derivative +
        C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * jacobiPoly ℝ α β n = 0) ∧
      ∫ x : ℝ, (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x *
        jacobiWeightFull α β x = 0 := by
  refine ⟨jacobiPoly_ode ℝ α β n, ?_⟩
  have hzero : ∀ x ∉ Set.Icc (-1 : ℝ) 1,
      (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x * jacobiWeightFull α β x = 0 := by
    intro x hx
    simp [jacobiWeightFull_def, hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∫ x in (-1 : ℝ)..1,
      (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x * jacobiWeightFull α β x =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
        (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [jacobiWeightFull_def]
    simp only [hx, ↓reduceIte]
    ring
  rw [hcongr]
  exact integral_jacobiPoly_mul_eq_zero hα hβ hmn

/-- Physicists' Hermite Sturm–Liouville ODE and whole-line orthogonality: `physicistsHermiteR n`
solves `y'' - 2 X y' + 2 n y = 0` and distinct-degree polynomials (`m ≠ n`) are orthogonal over
`(-∞, ∞)` against `Real.exp (-x^2)`. -/
theorem hermite_ode_and_orthogonality (m n : ℕ) (hmn : m ≠ n) :
    ((physicistsHermiteR n).derivative.derivative + (-2 * X) * (physicistsHermiteR n).derivative +
        C (2 * (n : ℝ)) * physicistsHermiteR n = 0) ∧
      ∫ x : ℝ, (physicistsHermiteR m).eval x * (physicistsHermiteR n).eval x *
        Real.exp (-x ^ 2) = 0 := by
  refine ⟨physicistsHermiteR_ode n, ?_⟩
  simpa [hmn] using integral_physicistsHermiteR_mul_exp_neg_sq m n

/-- Generalized Laguerre Sturm–Liouville ODE and whole-line orthogonality: for `-1 < α`,
`genLaguerre ℝ α n` solves `X y'' + (α + 1 - X) y' + n y = 0` and distinct-degree polynomials
(`m ≠ n`) are orthogonal over `(-∞, ∞)` against `laguerreWeightFull α`. -/
theorem laguerre_ode_and_orthogonality {α : ℝ} (hα : -1 < α) (m n : ℕ) (hmn : m ≠ n) :
    (X * (genLaguerre ℝ α n).derivative.derivative +
        (C (α + 1) - X) * (genLaguerre ℝ α n).derivative +
        C (n : ℝ) * genLaguerre ℝ α n = 0) ∧
      ∫ x : ℝ, (genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x *
        laguerreWeightFull α x = 0 := by
  refine ⟨genLaguerre_ode ℝ α n, ?_⟩
  have hzero : ∀ x ∉ Set.Ici (0 : ℝ),
      (genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x * laguerreWeightFull α x = 0 := by
    intro x hx
    rw [Set.mem_Ici] at hx
    simp [laguerreWeightFull_def, hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      (genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x * laguerreWeightFull α x =
      ∫ x in Set.Ioi (0 : ℝ), (genLaguerre ℝ α m).eval x * (genLaguerre ℝ α n).eval x *
        (x ^ α * Real.exp (-x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [laguerreWeightFull_def]
    simp only [hx.le, ↓reduceIte]
  rw [hcongr]
  exact integral_genLaguerre_mul_eq_zero hα hmn

end Section1Introduction

section NewtonStepWellDefinedness

private lemma existsUnique_mulVec_of_bijective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hbij : Function.Bijective A.mulVec) (b : Fin n → ℝ) :
    ∃! v : Fin n → ℝ, A *ᵥ v = b := by
  obtain ⟨v, hv⟩ := hbij.2 b
  exact ⟨v, hv, fun w hw ↦ hbij.1 (hw.trans hv.symm)⟩

/-- Unique solvability of the Jacobi Newton-step linear system: for `-1 < α`, `-1 < β`, and any
`x ∈ jacobiDomain n`, there is a unique step `Δx` satisfying
`fderiv ℝ (jacobiEquilibriumSystem α β n) x Δx = -jacobiEquilibriumSystem α β n x`. -/
theorem existsUnique_jacobi_newton_step {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) :
    ∃! Δx : Fin n → ℝ,
      fderiv ℝ (jacobiEquilibriumSystem α β n) x Δx = -jacobiEquilibriumSystem α β n x := by
  have hinv := jacobiEquilibriumSystem_jacobian_invertible hα hβ hx
  rw [hinv.1.fderiv]
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
    existsUnique_mulVec_of_bijective hinv.2.2.2.2 (-jacobiEquilibriumSystem α β n x)

/-- Unique solvability of the generalized Laguerre Newton-step linear system: for `-1 < α` and
any `x ∈ laguerreDomain n`, there is a unique step `Δx` satisfying
`fderiv ℝ (laguerreEquilibriumSystem α n) x Δx = -laguerreEquilibriumSystem α n x`. -/
theorem existsUnique_laguerre_newton_step {α : ℝ} (hα : -1 < α) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) :
    ∃! Δx : Fin n → ℝ,
      fderiv ℝ (laguerreEquilibriumSystem α n) x Δx = -laguerreEquilibriumSystem α n x := by
  have hinv := laguerreEquilibriumSystem_jacobian_invertible hα hx
  rw [hinv.1]
  simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
    existsUnique_mulVec_of_bijective hinv.2.2.2 (-laguerreEquilibriumSystem α n x)

/-- Unique solvability of the Hermite Newton-step linear system: for any `x ∈ strictMonoSet n`,
there is a unique step `Δx` satisfying
`fderiv ℝ (hermiteEquilibriumSystem n) x Δx = -hermiteEquilibriumSystem n x`. -/
theorem existsUnique_hermite_newton_step {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ strictMonoSet n) :
    ∃! Δx : Fin n → ℝ,
      fderiv ℝ (hermiteEquilibriumSystem n) x Δx = -hermiteEquilibriumSystem n x := by
  have hinv := hermiteEquilibriumSystem_jacobian_invertible hx
  simp_rw [hinv.1]
  exact existsUnique_mulVec_of_bijective hinv.2.2.2 (-hermiteEquilibriumSystem n x)

end NewtonStepWellDefinedness

section Section4Specializations

/-- General Jacobi specialization (`α = 1/4`, `β = 1/8`): `jacobiZero (1/4) (1/8) n` lies in
`jacobiDomain n`, evaluates to zero under `jacobiPoly ℝ (1/4) (1/8) n`, is the unique equilibrium
solution and strict maximizer of `jacobiEnergyObj` (and strict minimizer of
`jacobiElectrostaticEnergy`) on `jacobiDomain n`, and has invertible Newton Jacobian. -/
theorem generalJacobi_example_zeros (n : ℕ) :
    let z := Polynomial.jacobiZero (1 / 4) (1 / 8) n
    z ∈ jacobiDomain n ∧
      (∀ k : Fin n, (jacobiPoly ℝ (1 / 4) (1 / 8) n).eval (z k) = 0) ∧
      (jacobiEquilibriumSystem (1 / 4) (1 / 8) n z = 0 ∧
        ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem (1 / 4) (1 / 8) n x = 0 → x = z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiEnergyObj (1 / 4) (1 / 8) n x < jacobiEnergyObj (1 / 4) (1 / 8) n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiElectrostaticEnergy (1 / 4) (1 / 8) n z <
          jacobiElectrostaticEnergy (1 / 4) (1 / 8) n x) ∧
      IsUnit (-separatedHessian z (jacobiHessianDiag (1 / 4) (1 / 8) z)) := by
  have hchar := jacobiZero_unique_critical_and_maximizer (α := (1 / 4 : ℝ)) (β := (1 / 8 : ℝ))
    (by norm_num) (by norm_num) n
  have hinv := jacobiEquilibriumSystem_jacobian_invertible (α := (1 / 4 : ℝ)) (β := (1 / 8 : ℝ))
    (by norm_num) (by norm_num) hchar.1
  exact ⟨hchar.1, fun k ↦ eval_jacobiZero (by norm_num) (by norm_num) n k,
    hchar.2.2.2.1, hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2, hinv.2.2.1⟩

/-- Bridge between Chebyshev polynomials of the first kind `Chebyshev.T ℝ n` and Jacobi
polynomials with `α = β = -1/2`, including nonvanishing of the normalizing constant. -/
theorem chebyshevT_eq_const_mul_jacobiPoly (n : ℕ) :
    Ring.choose (-(1 / 2 : ℝ) + n) n ≠ 0 ∧
      Chebyshev.T ℝ n = C (Ring.choose (-(1 / 2 : ℝ) + n) n)⁻¹ *
        jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n := by
  refine ⟨?_, Chebyshev.T_eq_C_inv_choose_mul_jacobiPoly ℝ n⟩
  intro hz
  have hpos := eval_one_jacobiPoly_pos (α := -(1 / 2 : ℝ)) (by norm_num) (-(1 / 2)) n
  rw [eval_one_jacobiPoly, hz] at hpos
  exact lt_irrefl 0 hpos

/-- Reflection identity for Chebyshev–Gauss nodes: `chebyshevTZero n k.rev = -chebyshevTZero n k`.
-/
theorem chebyshevTZero_rev_eq_neg (n : ℕ) (k : Fin n) :
    chebyshevTZero n k.rev = -chebyshevTZero n k := by
  rw [chebyshevTZero_def, chebyshevTZero_def, Fin.val_rev]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  have hklt : k.val + 1 ≤ n := k.isLt
  have hcast : ((n - (k.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((k.val : ℝ) + 1) := by
    rw [Nat.cast_sub hklt, Nat.cast_add, Nat.cast_one]
  have hang : (2 * ((n - (k.val + 1) : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi =
      Real.pi - (2 * (k.val : ℝ) + 1) / (2 * (n : ℝ)) * Real.pi := by
    rw [hcast]
    field_simp [hn0]
    ring
  rw [hang, Real.cos_pi_sub]

/-- Exact Chebyshev zero identity: the ascending Jacobi zeros at `α = β = -1/2` coincide with the
reversed Chebyshev–Gauss nodes `chebyshevTZero n k.rev`. -/
theorem chebyshevTZero_rev_eq_jacobiZero (n : ℕ) (k : Fin n) :
    jacobiZero (-(1 / 2)) (-(1 / 2)) n k = chebyshevTZero n k.rev := by
  have hc := (chebyshevT_eq_const_mul_jacobiPoly n).1
  have hT := (chebyshevT_eq_const_mul_jacobiPoly n).2
  have hmem : ∀ j : Fin n,
      chebyshevTZero n j.rev ∈ (jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) n).roots.toFinset := by
    intro j
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) _ n),
      IsRoot.def]
    have hev := eval_chebyshevTZero n j.rev
    rw [hT, eval_mul, eval_C, mul_eq_zero, inv_eq_zero] at hev
    exact hev.resolve_left hc
  have hmono : StrictMono (fun j : Fin n ↦ chebyshevTZero n j.rev) := fun i j hij ↦
    strictAnti_chebyshevTZero n (Fin.rev_lt_rev.mpr hij)
  have hcard := card_roots_toFinset_jacobiPoly (α := -(1 / 2 : ℝ)) (β := -(1 / 2 : ℝ))
    (by norm_num) (by norm_num) n
  have huniq := congrFun (Finset.orderEmbOfFin_unique hcard hmem hmono) k
  simp only [jacobiZero_def, hcard, ↓reduceDIte]
  exact huniq.symm

/-- Chebyshev polynomial of the first kind (`α = β = -1/2`): both the ascending enumeration
`k ↦ chebyshevTZero n k.rev` and the descending enumeration `chebyshevTZero n` solve
`jacobiEquilibriumSystem (-(1/2)) (-(1/2)) n = 0`, and `k ↦ chebyshevTZero n k.rev` is the unique
equilibrium solution on `jacobiDomain n`, strict global maximizer of `jacobiEnergyObj`, strict
global minimizer of `jacobiElectrostaticEnergy`, and has invertible Newton Jacobian. -/
theorem chebyshevT_zeros_satisfy_equilibrium (n : ℕ) :
    let z : Fin n → ℝ := fun k ↦ chebyshevTZero n k.rev
    z ∈ jacobiDomain n ∧
      jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) n (chebyshevTZero n) = 0 ∧
      (jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) n z = 0 ∧
        ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) n x = 0 → x = z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiEnergyObj (-(1 / 2)) (-(1 / 2)) n x < jacobiEnergyObj (-(1 / 2)) (-(1 / 2)) n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiElectrostaticEnergy (-(1 / 2)) (-(1 / 2)) n z <
          jacobiElectrostaticEnergy (-(1 / 2)) (-(1 / 2)) n x) ∧
      IsUnit (-separatedHessian z (jacobiHessianDiag (-(1 / 2)) (-(1 / 2)) z)) := by
  intro z
  have hz_eq : z = jacobiZero (-(1 / 2)) (-(1 / 2)) n :=
    funext fun k ↦ (chebyshevTZero_rev_eq_jacobiZero n k).symm
  have hchar := jacobiZero_unique_critical_and_maximizer (α := -(1 / 2 : ℝ)) (β := -(1 / 2 : ℝ))
    (by norm_num) (by norm_num) n
  have hinv := jacobiEquilibriumSystem_jacobian_invertible (α := -(1 / 2 : ℝ))
    (β := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) hchar.1
  have hdesc : jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) n (chebyshevTZero n) = 0 := by
    have hc := (chebyshevT_eq_const_mul_jacobiPoly n).1
    have hT := (chebyshevT_eq_const_mul_jacobiPoly n).2
    refine jacobiPoly_roots_satisfy_equilibrium (by norm_num) (by norm_num)
      (strictAnti_chebyshevTZero n).injective fun i ↦ ?_
    have hev := eval_chebyshevTZero n i
    rw [hT, eval_mul, eval_C, mul_eq_zero, inv_eq_zero] at hev
    exact hev.resolve_left hc
  rw [← hz_eq] at hchar hinv
  exact ⟨hchar.1, hdesc, hchar.2.2.2.1, hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2, hinv.2.2.1⟩

/-- Gegenbauer polynomial bridge (`α = β = 1/4`, ultraspherical parameter `λ = 3/4`):
`ultrasphericalPoly ℝ (3/4) n` equals `jacobiPoly ℝ (1/4) (1/4) n`, and `gegenbauerPoly ℝ (3/4) n`
is a nonzero scalar multiple of `jacobiPoly ℝ (1/4) (1/4) n`. -/
theorem gegenbauer_example_eq_jacobiPoly (n : ℕ) :
    ultrasphericalPoly ℝ (3 / 4) n = jacobiPoly ℝ (1 / 4) (1 / 4) n ∧
      (Ring.choose ((n : ℝ) + 2 * (3 / 4) - 1) n /
          Ring.choose ((n : ℝ) + (3 / 4) - 1 / 2) n ≠ 0) ∧
      gegenbauerPoly ℝ (3 / 4) n =
        C (Ring.choose ((n : ℝ) + 2 * (3 / 4) - 1) n /
          Ring.choose ((n : ℝ) + (3 / 4) - 1 / 2) n) *
          jacobiPoly ℝ (1 / 4) (1 / 4) n := by
  have hu : ultrasphericalPoly ℝ (3 / 4) n = jacobiPoly ℝ (1 / 4) (1 / 4) n := by
    rw [ultrasphericalPoly_def]
    norm_num
  have hg := gegenbauerPoly_eq_C_mul_jacobiPoly (lam := (3 / 4 : ℝ)) (by norm_num) n
  rw [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num] at hg
  have hne : Ring.choose ((n : ℝ) + 2 * (3 / 4) - 1) n /
      Ring.choose ((n : ℝ) + (3 / 4) - 1 / 2) n ≠ 0 := by
    intro hc
    have hev := congrArg (eval (1 : ℝ)) hg
    rw [eval_mul, eval_C, hc, zero_mul, eval_one_gegenbauerPoly] at hev
    have hL : (0 : ℝ) < Ring.choose ((n : ℝ) + 2 * (3 / 4) - 1) n := by
      have h1 : Ring.choose ((n : ℝ) + 2 * (3 / 4) - 1) n = (gegenbauerPoly ℝ (3 / 4) n).eval 1 :=
        (eval_one_gegenbauerPoly ℝ (3 / 4) n).symm
      rw [h1]
      exact eval_one_gegenbauerPoly_pos (by norm_num) n
    linarith
  exact ⟨hu, hne, hg⟩

/-- Gegenbauer specialization (`α = β = 1/4`, `λ = 3/4`): `gegenbauerZero (3/4) n` coincides with
`jacobiZero (1/4) (1/4) n`, lies in `jacobiDomain n`, uniquely solves
`jacobiEquilibriumSystem (1/4) (1/4) n x = 0`, strictly optimizes the Jacobi energy and
electrostatic energy, has invertible Newton Jacobian, and matches every injective root tuple of
`gegenbauerPoly ℝ (3/4) n`. -/
theorem gegenbauer_example_zeros (n : ℕ) :
    let z := gegenbauerZero (3 / 4) n
    z = jacobiZero (1 / 4) (1 / 4) n ∧
      z ∈ jacobiDomain n ∧
      (∀ x : Fin n → ℝ, Function.Injective x →
        (∀ i, (gegenbauerPoly ℝ (3 / 4) n).eval (x i) = 0) →
        jacobiEquilibriumSystem (1 / 4) (1 / 4) n x = 0) ∧
      (jacobiEquilibriumSystem (1 / 4) (1 / 4) n z = 0 ∧
        ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem (1 / 4) (1 / 4) n x = 0 → x = z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiEnergyObj (1 / 4) (1 / 4) n x < jacobiEnergyObj (1 / 4) (1 / 4) n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiElectrostaticEnergy (1 / 4) (1 / 4) n z <
          jacobiElectrostaticEnergy (1 / 4) (1 / 4) n x) ∧
      IsUnit (-separatedHessian z (jacobiHessianDiag (1 / 4) (1 / 4) z)) := by
  intro z
  have hz_eq : z = jacobiZero (1 / 4) (1 / 4) n := by
    funext k
    dsimp only [z]
    rw [gegenbauerZero_def]
    norm_num
  have hchar := jacobiZero_unique_critical_and_maximizer (α := (1 / 4 : ℝ)) (β := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) n
  have hinv := jacobiEquilibriumSystem_jacobian_invertible (α := (1 / 4 : ℝ)) (β := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) hchar.1
  have hroots : ∀ x : Fin n → ℝ, Function.Injective x →
      (∀ i, (gegenbauerPoly ℝ (3 / 4) n).eval (x i) = 0) →
      jacobiEquilibriumSystem (1 / 4) (1 / 4) n x = 0 := by
    intro x hx hroot
    have hbr := gegenbauer_example_eq_jacobiPoly n
    refine jacobiPoly_roots_satisfy_equilibrium (by norm_num) (by norm_num) hx fun i ↦ ?_
    have hi := hroot i
    rw [hbr.2.2, eval_mul, eval_C, mul_eq_zero] at hi
    exact hi.resolve_left hbr.2.1
  rw [← hz_eq] at hchar hinv
  exact ⟨hz_eq, hchar.1, hroots, hchar.2.2.2.1, hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2, hinv.2.2.1⟩

/-- Any injective `n`-tuple of roots of the classical Legendre polynomial `Polynomial.legendre n`
solves the Legendre equilibrium system `jacobiEquilibriumSystem 0 0 n x = 0`. -/
theorem legendre_roots_satisfy_equilibrium {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroot : ∀ i : Fin n, aeval (x i) (legendre n) = 0) :
    jacobiEquilibriumSystem 0 0 n x = 0 :=
  jacobiPoly_roots_satisfy_equilibrium (by norm_num) (by norm_num) hx fun i ↦ by
    simpa [aeval_legendre_eq_eval_jacobiPoly] using hroot i

/-- Legendre specialization (`α = β = 0`): `jacobiZero 0 0 n` is the ordered tuple of real roots of
`Polynomial.legendre n`, lies in `jacobiDomain n`, uniquely solves
`jacobiEquilibriumSystem 0 0 n x = 0`, strictly optimizes `jacobiEnergyObj 0 0 n` and
`jacobiElectrostaticEnergy 0 0 n`, and has invertible Newton Jacobian. -/
theorem legendre_example_zeros (n : ℕ) :
    let z := Polynomial.jacobiZero 0 0 n
    z ∈ jacobiDomain n ∧
      (∀ k : Fin n, aeval (z k) (legendre n) = 0) ∧
      (jacobiEquilibriumSystem 0 0 n z = 0 ∧
        ∀ x ∈ jacobiDomain n, jacobiEquilibriumSystem 0 0 n x = 0 → x = z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z → jacobiEnergyObj 0 0 n x < jacobiEnergyObj 0 0 n z) ∧
      (∀ x ∈ jacobiDomain n, x ≠ z →
        jacobiElectrostaticEnergy 0 0 n z < jacobiElectrostaticEnergy 0 0 n x) ∧
      IsUnit (-separatedHessian z (jacobiHessianDiag 0 0 z)) := by
  have hchar := jacobiZero_unique_critical_and_maximizer (α := (0 : ℝ)) (β := (0 : ℝ))
    (by norm_num) (by norm_num) n
  have hinv := jacobiEquilibriumSystem_jacobian_invertible (α := (0 : ℝ)) (β := (0 : ℝ))
    (by norm_num) (by norm_num) hchar.1
  exact ⟨hchar.1, fun k ↦ by
      rw [aeval_legendre_eq_eval_jacobiPoly]
      exact eval_jacobiZero (by norm_num) (by norm_num) n k,
    hchar.2.2.2.1, hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2, hinv.2.2.1⟩

/-- Any injective `n`-tuple of roots of the classical Laguerre polynomial `Polynomial.laguerre n`
solves `laguerreEquilibriumSystem 0 n x = 0`. -/
theorem classicalLaguerre_roots_satisfy_equilibrium {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i : Fin n, aeval (x i) (laguerre n) = 0) :
    laguerreEquilibriumSystem 0 n x = 0 :=
  genLaguerre_roots_satisfy_equilibrium (α := (0 : ℝ)) (by norm_num) hx fun i ↦ by
    rw [genLaguerre_zero_param ℝ n, eval_map, ← aeval_def]
    exact hroot i

/-- Classical Laguerre specialization (`α = 0`): `genLaguerreZero 0 n` is the ordered tuple of real
roots of `Polynomial.laguerre n`, lies in `laguerreDomain n`, uniquely solves
`laguerreEquilibriumSystem 0 n x = 0`, strictly optimizes `laguerreEnergyObj 0 n` and
`laguerreElectrostaticEnergy 0 n`, and has invertible Newton Jacobian. -/
theorem classicalLaguerre_example_zeros (n : ℕ) :
    let z := Polynomial.genLaguerreZero 0 n
    z ∈ laguerreDomain n ∧
      (∀ k : Fin n, aeval (z k) (laguerre n) = 0) ∧
      (laguerreEquilibriumSystem 0 n z = 0 ∧
        ∀ x ∈ laguerreDomain n, laguerreEquilibriumSystem 0 n x = 0 → x = z) ∧
      (∀ x ∈ laguerreDomain n, x ≠ z → laguerreEnergyObj 0 n x < laguerreEnergyObj 0 n z) ∧
      (∀ x ∈ laguerreDomain n, x ≠ z →
        laguerreElectrostaticEnergy 0 n z < laguerreElectrostaticEnergy 0 n x) ∧
      IsUnit (-separatedHessian z (fun k ↦ ((0 + 1 : ℝ) / 2) / z k ^ 2)) := by
  have hchar := genLaguerreZero_unique_critical_and_maximizer (α := (0 : ℝ)) (by norm_num) n
  have hinv := laguerreEquilibriumSystem_jacobian_invertible (α := (0 : ℝ)) (by norm_num) hchar.1
  exact ⟨hchar.1, fun k ↦ by
      rw [aeval_def, ← eval_map, ← genLaguerre_zero_param ℝ n]
      exact eval_genLaguerreZero (by norm_num) n k,
    ⟨hchar.2.2.2.1, hchar.2.2.2.2.2.2.1⟩, hchar.2.2.2.2.2.2.2.2.1,
    hchar.2.2.2.2.2.2.2.2.2, hinv.2.1⟩

/-- Generalized Laguerre specialization (`α = 1`): `genLaguerreZero 1 n` is the ordered tuple of
real roots of `genLaguerre ℝ 1 n` (equivalently `ProbabilityTheory.laguerrePolynomial 1 n`), lies in
`laguerreDomain n`, uniquely solves `laguerreEquilibriumSystem 1 n x = 0`, strictly optimizes
`laguerreEnergyObj 1 n` and `laguerreElectrostaticEnergy 1 n`, and has invertible Newton Jacobian.
-/
theorem generalLaguerre_example_zeros (n : ℕ) :
    let z := Polynomial.genLaguerreZero 1 n
    genLaguerre ℝ 1 n = ProbabilityTheory.laguerrePolynomial 1 n ∧
      z ∈ laguerreDomain n ∧
      (∀ k : Fin n, (ProbabilityTheory.laguerrePolynomial 1 n).eval (z k) = 0) ∧
      (laguerreEquilibriumSystem 1 n z = 0 ∧
        ∀ x ∈ laguerreDomain n, laguerreEquilibriumSystem 1 n x = 0 → x = z) ∧
      (∀ x ∈ laguerreDomain n, x ≠ z → laguerreEnergyObj 1 n x < laguerreEnergyObj 1 n z) ∧
      (∀ x ∈ laguerreDomain n, x ≠ z →
        laguerreElectrostaticEnergy 1 n z < laguerreElectrostaticEnergy 1 n x) ∧
      IsUnit (-separatedHessian z (fun k ↦ ((1 + 1 : ℝ) / 2) / z k ^ 2)) := by
  have hchar := genLaguerreZero_unique_critical_and_maximizer (α := (1 : ℝ)) (by norm_num) n
  have hinv := laguerreEquilibriumSystem_jacobian_invertible (α := (1 : ℝ)) (by norm_num) hchar.1
  have hpoly : genLaguerre ℝ 1 n = ProbabilityTheory.laguerrePolynomial 1 n := by
    simpa using genLaguerre_natCast_eq_laguerrePolynomial 1 n
  exact ⟨hpoly, hchar.1, fun k ↦ by
      rw [← hpoly]
      exact eval_genLaguerreZero (α := (1 : ℝ)) (by norm_num) n k,
    ⟨hchar.2.2.2.1, hchar.2.2.2.2.2.2.1⟩, hchar.2.2.2.2.2.2.2.2.1,
    hchar.2.2.2.2.2.2.2.2.2, hinv.2.1⟩

/-- Hermite specialization: `hermiteZero n` lies in `strictMonoSet n`, evaluates to zero under
`physicistsHermiteR n`, is the unique equilibrium solution and strict maximizer of
`hermiteEnergyObj n` (and strict minimizer of `hermiteElectrostaticEnergy n`) on `strictMonoSet n`,
and has invertible Newton Jacobian. -/
theorem hermite_example_zeros (n : ℕ) :
    let z := Polynomial.hermiteZero n
    z ∈ strictMonoSet n ∧
      (∀ k : Fin n, (physicistsHermiteR n).eval (z k) = 0) ∧
      (hermiteEquilibriumSystem n z = 0 ∧
        ∀ x ∈ strictMonoSet n, hermiteEquilibriumSystem n x = 0 → x = z) ∧
      (∀ x ∈ strictMonoSet n, x ≠ z → hermiteEnergyObj n x < hermiteEnergyObj n z) ∧
      (∀ x ∈ strictMonoSet n, x ≠ z →
        hermiteElectrostaticEnergy n z < hermiteElectrostaticEnergy n x) ∧
      IsUnit (-separatedHessian z (fun _ ↦ 1)) := by
  have hchar := hermiteZero_unique_critical_and_maximizer n
  have hinv := hermiteEquilibriumSystem_jacobian_invertible hchar.1
  exact ⟨hchar.1, eval_hermiteZero n,
    ⟨(hchar.2.2.2.1 _ hchar.1).mpr rfl, fun x hx hxe ↦ (hchar.2.2.2.1 x hx).mp hxe⟩,
    hchar.2.2.2.2.2.1, hchar.2.2.2.2.2.2, hinv.2.1⟩

end Section4Specializations

section NonVacuityWitnesses

/-- Degree `n = 2` non-vacuity witness for Legendre (`α = β = 0`): `jacobiZero 0 0 2` lies in
`jacobiDomain 2`, satisfies `jacobiZero 0 0 2 0 < 0 < jacobiZero 0 0 2 1` and
`(jacobiZero 0 0 2 0) ^ 2 = 1 / 3`, solves `jacobiEquilibriumSystem 0 0 2 = 0`, strictly maximizes
`jacobiEnergyObj 0 0 2`, and has invertible Newton Jacobian. -/
theorem jacobi_legendre_two_witness :
    let z := Polynomial.jacobiZero 0 0 2
    z ∈ jacobiDomain 2 ∧
      z 0 < 0 ∧ 0 < z 1 ∧ z 0 ^ 2 = 1 / 3 ∧
      jacobiEquilibriumSystem 0 0 2 z = 0 ∧
      (∀ x ∈ jacobiDomain 2, x ≠ z → jacobiEnergyObj 0 0 2 x < jacobiEnergyObj 0 0 2 z) ∧
      (-separatedHessian z (jacobiHessianDiag 0 0 z)).det ≠ 0 := by
  have hchar := jacobiZero_unique_critical_and_maximizer (α := (0 : ℝ)) (β := (0 : ℝ))
    (by norm_num) (by norm_num) 2
  have hinv := jacobiEquilibriumSystem_jacobian_invertible (α := (0 : ℝ)) (β := (0 : ℝ))
    (by norm_num) (by norm_num) hchar.1
  have hL := Polynomial.ultraspherical_witness_legendre
  have hz_eq : Polynomial.jacobiZero 0 0 2 = Polynomial.gegenbauerZero (1 / 2) 2 := by
    funext k
    rw [gegenbauerZero_def]
    norm_num
  have h1 : Polynomial.jacobiZero 0 0 2 1 = Polynomial.gegenbauerLargestZero (1 / 2) 2 := by
    rw [hz_eq, gegenbauerLargestZero_eq_gegenbauerZero (1 / 2) (by decide : 0 < 2)]
    rfl
  have h0 : Polynomial.jacobiZero 0 0 2 0 = -Polynomial.gegenbauerLargestZero (1 / 2) 2 := by
    rw [hz_eq, ← gegenbauerSmallestZero_eq_neg_gegenbauerLargestZero (by norm_num),
      gegenbauerSmallestZero_eq_gegenbauerZero (1 / 2) (by decide : 0 < 2)]
    rfl
  have hpos1 : 0 < Polynomial.jacobiZero 0 0 2 1 := by rw [h1]; exact hL.2.2.2.1
  have hneg0 : Polynomial.jacobiZero 0 0 2 0 < 0 := by rw [h0]; linarith [hL.2.2.2.1]
  have hsq0 : Polynomial.jacobiZero 0 0 2 0 ^ 2 = 1 / 3 := by
    rw [h0, neg_sq]
    exact hL.2.2.2.2
  exact ⟨hchar.1, hneg0, hpos1, hsq0, hchar.2.2.2.1.1, hchar.2.2.2.2.2.1, hinv.2.2.2.1⟩

/-- Concrete `n = 20` and `n = 25` Chebyshev witnesses: for both degrees `n = 20` and `n = 25`, the
reversed Chebyshev–Gauss node family `fun k ↦ chebyshevTZero n k.rev` lies in `jacobiDomain n`,
solves `jacobiEquilibriumSystem (-(1/2)) (-(1/2)) n = 0`, and has invertible Newton Jacobian. -/
theorem chebyshev_twenty_twentyfive_witness :
    (let z20 : Fin 20 → ℝ := fun k ↦ chebyshevTZero 20 k.rev
     z20 ∈ jacobiDomain 20 ∧
       jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) 20 z20 = 0 ∧
       IsUnit (-separatedHessian z20 (jacobiHessianDiag (-(1 / 2)) (-(1 / 2)) z20))) ∧
    (let z25 : Fin 25 → ℝ := fun k ↦ chebyshevTZero 25 k.rev
     z25 ∈ jacobiDomain 25 ∧
       jacobiEquilibriumSystem (-(1 / 2)) (-(1 / 2)) 25 z25 = 0 ∧
       IsUnit (-separatedHessian z25 (jacobiHessianDiag (-(1 / 2)) (-(1 / 2)) z25))) := by
  have h20 := chebyshevT_zeros_satisfy_equilibrium 20
  have h25 := chebyshevT_zeros_satisfy_equilibrium 25
  exact ⟨⟨h20.1, h20.2.2.1.1, h20.2.2.2.2.2⟩, ⟨h25.1, h25.2.2.1.1, h25.2.2.2.2.2⟩⟩

/-- Degree `n = 2` non-vacuity witness for classical Laguerre (`α = 0`): `genLaguerreZero 0 2`
lies in `laguerreDomain 2` with `0 < z 0 < z 1` and `z 0 + z 1 = 4` (roots of
`L_2(X) = X^2/2 - 2X + 1`), solves `laguerreEquilibriumSystem 0 2 = 0`, strictly maximizes
`laguerreEnergyObj 0 2`, and has invertible Newton Jacobian. -/
theorem laguerre_two_witness :
    let z := Polynomial.genLaguerreZero 0 2
    z ∈ laguerreDomain 2 ∧
      0 < z 0 ∧ z 0 < z 1 ∧ z 0 ^ 2 - 4 * z 0 + 2 = 0 ∧ z 1 ^ 2 - 4 * z 1 + 2 = 0 ∧
      laguerreEquilibriumSystem 0 2 z = 0 ∧
      (∀ x ∈ laguerreDomain 2, x ≠ z → laguerreEnergyObj 0 2 x < laguerreEnergyObj 0 2 z) ∧
      (-separatedHessian z (fun k ↦ ((0 + 1 : ℝ) / 2) / z k ^ 2)).det ≠ 0 := by
  have hchar := genLaguerreZero_unique_critical_and_maximizer (α := (0 : ℝ)) (by norm_num) 2
  have hinv := laguerreEquilibriumSystem_jacobian_invertible (α := (0 : ℝ)) (by norm_num) hchar.1
  have hL2 : Polynomial.genLaguerre ℝ 0 2 = C (1 / 2 : ℝ) * (X ^ 2 - 4 * X + 2) := by
    have hch2 : Ring.choose (2 : ℝ) 2 = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
      norm_num
    ext k
    rcases k with _ | _ | _ | k
    · simp [Polynomial.coeff_genLaguerre, hch2]
    · simp [Polynomial.coeff_genLaguerre, coeff_X]
      ring
    · simp [Polynomial.coeff_genLaguerre, coeff_X, coeff_X_pow]
    · simp [Polynomial.coeff_genLaguerre, coeff_X, coeff_X_pow]
  have hev0 := eval_genLaguerreZero (α := (0 : ℝ)) (by norm_num) 2 0
  have hev1 := eval_genLaguerreZero (α := (0 : ℝ)) (by norm_num) 2 1
  rw [hL2] at hev0 hev1
  simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat] at hev0 hev1
  have hz0 : Polynomial.genLaguerreZero 0 2 0 ^ 2 - 4 * Polynomial.genLaguerreZero 0 2 0 + 2 = 0 :=
    by linarith
  have hz1 : Polynomial.genLaguerreZero 0 2 1 ^ 2 - 4 * Polynomial.genLaguerreZero 0 2 1 + 2 = 0 :=
    by linarith
  have hdom := hchar.1
  rw [mem_laguerreDomain] at hdom
  exact ⟨hchar.1, hdom.2 0, hdom.1 (by decide : (0 : Fin 2) < 1), hz0, hz1,
    hchar.2.2.2.1, hchar.2.2.2.2.2.2.2.2.1, hinv.2.2.1⟩

/-- Degree `n = 2` non-vacuity witness for Hermite: `hermiteZero 2` lies in `strictMonoSet 2`,
satisfies `hermiteZero 2 0 < 0 < hermiteZero 2 1` and `(hermiteZero 2 0) ^ 2 = 1 / 2` (roots of
`H_2(X) = 4 X^2 - 2`), solves `hermiteEquilibriumSystem 2 = 0`, strictly maximizes
`hermiteEnergyObj 2`, and has invertible Newton Jacobian. -/
theorem hermite_two_witness :
    let z := Polynomial.hermiteZero 2
    z ∈ strictMonoSet 2 ∧
      z 0 < 0 ∧ 0 < z 1 ∧ z 0 ^ 2 = 1 / 2 ∧ z 1 ^ 2 = 1 / 2 ∧
      hermiteEquilibriumSystem 2 z = 0 ∧
      (∀ x ∈ strictMonoSet 2, x ≠ z → hermiteEnergyObj 2 x < hermiteEnergyObj 2 z) ∧
      (-separatedHessian z (fun _ ↦ 1)).det ≠ 0 := by
  have hchar := hermiteZero_unique_critical_and_maximizer 2
  have hinv := hermiteEquilibriumSystem_jacobian_invertible hchar.1
  have hH2 : physicistsHermiteR 2 = 4 * X ^ 2 - 2 := by
    rw [physicistsHermiteR_def, physicistsHermite_two]
    simp
  have hev0 := eval_hermiteZero 2 0
  have hev1 := eval_hermiteZero 2 1
  rw [hH2] at hev0 hev1
  simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X] at hev0 hev1
  have hlt : Polynomial.hermiteZero 2 0 < Polynomial.hermiteZero 2 1 :=
    (mem_strictMonoSet.mp hchar.1) (by decide : (0 : Fin 2) < 1)
  have hsq0 : Polynomial.hermiteZero 2 0 ^ 2 = 1 / 2 := by linarith
  have hsq1 : Polynomial.hermiteZero 2 1 ^ 2 = 1 / 2 := by linarith
  have hprod :
      (Polynomial.hermiteZero 2 0 - Polynomial.hermiteZero 2 1) *
        (Polynomial.hermiteZero 2 0 + Polynomial.hermiteZero 2 1) = 0 := by linarith
  have hsum : Polynomial.hermiteZero 2 0 + Polynomial.hermiteZero 2 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hlt.ne)
  have hneg0 : Polynomial.hermiteZero 2 0 < 0 := by linarith
  have hpos1 : 0 < Polynomial.hermiteZero 2 1 := by linarith
  exact ⟨hchar.1, hneg0, hpos1, hsq0, hsq1, (hchar.2.2.2.1 _ hchar.1).mpr rfl,
    hchar.2.2.2.2.2.1, hinv.2.2.1⟩

end NonVacuityWitnesses

section ErrataCounterexamples

/-- Degree `n = 1` characterization for transposed Jacobi parameters: for any `-1 < α` and
`-1 < β`, `jacobiZero β α 1` solves `jacobiEquilibriumSystem α β 1 x = 0` if and only if
`α = β`. -/
theorem jacobiEquilibriumSystem_swapped_one_eq_zero_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    (jacobiEquilibriumSystem α β 1 (jacobiZero β α 1) = 0) ↔ α = β := by
  have hz_eq : jacobiZero β α 1 = fun _ ↦ (α - β) / (α + β + 2) := by
    ext k
    rw [Fin.eq_zero k]
    have hs := jacobiSmallestZero_one hβ hα
    simp only [jacobiSmallestZero_def, Nat.zero_lt_one, ↓reduceDIte] at hs
    change jacobiZero β α 1 0 = (α - β) / (β + α + 2) at hs
    rw [hs]
    ring
  have hden : α + β + 2 ≠ 0 := by linarith
  have heval : jacobiEquilibriumSystem α β 1 (jacobiZero β α 1) 0 =
      ((β - α) * (α + β + 2) ^ 2) / (4 * ((α + 1) * (β + 1))) := by
    rw [hz_eq, jacobiEquilibriumSystem_apply]
    have hemp : Finset.univ.erase (0 : Fin 1) = ∅ := by ext i; simp [Fin.eq_zero i]
    rw [hemp, sum_empty, add_zero]
    have ha1 : α + 1 ≠ 0 := by linarith
    have hb1 : β + 1 ≠ 0 := by linarith
    have hxm : (α - β) / (α + β + 2) - 1 = -(2 * (β + 1)) / (α + β + 2) := by
      field_simp [hden]; ring
    have hxp : (α - β) / (α + β + 2) + 1 = 2 * (α + 1) / (α + β + 2) := by
      field_simp [hden]; ring
    rw [hxm, hxp]
    field_simp [ha1, hb1, hden]
    ring
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [heval, Pi.zero_apply, div_eq_zero_iff] at h0
    have ha1p : 0 < α + 1 := by linarith
    have hb1p : 0 < β + 1 := by linarith
    have hden0 : 4 * ((α + 1) * (β + 1)) ≠ 0 := by positivity
    rcases mul_eq_zero.mp (h0.resolve_right hden0) with hba | hsum
    · linarith
    · exfalso
      have hsum0 : α + β + 2 = 0 := sq_eq_zero_iff.mp hsum
      linarith
  · rintro rfl
    exact jacobiZero_satisfies_equilibrium hα hα 1

/-- Concrete degree `n = 1` counterexample for transposed Jacobi parameters (`α = 1/4`, `β = 1/8`):
`jacobiZero (1/8) (1/4) 1` is the root `1 / 19` of `jacobiPoly ℝ (1/8) (1/4) 1` in
`jacobiDomain 1` yet fails `jacobiEquilibriumSystem (1/4) (1/8) 1`, whereas
`jacobiZero (1/4) (1/8) 1` (`= -(1 / 19)`) solves `jacobiEquilibriumSystem (1/4) (1/8) 1`. -/
theorem jacobi_swapped_param_counterexample :
    (-1 : ℝ) < 1 / 4 ∧ (-1 : ℝ) < 1 / 8 ∧
      jacobiZero (1 / 8) (1 / 4) 1 0 = 1 / 19 ∧
      (jacobiPoly ℝ (1 / 8) (1 / 4) 1).eval (jacobiZero (1 / 8) (1 / 4) 1 0) = 0 ∧
      jacobiZero (1 / 8) (1 / 4) 1 ∈ jacobiDomain 1 ∧
      jacobiEquilibriumSystem (1 / 4) (1 / 8) 1 (jacobiZero (1 / 8) (1 / 4) 1) ≠ 0 ∧
      jacobiZero (1 / 4) (1 / 8) 1 0 = -(1 / 19) ∧
      jacobiEquilibriumSystem (1 / 4) (1 / 8) 1 (jacobiZero (1 / 4) (1 / 8) 1) = 0 := by
  have hα : (-1 : ℝ) < 1 / 4 := by norm_num
  have hβ : (-1 : ℝ) < 1 / 8 := by norm_num
  have hswap_val : jacobiZero (1 / 8) (1 / 4) 1 0 = 1 / 19 := by
    have hs := jacobiSmallestZero_one hβ hα
    simp only [jacobiSmallestZero_def, Nat.zero_lt_one, ↓reduceDIte] at hs
    change jacobiZero (1 / 8) (1 / 4) 1 0 = (1 / 4 - 1 / 8) / (1 / 8 + 1 / 4 + 2) at hs
    rw [hs]
    norm_num
  have hcorr_val : jacobiZero (1 / 4) (1 / 8) 1 0 = -(1 / 19) := by
    have hs := jacobiSmallestZero_one hα hβ
    simp only [jacobiSmallestZero_def, Nat.zero_lt_one, ↓reduceDIte] at hs
    change jacobiZero (1 / 4) (1 / 8) 1 0 = (1 / 8 - 1 / 4) / (1 / 4 + 1 / 8 + 2) at hs
    rw [hs]
    norm_num
  have hneq : jacobiEquilibriumSystem (1 / 4) (1 / 8) 1 (jacobiZero (1 / 8) (1 / 4) 1) ≠ 0 := by
    intro h
    have heq : (1 / 4 : ℝ) = 1 / 8 :=
      (jacobiEquilibriumSystem_swapped_one_eq_zero_iff hα hβ).mp h
    norm_num at heq
  exact ⟨hα, hβ, hswap_val, eval_jacobiZero hβ hα 1 0, jacobiZero_mem_jacobiDomain hβ hα 1,
    hneq, hcorr_val, jacobiZero_satisfies_equilibrium hα hβ 1⟩

private lemma single_dot_separatedHessian_mulVec_single {n : ℕ} (x d : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    Pi.single j (1 : ℝ) ⬝ᵥ ((-separatedHessian x d) *ᵥ Pi.single i (1 : ℝ)) =
      ((x i - x j) ^ 2)⁻¹ := by
  classical
  rw [single_dotProduct, one_mul, neg_mulVec, Pi.neg_apply, mulVec, dotProduct_single, mul_one,
    separatedHessian_of_ne x d hij.symm, neg_neg, sub_sq_comm]

/-- Positivity of off-diagonal mixed second partial derivatives of `jacobiLogObj α β n`: for
`-1 < α`, `-1 < β`, every `x ∈ jacobiDomain n`, and any `i ≠ j`,
`fderiv ℝ (fderiv ℝ (jacobiLogObj α β n)) x (Pi.single i 1) (Pi.single j 1)` equals
`((x i - x j) ^ 2)⁻¹` and is strictly positive. -/
theorem fderiv_fderiv_jacobiLogObj_single_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ jacobiDomain n) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (jacobiLogObj α β n)) x (Pi.single i 1) (Pi.single j 1) =
        ((x i - x j) ^ 2)⁻¹ ∧
      0 < fderiv ℝ (fderiv ℝ (jacobiLogObj α β n)) x (Pi.single i 1) (Pi.single j 1) := by
  rw [fderiv_fderiv_jacobiLogObj_apply hα hβ hx,
    single_dot_separatedHessian_mulVec_single x (jacobiHessianDiag α β x) hij]
  exact ⟨rfl, inv_pos.mpr (sq_pos_of_ne_zero
    (sub_ne_zero.mpr ((mem_jacobiDomain.mp hx).1.injective.ne hij)))⟩

/-- Concrete degree `n = 2` witness of off-diagonal Hessian positivity for `jacobiLogObj 0 0 2`
at `jacobiZero 0 0 2 ∈ jacobiDomain 2`:
`0 < fderiv ℝ (fderiv ℝ (jacobiLogObj 0 0 2)) (jacobiZero 0 0 2)`
`(Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1)`. -/
theorem jacobi_hessian_offDiag_pos_witness :
    0 < fderiv ℝ (fderiv ℝ (jacobiLogObj 0 0 2)) (jacobiZero 0 0 2)
      (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1) :=
  (fderiv_fderiv_jacobiLogObj_single_pos (α := (0 : ℝ)) (β := (0 : ℝ)) (by norm_num) (by norm_num)
    (jacobiZero_mem_jacobiDomain (by norm_num) (by norm_num) 2) (by decide : (0 : Fin 2) ≠ 1)).2

/-- Positivity of off-diagonal mixed second partial derivatives of `laguerreLogObj α n`: for any
`α : ℝ`, every `x ∈ laguerreDomain n`, and any `i ≠ j`,
`fderiv ℝ (fderiv ℝ (laguerreLogObj α n)) x (Pi.single i 1) (Pi.single j 1)` equals
`((x i - x j) ^ 2)⁻¹` and is strictly positive. -/
theorem fderiv_fderiv_laguerreLogObj_single_pos (α : ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ laguerreDomain n) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (laguerreLogObj α n)) x (Pi.single i 1) (Pi.single j 1) =
        ((x i - x j) ^ 2)⁻¹ ∧
      0 < fderiv ℝ (fderiv ℝ (laguerreLogObj α n)) x (Pi.single i 1) (Pi.single j 1) := by
  rw [fderiv_fderiv_laguerreLogObj_apply α hx,
    single_dot_separatedHessian_mulVec_single x (fun k ↦ ((α + 1) / 2) / x k ^ 2) hij]
  exact ⟨rfl, inv_pos.mpr (sq_pos_of_ne_zero
    (sub_ne_zero.mpr ((mem_laguerreDomain.mp hx).1.injective.ne hij)))⟩

/-- Concrete degree `n = 2` witness of off-diagonal Hessian positivity for `laguerreLogObj 0 2`
at `genLaguerreZero 0 2 ∈ laguerreDomain 2`:
`0 < fderiv ℝ (fderiv ℝ (laguerreLogObj 0 2)) (genLaguerreZero 0 2)`
`(Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1)`. -/
theorem laguerre_hessian_offDiag_pos_witness :
    0 < fderiv ℝ (fderiv ℝ (laguerreLogObj 0 2)) (genLaguerreZero 0 2)
      (Pi.single (0 : Fin 2) 1) (Pi.single (1 : Fin 2) 1) :=
  (fderiv_fderiv_laguerreLogObj_single_pos 0
    (genLaguerreZero_mem_laguerreDomain (α := (0 : ℝ)) (by norm_num) 2)
    (by decide : (0 : Fin 2) ≠ 1)).2

/-- Positivity of off-diagonal mixed second partial derivatives of `hermiteLogObj n`: for every
`x ∈ strictMonoSet n` and any `i ≠ j`,
`fderiv ℝ (fderiv ℝ (hermiteLogObj n)) x (Pi.single i 1) (Pi.single j 1)` equals
`((x i - x j) ^ 2)⁻¹` and is strictly positive. -/
theorem fderiv_fderiv_hermiteLogObj_single_pos {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ strictMonoSet n) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ (hermiteLogObj n)) x (Pi.single i 1) (Pi.single j 1) =
        ((x i - x j) ^ 2)⁻¹ ∧
      0 < fderiv ℝ (fderiv ℝ (hermiteLogObj n)) x (Pi.single i 1) (Pi.single j 1) := by
  rw [fderiv_fderiv_hermiteLogObj_apply hx,
    single_dot_separatedHessian_mulVec_single x (fun _ ↦ 1) hij]
  exact ⟨rfl, inv_pos.mpr (sq_pos_of_ne_zero
    (sub_ne_zero.mpr ((mem_strictMonoSet.mp hx).injective.ne hij)))⟩

end ErrataCounterexamples

end Papers.arxiv_2109_09184

end
