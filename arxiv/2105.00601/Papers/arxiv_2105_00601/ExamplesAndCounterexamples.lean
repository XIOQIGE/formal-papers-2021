module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2105_00601.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Examples, Discrete Existence, and Intended-Domain Inhabitation

Formalization of Section 7 (``, `\eqref{Ex_1}`–`\eqref{EX_4}`) together with
discrete existence and intended-domain non-vacuity inhabitation for Amanda Gute and Xingjie Helen
Li, *Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion
Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot):

- **Section 7 Benchmark Examples**:
  - Example 1 (`\eqref{Ex_1}`–`\eqref{Ex_2}`): `ex1Exact`, `ex1Forcing`, local PDE, initial
    condition, and homogeneous boundary condition verification.
  - Example 2 (`\eqref{EX_3}`–`\eqref{EX_4}`): `ex2Exact`, `ex2Forcing`, local PDE, global
    nonnegativity, boundary conditions, forcing sign change, and `origDiscreteQNLOp_violates_dmp`
    confirming that `\eqref{QNL_FDM2}` violates the dynamic discrete maximum principle.
- **Discrete Existence & Intended-Domain Non-Vacuity**:
  - `discreteEulerSeq`, `exists_isDiscreteQNLSolution`, `exists_isDiscreteQNLSolutionSec4`:
    explicit recursive construction of discrete solutions for arbitrary admissible grid and data.
  - `phiBump`, `intendedDomainSol`, `intendedDomainForcing`,
    `intendedDomain_satisfies_qnl_convergence`: concrete nontrivial `C^3` solution inhabiting every
    hypothesis of the repaired consistency and global convergence theorems.
  - `chiBump`, `intendedDomain_satisfies_isQNLSolution_convergence`: concrete nontrivial `C^3`
    solution supported in `[-1, 0]` inhabiting unmodified `IsQNLSolution` and the interface-matching
    global convergence theorem.

## Main declarations

- `Papers.arxiv_2105_00601.ex1Exact`, `Papers.arxiv_2105_00601.ex1Forcing`,
  `Papers.arxiv_2105_00601.ex1Exact_pde`, `Papers.arxiv_2105_00601.ex1Exact_ic`,
  `Papers.arxiv_2105_00601.ex1Exact_bc`.
- `Papers.arxiv_2105_00601.ex2Exact`, `Papers.arxiv_2105_00601.ex2Forcing`,
  `Papers.arxiv_2105_00601.ex2Exact_pde`, `Papers.arxiv_2105_00601.ex2Exact_nonneg`,
  `Papers.arxiv_2105_00601.ex2Exact_bc`, `Papers.arxiv_2105_00601.ex2Forcing_sign_change`,
  `Papers.arxiv_2105_00601.origDiscreteQNLOp_violates_dmp`.
- `Papers.arxiv_2105_00601.discreteEulerSeq`,
  `Papers.arxiv_2105_00601.exists_isDiscreteQNLSolution`,
  `Papers.arxiv_2105_00601.exists_isDiscreteQNLSolutionSec4`.
- `Papers.arxiv_2105_00601.phiBump`, `Papers.arxiv_2105_00601.intendedDomainSol`,
  `Papers.arxiv_2105_00601.intendedDomainForcing`,
  `Papers.arxiv_2105_00601.intendedDomain_satisfies_qnl_convergence`.
- `Papers.arxiv_2105_00601.chiBump`,
  `Papers.arxiv_2105_00601.intendedDomain_satisfies_isQNLSolution_convergence`.

## Source correspondence

- Section 7 (`\eqref{Ex_1}`–`\eqref{EX_4}`, `\eqref{QNL_FDM2}`, lines 899–1003): `ex1Exact`,
  `ex1Forcing`, `ex2Exact`, `ex2Forcing`, `origDiscreteQNLOp_violates_dmp`.

## Formalization Notes

- In Section 7 Example 2 (`\eqref{QNL_FDM2}`, lines 948–961), the original scheme violates the
  dynamic discrete maximum principle (`origDiscreteQNLOp_violates_dmp`). Further source
  discrepancies and their counterexamples are formalized in `ErrataWitnesses.lean` and
  `OrderErrataWitnesses.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Section 7 Benchmark Examples -/

section BenchmarkExamples

/-- First smooth local benchmark solution `u^ℓ(x, t) = (1 - x^2) - e^{-t}(x^6 - 1)`. -/
noncomputable def ex1Exact (x t : ℝ) : ℝ := (1 - x ^ 2) - Real.exp (-t) * (x ^ 6 - 1)

/-- Definitional characterization of `ex1Exact`. -/
theorem ex1Exact_def (x t : ℝ) : ex1Exact x t = (1 - x ^ 2) - Real.exp (-t) * (x ^ 6 - 1) := rfl

/-- External forcing for `ex1Exact`: `f(x, t) = 30 x^4 e^{-t} + e^{-t}(x^6 - 1) + 2`. -/
noncomputable def ex1Forcing (x t : ℝ) : ℝ :=
  30 * x ^ 4 * Real.exp (-t) + Real.exp (-t) * (x ^ 6 - 1) + 2

/-- Definitional characterization of `ex1Forcing`. -/
theorem ex1Forcing_def (x t : ℝ) :
    ex1Forcing x t = 30 * x ^ 4 * Real.exp (-t) + Real.exp (-t) * (x ^ 6 - 1) + 2 := rfl

/-- `ex1Exact` satisfies the 1D local diffusion PDE `u_t = u_{xx} + f` everywhere on `ℝ × ℝ`. -/
theorem ex1Exact_pde (x t : ℝ) :
    HasDerivAt (fun τ ↦ ex1Exact x τ)
      (iteratedDeriv 2 (fun y ↦ ex1Exact y t) x + ex1Forcing x t) t := by
  have h1 : ∀ y : ℝ, HasDerivAt (fun z ↦ ex1Exact z t)
      (-2 * y - 6 * y ^ 5 * Real.exp (-t)) y := by
    intro y
    have ha : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * y) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 y).congr_deriv (by ring))
    have hb : HasDerivAt (fun z : ℝ ↦ Real.exp (-t) * (z ^ 6 - 1))
        (6 * y ^ 5 * Real.exp (-t)) y := by
      have hpow := ((hasDerivAt_pow 6 y).sub (hasDerivAt_const y (1 : ℝ))).const_mul (Real.exp (-t))
      simpa [mul_comm, mul_assoc] using hpow
    exact ha.fun_sub hb
  have h2 : HasDerivAt (fun y : ℝ ↦ -2 * y - 6 * y ^ 5 * Real.exp (-t))
      (-2 - 30 * x ^ 4 * Real.exp (-t)) x := by
    have ha : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    have hb : HasDerivAt (fun y : ℝ ↦ 6 * y ^ 5 * Real.exp (-t))
        (30 * x ^ 4 * Real.exp (-t)) x := by
      have hfn : (fun y ↦ 6 * y ^ 5 * Real.exp (-t)) =
          fun y ↦ (6 * Real.exp (-t)) * y ^ 5 := by ext y; ring
      rw [hfn]
      simpa [mul_assoc, mul_comm] using
        ((hasDerivAt_pow 5 x).const_mul (6 * Real.exp (-t))).congr_deriv (by ring)
    exact ha.sub hb
  have hderiv_eq : deriv (fun y ↦ ex1Exact y t) =
      fun y ↦ -2 * y - 6 * y ^ 5 * Real.exp (-t) := by
    ext y; exact (h1 y).deriv
  have hid2 : iteratedDeriv 2 (fun y ↦ ex1Exact y t) x = -2 - 30 * x ^ 4 * Real.exp (-t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    exact h2.deriv
  have ht : HasDerivAt (fun τ ↦ ex1Exact x τ) (Real.exp (-t) * (x ^ 6 - 1)) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hmul := hexp.mul_const (x ^ 6 - 1)
    simpa [ex1Exact_def, mul_comm, mul_assoc] using (hasDerivAt_const t (1 - x ^ 2)).fun_sub hmul
  have hrhs : iteratedDeriv 2 (fun y ↦ ex1Exact y t) x + ex1Forcing x t =
      Real.exp (-t) * (x ^ 6 - 1) := by
    rw [hid2, ex1Forcing_def]; ring
  rwa [hrhs]

/-- Initial condition for `ex1Exact`: `u^ℓ(x, 0) = (1 - x^2) - (x^6 - 1)`. -/
theorem ex1Exact_ic (x : ℝ) : ex1Exact x 0 = (1 - x ^ 2) - (x ^ 6 - 1) := by
  simp [ex1Exact_def]

/-- Homogeneous boundary conditions for `ex1Exact` at `x = ±1`. -/
theorem ex1Exact_bc (t : ℝ) : ex1Exact (-1) t = 0 ∧ ex1Exact 1 t = 0 := by
  simp [ex1Exact_def]; norm_num

/-- Nonnegative local benchmark solution `u^ℓ(x, t) = e^{-t}(1 - x)^2 (1 + x)^2 x^2`. -/
noncomputable def ex2Exact (x t : ℝ) : ℝ :=
  Real.exp (-t) * (1 - x) ^ 2 * (1 + x) ^ 2 * x ^ 2

/-- Definitional characterization of `ex2Exact`. -/
theorem ex2Exact_def (x t : ℝ) :
    ex2Exact x t = Real.exp (-t) * (1 - x) ^ 2 * (1 + x) ^ 2 * x ^ 2 := rfl

/-- External forcing for `ex2Exact`:
`f(x, t) = -e^{-t}((x - x^3)^2 + (2 - 24 x^2 + 30 x^4))`. -/
noncomputable def ex2Forcing (x t : ℝ) : ℝ :=
  -Real.exp (-t) * ((x - x ^ 3) ^ 2 + (2 - 24 * x ^ 2 + 30 * x ^ 4))

/-- Definitional characterization of `ex2Forcing`. -/
theorem ex2Forcing_def (x t : ℝ) :
    ex2Forcing x t = -Real.exp (-t) * ((x - x ^ 3) ^ 2 + (2 - 24 * x ^ 2 + 30 * x ^ 4)) := rfl

/-- `ex2Exact` satisfies the 1D local diffusion PDE `u_t = u_{xx} + f` everywhere on `ℝ × ℝ`. -/
theorem ex2Exact_pde (x t : ℝ) :
    HasDerivAt (fun τ ↦ ex2Exact x τ)
      (iteratedDeriv 2 (fun y ↦ ex2Exact y t) x + ex2Forcing x t) t := by
  have hex2_poly : ∀ y : ℝ,
      ex2Exact y t = Real.exp (-t) * (y ^ 2 - 2 * y ^ 4 + y ^ 6) := by
    intro y; rw [ex2Exact_def]; ring
  have h1 : ∀ y : ℝ, HasDerivAt (fun z ↦ ex2Exact z t)
      (Real.exp (-t) * (2 * y - 8 * y ^ 3 + 6 * y ^ 5)) y := by
    intro y
    have hfn : (fun z ↦ ex2Exact z t) = fun z ↦ Real.exp (-t) * (z ^ 2 - 2 * z ^ 4 + z ^ 6) := by
      ext z; exact hex2_poly z
    rw [hfn]
    have hp := (((hasDerivAt_pow 2 y).sub ((hasDerivAt_pow 4 y).const_mul 2)).add
      (hasDerivAt_pow 6 y)).const_mul (Real.exp (-t))
    exact hp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-t) * (2 * y - 8 * y ^ 3 + 6 * y ^ 5))
      (Real.exp (-t) * (2 - 24 * x ^ 2 + 30 * x ^ 4)) x := by
    have hp := ((((hasDerivAt_id x).const_mul 2).sub
      ((hasDerivAt_pow 3 x).const_mul 8)).add ((hasDerivAt_pow 5 x).const_mul 6)).const_mul
      (Real.exp (-t))
    exact hp.congr_deriv (by ring)
  have hderiv_eq : deriv (fun y ↦ ex2Exact y t) =
      fun y ↦ Real.exp (-t) * (2 * y - 8 * y ^ 3 + 6 * y ^ 5) := by
    ext y; exact (h1 y).deriv
  have hid2 : iteratedDeriv 2 (fun y ↦ ex2Exact y t) x =
      Real.exp (-t) * (2 - 24 * x ^ 2 + 30 * x ^ 4) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    exact h2.deriv
  have ht : HasDerivAt (fun τ ↦ ex2Exact x τ)
      (-Real.exp (-t) * (1 - x) ^ 2 * (1 + x) ^ 2 * x ^ 2) t := by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hmul := ((hexp.mul_const ((1 - x) ^ 2)).mul_const ((1 + x) ^ 2)).mul_const (x ^ 2)
    simpa [ex2Exact_def, mul_assoc] using hmul
  have hrhs : iteratedDeriv 2 (fun y ↦ ex2Exact y t) x + ex2Forcing x t =
      -Real.exp (-t) * (1 - x) ^ 2 * (1 + x) ^ 2 * x ^ 2 := by
    rw [hid2, ex2Forcing_def]; ring
  rwa [hrhs]

/-- Global nonnegativity of `ex2Exact`. -/
theorem ex2Exact_nonneg (x t : ℝ) : 0 ≤ ex2Exact x t := by
  rw [ex2Exact_def]; positivity

/-- Homogeneous boundary conditions for `ex2Exact` at `x = ±1`. -/
theorem ex2Exact_bc (t : ℝ) : ex2Exact (-1) t = 0 ∧ ex2Exact 1 t = 0 := by
  simp [ex2Exact_def]

/-- The forcing `ex2Forcing` changes sign on `(-1, 1)` (`-2 < 0` at `x = 0` vs
`127 / 64 > 0` at `x = 1 / 2`), so nonnegativity cannot be inferred from the nonpositive-forcing
dynamic maximum principle. -/
theorem ex2Forcing_sign_change :
    ex2Forcing 0 0 = -2 ∧ ex2Forcing (1 / 2) 0 = 127 / 64 := by
  simp [ex2Forcing_def]; norm_num

/-- Dynamic discrete maximum principle violation for `origDiscreteQNLOp`:
for `N = 4, r = 2, N_T = 1, T = 1 / 64` (`Δt / Δx^2 = 1 / 4`), constant kernel profile
`constKernelProfile`, zero forcing and zero boundary data (`q = 0`), and nonpositive initial
data `g k = if k = 7 then -1 else 0 ≤ 0`, one explicit Euler step of `origDiscreteQNLOp`
produces `u_5^1 = 1 / 64 > 0`, exceeding `max {g, q} = 0`. -/
theorem origDiscreteQNLOp_violates_dmp :
    ∃ (N r N_T : ℕ) (T : ℝ) (u f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ),
      1 ≤ r ∧ r ≤ N ∧ 0 < T ∧ 1 ≤ N_T ∧ Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 ∧
      (∀ i ∈ interiorIdx N, ∀ n < N_T,
        (u i (n + 1) - u i n) / Δt T N_T =
          origDiscreteQNLOp N r (rescaledKernel (horizon N r) constKernelProfile)
            (fun k ↦ u k n) i + f i n) ∧
      (∀ i ∈ totalIdx N r, u i 0 = g i) ∧
      (∀ i ∈ bdryIdx N r, ∀ n, u i n = q i n) ∧
      (∀ i ∈ interiorIdx N, ∀ n < N_T, f i n ≤ 0) ∧
      (∀ i ∈ totalIdx N r, g i ≤ 0) ∧
      (∀ i ∈ bdryIdx N r, ∀ n ≤ N_T, q i n ≤ 0) ∧
      ∃ i ∈ totalIdx N r, ∃ n ≤ N_T, 0 < u i n := by
  let N : ℕ := 4
  let r : ℕ := 2
  let N_T : ℕ := 1
  let T : ℝ := 1 / 64
  let γ_δ := rescaledKernel (horizon N r) constKernelProfile
  let g : ℤ → ℝ := fun k ↦ if k = 7 then -1 else 0
  let u : ℤ → ℕ → ℝ := fun i n ↦
    if n = 0 then g i
    else if i ∈ interiorIdx N then g i + Δt T N_T * origDiscreteQNLOp N r γ_δ g i
    else 0
  have hhor : horizon N r = 1 / 2 := by simp [N, r, horizon_def, Δx_def]; norm_num
  have hker : ∀ s ∈ Icc (0 : ℝ) (1 / 2), γ_δ s = 24 := by
    intro s hs
    dsimp only [γ_δ]
    rw [rescaledKernel_constKernelProfile_eq (by rw [hhor]; norm_num), hhor]
    have hmem : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [hs.1], hs.2⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    norm_num
  have hw1 : weight1 N γ_δ 2 = 9 / 4 := by
    rw [weight1_def]
    have ha : (((2 - 1 : ℕ) : ℝ) * Δx N) = 1 / 4 := by simp [N, Δx_def]
    have hb : ((2 : ℕ) : ℝ) * Δx N = 1 / 2 := by simp [N, Δx_def]; norm_num
    rw [ha, hb]
    have hcongr : ∫ s in (1 / 4 : ℝ)..(1 / 2), s * γ_δ s =
        ∫ s in (1 / 4 : ℝ)..(1 / 2), 24 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      rw [hker s ⟨by linarith [hs.1], hs.2⟩]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hw2 : weight2 N γ_δ 2 = 7 / 8 := by
    rw [weight2_def]
    have ha : (((2 - 1 : ℕ) : ℝ) * Δx N) = 1 / 4 := by simp [N, Δx_def]
    have hb : ((2 : ℕ) : ℝ) * Δx N = 1 / 2 := by simp [N, Δx_def]; norm_num
    rw [ha, hb]
    have hcongr : ∫ s in (1 / 4 : ℝ)..(1 / 2), s ^ 2 * γ_δ s =
        ∫ s in (1 / 4 : ℝ)..(1 / 2), 24 * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hs
      rw [hker s ⟨by linarith [hs.1], hs.2⟩]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hop5 : origDiscreteQNLOp N r γ_δ g 5 = 1 := by
    rw [origDiscreteQNLOp_of_gt_of_le N r γ_δ g (by norm_num [N]) (by norm_num [N, r])]
    have hS : Finset.Icc (5 - (N : ℤ)).toNat r = {1, 2} := by decide
    have hdx4 : Δx N = 1 / 4 := by simp [N, Δx_def]
    rw [hS, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hI1 : ∫ s in (gridPt N 5)..(horizon N r), s * γ_δ s = 9 / 4 := by
      have hg5 : gridPt N 5 = 1 / 4 := by simp [N, gridPt_apply, Δx_def]
      rw [hg5, hhor]
      have hcongr : ∫ s in (1 / 4 : ℝ)..(1 / 2), s * γ_δ s =
          ∫ s in (1 / 4 : ℝ)..(1 / 2), 24 * s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hs
        rw [hker s ⟨by linarith [hs.1], hs.2⟩]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
      norm_num
    have hI0 : ∫ s in (0 : ℝ)..(gridPt N 5), s ^ 2 * γ_δ s = 1 / 8 := by
      have hg5 : gridPt N 5 = 1 / 4 := by simp [N, gridPt_apply, Δx_def]
      rw [hg5]
      have hcongr : ∫ s in (0 : ℝ)..(1 / 4), s ^ 2 * γ_δ s =
          ∫ s in (0 : ℝ)..(1 / 4), 24 * s ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hs
        rw [hker s ⟨hs.1, by linarith [hs.2]⟩]; ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hg5 : gridPt N 5 = 1 / 4 := by simp [N, gridPt_apply, Δx_def]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hg_vals : g (5 + 1) = 0 ∧ g 5 = 0 ∧ g (5 - 1) = 0 ∧
        g (5 + 2) = -1 ∧ g (5 - 2) = 0 := by norm_num [g]
    rw [hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2.1, hg_vals.2.2.2.2,
      hw1, hw2, hdx4, hI1, hI0, hg5]
    norm_num
  refine ⟨N, r, N_T, T, u, (fun _ _ ↦ 0), g, (fun _ _ ↦ 0),
    by norm_num [r], by norm_num [r, N], by norm_num [T], by norm_num [N_T], ?_, ?_, ?_, ?_,
    fun _ _ _ _ ↦ le_rfl, fun k _ ↦ by dsimp only [g]; split_ifs <;> norm_num,
    fun _ _ _ _ ↦ le_rfl, ?_⟩
  · simp [T, N_T, N, Δt_def, Δx_def]; norm_num
  · intro i hi n hn
    have hn0 : n = 0 := by omega
    subst hn0
    have hdt : Δt T N_T ≠ 0 := Δt_ne_zero (by norm_num [T]) (by norm_num [N_T])
    have hu1 : u i (0 + 1) = g i + Δt T N_T * origDiscreteQNLOp N r γ_δ g i := by
      dsimp only [u]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hu0 : u i 0 = g i := by simp [u]
    have hu0_fn : (fun k ↦ u k 0) = g := by ext k; simp [u]
    rw [hu1, hu0, hu0_fn, add_zero]
    dsimp only [γ_δ]
    field_simp [hdt]
    ring
  · intro i _; simp [u]
  · intro i hi n
    cases n with
    | zero =>
      have hne : i ≠ 7 := by
        simp only [mem_bdryIdx, N, r] at hi; omega
      simp [u, g, hne]
    | succ m =>
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      dsimp only [u]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  · refine ⟨5, by simp [N, r, mem_totalIdx, mem_interiorIdx], 1, le_rfl, ?_⟩
    have h5 : (5 : ℤ) ∈ interiorIdx N := by simp [N, mem_interiorIdx]
    have hdt : Δt T N_T = 1 / 64 := by simp [T, N_T, Δt_def]
    have hu5 : u 5 1 = g 5 + Δt T N_T * origDiscreteQNLOp N r γ_δ g 5 := by
      dsimp only [u]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h5 h)]
    rw [hu5, show g 5 = 0 by norm_num [g], hop5, hdt]
    norm_num

end BenchmarkExamples

/-! ### 2. Discrete Existence and Intended-Domain Non-Vacuity -/

section ExistenceAndInhabitation

/-- Recursive explicit-Euler discrete QNL sequence on `ℤ × ℕ` for any spatial operator `L`. -/
noncomputable def discreteEulerSeq (L : (ℤ → ℝ) → ℤ → ℝ) (N r N_T : ℕ) (T : ℝ)
    (f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0 => fun i ↦ if i ∈ totalIdx N r then g i else 0
  | n + 1 =>
    let prev := discreteEulerSeq L N r N_T T f g q n
    fun i ↦
      if i ∈ interiorIdx N then prev i + Δt T N_T * (L prev i + f i n)
      else if i ∈ bdryIdx N r then q i (n + 1)
      else 0

/-- Existence of a discrete solution to `IsDiscreteQNLSolution` for arbitrary compatible data. -/
theorem exists_isDiscreteQNLSolution {N r N_T : ℕ} {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (γ_δ : ℝ → ℝ) (f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ)
    (hcompat : ∀ i ∈ bdryIdx N r, g i = q i 0) :
    ∃ u : ℤ → ℕ → ℝ, IsDiscreteQNLSolution N r N_T T γ_δ u f g q := by
  let seq := discreteEulerSeq (discreteQNLOp N r γ_δ) N r N_T T f g q
  refine ⟨fun i n ↦ seq n i, ⟨?_, ?_, ?_⟩⟩
  · intro i hi n _
    have hdt : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
    have hstep : seq (n + 1) i =
        seq n i + Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ seq n k) i + f i n) := by
      simp [seq, discreteEulerSeq, hi]
    rw [hstep]
    field_simp [hdt]
    ring
  · intro i hi; simp [seq, discreteEulerSeq, hi]
  · intro i hi n
    cases n with
    | zero =>
      simp [seq, discreteEulerSeq, bdryIdx_subset_totalIdx N r hi, hcompat i hi]
    | succ m =>
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      simp [seq, discreteEulerSeq, hnot, hi]

/-- Existence of a discrete solution to `IsDiscreteQNLSolutionSec4` for arbitrary compatible
data. -/
theorem exists_isDiscreteQNLSolutionSec4 {N r N_T : ℕ} {T : ℝ} (hT : 0 < T) (hNT : 1 ≤ N_T)
    (γ_δ : ℝ → ℝ) (f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ)
    (hcompat : ∀ i ∈ bdryIdx N r, g i = q i 0) :
    ∃ u : ℤ → ℕ → ℝ, IsDiscreteQNLSolutionSec4 N r N_T T γ_δ u f g q := by
  let seq := discreteEulerSeq (discreteQNLOpSec4 N r γ_δ) N r N_T T f g q
  refine ⟨fun i n ↦ seq n i, ⟨?_, ?_, ?_⟩⟩
  · intro i hi n _
    have hdt : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
    have hstep : seq (n + 1) i =
        seq n i + Δt T N_T * (discreteQNLOpSec4 N r γ_δ (fun k ↦ seq n k) i + f i n) := by
      simp [seq, discreteEulerSeq, hi]
    rw [hstep]
    field_simp [hdt]
    ring
  · intro i hi; simp [seq, discreteEulerSeq, hi]
  · intro i hi n
    cases n with
    | zero =>
      simp [seq, discreteEulerSeq, bdryIdx_subset_totalIdx N r hi, hcompat i hi]
    | succ m =>
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      simp [seq, discreteEulerSeq, hnot, hi]

/-- Piecewise differentiability gluing lemma on `[a, ∞)`: if `p` has derivative `p'` everywhere
and `p a = p' a = 0`, then `if a ≤ y then p y else 0` is everywhere differentiable with derivative
`if a ≤ x then p' x else 0`. -/
theorem hasDerivAt_piecewise_ge {p p' : ℝ → ℝ} {a : ℝ} (ha0 : p a = 0) (ha1 : p' a = 0)
    (hp : ∀ x : ℝ, HasDerivAt p (p' x) x) (x : ℝ) :
    HasDerivAt (fun y ↦ if a ≤ y then p y else 0) (if a ≤ x then p' x else 0) x := by
  let f : ℝ → ℝ := fun y ↦ if a ≤ y then p y else 0
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.mpr hlt) h))]
    have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by simp [f, not_le.mpr hy]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), ha1]
    have hleft : HasDerivWithinAt f 0 (Iic x) x := by
      have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic x) x :=
        hasDerivWithinAt_const x (Iic x) 0
      refine h0.congr (fun y hy ↦ ?_) (by simp [f, ha0])
      rcases lt_or_eq_of_le hy with hy_lt | rfl
      · simp [f, not_le.mpr hy_lt]
      · simp [f, ha0]
    have hright : HasDerivWithinAt f 0 (Ici x) x := by
      have hp_w : HasDerivWithinAt p 0 (Ici x) x := by
        simpa [ha1] using (hp x).hasDerivWithinAt
      exact hp_w.congr (fun y hy ↦ by simp [f, show x ≤ y from hy]) (by simp [f])
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt.le))]
    have hev : f =ᶠ[nhds x] p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by simp [f, hy.le]
    exact (hp x).congr_of_eventuallyEq hev

/-- Smooth left-glued quartic spline `(x - a)^4` on `[a, ∞)` and `0` on `(-∞, a)`. -/
noncomputable def leftQuarticSpline (a x : ℝ) : ℝ := if a ≤ x then (x - a) ^ 4 else 0

/-- Definitional characterization of `leftQuarticSpline`. -/
theorem leftQuarticSpline_def (a x : ℝ) :
    leftQuarticSpline a x = if a ≤ x then (x - a) ^ 4 else 0 := rfl

/-- Smooth right-glued quartic spline `(b - x)^4` on `(-∞, b]` and `0` on `(b, ∞)`. -/
noncomputable def rightQuarticSpline (b x : ℝ) : ℝ := if x ≤ b then (b - x) ^ 4 else 0

/-- Definitional characterization of `rightQuarticSpline`. -/
theorem rightQuarticSpline_def (b x : ℝ) :
    rightQuarticSpline b x = if x ≤ b then (b - x) ^ 4 else 0 := rfl

/-- First derivative of `leftQuarticSpline a`. -/
theorem hasDerivAt_leftQuarticSpline (a x : ℝ) :
    HasDerivAt (leftQuarticSpline a) (if a ≤ x then 4 * (x - a) ^ 3 else 0) x := by
  refine @hasDerivAt_piecewise_ge (fun y ↦ (y - a) ^ 4) (fun y ↦ 4 * (y - a) ^ 3) a
    (by simp) (by simp) (fun y ↦ ?_) x
  have hsub : HasDerivAt (fun z : ℝ ↦ z - a) 1 y := by simpa using (hasDerivAt_id y).sub_const a
  simpa [mul_one] using (hsub.fun_pow 4).congr_deriv (by ring)

/-- `leftQuarticSpline a` belongs to `C^3(ℝ)`. -/
theorem contDiff_leftQuarticSpline (a : ℝ) : ContDiff ℝ 3 (leftQuarticSpline a) := by
  let L0 : ℝ → ℝ := leftQuarticSpline a
  let L1 : ℝ → ℝ := fun x ↦ if a ≤ x then 4 * (x - a) ^ 3 else 0
  let L2 : ℝ → ℝ := fun x ↦ if a ≤ x then 12 * (x - a) ^ 2 else 0
  let L3 : ℝ → ℝ := fun x ↦ if a ≤ x then 24 * (x - a) else 0
  have hsub : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ z - a) 1 y :=
    fun y ↦ by simpa using (hasDerivAt_id y).sub_const a
  have hd0 : ∀ x, HasDerivAt L0 (L1 x) x := hasDerivAt_leftQuarticSpline a
  have hd1 : ∀ x, HasDerivAt L1 (L2 x) x := fun x ↦
    @hasDerivAt_piecewise_ge (fun y ↦ 4 * (y - a) ^ 3) (fun y ↦ 12 * (y - a) ^ 2) a
      (by simp) (by simp) (fun y ↦
        (((hsub y).pow 3).const_mul 4).congr_deriv (by ring)) x
  have hd2 : ∀ x, HasDerivAt L2 (L3 x) x := fun x ↦
    @hasDerivAt_piecewise_ge (fun y ↦ 12 * (y - a) ^ 2) (fun y ↦ 24 * (y - a)) a
      (by simp) (by simp) (fun y ↦
        (((hsub y).pow 2).const_mul 12).congr_deriv (by ring)) x
  have hc3 : Continuous L3 := by
    refine Continuous.if (fun y hy ↦ ?_) (continuous_const.mul (continuous_id.sub continuous_const))
      continuous_const
    change y ∈ frontier (Ici a) at hy
    rw [frontier_Ici] at hy
    subst hy
    simp
  have h2 : ContDiff ℝ 1 L2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hd2 x).differentiableAt, ?_⟩
    simpa only [show deriv L2 = L3 from funext fun x ↦ (hd2 x).deriv] using hc3
  have h1 : ContDiff ℝ 2 L1 := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd1 x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    simpa only [show deriv L1 = L2 from funext fun x ↦ (hd1 x).deriv] using h2
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hd0 x).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hderiv0 : deriv (leftQuarticSpline a) = L1 := funext fun x ↦ (hd0 x).deriv
  rw [hderiv0]
  exact h1

private lemma rightQuarticSpline_eq_comp (b : ℝ) :
    rightQuarticSpline b = fun y ↦ leftQuarticSpline (-b) (-y) := by
  ext y
  dsimp only [rightQuarticSpline, leftQuarticSpline]
  by_cases hy : y ≤ b
  · have hy' : -b ≤ -y := neg_le_neg_iff.mpr hy
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hy' h)]
    ring
  · have hy' : ¬(-b ≤ -y) := fun h ↦ hy (neg_le_neg_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hy')]

/-- First derivative of `rightQuarticSpline b`. -/
theorem hasDerivAt_rightQuarticSpline (b x : ℝ) :
    HasDerivAt (rightQuarticSpline b) (if x ≤ b then -4 * (b - x) ^ 3 else 0) x := by
  rw [rightQuarticSpline_eq_comp]
  have hcomp := (hasDerivAt_leftQuarticSpline (-b) (-x)).comp x (hasDerivAt_neg x)
  refine hcomp.congr_deriv ?_
  by_cases hx : x ≤ b
  · have hx' : -b ≤ -x := neg_le_neg_iff.mpr hx
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx' h)]
    ring
  · have hx' : ¬(-b ≤ -x) := fun h ↦ hx (neg_le_neg_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx')]
    ring

/-- `rightQuarticSpline b` belongs to `C^3(ℝ)`. -/
theorem contDiff_rightQuarticSpline (b : ℝ) : ContDiff ℝ 3 (rightQuarticSpline b) := by
  rw [rightQuarticSpline_eq_comp]
  exact (contDiff_leftQuarticSpline (-b)).comp contDiff_neg

/-- Concrete `C^3(ℝ)` spatial profile `φ(x) = (x + 1)^4 (1 - x)` for `x ≥ -1` and `0` for
`x < -1`, vanishing on `(-∞, -1] ∪ {1}` with `φ(0) = 1`. -/
noncomputable def phiBump (x : ℝ) : ℝ := leftQuarticSpline (-1) x * (1 - x)

/-- Definitional characterization of `phiBump`. -/
theorem phiBump_def (x : ℝ) :
    phiBump x = if -1 ≤ x then (x + 1) ^ 4 * (1 - x) else 0 := by
  simp only [phiBump, leftQuarticSpline, sub_neg_eq_add]
  split_ifs <;> ring

/-- `phiBump` belongs to `C^3(ℝ)`. -/
theorem contDiff_phiBump : ContDiff ℝ 3 phiBump :=
  (contDiff_leftQuarticSpline (-1)).mul (contDiff_const.sub contDiff_id)

/-- Concrete `C^3(ℝ)` spatial bump `χ(x) = (x + 1)^4 (-x)^4` on `[-1, 0]` and `0` elsewhere,
vanishing identically on `(-∞, -1] ∪ [0, ∞)` with `χ(-1 / 2) = 1 / 256`. -/
noncomputable def chiBump (x : ℝ) : ℝ := leftQuarticSpline (-1) x * rightQuarticSpline 0 x

/-- Definitional characterization of `chiBump`. -/
theorem chiBump_def (x : ℝ) :
    chiBump x = if x ∈ Icc (-1 : ℝ) 0 then (x + 1) ^ 4 * (-x) ^ 4 else 0 := by
  by_cases h1 : -1 ≤ x <;> by_cases h2 : x ≤ 0 <;>
    simp [chiBump, leftQuarticSpline, rightQuarticSpline, h1, h2]

/-- `chiBump` belongs to `C^3(ℝ)`. -/
theorem contDiff_chiBump : ContDiff ℝ 3 chiBump :=
  (contDiff_leftQuarticSpline (-1)).mul (contDiff_rightQuarticSpline 0)

/-- Concrete `C^3` space-time function `u(x, t) = (1 + t) * phiBump x`. -/
noncomputable def intendedDomainSol (x t : ℝ) : ℝ := (1 + t) * phiBump x

/-- Definitional characterization of `intendedDomainSol`. -/
theorem intendedDomainSol_def (x t : ℝ) : intendedDomainSol x t = (1 + t) * phiBump x := rfl

/-- Matching QNL forcing for `intendedDomainSol`:
`f(x, t) = phiBump x - qnlOpNonlocalInterface δ γ_δ (fun y ↦ intendedDomainSol y t) x`. -/
noncomputable def intendedDomainForcing (δ : ℝ) (γ_δ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  phiBump x - qnlOpNonlocalInterface δ γ_δ (fun y ↦ intendedDomainSol y t) x

/-- Definitional characterization of `intendedDomainForcing`. -/
theorem intendedDomainForcing_def (δ : ℝ) (γ_δ : ℝ → ℝ) (x t : ℝ) :
    intendedDomainForcing δ γ_δ x t =
      phiBump x - qnlOpNonlocalInterface δ γ_δ (fun y ↦ intendedDomainSol y t) x := rfl

private lemma qnlOpNonlocalInterface_smul (δ : ℝ) (γ_δ : ℝ → ℝ) (c : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    qnlOpNonlocalInterface δ γ_δ (fun y ↦ c * v y) x =
      c * qnlOpNonlocalInterface δ γ_δ v x := by
  rw [qnlOpNonlocalInterface_def, qnlOpNonlocalInterface_def]
  dsimp only
  split_ifs
  · simp only [nonlocalOp_def]
    have heq : (fun s ↦ (c * v (x + s) - c * v x) * γ_δ s) =
        fun s ↦ c * ((v (x + s) - v x) * γ_δ s) := by ext s; ring
    rw [heq, intervalIntegral.integral_const_mul]
  · simp only [transitionalOp_def]
    have heq1 : (fun s ↦ γ_δ s * (c * v (x - s) - c * v x)) =
        fun s ↦ c * (γ_δ s * (v (x - s) - v x)) := by ext s; ring
    have hd1 : deriv (fun y ↦ c * v y) x = c * deriv v x := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_one, show (fun y ↦ c * v y) = c • v from rfl]
      exact iteratedDeriv_const_smul_field (n := 1) c v
    have hd2 : iteratedDeriv 2 (fun y ↦ c * v y) x = c * iteratedDeriv 2 v x := by
      rw [show (fun y ↦ c * v y) = c • v from rfl]
      exact iteratedDeriv_const_smul_field (n := 2) c v
    rw [heq1, intervalIntegral.integral_const_mul, hd1, hd2]
    ring
  · rw [show (fun y ↦ c * v y) = c • v from rfl]
    exact iteratedDeriv_const_smul_field (n := 2) c v

/-- **Intended-Domain Joint Non-Vacuity**: for `δ = 1 / 2`, `T = 1`, `γ = constKernelProfile`,
`intendedDomainSol` and `intendedDomainForcing` jointly satisfy every hypothesis of
`qnl_convergence` (and hence `qnl_consistency`) with `intendedDomainSol 0 0 = 1 ≠ 0` and
existence of discrete solutions for every valid grid `(N, r, N_T)`. -/
theorem intendedDomain_satisfies_qnl_convergence :
    let δ : ℝ := 1 / 2
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u := intendedDomainSol
    let f := intendedDomainForcing δ γ_δ
    intendedDomainSol 0 0 = 1 ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
        HasDerivAt (fun τ ↦ u x τ)
          (qnlOpNonlocalInterface δ γ_δ (fun y ↦ u y t) x + f x t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) ∧
      (∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
        ∃ u_disc : ℤ → ℕ → ℝ,
          IsDiscreteQNLSolution N r N_T T γ_δ u_disc
            (fun k n ↦ f (gridPt N k) (timePt T N_T n))
            (fun k ↦ if k ∈ interiorIdx N then phiBump (gridPt N k) else 0)
            (fun _ _ ↦ 0) ∧
          ∃ C > 0, ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
            Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
            |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T)) := by
  dsimp only
  have hu_cd : ContDiffOn ℝ 3 (Function.uncurry intendedDomainSol)
      (Icc (-1 - (1 / 2 : ℝ)) 1 ×ˢ Icc 0 1) := by
    have hfull : ContDiff ℝ 3 (Function.uncurry intendedDomainSol) :=
      (contDiff_const.add contDiff_snd).mul (contDiff_phiBump.comp contDiff_fst)
    exact hfull.contDiffOn
  have hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ intendedDomainSol x τ)
        (qnlOpNonlocalInterface (1 / 2) (rescaledKernel (1 / 2) constKernelProfile)
            (fun y ↦ intendedDomainSol y t) x +
          intendedDomainForcing (1 / 2) (rescaledKernel (1 / 2) constKernelProfile) x t) t := by
    intro x _ t _
    have hd : HasDerivAt (fun τ ↦ intendedDomainSol x τ) (phiBump x) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul_const (phiBump x)
      simpa [intendedDomainSol_def] using h
    simpa [intendedDomainForcing_def] using hd
  have hbc : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ Icc (-1 - (1 / 2 : ℝ)) (-1), intendedDomainSol x t = 0) ∧
        intendedDomainSol 1 t = 0 := by
    intro t _
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [intendedDomainSol_def, phiBump_def]
      split_ifs with hge
      · have hx_eq : x = -1 := le_antisymm hx.2 hge
        simp [hx_eq]
      · simp
    · simp [intendedDomainSol_def, phiBump_def]
  have hf : ∀ x ∈ Ioo (-1 : ℝ) 1,
      ContinuousWithinAt
        (intendedDomainForcing (1 / 2) (rescaledKernel (1 / 2) constKernelProfile) x)
        (Icc 0 1) 0 := by
    intro x _
    have heq : intendedDomainForcing (1 / 2) (rescaledKernel (1 / 2) constKernelProfile) x =
        fun t ↦ phiBump x - (1 + t) * qnlOpNonlocalInterface (1 / 2)
          (rescaledKernel (1 / 2) constKernelProfile) phiBump x := by
      ext t
      simp only [intendedDomainForcing_def, intendedDomainSol_def]
      rw [qnlOpNonlocalInterface_smul]
    rw [heq]
    exact (continuous_const.sub
      ((continuous_const.add continuous_id).mul continuous_const)).continuousAt.continuousWithinAt
  obtain ⟨C, hC_pos, hconv⟩ := qnl_convergence (u₀ := phiBump)
    (by norm_num) (by norm_num) (by norm_num) isQNLProfile_constKernelProfile hu_cd hpde
    (fun x _ ↦ by simp [intendedDomainSol_def]) hbc hf
  refine ⟨by simp [intendedDomainSol_def, phiBump_def], hu_cd, hpde, hbc, hf, ?_⟩
  intro N r N_T hN hr hrN hNT hhor
  obtain ⟨u_disc, hu_disc⟩ := exists_isDiscreteQNLSolution (T := 1) (by norm_num) hNT
    (rescaledKernel (1 / 2) constKernelProfile)
    (fun k n ↦ intendedDomainForcing (1 / 2) (rescaledKernel (1 / 2) constKernelProfile)
      (gridPt N k) (timePt 1 N_T n))
    (fun k ↦ if k ∈ interiorIdx N then phiBump (gridPt N k) else 0)
    (fun _ _ ↦ 0)
    (fun i hi ↦ by
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      simp [hnot])
  exact ⟨u_disc, hu_disc, C, hC_pos, fun n hn i hi hcfl ↦
    hconv hN hr hrN hNT hhor hcfl hu_disc n hn i hi⟩

/-- **Intended-Domain Joint Non-Vacuity for Unmodified `IsQNLSolution`**: for `δ = 1 / 16`,
`T = 1`, `γ = constKernelProfile`, `u(x, t) = chiBump x` and stationary forcing
`f(x, t) = -qnlOp δ γ_δ chiBump x` jointly satisfy `IsQNLSolution`, `ContDiffOn ℝ 3`, the
`x = 0` interface-matching condition, and `qnl_convergence_of_isQNLSolution_of_interface_match`,
with `chiBump (-1 / 2) = 1 / 256 ≠ 0`. -/
theorem intendedDomain_satisfies_isQNLSolution_convergence :
    let δ : ℝ := 1 / 16
    let T : ℝ := 1
    let γ_δ := rescaledKernel δ constKernelProfile
    let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
    let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
    chiBump (-1 / 2) = 1 / 256 ∧
      IsQNLSolution δ T γ_δ u f chiBump ∧
      ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) ∧
      nonlocalOp δ γ_δ chiBump 0 = transitionalOp δ γ_δ chiBump 0 ∧
      (∀ {N r N_T : ℕ}, 1 ≤ N → 1 ≤ r → r ≤ N → 1 ≤ N_T → horizon N r = δ →
        ∃ u_disc : ℤ → ℕ → ℝ,
          IsDiscreteQNLSolution N r N_T T γ_δ u_disc
            (fun k n ↦ f (gridPt N k) (timePt T N_T n))
            (fun k ↦ if k ∈ interiorIdx N then chiBump (gridPt N k) else 0)
            (fun _ _ ↦ 0) ∧
          ∃ C > 0, ∀ n ≤ N_T, ∀ i ∈ totalIdx N r,
            Δt T N_T / (Δx N) ^ 2 ≤ 1 / 4 →
            |u (gridPt N i) (timePt T N_T n) - u_disc i n| ≤ T * C * (Δx N + Δt T N_T)) := by
  dsimp only
  let δ : ℝ := 1 / 16
  let T : ℝ := 1
  let γ_δ := rescaledKernel δ constKernelProfile
  let u : ℝ → ℝ → ℝ := fun x _ ↦ chiBump x
  let f : ℝ → ℝ → ℝ := fun x _ ↦ -qnlOp δ γ_δ chiBump x
  have hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) :=
    (contDiff_chiBump.comp contDiff_fst).contDiffOn
  have hu_sol : IsQNLSolution δ T γ_δ u f chiBump := by
    refine ⟨?_, fun _ _ ↦ rfl, ?_⟩
    · intro x _ t _
      simpa [u, f] using hasDerivAt_const t (chiBump x)
    · intro _ _
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [u, chiBump_def]
        split_ifs with hmem
        · have hx_eq : x = -1 := le_antisymm hx.2 hmem.1
          simp [hx_eq]
        · rfl
      · simp [u, chiBump_def]
  have hmatch : nonlocalOp δ γ_δ chiBump 0 = transitionalOp δ γ_δ chiBump 0 := by
    have h0 : chiBump 0 = 0 := by simp [chiBump_def]
    have hd1 : deriv chiBump 0 = 0 := by
      have hderiv0 : HasDerivAt (rightQuarticSpline 0) 0 0 := by
        simpa using hasDerivAt_rightQuarticSpline 0 0
      have hL : HasDerivAt (leftQuarticSpline (-1)) (4 * (0 - (-1 : ℝ)) ^ 3) 0 := by
        simpa using hasDerivAt_leftQuarticSpline (-1) 0
      have hr0 : rightQuarticSpline 0 0 = 0 := by simp [rightQuarticSpline]
      have hprod := hL.mul hderiv0
      simp only [hr0, mul_zero, add_zero] at hprod
      exact hprod.deriv
    have hker_eq : ∀ s ∈ Icc (-δ) δ, γ_δ s = 3 / δ ^ 3 := fun s hs ↦ by
      dsimp only [γ_δ]
      rw [rescaledKernel_constKernelProfile_eq (by norm_num [δ]),
        ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hneg_int : IntervalIntegrable (fun s ↦ (chiBump (0 + s) - chiBump 0) * γ_δ s)
        volume (-δ) 0 := by
      have hcongr : EqOn (fun s ↦ (chiBump (0 + s) - chiBump 0) * γ_δ s)
          (fun s ↦ chiBump s * (3 / δ ^ 3)) (uIoc (-δ) 0) := by
        intro s hs
        rw [uIoc_of_le (by norm_num [δ])] at hs
        have hmem : s ∈ Icc (-δ) δ := ⟨hs.1.le, hs.2.trans (by norm_num [δ])⟩
        dsimp only
        rw [zero_add, h0, sub_zero, hker_eq s hmem]
      have hcont : Continuous (fun s ↦ chiBump s * (3 / δ ^ 3)) :=
        contDiff_chiBump.continuous.mul continuous_const
      exact (hcont.intervalIntegrable (-δ) 0).congr hcongr.symm
    have hpos_int : IntervalIntegrable (fun s ↦ (chiBump (0 + s) - chiBump 0) * γ_δ s)
        volume 0 δ := by
      have hcongr : EqOn (fun s ↦ (chiBump (0 + s) - chiBump 0) * γ_δ s)
          (fun _ ↦ (0 : ℝ)) (uIoc 0 δ) := by
        intro s hs
        rw [uIoc_of_le (by norm_num [δ])] at hs
        have hcs : chiBump s = 0 := by
          simp only [chiBump_def, mem_Icc]
          split_ifs with hmem
          · exact False.elim (not_le.mpr hs.1 hmem.2)
          · rfl
        dsimp only
        rw [zero_add, hcs, h0, sub_self, zero_mul]
      exact (intervalIntegrable_const (c := (0 : ℝ))).congr hcongr.symm
    have hpos_zero : ∫ s in (0 : ℝ)..δ, (chiBump (0 + s) - chiBump 0) * γ_δ s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..δ, (chiBump (0 + s) - chiBump 0) * γ_δ s =
          ∫ _ in (0 : ℝ)..δ, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by norm_num [δ])] at hs
        have hcs : chiBump s = 0 := by
          simp only [chiBump_def, mem_Icc]
          split_ifs with hmem
          · have : s = 0 := le_antisymm hmem.2 hs.1
            simp [this]
          · rfl
        rw [zero_add, hcs, h0, sub_self, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    have hneg_eq : ∫ s in (-δ)..0, (chiBump (0 + s) - chiBump 0) * γ_δ s =
        ∫ s in (0 : ℝ)..δ, γ_δ s * (chiBump (0 - s) - chiBump 0) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := -δ) (b := 0)
        (f := fun s ↦ γ_δ s * (chiBump (0 - s) - chiBump 0))
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [γ_δ]
      rw [rescaledKernel_neg]
      simp only [zero_add, sub_neg_eq_add]
      ring
    rw [nonlocalOp_def, transitionalOp_def]
    dsimp only
    rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int,
      hpos_zero, add_zero, hneg_eq, hd1]
    simp
  obtain ⟨C, hC_pos, hconv⟩ := qnl_convergence_of_isQNLSolution_of_interface_match
    (by norm_num) (by norm_num) (by norm_num) isQNLProfile_constKernelProfile hu_sol hu_cd
    (fun x _ ↦ continuousWithinAt_const) (fun _ _ ↦ hmatch)
  refine ⟨by norm_num [chiBump_def], hu_sol, hu_cd, hmatch, ?_⟩
  intro N r N_T hN hr hrN hNT hhor
  obtain ⟨u_disc, hu_disc⟩ := exists_isDiscreteQNLSolution (T := T) (by norm_num [T]) hNT γ_δ
    (fun k n ↦ f (gridPt N k) (timePt T N_T n))
    (fun k ↦ if k ∈ interiorIdx N then chiBump (gridPt N k) else 0)
    (fun _ _ ↦ 0)
    (fun i hi ↦ by
      have hnot : i ∉ interiorIdx N :=
        Finset.disjoint_right.mp (disjoint_interiorIdx_bdryIdx N r) hi
      simp [hnot])
  exact ⟨u_disc, hu_disc, C, hC_pos, fun n hn i hi hcfl ↦
    hconv hN hr hrN hNT hhor hcfl hu_disc n hn i hi⟩

end ExistenceAndInhabitation

end Papers.arxiv_2105_00601
