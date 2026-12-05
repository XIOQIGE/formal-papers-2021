module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Coordinate-free
   exponentials of general multivector (MV) in Cl(p,q) algebras for p+q=3", arXiv:2108.01371
   (v1), https://arxiv.org/abs/2108.01371. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2108_01371.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric Algebra Differential Equations (Section 6)

Formalization of Section 6 (`sec:Application`, `exp3Brno.tex`, lines 774–837) of
`arXiv:2108.01371v1` under standard Lean axioms, covering first-order homogeneous, inhomogeneous
(Duhamel), two-sided exponential, and second-order trigonometric Clifford/Banach-algebra ODEs.

## Main declarations

* `eq1_literal_false`, `eq1_hasDerivAt`, `eq1_iff`: refutation of the literal printed RHS in Eq.
  `eq1` (omitted `A`) and sharp well-posedness/uniqueness for `X' = A * X`, `X 0 = X₀`.
* `eq2_literal_false`, `eq2_hasDerivAt`, `eq2_iff`: refutation of the literal printed RHS in Eq.
  `eq2` (omitted `A`) and sharp Duhamel formula and uniqueness for `X' = A * X + f`, `X 0 = X₀`.
* `eq3_literal_false`, `eq3_hasDerivAt`, `eq3_iff`: refutation of the literal printed RHS in Eq.
  `eq3` (`B * X` instead of `X * B`) in `Cl(p, q)` for all `p + q = 3`, and sharp two-sided
  exponential solution and uniqueness for `X' = A * X + X * B`, `X 0 = X₀`.
* `hasDerivAt_clCosSqrt_smul_sq`, `hasDerivAt_smul_clSincSq_smul_sq`, `eq4_series_solution`,
  `eq4_unique`, `eq4_iff`: termwise derivatives of the entire power-series propagators
  `clCosSqrt ((t ^ 2) • A)` and `t • clSincSq ((t ^ 2) • A)`, giving existence and uniqueness for
  `X'' + A * X = 0`, `X 0 = X₀`, `X' 0 = X₀'` without requiring a square root of `A`.
* `eq5_sqrt_solution`, `eq5_solves_eq4`: identification of the invertible-square-root formula in
  Eq. `eq5` with the series solution of Eq. `eq4` whenever `S : 𝔸ˣ` satisfies `S * S = A`.

## Source correspondence

* `exp3Brno.tex`, Section 6 (`sec:Application`, lines 774–837).

## Formalization Notes

* Eq. `eq1` (line 781) prints `\dd \m{X}(t)/\dd t = \m{X}(t)` instead of `\m{A}\m{X}(t)`.
* Eq. `eq2` (line 790) prints `\dd \m{X}(t)/\dd t = \m{X}(t) + f(t)` instead of
  `\m{A}\m{X}(t) + f(t)`.
* Eq. `eq3` (line 804) prints `\dd \m{X}(t)/\dd t = \m{A}\m{X}(t) + \m{B}\m{X}(t)` instead of
  `\m{A}\m{X}(t) + \m{X}(t)\m{B}`.
-/

public section

open CliffordAlgebra TauCeti
open scoped Nat NNReal Topology

namespace Papers.arxiv_2108_01371

section FirstOrderHomogeneous

/-- Refutation of the literal printed ODE `dX/dt = X` in Eq. `eq1` (`exp3Brno.tex`, line 781)
for `X(t) = exp(t • A) * X₀` in `Cl(p, q)` for all signatures `p, q : ℕ`. -/
theorem eq1_literal_false (p q : ℕ) :
    ∃ A X₀ : CliffordAlgebra (realCliffordForm p q),
      let X : ℝ → CliffordAlgebra (realCliffordForm p q) := fun t ↦ NormedSpace.exp (t • A) * X₀
      ¬(∀ t : ℝ, HasDerivAt X (X t) t) := by
  refine ⟨0, 1, ?_⟩
  intro X h
  have h0 : HasDerivAt X (X 0) 0 := h 0
  have hconst : X = fun _ : ℝ ↦ (1 : CliffordAlgebra (realCliffordForm p q)) := by
    ext t
    simp [X]
  rw [hconst] at h0
  have hd : HasDerivAt (fun _ : ℝ ↦ (1 : CliffordAlgebra (realCliffordForm p q))) 0 0 :=
    hasDerivAt_const 0 (1 : CliffordAlgebra (realCliffordForm p q))
  have heq : (1 : CliffordAlgebra (realCliffordForm p q)) = 0 := h0.unique hd
  exact one_ne_zero heq

/-- Sharp homogeneous first-order derivative: `t ↦ exp(t • A) * X₀` solves
`X'(t) = A * X(t)` (`exp3Brno.tex`, lines 780–783). -/
theorem eq1_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) * X₀)
      (A * (NormedSpace.exp (t • A) * X₀)) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  simpa only [mul_assoc] using hexp.mul_const X₀

/-- Existence and uniqueness characterization of the sharp homogeneous linear ODE
`X'(t) = A * X(t)` with initial condition `X(0) = X₀` (`exp3Brno.tex`, lines 780–783). -/
theorem eq1_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ : 𝔸) (X : ℝ → 𝔸) :
    (X 0 = X₀ ∧ ∀ t : ℝ, HasDerivAt X (A * X t) t) ↔
      X = fun t : ℝ ↦ NormedSpace.exp (t • A) * X₀ := by
  constructor
  · rintro ⟨h0, hderiv⟩
    let v : ℝ → 𝔸 → 𝔸 := fun _ x ↦ A * x
    have hv : ∀ t : ℝ, LipschitzOnWith ‖A‖₊ (v t) Set.univ := by
      intro _
      rw [lipschitzOnWith_univ]
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [v]
      rw [← mul_sub]
      exact norm_mul_le A (x - y)
    let g : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (t • A) * X₀
    exact ODE_solution_unique_univ hv (fun t ↦ ⟨hderiv t, Set.mem_univ _⟩)
      (fun t ↦ ⟨eq1_hasDerivAt A X₀ t, Set.mem_univ _⟩)
      (by rw [h0, zero_smul, NormedSpace.exp_zero, one_mul])
  · rintro rfl
    exact ⟨by simp, fun t ↦ eq1_hasDerivAt A X₀ t⟩

end FirstOrderHomogeneous

section FirstOrderInhomogeneous

/-- Refutation of the literal printed inhomogeneous ODE `dX/dt = X + f` in Eq. `eq2`
(`exp3Brno.tex`, line 790) for the Duhamel formula in `Cl(p, q)` for all `p, q : ℕ`. -/
theorem eq2_literal_false (p q : ℕ) :
    ∃ A X₀ : CliffordAlgebra (realCliffordForm p q),
      ∃ f : ℝ → CliffordAlgebra (realCliffordForm p q),
        Continuous f ∧
          let X : ℝ → CliffordAlgebra (realCliffordForm p q) := fun t ↦
            NormedSpace.exp (t • A) * X₀ +
              ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) * f s
          ¬(∀ t : ℝ, HasDerivAt X (X t + f t) t) := by
  refine ⟨0, 1, 0, continuous_zero, ?_⟩
  intro X h
  have h0 : HasDerivAt X (X 0 + 0) 0 := h 0
  have hconst : X = fun _ : ℝ ↦ (1 : CliffordAlgebra (realCliffordForm p q)) := by
    ext t
    simp [X]
  rw [hconst] at h0
  have hd : HasDerivAt (fun _ : ℝ ↦ (1 : CliffordAlgebra (realCliffordForm p q))) 0 0 :=
    hasDerivAt_const 0 (1 : CliffordAlgebra (realCliffordForm p q))
  have heq : (1 : CliffordAlgebra (realCliffordForm p q)) = 0 := by
    simpa using h0.unique hd
  exact one_ne_zero heq

/-- Sharp Duhamel derivative: for continuous forcing `f : ℝ → 𝔸`,
`t ↦ exp(t • A) * X₀ + ∫ s in 0..t, exp((t - s) • A) * f s` solves
`X'(t) = A * X(t) + f(t)` (`exp3Brno.tex`, lines 789–795). -/
theorem eq2_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ : 𝔸) {f : ℝ → 𝔸} (hf : Continuous f) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp (u • A) * X₀ +
        ∫ s in (0 : ℝ)..u, NormedSpace.exp ((u - s) • A) * f s)
      (A * (NormedSpace.exp (t • A) * X₀ +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) * f s) + f t) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let g : ℝ → 𝔸 := fun s ↦ NormedSpace.exp ((-s) • A) * f s
  have hexp_cont : Continuous (NormedSpace.exp : 𝔸 → 𝔸) :=
    continuous_iff_continuousAt.mpr fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  have hg_cont : Continuous g :=
    (hexp_cont.comp ((continuous_neg.smul continuous_const))).mul hf
  have hsplit : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, NormedSpace.exp ((u - s) • A) * f s) =
        NormedSpace.exp (u • A) * ∫ s in (0 : ℝ)..u, g s := by
    intro u
    let L : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 (NormedSpace.exp (u • A))
    have hcomm := L.intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    change _ = L (∫ s in (0 : ℝ)..u, g s)
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [L, ContinuousLinearMap.mul_apply', g]
    have hc : Commute (u • A) ((-s) • A) := ((Commute.refl A).smul_left u).smul_right (-s)
    rw [← mul_assoc, ← NormedSpace.exp_add_of_commute hc, ← add_smul, sub_eq_add_neg]
  have hI : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hduhamel : HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp (u • A) * ∫ s in (0 : ℝ)..u, g s)
      ((A * NormedSpace.exp (t • A)) * (∫ s in (0 : ℝ)..t, g s) +
        NormedSpace.exp (t • A) * g t) t :=
    hexp.mul hI
  have hduhamel' : HasDerivAt
      (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, NormedSpace.exp ((u - s) • A) * f s)
      (A * (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) * f s) + f t) t := by
    refine (hduhamel.congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)).congr_deriv ?_
    rw [hsplit t]
    have hcancel : NormedSpace.exp (t • A) * g t = f t := by
      dsimp only [g]
      have hc : Commute (t • A) ((-t) • A) := ((Commute.refl A).smul_left t).smul_right (-t)
      rw [← mul_assoc, ← NormedSpace.exp_add_of_commute hc, ← add_smul, add_neg_cancel,
        zero_smul, NormedSpace.exp_zero, one_mul]
    rw [hcancel, mul_assoc]
  have hhom := eq1_hasDerivAt A X₀ t
  refine (hhom.add hduhamel').congr_deriv ?_
  rw [mul_add, add_assoc]

/-- Existence and uniqueness characterization of the sharp inhomogeneous Duhamel problem
`X'(t) = A * X(t) + f(t)` with `X(0) = X₀` (`exp3Brno.tex`, lines 789–795). -/
theorem eq2_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ : 𝔸) {f : ℝ → 𝔸} (hf : Continuous f) (X : ℝ → 𝔸) :
    (X 0 = X₀ ∧ ∀ t : ℝ, HasDerivAt X (A * X t + f t) t) ↔
      X = fun t : ℝ ↦ NormedSpace.exp (t • A) * X₀ +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) * f s := by
  constructor
  · rintro ⟨h0, hderiv⟩
    let v : ℝ → 𝔸 → 𝔸 := fun t x ↦ A * x + f t
    have hv : ∀ t : ℝ, LipschitzOnWith ‖A‖₊ (v t) Set.univ := by
      intro t
      rw [lipschitzOnWith_univ]
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [v]
      rw [add_sub_add_right_eq_sub, ← mul_sub]
      exact norm_mul_le A (x - y)
    let g : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (t • A) * X₀ +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) * f s
    exact ODE_solution_unique_univ hv (fun t ↦ ⟨hderiv t, Set.mem_univ _⟩)
      (fun t ↦ ⟨eq2_hasDerivAt A X₀ hf t, Set.mem_univ _⟩)
      (by rw [h0, zero_smul, NormedSpace.exp_zero, one_mul,
        intervalIntegral.integral_same, add_zero])
  · rintro rfl
    exact ⟨by simp, fun t ↦ eq2_hasDerivAt A X₀ hf t⟩

end FirstOrderInhomogeneous

section TwoSidedFirstOrder

/-- Refutation of the literal printed ODE `dX/dt = A * X + B * X` in Eq. `eq3` (`exp3Brno.tex`,
line 804) for `X(t) = exp(t • A) * X₀ * exp(t • B)` in `Cl(p, q)` for all `p + q = 3`. -/
theorem eq3_literal_false (p q : ℕ) (hpq : p + q = 3) :
    ∃ A B X₀ : CliffordAlgebra (realCliffordForm p q),
      let X : ℝ → CliffordAlgebra (realCliffordForm p q) :=
        fun t ↦ NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • B)
      ¬(∀ t : ℝ, HasDerivAt X (A * X t + B * X t) t) := by
  refine ⟨0, e₁ hpq, e₂ hpq, ?_⟩
  intro X h
  let +nondep : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    .restrictScalars ℚ ℝ _
  have hlit : HasDerivAt X (0 * X 0 + e₁ hpq * X 0) 0 := h 0
  have hX0 : X 0 = e₂ hpq := by simp [X]
  have hXeq : X = fun t : ℝ ↦ e₂ hpq * NormedSpace.exp (t • e₁ hpq) := by
    ext t
    simp [X]
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • e₁ hpq)) (1 * e₁ hpq) 0 := by
    simpa using hasDerivAt_exp_smul_const (e₁ hpq) (0 : ℝ)
  have htrue : HasDerivAt X (e₂ hpq * e₁ hpq) 0 := by
    rw [hXeq]
    simpa using hexp.const_mul (e₂ hpq)
  rw [hX0, zero_mul, zero_add] at hlit
  have heq : e₂ hpq * e₁ hpq = e₁ hpq * e₂ hpq := htrue.unique hlit
  have hanti : e₂ hpq * e₁ hpq = -(e₁ hpq * e₂ hpq) := by
    rw [e₁_def, e₂_def]
    exact basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 0)
  rw [hanti, ← e₁₂_def] at heq
  have htwo : (2 : ℝ) • e₁₂ hpq = 0 := by
    calc (2 : ℝ) • e₁₂ hpq = e₁₂ hpq + e₁₂ hpq := two_smul ℝ _
      _ = -e₁₂ hpq + e₁₂ hpq := by nth_rw 1 [← heq]
      _ = 0 := neg_add_cancel _
  have he12 : e₁₂ hpq = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hc := congrArg (bivecCoord₁₂ hpq) he12
  rw [bivecCoord₁₂_e₁₂, map_zero] at hc
  exact one_ne_zero hc

/-- Sharp two-sided exponential derivative: `t ↦ exp(t • A) * X₀ * exp(t • B)` solves
`X'(t) = A * X(t) + X(t) * B` (`exp3Brno.tex`, lines 803–811). -/
theorem eq3_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B X₀ : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) * X₀ * NormedSpace.exp (u • B))
      (A * (NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • B)) +
        (NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • B)) * B) t := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hL : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) * X₀)
      (A * (NormedSpace.exp (t • A) * X₀)) t :=
    eq1_hasDerivAt A X₀ t
  have hR : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
      (NormedSpace.exp (t • B) * B) t :=
    hasDerivAt_exp_smul_const B t
  refine (hL.mul hR).congr_deriv ?_
  simp only [mul_assoc]

/-- Existence and uniqueness characterization of the sharp two-sided linear ODE
`X'(t) = A * X(t) + X(t) * B` with `X(0) = X₀` (`exp3Brno.tex`, lines 803–811). -/
theorem eq3_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A B X₀ : 𝔸) (X : ℝ → 𝔸) :
    (X 0 = X₀ ∧ ∀ t : ℝ, HasDerivAt X (A * X t + X t * B) t) ↔
      X = fun t : ℝ ↦ NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • B) := by
  constructor
  · rintro ⟨h0, hderiv⟩
    let v : ℝ → 𝔸 → 𝔸 := fun _ x ↦ A * x + x * B
    have hv : ∀ t : ℝ, LipschitzOnWith (‖A‖₊ + ‖B‖₊) (v t) Set.univ := by
      intro _
      rw [lipschitzOnWith_univ]
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [v]
      have hdiff : A * x + x * B - (A * y + y * B) = A * (x - y) + (x - y) * B := by
        noncomm_ring
      rw [hdiff, NNReal.coe_add, coe_nnNorm, coe_nnNorm, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (norm_mul_le A (x - y)) ?_)
      rw [mul_comm ‖B‖]
      exact norm_mul_le (x - y) B
    let g : ℝ → 𝔸 := fun t ↦ NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • B)
    exact ODE_solution_unique_univ hv (fun t ↦ ⟨hderiv t, Set.mem_univ _⟩)
      (fun t ↦ ⟨eq3_hasDerivAt A B X₀ t, Set.mem_univ _⟩)
      (by rw [h0]; simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one])
  · rintro rfl
    exact ⟨by simp, fun t ↦ eq3_hasDerivAt A B X₀ t⟩

end TwoSidedFirstOrder

section SecondOrderTrigODE

private theorem norm_pow_le_max_one {𝔸 : Type*} [NormedRing 𝔸] (X : 𝔸) (m : ℕ) :
    ‖X ^ m‖ ≤ max ‖(1 : 𝔸)‖ 1 * ‖X‖ ^ m := by
  cases m with
  | zero => simp
  | succ k =>
      calc ‖X ^ (k + 1)‖
          ≤ ‖X‖ ^ (k + 1) := norm_pow_le' X k.succ_pos
        _ = 1 * ‖X‖ ^ (k + 1) := (one_mul _).symm
        _ ≤ max ‖(1 : 𝔸)‖ 1 * ‖X‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Base value `clCosSqrt 0 = 1`. -/
@[simp]
theorem clCosSqrt_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] :
    clCosSqrt (0 : 𝔸) = 1 := by
  rw [show (0 : 𝔸) = (0 : 𝔸) ^ 2 by simp, clCosSqrt_sq, clCos_zero]

/-- Base value `clSincSq 0 = 1`. -/
@[simp]
theorem clSincSq_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] :
    clSincSq (0 : 𝔸) = 1 := by
  rw [clSincSq_def, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, smul_zero]

/-- Summability of the `clCosSqrt` power series in a real Banach algebra. -/
theorem summable_clCosSqrt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    Summable (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ n) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖A‖).mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, one_div_mul_eq_div]
  have hfac : (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc ‖A ^ n‖ / ((2 * n).factorial : ℝ)
      ≤ (C * ‖A‖ ^ n) / ((2 * n).factorial : ℝ) :=
          div_le_div_of_nonneg_right (norm_pow_le_max_one A n) (by positivity)
    _ ≤ (C * ‖A‖ ^ n) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = C * (‖A‖ ^ n / (n.factorial : ℝ)) := (mul_div_assoc' C _ _).symm

/-- Summability of the `clSincSq` power series in a real Banach algebra. -/
theorem summable_clSincSq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    Summable (fun n : ℕ ↦ ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ n) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ C * (‖A‖ ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖A‖).mul_left C) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    Nat.abs_cast, one_div_mul_eq_div]
  have hfac : (n.factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc ‖A ^ n‖ / ((2 * n + 1).factorial : ℝ)
      ≤ (C * ‖A‖ ^ n) / ((2 * n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (norm_pow_le_max_one A n) (by positivity)
    _ ≤ (C * ‖A‖ ^ n) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = C * (‖A‖ ^ n / (n.factorial : ℝ)) := (mul_div_assoc' C _ _).symm

/-- Derivative of `s ↦ clCosSqrt ((s ^ 2) • A)` in a real Banach algebra:
`(d/ds) clCosSqrt ((s ^ 2) • A) = -(s • A * clSincSq ((s ^ 2) • A))`. -/
theorem hasDerivAt_clCosSqrt_smul_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ clCosSqrt ((s ^ 2) • A))
      (-(t • A * clSincSq ((t ^ 2) • A))) t := by
  let g : ℕ → ℝ → 𝔸 :=
    fun n s ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • ((s ^ 2) • A) ^ n
  let g' : ℕ → ℝ → 𝔸
    | 0, _ => 0
    | k + 1, s =>
        -(s • A * (((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ)) • ((s ^ 2) • A) ^ k))
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | k + 1 => R * ‖A‖ * C * ((R ^ 2 * ‖A‖) ^ k / (k.factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (R ^ 2 * ‖A‖)).mul_left (R * ‖A‖ * C)
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
        simp only [g, g', mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
        exact hasDerivAt_const y (1 : 𝔸)
    | succ k =>
        have hfun : g (k + 1) = fun s : ℝ ↦
            (((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * s ^ (2 * k + 2)) •
              A ^ (k + 1) := by
          ext s
          dsimp only [g]
          rw [smul_pow, ← pow_mul, smul_smul, show 2 * (k + 1) = 2 * k + 2 by omega]
        rw [hfun]
        have hd : HasDerivAt (fun s : ℝ ↦
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ)) * s ^ (2 * k + 2))
            (-((-1 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) * y ^ (2 * k + 1))) y := by
          have hp := (hasDerivAt_pow (2 * k + 2) y).const_mul
            ((-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ))
          refine hp.congr_deriv ?_
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, pow_succ]
          push_cast
          field_simp
          ring
        refine (hd.smul_const (A ^ (k + 1))).congr_deriv ?_
        dsimp only [g']
        rw [pow_succ' A k, smul_pow, ← pow_mul, smul_smul, smul_mul_assoc, mul_smul_comm,
          smul_smul, pow_succ' y (2 * k), neg_smul]
        congr 2
        ring
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [g', u]
    | succ k =>
        dsimp only [g', u]
        rw [norm_neg, mul_assoc (R * ‖A‖) C]
        have hyR : ‖y‖ ≤ R := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact hy.le
        have h1 : ‖y • A‖ ≤ R * ‖A‖ := by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right hyR (norm_nonneg A)
        refine (norm_mul_le _ _).trans (mul_le_mul h1 ?_ (norm_nonneg _) (by positivity))
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          Nat.abs_cast, one_div_mul_eq_div]
        have hfac : (k.factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hpow : ‖((y ^ 2) • A) ^ k‖ ≤ C * (R ^ 2 * ‖A‖) ^ k := by
          refine (norm_pow_le_max_one ((y ^ 2) • A) k).trans ?_
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          rw [Real.norm_eq_abs] at hyR
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR 2) (norm_nonneg A)
        calc ‖((y ^ 2) • A) ^ k‖ / ((2 * k + 1).factorial : ℝ)
            ≤ (C * (R ^ 2 * ‖A‖) ^ k) / ((2 * k + 1).factorial : ℝ) :=
                div_le_div_of_nonneg_right hpow (by positivity)
          _ ≤ (C * (R ^ 2 * ‖A‖) ^ k) / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
          _ = C * ((R ^ 2 * ‖A‖) ^ k / (k.factorial : ℝ)) := (mul_div_assoc' C _ _).symm
  have hg0 : Summable fun n ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    dsimp only [g]
    rw [zero_pow (by decide : 2 ≠ 0), zero_smul, zero_pow hn, smul_zero]
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR) hg0 ht_mem
  have heq : (fun s : ℝ ↦ clCosSqrt ((s ^ 2) • A)) = fun s : ℝ ↦ ∑' n : ℕ, g n s := by
    ext s; exact clCosSqrt_def ((s ^ 2) • A)
  rw [← heq] at hderiv
  refine hderiv.congr_deriv ?_
  have hsum_g' : Summable (fun n : ℕ ↦ g' n t) := .of_norm_bounded hu fun n ↦ hg' n t ht_mem
  rw [hsum_g'.tsum_eq_zero_add]
  dsimp only [g']
  rw [zero_add, tsum_neg, (summable_clSincSq ((t ^ 2) • A)).tsum_mul_left (t • A), ← clSincSq_def]

/-- Derivative of `s ↦ s • clSincSq ((s ^ 2) • A)` in a real Banach algebra:
`(d/ds) (s • clSincSq ((s ^ 2) • A)) = clCosSqrt ((s ^ 2) • A)`. -/
theorem hasDerivAt_smul_clSincSq_smul_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • clSincSq ((s ^ 2) • A)) (clCosSqrt ((t ^ 2) • A)) t := by
  let h : ℕ → ℝ → 𝔸 :=
    fun n s ↦ s • (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • ((s ^ 2) • A) ^ n)
  let h' : ℕ → ℝ → 𝔸 :=
    fun n s ↦ ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • ((s ^ 2) • A) ^ n
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  let v : ℕ → ℝ := fun n ↦ C * ((R ^ 2 * ‖A‖) ^ n / (n.factorial : ℝ))
  have hv : Summable v := (Real.summable_pow_div_factorial (R ^ 2 * ‖A‖)).mul_left C
  have hh : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (h n) (h' n y) y := by
    intro n y _
    have hfun : h n = fun s : ℝ ↦
        (((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) * s ^ (2 * n + 1)) • A ^ n := by
      ext s
      dsimp only [h]
      rw [smul_pow, ← pow_mul, smul_smul, smul_smul, pow_succ s (2 * n)]
      congr 1
      ring
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ ↦
        ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) * s ^ (2 * n + 1))
        (((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) * y ^ (2 * n)) y := by
      have hp := (hasDerivAt_pow (2 * n + 1) y).const_mul
        ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ))
      refine hp.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    refine (hd.smul_const (A ^ n)).congr_deriv ?_
    dsimp only [h']
    rw [smul_pow, ← pow_mul, smul_smul]
  have hh' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖h' n y‖ ≤ v n := by
    intro n y hy
    dsimp only [h', v]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      Nat.abs_cast, one_div_mul_eq_div]
    have hfac : (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hyR : ‖y‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hy.le
    rw [Real.norm_eq_abs] at hyR
    have hpow : ‖((y ^ 2) • A) ^ n‖ ≤ C * (R ^ 2 * ‖A‖) ^ n := by
      refine (norm_pow_le_max_one ((y ^ 2) • A) n).trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR 2) (norm_nonneg A)
    calc ‖((y ^ 2) • A) ^ n‖ / ((2 * n).factorial : ℝ)
        ≤ (C * (R ^ 2 * ‖A‖) ^ n) / ((2 * n).factorial : ℝ) :=
            div_le_div_of_nonneg_right hpow (by positivity)
      _ ≤ (C * (R ^ 2 * ‖A‖) ^ n) / (n.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = C * ((R ^ 2 * ‖A‖) ^ n / (n.factorial : ℝ)) := (mul_div_assoc' C _ _).symm
  have hh0 : Summable fun n ↦ h n 0 := by
    have hz : (fun n : ℕ ↦ h n 0) = 0 := by
      ext n
      simp [h]
    rw [hz]
    exact summable_zero
  have ht_mem : t ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hh hh' (Metric.mem_ball_self hR) hh0 ht_mem
  have heq : (fun s : ℝ ↦ s • clSincSq ((s ^ 2) • A)) = fun s : ℝ ↦ ∑' n : ℕ, h n s := by
    ext s
    rw [clSincSq_def, (summable_clSincSq ((s ^ 2) • A)).tsum_const_smul s]
  rw [← heq] at hderiv
  refine hderiv.congr_deriv ?_
  exact (clCosSqrt_def ((t ^ 2) • A)).symm

private theorem eq4_series_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (A X₀ X₀' : 𝔸) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ clCosSqrt ((s ^ 2) • A) * X₀ + (s • clSincSq ((s ^ 2) • A)) * X₀')
      (-(A * ((t • clSincSq ((t ^ 2) • A)) * X₀)) + clCosSqrt ((t ^ 2) • A) * X₀') t := by
  have hC := (hasDerivAt_clCosSqrt_smul_sq A t).mul_const X₀
  have hS := (hasDerivAt_smul_clSincSq_smul_sq A t).mul_const X₀'
  refine (hC.add hS).congr_deriv ?_
  rw [neg_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc A, ← mul_smul_comm, ← smul_mul_assoc]

/-- Entire power-series solution to the second-order ODE `X'' + A * X = 0` with initial data
`X(0) = X₀` and `X'(0) = X₀'` for arbitrary `A X₀ X₀' : 𝔸`, without assuming a square root of `A`
(`exp3Brno.tex`, lines 818–829). -/
theorem eq4_series_solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ X₀' : 𝔸) :
    let X : ℝ → 𝔸 := fun t ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀'
    Differentiable ℝ X ∧ X 0 = X₀ ∧ HasDerivAt X X₀' 0 ∧
      ∀ t : ℝ, HasDerivAt (deriv X) (-(A * X t)) t := by
  intro X
  have h1 : ∀ t : ℝ, HasDerivAt X
      (-(A * ((t • clSincSq ((t ^ 2) • A)) * X₀)) + clCosSqrt ((t ^ 2) • A) * X₀') t :=
    fun t ↦ eq4_series_hasDerivAt A X₀ X₀' t
  refine ⟨fun t ↦ (h1 t).differentiableAt, ?_, ?_, ?_⟩
  · simp [X]
  · simpa using h1 0
  · intro t
    have hderiv_eq : deriv X = fun s : ℝ ↦
        -(A * ((s • clSincSq ((s ^ 2) • A)) * X₀)) + clCosSqrt ((s ^ 2) • A) * X₀' := by
      ext s
      exact (h1 s).deriv
    rw [hderiv_eq]
    have hS : HasDerivAt (fun s : ℝ ↦ -(A * ((s • clSincSq ((s ^ 2) • A)) * X₀)))
        (-(A * (clCosSqrt ((t ^ 2) • A) * X₀))) t :=
      (((hasDerivAt_smul_clSincSq_smul_sq A t).mul_const X₀).const_mul A).neg
    have hC : HasDerivAt (fun s : ℝ ↦ clCosSqrt ((s ^ 2) • A) * X₀')
        (-(t • A * clSincSq ((t ^ 2) • A)) * X₀') t :=
      (hasDerivAt_clCosSqrt_smul_sq A t).mul_const X₀'
    refine (hS.add hC).congr_deriv ?_
    dsimp only [X]
    rw [neg_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc A, ← mul_smul_comm, ← smul_mul_assoc,
      ← neg_add, ← mul_add]

/-- Global uniqueness of twice-differentiable solutions to `X'' + A * X = 0` with `X(0) = X₀`
and `X'(0) = X₀'` (`exp3Brno.tex`, line 818). -/
theorem eq4_unique {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ X₀' : 𝔸) {X : ℝ → 𝔸} (hdiff : Differentiable ℝ X) (h0 : X 0 = X₀)
    (h0' : HasDerivAt X X₀' 0) (h2 : ∀ t : ℝ, HasDerivAt (deriv X) (-(A * X t)) t) :
    X = fun t : ℝ ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀' := by
  let g : ℝ → 𝔸 := fun t ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀'
  obtain ⟨hgdiff, hg0, hg0', hg2⟩ := eq4_series_solution A X₀ X₀'
  let v : ℝ → 𝔸 × 𝔸 → 𝔸 × 𝔸 := fun _ p ↦ (p.2, -(A * p.1))
  let K : ℝ≥0 := max 1 ‖A‖₊
  have hv : ∀ t : ℝ, LipschitzOnWith K (v t) Set.univ := by
    intro _
    rw [lipschitzOnWith_univ]
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : v 0 p - v 0 q = (p.2 - q.2, -(A * (p.1 - q.1))) := by
      refine Prod.ext rfl ?_
      change -(A * p.1) - -(A * q.1) = -(A * (p.1 - q.1))
      rw [mul_sub]
      abel
    change ‖v 0 p - v 0 q‖ ≤ (K : ℝ) * ‖p - q‖
    rw [hsub, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖p.2 - q.2‖
          ≤ max ‖p.1 - q.1‖ ‖p.2 - q.2‖ := le_max_right _ _
        _ = 1 * ‖p - q‖ := by rw [one_mul, Prod.norm_def]; rfl
        _ ≤ (K : ℝ) * ‖p - q‖ := by
            gcongr
            exact_mod_cast (le_max_left 1 ‖A‖₊)
    · calc ‖-(A * (p.1 - q.1))‖
          = ‖A * (p.1 - q.1)‖ := norm_neg _
        _ ≤ ‖A‖ * ‖p.1 - q.1‖ := norm_mul_le A (p.1 - q.1)
        _ ≤ ‖A‖ * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg A)
        _ = ‖A‖ * ‖p - q‖ := by rw [Prod.norm_def]; rfl
        _ ≤ (K : ℝ) * ‖p - q‖ := by
            gcongr
            exact_mod_cast (le_max_right 1 ‖A‖₊)
  let F : ℝ → 𝔸 × 𝔸 := fun t ↦ (X t, deriv X t)
  let G : ℝ → 𝔸 × 𝔸 := fun t ↦ (g t, deriv g t)
  have hF : ∀ t : ℝ, HasDerivAt F (v t (F t)) t ∧ F t ∈ Set.univ := fun t ↦
    ⟨(hdiff t).hasDerivAt.prodMk (h2 t), Set.mem_univ _⟩
  have hG : ∀ t : ℝ, HasDerivAt G (v t (G t)) t ∧ G t ∈ Set.univ := fun t ↦
    ⟨(hgdiff t).hasDerivAt.prodMk (hg2 t), Set.mem_univ _⟩
  have hFG0 : F 0 = G 0 := by
    refine Prod.ext ?_ ?_
    · dsimp only [F, G]
      rw [h0]
      exact hg0.symm
    · dsimp only [F, G]
      rw [h0'.deriv]
      exact hg0'.deriv.symm
  have hFG : F = G := ODE_solution_unique_univ hv hF hG hFG0
  ext t
  exact congrArg Prod.fst (congrFun hFG t)

/-- Existence and uniqueness characterization of the second-order linear ODE
`X''(t) + A * X(t) = 0` with `X(0) = X₀` and `X'(0) = X₀'` (`exp3Brno.tex`, line 818). -/
theorem eq4_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A X₀ X₀' : 𝔸) (X : ℝ → 𝔸) :
    (Differentiable ℝ X ∧ X 0 = X₀ ∧ HasDerivAt X X₀' 0 ∧
        ∀ t : ℝ, HasDerivAt (deriv X) (-(A * X t)) t) ↔
      X = fun t : ℝ ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀' := by
  constructor
  · rintro ⟨hdiff, h0, h0', h2⟩
    exact eq4_unique A X₀ X₀' hdiff h0 h0' h2
  · rintro rfl
    exact eq4_series_solution A X₀ X₀'

/-- Identification of the invertible square-root trigonometric formula in Eq. `eq5`
(`exp3Brno.tex`, lines 824–829) with the entire-series solution of Eq. `eq4` whenever `S : 𝔸ˣ`
satisfies `S * S = A`. -/
theorem eq5_sqrt_solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {A : 𝔸} (S : 𝔸ˣ) (hS : (S : 𝔸) * S = A) (X₀ X₀' : 𝔸) (t : ℝ) :
    clCos (t • (S : 𝔸)) * X₀ + (↑S⁻¹ * clSin (t • (S : 𝔸))) * X₀' =
      clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀' := by
  have hsq : (t • (S : 𝔸)) ^ 2 = (t ^ 2) • A := by
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hS]
  have hcos : clCos (t • (S : 𝔸)) = clCosSqrt ((t ^ 2) • A) := by
    rw [← hsq, clCosSqrt_sq]
  have hsin : ↑S⁻¹ * clSin (t • (S : 𝔸)) = t • clSincSq ((t ^ 2) • A) := by
    rw [← mul_clSincSq_sq (t • (S : 𝔸)), hsq, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      Units.inv_mul, one_mul]
  rw [hcos, hsin]

/-- Whenever `S : 𝔸ˣ` satisfies `S * S = A`, the trigonometric formula Eq. `eq5` solves Eq. `eq4`
(`exp3Brno.tex`, lines 818–829). -/
theorem eq5_solves_eq4 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {A : 𝔸} (S : 𝔸ˣ) (hS : (S : 𝔸) * S = A) (X₀ X₀' : 𝔸) :
    let X : ℝ → 𝔸 := fun t ↦ clCos (t • (S : 𝔸)) * X₀ + (↑S⁻¹ * clSin (t • (S : 𝔸))) * X₀'
    Differentiable ℝ X ∧ X 0 = X₀ ∧ HasDerivAt X X₀' 0 ∧
      ∀ t : ℝ, HasDerivAt (deriv X) (-(A * X t)) t := by
  intro X
  have hfun : X =
      fun t : ℝ ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀' := by
    ext t
    exact eq5_sqrt_solution S hS X₀ X₀' t
  rw [hfun]
  exact eq4_series_solution A X₀ X₀'

/-- Existence and uniqueness characterization of the second-order linear ODE via an invertible
square root `S * S = A`. -/
theorem eq5_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {A : 𝔸} (S : 𝔸ˣ) (hS : (S : 𝔸) * S = A) (X₀ X₀' : 𝔸) (X : ℝ → 𝔸) :
    (Differentiable ℝ X ∧ X 0 = X₀ ∧ HasDerivAt X X₀' 0 ∧
        ∀ t : ℝ, HasDerivAt (deriv X) (-(A * X t)) t) ↔
      X = fun t : ℝ ↦ clCos (t • (S : 𝔸)) * X₀ + (↑S⁻¹ * clSin (t • (S : 𝔸))) * X₀' := by
  have hfun :
      (fun t : ℝ ↦ clCos (t • (S : 𝔸)) * X₀ + (↑S⁻¹ * clSin (t • (S : 𝔸))) * X₀') =
        fun t : ℝ ↦ clCosSqrt ((t ^ 2) • A) * X₀ + (t • clSincSq ((t ^ 2) • A)) * X₀' :=
    funext (eq5_sqrt_solution S hS X₀ X₀')
  rw [hfun]
  exact eq4_iff A X₀ X₀' X

end SecondOrderTrigODE

end Papers.arxiv_2108_01371
