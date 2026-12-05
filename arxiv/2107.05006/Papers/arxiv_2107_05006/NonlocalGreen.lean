module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Green's function related to a n order linear differential equation coupled
   to arbitrary linear non local boundary conditions", arXiv:2107.05006v1,
   https://arxiv.org/abs/2107.05006. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05006.RieszFubini
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Green's Function for Higher-Order Nonlocal Linear Boundary Value Problems

This module formalizes the $n$-th order scalar linear differential equation coupled to general
two-point boundary conditions with arbitrary continuous linear nonlocal perturbations
$$T_n[M] u(t) = \sigma(t), \quad t \in [a, b], \qquad
  B_i(u) = \delta_i C_i(u), \quad i = 1, \dots, n,$$
where $T_n[M] u = L_n u + M u$, $B_i$ are two-point linear boundary functionals on $[a, b]$,
$\delta_i \in \mathbb{R}$ are perturbation parameters, and $C_i \in C([a, b], \mathbb{R})^*$ are
continuous linear functionals, under standard Lean axioms.

## Main declarations

- `IsNonlocalBVPSol`: solution predicate for the $n$-th order nonlocal linear BVP, together with
  congruence, zero-parameter reduction, and superposition lemmas.
- `existsUnique_inhomBVP_iff_det_basis_ne_zero`, `det_basis_ne_zero_iff`,
  `existsUnique_inhomBVP_single_iff_det_basis_ne_zero`,
  `rank_coeffMatrix_necessary_not_sufficient`,
  `existsUnique_twoPointGreen_iff_existsUnique_omegaBasis`: classical two-point BVP determinant
  characterization, basis and forcing independence, full-rank necessity without sufficiency, and
  equivalence between unique existence of $g_M$ and of the canonical boundary basis $\omega_i$.
- `omegaCont`, `nonlocalMatrix`, `nonlocalGreen`: continuous restrictions of $\omega_i$, the
  $n \times n$ nonlocal coupling matrix $A = (\delta_j C_i(\omega_j))$, and the explicit nonlocal
  Green's function $G(t, s, \delta_1, \dots, \delta_n, M)$.
- `eqOn_integral_add_omegaBasis_of_isNonlocalBVPSol`, `one_sub_nonlocalMatrix_mulVec`,
  `isNonlocalBVPSol_integral_nonlocalGreen`, `existsUnique_nonlocalBVP_of_det_ne_zero`:
  intermediate algebraic-integral reductions and unique solvability under $\det(I_n - A) \neq 0$.
- `exists_nontrivial_homNonlocalBVP_of_det_eq_zero`, `not_unique_nonlocalBVP_of_det_eq_zero`,
  `unique_nonlocalBVP_iff_det_ne_zero`: spectral necessity of $\det(I_n - A) \neq 0$ and exact
  equivalence with unique solvability when the homogeneous two-point problem is nonresonant.
- `nonlocalGreenShared`, `det_one_sub_nonlocalMatrix_const`,
  `nonlocalGreen_const_eq_nonlocalGreenShared`, `shared_scalar_reduction`,
  `shared_functional_eval_eq`, `existsUnique_nonlocalBVP_shared`: rank-one shared-functional
  specialization ($C_i = C$).
- `fubini_uniformIntegralNonlocalFunctional`, `fubini_diracNonlocalFunctional`: concrete Fubini
  commutation identities for the uniform integral functional and interior/boundary point
  evaluation functionals.
- `nonlocalGreenShared_ge_twoPointGreen_of_nonneg`,
  `nonlocalGreenShared_le_twoPointGreen_of_nonpos`, `nonlocalGreenShared_comparison`: sign
  comparison principles between $G$ and $g_M$.
- `hasDerivAt_nonlocalGreenShared_delta`, `deriv_nonlocalGreenShared_delta`: partial derivative of
  the shared-functional Green's function with respect to any parameter $\delta_k$.
- `dirichlet_nonlocal_nonvacuity`: concrete second-order Dirichlet nonlocal BVP witness verifying
  joint satisfiability of the nonresonance and comparison hypotheses.

## Source correspondence

Formalizes Sections 1 and 2 of Alberto Cabada, Lucía López-Somoza, and Mouhcine Yousfi,
*Green's function related to a $n$ order linear differential equation coupled to arbitrary linear
non local boundary conditions* (`arXiv:2107.05006v1`), corresponding to equations `\eqref{1}`,
`\eqref{2}`, `\eqref{e-v}`, `\label{t-ex-un-Green}` (`\eqref{e-n-or-gen}`, `\eqref{det}`,
`\eqref{e-rango-escalar}`), `\label{l-ex-green}` (`\eqref{e-wj}`), `\label{th_Ci}`
(`\eqref{e-espectro}`, `\eqref{e-u}`, `\eqref{e-G-delta}`, `\eqref{6}`, `\eqref{eq:syst_I_A}`,
`\eqref{sour}`), `\eqref{e-C}`, `\eqref{e-espectro2}`, `\eqref{e-C(u)}`, `\label{31}`
(`\eqref{1-C}`, `\eqref{e-G-delta2}`), the integral and Dirac examples,
and `\eqref{33}`.

## Formalization Notes

None in Sections 1–2; see `README.md#formalization-notes` for Section 3 notes.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Matrix

namespace Papers.arxiv_2107_05006

/-! ### 1. Nonlocal Linear Boundary Value Problem -/

section NonlocalProblem

private lemma restrictCont_eq_of_eqOn {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (huv : Set.EqOn u v (Set.Icc a b)) :
    restrictCont hu = restrictCont hv := by
  ext x
  simpa using huv x.2

private lemma restrictCont_proof_irrel {a b : ℝ} {u : ℝ → ℝ}
    (h₁ h₂ : ContinuousOn u (Set.Icc a b)) :
    restrictCont h₁ = restrictCont h₂ :=
  restrictCont_eq_of_eqOn h₁ h₂ (fun _ _ ↦ rfl)

/-- Solution predicate for the $n$-th order linear differential equation
$(L + M) u(t) = \sigma(t)$ on $[a, b]$ coupled to nonlocal linear boundary conditions
$B_i(u) = \delta_i C_i(u)$ ($i = 1, \dots, n$). -/
def IsNonlocalBVPSol {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) (u : ℝ → ℝ) : Prop :=
  ∃ hu : ContDiffOn ℝ n u (Set.Icc a b),
    ODE.IsLinearBVPSol L M B σ (fun i ↦ δ i * C i (restrictCont hu.continuousOn)) u

/-- Definitional unfolding of `IsNonlocalBVPSol`. -/
theorem isNonlocalBVPSol_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) (u : ℝ → ℝ) :
    IsNonlocalBVPSol L M B δ C σ u =
      ∃ hu : ContDiffOn ℝ n u (Set.Icc a b),
        ODE.IsLinearBVPSol L M B σ (fun i ↦ δ i * C i (restrictCont hu.continuousOn)) u := by
  rfl

/-- Explicit differential and boundary characterization of `IsNonlocalBVPSol`. -/
@[simp]
theorem isNonlocalBVPSol_iff {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) (u : ℝ → ℝ) :
    IsNonlocalBVPSol L M B δ C σ u ↔
      ∃ hu : ContDiffOn ℝ n u (Set.Icc a b),
        (∀ t, (ht : t ∈ Set.Icc a b) → L.applyWithin u (Set.Icc a b) t + M * u t = σ ⟨t, ht⟩) ∧
        ∀ i : Fin n, B.evalWithin u i = δ i * C i (restrictCont hu.continuousOn) := by
  rw [isNonlocalBVPSol_def]
  constructor
  · rintro ⟨hu, _, hode, hbc⟩
    exact ⟨hu, hode, fun i ↦ congrFun hbc i⟩
  · rintro ⟨hu, hode, hbc⟩
    exact ⟨hu, hu, hode, funext hbc⟩

/-- Every solution of `IsNonlocalBVPSol L M B δ C σ u` is $C^n$ on $[a, b]$. -/
theorem IsNonlocalBVPSol.contDiffOn {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n} {M : ℝ}
    {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (h : IsNonlocalBVPSol L M B δ C σ u) :
    ContDiffOn ℝ n u (Set.Icc a b) :=
  h.choose

/-- View a nonlocal BVP solution as an inhomogeneous two-point BVP solution for any $C^n$ witness
on $[a, b]$. -/
theorem IsNonlocalBVPSol.isLinearBVPSol {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n} {M : ℝ}
    {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (h : IsNonlocalBVPSol L M B δ C σ u) (hu : ContDiffOn ℝ n u (Set.Icc a b)) :
    ODE.IsLinearBVPSol L M B σ (fun i ↦ δ i * C i (restrictCont hu.continuousOn)) u := by
  obtain ⟨hu₀, hsol⟩ := h
  have heq : (fun i ↦ δ i * C i (restrictCont hu₀.continuousOn)) =
      fun i ↦ δ i * C i (restrictCont hu.continuousOn) := by
    ext i
    rw [restrictCont_proof_irrel hu₀.continuousOn hu.continuousOn]
  rwa [heq] at hsol

/-- Congruence of `IsNonlocalBVPSol` under equality on `[a, b]`. -/
theorem isNonlocalBVPSol_congr {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n} {M : ℝ}
    {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u v : ℝ → ℝ}
    (hu : IsNonlocalBVPSol L M B δ C σ u) (huv : Set.EqOn u v (Set.Icc a b)) :
    IsNonlocalBVPSol L M B δ C σ v := by
  obtain ⟨hu_cd, _, hode, hbc⟩ := hu
  have hv_cd : ContDiffOn ℝ n v (Set.Icc a b) := hu_cd.congr huv.symm
  refine ⟨hv_cd, hv_cd, fun t ht ↦ ?_, ?_⟩
  · rw [L.applyWithin_congr huv.symm ht, ← huv ht]
    exact hode t ht
  · rw [B.evalWithin_congr L.hab huv.symm, hbc]
    ext i
    rw [restrictCont_eq_of_eqOn hu_cd.continuousOn hv_cd.continuousOn huv]

/-- When $\delta = 0$, the nonlocal BVP reduces to the homogeneous-boundary two-point BVP
$(L + M) u = \sigma$, $B(u) = 0$. -/
theorem isNonlocalBVPSol_zero_delta_iff {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ))
    (σ : C(Set.Icc a b, ℝ)) (u : ℝ → ℝ) :
    IsNonlocalBVPSol L M B 0 C σ u ↔ ODE.IsLinearBVPSol L M B σ 0 u := by
  rw [isNonlocalBVPSol_def]
  constructor
  · rintro ⟨hu, hsol⟩
    have hz : (fun i : Fin n ↦ (0 : Fin n → ℝ) i * C i (restrictCont hu.continuousOn)) = 0 := by
      ext i
      simp
    rwa [hz] at hsol
  · intro hsol
    refine ⟨hsol.1, ?_⟩
    have hz : (fun i : Fin n ↦ (0 : Fin n → ℝ) i * C i (restrictCont hsol.1.continuousOn)) = 0 := by
      ext i
      simp
    rwa [hz]

/-- The zero function solves the homogeneous nonlocal BVP for every parameter vector $\delta$ and
functional family $C$. -/
theorem isNonlocalBVPSol_zero {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) :
    IsNonlocalBVPSol L M B δ C 0 0 := by
  have hcd0 : ContDiffOn ℝ n (0 : ℝ → ℝ) (Set.Icc a b) := contDiffOn_const
  refine ⟨hcd0, hcd0, fun t _ ↦ by simp, ?_⟩
  rw [B.evalWithin_zero]
  ext i
  have h0 : restrictCont hcd0.continuousOn = 0 := by
    ext x
    simp
  simp [h0]

/-- Superposition of solutions of `IsNonlocalBVPSol` for fixed $(L, M, B, \delta, C)$. -/
theorem isNonlocalBVPSol_add {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n} {M : ℝ}
    {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ₁ σ₂ : C(Set.Icc a b, ℝ)} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsNonlocalBVPSol L M B δ C σ₁ u₁) (hu₂ : IsNonlocalBVPSol L M B δ C σ₂ u₂) :
    IsNonlocalBVPSol L M B δ C (σ₁ + σ₂) (u₁ + u₂) := by
  obtain ⟨hcd₁, _, hode₁, hbc₁⟩ := hu₁
  obtain ⟨hcd₂, _, hode₂, hbc₂⟩ := hu₂
  have hcd : ContDiffOn ℝ n (u₁ + u₂) (Set.Icc a b) := hcd₁.add hcd₂
  refine ⟨hcd, hcd, fun t ht ↦ ?_, ?_⟩
  · rw [L.applyWithin_add ht (uniqueDiffOn_Icc L.hab) (hcd₁ t ht) (hcd₂ t ht),
      Pi.add_apply, mul_add, ContinuousMap.add_apply]
    linarith [hode₁ t ht, hode₂ t ht]
  · rw [B.evalWithin_add L.hab hcd₁ hcd₂, hbc₁, hbc₂]
    ext i
    have hrc : restrictCont hcd.continuousOn =
        restrictCont hcd₁.continuousOn + restrictCont hcd₂.continuousOn := by
      ext x
      simp
    rw [hrc, map_add, Pi.add_apply, mul_add]

/-- The difference of two solutions of `IsNonlocalBVPSol` for the same forcing $\sigma$ solves the
homogeneous nonlocal BVP ($\sigma = 0$). -/
theorem isNonlocalBVPSol_sub {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n} {M : ℝ}
    {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u v : ℝ → ℝ}
    (hu : IsNonlocalBVPSol L M B δ C σ u) (hv : IsNonlocalBVPSol L M B δ C σ v) :
    IsNonlocalBVPSol L M B δ C 0 (u - v) := by
  obtain ⟨hcd₁, _, hode₁, hbc₁⟩ := hu
  obtain ⟨hcd₂, _, hode₂, hbc₂⟩ := hv
  have hcd : ContDiffOn ℝ n (u - v) (Set.Icc a b) := hcd₁.sub hcd₂
  refine ⟨hcd, hcd, fun t ht ↦ ?_, ?_⟩
  · rw [L.applyWithin_sub ht (uniqueDiffOn_Icc L.hab) (hcd₁ t ht) (hcd₂ t ht),
      Pi.sub_apply, mul_sub, ContinuousMap.zero_apply]
    linarith [hode₁ t ht, hode₂ t ht]
  · rw [B.evalWithin_sub L.hab hcd₁ hcd₂, hbc₁, hbc₂]
    ext i
    have hrc : restrictCont hcd.continuousOn =
        restrictCont hcd₁.continuousOn - restrictCont hcd₂.continuousOn := by
      ext x
      simp
    rw [hrc, map_sub, Pi.sub_apply, mul_sub]

/-- Boundary condition formula when $C_i$ is a weighted integral functional
$u \mapsto \int_c^d u(s) v(s)\, ds$ on a subinterval $[c, d] \subseteq [a, b]$. -/
theorem evalWithin_eq_of_integralNonlocalFunctional {a b c d : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu : IsNonlocalBVPSol L M B δ C σ u) (i : Fin n) (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) (v : C(Set.Icc c d, ℝ))
    (hCi : C i = integralNonlocalFunctional hac hcd hdb v) :
    B.evalWithin u i =
      δ i * ∫ s in c..d, u s * v (Set.projIcc c d hcd s) := by
  have hsol := hu.isLinearBVPSol hu.contDiffOn
  have hi := congrFun hsol.2.2 i
  rw [hi, hCi, integralNonlocalFunctional_apply]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le hcd] at hs
  have hs_ab : s ∈ Set.Icc a b :=
    Set.Icc_subset_Icc hac hdb (Set.Ioc_subset_Icc_self hs)
  simp [Set.projIcc_of_mem (hac.trans (hcd.trans hdb)) hs_ab]

/-- Boundary condition formula when $C_i$ is a multi-point evaluation functional
$u \mapsto \sum_{k=1}^r \varepsilon_k u(\nu_k)$ with nodes $\nu_k \in [a, b]$. -/
theorem evalWithin_eq_of_multipointNonlocalFunctional {a b : ℝ} {n r : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n} {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu : IsNonlocalBVPSol L M B δ C σ u) (i : Fin n) (ε : Fin r → ℝ)
    (ν : Fin r → Set.Icc a b) (hCi : C i = multipointNonlocalFunctional ε ν) :
    B.evalWithin u i = δ i * ∑ k : Fin r, ε k * u (ν k).1 := by
  have hsol := hu.isLinearBVPSol hu.contDiffOn
  have hi := congrFun hsol.2.2 i
  rw [hi, hCi, multipointNonlocalFunctional_apply]
  simp

end NonlocalProblem

/-! ### 2. Two-Point BVP Determinant Criterion, Rank Condition, and Canonical Basis -/

section TwoPointFoundations

/-- Under `ODE.HomBVPUnique L M B`, the unperturbed ($\delta = 0$) problem admits a unique
solution on $[a, b]$ for every $\sigma \in C([a, b], \mathbb{R})$, given by the two-point Green
integral $v(t) = \int_a^b g_M(t, s) \sigma(s)\, ds$. -/
theorem existsUnique_nonlocalBVP_zero_delta {a b : ℝ} {n : ℕ} {L : ODE.LinearDiffOp a b n}
    {M : ℝ} {B : ODE.TwoPointBC a b n} (huniq : ODE.HomBVPUnique L M B)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (σ : C(Set.Icc a b, ℝ)) :
    IsNonlocalBVPSol L M B 0 C σ
      (fun t ↦ ∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) ∧
    ∀ w : ℝ → ℝ, IsNonlocalBVPSol L M B 0 C σ w →
      Set.EqOn w
        (fun t ↦ ∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s))
        (Set.Icc a b) := by
  simp only [isNonlocalBVPSol_zero_delta_iff]
  exact ⟨ODE.integral_twoPointGreen_isLinearBVPSol huniq σ,
    fun _ hw ↦ ODE.eqOn_integral_twoPointGreen_of_isLinearBVPSol huniq hw⟩

/-- **Characteristic determinant criterion for inhomogeneous two-point BVPs.** For any linearly
independent family $(u_1, \dots, u_n)$ of solutions to $(L + M) u = 0$ on $[a, b]$, the
inhomogeneous two-point BVP $(L + M) u = \sigma$, $B_i(u) = h_i$ admits a unique solution on
$[a, b]$ for every $\sigma \in C([a, b], \mathbb{R})$ and $h \in \mathbb{R}^n$ if and only if
$\det(B_i(u_k))_{i, k} \neq 0$. -/
theorem existsUnique_inhomBVP_iff_det_basis_ne_zero {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    {u : Fin n → ℝ → ℝ} (hu_sol : ∀ k : Fin n, ODE.IsHomDiffSol L M (u k))
    (hu_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (u k))) :
    (∀ (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ),
      (∃ w : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w) ∧
        (∀ w₁ w₂ : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w₁ →
          ODE.IsLinearBVPSol L M B σ h w₂ → Set.EqOn w₁ w₂ (Set.Icc a b))) ↔
      (Matrix.of fun i k : Fin n ↦ B.evalWithin (u k) i).det ≠ 0 :=
  (ODE.existsUnique_inhomBVP_iff_det_ne_zero L M B).trans
    (ODE.det_ne_zero_iff_of_basis L M B hu_sol hu_li).symm

/-- **Basis independence of the nonvanishing determinant condition.** Whether
$\det(B_i(u_k))_{i, k} \neq 0$ holds is independent of the chosen linearly independent family of
homogeneous solutions on $[a, b]$. -/
theorem det_basis_ne_zero_iff {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) {u₁ u₂ : Fin n → ℝ → ℝ}
    (hu₁_sol : ∀ k : Fin n, ODE.IsHomDiffSol L M (u₁ k))
    (hu₁_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (u₁ k)))
    (hu₂_sol : ∀ k : Fin n, ODE.IsHomDiffSol L M (u₂ k))
    (hu₂_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (u₂ k))) :
    (Matrix.of fun i k : Fin n ↦ B.evalWithin (u₁ k) i).det ≠ 0 ↔
      (Matrix.of fun i k : Fin n ↦ B.evalWithin (u₂ k) i).det ≠ 0 :=
  (ODE.det_ne_zero_iff_of_basis L M B hu₁_sol hu₁_li).trans
    (ODE.det_ne_zero_iff_of_basis L M B hu₂_sol hu₂_li).symm

/-- **Forcing and boundary-data independence of unique solvability.** For any fixed
$\sigma \in C([a, b], \mathbb{R})$ and $h \in \mathbb{R}^n$, unique solvability of
$(L + M) w = \sigma$, $B(w) = h$ on $[a, b]$ is equivalent to $\det(B_i(u_k)) \neq 0$, independent
of $\sigma$ and $h$. -/
theorem existsUnique_inhomBVP_single_iff_det_basis_ne_zero {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ)
    {u : Fin n → ℝ → ℝ} (hu_sol : ∀ k : Fin n, ODE.IsHomDiffSol L M (u k))
    (hu_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (u k))) :
    ((∃ w : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w) ∧
      (∀ w₁ w₂ : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w₁ →
        ODE.IsLinearBVPSol L M B σ h w₂ → Set.EqOn w₁ w₂ (Set.Icc a b))) ↔
      (Matrix.of fun i k : Fin n ↦ B.evalWithin (u k) i).det ≠ 0 := by
  constructor
  · rintro ⟨⟨w₀, hw₀⟩, huniq_single⟩
    rw [ODE.det_ne_zero_iff_of_basis L M B hu_sol hu_li, ← ODE.homBVPUnique_iff_det_ne_zero]
    intro z hz
    have hwz : ODE.IsLinearBVPSol L M B σ h (w₀ + z) := by
      refine ⟨hw₀.1.add hz.1, fun t ht ↦ ?_, ?_⟩
      · rw [L.applyWithin_add ht (uniqueDiffOn_Icc L.hab) (hw₀.1 t ht) (hz.1 t ht),
          Pi.add_apply, mul_add]
        have hz0 := hz.2.1 t ht
        simp only [ContinuousMap.zero_apply] at hz0
        linarith [hw₀.2.1 t ht, hz0]
      · rw [B.evalWithin_add L.hab hw₀.1 hz.1, hw₀.2.2, hz.2.2, add_zero]
    have heq := huniq_single (w₀ + z) w₀ hwz hw₀
    intro t ht
    have ht' : w₀ t + z t = w₀ t := heq ht
    simp only [Pi.zero_apply]
    linarith
  · intro hdet
    exact (existsUnique_inhomBVP_iff_det_basis_ne_zero L M B hu_sol hu_li).mpr hdet σ h

/-- **Full row rank of the scalar boundary matrix is necessary but not sufficient for unique
solvability.** (1) Unique solvability of $(L + M) w = \sigma$, $B(w) = h$ implies
$\mathrm{rank}[\alpha \mid \beta] = n$; (2) for the second-order anti-periodic/mixed boundary
condition on $[0, 1]$, $\mathrm{rank}[\alpha \mid \beta] = 2$, yet unique solvability fails for
every $M \in \mathbb{R}$. -/
theorem rank_coeffMatrix_necessary_not_sufficient :
    (∀ {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n),
      (∀ (σ : C(Set.Icc a b, ℝ)) (h : Fin n → ℝ),
        (∃ w : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w) ∧
          (∀ w₁ w₂ : ℝ → ℝ, ODE.IsLinearBVPSol L M B σ h w₁ →
            ODE.IsLinearBVPSol L M B σ h w₂ → Set.EqOn w₁ w₂ (Set.Icc a b))) →
      B.coeffMatrix.rank = n) ∧
    (ODE.antiperiodicMixedBC.coeffMatrix.rank = 2 ∧
      ∀ M : ℝ, ¬ ∀ (σ : C(Set.Icc (0 : ℝ) 1, ℝ)) (h : Fin 2 → ℝ),
        (∃ w : ℝ → ℝ,
          ODE.IsLinearBVPSol (ODE.dirichletOp 0 1 zero_lt_one) M ODE.antiperiodicMixedBC σ h w) ∧
        (∀ w₁ w₂ : ℝ → ℝ,
          ODE.IsLinearBVPSol (ODE.dirichletOp 0 1 zero_lt_one) M ODE.antiperiodicMixedBC σ h w₁ →
          ODE.IsLinearBVPSol (ODE.dirichletOp 0 1 zero_lt_one) M ODE.antiperiodicMixedBC σ h w₂ →
          Set.EqOn w₁ w₂ (Set.Icc 0 1))) := by
  refine ⟨fun L M B hex ↦ ?_, ODE.rank_coeffMatrix_antiperiodicMixedBC, fun M hex ↦ ?_⟩
  · have hdet := (ODE.existsUnique_inhomBVP_iff_det_ne_zero L M B).mp hex
    exact ODE.rank_coeffMatrix_eq_of_homBVPUnique
      ((ODE.homBVPUnique_iff_det_ne_zero L M B).mpr hdet)
  · have hdet := (ODE.existsUnique_inhomBVP_iff_det_ne_zero
      (ODE.dirichletOp 0 1 zero_lt_one) M ODE.antiperiodicMixedBC).mp hex
    exact ODE.not_homBVPUnique_antiperiodicMixedBC M
      ((ODE.homBVPUnique_iff_det_ne_zero _ M _).mpr hdet)

/-- **Equivalence between existence/uniqueness of $g_M$ and of the canonical boundary basis
$\omega_i$.** A unique two-point Green's function $g_M$ on $[a, b] \times [a, b]$ exists if and
only if for every $i \in \{1, \dots, n\}$, the canonical boundary problem $(L + M) u = 0$,
$B_j(u) = \delta_{ij}$ admits a unique solution on $[a, b]$. -/
theorem existsUnique_twoPointGreen_iff_existsUnique_omegaBasis {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n) :
    ((∃ g : ℝ → ℝ → ℝ, ODE.IsTwoPointGreen L M B g) ∧
      (∀ g₁ g₂ : ℝ → ℝ → ℝ, ODE.IsTwoPointGreen L M B g₁ → ODE.IsTwoPointGreen L M B g₂ →
        ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g₁ t s = g₂ t s)) ↔
    ∀ i : Fin n,
      (∃ ω : ℝ → ℝ, ODE.IsLinearBVPSol L M B 0 (Pi.single i 1) ω) ∧
      (∀ ω₁ ω₂ : ℝ → ℝ,
        ODE.IsLinearBVPSol L M B 0 (Pi.single i 1) ω₁ →
        ODE.IsLinearBVPSol L M B 0 (Pi.single i 1) ω₂ →
        Set.EqOn ω₁ ω₂ (Set.Icc a b)) := by
  rw [ODE.existsUnique_twoPointGreen_iff_existsUnique_omega]
  constructor
  · rintro ⟨⟨f, hf⟩, huniq⟩ i
    refine ⟨⟨f i, hf i⟩, fun ω₁ ω₂ hω₁ hω₂ ↦ ?_⟩
    classical
    let f₁ : Fin n → ℝ → ℝ := Function.update f i ω₁
    let f₂ : Fin n → ℝ → ℝ := Function.update f i ω₂
    have hf₁ : ∀ j : Fin n, ODE.IsLinearBVPSol L M B 0 (Pi.single j 1) (f₁ j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa [f₁] using hω₁
      · simpa [f₁, hj] using hf j
    have hf₂ : ∀ j : Fin n, ODE.IsLinearBVPSol L M B 0 (Pi.single j 1) (f₂ j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa [f₂] using hω₂
      · simpa [f₂, hj] using hf j
    simpa [f₁, f₂] using huniq f₁ f₂ hf₁ hf₂ i
  · intro hall
    choose f hf using fun i ↦ (hall i).1
    exact ⟨⟨f, hf⟩, fun f₁ f₂ h₁ h₂ i ↦ (hall i).2 (f₁ i) (f₂ i) (h₁ i) (h₂ i)⟩

end TwoPointFoundations

/-! ### 3. Explicit Nonlocal Green's Function and Spectral Characterization -/

section GeneralNonlocalGreen

/-- Continuous restriction of the $i$-th canonical boundary basis function `ODE.omegaBasis L M B i`
to `C(Set.Icc a b, ℝ)`. -/
noncomputable def omegaCont {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (i : Fin n) : C(Set.Icc a b, ℝ) :=
  restrictCont (ODE.contDiff_omegaBasis L M B i).continuous.continuousOn

/-- Definitional formula for `omegaCont`. -/
theorem omegaCont_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (i : Fin n) :
    omegaCont L M B i =
      restrictCont (ODE.contDiff_omegaBasis L M B i).continuous.continuousOn := by
  rfl

/-- Pointwise evaluation of `omegaCont`. -/
@[simp]
theorem omegaCont_apply {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (i : Fin n) (t : Set.Icc a b) :
    omegaCont L M B i t = ODE.omegaBasis L M B i t.1 := by
  rw [omegaCont_def, restrictCont_apply]

/-- The $n \times n$ nonlocal coupling matrix $A = (a_{ij})$ with entries
$a_{ij} = \delta_j C_i(\omega_j)$. -/
noncomputable def nonlocalMatrix {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ δ j * C i (omegaCont L M B j)

/-- Definitional formula for `nonlocalMatrix`. -/
theorem nonlocalMatrix_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) :
    nonlocalMatrix L M B δ C = Matrix.of fun i j ↦ δ j * C i (omegaCont L M B j) := by
  rfl

/-- Matrix entry evaluation of `nonlocalMatrix`. -/
@[simp]
theorem nonlocalMatrix_apply {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (i j : Fin n) :
    nonlocalMatrix L M B δ C i j = δ j * C i (omegaCont L M B j) := by
  rfl

/-- Explicit Green's function $G(t, s, \delta_1, \dots, \delta_n, M)$ for the general $n$-th order
nonlocal BVP:
$$G(t, s) = g_M(t, s) + \sum_{i=1}^n \sum_{j=1}^n \delta_i b_{ij} \omega_i(t) C_j(g_M(\cdot, s)),$$
where $(b_{ij}) = (I_n - A)^{-1}$ and $C_j(g_M(\cdot, s))$ is evaluated via `rieszEval`. -/
noncomputable def nonlocalGreen {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (t s : ℝ) : ℝ :=
  ODE.twoPointGreen L M B t s +
    ∑ i : Fin n, ∑ j : Fin n,
      δ i * (1 - nonlocalMatrix L M B δ C)⁻¹ i j * ODE.omegaBasis L M B i t *
        rieszEval (C j) (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s)

/-- Definitional formula for `nonlocalGreen`. -/
theorem nonlocalGreen_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (t s : ℝ) :
    nonlocalGreen L M B δ C t s =
      ODE.twoPointGreen L M B t s +
        ∑ i : Fin n, ∑ j : Fin n,
          δ i * (1 - nonlocalMatrix L M B δ C)⁻¹ i j * ODE.omegaBasis L M B i t *
            rieszEval (C j) (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) := by
  rfl

/-- When $\delta = 0$, `nonlocalGreen` reduces identically to `ODE.twoPointGreen`. -/
@[simp]
theorem nonlocalGreen_zero_delta {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (t s : ℝ) :
    nonlocalGreen L M B 0 C t s = ODE.twoPointGreen L M B t s := by
  simp [nonlocalGreen_def]

/-- For differential order $n \ge 2$ and $s \in [a, b]$, $g_M(\cdot, s)$ is continuous on $[a, b]$
and `nonlocalGreen` evaluates $C_j$ directly on `twoPointGreenCont L M B hn ⟨s, hs⟩`. -/
theorem nonlocalGreen_eq_of_two_le {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (hn : 2 ≤ n) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    nonlocalGreen L M B δ C t s =
      ODE.twoPointGreen L M B t s +
        ∑ i : Fin n, ∑ j : Fin n,
          δ i * (1 - nonlocalMatrix L M B δ C)⁻¹ i j * ODE.omegaBasis L M B i t *
            C j (twoPointGreenCont L M B hn ⟨s, hs⟩) := by
  rw [nonlocalGreen_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rieszEval_twoPointGreen_eq_of_two_le L M B hn (C j) ⟨s, hs⟩]

/-- **Boundary-basis decomposition of any nonlocal BVP solution.** Under `ODE.HomBVPUnique L M B`,
every solution $u$ of the nonlocal BVP satisfies
$u(t) = v(t) + \sum_{i=1}^n \delta_i C_i(u) \omega_i(t)$ on $[a, b]$, where
$v(t) = \int_a^b g_M(t, s) \sigma(s)\, ds$. -/
theorem eqOn_integral_add_omegaBasis_of_isNonlocalBVPSol {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu_sol : IsNonlocalBVPSol L M B δ C σ u) :
    Set.EqOn u
      (fun t ↦ (∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) +
        ∑ i : Fin n,
          δ i * C i (restrictCont hu_sol.contDiffOn.continuousOn) * ODE.omegaBasis L M B i t)
      (Set.Icc a b) := by
  have h1 := hu_sol.isLinearBVPSol hu_sol.contDiffOn
  have h2 := ODE.integral_add_omegaBasis_isLinearBVPSol huniq σ
    (fun i ↦ δ i * C i (restrictCont hu_sol.contDiffOn.continuousOn))
  have hsub := huniq _ (ODE.isLinearBVPSol_sub h1 h2)
  intro t ht
  exact sub_eq_zero.mp (hsub ht)

/-- **Linear algebraic system for the functional values $C_i(u)$.** Under
`ODE.HomBVPUnique L M B`, every solution $u$ of the nonlocal BVP satisfies
$(I_n - A) (C_1(u), \dots, C_n(u))^\top = (C_1(v), \dots, C_n(v))^\top$. -/
theorem one_sub_nonlocalMatrix_mulVec {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu_sol : IsNonlocalBVPSol L M B δ C σ u) :
    (1 - nonlocalMatrix L M B δ C) *ᵥ (fun i ↦ C i (restrictCont hu_sol.contDiffOn.continuousOn)) =
      fun i ↦ C i (twoPointGreenIntegralCont L M B σ) := by
  have hdecomp : restrictCont hu_sol.contDiffOn.continuousOn =
      twoPointGreenIntegralCont L M B σ +
        ∑ j : Fin n,
          (δ j * C j (restrictCont hu_sol.contDiffOn.continuousOn)) • omegaCont L M B j := by
    ext x
    have hx := eqOn_integral_add_omegaBasis_of_isNonlocalBVPSol huniq hu_sol x.2
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, restrictCont_apply, twoPointGreenIntegralCont_apply,
      omegaCont_apply]
    exact hx
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  have hCi := congrArg (C i) hdecomp
  rw [map_add, map_sum] at hCi
  simp only [map_smul, smul_eq_mul] at hCi
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, nonlocalMatrix_apply]
  have hsum : (∑ j : Fin n,
      (δ j * C i (omegaCont L M B j)) * C j (restrictCont hu_sol.contDiffOn.continuousOn)) =
      ∑ j : Fin n, (δ j * C j (restrictCont hu_sol.contDiffOn.continuousOn)) *
        C i (omegaCont L M B j) := by
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma continuous_fintype_sum {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Fintype ι] (f : ι → α → E)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j).add ih

private lemma intervalIntegrable_twoPointGreen_mul {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) (t : ℝ) :
    IntervalIntegrable
      (fun s ↦ ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) volume a b := by
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc a b L.hab.le s)
  have hσ_ext : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  let f₁ : ℝ → ℝ := fun s ↦ (if s ≤ t then ODE.cauchyGreenKernel L M t s else 0) * σ_ext s
  let f₂ : ℝ → ℝ := fun s ↦
    (∑ k : Fin n,
      (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ ODE.cauchyGreenKernel L M τ s) b) *
        ODE.omegaBasis L M B k t) * σ_ext s
  have hf₁ : IntervalIntegrable f₁ volume a b := by
    have hcont : Continuous (fun s ↦ ODE.cauchyGreenKernel L M t s * σ_ext s) :=
      ((ODE.continuous_cauchyGreenKernel L M).comp
        (continuous_const.prodMk continuous_id)).mul hσ_ext
    have hsm : StronglyMeasurable f₁ := by
      have heq : f₁ = fun s ↦
          if s ≤ t then ODE.cauchyGreenKernel L M t s * σ_ext s else 0 := by
        ext s
        dsimp only [f₁]
        split_ifs <;> simp
      rw [heq]
      exact (Measurable.ite isClosed_Iic.measurableSet hcont.measurable
        measurable_const).stronglyMeasurable
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr L.hab.le⟩
      hcont.norm.continuousOn
    refine ⟨?_, ?_⟩
    · have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
      refine Integrable.of_bound hsm.aestronglyMeasurable
        ‖ODE.cauchyGreenKernel L M t s₀ * σ_ext s₀‖ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [f₁]
      split_ifs
      · exact hs₀ (Set.Ioc_subset_Icc_self hs)
      · rw [zero_mul, norm_zero]
        exact norm_nonneg (ODE.cauchyGreenKernel L M t s₀ * σ_ext s₀)
    · rw [Set.Ioc_eq_empty L.hab.not_gt]
      exact integrableOn_empty
  have hf₂ : IntervalIntegrable f₂ volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.mul
      (continuous_fintype_sum _ fun k ↦ Continuous.mul ?_ continuous_const) hσ_ext
    refine continuous_fintype_sum _ fun j ↦ continuous_const.mul ?_
    exact (ODE.continuous_iteratedDeriv_cauchyGreenKernel L M j.isLt.le).comp
      (continuous_const.prodMk continuous_id)
  have heq : (fun s ↦ ODE.twoPointGreen L M B t s * σ_ext s) = f₁ - f₂ := by
    ext s
    simp [f₁, f₂, ODE.twoPointGreen_def, sub_mul]
  change IntervalIntegrable (fun s ↦ ODE.twoPointGreen L M B t s * σ_ext s) volume a b
  rw [heq]
  exact hf₁.sub hf₂

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert hk
    rw [hfun]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_fintype_sum {ι : Type*} [Fintype ι] (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i : ι, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i : ι, f i s) volume a b :=
  intervalIntegrable_finset_sum Finset.univ a b f fun i _ ↦ hf i

private lemma intervalIntegral_fintype_sum {ι : Type*} [Fintype ι] (a b : ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i : ι, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i : ι, f i s) = ∑ i : ι, ∫ s in a..b, f i s := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert hk
    have hs_int := intervalIntegrable_finset_sum s a b f fun i _ ↦ hf i
    rw [hfun, intervalIntegral.integral_add (hf k) hs_int, ih, Finset.sum_insert hk]

/-- **Green's integral solution of the general nonlocal BVP.** Under `ODE.HomBVPUnique L M B` and
the nonresonance condition $\det(I_n - A) \neq 0$, for every forcing
$\sigma \in C([a, b], \mathbb{R})$, the integral
$u(t) = \int_a^b G(t, s, \delta_1, \dots, \delta_n, M) \sigma(s)\, ds$ solves the nonlocal BVP on
$[a, b]$. -/
theorem isNonlocalBVPSol_integral_nonlocalGreen {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hdet : (1 - nonlocalMatrix L M B δ C).det ≠ 0) (σ : C(Set.Icc a b, ℝ)) :
    IsNonlocalBVPSol L M B δ C σ
      (fun t ↦ ∫ s in a..b, nonlocalGreen L M B δ C t s * σ (Set.projIcc a b L.hab.le s)) := by
  let v : ℝ → ℝ := fun t ↦
    ∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)
  let A : Matrix (Fin n) (Fin n) ℝ := nonlocalMatrix L M B δ C
  let Bmat : Matrix (Fin n) (Fin n) ℝ := (1 - A)⁻¹
  let cv : Fin n → ℝ := fun j ↦ C j (twoPointGreenIntegralCont L M B σ)
  let cu : Fin n → ℝ := Bmat *ᵥ cv
  let h : Fin n → ℝ := fun i ↦ δ i * cu i
  let u_int : ℝ → ℝ := fun t ↦
    ∫ s in a..b, nonlocalGreen L M B δ C t s * σ (Set.projIcc a b L.hab.le s)
  have hu_eq : u_int = fun t ↦ v t + ∑ i : Fin n, h i * ODE.omegaBasis L M B i t := by
    ext t
    have hint_g := intervalIntegrable_twoPointGreen_mul L M B σ t
    have hint_r : ∀ j : Fin n, IntervalIntegrable
        (fun s ↦ rieszEval (C j) (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) *
          σ (Set.projIcc a b L.hab.le s)) volume a b :=
      fun j ↦ intervalIntegrable_rieszEval_twoPointGreen_mul L M B (C j) σ
    let term : Fin n → Fin n → ℝ → ℝ := fun i j s ↦
      (δ i * Bmat i j * ODE.omegaBasis L M B i t) *
        (rieszEval (C j) (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) *
          σ (Set.projIcc a b L.hab.le s))
    have hint_ij : ∀ i j : Fin n, IntervalIntegrable (term i j) volume a b :=
      fun i j ↦ (hint_r j).const_mul _
    have hint_sum : IntervalIntegrable (fun s ↦ ∑ i : Fin n, ∑ j : Fin n, term i j s) volume a b :=
      intervalIntegrable_fintype_sum a b _ fun i ↦ intervalIntegrable_fintype_sum a b _ (hint_ij i)
    have hfun : u_int t =
        ∫ s in a..b,
          (ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s) +
            ∑ i : Fin n, ∑ j : Fin n, term i j s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [nonlocalGreen_def, Bmat, A, add_mul, Finset.sum_mul, term, mul_assoc]
    rw [hfun, intervalIntegral.integral_add hint_g hint_sum]
    congr 1
    rw [intervalIntegral_fintype_sum a b _ fun i ↦
      intervalIntegrable_fintype_sum a b _ (hint_ij i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_fintype_sum a b _ (hint_ij i)]
    have hij : (∑ j : Fin n, ∫ s in a..b, term i j s) =
        ∑ j : Fin n, (δ i * Bmat i j * ODE.omegaBasis L M B i t) * cv j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      rw [intervalIntegral.integral_const_mul, ← rieszEval_integral_twoPointGreen L M B (C j) σ]
    rw [hij]
    dsimp only [h, cu]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : ODE.IsLinearBVPSol L M B σ h u_int := by
    rw [hu_eq]
    exact ODE.integral_add_omegaBasis_isLinearBVPSol huniq σ h
  have hCu : ∀ k : Fin n, C k (restrictCont hlin.1.continuousOn) = cu k := by
    have hrc : restrictCont hlin.1.continuousOn =
        twoPointGreenIntegralCont L M B σ + ∑ i : Fin n, h i • omegaCont L M B i := by
      ext x
      have hx := congrFun hu_eq x.1
      simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, restrictCont_apply, twoPointGreenIntegralCont_apply,
        omegaCont_apply]
      exact hx
    have hinv : (1 - A) *ᵥ cu = cv := by
      dsimp only [cu, Bmat]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (1 - A) (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    intro k
    have hCk := congrArg (C k) hrc
    rw [map_add, map_sum] at hCk
    simp only [map_smul, smul_eq_mul] at hCk
    have hsum_A : (∑ i : Fin n, h i * C k (omegaCont L M B i)) = (A *ᵥ cu) k := by
      dsimp only [h, A, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nonlocalMatrix_apply]
      ring
    have hk_inv : cu k - (A *ᵥ cu) k = cv k := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hinv
      exact congrFun hinv k
    linarith [hCk, hsum_A, hk_inv]
  refine ⟨hlin.1, ?_⟩
  have hh_eq : (fun i ↦ δ i * C i (restrictCont hlin.1.continuousOn)) = h := by
    ext i
    rw [hCu i]
  rwa [hh_eq]

/-- **Uniqueness of solutions of the general nonlocal BVP.** Under `ODE.HomBVPUnique L M B` and
$\det(I_n - A) \neq 0$, any two solutions of `IsNonlocalBVPSol L M B δ C σ` agree on $[a, b]$. -/
theorem eqOn_of_isNonlocalBVPSol {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hdet : (1 - nonlocalMatrix L M B δ C).det ≠ 0) {σ : C(Set.Icc a b, ℝ)}
    {u₁ u₂ : ℝ → ℝ} (hu₁ : IsNonlocalBVPSol L M B δ C σ u₁)
    (hu₂ : IsNonlocalBVPSol L M B δ C σ u₂) :
    Set.EqOn u₁ u₂ (Set.Icc a b) := by
  have hdiff := isNonlocalBVPSol_sub hu₁ hu₂
  have hv₀_zero : twoPointGreenIntegralCont L M B 0 = 0 := by
    ext x
    simp
  have hsyst := one_sub_nonlocalMatrix_mulVec huniq hdiff
  have hrhs : (fun i ↦ C i (twoPointGreenIntegralCont L M B 0)) = 0 := by
    ext i
    rw [hv₀_zero, map_zero, Pi.zero_apply]
  rw [hrhs] at hsyst
  have hc0 : (fun i ↦ C i (restrictCont hdiff.contDiffOn.continuousOn)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hdet hsyst
  have hhom : ODE.IsLinearBVPSol L M B 0 0 (u₁ - u₂) := by
    have hlin := hdiff.isLinearBVPSol hdiff.contDiffOn
    have hh0 : (fun i ↦ δ i * C i (restrictCont hdiff.contDiffOn.continuousOn)) = 0 := by
      ext i
      have hi := congrFun hc0 i
      simp [hi]
    rwa [hh0] at hlin
  intro t ht
  exact sub_eq_zero.mp (huniq (u₁ - u₂) hhom ht)

/-- **Unique solvability and explicit Green's integral representation for the general nonlocal
BVP.** Assume `ODE.HomBVPUnique L M B` and $\det(I_n - A) \neq 0$. Then for every
$\sigma \in C([a, b], \mathbb{R})$, the nonlocal BVP admits a unique solution on $[a, b]$, given
by $u(t) = \int_a^b G(t, s, \delta_1, \dots, \delta_n, M) \sigma(s)\, ds$. -/
theorem existsUnique_nonlocalBVP_of_det_ne_zero {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hdet : (1 - nonlocalMatrix L M B δ C).det ≠ 0) (σ : C(Set.Icc a b, ℝ)) :
    IsNonlocalBVPSol L M B δ C σ
      (fun t ↦ ∫ s in a..b, nonlocalGreen L M B δ C t s * σ (Set.projIcc a b L.hab.le s)) ∧
    ∀ u : ℝ → ℝ, IsNonlocalBVPSol L M B δ C σ u →
      Set.EqOn u
        (fun t ↦ ∫ s in a..b, nonlocalGreen L M B δ C t s * σ (Set.projIcc a b L.hab.le s))
        (Set.Icc a b) :=
  ⟨isNonlocalBVPSol_integral_nonlocalGreen huniq hdet σ,
    fun _ hu ↦ eqOn_of_isNonlocalBVPSol huniq hdet hu
      (isNonlocalBVPSol_integral_nonlocalGreen huniq hdet σ)⟩

/-- **Resonance produces a nontrivial homogeneous nonlocal solution.** Under
`ODE.HomBVPUnique L M B`, if $\det(I_n - A) = 0$ (i.e., $1$ is an eigenvalue of $A$), there exists
a smooth function $w$ solving the homogeneous nonlocal BVP ($\sigma = 0$) that does not vanish
identically on $[a, b]$. -/
theorem exists_nontrivial_homNonlocalBVP_of_det_eq_zero {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hdet : (1 - nonlocalMatrix L M B δ C).det = 0) :
    ∃ w : ℝ → ℝ, IsNonlocalBVPSol L M B δ C 0 w ∧ ∃ t ∈ Set.Icc a b, w t ≠ 0 := by
  obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hc_fix : nonlocalMatrix L M B δ C *ᵥ c = c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hc_ker
    exact hc_ker.symm
  let w : ℝ → ℝ := fun t ↦ ∑ j : Fin n, (δ j * c j) * ODE.omegaBasis L M B j t
  have hw_cd : ContDiff ℝ n w :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (ODE.contDiff_omegaBasis L M B j)
  have hw_eq : w = ∑ j : Fin n, (δ j * c j) • ODE.omegaBasis L M B j := by
    ext t
    simp [w, Finset.sum_apply, smul_eq_mul]
  have hw_hom : ODE.IsHomDiffSol L M w := by
    rw [hw_eq]
    exact ODE.isHomDiffSol_sum Finset.univ _
      fun j _ ↦ ODE.isHomDiffSol_smul (δ j * c j) (ODE.isHomDiffSol_omegaBasis L M B j)
  have hw_Cw : ∀ i : Fin n, C i (restrictCont hw_cd.contDiffOn.continuousOn) = c i := by
    have hrc : restrictCont hw_cd.contDiffOn.continuousOn =
        ∑ j : Fin n, (δ j * c j) • omegaCont L M B j := by
      ext x
      simp [w, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    intro i
    have hCi := congrArg (C i) hrc
    rw [map_sum] at hCi
    simp only [map_smul, smul_eq_mul] at hCi
    have hi_fix := congrFun hc_fix i
    simp only [Matrix.mulVec, dotProduct, nonlocalMatrix_apply] at hi_fix
    have hcomm : (∑ j : Fin n, (δ j * c j) * C i (omegaCont L M B j)) =
        ∑ j : Fin n, (δ j * C i (omegaCont L M B j)) * c j := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hCi, hi_fix, hcomm]
  have hw_bc : B.evalWithin w =
      fun i ↦ δ i * C i (restrictCont hw_cd.contDiffOn.continuousOn) := by
    have hrhs : (fun i ↦ δ i * C i (restrictCont hw_cd.contDiffOn.continuousOn)) =
        fun i ↦ δ i * c i := funext fun i ↦ by rw [hw_Cw i]
    rw [hrhs, hw_eq, B.evalWithin_sum L.hab Finset.univ
      (fun j : Fin n ↦ (δ j * c j) • ODE.omegaBasis L M B j)
      fun j _ ↦ (ODE.contDiff_omegaBasis L M B j).contDiffOn.const_smul (δ j * c j)]
    ext i
    simp only [Finset.sum_apply, B.evalWithin_smul, Pi.smul_apply,
      ODE.evalWithin_omegaBasis huniq, Pi.single_apply, smul_eq_mul]
    simp
  have hw_sol : IsNonlocalBVPSol L M B δ C 0 w :=
    ⟨hw_cd.contDiffOn, hw_cd.contDiffOn, fun t ht ↦ by simpa using hw_hom.2 t ht, hw_bc⟩
  refine ⟨w, hw_sol, ?_⟩
  by_contra h_all_zero
  have hzero : ∀ t ∈ Set.Icc a b, w t = 0 :=
    fun t ht ↦ Classical.not_not.mp fun hne ↦ h_all_zero ⟨t, ht, hne⟩
  have hrc0 : (restrictCont hw_cd.contDiffOn.continuousOn : C(Set.Icc a b, ℝ)) = 0 := by
    ext x
    simp [hzero x.1 x.2]
  apply hc_ne
  ext i
  rw [← hw_Cw i, hrc0, map_zero, Pi.zero_apply]

/-- **Failure of unique solvability at resonance.** Under `ODE.HomBVPUnique L M B` and
$\det(I_n - A) = 0$, for every forcing $\sigma \in C([a, b], \mathbb{R})$, the nonlocal BVP does
not have a unique solution on $[a, b]$. -/
theorem not_unique_nonlocalBVP_of_det_eq_zero {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hdet : (1 - nonlocalMatrix L M B δ C).det = 0) (σ : C(Set.Icc a b, ℝ)) :
    ¬ ((∃ u : ℝ → ℝ, IsNonlocalBVPSol L M B δ C σ u) ∧
      (∀ u₁ u₂ : ℝ → ℝ, IsNonlocalBVPSol L M B δ C σ u₁ →
        IsNonlocalBVPSol L M B δ C σ u₂ → Set.EqOn u₁ u₂ (Set.Icc a b))) := by
  rintro ⟨⟨u, hu⟩, huniq_sol⟩
  obtain ⟨w, hw, t₀, ht₀, hwt₀⟩ := exists_nontrivial_homNonlocalBVP_of_det_eq_zero huniq hdet
  have huw : IsNonlocalBVPSol L M B δ C σ (u + w) := by
    simpa [add_zero] using isNonlocalBVPSol_add hu hw
  have heq := huniq_sol (u + w) u huw hu ht₀
  simp only [Pi.add_apply] at heq
  exact hwt₀ (by linarith)

/-- **Exact spectral characterization of unique solvability.** Assuming `ODE.HomBVPUnique L M B`,
the nonlocal BVP admits a unique solution on $[a, b]$ for every $\sigma \in C([a, b], \mathbb{R})$
if and only if $\det(I_n - A) \neq 0$. -/
theorem unique_nonlocalBVP_iff_det_ne_zero {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) (δ : Fin n → ℝ)
    (C : Fin n → StrongDual ℝ C(Set.Icc a b, ℝ)) :
    (∀ σ : C(Set.Icc a b, ℝ),
      (∃ u : ℝ → ℝ, IsNonlocalBVPSol L M B δ C σ u) ∧
        (∀ u₁ u₂ : ℝ → ℝ, IsNonlocalBVPSol L M B δ C σ u₁ →
          IsNonlocalBVPSol L M B δ C σ u₂ → Set.EqOn u₁ u₂ (Set.Icc a b))) ↔
      (1 - nonlocalMatrix L M B δ C).det ≠ 0 := by
  constructor
  · intro hall hdet0
    exact not_unique_nonlocalBVP_of_det_eq_zero huniq hdet0 0 (hall 0)
  · intro hdet σ
    obtain ⟨hsol, huniq_sol⟩ := existsUnique_nonlocalBVP_of_det_ne_zero huniq hdet σ
    exact ⟨⟨_, hsol⟩, fun u₁ u₂ hu₁ hu₂ ↦ eqOn_of_isNonlocalBVPSol huniq hdet hu₁ hu₂⟩

end GeneralNonlocalGreen

/-! ### 4. Shared Nonlocal Functional Case and Rank-One Reduction -/

section SharedFunctional

/-- Explicit Green's function $G(t, s, \delta_1, \dots, \delta_n, M)$ when all nonlocal boundary
conditions share a single continuous linear functional $C$:
$$G(t, s) = g_M(t, s) + \frac{\sum_{i=1}^n \delta_i \omega_i(t)}
  {1 - \sum_{j=1}^n \delta_j C(\omega_j)} C(g_M(\cdot, s)).$$ -/
noncomputable def nonlocalGreenShared {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ) (C : StrongDual ℝ C(Set.Icc a b, ℝ))
    (t s : ℝ) : ℝ :=
  ODE.twoPointGreen L M B t s +
    ((∑ i : Fin n, δ i * ODE.omegaBasis L M B i t) /
      (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j))) *
    rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s)

/-- Definitional formula for `nonlocalGreenShared`. -/
theorem nonlocalGreenShared_def {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ) (C : StrongDual ℝ C(Set.Icc a b, ℝ))
    (t s : ℝ) :
    nonlocalGreenShared L M B δ C t s =
      ODE.twoPointGreen L M B t s +
        ((∑ i : Fin n, δ i * ODE.omegaBasis L M B i t) /
          (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j))) *
        rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) := by
  rfl

/-- For differential order $n \ge 2$ and $s \in [a, b]$, `nonlocalGreenShared` evaluates $C$
directly on `twoPointGreenCont L M B hn ⟨s, hs⟩`. -/
theorem nonlocalGreenShared_eq_of_two_le {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (hn : 2 ≤ n) (δ : Fin n → ℝ)
    (C : StrongDual ℝ C(Set.Icc a b, ℝ)) (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    nonlocalGreenShared L M B δ C t s =
      ODE.twoPointGreen L M B t s +
        ((∑ i : Fin n, δ i * ODE.omegaBasis L M B i t) /
          (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j))) *
        C (twoPointGreenCont L M B hn ⟨s, hs⟩) := by
  rw [nonlocalGreenShared_def, rieszEval_twoPointGreen_eq_of_two_le L M B hn C ⟨s, hs⟩]

/-- **Rank-one determinant reduction.** When $C_i = C$ for all $i$,
$\det(I_n - A) = 1 - \sum_{j=1}^n \delta_j C(\omega_j)$. -/
theorem det_one_sub_nonlocalMatrix_const {a b : ℝ} {n : ℕ} (L : ODE.LinearDiffOp a b n) (M : ℝ)
    (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ) (C : StrongDual ℝ C(Set.Icc a b, ℝ)) :
    (1 - nonlocalMatrix L M B δ (fun _ ↦ C)).det =
      1 - ∑ j : Fin n, δ j * C (omegaCont L M B j) := by
  let colMat : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let rowMat : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ δ j * C (omegaCont L M B j)
  have hfact : nonlocalMatrix L M B δ (fun _ ↦ C) = colMat * rowMat := by
    ext i j
    simp [colMat, rowMat, Matrix.mul_apply]
  rw [hfact, Matrix.det_one_sub_mul_comm, Matrix.det_fin_one]
  simp [colMat, rowMat, Matrix.sub_apply, Matrix.mul_apply]

/-- **Scalar nonresonance equivalence.** When $C_i = C$ for all $i$, $\det(I_n - A) \neq 0$ holds
if and only if $\sum_{j=1}^n \delta_j C(\omega_j) \neq 1$. -/
theorem det_one_sub_nonlocalMatrix_const_ne_zero_iff {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : StrongDual ℝ C(Set.Icc a b, ℝ)) :
    (1 - nonlocalMatrix L M B δ (fun _ ↦ C)).det ≠ 0 ↔
      ∑ j : Fin n, δ j * C (omegaCont L M B j) ≠ 1 := by
  rw [det_one_sub_nonlocalMatrix_const, sub_ne_zero, ne_comm]

/-- **Scalar algebraic reduction for $C(u)$.** Under `ODE.HomBVPUnique L M B`, every solution $u$
of the shared-functional nonlocal BVP satisfies
$\bigl(1 - \sum_{i=1}^n \delta_i C(\omega_i)\bigr) C(u) = C(v)$. -/
theorem shared_scalar_reduction {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : StrongDual ℝ C(Set.Icc a b, ℝ)} {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu_sol : IsNonlocalBVPSol L M B δ (fun _ ↦ C) σ u) :
    (1 - ∑ i : Fin n, δ i * C (omegaCont L M B i)) *
        C (restrictCont hu_sol.contDiffOn.continuousOn) =
      C (twoPointGreenIntegralCont L M B σ) := by
  have hsyst := one_sub_nonlocalMatrix_mulVec huniq hu_sol
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsyst
  have hs0 := congrFun hsyst ⟨0, L.hn⟩
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, nonlocalMatrix_apply] at hs0
  rw [sub_mul, one_mul, Finset.sum_mul]
  exact hs0

/-- **Closed-form evaluation of $C(u)$.** Under `ODE.HomBVPUnique L M B` and
$\sum_{i=1}^n \delta_i C(\omega_i) \neq 1$, every solution $u$ of the shared-functional nonlocal
BVP satisfies $C(u) = C(v) / \bigl(1 - \sum_{i=1}^n \delta_i C(\omega_i)\bigr)$. -/
theorem shared_functional_eval_eq {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hsum : ∑ i : Fin n, δ i * C (omegaCont L M B i) ≠ 1)
    {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu_sol : IsNonlocalBVPSol L M B δ (fun _ ↦ C) σ u) :
    C (restrictCont hu_sol.contDiffOn.continuousOn) =
      C (twoPointGreenIntegralCont L M B σ) / (1 - ∑ i : Fin n, δ i * C (omegaCont L M B i)) := by
  have hd : 1 - ∑ i : Fin n, δ i * C (omegaCont L M B i) ≠ 0 := sub_ne_zero.mpr hsum.symm
  rw [eq_div_iff hd, mul_comm]
  exact shared_scalar_reduction huniq hu_sol

/-- **Reduction of `nonlocalGreen` to `nonlocalGreenShared`.** When $C_i = C$ for all $i$ and
$\sum_{j=1}^n \delta_j C(\omega_j) \neq 1$, the general matrix-inverse Green's function coincides
identically with the rank-one quotient formula `nonlocalGreenShared`. -/
theorem nonlocalGreen_const_eq_nonlocalGreenShared {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n) (δ : Fin n → ℝ)
    (C : StrongDual ℝ C(Set.Icc a b, ℝ))
    (hsum : ∑ j : Fin n, δ j * C (omegaCont L M B j) ≠ 1) (t s : ℝ) :
    nonlocalGreen L M B δ (fun _ ↦ C) t s = nonlocalGreenShared L M B δ C t s := by
  let A : Matrix (Fin n) (Fin n) ℝ := nonlocalMatrix L M B δ (fun _ ↦ C)
  let d : ℝ := 1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)
  have hd : d ≠ 0 := sub_ne_zero.mpr hsum.symm
  have hdet : (1 - A).det ≠ 0 := by
    rw [det_one_sub_nonlocalMatrix_const]
    exact hd
  let oneVec : Fin n → ℝ := fun _ ↦ 1
  have hmul : (1 - A) *ᵥ oneVec = d • oneVec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    simp [A, d, oneVec, Matrix.mulVec, dotProduct]
  have hinv_vec : (1 - A)⁻¹ *ᵥ oneVec = d⁻¹ • oneVec := by
    have h1 : (1 - A)⁻¹ *ᵥ ((1 - A) *ᵥ oneVec) = (1 - A)⁻¹ *ᵥ (d • oneVec) :=
      congrArg ((1 - A)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (1 - A) (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    calc (1 - A)⁻¹ *ᵥ oneVec
        = d⁻¹ • (d • ((1 - A)⁻¹ *ᵥ oneVec)) := (inv_smul_smul₀ hd _).symm
      _ = d⁻¹ • oneVec := by rw [← h1]
  have hrow : ∀ i : Fin n, (∑ j : Fin n, (1 - A)⁻¹ i j) = d⁻¹ := fun i ↦ by
    have hi := congrFun hinv_vec i
    simpa [oneVec, Matrix.mulVec, dotProduct] using hi
  rw [nonlocalGreen_def, nonlocalGreenShared_def]
  congr 1
  let R := rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s)
  calc ∑ i : Fin n, ∑ j : Fin n, δ i * (1 - A)⁻¹ i j * ODE.omegaBasis L M B i t * R
      = ∑ i : Fin n, (δ i * ODE.omegaBasis L M B i t * R) * (∑ j : Fin n, (1 - A)⁻¹ i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, (δ i * ODE.omegaBasis L M B i t) * (d⁻¹ * R) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrow i]
        ring
    _ = ((∑ i : Fin n, δ i * ODE.omegaBasis L M B i t) / d) * R := by
        rw [← Finset.sum_mul, div_eq_mul_inv]
        ring

/-- **Unique solvability and explicit Green's integral representation for shared nonlocal boundary
conditions.** Assume `ODE.HomBVPUnique L M B` and $\sum_{j=1}^n \delta_j C(\omega_j) \neq 1$. Then
for every $\sigma \in C([a, b], \mathbb{R})$, the nonlocal BVP with $B_i(u) = \delta_i C(u)$ admits
a unique solution on $[a, b]$, given by
$u(t) = \int_a^b G(t, s, \delta_1, \dots, \delta_n, M) \sigma(s)\, ds$ with
`nonlocalGreenShared`. -/
theorem existsUnique_nonlocalBVP_shared {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {δ : Fin n → ℝ}
    {C : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (hsum : ∑ j : Fin n, δ j * C (omegaCont L M B j) ≠ 1) (σ : C(Set.Icc a b, ℝ)) :
    IsNonlocalBVPSol L M B δ (fun _ ↦ C) σ
      (fun t ↦ ∫ s in a..b, nonlocalGreenShared L M B δ C t s * σ (Set.projIcc a b L.hab.le s)) ∧
    ∀ u : ℝ → ℝ, IsNonlocalBVPSol L M B δ (fun _ ↦ C) σ u →
      Set.EqOn u
        (fun t ↦ ∫ s in a..b, nonlocalGreenShared L M B δ C t s * σ (Set.projIcc a b L.hab.le s))
        (Set.Icc a b) := by
  have hdet : (1 - nonlocalMatrix L M B δ (fun _ ↦ C)).det ≠ 0 :=
    (det_one_sub_nonlocalMatrix_const_ne_zero_iff L M B δ C).mpr hsum
  have hfun : (fun t ↦
      ∫ s in a..b, nonlocalGreen L M B δ (fun _ ↦ C) t s * σ (Set.projIcc a b L.hab.le s)) =
      fun t ↦
      ∫ s in a..b, nonlocalGreenShared L M B δ C t s * σ (Set.projIcc a b L.hab.le s) := by
    ext t
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [nonlocalGreen_const_eq_nonlocalGreenShared L M B δ C hsum t s]
  obtain ⟨hsol, huniq_sol⟩ := existsUnique_nonlocalBVP_of_det_ne_zero huniq hdet σ
  rw [hfun] at hsol huniq_sol
  exact ⟨hsol, huniq_sol⟩

end SharedFunctional

/-! ### 5. Concrete Integral and Point-Evaluation Examples -/

section Examples

/-- **Uniform integral nonlocal functional Fubini identity.** For $C(u) = \int_a^b u(t)\, dt$,
evaluating $C$ on $v(t) = \int_a^b g_M(t, s) \sigma(s)\, ds$ yields both the iterated integral
$\int_a^b \bigl(\int_a^b g_M(t, s) \sigma(s)\, ds\bigr) dt$ and the Fubini-swapped integral
$\int_a^b \bigl(\int_a^b g_M(t, s)\, dt\bigr) \sigma(s)\, ds$. -/
theorem fubini_uniformIntegralNonlocalFunctional {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (σ : C(Set.Icc a b, ℝ)) :
    let C := integralNonlocalFunctional (a := a) (b := b) (c := a) (d := b)
      le_rfl L.hab.le le_rfl 1
    C (twoPointGreenIntegralCont L M B σ) =
      (∫ t in a..b, ∫ s in a..b, ODE.twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) ∧
    C (twoPointGreenIntegralCont L M B σ) =
      ∫ s in a..b, (∫ t in a..b, ODE.twoPointGreen L M B t s) * σ (Set.projIcc a b L.hab.le s) := by
  intro C
  constructor
  · rw [integralNonlocalFunctional_apply]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le L.hab.le] at ht
    have ht_cc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    simp [Set.projIcc_of_mem L.hab.le ht_cc]
  · rw [rieszEval_integral_twoPointGreen L M B C σ]
    obtain ⟨C₁, hC₁⟩ := exists_bound_twoPointGreen_Icc L M B
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le L.hab.le] at hs
    have hs_cc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hs
    congr 1
    rw [rieszEval_integralNonlocalFunctional le_rfl L.hab.le le_rfl 1
      (measurable_twoPointGreen_left L M B s) ⟨C₁, fun t ↦ hC₁ t ⟨s, hs_cc⟩⟩]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le L.hab.le] at ht
    have ht_cc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    simp [Set.projIcc_of_mem L.hab.le ht_cc]

/-- **Point-evaluation nonlocal functional identity.** For $C(u) = u(c)$ ($c \in [a, b]$, in
particular $c \in (a, b)$), evaluating $C$ on $v(t) = \int_a^b g_M(t, s) \sigma(s)\, ds$ yields
$\int_a^b g_M(c, s) \sigma(s)\, ds = \int_a^b C(g_M(\cdot, s)) \sigma(s)\, ds$. -/
theorem fubini_diracNonlocalFunctional {a b c : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (hc : c ∈ Set.Icc a b) (σ : C(Set.Icc a b, ℝ)) :
    let C := diracNonlocalFunctional ⟨c, hc⟩
    C (twoPointGreenIntegralCont L M B σ) =
      (∫ s in a..b, ODE.twoPointGreen L M B c s * σ (Set.projIcc a b L.hab.le s)) ∧
    (∫ s in a..b, ODE.twoPointGreen L M B c s * σ (Set.projIcc a b L.hab.le s)) =
      ∫ s in a..b,
        rieszEval C (fun t : Set.Icc a b ↦ ODE.twoPointGreen L M B t.1 s) *
          σ (Set.projIcc a b L.hab.le s) := by
  intro C
  constructor
  · simp [C]
  · refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [C]

end Examples

/-! ### 6. Comparison Principles and Parameter Differentiation -/

section ComparisonAndSensitivity

/-- **Nonnegative comparison principle for `nonlocalGreenShared`.** Suppose
(a) $\sum_{j=1}^n \delta_j C(\omega_j) < 1$,
(b) $\delta_i \omega_i(t) \ge 0$ for all $t \in [a, b]$ and $i$, and
(c) $C$ is a positive linear functional.
If $g_M(t, s) \ge 0$ on $[a, b] \times [a, b]$, then
$G(t, s, \delta_1, \dots, \delta_n, M) \ge g_M(t, s) \ge 0$ on $[a, b] \times [a, b]$. -/
theorem nonlocalGreenShared_ge_twoPointGreen_of_nonneg {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    {δ : Fin n → ℝ} {C : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (ha : ∑ j : Fin n, δ j * C (omegaCont L M B j) < 1)
    (hb : ∀ i : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ δ i * ODE.omegaBasis L M B i t)
    (hc : ∀ u : C(Set.Icc a b, ℝ), 0 ≤ u → 0 ≤ C u)
    (hg : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, 0 ≤ ODE.twoPointGreen L M B t s) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      0 ≤ ODE.twoPointGreen L M B t s ∧
        ODE.twoPointGreen L M B t s ≤ nonlocalGreenShared L M B δ C t s := by
  intro t ht s hs
  refine ⟨hg t ht s hs, ?_⟩
  rw [nonlocalGreenShared_def, le_add_iff_nonneg_right]
  have hnum : 0 ≤ ∑ i : Fin n, δ i * ODE.omegaBasis L M B i t :=
    Finset.sum_nonneg fun i _ ↦ hb i t ht
  have hden : 0 ≤ 1 - ∑ j : Fin n, δ j * C (omegaCont L M B j) :=
    (sub_pos.mpr ha).le
  have hriesz : 0 ≤ rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) :=
    rieszEval_nonneg hc fun τ ↦ hg τ.1 τ.2 s hs
  exact mul_nonneg (div_nonneg hnum hden) hriesz

/-- **Nonpositive comparison principle for `nonlocalGreenShared`.** Suppose
(a) $\sum_{j=1}^n \delta_j C(\omega_j) < 1$,
(b) $\delta_i \omega_i(t) \ge 0$ for all $t \in [a, b]$ and $i$, and
(c) $C$ is a positive linear functional.
If $g_M(t, s) \le 0$ on $[a, b] \times [a, b]$, then
$G(t, s, \delta_1, \dots, \delta_n, M) \le g_M(t, s) \le 0$ on $[a, b] \times [a, b]$. -/
theorem nonlocalGreenShared_le_twoPointGreen_of_nonpos {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    {δ : Fin n → ℝ} {C : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (ha : ∑ j : Fin n, δ j * C (omegaCont L M B j) < 1)
    (hb : ∀ i : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ δ i * ODE.omegaBasis L M B i t)
    (hc : ∀ u : C(Set.Icc a b, ℝ), 0 ≤ u → 0 ≤ C u)
    (hg : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, ODE.twoPointGreen L M B t s ≤ 0) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      nonlocalGreenShared L M B δ C t s ≤ ODE.twoPointGreen L M B t s ∧
        ODE.twoPointGreen L M B t s ≤ 0 := by
  intro t ht s hs
  refine ⟨?_, hg t ht s hs⟩
  rw [nonlocalGreenShared_def, add_le_iff_nonpos_right]
  have hnum : 0 ≤ ∑ i : Fin n, δ i * ODE.omegaBasis L M B i t :=
    Finset.sum_nonneg fun i _ ↦ hb i t ht
  have hden : 0 ≤ 1 - ∑ j : Fin n, δ j * C (omegaCont L M B j) :=
    (sub_pos.mpr ha).le
  have hriesz : rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) ≤ 0 :=
    rieszEval_nonpos hc fun τ ↦ hg τ.1 τ.2 s hs
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hnum hden) hriesz

/-- **Combined Green's function solvability and sign comparison principle.** Under
`ODE.HomBVPUnique L M B` and hypotheses (a)–(c), the shared-functional nonlocal BVP is uniquely
solvable via `nonlocalGreenShared`, and for any Green's function $g$ of the homogeneous two-point
problem (`ODE.IsTwoPointGreen L M B g`), both the nonnegative and nonpositive comparison bounds
hold on $[a, b] \times [a, b]$. -/
theorem nonlocalGreenShared_comparison {a b : ℝ} {n : ℕ}
    {L : ODE.LinearDiffOp a b n} {M : ℝ} {B : ODE.TwoPointBC a b n}
    (huniq : ODE.HomBVPUnique L M B) {g : ℝ → ℝ → ℝ} (hg_green : ODE.IsTwoPointGreen L M B g)
    {δ : Fin n → ℝ} {C : StrongDual ℝ C(Set.Icc a b, ℝ)}
    (ha : ∑ j : Fin n, δ j * C (omegaCont L M B j) < 1)
    (hb : ∀ i : Fin n, ∀ t ∈ Set.Icc a b, 0 ≤ δ i * ODE.omegaBasis L M B i t)
    (hc : ∀ u : C(Set.Icc a b, ℝ), 0 ≤ u → 0 ≤ C u) :
    (∀ σ : C(Set.Icc a b, ℝ),
      IsNonlocalBVPSol L M B δ (fun _ ↦ C) σ
        (fun t ↦
          ∫ s in a..b, nonlocalGreenShared L M B δ C t s * σ (Set.projIcc a b L.hab.le s))) ∧
    ((∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, 0 ≤ g t s) →
      ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
        0 ≤ g t s ∧ g t s ≤ nonlocalGreenShared L M B δ C t s) ∧
    ((∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g t s ≤ 0) →
      ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
        nonlocalGreenShared L M B δ C t s ≤ g t s ∧ g t s ≤ 0) := by
  have heq := hg_green.eqOn_twoPointGreen huniq
  refine ⟨fun σ ↦ (existsUnique_nonlocalBVP_shared huniq ha.ne σ).1, ?_, ?_⟩
  · intro hg_pos t ht s hs
    have hg_pos' : ∀ τ ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, 0 ≤ ODE.twoPointGreen L M B τ r :=
      fun τ hτ r hr ↦ heq τ hτ r hr ▸ hg_pos τ hτ r hr
    rw [heq t ht s hs]
    exact nonlocalGreenShared_ge_twoPointGreen_of_nonneg ha hb hc hg_pos' t ht s hs
  · intro hg_neg t ht s hs
    have hg_neg' : ∀ τ ∈ Set.Icc a b, ∀ r ∈ Set.Icc a b, ODE.twoPointGreen L M B τ r ≤ 0 :=
      fun τ hτ r hr ↦ heq τ hτ r hr ▸ hg_neg τ hτ r hr
    rw [heq t ht s hs]
    exact nonlocalGreenShared_le_twoPointGreen_of_nonpos ha hb hc hg_neg' t ht s hs

/-- **Partial derivative of `nonlocalGreenShared` with respect to $\delta_k$.** Away from the
resonant hyperplane $\sum_{j=1}^n \delta_j C(\omega_j) = 1$,
$$\frac{\partial G}{\partial \delta_k}(t, s, \delta_1, \dots, \delta_n, M) =
  \frac{\omega_k(t)\bigl(1 - \sum_{j=1}^n \delta_j C(\omega_j)\bigr) +
    C(\omega_k) \sum_{j=1}^n \delta_j \omega_j(t)}
  {\bigl(1 - \sum_{j=1}^n \delta_j C(\omega_j)\bigr)^2}\, C(g_M(\cdot, s)).$$ -/
theorem hasDerivAt_nonlocalGreenShared_delta {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (δ : Fin n → ℝ) (C : StrongDual ℝ C(Set.Icc a b, ℝ)) (k : Fin n)
    (hsum : ∑ j : Fin n, δ j * C (omegaCont L M B j) ≠ 1) (t s : ℝ) :
    HasDerivAt (fun d ↦ nonlocalGreenShared L M B (Function.update δ k d) C t s)
      (((ODE.omegaBasis L M B k t * (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) +
          C (omegaCont L M B k) * ∑ j : Fin n, δ j * ODE.omegaBasis L M B j t) /
        (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) ^ 2) *
        rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s))
      (δ k) := by
  classical
  have hlin_sum : ∀ w : Fin n → ℝ,
      HasDerivAt (fun d ↦ ∑ j : Fin n, Function.update δ k d j * w j) (w k) (δ k) := by
    intro w
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun d ↦ Function.update δ k d j * w j) (if j = k then w k else 0) (δ k) := by
      intro j _
      by_cases hjk : j = k
      · subst hjk
        simpa [Function.update_self] using (hasDerivAt_id (δ j)).mul_const (w j)
      · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
        exact hasDerivAt_const (δ k) (δ j * w j)
    simpa using HasDerivAt.fun_sum hterm
  have hnum := hlin_sum (fun j ↦ ODE.omegaBasis L M B j t)
  have hden : HasDerivAt
      (fun d ↦ 1 - ∑ j : Fin n, Function.update δ k d j * C (omegaCont L M B j))
      (-C (omegaCont L M B k)) (δ k) :=
    (hlin_sum (fun j ↦ C (omegaCont L M B j))).const_sub 1
  have hden_ne :
      1 - ∑ j : Fin n, Function.update δ k (δ k) j * C (omegaCont L M B j) ≠ 0 := by
    rw [Function.update_eq_self]
    exact sub_ne_zero.mpr hsum.symm
  have hquot : HasDerivAt
      (fun d ↦ (∑ i : Fin n, Function.update δ k d i * ODE.omegaBasis L M B i t) /
        (1 - ∑ j : Fin n, Function.update δ k d j * C (omegaCont L M B j)))
      ((ODE.omegaBasis L M B k t * (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) -
          (∑ j : Fin n, δ j * ODE.omegaBasis L M B j t) * -C (omegaCont L M B k)) /
        (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) ^ 2)
      (δ k) := by
    have hq := hnum.div hden hden_ne
    rw [Function.update_eq_self] at hq
    exact hq
  have hmul := hquot.mul_const (rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s))
  have hadd := hmul.const_add (ODE.twoPointGreen L M B t s)
  have hfn : (fun d ↦ ODE.twoPointGreen L M B t s +
      ((∑ i : Fin n, Function.update δ k d i * ODE.omegaBasis L M B i t) /
        (1 - ∑ j : Fin n, Function.update δ k d j * C (omegaCont L M B j))) *
        rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s)) =
      fun d ↦ nonlocalGreenShared L M B (Function.update δ k d) C t s := by
    ext d
    rw [nonlocalGreenShared_def]
  rw [hfn] at hadd
  refine hadd.congr_deriv ?_
  ring

/-- `deriv` form of the partial derivative of `nonlocalGreenShared` with respect to $\delta_k$. -/
theorem deriv_nonlocalGreenShared_delta {a b : ℝ} {n : ℕ}
    (L : ODE.LinearDiffOp a b n) (M : ℝ) (B : ODE.TwoPointBC a b n)
    (δ : Fin n → ℝ) (C : StrongDual ℝ C(Set.Icc a b, ℝ)) (k : Fin n)
    (hsum : ∑ j : Fin n, δ j * C (omegaCont L M B j) ≠ 1) (t s : ℝ) :
    deriv (fun d ↦ nonlocalGreenShared L M B (Function.update δ k d) C t s) (δ k) =
      ((ODE.omegaBasis L M B k t * (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) +
          C (omegaCont L M B k) * ∑ j : Fin n, δ j * ODE.omegaBasis L M B j t) /
        (1 - ∑ j : Fin n, δ j * C (omegaCont L M B j)) ^ 2) *
        rieszEval C (fun τ : Set.Icc a b ↦ ODE.twoPointGreen L M B τ.1 s) :=
  (hasDerivAt_nonlocalGreenShared_delta L M B δ C k hsum t s).deriv

end ComparisonAndSensitivity

/-! ### 7. Concrete Non-Vacuity Witness on the Second-Order Dirichlet Operator -/

section NonVacuityWitness

private lemma dirichlet_affine_sol (c₀ c₁ : ℝ) :
    ODE.IsHomDiffSol (ODE.dirichletOp 0 1 zero_lt_one) 0 (fun t ↦ c₀ + c₁ * t) := by
  have hcd : ContDiff ℝ 2 (fun t : ℝ ↦ c₀ + c₁ * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ODE.isHomDiffSol_of_contDiff hcd fun τ _ ↦ ?_
  have hd : deriv (fun t : ℝ ↦ c₀ + c₁ * t) = fun _ : ℝ ↦ c₁ := funext fun t ↦
    (((hasDerivAt_id t).const_mul c₁).const_add c₀).deriv.trans (by ring)
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ c₀ + c₁ * t) τ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
    simp
  simp [ODE.LinearDiffOp.apply_def, h2]

/-- **Concrete second-order Dirichlet nonlocal BVP witness.** For $u''(t) = \sigma(t)$ on $[0, 1]$
with nonlocal boundary conditions $u(0) = \frac{1}{2} \int_0^1 u(s)\, ds$ and
$u(1) = \frac{1}{2} \int_0^1 u(s)\, ds$, the homogeneous two-point problem is nonresonant,
$\det(I_2 - A) = \frac{1}{2} \neq 0$, all comparison hypotheses hold with $g_0 \le 0$ on
$[0, 1]^2$, the nonlocal BVP is uniquely solvable for every $\sigma \in C([0, 1], \mathbb{R})$, and
$G(t, s) \le g_0(t, s) \le 0$ on $[0, 1]^2$ with strict negativity at $(1/2, 1/2)$. -/
theorem dirichlet_nonlocal_nonvacuity :
    let L := ODE.dirichletOp 0 1 zero_lt_one
    let B := ODE.dirichletBC 0 1
    let C := integralNonlocalFunctional (a := 0) (b := 1) (c := 0) (d := 1)
      le_rfl zero_le_one le_rfl 1
    let δ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ODE.HomBVPUnique L 0 B ∧
    (1 - nonlocalMatrix L 0 B δ (fun _ ↦ C)).det = 1 / 2 ∧
    (∀ σ : C(Set.Icc (0 : ℝ) 1, ℝ),
      IsNonlocalBVPSol L 0 B δ (fun _ ↦ C) σ
        (fun t ↦
          ∫ s in (0 : ℝ)..1,
            nonlocalGreenShared L 0 B δ C t s * σ (Set.projIcc 0 1 zero_le_one s)) ∧
      ∀ u : ℝ → ℝ, IsNonlocalBVPSol L 0 B δ (fun _ ↦ C) σ u →
        Set.EqOn u
          (fun t ↦
            ∫ s in (0 : ℝ)..1,
              nonlocalGreenShared L 0 B δ C t s * σ (Set.projIcc 0 1 zero_le_one s))
          (Set.Icc 0 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      nonlocalGreenShared L 0 B δ C t s ≤ ODE.twoPointGreen L 0 B t s ∧
        ODE.twoPointGreen L 0 B t s ≤ 0) ∧
    nonlocalGreenShared L 0 B δ C (1 / 2) (1 / 2) < 0 := by
  intro L B C δ
  have huniq : ODE.HomBVPUnique L 0 B := ODE.homBVPUnique_dirichlet zero_lt_one
  have hω₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ODE.omegaBasis L 0 B 0 t = 1 - t := by
    let ψ : ℝ → ℝ := fun t ↦ 1 + (-1) * t
    have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_const.mul contDiff_id)
    have hψ_bc : B.evalWithin ψ = Pi.single 0 1 := by
      rw [B.evalWithin_eq_eval zero_lt_one hψ_cd.contDiffAt hψ_cd.contDiffAt]
      ext i
      fin_cases i <;> simp [B, ODE.TwoPointBC.eval_apply, ψ]
    intro t ht
    have h1 := ODE.linearCombination_omegaBasis_eqOn huniq
      (show ODE.IsHomDiffSol L 0 ψ from dirichlet_affine_sol 1 (-1)) ht
    simp only [Fin.sum_univ_two, Fin.isValue, hψ_bc, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, Pi.add_apply, Pi.zero_apply, add_zero] at h1
    linarith [show ψ t = 1 - t by ring]
  have hω₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ODE.omegaBasis L 0 B 1 t = t := by
    let ψ : ℝ → ℝ := fun t ↦ 0 + 1 * t
    have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_const.mul contDiff_id)
    have hψ_bc : B.evalWithin ψ = Pi.single 1 1 := by
      rw [B.evalWithin_eq_eval zero_lt_one hψ_cd.contDiffAt hψ_cd.contDiffAt]
      ext i
      fin_cases i <;> simp [B, ODE.TwoPointBC.eval_apply, ψ]
    intro t ht
    have h1 := ODE.linearCombination_omegaBasis_eqOn huniq
      (show ODE.IsHomDiffSol L 0 ψ from dirichlet_affine_sol 0 1) ht
    simp only [Fin.sum_univ_two, Fin.isValue, hψ_bc, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, Pi.add_apply, Pi.zero_apply, zero_add] at h1
    linarith [show ψ t = t by ring]
  have hsum_ω : omegaCont L 0 B 0 + omegaCont L 0 B 1 = 1 := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, omegaCont_apply,
      hω₀ x.1 x.2, hω₁ x.1 x.2]
    ring
  have hC_one : C 1 = 1 := by
    simp [C, integralNonlocalFunctional_apply]
  have hsum_val : (∑ j : Fin 2, δ j * C (omegaCont L 0 B j)) = 1 / 2 := by
    rw [Fin.sum_univ_two]
    dsimp only [δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hadd : C (omegaCont L 0 B 0) + C (omegaCont L 0 B 1) = 1 := by
      rw [← map_add, hsum_ω, hC_one]
    linarith
  have hdet_val : (1 - nonlocalMatrix L 0 B δ (fun _ ↦ C)).det = 1 / 2 := by
    rw [det_one_sub_nonlocalMatrix_const, hsum_val]
    norm_num
  have ha : ∑ j : Fin 2, δ j * C (omegaCont L 0 B j) < 1 := by
    rw [hsum_val]
    norm_num
  have hb : ∀ i : Fin 2, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ δ i * ODE.omegaBasis L 0 B i t := by
    intro i t ht
    fin_cases i
    · change 0 ≤ δ 0 * ODE.omegaBasis L 0 B 0 t
      dsimp only [δ, Fin.isValue, Matrix.cons_val_zero]
      rw [hω₀ t ht]
      nlinarith [ht.1, ht.2]
    · change 0 ≤ δ 1 * ODE.omegaBasis L 0 B 1 t
      simp only [δ, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hω₁ t ht]
      nlinarith [ht.1, ht.2]
  have hc : ∀ u : C(Set.Icc (0 : ℝ) 1, ℝ), 0 ≤ u → 0 ≤ C u := by
    intro u hu
    rw [integralNonlocalFunctional_apply]
    refine intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ ?_
    simp only [ContinuousMap.one_apply, mul_one]
    exact hu _
  have hg_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ODE.twoPointGreen L 0 B t s ≤ 0 := by
    intro t ht s hs
    rw [ODE.twoPointGreen_dirichlet_eq t ht s hs]
    split_ifs with hst
    · nlinarith [ht.1, ht.2, hs.1, hs.2, hst]
    · nlinarith [ht.1, ht.2, hs.1, hs.2]
  have hcomp := nonlocalGreenShared_le_twoPointGreen_of_nonpos ha hb hc hg_neg
  have hstrict : nonlocalGreenShared L 0 B δ C (1 / 2) (1 / 2) < 0 := by
    have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have hle := (hcomp (1 / 2) hm (1 / 2) hm).1
    have hg_mid : ODE.twoPointGreen L 0 B (1 / 2) (1 / 2) = -1 / 4 := by
      rw [ODE.twoPointGreen_dirichlet_eq (1 / 2) hm (1 / 2) hm]
      norm_num
    linarith
  exact ⟨huniq, hdet_val, fun σ ↦ existsUnique_nonlocalBVP_shared huniq ha.ne σ, hcomp, hstrict⟩

end NonVacuityWitness

end Papers.arxiv_2107_05006
