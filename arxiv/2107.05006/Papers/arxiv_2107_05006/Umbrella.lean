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

public import Papers.arxiv_2107_05006.NonlocalGreen
public import Papers.arxiv_2107_05006.PeriodicBVPBridge
public import Papers.arxiv_2107_05006.PeriodicGreen
public import Papers.arxiv_2107_05006.RieszFubini

/-!
# Green's Function for $n$-th Order Linear Differential Equations with Nonlocal Boundary Conditions

Formalization of Alberto Cabada, Lucía López-Somoza, and Mouhcine Yousfi,
*Green's function related to a $n$ order linear differential equation coupled to arbitrary linear
non local boundary conditions* (`arXiv:2107.05006v1`, submitted 2021-07-11), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or
megatheorems.

## Module Overview

- `Papers.arxiv_2107_05006.RieszFubini`: Riesz–Markov–Kakutani Jordan extension `rieszEval` of
  continuous linear functionals `φ : StrongDual ℝ C(Set.Icc a b, ℝ)` to bounded Borel measurable
  functions on `[a, b]`, Fubini commutation for `ODE.twoPointGreen L M B` across all orders
  `n ≥ 1`, and concrete weighted-integral, Dirac, and multi-point nonlocal functionals.
- `Papers.arxiv_2107_05006.NonlocalGreen`: General $n$-th order nonlocal boundary value problem
  (`IsNonlocalBVPSol`), basis-independent determinant characterization of inhomogeneous two-point
  BVP solvability (`existsUnique_inhomBVP_iff_det_basis_ne_zero`, `det_basis_ne_zero_iff`,
  `rank_coeffMatrix_necessary_not_sufficient`), Green's function / boundary basis equivalence
  (`existsUnique_twoPointGreen_iff_existsUnique_omegaBasis`), explicit nonlocal Green's function
  `nonlocalGreen` and matrix spectral criterion $\det(I_n - A) \neq 0$
  (`existsUnique_nonlocalBVP_of_det_ne_zero`, `unique_nonlocalBVP_iff_det_ne_zero`), rank-one
  shared-functional formula `nonlocalGreenShared` (`existsUnique_nonlocalBVP_shared`), comparison
  principles (`nonlocalGreenShared_comparison`), and parameter derivative formula
  (`hasDerivAt_nonlocalGreenShared_delta`).
- `Papers.arxiv_2107_05006.PeriodicGreen`: Explicit homogeneous and perturbed first-order
  periodic Green's functions (`greenHomPeriodic`, `greenPeriodic`, `greenPeriodicLeftDiag`,
  `greenPeriodicZero`, `greenPeriodicZeroLeftDiag`), reflection symmetries, $\delta$-monotonicity,
  exact constant-sign parameter intervals across the $(M, \delta)$-plane
  (`greenPeriodic_constant_sign_plane`), and critical threshold behaviors for $M > 0$, $M < 0$,
  and $M = 0$.
- `Papers.arxiv_2107_05006.PeriodicBVPBridge`: Canonical ODE/BVP formulation of the Section 3
  perturbed periodic problem (`periodicOp`, `periodicBC`, `periodicIntegralFunctional`,
  `IsPeriodicNonlocalSol`), spectrum $\Lambda_{M\delta} = \{(M, M) \mid M \in \mathbb{R}\}$
  (`periodicSpectrum_iff`), identification with `ODE.twoPointGreen` and `ODE.omegaBasis`, unique
  solvability for both $M \neq 0, \delta \neq M$ and the degenerate two-point eigenvalue case
  $M = 0, \delta \neq 0$ (`existsUnique_periodicNonlocalSol_iff`), BVP reflection proof of
  antisymmetry (`greenPeriodic_symm_of_bvp`, `greenPeriodicZero_symm_of_bvp`), and sufficiency vs.
  non-necessity of the abstract comparison hypotheses
  (`periodic_comparison_sufficient_not_necessary`).

## Source correspondence

Covers Sections 1–3 of `arXiv:2107.05006v1` (`Cabada-Lopez-Mouchine.tex`). Specifically, the
cross-module theorem `greenPeriodic_eq_nonlocalGreenShared` below links Section 3's explicit
kernel `greenPeriodic` directly to Section 2's `nonlocalGreenShared` and `nonlocalGreen`
specialized to `periodicOp`, `periodicBC`, and `periodicIntegralFunctional`.

## Formalization Notes

See `README.md#formalization-notes` for three Section 3 constant-sign / critical-threshold
statement notes (diagonal convention at $\delta = M / (1 - e^M)$ and $\delta = -1$, upper critical
endpoint misprint $M e^M / (1 - e^M)$ vs. $M e^M / (e^M - 1)$ and boundary vanishing only at
$(1, 1)$).
-/

public section

namespace Papers.arxiv_2107_05006

/-- Direct bridge between Section 3's explicit first-order periodic Green's function
`greenPeriodic δ M t s` and Section 2's general shared-functional and matrix nonlocal Green's
functions (`nonlocalGreenShared` and `nonlocalGreen`) on `[0, 1] × [0, 1]` for $M \neq 0$ and
$\delta \neq M$. -/
theorem greenPeriodic_eq_nonlocalGreenShared {M δ : ℝ} (hM : M ≠ 0) (hδM : δ ≠ M)
    {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenPeriodic δ M t s =
      nonlocalGreenShared periodicOp M periodicBC (fun _ ↦ δ) periodicIntegralFunctional t s ∧
    greenPeriodic δ M t s =
      nonlocalGreen periodicOp M periodicBC (fun _ ↦ δ)
        (fun _ ↦ periodicIntegralFunctional) t s := by
  have hsum : (∑ j : Fin 1, (fun _ : Fin 1 ↦ δ) j *
      periodicIntegralFunctional (omegaCont periodicOp M periodicBC j)) ≠ 1 := by
    rw [Fin.sum_univ_one, omegaCont_def]
    exact (periodic_nonresonance_iff hM δ).mpr hδM
  have hshared : greenPeriodic δ M t s =
      nonlocalGreenShared periodicOp M periodicBC (fun _ ↦ δ) periodicIntegralFunctional t s := by
    rw [greenPeriodic_eq_sharedFormula hM hδM ht hs, nonlocalGreenShared_def,
      Fin.sum_univ_one, Fin.sum_univ_one, omegaCont_def]
  exact ⟨hshared, hshared.trans
    (nonlocalGreen_const_eq_nonlocalGreenShared periodicOp M periodicBC (fun _ ↦ δ)
      periodicIntegralFunctional hsum t s).symm⟩

/-- Direct equivalence between `IsPeriodicNonlocalSol M δ σ u` in Section 3 and the general
$n$-th order nonlocal BVP predicate `IsNonlocalBVPSol` in Section 1 specialized to `periodicOp`,
`periodicBC`, and `periodicIntegralFunctional`. -/
theorem isPeriodicNonlocalSol_iff_isNonlocalBVPSol (M δ : ℝ) (σ : C(Set.Icc (0 : ℝ) 1, ℝ))
    (u : ℝ → ℝ) :
    IsPeriodicNonlocalSol M δ σ u ↔
      IsNonlocalBVPSol periodicOp M periodicBC (fun _ ↦ δ)
        (fun _ ↦ periodicIntegralFunctional) σ u := by
  rw [isPeriodicNonlocalSol_iff_isLinearBVPSol, isNonlocalBVPSol_def]
  simp only [Nat.cast_one]

end Papers.arxiv_2107_05006
