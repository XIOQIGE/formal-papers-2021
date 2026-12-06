module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wangjin Yao, Liping Dong, and Jing Zeng,
   "Variational approach to the existence of solutions for non-instantaneous impulsive
   differential equations with perturbation", arXiv:2103.16114 (v1),
   https://arxiv.org/abs/2103.16114. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalDirichlet
public import Papers.arxiv_2103_16114.NonlinearGrowth

import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.ProjIcc

/-!
# Classical and Weak Impulsive Solutions and Variational Energy Functional

Formalization of classical and weak formulations of the perturbed second-order non-instantaneous
impulsive Dirichlet boundary value problem, the integration-by-parts passage from classical to weak
solutions, the variational energy functional on `TauCeti.D1p0`, its $C^1$ Fréchet calculus, and the
equivalence between critical points and weak solutions for `main.tex`
(`arXiv:2103.16114v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_16114.intervalRepresentativeL_intervalGradientCLE`,
  `intervalRepresentativeL_intervalGradientCLE_symm`: compatibility of continuous interval
  representatives across `TauCeti.W1p0.intervalGradientCLE`.
* `Papers.arxiv_2103_16114.IsClassicalImpulsiveSolution`,
  `isClassicalImpulsiveSolution_def`, `isClassicalImpulsiveSolution_iff`,
  `Papers.arxiv_2103_16114.IsWeakSolution`, `isWeakSolution_def`, `isWeakSolution_iff`:
  classical piecewise-$C^2$/$C^1$ and Sobolev $H_0^1(0, T)$ weak formulations of the perturbed
  non-instantaneous impulsive problem.
* `Papers.arxiv_2103_16114.classicalToW1p0`, `intervalRepresentativeL_classicalToW1p0`,
  `isWeakSolution_classicalToW1p0`, `exists_isClassicalImpulsiveSolution_witness`: canonical
  embedding of classical impulsive solutions into `W1p0`, subinterval integration-by-parts proof
  that every classical solution is a weak solution, and a concrete inhabited witness with a
  nontrivial derivative jump $\alpha_0 = 1 \ne -2 = \alpha_1$.
* `Papers.arxiv_2103_16114.subintervalDiffCLM`, `subintervalDiffCLM_def`,
  `subintervalDiffCLM_apply`, `subintervalPotential`, `subintervalPotential_def`,
  `energyFunctional`, `energyFunctional_def`, `energyFunctional_eq_half_norm_sq`,
  `energyFunctional_zero`: bounded subinterval difference operator, subinterval potential
  $\varphi_i$, and variational energy functional $I$ on `D1p0`.
* `Papers.arxiv_2103_16114.contDiff_subintervalPotential`,
  `fderiv_subintervalPotential_apply`, `contDiff_energyFunctional`,
  `fderiv_energyFunctional_apply`, `fderiv_energyFunctional_sub_apply`,
  `isWeakSolution_iff_fderiv_energyFunctional_eq_zero`,
  `isWeakSolution_intervalGradientCLE_symm_iff`: $C^1$ Fréchet differentiability of $\varphi_i$ and
  $I$, derivative difference identity on `D1p0`, and critical-point characterization of weak
  solutions.

## Source correspondence

* Section 1 (`main.tex`, lines 145–155, display `(1.1)`):
  `IsClassicalImpulsiveSolution` and `exists_isClassicalImpulsiveSolution_witness`.
* Section 2 (`main.tex`, lines 277–311, displays `(2.2)`,
  `(2.3)`, `(2.4)`): `IsWeakSolution`, `classicalToW1p0`,
  `intervalRepresentativeL_classicalToW1p0`, and `isWeakSolution_classicalToW1p0`.
* Section 2 (`main.tex`, lines 312–357, displays `(2.5)`,
  `(2.7)`): `subintervalDiffCLM`, `subintervalPotential`,
  `energyFunctional`, `energyFunctional_eq_half_norm_sq`, `energyFunctional_zero`,
  `contDiff_subintervalPotential`, `fderiv_subintervalPotential_apply`,
  `contDiff_energyFunctional`, `fderiv_energyFunctional_apply`,
  `fderiv_energyFunctional_sub_apply`, `isWeakSolution_iff_fderiv_energyFunctional_eq_zero`, and
  `isWeakSolution_intervalGradientCLE_symm_iff`.

## Formalization Notes

* Sign discrepancy in display `(2.7)` (`main.tex`, lines 350–355 of `arXiv:2103.16114v1`):
  differentiating the energy functional `(2.5)` (`main.tex`, lines 313–318), whose linear
  impulse term is $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) u(t_i)$, gives
  $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) v(t_i)$ in $I'(u)v$ (`fderiv_energyFunctional_apply`),
  whereas display `(2.7)` prints $+\sum_{i=1}^N [\alpha_{i-1} - \alpha_i] v(t_i)$. With the true
  derivative sign $-\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) v(t_i)$, the critical-point equation
  $I'(u)v = 0$ is equivalent to the weak formulation `(2.4)` (`main.tex`, lines 303–308),
  confirming the critical-point equivalence stated on line 356
  (`isWeakSolution_iff_fderiv_energyFunctional_eq_zero`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2103_16114

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureRestrictIooVarFunc {T : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Continuous representative bridge across `intervalGradientCLE` -/

/-- The continuous representative on `D1p0` of `TauCeti.W1p0.intervalGradientCLE _ hT u` agrees
with the continuous representative on `W1p` of `u`. -/
theorem intervalRepresentativeL_intervalGradientCLE {T : ℝ} (hT : 0 < T)
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    TauCeti.D1p0.intervalRepresentativeL hT
        (TauCeti.W1p0.intervalGradientCLE (by norm_num) hT u) =
      TauCeti.W1p.intervalRepresentativeL hT
        (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) := by
  rw [TauCeti.D1p0.intervalRepresentativeL_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Submodule.subtypeL_apply]

/-- The continuous representative on `W1p` of `(TauCeti.W1p0.intervalGradientCLE _ hT).symm g`
agrees with the continuous representative on `D1p0` of `g`. -/
theorem intervalRepresentativeL_intervalGradientCLE_symm {T : ℝ} (hT : 0 < T)
    (g : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.intervalRepresentativeL hT
        (((TauCeti.W1p0.intervalGradientCLE (by norm_num) hT).symm g) :
          TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) =
      TauCeti.D1p0.intervalRepresentativeL hT g := by
  rw [TauCeti.D1p0.intervalRepresentativeL_def]
  rfl

/-! ### 2. Classical and weak impulsive solutions and integration by parts -/

/-- Classical solution of the perturbed second-order non-instantaneous impulsive Dirichlet problem
on $[0, T]$: $u$ is continuous on $[0, T]$ with $u(0) = u(T) = 0$ and right-hand derivative
$\alpha_0$ at $0$, is $C^2$ on each active closure $[s_i, t_{i+1}]$ ($i \le N$) solving
$-u''(\tau) = D_x F_i(\tau, u(\tau) - u(t_{i+1})) + p(\tau)$ almost everywhere on $(s_i, t_{i+1}]$,
and is $C^1$ on each impulse closure $[t_i, s_i]$ ($1 \le i \le N$) with constant derivative
$\alpha_i$ on $(t_i, s_i]$ and matching one-sided derivatives at $s_i$. -/
@[expose, nolint defsWithUnderscore]
def IsClassicalImpulsiveSolution (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ u 0 = 0 ∧ u T = 0 ∧
    derivWithin u (Set.Icc (s 0) (t 1)) 0 = αImp 0 ∧
    (∀ i ≤ N, ContDiffOn ℝ 2 u (Set.Icc (s i) (t (i + 1))) ∧
      ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioc (s i) (t (i + 1))),
        -derivWithin (derivWithin u (Set.Icc (s i) (t (i + 1)))) (Set.Icc (s i) (t (i + 1))) τ =
          deriv (F i τ) (u τ - u (t (i + 1))) + (p : ℝ → ℝ) τ) ∧
    (∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 u (Set.Icc (t i) (s i)) ∧
      (∀ τ ∈ Set.Ioc (t i) (s i), derivWithin u (Set.Icc (t i) (s i)) τ = αImp i) ∧
      derivWithin u (Set.Icc (s i) (t (i + 1))) (s i) = derivWithin u (Set.Icc (t i) (s i)) (s i))

/-- Definitional unfolding of `IsClassicalImpulsiveSolution`. -/
theorem isClassicalImpulsiveSolution_def (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) (u : ℝ → ℝ) :
    IsClassicalImpulsiveSolution N T s t αImp F p u =
      (ContinuousOn u (Set.Icc 0 T) ∧ u 0 = 0 ∧ u T = 0 ∧
        derivWithin u (Set.Icc (s 0) (t 1)) 0 = αImp 0 ∧
        (∀ i ≤ N, ContDiffOn ℝ 2 u (Set.Icc (s i) (t (i + 1))) ∧
          ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioc (s i) (t (i + 1))),
            -derivWithin (derivWithin u (Set.Icc (s i) (t (i + 1))))
                (Set.Icc (s i) (t (i + 1))) τ =
              deriv (F i τ) (u τ - u (t (i + 1))) + (p : ℝ → ℝ) τ) ∧
        (∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 u (Set.Icc (t i) (s i)) ∧
          (∀ τ ∈ Set.Ioc (t i) (s i), derivWithin u (Set.Icc (t i) (s i)) τ = αImp i) ∧
          derivWithin u (Set.Icc (s i) (t (i + 1))) (s i) =
            derivWithin u (Set.Icc (t i) (s i)) (s i))) := rfl

@[simp, grind =]
theorem isClassicalImpulsiveSolution_iff (N : ℕ) (T : ℝ) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) (u : ℝ → ℝ) :
    IsClassicalImpulsiveSolution N T s t αImp F p u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ u 0 = 0 ∧ u T = 0 ∧
        derivWithin u (Set.Icc (s 0) (t 1)) 0 = αImp 0 ∧
        (∀ i ≤ N, ContDiffOn ℝ 2 u (Set.Icc (s i) (t (i + 1))) ∧
          ∀ᵐ τ ∂MeasureTheory.volume.restrict (Set.Ioc (s i) (t (i + 1))),
            -derivWithin (derivWithin u (Set.Icc (s i) (t (i + 1))))
                (Set.Icc (s i) (t (i + 1))) τ =
              deriv (F i τ) (u τ - u (t (i + 1))) + (p : ℝ → ℝ) τ) ∧
        (∀ i ∈ Finset.Icc 1 N, ContDiffOn ℝ 1 u (Set.Icc (t i) (s i)) ∧
          (∀ τ ∈ Set.Ioc (t i) (s i), derivWithin u (Set.Icc (t i) (s i)) τ = αImp i) ∧
          derivWithin u (Set.Icc (s i) (t (i + 1))) (s i) =
            derivWithin u (Set.Icc (t i) (s i)) (s i)) := Iff.rfl

/-- Weak solution in $H_0^1(0, T)$ (`TauCeti.W1p0`) of the perturbed second-order
non-instantaneous impulsive Dirichlet problem on $(0, T)$. -/
@[expose, nolint defsWithUnderscore]
def IsWeakSolution (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) : Prop :=
  ∀ v : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
    -(∫ τ in (0 : ℝ)..T,
        TauCeti.W1p.gradient (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ *
          TauCeti.W1p.gradient
            (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ) +
      (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
        TauCeti.W1p.intervalRepresentativeL hT
          (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 T hT.le (t i))) =
    -∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)),
      (deriv (F i τ)
          (TauCeti.W1p.intervalRepresentativeL hT
              (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le τ) -
            TauCeti.W1p.intervalRepresentativeL hT
              (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le (t (i + 1)))) + (p : ℝ → ℝ) τ) *
      (TauCeti.W1p.intervalRepresentativeL hT
          (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 T hT.le τ) -
        TauCeti.W1p.intervalRepresentativeL hT
          (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 T hT.le (t (i + 1))))

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_def (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IsWeakSolution N hT s t αImp F p u =
      (∀ v : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
        -(∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient
                (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient
                (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ) +
          (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
            TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le (t i))) =
        -∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.W1p.intervalRepresentativeL hT
                  (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
                  (Set.projIcc 0 T hT.le τ) -
                TauCeti.W1p.intervalRepresentativeL hT
                  (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
                  (Set.projIcc 0 T hT.le (t (i + 1)))) + (p : ℝ → ℝ) τ) *
          (TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le τ) -
            TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le (t (i + 1))))) := rfl

@[simp↓, grind =]
theorem isWeakSolution_iff (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IsWeakSolution N hT s t αImp F p u ↔
      ∀ v : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2,
        -(∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient
                (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient
                (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) τ) +
          (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
            TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le (t i))) =
        -∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.W1p.intervalRepresentativeL hT
                  (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
                  (Set.projIcc 0 T hT.le τ) -
                TauCeti.W1p.intervalRepresentativeL hT
                  (u : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
                  (Set.projIcc 0 T hT.le (t (i + 1)))) + (p : ℝ → ℝ) τ) *
          (TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le τ) -
            TauCeti.W1p.intervalRepresentativeL hT
              (v : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
              (Set.projIcc 0 T hT.le (t (i + 1)))) := Iff.rfl

section ClassicalToWeak

private lemma s_le_s_of_le {N : ℕ} {T : ℝ} {s t : ℕ → ℝ} (h : IsImpulsivePartition N T s t)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : s i ≤ s j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hij with hik | rfl
    · have hkN : k ≤ N := Nat.le_of_succ_le hj
      have hmem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, hj⟩
      exact (ih hik hkN).trans ((h.s_lt_t_succ hkN).trans (h.t_lt_s hmem)).le
    · exact le_rfl

private lemma t_mem_Icc_of_mem_Icc {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (h : IsImpulsivePartition N T s t) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) : t i ∈ Icc 0 T := by
  rw [Finset.mem_Icc] at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact h.t_succ_mem_Icc (by omega)

private lemma t_succ_le_t_of_lt {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (h : IsImpulsivePartition N T s t) {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    t (i + 1) ≤ t j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rcases (Nat.le_of_lt_succ hij).eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hmem : i + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 i, by omega⟩
    exact (((h.t_lt_s hmem).trans_le (s_le_s_of_le h hlt (by omega))).trans
      (h.s_lt_t_succ (by omega))).le

private lemma disjoint_impulse_Ioc {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 N) (hij : i ≠ j) :
    Disjoint (Ioc (t i) (s i)) (Ioc (t j) (s j)) := by
  rw [Set.disjoint_left]; intro τ hτi hτj
  rw [Finset.mem_Icc] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hτi.2, hτj.1, h.s_lt_t_succ hi.2, t_succ_le_t_of_lt h hlt hj.2]
  · linarith [hτj.2, hτi.1, h.s_lt_t_succ hj.2, t_succ_le_t_of_lt h hgt hi.2]

private lemma disjoint_active_impulse_Ioc {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (h : IsImpulsivePartition N T s t) {i j : ℕ}
    (hi : i ≤ N) (hj : j ∈ Finset.Icc 1 N) :
    Disjoint (Ioc (s i) (t (i + 1))) (Ioc (t j) (s j)) := by
  rw [Set.disjoint_left]; intro τ hτa hτb
  rw [Finset.mem_Icc] at hj
  rcases le_or_gt j i with hji | hij
  · linarith [hτa.1, hτb.2, s_le_s_of_le h hji hi]
  · linarith [hτa.2, hτb.1, t_succ_le_t_of_lt h hij hj.2]

private lemma intervalIntegral_eq_sum_active_add_impulse {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 T) :
    ∫ τ in (0 : ℝ)..T, g τ =
      (∑ i ∈ Finset.range (N + 1), ∫ τ in s i..t (i + 1), g τ) +
        ∑ i ∈ Finset.Icc 1 N, ∫ τ in t i..s i, g τ := by
  have hmono {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable g volume a b :=
    hg.mono_set (by rw [uIcc_of_le hpart.horizon_pos.le]; exact uIcc_subset_Icc ha hb)
  have hstep (k : ℕ) (hk : k ≤ N) :
      ∫ τ in (0 : ℝ)..t (k + 1), g τ =
        (∑ i ∈ Finset.range (k + 1), ∫ τ in s i..t (i + 1), g τ) +
          ∑ i ∈ Finset.Icc 1 k, ∫ τ in t i..s i, g τ := by
    induction k with
    | zero => simp [hpart.s_zero]
    | succ m ih =>
      have hmN : m ≤ N := Nat.le_of_succ_le hk
      have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hpart.horizon_pos.le
      have ht1 := hpart.t_succ_mem_Icc hmN
      have hs1 := hpart.s_mem_Icc hk
      have ht2 := hpart.t_succ_mem_Icc hk
      have hsplit : ∫ τ in (0 : ℝ)..t (m + 2), g τ =
          (∫ τ in (0 : ℝ)..t (m + 1), g τ) + (∫ τ in t (m + 1)..s (m + 1), g τ) +
            ∫ τ in s (m + 1)..t (m + 2), g τ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hmono h0 hs1) (hmono hs1 ht2),
          ← intervalIntegral.integral_add_adjacent_intervals (hmono h0 ht1) (hmono ht1 hs1)]
      rw [hsplit, ih hmN, Finset.sum_range_succ _ (m + 1),
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
      linarith
  simpa only [hpart.t_succ_eq_horizon] using hstep N le_rfl

private noncomputable def classicalPiecewiseDeriv (N : ℕ) (s t αImp : ℕ → ℝ) (u : ℝ → ℝ)
    (τ : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (N + 1),
      (Ioc (s i) (t (i + 1))).indicator (derivWithin u (Icc (s i) (t (i + 1)))) τ) +
    ∑ i ∈ Finset.Icc 1 N, (Ioc (t i) (s i)).indicator (fun _ ↦ αImp i) τ

private lemma classicalPiecewiseDeriv_eq_on_active {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) (u : ℝ → ℝ)
    {i : ℕ} (hi : i ≤ N) {τ : ℝ} (hτ : τ ∈ Ioc (s i) (t (i + 1))) :
    classicalPiecewiseDeriv N s t αImp u τ = derivWithin u (Icc (s i) (t (i + 1))) τ := by
  dsimp only [classicalPiecewiseDeriv]
  have hact : (∑ j ∈ Finset.range (N + 1),
        (Ioc (s j) (t (j + 1))).indicator (derivWithin u (Icc (s j) (t (j + 1)))) τ) =
      derivWithin u (Icc (s i) (t (i + 1))) τ := by
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hτ _
    · intro j hj hji
      exact indicator_of_notMem (Set.disjoint_left.mp
        (hpart.disjoint_Ioc hi (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hji.symm) hτ) _
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  have himp : (∑ j ∈ Finset.Icc 1 N, (Ioc (t j) (s j)).indicator (fun _ ↦ αImp j) τ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      indicator_of_notMem (Set.disjoint_left.mp (disjoint_active_impulse_Ioc hpart hi hj) hτ) _
  rw [hact, himp, add_zero]

private lemma classicalPiecewiseDeriv_eq_on_impulse {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) (u : ℝ → ℝ)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) {τ : ℝ} (hτ : τ ∈ Ioc (t i) (s i)) :
    classicalPiecewiseDeriv N s t αImp u τ = αImp i := by
  dsimp only [classicalPiecewiseDeriv]
  have hact : (∑ j ∈ Finset.range (N + 1),
        (Ioc (s j) (t (j + 1))).indicator (derivWithin u (Icc (s j) (t (j + 1)))) τ) = 0 :=
    Finset.sum_eq_zero fun j hj ↦
      indicator_of_notMem (Set.disjoint_right.mp
        (disjoint_active_impulse_Ioc hpart (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi) hτ) _
  have himp : (∑ j ∈ Finset.Icc 1 N, (Ioc (t j) (s j)).indicator (fun _ ↦ αImp j) τ) = αImp i := by
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hτ _
    · intro j hj hji
      exact indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_impulse_Ioc hpart hi hj hji.symm) hτ) _
    · exact fun hnot ↦ absurd hi hnot
  rw [hact, himp, zero_add]

private lemma memLp_indicator_of_continuousOn_Icc {T a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    MemLp ((Ioc a b).indicator g) 2 (volume.restrict (Ioo 0 T)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable ((Ioc a b).indicator g) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  refine MemLp.of_bound hmeas.restrict (max C 0) (Eventually.of_forall fun τ ↦ ?_)
  by_cases hτ : τ ∈ Ioc a b
  · rw [indicator_of_mem hτ]; exact (hC τ (Ioc_subset_Icc_self hτ)).trans (le_max_left C 0)
  · rw [indicator_of_notMem hτ, norm_zero]; exact le_max_right C 0

private lemma memLp_finset_fun_sum {T : ℝ} (J : Finset ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ i ∈ J, MemLp (f i) 2 (volume.restrict (Ioo 0 T))) :
    MemLp (fun τ ↦ ∑ i ∈ J, f i τ) 2 (volume.restrict (Ioo 0 T)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hsum : (fun τ ↦ ∑ i ∈ insert j s, f i τ) = fun τ ↦ f j τ + ∑ i ∈ s, f i τ := by
      ext τ; exact Finset.sum_insert hj
    rw [hsum]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_classicalPiecewiseDeriv {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) :
    MemLp (classicalPiecewiseDeriv N s t αImp u) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨_, _, _, _, hu_act, _⟩ := (isClassicalImpulsiveSolution_iff _ _ _ _ _ _ _ _).mp hu
  refine (memLp_finset_fun_sum (Finset.range (N + 1)) fun i hi ↦ ?_).add
    (memLp_finset_fun_sum (Finset.Icc 1 N) fun _ _ ↦
      memLp_indicator_of_continuousOn_Icc continuousOn_const)
  have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact memLp_indicator_of_continuousOn_Icc (((hu_act i hiN).1.of_le one_le_two)
    |>.continuousOn_derivWithin (uniqueDiffOn_Icc (hpart.s_lt_t_succ hiN)) le_rfl)

private lemma integral_derivWithin_Icc_eq_sub {a b x : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_c1 : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    ∫ τ in a..x, derivWithin f (Icc a b) τ = f x - f a := by
  have hg_cont := hf_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hf_cont.mono (Icc_subset_Icc_right hx.2)) (fun τ hτ ↦ ?_)
    ((hg_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
  have hnhds : Icc a b ∈ 𝓝 τ := Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 hx.2)
  rw [derivWithin_of_mem_nhds hnhds]
  exact (((hf_c1 τ ⟨hτ.1.le, (lt_of_lt_of_le hτ.2 hx.2).le⟩).contDiffAt hnhds).differentiableAt
    one_ne_zero).hasDerivAt

private lemma integral_classicalPiecewiseDeriv_eq {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∫ τ in (0 : ℝ)..x, classicalPiecewiseDeriv N s t αImp u τ = u x := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  obtain ⟨hu_cont, hu0, _, _, hu_act, hu_imp⟩ :=
    (isClassicalImpulsiveSolution_iff _ _ _ _ _ _ _ _).mp hu
  have hw_ii : IntervalIntegrable (classicalPiecewiseDeriv N s t αImp u) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hpart.horizon_pos.le).mpr
      ((memLp_classicalPiecewiseDeriv hpart hu).integrable one_le_two)
  have hmono {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable (classicalPiecewiseDeriv N s t αImp u) volume a b :=
    hw_ii.mono_set (by rw [uIcc_of_le hpart.horizon_pos.le]; exact uIcc_subset_Icc ha hb)
  have hact_sub {i : ℕ} (hi : i ≤ N) {y : ℝ} (hy : y ∈ Icc (s i) (t (i + 1))) :
      ∫ τ in s i..y, classicalPiecewiseDeriv N s t αImp u τ = u y - u (s i) := by
    rw [intervalIntegral.integral_of_le hy.1, setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
      classicalPiecewiseDeriv_eq_on_active hpart αImp u hi ⟨hτ.1, hτ.2.trans hy.2⟩,
      ← intervalIntegral.integral_of_le hy.1]
    exact integral_derivWithin_Icc_eq_sub (hpart.s_lt_t_succ hi)
      (hu_cont.mono (Icc_subset_Icc (hpart.s_nonneg hi) (hpart.t_succ_le_horizon hi)))
      ((hu_act i hi).1.of_le one_le_two) hy
  have himp_sub {i : ℕ} (hi : i ∈ Finset.Icc 1 N) {y : ℝ} (hy : y ∈ Icc (t i) (s i)) :
      ∫ τ in t i..y, classicalPiecewiseDeriv N s t αImp u τ = u y - u (t i) := by
    rw [intervalIntegral.integral_of_le hy.1, setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
      (classicalPiecewiseDeriv_eq_on_impulse hpart αImp u hi ⟨hτ.1, hτ.2.trans hy.2⟩).trans
        ((hu_imp i hi).2.1 τ ⟨hτ.1, hτ.2.trans hy.2⟩).symm,
      ← intervalIntegral.integral_of_le hy.1]
    exact integral_derivWithin_Icc_eq_sub (hpart.t_lt_s hi)
      (hu_cont.mono (Icc_subset_Icc (t_mem_Icc_of_mem_Icc hpart hi).1
        (hpart.s_mem_Icc (Finset.mem_Icc.mp hi).2).2)) (hu_imp i hi).1 hy
  have hstep (k : ℕ) (hk : k ≤ N) : ∀ y ∈ Icc 0 (t (k + 1)),
      ∫ τ in (0 : ℝ)..y, classicalPiecewiseDeriv N s t αImp u τ = u y - u 0 := by
    induction k with
    | zero =>
      intro y hy
      simpa only [hpart.s_zero] using hact_sub (Nat.zero_le N) (by rwa [hpart.s_zero])
    | succ m ih =>
      intro y hy
      have hmN : m ≤ N := Nat.le_of_succ_le hk
      have hm1 : m + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hk⟩
      have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hpart.horizon_pos.le
      have ht1 := hpart.t_succ_mem_Icc hmN
      have hs1 := hpart.s_mem_Icc hk
      have hyT : y ∈ Icc 0 T := ⟨hy.1, hy.2.trans (hpart.t_succ_le_horizon hk)⟩
      rcases le_or_gt y (t (m + 1)) with hyt | hty
      · exact ih hmN y ⟨hy.1, hyt⟩
      · have h0_t1 := ih hmN (t (m + 1)) ⟨(hpart.t_succ_pos hmN).le, le_rfl⟩
        rcases le_or_gt y (s (m + 1)) with hys | hsy
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hmono h0 ht1) (hmono ht1 hyT),
            h0_t1, himp_sub hm1 ⟨hty.le, hys⟩]; ring
        · rw [← intervalIntegral.integral_add_adjacent_intervals (hmono h0 hs1) (hmono hs1 hyT),
            ← intervalIntegral.integral_add_adjacent_intervals (hmono h0 ht1) (hmono ht1 hs1),
            h0_t1, himp_sub hm1 ⟨(hpart.t_lt_s hm1).le, le_rfl⟩, hact_sub hk ⟨hsy.le, hy.2⟩]; ring
  have hmain := hstep N le_rfl x ⟨hx.1, hpart.t_succ_eq_horizon.symm ▸ hx.2⟩
  rwa [hu0, sub_zero] at hmain

private noncomputable def classicalToD1p0 {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) :
    TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2 :=
  ⟨(memLp_classicalPiecewiseDeriv hpart hu).toLp (classicalPiecewiseDeriv N s t αImp u), by
    change (memLp_classicalPiecewiseDeriv hpart hu).toLp _ ∈
      TauCeti.d1p0Submodule volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) hpart.horizon_pos,
      intervalIntegral.integral_of_le hpart.horizon_pos.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (memLp_classicalPiecewiseDeriv hpart hu).coeFn_toLp,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpart.horizon_pos.le,
      integral_classicalPiecewiseDeriv_eq hpart hu (right_mem_Icc.mpr hpart.horizon_pos.le)]
    exact ((isClassicalImpulsiveSolution_iff _ _ _ _ _ _ _ _).mp hu).2.2.1⟩

/-- Canonical embedding of a classical impulsive solution `u` on `[0, T]` into the homogeneous
Dirichlet Sobolev space `TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def classicalToW1p0 {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) :
    TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2 :=
  (TauCeti.W1p0.intervalGradientCLE (by norm_num) hpart.horizon_pos).symm
    (classicalToD1p0 hpart hu)

/-- The continuous representative of `classicalToW1p0 hpart hu` on `[0, T]` recovers `u`
pointwise everywhere on `[0, T]`. -/
@[simp↓, grind =]
theorem intervalRepresentativeL_classicalToW1p0 {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) (x : Set.Icc 0 T) :
    TauCeti.W1p.intervalRepresentativeL hpart.horizon_pos
        (classicalToW1p0 hpart hu :
          TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) x = u x.1 := by
  rw [classicalToW1p0, intervalRepresentativeL_intervalGradientCLE_symm,
    TauCeti.D1p0.intervalRepresentativeL_apply, intervalIntegral.integral_of_le x.2.1,
    integral_Ioc_eq_integral_Ioo]
  dsimp only [classicalToD1p0]
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.2.2)
      (memLp_classicalPiecewiseDeriv hpart hu).coeFn_toLp),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le x.2.1]
  exact integral_classicalPiecewiseDeriv_eq hpart hu x.2

private lemma integral_derivWithin_mul_primitive_eq_sub {a b : ℝ} (hab : a < b)
    {φ V w : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc a b)) (hw : IntervalIntegrable w volume a b)
    (hV : ∀ τ ∈ Icc a b, V τ = V a + ∫ r in a..τ, w r) :
    ∫ τ in a..b, derivWithin φ (Icc a b) τ * V τ =
      φ b * V b - φ a * V a - ∫ τ in a..b, φ τ * w τ := by
  have hg : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨G, hG_cont, hGg⟩ := hg.exists_continuous_eqOn_Icc
  let Φ : ℝ → ℝ := fun τ ↦ φ a + ∫ r in a..τ, G r
  have hΦ_der (τ : ℝ) : HasDerivAt Φ (G τ) τ := by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable a τ)
        hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt).const_add
        (φ a)
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    contDiff_one_iff_deriv.mpr ⟨fun τ ↦ (hΦ_der τ).differentiableAt,
      (funext fun τ ↦ (hΦ_der τ).deriv) ▸ hG_cont⟩
  have hΦ_eq {τ : ℝ} (hτ : τ ∈ Icc a b) : Φ τ = φ τ := by
    dsimp only [Φ]
    rw [intervalIntegral.integral_congr (hGg.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hτ)),
      integral_derivWithin_Icc_eq_sub hab hφ.continuousOn hφ hτ, add_sub_cancel]
  have hcongr_lhs : ∫ τ in a..b, derivWithin φ (Icc a b) τ * V τ =
      ∫ τ in a..b, (deriv Φ τ * V a + deriv Φ τ * ∫ r in a..τ, w r) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hab.le] at hτ
    rw [(hΦ_der τ).deriv, hGg hτ, hV τ hτ, mul_add]
  have hcongr_rhs : ∫ τ in a..b, Φ τ * w τ = ∫ τ in a..b, φ τ * w τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ hΦ_eq (uIcc_of_le hab.le ▸ hτ) ▸ rfl
  have hii1 : IntervalIntegrable (fun τ ↦ deriv Φ τ * V a) volume a b :=
    ((hΦ_c1.continuous_deriv le_rfl).mul continuous_const).intervalIntegrable a b
  have hii2 : IntervalIntegrable (fun τ ↦ deriv Φ τ * ∫ r in a..τ, w r) volume a b :=
    ((hΦ_c1.continuous_deriv le_rfl).continuousOn.mul
      (intervalIntegral.continuousOn_primitive_interval' hw left_mem_uIcc)).intervalIntegrable
  have hparts : ∫ τ in a..b, deriv Φ τ * ∫ r in a..τ, w r =
      Φ b * (∫ r in a..b, w r) - ∫ τ in a..b, Φ τ * w τ := by
    simpa only [smul_eq_mul] using
      TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab.le hΦ_c1 hw
  have hftc_Φ : ∫ τ in a..b, deriv Φ τ = Φ b - Φ a :=
    intervalIntegral.integral_deriv_eq_sub (fun τ _ ↦ (hΦ_der τ).differentiableAt)
      ((hΦ_c1.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [hcongr_lhs, intervalIntegral.integral_add hii1 hii2, intervalIntegral.integral_mul_const,
    hftc_Φ, hparts, hΦ_eq (left_mem_Icc.mpr hab.le), hΦ_eq (right_mem_Icc.mpr hab.le),
    hcongr_rhs, hV b (right_mem_Icc.mpr hab.le)]
  ring

/-- Every classical solution of the perturbed non-instantaneous impulsive Dirichlet problem
embeds via `classicalToW1p0` as a weak solution in `W1p0`. -/
theorem isWeakSolution_classicalToW1p0 {N : ℕ} {T : ℝ} {s t αImp : ℕ → ℝ}
    {F : ℕ → ℝ → ℝ → ℝ}
    {p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))} {u : ℝ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (hu : IsClassicalImpulsiveSolution N T s t αImp F p u) :
    IsWeakSolution N hpart.horizon_pos s t αImp F p (classicalToW1p0 hpart hu) := by
  have hT := hpart.horizon_pos
  obtain ⟨_, _, _, hu_der0, hu_act, hu_imp⟩ :=
    (isClassicalImpulsiveSolution_iff _ _ _ _ _ _ _ _).mp hu
  rw [isWeakSolution_iff]
  intro v
  let uRep := TauCeti.W1p.intervalRepresentativeL hT
    (classicalToW1p0 hpart hu : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
  let vRep := TauCeti.W1p.intervalRepresentativeL hT
    (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
  let vGrad : ℝ → ℝ := TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2)
  let rhsIntegrand (i : ℕ) (τ : ℝ) : ℝ :=
    (deriv (F i τ) (uRep (projIcc 0 T hT.le τ) - uRep (projIcc 0 T hT.le (t (i + 1)))) +
      (p : ℝ → ℝ) τ) * (vRep (projIcc 0 T hT.le τ) - vRep (projIcc 0 T hT.le (t (i + 1))))
  have hv0 : vRep ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 := by
    dsimp only [vRep]
    rw [← intervalRepresentativeL_intervalGradientCLE hT v]
    exact TauCeti.D1p0.intervalRepresentativeL_left hT _
  have hvT : vRep ⟨T, right_mem_Icc.mpr hT.le⟩ = 0 := by
    dsimp only [vRep]
    rw [← intervalRepresentativeL_intervalGradientCLE hT v]
    exact TauCeti.D1p0.intervalRepresentativeL_right hT _
  have hgrad_congr :
      ∫ τ in (0 : ℝ)..T,
          TauCeti.W1p.gradient
              (classicalToW1p0 hpart hu : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
            vGrad τ =
        ∫ τ in (0 : ℝ)..T, classicalPiecewiseDeriv N s t αImp u τ * vGrad τ := by
    rw [classicalToW1p0, TauCeti.W1p0.gradient_intervalGradientCLE_symm,
      intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((memLp_classicalPiecewiseDeriv hpart hu).coeFn_toLp.mono
      fun τ hτ ↦ by dsimp only [classicalToD1p0]; rw [hτ])
  have hwv_ii : IntervalIntegrable
      (fun τ ↦ classicalPiecewiseDeriv N s t αImp u τ * vGrad τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
    exact (memLp_classicalPiecewiseDeriv hpart hu).integrable_mul (Lp.memLp _)
  have hvGrad_ii {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
      IntervalIntegrable vGrad volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      ((Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2))).integrable
        one_le_two)).mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ha hb)
  have himp_eq :
      (∑ i ∈ Finset.Icc 1 N, ∫ τ in t i..s i, classicalPiecewiseDeriv N s t αImp u τ * vGrad τ) =
        ∑ i ∈ Finset.Icc 1 N,
          αImp i * (vRep (projIcc 0 T hT.le (s i)) - vRep (projIcc 0 T hT.le (t i))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt := hpart.t_lt_s hi
    have hti := t_mem_Icc_of_mem_Icc hpart hi
    have hsi := hpart.s_mem_Icc (Finset.mem_Icc.mp hi).2
    have hcongr : ∫ τ in t i..s i, classicalPiecewiseDeriv N s t αImp u τ * vGrad τ =
        ∫ τ in t i..s i, αImp i * vGrad τ := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
        rw [classicalPiecewiseDeriv_eq_on_impulse hpart αImp u hi hτ]
    rw [hcongr, intervalIntegral.integral_const_mul, projIcc_of_mem hT.le hsi,
      projIcc_of_mem hT.le hti,
      TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hT _ ⟨t i, hti⟩ ⟨s i, hsi⟩]
  have hact_eq (i : ℕ) (hi : i ≤ N) :
      ∫ τ in s i..t (i + 1), classicalPiecewiseDeriv N s t αImp u τ * vGrad τ =
        αImp i * (vRep (projIcc 0 T hT.le (t (i + 1))) - vRep (projIcc 0 T hT.le (s i))) +
          ∫ τ in Ioc (s i) (t (i + 1)), rhsIntegrand i τ := by
    have hab := hpart.s_lt_t_succ hi
    have hsi := hpart.s_mem_Icc hi
    have hti1 := hpart.t_succ_mem_Icc hi
    let φ := derivWithin u (Icc (s i) (t (i + 1)))
    have hφ_c1 : ContDiffOn ℝ 1 φ (Icc (s i) (t (i + 1))) :=
      (hu_act i hi).1.derivWithin (uniqueDiffOn_Icc hab) (m := 1) le_rfl
    have hφ_si : φ (s i) = αImp i := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simpa only [φ, hpart.s_zero] using hu_der0
      · have himem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hipos, hi⟩
        exact ((hu_imp i himem).2.2).trans ((hu_imp i himem).2.1 (s i) ⟨hpart.t_lt_s himem, le_rfl⟩)
    let V : ℝ → ℝ := fun τ ↦ vRep (projIcc 0 T hT.le τ) - vRep (projIcc 0 T hT.le (t (i + 1)))
    have hV_ftc : ∀ τ ∈ Icc (s i) (t (i + 1)), V τ = V (s i) + ∫ r in s i..τ, vGrad r := by
      intro τ hτ
      have hτ0T : τ ∈ Icc 0 T := ⟨hsi.1.trans hτ.1, hτ.2.trans hti1.2⟩
      dsimp only [V, vRep, vGrad]
      rw [projIcc_of_mem hT.le hτ0T, projIcc_of_mem hT.le hsi,
        TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hT _ ⟨s i, hsi⟩ ⟨τ, hτ0T⟩]
      ring
    have hparts := integral_derivWithin_mul_primitive_eq_sub hab hφ_c1 (hvGrad_ii hsi hti1) hV_ftc
    have hcongr_w : ∫ τ in s i..t (i + 1), classicalPiecewiseDeriv N s t αImp u τ * vGrad τ =
        ∫ τ in s i..t (i + 1), φ τ * vGrad τ := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
        rw [classicalPiecewiseDeriv_eq_on_active hpart αImp u hi hτ]
    have hcongr_ode :
        ∫ τ in s i..t (i + 1), derivWithin φ (Icc (s i) (t (i + 1))) τ * V τ =
          -∫ τ in Ioc (s i) (t (i + 1)), rhsIntegrand i τ := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [(hu_act i hi).2, ae_restrict_mem measurableSet_Ioc] with τ hode hτ
      have hτ0T : τ ∈ Icc 0 T := hpart.Ioc_subset_Icc hi hτ
      dsimp only [rhsIntegrand, uRep, V, φ]
      rw [projIcc_of_mem hT.le hτ0T, projIcc_of_mem hT.le hti1,
        intervalRepresentativeL_classicalToW1p0 hpart hu ⟨τ, hτ0T⟩,
        intervalRepresentativeL_classicalToW1p0 hpart hu ⟨t (i + 1), hti1⟩, ← hode]
      ring
    rw [hcongr_w]
    rw [show V (t (i + 1)) = 0 from sub_self _, mul_zero, zero_sub, hφ_si, hcongr_ode] at hparts
    dsimp only [V] at hparts
    linarith
  have hsum_act :
      (∑ i ∈ Finset.range (N + 1),
          ∫ τ in s i..t (i + 1), classicalPiecewiseDeriv N s t αImp u τ * vGrad τ) =
        (∑ i ∈ Finset.range (N + 1),
            αImp i * (vRep (projIcc 0 T hT.le (t (i + 1))) - vRep (projIcc 0 T hT.le (s i)))) +
          ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), rhsIntegrand i τ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hact_eq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hbnd_telescope :
      (∑ i ∈ Finset.range (N + 1),
          αImp i * (vRep (projIcc 0 T hT.le (t (i + 1))) - vRep (projIcc 0 T hT.le (s i)))) +
        (∑ i ∈ Finset.Icc 1 N,
          αImp i * (vRep (projIcc 0 T hT.le (s i)) - vRep (projIcc 0 T hT.le (t i)))) =
      ∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) * vRep (projIcc 0 T hT.le (t i)) := by
    have ht_sum : (∑ i ∈ Finset.range (N + 1), αImp i * vRep (projIcc 0 T hT.le (t (i + 1)))) =
        ∑ i ∈ Finset.Icc 1 N, αImp (i - 1) * vRep (projIcc 0 T hT.le (t i)) := by
      rw [Finset.sum_range_succ, hpart.t_succ_eq_horizon,
        projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le), hvT, mul_zero, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 j, Finset.mem_range.mp hj⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun i hi ↦ by
          rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ by rw [Nat.add_sub_cancel])
    have hs_sum : (∑ i ∈ Finset.range (N + 1), αImp i * vRep (projIcc 0 T hT.le (s i))) =
        ∑ i ∈ Finset.Icc 1 N, αImp i * vRep (projIcc 0 T hT.le (s i)) := by
      have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange_eq, Finset.sum_insert (by simp), hpart.s_zero,
        projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le), hv0, mul_zero, zero_add]
    have hrhs_split : (∑ i ∈ Finset.Icc 1 N,
        (αImp (i - 1) - αImp i) * vRep (projIcc 0 T hT.le (t i))) =
      (∑ i ∈ Finset.Icc 1 N, αImp (i - 1) * vRep (projIcc 0 T hT.le (t i))) -
        ∑ i ∈ Finset.Icc 1 N, αImp i * vRep (projIcc 0 T hT.le (t i)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [ht_sum, hs_sum, hrhs_split]
    ring
  change -(∫ τ in (0 : ℝ)..T, _ * vGrad τ) +
      (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) * vRep (projIcc 0 T hT.le (t i))) =
    -∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), rhsIntegrand i τ
  rw [hgrad_congr, intervalIntegral_eq_sum_active_add_impulse hpart hwv_ii, hsum_act, himp_eq]
  linarith [hbnd_telescope]

/-- Concrete non-degenerate classical solution witness on $[0, 1]$ with $N = 1$, $F = 0$, and a
genuine impulse derivative jump $\alpha_0 = 1 \ne -2 = \alpha_1$. -/
theorem exists_isClassicalImpulsiveSolution_witness :
    ∃ (s t αImp : ℕ → ℝ)
      (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 1))) (u : ℝ → ℝ),
      IsImpulsivePartition 1 1 s t ∧ αImp 0 = 1 ∧ αImp 1 = -2 ∧
        IsClassicalImpulsiveSolution 1 1 s t αImp (fun _ _ _ ↦ 0) p u := by
  let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
  let t : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 / 4 else 1
  let αImp : ℕ → ℝ := fun i ↦ if i = 0 then 1 else -2
  let p₀ : ℝ → ℝ := (Ioc (1 / 2) 1).indicator (fun _ ↦ (-10 : ℝ))
  have hp₀ : MemLp p₀ 2 (volume.restrict (Ioo 0 1)) :=
    memLp_indicator_of_continuousOn_Icc continuousOn_const
  let p := hp₀.toLp p₀
  let u : ℝ → ℝ := fun τ ↦
    if τ ≤ 1 / 4 then τ else if τ ≤ 1 / 2 then 3 / 4 - 2 * τ else 5 * τ ^ 2 - 7 * τ + 2
  refine ⟨s, t, αImp, p, u, ?_, by simp [αImp], by simp [αImp], ?_⟩
  · refine ⟨by simp [s], by simp [t], fun i hi ↦ by interval_cases i <;> norm_num [s, t],
      fun i hi ↦ ?_⟩
    obtain rfl : i = 1 := by rw [Finset.mem_Icc] at hi; omega
    norm_num [s, t]
  · have htail_cont : Continuous (fun τ : ℝ ↦
        if τ ≤ 1 / 2 then 3 / 4 - 2 * τ else 5 * τ ^ 2 - 7 * τ + 2) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun τ hτ ↦ by subst hτ; norm_num
    have hu_cont : Continuous u :=
      Continuous.if_le continuous_id htail_cont continuous_id continuous_const
        fun τ hτ ↦ by subst hτ; norm_num
    have hu_seg0 : EqOn u id (Icc 0 (1 / 4)) := fun τ hτ ↦ by
      dsimp only [u, id]; split_ifs <;> linarith [hτ.2]
    have hu_seg1 : EqOn u (fun τ ↦ 3 / 4 - 2 * τ) (Icc (1 / 4) (1 / 2)) := fun τ hτ ↦ by
      dsimp only [u]; split_ifs <;> linarith [hτ.1, hτ.2]
    have hu_seg2 : EqOn u (fun τ ↦ 5 * τ ^ 2 - 7 * τ + 2) (Icc (1 / 2) 1) := fun τ hτ ↦ by
      dsimp only [u]
      split_ifs with h1 h2
      · linarith [hτ.1]
      · obtain rfl : τ = 1 / 2 := le_antisymm h2 hτ.1; norm_num
      · rfl
    have hder_seg0 : EqOn (derivWithin u (Icc 0 (1 / 4))) (fun _ ↦ 1) (Icc 0 (1 / 4)) :=
      fun τ hτ ↦ (derivWithin_congr hu_seg0 (hu_seg0 hτ)).trans
        ((hasDerivAt_id τ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) τ hτ))
    have hder_seg1 :
        EqOn (derivWithin u (Icc (1 / 4) (1 / 2))) (fun _ ↦ -2) (Icc (1 / 4) (1 / 2)) :=
      fun τ hτ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ 3 / 4 - 2 * r) (-2) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (2 : ℝ)).const_sub (3 / 4 : ℝ)
        exact (derivWithin_congr hu_seg1 (hu_seg1 hτ)).trans
          (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) τ hτ))
    have hder_seg2 :
        EqOn (derivWithin u (Icc (1 / 2) 1)) (fun r ↦ 10 * r - 7) (Icc (1 / 2) 1) :=
      fun τ hτ ↦ by
        have hd : HasDerivAt (fun r : ℝ ↦ 5 * r ^ 2 - 7 * r + 2) (10 * τ - 7) τ := by
          have h1 : HasDerivAt (fun r : ℝ ↦ 5 * r ^ 2) (5 * (2 * τ ^ 1)) τ := by
            simpa using (hasDerivAt_pow 2 τ).const_mul (5 : ℝ)
          exact ((h1.sub ((hasDerivAt_id τ).const_mul 7)).add_const 2).congr_deriv (by ring)
        exact (derivWithin_congr hu_seg2 (hu_seg2 hτ)).trans
          (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) τ hτ))
    rw [isClassicalImpulsiveSolution_iff]
    refine ⟨hu_cont.continuousOn, by norm_num [u], by norm_num [u], ?_, ?_, ?_⟩
    · rw [show Icc (s 0) (t 1) = Icc 0 (1 / 4) by simp [s, t], hder_seg0 ⟨le_rfl, by norm_num⟩]
      simp [αImp]
    · intro i hi
      interval_cases i
      · have hIcc0 : Icc (s 0) (t 1) = Icc 0 (1 / 4) := by simp [s, t]
        have hIoc0 : Ioc (s 0) (t 1) = Ioc 0 (1 / 4) := by simp [s, t]
        rw [hIcc0, hIoc0]
        refine ⟨contDiff_id.contDiffOn.congr hu_seg0, ?_⟩
        have hp_sub : (p : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 (1 / 4))] p₀ := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1)) hp₀.coeFn_toLp
        filter_upwards [hp_sub, ae_restrict_mem measurableSet_Ioc] with τ hpτ hτ
        have hd2 : derivWithin (derivWithin u (Icc 0 (1 / 4))) (Icc 0 (1 / 4)) τ = 0 :=
          (derivWithin_congr hder_seg0 (hder_seg0 (Ioc_subset_Icc_self hτ))).trans
            ((hasDerivAt_const τ (1 : ℝ)).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc (by norm_num) τ (Ioc_subset_Icc_self hτ)))
        rw [hd2, deriv_const, hpτ]
        dsimp only [p₀]
        rw [indicator_of_notMem (show τ ∉ Ioc (1 / 2) 1 from fun h ↦ by linarith [hτ.2, h.1])]
        norm_num
      · have hIcc2 : Icc (s 1) (t 2) = Icc (1 / 2) 1 := by simp [s, t]
        have hIoc2 : Ioc (s 1) (t 2) = Ioc (1 / 2) 1 := by simp [s, t]
        rw [hIcc2, hIoc2]
        have hc2 : ContDiff ℝ 2 (fun r : ℝ ↦ 5 * r ^ 2 - 7 * r + 2) := by fun_prop
        refine ⟨hc2.contDiffOn.congr hu_seg2, ?_⟩
        have hp_sub : (p : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (1 / 2) 1)] p₀ := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          exact ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hp₀.coeFn_toLp
        filter_upwards [hp_sub, ae_restrict_mem measurableSet_Ioc] with τ hpτ hτ
        have hlin : HasDerivAt (fun r : ℝ ↦ 10 * r - 7) 10 τ := by
          simpa using ((hasDerivAt_id τ).const_mul (10 : ℝ)).sub_const (7 : ℝ)
        have hd2 : derivWithin (derivWithin u (Icc (1 / 2) 1)) (Icc (1 / 2) 1) τ = 10 :=
          (derivWithin_congr hder_seg2 (hder_seg2 (Ioc_subset_Icc_self hτ))).trans
            (hlin.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc (by norm_num) τ (Ioc_subset_Icc_self hτ)))
        rw [hd2, deriv_const, hpτ]
        dsimp only [p₀]
        rw [indicator_of_mem hτ]
        norm_num
    · intro i hi
      obtain rfl : i = 1 := by rw [Finset.mem_Icc] at hi; omega
      have hc1 : ContDiff ℝ 1 (fun r : ℝ ↦ 3 / 4 - 2 * r) := by fun_prop
      have hIcc1 : Icc (t 1) (s 1) = Icc (1 / 4) (1 / 2) := by simp [s, t]
      have hIoc1 : Ioc (t 1) (s 1) = Ioc (1 / 4) (1 / 2) := by simp [s, t]
      have hIcc2 : Icc (s 1) (t 2) = Icc (1 / 2) 1 := by simp [s, t]
      rw [hIcc1, hIoc1, hIcc2]
      refine ⟨hc1.contDiffOn.congr hu_seg1,
        fun τ hτ ↦ by rw [hder_seg1 (Ioc_subset_Icc_self hτ)]; simp [αImp], ?_⟩
      have hs1_eq : s 1 = 1 / 2 := by simp [s]
      rw [hs1_eq, hder_seg2 ⟨le_rfl, by norm_num⟩, hder_seg1 ⟨by norm_num, le_rfl⟩]
      norm_num

end ClassicalToWeak

/-! ### 3. Subinterval difference CLM, subinterval potential, and energy functional -/

/-- Bounded linear operator sending $u \in D^{1,2}_0(0, T)$ to the continuous difference
$x \mapsto \tilde{u}(x) - \tilde{u}(t_{i+1})$ in `C(Set.Icc (s i) (t (i + 1)), ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def subintervalDiffCLM {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (i : ℕ) (hi : i ≤ N) :
    TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2 →L[ℝ]
      C(Set.Icc (s i) (t (i + 1)), ℝ) :=
  ((ContinuousMap.compCLM ℝ ℝ
        (⟨fun x : Set.Icc (s i) (t (i + 1)) ↦
            ⟨x.1, (hpart.s_nonneg hi).trans x.2.1, x.2.2.trans (hpart.t_succ_le_horizon hi)⟩,
          continuous_subtype_val.subtype_mk _⟩ : C(Set.Icc (s i) (t (i + 1)), Set.Icc 0 T))) -
      (ContinuousLinearMap.const ℝ (Set.Icc (s i) (t (i + 1)))).comp
        (ContinuousMap.evalCLM ℝ (⟨t (i + 1), hpart.t_succ_mem_Icc hi⟩ : Set.Icc 0 T))).comp
    (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos)

/-- Unfolding formula for `subintervalDiffCLM`. -/
theorem subintervalDiffCLM_def {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (i : ℕ) (hi : i ≤ N) :
    subintervalDiffCLM hpart i hi =
      ((ContinuousMap.compCLM ℝ ℝ
            (⟨fun x : Set.Icc (s i) (t (i + 1)) ↦
                ⟨x.1, (hpart.s_nonneg hi).trans x.2.1, x.2.2.trans (hpart.t_succ_le_horizon hi)⟩,
              continuous_subtype_val.subtype_mk _⟩ : C(Set.Icc (s i) (t (i + 1)), Set.Icc 0 T))) -
          (ContinuousLinearMap.const ℝ (Set.Icc (s i) (t (i + 1)))).comp
            (ContinuousMap.evalCLM ℝ (⟨t (i + 1), hpart.t_succ_mem_Icc hi⟩ : Set.Icc 0 T))).comp
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos) := by rfl

@[simp↓, grind =]
theorem subintervalDiffCLM_apply {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (i : ℕ) (hi : i ≤ N)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2)
    (x : Set.Icc (s i) (t (i + 1))) :
    subintervalDiffCLM hpart i hi u x =
      TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
          (Set.projIcc 0 T hpart.horizon_pos.le x.1) -
        TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
          (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1))) := by
  have hx0T : x.1 ∈ Icc 0 T :=
    ⟨(hpart.s_nonneg hi).trans x.2.1, x.2.2.trans (hpart.t_succ_le_horizon hi)⟩
  rw [projIcc_of_mem hpart.horizon_pos.le hx0T,
    projIcc_of_mem hpart.horizon_pos.le (hpart.t_succ_mem_Icc hi), subintervalDiffCLM_def]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousMap.compCLM_apply,
    ContinuousMap.evalCLM_apply, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rfl

/-- Subinterval nonlinear potential
$\varphi_i(u) = \int_{s_i}^{t_{i+1}} F_i(\tau, \tilde{u}(\tau) - \tilde{u}(t_{i+1}))\,d\tau$ on
`TauCeti.D1p0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def subintervalPotential {T : ℝ} (hT : 0 < T) (s t : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) (i : ℕ)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) : ℝ :=
  ∫ τ in Set.Ioc (s i) (t (i + 1)),
    F i τ (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ) -
      TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t (i + 1))))

/-- Definitional unfolding of `subintervalPotential`. -/
theorem subintervalPotential_def {T : ℝ} (hT : 0 < T) (s t : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ) (i : ℕ)
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    subintervalPotential hT s t F i u =
      ∫ τ in Set.Ioc (s i) (t (i + 1)),
        F i τ (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t (i + 1)))) := rfl

/-- Variational energy functional $I : D^{1,2}_0(0, T) \to \mathbb{R}$ associated with the
perturbed second-order non-instantaneous impulsive Dirichlet problem on $(0, T)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def energyFunctional (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) : ℝ :=
  (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T, ((u : ℝ → ℝ) τ) ^ 2) -
    (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
      TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t i))) -
    (∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
      (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ) -
        TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t (i + 1))))) -
    ∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i u

/-- Definitional unfolding of `energyFunctional`. -/
theorem energyFunctional_def (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    energyFunctional N hT s t αImp F p u =
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..T, ((u : ℝ → ℝ) τ) ^ 2) -
        (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t i))) -
        (∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t (i + 1))))) -
        ∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i u := rfl

/-- Representation of `energyFunctional` in terms of the squared Hilbert norm `‖u‖ ^ 2` on
`TauCeti.D1p0`. -/
theorem energyFunctional_eq_half_norm_sq (N : ℕ) {T : ℝ} (hT : 0 < T) (s t αImp : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    energyFunctional N hT s t αImp F p u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 -
        (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t i))) -
        (∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
          (TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hT u (Set.projIcc 0 T hT.le (t (i + 1))))) -
        ∑ i ∈ Finset.range (N + 1), subintervalPotential hT s t F i u := by
  rw [energyFunctional_def, ← TauCeti.D1p0.norm_sq_eq_intervalIntegral hT.le u]

/-- Under an impulsive partition and `AssumptionH1` (which imposes $F_i(\tau, 0) = 0$ almost
everywhere on $(s_i, t_{i+1}]$), the variational energy functional vanishes at the origin. -/
theorem energyFunctional_zero {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    energyFunctional N hpart.horizon_pos s t αImp F p 0 = 0 := by
  rw [energyFunctional_eq_half_norm_sq]
  obtain ⟨_, _, _, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  have hpot :
      (∑ i ∈ Finset.range (N + 1), subintervalPotential hpart.horizon_pos s t F i 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [subintervalPotential_def, map_zero]
    simp only [ContinuousMap.zero_apply, sub_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hH1_i i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2] with τ hτ
    exact hτ.2.1
  rw [hpot]; simp

/-! ### 4. $C^1$ regularity, Fréchet derivative, and critical-point equivalence -/

section VariationalCalculus

private lemma subintervalPotential_eq_comp_subintervalDiffCLM {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (F : ℕ → ℝ → ℝ → ℝ) {i : ℕ} (hi : i ≤ N) :
    subintervalPotential hpart.horizon_pos s t F i =
      (fun y : C(Icc (s i) (t (i + 1)), ℝ) ↦ ∫ τ in Ioc (s i) (t (i + 1)),
        F i τ (y (projIcc (s i) (t (i + 1)) (hpart.s_lt_t_succ hi).le τ))) ∘
      subintervalDiffCLM hpart i hi := by
  ext u
  rw [subintervalPotential_def, Function.comp_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  rw [subintervalDiffCLM_apply, projIcc_of_mem (hpart.s_lt_t_succ hi).le (Ioc_subset_Icc_self hτ)]

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `subintervalPotential` on
`TauCeti.D1p0` under Carathéodory-$C^1$ regularity and `AssumptionH1`. -/
theorem contDiff_subintervalPotential {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) {i : ℕ} (hi : i ≤ N) :
    ContDiff ℝ 1 (subintervalPotential hpart.horizon_pos s t F i) := by
  obtain ⟨α, b, hα_cont, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  obtain ⟨hb_int, hb_ae⟩ := hH1_i i hi
  have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
  rw [subintervalPotential_eq_comp_subintervalDiffCLM hpart F hi]
  exact (contDiff_integral_caratheodory (hpart.s_lt_t_succ hi) hc1_i.1 hc1_i.2 hα_cont hb_int
    (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).1) (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2)).comp
    (subintervalDiffCLM hpart i hi).contDiff

/-- Explicit integral formula for the Fréchet derivative of `subintervalPotential` on
`TauCeti.D1p0`. -/
theorem fderiv_subintervalPotential_apply {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) {i : ℕ} (hi : i ≤ N)
    (u v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    fderiv ℝ (subintervalPotential hpart.horizon_pos s t F i) u v =
      ∫ τ in Set.Ioc (s i) (t (i + 1)),
        deriv (F i τ)
          (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
              (Set.projIcc 0 T hpart.horizon_pos.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
              (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (Set.projIcc 0 T hpart.horizon_pos.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) := by
  obtain ⟨α, b, hα_cont, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  obtain ⟨hb_int, hb_ae⟩ := hH1_i i hi
  have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
  have hab := hpart.s_lt_t_succ hi
  have hd := (hasFDerivAt_integral_caratheodory hab hc1_i.1 hc1_i.2 hα_cont hb_int
    (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).1) (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2)
    (subintervalDiffCLM hpart i hi u)).comp u (subintervalDiffCLM hpart i hi).hasFDerivAt
  rw [← subintervalPotential_eq_comp_subintervalDiffCLM hpart F hi] at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_integral_caratheodory hab hc1_i.1 hc1_i.2 hα_cont hb_int
      (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).1) (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  rw [subintervalDiffCLM_apply, subintervalDiffCLM_apply,
    projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)]

private lemma integrableOn_lp_Ioc {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {i : ℕ} (hi : i ≤ N) :
    IntegrableOn (p : ℝ → ℝ) (Ioc (s i) (t (i + 1))) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  have hp_Ioc : IntegrableOn (p : ℝ → ℝ) (Ioc 0 T) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact (Lp.memLp p).integrable one_le_two
  exact hp_Ioc.mono_set fun τ hτ ↦
    ⟨(hpart.s_nonneg hi).trans_lt hτ.1, hτ.2.trans (hpart.t_succ_le_horizon hi)⟩

private lemma integrableOn_mul_c0 {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc a b) volume) (w : C(Icc a b, ℝ)) :
    IntegrableOn (fun τ ↦ φ τ * w (projIcc a b hab.le τ)) (Ioc a b) volume := by
  refine (hφ.norm.mul_const ‖w‖).mono'
    (hφ.aestronglyMeasurable.mul (w.continuous.comp continuous_projIcc).aestronglyMeasurable)
    (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Real.norm_eq_abs _ ▸ w.norm_coe_le_norm (projIcc a b hab.le τ)) (abs_nonneg _)

private noncomputable def c0IntegralCLM {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioc a b) volume) : C(Icc a b, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ τ in Ioc a b, φ τ * w (projIcc a b hab.le τ)
      map_add' := fun w₁ w₂ ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrableOn_mul_c0 hab hφ w₁) (integrableOn_mul_c0 hab hφ w₂)
      map_smul' := fun c w ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have heq : (fun τ ↦ φ τ * (c * w (projIcc a b hab.le τ))) =
            fun τ ↦ c * (φ τ * w (projIcc a b hab.le τ)) := by ext τ; ring
        rw [heq, integral_const_mul] }
    (∫ τ in Ioc a b, |φ τ|)
    (fun w ↦ by
      calc ‖∫ τ in Ioc a b, φ τ * w (projIcc a b hab.le τ)‖
          ≤ ∫ τ in Ioc a b, ‖φ τ * w (projIcc a b hab.le τ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ τ in Ioc a b, |φ τ| * ‖w‖ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hφ.norm.mul_const ‖w‖) (Eventually.of_forall fun τ ↦ by
                dsimp only
                rw [Real.norm_eq_abs (φ τ * _), abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (Real.norm_eq_abs _ ▸ w.norm_coe_le_norm _) (abs_nonneg _))
        _ = (∫ τ in Ioc a b, |φ τ|) * ‖w‖ := integral_mul_const _ _)

private noncomputable def impulseLinearCLM (N : ℕ) {T : ℝ} (hT : 0 < T) (t αImp : ℕ → ℝ) :
    TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  ∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) •
    ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le (t i))).comp
      (TauCeti.D1p0.intervalRepresentativeL hT))

private noncomputable def perturbationLinearCLM {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2 →L[ℝ] ℝ :=
  ∑ j : Fin (N + 1),
    (c0IntegralCLM (hpart.s_lt_t_succ (Nat.le_of_lt_succ j.isLt))
      (integrableOn_lp_Ioc hpart p (Nat.le_of_lt_succ j.isLt))).comp
      (subintervalDiffCLM hpart j.1 (Nat.le_of_lt_succ j.isLt))

private lemma perturbationLinearCLM_apply {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    perturbationLinearCLM hpart p v =
      ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) := by
  dsimp only [perturbationLinearCLM]
  rw [sum_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ N := Nat.le_of_lt_succ j.isLt
  change ∫ τ in Ioc (s j.1) (t (j.1 + 1)), (p : ℝ → ℝ) τ *
    subintervalDiffCLM hpart j.1 hj v (projIcc (s j.1) (t (j.1 + 1)) (hpart.s_lt_t_succ hj).le τ) =
      _
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
  rw [subintervalDiffCLM_apply, projIcc_of_mem (hpart.s_lt_t_succ hj).le (Ioc_subset_Icc_self hτ)]

private lemma energyFunctional_eq_decomposed {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) (F : ℕ → ℝ → ℝ → ℝ)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    energyFunctional N hpart.horizon_pos s t αImp F p =
      ((fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) - ⇑(impulseLinearCLM N hpart.horizon_pos t αImp) -
        ⇑(perturbationLinearCLM hpart p)) -
        fun u ↦ ∑ i ∈ Finset.range (N + 1), subintervalPotential hpart.horizon_pos s t F i u := by
  ext u
  simp only [Pi.sub_apply]
  rw [energyFunctional_eq_half_norm_sq, perturbationLinearCLM_apply]
  congr 3
  simp [impulseLinearCLM, smul_eq_mul]

/-- Continuous Fréchet differentiability (`ContDiff ℝ 1`) of `energyFunctional` on
`TauCeti.D1p0` under Carathéodory-$C^1$ regularity and `AssumptionH1`. -/
theorem contDiff_energyFunctional {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T))) :
    ContDiff ℝ 1 (energyFunctional N hpart.horizon_pos s t αImp F p) := by
  rw [energyFunctional_eq_decomposed hpart αImp F p]
  refine (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    (impulseLinearCLM N hpart.horizon_pos t αImp).contDiff).sub
      (perturbationLinearCLM hpart p).contDiff).sub ?_
  exact ContDiff.sum fun i hi ↦
    contDiff_subintervalPotential hpart hC1 hH1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

private lemma integrableOn_deriv_F_mul_diff {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F) {i : ℕ} (hi : i ≤ N)
    (u v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IntegrableOn
      (fun τ ↦ deriv (F i τ)
          (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
              (projIcc 0 T hpart.horizon_pos.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
              (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))))
      (Ioc (s i) (t (i + 1))) volume := by
  obtain ⟨α, b, hα_cont, _, hH1_i⟩ := (assumptionH1_iff _ _ _ _).mp hH1
  obtain ⟨hb_int, hb_ae⟩ := hH1_i i hi
  have hc1_i := ((isCaratheodoryC1_iff _ _ _ _).mp hC1) i hi
  have hab := hpart.s_lt_t_succ hi
  have hint := integrableOn_mul_c0 hab
    (integrableOn_deriv_caratheodory_comp hab hc1_i.1 hc1_i.2 hα_cont hb_int
      (hb_ae.mono fun _ hτ x ↦ (hτ.2.2 x).2) (subintervalDiffCLM hpart i hi u))
    (subintervalDiffCLM hpart i hi v)
  refine hint.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [subintervalDiffCLM_apply, subintervalDiffCLM_apply,
    projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)]

private lemma integrableOn_lp_mul_diff {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    {i : ℕ} (hi : i ≤ N)
    (v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IntegrableOn
      (fun τ ↦ (p : ℝ → ℝ) τ *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))))
      (Ioc (s i) (t (i + 1))) volume := by
  have hab := hpart.s_lt_t_succ hi
  refine (integrableOn_mul_c0 hab (integrableOn_lp_Ioc hpart p hi)
    (subintervalDiffCLM hpart i hi v)).congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [subintervalDiffCLM_apply, projIcc_of_mem hab.le (Ioc_subset_Icc_self hτ)]

/-- Explicit formula for the Fréchet derivative of `energyFunctional` on `TauCeti.D1p0` applied to
a test direction `v`. -/
theorem fderiv_energyFunctional_apply {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) u v =
      (∫ τ in (0 : ℝ)..T, (u : ℝ → ℝ) τ * (v : ℝ → ℝ) τ) -
        (∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (Set.projIcc 0 T hpart.horizon_pos.le (t i))) -
        ∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
                  (Set.projIcc 0 T hpart.horizon_pos.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
                  (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) + (p : ℝ → ℝ) τ) *
          (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
              (Set.projIcc 0 T hpart.horizon_pos.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
              (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) := by
  have hd_quad : HasFDerivAt (fun x : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2 ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ u)) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have hd_pot : HasFDerivAt
      (fun x ↦ ∑ i ∈ Finset.range (N + 1), subintervalPotential hpart.horizon_pos s t F i x)
      (∑ i ∈ Finset.range (N + 1), fderiv ℝ (subintervalPotential hpart.horizon_pos s t F i) u) u :=
    HasFDerivAt.fun_sum fun i hi ↦ ((contDiff_subintervalPotential hpart hC1 hH1
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).differentiable one_ne_zero u).hasFDerivAt
  have hd_all := ((hd_quad.sub (impulseLinearCLM N hpart.horizon_pos t αImp).hasFDerivAt).sub
    (perturbationLinearCLM hpart p).hasFDerivAt).sub hd_pot
  rw [← energyFunctional_eq_decomposed hpart αImp F p] at hd_all
  rw [hd_all.fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, sum_apply]
  have hquad_eq :
      (1 / 2 : ℝ) * (2 * ⟪u, v⟫_ℝ) = ∫ τ in (0 : ℝ)..T, (u : ℝ → ℝ) τ * (v : ℝ → ℝ) τ := by
    rw [← TauCeti.D1p0.inner_eq_intervalIntegral hpart.horizon_pos.le u v]; ring
  have himp_eq : impulseLinearCLM N hpart.horizon_pos t αImp v =
      ∑ i ∈ Finset.Icc 1 N, (αImp (i - 1) - αImp i) *
        TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
          (projIcc 0 T hpart.horizon_pos.le (t i)) := by
    simp [impulseLinearCLM, smul_eq_mul]
  have hcomb : perturbationLinearCLM hpart p v +
      (∑ i ∈ Finset.range (N + 1), fderiv ℝ (subintervalPotential hpart.horizon_pos s t F i) u v) =
      ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
        (deriv (F i τ)
            (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
                (projIcc 0 T hpart.horizon_pos.le τ) -
              TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u
                (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) + (p : ℝ → ℝ) τ) *
        (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le τ) -
          TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
            (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) := by
    rw [perturbationLinearCLM_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [fderiv_subintervalPotential_apply hpart hC1 hH1 hiN u v,
      ← integral_add (integrableOn_lp_mul_diff hpart p hiN v)
        (integrableOn_deriv_F_mul_diff hpart hC1 hH1 hiN u v)]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by ring
  rw [hquad_eq, himp_eq]
  linarith [hcomb]

/-- Difference identity for the Fréchet derivative of `energyFunctional` at `u₁` and `u₂`
evaluated on a direction `v`, canceling both the impulse and perturbation linear terms. -/
theorem fderiv_energyFunctional_sub_apply {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u₁ u₂ v : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    (fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) u₁ -
        fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) u₂) v =
      inner ℝ (u₁ - u₂) v -
        ∑ i ∈ Finset.range (N + 1), ∫ τ in Set.Ioc (s i) (t (i + 1)),
          (deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u₁
                  (Set.projIcc 0 T hpart.horizon_pos.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u₁
                  (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) -
            deriv (F i τ)
              (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u₂
                  (Set.projIcc 0 T hpart.horizon_pos.le τ) -
                TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos u₂
                  (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1))))) *
          (TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
              (Set.projIcc 0 T hpart.horizon_pos.le τ) -
            TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos v
              (Set.projIcc 0 T hpart.horizon_pos.le (t (i + 1)))) := by
  let diffRep (w : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) (i : ℕ) (τ : ℝ) : ℝ :=
    TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos w (projIcc 0 T hpart.horizon_pos.le τ) -
      TauCeti.D1p0.intervalRepresentativeL hpart.horizon_pos w
        (projIcc 0 T hpart.horizon_pos.le (t (i + 1)))
  rw [sub_apply, fderiv_energyFunctional_apply hpart αImp hC1 hH1 p u₁ v,
    fderiv_energyFunctional_apply hpart αImp hC1 hH1 p u₂ v,
    ← TauCeti.D1p0.inner_eq_intervalIntegral hpart.horizon_pos.le u₁ v,
    ← TauCeti.D1p0.inner_eq_intervalIntegral hpart.horizon_pos.le u₂ v, inner_sub_left]
  have hsum_sub :
      (∑ i ∈ Finset.range (N + 1),
          ∫ τ in Ioc (s i) (t (i + 1)), (deriv (F i τ) (diffRep u₁ i τ) + (p : ℝ → ℝ) τ) *
            diffRep v i τ) -
        (∑ i ∈ Finset.range (N + 1),
          ∫ τ in Ioc (s i) (t (i + 1)), (deriv (F i τ) (diffRep u₂ i τ) + (p : ℝ → ℝ) τ) *
            diffRep v i τ) =
      ∑ i ∈ Finset.range (N + 1), ∫ τ in Ioc (s i) (t (i + 1)),
        (deriv (F i τ) (diffRep u₁ i τ) - deriv (F i τ) (diffRep u₂ i τ)) * diffRep v i τ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hint_u (w : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) :
        IntegrableOn (fun τ ↦ (deriv (F i τ) (diffRep w i τ) + (p : ℝ → ℝ) τ) * diffRep v i τ)
          (Ioc (s i) (t (i + 1))) volume :=
      ((integrableOn_deriv_F_mul_diff hpart hC1 hH1 hiN w v).add
        (integrableOn_lp_mul_diff hpart p hiN v)).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply, diffRep]; ring) measurableSet_Ioc
    rw [← integral_sub (hint_u u₁) (hint_u u₂)]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ by ring
  dsimp only [diffRep] at hsum_sub
  linarith [hsum_sub]

/-- Critical-point equivalence: under Carathéodory-$C^1$ regularity and `AssumptionH1`, an element
`u ∈ W1p0` is a weak solution of the perturbed non-instantaneous impulsive problem if and only if
its weak gradient `TauCeti.W1p0.intervalGradientCLE _ hpart.horizon_pos u` is a critical point of
`energyFunctional`. -/
theorem isWeakSolution_iff_fderiv_energyFunctional_eq_zero {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (u : TauCeti.W1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IsWeakSolution N hpart.horizon_pos s t αImp F p u ↔
      fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p)
        (TauCeti.W1p0.intervalGradientCLE (by norm_num) hpart.horizon_pos u) = 0 := by
  have hT := hpart.horizon_pos
  let e := TauCeti.W1p0.intervalGradientCLE (p := 2) (by norm_num) hT
  rw [isWeakSolution_iff, ContinuousLinearMap.ext_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · have hw := h (e.symm w)
    rw [zero_apply, fderiv_energyFunctional_apply hpart αImp hC1 hH1 p (e u) w]
    have hgrad :
        ∫ τ in (0 : ℝ)..T,
            ((e u : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) : ℝ → ℝ) τ * (w : ℝ → ℝ) τ =
          ∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient (e.symm w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ := by
      simp only [e, TauCeti.W1p0.coe_intervalGradientCLE,
        TauCeti.W1p0.gradient_intervalGradientCLE_symm]
    rw [hgrad, intervalRepresentativeL_intervalGradientCLE hT u,
      ← intervalRepresentativeL_intervalGradientCLE_symm hT w]
    linarith [hw]
  · have hv := h (e v)
    rw [zero_apply, fderiv_energyFunctional_apply hpart αImp hC1 hH1 p (e u) (e v)] at hv
    have hgrad :
        ∫ τ in (0 : ℝ)..T,
            ((e u : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) : ℝ → ℝ) τ *
              ((e v : TauCeti.D1p0 volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) : ℝ → ℝ) τ =
          ∫ τ in (0 : ℝ)..T,
            TauCeti.W1p.gradient (u : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ *
              TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 2) τ := by
      simp only [e, TauCeti.W1p0.coe_intervalGradientCLE]
    rw [hgrad, intervalRepresentativeL_intervalGradientCLE hT u,
      intervalRepresentativeL_intervalGradientCLE hT v] at hv
    linarith [hv]

/-- Critical-point equivalence on `D1p0`: `(TauCeti.W1p0.intervalGradientCLE _ _).symm g` is a
weak solution if and only if `g` is a critical point of `energyFunctional`. -/
theorem isWeakSolution_intervalGradientCLE_symm_iff {N : ℕ} {T : ℝ} {s t : ℕ → ℝ}
    (hpart : IsImpulsivePartition N T s t) (αImp : ℕ → ℝ) {F : ℕ → ℝ → ℝ → ℝ}
    (hC1 : IsCaratheodoryC1 N s t F) (hH1 : AssumptionH1 N s t F)
    (p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo 0 T)))
    (g : TauCeti.D1p0 MeasureTheory.volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ 2) :
    IsWeakSolution N hpart.horizon_pos s t αImp F p
        ((TauCeti.W1p0.intervalGradientCLE (by norm_num) hpart.horizon_pos).symm g) ↔
      fderiv ℝ (energyFunctional N hpart.horizon_pos s t αImp F p) g = 0 := by
  rw [isWeakSolution_iff_fderiv_energyFunctional_eq_zero hpart αImp hC1 hH1 p,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **Counterexample to the printed impulse sign in display `(2.7)` (`main.tex`, lines 350–355).**
For $N = 1$, $T = 1$, $s_0 = 0 < t_1 = 1/4 < s_1 = 1/2 < t_2 = 1$, $\alpha_0 = 1$, $\alpha_1 = 0$,
$F = 0$, $p = 0$, $u = 0$, and $v \in D^{1,2}_0(0, 1)$ the fundamental sine mode, all standing
hypotheses hold, the true Fréchet derivative is $I'(0)v = -\sqrt{2}/2$, and the formula printed in
`(2.7)` (with $+\sum_{i=1}^N (\alpha_{i-1} - \alpha_i) v(t_i)$) evaluates to $+\sqrt{2}/2 \ne
I'(0)v$. -/
theorem erratum_eq12_sign_counterexample :
    let s : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    let t : ℕ → ℝ := fun i ↦ if i ≤ 1 then 1 / 4 else 1
    let αImp : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
    let F : ℕ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let p : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := 0
    let v := TauCeti.D1p0.dirichletSineMode (zero_lt_one' ℝ)
    IsImpulsivePartition 1 1 s t ∧
      IsCaratheodoryC1 1 s t F ∧
      AssumptionH1 1 s t F ∧
      fderiv ℝ (energyFunctional 1 (zero_lt_one' ℝ) s t αImp F p) 0 v ≠
        (∫ τ in (0 : ℝ)..1,
            ((0 : TauCeti.D1p0 volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : ℝ → ℝ) τ *
            (v : ℝ → ℝ) τ) +
          (∑ i ∈ Finset.Icc 1 1, (αImp (i - 1) - αImp i) *
            TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) v
              (Set.projIcc 0 1 zero_le_one (t i))) -
          ∑ i ∈ Finset.range 2, ∫ τ in Set.Ioc (s i) (t (i + 1)),
            (deriv (F i τ)
                (TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) 0
                    (Set.projIcc 0 1 zero_le_one τ) -
                  TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) 0
                    (Set.projIcc 0 1 zero_le_one (t (i + 1)))) + (p : ℝ → ℝ) τ) *
            (TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) v
                (Set.projIcc 0 1 zero_le_one τ) -
              TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) v
                (Set.projIcc 0 1 zero_le_one (t (i + 1)))) := by
  intro s t αImp F p v
  have hpart : IsImpulsivePartition 1 1 s t := by
    refine ⟨by simp [s], by simp [t], ?_, ?_⟩
    · intro i hi; interval_cases i <;> norm_num [s, t]
    · intro i hi
      obtain rfl : i = 1 := by rw [Finset.mem_Icc] at hi; omega
      norm_num [s, t]
  have hC1 : IsCaratheodoryC1 1 s t F := fun _ _ ↦
    ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ contDiff_const⟩
  have hH1 : AssumptionH1 1 s t F :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦
      ⟨integrableOn_zero, Eventually.of_forall fun _ ↦ ⟨le_rfl, rfl, fun _ ↦ by simp [F]⟩⟩⟩
  refine ⟨hpart, hC1, hH1, ?_⟩
  rw [fderiv_energyFunctional_apply hpart αImp hC1 hH1 p 0 v]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, Set.projIcc_of_mem,
    show t 1 = 1 / 4 by simp [t], show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num,
    αImp, ↓reduceIte, one_ne_zero, sub_zero, one_mul, F, deriv_const, zero_add]
  have hp_zero : ∀ i ∈ Finset.range 2,
      (∫ τ in Ioc (s i) (t (i + 1)), (p : ℝ → ℝ) τ *
        (TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) v (projIcc 0 1 zero_le_one τ) -
          TauCeti.D1p0.intervalRepresentativeL (zero_lt_one' ℝ) v
            (projIcc 0 1 zero_le_one (t (i + 1))))) = 0 := fun i hi ↦ by
    refine integral_eq_zero_of_ae ?_
    have hiN : i ≤ 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsub : Ioc (s i) (t (i + 1)) ⊆ Ioc 0 1 :=
      Ioc_subset_Ioc (hpart.s_nonneg hiN) (hpart.t_succ_le_horizon hiN)
    have hp0 : (p : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 1))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp0] with τ hτ
    simp [hτ]
  rw [Finset.sum_eq_zero hp_zero]
  dsimp only [v]
  rw [TauCeti.D1p0.intervalRepresentativeL_dirichletSineMode]
  have hsin : Real.sin (Real.pi * (1 / 4 - 0) / (1 - 0)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4 - 0) / (1 - 0) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  rw [hsin]
  intro hEq
  linarith

end VariationalCalculus

end Papers.arxiv_2103_16114
