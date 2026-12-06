module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.ViscosityHJB

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# General Nonlinear Terminal-Value HJB Viscosity Existence (`1 ≤ σ < δ`)

This module formalizes the general nonlinear Hamilton–Jacobi–Bellman (HJB) Hamiltonian, $L^\delta$
admissible trajectories, global Carathéodory existence under one-sided dissipativity, and the
Bellman dynamic programming principle for arbitrary growth exponents $1 \le \sigma < \delta$ under
standard Lean axioms for Theorem 2 (`main.tex:407–417`) of Oster, Sallandt, and Schneider
(`arXiv:2104.06108`). Viscosity regularity, existence, comparison, and uniqueness are formalized in
`GeneralViscosityHJBExistence.lean` and `GeneralViscosityHJBComparison.lean`.

## Main declarations

* `Papers.arxiv_2104_06108.genHJBHamiltonian`,
  `Papers.arxiv_2104_06108.bddAbove_genHJBHamiltonian_range`,
  `Papers.arxiv_2104_06108.exists_near_maximizer_genHJBHamiltonian`,
  `Papers.arxiv_2104_06108.IsGenTerminalHJBViscositySolution`.
* `Papers.arxiv_2104_06108.IsGenAdmissibleControlTrajOn`,
  `Papers.arxiv_2104_06108.IsGenAdmissibleControlTrajOn.one_add_norm_sq_le_of_dissipative`,
  `Papers.arxiv_2104_06108.exists_genAdmissibleControlTrajOn_univ_of_dissipative`.
* `Papers.arxiv_2104_06108.genBolzaStageCost`,
  `Papers.arxiv_2104_06108.genLocalBellmanValue`,
  `Papers.arxiv_2104_06108.genOptimalValueFun`,
  `Papers.arxiv_2104_06108.genOptimalValueFun_eq_genLocalBellmanValue`,
  `Papers.arxiv_2104_06108.isGenAdmissibleControlTrajOn_controlAffine_iff`,
  `Papers.arxiv_2104_06108.genOptimalValueFun_controlAffine_eq_optimalValueFun`.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 407–417 (Theorem 2, citing M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and
    Viscosity Solutions of Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, and M. Bardi and
    F. Da Lio, *On the Bellman equation for some unbounded control problems*, NoDEA 4 (1997),
    491–510): `genHJBHamiltonian`, `IsGenTerminalHJBViscositySolution`, `genOptimalValueFun`,
    `genOptimalValueFun_eq_genLocalBellmanValue`.

## Formalization notes

* See `Papers/arxiv_2104_06108/ViscosityHJBNotes.lean` for the formal refutations of the printed
  forward time-derivative sign (`main.tex:414`) and control-independent growth bound
  (`main.tex:410`). Here the repaired growth bound $\|F(t, x, u)\| \le f_K(1 + \|x\|^\sigma +
  \|u\|^\sigma)$ and coercivity $\ell(t, x, u) \ge \ell_0 \|u\|^\delta$ with $1 \le \sigma < \delta$
  are formalized in full nonlinear generality.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. General Nonlinear HJB Hamiltonian and Viscosity Solution Predicate -/

section GeneralHamiltonian

section BasicHamiltonian

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U]

/-- General nonlinear Hamilton–Jacobi–Bellman Hamiltonian
$H(t, x, p) = \sup_{u \in U} \bigl(-\langle p, F(t, x, u)\rangle_{\mathbb{R}}
- \ell(t, x, u)\bigr)$. -/
noncomputable def genHJBHamiltonian (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (t : ℝ) (x p : E) : ℝ :=
  sSup (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u)

omit [NormedAddCommGroup U] in
/-- Function-level unfolding of `genHJBHamiltonian`. -/
theorem genHJBHamiltonian_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) :
    genHJBHamiltonian F ℓ = fun t x p ↦
      sSup (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u) := by
  rfl

omit [NormedAddCommGroup U] in
@[simp, grind =]
theorem genHJBHamiltonian_apply (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (t : ℝ) (x p : E) :
    genHJBHamiltonian F ℓ t x p =
      sSup (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u) := by
  rfl

/-- Specialization of `genHJBHamiltonian` to control-affine drift and quadratic running cost. -/
theorem genHJBHamiltonian_controlAffine {U' : Type*} [NormedAddCommGroup U']
    [InnerProductSpace ℝ U'] (f : ℝ → E → E) (g : ℝ → E → (U' →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U' →L[ℝ] U')) (t : ℝ) (x p : E) :
    genHJBHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R) t x p =
      hjbHamiltonian f g c R t x p := by
  rw [genHJBHamiltonian_apply, hjbHamiltonian_apply]

/-- Boundedness above of the general HJB Hamiltonian range under the repaired dynamics growth
$\|F(t, x, u)\| \le f_K(1 + \|x\|^\sigma + \|u\|^\sigma)$ and superlinear running-cost
coercivity $\ell_0 \|u\|^\delta \le \ell(t, x, u)$ with $1 \le \sigma < \delta$. -/
theorem bddAbove_genHJBHamiltonian_range {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {t f_K σ δ ℓ₀ : ℝ} {x p : E} (hσ : 1 ≤ σ) (hσδ : σ < δ) (hℓ₀ : 0 < ℓ₀) (hfK : 0 ≤ f_K)
    (hF_growth : ∀ u : U, ‖F t x u‖ ≤ f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ))
    (hℓ_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t x u) :
    BddAbove (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u) := by
  obtain ⟨M_u, _, hM⟩ := exists_norm_bound_superlinear_coercivity (U := U)
    (C₀ := ‖p‖ * f_K * (1 + ‖x‖ ^ σ)) (C₁ := ‖p‖ * f_K) (B := 0) hσ hσδ hℓ₀
  let C_bnd : ℝ := ‖p‖ * f_K * (1 + ‖x‖ ^ σ + M_u ^ σ)
  refine ⟨max C_bnd 0, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hinner : -⟪p, F t x u⟫_ℝ ≤ ‖p‖ * ‖F t x u‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm p (F t x u))
  have hF_bnd : ‖p‖ * ‖F t x u‖ ≤ ‖p‖ * f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ) :=
    (mul_le_mul_of_nonneg_left (hF_growth u) (norm_nonneg p)).trans_eq (by ring)
  have hcoerc := hℓ_coerc u
  by_cases hu : M_u ≤ ‖u‖
  · have hdom := hM u hu
    rw [abs_of_nonneg (by positivity)] at hdom
    linarith [le_max_right C_bnd 0]
  · push Not at hu
    have hrpow : ‖u‖ ^ σ ≤ M_u ^ σ :=
      Real.rpow_le_rpow (norm_nonneg u) hu.le (by linarith)
    have h1 : ‖p‖ * f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ) ≤ C_bnd := by
      dsimp only [C_bnd]; gcongr
    have hℓ_nn : 0 ≤ ℓ t x u :=
      (mul_nonneg hℓ₀.le (Real.rpow_nonneg (norm_nonneg u) δ)).trans hcoerc
    linarith [le_max_left C_bnd 0]

/-- Lower bound on `genHJBHamiltonian` at any control $u \in U$ when the Hamiltonian range is
bounded above. -/
theorem le_genHJBHamiltonian {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {t f_K σ δ ℓ₀ : ℝ} {x p : E} (hσ : 1 ≤ σ) (hσδ : σ < δ) (hℓ₀ : 0 < ℓ₀) (hfK : 0 ≤ f_K)
    (hF_growth : ∀ u : U, ‖F t x u‖ ≤ f_K * (1 + ‖x‖ ^ σ + ‖u‖ ^ σ))
    (hℓ_coerc : ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t x u) (u : U) :
    -⟪p, F t x u⟫_ℝ - ℓ t x u ≤ genHJBHamiltonian F ℓ t x p := by
  rw [genHJBHamiltonian_apply]
  exact le_csSup (bddAbove_genHJBHamiltonian_range hσ hσδ hℓ₀ hfK hF_growth hℓ_coerc) ⟨u, rfl⟩

/-- Upper bound criterion for `genHJBHamiltonian` (valid without coercivity since $0 \in U$). -/
theorem genHJBHamiltonian_le {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {t B : ℝ} {x p : E}
    (hB : ∀ u : U, -⟪p, F t x u⟫_ℝ - ℓ t x u ≤ B) :
    genHJBHamiltonian F ℓ t x p ≤ B := by
  rw [genHJBHamiltonian_apply]
  exact csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨u, rfl⟩; exact hB u)

/-- Existence of an $\varepsilon$-near-maximizer for `genHJBHamiltonian`. -/
theorem exists_near_maximizer_genHJBHamiltonian {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {t ε : ℝ} {x p : E} (hε : 0 < ε) :
    ∃ u : U, genHJBHamiltonian F ℓ t x p - ε < -⟪p, F t x u⟫_ℝ - ℓ t x u := by
  rw [genHJBHamiltonian_apply]
  have hne : (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self (sSup (Set.range fun u : U ↦ -⟪p, F t x u⟫_ℝ - ℓ t x u)) hε)
  exact ⟨u, hu⟩

end BasicHamiltonian

section ViscositySolutionPredicate

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U]

/-- Terminal-value HJB viscosity solution predicate for general nonlinear dynamics $F(t, x, u)$
and running cost $\ell(t, x, u)$ on $[0, T] \times E$ with terminal datum $v(T, x) = c_T(x)$
and backward equation $-\partial_t v + H(t, x, \nabla_x v) = 0$ on $(0, T) \times E$. -/
def IsGenTerminalHJBViscositySolution (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
    (∀ x : E, v T x = c_T x) ∧
    IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v ∧
    IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v

omit [NormedAddCommGroup U] in
/-- Definitional unfolding of `IsGenTerminalHJBViscositySolution`. -/
theorem isGenTerminalHJBViscositySolution_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (c_T : E → ℝ) (T : ℝ) (v : ℝ → E → ℝ) :
    IsGenTerminalHJBViscositySolution F ℓ c_T T v =
      (ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v ∧
        IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v) := by
  rfl

omit [NormedAddCommGroup U] in
/-- Equivalence characterization of `IsGenTerminalHJBViscositySolution`. -/
theorem isGenTerminalHJBViscositySolution_iff {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {c_T : E → ℝ} {T : ℝ} {v : ℝ → E → ℝ} :
    IsGenTerminalHJBViscositySolution F ℓ c_T T v ↔
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
        (∀ x : E, v T x = c_T x) ∧
        IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v ∧
        IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ v := by
  rfl

/-- Control-affine specialization of `IsGenTerminalHJBViscositySolution`. -/
theorem isGenTerminalHJBViscositySolution_controlAffine_iff {U' : Type*}
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
    {f : ℝ → E → E} {g : ℝ → E → (U' →L[ℝ] E)} {c : ℝ → E → ℝ}
    {R : ℝ → (U' →L[ℝ] U')} {c_T : E → ℝ} {T : ℝ} {v : ℝ → E → ℝ} :
    IsGenTerminalHJBViscositySolution (controlAffineRHS f g)
        (quadControlRunningCost c R) c_T T v ↔
      IsTerminalHJBViscositySolution f g c R c_T T v := by
  rw [isGenTerminalHJBViscositySolution_iff, isTerminalHJBViscositySolution_iff]
  have hH : genHJBHamiltonian (controlAffineRHS f g) (quadControlRunningCost c R) =
      hjbHamiltonian f g c R := by
    funext t x p; exact genHJBHamiltonian_controlAffine f g c R t x p
  rw [hH]

end ViscositySolutionPredicate

end GeneralHamiltonian

/-! ### 2. General Nonlinear Trajectories, `L^δ` Estimates, and Bellman DPP -/

section GeneralTrajectories

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- A pair `(u, y)` is a general admissible Carathéodory control trajectory of
$\dot y(t) = F(t, y(t), u(t))$, $y(t_0) = x$ on $[t_0, t_1]$ with $u \in L^\delta(t_0, t_1; U)$
and integrable dynamics and running cost $\ell$. -/
def IsGenAdmissibleControlTrajOn (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (δ t₀ t₁ : ℝ) (x : E) (u : ℝ → U) (y : ℝ → E) : Prop :=
  t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧
    MeasureTheory.MemLp u (ENNReal.ofReal δ) (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
    MeasureTheory.IntegrableOn (fun s ↦ F s (y s) (u s)) (Set.Icc t₀ t₁) MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Set.Icc t₀ t₁) MeasureTheory.volume ∧
    ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, F s (y s) (u s)

/-- Definitional unfolding of `IsGenAdmissibleControlTrajOn`. -/
theorem isGenAdmissibleControlTrajOn_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ)
    (δ t₀ t₁ : ℝ) (x : E) (u : ℝ → U) (y : ℝ → E) :
    IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y =
      (t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧
        MeasureTheory.MemLp u (ENNReal.ofReal δ)
          (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
        MeasureTheory.IntegrableOn (fun s ↦ F s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun s ↦ ℓ s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, F s (y s) (u s)) := by
  rfl

/-- Equivalence characterization of `IsGenAdmissibleControlTrajOn`. -/
theorem isGenAdmissibleControlTrajOn_iff {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
    {δ t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E} :
    IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y ↔
      t₀ ≤ t₁ ∧ ContinuousOn y (Set.Icc t₀ t₁) ∧
        MeasureTheory.MemLp u (ENNReal.ofReal δ)
          (MeasureTheory.volume.restrict (Set.Icc t₀ t₁)) ∧
        MeasureTheory.IntegrableOn (fun s ↦ F s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (fun s ↦ ℓ s (y s) (u s))
          (Set.Icc t₀ t₁) MeasureTheory.volume ∧
        ∀ t ∈ Set.Icc t₀ t₁, y t = x + ∫ s in t₀..t, F s (y s) (u s) :=
  Iff.rfl

section GenAccessors

variable {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ}
  {δ t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}

theorem IsGenAdmissibleControlTrajOn.le (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    t₀ ≤ t₁ := h.1

theorem IsGenAdmissibleControlTrajOn.continuousOn
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    ContinuousOn y (Icc t₀ t₁) := h.2.1

theorem IsGenAdmissibleControlTrajOn.memLp_control
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    MemLp u (ENNReal.ofReal δ) (volume.restrict (Icc t₀ t₁)) := h.2.2.1

theorem IsGenAdmissibleControlTrajOn.integrableOn_rhs
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    IntegrableOn (fun s ↦ F s (y s) (u s)) (Icc t₀ t₁) volume := h.2.2.2.1

theorem IsGenAdmissibleControlTrajOn.integrableOn_cost
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc t₀ t₁) volume := h.2.2.2.2.1

theorem IsGenAdmissibleControlTrajOn.eq_add_integral
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    ∀ t ∈ Icc t₀ t₁, y t = x + ∫ s in t₀..t, F s (y s) (u s) := h.2.2.2.2.2

theorem IsGenAdmissibleControlTrajOn.init_eq
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) : y t₀ = x := by
  simpa using h.eq_add_integral t₀ (left_mem_Icc.mpr h.le)

theorem IsGenAdmissibleControlTrajOn.intervalIntegrable_rhs
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    IntervalIntegrable (fun s ↦ F s (y s) (u s)) volume t₀ t₁ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr h.integrableOn_rhs

theorem IsGenAdmissibleControlTrajOn.intervalIntegrable_cost
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    IntervalIntegrable (fun s ↦ ℓ s (y s) (u s)) volume t₀ t₁ :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mpr h.integrableOn_cost

theorem IsGenAdmissibleControlTrajOn.absolutelyContinuousOnInterval [CompleteSpace E]
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    AbsolutelyContinuousOnInterval y t₀ t₁ :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.le h.integrableOn_rhs).mpr fun t ht ↦ by
      rw [h.init_eq]; exact h.eq_add_integral t ht).1

theorem IsGenAdmissibleControlTrajOn.ae_hasDerivAt [CompleteSpace E]
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt y (F t (y t) (u t)) t :=
  ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.le h.integrableOn_rhs).mpr fun t ht ↦ by
      rw [h.init_eq]; exact h.eq_add_integral t ht).2

theorem IsGenAdmissibleControlTrajOn.restrict_left
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) {tₘ : ℝ}
    (ht₀ : t₀ ≤ tₘ) (ht₁ : tₘ ≤ t₁) :
    IsGenAdmissibleControlTrajOn F ℓ δ t₀ tₘ x u y :=
  ⟨ht₀, h.continuousOn.mono (Icc_subset_Icc_right ht₁),
    h.memLp_control.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht₁) le_rfl),
    h.integrableOn_rhs.mono_set (Icc_subset_Icc_right ht₁),
    h.integrableOn_cost.mono_set (Icc_subset_Icc_right ht₁),
    fun t ht ↦ h.eq_add_integral t ⟨ht.1, ht.2.trans ht₁⟩⟩

theorem IsGenAdmissibleControlTrajOn.restrict_right
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) {tₘ : ℝ}
    (ht₀ : t₀ ≤ tₘ) (ht₁ : tₘ ≤ t₁) :
    IsGenAdmissibleControlTrajOn F ℓ δ tₘ t₁ (y tₘ) u y := by
  refine ⟨ht₁, h.continuousOn.mono (Icc_subset_Icc_left ht₀),
    h.memLp_control.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀) le_rfl),
    h.integrableOn_rhs.mono_set (Icc_subset_Icc_left ht₀),
    h.integrableOn_cost.mono_set (Icc_subset_Icc_left ht₀), fun t ht ↦ ?_⟩
  have h1 := h.eq_add_integral t ⟨ht₀.trans ht.1, ht.2⟩
  have h2 := h.eq_add_integral tₘ ⟨ht₀, ht₁⟩
  have hi1 : IntervalIntegrable (fun s ↦ F s (y s) (u s)) volume t₀ tₘ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀).mpr
      (h.integrableOn_rhs.mono_set (Icc_subset_Icc_right ht₁))
  have hi2 : IntervalIntegrable (fun s ↦ F s (y s) (u s)) volume tₘ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (h.integrableOn_rhs.mono_set (Icc_subset_Icc ht₀ ht.2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [h2, h1, ← hsplit]
  abel

theorem IsGenAdmissibleControlTrajOn.splice
    {tₘ : ℝ} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (h₁ : IsGenAdmissibleControlTrajOn F ℓ δ t₀ tₘ x u₁ y₁)
    (h₂ : IsGenAdmissibleControlTrajOn F ℓ δ tₘ t₁ (y₁ tₘ) u₂ y₂) :
    IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x
      (Set.piecewise (Ico t₀ tₘ) u₁ u₂) (fun t ↦ if t ≤ tₘ then y₁ t else y₂ t) := by
  let u := Set.piecewise (Ico t₀ tₘ) u₁ u₂
  let y : ℝ → E := fun t ↦ if t ≤ tₘ then y₁ t else y₂ t
  have hy_left : EqOn y y₁ (Icc t₀ tₘ) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have hy_right : EqOn y y₂ (Icc tₘ t₁) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, h₂.init_eq]
    · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)
  have hu_right : EqOn u u₂ (Icc tₘ t₁) := fun s hs ↦
    piecewise_eq_of_notMem _ _ _ fun hmem ↦ not_lt_of_ge hs.1 hmem.2
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := by
    rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le]; intro t _
    rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]; constructor
    · by_cases htL : t ∈ Icc t₀ tₘ
      · exact h₁.continuousOn.congr hy_left t htL
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
        exact tendsto_bot
    · by_cases htR : t ∈ Icc tₘ t₁
      · exact h₂.continuousOn.congr hy_right t htR
      · rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [isClosed_Icc.closure_eq])]
        exact tendsto_bot
  have hcompl_inter : Icc t₀ t₁ ∩ (Ico t₀ tₘ)ᶜ = Icc tₘ t₁ := by
    ext s; simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ico, not_and, not_lt]
    exact ⟨fun ⟨⟨hs0, hs1⟩, hnc⟩ ↦ ⟨hnc hs0, hs1⟩,
      fun ⟨hsm, hs1⟩ ↦ ⟨⟨h₁.le.trans hsm, hs1⟩, fun _ ↦ hsm⟩⟩
  have hu_memLp : MemLp u (ENNReal.ofReal δ) (volume.restrict (Icc t₀ t₁)) := by
    refine MemLp.piecewise measurableSet_Ico.nullMeasurableSet ?_ ?_
    · rw [Measure.restrict_restrict measurableSet_Ico]
      exact h₁.memLp_control.mono_measure
        (Measure.restrict_mono (inter_subset_left.trans Ico_subset_Icc_self) le_rfl)
    · rw [Measure.restrict_restrict measurableSet_Ico.compl, inter_comm, hcompl_inter]
      exact h₂.memLp_control
  have hF_int : IntegrableOn (fun s ↦ F s (y s) (u s)) (Icc t₀ t₁) volume := by
    have h1 : IntegrableOn (fun s ↦ F s (y s) (u s)) (Ico t₀ tₘ) volume :=
      (h₁.integrableOn_rhs.mono_set Ico_subset_Icc_self).congr_fun (fun s hs ↦ by
        dsimp only
        rw [hy_left (Ico_subset_Icc_self hs), show u s = u₁ s from piecewise_eq_of_mem _ _ _ hs])
        measurableSet_Ico
    have h2 : IntegrableOn (fun s ↦ F s (y s) (u s)) (Icc tₘ t₁) volume :=
      h₂.integrableOn_rhs.congr_fun
        (fun s hs ↦ by dsimp only; rw [hy_right hs, hu_right hs]) measurableSet_Icc
    rw [← Ico_union_Icc_eq_Icc h₁.le h₂.le]; exact h1.union h2
  have hℓ_int : IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc t₀ t₁) volume := by
    have h1 : IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Ico t₀ tₘ) volume :=
      (h₁.integrableOn_cost.mono_set Ico_subset_Icc_self).congr_fun (fun s hs ↦ by
        dsimp only
        rw [hy_left (Ico_subset_Icc_self hs), show u s = u₁ s from piecewise_eq_of_mem _ _ _ hs])
        measurableSet_Ico
    have h2 : IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc tₘ t₁) volume :=
      h₂.integrableOn_cost.congr_fun
        (fun s hs ↦ by dsimp only; rw [hy_right hs, hu_right hs]) measurableSet_Icc
    rw [← Ico_union_Icc_eq_Icc h₁.le h₂.le]; exact h1.union h2
  have hint_left_eq : ∀ r ∈ Icc t₀ tₘ,
      (∫ s in t₀..r, F s (y s) (u s)) = ∫ s in t₀..r, F s (y₁ s) (u₁ s) := fun r hr ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hr.1, ← ae_restrict_iff' measurableSet_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_ico : s ∈ Ico t₀ tₘ := ⟨hs.1.le, hs.2.trans_le hr.2⟩
    rw [hy_left (Ico_subset_Icc_self hs_ico), show u s = u₁ s from piecewise_eq_of_mem _ _ _ hs_ico]
  refine ⟨h₁.le.trans h₂.le, hy_cont, hu_memLp, hF_int, hℓ_int, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ tₘ
  · have htL : t ∈ Icc t₀ tₘ := ⟨ht.1, hle⟩
    change y t = x + ∫ s in t₀..t, F s (y s) (u s)
    rw [hy_left htL, h₁.eq_add_integral t htL, hint_left_eq t htL]
  · have htR : t ∈ Icc tₘ t₁ := ⟨le_of_not_ge hle, ht.2⟩
    have hi1 : IntervalIntegrable (fun s ↦ F s (y s) (u s)) volume t₀ tₘ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h₁.le).mpr
        (hF_int.mono_set (Icc_subset_Icc_right h₂.le))
    have hi2 : IntervalIntegrable (fun s ↦ F s (y s) (u s)) volume tₘ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htR.1).mpr
        (hF_int.mono_set (Icc_subset_Icc h₁.le ht.2))
    have hint_right_eq : (∫ s in tₘ..t, F s (y s) (u s)) = ∫ s in tₘ..t, F s (y₂ s) (u₂ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htR.1] at hs
        rw [hy_right ⟨hs.1, hs.2.trans htR.2⟩, hu_right ⟨hs.1, hs.2.trans htR.2⟩]
    change y t = x + ∫ s in t₀..t, F s (y s) (u s)
    rw [hy_right htR, h₂.eq_add_integral t htR, h₁.eq_add_integral tₘ ⟨h₁.le, le_rfl⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      hint_left_eq tₘ ⟨h₁.le, le_rfl⟩, hint_right_eq, add_assoc]

end GenAccessors

end GeneralTrajectories

section ChainRuleAndLpHelpers

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

private lemma ae_deriv_comp_genTraj_eq [CompleteSpace E]
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    ∀ᵐ s ∂volume.restrict (Icc t₀ t₁),
      deriv (fun r ↦ φ r (y r)) s =
        fderiv ℝ (Function.uncurry φ) (s, y s) (1, F s (y s) (u s)) := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with s hys hs
  have hdφ : HasFDerivAt (Function.uncurry φ)
      (fderiv ℝ (Function.uncurry φ) (s, y s)) (s, y s) :=
    ((hφ s hs).differentiableAt one_ne_zero).hasFDerivAt
  have hd_tot : HasDerivAt (fun r ↦ φ r (y r))
      (fderiv ℝ (Function.uncurry φ) (s, y s) (1, F s (y s) (u s))) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry φ) (f := fun r ↦ (r, y r)) s hdφ
      ((hasDerivAt_id s).prodMk (hys hs))
  exact hd_tot.deriv

/-- Interval integrability of the test-function directional derivative along a general admissible
trajectory. -/
theorem IsGenAdmissibleControlTrajOn.intervalIntegrable_fderiv_uncurry [CompleteSpace E]
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    IntervalIntegrable
      (fun s ↦ fderiv ℝ (Function.uncurry φ) (s, y s) (1, F s (y s) (u s))) volume t₀ t₁ := by
  have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, y s)) t₀ t₁ :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      h.absolutelyContinuousOnInterval
  have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ s (y s)) t₀ t₁ :=
    hγ_ac.comp_of_contDiffAt (φ := Function.uncurry φ) fun q hq ↦ by
      obtain ⟨s, hs, rfl⟩ := hq
      rw [uIcc_of_le h.le] at hs
      exact hφ s hs
  refine hψ_ac.intervalIntegrable_deriv.congr_ae ?_
  rw [uIoc_of_le h.le]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ae_deriv_comp_genTraj_eq h hφ)

/-- Carathéodory chain-rule FTC along a general admissible trajectory. -/
theorem IsGenAdmissibleControlTrajOn.sub_eq_integral_fderiv_uncurry [CompleteSpace E]
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) {φ : ℝ → E → ℝ}
    (hφ : ∀ s ∈ Icc t₀ t₁, ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s)) :
    φ t₁ (y t₁) - φ t₀ (y t₀) =
      ∫ s in t₀..t₁, fderiv ℝ (Function.uncurry φ) (s, y s) (1, F s (y s) (u s)) := by
  have hγ_ac : AbsolutelyContinuousOnInterval (fun s ↦ (s, y s)) t₀ t₁ :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
      h.absolutelyContinuousOnInterval
  have hψ_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ s (y s)) t₀ t₁ :=
    hγ_ac.comp_of_contDiffAt (φ := Function.uncurry φ) fun q hq ↦ by
      obtain ⟨s, hs, rfl⟩ := hq
      rw [uIcc_of_le h.le] at hs
      exact hφ s hs
  rw [← hψ_ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le h.le, ← ae_restrict_iff' measurableSet_Ioc]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ae_deriv_comp_genTraj_eq h hφ)

/-- Integrability of `‖u s‖ ^ p` on `[a, b]` when `u ∈ L^q(a, b; U)` and `0 < p ≤ q`. -/
theorem integrableOn_norm_rpow_of_memLp
    {a b p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {u : ℝ → U}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (Icc a b))) :
    IntegrableOn (fun s ↦ ‖u s‖ ^ p) (Icc a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hmem_p : MemLp u (ENNReal.ofReal p) (volume.restrict (Icc a b)) :=
    hu.mono_exponent (ENNReal.ofReal_le_ofReal hpq)
  simpa [IntegrableOn, ENNReal.toReal_ofReal hp.le] using hmem_p.integrable_norm_rpow'

/-- Integrability of `A + B * ‖u s‖ ^ p` on `[a, b]` when `u ∈ L^q(a, b; U)` and `0 < p ≤ q`. -/
theorem integrableOn_one_add_norm_rpow
    {a b p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {u : ℝ → U}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict (Icc a b))) (A B : ℝ) :
    IntegrableOn (fun s ↦ A + B * ‖u s‖ ^ p) (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
    ((integrableOn_norm_rpow_of_memLp hp hpq hu).const_mul B)).congr_fun
    (fun _ _ ↦ rfl) measurableSet_Icc

/-- Elementary $L^\delta \to L^\sigma$ integral estimate on $[a, b]$ for $0 < \sigma < \delta$. -/
theorem intervalIntegral_norm_rpow_le_of_rpow_lt
    {a b σ δ B : ℝ} (hab : a ≤ b) (hσ : 0 < σ) (hσδ : σ < δ) (hB : 0 ≤ B) {u : ℝ → U}
    (hu : MemLp u (ENNReal.ofReal δ) (volume.restrict (Icc a b)))
    (hint_δ : (∫ s in a..b, ‖u s‖ ^ δ) ≤ B) :
    (∫ s in a..b, ‖u s‖ ^ σ) ≤
      2 * (b - a) ^ (1 - σ / δ) * (B + 1) ^ (σ / δ) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, sub_self]; positivity
  have hh_pos : 0 < b - a := sub_pos.mpr hlt
  have hδ_pos : 0 < δ := hσ.trans hσδ
  have hB1_pos : 0 < B + 1 := by positivity
  let r : ℝ := ((B + 1) / (b - a)) ^ (1 / δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hB1_pos hh_pos) _
  have hint_σ_it : IntervalIntegrable (fun s ↦ ‖u s‖ ^ σ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_norm_rpow_of_memLp hσ hσδ.le hu)
  have hint_δ_it : IntervalIntegrable (fun s ↦ ‖u s‖ ^ δ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_norm_rpow_of_memLp hδ_pos le_rfl hu)
  have hdom_it : IntervalIntegrable (fun s ↦ r ^ σ + r ^ (σ - δ) * ‖u s‖ ^ δ) volume a b :=
    intervalIntegrable_const.add (hint_δ_it.const_mul _)
  have hpt : ∀ s ∈ Icc a b, ‖u s‖ ^ σ ≤ r ^ σ + r ^ (σ - δ) * ‖u s‖ ^ δ := fun s _ ↦ by
    by_cases hus : ‖u s‖ ≤ r
    · have h1 : ‖u s‖ ^ σ ≤ r ^ σ := Real.rpow_le_rpow (norm_nonneg _) hus hσ.le
      have h2 : 0 ≤ r ^ (σ - δ) * ‖u s‖ ^ δ :=
        mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
    · push Not at hus
      have hu_pos : 0 < ‖u s‖ := hr_pos.trans hus
      have hr_pow : ‖u s‖ ^ (σ - δ) ≤ r ^ (σ - δ) :=
        Real.rpow_le_rpow_of_nonpos hr_pos hus.le (sub_nonpos.mpr hσδ.le)
      have hpow_eq : ‖u s‖ ^ σ = ‖u s‖ ^ (σ - δ) * ‖u s‖ ^ δ := by
        rw [← Real.rpow_add hu_pos, sub_add_cancel]
      have h1 : ‖u s‖ ^ σ ≤ r ^ (σ - δ) * ‖u s‖ ^ δ := by
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg (norm_nonneg _) _)
      linarith [Real.rpow_nonneg hr_pos.le σ]
  have hmono := intervalIntegral.integral_mono_on hab hint_σ_it hdom_it hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_δ_it.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
  have h_le1 : r ^ σ * (b - a) = (b - a) ^ (1 - σ / δ) * (B + 1) ^ (σ / δ) := by
    dsimp only [r]
    rw [← Real.rpow_mul (div_pos hB1_pos hh_pos).le,
      Real.div_rpow hB1_pos.le hh_pos.le, show (1 / δ * σ) = σ / δ by ring]
    have hhh : (b - a) ^ (σ / δ) ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
    have h1eq : (b - a) ^ (1 - σ / δ) * (b - a) ^ (σ / δ) = b - a := by
      rw [← Real.rpow_add hh_pos, sub_add_cancel, Real.rpow_one]
    calc (B + 1) ^ (σ / δ) / (b - a) ^ (σ / δ) * (b - a)
      _ = (B + 1) ^ (σ / δ) / (b - a) ^ (σ / δ) *
          ((b - a) ^ (1 - σ / δ) * (b - a) ^ (σ / δ)) := by rw [h1eq]
      _ = (b - a) ^ (1 - σ / δ) * (B + 1) ^ (σ / δ) := by field_simp [hhh]
  have h_le2 : r ^ (σ - δ) * (∫ s in a..b, ‖u s‖ ^ δ) ≤
      (b - a) ^ (1 - σ / δ) * (B + 1) ^ (σ / δ) := by
    have hr_nn : 0 ≤ r ^ (σ - δ) := Real.rpow_nonneg hr_pos.le _
    have hstep :=
      mul_le_mul_of_nonneg_left (hint_δ.trans (le_add_of_nonneg_right zero_le_one)) hr_nn
    refine hstep.trans_eq ?_
    dsimp only [r]
    rw [← Real.rpow_mul (div_pos hB1_pos hh_pos).le, one_div_mul_eq_div,
      Real.div_rpow hB1_pos.le hh_pos.le]
    have hpowB : (B + 1) ^ ((σ - δ) / δ) * (B + 1) = (B + 1) ^ (σ / δ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (B + 1)]
      rw [← Real.rpow_add hB1_pos]
      congr 1; field_simp [hδ_pos.ne']; ring
    have hpowH : (b - a) ^ ((σ - δ) / δ) * (b - a) ^ (1 - σ / δ) = 1 := by
      rw [← Real.rpow_add hh_pos]
      have hz : (σ - δ) / δ + (1 - σ / δ) = 0 := by field_simp [hδ_pos.ne']; ring
      rw [hz, Real.rpow_zero]
    calc (B + 1) ^ ((σ - δ) / δ) / (b - a) ^ ((σ - δ) / δ) * (B + 1)
      _ = ((B + 1) ^ ((σ - δ) / δ) * (B + 1)) / (b - a) ^ ((σ - δ) / δ) := by ring
      _ = (B + 1) ^ (σ / δ) / (b - a) ^ ((σ - δ) / δ) := by rw [hpowB]
      _ = (B + 1) ^ (σ / δ) * ((b - a) ^ ((σ - δ) / δ) * (b - a) ^ (1 - σ / δ)) /
            (b - a) ^ ((σ - δ) / δ) := by rw [hpowH, mul_one]
      _ = (b - a) ^ (1 - σ / δ) * (B + 1) ^ (σ / δ) := by
          have hne : (b - a) ^ ((σ - δ) / δ) ≠ 0 := (Real.rpow_pos_of_pos hh_pos _).ne'
          field_simp [hne]
  linarith [hmono, h_le1, h_le2]

end ChainRuleAndLpHelpers

/-! ### 3. Global Carathéodory Existence and Uniqueness for General Nonlinear `F` -/

section GeneralCaratheodoryExistence

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U]

/-- **A priori Hilbert-space energy Grönwall bound** under one-sided dissipative nonlinear growth
$\langle z, F(t, z, u)\rangle_{\mathbb{R}} \le C_F (1 + \|z\|^2) + C_g (1 + \|z\|) \|u\|^\sigma$. -/
theorem IsGenAdmissibleControlTrajOn.one_add_norm_sq_le_of_dissipative
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {σ δ t₀ t₁ C_F C_g : ℝ}
    {x : E} {u : ℝ → U} {y : ℝ → E}
    (hy : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y)
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hCF : 0 ≤ C_F) (hCg : 0 ≤ C_g)
    (hdiss : ∀ s ∈ Icc t₀ t₁, ⟪y s, F s (y s) (u s)⟫_ℝ ≤
      C_F * (1 + ‖y s‖ ^ 2) + C_g * (1 + ‖y s‖) * ‖u s‖ ^ σ) :
    ∀ t ∈ Icc t₀ t₁,
      1 + ‖y t‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) *
        Real.exp (∫ s in t₀..t, (2 * C_F + 4 * C_g * ‖u s‖ ^ σ)) := by
  let φ : ℝ → ℝ := fun s ↦ 1 + ⟪y s, y s⟫_ℝ
  let k : ℝ → ℝ := fun s ↦ 2 * C_F + 4 * C_g * ‖u s‖ ^ σ
  have hφ_eq : ∀ s, φ s = 1 + ‖y s‖ ^ 2 := fun s ↦ by simp [φ]
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) :=
    (continuousOn_const.add (hy.continuousOn.norm.pow 2)).congr fun s _ ↦ hφ_eq s
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume :=
    integrableOn_one_add_norm_rpow (by linarith) hσδ.le hy.memLp_control (2 * C_F) (4 * C_g)
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hkφ_int : IntegrableOn (fun s ↦ k s * φ s) (Icc t₀ t₁) volume := by
    refine (hk_int.norm.mul_const (max Mφ 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hφ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMφ s hs).trans (le_max_left Mφ 0)) (norm_nonneg _)
  have hgr : ∀ r ∈ Icc t₀ t₁, φ r ≤ (1 + ‖x‖ ^ 2) + ∫ s in t₀..r, k s * φ s := by
    intro r hr
    have hy_r := hy.restrict_left hr.1 hr.2
    have hψ_smooth : ContDiff ℝ 1 (fun q : E × E ↦ 1 + ⟪q.1, q.2⟫_ℝ) :=
      contDiff_const.add contDiff_inner
    have hφ_ac : AbsolutelyContinuousOnInterval φ t₀ r :=
      (hy_r.absolutelyContinuousOnInterval.prodMk
        hy_r.absolutelyContinuousOnInterval).comp_of_contDiffAt
        (φ := fun q : E × E ↦ 1 + ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ hψ_smooth.contDiffAt
    have hkφ_ir : IntervalIntegrable (fun s ↦ k s * φ s) volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hkφ_int.mono_set (Icc_subset_Icc_right hr.2))
    have hderiv_le : ∀ᵐ s ∂volume.restrict (Icc t₀ r), deriv φ s ≤ k s * φ s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_r.ae_hasDerivAt] with s hys hsr
      have hs₁ : s ∈ Icc t₀ t₁ := ⟨hsr.1, hsr.2.trans hr.2⟩
      have hdφ : HasDerivAt φ (2 * ⟪y s, F s (y s) (u s)⟫_ℝ) s := by
        have hd_in := ((hys hsr).inner ℝ (hys hsr)).const_add 1
        exact hd_in.congr_deriv (by rw [real_inner_comm (F s (y s) (u s)) (y s)]; ring)
      have h1y : 1 + ‖y s‖ ≤ 2 * (1 + ‖y s‖ ^ 2) := by nlinarith [sq_nonneg (‖y s‖ - 1)]
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1y hCg) (Real.rpow_nonneg (norm_nonneg (u s)) σ)
      rw [hdφ.deriv, hφ_eq s]
      dsimp only [k]
      linarith [hdiss s hs₁]
    have hsub_le : φ r - φ t₀ ≤ ∫ s in t₀..r, k s * φ s := by
      rw [← hφ_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict hr.1 hφ_ac.intervalIntegrable_deriv
        hkφ_ir hderiv_le
    have hφ0 : φ t₀ = 1 + ‖x‖ ^ 2 := by rw [hφ_eq t₀, hy.init_eq]
    linarith
  intro t ht
  rw [← hφ_eq t]
  exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hk_int
    (Filter.Eventually.of_forall fun s ↦ by dsimp only [k]; positivity) hgr t ht

private theorem exists_gen_caratheodory_global_lip
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {σ δ t₀ t₁ L_F f₀ : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hσ : 1 ≤ σ) (hσδ : σ < δ) (hLF : 0 ≤ L_F) (_hf₀ : 0 ≤ f₀)
    (hF_cont : Continuous (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (hF0_growth : ∀ t ∈ Icc t₀ t₁, ∀ u : U, ‖F t 0 u‖ ≤ f₀ * (1 + ‖u‖ ^ σ))
    (hF_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂ : E, ∀ u : U,
      ‖F t z₁ u - F t z₂ u‖ ≤ L_F * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hu : MemLp u (ENNReal.ofReal δ) (volume.restrict (Icc t₀ t₁)))
    (hℓ_int : ∀ y : ℝ → E, ContinuousOn y (Icc t₀ t₁) →
      IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc t₀ t₁) volume) :
    ∃ y : ℝ → E, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y := by
  let G : ℝ → E → E := fun s z ↦ F s z (u s)
  let k : ℝ → ℝ := fun s ↦ L_F * (1 + ‖u s‖ ^ σ)
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume := by
    have heq : k = fun s ↦ L_F + L_F * ‖u s‖ ^ σ := by ext s; dsimp only [k]; ring
    rw [heq]
    exact integrableOn_one_add_norm_rpow (by linarith) hσδ.le hu L_F L_F
  have hG_meas : ∀ z : E, AEStronglyMeasurable (fun s ↦ G s z) (volume.restrict (Icc t₀ t₁)) :=
    fun z ↦ hF_cont.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk
        (aestronglyMeasurable_const.prodMk hu.aestronglyMeasurable))
  have hG0_int : IntegrableOn (fun s ↦ G s 0) (Icc t₀ t₁) volume := by
    refine (integrableOn_one_add_norm_rpow (by linarith) hσδ.le hu f₀ f₀).mono' (hG_meas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hF0_growth s hs (u s)).trans_eq (by ring)
  have hode : ODE.IsCaratheodoryLipschitzOn G t₀ t₁ k := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨ht, hk_int, Filter.Eventually.of_forall fun _ ↦ by positivity,
      hG_meas, hG0_int, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z₁ z₂
    exact hF_lip s hs z₁ z₂ (u s)
  let y := hode.forwardSol x
  have hy_cont : ContinuousOn y (Icc t₀ t₁) := hode.continuousOn_forwardSol x
  exact ⟨y, ht, hy_cont, hu, hode.integrableOn_comp hy_cont, hℓ_int y hy_cont,
    hode.forwardSol_eq_add_intervalIntegral x⟩

/-- **Global Carathéodory trajectory existence** for general nonlinear $F(t, x, u)$ under
local Lipschitz regularity in $x$, repaired compact growth, and one-sided dissipativity
$\langle z, F(t, z, u)\rangle_{\mathbb{R}} \le C_F (1 + \|z\|^2) + C_g (1 + \|z\|) \|u\|^\sigma$
for $1 \le \sigma < \delta$ and $u \in L^\delta(t_0, t_1; U)$. -/
theorem exists_genAdmissibleControlTrajOn_univ_of_dissipative
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {σ δ t₀ t₁ C_F C_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hσ : 1 ≤ σ) (hσδ : σ < δ)
    (hF_cont : Continuous (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
    (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
    (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
        ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
    (hdiss_F : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ∀ u : U,
      ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
    (hu : MemLp u (ENNReal.ofReal δ) (volume.restrict (Icc t₀ t₁)))
    (hℓ_int : ∀ y : ℝ → E, ContinuousOn y (Icc t₀ t₁) →
      IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc t₀ t₁) volume) :
    ∃ y : ℝ → E, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y := by
  set Cf' : ℝ := max C_F 0
  set Cg' : ℝ := max C_g 0
  have hCf'0 : 0 ≤ Cf' := le_max_right C_F 0
  have hCg'0 : 0 ≤ Cg' := le_max_right C_g 0
  let k : ℝ → ℝ := fun s ↦ 4 * Cf' + 8 * Cg' * ‖u s‖ ^ σ
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume :=
    integrableOn_one_add_norm_rpow (by linarith) hσδ.le hu (4 * Cf') (8 * Cg')
  set M_sq : ℝ := (1 + ‖x‖ ^ 2) * Real.exp (∫ s in t₀..t₁, k s)
  set R : ℝ := max 1 (Real.sqrt M_sq)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let ρ : E → E := TauCeti.radialRetraction R
  let FR : ℝ → E → U → E := fun t z w ↦ F t (ρ z) w
  have hρ_lip : LipschitzWith 2 ρ := TauCeti.lipschitzWith_radialRetraction hR0
  have hFR_cont : Continuous (fun q : ℝ × E × U ↦ FR q.1 q.2.1 q.2.2) :=
    hF_cont.comp (continuous_fst.prodMk
      ((hρ_lip.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))
  obtain ⟨f₀, hf₀, hF₀⟩ := hF_growth R
  obtain ⟨LF, hLF, hLF_ball⟩ := hlip_F R
  have hFR0_growth : ∀ t ∈ Icc t₀ t₁, ∀ w : U,
      ‖FR t 0 w‖ ≤ (f₀ * (1 + R ^ σ)) * (1 + ‖w‖ ^ σ) := fun t htm w ↦ by
    have hρ0 : ρ 0 ∈ Metric.closedBall (0 : E) R := TauCeti.radialRetraction_mem_closedBall hR0 0
    have hnorm0 : ‖ρ 0‖ ≤ R := mem_closedBall_zero_iff.mp hρ0
    have hrpow : ‖ρ 0‖ ^ σ ≤ R ^ σ := Real.rpow_le_rpow (norm_nonneg _) hnorm0 (by linarith)
    calc ‖F t (ρ 0) w‖ ≤ f₀ * (1 + ‖ρ 0‖ ^ σ + ‖w‖ ^ σ) := hF₀ t htm (ρ 0) hρ0 w
      _ ≤ f₀ * (1 + R ^ σ + ‖w‖ ^ σ) := by gcongr
      _ ≤ (f₀ * (1 + R ^ σ)) * (1 + ‖w‖ ^ σ) := by
          have h1 : 1 + R ^ σ + ‖w‖ ^ σ ≤ (1 + R ^ σ) * (1 + ‖w‖ ^ σ) := by
            nlinarith [Real.rpow_nonneg hR0 σ, Real.rpow_nonneg (norm_nonneg w) σ]
          exact (mul_le_mul_of_nonneg_left h1 hf₀).trans_eq (by ring)
  have hFR_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂ : E, ∀ w : U,
      ‖FR t z₁ w - FR t z₂ w‖ ≤ (2 * LF) * (1 + ‖w‖ ^ σ) * ‖z₁ - z₂‖ := fun t htm z₁ z₂ w ↦ by
    calc ‖F t (ρ z₁) w - F t (ρ z₂) w‖
      _ ≤ LF * (1 + ‖w‖ ^ σ) * ‖ρ z₁ - ρ z₂‖ :=
          hLF_ball t htm _ (TauCeti.radialRetraction_mem_closedBall hR0 z₁)
            _ (TauCeti.radialRetraction_mem_closedBall hR0 z₂) w
      _ ≤ LF * (1 + ‖w‖ ^ σ) * ((2 : ℝ≥0) * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (hρ_lip.norm_sub_le z₁ z₂) (by positivity)
      _ = (2 * LF) * (1 + ‖w‖ ^ σ) * ‖z₁ - z₂‖ := by push_cast; ring
  obtain ⟨y, hy⟩ := exists_gen_caratheodory_global_lip (F := FR) (ℓ := ℓ) ht x hσ hσδ
    (by positivity) (by positivity) hFR_cont hFR0_growth hFR_lip hu hℓ_int
  have hdiss_FR : ∀ s ∈ Icc t₀ t₁, ⟪y s, FR s (y s) (u s)⟫_ℝ ≤
      (2 * Cf') * (1 + ‖y s‖ ^ 2) + (2 * Cg') * (1 + ‖y s‖) * ‖u s‖ ^ σ := by
    intro s hs
    set z := y s
    by_cases hzR : ‖z‖ ≤ R
    · have hρz : ρ z = z := TauCeti.radialRetraction_of_norm_le hzR
      dsimp only [FR]; rw [hρz]
      have h1 : C_F * (1 + ‖z‖ ^ 2) ≤ Cf' * (1 + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C_F 0) (by positivity)
      have h2 : C_g * (1 + ‖z‖) * ‖u s‖ ^ σ ≤ Cg' * (1 + ‖z‖) * ‖u s‖ ^ σ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C_g 0) (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hd := hdiss_F s hs z (u s)
      nlinarith [hCf'0, hCg'0, sq_nonneg ‖z‖,
        show 0 ≤ Cg' * (1 + ‖z‖) * ‖u s‖ ^ σ by positivity]
    · have hRz : R ≤ ‖z‖ := le_of_not_ge hzR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hz_pos : 0 < ‖z‖ := hR_pos.trans_le hRz
      have hdiv_pos : 0 < R / ‖z‖ := div_pos hR_pos hz_pos
      have hρz : ρ z = (R / ‖z‖) • z := TauCeti.radialRetraction_of_le_norm hRz
      have hρ_norm : ‖ρ z‖ = R := by
        rw [TauCeti.norm_radialRetraction hR0 z, min_eq_right hRz]
      have hscaled : (R / ‖z‖) * ⟪z, FR s z (u s)⟫_ℝ ≤
          Cf' * (1 + R ^ 2) + Cg' * (1 + R) * ‖u s‖ ^ σ := by
        have heq : (R / ‖z‖) * ⟪z, FR s z (u s)⟫_ℝ = ⟪ρ z, F s (ρ z) (u s)⟫_ℝ := by
          dsimp only [FR]; rw [← real_inner_smul_left, ← hρz]
        rw [heq]
        have hd := hdiss_F s hs (ρ z) (u s)
        rw [hρ_norm] at hd
        have h1 : C_F * (1 + R ^ 2) ≤ Cf' * (1 + R ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left C_F 0) (by positivity)
        have h2 : C_g * (1 + R) * ‖u s‖ ^ σ ≤ Cg' * (1 + R) * ‖u s‖ ^ σ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C_g 0) (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) _)
        linarith
      have hdom1 : Cf' * (1 + R ^ 2) ≤ (R / ‖z‖) * ((2 * Cf') * (1 + ‖z‖ ^ 2)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hz_pos]
        have hpoly : (1 + R ^ 2) * ‖z‖ ≤ R * (2 * (1 + ‖z‖ ^ 2)) := by
          nlinarith [mul_nonneg (mul_nonneg hR0 hz_pos.le) (sub_nonneg.mpr hRz),
            mul_nonneg hz_pos.le
              (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hR1 (hR1.trans hRz)))]
        nlinarith [mul_le_mul_of_nonneg_left hpoly hCf'0]
      have hdom2 : Cg' * (1 + R) * ‖u s‖ ^ σ ≤
          (R / ‖z‖) * ((2 * Cg') * (1 + ‖z‖) * ‖u s‖ ^ σ) := by
        rw [show (R / ‖z‖) * ((2 * Cg') * (1 + ‖z‖) * ‖u s‖ ^ σ) =
            (R / ‖z‖ * ((2 * Cg') * (1 + ‖z‖))) * ‖u s‖ ^ σ by ring]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
        rw [div_mul_eq_mul_div, le_div_iff₀ hz_pos]
        have hpoly : (1 + R) * ‖z‖ ≤ R * (2 * (1 + ‖z‖)) := by
          nlinarith [hR1, hRz]
        nlinarith [mul_le_mul_of_nonneg_left hpoly hCg'0]
      have hsum := add_le_add hdom1 hdom2
      rw [← mul_add] at hsum
      exact (mul_le_mul_iff_right₀ hdiv_pos).mp (hscaled.trans hsum)
  have henergy := hy.one_add_norm_sq_le_of_dissipative hσ hσδ (by positivity) (by positivity)
    hdiss_FR
  have hy_in_ball : ∀ s ∈ Icc t₀ t₁, ‖y s‖ ≤ R := fun s hs ↦ by
    have hk_mono : (∫ τ in t₀..s, k τ) ≤ ∫ τ in t₀..t₁, k τ :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun τ ↦ by
          change (0 : ℝ) ≤ 4 * Cf' + 8 * Cg' * ‖u τ‖ ^ σ; positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hk_int)
    have h1 : 1 + ‖y s‖ ^ 2 ≤ M_sq := by
      have he := henergy s hs
      have hkeq : (fun τ ↦ 2 * (2 * Cf') + 4 * (2 * Cg') * ‖u τ‖ ^ σ) = k := by
        ext τ; dsimp only [k]; ring
      rw [hkeq] at he
      exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mono) (by positivity))
    have hsq : ‖y s‖ ^ 2 ≤ M_sq := by linarith
    calc ‖y s‖ = Real.sqrt (‖y s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt M_sq := Real.sqrt_le_sqrt hsq
      _ ≤ R := le_max_right 1 _
  have hrhs_eq : ∀ s ∈ Icc t₀ t₁, FR s (y s) (u s) = F s (y s) (u s) := fun s hs ↦ by
    have hρy : ρ (y s) = y s := TauCeti.radialRetraction_of_norm_le (hy_in_ball s hs)
    simp only [FR, hρy]
  refine ⟨y, ht, hy.continuousOn, hu, hy.integrableOn_rhs.congr_fun hrhs_eq measurableSet_Icc,
    hy.integrableOn_cost, fun t htm ↦ ?_⟩
  rw [hy.eq_add_integral t htm]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le htm.1] at hs
  exact hrhs_eq s ⟨hs.1, hs.2.trans htm.2⟩

end GeneralCaratheodoryExistence

/-! ### 4. General Bolza Stage Cost, Value Function, and Bellman DPP -/

section GeneralValueFunction

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- General finite-horizon Bolza stage cost
$\left(\int_{t_0}^{t_1} \ell(t, y(t), u(t))\,dt\right) + \psi(y(t_1))$ on $[t_0, t_1]$. -/
noncomputable def genBolzaStageCost (ℓ : ℝ → E → U → ℝ) (ψ : E → ℝ)
    (t₀ t₁ : ℝ) (u : ℝ → U) (y : ℝ → E) : ℝ :=
  (∫ t in t₀..t₁, ℓ t (y t) (u t)) + ψ (y t₁)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] in
/-- Function-level unfolding of `genBolzaStageCost`. -/
theorem genBolzaStageCost_def (ℓ : ℝ → E → U → ℝ) (ψ : E → ℝ) :
    genBolzaStageCost ℓ ψ = fun t₀ t₁ u y ↦
      (∫ t in t₀..t₁, ℓ t (y t) (u t)) + ψ (y t₁) := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] in
@[simp, grind =]
theorem genBolzaStageCost_apply (ℓ : ℝ → E → U → ℝ) (ψ : E → ℝ)
    (t₀ t₁ : ℝ) (u : ℝ → U) (y : ℝ → E) :
    genBolzaStageCost ℓ ψ t₀ t₁ u y =
      (∫ t in t₀..t₁, ℓ t (y t) (u t)) + ψ (y t₁) := by rfl

/-- Set of general stage costs attained by admissible trajectories `(u, y)` on $[t_0, t_1]$. -/
def genAdmissibleCostSet (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) : Set ℝ :=
  {J | ∃ u y, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y ∧
    J = genBolzaStageCost ℓ ψ t₀ t₁ u y}

/-- Definitional unfolding of `genAdmissibleCostSet`. -/
theorem genAdmissibleCostSet_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x =
      {J | ∃ u y, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y ∧
        J = genBolzaStageCost ℓ ψ t₀ t₁ u y} := by rfl

theorem mem_genAdmissibleCostSet_iff {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ}
    {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E} {J : ℝ} :
    J ∈ genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x ↔
      ∃ u y, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y ∧
        J = genBolzaStageCost ℓ ψ t₀ t₁ u y := Iff.rfl

/-- General local Bellman dynamic-programming value on $[t_0, t_1]$ with terminal cost $\psi$. -/
noncomputable def genLocalBellmanValue (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) : ℝ :=
  sInf (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x)

/-- Definitional unfolding of `genLocalBellmanValue`. -/
theorem genLocalBellmanValue_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (ψ : E → ℝ) (t₀ t₁ : ℝ) (x : E) :
    genLocalBellmanValue F ℓ δ ψ t₀ t₁ x = sInf (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x) := by rfl

/-- General optimal value function $v^*(t, x)$ on $[t, T]$ with terminal cost $c_T$. -/
noncomputable def genOptimalValueFun (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (c_T : E → ℝ) (T t : ℝ) (x : E) : ℝ :=
  genLocalBellmanValue F ℓ δ c_T t T x

/-- Definitional unfolding of `genOptimalValueFun`. -/
theorem genOptimalValueFun_def (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ)
    (c_T : E → ℝ) (T t : ℝ) (x : E) :
    genOptimalValueFun F ℓ δ c_T T t x = genLocalBellmanValue F ℓ δ c_T t T x := by rfl

theorem genBolzaStageCost_mem_genAdmissibleCostSet
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    {u : ℝ → U} {y : ℝ → E} (h : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    genBolzaStageCost ℓ ψ t₀ t₁ u y ∈ genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x :=
  ⟨u, y, h, rfl⟩

theorem bddBelow_genAdmissibleCostSet
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {ψ : E → ℝ} {t₀ t₁ : ℝ} (x : E)
    (hℓ : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ∀ u : U, 0 ≤ ℓ t z u)
    (hψ : BddBelow (range ψ)) :
    BddBelow (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x) := by
  obtain ⟨m, hm⟩ := hψ
  refine ⟨m, ?_⟩
  rintro _ ⟨u, y, hy, rfl⟩
  have hi : 0 ≤ ∫ t in t₀..t₁, ℓ t (y t) (u t) :=
    intervalIntegral.integral_nonneg hy.le fun t ht ↦ hℓ t ht (y t) (u t)
  have hψy : m ≤ ψ (y t₁) := hm ⟨y t₁, rfl⟩
  dsimp only [genBolzaStageCost]; linarith

theorem genLocalBellmanValue_le_of_admissible
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {ψ : E → ℝ} {t₀ t₁ : ℝ} {x : E}
    {u : ℝ → U} {y : ℝ → E} (hbdd : BddBelow (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x))
    (hadm : IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y) :
    genLocalBellmanValue F ℓ δ ψ t₀ t₁ x ≤ genBolzaStageCost ℓ ψ t₀ t₁ u y :=
  csInf_le hbdd (genBolzaStageCost_mem_genAdmissibleCostSet hadm)

theorem le_genLocalBellmanValue
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {ψ : E → ℝ} {t₀ t₁ B : ℝ} {x : E}
    (hne : (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x).Nonempty)
    (hbound : ∀ u y, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y →
      B ≤ genBolzaStageCost ℓ ψ t₀ t₁ u y) :
    B ≤ genLocalBellmanValue F ℓ δ ψ t₀ t₁ x :=
  le_csInf hne (by rintro _ ⟨u, y, hy, rfl⟩; exact hbound u y hy)

theorem exists_genAdmissible_lt_genLocalBellmanValue_add
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {ψ : E → ℝ} {t₀ t₁ ε : ℝ} {x : E}
    (hne : (genAdmissibleCostSet F ℓ δ ψ t₀ t₁ x).Nonempty) (hε : 0 < ε) :
    ∃ u y, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u y ∧
      genBolzaStageCost ℓ ψ t₀ t₁ u y < genLocalBellmanValue F ℓ δ ψ t₀ t₁ x + ε := by
  obtain ⟨_, ⟨u, y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨u, y, hy, hlt⟩

theorem genOptimalValueFun_nonneg
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {c_T : E → ℝ} {T t : ℝ} {x : E}
    (hne : (genAdmissibleCostSet F ℓ δ c_T t T x).Nonempty)
    (hℓ : ∀ s ∈ Icc t T, ∀ z : E, ∀ u : U, 0 ≤ ℓ s z u)
    (hcT : ∀ z : E, 0 ≤ c_T z) :
    0 ≤ genOptimalValueFun F ℓ δ c_T T t x :=
  le_genLocalBellmanValue hne fun u y hy ↦ by
    have hi : 0 ≤ ∫ s in t..T, ℓ s (y s) (u s) :=
      intervalIntegral.integral_nonneg hy.le fun s hs ↦ hℓ s hs (y s) (u s)
    dsimp only [genBolzaStageCost]; linarith [hcT (y T)]

@[simp, grind =]
theorem genOptimalValueFun_self
    (F : ℝ → E → U → E) (ℓ : ℝ → E → U → ℝ) (δ : ℝ) (c_T : E → ℝ) (T : ℝ) (x : E) :
    genOptimalValueFun F ℓ δ c_T T T x = c_T x := by
  rw [genOptimalValueFun_def, genLocalBellmanValue_def]
  have heq : genAdmissibleCostSet F ℓ δ c_T T T x = {c_T x} := by
    ext J; constructor
    · rintro ⟨u, y, hy, rfl⟩
      simp only [genBolzaStageCost, intervalIntegral.integral_same, zero_add, hy.init_eq,
        mem_singleton_iff]
    · rintro rfl
      refine ⟨0, Function.const ℝ x, ⟨le_rfl, continuousOn_const, MemLp.zero, ?_, ?_,
        fun t ht ↦ ?_⟩, ?_⟩
      · simp [IntegrableOn]
      · simp [IntegrableOn]
      · have hteq : t = T := le_antisymm ht.2 ht.1
        subst hteq; simp
      · simp [genBolzaStageCost]
  rw [heq, csInf_singleton]

/-- **General Bellman dynamic programming principle**. -/
theorem genOptimalValueFun_eq_genLocalBellmanValue
    {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {δ : ℝ} {c_T : E → ℝ} {t₀ t₁ T : ℝ} {x : E}
    (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T)
    (hℓ_nn : ∀ t ∈ Icc t₀ T, ∀ z : E, ∀ u : U, 0 ≤ ℓ t z u)
    (hcT_bdd : BddBelow (range c_T))
    (hreach₁ : ∃ u₁ y₁, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u₁ y₁)
    (hreach₂ : ∀ u₁ y₁, IsGenAdmissibleControlTrajOn F ℓ δ t₀ t₁ x u₁ y₁ →
      ∃ u₂ y₂, IsGenAdmissibleControlTrajOn F ℓ δ t₁ T (y₁ t₁) u₂ y₂) :
    genOptimalValueFun F ℓ δ c_T T t₀ x =
      genLocalBellmanValue F ℓ δ (genOptimalValueFun F ℓ δ c_T T t₁) t₀ t₁ x := by
  set V₁ : E → ℝ := genOptimalValueFun F ℓ δ c_T T t₁
  have hbdd_0T : BddBelow (genAdmissibleCostSet F ℓ δ c_T t₀ T x) :=
    bddBelow_genAdmissibleCostSet x hℓ_nn hcT_bdd
  have hne_01 : (genAdmissibleCostSet F ℓ δ V₁ t₀ t₁ x).Nonempty := by
    obtain ⟨u₁, y₁, h₁⟩ := hreach₁
    exact ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet h₁⟩
  have hne_0T : (genAdmissibleCostSet F ℓ δ c_T t₀ T x).Nonempty := by
    obtain ⟨u₁, y₁, h₁⟩ := hreach₁
    obtain ⟨u₂, y₂, h₂⟩ := hreach₂ u₁ y₁ h₁
    exact ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet (h₁.splice h₂)⟩
  have hbdd_1T : ∀ z : E, BddBelow (genAdmissibleCostSet F ℓ δ c_T t₁ T z) := fun z ↦
    bddBelow_genAdmissibleCostSet z (fun t ht ↦ hℓ_nn t (Icc_subset_Icc_left ht₀₁ ht)) hcT_bdd
  have hbdd_01 : BddBelow (genAdmissibleCostSet F ℓ δ V₁ t₀ t₁ x) := by
    obtain ⟨B, hB⟩ := hcT_bdd
    refine ⟨B, fun J hJ ↦ ?_⟩
    obtain ⟨u₁, y₁, hadm₁, rfl⟩ := mem_genAdmissibleCostSet_iff.mp hJ
    have hV1_ge : B ≤ V₁ (y₁ t₁) := by
      dsimp only [V₁]; rw [genOptimalValueFun_def]
      obtain ⟨u₂, y₂, h₂⟩ := hreach₂ u₁ y₁ hadm₁
      refine le_genLocalBellmanValue ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet h₂⟩
        fun u' y' hadm' ↦ ?_
      rw [genBolzaStageCost_apply]
      have hint_nn : 0 ≤ ∫ t in t₁..T, ℓ t (y' t) (u' t) :=
        intervalIntegral.integral_nonneg ht₁T fun t ht ↦
          hℓ_nn t (Icc_subset_Icc_left ht₀₁ ht) (y' t) (u' t)
      linarith [hB ⟨y' T, rfl⟩]
    rw [genBolzaStageCost_apply]
    have hint1_nn : 0 ≤ ∫ t in t₀..t₁, ℓ t (y₁ t) (u₁ t) :=
      intervalIntegral.integral_nonneg ht₀₁ fun t ht ↦
        hℓ_nn t (Icc_subset_Icc_right ht₁T ht) (y₁ t) (u₁ t)
    linarith
  rw [genOptimalValueFun_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u₁, y₁, hadm₁, hlt₁⟩ :=
      exists_genAdmissible_lt_genLocalBellmanValue_add hne_01 (half_pos hε)
    obtain ⟨u₂, y₂, h₂⟩ := hreach₂ u₁ y₁ hadm₁
    obtain ⟨u₂', y₂', hadm₂, hlt₂⟩ := exists_genAdmissible_lt_genLocalBellmanValue_add
      ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet h₂⟩ (half_pos hε)
    have hadm_sp := hadm₁.splice hadm₂
    let u_sp := Set.piecewise (Ico t₀ t₁) u₁ u₂'
    let y_sp : ℝ → E := fun t ↦ if t ≤ t₁ then y₁ t else y₂' t
    have hi_sp₁ : IntervalIntegrable (fun t ↦ ℓ t (y_sp t) (u_sp t)) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
        (hadm_sp.integrableOn_cost.mono_set (Icc_subset_Icc_right ht₁T))
    have hi_sp₂ : IntervalIntegrable (fun t ↦ ℓ t (y_sp t) (u_sp t)) volume t₁ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁T).mpr
        (hadm_sp.integrableOn_cost.mono_set (Icc_subset_Icc_left ht₀₁))
    have hint_eq₁ : (∫ t in t₀..t₁, ℓ t (y_sp t) (u_sp t)) = ∫ t in t₀..t₁, ℓ t (y₁ t) (u₁ t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht₀₁, ← ae_restrict_iff' measurableSet_Ioc,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hty : y_sp t = y₁ t := ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h
      have htu : u_sp t = u₁ t := piecewise_eq_of_mem _ _ _ ⟨ht.1.le, ht.2⟩
      rw [hty, htu]
    have hint_eq₂ : (∫ t in t₁..T, ℓ t (y_sp t) (u_sp t)) = ∫ t in t₁..T, ℓ t (y₂' t) (u₂' t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht₁T, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hty : y_sp t = y₂' t := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1)
      have htu : u_sp t = u₂' t :=
        piecewise_eq_of_notMem _ _ _ fun hmem ↦ not_lt_of_ge ht.1.le hmem.2
      rw [hty, htu]
    have hy_end : y_sp T = y₂' T := by
      rcases eq_or_lt_of_le ht₁T with h_eq | hlt
      · dsimp only [y_sp]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h_eq.ge h, ← h_eq, hadm₂.init_eq]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
    have hv_le := genLocalBellmanValue_le_of_admissible hbdd_0T hadm_sp
    change genOptimalValueFun F ℓ δ c_T T t₀ x ≤
      (∫ t in t₀..T, ℓ t (y_sp t) (u_sp t)) + c_T (y_sp T) at hv_le
    rw [genOptimalValueFun_def] at hv_le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_sp₁ hi_sp₂,
      hint_eq₁, hint_eq₂, hy_end] at hv_le
    rw [genBolzaStageCost_apply] at hlt₁ hlt₂
    have hV₁_eq : V₁ (y₁ t₁) = genLocalBellmanValue F ℓ δ c_T t₁ T (y₁ t₁) :=
      genOptimalValueFun_def F ℓ δ c_T T t₁ (y₁ t₁)
    linarith
  · refine le_genLocalBellmanValue hne_0T fun u y hadm ↦ ?_
    have hi₁ : IntervalIntegrable (fun t ↦ ℓ t (y t) (u t)) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁).mpr
        (hadm.integrableOn_cost.mono_set (Icc_subset_Icc_right ht₁T))
    have hi₂ : IntervalIntegrable (fun t ↦ ℓ t (y t) (u t)) volume t₁ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁T).mpr
        (hadm.integrableOn_cost.mono_set (Icc_subset_Icc_left ht₀₁))
    have hleft := genLocalBellmanValue_le_of_admissible hbdd_01 (hadm.restrict_left ht₀₁ ht₁T)
    have hright : V₁ (y t₁) ≤ genBolzaStageCost ℓ c_T t₁ T u y := by
      dsimp only [V₁]; rw [genOptimalValueFun_def]
      exact genLocalBellmanValue_le_of_admissible (hbdd_1T (y t₁)) (hadm.restrict_right ht₀₁ ht₁T)
    rw [genBolzaStageCost_apply] at hleft hright ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linarith

end GeneralValueFunction

/-! ### 4. Specialization Bridge to Section 2 Control-Affine Quadratic-Cost Setting -/

section ControlAffineSpecialization

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Equivalence between `IsGenAdmissibleControlTrajOn` with $\delta = 2$ and
`IsAdmissibleControlTrajOn` on `Set.univ` for control-affine dynamics and quadratic running cost. -/
theorem isGenAdmissibleControlTrajOn_controlAffine_iff
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {t₀ t₁ : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R) :
    IsGenAdmissibleControlTrajOn (controlAffineRHS f g) (quadControlRunningCost c R)
        2 t₀ t₁ x u y ↔
      IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y := by
  have hp2 : (ENNReal.ofReal (2 : ℝ) : ℝ≥0∞) = 2 := by norm_num
  rw [isGenAdmissibleControlTrajOn_iff, isAdmissibleControlTrajOn_iff, hp2]
  constructor
  · rintro ⟨hle, hy_cont, hu_mem, hF_int, _, heq⟩
    exact ⟨hle, hy_cont, fun _ _ ↦ Set.mem_univ _, hu_mem, hF_int, heq⟩
  · rintro ⟨hle, hy_cont, _, hu_mem, hF_int, heq⟩
    have hcost : IntegrableOn (fun s ↦ quadControlRunningCost c R s (y s) (u s))
        (Icc t₀ t₁) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
        (intervalIntegrable_quadControlRunningCost hle hc_cont hR_cont hy_cont hu_mem)
    exact ⟨hle, hy_cont, hu_mem, hF_int, hcost, heq⟩

/-- Specialization of `genOptimalValueFun` with $\delta = 2$, `controlAffineRHS f g`, and
`quadControlRunningCost c R` to `optimalValueFun f g Set.univ c R c_T`. -/
theorem genOptimalValueFun_controlAffine_eq_optimalValueFun
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    (c_T : E → ℝ) (T : ℝ)
    (hc_cont : Continuous (Function.uncurry c)) (hR_cont : Continuous R) :
    genOptimalValueFun (controlAffineRHS f g) (quadControlRunningCost c R) 2 c_T T =
      optimalValueFun f g Set.univ c R c_T T := by
  funext t x
  rw [genOptimalValueFun_def, optimalValueFun_def, genLocalBellmanValue_def, localBellmanValue_def]
  congr 1; ext J
  simp only [mem_genAdmissibleCostSet_iff, mem_admissibleCostSet_iff,
    genBolzaStageCost_apply, bolzaStageCost_apply]
  constructor <;> rintro ⟨u, y, hy, rfl⟩
  · exact ⟨u, y, (isGenAdmissibleControlTrajOn_controlAffine_iff hc_cont hR_cont).mp hy, rfl⟩
  · exact ⟨u, y, (isGenAdmissibleControlTrajOn_controlAffine_iff hc_cont hR_cont).mpr hy, rfl⟩

end ControlAffineSpecialization

end Papers.arxiv_2104_06108

