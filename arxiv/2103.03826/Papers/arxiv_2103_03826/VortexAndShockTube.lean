module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03826.EulerModels

import PaperLib.Analysis.CompressibleEuler.EntropyPair
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unsteady Isentropic Vortex and Modified Sod Shock-Tube Initial Data

Formalization of the unsteady isentropic vortex benchmark and modified Sod shock-tube initial data
from Sections 5.4 and 5.6 of `arXiv:2103.03826v1`:
- Literal printed formulas `\label{eq:exact_solution2}` (`template.tex:828-836`) and proofs of a
  non-vanishing 2D mass-conservation residual under both velocity and momentum interpretations at
  the paper's parameters $(\gamma, M, \epsilon, k, x_0, y_0) = (7/5, 1/2, 1, 15, 1/2, 1/2)$ and
  $(x, y, t) = (3/2, 1/2, 0)$.
- Repaired unsteady isentropic vortex `unsteadyVortexCons`, global admissibility on
  $\mathbb{R} \times \mathbb{R}^2$, advective periodicity over period $T = 1 / k$, constant
  thermodynamic entropy, and full verification of the 2D compressible Euler PDE
  $\partial_t \bm{\mathcal{U}} + \partial_x \bm{\mathcal{F}}_x(\bm{\mathcal{U}}) +
  \partial_y \bm{\mathcal{F}}_y(\bm{\mathcal{U}}) = \bm{0}$.
- Modified Sod shock-tube initial conditions `sodModifiedInit1D`, `sodModifiedInit2D`,
  admissibility on $[0, 1]$, and exact entropy-variable jump $\mathcal{W}_1(x_L) -
  \mathcal{W}_1(x_R) = \ln 10 \ne 0$ across $x = 1/2$ (§5.6).

## Main declarations

- `Papers.«arxiv-2103.03826».vortexExpArgPrinted`, `vortexRhoPrinted`, `vortexUPrinted`,
  `vortexVPrinted`, `printedVortex_massResidual_momentum_ne_zero`,
  `printedVortex_massResidual_velocity_ne_zero`.
- `Papers.«arxiv-2103.03826».unsteadyVortexExpArg`, `unsteadyVortexRho`, `unsteadyVortexVelX`,
  `unsteadyVortexVelY`, `unsteadyVortexPressure`, `unsteadyVortexCons`,
  `unsteadyVortex_bound_paperParams`, `unsteadyVortexCons_mem_admissible`,
  `unsteadyVortexCons_periodic_shift`, `euler2DThermoEntropy_unsteadyVortexCons`,
  `unsteadyVortexCons_euler2D_pde`.
- `Papers.«arxiv-2103.03826».sodModifiedRho`, `sodModifiedPressure`, `sodModifiedInit1D`,
  `sodModifiedInit2D`, `sodModifiedInit1D_mem_admissible`, `sodModifiedInit2D_mem_admissible`,
  `mapsTo_sodModifiedInit2D_admissible`, `sodModifiedInit2D_firstEntropyVar_jump_eq`,
  `sodModifiedInit2D_firstEntropyVar_jump_ne_zero`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`): `\label{eq:exact_solution2}`
  (`template.tex:825-860`) and §5.6 (`template.tex:955-978`).

## Formalization notes

- In `\label{eq:exact_solution2}` (`template.tex:828-836`), the printed vortex expressions include
  an extra factor of $\rho$ in $u, v$, omit $k^2$ and $-k t$ in $f$ and $-k t$ in $v$, and write
  $k^2 p / (\gamma - 1)$ in $e$; the printed expressions have nonzero mass-conservation residual
  at $(\gamma, M, \epsilon, k, x_0, y_0) = (7/5, 1/2, 1, 15, 1/2, 1/2)$ and $(x, y, t) =
  (3/2, 1/2, 0)$, while `unsteadyVortexCons` satisfies the 2D Euler system identically.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_03826

open CompressibleEuler

private lemma vec4_zero {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_one {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_two {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_three {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private lemma finToCons_fst {d : ℕ} (u : Fin (d + 2) → ℝ) :
    (finToCons (d := d) u).1 = u 0 := rfl
private lemma finToCons_energy {d : ℕ} (u : Fin (d + 2) → ℝ) :
    (finToCons (d := d) u).2.2 = u (Fin.last (d + 1)) := rfl

private lemma fin4_ext_iff {u v : Fin 4 → ℝ} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption

/-! ### 1. Unsteady Isentropic Vortex: Printed Formulas and Repaired Exact Solution (§5.4) -/

/-- Literal printed exponent argument from `\label{eq:exact_solution2}` (`template.tex:836`). -/
def vortexExpArgPrinted (x₀ y₀ x y t : ℝ) : ℝ := 1 - ((x - x₀ - t) ^ 2 + (y - y₀) ^ 2)

theorem vortexExpArgPrinted_def (x₀ y₀ x y t : ℝ) :
    vortexExpArgPrinted x₀ y₀ x y t = 1 - ((x - x₀ - t) ^ 2 + (y - y₀) ^ 2) := by rfl

/-- Literal printed density $\rho$ from `\label{eq:exact_solution2}` (`template.tex:830`). -/
def vortexRhoPrinted (γ M ε x₀ y₀ x y t : ℝ) : ℝ :=
  (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
    Real.exp (vortexExpArgPrinted x₀ y₀ x y t)) ^ (1 / (γ - 1))

theorem vortexRhoPrinted_def (γ M ε x₀ y₀ x y t : ℝ) :
    vortexRhoPrinted γ M ε x₀ y₀ x y t =
      (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
        Real.exp (vortexExpArgPrinted x₀ y₀ x y t)) ^ (1 / (γ - 1)) := by rfl

/-- Literal printed $u(x, y, t)$ from `\label{eq:exact_solution2}` (`template.tex:831`). -/
def vortexUPrinted (γ M ε k x₀ y₀ x y t : ℝ) : ℝ :=
  vortexRhoPrinted γ M ε x₀ y₀ x y t * k *
    (1 - (ε / (2 * Real.pi)) * k * (y - y₀) * Real.exp (vortexExpArgPrinted x₀ y₀ x y t / 2))

theorem vortexUPrinted_def (γ M ε k x₀ y₀ x y t : ℝ) :
    vortexUPrinted γ M ε k x₀ y₀ x y t =
      vortexRhoPrinted γ M ε x₀ y₀ x y t * k *
        (1 - (ε / (2 * Real.pi)) * k * (y - y₀) *
          Real.exp (vortexExpArgPrinted x₀ y₀ x y t / 2)) := by rfl

/-- Literal printed $v(x, y, t)$ from `\label{eq:exact_solution2}` (`template.tex:832`). -/
def vortexVPrinted (γ M ε k x₀ y₀ x y t : ℝ) : ℝ :=
  vortexRhoPrinted γ M ε x₀ y₀ x y t * k ^ 2 * (ε / (2 * Real.pi)) * (x - x₀) *
    Real.exp (vortexExpArgPrinted x₀ y₀ x y t / 2)

theorem vortexVPrinted_def (γ M ε k x₀ y₀ x y t : ℝ) :
    vortexVPrinted γ M ε k x₀ y₀ x y t =
      vortexRhoPrinted γ M ε x₀ y₀ x y t * k ^ 2 * (ε / (2 * Real.pi)) * (x - x₀) *
        Real.exp (vortexExpArgPrinted x₀ y₀ x y t / 2) := by rfl

private lemma printed_base_gt_half : (1 / 2 : ℝ) < 1 - 1 / (80 * Real.pi ^ 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hdiv : 1 / (80 * Real.pi ^ 2) < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

private lemma printed_derivs_paperParams :
    let b : ℝ := 1 - 1 / (80 * Real.pi ^ 2); let ρ' : ℝ := -b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2)
    vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 = b ^ (5 / 2 : ℝ) ∧
    HasDerivAt (fun τ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) τ)
      (2 * ρ') 0 ∧
    HasDerivAt (fun ξ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) ξ (1 / 2) 0)
      (-2 * ρ') (3 / 2) ∧
    HasDerivAt (fun η ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) η 0)
      0 (1 / 2) ∧
    HasDerivAt (fun ξ ↦ vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0)
      (-30 * ρ') (3 / 2) ∧
    HasDerivAt (fun η ↦ vortexVPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) η 0)
      0 (1 / 2) := by
  intro b ρ'
  have hb : 0 < b := lt_trans (by norm_num) printed_base_gt_half
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hval : vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 =
      b ^ (5 / 2 : ℝ) := by
    rw [vortexRhoPrinted_def, vortexExpArgPrinted_def,
      show (1 : ℝ) - ((3 / 2 - 1 / 2 - 0) ^ 2 + (1 / 2 - 1 / 2) ^ 2) = 0 by norm_num,
      Real.exp_zero]
    congr 1 <;> [ (dsimp [b]; field_simp [hpi_ne]; ring); norm_num ]
  have hrpow_chain : ∀ {g : ℝ → ℝ} {g' s : ℝ}, g s = 0 → HasDerivAt g g' s →
      HasDerivAt (fun r ↦ (1 - (1 : ℝ) ^ 2 * (7 / 5 - 1) * (1 / 2) ^ 2 / (8 * Real.pi ^ 2) *
          Real.exp (g r)) ^ (1 / ((7 / 5 : ℝ) - 1))) (ρ' * g') s := by
    intro g g' s hgs hg
    have hexp : HasDerivAt (fun r ↦ Real.exp (g r)) (Real.exp (g s) * g') s := hg.exp
    rw [hgs, Real.exp_zero, one_mul] at hexp
    let c : ℝ := (1 : ℝ) ^ 2 * (7 / 5 - 1) * (1 / 2) ^ 2 / (8 * Real.pi ^ 2)
    have hbase : HasDerivAt (fun r ↦ 1 - c * Real.exp (g r)) (0 - c * g') s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hexp.const_mul c)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hb_eq : 1 - c * Real.exp (g s) = b := by
      rw [hgs, Real.exp_zero]; dsimp [c, b]; field_simp [hpi_ne]; ring
    have hbase_ne : (fun r ↦ 1 - c * Real.exp (g r)) s ≠ 0 := by
      change 1 - c * Real.exp (g s) ≠ 0; rw [hb_eq]; exact hb.ne'
    refine (hbase.rpow_const (p := 1 / ((7 / 5 : ℝ) - 1)) (Or.inl hbase_ne)).congr_deriv ?_
    rw [hb_eq, show (1 : ℝ) / (7 / 5 - 1) - 1 = 3 / 2 by norm_num,
      show (1 : ℝ) / (7 / 5 - 1) = 5 / 2 by norm_num]
    dsimp [c, ρ']; field_simp [hpi_ne]; ring
  have hft : HasDerivAt
      (fun τ : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) (3 / 2) (1 / 2) τ) 2 0 := by
    rw [show (fun τ : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) (3 / 2) (1 / 2) τ) =
      fun τ ↦ 2 * τ - τ ^ 2 by ext τ; rw [vortexExpArgPrinted_def]; ring]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv
      (by norm_num)
  have hfx : HasDerivAt (fun ξ : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) ξ (1 / 2) 0)
      (-2) (3 / 2) := by
    rw [show (fun ξ : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) ξ (1 / 2) 0) =
      fun ξ ↦ 1 - (ξ - 1 / 2) ^ 2 by ext ξ; rw [vortexExpArgPrinted_def]; ring]
    exact ((hasDerivAt_const (3 / 2 : ℝ) 1).sub
      (((hasDerivAt_id (3 / 2 : ℝ)).sub_const (1 / 2)).pow 2)).congr_deriv (by norm_num)
  have hfy : HasDerivAt (fun η : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) (3 / 2) η 0)
      0 (1 / 2) := by
    rw [show (fun η : ℝ ↦ vortexExpArgPrinted (1 / 2) (1 / 2) (3 / 2) η 0) =
      fun η ↦ -(η - 1 / 2) ^ 2 by ext η; rw [vortexExpArgPrinted_def]; ring]
    exact ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 2).neg).congr_deriv (by norm_num)
  have hdt := (hrpow_chain (by rw [vortexExpArgPrinted_def]; norm_num) hft).congr_deriv
    (show ρ' * 2 = 2 * ρ' by ring)
  have hdx := (hrpow_chain (by rw [vortexExpArgPrinted_def]; norm_num) hfx).congr_deriv
    (show ρ' * (-2) = -2 * ρ' by ring)
  have hdy := (hrpow_chain (by rw [vortexExpArgPrinted_def]; norm_num) hfy).congr_deriv
    (show ρ' * 0 = 0 by ring)
  have hdx_u : HasDerivAt
      (fun ξ ↦ vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0)
      (-30 * ρ') (3 / 2) := by
    rw [show (fun ξ ↦ vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0) =
      fun ξ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) ξ (1 / 2) 0 * 15 by
        ext ξ; rw [vortexUPrinted_def]; ring]
    exact (hdx.mul_const 15).congr_deriv (by ring)
  have hexp_y : HasDerivAt
      (fun η ↦ Real.exp (vortexExpArgPrinted (1 / 2) (1 / 2) (3 / 2) η 0 / 2)) 0 (1 / 2) :=
    ((hfy.div_const 2).exp).congr_deriv (by simp)
  have hdy_v : HasDerivAt
      (fun η ↦ vortexVPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) η 0) 0 (1 / 2) :=
    ((((hdy.mul_const (15 ^ 2)).mul_const (1 / (2 * Real.pi))).mul_const
      (3 / 2 - 1 / 2)).mul hexp_y).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
  exact ⟨hval, hdt, hdx, hdy, hdx_u, hdy_v⟩

/-- Non-vanishing mass-conservation residual of `\label{eq:exact_solution2}` under the momentum
interpretation at $(\gamma, M, \epsilon, k, x_0, y_0) = (7/5, 1/2, 1, 15, 1/2, 1/2)$ and
$(x, y, t) = (3/2, 1/2, 0)$. -/
theorem printedVortex_massResidual_momentum_ne_zero :
    0 < vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 ∧
      deriv (fun τ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) τ) 0 +
        deriv (fun ξ ↦ vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0) (3 / 2) +
        deriv (fun η ↦ vortexVPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) η 0) (1 / 2) ≠
        0 := by
  rcases printed_derivs_paperParams with ⟨hval, hdt, _, _, hdx_u, hdy_v⟩
  set b : ℝ := 1 - 1 / (80 * Real.pi ^ 2)
  have hb : 0 < b := lt_trans (by norm_num) printed_base_gt_half
  refine ⟨hval ▸ Real.rpow_pos_of_pos hb _, ?_⟩
  rw [hdt.deriv, hdx_u.deriv, hdy_v.deriv,
    show 2 * (-b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2)) +
      -30 * (-b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2)) + 0 =
      28 * b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2) by ring]
  exact (by positivity : 0 < 28 * b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2)).ne'

/-- Non-vanishing mass-conservation residual of `\label{eq:exact_solution2}` under the velocity
interpretation at $(\gamma, M, \epsilon, k, x_0, y_0) = (7/5, 1/2, 1, 15, 1/2, 1/2)$ and
$(x, y, t) = (3/2, 1/2, 0)$. -/
theorem printedVortex_massResidual_velocity_ne_zero :
    0 < vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 ∧
      deriv (fun τ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) (1 / 2) τ) 0 +
        deriv (fun ξ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) ξ (1 / 2) 0 *
          vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0) (3 / 2) +
        deriv (fun η ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) η 0 *
          vortexVPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) η 0) (1 / 2) ≠ 0 := by
  rcases printed_derivs_paperParams with ⟨hval, hdt, hdx, hdy, hdx_u, hdy_v⟩
  set b : ℝ := 1 - 1 / (80 * Real.pi ^ 2); set ρ' : ℝ := -b ^ (3 / 2 : ℝ) / (32 * Real.pi ^ 2)
  have hb : 0 < b := lt_trans (by norm_num) printed_base_gt_half
  refine ⟨hval ▸ Real.rpow_pos_of_pos hb _, ?_⟩
  have hu_val : vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) (1 / 2) 0 =
      15 * b ^ (5 / 2 : ℝ) := by rw [vortexUPrinted_def, hval]; ring
  have hdx_ru : HasDerivAt
      (fun ξ ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) ξ (1 / 2) 0 *
        vortexUPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) ξ (1 / 2) 0)
      (-60 * b ^ (5 / 2 : ℝ) * ρ') (3 / 2) :=
    ((hdx.mul hdx_u).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hval, hu_val]; ring)
  have hdy_rv : HasDerivAt
      (fun η ↦ vortexRhoPrinted (7 / 5) (1 / 2) 1 (1 / 2) (1 / 2) (3 / 2) η 0 *
        vortexVPrinted (7 / 5) (1 / 2) 1 15 (1 / 2) (1 / 2) (3 / 2) η 0) 0 (1 / 2) :=
    ((hdy.mul hdy_v).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp)
  rw [hdt.deriv, hdx_ru.deriv, hdy_rv.deriv]
  have hb_pow : (1 / 8 : ℝ) < b ^ (5 / 2 : ℝ) :=
    calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ < (1 / 2 : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
      _ < b ^ (5 / 2 : ℝ) := Real.rpow_lt_rpow (by norm_num) printed_base_gt_half (by norm_num)
  have hneg_ρ' : 0 < -ρ' := by dsimp [ρ']; rw [neg_div, neg_neg]; positivity
  exact (by nlinarith : 0 < 2 * ρ' + -60 * b ^ (5 / 2 : ℝ) * ρ' + 0).ne'

/-- Exponent argument $f(x, t) = 1 - k^2 ((x_1 - x_0 - k t)^2 + (x_2 - y_0)^2)$ of the repaired
2D unsteady isentropic vortex (`\label{eq:exact_solution2}`, `template.tex:828-852`). -/
def unsteadyVortexExpArg (k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - k ^ 2 * ((x 0 - x₀ - k * t) ^ 2 + (x 1 - y₀) ^ 2)

theorem unsteadyVortexExpArg_def (k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexExpArg k x₀ y₀ t x =
      1 - k ^ 2 * ((x 0 - x₀ - k * t) ^ 2 + (x 1 - y₀) ^ 2) := by rfl

/-- Density $\rho(x, t)$ of the repaired unsteady isentropic vortex. -/
def unsteadyVortexRho (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
    Real.exp (unsteadyVortexExpArg k x₀ y₀ t x)) ^ (1 / (γ - 1))

theorem unsteadyVortexRho_def (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexRho γ M ε k x₀ y₀ t x =
      (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
        Real.exp (unsteadyVortexExpArg k x₀ y₀ t x)) ^ (1 / (γ - 1)) := by rfl

/-- Velocity $x$-component $u(x, t)$ of the repaired unsteady isentropic vortex. -/
def unsteadyVortexVelX (ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k * (1 - (ε / (2 * Real.pi)) * k * (x 1 - y₀) * Real.exp (unsteadyVortexExpArg k x₀ y₀ t x / 2))

theorem unsteadyVortexVelX_def (ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexVelX ε k x₀ y₀ t x = k * (1 - (ε / (2 * Real.pi)) * k * (x 1 - y₀) *
      Real.exp (unsteadyVortexExpArg k x₀ y₀ t x / 2)) := by rfl

/-- Velocity $y$-component $v(x, t)$ of the repaired unsteady isentropic vortex. -/
def unsteadyVortexVelY (ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  k ^ 2 * (ε / (2 * Real.pi)) * (x 0 - x₀ - k * t) *
    Real.exp (unsteadyVortexExpArg k x₀ y₀ t x / 2)

theorem unsteadyVortexVelY_def (ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexVelY ε k x₀ y₀ t x = k ^ 2 * (ε / (2 * Real.pi)) * (x 0 - x₀ - k * t) *
      Real.exp (unsteadyVortexExpArg k x₀ y₀ t x / 2) := by rfl

/-- Pressure $p(x, t) = (k^2 / (\gamma M^2)) \rho^\gamma$ of the repaired vortex. -/
def unsteadyVortexPressure (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (k ^ 2 / (γ * M ^ 2)) * (unsteadyVortexRho γ M ε k x₀ y₀ t x) ^ γ

theorem unsteadyVortexPressure_def (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexPressure γ M ε k x₀ y₀ t x =
      (k ^ 2 / (γ * M ^ 2)) * (unsteadyVortexRho γ M ε k x₀ y₀ t x) ^ γ := by rfl

/-- Conservative state vector $\bm{\mathcal{U}}(x, t)$ of the repaired unsteady vortex. -/
def unsteadyVortexCons (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let ρ := unsteadyVortexRho γ M ε k x₀ y₀ t x
  let u := unsteadyVortexVelX ε k x₀ y₀ t x; let v := unsteadyVortexVelY ε k x₀ y₀ t x
  let p := unsteadyVortexPressure γ M ε k x₀ y₀ t x
  ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)]

theorem unsteadyVortexCons_def (γ M ε k x₀ y₀ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexCons γ M ε k x₀ y₀ t x =
      let ρ := unsteadyVortexRho γ M ε k x₀ y₀ t x
      let u := unsteadyVortexVelX ε k x₀ y₀ t x; let v := unsteadyVortexVelY ε k x₀ y₀ t x
      let p := unsteadyVortexPressure γ M ε k x₀ y₀ t x
      ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2) * ρ * (u ^ 2 + v ^ 2)] := by rfl

/-- Verification of $\epsilon^2 (\gamma - 1) M^2 e < 8 \pi^2$ at $(\gamma, M, \epsilon) =
(7/5, 1/2, 1)$ (`template.tex:754, 836`). -/
theorem unsteadyVortex_bound_paperParams :
    (1 : ℝ) ^ 2 * (7 / 5 - 1) * (1 / 2) ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2 := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith

private lemma unsteadyVortex_base_pos {γ M ε : ℝ} (hγ : 1 < γ)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2) (k X Y : ℝ) :
    0 < 1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
      Real.exp (1 - k ^ 2 * (X ^ 2 + Y ^ 2)) := by
  have hexp_le : Real.exp (1 - k ^ 2 * (X ^ 2 + Y ^ 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg k, sq_nonneg X, sq_nonneg Y])
  have hc_nonneg : 0 ≤ ε ^ 2 * (γ - 1) * M ^ 2 := by
    have : 0 ≤ γ - 1 := (sub_pos.mpr hγ).le; positivity
  have hdiv_lt : ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
      Real.exp (1 - k ^ 2 * (X ^ 2 + Y ^ 2)) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp_le hc_nonneg) hbound
  linarith

private lemma euler2DPressure_unsteadyVortexCons {γ M ε k x₀ y₀ t : ℝ} (hγ : 1 < γ)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    euler2DPressure γ (unsteadyVortexCons γ M ε k x₀ y₀ t x) =
      unsteadyVortexPressure γ M ε k x₀ y₀ t x := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hρ : 0 < unsteadyVortexRho γ M ε k x₀ y₀ t x :=
    Real.rpow_pos_of_pos (unsteadyVortex_base_pos hγ hbound k _ _) _
  rw [euler2DPressure_eq, unsteadyVortexCons_def]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; field_simp [hγ1, hρ.ne']; ring

/-- Global admissibility of `unsteadyVortexCons` across $\mathbb{R} \times \mathbb{R}^2$. -/
theorem unsteadyVortexCons_mem_admissible {γ M ε k : ℝ} (x₀ y₀ : ℝ) (hγ : 1 < γ)
    (hM : M ≠ 0) (hk : k ≠ 0)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexCons γ M ε k x₀ y₀ t x ∈ euler2DAdmissibleSet := by
  rw [mem_euler2DAdmissibleSet_iff hγ, euler2DPressure_unsteadyVortexCons hγ hbound]
  have hρ : 0 < unsteadyVortexRho γ M ε k x₀ y₀ t x :=
    Real.rpow_pos_of_pos (unsteadyVortex_base_pos hγ hbound k _ _) _
  refine ⟨hρ, ?_⟩; rw [unsteadyVortexPressure_def]
  exact mul_pos (div_pos (sq_pos_of_ne_zero hk) (mul_pos (by linarith) (sq_pos_of_ne_zero hM)))
    (Real.rpow_pos_of_pos hρ γ)

/-- Advective periodicity over one period $T = 1 / k$ with unit $x$-shift (`template.tex:852`). -/
theorem unsteadyVortexCons_periodic_shift (γ M ε : ℝ) {k : ℝ} (hk : k ≠ 0) (x₀ y₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    unsteadyVortexCons γ M ε k x₀ y₀ (t + 1 / k) (x + EuclideanSpace.single 0 1) =
      unsteadyVortexCons γ M ε k x₀ y₀ t x := by
  have hx0 : (x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 - x₀ - k * (t + 1 / k) =
      x 0 - x₀ - k * t := by
    have hs : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
    rw [PiLp.add_apply, hs]; field_simp [hk]; ring
  have hx1 : (x + EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = x 1 := by
    simp [EuclideanSpace.single]
  have hf : unsteadyVortexExpArg k x₀ y₀ (t + 1 / k) (x + EuclideanSpace.single 0 1) =
      unsteadyVortexExpArg k x₀ y₀ t x := by
    rw [unsteadyVortexExpArg_def, unsteadyVortexExpArg_def, hx0, hx1]
  simp only [unsteadyVortexCons_def, unsteadyVortexPressure_def, unsteadyVortexRho_def,
    unsteadyVortexVelX_def, unsteadyVortexVelY_def, hf, hx0, hx1]

/-- Isentropic property: `unsteadyVortexCons` has constant thermodynamic entropy
$\ln(k^2 / (\gamma M^2))$. -/
theorem euler2DThermoEntropy_unsteadyVortexCons {γ M ε k x₀ y₀ : ℝ} (hγ : 1 < γ)
    (hM : M ≠ 0) (hk : k ≠ 0)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    euler2DThermoEntropy γ (unsteadyVortexCons γ M ε k x₀ y₀ t x) =
      Real.log (k ^ 2 / (γ * M ^ 2)) := by
  have hadm := unsteadyVortexCons_mem_admissible x₀ y₀ hγ hM hk hbound t x
  rcases (mem_euler2DAdmissibleSet_iff hγ _).mp hadm with ⟨hρ, hp⟩
  have hρ' : 0 < unsteadyVortexRho γ M ε k x₀ y₀ t x := hρ
  rw [euler2DThermoEntropy_eq_log hρ hp, euler2DPressure_unsteadyVortexCons hγ hbound,
    unsteadyVortexPressure_def]
  change Real.log (k ^ 2 / (γ * M ^ 2) * (unsteadyVortexRho γ M ε k x₀ y₀ t x) ^ γ /
    (unsteadyVortexRho γ M ε k x₀ y₀ t x) ^ γ) = _
  rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hρ' γ).ne']

private lemma hasFDerivAt_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ} {d₀ d₁ d₂ d₃ : E →L[ℝ] ℝ} {x : E}
    (h0 : HasFDerivAt f₀ d₀ x) (h1 : HasFDerivAt f₁ d₁ x)
    (h2 : HasFDerivAt f₂ d₂ x) (h3 : HasFDerivAt f₃ d₃ x) :
    HasFDerivAt (fun y ↦ ![f₀ y, f₁ y, f₂ y, f₃ y])
      (ContinuousLinearMap.pi ![d₀, d₁, d₂, d₃]) x := by
  rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption

private lemma hasDerivAt_fin4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t)
    (h2 : HasDerivAt f₂ d₂ t) (h3 : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun τ ↦ ![f₀ τ, f₁ τ, f₂ τ, f₃ τ]) ![d₀, d₁, d₂, d₃] t := by
  refine (hasFDerivAt_fin4 h0.hasFDerivAt h1.hasFDerivAt h2.hasFDerivAt
    h3.hasFDerivAt).hasDerivAt.congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma hasFDerivAt_vortex_primitives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ M ε : ℝ} (k : ℝ) (hγ : 1 < γ) (hM : M ≠ 0)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2)
    {X Y : E → ℝ} {X' Y' : E →L[ℝ] ℝ} {z : E}
    (hX : HasFDerivAt X X' z) (hY : HasFDerivAt Y Y' z) :
    let f : E → ℝ := fun w ↦ 1 - k ^ 2 * ((X w) ^ 2 + (Y w) ^ 2)
    let g₀ : ℝ := Real.exp (f z / 2); let α : ℝ := ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2)
    let β : ℝ := ε / (2 * Real.pi); let B₀ : ℝ := 1 - α * g₀ ^ 2
    let q : ℝ := B₀ ^ (1 / (γ - 1) - 1)
    let f' : E →L[ℝ] ℝ := (-2 * k ^ 2 * X z) • X' + (-2 * k ^ 2 * Y z) • Y'
    let g' : E →L[ℝ] ℝ := (g₀ / 2) • f'
    (1 - α * Real.exp (f z)) ^ (1 / (γ - 1)) = B₀ * q ∧
    (k ^ 2 / (γ * M ^ 2)) * ((1 - α * Real.exp (f z)) ^ (1 / (γ - 1))) ^ γ =
      (k ^ 2 / (γ * M ^ 2)) * B₀ * (B₀ * q) ∧
    HasFDerivAt (fun w ↦ (1 - α * Real.exp (f w)) ^ (1 / (γ - 1)))
      ((-α * g₀ ^ 2 * q / (γ - 1)) • f') z ∧
    HasFDerivAt (fun w ↦ k * (1 - β * k * Y w * Real.exp (f w / 2)))
      ((-β * k ^ 2) • (g₀ • Y' + Y z • g')) z ∧
    HasFDerivAt (fun w ↦ k ^ 2 * β * X w * Real.exp (f w / 2))
      ((β * k ^ 2) • (g₀ • X' + X z • g')) z ∧
    HasFDerivAt (fun w ↦ (k ^ 2 / (γ * M ^ 2)) *
        ((1 - α * Real.exp (f w)) ^ (1 / (γ - 1))) ^ γ)
      ((-(k ^ 2 / M ^ 2) * α * g₀ ^ 2 * (B₀ * q) / (γ - 1)) • f') z := by
  intro f g₀ α β B₀ q f' g'
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hg_sq : g₀ ^ 2 = Real.exp (f z) := by
    dsimp [g₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hB₀_eq : 1 - α * Real.exp (f z) = B₀ := by dsimp [B₀]; rw [hg_sq]
  have hB₀_pos : 0 < B₀ := hB₀_eq ▸ unsteadyVortex_base_pos hγ hbound k (X z) (Y z)
  have hρ_eq : B₀ ^ (1 / (γ - 1)) = B₀ * q := by
    calc B₀ ^ (1 / (γ - 1)) = B₀ ^ (1 + (1 / (γ - 1) - 1)) := by congr 1; ring
      _ = B₀ * q := by rw [Real.rpow_add hB₀_pos, Real.rpow_one]
  have hρ_pos : 0 < B₀ ^ (1 / (γ - 1)) := Real.rpow_pos_of_pos hB₀_pos _
  have hρ_gm1 : (B₀ ^ (1 / (γ - 1))) ^ (γ - 1) = B₀ := by
    rw [← Real.rpow_mul hB₀_pos.le, one_div_mul_cancel hγ1, Real.rpow_one]
  have hρ_g : (B₀ ^ (1 / (γ - 1))) ^ γ = B₀ * (B₀ * q) := by
    calc (B₀ ^ (1 / (γ - 1))) ^ γ = (B₀ ^ (1 / (γ - 1))) ^ ((γ - 1) + 1) := by congr 1; ring
      _ = B₀ * (B₀ * q) := by rw [Real.rpow_add hρ_pos, hρ_gm1, Real.rpow_one, hρ_eq]
  have hf_fd : HasFDerivAt f f' z := by
    have h0 := ((hasFDerivAt_const (1 : ℝ) z).sub
      (((hX.pow 2).add (hY.pow 2)).const_mul (k ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [f']; ring
  have hg_fd : HasFDerivAt (fun w ↦ Real.exp (f w / 2)) g' z := by
    have hhalf : HasFDerivAt (fun w ↦ f w / 2) ((1 / 2 : ℝ) • f') z :=
      (hf_fd.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by ring)
    refine hhalf.exp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [g', g₀]; ring
  have hB_fd : HasFDerivAt (fun w ↦ 1 - α * Real.exp (f w)) ((-α * g₀ ^ 2) • f') z := by
    have h0 := ((hasFDerivAt_const (1 : ℝ) z).sub (hf_fd.exp.const_mul α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [hg_sq]; ring
  have hB_at_z : (fun w ↦ 1 - α * Real.exp (f w)) z ≠ 0 := by
    change 1 - α * Real.exp (f z) ≠ 0; rw [hB₀_eq]; exact hB₀_pos.ne'
  have hρ_fd : HasFDerivAt (fun w ↦ (1 - α * Real.exp (f w)) ^ (1 / (γ - 1)))
      ((-α * g₀ ^ 2 * q / (γ - 1)) • f') z := by
    refine (hB_fd.rpow_const (Or.inl hB_at_z)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change ((1 / (γ - 1)) * (1 - α * Real.exp (f z)) ^ (1 / (γ - 1) - 1)) •
      ((-α * g₀ ^ 2) • f') v = _
    rw [hB₀_eq]; simp [q]; field_simp [hγ1]
  have hvx_fd : HasFDerivAt (fun w ↦ k * (1 - β * k * Y w * Real.exp (f w / 2)))
      ((-β * k ^ 2) • (g₀ • Y' + Y z • g')) z := by
    have h0 := (((hasFDerivAt_const (1 : ℝ) z).sub
      ((hY.const_mul (β * k)).mul hg_fd)).const_mul k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [g₀]; ring
  have hvy_fd : HasFDerivAt (fun w ↦ k ^ 2 * β * X w * Real.exp (f w / 2))
      ((β * k ^ 2) • (g₀ • X' + X z • g')) z := by
    have h0 := ((hX.const_mul (k ^ 2 * β)).mul hg_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp [g₀]; ring
  have hρ_at_z : (fun w ↦ (1 - α * Real.exp (f w)) ^ (1 / (γ - 1))) z ≠ 0 := by
    change (1 - α * Real.exp (f z)) ^ (1 / (γ - 1)) ≠ 0; rw [hB₀_eq]; exact hρ_pos.ne'
  have hp_fd : HasFDerivAt (fun w ↦ (k ^ 2 / (γ * M ^ 2)) *
        ((1 - α * Real.exp (f w)) ^ (1 / (γ - 1))) ^ γ)
      ((-(k ^ 2 / M ^ 2) * α * g₀ ^ 2 * (B₀ * q) / (γ - 1)) • f') z := by
    refine ((hρ_fd.rpow_const (p := γ) (Or.inl hρ_at_z)).const_mul
      (k ^ 2 / (γ * M ^ 2))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change (k ^ 2 / (γ * M ^ 2)) •
      ((γ * ((1 - α * Real.exp (f z)) ^ (1 / (γ - 1))) ^ (γ - 1)) •
        ((-α * g₀ ^ 2 * q / (γ - 1)) • f')) v = _
    rw [hB₀_eq, hρ_gm1]; simp; field_simp [hγ0, hγ1, hM]
  exact ⟨hB₀_eq ▸ hρ_eq, by rw [hB₀_eq, hρ_g]; ring, hρ_fd, hvx_fd, hvy_fd, hp_fd⟩

/-- **Exact 2D Compressible Euler PDE Solution**: for all $\gamma > 1$, $M \ne 0$, $k \ne 0$ with
$\epsilon^2 (\gamma - 1) M^2 e < 8 \pi^2$, `unsteadyVortexCons` satisfies
$\partial_t \bm{\mathcal{U}} + \partial_x \bm{\mathcal{F}}_x(\bm{\mathcal{U}}) +
\partial_y \bm{\mathcal{F}}_y(\bm{\mathcal{U}}) = \bm{0}$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem unsteadyVortexCons_euler2D_pde {γ M ε k x₀ y₀ : ℝ} (hγ : 1 < γ)
    (hM : M ≠ 0) (hk : k ≠ 0)
    (hbound : ε ^ 2 * (γ - 1) * M ^ 2 * Real.exp 1 < 8 * Real.pi ^ 2)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun τ ↦ unsteadyVortexCons γ M ε k x₀ y₀ τ x) t +
      fderiv ℝ (fun y ↦ euler2DFluxX γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ euler2DFluxY γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)) x
        (EuclideanSpace.single 1 1) = 0 := by
  have hγ0 : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hXt : HasFDerivAt (fun τ : ℝ ↦ x 0 - x₀ - k * τ) (-k • ContinuousLinearMap.id ℝ ℝ) t := by
    have h0 := ((hasFDerivAt_const (x 0 - x₀) t).sub
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_mul k)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_); simp
  have hYt : HasFDerivAt (fun _ : ℝ ↦ x 1 - y₀) (0 : ℝ →L[ℝ] ℝ) t := hasFDerivAt_const _ t
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hXx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - x₀ - k * t) p0 x :=
    ((p0.hasFDerivAt (x := x)).sub_const x₀).sub_const (k * t)
  have hYx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - y₀) p1 x :=
    (p1.hasFDerivAt (x := x)).sub_const y₀
  rcases hasFDerivAt_vortex_primitives k hγ hM hbound hXt hYt with
    ⟨hρt_val, hpt_val, hρt_fd, hvxt_fd, hvyt_fd, hpt_fd⟩
  rcases hasFDerivAt_vortex_primitives k hγ hM hbound hXx hYx with
    ⟨_, _, hρx_fd, hvxx_fd, hvyx_fd, hpx_fd⟩
  have hρt_d := hρt_fd.hasDerivAt; have hvxt_d := hvxt_fd.hasDerivAt
  have hvyt_d := hvyt_fd.hasDerivAt; have hpt_d := hpt_fd.hasDerivAt
  have hUt_fd := (hasDerivAt_fin4 hρt_d (hρt_d.mul hvxt_d) (hρt_d.mul hvyt_d)
    ((hpt_d.div_const (γ - 1)).add
      ((hρt_d.const_mul (1 / 2)).mul ((hvxt_d.pow 2).add (hvyt_d.pow 2))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (rfl : unsteadyVortexCons γ M ε k x₀ y₀ τ x = _))
  have hHx_fd := (hpx_fd.const_mul (γ / (γ - 1))).add
    ((hρx_fd.const_mul (1 / 2)).mul ((hvxx_fd.pow 2).add (hvyx_fd.pow 2)))
  have hρy_ne : ∀ y : EuclideanSpace ℝ (Fin 2), unsteadyVortexRho γ M ε k x₀ y₀ t y ≠ 0 :=
    fun y ↦ (Real.rpow_pos_of_pos (unsteadyVortex_base_pos hγ hbound k _ _) _).ne'
  have hFX_fd : HasFDerivAt
      (fun y ↦ euler2DFluxX γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)) _ x :=
    (hasFDerivAt_fin4 (hρx_fd.mul hvxx_fd)
      ((hρx_fd.mul (hvxx_fd.pow 2)).add hpx_fd)
      ((hρx_fd.mul hvxx_fd).mul hvyx_fd) (hHx_fd.mul hvxx_fd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only
          have hfx := euler2DFluxX_eq γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)
          rw [euler2DPressure_unsteadyVortexCons hγ hbound] at hfx
          rw [hfx, fin4_ext_iff]
          dsimp only [unsteadyVortexCons, unsteadyVortexPressure, unsteadyVortexRho,
            unsteadyVortexVelX, unsteadyVortexVelY, unsteadyVortexExpArg]
          have hρy : (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
              Real.exp (1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2))) ^
                (1 / (γ - 1)) ≠ 0 := hρy_ne y
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simp only [vec4_one, vec4_zero, Pi.add_apply, Pi.mul_apply]
            field_simp [hρy]
          · simp only [vec4_two, vec4_zero, vec4_one, Pi.mul_apply]
            field_simp [hρy]
          · simp only [vec4_three, vec4_zero, vec4_one, Pi.add_apply, Pi.mul_apply]
            have hρy' := hρy
            generalize (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
                Real.exp (1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2))) ^
              (1 / (γ - 1)) = ρy at hρy' ⊢
            generalize ρy ^ γ = ρgy
            generalize Real.exp ((1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2)) / 2) =
              gy
            field_simp [hγ0, hγ1, hM, hρy']; ring)
  have hFY_fd : HasFDerivAt
      (fun y ↦ euler2DFluxY γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)) _ x :=
    (hasFDerivAt_fin4 (hρx_fd.mul hvyx_fd)
      ((hρx_fd.mul hvyx_fd).mul hvxx_fd)
      ((hρx_fd.mul (hvyx_fd.pow 2)).add hpx_fd) (hHx_fd.mul hvyx_fd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only
          have hfy := euler2DFluxY_eq γ (unsteadyVortexCons γ M ε k x₀ y₀ t y)
          rw [euler2DPressure_unsteadyVortexCons hγ hbound] at hfy
          rw [hfy, fin4_ext_iff]
          dsimp only [unsteadyVortexCons, unsteadyVortexPressure, unsteadyVortexRho,
            unsteadyVortexVelX, unsteadyVortexVelY, unsteadyVortexExpArg]
          have hρy : (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
              Real.exp (1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2))) ^
                (1 / (γ - 1)) ≠ 0 := hρy_ne y
          refine ⟨rfl, ?_, ?_, ?_⟩
          · simp only [vec4_one, vec4_zero, vec4_two, Pi.mul_apply]
            field_simp [hρy]
          · simp only [vec4_two, vec4_zero, Pi.add_apply, Pi.mul_apply]
            field_simp [hρy]
          · simp only [vec4_three, vec4_zero, vec4_two, Pi.add_apply, Pi.mul_apply]
            have hρy' := hρy
            generalize (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) *
                Real.exp (1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2))) ^
              (1 / (γ - 1)) = ρy at hρy' ⊢
            generalize ρy ^ γ = ρgy
            generalize Real.exp ((1 - k ^ 2 * ((y 0 - x₀ - k * t) ^ 2 + (y 1 - y₀) ^ 2)) / 2) =
              gy
            field_simp [hγ0, hγ1, hM, hρy']; ring)
  rw [hUt_fd.deriv, hFX_fd.fderiv, hFY_fd.fderiv]
  have hp0_e0 : p0 (EuclideanSpace.single 0 1) = 1 := by simp [p0, EuclideanSpace.single]
  have hp1_e0 : p1 (EuclideanSpace.single 0 1) = 0 := by simp [p1, EuclideanSpace.single]
  have hp0_e1 : p0 (EuclideanSpace.single 1 1) = 0 := by simp [p0, EuclideanSpace.single]
  have hp1_e1 : p1 (EuclideanSpace.single 1 1) = 1 := by simp [p1, EuclideanSpace.single]
  rw [fin4_ext_iff]
  simp only [Pi.add_apply, Pi.zero_apply, ContinuousLinearMap.pi_apply, vec4_zero, vec4_one,
    vec4_two, vec4_three, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_id', id_eq,
    zero_apply, hp0_e0, hp1_e0, hp0_e1, hp1_e1, Pi.mul_apply, Pi.pow_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  dsimp only at hρt_val hpt_val
  rw [hpt_val, hρt_val]
  generalize Real.exp ((1 - k ^ 2 * ((x.ofLp 0 - x₀ - k * t) ^ 2 + (x.ofLp 1 - y₀) ^ 2)) / 2) = g
  generalize (1 - ε ^ 2 * (γ - 1) * M ^ 2 / (8 * Real.pi ^ 2) * g ^ 2) ^
    (1 / (γ - 1) - 1) = q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> { field_simp [hγ0, hγ1, hM, hk, hpi]; ring }

/-! ### 2. Modified Sod Shock-Tube Initial Data (§5.6) -/

/-- Piecewise-constant initial density $\rho_0(x)$ of the modified Sod problem. -/
def sodModifiedRho (x : ℝ) : ℝ := if x < 1 / 2 then 5 else 1 / 2

theorem sodModifiedRho_def (x : ℝ) :
    sodModifiedRho x = if x < 1 / 2 then 5 else 1 / 2 := by rfl

/-- Piecewise-constant initial pressure $p_0(x)$ of the modified Sod problem. -/
def sodModifiedPressure (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 1 / 10

theorem sodModifiedPressure_def (x : ℝ) :
    sodModifiedPressure x = if x < 1 / 2 then 1 else 1 / 10 := by rfl

/-- 1D conservative initial data for the modified Sod problem (`template.tex:959-973`). -/
def sodModifiedInit1D (γ x : ℝ) : Fin 3 → ℝ :=
  ![sodModifiedRho x, 0, sodModifiedPressure x / (γ - 1)]

theorem sodModifiedInit1D_def (γ x : ℝ) :
    sodModifiedInit1D γ x = ![sodModifiedRho x, 0, sodModifiedPressure x / (γ - 1)] := by rfl

/-- 2D conservative initial data for the modified Sod problem (`template.tex:959-973`). -/
def sodModifiedInit2D (γ x : ℝ) : Fin 4 → ℝ :=
  ![sodModifiedRho x, 0, 0, sodModifiedPressure x / (γ - 1)]

theorem sodModifiedInit2D_def (γ x : ℝ) :
    sodModifiedInit2D γ x = ![sodModifiedRho x, 0, 0, sodModifiedPressure x / (γ - 1)] := by rfl

/-- Admissibility of `sodModifiedInit1D γ x` in `eulerAdmissibleSet 1` for $\gamma > 1$. -/
theorem sodModifiedInit1D_mem_admissible {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    finToCons (d := 1) (sodModifiedInit1D γ x) ∈ eulerAdmissibleSet 1 := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [mem_eulerAdmissibleSet_iff]
  have hm : (finToCons (d := 1) (sodModifiedInit1D γ x)).2.1 = 0 := by ext i; fin_cases i; rfl
  rw [hm, norm_zero, finToCons_fst, finToCons_energy]
  dsimp [sodModifiedInit1D, sodModifiedRho, sodModifiedPressure]
  split_ifs
  · exact ⟨by norm_num, by simpa using div_pos (by norm_num : (0 : ℝ) < 1) hγ1⟩
  · exact ⟨by norm_num, by simpa using div_pos (by norm_num : (0 : ℝ) < 1 / 10) hγ1⟩

/-- Admissibility of `sodModifiedInit2D γ x` in `euler2DAdmissibleSet` for $\gamma > 1$. -/
theorem sodModifiedInit2D_mem_admissible {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    sodModifiedInit2D γ x ∈ euler2DAdmissibleSet := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [mem_euler2DAdmissibleSet_iff_internal]
  dsimp [sodModifiedInit2D, sodModifiedRho, sodModifiedPressure]
  split_ifs
  · exact ⟨by norm_num, by simpa using div_pos (by norm_num : (0 : ℝ) < 1) hγ1⟩
  · exact ⟨by norm_num, by simpa using div_pos (by norm_num : (0 : ℝ) < 1 / 10) hγ1⟩

/-- Uniform admissibility of `sodModifiedInit2D γ` across $[0, 1]$ (`template.tex:959-973`). -/
theorem mapsTo_sodModifiedInit2D_admissible {γ : ℝ} (hγ : 1 < γ) :
    Set.MapsTo (sodModifiedInit2D γ) (Set.Icc (0 : ℝ) 1) euler2DAdmissibleSet :=
  fun x _ ↦ sodModifiedInit2D_mem_admissible hγ x

/-- Exact jump $\mathcal{W}_1(x_L) - \mathcal{W}_1(x_R) = \ln 10$ of the first entropy variable
across $x = 1 / 2$ (`template.tex:978`). -/
theorem sodModifiedInit2D_firstEntropyVar_jump_eq {γ xL xR : ℝ} (hγ : 1 < γ)
    (hxL : xL < 1 / 2) (hxR : 1 / 2 ≤ xR) :
    euler2DEntropyVar γ (sodModifiedInit2D γ xL) 0 -
        euler2DEntropyVar γ (sodModifiedInit2D γ xR) 0 = Real.log 10 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hxR' : ¬ xR < 1 / 2 := not_lt.mpr hxR
  have hL : sodModifiedInit2D γ xL = ![5, 0, 0, 1 / (γ - 1)] := by
    simp only [sodModifiedInit2D_def, sodModifiedRho_def, sodModifiedPressure_def, hxL, ↓reduceIte]
  have hR : sodModifiedInit2D γ xR = ![1 / 2, 0, 0, (1 / 10) / (γ - 1)] := by
    simp only [sodModifiedInit2D_def, sodModifiedRho_def, sodModifiedPressure_def, hxR', ↓reduceIte]
  rw [hL, hR, euler2DEntropyVar_eq (by norm_num), euler2DEntropyVar_eq (by norm_num)]
  simp only [vec4_zero, vec4_one, vec4_two]
  have hpL : euler2DPressure γ ![5, 0, 0, 1 / (γ - 1)] = 1 := by
    rw [euler2DPressure_eq]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hγ1]; ring
  have hpR : euler2DPressure γ ![1 / 2, 0, 0, (1 / 10) / (γ - 1)] = 1 / 10 := by
    rw [euler2DPressure_eq]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    field_simp [hγ1]; ring
  rw [euler2DThermoEntropy_def, euler2DThermoEntropy_def, hpL, hpR, thermoEntropy_def,
    thermoEntropy_def]
  simp only [vec4_zero, div_one, Real.log_one, one_div, Real.log_inv]
  rw [show (10 : ℝ) = 2 * 5 by norm_num,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
  field_simp [hγ1]; ring

/-- Non-vanishing jump in the first entropy variable $\mathcal{W}_1$ across $x = 1 / 2$
(`template.tex:978`). -/
theorem sodModifiedInit2D_firstEntropyVar_jump_ne_zero {γ xL xR : ℝ} (hγ : 1 < γ)
    (hxL : xL < 1 / 2) (hxR : 1 / 2 ≤ xR) :
    euler2DEntropyVar γ (sodModifiedInit2D γ xL) 0 ≠
      euler2DEntropyVar γ (sodModifiedInit2D γ xR) 0 := by
  intro heq
  have hsub := sodModifiedInit2D_firstEntropyVar_jump_eq hγ hxL hxR
  rw [heq, sub_self] at hsub
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)]

end Papers.arxiv_2103_03826
