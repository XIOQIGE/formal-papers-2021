module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.BivariateEulerLagrange
public import Papers.arxiv_2104_01427.Equation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Total Differential Operators and Fifth-Order Variational Calculus

Formalization of the variational calculus foundations in Section 5 of Swain, Sahoo, and Singh
(`arXiv:2104.01427`, Eqs. `(39)`–`(40)`), instantiating the canonical bivariate fifth-order
variational calculus from `PaperLib.Analysis.Variational.BivariateEulerLagrange` (`Variational`):
total differential operators $D_x, D_t$ (`Eq. (40)`), fifth-order jet coordinates and the
fifth-order Euler–Lagrange operator $E_u$ (`Eq. (39)`), divergence Lagrangians
$D_x \Psi_1 + D_t \Psi_2$, the null-Lagrangian theorem $E_u[D_x \Psi_1 + D_t \Psi_2](u) = 0$,
bridges to `dxIter`/`dt`/`IsNlgkSolution`, and degree $\le 2$ polynomial unfolding lemmas.

## Main declarations

- Canonical variational operators (`Eqs. (39)–(40)`): `Papers.arxiv_2104_01427.totalDx`,
  `Papers.arxiv_2104_01427.totalDt`, `Papers.arxiv_2104_01427.jetPartial`,
  `Papers.arxiv_2104_01427.jet2tEval`, `Papers.arxiv_2104_01427.jet4Eval`,
  `Papers.arxiv_2104_01427.jet5Eval`, `Papers.arxiv_2104_01427.eulerOp5`,
  `Papers.arxiv_2104_01427.divLagrangian`, `Papers.arxiv_2104_01427.divLagrangian_eval`,
  `Papers.arxiv_2104_01427.eulerOp5_divLagrangian_eq_zero`.
- Coordinate/total-derivative calculus and NLGK bridges:
  `Papers.arxiv_2104_01427.totalDx_eq_dxIter`,
  `Papers.arxiv_2104_01427.totalDx_iterate_eq_dxIter`,
  `Papers.arxiv_2104_01427.totalDx_dxIter`, `Papers.arxiv_2104_01427.totalDt_eq_dt`,
  `Papers.arxiv_2104_01427.nlgkResidual_eq_total`,
  `Papers.arxiv_2104_01427.IsNlgkSolution.total_residual_eq_zero`.
- Euler–Lagrange algebra and degree $\le 2$ polynomial unfolding lemmas:
  `Papers.arxiv_2104_01427.eulerOp5_coord`, `Papers.arxiv_2104_01427.eulerOp5_u_sq`,
  `Papers.arxiv_2104_01427.eulerOp5_ux_sq`, `Papers.arxiv_2104_01427.eulerOp5_uxx_sq`,
  `Papers.arxiv_2104_01427.eulerOp5_u_mul_ux`, `Papers.arxiv_2104_01427.eulerOp5_u_mul_ut`,
  `Papers.arxiv_2104_01427.eulerOp5_u_mul_uxx`,
  `Papers.arxiv_2104_01427.eulerOp5_u_mul_uxxx`,
  `Papers.arxiv_2104_01427.eulerOp5_u_mul_uxxxxx`.

## Source correspondence

Cites `mat-template.tex`:
- Section 5, Definition 1: `Papers.arxiv_2104_01427.jet5Eval`,
  `Papers.arxiv_2104_01427.eulerOp5`.
- Section 5, Definition 2: `Papers.arxiv_2104_01427.totalDx`,
  `Papers.arxiv_2104_01427.totalDt`, `Papers.arxiv_2104_01427.jet4Eval`,
  `Papers.arxiv_2104_01427.jet2tEval`, `Papers.arxiv_2104_01427.divLagrangian`,
  `Papers.arxiv_2104_01427.divLagrangian_eval`,
  `Papers.arxiv_2104_01427.eulerOp5_divLagrangian_eq_zero`.

## Source notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open Variational
open scoped ContDiff Topology

/-! ### 1. Canonical Variational Operators (`Eqs. (39)–(40)`) -/

/-- Total spatial derivative $D_x F(x, t)$ (`Definition 2`, `Eq. (40)`). -/
abbrev totalDx : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := bivariateTotalFst

/-- Definitional formula for `Papers.arxiv_2104_01427.totalDx`. -/
lemma totalDx_def (F : ℝ × ℝ → ℝ) :
    totalDx F = fun p ↦ deriv (fun y ↦ F (y, p.2)) p.1 := bivariateTotalFst_def F

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.totalDx`. -/
lemma totalDx_apply (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    totalDx F p = deriv (fun y ↦ F (y, p.2)) p.1 := bivariateTotalFst_apply F p

/-- Total temporal derivative $D_t F(x, t)$ (`Definition 2`, `Eq. (40)`). -/
abbrev totalDt : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := bivariateTotalSnd

/-- Definitional formula for `Papers.arxiv_2104_01427.totalDt`. -/
lemma totalDt_def (F : ℝ × ℝ → ℝ) :
    totalDt F = fun p ↦ deriv (fun s ↦ F (p.1, s)) p.2 := bivariateTotalSnd_def F

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.totalDt`. -/
lemma totalDt_apply (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    totalDt F p = deriv (fun s ↦ F (p.1, s)) p.2 := bivariateTotalSnd_apply F p

/-- Coordinate partial derivative $\partial_{z_i} F(z)$ on `Fin n → ℝ`. -/
abbrev jetPartial {n : ℕ} : Fin n → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ := jetCoordPartial

/-- Definitional formula for `Papers.arxiv_2104_01427.jetPartial`. -/
lemma jetPartial_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) :
    jetPartial i F = fun z ↦ fderiv ℝ F z (Pi.single i 1) := jetCoordPartial_def i F

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.jetPartial`. -/
lemma jetPartial_apply {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) :
    jetPartial i F z = fderiv ℝ F z (Pi.single i 1) := jetCoordPartial_apply i F z

/-- First-order spacetime jet coordinates `(x, t, u, u_x, u_t)` of `u` at `p`. -/
abbrev jet2tEval : (ℝ × ℝ → ℝ) → ℝ × ℝ → Fin 5 → ℝ := bivariateJet2tEval

/-- Definitional formula for `Papers.arxiv_2104_01427.jet2tEval`. -/
lemma jet2tEval_def (u : ℝ × ℝ → ℝ) :
    jet2tEval u = fun p ↦ ![p.1, p.2, u p, totalDx u p, totalDt u p] :=
  bivariateJet2tEval_def u

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.jet2tEval`. -/
lemma jet2tEval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet2tEval u p = ![p.1, p.2, u p, totalDx u p, totalDt u p] :=
  bivariateJet2tEval_apply u p

/-- Spatial jet coordinates `(x, t, u, u_x, u_{xx}, u_{xxx}, u_{xxxx})` of `u` at `p`. -/
abbrev jet4Eval : (ℝ × ℝ → ℝ) → ℝ × ℝ → Fin 7 → ℝ := bivariateJet4Eval

/-- Definitional formula for `Papers.arxiv_2104_01427.jet4Eval`. -/
lemma jet4Eval_def (u : ℝ × ℝ → ℝ) :
    jet4Eval u = fun p ↦ ![p.1, p.2, u p, totalDx u p,
      (totalDx^[2] u) p, (totalDx^[3] u) p, (totalDx^[4] u) p] :=
  bivariateJet4Eval_def u

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.jet4Eval`. -/
lemma jet4Eval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet4Eval u p = ![p.1, p.2, u p, totalDx u p,
      (totalDx^[2] u) p, (totalDx^[3] u) p, (totalDx^[4] u) p] :=
  bivariateJet4Eval_apply u p

/-- Fifth-order jet coordinates `(x, t, u, u_x, u_t, u_{xx}, u_{xt}, u_{tt}, u_{xxx}, u_{xxxx},
u_{xxxxx})` of `u : ℝ × ℝ → ℝ` at `p = (x, t)`. -/
abbrev jet5Eval : (ℝ × ℝ → ℝ) → ℝ × ℝ → Fin 11 → ℝ := bivariateJet5Eval

/-- Definitional formula for `Papers.arxiv_2104_01427.jet5Eval`. -/
lemma jet5Eval_def (u : ℝ × ℝ → ℝ) :
    jet5Eval u = fun p ↦ ![p.1, p.2, u p, totalDx u p, totalDt u p,
      (totalDx^[2] u) p, totalDx (totalDt u) p, (totalDt^[2] u) p,
      (totalDx^[3] u) p, (totalDx^[4] u) p, (totalDx^[5] u) p] :=
  bivariateJet5Eval_def u

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.jet5Eval`. -/
lemma jet5Eval_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet5Eval u p = ![p.1, p.2, u p, totalDx u p, totalDt u p,
      (totalDx^[2] u) p, totalDx (totalDt u) p, (totalDt^[2] u) p,
      (totalDx^[3] u) p, (totalDx^[4] u) p, (totalDx^[5] u) p] :=
  bivariateJet5Eval_apply u p

/-- Fifth-order Euler–Lagrange variational operator $E_u[L](u)$ (`Definition 1`, `Eq. (39)`). -/
abbrev eulerOp5 : ((Fin 11 → ℝ) → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := bivariateEulerOp5

/-- Definitional formula for `Papers.arxiv_2104_01427.eulerOp5`. -/
lemma eulerOp5_def (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) :
    eulerOp5 L u = bivariateEulerOp5 L u := rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.eulerOp5`. -/
lemma eulerOp5_apply (L : (Fin 11 → ℝ) → ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 L u p = bivariateEulerOp5 L u p := rfl

/-- Total divergence Lagrangian $D_x \Psi_1 + D_t \Psi_2$ on fifth-order jet coordinates for
$\Psi_1(x, t, u, u_x, u_{xx}, u_{xxx}, u_{xxxx})$ and $\Psi_2(x, t, u, u_x, u_t)$ (`Eq. (40)`). -/
abbrev divLagrangian : ((Fin 7 → ℝ) → ℝ) → ((Fin 5 → ℝ) → ℝ) → (Fin 11 → ℝ) → ℝ :=
  bivariateDivLagrangian

/-- Definitional formula for `Papers.arxiv_2104_01427.divLagrangian`. -/
lemma divLagrangian_def (Ψ₁ : (Fin 7 → ℝ) → ℝ) (Ψ₂ : (Fin 5 → ℝ) → ℝ) :
    divLagrangian Ψ₁ Ψ₂ = bivariateDivLagrangian Ψ₁ Ψ₂ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.divLagrangian`. -/
lemma divLagrangian_apply (Ψ₁ : (Fin 7 → ℝ) → ℝ) (Ψ₂ : (Fin 5 → ℝ) → ℝ) (z : Fin 11 → ℝ) :
    divLagrangian Ψ₁ Ψ₂ z = bivariateDivLagrangian Ψ₁ Ψ₂ z := rfl

/-- Along any smooth function `u : ℝ × ℝ → ℝ`, `divLagrangian Ψ₁ Ψ₂` evaluates to the exact
spacetime divergence $D_x \Psi_1 + D_t \Psi_2$. -/
theorem divLagrangian_eval {Ψ₁ : (Fin 7 → ℝ) → ℝ} {Ψ₂ : (Fin 5 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hΨ₁ : ContDiff ℝ ∞ Ψ₁) (hΨ₂ : ContDiff ℝ ∞ Ψ₂) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    divLagrangian Ψ₁ Ψ₂ (jet5Eval u p) =
      totalDx (fun q ↦ Ψ₁ (jet4Eval u q)) p + totalDt (fun q ↦ Ψ₂ (jet2tEval u q)) p :=
  bivariateDivLagrangian_eval hΨ₁ hΨ₂ hu p

/-- **Variational null-Lagrangian theorem (`Eq. (40)` prose)**: for any smooth flux pair
$\Psi_1(x, t, u, u_x, u_{xx}, u_{xxx}, u_{xxxx})$ and $\Psi_2(x, t, u, u_x, u_t)$, the fifth-order
Euler–Lagrange operator $E_u$ annihilates the total divergence $D_x \Psi_1 + D_t \Psi_2$
identically along every smooth function `u : ℝ × ℝ → ℝ`. -/
theorem eulerOp5_divLagrangian_eq_zero {Ψ₁ : (Fin 7 → ℝ) → ℝ} {Ψ₂ : (Fin 5 → ℝ) → ℝ}
    {u : ℝ × ℝ → ℝ} (hΨ₁ : ContDiff ℝ ∞ Ψ₁) (hΨ₂ : ContDiff ℝ ∞ Ψ₂)
    (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    eulerOp5 (divLagrangian Ψ₁ Ψ₂) u p = 0 :=
  Variational.bivariateEulerOp5_bivariateDivLagrangian_eq_zero hΨ₁ hΨ₂ hu p

/-! ### 2. Coordinate Partial and Total Derivative Calculus -/

lemma jetPartial_const {n : ℕ} (i : Fin n) (c : ℝ) (z : Fin n → ℝ) :
    jetPartial i (fun _ ↦ c) z = 0 :=
  jetCoordPartial_const i c z

lemma jetPartial_coord {n : ℕ} (i k : Fin n) (z : Fin n → ℝ) :
    jetPartial i (fun w : Fin n → ℝ ↦ w k) z = if k = i then 1 else 0 :=
  jetCoordPartial_coord i k z

lemma jetPartial_add {n : ℕ} (i : Fin n) {F G : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    jetPartial i (fun w ↦ F w + G w) z = jetPartial i F z + jetPartial i G z :=
  jetCoordPartial_add i hF hG

lemma jetPartial_sub {n : ℕ} (i : Fin n) {F G : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    jetPartial i (fun w ↦ F w - G w) z = jetPartial i F z - jetPartial i G z := by
  rw [jetPartial_apply, ← Pi.sub_def, (hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv,
    sub_apply, jetPartial_apply, jetPartial_apply]

lemma jetPartial_neg {n : ℕ} (i : Fin n) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) :
    jetPartial i (fun w ↦ -F w) z = -jetPartial i F z := by
  rw [jetPartial_apply, ← Pi.neg_def, hF.hasFDerivAt.neg.fderiv,
    neg_apply, jetPartial_apply]

lemma jetPartial_smul {n : ℕ} (i : Fin n) (c : ℝ) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) :
    jetPartial i (fun w ↦ c * F w) z = c * jetPartial i F z :=
  jetCoordPartial_smul i c hF

lemma jetPartial_mul {n : ℕ} (i : Fin n) {F G : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    jetPartial i (fun w ↦ F w * G w) z = jetPartial i F z * G z + F z * jetPartial i G z :=
  jetCoordPartial_mul i hF hG

lemma jetPartial_pow {n : ℕ} (i : Fin n) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F z) (m : ℕ) :
    jetPartial i (fun w ↦ F w ^ m) z = (m : ℝ) * F z ^ (m - 1) * jetPartial i F z := by
  rw [jetPartial_apply, (hF.hasFDerivAt.pow m).fderiv, smul_apply, nsmul_eq_mul,
    smul_eq_mul, jetPartial_apply]

lemma jetPartial_comm {n : ℕ} (i j : Fin n) {F : (Fin n → ℝ) → ℝ} {z : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F z) :
    jetPartial i (jetPartial j F) z = jetPartial j (jetPartial i F) z :=
  jetCoordPartial_comm i j hF

lemma totalDx_const (c : ℝ) (p : ℝ × ℝ) : totalDx (fun _ ↦ c) p = 0 :=
  bivariateTotalFst_const c p

lemma totalDt_const (c : ℝ) (p : ℝ × ℝ) : totalDt (fun _ ↦ c) p = 0 :=
  bivariateTotalSnd_const c p

lemma totalDx_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    totalDx (fun q ↦ f q + g q) p = totalDx f p + totalDx g p :=
  bivariateTotalFst_add hf hg

lemma totalDt_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    totalDt (fun q ↦ f q + g q) p = totalDt f p + totalDt g p :=
  bivariateTotalSnd_add hf hg

lemma totalDx_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    totalDx (fun q ↦ f q - g q) p = totalDx f p - totalDx g p := by
  simp only [totalDx_apply]; exact deriv_sub hf hg

lemma totalDt_sub {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    totalDt (fun q ↦ f q - g q) p = totalDt f p - totalDt g p := by
  simp only [totalDt_apply]; exact deriv_sub hf hg

lemma totalDx_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    totalDx (fun q ↦ c * f q) p = c * totalDx f p :=
  bivariateTotalFst_smul c f p

lemma totalDt_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    totalDt (fun q ↦ c * f q) p = c * totalDt f p :=
  bivariateTotalSnd_smul c f p

lemma totalDx_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun y ↦ g (y, p.2)) p.1) :
    totalDx (fun q ↦ f q * g q) p = totalDx f p * g p + f p * totalDx g p := by
  simp only [totalDx_apply]; exact deriv_mul hf hg

lemma totalDt_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2)
    (hg : DifferentiableAt ℝ (fun s ↦ g (p.1, s)) p.2) :
    totalDt (fun q ↦ f q * g q) p = totalDt f p * g p + f p * totalDt g p := by
  simp only [totalDt_apply]; exact deriv_mul hf hg

lemma totalDx_pow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f (y, p.2)) p.1) (n : ℕ) :
    totalDx (fun q ↦ f q ^ n) p = (n : ℝ) * f p ^ (n - 1) * totalDx f p := by
  simp only [totalDx_apply]; exact deriv_fun_pow hf n

lemma totalDt_pow {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f (p.1, s)) p.2) (n : ℕ) :
    totalDt (fun q ↦ f q ^ n) p = (n : ℝ) * f p ^ (n - 1) * totalDt f p := by
  simp only [totalDt_apply]; exact deriv_fun_pow hf n

lemma totalDx_iterate_zero (k : ℕ) :
    totalDx^[k] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact funext (totalDx_const 0)

lemma totalDt_iterate_zero (k : ℕ) :
    totalDt^[k] (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact funext (totalDt_const 0)

lemma totalDx_iterate_const_mul {k : ℕ} (c : ℝ) (f : ℝ × ℝ → ℝ) :
    totalDx^[k] (fun q ↦ c * f q) = fun q ↦ c * (totalDx^[k] f) q := by
  induction k with
  | zero => rfl
  | succ k ih => ext q; simp only [Function.iterate_succ_apply', ih, totalDx_const_mul]

lemma totalDx_totalDt_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    totalDx (totalDt f) p = totalDt (totalDx f) p :=
  bivariateTotalFst_bivariateTotalSnd_comm hf p

lemma contDiff_totalDx_iterate_nat :
    ∀ {k n : ℕ} {f : ℝ × ℝ → ℝ}, ContDiff ℝ (n + k) f → ContDiff ℝ n (totalDx^[k] f)
  | 0, _, _, hf => hf
  | k + 1, n, f, hf => by
    have hf' : ContDiff ℝ ((n + 1) + k) f := by
      convert hf using 1
      norm_cast; omega
    have hg : ContDiff ℝ (n + 1) (totalDx^[k] f) := contDiff_totalDx_iterate_nat hf'
    rw [Function.iterate_succ_apply']
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    have hev : totalDx (totalDx^[k] f) =ᶠ[𝓝 p] fun q ↦ fderiv ℝ (totalDx^[k] f) q (1, 0) := by
      filter_upwards [(hg.contDiffAt (x := p)).eventually (by simp)] with q hq
      rw [totalDx_apply]
      exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.1
        (HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2))).deriv
    exact ((hg.contDiffAt.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq hev)

/-! ### 3. Bridges to `dxIter`, `dt`, `nlgkResidual`, and `IsNlgkSolution` -/

lemma totalDx_eq_dxIter (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : totalDx F p = dxIter 1 F p := by
  rw [totalDx_apply, dxIter_one]

lemma totalDx_iterate_eq_dxIter (k : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (totalDx^[k] F) p = dxIter k F p := by
  rw [bivariateTotalFst_iterate_apply, dxIter_apply]

lemma totalDx_dxIter (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    totalDx (dxIter k u) p = dxIter (k + 1) u p := by
  rw [totalDx_eq_dxIter, dxIter_one, ← dxIter_succ]

lemma totalDt_eq_dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : totalDt F p = dt F p := by
  rw [totalDt_apply, dt_apply]

lemma jet2tEval_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet2tEval u p = ![p.1, p.2, u p, dxIter 1 u p, dt u p] := by
  rw [jet2tEval_apply, totalDx_eq_dxIter, totalDt_eq_dt]

lemma jet4Eval_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet4Eval u p = ![p.1, p.2, u p, dxIter 1 u p, dxIter 2 u p, dxIter 3 u p, dxIter 4 u p] := by
  rw [jet4Eval_apply, totalDx_eq_dxIter, totalDx_iterate_eq_dxIter,
    totalDx_iterate_eq_dxIter, totalDx_iterate_eq_dxIter]

lemma jet5Eval_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jet5Eval u p = ![p.1, p.2, u p, dxIter 1 u p, dt u p, dxIter 2 u p,
      totalDx (dt u) p, (totalDt^[2] u) p, dxIter 3 u p, dxIter 4 u p, dxIter 5 u p] := by
  have hdt : totalDt u = dt u := funext (totalDt_eq_dt u)
  rw [jet5Eval_apply, totalDx_eq_dxIter, hdt, totalDx_iterate_eq_dxIter,
    totalDx_iterate_eq_dxIter, totalDx_iterate_eq_dxIter, totalDx_iterate_eq_dxIter]

lemma totalDx_const_mul_u_pow {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hd0 : DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1) (c : ℝ) (n : ℕ) :
    totalDx (fun q ↦ c * u q ^ n) p = c * (n : ℝ) * u p ^ (n - 1) * dxIter 1 u p := by
  rw [totalDx_const_mul, totalDx_pow hd0 n, totalDx_eq_dxIter]; ring

lemma totalDx_const_mul_dxIter_sq {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {k : ℕ}
    (hdk : DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1) (c : ℝ) :
    totalDx (fun q ↦ c * dxIter k u q ^ 2) p = 2 * c * dxIter k u p * dxIter (k + 1) u p := by
  rw [totalDx_const_mul, totalDx_pow hdk 2, totalDx_dxIter]; norm_num; ring

lemma totalDx_const_mul_dxIter_mul {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {j k : ℕ}
    (hdj : DifferentiableAt ℝ (fun y ↦ dxIter j u (y, p.2)) p.1)
    (hdk : DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1) (c : ℝ) :
    totalDx (fun q ↦ c * dxIter j u q * dxIter k u q) p =
      c * (dxIter (j + 1) u p * dxIter k u p + dxIter j u p * dxIter (k + 1) u p) := by
  rw [totalDx_mul (hdj.const_mul c) hdk, totalDx_const_mul, totalDx_dxIter, totalDx_dxIter]; ring

lemma totalDx_const_mul_u_mul_dxIter {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {k : ℕ}
    (hd0 : DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1)
    (hdk : DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1) (c : ℝ) :
    totalDx (fun q ↦ c * u q * dxIter k u q) p =
      c * (dxIter 1 u p * dxIter k u p + u p * dxIter (k + 1) u p) := by
  rw [totalDx_mul (hd0.const_mul c) hdk, totalDx_const_mul, totalDx_dxIter, totalDx_eq_dxIter]; ring

lemma nlgkResidual_eq_total (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkResidual a lam al mu be u p =
      totalDt u p + a * totalDx u p + lam * u p * totalDx u p - al * u p ^ 2 * totalDx u p +
        mu * (totalDx^[3] u) p + be * (totalDx^[5] u) p := by
  rw [nlgkResidual_apply, totalDt_eq_dt, totalDx_eq_dxIter,
    totalDx_iterate_eq_dxIter 3, totalDx_iterate_eq_dxIter 5]

lemma IsNlgkSolutionOn.differentiableAt_dxIter_slice {a lam al mu be : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} (hsol : IsNlgkSolutionOn a lam al mu be S u) {p : ℝ × ℝ} (hp : p ∈ S)
    {k : ℕ} (hk : k ≤ 4) :
    DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1 := by
  have hu : UniqueDiffOn ℝ (insert p.1 Set.univ) := by
    rw [Set.insert_eq_of_mem (Set.mem_univ p.1)]; exact uniqueDiffOn_univ
  simpa only [dxIter_apply, iteratedDerivWithin_univ, differentiableWithinAt_univ] using
    (hsol.2.1 p hp).contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast (by omega : k < 5) : (k : WithTop ℕ∞) < 5) hu

lemma IsNlgkSolution.differentiableAt_dxIter_slice {a lam al mu be : ℝ} {u : ℝ × ℝ → ℝ}
    (hsol : IsNlgkSolution a lam al mu be u) (p : ℝ × ℝ) {k : ℕ} (hk : k ≤ 4) :
    DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1 :=
  (hsol.isNlgkSolutionOn Set.univ).differentiableAt_dxIter_slice (Set.mem_univ p) hk

theorem IsNlgkSolutionOn.total_residual_eq_zero {a lam al mu be : ℝ} {S : Set (ℝ × ℝ)}
    {u : ℝ × ℝ → ℝ} (hsol : IsNlgkSolutionOn a lam al mu be S u) {p : ℝ × ℝ} (hp : p ∈ S) :
    totalDt u p + a * totalDx u p + lam * u p * totalDx u p - al * u p ^ 2 * totalDx u p +
      mu * (totalDx^[3] u) p + be * (totalDx^[5] u) p = 0 := by
  rw [← nlgkResidual_eq_total]; exact hsol.2.2 p hp

theorem IsNlgkSolution.total_residual_eq_zero {a lam al mu be : ℝ} {u : ℝ × ℝ → ℝ}
    (hsol : IsNlgkSolution a lam al mu be u) (p : ℝ × ℝ) :
    totalDt u p + a * totalDx u p + lam * u p * totalDx u p - al * u p ^ 2 * totalDx u p +
      mu * (totalDx^[3] u) p + be * (totalDx^[5] u) p = 0 :=
  (hsol.isNlgkSolutionOn Set.univ).total_residual_eq_zero (Set.mem_univ p)

/-! ### 4. Euler–Lagrange Algebra and Degree $\le 2$ Polynomial Unfolding -/

lemma eulerOp5_const (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun _ ↦ c) u p = 0 :=
  bivariateEulerOp5_const c u p

lemma eulerOp5_smul (c : ℝ) {L : (Fin 11 → ℝ) → ℝ} (hL : Differentiable ℝ L)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z ↦ c * L z) u p = c * eulerOp5 L u p :=
  bivariateEulerOp5_smul c hL u p

lemma eulerOp5_neg {L : (Fin 11 → ℝ) → ℝ} (hL : Differentiable ℝ L)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z ↦ -L z) u p = -eulerOp5 L u p := by
  simpa using eulerOp5_smul (-1) hL u p

lemma eulerOp5_add {L₁ L₂ : (Fin 11 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hL₁ : ContDiff ℝ ∞ L₁) (hL₂ : ContDiff ℝ ∞ L₂) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    eulerOp5 (fun z ↦ L₁ z + L₂ z) u p = eulerOp5 L₁ u p + eulerOp5 L₂ u p :=
  bivariateEulerOp5_add hL₁ hL₂ hu p

lemma eulerOp5_sub {L₁ L₂ : (Fin 11 → ℝ) → ℝ} {u : ℝ × ℝ → ℝ}
    (hL₁ : ContDiff ℝ ∞ L₁) (hL₂ : ContDiff ℝ ∞ L₂) (hu : ContDiff ℝ ∞ u) (p : ℝ × ℝ) :
    eulerOp5 (fun z ↦ L₁ z - L₂ z) u p = eulerOp5 L₁ u p - eulerOp5 L₂ u p := by
  have hneg : ContDiff ℝ ∞ (fun z ↦ -L₂ z) := hL₂.neg
  have heq : (fun z ↦ L₁ z - L₂ z) = fun z ↦ L₁ z + (-L₂ z) := by ext z; ring
  rw [heq, eulerOp5_add hL₁ hneg hu p, eulerOp5_neg (hL₂.differentiable (by simp)) u p]; ring

private lemma jetPartial_coord_sq (i k : Fin 11) (z : Fin 11 → ℝ) :
    jetPartial i (fun w : Fin 11 → ℝ ↦ w k ^ 2) z = if k = i then 2 * z k else 0 := by
  have hd : DifferentiableAt ℝ (fun w : Fin 11 → ℝ ↦ w k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) k).differentiableAt
  rw [jetPartial_pow i hd 2, jetPartial_coord i k z]
  split_ifs <;> ring

private lemma jetPartial_coord_mul_coord (i j k : Fin 11) (hjk : j ≠ k) (z : Fin 11 → ℝ) :
    jetPartial i (fun w : Fin 11 → ℝ ↦ w j * w k) z =
      if j = i then z k else if k = i then z j else 0 := by
  have hdj : DifferentiableAt ℝ (fun w : Fin 11 → ℝ ↦ w j) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) j).differentiableAt
  have hdk : DifferentiableAt ℝ (fun w : Fin 11 → ℝ ↦ w k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) k).differentiableAt
  rw [jetPartial_mul i hdj hdk, jetPartial_coord i j z, jetPartial_coord i k z]
  split_ifs with h1 h2
  · exact absurd (h1.trans h2.symm) hjk
  · ring
  · ring
  · ring

lemma eulerOp5_coord (k : Fin 11) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z k) u p = if k = 2 then 1 else 0 := by
  have hc (i : Fin 11) :
      (fun q ↦ jetCoordPartial i (fun z : Fin 11 → ℝ ↦ z k) (bivariateJet5Eval u q)) =
        fun _ ↦ (if k = i then (1 : ℝ) else 0) :=
    funext fun q ↦ jetCoordPartial_coord i k (bivariateJet5Eval u q)
  have hdt0 : ∀ c : ℝ, bivariateTotalSnd (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := fun c ↦
    funext (bivariateTotalSnd_const c)
  have hdx0 : ∀ c : ℝ, bivariateTotalFst (fun _ : ℝ × ℝ ↦ c) = fun _ ↦ 0 := fun c ↦
    funext (bivariateTotalFst_const c)
  have hdx_it0 : ∀ (m : ℕ) (c : ℝ),
      (bivariateTotalFst^[m + 1] (fun _ : ℝ × ℝ ↦ c)) = fun _ ↦ 0 := fun m c ↦ by
    rw [Function.iterate_succ_apply, hdx0 c, totalDx_iterate_zero]
  have hdt_it0 : ∀ (m : ℕ) (c : ℝ),
      (bivariateTotalSnd^[m + 1] (fun _ : ℝ × ℝ ↦ c)) = fun _ ↦ 0 := fun m c ↦ by
    rw [Function.iterate_succ_apply, hdt0 c, totalDt_iterate_zero]
  rw [eulerOp5_apply, bivariateEulerOp5_apply, jetCoordPartial_coord 2 k (bivariateJet5Eval u p),
    hc 3, hc 4, hc 5, hc 6, hc 7, hc 8, hc 9, hc 10]
  simp only [bivariateTotalFst_const, bivariateTotalSnd_const, hdt0, hdx_it0, hdt_it0,
    sub_zero, add_zero]

lemma eulerOp5_u_sq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 ^ 2) u p = 2 * u p := by
  have hd : Differentiable ℝ (fun z : Fin 11 → ℝ ↦ (1 / 2 : ℝ) * (z 2 * z 2)) := by fun_prop
  have heq : (fun z : Fin 11 → ℝ ↦ z 2 ^ 2) =
      fun z ↦ (2 : ℝ) * ((1 / 2 : ℝ) * (z 2 * z 2)) := by ext z; ring
  rw [heq, eulerOp5_smul 2 hd u p, eulerOp5_apply, bivariateEulerOp5_half_sq_eq]

private lemma totalDx_zero_fun : totalDx (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  funext (bivariateTotalFst_const 0)

private lemma totalDt_zero_fun : totalDt (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
  funext (bivariateTotalSnd_const 0)

private lemma eulerOp5_coord_sq_eq (k : Fin 11) {g : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hg : ∀ u q, g u q = bivariateJet5Eval u q k) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z k ^ 2) u p =
      (if k = 2 then 2 * g u p else 0) -
        (if k = 3 then totalDx (fun q ↦ 2 * g u q) p else 0) -
        (if k = 4 then totalDt (fun q ↦ 2 * g u q) p else 0) +
        (if k = 5 then (totalDx^[2] fun q ↦ 2 * g u q) p else 0) +
        (if k = 6 then totalDx (totalDt fun q ↦ 2 * g u q) p else 0) +
        (if k = 7 then (totalDt^[2] fun q ↦ 2 * g u q) p else 0) -
        (if k = 8 then (totalDx^[3] fun q ↦ 2 * g u q) p else 0) +
        (if k = 9 then (totalDx^[4] fun q ↦ 2 * g u q) p else 0) -
        (if k = 10 then (totalDx^[5] fun q ↦ 2 * g u q) p else 0) := by
  have hp : ∀ (i : Fin 11),
      (fun q ↦ jetCoordPartial i (fun w : Fin 11 → ℝ ↦ w k ^ 2) (bivariateJet5Eval u q)) =
        fun q ↦ if k = i then 2 * g u q else 0 := fun i ↦ funext fun q ↦ by
    change jetPartial i (fun w : Fin 11 → ℝ ↦ w k ^ 2) (bivariateJet5Eval u q) = _
    rw [jetPartial_coord_sq, hg]
  have h2 := congrFun (hp 2) p
  rw [eulerOp5_apply, bivariateEulerOp5_apply, h2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9,
    hp 10]
  have hf1 : ∀ (i : Fin 11),
      bivariateTotalFst (fun q ↦ if k = i then 2 * g u q else 0) p =
        if k = i then totalDx (fun q ↦ 2 * g u q) p else 0 := fun i ↦ by
    by_cases h : k = i
    · simp [h]
    · simp only [h, ↓reduceIte]; exact totalDx_const 0 p
  have hf2 : ∀ (i : Fin 11),
      bivariateTotalSnd (fun q ↦ if k = i then 2 * g u q else 0) p =
        if k = i then totalDt (fun q ↦ 2 * g u q) p else 0 := fun i ↦ by
    by_cases h : k = i
    · simp [h]
    · simp only [h, ↓reduceIte]; exact totalDt_const 0 p
  have hf6 : bivariateTotalFst (bivariateTotalSnd (fun q ↦ if k = 6 then 2 * g u q else 0)) p =
      if k = 6 then totalDx (totalDt fun q ↦ 2 * g u q) p else 0 := by
    by_cases h : k = 6
    · simp [h]
    · simp only [h, ↓reduceIte]
      change totalDx (totalDt (fun _ : ℝ × ℝ ↦ (0 : ℝ))) p = 0
      rw [totalDt_zero_fun, totalDx_const]
  have hfx : ∀ (m : ℕ) (i : Fin 11),
      (bivariateTotalFst^[m] (fun q ↦ if k = i then 2 * g u q else 0)) p =
        if k = i then (totalDx^[m] fun q ↦ 2 * g u q) p else 0 := fun m i ↦ by
    by_cases h : k = i
    · simp [h]
    · simp only [h, ↓reduceIte]; rw [totalDx_iterate_zero]
  have hft : ∀ (m : ℕ) (i : Fin 11),
      (bivariateTotalSnd^[m] (fun q ↦ if k = i then 2 * g u q else 0)) p =
        if k = i then (totalDt^[m] fun q ↦ 2 * g u q) p else 0 := fun m i ↦ by
    by_cases h : k = i
    · simp [h]
    · simp only [h, ↓reduceIte]; rw [totalDt_iterate_zero]
  rw [hf1 3, hf2 4, hfx 2 5, hf6, hft 2 7, hfx 3 8, hfx 4 9, hfx 5 10]

lemma eulerOp5_ux_sq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 3 ^ 2) u p = -2 * dxIter 2 u p := by
  rw [eulerOp5_coord_sq_eq 3 (g := fun u q ↦ totalDx u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hu1 : totalDx u = dxIter 1 u := funext (totalDx_eq_dxIter u)
  rw [totalDx_const_mul, hu1, totalDx_dxIter]
  ring

lemma eulerOp5_ut_sq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 4 ^ 2) u p = -2 * (totalDt^[2] u) p := by
  rw [eulerOp5_coord_sq_eq 4 (g := fun u q ↦ totalDt u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  rw [totalDt_const_mul, show (totalDt^[2] u) p = totalDt (totalDt u) p from rfl]
  ring

lemma eulerOp5_uxx_sq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 5 ^ 2) u p = 2 * dxIter 4 u p := by
  rw [eulerOp5_coord_sq_eq 5 (g := fun u q ↦ (totalDx^[2] u) q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hu2 : totalDx^[2] u = dxIter 2 u := funext (totalDx_iterate_eq_dxIter 2 u)
  have hu3 : totalDx (dxIter 2 u) = dxIter 3 u := funext (totalDx_dxIter 2 u)
  rw [totalDx_iterate_const_mul]
  dsimp only
  rw [hu2, Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_zero_apply, hu3, totalDx_dxIter]
  ring

private lemma eulerOp5_coord_mul_coord_eq {j k : Fin 11} (hjk : j ≠ k)
    {g₁ g₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hg₁ : ∀ u q, g₁ u q = bivariateJet5Eval u q k)
    (hg₂ : ∀ u q, g₂ u q = bivariateJet5Eval u q j)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z j * z k) u p =
      ((if j = 2 then g₁ u p else if k = 2 then g₂ u p else 0) -
        (if j = 3 then totalDx (g₁ u) p else if k = 3 then totalDx (g₂ u) p else 0) -
        (if j = 4 then totalDt (g₁ u) p else if k = 4 then totalDt (g₂ u) p else 0) +
        (if j = 5 then (totalDx^[2] (g₁ u)) p
          else if k = 5 then (totalDx^[2] (g₂ u)) p else 0) +
        (if j = 6 then totalDx (totalDt (g₁ u)) p
          else if k = 6 then totalDx (totalDt (g₂ u)) p else 0) +
        (if j = 7 then (totalDt^[2] (g₁ u)) p
          else if k = 7 then (totalDt^[2] (g₂ u)) p else 0) -
        (if j = 8 then (totalDx^[3] (g₁ u)) p
          else if k = 8 then (totalDx^[3] (g₂ u)) p else 0) +
        (if j = 9 then (totalDx^[4] (g₁ u)) p
          else if k = 9 then (totalDx^[4] (g₂ u)) p else 0) -
        (if j = 10 then (totalDx^[5] (g₁ u)) p
          else if k = 10 then (totalDx^[5] (g₂ u)) p else 0)) := by
  have hp : ∀ (i : Fin 11),
      (fun q ↦ jetCoordPartial i (fun w : Fin 11 → ℝ ↦ w j * w k) (bivariateJet5Eval u q)) =
        fun q ↦ if j = i then g₁ u q else if k = i then g₂ u q else 0 :=
    fun i ↦ funext fun q ↦ by
    change jetPartial i (fun w : Fin 11 → ℝ ↦ w j * w k) (bivariateJet5Eval u q) = _
    rw [jetPartial_coord_mul_coord _ j k hjk, hg₁, hg₂]
  have h2 := congrFun (hp 2) p
  rw [eulerOp5_apply, bivariateEulerOp5_apply, h2, hp 3, hp 4, hp 5, hp 6, hp 7, hp 8, hp 9,
    hp 10]
  have hf1 : ∀ (i : Fin 11),
      bivariateTotalFst (fun q ↦ if j = i then g₁ u q else if k = i then g₂ u q else 0) p =
        if j = i then totalDx (g₁ u) p else if k = i then totalDx (g₂ u) p else 0 := fun i ↦ by
    by_cases h1 : j = i <;> by_cases h2 : k = i <;>
      simp only [h1, h2, ↓reduceIte]
    · exact totalDx_const 0 p
  have hf2 : ∀ (i : Fin 11),
      bivariateTotalSnd (fun q ↦ if j = i then g₁ u q else if k = i then g₂ u q else 0) p =
        if j = i then totalDt (g₁ u) p else if k = i then totalDt (g₂ u) p else 0 := fun i ↦ by
    by_cases h1 : j = i <;> by_cases h2 : k = i <;>
      simp only [h1, h2, ↓reduceIte]
    · exact totalDt_const 0 p
  have hf6 : bivariateTotalFst
      (bivariateTotalSnd (fun q ↦ if j = 6 then g₁ u q else if k = 6 then g₂ u q else 0)) p =
      if j = 6 then totalDx (totalDt (g₁ u)) p
        else if k = 6 then totalDx (totalDt (g₂ u)) p else 0 := by
    by_cases h1 : j = 6 <;> by_cases h2 : k = 6 <;>
      simp only [h1, h2, ↓reduceIte]
    · change totalDx (totalDt (fun _ : ℝ × ℝ ↦ (0 : ℝ))) p = 0
      rw [totalDt_zero_fun, totalDx_const]
  have hfx : ∀ (m : ℕ) (i : Fin 11),
      (bivariateTotalFst^[m] (fun q ↦ if j = i then g₁ u q else if k = i then g₂ u q else 0)) p =
        if j = i then (totalDx^[m] (g₁ u)) p
          else if k = i then (totalDx^[m] (g₂ u)) p else 0 := fun m i ↦ by
    by_cases h1 : j = i <;> by_cases h2 : k = i <;>
      simp only [h1, h2, ↓reduceIte]
    · rw [totalDx_iterate_zero]
  have hft : ∀ (m : ℕ) (i : Fin 11),
      (bivariateTotalSnd^[m] (fun q ↦ if j = i then g₁ u q else if k = i then g₂ u q else 0)) p =
        if j = i then (totalDt^[m] (g₁ u)) p
          else if k = i then (totalDt^[m] (g₂ u)) p else 0 := fun m i ↦ by
    by_cases h1 : j = i <;> by_cases h2 : k = i <;>
      simp only [h1, h2, ↓reduceIte]
    · rw [totalDt_iterate_zero]
  rw [hf1 3, hf2 4, hfx 2 5, hf6, hft 2 7, hfx 3 8, hfx 4 9, hfx 5 10]

lemma eulerOp5_u_mul_ux (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 3) u p = 0 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 3)
    (g₁ := fun u q ↦ totalDx u q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

lemma eulerOp5_u_mul_ut (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 4) u p = 0 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 4)
    (g₁ := fun u q ↦ totalDt u q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

lemma eulerOp5_u_mul_uxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 5) u p = 2 * dxIter 2 u p := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 5)
    (g₁ := fun u q ↦ (totalDx^[2] u) q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  rw [totalDx_iterate_eq_dxIter]
  ring

lemma eulerOp5_u_mul_uxxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 8) u p = 0 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 8)
    (g₁ := fun u q ↦ (totalDx^[3] u) q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

lemma eulerOp5_u_mul_uxxxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 9) u p = 2 * dxIter 4 u p := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 9)
    (g₁ := fun u q ↦ (totalDx^[4] u) q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  rw [totalDx_iterate_eq_dxIter]
  ring

lemma eulerOp5_u_mul_uxxxxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 2 * z 10) u p = 0 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (2 : Fin 11) ≠ 10)
    (g₁ := fun u q ↦ (totalDx^[5] u) q) (g₂ := fun u q ↦ u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

lemma eulerOp5_ux_mul_uxx (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 3 * z 5) u p = 0 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (3 : Fin 11) ≠ 5)
    (g₁ := fun u q ↦ (totalDx^[2] u) q) (g₂ := fun u q ↦ totalDx u q)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  rw [show totalDx (totalDx^[2] u) p = (totalDx^[3] u) p from
      congrFun (Function.iterate_succ_apply' totalDx 2 u).symm p,
    show (totalDx^[2] (totalDx u)) p = (totalDx^[3] u) p from
      congrFun (Function.iterate_succ_apply totalDx 2 u).symm p]
  ring

lemma eulerOp5_fst_mul_u (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 0 * z 2) u p = p.1 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (0 : Fin 11) ≠ 2)
    (g₁ := fun u q ↦ u q) (g₂ := fun _ q ↦ q.1)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

lemma eulerOp5_snd_mul_u (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerOp5 (fun z : Fin 11 → ℝ ↦ z 1 * z 2) u p = p.2 := by
  rw [eulerOp5_coord_mul_coord_eq (by decide : (1 : Fin 11) ≠ 2)
    (g₁ := fun u q ↦ u q) (g₂ := fun _ q ↦ q.2)
    (fun u q ↦ by simp [bivariateJet5Eval_apply])
    (fun u q ↦ by simp [bivariateJet5Eval_apply])]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

end Papers.arxiv_2104_01427

end
