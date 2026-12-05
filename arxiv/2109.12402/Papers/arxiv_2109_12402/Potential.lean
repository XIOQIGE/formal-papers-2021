module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Confining Potential, Phase-Space Derivatives, Transport PDE, and Poisson Potential

Formalization of the foundational analytic objects, partial differential equations, Poisson
potential representation, and smooth compactly supported test witnesses for Sanchit Chaturvedi and
Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- **Confining potential, Hamiltonian, and energy shells**:
  - `Papers.arxiv_2109_12402.confiningPotential`,
    `Papers.arxiv_2109_12402.confiningPotential_def`,
    `Papers.arxiv_2109_12402.confiningPotential_apply`,
    `Papers.arxiv_2109_12402.confiningPotential_neg`,
    `Papers.arxiv_2109_12402.confiningPotential_zero`,
    `Papers.arxiv_2109_12402.confiningPotential_nonneg`,
    `Papers.arxiv_2109_12402.half_sq_le_confiningPotential`,
    `Papers.arxiv_2109_12402.contDiff_confiningPotential`.
  - `Papers.arxiv_2109_12402.confiningPotentialDeriv`,
    `Papers.arxiv_2109_12402.confiningPotentialDeriv_def`,
    `Papers.arxiv_2109_12402.confiningPotentialDeriv_apply`,
    `Papers.arxiv_2109_12402.hasDerivAt_confiningPotential`,
    `Papers.arxiv_2109_12402.deriv_confiningPotential`,
    `Papers.arxiv_2109_12402.confiningPotentialDeriv_neg`,
    `Papers.arxiv_2109_12402.contDiff_confiningPotentialDeriv`.
  - `Papers.arxiv_2109_12402.hamiltonian`, `Papers.arxiv_2109_12402.hamiltonian_def`,
    `Papers.arxiv_2109_12402.hamiltonian_apply`, `Papers.arxiv_2109_12402.contDiff_hamiltonian`,
    `Papers.arxiv_2109_12402.hamiltonian_nonneg`, `Papers.arxiv_2109_12402.hamiltonian_pos_iff`,
    `Papers.arxiv_2109_12402.hamiltonian_neg_neg`.
  - `Papers.arxiv_2109_12402.energyShell`, `Papers.arxiv_2109_12402.energyShell_def`,
    `Papers.arxiv_2109_12402.mem_energyShell_iff`,
    `Papers.arxiv_2109_12402.abs_fst_le_of_mem_energyShell`,
    `Papers.arxiv_2109_12402.abs_snd_le_of_mem_energyShell`,
    `Papers.arxiv_2109_12402.isCompact_energyShell`.
- **Phase-space partial derivatives and $C^2$ norms**:
  - `Papers.arxiv_2109_12402.partialX`, `Papers.arxiv_2109_12402.partialX_def`,
    `Papers.arxiv_2109_12402.partialX_apply`, `Papers.arxiv_2109_12402.partialV`,
    `Papers.arxiv_2109_12402.partialV_def`, `Papers.arxiv_2109_12402.partialV_apply`.
  - `Papers.arxiv_2109_12402.partialDerivXY`,
    `Papers.arxiv_2109_12402.partialDerivXY_zero_zero`,
    `Papers.arxiv_2109_12402.partialDerivXY_succ_left`,
    `Papers.arxiv_2109_12402.partialDerivXY_zero_succ`,
    `Papers.arxiv_2109_12402.contDiff_partialDerivXY`.
  - `Papers.arxiv_2109_12402.c2PointwiseNorm`, `Papers.arxiv_2109_12402.c2PointwiseNorm_def`,
    `Papers.arxiv_2109_12402.c2SupNorm`, `Papers.arxiv_2109_12402.c2SupNorm_def`,
    `Papers.arxiv_2109_12402.c2PointwiseNorm_nonneg`,
    `Papers.arxiv_2109_12402.c2SupNorm_nonneg`,
    `Papers.arxiv_2109_12402.continuous_c2PointwiseNorm_of_contDiff`,
    `Papers.arxiv_2109_12402.bddAbove_c2PointwiseNorm_of_compactSupport`,
    `Papers.arxiv_2109_12402.c2PointwiseNorm_le_c2SupNorm`,
    `Papers.arxiv_2109_12402.abs_le_c2SupNorm`,
    `Papers.arxiv_2109_12402.c2PointwiseNorm_neg_parity`,
    `Papers.arxiv_2109_12402.c2SupNorm_neg_parity`.
- **Transport PDE, Vlasov--Poisson system, and Poisson potential**:
  - `Papers.arxiv_2109_12402.poissonBracket`, `Papers.arxiv_2109_12402.poissonBracket_def`,
    `Papers.arxiv_2109_12402.poissonBracket_apply`.
  - `Papers.arxiv_2109_12402.IsLinearTransportSolution`,
    `Papers.arxiv_2109_12402.isLinearTransportSolution_def`,
    `Papers.arxiv_2109_12402.IsLinearTransportSolution.contDiff`,
    `Papers.arxiv_2109_12402.IsLinearTransportSolution.pde_eq`,
    `Papers.arxiv_2109_12402.isLinearTransportSolution_zero`,
    `Papers.arxiv_2109_12402.isLinearTransportSolution_neg_parity`,
    `Papers.arxiv_2109_12402.isLinearTransportSolution_iff_poissonBracket`.
  - `Papers.arxiv_2109_12402.IsVlasovPoissonSolution`,
    `Papers.arxiv_2109_12402.isVlasovPoissonSolution_def`,
    `Papers.arxiv_2109_12402.isVlasovPoissonSolution_iff_poissonBracket`,
    `Papers.arxiv_2109_12402.isVlasovPoissonSolution_zero`.
  - `Papers.arxiv_2109_12402.poissonPotential`, `Papers.arxiv_2109_12402.poissonPotential_def`,
    `Papers.arxiv_2109_12402.poissonPotential_zero`,
    `Papers.arxiv_2109_12402.hasDerivAt_poissonPotential`,
    `Papers.arxiv_2109_12402.deriv_poissonPotential_zero`,
    `Papers.arxiv_2109_12402.hasDerivAt_deriv_poissonPotential`,
    `Papers.arxiv_2109_12402.poissonPotential_unique`,
    `Papers.arxiv_2109_12402.hasDerivAt_time_poissonPotential`,
    `Papers.arxiv_2109_12402.deriv_time_poissonPotential`.
- **Smooth compactly supported bump witnesses and sign discrepancy**:
  - `Papers.arxiv_2109_12402.annularEnergyBump`,
    `Papers.arxiv_2109_12402.annularEnergyBump_def`,
    `Papers.arxiv_2109_12402.contDiff_annularEnergyBump`,
    `Papers.arxiv_2109_12402.annularEnergyBump_nonneg`,
    `Papers.arxiv_2109_12402.annularEnergyBump_eval_pos`,
    `Papers.arxiv_2109_12402.hasCompactSupport_annularEnergyBump`,
    `Papers.arxiv_2109_12402.support_annularEnergyBump_subset_energyShell`.
  - `Papers.arxiv_2109_12402.firstQuadrantBump`,
    `Papers.arxiv_2109_12402.firstQuadrantBump_def`,
    `Papers.arxiv_2109_12402.contDiff_firstQuadrantBump`,
    `Papers.arxiv_2109_12402.firstQuadrantBump_nonneg`,
    `Papers.arxiv_2109_12402.firstQuadrantBump_eval_pos`,
    `Papers.arxiv_2109_12402.hasCompactSupport_firstQuadrantBump`,
    `Papers.arxiv_2109_12402.firstQuadrantBump_zero_left`,
    `Papers.arxiv_2109_12402.support_firstQuadrantBump_subset`,
    `Papers.arxiv_2109_12402.lem_phi_t_sign_discrepancy_at_zero`.

## Source correspondence

- `Glassey.VP.210924.tex` (Eq. (1.1), Theorem 1.1, Eq. (1.2), Eq. (2.1), Eq. (2.2), Eq. (2.3),
  Section 3, Lemma 5.1):
  - Confining potential $\Phi_\varepsilon(x) = \frac{x^2}{2} + \frac{\varepsilon x^4}{2}$
    (lines 231, 359): `Papers.arxiv_2109_12402.confiningPotential`,
    `Papers.arxiv_2109_12402.confiningPotentialDeriv`.
  - Linear transport equation Eq. (1.1) (line 222) and $C^2$ norm in Theorem 1.1 (line 238):
    `Papers.arxiv_2109_12402.partialDerivXY`,
    `Papers.arxiv_2109_12402.c2PointwiseNorm`,
    `Papers.arxiv_2109_12402.c2SupNorm`, `Papers.arxiv_2109_12402.IsLinearTransportSolution`.
  - Poisson potential Eq. (1.2) (line 241): `Papers.arxiv_2109_12402.poissonPotential`,
    `Papers.arxiv_2109_12402.poissonPotential_unique`.
  - Vlasov--Poisson system Eq. (2.1), Poisson bracket Eq. (2.2), and Hamiltonian Eq. (2.3)
    (lines 320–332, 359): `Papers.arxiv_2109_12402.hamiltonian`,
    `Papers.arxiv_2109_12402.energyShell`, `Papers.arxiv_2109_12402.poissonBracket`,
    `Papers.arxiv_2109_12402.IsVlasovPoissonSolution`.
  - Time-derivative formula for the Poisson potential (Lemma 5.1, lines 519–530):
    `Papers.arxiv_2109_12402.hasDerivAt_time_poissonPotential`,
    `Papers.arxiv_2109_12402.deriv_time_poissonPotential`.

## Formalization Notes

- **Sign discrepancy in Lemma 5.1 (`Glassey.VP.210924.tex` lines 519–530)**:
  From Eq. (1.1), $\partial_t f = -v \partial_x f + \Phi_\varepsilon'(x) \partial_v f$,
  so $\partial_t \int_{\mathbb{R}} f\, dv = -\int_{\mathbb{R}} v \partial_x f\, dv$. Integrating
  twice in $x$ under Eq. (1.2) ($\partial_{xx}^2 \varphi = \int_{\mathbb{R}} f\, dv$,
  $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$) yields
  $\partial_t \varphi(t, x') = -\int_0^{x'} \int_{\mathbb{R}} v [f(t, y, v) - f(t, 0, v)]\, dv\, dy$
  (`Papers.arxiv_2109_12402.hasDerivAt_time_poissonPotential`), carrying an overall minus sign
  opposite to the formula displayed in Lemma 5.1. At $t = 0$, $x' = 2$, and $\varepsilon = 1/10$
  for any smooth compactly supported transport solution with initial datum `firstQuadrantBump`,
  `Papers.arxiv_2109_12402.lem_phi_t_sign_discrepancy_at_zero` shows $\partial_t \varphi(0, 2) < 0$
  while the unsigned integral is strictly positive.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2109_12402

/-! ### 1. Confining Potential, Derivative, Hamiltonian, and Energy Shell -/

section PotentialAndHamiltonian

/-- External confining potential $\Phi_\varepsilon(x) = \frac{x^2}{2} + \frac{\varepsilon x^4}{2}$.
-/
def confiningPotential (ε x : ℝ) : ℝ := x ^ 2 / 2 + ε * x ^ 4 / 2

/-- Definitional unfolding of `confiningPotential`. -/
theorem confiningPotential_def (ε x : ℝ) :
    confiningPotential ε x = x ^ 2 / 2 + ε * x ^ 4 / 2 := rfl

@[simp, grind =]
theorem confiningPotential_apply (ε x : ℝ) :
    confiningPotential ε x = x ^ 2 / 2 + ε * x ^ 4 / 2 := rfl

/-- Evenness of the confining potential: $\Phi_\varepsilon(-x) = \Phi_\varepsilon(x)$. -/
theorem confiningPotential_neg (ε x : ℝ) :
    confiningPotential ε (-x) = confiningPotential ε x := by
  simp only [confiningPotential_apply]
  ring

/-- Value of the confining potential at the origin: $\Phi_\varepsilon(0) = 0$. -/
theorem confiningPotential_zero (ε : ℝ) : confiningPotential ε 0 = 0 := by
  simp

/-- Nonnegativity of $\Phi_\varepsilon$ when $\varepsilon \ge 0$. -/
theorem confiningPotential_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ confiningPotential ε x := by
  rw [confiningPotential_apply]
  positivity

/-- Quadratic lower bound $\frac{x^2}{2} \le \Phi_\varepsilon(x)$ when $\varepsilon \ge 0$. -/
theorem half_sq_le_confiningPotential {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    x ^ 2 / 2 ≤ confiningPotential ε x := by
  rw [confiningPotential_apply]
  linarith [show 0 ≤ ε * x ^ 4 / 2 by positivity]

/-- Smoothness (and real-analyticity) of $\Phi_\varepsilon$ at every order $n$. -/
theorem contDiff_confiningPotential (ε : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (confiningPotential ε) := by
  change ContDiff ℝ n (fun x : ℝ ↦ x ^ 2 / 2 + ε * x ^ 4 / 2)
  fun_prop

/-- Spatial derivative $\Phi_\varepsilon'(x) = x + 2\varepsilon x^3$ of the confining potential. -/
def confiningPotentialDeriv (ε x : ℝ) : ℝ := x + 2 * ε * x ^ 3

/-- Definitional unfolding of `confiningPotentialDeriv`. -/
theorem confiningPotentialDeriv_def (ε x : ℝ) :
    confiningPotentialDeriv ε x = x + 2 * ε * x ^ 3 := rfl

@[simp, grind =]
theorem confiningPotentialDeriv_apply (ε x : ℝ) :
    confiningPotentialDeriv ε x = x + 2 * ε * x ^ 3 := rfl

/-- Exact derivative of $\Phi_\varepsilon$ at $x$. -/
theorem hasDerivAt_confiningPotential (ε x : ℝ) :
    HasDerivAt (confiningPotential ε) (confiningPotentialDeriv ε x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) ((2 * x ^ 1) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ ε * y ^ 4 / 2) ((ε * (4 * x ^ 3)) / 2) x :=
    ((hasDerivAt_pow 4 x).const_mul ε).div_const 2
  have hsum := h1.add h2
  convert hsum using 1
  · ext y
    simp
  · rw [confiningPotentialDeriv_apply]
    ring

/-- Derivative formula `deriv (confiningPotential ε) x = confiningPotentialDeriv ε x`. -/
theorem deriv_confiningPotential (ε x : ℝ) :
    deriv (confiningPotential ε) x = confiningPotentialDeriv ε x :=
  (hasDerivAt_confiningPotential ε x).deriv

/-- Oddness of $\Phi_\varepsilon'$: $\Phi_\varepsilon'(-x) = -\Phi_\varepsilon'(x)$. -/
theorem confiningPotentialDeriv_neg (ε x : ℝ) :
    confiningPotentialDeriv ε (-x) = -confiningPotentialDeriv ε x := by
  simp only [confiningPotentialDeriv_apply]
  ring

/-- Smoothness (and real-analyticity) of $\Phi_\varepsilon'$ at every order $n$. -/
theorem contDiff_confiningPotentialDeriv (ε : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (confiningPotentialDeriv ε) := by
  change ContDiff ℝ n (fun x : ℝ ↦ x + 2 * ε * x ^ 3)
  fun_prop

/-- Particle Hamiltonian $H_\varepsilon(x, v) = \frac{v^2}{2} + \Phi_\varepsilon(x)$. -/
def hamiltonian (ε x v : ℝ) : ℝ := v ^ 2 / 2 + confiningPotential ε x

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def (ε x v : ℝ) :
    hamiltonian ε x v = v ^ 2 / 2 + confiningPotential ε x := rfl

@[simp, grind =]
theorem hamiltonian_apply (ε x v : ℝ) :
    hamiltonian ε x v = v ^ 2 / 2 + confiningPotential ε x := rfl

/-- Smoothness (and real-analyticity) of $(x, v) \mapsto H_\varepsilon(x, v)$ at every order $n$.
-/
theorem contDiff_hamiltonian (ε : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 + confiningPotential ε p.1)
  exact (contDiff_snd.pow 2 |>.div_const 2).add
    ((contDiff_confiningPotential ε).comp contDiff_fst)

/-- Nonnegativity of $H_\varepsilon(x, v)$ when $\varepsilon \ge 0$. -/
theorem hamiltonian_nonneg {ε : ℝ} (hε : 0 ≤ ε) (x v : ℝ) :
    0 ≤ hamiltonian ε x v := by
  rw [hamiltonian_apply]
  have hΦ := confiningPotential_nonneg hε x
  positivity

/-- Strict positivity characterization $H_\varepsilon(x, v) > 0 \iff (x, v) \ne (0, 0)$ when
$\varepsilon \ge 0$. -/
theorem hamiltonian_pos_iff {ε : ℝ} (hε : 0 ≤ ε) (x v : ℝ) :
    0 < hamiltonian ε x v ↔ (x, v) ≠ (0, 0) := by
  constructor
  · intro hpos hzero
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzero
    simp at hpos
  · intro hne
    have hlow : v ^ 2 / 2 + x ^ 2 / 2 ≤ hamiltonian ε x v := by
      rw [hamiltonian_apply]
      linarith [half_sq_le_confiningPotential hε x]
    have hpos_sum : 0 < v ^ 2 / 2 + x ^ 2 / 2 := by
      rcases ne_or_eq x 0 with hx | rfl
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        positivity
      · have hv : v ≠ 0 := fun hv0 ↦ hne (Prod.ext rfl hv0)
        have : 0 < v ^ 2 := sq_pos_of_ne_zero hv
        positivity
    linarith

/-- Parity symmetry $H_\varepsilon(-x, -v) = H_\varepsilon(x, v)$. -/
theorem hamiltonian_neg_neg (ε x v : ℝ) :
    hamiltonian ε (-x) (-v) = hamiltonian ε x v := by
  simp only [hamiltonian_apply, confiningPotential_neg]
  ring

/-- Energy shell $\{ (x, v) \in \mathbb{R}^2 : c_s \le H_\varepsilon(x, v) \le c_s^{-1} \}$. -/
def energyShell (ε cₛ : ℝ) : Set (ℝ × ℝ) :=
  {p | cₛ ≤ hamiltonian ε p.1 p.2 ∧ hamiltonian ε p.1 p.2 ≤ cₛ⁻¹}

/-- Definitional unfolding of `energyShell`. -/
theorem energyShell_def (ε cₛ : ℝ) :
    energyShell ε cₛ = {p | cₛ ≤ hamiltonian ε p.1 p.2 ∧ hamiltonian ε p.1 p.2 ≤ cₛ⁻¹} := rfl

@[simp, grind =]
theorem mem_energyShell_iff (ε cₛ : ℝ) (p : ℝ × ℝ) :
    p ∈ energyShell ε cₛ ↔ cₛ ≤ hamiltonian ε p.1 p.2 ∧ hamiltonian ε p.1 p.2 ≤ cₛ⁻¹ :=
  Iff.rfl

/-- Spatial coordinate bound $|x| \le \sqrt{2 c_s^{-1}}$ on `energyShell ε cₛ` when
$\varepsilon \ge 0$. -/
theorem abs_fst_le_of_mem_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ}
    (hp : p ∈ energyShell ε cₛ) : |p.1| ≤ Real.sqrt (2 * cₛ⁻¹) := by
  rw [mem_energyShell_iff, hamiltonian_apply] at hp
  have hx2 : p.1 ^ 2 / 2 ≤ cₛ⁻¹ := by
    have hv : 0 ≤ p.2 ^ 2 / 2 := by positivity
    linarith [half_sq_le_confiningPotential hε p.1]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Velocity coordinate bound $|v| \le \sqrt{2 c_s^{-1}}$ on `energyShell ε cₛ` when
$\varepsilon \ge 0$. -/
theorem abs_snd_le_of_mem_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ}
    (hp : p ∈ energyShell ε cₛ) : |p.2| ≤ Real.sqrt (2 * cₛ⁻¹) := by
  rw [mem_energyShell_iff, hamiltonian_apply] at hp
  have hv2 : p.2 ^ 2 / 2 ≤ cₛ⁻¹ := by
    linarith [confiningPotential_nonneg hε p.1]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Compactness of `energyShell ε cₛ` for $\varepsilon \ge 0$ and $c_s > 0$. -/
theorem isCompact_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε) (_hc : 0 < cₛ) :
    IsCompact (energyShell ε cₛ) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) :=
    (contDiff_hamiltonian ε (n := ∞)).continuous
  have hclosed : IsClosed (energyShell ε cₛ) :=
    (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)
  let R : ℝ := Real.sqrt (2 * cₛ⁻¹)
  have hsub : energyShell ε cₛ ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_fst_le_of_mem_energyShell hε hp) (abs_snd_le_of_mem_energyShell hε hp)
  exact isCompact_closedBall (0 : ℝ × ℝ) R |>.of_isClosed_subset hclosed hsub

end PotentialAndHamiltonian

/-! ### 2. Phase-Space Partial Derivatives and $C^2$ Norms -/

section PartialDerivativesAndNorms

/-- Partial derivative in the first (spatial) coordinate: $\partial_x g(x, v)$. -/
def partialX (g : ℝ × ℝ → ℝ) (x v : ℝ) : ℝ := deriv (fun y ↦ g (y, v)) x

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialX g x v = deriv (fun y ↦ g (y, v)) x := rfl

@[simp, grind =]
theorem partialX_apply (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialX g x v = deriv (fun y ↦ g (y, v)) x := rfl

/-- Partial derivative in the second (velocity) coordinate: $\partial_v g(x, v)$. -/
def partialV (g : ℝ × ℝ → ℝ) (x v : ℝ) : ℝ := deriv (fun w ↦ g (x, w)) v

/-- Definitional unfolding of `partialV`. -/
theorem partialV_def (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialV g x v = deriv (fun w ↦ g (x, w)) v := rfl

@[simp, grind =]
theorem partialV_apply (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialV g x v = deriv (fun w ↦ g (x, w)) v := rfl

private lemma partialX_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX g p.1 p.2 = fderiv ℝ g p (1, 0) := by
  have hpath : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv

private lemma partialV_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialV g p.1 p.2 = fderiv ℝ g p (0, 1) := by
  have hpath : HasDerivAt (fun w : ℝ ↦ (p.1, w)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv

private lemma contDiff_nat_partialX {k : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) g) :
    ContDiff ℝ (k : ℕ∞ω) (fun p : ℝ × ℝ ↦ partialX g p.1 p.2) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hfun : (fun p : ℝ × ℝ ↦ partialX g p.1 p.2) = fun p ↦ fderiv ℝ g p (1, 0) :=
    funext (partialX_eq_fderiv hdiff)
  rw [hfun]
  have hfderiv : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp (by simpa [Nat.cast_add, Nat.cast_one] using hg)).2.2
  exact hfderiv.clm_apply contDiff_const

private lemma contDiff_nat_partialV {k : ℕ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) g) :
    ContDiff ℝ (k : ℕ∞ω) (fun p : ℝ × ℝ ↦ partialV g p.1 p.2) := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  have hfun : (fun p : ℝ × ℝ ↦ partialV g p.1 p.2) = fun p ↦ fderiv ℝ g p (0, 1) :=
    funext (partialV_eq_fderiv hdiff)
  rw [hfun]
  have hfderiv : ContDiff ℝ (k : ℕ∞ω) (fderiv ℝ g) :=
    (contDiff_succ_iff_fderiv.mp (by simpa [Nat.cast_add, Nat.cast_one] using hg)).2.2
  exact hfderiv.clm_apply contDiff_const

private lemma contDiff_infty_partialX {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ partialX g p.1 p.2) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_nat_partialX (hg.of_le (by simp))

private lemma contDiff_infty_partialV {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ partialV g p.1 p.2) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_nat_partialV (hg.of_le (by simp))

/-- Mixed spatial-velocity partial derivative $\partial_x^a \partial_v^b g(p)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def partialDerivXY (a b : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ((fun h (q : ℝ × ℝ) ↦ partialX h q.1 q.2)^[a]
    ((fun h (q : ℝ × ℝ) ↦ partialV h q.1 q.2)^[b] g)) p

@[simp, grind =]
theorem partialDerivXY_zero_zero (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivXY 0 0 g p = g p := by
  simp [partialDerivXY]

@[simp, grind =]
theorem partialDerivXY_succ_left (a b : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivXY (a + 1) b g p = partialX (partialDerivXY a b g) p.1 p.2 := by
  simp [partialDerivXY, Function.iterate_succ_apply']

@[simp, grind =]
theorem partialDerivXY_zero_succ (b : ℕ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivXY 0 (b + 1) g p = partialV (partialDerivXY 0 b g) p.1 p.2 := by
  simp [partialDerivXY, Function.iterate_succ_apply']

private lemma contDiff_nat_partialDerivXY :
    ∀ (a b k : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiff ℝ ((k + a + b : ℕ) : ℕ∞ω) g → ContDiff ℝ (k : ℕ∞ω) (partialDerivXY a b g)
  | 0, 0, k, g, hg => by
    simpa [show partialDerivXY 0 0 g = g from funext (partialDerivXY_zero_zero g)] using hg
  | 0, b + 1, k, g, hg => by
    have hinner : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (partialDerivXY 0 b g) :=
      contDiff_nat_partialDerivXY 0 b (k + 1)
        (by simpa [add_assoc, add_comm, add_left_comm] using hg)
    rw [show partialDerivXY 0 (b + 1) g = fun p ↦ partialV (partialDerivXY 0 b g) p.1 p.2 from
      funext (partialDerivXY_zero_succ b g)]
    exact contDiff_nat_partialV hinner
  | a + 1, b, k, g, hg => by
    have hinner : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (partialDerivXY a b g) :=
      contDiff_nat_partialDerivXY a b (k + 1)
        (by simpa [add_assoc, add_comm, add_left_comm] using hg)
    rw [show partialDerivXY (a + 1) b g = fun p ↦ partialX (partialDerivXY a b g) p.1 p.2 from
      funext (partialDerivXY_succ_left a b g)]
    exact contDiff_nat_partialX hinner

/-- Smoothness preservation for mixed partial derivatives $\partial_x^a \partial_v^b g$. -/
theorem contDiff_partialDerivXY (a b : ℕ) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partialDerivXY a b g) := by
  rw [contDiff_infty]
  intro k
  exact contDiff_nat_partialDerivXY a b k (hg.of_le (by simp))

private lemma tsupport_partialX_subset (g : ℝ × ℝ → ℝ) :
    tsupport (fun p : ℝ × ℝ ↦ partialX g p.1 p.2) ⊆ tsupport g := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport g)
  by_contra hnot
  have hopen : (tsupport g)ᶜ ∈ 𝓝 p := (isClosed_tsupport g).isOpen_compl.mem_nhds hnot
  have hzero : (fun y : ℝ ↦ g (y, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    have hslice : ContinuousAt (fun y : ℝ ↦ (y, p.2)) p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hslice.preimage_mem_nhds hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  apply hp
  dsimp only
  rw [partialX_apply, hzero.deriv_eq, deriv_const]

private lemma tsupport_partialV_subset (g : ℝ × ℝ → ℝ) :
    tsupport (fun p : ℝ × ℝ ↦ partialV g p.1 p.2) ⊆ tsupport g := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport g)
  by_contra hnot
  have hopen : (tsupport g)ᶜ ∈ 𝓝 p := (isClosed_tsupport g).isOpen_compl.mem_nhds hnot
  have hzero : (fun w : ℝ ↦ g (p.1, w)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    have hslice : ContinuousAt (fun w : ℝ ↦ (p.1, w)) p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hslice.preimage_mem_nhds hopen] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  apply hp
  dsimp only
  rw [partialV_apply, hzero.deriv_eq, deriv_const]

private lemma tsupport_partialDerivXY_subset :
    ∀ (a b : ℕ) (g : ℝ × ℝ → ℝ), tsupport (partialDerivXY a b g) ⊆ tsupport g
  | 0, 0, g => by
    rw [show partialDerivXY 0 0 g = g from funext (partialDerivXY_zero_zero g)]
  | 0, b + 1, g => by
    rw [show partialDerivXY 0 (b + 1) g = fun p ↦ partialV (partialDerivXY 0 b g) p.1 p.2 from
      funext (partialDerivXY_zero_succ b g)]
    exact (tsupport_partialV_subset (partialDerivXY 0 b g)).trans
      (tsupport_partialDerivXY_subset 0 b g)
  | a + 1, b, g => by
    rw [show partialDerivXY (a + 1) b g = fun p ↦ partialX (partialDerivXY a b g) p.1 p.2 from
      funext (partialDerivXY_succ_left a b g)]
    exact (tsupport_partialX_subset (partialDerivXY a b g)).trans
      (tsupport_partialDerivXY_subset a b g)

private lemma partialX_neg_parity (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialX (fun p ↦ g (-p.1, -p.2)) x v = -partialX g (-x) (-v) := by
  simpa [partialX_apply] using deriv_comp_neg (fun y ↦ g (y, -v)) x

private lemma partialV_neg_parity (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialV (fun p ↦ g (-p.1, -p.2)) x v = -partialV g (-x) (-v) := by
  simpa [partialV_apply] using deriv_comp_neg (fun w ↦ g (-x, w)) v

private lemma partialX_const_mul (c : ℝ) (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialX (fun p ↦ c * g p) x v = c * partialX g x v := by
  simp [partialX_apply]

private lemma partialV_const_mul (c : ℝ) (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    partialV (fun p ↦ c * g p) x v = c * partialV g x v := by
  simp [partialV_apply]

private lemma partialDerivXY_neg_parity :
    ∀ (a b : ℕ) (g : ℝ × ℝ → ℝ) (x v : ℝ),
      partialDerivXY a b (fun p ↦ g (-p.1, -p.2)) (x, v) =
        (-1 : ℝ) ^ (a + b) * partialDerivXY a b g (-x, -v)
  | 0, 0, g, x, v => by simp
  | 0, b + 1, g, x, v => by
    have ih : partialDerivXY 0 b (fun p ↦ g (-p.1, -p.2)) =
        fun p ↦ (-1 : ℝ) ^ b * partialDerivXY 0 b g (-p.1, -p.2) := by
      ext p
      simpa using partialDerivXY_neg_parity 0 b g p.1 p.2
    rw [partialDerivXY_zero_succ, ih, partialV_const_mul, partialV_neg_parity,
      partialDerivXY_zero_succ, zero_add, pow_succ]
    ring
  | a + 1, b, g, x, v => by
    have ih : partialDerivXY a b (fun p ↦ g (-p.1, -p.2)) =
        fun p ↦ (-1 : ℝ) ^ (a + b) * partialDerivXY a b g (-p.1, -p.2) := by
      ext p
      simpa using partialDerivXY_neg_parity a b g p.1 p.2
    rw [partialDerivXY_succ_left, ih, partialX_const_mul, partialX_neg_parity,
      partialDerivXY_succ_left, show a + 1 + b = (a + b) + 1 by omega, pow_succ]
    ring

/-- Pointwise $C^2$ norm $\sum_{a + b \le 2} |\partial_x^a \partial_v^b g(p)|$. -/
def c2PointwiseNorm (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range (3 - a), |partialDerivXY a b g p|

/-- Definitional unfolding of `c2PointwiseNorm`. -/
theorem c2PointwiseNorm_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    c2PointwiseNorm g p =
      ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range (3 - a), |partialDerivXY a b g p| := rfl

/-- Uniform $C^2$ supremum norm $\sup_{(x, v) \in \mathbb{R}^2} \sum_{a + b \le 2}
|\partial_x^a \partial_v^b g(x, v)|$. -/
def c2SupNorm (g : ℝ × ℝ → ℝ) : ℝ := sSup (c2PointwiseNorm g '' Set.univ)

/-- Definitional unfolding of `c2SupNorm`. -/
theorem c2SupNorm_def (g : ℝ × ℝ → ℝ) :
    c2SupNorm g = sSup (c2PointwiseNorm g '' Set.univ) := rfl

/-- Nonnegativity of `c2PointwiseNorm g p`. -/
theorem c2PointwiseNorm_nonneg (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ c2PointwiseNorm g p := by
  rw [c2PointwiseNorm_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _

/-- Nonnegativity of `c2SupNorm g`. -/
theorem c2SupNorm_nonneg (g : ℝ × ℝ → ℝ) : 0 ≤ c2SupNorm g := by
  rw [c2SupNorm_def]
  by_cases hbdd : BddAbove (c2PointwiseNorm g '' Set.univ)
  · exact (c2PointwiseNorm_nonneg g (0, 0)).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ (0, 0))))
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Continuity of `c2PointwiseNorm g` when `g` is smooth (`ContDiff ℝ ∞`). -/
theorem continuous_c2PointwiseNorm_of_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    Continuous (c2PointwiseNorm g) := by
  have hterm (a b : ℕ) : Continuous (fun p : ℝ × ℝ ↦ |partialDerivXY a b g p|) :=
    (contDiff_partialDerivXY a b hg).continuous.abs
  have hexpand : c2PointwiseNorm g = fun p ↦
      (|partialDerivXY 0 0 g p| + |partialDerivXY 0 1 g p| + |partialDerivXY 0 2 g p|) +
      (|partialDerivXY 1 0 g p| + |partialDerivXY 1 1 g p|) + |partialDerivXY 2 0 g p| := by
    ext p
    simp only [c2PointwiseNorm_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hexpand]
  fun_prop

/-- Boundedness of the image of `c2PointwiseNorm g` for $g \in C_c^\infty(\mathbb{R}^2)$. -/
theorem bddAbove_c2PointwiseNorm_of_compactSupport {g : ℝ × ℝ → ℝ}
    (hg_cs : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) :
    BddAbove (c2PointwiseNorm g '' Set.univ) := by
  have hcont : Continuous (c2PointwiseNorm g) := continuous_c2PointwiseNorm_of_contDiff hg_cd
  have htsupp : tsupport (c2PointwiseNorm g) ⊆ tsupport g := by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport g)
    by_contra hnot
    apply hp
    rw [c2PointwiseNorm_def]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hp0 : partialDerivXY a b g p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot (tsupport_partialDerivXY_subset a b g hmem)
    simp [hp0]
  have hcs : HasCompactSupport (c2PointwiseNorm g) :=
    hg_cs.of_isClosed_subset (isClosed_tsupport _) htsupp
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨C, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC p)

/-- Pointwise bound `c2PointwiseNorm g p ≤ c2SupNorm g` for $g \in C_c^\infty(\mathbb{R}^2)$. -/
theorem c2PointwiseNorm_le_c2SupNorm {g : ℝ × ℝ → ℝ}
    (hg_cs : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    c2PointwiseNorm g p ≤ c2SupNorm g := by
  rw [c2SupNorm_def]
  exact le_csSup (bddAbove_c2PointwiseNorm_of_compactSupport hg_cs hg_cd)
    (Set.mem_image_of_mem _ (Set.mem_univ p))

/-- Termwise derivative bound `|partialDerivXY a b g p| ≤ c2SupNorm g` for `a + b ≤ 2` and
$g \in C_c^\infty(\mathbb{R}^2)$. -/
theorem abs_le_c2SupNorm {g : ℝ × ℝ → ℝ}
    (hg_cs : HasCompactSupport g) (hg_cd : ContDiff ℝ ∞ g) {a b : ℕ} (hab : a + b ≤ 2)
    (p : ℝ × ℝ) : |partialDerivXY a b g p| ≤ c2SupNorm g := by
  have ha : a ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
  have hb : b ∈ Finset.range (3 - a) := Finset.mem_range.mpr (by omega)
  have hinner : |partialDerivXY a b g p| ≤
      ∑ b' ∈ Finset.range (3 - a), |partialDerivXY a b' g p| :=
    Finset.single_le_sum (f := fun b' ↦ |partialDerivXY a b' g p|) (fun b' _ ↦ abs_nonneg _) hb
  have houter : ∑ b' ∈ Finset.range (3 - a), |partialDerivXY a b' g p| ≤ c2PointwiseNorm g p :=
    Finset.single_le_sum (f := fun a' ↦ ∑ b' ∈ Finset.range (3 - a'), |partialDerivXY a' b' g p|)
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ abs_nonneg _) ha
  exact (hinner.trans houter).trans (c2PointwiseNorm_le_c2SupNorm hg_cs hg_cd p)

/-- Parity invariance of `c2PointwiseNorm` under $(x, v) \mapsto (-x, -v)$. -/
theorem c2PointwiseNorm_neg_parity (g : ℝ × ℝ → ℝ) (x v : ℝ) :
    c2PointwiseNorm (fun p ↦ g (-p.1, -p.2)) (x, v) = c2PointwiseNorm g (-x, -v) := by
  simp only [c2PointwiseNorm_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [partialDerivXY_neg_parity, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Parity invariance of `c2SupNorm` under $(x, v) \mapsto (-x, -v)$. -/
theorem c2SupNorm_neg_parity (g : ℝ × ℝ → ℝ) :
    c2SupNorm (fun p ↦ g (-p.1, -p.2)) = c2SupNorm g := by
  simp only [c2SupNorm_def]
  have himg : c2PointwiseNorm (fun p ↦ g (-p.1, -p.2)) '' Set.univ =
      c2PointwiseNorm g '' Set.univ := by
    ext y
    constructor
    · rintro ⟨⟨x, v⟩, _, rfl⟩
      exact ⟨(-x, -v), Set.mem_univ _, (c2PointwiseNorm_neg_parity g x v).symm⟩
    · rintro ⟨⟨x, v⟩, _, rfl⟩
      refine ⟨(-x, -v), Set.mem_univ _, ?_⟩
      rw [c2PointwiseNorm_neg_parity, neg_neg, neg_neg]
  rw [himg]

end PartialDerivativesAndNorms

/-! ### 3. Transport PDE, Vlasov--Poisson System, and Poisson Potential -/

section TransportAndPoisson

/-- Canonical 1D phase-space Poisson bracket
$\{H, g\}(x, v) = \partial_v H(x, v) \partial_x g(x, v) - \partial_x H(x, v) \partial_v g(x, v)$.
-/
def poissonBracket (H g : ℝ × ℝ → ℝ) (x v : ℝ) : ℝ :=
  partialV H x v * partialX g x v - partialX H x v * partialV g x v

/-- Definitional unfolding of `poissonBracket`. -/
theorem poissonBracket_def (H g : ℝ × ℝ → ℝ) (x v : ℝ) :
    poissonBracket H g x v =
      partialV H x v * partialX g x v - partialX H x v * partialV g x v := rfl

@[simp, grind =]
theorem poissonBracket_apply (H g : ℝ × ℝ → ℝ) (x v : ℝ) :
    poissonBracket H g x v =
      partialV H x v * partialX g x v - partialX H x v * partialV g x v := rfl

/-- Classical smooth solution to the 1D linear transport equation
$\partial_t f + v \partial_x f - \Phi_\varepsilon'(x) \partial_v f = 0$. -/
def IsLinearTransportSolution (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
    ∀ t x v : ℝ,
      deriv (fun s ↦ f s (x, v)) t + v * partialX (f t) x v -
        confiningPotentialDeriv ε x * partialV (f t) x v = 0

/-- Definitional characterization of `IsLinearTransportSolution`. -/
theorem isLinearTransportSolution_def (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) :
    IsLinearTransportSolution ε f ↔
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
        ∀ t x v : ℝ,
          deriv (fun s ↦ f s (x, v)) t + v * partialX (f t) x v -
            confiningPotentialDeriv ε x * partialV (f t) x v = 0 :=
  Iff.rfl

/-- Joint smoothness projection for a linear transport solution. -/
theorem IsLinearTransportSolution.contDiff {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) :=
  hf.1

/-- Pointwise PDE projection for a linear transport solution. -/
theorem IsLinearTransportSolution.pde_eq {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) (t x v : ℝ) :
    deriv (fun s ↦ f s (x, v)) t + v * partialX (f t) x v -
      confiningPotentialDeriv ε x * partialV (f t) x v = 0 :=
  hf.2 t x v

/-- The zero distribution solves the linear transport equation for any $\varepsilon$. -/
theorem isLinearTransportSolution_zero (ε : ℝ) :
    IsLinearTransportSolution ε (fun _ _ ↦ 0) := by
  refine ⟨contDiff_const, fun t x v ↦ ?_⟩
  simp

/-- Parity preservation: if $f(t, x, v)$ solves the linear transport equation, so does
$f(t, -x, -v)$. -/
theorem isLinearTransportSolution_neg_parity {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) :
    IsLinearTransportSolution ε (fun t p ↦ f t (-p.1, -p.2)) := by
  refine ⟨?_, fun t x v ↦ ?_⟩
  · have hlin : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, (-q.2.1, -q.2.2))) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk
        (contDiff_snd.comp contDiff_snd).neg)
    exact hf.contDiff.comp hlin
  · have hpde := hf.pde_eq t (-x) (-v)
    rw [partialX_neg_parity, partialV_neg_parity]
    rw [confiningPotentialDeriv_neg] at hpde
    linarith

private lemma partialV_hamiltonian_add (ε : ℝ) (ψ : ℝ → ℝ) (x v : ℝ) :
    partialV (fun p ↦ hamiltonian ε p.1 p.2 + ψ p.1) x v = v := by
  rw [partialV_apply]
  have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) ((2 * v ^ 1) / 2) v :=
    (hasDerivAt_pow 2 v).div_const 2
  have h2 : HasDerivAt (fun _ : ℝ ↦ confiningPotential ε x + ψ x) 0 v :=
    hasDerivAt_const v _
  have hsum := h1.add h2
  convert hsum.deriv using 1
  · congr 1; ext w; simp [hamiltonian_apply]; ring
  · ring

private lemma partialX_hamiltonian_add (ε : ℝ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (x v : ℝ) :
    partialX (fun p ↦ hamiltonian ε p.1 p.2 + ψ p.1) x v =
      confiningPotentialDeriv ε x + deriv ψ x := by
  rw [partialX_apply]
  have h1 : HasDerivAt (fun _ : ℝ ↦ v ^ 2 / 2) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (confiningPotential ε) (confiningPotentialDeriv ε x) x :=
    hasDerivAt_confiningPotential ε x
  have h3 : HasDerivAt ψ (deriv ψ x) x := (hψ x).hasDerivAt
  have hsum := (h1.add h2).add h3
  have heq : (fun y ↦ hamiltonian ε y v + ψ y) =
      ((fun _ : ℝ ↦ v ^ 2 / 2) + confiningPotential ε + ψ) := by
    ext y
    simp only [Pi.add_apply, hamiltonian_apply]
  rw [heq, hsum.deriv]
  ring

/-- Poisson-bracket reformulation of `IsLinearTransportSolution`:
$\partial_t f + \{H_\varepsilon, f\} = 0$. -/
theorem isLinearTransportSolution_iff_poissonBracket (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) :
    IsLinearTransportSolution ε f ↔
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
        ∀ t x v : ℝ,
          deriv (fun s ↦ f s (x, v)) t +
            poissonBracket (fun p ↦ hamiltonian ε p.1 p.2) (f t) x v = 0 := by
  have hpv (x v : ℝ) : partialV (fun p ↦ hamiltonian ε p.1 p.2) x v = v := by
    simp
  have hpx (x v : ℝ) : partialX (fun p ↦ hamiltonian ε p.1 p.2) x v =
      confiningPotentialDeriv ε x := by
    simpa using partialX_hamiltonian_add ε (differentiable_const 0) x v
  simp only [isLinearTransportSolution_def, poissonBracket_apply, hpv, hpx]
  constructor <;> rintro ⟨hcd, hpde⟩ <;> exact ⟨hcd, fun t x v ↦ by linarith [hpde t x v]⟩

/-- Classical smooth solution $(f, \varphi)$ to the 1D Vlasov--Poisson system
$\partial_t f + v \partial_x f - (\Phi_\varepsilon'(x) + \partial_x \varphi(t, x)) \partial_v f = 0$
and $-\partial_{xx}^2 \varphi(t, x) = \int_{\mathbb{R}} f(t, x, v)\, dv$. -/
def IsVlasovPoissonSolution (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ φ q.1 q.2) ∧
    (∀ t x v : ℝ,
      deriv (fun s ↦ f s (x, v)) t + v * partialX (f t) x v -
        (confiningPotentialDeriv ε x + deriv (φ t) x) * partialV (f t) x v = 0) ∧
    (∀ t x : ℝ, Integrable (fun v ↦ f t (x, v))) ∧
    (∀ t x : ℝ, -deriv (deriv (φ t)) x = ∫ v : ℝ, f t (x, v))

/-- Definitional characterization of `IsVlasovPoissonSolution`. -/
theorem isVlasovPoissonSolution_def (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    IsVlasovPoissonSolution ε f φ ↔
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ φ q.1 q.2) ∧
        (∀ t x v : ℝ,
          deriv (fun s ↦ f s (x, v)) t + v * partialX (f t) x v -
            (confiningPotentialDeriv ε x + deriv (φ t) x) * partialV (f t) x v = 0) ∧
        (∀ t x : ℝ, Integrable (fun v ↦ f t (x, v))) ∧
        (∀ t x : ℝ, -deriv (deriv (φ t)) x = ∫ v : ℝ, f t (x, v)) :=
  Iff.rfl

/-- Poisson-bracket reformulation of `IsVlasovPoissonSolution`:
$\partial_t f + \{H_\varepsilon + \varphi, f\} = 0$. -/
theorem isVlasovPoissonSolution_iff_poissonBracket (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) :
    IsVlasovPoissonSolution ε f φ ↔
      ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ φ q.1 q.2) ∧
        (∀ t x v : ℝ,
          deriv (fun s ↦ f s (x, v)) t +
            poissonBracket (fun p ↦ hamiltonian ε p.1 p.2 + φ t p.1) (f t) x v = 0) ∧
        (∀ t x : ℝ, Integrable (fun v ↦ f t (x, v))) ∧
        (∀ t x : ℝ, -deriv (deriv (φ t)) x = ∫ v : ℝ, f t (x, v)) := by
  rw [isVlasovPoissonSolution_def]
  constructor
  · rintro ⟨hf_cd, hφ_cd, hpde, hint, hpois⟩
    refine ⟨hf_cd, hφ_cd, fun t x v ↦ ?_, hint, hpois⟩
    have hφt : Differentiable ℝ (φ t) :=
      (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [poissonBracket_apply, partialV_hamiltonian_add ε (φ t),
      partialX_hamiltonian_add ε hφt]
    linarith [hpde t x v]
  · rintro ⟨hf_cd, hφ_cd, hpde, hint, hpois⟩
    refine ⟨hf_cd, hφ_cd, fun t x v ↦ ?_, hint, hpois⟩
    have hφt : Differentiable ℝ (φ t) :=
      (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h := hpde t x v
    rw [poissonBracket_apply, partialV_hamiltonian_add ε (φ t),
      partialX_hamiltonian_add ε hφt] at h
    linarith

/-- The zero pair `(0, 0)` solves the Vlasov--Poisson system for every $\varepsilon$. -/
theorem isVlasovPoissonSolution_zero (ε : ℝ) :
    IsVlasovPoissonSolution ε (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨contDiff_const, contDiff_const, fun t x v ↦ ?_, fun _ _ ↦ integrable_zero _ _ _, ?_⟩
  · simp
  · intro t x
    simp

/-- Normalized Poisson potential
$\varphi(t, x) = \int_0^x \int_0^y \int_{\mathbb{R}} f(t, z, v)\, dv\, dz\, dy$. -/
def poissonPotential (f : ℝ → ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, ∫ v : ℝ, f t (z, v)

/-- Definitional unfolding of `poissonPotential`. -/
theorem poissonPotential_def (f : ℝ → ℝ × ℝ → ℝ) (t x : ℝ) :
    poissonPotential f t x =
      ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, ∫ v : ℝ, f t (z, v) := rfl

@[simp, grind =]
theorem poissonPotential_zero (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ) :
    poissonPotential f t 0 = 0 := by
  simp [poissonPotential_def]

private lemma exists_radius_of_hasCompactSupport {g : ℝ × ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x v : ℝ, R ≤ |x| ∨ R ≤ |v| → g (x, v) = 0 := by
  obtain ⟨R, hRpos, hR⟩ := hg.exists_pos_le_norm
  refine ⟨R, hRpos, fun x v hxv ↦ hR (x, v) ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact le_max_iff.mpr hxv

private lemma integral_eq_intervalIntegral_of_compactSupport {g : ℝ × ℝ → ℝ}
    (hg_supp : HasCompactSupport g) :
    ∃ M : ℝ, 0 < M ∧
      (∀ z : ℝ, (∫ v : ℝ, g (z, v)) = ∫ v in (-M)..M, g (z, v)) ∧
      (∀ z v : ℝ, M ≤ |v| → g (z, v) = 0) := by
  obtain ⟨R, hRpos, hR⟩ := exists_radius_of_hasCompactSupport hg_supp
  refine ⟨R + 1, by linarith, fun z ↦ ?_, fun z v hv ↦ hR z v (Or.inr (by linarith))⟩
  have hle : -(R + 1) ≤ R + 1 := by linarith
  rw [intervalIntegral.integral_of_le hle]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
  apply hR z v
  right
  by_contra hlt
  push Not at hlt
  exact hv ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩

private lemma continuous_velIntegral_of_compactSupport {g : ℝ × ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Continuous (fun z : ℝ ↦ ∫ v : ℝ, g (z, v)) := by
  obtain ⟨M, _, hM_eq, _⟩ := integral_eq_intervalIntegral_of_compactSupport hg_supp
  simp_rw [hM_eq]
  obtain ⟨C, hC⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ C)
    (fun z ↦ (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun v _ ↦ by simpa [Real.norm_eq_abs] using hC (z, v))
    intervalIntegrable_const
    (ae_of_all _ fun v _ ↦ hg_cont.comp (continuous_id.prodMk continuous_const))

/-- First spatial derivative of `poissonPotential f t`:
$\partial_x \varphi(t, x) = \int_0^x \int_{\mathbb{R}} f(t, z, v)\, dv\, dz$. -/
theorem hasDerivAt_poissonPotential {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
    (hf_cont : Continuous (f t)) (hf_supp : HasCompactSupport (f t)) (x : ℝ) :
    HasDerivAt (poissonPotential f t) (∫ z in (0 : ℝ)..x, ∫ v : ℝ, f t (z, v)) x := by
  have hρ_cont : Continuous (fun z : ℝ ↦ ∫ v : ℝ, f t (z, v)) :=
    continuous_velIntegral_of_compactSupport hf_cont hf_supp
  have hG_cont : Continuous (fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, ∫ v : ℝ, f t (z, v)) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hρ_cont.intervalIntegrable a b) 0
  change HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, ∫ z in (0 : ℝ)..y, ∫ v : ℝ, f t (z, v)) _ x
  exact intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 x)
    (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt

/-- Boundary condition $\partial_x \varphi(t, 0) = 0$. -/
theorem deriv_poissonPotential_zero {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
    (hf_cont : Continuous (f t)) (hf_supp : HasCompactSupport (f t)) :
    deriv (poissonPotential f t) 0 = 0 := by
  simpa using (hasDerivAt_poissonPotential hf_cont hf_supp 0).deriv

/-- Second spatial derivative of `poissonPotential f t`:
$\partial_{xx}^2 \varphi(t, x) = \int_{\mathbb{R}} f(t, x, v)\, dv$. -/
theorem hasDerivAt_deriv_poissonPotential {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
    (hf_cont : Continuous (f t)) (hf_supp : HasCompactSupport (f t)) (x : ℝ) :
    HasDerivAt (deriv (poissonPotential f t)) (∫ v : ℝ, f t (x, v)) x := by
  have hderiv_eq : deriv (poissonPotential f t) =
      fun y : ℝ ↦ ∫ z in (0 : ℝ)..y, ∫ v : ℝ, f t (z, v) :=
    funext fun y ↦ (hasDerivAt_poissonPotential hf_cont hf_supp y).deriv
  rw [hderiv_eq]
  have hρ_cont : Continuous (fun z : ℝ ↦ ∫ v : ℝ, f t (z, v)) :=
    continuous_velIntegral_of_compactSupport hf_cont hf_supp
  exact intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable 0 x)
    (hρ_cont.stronglyMeasurableAtFilter _ _) hρ_cont.continuousAt

/-- Uniqueness of the normalized Poisson potential solving $\partial_{xx}^2 \varphi = \int f\, dv$
with $\varphi(0) = \partial_x \varphi(0) = 0$. -/
theorem poissonPotential_unique {f : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {φ : ℝ → ℝ}
    (hf_cont : Continuous (f t)) (hf_supp : HasCompactSupport (f t))
    (hφ_diff : Differentiable ℝ φ) (hφ'_diff : Differentiable ℝ (deriv φ))
    (hφ₀ : φ 0 = 0) (hφ'₀ : deriv φ 0 = 0)
    (hφ_eq : ∀ x : ℝ, deriv (deriv φ) x = ∫ v : ℝ, f t (x, v)) (x : ℝ) :
    φ x = poissonPotential f t x := by
  have hψ_diff : Differentiable ℝ (poissonPotential f t) := fun y ↦
    (hasDerivAt_poissonPotential hf_cont hf_supp y).differentiableAt
  have hψ'_diff : Differentiable ℝ (deriv (poissonPotential f t)) := fun y ↦
    (hasDerivAt_deriv_poissonPotential hf_cont hf_supp y).differentiableAt
  have hdiff_d2 : ∀ y : ℝ, deriv (fun z ↦ deriv φ z - deriv (poissonPotential f t) z) y = 0 := by
    intro y
    have hsub := (hφ'_diff y).hasDerivAt.sub (hasDerivAt_deriv_poissonPotential hf_cont hf_supp y)
    change deriv (deriv φ - deriv (poissonPotential f t)) y = 0
    rw [hsub.deriv, hφ_eq y, sub_self]
  have hconst_d1 : ∀ y : ℝ, deriv φ y - deriv (poissonPotential f t) y =
      deriv φ 0 - deriv (poissonPotential f t) 0 := fun y ↦
    is_const_of_deriv_eq_zero (hφ'_diff.sub hψ'_diff) hdiff_d2 y 0
  have hderiv_eq : ∀ y : ℝ, deriv φ y = deriv (poissonPotential f t) y := fun y ↦ by
    have h0 := hconst_d1 y
    rw [hφ'₀, deriv_poissonPotential_zero hf_cont hf_supp, sub_zero] at h0
    exact sub_eq_zero.mp h0
  have hdiff_d1 : ∀ y : ℝ, deriv (fun z ↦ φ z - poissonPotential f t z) y = 0 := fun y ↦ by
    have h2 := hasDerivAt_poissonPotential hf_cont hf_supp y
    have hsub := (hφ_diff y).hasDerivAt.sub h2
    change deriv (φ - poissonPotential f t) y = 0
    rw [hsub.deriv, hderiv_eq y, h2.deriv, sub_self]
  have hconst_d0 : φ x - poissonPotential f t x = φ 0 - poissonPotential f t 0 :=
    is_const_of_deriv_eq_zero (hφ_diff.sub hψ_diff) hdiff_d1 x 0
  rw [hφ₀, poissonPotential_zero, sub_zero] at hconst_d0
  exact sub_eq_zero.mp hconst_d0

private lemma contDiff_slice_time_space_vel {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 (q.1.2, q.2)) := by
  have hmap : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.1.2, q.2))) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact hf.comp hmap

private lemma contDiff_slice_space_vel {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2)) (t : ℝ) :
    ContDiff ℝ ∞ (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma intervalIntegral_eq_unit_subst (h : ℝ → ℝ) (y : ℝ) :
    (∫ z in (0 : ℝ)..y, h z) = ∫ θ in (0 : ℝ)..1, y * h (y * θ) := by
  calc
    (∫ z in (0 : ℝ)..y, h z) = ∫ z in (y * 0)..(y * 1), h z := by simp
    _ = y * ∫ θ in (0 : ℝ)..1, h (y * θ) :=
      (intervalIntegral.smul_integral_comp_mul_left h y).symm
    _ = ∫ θ in (0 : ℝ)..1, y * h (y * θ) :=
      (intervalIntegral.integral_const_mul y (fun θ ↦ h (y * θ))).symm

private lemma integrable_uIoc_prod_Icc {g : ℝ × ℝ → ℝ} (hg : Continuous g) (a b c d : ℝ) :
    Integrable (uncurry fun z v ↦ g (z, v))
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Icc c d))) := by
  have hm : AEStronglyMeasurable (uncurry fun z v ↦ g (z, v))
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Icc c d))) :=
    hg.aestronglyMeasurable
  have hfin1 : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      calc
        volume (Set.uIoc a b) ≤ volume (Set.uIcc a b) := measure_mono Set.uIoc_subset_uIcc
        _ < ⊤ := isCompact_uIcc.measure_lt_top⟩
  have hfin2 : IsFiniteMeasure (volume.restrict (Set.Icc c d)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact isCompact_Icc.measure_lt_top⟩
  have hsupp_cpt : IsCompact (Set.uIcc a b ×ˢ Set.Icc c d) := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hsupp_cpt.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hm C ?_
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.Icc c d))),
      p ∈ Set.uIcc a b ×ˢ Set.Icc c d := by
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_Icc) fun p hp ↦ ?_
    exact ⟨Set.uIoc_subset_uIcc hp.1, hp.2⟩
  exact hmem.mono fun p hp ↦ hC p hp

private lemma deriv_time_vel_intervalIntegral {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) {t M : ℝ} (hM_pos : 0 < M)
    (hsupp_M : ∀ z v : ℝ, M ≤ |v| → f t (z, v) = 0) (z : ℝ) :
    deriv (fun s ↦ ∫ v in (-M)..M, f s (z, v)) t = -∫ v in (-M)..M, v * partialX (f t) z v := by
  have hfz_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ f q.1 (z, q.2)) :=
    hf.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hfz_one : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ f q.1 (z, q.2)) Set.univ :=
    (hfz_cd.of_le (by simp)).contDiffOn
  have hdt := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hfz_one
    (fun _ _ ↦ Set.mem_univ _) (x₀ := t) (a := -M) (b := M)
  have hderiv_eq : deriv (fun s ↦ ∫ v in (-M)..M, f s (z, v)) t =
      ∫ v in (-M)..M, deriv (fun s ↦ f s (z, v)) t := by
    rw [hdt.2.deriv]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hpath_t : HasDerivAt (fun s : ℝ ↦ (s, v)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
    have hpath_c :=
      ((hfz_cd.differentiable (by simp)) (t, v)).hasFDerivAt.comp_hasDerivAt t hpath_t
    have hpath : HasDerivAt (fun s ↦ f s (z, v))
        (fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 (z, q.2)) (t, v) (1, 0)) t := by
      simpa [Function.comp_def] using hpath_c
    exact hpath.deriv.symm
  rw [hderiv_eq]
  have hpde_fn : (fun v ↦ deriv (fun s ↦ f s (z, v)) t) =
      fun v ↦ -(v * partialX (f t) z v) + confiningPotentialDeriv ε z * partialV (f t) z v := by
    ext v
    linarith [hf.pde_eq t z v]
  rw [hpde_fn]
  have hft_cd : ContDiff ℝ ∞ (f t) := contDiff_slice_space_vel hf.contDiff t
  have hpx_cd := contDiff_infty_partialX hft_cd
  have hpv_cd := contDiff_infty_partialV hft_cd
  have hi1 : IntervalIntegrable (fun v ↦ -(v * partialX (f t) z v)) volume (-M) M :=
    ((continuous_id.mul (hpx_cd.continuous.comp (continuous_const.prodMk continuous_id))).neg
      ).intervalIntegrable (-M) M
  have hi2 : IntervalIntegrable (fun v ↦ confiningPotentialDeriv ε z * partialV (f t) z v)
      volume (-M) M :=
    (continuous_const.mul
      (hpv_cd.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable (-M) M
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]
  have hftc_v : (∫ v in (-M)..M, partialV (f t) z v) = 0 := by
    have hv_cd : ContDiffOn ℝ 1 (fun v : ℝ ↦ f t (z, v)) (Set.uIcc (-M) M) :=
      ((hft_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffOn
    have hsub := intervalIntegral.integral_deriv_of_contDiffOn_uIcc hv_cd
    change (∫ v in (-M)..M, deriv (fun w ↦ f t (z, w)) v) = 0
    rw [hsub, hsupp_M z M (by rw [abs_of_pos hM_pos]),
      hsupp_M z (-M) (by rw [abs_neg, abs_of_pos hM_pos]), sub_zero]
  rw [hftc_v, mul_zero, add_zero]

/-- Time derivative of `poissonPotential f s x'` for a smooth linear transport solution with
local-in-time uniform compact support in $(x, v)$:
$\partial_t \varphi(t, x') = -\int_0^{x'} \int_{\mathbb{R}} v [f(t, y, v) - f(t, 0, v)]\, dv\, dy$.
-/
theorem hasDerivAt_time_poissonPotential {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f)
    (hf_supp : ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ,
      ∀ t ∈ Set.Icc (-T) T, ∀ x v : ℝ, R < |x| ∨ R < |v| → f t (x, v) = 0)
    (t x' : ℝ) :
    HasDerivAt (fun s ↦ poissonPotential f s x')
      (-∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * (f t (y, v) - f t (0, v))) t := by
  let T : ℝ := |t| + 1
  obtain ⟨R, hR⟩ := hf_supp T (by positivity)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  let u : Set ℝ := Set.Ioo (-T) T
  have hu_open : IsOpen u := isOpen_Ioo
  have htu : t ∈ u := ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩
  have hsupp_M : ∀ s ∈ u, ∀ z v : ℝ, M ≤ |v| → f s (z, v) = 0 := fun s hs z v hv ↦
    hR s ⟨hs.1.le, hs.2.le⟩ z v (Or.inr (lt_of_lt_of_le hM_gt hv))
  let ρ : ℝ × ℝ → ℝ := fun q ↦ ∫ v in (-M)..M, f q.1 (q.2, v)
  have hρ_eq : ∀ s ∈ u, ∀ z : ℝ, (∫ v : ℝ, f s (z, v)) = ρ (s, z) := by
    intro s hs z
    rw [show ρ (s, z) = ∫ v in (-M)..M, f s (z, v) from rfl,
      intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
    apply hsupp_M s hs z v
    by_contra hlt
    push Not at hlt
    exact hv ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  have hf_joint : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 (q.1.2, q.2)) :=
    contDiff_slice_time_space_vel hf.contDiff
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    hf_joint.parametric_intervalIntegral (μ := volume) (a := -M) (b := M)
  let G : ℝ × ℝ → ℝ := fun q ↦ ∫ z in (0 : ℝ)..q.2, ρ (q.1, z)
  have hG_eq_subst : G = fun q ↦ ∫ θ in (0 : ℝ)..1, q.2 * ρ (q.1, q.2 * θ) :=
    funext fun q ↦ intervalIntegral_eq_unit_subst (fun z ↦ ρ (q.1, z)) q.2
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [hG_eq_subst]
    have hmap : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 * ρ (p.1.1, p.1.2 * p.2)) :=
      (contDiff_snd.comp contDiff_fst).mul
        (hρ_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)))
    exact hmap.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)
  have hU_open : IsOpen (u ×ˢ (Set.univ : Set ℝ)) := hu_open.prod isOpen_univ
  have hG_one : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ G (q.1, q.2)) (u ×ˢ Set.univ) :=
    (hG_cd.of_le (by simp)).contDiffOn
  have hderiv_outer := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hG_one
    (fun q hq ↦ ⟨by rcases hq with ⟨hs, _⟩; rw [Set.mem_singleton_iff] at hs; rwa [hs],
      Set.mem_univ _⟩) (x₀ := t) (a := 0) (b := x')
  have hG_deriv : ∀ y : ℝ,
      fderiv ℝ G (t, y) (1, 0) = ∫ z in (0 : ℝ)..y, deriv (fun s ↦ ρ (s, z)) t := by
    intro y
    have hρ_one : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ (q.1, q.2)) (u ×ˢ Set.univ) :=
      (hρ_cd.of_le (by simp)).contDiffOn
    have hinner := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hρ_one
      (fun q hq ↦ ⟨by rcases hq with ⟨hs, _⟩; rw [Set.mem_singleton_iff] at hs; rwa [hs],
        Set.mem_univ _⟩) (x₀ := t) (a := 0) (b := y)
    have hpath_t : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hpath_c := ((hG_cd.differentiable (by simp)) (t, y)).hasFDerivAt.comp_hasDerivAt t hpath_t
    have hpath : HasDerivAt (fun s ↦ G (s, y)) (fderiv ℝ G (t, y) (1, 0)) t := by
      simpa [Function.comp_def] using hpath_c
    have hpath_eq : (fun s ↦ G (s, y)) = fun s ↦ ∫ z in (0 : ℝ)..y, ρ (s, z) := rfl
    rw [hpath_eq] at hpath
    have huniq := hpath.unique hinner.2
    refine huniq.trans (intervalIntegral.integral_congr fun z _ ↦ ?_)
    have hρ_path_t : HasDerivAt (fun s : ℝ ↦ (s, z)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    have hρ_path_c :=
      ((hρ_cd.differentiable (by simp)) (t, z)).hasFDerivAt.comp_hasDerivAt t hρ_path_t
    have hρ_path : HasDerivAt (fun s ↦ ρ (s, z)) (fderiv ℝ ρ (t, z) (1, 0)) t := by
      simpa [Function.comp_def] using hρ_path_c
    exact hρ_path.deriv.symm
  have hft_cd : ContDiff ℝ ∞ (f t) := contDiff_slice_space_vel hf.contDiff t
  have hpx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ partialX (f t) p.1 p.2) :=
    contDiff_infty_partialX hft_cd
  have hG_eval : ∀ y : ℝ,
      fderiv ℝ G (t, y) (1, 0) = -∫ v : ℝ, v * (f t (y, v) - f t (0, v)) := by
    intro y
    rw [hG_deriv y]
    dsimp only [ρ]
    simp_rw [deriv_time_vel_intervalIntegral hf hM_pos (hsupp_M t htu),
      intervalIntegral.integral_neg]
    congr 1
    have hswap : (∫ z in (0 : ℝ)..y, ∫ v in (-M)..M, v * partialX (f t) z v) =
        ∫ v in (-M)..M, ∫ z in (0 : ℝ)..y, v * partialX (f t) z v := by
      simp_rw [intervalIntegral.integral_of_le (show -M ≤ M by linarith)]
      have hint : Integrable (uncurry fun z v ↦ v * partialX (f t) z v)
          ((volume.restrict (Set.uIoc 0 y)).prod (volume.restrict (Set.Ioc (-M) M))) := by
        rw [restrict_Ioc_eq_restrict_Icc (μ := volume) (a := -M) (b := M)]
        exact integrable_uIoc_prod_Icc
          (continuous_snd.mul (hpx_cd.continuous.comp continuous_id)) 0 y (-M) M
      exact MeasureTheory.intervalIntegral_integral_swap hint
    rw [hswap]
    have hftc_x : ∀ v : ℝ,
        (∫ z in (0 : ℝ)..y, v * partialX (f t) z v) = v * (f t (y, v) - f t (0, v)) := by
      intro v
      rw [intervalIntegral.integral_const_mul]
      have hx_cd : ContDiffOn ℝ 1 (fun z : ℝ ↦ f t (z, v)) (Set.uIcc 0 y) :=
        ((hft_cd.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffOn
      have hsub := intervalIntegral.integral_deriv_of_contDiffOn_uIcc hx_cd
      change v * (∫ z in (0 : ℝ)..y, deriv (fun z' ↦ f t (z', v)) z) =
        v * (f t (y, v) - f t (0, v))
      rw [hsub]
    simp_rw [hftc_x, intervalIntegral.integral_of_le (show -M ≤ M by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
    have hvm : M ≤ |v| := by
      by_contra hlt
      push Not at hlt
      exact hv ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
    rw [hsupp_M t htu y v hvm, hsupp_M t htu 0 v hvm, sub_zero, mul_zero]
  have hcongr : (fun s ↦ poissonPotential f s x') =ᶠ[𝓝 t] fun s ↦ ∫ y in (0 : ℝ)..x', G (s, y) := by
    filter_upwards [hu_open.mem_nhds htu] with s hs
    simp only [poissonPotential_def]
    exact intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_congr fun z _ ↦
      hρ_eq s hs z
  have hderiv_final : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..x', G (s, y))
      (-∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * (f t (y, v) - f t (0, v))) t := by
    have hval : (∫ y in (0 : ℝ)..x', fderiv ℝ G (t, y) (1, 0)) =
        -∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * (f t (y, v) - f t (0, v)) := by
      simp_rw [hG_eval, intervalIntegral.integral_neg]
    rw [← hval]
    exact hderiv_outer.2
  exact hderiv_final.congr_of_eventuallyEq hcongr

/-- Explicit time derivative of `poissonPotential f s x'` at `t`. -/
theorem deriv_time_poissonPotential {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f)
    (hf_supp : ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ,
      ∀ t ∈ Set.Icc (-T) T, ∀ x v : ℝ, R < |x| ∨ R < |v| → f t (x, v) = 0)
    (t x' : ℝ) :
    deriv (fun s ↦ poissonPotential f s x') t =
      -∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * (f t (y, v) - f t (0, v)) :=
  (hasDerivAt_time_poissonPotential hf hf_supp t x').deriv

end TransportAndPoisson

/-! ### 4. Smooth Compactly Supported Bump Witnesses and Sign Discrepancy -/

section BumpWitnesses

/-- Smooth compactly supported nonnegative bump supported in `energyShell ε (1 / 4)` for all
$\varepsilon \in [0, 1]$, attaining value $1$ at $(0, 1)$. -/
def annularEnergyBump (p : ℝ × ℝ) : ℝ :=
  ({ rIn := 1 / 8
     rOut := 1 / 4
     rIn_pos := by norm_num
     rIn_lt_rOut := by norm_num } : ContDiffBump ((0, 1) : ℝ × ℝ)) p

/-- Definitional unfolding of `annularEnergyBump`. -/
theorem annularEnergyBump_def (p : ℝ × ℝ) :
    annularEnergyBump p =
      ({ rIn := 1 / 8
         rOut := 1 / 4
         rIn_pos := by norm_num
         rIn_lt_rOut := by norm_num } : ContDiffBump ((0, 1) : ℝ × ℝ)) p := rfl

/-- Infinite differentiability of `annularEnergyBump`. -/
theorem contDiff_annularEnergyBump : ContDiff ℝ ∞ annularEnergyBump := by
  let b : ContDiffBump ((0, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (b : ℝ × ℝ → ℝ)
  exact b.contDiff

/-- Nonnegativity of `annularEnergyBump`. -/
theorem annularEnergyBump_nonneg (p : ℝ × ℝ) : 0 ≤ annularEnergyBump p := by
  let b : ContDiffBump ((0, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  exact b.nonneg

/-- Strict positivity (`annularEnergyBump (0, 1) = 1`) at the center $(0, 1)$. -/
theorem annularEnergyBump_eval_pos : annularEnergyBump (0, 1) = 1 := by
  let b : ContDiffBump ((0, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))

/-- Compactness of the support of `annularEnergyBump`. -/
theorem hasCompactSupport_annularEnergyBump : HasCompactSupport annularEnergyBump := by
  let b : ContDiffBump ((0, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  exact b.hasCompactSupport

/-- For all $\varepsilon \in [0, 1]$, `Function.support annularEnergyBump ⊆ energyShell ε (1 / 4)`.
-/
theorem support_annularEnergyBump_subset_energyShell {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    Function.support annularEnergyBump ⊆ energyShell ε (1 / 4) := by
  intro p hp
  let b : ContDiffBump ((0, 1) : ℝ × ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hmem : p ∈ Function.support (b : ℝ × ℝ → ℝ) := hp
  rw [b.support_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hmem
  have hx : |p.1| < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) hmem
  have hv : |p.2 - 1| < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) hmem
  rw [abs_lt] at hx hv
  rw [mem_energyShell_iff, hamiltonian_apply, confiningPotential_apply]
  have hv_sq : (9 : ℝ) / 16 < p.2 ^ 2 := by nlinarith [hv.1, hv.2]
  have hv_sq_up : p.2 ^ 2 < 25 / 16 := by nlinarith [hv.1, hv.2]
  have hx_sq : p.1 ^ 2 < 1 / 16 := by nlinarith [hx.1, hx.2]
  have hx_sq_nonneg : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
  have hx_quad : p.1 ^ 4 < 1 / 256 := by nlinarith [hx_sq, hx_sq_nonneg]
  have hε0 : 0 ≤ ε := hε.1
  have hε1 : ε ≤ 1 := hε.2
  have hεx : 0 ≤ ε * p.1 ^ 4 / 2 := by positivity
  have hεx_up : ε * p.1 ^ 4 / 2 ≤ 1 * (1 / 256) / 2 := by
    nlinarith [hx_quad, hε0, hε1]
  refine ⟨?_, ?_⟩
  · linarith
  · norm_num at *
    linarith

/-- Smooth compactly supported nonnegative bump centered at $(3/4, 3/4)$ with
$r_{\mathrm{in}} = 1/16$ and $r_{\mathrm{out}} = 1/8$, strictly inside $(0, 2) \times (0, \infty)$.
-/
def firstQuadrantBump (p : ℝ × ℝ) : ℝ :=
  ({ rIn := 1 / 16
     rOut := 1 / 8
     rIn_pos := by norm_num
     rIn_lt_rOut := by norm_num } : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ)) p

/-- Definitional unfolding of `firstQuadrantBump`. -/
theorem firstQuadrantBump_def (p : ℝ × ℝ) :
    firstQuadrantBump p =
      ({ rIn := 1 / 16
         rOut := 1 / 8
         rIn_pos := by norm_num
         rIn_lt_rOut := by norm_num } : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ)) p := rfl

/-- Infinite differentiability of `firstQuadrantBump`. -/
theorem contDiff_firstQuadrantBump : ContDiff ℝ ∞ firstQuadrantBump := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (b : ℝ × ℝ → ℝ)
  exact b.contDiff

/-- Nonnegativity of `firstQuadrantBump`. -/
theorem firstQuadrantBump_nonneg (p : ℝ × ℝ) : 0 ≤ firstQuadrantBump p := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  exact b.nonneg

/-- Strict positivity (`firstQuadrantBump (3 / 4, 3 / 4) = 1`) at $(3/4, 3/4)$. -/
theorem firstQuadrantBump_eval_pos : firstQuadrantBump (3 / 4, 3 / 4) = 1 := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))

/-- Compactness of the support of `firstQuadrantBump`. -/
theorem hasCompactSupport_firstQuadrantBump : HasCompactSupport firstQuadrantBump := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  exact b.hasCompactSupport

/-- Vanishing of `firstQuadrantBump` along the line $x = 0$. -/
theorem firstQuadrantBump_zero_left (v : ℝ) : firstQuadrantBump (0, v) = 0 := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change b (0, v) = 0
  apply b.zero_of_le_dist
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  exact le_trans (by norm_num) (le_max_left _ _)

/-- Support localization: `Function.support firstQuadrantBump ⊆ (5/8, 7/8) × (5/8, 7/8)`. -/
theorem support_firstQuadrantBump_subset :
    Function.support firstQuadrantBump ⊆
      Set.Ioo (5 / 8 : ℝ) (7 / 8) ×ˢ Set.Ioo (5 / 8 : ℝ) (7 / 8) := by
  intro p hp
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hmem : p ∈ Function.support (b : ℝ × ℝ → ℝ) := hp
  rw [b.support_eq, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hmem
  have hx : |p.1 - 3 / 4| < 1 / 8 := lt_of_le_of_lt (le_max_left _ _) hmem
  have hv : |p.2 - 3 / 4| < 1 / 8 := lt_of_le_of_lt (le_max_right _ _) hmem
  rw [abs_lt] at hx hv
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma firstQuadrantBump_eq_one_on_core {y v : ℝ}
    (hy : y ∈ Set.Icc (11 / 16 : ℝ) (13 / 16)) (hv : v ∈ Set.Icc (11 / 16 : ℝ) (13 / 16)) :
    firstQuadrantBump (y, v) = 1 := by
  let b : ContDiffBump ((3 / 4, 3 / 4) : ℝ × ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change b (y, v) = 1
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)

private lemma mul_firstQuadrantBump_nonneg (y v : ℝ) :
    0 ≤ v * firstQuadrantBump (y, v) := by
  by_cases hp : (y, v) ∈ Function.support firstQuadrantBump
  · have hv := (support_firstQuadrantBump_subset hp).2
    exact mul_nonneg (by linarith [hv.1]) (firstQuadrantBump_nonneg (y, v))
  · have h0 : firstQuadrantBump (y, v) = 0 := Function.notMem_support.mp hp
    rw [h0, mul_zero]

private lemma integral_mul_firstQuadrantBump_pos :
    0 < ∫ y in (0 : ℝ)..2, ∫ v : ℝ, v * firstQuadrantBump (y, v) := by
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ p.2 * firstQuadrantBump p) :=
    continuous_snd.mul contDiff_firstQuadrantBump.continuous
  have hcs_prod : HasCompactSupport (fun p : ℝ × ℝ ↦ p.2 * firstQuadrantBump p) :=
    hasCompactSupport_firstQuadrantBump.mul_left
  have hcont_I : Continuous (fun y : ℝ ↦ ∫ v : ℝ, v * firstQuadrantBump (y, v)) :=
    continuous_velIntegral_of_compactSupport hcont_prod hcs_prod
  have hnonneg_I : ∀ y : ℝ, 0 ≤ ∫ v : ℝ, v * firstQuadrantBump (y, v) := fun y ↦
    integral_nonneg fun v ↦ mul_firstQuadrantBump_nonneg y v
  have hint_slice : ∀ y : ℝ, Integrable (fun v : ℝ ↦ v * firstQuadrantBump (y, v)) := by
    intro y
    refine Continuous.integrable_of_hasCompactSupport
      (hcont_prod.comp (continuous_const.prodMk continuous_id)) ?_
    obtain ⟨M, _, _, hM_zero⟩ := integral_eq_intervalIntegral_of_compactSupport hcs_prod
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
      fun v hv ↦ ?_
    by_contra hnot
    apply hv
    apply hM_zero y v
    by_contra hlt
    push Not at hlt
    exact hnot ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  let core : Set ℝ := Set.Icc (11 / 16 : ℝ) (13 / 16)
  have hcore_sub_two : core ⊆ Set.Ioc (0 : ℝ) 2 :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hbox_lower : ∀ y ∈ core, (11 : ℝ) / 128 ≤ ∫ v : ℝ, v * firstQuadrantBump (y, v) := by
    intro y hy
    have hset_le : (∫ v in core, v * firstQuadrantBump (y, v)) ≤
        ∫ v : ℝ, v * firstQuadrantBump (y, v) :=
      setIntegral_le_integral (hint_slice y) (ae_of_all _ fun v ↦ mul_firstQuadrantBump_nonneg y v)
    have hconst_le : (∫ v in core, (11 / 16 : ℝ)) ≤
        ∫ v in core, v * firstQuadrantBump (y, v) := by
      refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        (hint_slice y).integrableOn measurableSet_Icc fun v hv ↦ ?_
      rw [firstQuadrantBump_eq_one_on_core hy hv, mul_one]
      exact hv.1
    have hconst_eval : (∫ _ in core, (11 / 16 : ℝ)) = 11 / 128 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hint_I : IntegrableOn (fun y : ℝ ↦ ∫ v : ℝ, v * firstQuadrantBump (y, v)) (Set.Ioc 0 2) :=
    (hcont_I.intervalIntegrable 0 2).def'.mono_set (by simp [Set.uIoc_of_le])
  have hset_le2 : (∫ y in core, ∫ v : ℝ, v * firstQuadrantBump (y, v)) ≤
      ∫ y in Set.Ioc (0 : ℝ) 2, ∫ v : ℝ, v * firstQuadrantBump (y, v) :=
    setIntegral_mono_set hint_I (ae_of_all _ hnonneg_I) (ae_of_all _ fun y hy ↦ hcore_sub_two hy)
  have hconst_le2 : (∫ _ in core, (11 / 128 : ℝ)) ≤
      ∫ y in core, ∫ v : ℝ, v * firstQuadrantBump (y, v) :=
    setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (hint_I.mono_set hcore_sub_two) measurableSet_Icc hbox_lower
  have hpos_const : (0 : ℝ) < ∫ _ in core, (11 / 128 : ℝ) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

/-- Sign discrepancy for the Poisson-potential time-derivative formula at $t = 0$, $x' = 2$, and
$\varepsilon = 1 / 10$ for any smooth compactly supported transport solution with initial datum
`firstQuadrantBump`: the true derivative $\partial_t \varphi(0, 2)$ is strictly negative, whereas
the unsigned integral $\int_0^2 \int_{\mathbb{R}} v [f(0, y, v) - f(0, 0, v)]\, dv\, dy$ is
strictly positive. -/
theorem lem_phi_t_sign_discrepancy_at_zero {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution (1 / 10) f)
    (hf_supp : ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ,
      ∀ t ∈ Set.Icc (-T) T, ∀ x v : ℝ, R < |x| ∨ R < |v| → f t (x, v) = 0)
    (hf₀ : f 0 = firstQuadrantBump) :
    deriv (fun s ↦ poissonPotential f s 2) 0 < 0 ∧
      0 < ∫ y in (0 : ℝ)..2, ∫ v : ℝ, v * (f 0 (y, v) - f 0 (0, v)) := by
  have hint_eq : (∫ y in (0 : ℝ)..2, ∫ v : ℝ, v * (f 0 (y, v) - f 0 (0, v))) =
      ∫ y in (0 : ℝ)..2, ∫ v : ℝ, v * firstQuadrantBump (y, v) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [hf₀, firstQuadrantBump_zero_left, sub_zero]
  have hpos := integral_mul_firstQuadrantBump_pos
  rw [← hint_eq] at hpos
  refine ⟨?_, hpos⟩
  rw [deriv_time_poissonPotential hf hf_supp 0 2]
  linarith

end BumpWitnesses

end Papers.arxiv_2109_12402
