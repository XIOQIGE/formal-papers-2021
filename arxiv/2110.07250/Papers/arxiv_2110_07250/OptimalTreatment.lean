module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, "A mathematical justification for
metronomic chemotherapy in oncology", arXiv:2110.07250 (2021-10-14),
https://arxiv.org/abs/2110.07250. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2110_07250.Pharmacokinetics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Optimal Curative and Palliative Treatments for Metronomic Chemotherapy

This module formalizes the exact optimal solutions of the approximate mixed-integer nonlinear
optimization problems $(\hat{P}_1)$ (curative approach) and $(\hat{P}_2)$ (palliative approach)
from Sections 2.1 and 2.2 of Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, *A
mathematical justification for metronomic chemotherapy in oncology* (`arXiv:2110.07250`).

Specifically, for dosage bounds $0 < d_{\min} \le d_{\max}$ and scaled Emax threshold
$\tilde{k}_2 = k_2 / \sigma > 0$:

1. **Curative problem $(\hat{P}_1)$ and $(\hat{P}_1^N)$** with cumulative dose $D > 0$:
   - For each integer $N \in [\lceil D / d_{\max} \rceil, \lfloor D / d_{\min} \rfloor]$
     (`Papers.arxiv_2110_07250.IsCurativeFeasibleCount`), maximizing `approxObj k₂Tilde d`
     subject to $\sum_{i=1}^N d_i = D$ and $d_{\min} \le d_i \le d_{\max}$ has the unique global
     maximizer $\hat{d}_i = D / N$ (`Papers.arxiv_2110_07250.curativeFixedN_unique_optimal`).
   - Across all feasible $(N, d)$, the auxiliary function $\varphi_1(x) = (1 / x + 1)^x$ is
     strictly increasing on $(0, \infty)$ (`Papers.arxiv_2110_07250.strictMonoOn_phi1`), so the
     unique global optimal number of doses is $\hat{N} = \lfloor D / d_{\min} \rfloor$ with equal
     doses $\hat{d}_i = D / \hat{N}$ (`Papers.arxiv_2110_07250.curative_unique_optimal`).
   - Monotonicity with respect to $d_{\min}$ (`Papers.arxiv_2110_07250.curative_optVal_anti_dMin`):
     smaller $d_{\min}$ increases the optimal curative objective.

2. **Palliative problem $(\hat{P}_2)$ and $(\hat{P}_2^N)$** with threshold $\tilde{T}_R > 0$:
   - Setting $N_{\min} = \lceil \tilde{T}_R / \log(d_{\max} / \tilde{k}_2 + 1) \rceil$ and
     $N_{\max} = \lceil \tilde{T}_R / \log(d_{\min} / \tilde{k}_2 + 1) \rceil$:
   - For each $N \in [N_{\min}, N_{\max} - 1]$
     (`Papers.arxiv_2110_07250.palliativeFixedN_unique_optimal`), minimizing $\sum_{i=1}^N d_i$
     subject to `approxObj k₂Tilde d ≥ exp(TtildeR)` and $d_{\min} \le d_i \le d_{\max}$ has the
     unique global minimizer $\hat{d}_i = \tilde{k}_2 (e^{\tilde{T}_R / N} - 1)$.
   - For $N = N_{\max}$ (`Papers.arxiv_2110_07250.palliativeMaxN_unique_optimal`), the unique global
     minimizer is $\hat{d}_i = d_{\min}$.
   - Across all feasible $(N, d)$ (`Papers.arxiv_2110_07250.palliative_global_optimal`), the
     auxiliary function $\varphi_2(x) = x (e^{1 / x} - 1)$ is strictly decreasing on $(0, \infty)$
     (`Papers.arxiv_2110_07250.strictAntiOn_phi2`), so a global optimal solution is either
     $(N_{\max} - 1, d^*)$ or $(N_{\max}, d_{\min})$ depending on whether
     $(N_{\max} - 1) d^* \le N_{\max} d_{\min}$, with asymptotic bound
     $d_{\min} \le d^* \le \frac{N_{\max}}{N_{\max} - 1} d_{\min}$ and monotonicity in $d_{\min}$.
   - Explicit witnesses for both branches of Corollary 2 (`Remark 2(i)`) and the trivial
     $\tilde{T}_R \le 0$ regime (`Remark 2(ii)`).

## Main declarations

- `Papers.arxiv_2110_07250.IsCurativeFeasible`, `Papers.arxiv_2110_07250.IsCurativeFeasibleCount`,
  `Papers.arxiv_2110_07250.curativeEqualDose`: curative feasibility and equal-dose vector.
- `Papers.arxiv_2110_07250.IsPalliativeFeasible`, `Papers.arxiv_2110_07250.palliativeMinCount`,
  `Papers.arxiv_2110_07250.palliativeMaxCount`, `Papers.arxiv_2110_07250.palliativeEqualDose`:
  palliative feasibility, $N_{\min}$, $N_{\max}$, and equal-dose vector.
- `Papers.arxiv_2110_07250.phi1`, `Papers.arxiv_2110_07250.phi2`,
  `Papers.arxiv_2110_07250.strictMonoOn_phi1`, `Papers.arxiv_2110_07250.strictAntiOn_phi2`:
  auxiliary functions $\varphi_1$ and $\varphi_2$ and their strict monotonicity.
- `Papers.arxiv_2110_07250.curativeFixedN_unique_optimal`,
  `Papers.arxiv_2110_07250.curative_unique_optimal`,
  `Papers.arxiv_2110_07250.curative_optVal_anti_dMin`: Theorem 2 and Corollary 1.
- `Papers.arxiv_2110_07250.palliativeFixedN_unique_optimal`,
  `Papers.arxiv_2110_07250.palliativeMaxN_unique_optimal`,
  `Papers.arxiv_2110_07250.palliative_global_optimal`,
  `Papers.arxiv_2110_07250.palliative_branch_a_witness`,
  `Papers.arxiv_2110_07250.palliative_branch_b_witness`: Theorem 3, Corollary 2, and Remark 2.

## Source correspondence

Formalization of Sections 2.1 and 2.2 (Theorem 2 `\label{teoremaMaxP1ENbigLambda}`, Corollary 1
`\label{coroteoremaMaxP1EN}`, `\eqref{H1}`, `\eqref{condNb}`, `\eqref{hatP1EN}`, Theorem 3
`\label{teoremaMaxP2ENbigLambda}`, Corollary 2 `\label{coroteoremaMaxP2ENbigLambda}`,
`\eqref{H2}`, `\eqref{H2b}`, `\eqref{feasibleTildeP2EN}`, `\eqref{solf2}`, and Remark 2(i)–(iv))
of Luis A. Fernández, Cecilia Pola, and Judith Sáinz-Pardo, *A mathematical justification for
metronomic chemotherapy in oncology*, `arXiv:2110.07250` (2021-10-14).

## Formalization Notes

- In Corollary 2 (`\label{coroteoremaMaxP2ENbigLambda}`), hypothesis `\eqref{H2}` alone allows
  $N_{\min} = N_{\max}$, in which case the Theorem 3 interval $[N_{\min}, N_{\max} - 1]$ is empty
  and case (a) can propose an infeasible dose vector (see `cor2_nMin_eq_nMax_counterexample` in
  `Synthesis.lean` and `README.md#formalization-notes`). `palliative_global_optimal` states
  both the $N_{\min} < N_{\max}$ dichotomy and the $N_{\min} = N_{\max}$ boundary regime explicitly.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2110_07250

/-! ### Definitions and Basic Evaluation API -/

section Definitions

/-- Total cumulative dose $f_2(N, d) = \sum_{i=1}^N d_i$. -/
def totalDose {N : ℕ} (d : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, d i

/-- Definitional unfolding of `Papers.arxiv_2110_07250.totalDose`. -/
theorem totalDose_def {N : ℕ} (d : Fin N → ℝ) :
    totalDose d = ∑ i : Fin N, d i :=
  rfl

@[simp]
theorem totalDose_zero {N : ℕ} : totalDose (0 : Fin N → ℝ) = 0 := by
  simp [totalDose_def]

@[simp]
theorem totalDose_const {N : ℕ} (c : ℝ) :
    totalDose (fun _ : Fin N ↦ c) = (N : ℝ) * c := by
  simp [totalDose_def, nsmul_eq_mul]

/-- Feasibility predicate for the curative problem $(\hat{P}_1)$ and $(\hat{P}_1^N)$. -/
def IsCurativeFeasible {N : ℕ} (dMin dMax D : ℝ) (d : Fin N → ℝ) : Prop :=
  totalDose d = D ∧ ∀ i : Fin N, d i ∈ Icc dMin dMax

/-- Definitional unfolding of `Papers.arxiv_2110_07250.IsCurativeFeasible`. -/
theorem isCurativeFeasible_def {N : ℕ} (dMin dMax D : ℝ) (d : Fin N → ℝ) :
    IsCurativeFeasible dMin dMax D d ↔ totalDose d = D ∧ ∀ i : Fin N, d i ∈ Icc dMin dMax :=
  Iff.rfl

/-- Feasibility condition on the dose count $N \ge 1$ requiring $N d_{\min} \le D \le N d_{\max}$
for cumulative dose $D$ and individual dose bounds $[d_{\min}, d_{\max}]$. -/
def IsCurativeFeasibleCount (dMin dMax D : ℝ) (N : ℕ) : Prop :=
  0 < N ∧ D ≤ (N : ℝ) * dMax ∧ (N : ℝ) * dMin ≤ D

/-- Definitional unfolding of `Papers.arxiv_2110_07250.IsCurativeFeasibleCount`. -/
theorem isCurativeFeasibleCount_def (dMin dMax D : ℝ) (N : ℕ) :
    IsCurativeFeasibleCount dMin dMax D N ↔
      0 < N ∧ D ≤ (N : ℝ) * dMax ∧ (N : ℝ) * dMin ≤ D :=
  Iff.rfl

/-- Equal-dose curative vector $\hat{d}_i = D / N$. -/
noncomputable def curativeEqualDose (D : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ D / (N : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.curativeEqualDose`. -/
theorem curativeEqualDose_def (D : ℝ) (N : ℕ) (i : Fin N) :
    curativeEqualDose D N i = D / (N : ℝ) :=
  rfl

@[simp]
theorem totalDose_curativeEqualDose (D : ℝ) {N : ℕ} (hN : 0 < N) :
    totalDose (curativeEqualDose D N) = D := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [totalDose_def, curativeEqualDose, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ D hne

/-- Auxiliary function $\varphi_1(x) = (1 / x + 1)^x$ for $x > 0$. -/
noncomputable def phi1 (x : ℝ) : ℝ :=
  (1 / x + 1) ^ x

/-- Definitional unfolding of `Papers.arxiv_2110_07250.phi1`. -/
theorem phi1_def (x : ℝ) : phi1 x = (1 / x + 1) ^ x :=
  rfl

/-- Auxiliary function $\varphi_2(x) = x (e^{1 / x} - 1)$ for $x > 0$. -/
noncomputable def phi2 (x : ℝ) : ℝ :=
  x * (Real.exp (1 / x) - 1)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.phi2`. -/
theorem phi2_def (x : ℝ) : phi2 x = x * (Real.exp (1 / x) - 1) :=
  rfl

/-- Lower bound $N_{\min} = \lceil \tilde{T}_R / \log(d_{\max} / \tilde{k}_2 + 1) \rceil$
for the palliative problem $(\hat{P}_2)$. -/
noncomputable def palliativeMinCount (k₂Tilde dMax TtildeR : ℝ) : ℕ :=
  ⌈TtildeR / Real.log (dMax / k₂Tilde + 1)⌉₊

/-- Definitional unfolding of `Papers.arxiv_2110_07250.palliativeMinCount`. -/
theorem palliativeMinCount_def (k₂Tilde dMax TtildeR : ℝ) :
    palliativeMinCount k₂Tilde dMax TtildeR = ⌈TtildeR / Real.log (dMax / k₂Tilde + 1)⌉₊ :=
  rfl

/-- Upper threshold $N_{\max} = \lceil \tilde{T}_R / \log(d_{\min} / \tilde{k}_2 + 1) \rceil$
for the palliative problem $(\hat{P}_2)$. -/
noncomputable def palliativeMaxCount (k₂Tilde dMin TtildeR : ℝ) : ℕ :=
  ⌈TtildeR / Real.log (dMin / k₂Tilde + 1)⌉₊

/-- Definitional unfolding of `Papers.arxiv_2110_07250.palliativeMaxCount`. -/
theorem palliativeMaxCount_def (k₂Tilde dMin TtildeR : ℝ) :
    palliativeMaxCount k₂Tilde dMin TtildeR = ⌈TtildeR / Real.log (dMin / k₂Tilde + 1)⌉₊ :=
  rfl

/-- Feasibility predicate for the palliative problem $(\hat{P}_2)$ and $(\hat{P}_2^N)$. -/
def IsPalliativeFeasible {N : ℕ} (k₂Tilde dMin dMax TtildeR : ℝ) (d : Fin N → ℝ) : Prop :=
  Real.exp TtildeR ≤ approxObj k₂Tilde d ∧ ∀ i : Fin N, d i ∈ Icc dMin dMax

/-- Definitional unfolding of `Papers.arxiv_2110_07250.IsPalliativeFeasible`. -/
theorem isPalliativeFeasible_def {N : ℕ} (k₂Tilde dMin dMax TtildeR : ℝ) (d : Fin N → ℝ) :
    IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d ↔
      Real.exp TtildeR ≤ approxObj k₂Tilde d ∧ ∀ i : Fin N, d i ∈ Icc dMin dMax :=
  Iff.rfl

/-- Equal-dose palliative vector $\hat{d}_i = \tilde{k}_2 (e^{\tilde{T}_R / N} - 1)$. -/
noncomputable def palliativeEqualDose (k₂Tilde TtildeR : ℝ) (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1)

/-- Definitional unfolding of `Papers.arxiv_2110_07250.palliativeEqualDose`. -/
theorem palliativeEqualDose_def (k₂Tilde TtildeR : ℝ) (N : ℕ) (i : Fin N) :
    palliativeEqualDose k₂Tilde TtildeR N i = k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) :=
  rfl

@[simp]
theorem totalDose_palliativeEqualDose (k₂Tilde TtildeR : ℝ) (N : ℕ) :
    totalDose (palliativeEqualDose k₂Tilde TtildeR N) =
      (N : ℝ) * (k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1)) := by
  simp [totalDose_def, palliativeEqualDose, nsmul_eq_mul]

end Definitions

/-! ### Monotonicity of Auxiliary Functions $\varphi_1$ and $\varphi_2$ -/

section AuxiliaryMonotonicity

private lemma log_one_add_inv_sub_gt_zero {x : ℝ} (hx : 0 < x) :
    0 < Real.log (1 / x + 1) - 1 / (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hinv_pos : 0 < x / (x + 1) := div_pos hx hx1
  have hneq1 : x / (x + 1) ≠ 1 := by
    intro h
    have h1 : x = x + 1 := (div_eq_one_iff_eq hx1.ne').1 h
    linarith
  have hlt := Real.log_lt_sub_one_of_pos hinv_pos hneq1
  have hlog_inv : Real.log (1 / x + 1) = -Real.log (x / (x + 1)) := by
    have heq : (1 / x + 1) = (x / (x + 1))⁻¹ := by field_simp [hx.ne', hx1.ne']; ring
    rw [heq, Real.log_inv]
  have hrhs : -(x / (x + 1) - 1) = 1 / (x + 1) := by field_simp [hx1.ne']; ring
  linarith

/-- The auxiliary function $\varphi_1(x) = (1 / x + 1)^x$ is strictly increasing on $(0, \infty)$.
-/
theorem strictMonoOn_phi1 : StrictMonoOn phi1 (Ioi 0) := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log (1 / x + 1)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    intro x (hx : 0 < x)
    have hpos : 0 < 1 / x + 1 := by positivity
    exact (continuousAt_id.mul
      (((continuousAt_const.div continuousAt_id hx.ne').add continuousAt_const).log
        hpos.ne')).continuousWithinAt
  have hg_deriv : ∀ x ∈ interior (Ioi (0 : ℝ)), 0 < deriv g x := by
    intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have hx1 : 0 < x + 1 := by linarith
    have hpos : 0 < 1 / x + 1 := by positivity
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 / y + 1) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using ((hasDerivAt_inv hx_pos.ne').add_const (1 : ℝ))
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 / y + 1)) (-(x ^ 2)⁻¹ / (1 / x + 1)) x :=
      h1.log hpos.ne'
    have hmul : HasDerivAt g
        (1 * Real.log (1 / x + 1) + x * (-(x ^ 2)⁻¹ / (1 / x + 1))) x :=
      (hasDerivAt_id x).mul hlog
    rw [hmul.deriv]
    have hsimpl : 1 * Real.log (1 / x + 1) + x * (-(x ^ 2)⁻¹ / (1 / x + 1)) =
        Real.log (1 / x + 1) - 1 / (x + 1) := by
      field_simp [hx_pos.ne', hx1.ne']
      ring
    rw [hsimpl]
    exact log_one_add_inv_sub_gt_zero hx_pos
  have hg_mono : StrictMonoOn g (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hg_cont hg_deriv
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hlt := hg_mono hx hy hxy
  have hx_pos : 0 < 1 / x + 1 := by positivity
  have hy_pos : 0 < 1 / y + 1 := by positivity
  rw [phi1_def, phi1_def, Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hy_pos]
  exact Real.exp_lt_exp.2 (by simpa only [g, mul_comm] using hlt)

/-- The auxiliary function $\varphi_2(x) = x (e^{1 / x} - 1)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_phi2 : StrictAntiOn phi2 (Ioi 0) := by
  have hcont : ContinuousOn phi2 (Ioi 0) := by
    intro x (hx : 0 < x)
    have hc : ContinuousAt (fun y : ℝ ↦ y * (Real.exp (1 / y) - 1)) x :=
      continuousAt_id.mul
        ((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id hx.ne')).sub continuousAt_const)
    exact hc.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Ioi (0 : ℝ)), deriv phi2 x < 0 := by
    intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx_pos.ne'
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (1 / y) - 1)
        (Real.exp (1 / x) * -(x ^ 2)⁻¹) x :=
      (h1.exp).sub_const 1
    have hmul : HasDerivAt phi2
        (1 * (Real.exp (1 / x) - 1) + x * (Real.exp (1 / x) * -(x ^ 2)⁻¹)) x :=
      (hasDerivAt_id x).mul hexp
    rw [hmul.deriv]
    have hsimpl : 1 * (Real.exp (1 / x) - 1) + x * (Real.exp (1 / x) * -(x ^ 2)⁻¹) =
        Real.exp (1 / x) * (1 - 1 / x) - 1 := by
      field_simp [hx_pos.ne']
      ring
    rw [hsimpl]
    have hne : -(1 / x) ≠ 0 := neg_ne_zero.2 (one_div_pos.2 hx_pos).ne'
    have hlt := Real.add_one_lt_exp hne
    have h2 : 1 - 1 / x < Real.exp (-(1 / x)) := by linarith
    have hmul_pos := mul_lt_mul_of_pos_left h2 (Real.exp_pos (1 / x))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul_pos
    linarith
  exact strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont hderiv

end AuxiliaryMonotonicity

/-! ### Shared AM–GM Helpers for `approxObj` -/

section AmGmHelpers

private lemma prod_add_one_div_le_pow {N : ℕ} (hN : 0 < N) {k₂Tilde D : ℝ} (hk : 0 < k₂Tilde)
    {d : Fin N → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i) (hd_sum : totalDose d = D) :
    approxObj k₂Tilde d ≤ (D / ((N : ℝ) * k₂Tilde) + 1) ^ N ∧
      (approxObj k₂Tilde d = (D / ((N : ℝ) * k₂Tilde) + 1) ^ N ↔
        ∀ i : Fin N, d i = D / (N : ℝ)) := by
  let w : Fin N → ℝ := fun _ ↦ 1 / (N : ℝ)
  let z : Fin N → ℝ := fun i ↦ d i / k₂Tilde + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hw_pos : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 < w i := fun _ _ ↦ one_div_pos.2 hN_pos
  have hw_sum : ∑ i : Fin N, w i = 1 := by
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hN_pos.ne'
  have hz_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ z i := fun i _ ↦
    add_nonneg (div_nonneg (hd_nonneg i) hk.le) zero_le_one
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z
    (fun i hi ↦ (hw_pos i hi).le) hw_sum hz_nonneg
  have hprod_eq : (∏ i : Fin N, z i ^ w i) = (approxObj k₂Tilde d) ^ (1 / (N : ℝ)) := by
    rw [approxObj_def, ← Real.finsetProd_rpow _ _ (fun i hi ↦ hz_nonneg i hi)]
  have hsum_eq : ∑ i : Fin N, w i * z i = D / ((N : ℝ) * k₂Tilde) + 1 := by
    change ∑ i : Fin N, (1 / (N : ℝ)) * (d i / k₂Tilde + 1) = _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, ← totalDose_def, hd_sum]
    field_simp [hN_pos.ne', hk.ne']
  rw [hprod_eq, hsum_eq] at hamgm
  have hobj_nonneg : 0 ≤ approxObj k₂Tilde d :=
    Finset.prod_nonneg fun i hi ↦ hz_nonneg i hi
  have hrhs_nonneg : 0 ≤ D / ((N : ℝ) * k₂Tilde) + 1 :=
    (Real.rpow_nonneg hobj_nonneg _).trans hamgm
  have hpow_le : approxObj k₂Tilde d ≤ (D / ((N : ℝ) * k₂Tilde) + 1) ^ N := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hobj_nonneg _) hamgm hN_pos.le
    rw [← Real.rpow_mul hobj_nonneg, one_div_mul_cancel hN_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h
    exact h
  refine ⟨hpow_le, ?_⟩
  have heq_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ w z
    hw_pos hw_sum hz_nonneg
  rw [hprod_eq, hsum_eq] at heq_iff
  constructor
  · intro heq i
    have hpow_eq : (approxObj k₂Tilde d) ^ (1 / (N : ℝ)) = D / ((N : ℝ) * k₂Tilde) + 1 := by
      rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hrhs_nonneg, mul_one_div_cancel hN_pos.ne',
        Real.rpow_one]
    have hall := heq_iff.1 hpow_eq
    have havg : z i = ∑ j : Fin N, w j * z j := by
      have h1 : ∑ j : Fin N, w j * z j = ∑ j : Fin N, w j * z i :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hall j (mem_univ j) i (mem_univ i)]
      rw [h1, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hsum_eq] at havg
    dsimp [z] at havg
    have hd_div : d i / k₂Tilde = D / ((N : ℝ) * k₂Tilde) := by linarith
    calc d i = (d i / k₂Tilde) * k₂Tilde := (div_mul_cancel₀ _ hk.ne').symm
      _ = (D / ((N : ℝ) * k₂Tilde)) * k₂Tilde := by rw [hd_div]
      _ = D / (N : ℝ) := by field_simp [hN_pos.ne', hk.ne']
  · intro hi
    rw [approxObj_def]
    have hterm : ∀ i : Fin N, d i / k₂Tilde + 1 = D / ((N : ℝ) * k₂Tilde) + 1 := fun i ↦ by
      rw [hi i]
      field_simp [hN_pos.ne', hk.ne']
    simp [hterm]

private lemma totalDose_ge_of_approxObj_ge {N : ℕ} (hN : 0 < N) {k₂Tilde TtildeR : ℝ}
    (hk : 0 < k₂Tilde) {d : Fin N → ℝ} (hd_nonneg : ∀ i, 0 ≤ d i)
    (hobj : Real.exp TtildeR ≤ approxObj k₂Tilde d) :
    (N : ℝ) * k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) ≤ totalDose d ∧
      (totalDose d = (N : ℝ) * k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) ↔
        ∀ i : Fin N, d i = k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  obtain ⟨hle, heq_iff⟩ := prod_add_one_div_le_pow hN hk hd_nonneg (D := totalDose d) rfl
  have hpow_ge : Real.exp TtildeR ≤ (totalDose d / ((N : ℝ) * k₂Tilde) + 1) ^ N := hobj.trans hle
  have hrhs_nonneg : 0 ≤ totalDose d / ((N : ℝ) * k₂Tilde) + 1 :=
    add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity)) zero_le_one
  have hroot : Real.exp (TtildeR / (N : ℝ)) ≤ totalDose d / ((N : ℝ) * k₂Tilde) + 1 := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le (by simpa [← Real.rpow_natCast] using hpow_ge)
      (one_div_nonneg.2 hN_pos.le)
    rw [← Real.exp_mul, ← Real.rpow_mul hrhs_nonneg, mul_one_div_cancel hN_pos.ne',
      Real.rpow_one] at h
    simpa [div_eq_mul_inv] using h
  have hsum_ge : (N : ℝ) * k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) ≤ totalDose d := by
    have h1 : Real.exp (TtildeR / (N : ℝ)) - 1 ≤ totalDose d / ((N : ℝ) * k₂Tilde) := by linarith
    have h2 := (le_div_iff₀ (by positivity : 0 < (N : ℝ) * k₂Tilde)).1 h1
    simpa [mul_comm] using h2
  refine ⟨hsum_ge, ?_⟩
  constructor
  · intro heq
    have hdiv_eq : totalDose d / ((N : ℝ) * k₂Tilde) + 1 = Real.exp (TtildeR / (N : ℝ)) := by
      rw [heq]
      field_simp [hN_pos.ne', hk.ne']
      ring
    have hpow_eq : (totalDose d / ((N : ℝ) * k₂Tilde) + 1) ^ N = Real.exp TtildeR := by
      rw [hdiv_eq, ← Real.rpow_natCast, ← Real.exp_mul]
      congr 1
      field_simp [hN_pos.ne']
    have hobj_eq : approxObj k₂Tilde d = (totalDose d / ((N : ℝ) * k₂Tilde) + 1) ^ N :=
      le_antisymm hle (hpow_eq ▸ hobj)
    have hconst := (heq_iff.1 hobj_eq)
    intro i
    rw [hconst i, heq]
    field_simp [hN_pos.ne', hk.ne']
  · intro hi
    have hconst : totalDose d = (N : ℝ) * (k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1)) := by
      simp [totalDose_def, hi, nsmul_eq_mul]
    rw [hconst]
    ring

end AmGmHelpers

/-! ### Curative Approach: Theorem 2 and Corollary 1 -/

section CurativeOptimization

/-- Feasibility characterization for $(\hat{P}_1)$: a feasible vector of length $N$ exists if and
only if $N \ge 1$ and $N d_{\min} \le D \le N d_{\max}$. -/
theorem isCurativeFeasibleCount_iff_exists {dMin dMax D : ℝ} (hD : 0 < D) (N : ℕ) :
    IsCurativeFeasibleCount dMin dMax D N ↔ ∃ d : Fin N → ℝ, IsCurativeFeasible dMin dMax D d := by
  constructor
  · rintro ⟨hN, hup, hlow⟩
    refine ⟨curativeEqualDose D N, totalDose_curativeEqualDose D hN, fun _ ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    exact ⟨(le_div_iff₀ hN_pos).2 (by simpa [mul_comm] using hlow),
      (div_le_iff₀ hN_pos).2 (by simpa [mul_comm] using hup)⟩
  · rintro ⟨d, hsum, hbox⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [totalDose_def] at hsum; linarith
    · refine ⟨hN, ?_, ?_⟩
      · calc D = ∑ i : Fin N, d i := hsum.symm
          _ ≤ ∑ _i : Fin N, dMax := Finset.sum_le_sum fun i _ ↦ (hbox i).2
          _ = (N : ℝ) * dMax := by simp [nsmul_eq_mul]
      · calc (N : ℝ) * dMin = ∑ _i : Fin N, dMin := by simp [nsmul_eq_mul]
          _ ≤ ∑ i : Fin N, d i := Finset.sum_le_sum fun i _ ↦ (hbox i).1
          _ = D := hsum

/-- Equivalence between `IsCurativeFeasibleCount` and ceiling/floor bounds
$\lceil D / d_{\max} \rceil \le N \le \lfloor D / d_{\min} \rfloor$. -/
theorem isCurativeFeasibleCount_iff_ceil_floor {dMin dMax D : ℝ} (hD : 0 < D) (hdMin : 0 < dMin)
    (hdMax : dMin ≤ dMax) (N : ℕ) :
    IsCurativeFeasibleCount dMin dMax D N ↔
      ⌈D / dMax⌉₊ ≤ N ∧ N ≤ ⌊D / dMin⌋₊ := by
  have hdMax_pos : 0 < dMax := hdMin.trans_le hdMax
  have h1 : ⌈D / dMax⌉₊ ≤ N ↔ D ≤ (N : ℝ) * dMax := by
    rw [Nat.ceil_le, div_le_iff₀ hdMax_pos]
  have h2 : N ≤ ⌊D / dMin⌋₊ ↔ (N : ℝ) * dMin ≤ D := by
    rw [Nat.le_floor_iff (div_nonneg hD.le hdMin.le), le_div_iff₀ hdMin]
  constructor
  · rintro ⟨_, hup, hlow⟩; exact ⟨h1.2 hup, h2.2 hlow⟩
  · rintro ⟨hc, hf⟩
    have hN_pos : 0 < N := (Nat.ceil_pos.2 (div_pos hD hdMax_pos)).trans_le hc
    exact ⟨hN_pos, h1.1 hc, h2.1 hf⟩

/-- For any feasible $N$, the equal-dose vector $\hat{d}_i = D / N$ is the unique global maximizer
of `approxObj k₂Tilde` subject to `IsCurativeFeasible dMin dMax D`. -/
theorem curativeFixedN_unique_optimal {k₂Tilde dMin dMax D : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) {N : ℕ} (hN : IsCurativeFeasibleCount dMin dMax D N) :
    IsCurativeFeasible dMin dMax D (curativeEqualDose D N) ∧
      approxObj k₂Tilde (curativeEqualDose D N) = (D / ((N : ℝ) * k₂Tilde) + 1) ^ N ∧
      (∀ d : Fin N → ℝ, IsCurativeFeasible dMin dMax D d →
        approxObj k₂Tilde d ≤ approxObj k₂Tilde (curativeEqualDose D N) ∧
        (approxObj k₂Tilde d = approxObj k₂Tilde (curativeEqualDose D N) →
          d = curativeEqualDose D N)) := by
  have hN_pos : 0 < N := hN.1
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hfeas : IsCurativeFeasible dMin dMax D (curativeEqualDose D N) :=
    ⟨totalDose_curativeEqualDose D hN_pos, fun _ ↦
      ⟨(le_div_iff₀ hN_real).2 (by simpa [mul_comm] using hN.2.2),
        (div_le_iff₀ hN_real).2 (by simpa [mul_comm] using hN.2.1)⟩⟩
  have hval : approxObj k₂Tilde (curativeEqualDose D N) = (D / ((N : ℝ) * k₂Tilde) + 1) ^ N := by
    rw [approxObj_def]
    have hterm : ∀ i : Fin N, curativeEqualDose D N i / k₂Tilde + 1 =
        D / ((N : ℝ) * k₂Tilde) + 1 := fun i ↦ by
      rw [curativeEqualDose_def]
      field_simp [hN_real.ne', hk.ne']
    simp [hterm]
  refine ⟨hfeas, hval, fun d ⟨hsum, hbox⟩ ↦ ?_⟩
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hdMin.le.trans (hbox i).1
  obtain ⟨hle, heq⟩ := prod_add_one_div_le_pow hN_pos hk hd_nonneg hsum
  refine ⟨hval.symm ▸ hle, fun heq_obj ↦ ?_⟩
  ext i
  exact (heq.1 (hval ▸ heq_obj)) i

private lemma approxObj_curativeEqualDose_eq_phi1 {k₂Tilde D : ℝ} (hk : 0 < k₂Tilde)
    (hD : 0 < D) {M : ℕ} (hM : 0 < M) :
    approxObj k₂Tilde (curativeEqualDose D M) =
      (phi1 ((M : ℝ) * k₂Tilde / D)) ^ (D / k₂Tilde) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  rw [approxObj_def]
  have hterm : ∀ _i : Fin M, curativeEqualDose D M _i / k₂Tilde + 1 =
      D / ((M : ℝ) * k₂Tilde) + 1 := fun _ ↦ by
    rw [curativeEqualDose_def]; field_simp [hM_pos.ne', hk.ne']
  simp only [hterm, prod_const, card_univ, Fintype.card_fin]
  have hbase_eq : D / ((M : ℝ) * k₂Tilde) + 1 = 1 / ((M : ℝ) * k₂Tilde / D) + 1 := by
    field_simp [hD.ne', hk.ne', hM_pos.ne']
  rw [phi1_def, hbase_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  field_simp [hD.ne', hk.ne']

/-- Across all curative-feasible pairs $(N, d)$, the unique global maximum of `approxObj k₂Tilde d`
is achieved at $\hat{N} = \lfloor D / d_{\min} \rfloor$ with equal doses $\hat{d}_i = D / \hat{N}$.
-/
theorem curative_unique_optimal {k₂Tilde dMin dMax D : ℝ} (hk : 0 < k₂Tilde)
    (hD : 0 < D) (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax)
    (hH1 : ∃ N : ℕ, IsCurativeFeasibleCount dMin dMax D N) :
    let Nhat := ⌊D / dMin⌋₊
    IsCurativeFeasibleCount dMin dMax D Nhat ∧
      IsCurativeFeasible dMin dMax D (curativeEqualDose D Nhat) ∧
      (∀ (N : ℕ) (d : Fin N → ℝ), IsCurativeFeasible dMin dMax D d →
        approxObj k₂Tilde d ≤ approxObj k₂Tilde (curativeEqualDose D Nhat) ∧
        (approxObj k₂Tilde d = approxObj k₂Tilde (curativeEqualDose D Nhat) →
          N = Nhat ∧ HEq d (curativeEqualDose D Nhat))) := by
  intro Nhat
  obtain ⟨N₀, hN₀⟩ := hH1
  obtain ⟨hc₀, hf₀⟩ := (isCurativeFeasibleCount_iff_ceil_floor hD hdMin hdMax N₀).1 hN₀
  have hNhat_feas : IsCurativeFeasibleCount dMin dMax D Nhat :=
    (isCurativeFeasibleCount_iff_ceil_floor hD hdMin hdMax Nhat).2 ⟨hc₀.trans hf₀, le_rfl⟩
  have hopt_Nhat := curativeFixedN_unique_optimal hk hdMin hNhat_feas
  refine ⟨hNhat_feas, hopt_Nhat.1, fun N d hd_feas ↦ ?_⟩
  have hN_feas : IsCurativeFeasibleCount dMin dMax D N :=
    (isCurativeFeasibleCount_iff_exists hD N).2 ⟨d, hd_feas⟩
  have hN_le_Nhat : N ≤ Nhat :=
    ((isCurativeFeasibleCount_iff_ceil_floor hD hdMin hdMax N).1 hN_feas).2
  have hopt_N := curativeFixedN_unique_optimal hk hdMin hN_feas
  have hle_N := (hopt_N.2.2 d hd_feas).1
  have hstrict_of_lt : N < Nhat →
      approxObj k₂Tilde (curativeEqualDose D N) <
        approxObj k₂Tilde (curativeEqualDose D Nhat) := fun hlt ↦ by
    rw [approxObj_curativeEqualDose_eq_phi1 hk hD hN_feas.1,
      approxObj_curativeEqualDose_eq_phi1 hk hD hNhat_feas.1]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_feas.1
    have hNhat_pos : (0 : ℝ) < (Nhat : ℝ) := Nat.cast_pos.2 hNhat_feas.1
    have harg₁ : (0 : ℝ) < (N : ℝ) * k₂Tilde / D := by positivity
    have harg₂ : (0 : ℝ) < (Nhat : ℝ) * k₂Tilde / D := by positivity
    have harg_lt : (N : ℝ) * k₂Tilde / D < (Nhat : ℝ) * k₂Tilde / D := by gcongr
    have hphi_lt := strictMonoOn_phi1 harg₁ harg₂ harg_lt
    have hphi_pos : 0 < phi1 ((N : ℝ) * k₂Tilde / D) := by
      rw [phi1_def]; exact Real.rpow_pos_of_pos (by positivity) _
    exact Real.rpow_lt_rpow hphi_pos.le hphi_lt (div_pos hD hk)
  have hpow_le : approxObj k₂Tilde (curativeEqualDose D N) ≤
      approxObj k₂Tilde (curativeEqualDose D Nhat) := by
    rcases hN_le_Nhat.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hstrict_of_lt hlt).le
  refine ⟨hle_N.trans hpow_le, fun heq ↦ ?_⟩
  have hN_eq : N = Nhat := by
    by_contra hne
    linarith [hstrict_of_lt (lt_of_le_of_ne hN_le_Nhat hne)]
  subst hN_eq
  exact ⟨rfl, heq_of_eq ((hopt_Nhat.2.2 d hd_feas).2 heq)⟩

/-- Smaller effective dose lower bound $d_{\min}$ yields a larger (or equal) optimal curative
objective $\hat{f}_1(\hat{N}, \hat{d})$. -/
theorem curative_optVal_anti_dMin {k₂Tilde D dMin₁ dMin₂ : ℝ} (hk : 0 < k₂Tilde) (hD : 0 < D)
    (hd₁ : 0 < dMin₁) (hd₁₂ : dMin₁ ≤ dMin₂) (hH : 1 ≤ ⌊D / dMin₂⌋₊) :
    approxObj k₂Tilde (curativeEqualDose D ⌊D / dMin₂⌋₊) ≤
      approxObj k₂Tilde (curativeEqualDose D ⌊D / dMin₁⌋₊) := by
  have hfloor : ⌊D / dMin₂⌋₊ ≤ ⌊D / dMin₁⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_left hD.le hd₁ hd₁₂)
  have hN₂ : 0 < ⌊D / dMin₂⌋₊ := hH
  have hN₁ : 0 < ⌊D / dMin₁⌋₊ := hN₂.trans_le hfloor
  rw [approxObj_curativeEqualDose_eq_phi1 hk hD hN₂,
    approxObj_curativeEqualDose_eq_phi1 hk hD hN₁]
  rcases hfloor.eq_or_lt with heq | hlt
  · rw [heq]
  · have hN₂_pos : (0 : ℝ) < (⌊D / dMin₂⌋₊ : ℝ) := Nat.cast_pos.2 hN₂
    have hN₁_pos : (0 : ℝ) < (⌊D / dMin₁⌋₊ : ℝ) := Nat.cast_pos.2 hN₁
    have harg₂ : (0 : ℝ) < (⌊D / dMin₂⌋₊ : ℝ) * k₂Tilde / D := by positivity
    have harg₁ : (0 : ℝ) < (⌊D / dMin₁⌋₊ : ℝ) * k₂Tilde / D := by positivity
    have harg_lt : ((⌊D / dMin₂⌋₊ : ℝ) * k₂Tilde / D) <
        ((⌊D / dMin₁⌋₊ : ℝ) * k₂Tilde / D) := by gcongr
    have hphi_lt := strictMonoOn_phi1 harg₂ harg₁ harg_lt
    have hphi_pos : 0 < phi1 ((⌊D / dMin₂⌋₊ : ℝ) * k₂Tilde / D) := by
      rw [phi1_def]; exact Real.rpow_pos_of_pos (by positivity) _
    exact (Real.rpow_lt_rpow hphi_pos.le hphi_lt (div_pos hD hk)).le

end CurativeOptimization

/-! ### Palliative Approach: Theorem 3, Corollary 2, and Remark 2 -/

section PalliativeOptimization

private lemma log_one_add_div_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < Real.log (a / k + 1) :=
  Real.log_pos (by linarith [div_pos ha hk])

/-- Every palliative feasible $(N, d)$ satisfies $N \ge N_{\min}$. -/
theorem palliativeMinCount_le_of_feasible {k₂Tilde dMin dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax)
    {N : ℕ} {d : Fin N → ℝ} (hd : IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d) :
    palliativeMinCount k₂Tilde dMax TtildeR ≤ N := by
  have hdMax_pos : 0 < dMax := hdMin.trans_le hdMax
  have hlog_pos := log_one_add_div_pos hdMax_pos hk
  rw [palliativeMinCount_def, Nat.ceil_le, div_le_iff₀ hlog_pos]
  have hprod_le : approxObj k₂Tilde d ≤ (dMax / k₂Tilde + 1) ^ N := by
    rw [approxObj_def]
    calc ∏ i : Fin N, (d i / k₂Tilde + 1)
        ≤ ∏ _i : Fin N, (dMax / k₂Tilde + 1) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · exact add_nonneg (div_nonneg (hdMin.le.trans (hd.2 i).1) hk.le) zero_le_one
          · exact add_le_add_left (div_le_div_of_nonneg_right (hd.2 i).2 hk.le) 1
      _ = (dMax / k₂Tilde + 1) ^ N := by simp
  have hexp_le : Real.exp TtildeR ≤ (dMax / k₂Tilde + 1) ^ N := hd.1.trans hprod_le
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp, Real.log_pow] at hlog

private lemma palliative_dose_gt_dMin_iff {k₂Tilde dMin TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) {N : ℕ} (hN : 0 < N) :
    N + 1 ≤ palliativeMaxCount k₂Tilde dMin TtildeR ↔
      dMin < k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hlog_pos := log_one_add_div_pos hdMin hk
  rw [palliativeMaxCount_def, Nat.add_one_le_ceil_iff, lt_div_iff₀ hlog_pos,
    ← lt_div_iff₀' hN_pos, ← Real.exp_lt_exp, Real.exp_log (by positivity : 0 < dMin / k₂Tilde + 1)]
  constructor <;> intro h
  · have h1 : dMin / k₂Tilde < Real.exp (TtildeR / (N : ℝ)) - 1 := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hk).1 h1
  · have h1 := (div_lt_iff₀ hk).2 (by simpa [mul_comm] using h)
    linarith

private lemma palliative_dose_le_dMin_iff {k₂Tilde dMin TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) {N : ℕ} (hN : 0 < N) :
    palliativeMaxCount k₂Tilde dMin TtildeR ≤ N ↔
      k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) ≤ dMin := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hlog_pos := log_one_add_div_pos hdMin hk
  rw [palliativeMaxCount_def, Nat.ceil_le, div_le_iff₀ hlog_pos, ← div_le_iff₀' hN_pos,
    ← Real.exp_le_exp, Real.exp_log (by positivity : 0 < dMin / k₂Tilde + 1)]
  constructor <;> intro h
  · have h1 : Real.exp (TtildeR / (N : ℝ)) - 1 ≤ dMin / k₂Tilde := by linarith
    simpa [mul_comm] using (le_div_iff₀ hk).1 h1
  · have h1 := (le_div_iff₀ hk).2 (by simpa [mul_comm] using h)
    linarith

private lemma palliative_dose_le_dMax_iff {k₂Tilde dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMax : 0 < dMax) {N : ℕ} (hN : 0 < N) :
    palliativeMinCount k₂Tilde dMax TtildeR ≤ N ↔
      k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) ≤ dMax :=
  palliative_dose_le_dMin_iff hk hdMax hN

/-- For any $N \in [N_{\min}, N_{\max} - 1]$, the equal-dose vector
$\hat{d}_i = \tilde{k}_2 (e^{\tilde{T}_R / N} - 1)$ is the unique global minimizer of `totalDose`
subject to `IsPalliativeFeasible k₂Tilde dMin dMax TtildeR`. -/
theorem palliativeFixedN_unique_optimal {k₂Tilde dMin dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax) (hT : 0 < TtildeR) {N : ℕ}
    (hN_min : palliativeMinCount k₂Tilde dMax TtildeR ≤ N)
    (hN_max : N + 1 ≤ palliativeMaxCount k₂Tilde dMin TtildeR) :
    IsPalliativeFeasible k₂Tilde dMin dMax TtildeR (palliativeEqualDose k₂Tilde TtildeR N) ∧
      (∀ d : Fin N → ℝ, IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
        totalDose (palliativeEqualDose k₂Tilde TtildeR N) ≤ totalDose d ∧
        (totalDose d = totalDose (palliativeEqualDose k₂Tilde TtildeR N) →
          d = palliativeEqualDose k₂Tilde TtildeR N)) := by
  have hdMax_pos : 0 < dMax := hdMin.trans_le hdMax
  have hN_pos : 0 < N :=
    (Nat.ceil_pos.2 (div_pos hT (log_one_add_div_pos hdMax_pos hk))).trans_le hN_min
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hd_gt := (palliative_dose_gt_dMin_iff hk hdMin hN_pos).1 hN_max
  have hd_le := (palliative_dose_le_dMax_iff hk hdMax_pos hN_pos).1 hN_min
  have hobj_eq : approxObj k₂Tilde (palliativeEqualDose k₂Tilde TtildeR N) = Real.exp TtildeR := by
    rw [approxObj_def]
    have hterm : ∀ i : Fin N, palliativeEqualDose k₂Tilde TtildeR N i / k₂Tilde + 1 =
        Real.exp (TtildeR / (N : ℝ)) := fun i ↦ by
      rw [palliativeEqualDose_def]; field_simp [hk.ne']; ring
    simp only [hterm, prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1
    field_simp [hN_real.ne']
  have hfeas : IsPalliativeFeasible k₂Tilde dMin dMax TtildeR
      (palliativeEqualDose k₂Tilde TtildeR N) :=
    ⟨hobj_eq.ge, fun _ ↦ ⟨hd_gt.le, hd_le⟩⟩
  refine ⟨hfeas, fun d hd_feas ↦ ?_⟩
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hdMin.le.trans (hd_feas.2 i).1
  obtain ⟨hle, heq⟩ := totalDose_ge_of_approxObj_ge hN_pos hk hd_nonneg hd_feas.1
  have htot_eq : totalDose (palliativeEqualDose k₂Tilde TtildeR N) =
      (N : ℝ) * k₂Tilde * (Real.exp (TtildeR / (N : ℝ)) - 1) := by
    rw [totalDose_palliativeEqualDose]; ring
  refine ⟨htot_eq ▸ hle, fun heq_tot ↦ ?_⟩
  ext i
  exact (heq.1 (heq_tot.trans htot_eq)) i

/-- At $N = N_{\max}$, the constant dose vector $d_i = d_{\min}$ is the unique global minimizer of
`totalDose` subject to `IsPalliativeFeasible k₂Tilde dMin dMax TtildeR`. -/
theorem palliativeMaxN_unique_optimal {k₂Tilde dMin dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax) :
    let Nmax := palliativeMaxCount k₂Tilde dMin TtildeR
    let dMinVec : Fin Nmax → ℝ := fun _ ↦ dMin
    IsPalliativeFeasible k₂Tilde dMin dMax TtildeR dMinVec ∧
      (∀ d : Fin Nmax → ℝ, IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
        totalDose dMinVec ≤ totalDose d ∧
        (totalDose d = totalDose dMinVec → d = dMinVec)) := by
  intro Nmax dMinVec
  have hobj_ge : Real.exp TtildeR ≤ approxObj k₂Tilde dMinVec := by
    have hlog_ge : TtildeR ≤ (Nmax : ℝ) * Real.log (dMin / k₂Tilde + 1) :=
      (div_le_iff₀ (log_one_add_div_pos hdMin hk)).1 (Nat.le_ceil _)
    have hexp := Real.exp_le_exp.2 hlog_ge
    rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < dMin / k₂Tilde + 1)] at hexp
    simpa [approxObj_def, dMinVec] using hexp
  refine ⟨⟨hobj_ge, fun _ ↦ ⟨le_rfl, hdMax⟩⟩, fun d hd_feas ↦ ?_⟩
  have hle : totalDose dMinVec ≤ totalDose d := by
    rw [totalDose_def, totalDose_def]
    exact Finset.sum_le_sum fun i _ ↦ (hd_feas.2 i).1
  refine ⟨hle, fun heq_sum ↦ ?_⟩
  ext i
  by_contra hne
  have hlt : dMinVec i < d i := lt_of_le_of_ne (hd_feas.2 i).1 (Ne.symm hne)
  have hsum_lt : totalDose dMinVec < totalDose d :=
    Finset.sum_lt_sum (fun j _ ↦ (hd_feas.2 j).1) ⟨i, mem_univ i, hlt⟩
  linarith

/-- Global optimality for the approximate palliative mixed-integer optimization problem
$(\hat{P}_2)$ together with the case-(a) upper bound
$d_{\min} < d^* \le \frac{N_{\max}}{N_{\max} - 1} d_{\min}$. -/
theorem palliative_global_optimal {k₂Tilde dMin dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax) (hT : 0 < TtildeR)
    (hH2 : palliativeMinCount k₂Tilde dMax TtildeR ≤ palliativeMaxCount k₂Tilde dMin TtildeR) :
    let Nmin := palliativeMinCount k₂Tilde dMax TtildeR
    let Nmax := palliativeMaxCount k₂Tilde dMin TtildeR
    let dStar := k₂Tilde * (Real.exp (TtildeR / ((Nmax - 1 : ℕ) : ℝ)) - 1)
    let optVecA := palliativeEqualDose k₂Tilde TtildeR (Nmax - 1)
    let optVecB : Fin Nmax → ℝ := fun _ ↦ dMin
    (Nmin < Nmax →
      (IsPalliativeFeasible k₂Tilde dMin dMax TtildeR optVecA ∧
        IsPalliativeFeasible k₂Tilde dMin dMax TtildeR optVecB ∧
        dMin < dStar ∧
        (((Nmax - 1 : ℕ) : ℝ) * dStar ≤ (Nmax : ℝ) * dMin →
          dStar ≤ ((Nmax : ℝ) / ((Nmax - 1 : ℕ) : ℝ)) * dMin ∧
          ∀ (N : ℕ) (d : Fin N → ℝ), IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
            totalDose optVecA ≤ totalDose d) ∧
        ((Nmax : ℝ) * dMin ≤ ((Nmax - 1 : ℕ) : ℝ) * dStar →
          ∀ (N : ℕ) (d : Fin N → ℝ), IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
            totalDose optVecB ≤ totalDose d))) ∧
    (Nmin = Nmax →
      IsPalliativeFeasible k₂Tilde dMin dMax TtildeR optVecB ∧
      ∀ (N : ℕ) (d : Fin N → ℝ), IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
        totalDose optVecB ≤ totalDose d) := by
  intro Nmin Nmax dStar optVecA optVecB
  have hmax_opt := palliativeMaxN_unique_optimal hk hdMin hdMax (TtildeR := TtildeR)
  have hNmin_pos : 0 < Nmin :=
    Nat.ceil_pos.2 (div_pos hT (log_one_add_div_pos (hdMin.trans_le hdMax) hk))
  have hNmax_pos : 0 < Nmax := hNmin_pos.trans_le hH2
  have hN_ge_max : ∀ (N : ℕ) (d : Fin N → ℝ), Nmax ≤ N →
      IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d → totalDose optVecB ≤ totalDose d := by
    intro N d hN_ge hd_feas
    have h1 : totalDose optVecB ≤ (N : ℝ) * dMin := by
      simp only [optVecB, totalDose_const]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN_ge) hdMin.le
    have h2 : (N : ℝ) * dMin ≤ totalDose d := by
      calc (N : ℝ) * dMin = ∑ _i : Fin N, dMin := by simp [nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, d i := Finset.sum_le_sum fun i _ ↦ (hd_feas.2 i).1
        _ = totalDose d := rfl
    exact h1.trans h2
  constructor
  · intro hlt
    have hN1_min : Nmin ≤ Nmax - 1 := Nat.le_sub_one_of_lt hlt
    have hN1_max : (Nmax - 1) + 1 ≤ Nmax := by omega
    have hN1_pos : 0 < Nmax - 1 := hNmin_pos.trans_le hN1_min
    have hN1_real : (0 : ℝ) < ((Nmax - 1 : ℕ) : ℝ) := Nat.cast_pos.2 hN1_pos
    have hopt_A := palliativeFixedN_unique_optimal hk hdMin hdMax hT hN1_min hN1_max
    have hd_gt : dMin < dStar := (palliative_dose_gt_dMin_iff hk hdMin hN1_pos).1 hN1_max
    have hA_le_for_mid : ∀ (N : ℕ) (d : Fin N → ℝ), Nmin ≤ N → N ≤ Nmax - 1 →
        IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d → totalDose optVecA ≤ totalDose d := by
      intro N d hNm hNM hd_feas
      have hN_pos : 0 < N := hNmin_pos.trans_le hNm
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
      have hopt_N := palliativeFixedN_unique_optimal hk hdMin hdMax hT hNm (by omega)
      have hle_N := (hopt_N.2 d hd_feas).1
      have hval_eq : ∀ {M : ℕ}, 0 < M →
          totalDose (palliativeEqualDose k₂Tilde TtildeR M) =
            TtildeR * k₂Tilde * phi2 ((M : ℝ) / TtildeR) := fun {M} hM ↦ by
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
        rw [totalDose_palliativeEqualDose, phi2_def]
        field_simp [hT.ne', hM_pos.ne']
      have hle_A : totalDose optVecA ≤ totalDose (palliativeEqualDose k₂Tilde TtildeR N) := by
        rw [hval_eq hN1_pos, hval_eq hN_pos]
        rcases hNM.eq_or_lt with heq | hN_lt
        · rw [heq]
        · have hphi := (strictAntiOn_phi2 (div_pos hN_real hT) (div_pos hN1_real hT)
            (div_lt_div_of_pos_right (Nat.cast_lt.2 hN_lt) hT)).le
          exact mul_le_mul_of_nonneg_left hphi (by positivity)
      exact hle_A.trans hle_N
    have hA_tot : totalDose optVecA = ((Nmax - 1 : ℕ) : ℝ) * dStar := by
      simp [optVecA, totalDose_palliativeEqualDose, dStar]
    have hB_tot : totalDose optVecB = (Nmax : ℝ) * dMin := by
      simp [optVecB, totalDose_const]
    refine ⟨hopt_A.1, hmax_opt.1, hd_gt, ?_, ?_⟩
    · intro hle
      refine ⟨(le_div_iff₀' hN1_real).2 hle |>.trans_eq (by ring), fun N d hd_feas ↦ ?_⟩
      have hN_min := palliativeMinCount_le_of_feasible hk hdMin hdMax hd_feas
      rcases le_or_gt N (Nmax - 1) with hle_mid | hgt_mid
      · exact hA_le_for_mid N d hN_min hle_mid hd_feas
      · exact hA_tot.symm ▸ (hle.trans (hB_tot ▸ hN_ge_max N d (by omega) hd_feas))
    · intro hle N d hd_feas
      have hN_min := palliativeMinCount_le_of_feasible hk hdMin hdMax hd_feas
      rcases le_or_gt N (Nmax - 1) with hle_mid | hgt_mid
      · exact hB_tot.symm ▸ (hle.trans (hA_tot ▸ hA_le_for_mid N d hN_min hle_mid hd_feas))
      · exact hN_ge_max N d (by omega) hd_feas
  · intro heq
    refine ⟨hmax_opt.1, fun N d hd_feas ↦ ?_⟩
    have hN_min := palliativeMinCount_le_of_feasible hk hdMin hdMax hd_feas
    exact hN_ge_max N d (heq ▸ hN_min) hd_feas

private lemma palliativeMinCount_four_fifths_le_two :
    palliativeMinCount 1 (4 / 5) 1 ≤ 2 := by
  have hlog_max : (1 / 2 : ℝ) < Real.log ((4 / 5) / 1 + 1) := by
    have hgt : Real.exp (1 / 2) < 9 / 5 := by
      have hexp := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      have hval : ∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / m.factorial =
          1 + 1 / 2 + 1 / 8 + 1 / 48 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [hval] at hexp
      have hle : |Real.exp (1 / 2) - (1 + 1 / 2 + 1 / 8 + 1 / 48)| ≤ 1 / 384 * (5 / 4) :=
        hexp.trans (by norm_num)
      linarith [(abs_le.1 hle).2]
    have h1 := Real.log_lt_log (Real.exp_pos _) hgt
    rw [Real.log_exp] at h1
    have heq : ((4 / 5 : ℝ) / 1 + 1) = 9 / 5 := by norm_num
    rwa [heq]
  rw [palliativeMinCount_def, Nat.ceil_le, Nat.cast_ofNat]
  exact (div_le_iff₀ (log_one_add_div_pos (by norm_num) (by norm_num))).2 (by linarith)

/-- Concrete parameters $\tilde{k}_2 = 1$, $d_{\min} = 1/5$, $d_{\max} = 4/5$, $\tilde{T}_R = 1$
for which $(N_{\max} - 1) d^* \le N_{\max} d_{\min}$ holds, realizing the $(N_{\max} - 1)$-dose
palliative regime. -/
theorem palliative_branch_a_witness :
    let k₂Tilde : ℝ := 1
    let dMin : ℝ := 1 / 5
    let dMax : ℝ := 4 / 5
    let TtildeR : ℝ := 1
    let Nmax := palliativeMaxCount k₂Tilde dMin TtildeR
    let dStar := k₂Tilde * (Real.exp (TtildeR / ((Nmax - 1 : ℕ) : ℝ)) - 1)
    palliativeMinCount k₂Tilde dMax TtildeR < Nmax ∧
      ((Nmax - 1 : ℕ) : ℝ) * dStar ≤ (Nmax : ℝ) * dMin := by
  dsimp only
  have heq65 : ((1 / 5 : ℝ) / 1 + 1) = 6 / 5 := by norm_num
  have hlog_min : (1 / 6 : ℝ) < Real.log ((1 / 5) / 1 + 1) := by
    have hgt : Real.exp (1 / 6) < 6 / 5 := by
      have hexp := Real.exp_bound (x := (1 / 6 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      have hval : ∑ m ∈ Finset.range 3, (1 / 6 : ℝ) ^ m / m.factorial =
          1 + 1 / 6 + 1 / 72 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [hval] at hexp
      have hle : |Real.exp (1 / 6) - (1 + 1 / 6 + 1 / 72)| ≤ 1 / 1296 * (4 / 3) :=
        hexp.trans (by norm_num)
      linarith [(abs_le.1 hle).2]
    have h1 := Real.log_lt_log (Real.exp_pos _) hgt
    rw [Real.log_exp] at h1
    rwa [heq65]
  have hlog_min_lt : Real.log ((1 / 5) / 1 + 1) < 1 / 5 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num)
    rw [heq65]
    linarith
  have hNmax_gt : 5 < palliativeMaxCount 1 (1 / 5) 1 := by
    rw [palliativeMaxCount_def, Nat.lt_ceil, Nat.cast_ofNat]
    exact (lt_div_iff₀ (log_one_add_div_pos (by norm_num) (by norm_num))).2 (by linarith)
  have hNmax_le : palliativeMaxCount 1 (1 / 5) 1 ≤ 6 := by
    rw [palliativeMaxCount_def, Nat.ceil_le, Nat.cast_ofNat]
    exact (div_le_iff₀ (log_one_add_div_pos (by norm_num) (by norm_num))).2 (by linarith)
  have hNmax_eq : palliativeMaxCount 1 (1 / 5) 1 = 6 := by omega
  have hNmin_le := palliativeMinCount_four_fifths_le_two
  refine ⟨by omega, ?_⟩
  rw [hNmax_eq]
  have hexp_ub : Real.exp (1 / 5 : ℝ) ≤ 6 / 5 + 1 / 40 := by
    have hexp := Real.exp_bound (x := (1 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    have hval : ∑ m ∈ Finset.range 3, (1 / 5 : ℝ) ^ m / m.factorial =
        1 + 1 / 5 + 1 / 50 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    rw [hval] at hexp
    have hle : |Real.exp (1 / 5) - (1 + 1 / 5 + 1 / 50)| ≤ 1 / 750 * (4 / 3) :=
      hexp.trans (by norm_num)
    linarith [(abs_le.1 hle).2]
  norm_num
  linarith

/-- Concrete parameters $\tilde{k}_2 = 1$, $d_{\min} = 111 / 500$, $d_{\max} = 4 / 5$,
$\tilde{T}_R = 1$ for which $N_{\max} d_{\min} \le (N_{\max} - 1) d^*$ holds, realizing the
$N_{\max}$-dose minimum-dosage palliative regime. -/
theorem palliative_branch_b_witness :
    let k₂Tilde : ℝ := 1
    let dMin : ℝ := 111 / 500
    let dMax : ℝ := 4 / 5
    let TtildeR : ℝ := 1
    let Nmax := palliativeMaxCount k₂Tilde dMin TtildeR
    let dStar := k₂Tilde * (Real.exp (TtildeR / ((Nmax - 1 : ℕ) : ℝ)) - 1)
    palliativeMinCount k₂Tilde dMax TtildeR < Nmax ∧
      (Nmax : ℝ) * dMin ≤ ((Nmax - 1 : ℕ) : ℝ) * dStar := by
  dsimp only
  have heq611 : ((111 / 500 : ℝ) / 1 + 1) = 611 / 500 := by norm_num
  have hlog_min_gt : (1 / 5 : ℝ) < Real.log ((111 / 500) / 1 + 1) := by
    have hlt : Real.exp (1 / 5) < 611 / 500 := by
      have hexp := Real.exp_bound (x := (1 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      have hval : ∑ m ∈ Finset.range 3, (1 / 5 : ℝ) ^ m / m.factorial =
          1 + 1 / 5 + 1 / 50 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      rw [hval] at hexp
      have hle : |Real.exp (1 / 5) - (1 + 1 / 5 + 1 / 50)| ≤ 1 / 750 * (4 / 3) :=
        hexp.trans (by norm_num)
      linarith [(abs_le.1 hle).2]
    have h1 := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at h1
    rwa [heq611]
  have hlog_min_lt : Real.log ((111 / 500) / 1 + 1) < 1 / 4 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 611 / 500) (by norm_num)
    rw [heq611]
    linarith
  have hNmax_gt : 4 < palliativeMaxCount 1 (111 / 500) 1 := by
    rw [palliativeMaxCount_def, Nat.lt_ceil, Nat.cast_ofNat]
    exact (lt_div_iff₀ (log_one_add_div_pos (by norm_num) (by norm_num))).2 (by linarith)
  have hNmax_le : palliativeMaxCount 1 (111 / 500) 1 ≤ 5 := by
    rw [palliativeMaxCount_def, Nat.ceil_le, Nat.cast_ofNat]
    exact (div_le_iff₀ (log_one_add_div_pos (by norm_num) (by norm_num))).2 (by linarith)
  have hNmax_eq : palliativeMaxCount 1 (111 / 500) 1 = 5 := by omega
  have hNmin_le := palliativeMinCount_four_fifths_le_two
  refine ⟨by omega, ?_⟩
  rw [hNmax_eq]
  have hexp_lb : (1 + 1 / 4 + 1 / 32 : ℝ) ≤ Real.exp (1 / 4) := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (1 / 4 : ℝ)) (by norm_num) 3
    have hval : ∑ m ∈ Finset.range 3, (1 / 4 : ℝ) ^ m / m.factorial =
        1 + 1 / 4 + 1 / 32 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  norm_num
  linarith

/-- When $\tilde{T}_R \le 0$, a single minimum dose $N = 1$ and $d = (d_{\min})$ is a global
minimizer of `totalDose` among all positive-length palliative feasible protocols. -/
theorem palliative_trivial_nonpos {k₂Tilde dMin dMax TtildeR : ℝ} (hk : 0 < k₂Tilde)
    (hdMin : 0 < dMin) (hdMax : dMin ≤ dMax) (hT : TtildeR ≤ 0) :
    let optVec : Fin 1 → ℝ := fun _ ↦ dMin
    IsPalliativeFeasible k₂Tilde dMin dMax TtildeR optVec ∧
      (∀ (N : ℕ) (d : Fin N → ℝ), 0 < N → IsPalliativeFeasible k₂Tilde dMin dMax TtildeR d →
        totalDose optVec ≤ totalDose d) := by
  intro optVec
  have hexp_le : Real.exp TtildeR ≤ 1 := Real.exp_le_one_iff.2 hT
  have hobj_ge : Real.exp TtildeR ≤ approxObj k₂Tilde optVec := by
    have h1 : approxObj k₂Tilde optVec = dMin / k₂Tilde + 1 := by
      simp [approxObj_def, optVec]
    rw [h1]
    linarith [div_pos hdMin hk]
  refine ⟨⟨hobj_ge, fun _ ↦ ⟨le_rfl, hdMax⟩⟩, fun N d hN hd_feas ↦ ?_⟩
  calc totalDose optVec = dMin := by simp [totalDose_def, optVec]
    _ = (1 : ℝ) * dMin := (one_mul _).symm
    _ ≤ (N : ℝ) * dMin := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hdMin.le
    _ = ∑ _i : Fin N, dMin := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : Fin N, d i := Finset.sum_le_sum fun i _ ↦ (hd_feas.2 i).1
    _ = totalDose d := rfl

/-- Antitonicity of $N_{\max}$ in $d_{\min}$: for $0 < d_{\min, 1} \le d_{\min, 2}$,
$N_{\max}(d_{\min, 2}) \le N_{\max}(d_{\min, 1})$. -/
theorem palliative_maxCount_anti_dMin {k₂Tilde TtildeR dMin₁ dMin₂ : ℝ} (hk : 0 < k₂Tilde)
    (hT : 0 ≤ TtildeR) (hd₁ : 0 < dMin₁) (hd₁₂ : dMin₁ ≤ dMin₂) :
    palliativeMaxCount k₂Tilde dMin₂ TtildeR ≤ palliativeMaxCount k₂Tilde dMin₁ TtildeR := by
  have hlog₁ := log_one_add_div_pos hd₁ hk
  have hlog_le : Real.log (dMin₁ / k₂Tilde + 1) ≤ Real.log (dMin₂ / k₂Tilde + 1) :=
    Real.log_le_log (by positivity) (by gcongr)
  exact Nat.ceil_mono (div_le_div_of_nonneg_left hT hlog₁ hlog_le)

end PalliativeOptimization

end Papers.arxiv_2110_07250
