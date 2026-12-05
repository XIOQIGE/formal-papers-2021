module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "The Schwarzian
   derivative and Euler--Lagrange equations", arXiv:2112.08712 (v1),
   https://arxiv.org/abs/2112.08712, DOI: https://doi.org/10.1016/j.geomphys.2022.104665.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08712.EulerLagrange

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Extended Variations and Variational Characterization of the Schwarzian Equation

This module formalizes §2.4 of Wojciech Kryński, *The Schwarzian derivative and Euler–Lagrange
equations* (`arXiv:2112.08712v1`) under standard Lean axioms, proving the
pre-Schwarzian
divergence identity $S(u) = (u'' / u')' - \frac{1}{2} L$, the classical Euler–Lagrange equivalence
between $\mathcal{I}_S$ and $\mathcal{I}_L$, the first-variation formula for $\mathcal{I}_S$ with
$B = (u')^{-1}(D_u^2(v) + S(u) v)$, glued-parabola and Weierstrass-regularized approximations of
$D_u(v) \approx \varphi$, and the $C^3$ variational characterization of $S(u) = 0$ under
$B|_{t_0}^{t_1} = 0$.

## Main declarations

- `schwarzian_eq_deriv_div_sub_half_secondOrderLagrangian`, `schwarzianFunctional`,
  `schwarzianFunctional_eq_boundary_sub_half_lagrangianFunctional`, `IsSecondOrderFixedOn`,
  `eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed`,
  `eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed_smooth`.
- `variationOpSq`, `schwarzianBoundaryTerm`, `schwarzianBoundaryTerm_eq_b1`,
  `schwarzianBoundaryTerm_eq_expanded`, `HasZeroSchwarzianBoundaryDiff`,
  `hasZeroSchwarzianBoundaryDiff_iff_printed_of_deriv_eq`,
  `hasDerivAt_schwarzianFunctional_add_smul`, `firstVariation_schwarzianFunctional_eq`,
  `familyVariation_schwarzianFunctional_eq_firstVariation`,
  `firstVariation_schwarzianFunctional_of_hasZeroSchwarzianBoundaryDiff`.
- `exists_smooth_parabola_perturbation`, `exists_smooth_admissible_variation_approx`,
  `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional`,
  `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional_smooth`,
  `printedLine256_endpoint_counterexample`, `printedLine263_integrand_counterexample`.

## Source correspondence

- §2.4, `\eqref{eq_bb}` (`lines 236–247, 261`):
  `schwarzian_eq_deriv_div_sub_half_secondOrderLagrangian`, `schwarzianFunctional`,
  `schwarzianFunctional_eq_boundary_sub_half_lagrangianFunctional`, `IsSecondOrderFixedOn`,
  `eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed`,
  `eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed_smooth`.
- §2.4, `\eqref{eq_aa}`, `\eqref{eq_cc}` (`lines 248–277`): `variationOpSq`,
  `schwarzianBoundaryTerm`, `schwarzianBoundaryTerm_eq_b1`, `schwarzianBoundaryTerm_eq_expanded`,
  `HasZeroSchwarzianBoundaryDiff`, `hasZeroSchwarzianBoundaryDiff_iff_printed_of_deriv_eq`,
  `hasDerivAt_schwarzianFunctional_add_smul`, `firstVariation_schwarzianFunctional_eq`,
  `familyVariation_schwarzianFunctional_eq_firstVariation`,
  `firstVariation_schwarzianFunctional_of_hasZeroSchwarzianBoundaryDiff`.
- §2.4, Theorem 2.5 (`lines 253–281`): `exists_smooth_parabola_perturbation`,
  `exists_smooth_admissible_variation_approx`,
  `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional`,
  `schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional_smooth`.

## Formalization Notes

In `main.tex` (`arXiv:2112.08712v1`, §2.4):
- Equations `\eqref{eq_aa}` (`line 263`) and `\eqref{eq_cc}` (`line 276`) omit $(u')^{-1}$ in the
  integrand when substituting `\eqref{eq_var3}` (`line 116`), printing $\int S(u) D_u(v) \, dt$ for
  $\int S(u) (u')^{-1} D_u(v) \, dt$ (`firstVariation_schwarzianFunctional_eq`; see
  `printedLine263_integrand_counterexample`).
- Theorem 2.5 (`line 256`) writes $(D_u^2(v) + S(u) v)|_{t_0}^{t_1} = 0$, whereas
  its proof (`lines 271, 274`) uses $B|_{t_0}^{t_1} = ((u')^{-1}(D_u^2(v) + S(u) v))|_{t_0}^{t_1}
  = 0$ (`HasZeroSchwarzianBoundaryDiff`; equivalent when $u'(t_1) = u'(t_0) \ne 0$, see
  `hasZeroSchwarzianBoundaryDiff_iff_printed_of_deriv_eq` and
  `printedLine256_endpoint_counterexample`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Polynomial

namespace Papers.arxiv_2112_08712

section CalculusHelpers

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k m : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hkm : k + m ≤ n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) t := by
  induction k generalizing f n with
  | zero => simpa using hf.of_le (Nat.cast_le.mpr (by omega))
  | succ k ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rw [iteratedDeriv_succ']
    exact ih (n := n') (hf.derivWithin (m := (n' : WithTop ℕ∞)) (by exact_mod_cast le_rfl))
      (by omega)

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {t : ℝ} {n k : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hk : k + 1 ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiffAt_iteratedDeriv hf hk).differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hn : 2 ≤ n) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (k := 1) hn

private lemma continuousOn_iteratedDeriv {f : ℝ → ℝ} {s : Set ℝ} {n k : ℕ}
    (hf : ∀ t ∈ s, ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hk : k ≤ n) :
    ContinuousOn (iteratedDeriv k f) s := fun t ht ↦
  (contDiffAt_iteratedDeriv (m := 0) (hf t ht) (by omega)).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_of_contDiffAt {f : ℝ → ℝ} {s : Set ℝ} {n : ℕ}
    (hf : ∀ t ∈ s, ContDiffAt ℝ (n : WithTop ℕ∞) f t) (hn : 1 ≤ n) : ContinuousOn (deriv f) s := by
  simpa only [← iteratedDeriv_one] using continuousOn_iteratedDeriv hf (k := 1) hn

private lemma continuous_deriv_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (deriv f) := continuous_iff_continuousAt.mpr fun t ↦
  (hasDerivAt_deriv (hf.contDiffAt.of_le (by simp)) (n := 2) le_rfl).continuousAt

private lemma continuousOn_schwarzian {u : ℝ → ℝ} {s : Set ℝ}
    (hu : ∀ t ∈ s, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ s, deriv u t ≠ 0) :
    ContinuousOn (Dynamics.schwarzian u) s := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 3) (k := 3) (by norm_num)
  have hS : Dynamics.schwarzian u = fun t ↦
      iteratedDeriv 3 u t / deriv u t - (3 / 2 : ℝ) * (iteratedDeriv 2 u t / deriv u t) ^ 2 :=
    funext fun t ↦ Dynamics.schwarzian_def u t
  rw [hS]; fun_prop (disch := intro t ht'; simp [hp t ht'])

private lemma continuousOn_secondOrderLagrangian {u : ℝ → ℝ} {s : Set ℝ}
    (hu : ∀ t ∈ s, ContDiffAt ℝ 2 u t) (hp : ∀ t ∈ s, deriv u t ≠ 0) :
    ContinuousOn (secondOrderLagrangian u) s := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 2) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 2) (k := 2) (by norm_num)
  have hL : secondOrderLagrangian u = fun t ↦ (iteratedDeriv 2 u t / deriv u t) ^ 2 :=
    funext fun t ↦ secondOrderLagrangian_def u t
  rw [hL]; fun_prop (disch := intro t ht'; simp [hp t ht'])

end CalculusHelpers

section PreSchwarzianAndFunctional

private lemma hasDerivAt_preSchwarzian {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) :
    HasDerivAt (fun τ ↦ iteratedDeriv 2 u τ / deriv u τ)
      (Dynamics.schwarzian u t + (1 / 2 : ℝ) * secondOrderLagrangian u t) t := by
  convert (hasDerivAt_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).fun_div
    (hasDerivAt_deriv hu (n := 3) (by norm_num)) hp using 1
  rw [Dynamics.schwarzian_def, secondOrderLagrangian_def]; field_simp [hp]; ring

/-- **Pre-Schwarzian divergence identity**: $S(u) = (u'' / u')' - \frac{1}{2} L(u)$ for $C^3$
regular $u$. -/
theorem schwarzian_eq_deriv_div_sub_half_secondOrderLagrangian {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) :
    Dynamics.schwarzian u t = deriv (fun τ ↦ iteratedDeriv 2 u τ / deriv u τ) t -
      (1 / 2 : ℝ) * secondOrderLagrangian u t := by
  rw [(hasDerivAt_preSchwarzian hu hp).deriv]; ring

/-- The Schwarzian integral functional $\mathcal{I}_S[u] = \int_{t_0}^{t_1} S(u)(t) \, dt$. -/
noncomputable def schwarzianFunctional (t₀ t₁ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, Dynamics.schwarzian u t

/-- Defining formula for `schwarzianFunctional`. -/
theorem schwarzianFunctional_def (t₀ t₁ : ℝ) (u : ℝ → ℝ) :
    schwarzianFunctional t₀ t₁ u = ∫ t in t₀..t₁, Dynamics.schwarzian u t := by rfl

/-- **Integrated divergence relation**: $\mathcal{I}_S[u] = (u'' / u')|_{t_0}^{t_1} -
\frac{1}{2} \mathcal{I}_L[u]$ for $t_0 \le t_1$ and $C^3$ regular $u$ on $[t_0, t_1]$. -/
theorem schwarzianFunctional_eq_boundary_sub_half_lagrangianFunctional {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    schwarzianFunctional t₀ t₁ u =
      (iteratedDeriv 2 u t₁ / deriv u t₁ - iteratedDeriv 2 u t₀ / deriv u t₀) -
        (1 / 2 : ℝ) * lagrangianFunctional t₀ t₁ u := by
  have hintS : IntervalIntegrable (Dynamics.schwarzian u) volume t₀ t₁ :=
    (continuousOn_schwarzian hu hp).intervalIntegrable_of_Icc ht
  have hintL : IntervalIntegrable (secondOrderLagrangian u) volume t₀ t₁ :=
    (continuousOn_secondOrderLagrangian
      (fun t ht' ↦ (hu t ht').of_le (by norm_num)) hp).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' ↦ hasDerivAt_preSchwarzian (hu t (uIcc_of_le ht ▸ ht'))
      (hp t (uIcc_of_le ht ▸ ht'))) (hintS.add (hintL.const_mul (1 / 2 : ℝ)))
  rw [intervalIntegral.integral_add hintS (hintL.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, ← schwarzianFunctional_def,
    ← lagrangianFunctional_def] at hftc; linarith

/-- Second-order endpoint-fixing condition $v = v' = v'' = 0$ at $t_0, t_1$. -/
def IsSecondOrderFixedOn (t₀ t₁ : ℝ) (v : ℝ → ℝ) : Prop :=
  v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0 ∧
    iteratedDeriv 2 v t₀ = 0 ∧ iteratedDeriv 2 v t₁ = 0

/-- Defining proposition for `IsSecondOrderFixedOn`. -/
theorem isSecondOrderFixedOn_def (t₀ t₁ : ℝ) (v : ℝ → ℝ) :
    IsSecondOrderFixedOn t₀ t₁ v = (v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0 ∧
      iteratedDeriv 2 v t₀ = 0 ∧ iteratedDeriv 2 v t₁ = 0) := by rfl

@[simp, grind =]
theorem isSecondOrderFixedOn_iff {t₀ t₁ : ℝ} {v : ℝ → ℝ} :
    IsSecondOrderFixedOn t₀ t₁ v ↔ v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0 ∧
      iteratedDeriv 2 v t₀ = 0 ∧ iteratedDeriv 2 v t₁ = 0 := by exact Iff.rfl

/-- Every second-order endpoint-fixed variation is first-order endpoint-fixed. -/
theorem IsSecondOrderFixedOn.isFirstOrderFixedOn {t₀ t₁ : ℝ} {v : ℝ → ℝ}
    (hv : IsSecondOrderFixedOn t₀ t₁ v) : IsFirstOrderFixedOn t₀ t₁ v := by
  rcases isSecondOrderFixedOn_iff.mp hv with ⟨h0, h1, hd0, hd1, _, _⟩
  exact isFirstOrderFixedOn_iff.mpr ⟨h0, h1, hd0, hd1⟩

end PreSchwarzianAndFunctional

section BoundaryAndFirstVariation

/-- The iterated second-order variation operator $D_u^2(v) = D_u(D_u(v))$ along $u$. -/
noncomputable def variationOpSq (u v : ℝ → ℝ) (t : ℝ) : ℝ := variationOp u (variationOp u v) t

/-- Defining formula for `variationOpSq`. -/
theorem variationOpSq_def (u v : ℝ → ℝ) (t : ℝ) :
    variationOpSq u v t = variationOp u (variationOp u v) t := by rfl

/-- The second-order boundary functional $B(u, v) = (u')^{-1} (D_u^2(v) + S(u) v)$. -/
noncomputable def schwarzianBoundaryTerm (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv u t)⁻¹ * (variationOpSq u v t + Dynamics.schwarzian u t * v t)

/-- Defining formula for `schwarzianBoundaryTerm`. -/
theorem schwarzianBoundaryTerm_def (u v : ℝ → ℝ) (t : ℝ) : schwarzianBoundaryTerm u v t =
    (deriv u t)⁻¹ * (variationOpSq u v t + Dynamics.schwarzian u t * v t) := by rfl

/-- Explicit jet expansion $B = v'' / u' - 2 u'' v' / (u')^2 + (u'')^2 v / (2 (u')^3)$. -/
theorem schwarzianBoundaryTerm_eq_expanded {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) (hv : ContDiffAt ℝ 2 v t) :
    schwarzianBoundaryTerm u v t = iteratedDeriv 2 v t / deriv u t -
      2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 +
      iteratedDeriv 2 u t ^ 2 * v t / (2 * deriv u t ^ 3) := by
  have hop_eq : variationOp u v = fun τ ↦ deriv v τ - iteratedDeriv 2 u τ * (deriv u τ)⁻¹ * v τ :=
    funext fun τ ↦ variationOp_def u v τ
  have hd_op : HasDerivAt (variationOp u v)
      (iteratedDeriv 2 v t - ((iteratedDeriv 3 u t * (deriv u t)⁻¹ +
        iteratedDeriv 2 u t * (-iteratedDeriv 2 u t / deriv u t ^ 2)) * v t +
        iteratedDeriv 2 u t * (deriv u t)⁻¹ * deriv v t)) t := by
    rw [hop_eq]; exact (hasDerivAt_deriv hv (n := 2) (by norm_num)).fun_sub
      (((hasDerivAt_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).fun_mul
        ((hasDerivAt_deriv hu (n := 3) (by norm_num)).fun_inv hp)).fun_mul
        (hv.differentiableAt (by norm_num)).hasDerivAt)
  rw [schwarzianBoundaryTerm_def, variationOpSq_def, variationOp_def, hd_op.deriv,
    variationOp_def, Dynamics.schwarzian_def]; field_simp [hp]; ring

/-- Relation $B = v'' / u' - u'' v' / (u')^2 - \frac{1}{2} B_1$ for $C^3$ regular $u$ and $C^2$
variation $v$. -/
theorem schwarzianBoundaryTerm_eq_b1 {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) (hv : ContDiffAt ℝ 2 v t) :
    schwarzianBoundaryTerm u v t = iteratedDeriv 2 v t / deriv u t -
      iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 - (1 / 2 : ℝ) * boundaryB1 u v t := by
  rw [schwarzianBoundaryTerm_eq_expanded hu hp hv, boundaryB1_def]; field_simp [hp]; ring

/-- Vanishing of `schwarzianBoundaryTerm` at both endpoints under `IsSecondOrderFixedOn`. -/
theorem schwarzianBoundaryTerm_eq_zero_of_isSecondOrderFixedOn {t₀ t₁ : ℝ} {u v : ℝ → ℝ}
    (hu₀ : ContDiffAt ℝ 3 u t₀) (hu₁ : ContDiffAt ℝ 3 u t₁)
    (hp₀ : deriv u t₀ ≠ 0) (hp₁ : deriv u t₁ ≠ 0)
    (hv₀ : ContDiffAt ℝ 2 v t₀) (hv₁ : ContDiffAt ℝ 2 v t₁) (hv : IsSecondOrderFixedOn t₀ t₁ v) :
    schwarzianBoundaryTerm u v t₀ = 0 ∧ schwarzianBoundaryTerm u v t₁ = 0 := by
  rcases isSecondOrderFixedOn_iff.mp hv with ⟨h0, h1, hd0, hd1, hdd0, hdd1⟩
  exact ⟨by rw [schwarzianBoundaryTerm_eq_expanded hu₀ hp₀ hv₀, h0, hd0, hdd0]; simp,
    by rw [schwarzianBoundaryTerm_eq_expanded hu₁ hp₁ hv₁, h1, hd1, hdd1]; simp⟩

/-- Extended boundary condition $B(u, v)(t_1) - B(u, v)(t_0) = 0$ for $\mathcal{I}_S$. -/
def HasZeroSchwarzianBoundaryDiff (t₀ t₁ : ℝ) (u v : ℝ → ℝ) : Prop :=
  schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀ = 0

/-- Defining proposition for `HasZeroSchwarzianBoundaryDiff`. -/
theorem hasZeroSchwarzianBoundaryDiff_def (t₀ t₁ : ℝ) (u v : ℝ → ℝ) :
    HasZeroSchwarzianBoundaryDiff t₀ t₁ u v =
      (schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀ = 0) := by rfl

@[simp, grind =]
theorem hasZeroSchwarzianBoundaryDiff_iff {t₀ t₁ : ℝ} {u v : ℝ → ℝ} :
    HasZeroSchwarzianBoundaryDiff t₀ t₁ u v ↔
      schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀ = 0 := by exact Iff.rfl

/-- Equivalence of `HasZeroSchwarzianBoundaryDiff` with $(D_u^2(v) + S(u) v)|_{t_0}^{t_1} = 0$
when $u'(t_1) = u'(t_0) \ne 0$. -/
theorem hasZeroSchwarzianBoundaryDiff_iff_printed_of_deriv_eq {t₀ t₁ : ℝ} {u v : ℝ → ℝ}
    (h_eq : deriv u t₁ = deriv u t₀) (hp : deriv u t₀ ≠ 0) :
    HasZeroSchwarzianBoundaryDiff t₀ t₁ u v ↔
      (variationOpSq u v t₁ + Dynamics.schwarzian u t₁ * v t₁) -
        (variationOpSq u v t₀ + Dynamics.schwarzian u t₀ * v t₀) = 0 := by
  rw [hasZeroSchwarzianBoundaryDiff_iff, schwarzianBoundaryTerm_def, schwarzianBoundaryTerm_def,
    h_eq, ← mul_sub, mul_eq_zero, or_iff_right (inv_ne_zero hp)]

private lemma eventually_add_smul_regular {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 v t) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 (fun τ ↦ u τ + s * v τ) t ∧
      deriv (fun τ ↦ u τ + s * v τ) t = deriv u t + s * deriv v t ∧
      deriv (fun τ ↦ u τ + s * v τ) t ≠ 0 ∧
      iteratedDeriv 2 (fun τ ↦ u τ + s * v τ) t =
        iteratedDeriv 2 u t + s * iteratedDeriv 2 v t := by
  obtain ⟨t_min, ht_min, h_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn (continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)))
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn (continuousOn_deriv_of_contDiffAt hv (n := 3) (by norm_num)))
  set m : ℝ := |deriv u t_min|; have hm_pos : 0 < m := abs_pos.mpr (hp t_min ht_min)
  set Mv1 : ℝ := |deriv v t_max|; set δ : ℝ := m / (2 * (Mv1 + 1))
  have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
  filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with s hs t ht'
  have hd1 : deriv (fun τ ↦ u τ + s * v τ) t = deriv u t + s * deriv v t := by
    simpa using (((hu t ht').differentiableAt (by norm_num)).hasDerivAt.fun_add
      (((hv t ht').differentiableAt (by norm_num)).hasDerivAt.const_mul s)).deriv
  have hd2 : iteratedDeriv 2 (fun τ ↦ u τ + s * v τ) t =
      iteratedDeriv 2 u t + s * iteratedDeriv 2 v t := by
    rw [iteratedDeriv_fun_add ((hu t ht').of_le (by norm_num))
      (contDiffAt_const.mul ((hv t ht').of_le (by norm_num))),
      iteratedDeriv_const_mul s ((hv t ht').of_le (by norm_num))]
  have hmul : |s * deriv v t| ≤ m / 2 := by
    rw [abs_mul]
    calc |s| * |deriv v t|
        ≤ δ * Mv1 := mul_le_mul (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) (ht_max ht')
          (abs_nonneg _) hδ_pos.le
      _ = (m / 2) * (Mv1 / (Mv1 + 1)) := by simp only [δ]; field_simp
      _ ≤ (m / 2) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by linarith [abs_nonneg (deriv v t_max)])).mpr (by linarith)) (by positivity)
      _ = m / 2 := mul_one _
  have htri := abs_sub_abs_le_abs_sub (deriv u t) (-(s * deriv v t))
  simp only [abs_neg, sub_neg_eq_add] at htri
  exact ⟨(hu t ht').add (contDiffAt_const.mul (hv t ht')), hd1,
    hd1 ▸ abs_pos.mp (by linarith [show m ≤ |deriv u t| from h_min ht']), hd2⟩

private lemma combine_boundary_and_half_var3 {t₀ t₁ : ℝ} {u v : ℝ → ℝ}
    (hu₀ : ContDiffAt ℝ 3 u t₀) (hu₁ : ContDiffAt ℝ 3 u t₁)
    (hp₀ : deriv u t₀ ≠ 0) (hp₁ : deriv u t₁ ≠ 0)
    (hv₀ : ContDiffAt ℝ 2 v t₀) (hv₁ : ContDiffAt ℝ 2 v t₁) :
    ((iteratedDeriv 2 v t₁ / deriv u t₁ - iteratedDeriv 2 u t₁ * deriv v t₁ / deriv u t₁ ^ 2) -
      (iteratedDeriv 2 v t₀ / deriv u t₀ - iteratedDeriv 2 u t₀ * deriv v t₀ / deriv u t₀ ^ 2)) -
      (1 / 2 : ℝ) * ((∫ t in t₀..t₁, -2 * Dynamics.schwarzian u t * (deriv u t)⁻¹ *
        variationOp u v t) + (boundaryB1 u v t₁ - boundaryB1 u v t₀)) =
      (∫ t in t₀..t₁, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) +
        (schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀) := by
  have hint_eq : (-(1 / 2 : ℝ)) *
      (∫ t in t₀..t₁, -2 * Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) =
      ∫ t in t₀..t₁, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [schwarzianBoundaryTerm_eq_b1 hu₁ hp₁ hv₁, schwarzianBoundaryTerm_eq_b1 hu₀ hp₀ hv₀, ← hint_eq]
  ring

/-- **Differentiation of $\mathcal{I}_S[u + s v]$ at $s = 0$** for $C^3$ regular $u$ and $C^3$
variation $v$. -/
theorem hasDerivAt_schwarzianFunctional_add_smul {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 v t) :
    HasDerivAt (fun s : ℝ ↦ schwarzianFunctional t₀ t₁ (fun t ↦ u t + s * v t))
      ((∫ t in t₀..t₁, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) +
        (schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀)) 0 := by
  have ht0 := left_mem_Icc.mpr ht; have ht1 := right_mem_Icc.mpr ht
  have hev : (fun s : ℝ ↦ schwarzianFunctional t₀ t₁ (fun t ↦ u t + s * v t)) =ᶠ[𝓝 0] fun s : ℝ ↦
      ((iteratedDeriv 2 u t₁ + s * iteratedDeriv 2 v t₁) / (deriv u t₁ + s * deriv v t₁) -
        (iteratedDeriv 2 u t₀ + s * iteratedDeriv 2 v t₀) / (deriv u t₀ + s * deriv v t₀)) -
        (1 / 2 : ℝ) * lagrangianFunctional t₀ t₁ (fun t ↦ u t + s * v t) := by
    filter_upwards [eventually_add_smul_regular ht hu hp hv] with s hs
    rw [schwarzianFunctional_eq_boundary_sub_half_lagrangianFunctional ht
      (fun t ht' ↦ (hs t ht').1) (fun t ht' ↦ (hs t ht').2.2.1),
      (hs t₁ ht1).2.1, (hs t₁ ht1).2.2.2, (hs t₀ ht0).2.1, (hs t₀ ht0).2.2.2]
  have h_end : ∀ t ∈ Icc t₀ t₁, HasDerivAt
      (fun s : ℝ ↦ (iteratedDeriv 2 u t + s * iteratedDeriv 2 v t) / (deriv u t + s * deriv v t))
      (iteratedDeriv 2 v t / deriv u t - iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2) 0 := by
    intro t ht'
    have hnum : HasDerivAt (fun s : ℝ ↦ iteratedDeriv 2 u t + s * iteratedDeriv 2 v t)
        (iteratedDeriv 2 v t) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (iteratedDeriv 2 u t)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (iteratedDeriv 2 v t))
    have hden : HasDerivAt (fun s : ℝ ↦ deriv u t + s * deriv v t) (deriv v t) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (deriv u t)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v t))
    exact (hnum.fun_div hden (by simpa using hp t ht')).congr_deriv
      (by simp only [zero_mul, add_zero]; field_simp [hp t ht'])
  have hv2 : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 v t := fun t ht' ↦ (hv t ht').of_le (by norm_num)
  have hL_diff := (hasDerivAt_lagrangianFunctional_add_smul ht
    (fun t ht' ↦ (hu t ht').of_le (by norm_num)) hp hv2).differentiableAt.hasDerivAt
  rw [← firstVariation_def,
    firstVariation_lagrangianFunctional_eq_schwarzian_variationOp ht hu hp hv2] at hL_diff
  exact hev.hasDerivAt_iff.mpr <| (((h_end t₁ ht1).fun_sub (h_end t₀ ht0)).fun_sub
    (hL_diff.const_mul (1 / 2 : ℝ))).congr_deriv (combine_boundary_and_half_var3
      (hu t₀ ht0) (hu t₁ ht1) (hp t₀ ht0) (hp t₁ ht1) (hv2 t₀ ht0) (hv2 t₁ ht1))

/-- **First variation formula for $\mathcal{I}_S$**: $\delta_v \mathcal{I}_S[u] =
\int_{t_0}^{t_1} S(u) (u')^{-1} D_u(v) \, dt + B(u, v)|_{t_0}^{t_1}$. -/
theorem firstVariation_schwarzianFunctional_eq {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 v t) :
    firstVariation (schwarzianFunctional t₀ t₁) u v =
      (∫ t in t₀..t₁, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) +
        (schwarzianBoundaryTerm u v t₁ - schwarzianBoundaryTerm u v t₀) := by
  rw [firstVariation_def]; exact (hasDerivAt_schwarzianFunctional_add_smul ht hu hp hv).deriv

/-- Under `HasZeroSchwarzianBoundaryDiff t₀ t₁ u v`, $\delta_v \mathcal{I}_S[u] =
\int_{t_0}^{t_1} S(u) (u')^{-1} D_u(v) \, dt$. -/
theorem firstVariation_schwarzianFunctional_of_hasZeroSchwarzianBoundaryDiff {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {u v : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 v t)
    (hb : HasZeroSchwarzianBoundaryDiff t₀ t₁ u v) :
    firstVariation (schwarzianFunctional t₀ t₁) u v =
      ∫ t in t₀..t₁, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t := by
  rw [firstVariation_schwarzianFunctional_eq ht hu hp hv, hasZeroSchwarzianBoundaryDiff_iff.mp hb,
    add_zero]

private lemma fderiv_swap_of_contDiffAt {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hg : ContDiffAt ℝ 2 g z) (a b : ℝ × ℝ) :
    fderiv ℝ (fun w ↦ fderiv ℝ g w a) z b = fderiv ℝ (fun w ↦ fderiv ℝ g w b) z a := by
  have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ g w a)
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ fderiv ℝ g w b)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp z hd.hasFDerivAt
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hg.isSymmSndFDerivAt (by norm_num)).eq b a

private lemma contDiffAt_fderiv_apply {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g z) (e : ℝ × ℝ) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (fun w ↦ fderiv ℝ g w e) z :=
  ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt).comp z (hg.fderiv_right (by norm_cast))

private lemma hasDerivAt_fst_slice {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun τ ↦ g (τ, s)) (fderiv ℝ g (t, s) (1, 0)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

private lemma hasDerivAt_snd_slice {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun σ ↦ g (t, σ)) (fderiv ℝ g (t, s) (0, 1)) s :=
  hg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- **Equivalence of two-parameter family variation and additive first variation for
$\mathcal{I}_S$** for $C^4$ families $\varphi$ around $[t_0, t_1] \times \{0\}$. -/
theorem familyVariation_schwarzianFunctional_eq_firstVariation {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {φ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 φ (t, 0))
    (hu0 : ∀ t, φ (t, 0) = u t) (hv0 : ∀ t, deriv (fun s ↦ φ (t, s)) 0 = v t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    familyVariation (schwarzianFunctional t₀ t₁) (fun t s ↦ φ (t, s)) =
      firstVariation (schwarzianFunctional t₀ t₁) u v := by
  have hu_cd : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 u t := fun t ht' ↦ by
    have hcomp : ContDiffAt ℝ 4 (fun τ ↦ φ (τ, 0)) t :=
      (hφ t ht').comp t (contDiffAt_id.prodMk contDiffAt_const)
    exact ((funext hu0 : (fun τ ↦ φ (τ, 0)) = u) ▸ hcomp).of_le (by norm_num)
  have hv_cd : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 v t := fun t ht' ↦ by
    have hfd : ContDiffAt ℝ 3 (fun τ ↦ fderiv ℝ φ (τ, 0) (0, 1)) t :=
      (contDiffAt_fderiv_apply (m := 3) (hφ t ht') (0, 1)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hev : (fun τ ↦ fderiv ℝ φ (τ, 0) (0, 1)) =ᶠ[𝓝 t] v :=
      Eventually.mono ((continuousAt_id.prodMk continuousAt_const).eventually
        ((hφ t ht').eventually (by norm_num))) fun τ hτ_cd ↦ by
        dsimp only [id_eq] at hτ_cd
        rw [← hv0 τ, (hasDerivAt_snd_slice (hτ_cd.differentiableAt (by norm_num))).deriv]
    exact hfd.congr_of_eventuallyEq hev.symm
  let φ₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
  let φ₂ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ₁ z (1, 0)
  obtain ⟨t_min, ht_min, h_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn
      (continuousOn_deriv_of_contDiffAt hu_cd (n := 3) (by norm_num)))
  set m : ℝ := |deriv u t_min|; have hm_pos : 0 < m := abs_pos.mpr (hp t_min ht_min)
  let W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 4 φ z ∧ m / 2 < |φ₁ z|}
  have hW_nhds : ∀ t ∈ Icc t₀ t₁, W ∈ 𝓝 (t, (0 : ℝ)) := fun t ht' ↦ by
    have hφ₁_0 : φ₁ (t, 0) = deriv u t := by
      rw [← (funext hu0 : (fun τ ↦ φ (τ, 0)) = u),
        (hasDerivAt_fst_slice ((hφ t ht').differentiableAt (by norm_num))).deriv]
    exact ((hφ t ht').eventually (by norm_num)).and ((continuous_abs.continuousAt.comp
      (contDiffAt_fderiv_apply (m := 3) (hφ t ht') (1, 0)).continuousAt).eventually
      (lt_mem_nhds (show m / 2 < (abs ∘ fun w ↦ fderiv ℝ φ w (1, 0)) (t, 0) by
        change m / 2 < |φ₁ (t, 0)|; rw [hφ₁_0]; linarith [show m ≤ |deriv u t| from h_min ht'])))
  obtain ⟨U, V, hU_open, hV_open, hIcc_U, h0_V, hUV⟩ := generalized_tube_lemma
    (isCompact_Icc (a := t₀) (b := t₁)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_interior (s := W)) (fun ⟨z1, z2⟩ ⟨hz1, hz2⟩ ↦ by
      dsimp only at hz1 hz2; rw [mem_singleton_iff.mp hz2]
      exact mem_interior_iff_mem_nhds.mpr (hW_nhds z1 hz1))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0_V rfl)
  have h_good : ∀ t ∈ U, ∀ s ∈ Ioo (-δ) δ, ContDiffAt ℝ 4 φ (t, s) ∧ m / 2 < |φ₁ (t, s)| :=
    fun t htU s hs ↦ interior_subset (hUV ⟨htU, hδ_ball (by simpa [Real.dist_eq, abs_lt] using hs)⟩)
  have h_deriv1 : ∀ t ∈ U, ∀ s ∈ Ioo (-δ) δ, deriv (fun τ ↦ φ (τ, s)) t = φ₁ (t, s) :=
    fun t htU s hs ↦
      (hasDerivAt_fst_slice ((h_good t htU s hs).1.differentiableAt (by norm_num))).deriv
  have h_deriv2 : ∀ t ∈ U, ∀ s ∈ Ioo (-δ) δ,
      iteratedDeriv 2 (fun τ ↦ φ (τ, s)) t = φ₂ (t, s) := fun t htU s hs ↦ by
    have hev : deriv (fun τ ↦ φ (τ, s)) =ᶠ[𝓝 t] fun τ ↦ φ₁ (τ, s) :=
      Eventually.mono (hU_open.mem_nhds htU) fun τ hτ ↦ h_deriv1 τ hτ s hs
    have hφ₁_cd := contDiffAt_fderiv_apply (m := 3) (h_good t htU s hs).1 (1, 0)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_fst_slice (hφ₁_cd.differentiableAt (by norm_num))).deriv]
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
  have h_dφ₁_eq : ∀ τ ∈ U, fderiv ℝ φ₁ (τ, 0) (0, 1) = deriv v τ := fun τ hτ ↦ by
    have hcd_τ := (h_good τ hτ 0 h0_mem).1
    have hψ₁_eq : (fun σ ↦ fderiv ℝ φ (σ, 0) (0, 1)) =ᶠ[𝓝 τ] v :=
      Eventually.mono (hU_open.mem_nhds hτ) fun σ hσ ↦ by
        rw [← hv0 σ, (hasDerivAt_snd_slice ((h_good σ hσ 0 h0_mem).1.differentiableAt
          (by norm_num))).deriv]
    rw [fderiv_swap_of_contDiffAt (hcd_τ.of_le (by norm_num)) (1, 0) (0, 1),
      ← (hasDerivAt_fst_slice ((contDiffAt_fderiv_apply (m := 3) hcd_τ (0, 1)).differentiableAt
        (by norm_num))).deriv, hψ₁_eq.deriv_eq]
  have h_end_fam : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun s : ℝ ↦ φ₂ (t, s) / φ₁ (t, s))
      (iteratedDeriv 2 v t / deriv u t - iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2) 0 := by
    intro t ht'
    have hφ₁_cd := contDiffAt_fderiv_apply (m := 3) (h_good t (hIcc_U ht') 0 h0_mem).1 (1, 0)
    have hφ₂_cd := contDiffAt_fderiv_apply (m := 2) hφ₁_cd (1, 0)
    have hdφ₁_cd := contDiffAt_fderiv_apply (m := 2) hφ₁_cd (0, 1)
    have hev_dφ₁ : (fun τ ↦ fderiv ℝ φ₁ (τ, 0) (0, 1)) =ᶠ[𝓝 t] deriv v :=
      Eventually.mono (hU_open.mem_nhds (hIcc_U ht')) h_dφ₁_eq
    have hdφ₂_0 : fderiv ℝ φ₂ (t, 0) (0, 1) = iteratedDeriv 2 v t := by
      rw [fderiv_swap_of_contDiffAt (hφ₁_cd.of_le (by norm_num)) (1, 0) (0, 1),
        ← (hasDerivAt_fst_slice (hdφ₁_cd.differentiableAt (by norm_num))).deriv,
        hev_dφ₁.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have hφ₁_0 : φ₁ (t, 0) = deriv u t := by
      rw [← h_deriv1 t (hIcc_U ht') 0 h0_mem, (funext hu0 : (fun τ ↦ φ (τ, 0)) = u)]
    have hφ₂_0 : φ₂ (t, 0) = iteratedDeriv 2 u t := by
      rw [← h_deriv2 t (hIcc_U ht') 0 h0_mem, (funext hu0 : (fun τ ↦ φ (τ, 0)) = u)]
    have hs2 : HasDerivAt (fun s ↦ φ₂ (t, s)) (iteratedDeriv 2 v t) 0 :=
      (hasDerivAt_snd_slice (hφ₂_cd.differentiableAt (by norm_num))).congr_deriv hdφ₂_0
    have hs1 : HasDerivAt (fun s ↦ φ₁ (t, s)) (deriv v t) 0 :=
      (hasDerivAt_snd_slice (hφ₁_cd.differentiableAt (by norm_num))).congr_deriv
        (h_dφ₁_eq t (hIcc_U ht'))
    exact (hs2.fun_div hs1 (hφ₁_0 ▸ hp t ht')).congr_deriv
      (by rw [hφ₁_0, hφ₂_0]; field_simp [hp t ht'])
  have hL_ev : (fun s : ℝ ↦ lagrangianFunctional t₀ t₁ (fun t ↦ φ (t, s))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ∫ t in t₀..t₁, (φ₂ (t, s) / φ₁ (t, s)) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with s hs
    rw [lagrangianFunctional_def]; refine intervalIntegral.integral_congr fun t ht' ↦ ?_
    have ht_Icc : t ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ ht'
    rw [secondOrderLagrangian_def, h_deriv1 t (hIcc_U ht_Icc) s hs, h_deriv2 t (hIcc_U ht_Icc) s hs]
  have hL_cd_int : ContDiffOn ℝ 1 (fun s : ℝ ↦ ∫ t in t₀..t₁, (φ₂ (t, s) / φ₁ (t, s)) ^ 2)
      (Ioo (-δ) δ) := by
    refine ContDiffOn.parametric_intervalIntegral isOpen_Ioo fun ⟨s, t⟩ ⟨hs, ht'⟩ ↦ ?_
    have ht_Icc : t ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ ht'
    have hφ_cd := (h_good t (hIcc_U ht_Icc) s hs).1
    have hφ₁_cd := (contDiffAt_fderiv_apply (m := 3) hφ_cd (1, 0)).comp (s, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)
    have hφ₂_cd := (contDiffAt_fderiv_apply (m := 2)
      (contDiffAt_fderiv_apply (m := 3) hφ_cd (1, 0)) (1, 0)).comp (s, t)
      (contDiffAt_snd.prodMk contDiffAt_fst)
    have hne := abs_pos.mp (lt_trans (half_pos hm_pos) (h_good t (hIcc_U ht_Icc) s hs).2)
    exact (((hφ₂_cd.of_le (by norm_num)).div (hφ₁_cd.of_le (by norm_num)) hne).pow
      2).contDiffWithinAt
  have hL_fam_hasDeriv : HasDerivAt (fun s : ℝ ↦ lagrangianFunctional t₀ t₁ (fun t ↦ φ (t, s)))
      (firstVariation (lagrangianFunctional t₀ t₁) u v) 0 := by
    have hd := hL_ev.hasDerivAt_iff.mpr ((hL_cd_int.contDiffAt
      (Ioo_mem_nhds (by linarith) hδ_pos)).differentiableAt one_ne_zero).hasDerivAt
    rwa [← hL_ev.deriv_eq, ← familyVariation_def,
      familyVariation_lagrangianFunctional_eq_firstVariation ht
        (fun t ht' ↦ (hφ t ht').of_le (by norm_num)) hu0 hv0 hp] at hd
  have ht0 := left_mem_Icc.mpr ht; have ht1 := right_mem_Icc.mpr ht
  have hS_ev : (fun s : ℝ ↦ schwarzianFunctional t₀ t₁ (fun t ↦ φ (t, s))) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (φ₂ (t₁, s) / φ₁ (t₁, s) - φ₂ (t₀, s) / φ₁ (t₀, s)) -
        (1 / 2 : ℝ) * lagrangianFunctional t₀ t₁ (fun t ↦ φ (t, s)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with s hs
    have hs_cd : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 (fun τ ↦ φ (τ, s)) t := fun t ht' ↦
      (((h_good t (hIcc_U ht') s hs).1.comp t
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num))
    have hs_ne : ∀ t ∈ Icc t₀ t₁, deriv (fun τ ↦ φ (τ, s)) t ≠ 0 := fun t ht' ↦
      h_deriv1 t (hIcc_U ht') s hs ▸
        abs_pos.mp (lt_trans (half_pos hm_pos) (h_good t (hIcc_U ht') s hs).2)
    rw [schwarzianFunctional_eq_boundary_sub_half_lagrangianFunctional ht hs_cd hs_ne,
      h_deriv1 t₁ (hIcc_U ht1) s hs, h_deriv2 t₁ (hIcc_U ht1) s hs,
      h_deriv1 t₀ (hIcc_U ht0) s hs, h_deriv2 t₀ (hIcc_U ht0) s hs]
  have hv2 : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 v t := fun t ht' ↦ (hv_cd t ht').of_le (by norm_num)
  rw [firstVariation_lagrangianFunctional_eq_schwarzian_variationOp ht hu_cd hp hv2]
    at hL_fam_hasDeriv
  rw [familyVariation_def, hS_ev.deriv_eq, (((h_end_fam t₁ ht1).fun_sub (h_end_fam t₀ ht0)).fun_sub
    (hL_fam_hasDeriv.const_mul (1 / 2 : ℝ))).deriv,
    firstVariation_schwarzianFunctional_eq ht hu_cd hp hv_cd]
  exact combine_boundary_and_half_var3 (hu_cd t₀ ht0) (hu_cd t₁ ht1) (hp t₀ ht0) (hp t₁ ht1)
    (hv2 t₀ ht0) (hv2 t₁ ht1)

end BoundaryAndFirstVariation

section ClassicalEulerLagrangeForSchwarzianFunctional

private lemma firstVariation_schwarzian_eq_neg_half_lagrangian_of_secondOrderFixed
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ} (hu : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Icc t₀ t₁, deriv u t ≠ 0) (hv : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 v t)
    (hfix : IsSecondOrderFixedOn t₀ t₁ v) :
    firstVariation (schwarzianFunctional t₀ t₁) u v =
      -(1 / 2 : ℝ) * firstVariation (lagrangianFunctional t₀ t₁) u v := by
  have ht0 := left_mem_Icc.mpr ht; have ht1 := right_mem_Icc.mpr ht
  have hv2 : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 2 v t := fun t ht' ↦ (hv t ht').of_le (by norm_num)
  obtain ⟨hb0, hb1⟩ := schwarzianBoundaryTerm_eq_zero_of_isSecondOrderFixedOn
    (hu t₀ ht0) (hu t₁ ht1) (hp t₀ ht0) (hp t₁ ht1) (hv2 t₀ ht0) (hv2 t₁ ht1) hfix
  obtain ⟨hb1_0, hb1_1⟩ := boundaryB1_eq_zero_of_isFirstOrderFixedOn u hfix.isFirstOrderFixedOn
  rw [firstVariation_schwarzianFunctional_eq ht hu hp hv, hb0, hb1, sub_self, add_zero,
    firstVariation_lagrangianFunctional_eq_schwarzian_variationOp ht hu hp hv2,
    hb1_0, hb1_1, sub_self, add_zero, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma satisfiesEulerLagrange4At_of_smooth_secondOrderFixed_critical {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {u : ℝ → ℝ} (hu : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Icc t₀ t₁, deriv u t ≠ 0)
    (hcrit : IsCriticalPoint (schwarzianFunctional t₀ t₁)
      (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ IsSecondOrderFixedOn t₀ t₁ v) u) :
    ∀ t ∈ Icc t₀ t₁, SatisfiesEulerLagrange4At u t := by
  have hu3 : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 u t := fun t ht' ↦ (hu t ht').of_le (by norm_num)
  let E : ℝ → ℝ := fun t ↦ (2 * iteratedDeriv 4 u t / deriv u t +
    6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
    8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) * (deriv u t)⁻¹
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 4) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)
  have hc4 := continuousOn_iteratedDeriv hu (n := 4) (k := 4) (by norm_num)
  have hE_cont : ContinuousOn E (Icc t₀ t₁) := by fun_prop (disch := intro t ht'; simp [hp t ht'])
  have h_ae_zero : ∀ᵐ t ∂volume, t ∈ Ioo t₀ t₁ → E t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hE_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun g hg_sm _ hg_tsupp ↦ ?_
    have hg_zero_at : ∀ a : ℝ, a ∉ Ioo t₀ t₁ → g =ᶠ[𝓝 a] 0 := fun a ha ↦
      Eventually.mono ((isClosed_tsupport g).isOpen_compl.mem_nhds
        (fun hmem ↦ ha (hg_tsupp hmem))) fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hg0 := hg_zero_at t₀ (by simp); have hg1 := hg_zero_at t₁ (by simp)
    have hfix2 : IsSecondOrderFixedOn t₀ t₁ g := isSecondOrderFixedOn_iff.mpr
      ⟨hg0.eq_of_nhds, hg1.eq_of_nhds, by simp [hg0.deriv_eq], by simp [hg1.deriv_eq],
        by simp [hg0.iteratedDeriv_eq 2], by simp [hg1.iteratedDeriv_eq 2]⟩
    have hv_zero := isCriticalPoint_iff.mp hcrit g ⟨hg_sm, hfix2⟩
    rw [firstVariation_schwarzian_eq_neg_half_lagrangian_of_secondOrderFixed ht.le hu3 hp
      (fun _ _ ↦ (hg_sm.contDiffAt).of_le (by simp)) hfix2,
      firstVariation_lagrangianFunctional_eq_var4 ht.le hu hp
        (fun _ _ ↦ (hg_sm.contDiffAt).of_le (by simp)),
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hfix2.isFirstOrderFixedOn).1,
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hfix2.isFirstOrderFixedOn).2,
      sub_self, add_zero] at hv_zero
    have hint_zero : ∫ t in t₀..t₁, E t * g t = 0 := by linarith
    have hcompl : ∀ t ∉ Ioc t₀ t₁, g t • E t = 0 := fun t ht' ↦ by
      simp [(hg_zero_at t fun hmem ↦ ht' ⟨hmem.1, hmem.2.le⟩).eq_of_nhds]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le ht.le]
    simpa only [smul_eq_mul, E, mul_comm (g _)] using hint_zero
  have hE_Icc : EqOn E 0 (Icc t₀ t₁) :=
    (Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr h_ae_zero)
      isOpen_Ioo (hE_cont.mono Ioo_subset_Icc_self) continuousOn_const).of_subset_closure
      hE_cont continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  intro t ht'; have hpt : deriv u t ≠ 0 := hp t ht'
  have hfac := (mul_eq_zero.mp (hE_Icc ht')).resolve_right (inv_ne_zero hpt)
  rw [satisfiesEulerLagrange4At_iff]; field_simp [hpt] at hfac ⊢; linarith

/-- **Classical Euler–Lagrange characterization for $\mathcal{I}_S$ ($C^3$ second-order fixed
variations)**. -/
theorem eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) ↔
      IsCriticalPoint (schwarzianFunctional t₀ t₁)
        (fun v ↦ (∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 v t) ∧ IsSecondOrderFixedOn t₀ t₁ v) u := by
  refine ⟨fun hel ↦ isCriticalPoint_iff.mpr fun v ⟨hv_cd, hv_fix⟩ ↦ ?_,
    fun hcrit ↦ satisfiesEulerLagrange4At_of_smooth_secondOrderFixed_critical ht hu hp
      (isCriticalPoint_iff.mpr fun v ⟨hv_sm, hv_fix⟩ ↦ isCriticalPoint_iff.mp hcrit v
        ⟨fun _ _ ↦ (hv_sm.contDiffAt).of_le (by simp), hv_fix⟩)⟩
  rw [firstVariation_schwarzian_eq_neg_half_lagrangian_of_secondOrderFixed ht.le
    (fun t ht' ↦ (hu t ht').of_le (by norm_num)) hp hv_cd hv_fix]
  have hL := isCriticalPoint_iff.mp
    ((eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional ht hu hp).mp hel) v
    ⟨fun t ht' ↦ (hv_cd t ht').of_le (by norm_num), hv_fix.isFirstOrderFixedOn⟩
  rw [hL, mul_zero]

/-- **Classical Euler–Lagrange characterization for $\mathcal{I}_S$ ($C^\infty$ second-order fixed
variations)**. -/
theorem eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed_smooth
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) ↔
      IsCriticalPoint (schwarzianFunctional t₀ t₁)
        (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ IsSecondOrderFixedOn t₀ t₁ v) u :=
  ⟨fun hel ↦ isCriticalPoint_iff.mpr fun v ⟨hv_sm, hv_fix⟩ ↦ isCriticalPoint_iff.mp
      ((eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed ht hu hp).mp hel) v
      ⟨fun _ _ ↦ (hv_sm.contDiffAt).of_le (by simp), hv_fix⟩,
    satisfiesEulerLagrange4At_of_smooth_secondOrderFixed_critical ht hu hp⟩

end ClassicalEulerLagrangeForSchwarzianFunctional

section ExtendedVariationsAndSchwarzianCharacterization

private lemma variationOp_add {u v₁ v₂ : ℝ → ℝ} {t : ℝ}
    (hv₁ : DifferentiableAt ℝ v₁ t) (hv₂ : DifferentiableAt ℝ v₂ t) :
    variationOp u (fun τ ↦ v₁ τ + v₂ τ) t = variationOp u v₁ t + variationOp u v₂ t := by
  rw [variationOp_def, variationOp_def, variationOp_def,
    (hv₁.hasDerivAt.fun_add hv₂.hasDerivAt).deriv]; ring

private lemma schwarzianBoundaryTerm_add {u v₁ v₂ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0)
    (hv₁ : ContDiffAt ℝ 2 v₁ t) (hv₂ : ContDiffAt ℝ 2 v₂ t) :
    schwarzianBoundaryTerm u (fun τ ↦ v₁ τ + v₂ τ) t =
      schwarzianBoundaryTerm u v₁ t + schwarzianBoundaryTerm u v₂ t := by
  have hd1 := ((hv₁.differentiableAt (by norm_num)).hasDerivAt.fun_add
    (hv₂.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [schwarzianBoundaryTerm_eq_expanded hu hp (hv₁.add hv₂),
    schwarzianBoundaryTerm_eq_expanded hu hp hv₁, schwarzianBoundaryTerm_eq_expanded hu hp hv₂,
    hd1, iteratedDeriv_fun_add hv₁ hv₂]; ring

/-- **Glued-parabola smooth boundary perturbation**: given $t_0 < t_1$, $C^3$ regular $u$ on
$[t_0, t_1]$, $\alpha \in \mathbb{R}$, and $\eta > 0$, there exists
$\hat{v} \in C^\infty(\mathbb{R}, \mathbb{R})$ with $B(u, \hat{v})(t_0) = \alpha$,
$B(u, \hat{v})(t_1) = 0$, and $|D_u(\hat{v})| \le \eta$ on $[t_0, t_1]$. -/
theorem exists_smooth_parabola_perturbation {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) (α : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ vHat : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) vHat ∧ schwarzianBoundaryTerm u vHat t₀ = α ∧
      schwarzianBoundaryTerm u vHat t₁ = 0 ∧ ∀ t ∈ Set.Icc t₀ t₁, |variationOp u vHat t| ≤ η := by
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 * χ₀ x
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_id.pow 2).mul χ₀.contDiff
  have hψ_zero_outside : ∀ x : ℝ, 1 < |x| → ψ =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    have hdist : χ₀.rOut ≤ dist y 0 := by
      change (1 : ℝ) ≤ dist y 0; simpa [Real.dist_eq] using hy.le
    simp [ψ, χ₀.zero_of_le_dist hdist]
  have hψ_abs_le : ∀ x : ℝ, |ψ x| ≤ 1 := fun x ↦ by
    by_cases hx : |x| ≤ 1
    · dsimp only [ψ]; rw [abs_mul, abs_pow, abs_of_nonneg χ₀.nonneg]
      nlinarith [abs_nonneg x, χ₀.le_one (x := x), χ₀.nonneg (x := x)]
    · push Not at hx; simp [(hψ_zero_outside x hx).eq_of_nhds]
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    (continuous_abs.comp (continuous_deriv_of_contDiff_top hψ_smooth)).continuousOn
  set M₁ : ℝ := |deriv ψ x_max|; have hM₁_nonneg : 0 ≤ M₁ := abs_nonneg _
  have hdψ_bound : ∀ x : ℝ, |deriv ψ x| ≤ M₁ := fun x ↦ by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · exact hx_max hx
    · have habs : 1 < |x| := by
        rw [mem_Icc, not_and_or] at hx
        rcases hx with hx | hx <;> [exact lt_abs.mpr (Or.inr (by linarith));
          exact lt_abs.mpr (Or.inl (by linarith))]
      simp [(hψ_zero_outside x habs).deriv_eq, hM₁_nonneg]
  have hc_coeff : ContinuousOn (fun t ↦ |iteratedDeriv 2 u t * (deriv u t)⁻¹|) (Icc t₀ t₁) :=
    continuous_abs.comp_continuousOn <|
      (continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).mul
        ((continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)).inv₀ fun t ht' ↦ hp t ht')
  obtain ⟨t_K, _, ht_K⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hc_coeff
  set K : ℝ := |iteratedDeriv 2 u t_K * (deriv u t_K)⁻¹|; have hK_nonneg : 0 ≤ K := abs_nonneg _
  let c : ℝ := α * deriv u t₀ / 2; let B_const : ℝ := |c| * M₁ + K * |c| + 1
  have hB_pos : 0 < B_const := by positivity
  let ε : ℝ := min (min 1 ((t₁ - t₀) / 2)) (η / B_const)
  have hε_pos : 0 < ε := lt_min (lt_min one_pos (by linarith)) (div_pos hη hB_pos)
  have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_half : ε ≤ (t₁ - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_eta : ε ≤ η / B_const := min_le_right _ _
  let vHat : ℝ → ℝ := fun t ↦ c * (t - t₀) ^ 2 * χ₀ ((t - t₀) / ε)
  have hvHat_eq_ψ : ∀ t : ℝ, vHat t = c * ε ^ 2 * ψ ((t - t₀) / ε) := fun t ↦ by
    dsimp only [vHat, ψ]; field_simp [hε_pos.ne']
  have hvHat_smooth : ContDiff ℝ (⊤ : ℕ∞) vHat :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).mul
      (χ₀.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε))
  have ht0_mem := left_mem_Icc.mpr ht.le; have ht1_mem := right_mem_Icc.mpr ht.le
  refine ⟨vHat, hvHat_smooth, ?_, ?_, ?_⟩
  · have h_ev0 : vHat =ᶠ[𝓝 t₀] fun t ↦ c * (t - t₀) ^ 2 := by
      filter_upwards [Metric.ball_mem_nhds t₀ (half_pos hε_pos)] with t ht_ball
      have hdist : (t - t₀) / ε ∈ Metric.closedBall (0 : ℝ) χ₀.rIn := by
        rw [Metric.mem_ball, Real.dist_eq] at ht_ball
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hε_pos]
        change |t - t₀| / ε ≤ 1 / 2; rw [div_le_iff₀ hε_pos]; linarith
      simp [vHat, χ₀.one_of_mem_closedBall hdist]
    have hq_deriv : deriv (fun t ↦ c * (t - t₀) ^ 2) = fun t ↦ 2 * c * (t - t₀) :=
      funext fun t ↦ (((((hasDerivAt_id' t).sub_const t₀).fun_pow 2).const_mul c).congr_deriv
        (by norm_num; ring)).deriv
    have hq_d2 : iteratedDeriv 2 (fun t ↦ c * (t - t₀) ^ 2) t₀ = 2 * c := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hq_deriv]
      exact ((((hasDerivAt_id' t₀).sub_const t₀).const_mul (2 * c)).congr_deriv (by ring)).deriv
    have hv0 : vHat t₀ = 0 := by simp [h_ev0.eq_of_nhds]
    have hdv0 : deriv vHat t₀ = 0 := by rw [h_ev0.deriv_eq, hq_deriv]; ring
    have hddv0 : iteratedDeriv 2 vHat t₀ = α * deriv u t₀ := by
      rw [h_ev0.iteratedDeriv_eq 2, hq_d2]; dsimp only [c]; ring
    rw [schwarzianBoundaryTerm_eq_expanded (hu t₀ ht0_mem) (hp t₀ ht0_mem)
      (hvHat_smooth.contDiffAt.of_le (by simp)), hv0, hdv0, hddv0]; field_simp [hp t₀ ht0_mem]; ring
  · have h_ev1 : vHat =ᶠ[𝓝 t₁] 0 := by
      filter_upwards [Ioi_mem_nhds (show t₀ + ε < t₁ by linarith)] with t ht_gt
      have hpos_num : 0 < t - t₀ := by linarith [mem_Ioi.mp ht_gt]
      have hdist : χ₀.rOut ≤ dist ((t - t₀) / ε) 0 := by
        change (1 : ℝ) ≤ dist ((t - t₀) / ε) 0
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hpos_num hε_pos), one_le_div hε_pos]
        linarith [mem_Ioi.mp ht_gt]
      simp [vHat, χ₀.zero_of_le_dist hdist]
    have hv1 : vHat t₁ = 0 := h_ev1.eq_of_nhds
    have hdv1 : deriv vHat t₁ = 0 := by simp [h_ev1.deriv_eq]
    have hddv1 : iteratedDeriv 2 vHat t₁ = 0 := by simp [h_ev1.iteratedDeriv_eq 2]
    rw [schwarzianBoundaryTerm_eq_expanded (hu t₁ ht1_mem) (hp t₁ ht1_mem)
      (hvHat_smooth.contDiffAt.of_le (by simp)), hv1, hdv1, hddv1]; simp
  · intro t ht'
    have hdvHat : deriv vHat t = c * ε * deriv ψ ((t - t₀) / ε) := by
      rw [funext hvHat_eq_ψ]
      have h_in : HasDerivAt (fun τ ↦ (τ - t₀) / ε) ε⁻¹ t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).sub_const t₀).mul_const ε⁻¹
      have h_comp : HasDerivAt (fun τ ↦ ψ ((τ - t₀) / ε)) (deriv ψ ((t - t₀) / ε) * ε⁻¹) t :=
        (hψ_smooth.differentiable (by simp) _).hasDerivAt.comp t h_in
      rw [(h_comp.const_mul (c * ε ^ 2)).deriv]; field_simp [hε_pos.ne']
    have habs_v : |vHat t| ≤ |c| * ε := by
      rw [hvHat_eq_ψ, abs_mul, abs_mul, abs_pow, abs_of_pos hε_pos]
      have hε2 : ε ^ 2 ≤ ε := by nlinarith
      calc |c| * ε ^ 2 * |ψ ((t - t₀) / ε)|
          ≤ |c| * ε ^ 2 * 1 := mul_le_mul_of_nonneg_left (hψ_abs_le _) (by positivity)
        _ ≤ |c| * ε := by linarith [mul_le_mul_of_nonneg_left hε2 (abs_nonneg c)]
    have habs_dv : |deriv vHat t| ≤ |c| * M₁ * ε := by
      rw [hdvHat, abs_mul, abs_mul, abs_of_pos hε_pos]
      calc |c| * ε * |deriv ψ ((t - t₀) / ε)|
          ≤ |c| * ε * M₁ := mul_le_mul_of_nonneg_left (hdψ_bound _) (by positivity)
        _ = |c| * M₁ * ε := by ring
    rw [variationOp_def]
    calc |deriv vHat t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * vHat t|
        ≤ |deriv vHat t| + |iteratedDeriv 2 u t * (deriv u t)⁻¹| * |vHat t| := by
          simpa only [abs_mul] using abs_sub (deriv vHat t)
            (iteratedDeriv 2 u t * (deriv u t)⁻¹ * vHat t)
      _ ≤ |c| * M₁ * ε + K * (|c| * ε) :=
        add_le_add habs_dv (mul_le_mul (ht_K ht') habs_v (abs_nonneg _) hK_nonneg)
      _ ≤ B_const * ε := by dsimp [B_const]; nlinarith [hε_pos.le]
      _ ≤ B_const * (η / B_const) := mul_le_mul_of_nonneg_left hε_le_eta hB_pos.le
      _ = η := mul_div_cancel₀ η hB_pos.ne'

private lemma contDiff_eval_polynomial (P : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ P.eval t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

private lemma contDiff_top_antideriv_polynomial (t₀ : ℝ) (P : ℝ[X]) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ ∫ τ in t₀..t, P.eval τ) ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ τ in t₀..s, P.eval τ) (P.eval t) t := by
  have hP_sm := contDiff_eval_polynomial P; have hP_cont := hP_sm.continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ ∫ τ in t₀..s, P.eval τ) (P.eval t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hP_cont.intervalIntegrable _ _)
      hP_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hP_cont.continuousAt
  refine ⟨contDiff_infty_iff_fderiv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩, hderiv⟩
  have hfderiv_eq : fderiv ℝ (fun t ↦ ∫ τ in t₀..t, P.eval τ) =
      fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (P.eval t) := by
    ext t; simpa using DFunLike.congr_fun (hderiv t).hasFDerivAt.fderiv 1
  rw [hfderiv_eq]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp hP_sm

/-- **Uniform approximation of continuous targets by $D_u(\tilde{v})$** using smooth variations
satisfying `HasZeroSchwarzianBoundaryDiff t₀ t₁ u vTilde`. -/
theorem exists_smooth_admissible_variation_approx {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc t₀ t₁)) {ε : ℝ} (hε : 0 < ε) :
    ∃ vTilde : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) vTilde ∧ HasZeroSchwarzianBoundaryDiff t₀ t₁ u vTilde ∧
      ∀ t ∈ Set.Icc t₀ t₁, |variationOp u vTilde t - φ t| ≤ ε := by
  let clamp : ℝ → ℝ := fun τ ↦ max t₀ (min t₁ τ)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Icc t₀ t₁ := fun τ ↦
    ⟨le_max_left _ _, max_le ht.le (min_le_left _ _)⟩
  have hclamp_id : ∀ τ ∈ Icc t₀ t₁, clamp τ = τ := fun τ hτ ↦ by
    dsimp only [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let gExt : ℝ → ℝ := fun τ ↦ φ (clamp τ) / deriv u (clamp τ)
  have hgExt_cont : Continuous gExt :=
    (hφ.div (continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num))
      fun s hs ↦ hp s hs).comp_continuous hclamp_cont hclamp_mem
  let I₀ : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, gExt τ
  have hI₀_deriv : ∀ t : ℝ, HasDerivAt I₀ (gExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable _ _)
      hgExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt
  have hI₀_cont : Continuous I₀ := Differentiable.continuous fun t ↦ (hI₀_deriv t).differentiableAt
  let v₀ : ℝ → ℝ := fun t ↦ deriv u t * I₀ t; have hv₀_t₀ : v₀ t₀ = 0 := by simp [v₀, I₀]
  have hv₀_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt v₀ (iteratedDeriv 2 u t * I₀ t + φ t) t :=
    fun t ht' ↦ ((hasDerivAt_deriv (hu t ht') (n := 3) (by norm_num)).fun_mul
      (hI₀_deriv t)).congr_deriv
        (by dsimp only [gExt]; rw [hclamp_id t ht', mul_div_cancel₀ _ (hp t ht')])
  have hv₀_op : ∀ t ∈ Icc t₀ t₁, variationOp u v₀ t = φ t := fun t ht' ↦ by
    rw [variationOp_def, (hv₀_deriv t ht').deriv]; dsimp only [v₀]; field_simp [hp t ht']; ring
  have hdv₀_contOn : ContinuousOn (deriv v₀) (Icc t₀ t₁) :=
    ContinuousOn.congr (((continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).mul
      hI₀_cont.continuousOn).add hφ) fun t ht' ↦ (hv₀_deriv t ht').deriv
  have hc_coeff : ContinuousOn (fun t ↦ |iteratedDeriv 2 u t * (deriv u t)⁻¹|) (Icc t₀ t₁) :=
    continuous_abs.comp_continuousOn <|
      (continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).mul
        ((continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)).inv₀ fun t ht' ↦ hp t ht')
  obtain ⟨t_K, _, ht_K⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) hc_coeff
  set K : ℝ := |iteratedDeriv 2 u t_K * (deriv u t_K)⁻¹|; have hK_nonneg : 0 ≤ K := abs_nonneg _
  have hden_pos : 0 < 1 + K * (t₁ - t₀) := by
    nlinarith [mul_nonneg hK_nonneg (sub_nonneg.mpr ht.le)]
  let δ : ℝ := (ε / 2) / (1 + K * (t₁ - t₀)); have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn t₀ t₁ (deriv v₀) hdv₀_contOn δ hδ_pos
  let v₁ : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, P.eval τ
  obtain ⟨hv₁_smooth, hv₁_deriv⟩ := contDiff_top_antideriv_polynomial t₀ P
  have hP_cont := (contDiff_eval_polynomial P).continuous
  have hv₁_approx : ∀ t ∈ Icc t₀ t₁, |variationOp u v₁ t - φ t| ≤ ε / 2 := fun t ht' ↦ by
    have hsub_uIcc : uIcc t₀ t ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le ht'.1]; exact fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht'.2⟩
    have hsub_Icc : Icc t₀ t ⊆ Icc t₀ t₁ := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht'.2⟩
    have hv₀_eq_int : v₀ t = ∫ τ in t₀..t, deriv v₀ τ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ (hv₀_deriv τ (hsub_uIcc hτ)).congr_deriv
          (hv₀_deriv τ (hsub_uIcc hτ)).deriv.symm)
        ((hdv₀_contOn.mono hsub_uIcc).intervalIntegrable (μ := volume))
      linarith [hv₀_t₀]
    have hv₁_sub : |v₁ t - v₀ t| ≤ (t₁ - t₀) * δ := by
      rw [hv₀_eq_int]; dsimp only [v₁]
      rw [← intervalIntegral.integral_sub (hP_cont.intervalIntegrable _ _)
        ((hdv₀_contOn.mono hsub_uIcc).intervalIntegrable (μ := volume))]
      calc |∫ τ in t₀..t, (P.eval τ - deriv v₀ τ)|
          ≤ ∫ τ in t₀..t, |P.eval τ - deriv v₀ τ| :=
            intervalIntegral.abs_integral_le_integral_abs ht'.1
        _ ≤ ∫ _ in t₀..t, δ := by
            refine intervalIntegral.integral_mono_on ht'.1 ?_ intervalIntegrable_const
              fun τ hτ ↦ (hP τ (hsub_Icc hτ)).le
            exact ((continuous_abs.comp_continuousOn
              (hP_cont.continuousOn.sub hdv₀_contOn)).mono
                hsub_Icc).intervalIntegrable_of_Icc (μ := volume) ht'.1
        _ ≤ (t₁ - t₀) * δ := by simp; nlinarith [ht'.2, hδ_pos.le]
    have hdv₁_sub : |deriv v₁ t - deriv v₀ t| ≤ δ := by
      rw [(hv₁_deriv t).deriv]; exact (hP t ht').le
    rw [← hv₀_op t ht', variationOp_def, variationOp_def]
    calc |(deriv v₁ t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * v₁ t) -
            (deriv v₀ t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * v₀ t)|
        = |(deriv v₁ t - deriv v₀ t) -
            iteratedDeriv 2 u t * (deriv u t)⁻¹ * (v₁ t - v₀ t)| := by ring_nf
      _ ≤ |deriv v₁ t - deriv v₀ t| + |iteratedDeriv 2 u t * (deriv u t)⁻¹| * |v₁ t - v₀ t| := by
          simpa only [abs_mul] using abs_sub (deriv v₁ t - deriv v₀ t)
            (iteratedDeriv 2 u t * (deriv u t)⁻¹ * (v₁ t - v₀ t))
      _ ≤ δ + K * ((t₁ - t₀) * δ) :=
        add_le_add hdv₁_sub (mul_le_mul (ht_K ht') hv₁_sub (abs_nonneg _) hK_nonneg)
      _ = δ * (1 + K * (t₁ - t₀)) := by ring
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hden_pos.ne'
  obtain ⟨vHat, hvHat_smooth, hvHat_0, hvHat_1, hvHat_op⟩ :=
    exists_smooth_parabola_perturbation ht hu hp
      (schwarzianBoundaryTerm u v₁ t₁ - schwarzianBoundaryTerm u v₁ t₀) (half_pos hε)
  refine ⟨fun t ↦ v₁ t + vHat t, hv₁_smooth.add hvHat_smooth, ?_, fun t ht' ↦ ?_⟩
  · have ht0 := left_mem_Icc.mpr ht.le; have ht1 := right_mem_Icc.mpr ht.le
    rw [hasZeroSchwarzianBoundaryDiff_iff,
      schwarzianBoundaryTerm_add (hu t₁ ht1) (hp t₁ ht1)
        (hv₁_smooth.contDiffAt.of_le (by simp)) (hvHat_smooth.contDiffAt.of_le (by simp)),
      schwarzianBoundaryTerm_add (hu t₀ ht0) (hp t₀ ht0)
        (hv₁_smooth.contDiffAt.of_le (by simp)) (hvHat_smooth.contDiffAt.of_le (by simp)),
      hvHat_0, hvHat_1]; ring
  · rw [variationOp_add (hv₁_smooth.differentiable (by simp) t)
      (hvHat_smooth.differentiable (by simp) t)]
    calc |variationOp u v₁ t + variationOp u vHat t - φ t|
        = |(variationOp u v₁ t - φ t) + variationOp u vHat t| := by ring_nf
      _ ≤ |variationOp u v₁ t - φ t| + |variationOp u vHat t| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hv₁_approx t ht') (hvHat_op t ht')
      _ = ε := add_halves ε

private lemma schwarzian_eq_zero_of_smooth_critical {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Icc t₀ t₁, deriv u t ≠ 0)
    (hcrit : IsCriticalPoint (schwarzianFunctional t₀ t₁)
      (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ HasZeroSchwarzianBoundaryDiff t₀ t₁ u v) u) :
    ∀ t ∈ Icc t₀ t₁, Dynamics.schwarzian u t = 0 := by
  let w : ℝ → ℝ := fun t ↦ Dynamics.schwarzian u t * (deriv u t)⁻¹
  have hw_cont : ContinuousOn w (Icc t₀ t₁) := (continuousOn_schwarzian hu hp).mul
    ((continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)).inv₀ fun t ht' ↦ hp t ht')
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_abs.comp_continuousOn hw_cont)
  set M_w : ℝ := |w t_M|; have hM_nonneg : 0 ≤ M_w := abs_nonneg _
  have hint_sq_le_zero : (∫ t in t₀..t₁, w t ^ 2) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_; rw [zero_add]
    have hden_pos : 0 < (M_w + 1) * (t₁ - t₀) := mul_pos (by linarith) (sub_pos.mpr ht)
    let ε : ℝ := δ / ((M_w + 1) * (t₁ - t₀))
    obtain ⟨vTilde, hv_sm, hv_bdry, hv_approx⟩ :=
      exists_smooth_admissible_variation_approx ht hu hp hw_cont (div_pos hδ hden_pos)
    have hv_zero := isCriticalPoint_iff.mp hcrit vTilde ⟨hv_sm, hv_bdry⟩
    rw [firstVariation_schwarzianFunctional_of_hasZeroSchwarzianBoundaryDiff ht.le hu hp
      (fun _ _ ↦ (hv_sm.contDiffAt).of_le (by simp)) hv_bdry] at hv_zero
    have hv_op_cont : ContinuousOn (variationOp u vTilde) (Icc t₀ t₁) := by
      have hop_eq : variationOp u vTilde =
          fun t ↦ deriv vTilde t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * vTilde t :=
        funext fun t ↦ variationOp_def u vTilde t
      rw [hop_eq]
      exact (continuous_deriv_of_contDiff_top hv_sm).continuousOn.sub
        (((continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).mul
          ((continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)).inv₀
            fun t ht' ↦ hp t ht')).mul hv_sm.continuous.continuousOn)
    have hdiff_eq : (∫ t in t₀..t₁, w t ^ 2) =
        ∫ t in t₀..t₁, w t * (w t - variationOp u vTilde t) := by
      have hint1 : IntervalIntegrable (fun t ↦ w t ^ 2) volume t₀ t₁ :=
        (hw_cont.pow 2).intervalIntegrable_of_Icc ht.le
      have hint2 : IntervalIntegrable (fun t ↦ w t * variationOp u vTilde t) volume t₀ t₁ :=
        (hw_cont.mul hv_op_cont).intervalIntegrable_of_Icc ht.le
      have hsub := intervalIntegral.integral_sub hint1 hint2
      dsimp only [w] at hv_zero ⊢; rw [hv_zero, sub_zero] at hsub; rw [← hsub]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hdiff_eq]
    calc (∫ t in t₀..t₁, w t * (w t - variationOp u vTilde t))
        ≤ ∫ t in t₀..t₁, |w t * (w t - variationOp u vTilde t)| :=
          (le_abs_self _).trans (intervalIntegral.abs_integral_le_integral_abs ht.le)
      _ ≤ ∫ _ in t₀..t₁, (M_w + 1) * ε := by
          have hint_abs : IntervalIntegrable (fun t ↦ |w t * (w t - variationOp u vTilde t)|)
              volume t₀ t₁ := (continuous_abs.comp_continuousOn
            (hw_cont.mul (hw_cont.sub hv_op_cont))).intervalIntegrable_of_Icc ht.le
          refine intervalIntegral.integral_mono_on ht.le hint_abs intervalIntegrable_const
            fun t ht' ↦ ?_
          rw [abs_mul, abs_sub_comm]
          have hw_le : |w t| ≤ M_w + 1 := by have h1 : |w t| ≤ M_w := ht_M ht'; linarith
          exact mul_le_mul hw_le (hv_approx t ht') (abs_nonneg _) (by linarith)
      _ = δ := by
          simp only [intervalIntegral.integral_const, smul_eq_mul, ε]; field_simp [hden_pos.ne']
  intro t ht'; by_contra hS_ne
  have hpos := intervalIntegral.integral_pos ht (f := fun s ↦ w s ^ 2) (hw_cont.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨t, ht', sq_pos_of_ne_zero (mul_ne_zero hS_ne (inv_ne_zero (hp t ht')))⟩
  linarith

/-- **Variational characterization of $S(u) = 0$ ($C^3$ variations)** under
`HasZeroSchwarzianBoundaryDiff t₀ t₁ u v`. -/
theorem schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, Dynamics.schwarzian u t = 0) ↔
      IsCriticalPoint (schwarzianFunctional t₀ t₁)
        (fun v ↦ (∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 v t) ∧
          HasZeroSchwarzianBoundaryDiff t₀ t₁ u v) u := by
  refine ⟨fun hS ↦ isCriticalPoint_iff.mpr fun v ⟨hv_cd, hv_bdry⟩ ↦ ?_,
    fun hcrit ↦ schwarzian_eq_zero_of_smooth_critical ht hu hp
      (isCriticalPoint_iff.mpr fun v ⟨hv_sm, hv_bdry⟩ ↦ isCriticalPoint_iff.mp hcrit v
        ⟨fun _ _ ↦ (hv_sm.contDiffAt).of_le (by simp), hv_bdry⟩)⟩
  rw [firstVariation_schwarzianFunctional_of_hasZeroSchwarzianBoundaryDiff ht.le hu hp
    hv_cd hv_bdry]
  trans (∫ _ in t₀..t₁, (0 : ℝ))
  · exact intervalIntegral.integral_congr fun t ht' ↦ by simp [hS t (uIcc_of_le ht.le ▸ ht')]
  · simp

/-- **Variational characterization of $S(u) = 0$ ($C^\infty$ variations)** under
`HasZeroSchwarzianBoundaryDiff t₀ t₁ u v`. -/
theorem schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional_smooth {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, Dynamics.schwarzian u t = 0) ↔
      IsCriticalPoint (schwarzianFunctional t₀ t₁)
        (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ HasZeroSchwarzianBoundaryDiff t₀ t₁ u v) u :=
  ⟨fun hS ↦ isCriticalPoint_iff.mpr fun v ⟨hv_sm, hv_bdry⟩ ↦ isCriticalPoint_iff.mp
      ((schwarzian_eq_zero_iff_isCriticalPoint_schwarzianFunctional ht hu hp).mp hS) v
      ⟨fun _ _ ↦ (hv_sm.contDiffAt).of_le (by simp), hv_bdry⟩,
    schwarzian_eq_zero_of_smooth_critical ht hu hp⟩

end ExtendedVariationsAndSchwarzianCharacterization

section SourceDiscrepancyCounterexamples

/-- **Counterexample to omitting $(u')^{-1}$ in the endpoint condition**: on $[0, 1]$,
$u(t) = (t + 1)^{-1}$ ($S(u) = 0$) and $v(t) = t + t^2 / 3$ satisfy
$(D_u^2(v) + S(u) v)|_0^1 = 0$ while $\delta_v \mathcal{I}_S[u] = -14 \ne 0$. -/
theorem printedLine256_endpoint_counterexample :
    let u : ℝ → ℝ := fun t ↦ (t + 1)⁻¹
    let v : ℝ → ℝ := fun t ↦ t + t ^ 2 / 3
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) u t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Dynamics.schwarzian u t = 0) ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      (variationOpSq u v 1 + Dynamics.schwarzian u 1 * v 1) -
        (variationOpSq u v 0 + Dynamics.schwarzian u 0 * v 0) = 0 ∧
      firstVariation (schwarzianFunctional 0 1) u v = -14 := by
  let u : ℝ → ℝ := fun t ↦ (t + 1)⁻¹; let v : ℝ → ℝ := fun t ↦ t + t ^ 2 / 3
  have hu_eq_moeb : u = fun t : ℝ ↦ (0 * t + 1) / (1 * t + 1) := by ext t; simp [u]
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, t + 1 ≠ 0 := fun t ht ↦ by linarith [ht.1]
  have hu_sm : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) u t := fun t ht ↦
    hu_eq_moeb ▸ Dynamics.contDiffAt_moebius (by simpa using hden t ht)
  have hu_deriv : ∀ t : ℝ, t + 1 ≠ 0 → deriv u t = -((t + 1) ^ 2)⁻¹ := fun t ht ↦ by
    rw [hu_eq_moeb, Dynamics.deriv_moebius (by simpa using ht)]; field_simp [ht]; ring
  have hu_ne : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0 := fun t ht ↦ by
    rw [hu_deriv t (hden t ht)]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (hden t ht)))
  have hu_S : ∀ t ∈ Icc (0 : ℝ) 1, Dynamics.schwarzian u t = 0 := fun t ht ↦
    hu_eq_moeb ▸ Dynamics.schwarzian_moebius (by simpa using hden t ht)
  have hu_d2 : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDeriv 2 u t = 2 / (t + 1) ^ 3 := fun t ht ↦ by
    have hev : deriv u =ᶠ[𝓝 t] fun τ ↦ -((τ + 1) ^ 2)⁻¹ := by
      filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually_ne
        (hden t ht)] with τ hτ
      exact hu_deriv τ hτ
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    exact ((((((hasDerivAt_id' t).add_const (1 : ℝ)).fun_pow 2).fun_inv
      (pow_ne_zero 2 (hden t ht))).fun_neg).congr_deriv (by field_simp [hden t ht]; ring)).deriv
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := by dsimp only [v]; fun_prop
  have hv_deriv : deriv v = fun t ↦ 1 + 2 * t / 3 := funext fun t ↦
    (((hasDerivAt_id' t).fun_add (((hasDerivAt_id' t).fun_pow 2).div_const 3)).congr_deriv
      (by norm_num)).deriv
  have hv_d2 : ∀ t : ℝ, iteratedDeriv 2 v t = 2 / 3 := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv_deriv]
    exact (((hasDerivAt_const t (1 : ℝ)).fun_add
      (((hasDerivAt_id' t).const_mul (2 : ℝ)).div_const 3)).congr_deriv (by norm_num)).deriv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB0 : schwarzianBoundaryTerm u v 0 = -14 / 3 := by
    rw [schwarzianBoundaryTerm_eq_expanded ((hu_sm 0 h0).of_le (by simp)) (hu_ne 0 h0)
      (hv_sm.contDiffAt.of_le (by simp)), hu_deriv 0 (by norm_num), hu_d2 0 h0, hv_deriv, hv_d2 0]
    dsimp only [v]; norm_num
  have hB1 : schwarzianBoundaryTerm u v 1 = -56 / 3 := by
    rw [schwarzianBoundaryTerm_eq_expanded ((hu_sm 1 h1).of_le (by simp)) (hu_ne 1 h1)
      (hv_sm.contDiffAt.of_le (by simp)), hu_deriv 1 (by norm_num), hu_d2 1 h1, hv_deriv, hv_d2 1]
    dsimp only [v]; norm_num
  have h_printed_0 : variationOpSq u v 0 + Dynamics.schwarzian u 0 * v 0 = 14 / 3 := by
    have hdef := schwarzianBoundaryTerm_def u v 0; rw [hB0, hu_deriv 0 (by norm_num)] at hdef
    linarith
  have h_printed_1 : variationOpSq u v 1 + Dynamics.schwarzian u 1 * v 1 = 14 / 3 := by
    have hdef := schwarzianBoundaryTerm_def u v 1; rw [hB1, hu_deriv 1 (by norm_num)] at hdef
    linarith
  have hint_z : (∫ t in (0 : ℝ)..1, Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) =
      0 := by
    trans (∫ _ in (0 : ℝ)..1, (0 : ℝ))
    · exact intervalIntegral.integral_congr fun t ht ↦ by
        simp [hu_S t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)]
    · simp
  have h_fv : firstVariation (schwarzianFunctional 0 1) u v = -14 := by
    rw [firstVariation_schwarzianFunctional_eq zero_le_one
      (fun t ht ↦ (hu_sm t ht).of_le (by simp)) hu_ne
      (fun _ _ ↦ hv_sm.contDiffAt.of_le (by simp)), hB1, hB0, hint_z]; norm_num
  exact ⟨hu_sm, hu_ne, hu_S, hv_sm, by linarith, h_fv⟩

/-- **Counterexample to omitting $(u')^{-1}$ in the first-variation integrand**: on $[0, 1]$,
$u(t) = e^{2t}$ and $v(t) = t^3 (1 - t)^3$ satisfy $B|_0^1 = 0$ and $\delta_v \mathcal{I}_S[u] = 0$,
whereas $\int_0^1 S(u) D_u(v) \, dt + B(u, v)|_0^1 = 1 / 35$. -/
theorem printedLine263_integrand_counterexample :
    let u : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let v : ℝ → ℝ := fun t ↦ t ^ 3 * (1 - t) ^ 3
    ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ t : ℝ, deriv u t ≠ 0) ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      HasZeroSchwarzianBoundaryDiff 0 1 u v ∧ firstVariation (schwarzianFunctional 0 1) u v = 0 ∧
      (∫ t in (0 : ℝ)..1, Dynamics.schwarzian u t * variationOp u v t) +
        (schwarzianBoundaryTerm u v 1 - schwarzianBoundaryTerm u v 0) = 1 / 35 := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (2 * t); let v : ℝ → ℝ := fun t ↦ t ^ 3 * (1 - t) ^ 3
  have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u := by dsimp only [u]; fun_prop
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := by dsimp only [v]; fun_prop
  have hd_exp : ∀ (c t : ℝ),
      HasDerivAt (fun τ ↦ c * Real.exp (2 * τ)) (2 * c * Real.exp (2 * t)) t := fun c t ↦
    (((Real.hasDerivAt_exp (2 * t)).scomp t ((hasDerivAt_id' t).const_mul (2 : ℝ))).const_mul
      c).congr_deriv (by simp [smul_eq_mul]; ring)
  have hu_deriv : deriv u = fun t ↦ 2 * Real.exp (2 * t) :=
    funext fun t ↦ by simpa [u] using (hd_exp 1 t).deriv
  have hu_ne : ∀ t : ℝ, deriv u t ≠ 0 := fun t ↦ by rw [hu_deriv]; positivity
  have hu_d2_fn : iteratedDeriv 2 u = fun t ↦ 4 * Real.exp (2 * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hu_deriv, (hd_exp 2 t).deriv]; ring
  have hu_d3_fn : iteratedDeriv 3 u = fun t ↦ 8 * Real.exp (2 * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ, hu_d2_fn, (hd_exp 4 t).deriv]; ring
  have hu_S_fn : Dynamics.schwarzian u = fun _ ↦ -2 := funext fun t ↦ by
    rw [Dynamics.schwarzian_def, hu_deriv, hu_d2_fn, hu_d3_fn]
    field_simp [Real.exp_ne_zero (2 * t)]; ring
  have hv_poly : v = fun t : ℝ ↦ t ^ 3 - 3 * t ^ 4 + 3 * t ^ 5 - t ^ 6 := by
    ext t; dsimp only [v]; ring
  have hv_d1 : ∀ t : ℝ, HasDerivAt v (3 * t ^ 2 - 12 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5) t := by
    intro t; rw [hv_poly]
    exact (((((hasDerivAt_pow 3 t).fun_sub ((hasDerivAt_pow 4 t).const_mul 3)).fun_add
      ((hasDerivAt_pow 5 t).const_mul 3)).fun_sub (hasDerivAt_pow 6 t))).congr_deriv (by ring)
  have hv_deriv : deriv v = fun t ↦ 3 * t ^ 2 - 12 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 :=
    funext fun t ↦ (hv_d1 t).deriv
  have hv_d2 : ∀ t : ℝ, iteratedDeriv 2 v t = 6 * t - 36 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 := by
    intro t; rw [iteratedDeriv_succ, iteratedDeriv_one, hv_deriv]
    exact ((((((hasDerivAt_pow 2 t).const_mul 3).fun_sub
      ((hasDerivAt_pow 3 t).const_mul 12)).fun_add
      ((hasDerivAt_pow 4 t).const_mul 15)).fun_sub
      ((hasDerivAt_pow 5 t).const_mul 6)).congr_deriv (by ring)).deriv
  have hfix2 : IsSecondOrderFixedOn 0 1 v := by
    rw [isSecondOrderFixedOn_iff, hv_deriv, hv_d2 0, hv_d2 1]; dsimp only [v]; norm_num
  obtain ⟨hB0, hB1⟩ := schwarzianBoundaryTerm_eq_zero_of_isSecondOrderFixedOn
    (hu_sm.contDiffAt.of_le (by simp)) (hu_sm.contDiffAt.of_le (by simp)) (hu_ne 0) (hu_ne 1)
    (hv_sm.contDiffAt.of_le (by simp)) (hv_sm.contDiffAt.of_le (by simp)) hfix2
  have hbdry : HasZeroSchwarzianBoundaryDiff 0 1 u v := by
    rw [hasZeroSchwarzianBoundaryDiff_iff, hB1, hB0, sub_self]
  have hel4 : ∀ t ∈ Icc (0 : ℝ) 1, SatisfiesEulerLagrange4At u t := fun t _ ↦
    (deriv_schwarzian_eq_zero_iff (hu_sm.contDiffAt.of_le (by simp)) (hu_ne t)).mp
      (by rw [hu_S_fn, deriv_const])
  have hfv : firstVariation (schwarzianFunctional 0 1) u v = 0 :=
    isCriticalPoint_iff.mp
      ((eulerLagrange4_iff_isCriticalPoint_schwarzianFunctional_secondOrderFixed_smooth
        zero_lt_one (fun _ _ ↦ hu_sm.contDiffAt.of_le (by simp)) (fun t _ ↦ hu_ne t)).mp hel4)
      v ⟨hv_sm, hfix2⟩
  have hprinted : (∫ t in (0 : ℝ)..1, Dynamics.schwarzian u t * variationOp u v t) +
      (schwarzianBoundaryTerm u v 1 - schwarzianBoundaryTerm u v 0) = 1 / 35 := by
    rw [hB1, hB0, sub_self, add_zero]
    let F : ℝ → ℝ := fun t ↦ -2 * v t + 4 * (t ^ 4 / 4 - 3 * t ^ 5 / 5 + t ^ 6 / 2 - t ^ 7 / 7)
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (Dynamics.schwarzian u t * variationOp u v t) t := fun t _ ↦ by
      have hd_poly : HasDerivAt (fun τ : ℝ ↦ τ ^ 4 / 4 - 3 * τ ^ 5 / 5 + τ ^ 6 / 2 - τ ^ 7 / 7)
          (v t) t :=
        ((((((hasDerivAt_pow 4 t).div_const 4).fun_sub
          (((hasDerivAt_pow 5 t).const_mul 3).div_const 5)).fun_add
          ((hasDerivAt_pow 6 t).div_const 2)).fun_sub
          ((hasDerivAt_pow 7 t).div_const 7))).congr_deriv (by dsimp only [v]; ring)
      refine (((hv_d1 t).const_mul (-2)).fun_add (hd_poly.const_mul 4)).congr_deriv ?_
      rw [hu_S_fn, variationOp_def, hu_deriv, hu_d2_fn, hv_deriv]
      field_simp [Real.exp_ne_zero (2 * t)]; ring
    have hfn_eq2 : (fun t ↦ Dynamics.schwarzian u t * variationOp u v t) =
        fun t ↦ -2 * (deriv v t - 2 * v t) := funext fun t ↦ by
      rw [hu_S_fn, variationOp_def, hu_deriv, hu_d2_fn]
      field_simp [Real.exp_ne_zero (2 * t)]; ring
    have hcont : Continuous (fun t ↦ Dynamics.schwarzian u t * variationOp u v t) := by
      rw [hfn_eq2, hv_deriv]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)]
    dsimp only [F, v]; norm_num
  exact ⟨hu_sm, hu_ne, hv_sm, hbdry, hfv, hprinted⟩

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2112_08712
