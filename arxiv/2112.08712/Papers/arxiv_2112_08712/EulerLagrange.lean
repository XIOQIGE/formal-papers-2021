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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_08712.Wunschmann

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Variational Formulation and First Integrals of the Fourth-Order Schwarzian Euler–Lagrange Equation

This module formalizes §§2.1–2.2 and the variation operator $D_u(v)$ of §2.4 of Wojciech Kryński,
*The Schwarzian derivative and Euler–Lagrange equations* (`arXiv:2112.08712v1`) under standard
Lean axioms.

## Main declarations

- `secondOrderLagrangian`, `lagrangianFunctional`, `firstVariation`, `familyVariation`,
  `IsCriticalPoint`, `IsFirstOrderFixedOn`, `variationOp`, `deriv_div_deriv_eq_inv_mul_variationOp`:
  variational framework, affine invariance, and $D_u(v)$.
- `boundaryB0`, `boundaryB1`, `boundaryB2`, `SatisfiesEulerLagrange4At`,
  `satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS`: boundary forms and fourth-order ODE.
- `hasDerivAt_lagrangianFunctional_add_smul`, `firstVariation_lagrangianFunctional_eq_integral`,
  `familyVariation_lagrangianFunctional_eq_firstVariation`,
  `firstVariation_lagrangianFunctional_eq_var3a`, `firstVariation_lagrangianFunctional_eq_var3`,
  `firstVariation_lagrangianFunctional_eq_schwarzian_variationOp`,
  `firstVariation_lagrangianFunctional_eq_var4`,
  `eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional`: variations, IBP, and EL4.
- `mercatorIntegral`, `deriv_schwarzian`, `deriv_mercatorIntegral`,
  `deriv_schwarzian_eq_zero_iff`, `deriv_mercatorIntegral_eq_zero_iff`,
  `schwarzian_is_first_integral`, `mercatorIntegral_is_first_integral`,
  `schwarzian_is_first_integral_Icc`, `mercatorIntegral_is_first_integral_Icc`,
  `firstIntegrals_exp_tan_witness`: first integrals $S(u), C(u)$ and witnesses.

## Source correspondence

- §2.1 (`lines 82–90`): `firstVariation`, `familyVariation`, `IsCriticalPoint`,
  `IsFirstOrderFixedOn`.
- §2.2, `\eqref{eq_L}` (`lines 92–101`): `secondOrderLagrangian`, `lagrangianFunctional`,
  `secondOrderLagrangian_const_mul_add`, `lagrangianFunctional_const_mul_add`.
- §2.4 (`line 250`), §2.2 (`lines 116, 121`): `variationOp`,
  `deriv_div_deriv_eq_inv_mul_variationOp`, `boundaryB0`, `boundaryB1`, `boundaryB2`.
- §2.2, `\eqref{eq_EL4}`, `\eqref{eq_var3a}`–`\eqref{eq_var4}`, Theorem 2.1 (`lines 103–125`):
  `SatisfiesEulerLagrange4At`, `satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS`,
  `hasDerivAt_lagrangianFunctional_add_smul`, `firstVariation_lagrangianFunctional_eq_integral`,
  `familyVariation_lagrangianFunctional_eq_firstVariation`,
  `firstVariation_lagrangianFunctional_eq_var3a`, `firstVariation_lagrangianFunctional_eq_var3`,
  `firstVariation_lagrangianFunctional_eq_schwarzian_variationOp`,
  `firstVariation_lagrangianFunctional_eq_var4`,
  `eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional`,
  `eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional_smooth`,
  `satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_zero`,
  `satisfiesEulerLagrange4At_of_contDiffAt_three_schwarzian_eventuallyEq_zero`,
  `satisfiesEulerLagrange4_of_schwarzian_eq_zero_on_Icc`.
- §2.2, Proposition 2.2 (`lines 129–135`): `mercatorIntegral`,
  `deriv_schwarzian`, `deriv_mercatorIntegral`, `deriv_schwarzian_eq_zero_iff`,
  `deriv_mercatorIntegral_eq_zero_iff`, `schwarzian_is_first_integral`,
  `mercatorIntegral_is_first_integral`, `schwarzian_is_first_integral_Icc`,
  `mercatorIntegral_is_first_integral_Icc`, `firstIntegrals_exp_tan_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2112_08712

section VariationalFramework

/-- The second-order Lagrangian $L(u, u', u'') = (u'' / u')^2$. -/
noncomputable def secondOrderLagrangian (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (iteratedDeriv 2 u t / deriv u t) ^ 2

/-- Defining formula for `secondOrderLagrangian`. -/
theorem secondOrderLagrangian_def (u : ℝ → ℝ) (t : ℝ) :
    secondOrderLagrangian u t = (iteratedDeriv 2 u t / deriv u t) ^ 2 := by rfl

/-- Pointwise invariance of `secondOrderLagrangian` under $u \mapsto a u + b$ ($a \ne 0$). -/
theorem secondOrderLagrangian_const_mul_add {a : ℝ} (ha : a ≠ 0) (b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    secondOrderLagrangian (fun τ ↦ a * u τ + b) t = secondOrderLagrangian u t := by
  have hd1 : deriv (fun τ ↦ a * u τ + b) = fun τ ↦ a * deriv u τ := by
    ext τ; rw [deriv_add_const, deriv_const_mul_field]
  have hd2 : iteratedDeriv 2 (fun τ ↦ a * u τ + b) t = a * iteratedDeriv 2 u t := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, deriv_const_mul_field]
  rw [secondOrderLagrangian_def, secondOrderLagrangian_def, hd2, hd1, mul_div_mul_left _ _ ha]

/-- The integral functional $\mathcal{I}_L[u] = \int_{t_0}^{t_1} (u'' / u')^2 \, dt$. -/
noncomputable def lagrangianFunctional (t₀ t₁ : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in t₀..t₁, secondOrderLagrangian u t

/-- Defining formula for `lagrangianFunctional`. -/
theorem lagrangianFunctional_def (t₀ t₁ : ℝ) (u : ℝ → ℝ) :
    lagrangianFunctional t₀ t₁ u = ∫ t in t₀..t₁, secondOrderLagrangian u t := by rfl

/-- Affine postcomposition invariance of `lagrangianFunctional` under $u \mapsto a u + b$
($a \ne 0$). -/
theorem lagrangianFunctional_const_mul_add (t₀ t₁ : ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) (u : ℝ → ℝ) :
    lagrangianFunctional t₀ t₁ (fun τ ↦ a * u τ + b) = lagrangianFunctional t₀ t₁ u := by
  simp only [lagrangianFunctional_def, secondOrderLagrangian_const_mul_add ha b u]

/-- The first variation $\delta_v \mathcal{I}[u] = \frac{d}{ds}\big|_{s=0} \mathcal{I}[u + s v]$. -/
noncomputable def firstVariation (I : (ℝ → ℝ) → ℝ) (u v : ℝ → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ I (fun t ↦ u t + s * v t)) 0

/-- Defining formula for `firstVariation`. -/
theorem firstVariation_def (I : (ℝ → ℝ) → ℝ) (u v : ℝ → ℝ) :
    firstVariation I u v = deriv (fun s : ℝ ↦ I (fun t ↦ u t + s * v t)) 0 := by rfl

/-- The variation $\frac{d}{ds}\big|_{s=0} \mathcal{I}[\varphi(\cdot, s)]$ along $\varphi$. -/
noncomputable def familyVariation (I : (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ I (fun t ↦ φ t s)) 0

/-- Defining formula for `familyVariation`. -/
theorem familyVariation_def (I : (ℝ → ℝ) → ℝ) (φ : ℝ → ℝ → ℝ) :
    familyVariation I φ = deriv (fun s : ℝ ↦ I (fun t ↦ φ t s)) 0 := by rfl

/-- Predicate asserting that $u$ is a critical point of $\mathcal{I}$ with respect to `Adm`. -/
def IsCriticalPoint (I : (ℝ → ℝ) → ℝ) (Adm : (ℝ → ℝ) → Prop) (u : ℝ → ℝ) : Prop :=
  ∀ v, Adm v → firstVariation I u v = 0

/-- Defining proposition for `IsCriticalPoint`. -/
theorem isCriticalPoint_def (I : (ℝ → ℝ) → ℝ) (Adm : (ℝ → ℝ) → Prop) (u : ℝ → ℝ) :
    IsCriticalPoint I Adm u = (∀ v, Adm v → firstVariation I u v = 0) := by rfl

@[simp, grind =]
theorem isCriticalPoint_iff {I : (ℝ → ℝ) → ℝ} {Adm : (ℝ → ℝ) → Prop} {u : ℝ → ℝ} :
    IsCriticalPoint I Adm u ↔ ∀ v, Adm v → firstVariation I u v = 0 := by exact Iff.rfl

/-- First-order endpoint-fixing condition $v(t_0) = v(t_1) = v'(t_0) = v'(t_1) = 0$. -/
def IsFirstOrderFixedOn (t₀ t₁ : ℝ) (v : ℝ → ℝ) : Prop :=
  v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0

/-- Defining proposition for `IsFirstOrderFixedOn`. -/
theorem isFirstOrderFixedOn_def (t₀ t₁ : ℝ) (v : ℝ → ℝ) :
    IsFirstOrderFixedOn t₀ t₁ v = (v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0) := by rfl

@[simp, grind =]
theorem isFirstOrderFixedOn_iff {t₀ t₁ : ℝ} {v : ℝ → ℝ} :
    IsFirstOrderFixedOn t₀ t₁ v ↔ v t₀ = 0 ∧ v t₁ = 0 ∧ deriv v t₀ = 0 ∧ deriv v t₁ = 0 :=
  by exact Iff.rfl

/-- The first-order variation differential operator $D_u(v) = v' - u'' (u')^{-1} v$ along $u$. -/
noncomputable def variationOp (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv v t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * v t

/-- Defining formula for `variationOp`. -/
theorem variationOp_def (u v : ℝ → ℝ) (t : ℝ) :
    variationOp u v t = deriv v t - iteratedDeriv 2 u t * (deriv u t)⁻¹ * v t := by rfl

/-- Quotient-derivative identity $\frac{d}{dt}(v / u') = (u')^{-1} D_u(v)$ at any $C^2$
noncritical point $u'(t) \ne 0$ when $v$ is differentiable at $t$. -/
theorem deriv_div_deriv_eq_inv_mul_variationOp {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hv : DifferentiableAt ℝ v t) (hp : deriv u t ≠ 0) :
    deriv (fun τ ↦ v τ / deriv u τ) t = (deriv u t)⁻¹ * variationOp u v t := by
  have hu' : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  rw [(hv.hasDerivAt.fun_div hu' hp).deriv, variationOp_def]; field_simp [hp]

end VariationalFramework

section BoundaryFormsAndEL4

/-- Boundary form $B_0(u, v) = 2 u'' v' / (u')^2$ arising in the first integration by parts. -/
noncomputable def boundaryB0 (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2

/-- Defining formula for `boundaryB0`. -/
theorem boundaryB0_def (u v : ℝ → ℝ) (t : ℝ) :
    boundaryB0 u v t = 2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 := by rfl

/-- Boundary form $B_1(u, v) = 2 u'' v' / (u')^2 - (u'')^2 v / (u')^3$. -/
noncomputable def boundaryB1 (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 -
    iteratedDeriv 2 u t ^ 2 * v t / deriv u t ^ 3

/-- Defining formula for `boundaryB1`. -/
theorem boundaryB1_def (u v : ℝ → ℝ) (t : ℝ) :
    boundaryB1 u v t = 2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 -
      iteratedDeriv 2 u t ^ 2 * v t / deriv u t ^ 3 := by rfl

/-- Boundary form $B_2(u, v) = 2 u'' v' / (u')^2 - 2 u''' v / (u')^2 + 2 (u'')^2 v / (u')^3$. -/
noncomputable def boundaryB2 (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 -
    2 * iteratedDeriv 3 u t * v t / deriv u t ^ 2 +
    2 * iteratedDeriv 2 u t ^ 2 * v t / deriv u t ^ 3

/-- Defining formula for `boundaryB2`. -/
theorem boundaryB2_def (u v : ℝ → ℝ) (t : ℝ) :
    boundaryB2 u v t = 2 * iteratedDeriv 2 u t * deriv v t / deriv u t ^ 2 -
      2 * iteratedDeriv 3 u t * v t / deriv u t ^ 2 +
      2 * iteratedDeriv 2 u t ^ 2 * v t / deriv u t ^ 3 := by rfl

/-- Vanishing of `boundaryB0` at both endpoints under `IsFirstOrderFixedOn`. -/
theorem boundaryB0_eq_zero_of_isFirstOrderFixedOn (u : ℝ → ℝ) {t₀ t₁ : ℝ} {v : ℝ → ℝ}
    (hv : IsFirstOrderFixedOn t₀ t₁ v) : boundaryB0 u v t₀ = 0 ∧ boundaryB0 u v t₁ = 0 := by
  rw [isFirstOrderFixedOn_iff] at hv; simp [boundaryB0_def, hv.2.2.1, hv.2.2.2]

/-- Vanishing of `boundaryB1` at both endpoints under `IsFirstOrderFixedOn`. -/
theorem boundaryB1_eq_zero_of_isFirstOrderFixedOn (u : ℝ → ℝ) {t₀ t₁ : ℝ} {v : ℝ → ℝ}
    (hv : IsFirstOrderFixedOn t₀ t₁ v) : boundaryB1 u v t₀ = 0 ∧ boundaryB1 u v t₁ = 0 := by
  rw [isFirstOrderFixedOn_iff] at hv; simp [boundaryB1_def, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-- Vanishing of `boundaryB2` at both endpoints under `IsFirstOrderFixedOn`. -/
theorem boundaryB2_eq_zero_of_isFirstOrderFixedOn (u : ℝ → ℝ) {t₀ t₁ : ℝ} {v : ℝ → ℝ}
    (hv : IsFirstOrderFixedOn t₀ t₁ v) : boundaryB2 u v t₀ = 0 ∧ boundaryB2 u v t₁ = 0 := by
  rw [isFirstOrderFixedOn_iff] at hv; simp [boundaryB2_def, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-- Predicate asserting that $u$ satisfies the fourth-order Euler–Lagrange equation at $t$. -/
def SatisfiesEulerLagrange4At (u : ℝ → ℝ) (t : ℝ) : Prop :=
  iteratedDeriv 4 u t / deriv u t =
    -3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 +
      4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2

/-- Defining proposition for `SatisfiesEulerLagrange4At`. -/
theorem satisfiesEulerLagrange4At_def (u : ℝ → ℝ) (t : ℝ) :
    SatisfiesEulerLagrange4At u t = (iteratedDeriv 4 u t / deriv u t =
      -3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 +
        4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) := by rfl

@[simp, grind =]
theorem satisfiesEulerLagrange4At_iff {u : ℝ → ℝ} {t : ℝ} :
    SatisfiesEulerLagrange4At u t ↔ iteratedDeriv 4 u t / deriv u t =
      -3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 +
        4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2 := by exact Iff.rfl

/-- At $u'(t) \ne 0$, `SatisfiesEulerLagrange4At u t` is equivalent to $u''''(t) = F(j^3 u(t))$. -/
theorem satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS {u : ℝ → ℝ} {t : ℝ} (hp : deriv u t ≠ 0) :
    SatisfiesEulerLagrange4At u t ↔ iteratedDeriv 4 u t = eulerLagrangeJetRHS (jet3Prolong u t) :=
  (iteratedDeriv_four_eq_eulerLagrangeJetRHS_iff hp).symm

end BoundaryFormsAndEL4

section FirstVariationAndIBP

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

private lemma secondOrderLagrangian_add_smul {u v : ℝ → ℝ} {t s : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    secondOrderLagrangian (fun τ ↦ u τ + s * v τ) t =
      ((iteratedDeriv 2 u t + s * iteratedDeriv 2 v t) / (deriv u t + s * deriv v t)) ^ 2 := by
  have hd1 : deriv (fun τ ↦ u τ + s * v τ) t = deriv u t + s * deriv v t := by
    simpa using ((hu.differentiableAt (by norm_num)).hasDerivAt.fun_add
      ((hv.differentiableAt (by norm_num)).hasDerivAt.const_mul s)).deriv
  rw [secondOrderLagrangian_def, hd1, iteratedDeriv_fun_add hu (contDiffAt_const.mul hv),
    iteratedDeriv_const_mul s hv]

private lemma abs_max_bound_prod {t₀ t₁ δ : ℝ} (ht : t₀ ≤ t₁) (hδ : 0 ≤ δ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ)) :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ, |f z| ≤ M :=
  let ⟨z₀, _, hz₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((Set.nonempty_Icc.mpr ht).prod (Set.nonempty_Icc.mpr (by linarith)))
    (continuous_abs.comp_continuousOn hf)
  ⟨|f z₀|, abs_nonneg _, fun _ hz ↦ hz₀ hz⟩

private lemma hasDerivAt_integral_div_sq {t₀ t₁ δ m : ℝ} (ht : t₀ ≤ t₁) (hδ : 0 < δ) (hm : 0 < m)
    {A B A' B' : ℝ × ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ))
    (hB_cont : ContinuousOn B (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ))
    (hA'_cont : ContinuousOn A' (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ))
    (hB'_cont : ContinuousOn B' (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ))
    (hB_lb : ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ, m ≤ |B z|)
    (hA_diff : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun y ↦ A (t, y)) (A' (t, x)) x)
    (hB_diff : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun y ↦ B (t, y)) (B' (t, x)) x) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in t₀..t₁, (A (t, x) / B (t, x)) ^ 2)
      (∫ t in t₀..t₁, (2 * A (t, 0) * A' (t, 0) / B (t, 0) ^ 2 -
        2 * A (t, 0) ^ 2 * B' (t, 0) / B (t, 0) ^ 3)) 0 := by
  obtain ⟨MA, _, hMA⟩ := abs_max_bound_prod ht hδ.le hA_cont
  obtain ⟨MA', _, hMA'⟩ := abs_max_bound_prod ht hδ.le hA'_cont
  obtain ⟨MB', _, hMB'⟩ := abs_max_bound_prod ht hδ.le hB'_cont
  let G : ℝ → ℝ → ℝ := fun x t ↦ (A (t, x) / B (t, x)) ^ 2
  let G' : ℝ → ℝ → ℝ := fun x t ↦
    2 * A (t, x) * A' (t, x) / B (t, x) ^ 2 - 2 * A (t, x) ^ 2 * B' (t, x) / B (t, x) ^ 3
  have hB_ne : ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ, B z ≠ 0 :=
    fun z hz ↦ abs_pos.mp (lt_of_lt_of_le hm (hB_lb z hz))
  have h_slice : ∀ {f : ℝ × ℝ → ℝ} {x : ℝ}, x ∈ Set.Icc (-δ) δ →
      ContinuousOn f (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ) →
      ContinuousOn (fun t ↦ f (t, x)) (Set.Icc t₀ t₁) :=
    fun hx hf ↦ hf.comp (continuousOn_id.prodMk continuousOn_const) fun t ht' ↦ ⟨ht', hx⟩
  have hG_cont : ∀ x ∈ Set.Ioo (-δ) δ, ContinuousOn (G x) (Set.Icc t₀ t₁) := fun x hx ↦
    ((h_slice ⟨hx.1.le, hx.2.le⟩ hA_cont).div (h_slice ⟨hx.1.le, hx.2.le⟩ hB_cont)
      fun t ht' ↦ hB_ne _ ⟨ht', hx.1.le, hx.2.le⟩).pow 2
  have h0 : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hG'_cont : ContinuousOn (G' 0) (Set.Icc t₀ t₁) :=
    (((continuousOn_const.mul (h_slice h0 hA_cont)).mul (h_slice h0 hA'_cont)).div
      ((h_slice h0 hB_cont).pow 2) fun t ht' ↦ pow_ne_zero 2 (hB_ne _ ⟨ht', h0⟩)).sub
      (((continuousOn_const.mul ((h_slice h0 hA_cont).pow 2)).mul (h_slice h0 hB'_cont)).div
      ((h_slice h0 hB_cont).pow 3) fun t ht' ↦ pow_ne_zero 3 (hB_ne _ ⟨ht', h0⟩))
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ →
      ∀ x ∈ Set.Ioo (-δ) δ, ‖G' x t‖ ≤ 2 * MA * MA' / m ^ 2 + 2 * MA ^ 2 * MB' / m ^ 3 :=
    ae_of_all _ fun t ht' x hx ↦ by
      have hz : (t, x) ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ :=
        ⟨(uIcc_of_le ht) ▸ uIoc_subset_uIcc ht', hx.1.le, hx.2.le⟩
      have hB : m ≤ |B (t, x)| := hB_lb _ hz
      have ht1 : |2 * A (t, x) * A' (t, x) / B (t, x) ^ 2| ≤ 2 * MA * MA' / m ^ 2 := by
        rw [abs_div, abs_pow, abs_mul, abs_mul, abs_of_pos two_pos]
        gcongr <;> [exact hMA _ hz; exact hMA' _ hz]
      have ht2 : |2 * A (t, x) ^ 2 * B' (t, x) / B (t, x) ^ 3| ≤ 2 * MA ^ 2 * MB' / m ^ 3 := by
        rw [abs_div, abs_pow, abs_mul, abs_mul, abs_pow, abs_of_pos two_pos]
        gcongr <;> [exact hMA _ hz; exact hMB' _ hz]
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ht1 ht2))
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι t₀ t₁ →
      ∀ x ∈ Set.Ioo (-δ) δ, HasDerivAt (fun y ↦ G y t) (G' x t) x :=
    ae_of_all _ fun t ht' x hx ↦ by
      have ht_Icc : t ∈ Set.Icc t₀ t₁ := (uIcc_of_le ht) ▸ uIoc_subset_uIcc ht'
      have hBne : B (t, x) ≠ 0 := hB_ne _ ⟨ht_Icc, hx.1.le, hx.2.le⟩
      convert ((hA_diff t ht_Icc x hx).fun_div (hB_diff t ht_Icc x hx) hBne).fun_pow 2 using 1
      simp only [G', Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hBne]
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) hδ) (Filter.Eventually.mono (Ioo_mem_nhds (by linarith) hδ)
      fun x hx ↦ ((hG_cont x hx).mono (uIcc_of_le ht ▸ uIoc_subset_uIcc)).aestronglyMeasurable
        measurableSet_uIoc) ((hG_cont 0 ⟨by linarith, hδ⟩).intervalIntegrable_of_Icc ht)
    ((hG'_cont.mono (uIcc_of_le ht ▸ uIoc_subset_uIcc)).aestronglyMeasurable measurableSet_uIoc)
    h_bound intervalIntegrable_const h_diff).2

/-- **Differentiation under the integral sign for $\mathcal{I}_L$**: for $t_0 \le t_1$, $C^2$
regular $u$ with $u' \ne 0$ on $[t_0, t_1]$, and $C^2$ variation $v$, the map
$s \mapsto \mathcal{I}_L[u + s v]$ is differentiable at $0$ with derivative equal to the
integral of $2 u'' v'' / (u')^2 - 2 (u'')^2 v' / (u')^3$. -/
theorem hasDerivAt_lagrangianFunctional_add_smul {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    HasDerivAt (fun s : ℝ ↦ lagrangianFunctional t₀ t₁ (fun t ↦ u t + s * v t))
      (∫ t in t₀..t₁, (2 * iteratedDeriv 2 u t * iteratedDeriv 2 v t / deriv u t ^ 2 -
        2 * iteratedDeriv 2 u t ^ 2 * deriv v t / deriv u t ^ 3)) 0 := by
  have hc_u1 := continuousOn_deriv_of_contDiffAt hu (n := 2) (by norm_num)
  have hc_u2 := continuousOn_iteratedDeriv hu (n := 2) (k := 2) (by norm_num)
  have hc_v1 := continuousOn_deriv_of_contDiffAt hv (n := 2) (by norm_num)
  have hc_v2 := continuousOn_iteratedDeriv hv (n := 2) (k := 2) (by norm_num)
  obtain ⟨t_min, ht_min, h_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn hc_u1)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn hc_v1)
  set m : ℝ := |deriv u t_min|; have hm_pos : 0 < m := abs_pos.mpr (hp t_min ht_min)
  set Mv1 : ℝ := |deriv v t_max|; set δ : ℝ := m / (2 * (Mv1 + 1))
  have hδ_pos : 0 < δ := div_pos hm_pos (by positivity)
  let A : ℝ × ℝ → ℝ := fun z ↦ iteratedDeriv 2 u z.1 + z.2 * iteratedDeriv 2 v z.1
  let B : ℝ × ℝ → ℝ := fun z ↦ deriv u z.1 + z.2 * deriv v z.1
  have h_prod : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc t₀ t₁) →
      ContinuousOn (fun z : ℝ × ℝ ↦ f z.1) (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ) :=
    fun hf ↦ hf.comp continuousOn_fst fun z hz ↦ hz.1
  have hB_lb : ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ, m / 2 ≤ |B z| := fun z hz ↦ by
    have hmul : |z.2 * deriv v z.1| ≤ m / 2 := by
      rw [abs_mul]
      calc |z.2| * |deriv v z.1|
          ≤ δ * Mv1 := mul_le_mul (abs_le.mpr hz.2) (ht_max hz.1) (abs_nonneg _) hδ_pos.le
        _ = (m / 2) * (Mv1 / (Mv1 + 1)) := by simp only [δ]; field_simp
        _ ≤ (m / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith [abs_nonneg (deriv v t_max)])).mpr (by linarith))
          (by positivity)
        _ = m / 2 := mul_one _
    have htri := abs_sub_abs_le_abs_sub (deriv u z.1) (-(z.2 * deriv v z.1))
    simp only [abs_neg, sub_neg_eq_add] at htri; linarith [show m ≤ |deriv u z.1| from h_min hz.1]
  have hA_cont : ContinuousOn A (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ) :=
    (h_prod hc_u2).add (continuousOn_snd.mul (h_prod hc_v2))
  have hB_cont : ContinuousOn B (Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ) δ) :=
    (h_prod hc_u1).add (continuousOn_snd.mul (h_prod hc_v1))
  have h_res := hasDerivAt_integral_div_sq ht hδ_pos (half_pos hm_pos) hA_cont hB_cont
    (h_prod hc_v2) (h_prod hc_v1) hB_lb
    (fun t _ x _ ↦ ((hasDerivAt_const x (iteratedDeriv 2 u t)).fun_add
      ((hasDerivAt_id x).mul_const (iteratedDeriv 2 v t))).congr_deriv (by ring))
    (fun t _ x _ ↦ ((hasDerivAt_const x (deriv u t)).fun_add
      ((hasDerivAt_id x).mul_const (deriv v t))).congr_deriv (by ring))
  have h_fun_eq : (fun x : ℝ ↦ lagrangianFunctional t₀ t₁ (fun t ↦ u t + x * v t)) =
      fun x : ℝ ↦ ∫ t in t₀..t₁, (A (t, x) / B (t, x)) ^ 2 := by
    ext x; rw [lagrangianFunctional_def]
    exact intervalIntegral.integral_congr fun t ht' ↦
      secondOrderLagrangian_add_smul (hu t (uIcc_of_le ht ▸ ht')) (hv t (uIcc_of_le ht ▸ ht'))
  rw [h_fun_eq]; simpa only [A, B, zero_mul, add_zero] using h_res

/-- Explicit integral formula for the first variation $\delta_v \mathcal{I}_L[u]$ under $C^2$
regularity and $u' \ne 0$ on $[t_0, t_1]$. -/
theorem firstVariation_lagrangianFunctional_eq_integral {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    firstVariation (lagrangianFunctional t₀ t₁) u v =
      ∫ t in t₀..t₁, (2 * iteratedDeriv 2 u t * iteratedDeriv 2 v t / deriv u t ^ 2 -
        2 * iteratedDeriv 2 u t ^ 2 * deriv v t / deriv u t ^ 3) := by
  rw [firstVariation_def]; exact (hasDerivAt_lagrangianFunctional_add_smul ht hu hp hv).deriv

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

private lemma continuousOn_fderiv_apply {g : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {m : ℕ}
    (hg : ∀ z ∈ K, ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g z) (e : ℝ × ℝ) :
    ContinuousOn (fun w ↦ fderiv ℝ g w e) K := fun z hz ↦
  (contDiffAt_fderiv_apply (hg z hz) e).continuousAt.continuousWithinAt

private lemma hasDerivAt_fst_slice {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun τ ↦ g (τ, s)) (fderiv ℝ g (t, s) (1, 0)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))

private lemma hasDerivAt_snd_slice {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun σ ↦ g (t, σ)) (fderiv ℝ g (t, s) (0, 1)) s :=
  hg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- **Equivalence of two-parameter family variation and additive first variation**: for a $C^3$
family $\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ around $[t_0, t_1] \times \{0\}$
with $\varphi(\cdot, 0) = u$ and $\partial_s \varphi(\cdot, 0) = v$, the family variation equals
$\delta_v \mathcal{I}_L[u]$. -/
theorem familyVariation_lagrangianFunctional_eq_firstVariation {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {φ : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 φ (t, 0))
    (hu0 : ∀ t, φ (t, 0) = u t) (hv0 : ∀ t, deriv (fun s ↦ φ (t, s)) 0 = v t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    familyVariation (lagrangianFunctional t₀ t₁) (fun t s ↦ φ (t, s)) =
      firstVariation (lagrangianFunctional t₀ t₁) u v := by
  have hu_cd : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 u t := fun t ht' ↦ by
    have hcomp : ContDiffAt ℝ 3 (fun τ ↦ φ (τ, 0)) t :=
      (hφ t ht').comp t (contDiffAt_id.prodMk contDiffAt_const)
    exact ((funext hu0 : (fun τ ↦ φ (τ, 0)) = u) ▸ hcomp).of_le (by norm_num)
  have hv_cd : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t := fun t ht' ↦ by
    have hfd : ContDiffAt ℝ 2 (fun τ ↦ fderiv ℝ φ (τ, 0) (0, 1)) t :=
      (contDiffAt_fderiv_apply (m := 2) (hφ t ht') (0, 1)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hev : (fun τ ↦ fderiv ℝ φ (τ, 0) (0, 1)) =ᶠ[𝓝 t] v :=
      Filter.Eventually.mono ((continuousAt_id.prodMk continuousAt_const).eventually
        ((hφ t ht').eventually (by norm_num))) fun τ hτ_cd ↦ by
        dsimp only [id_eq] at hτ_cd
        rw [← hv0 τ, (hasDerivAt_snd_slice (hτ_cd.differentiableAt (by norm_num))).deriv]
    exact hfd.congr_of_eventuallyEq hev.symm
  let φ₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ z (1, 0)
  let φ₂ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ₁ z (1, 0)
  obtain ⟨t_min, ht_min, h_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr ht)
    (continuous_abs.comp_continuousOn
      (continuousOn_deriv_of_contDiffAt hu_cd (n := 2) (by norm_num)))
  set m : ℝ := |deriv u t_min|; have hm_pos : 0 < m := abs_pos.mpr (hp t_min ht_min)
  let W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 3 φ z ∧ m / 2 < |φ₁ z|}
  have hW_nhds : ∀ t ∈ Set.Icc t₀ t₁, W ∈ 𝓝 (t, (0 : ℝ)) := fun t ht' ↦ by
    have hφ₁_0 : φ₁ (t, 0) = deriv u t := by
      rw [← (funext hu0 : (fun τ ↦ φ (τ, 0)) = u),
        (hasDerivAt_fst_slice ((hφ t ht').differentiableAt (by norm_num))).deriv]
    exact ((hφ t ht').eventually (by norm_num)).and ((continuous_abs.continuousAt.comp
      (contDiffAt_fderiv_apply (m := 2) (hφ t ht') (1, 0)).continuousAt).eventually
      (lt_mem_nhds (show m / 2 < (abs ∘ fun w ↦ fderiv ℝ φ w (1, 0)) (t, 0) by
        change m / 2 < |φ₁ (t, 0)|; rw [hφ₁_0]; linarith [show m ≤ |deriv u t| from h_min ht'])))
  obtain ⟨U, V, hU_open, hV_open, hIcc_U, h0_V, hUV⟩ := generalized_tube_lemma
    (isCompact_Icc (a := t₀) (b := t₁)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_interior (s := W)) (fun ⟨z1, z2⟩ ⟨hz1, hz2⟩ ↦ by
      dsimp only at hz1 hz2; rw [mem_singleton_iff.mp hz2]
      exact mem_interior_iff_mem_nhds.mpr (hW_nhds z1 hz1))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hV_open 0 (h0_V rfl)
  have h_good : ∀ t ∈ U, ∀ s ∈ Set.Ioo (-δ) δ, ContDiffAt ℝ 3 φ (t, s) ∧ m / 2 < |φ₁ (t, s)| :=
    fun t htU s hs ↦ interior_subset (hUV ⟨htU, hδ_ball (by simpa [Real.dist_eq, abs_lt] using hs)⟩)
  have h_deriv1 : ∀ t ∈ U, ∀ s ∈ Set.Ioo (-δ) δ, deriv (fun τ ↦ φ (τ, s)) t = φ₁ (t, s) :=
    fun t htU s hs ↦
      (hasDerivAt_fst_slice ((h_good t htU s hs).1.differentiableAt (by norm_num))).deriv
  have h_deriv2 : ∀ t ∈ U, ∀ s ∈ Set.Ioo (-δ) δ,
      iteratedDeriv 2 (fun τ ↦ φ (τ, s)) t = φ₂ (t, s) := fun t htU s hs ↦ by
    have hev : deriv (fun τ ↦ φ (τ, s)) =ᶠ[𝓝 t] fun τ ↦ φ₁ (τ, s) :=
      Filter.Eventually.mono (hU_open.mem_nhds htU) fun τ hτ ↦ h_deriv1 τ hτ s hs
    have hφ₁_cd := contDiffAt_fderiv_apply (m := 2) (h_good t htU s hs).1 (1, 0)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_fst_slice (hφ₁_cd.differentiableAt (by norm_num))).deriv]
  let δ₂ : ℝ := δ / 2; have hδ₂_pos : 0 < δ₂ := half_pos hδ_pos
  have hIcc_sub : Set.Icc (-δ₂) δ₂ ⊆ Set.Ioo (-δ) δ := fun s hs ↦
    ⟨by dsimp [δ₂] at hs; linarith [hs.1], by dsimp [δ₂] at hs; linarith [hs.2]⟩
  have hK_φ₁ : ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ₂) δ₂, ContDiffAt ℝ 2 φ₁ z := fun z hz ↦
    contDiffAt_fderiv_apply (m := 2) (h_good z.1 (hIcc_U hz.1) z.2 (hIcc_sub hz.2)).1 (1, 0)
  have hK_φ₂ : ∀ z ∈ Set.Icc t₀ t₁ ×ˢ Set.Icc (-δ₂) δ₂, ContDiffAt ℝ 1 φ₂ z :=
    fun z hz ↦ contDiffAt_fderiv_apply (m := 1) (hK_φ₁ z hz) (1, 0)
  let dφ₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ₁ z (0, 1)
  let dφ₂ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ φ₂ z (0, 1)
  have h_res := hasDerivAt_integral_div_sq ht hδ₂_pos (half_pos hm_pos)
    (fun z hz ↦ (hK_φ₂ z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hK_φ₁ z hz).continuousAt.continuousWithinAt)
    (continuousOn_fderiv_apply (m := 0) hK_φ₂ (0, 1))
    (continuousOn_fderiv_apply (m := 1) hK_φ₁ (0, 1))
    (fun z hz ↦ (h_good z.1 (hIcc_U hz.1) z.2 (hIcc_sub hz.2)).2.le)
    (fun t ht' x hx ↦
      hasDerivAt_snd_slice ((hK_φ₂ (t, x) ⟨ht', hx.1.le, hx.2.le⟩).differentiableAt (by norm_num)))
    (fun t ht' x hx ↦
      hasDerivAt_snd_slice ((hK_φ₁ (t, x) ⟨ht', hx.1.le, hx.2.le⟩).differentiableAt (by norm_num)))
  have h_ev_eq : (fun x ↦ lagrangianFunctional t₀ t₁ (fun t ↦ φ (t, x))) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ ∫ t in t₀..t₁, (φ₂ (t, x) / φ₁ (t, x)) ^ 2 :=
    Filter.Eventually.mono (Ioo_mem_nhds (show -δ₂ < 0 by linarith) hδ₂_pos) fun x hx ↦ by
      dsimp only; rw [lagrangianFunctional_def]
      exact intervalIntegral.integral_congr fun t ht' ↦ by
        have ht_Icc : t ∈ Set.Icc t₀ t₁ := (uIcc_of_le ht) ▸ ht'
        rw [secondOrderLagrangian_def, h_deriv1 t (hIcc_U ht_Icc) x (hIcc_sub ⟨hx.1.le, hx.2.le⟩),
          h_deriv2 t (hIcc_U ht_Icc) x (hIcc_sub ⟨hx.1.le, hx.2.le⟩)]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
  have h_dφ₁_eq : ∀ τ ∈ U, dφ₁ (τ, 0) = deriv v τ := fun τ hτ ↦ by
    have hcd_τ := (h_good τ hτ 0 h0_mem).1
    have hψ₁_eq : (fun σ ↦ fderiv ℝ φ (σ, 0) (0, 1)) =ᶠ[𝓝 τ] v :=
      Filter.Eventually.mono (hU_open.mem_nhds hτ) fun σ hσ ↦ by
        rw [← hv0 σ, (hasDerivAt_snd_slice ((h_good σ hσ 0 h0_mem).1.differentiableAt
          (by norm_num))).deriv]
    rw [show dφ₁ (τ, 0) = fderiv ℝ (fun z ↦ fderiv ℝ φ z (0, 1)) (τ, 0) (1, 0) from
        fderiv_swap_of_contDiffAt (hcd_τ.of_le (by norm_num)) (1, 0) (0, 1),
      ← (hasDerivAt_fst_slice ((contDiffAt_fderiv_apply (m := 2) hcd_τ (0, 1)).differentiableAt
        (by norm_num))).deriv, hψ₁_eq.deriv_eq]
  have h_int_eq : (∫ t in t₀..t₁, (2 * φ₂ (t, 0) * dφ₂ (t, 0) / φ₁ (t, 0) ^ 2 -
      2 * φ₂ (t, 0) ^ 2 * dφ₁ (t, 0) / φ₁ (t, 0) ^ 3)) =
      ∫ t in t₀..t₁, (2 * iteratedDeriv 2 u t * iteratedDeriv 2 v t / deriv u t ^ 2 -
        2 * iteratedDeriv 2 u t ^ 2 * deriv v t / deriv u t ^ 3) :=
    intervalIntegral.integral_congr fun t ht' ↦ by
      have ht_Icc : t ∈ Set.Icc t₀ t₁ := (uIcc_of_le ht) ▸ ht'
      have hdφ₂_0 : dφ₂ (t, 0) = iteratedDeriv 2 v t := by
        have hφ₁_cd := contDiffAt_fderiv_apply (m := 2) (h_good t (hIcc_U ht_Icc) 0 h0_mem).1 (1, 0)
        have hdφ₁_cd := contDiffAt_fderiv_apply (m := 1) hφ₁_cd (0, 1)
        have hev : (fun τ ↦ dφ₁ (τ, 0)) =ᶠ[𝓝 t] deriv v :=
          Filter.Eventually.mono (hU_open.mem_nhds (hIcc_U ht_Icc)) h_dφ₁_eq
        rw [show dφ₂ (t, 0) = fderiv ℝ dφ₁ (t, 0) (1, 0) from
            fderiv_swap_of_contDiffAt hφ₁_cd (1, 0) (0, 1),
          ← (hasDerivAt_fst_slice (hdφ₁_cd.differentiableAt (by norm_num))).deriv,
          hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
      rw [← h_deriv1 t (hIcc_U ht_Icc) 0 h0_mem, (funext hu0 : (fun τ ↦ φ (τ, 0)) = u),
        ← h_deriv2 t (hIcc_U ht_Icc) 0 h0_mem, (funext hu0 : (fun τ ↦ φ (τ, 0)) = u),
        h_dφ₁_eq t (hIcc_U ht_Icc), hdφ₂_0]
  rw [familyVariation_def, h_ev_eq.deriv_eq, h_res.deriv, h_int_eq,
    firstVariation_lagrangianFunctional_eq_integral ht hu_cd hp hv_cd]

private lemma intervalIntegrable_var3a {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    IntervalIntegrable (fun t ↦ (-2 * iteratedDeriv 3 u t / deriv u t ^ 2 +
      2 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 3) * deriv v t) volume t₀ t₁ := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 3) (k := 3) (by norm_num)
  have hv1 := continuousOn_deriv_of_contDiffAt hv (n := 2) (by norm_num)
  exact ContinuousOn.intervalIntegrable_of_Icc ht
    (by fun_prop (disch := intro t ht'; simp [hp t ht']))

private lemma hasDerivAt_boundaryB0 {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) (hv : ContDiffAt ℝ 2 v t) :
    HasDerivAt (boundaryB0 u v) ((2 * iteratedDeriv 2 u t * iteratedDeriv 2 v t / deriv u t ^ 2 -
      2 * iteratedDeriv 2 u t ^ 2 * deriv v t / deriv u t ^ 3) -
      (-2 * iteratedDeriv 3 u t / deriv u t ^ 2 +
        2 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 3) * deriv v t) t := by
  have hB := (((hasDerivAt_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).const_mul 2).fun_mul
    (hasDerivAt_deriv hv (n := 2) (by norm_num))).fun_div
    ((hasDerivAt_deriv hu (n := 3) (by norm_num)).fun_pow 2) (pow_ne_zero 2 hp)
  rw [show (fun τ ↦ 2 * iteratedDeriv 2 u τ * deriv v τ / deriv u τ ^ 2) = boundaryB0 u v from
    funext fun τ ↦ (boundaryB0_def u v τ).symm] at hB
  convert hB using 1; field_simp [hp]; ring

private lemma intervalIntegral_add_of_hasDerivAt {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {F f g : ℝ → ℝ}
    (hF : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt F (f t - g t) t)
    (hf : IntervalIntegrable f volume t₀ t₁) (hg : IntervalIntegrable g volume t₀ t₁) :
    (∫ t in t₀..t₁, f t) = (∫ t in t₀..t₁, g t) + (F t₁ - F t₀) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' ↦ hF t (uIcc_of_le ht ▸ ht')) (hf.sub hg)
  rw [intervalIntegral.integral_sub hf hg] at hftc; linarith

/-- First integration-by-parts identity (`var3a`) for $\delta_v \mathcal{I}_L[u]$, expressing
$\delta_v \mathcal{I}_L[u]$ in terms of $v'$ and the boundary term $B_0|_{t_0}^{t_1}$. -/
theorem firstVariation_lagrangianFunctional_eq_var3a {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    firstVariation (lagrangianFunctional t₀ t₁) u v =
      (∫ t in t₀..t₁, (-2 * iteratedDeriv 3 u t / deriv u t ^ 2 +
        2 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 3) * deriv v t) +
        (boundaryB0 u v t₁ - boundaryB0 u v t₀) := by
  rw [firstVariation_lagrangianFunctional_eq_integral ht
    (fun t ht' ↦ (hu t ht').of_le (by norm_num)) hp hv]
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)
  have hv1 := continuousOn_deriv_of_contDiffAt hv (n := 2) (by norm_num)
  have hv2 := continuousOn_iteratedDeriv hv (n := 2) (k := 2) (by norm_num)
  exact intervalIntegral_add_of_hasDerivAt ht
    (fun t ht' ↦ hasDerivAt_boundaryB0 (hu t ht') (hp t ht') (hv t ht'))
    (ContinuousOn.intervalIntegrable_of_Icc ht
      (by fun_prop (disch := intro t ht'; simp [hp t ht'])))
    (intervalIntegrable_var3a ht hu hp hv)

private lemma hasDerivAt_boundaryB1_sub_B0 {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) (hp : deriv u t ≠ 0) (hv : ContDiffAt ℝ 2 v t) :
    HasDerivAt (fun τ ↦ -(iteratedDeriv 2 u τ ^ 2 * v τ / deriv u τ ^ 3))
      ((-2 * iteratedDeriv 3 u t / deriv u t ^ 2 + 2 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 3) *
        deriv v t - (-2 * iteratedDeriv 3 u t / deriv u t +
          3 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 2) *
          ((deriv u t)⁻¹ * deriv v t - iteratedDeriv 2 u t * (deriv u t)⁻¹ ^ 2 * v t)) t := by
  convert ((((hasDerivAt_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)).fun_pow 2).fun_mul
    (hv.differentiableAt (by norm_num)).hasDerivAt).fun_div
    ((hasDerivAt_deriv hu (n := 3) (by norm_num)).fun_pow 3) (pow_ne_zero 3 hp)).fun_neg using 1
  field_simp [hp]; ring

/-- Second integration-by-parts identity (`var3`) for $\delta_v \mathcal{I}_L[u]$, expressing
$\delta_v \mathcal{I}_L[u]$ in terms of $S(u)$, $D_u(v)$, and the boundary term $B_1|_{t_0}^{t_1}$.
-/
theorem firstVariation_lagrangianFunctional_eq_var3 {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    firstVariation (lagrangianFunctional t₀ t₁) u v =
      (∫ t in t₀..t₁, (-2 * iteratedDeriv 3 u t / deriv u t +
        3 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 2) *
        ((deriv u t)⁻¹ * deriv v t - iteratedDeriv 2 u t * (deriv u t)⁻¹ ^ 2 * v t)) +
        (boundaryB1 u v t₁ - boundaryB1 u v t₀) := by
  rw [firstVariation_lagrangianFunctional_eq_var3a ht hu hp hv]
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 3) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 3) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 3) (k := 3) (by norm_num)
  have hv0 : ContinuousOn v (Set.Icc t₀ t₁) := by
    simpa only [iteratedDeriv_zero] using
      continuousOn_iteratedDeriv hv (n := 2) (k := 0) (by norm_num)
  have hv1 := continuousOn_deriv_of_contDiffAt hv (n := 2) (by norm_num)
  have hinv : ContinuousOn (fun t ↦ (deriv u t)⁻¹) (Set.Icc t₀ t₁) := hc1.inv₀ fun t ht' ↦ hp t ht'
  have hint2 : IntervalIntegrable (fun t ↦
      (-2 * iteratedDeriv 3 u t / deriv u t + 3 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 2) *
        ((deriv u t)⁻¹ * deriv v t - iteratedDeriv 2 u t * (deriv u t)⁻¹ ^ 2 * v t)) volume t₀ t₁ :=
    ContinuousOn.intervalIntegrable_of_Icc ht ((((continuousOn_const.mul hc3).div hc1
      fun t ht' ↦ hp t ht').add ((continuousOn_const.mul (hc2.pow 2)).div (hc1.pow 2)
        fun t ht' ↦ pow_ne_zero 2 (hp t ht'))).mul
      ((hinv.mul hv1).sub ((hc2.mul (hinv.pow 2)).mul hv0)))
  rw [intervalIntegral_add_of_hasDerivAt ht
    (fun t ht' ↦ hasDerivAt_boundaryB1_sub_B0 (hu t ht') (hp t ht') (hv t ht'))
    (intervalIntegrable_var3a ht hu hp hv) hint2]
  simp only [boundaryB1_def, boundaryB0_def]; ring

/-- Rewriting of `firstVariation_lagrangianFunctional_eq_var3` in terms of `Dynamics.schwarzian`
and `variationOp`:
$\delta_v \mathcal{I}_L[u] = \int_{t_0}^{t_1} (-2 S(u) (u')^{-1} D_u(v)) \, dt + B_1|_{t_0}^{t_1}$.
-/
theorem firstVariation_lagrangianFunctional_eq_schwarzian_variationOp {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {u v : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    firstVariation (lagrangianFunctional t₀ t₁) u v =
      (∫ t in t₀..t₁, -2 * Dynamics.schwarzian u t * (deriv u t)⁻¹ * variationOp u v t) +
        (boundaryB1 u v t₁ - boundaryB1 u v t₀) := by
  rw [firstVariation_lagrangianFunctional_eq_var3 ht hu hp hv]; congr 1
  refine intervalIntegral.integral_congr fun t ht' ↦ ?_
  have hpt : deriv u t ≠ 0 := hp t (uIcc_of_le ht ▸ ht')
  rw [Dynamics.schwarzian_def, variationOp_def]; field_simp [hpt]; ring

private lemma hasDerivAt_boundaryB2_sub_B0 {u v : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 4 u t) (hp : deriv u t ≠ 0) (hv : ContDiffAt ℝ 2 v t) :
    HasDerivAt (fun τ ↦ -2 * iteratedDeriv 3 u τ * v τ / deriv u τ ^ 2 +
        2 * iteratedDeriv 2 u τ ^ 2 * v τ / deriv u τ ^ 3)
      ((-2 * iteratedDeriv 3 u t / deriv u t ^ 2 + 2 * iteratedDeriv 2 u t ^ 2 / deriv u t ^ 3) *
        deriv v t - (2 * iteratedDeriv 4 u t / deriv u t +
          6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
          8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) *
          (deriv u t)⁻¹ * v t) t := by
  have h1 := hasDerivAt_deriv hu (n := 4) (by norm_num)
  have hv0 : HasDerivAt v (deriv v t) t := (hv.differentiableAt (by norm_num)).hasDerivAt
  convert ((((hasDerivAt_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)).const_mul (-2)).fun_mul
    hv0).fun_div (h1.fun_pow 2) (pow_ne_zero 2 hp)).fun_add
    (((((hasDerivAt_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)).fun_pow 2).const_mul
      2).fun_mul hv0).fun_div (h1.fun_pow 3) (pow_ne_zero 3 hp)) using 1
  field_simp [hp]; ring

private lemma continuousOn_el4_integrand {t₀ t₁ : ℝ} {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    ContinuousOn (fun t ↦ (2 * iteratedDeriv 4 u t / deriv u t +
      6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
      8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) * (deriv u t)⁻¹)
      (Set.Icc t₀ t₁) := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 4) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)
  have hc4 := continuousOn_iteratedDeriv hu (n := 4) (k := 4) (by norm_num)
  fun_prop (disch := intro t ht'; simp [hp t ht'])

/-- Third integration-by-parts identity (`var4`) for $\delta_v \mathcal{I}_L[u]$, isolating $v$
against the Euler–Lagrange expression and the boundary term $B_2|_{t_0}^{t_1}$. -/
theorem firstVariation_lagrangianFunctional_eq_var4 {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) :
    firstVariation (lagrangianFunctional t₀ t₁) u v =
      (∫ t in t₀..t₁, (2 * iteratedDeriv 4 u t / deriv u t +
        6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
        8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) *
        (deriv u t)⁻¹ * v t) + (boundaryB2 u v t₁ - boundaryB2 u v t₀) := by
  have hu3 : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 3 u t := fun t ht' ↦ (hu t ht').of_le (by norm_num)
  rw [firstVariation_lagrangianFunctional_eq_var3a ht hu3 hp hv]
  have hint2 : IntervalIntegrable (fun t ↦
      (2 * iteratedDeriv 4 u t / deriv u t + 6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
        8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) * (deriv u t)⁻¹ * v t)
      volume t₀ t₁ :=
    ((continuousOn_el4_integrand hu hp).mul
      (continuousOn_iteratedDeriv hv (n := 2) (k := 0) (by norm_num))).intervalIntegrable_of_Icc ht
  rw [intervalIntegral_add_of_hasDerivAt ht
    (fun t ht' ↦ hasDerivAt_boundaryB2_sub_B0 (hu t ht') (hp t ht') (hv t ht'))
    (intervalIntegrable_var3a ht hu3 hp hv) hint2]
  simp only [boundaryB2_def, boundaryB0_def]; ring

end FirstVariationAndIBP

section EulerLagrangeCharacterization

private lemma satisfiesEulerLagrange4At_of_smooth_critical {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hcrit : IsCriticalPoint (lagrangianFunctional t₀ t₁)
      (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ IsFirstOrderFixedOn t₀ t₁ v) u) :
    ∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t := by
  let E : ℝ → ℝ := fun t ↦ (2 * iteratedDeriv 4 u t / deriv u t +
    6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
    8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) * (deriv u t)⁻¹
  have hE_cont : ContinuousOn E (Set.Icc t₀ t₁) := continuousOn_el4_integrand hu hp
  have h_ae_zero : ∀ᵐ t ∂volume, t ∈ Set.Ioo t₀ t₁ → E t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hE_cont.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun g hg_sm _ hg_tsupp ↦ ?_
    have hg_zero_at : ∀ a : ℝ, a ∉ Set.Ioo t₀ t₁ → g =ᶠ[𝓝 a] 0 := fun a ha ↦
      Filter.Eventually.mono ((isClosed_tsupport g).isOpen_compl.mem_nhds
        (fun hmem ↦ ha (hg_tsupp hmem))) fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have hg0 := hg_zero_at t₀ (by simp); have hg1 := hg_zero_at t₁ (by simp)
    have hfix : IsFirstOrderFixedOn t₀ t₁ g :=
      ⟨hg0.eq_of_nhds, hg1.eq_of_nhds, by simp [hg0.deriv_eq], by simp [hg1.deriv_eq]⟩
    have hv_zero := hcrit g ⟨hg_sm, hfix⟩
    rw [firstVariation_lagrangianFunctional_eq_var4 ht.le hu hp
      (fun t _ ↦ (hg_sm.contDiffAt).of_le (by simp)),
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hfix).1,
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hfix).2, sub_self, add_zero] at hv_zero
    have hcompl : ∀ t ∉ Set.Ioc t₀ t₁, g t • E t = 0 := fun t ht' ↦ by
      simp [(hg_zero_at t fun hmem ↦ ht' ⟨hmem.1, hmem.2.le⟩).eq_of_nhds]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      ← intervalIntegral.integral_of_le ht.le]
    simpa only [smul_eq_mul, E, mul_comm (g _)] using hv_zero
  have hE_Icc : Set.EqOn E 0 (Set.Icc t₀ t₁) :=
    (MeasureTheory.Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr h_ae_zero)
      isOpen_Ioo (hE_cont.mono Set.Ioo_subset_Icc_self) continuousOn_const).of_subset_closure
      hE_cont continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  intro t ht'
  have hpt : deriv u t ≠ 0 := hp t ht'
  have hfac := (mul_eq_zero.mp (hE_Icc ht')).resolve_right (inv_ne_zero hpt)
  rw [satisfiesEulerLagrange4At_iff]; field_simp [hpt] at hfac ⊢; linarith

/-- **Euler–Lagrange characterization for $\mathcal{I}_L$ ($C^2$ first-order fixed variations)**:
on $[t_0, t_1]$ ($t_0 < t_1$), a $C^4$ regular curve $u$ solves the fourth-order Euler–Lagrange
equation on $[t_0, t_1]$ iff it is critical for all $C^2$ `IsFirstOrderFixedOn t₀ t₁`
variations. -/
theorem eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) ↔
      IsCriticalPoint (lagrangianFunctional t₀ t₁)
        (fun v ↦ (∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 2 v t) ∧ IsFirstOrderFixedOn t₀ t₁ v) u := by
  constructor
  · intro hel v ⟨hv_cd, hv_fix⟩
    rw [firstVariation_lagrangianFunctional_eq_var4 ht.le hu hp hv_cd,
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hv_fix).1,
      (boundaryB2_eq_zero_of_isFirstOrderFixedOn u hv_fix).2, sub_self, add_zero,
      ← intervalIntegral.integral_zero (a := t₀) (b := t₁) (μ := volume)]
    refine intervalIntegral.integral_congr fun t ht' ↦ ?_
    have ht_Icc : t ∈ Set.Icc t₀ t₁ := uIcc_of_le ht.le ▸ ht'
    have hel_t := satisfiesEulerLagrange4At_iff.mp (hel t ht_Icc)
    have hzero : 2 * iteratedDeriv 4 u t / deriv u t + 6 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
        8 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2 = 0 := by
      field_simp [hp t ht_Icc] at hel_t ⊢; linarith
    simp [hzero]
  · intro hcrit; refine satisfiesEulerLagrange4At_of_smooth_critical ht hu hp fun v ⟨hv, hf⟩ ↦
      hcrit v ⟨fun _ _ ↦ (hv.contDiffAt).of_le (by simp), hf⟩

/-- **Euler–Lagrange characterization for $\mathcal{I}_L$ ($C^\infty$ first-order fixed
variations)**: on $[t_0, t_1]$ ($t_0 < t_1$), a $C^4$ regular curve $u$ solves the fourth-order
Euler–Lagrange equation on $[t_0, t_1]$ iff it is critical for all $C^\infty$
`IsFirstOrderFixedOn t₀ t₁` variations. -/
theorem eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional_smooth {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) ↔
      IsCriticalPoint (lagrangianFunctional t₀ t₁)
        (fun v ↦ ContDiff ℝ (⊤ : ℕ∞) v ∧ IsFirstOrderFixedOn t₀ t₁ v) u :=
  ⟨fun hel v ⟨hv, hf⟩ ↦ (eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional ht hu hp).mp hel v
      ⟨fun _ _ ↦ (hv.contDiffAt).of_le (by simp), hf⟩,
    satisfiesEulerLagrange4At_of_smooth_critical ht hu hp⟩

/-- On $[t_0, t_1]$ ($t_0 < t_1$), any $C^4$ regular curve $u$ with $S(u) = 0$ on $[t_0, t_1]$
solves the fourth-order Euler–Lagrange equation everywhere on $[t_0, t_1]$. -/
theorem satisfiesEulerLagrange4_of_schwarzian_eq_zero_on_Icc {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t)
    (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hS : ∀ t ∈ Set.Icc t₀ t₁, Dynamics.schwarzian u t = 0) :
    ∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t := by
  rw [eulerLagrange4_iff_isCriticalPoint_lagrangianFunctional ht hu hp]
  intro v ⟨hv_cd, hv_fix⟩
  rw [firstVariation_lagrangianFunctional_eq_schwarzian_variationOp ht.le
    (fun t ht' ↦ (hu t ht').of_le (by norm_num)) hp hv_cd,
    (boundaryB1_eq_zero_of_isFirstOrderFixedOn u hv_fix).1,
    (boundaryB1_eq_zero_of_isFirstOrderFixedOn u hv_fix).2, sub_self, add_zero,
    ← intervalIntegral.integral_zero (a := t₀) (b := t₁) (μ := volume)]
  exact intervalIntegral.integral_congr fun t ht' ↦ by simp [hS t (uIcc_of_le ht.le ▸ ht')]

end EulerLagrangeCharacterization

section FirstIntegrals

/-- The Mercator integral $C(u) = (u')^{-1} (u''' / u' - (u'' / u')^2)$. -/
noncomputable def mercatorIntegral (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv u t)⁻¹ * (iteratedDeriv 3 u t / deriv u t - (iteratedDeriv 2 u t / deriv u t) ^ 2)

/-- Defining formula for `mercatorIntegral`. -/
theorem mercatorIntegral_def (u : ℝ → ℝ) (t : ℝ) : mercatorIntegral u t =
    (deriv u t)⁻¹ * (iteratedDeriv 3 u t / deriv u t - (iteratedDeriv 2 u t / deriv u t) ^ 2) :=
  by rfl

private lemma hasDerivAt_schwarzian {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t)
    (hp : deriv u t ≠ 0) :
    HasDerivAt (Dynamics.schwarzian u) (iteratedDeriv 4 u t / deriv u t +
      3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
      4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2) t := by
  have h1 := hasDerivAt_deriv hu (n := 4) (by norm_num)
  have hd := ((hasDerivAt_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)).fun_div h1 hp).fun_sub
    ((((hasDerivAt_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)).fun_div h1 hp).fun_pow
      2).const_mul (3 / 2 : ℝ))
  rw [show (fun τ ↦ iteratedDeriv 3 u τ / deriv u τ - (3 / 2 : ℝ) *
    (iteratedDeriv 2 u τ / deriv u τ) ^ 2) = Dynamics.schwarzian u from
      funext fun τ ↦ (Dynamics.schwarzian_def u τ).symm] at hd
  convert hd using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hp]; ring

/-- Explicit derivative of $S(u)$ at any $C^4$ noncritical point $u'(t) \ne 0$. -/
theorem deriv_schwarzian {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t) (hp : deriv u t ≠ 0) :
    deriv (Dynamics.schwarzian u) t = iteratedDeriv 4 u t / deriv u t +
      3 * iteratedDeriv 2 u t ^ 3 / deriv u t ^ 3 -
      4 * iteratedDeriv 3 u t * iteratedDeriv 2 u t / deriv u t ^ 2 :=
  (hasDerivAt_schwarzian hu hp).deriv

private lemma hasDerivAt_mercatorIntegral {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t)
    (hp : deriv u t ≠ 0) :
    HasDerivAt (mercatorIntegral u) ((deriv u t)⁻¹ * deriv (Dynamics.schwarzian u) t) t := by
  have h1 := hasDerivAt_deriv hu (n := 4) (by norm_num)
  have hd := (h1.fun_inv hp).fun_mul
    (((hasDerivAt_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)).fun_div h1 hp).fun_sub
      (((hasDerivAt_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)).fun_div h1 hp).fun_pow 2))
  rw [show (fun τ ↦ (deriv u τ)⁻¹ * (iteratedDeriv 3 u τ / deriv u τ -
    (iteratedDeriv 2 u τ / deriv u τ) ^ 2)) = mercatorIntegral u from
      funext fun τ ↦ (mercatorIntegral_def u τ).symm] at hd
  convert hd using 1; rw [deriv_schwarzian hu hp]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hp]; ring

/-- Explicit derivative of the Mercator integral $C(u)$: $C(u)' = (u')^{-1} S(u)'$. -/
theorem deriv_mercatorIntegral {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t) (hp : deriv u t ≠ 0) :
    deriv (mercatorIntegral u) t = (deriv u t)⁻¹ * deriv (Dynamics.schwarzian u) t :=
  (hasDerivAt_mercatorIntegral hu hp).deriv

/-- Equivalence $S(u)'(t) = 0 \iff$ `SatisfiesEulerLagrange4At u t` for $C^4$ regular $u$. -/
theorem deriv_schwarzian_eq_zero_iff {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t)
    (hp : deriv u t ≠ 0) : deriv (Dynamics.schwarzian u) t = 0 ↔ SatisfiesEulerLagrange4At u t := by
  rw [deriv_schwarzian hu hp, satisfiesEulerLagrange4At_iff]
  constructor <;> intro h <;> field_simp [hp] at h ⊢ <;> linarith

/-- Equivalence $C(u)'(t) = 0 \iff$ `SatisfiesEulerLagrange4At u t` for $C^4$ regular $u$. -/
theorem deriv_mercatorIntegral_eq_zero_iff {u : ℝ → ℝ} {t : ℝ} (hu : ContDiffAt ℝ 4 u t)
    (hp : deriv u t ≠ 0) : deriv (mercatorIntegral u) t = 0 ↔ SatisfiesEulerLagrange4At u t := by
  rw [deriv_mercatorIntegral hu hp, mul_eq_zero, or_iff_right (inv_ne_zero hp),
    deriv_schwarzian_eq_zero_iff hu hp]

/-- Local constancy criterion: if $f$ is $C^4$ at $t$, $f'(t) \ne 0$, and $S(f) = 0$ on a
neighborhood of $t$, then $f$ satisfies the fourth-order Euler–Lagrange equation at $t$. -/
theorem satisfiesEulerLagrange4At_of_schwarzian_eventuallyEq_zero {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 4 f t) (hp : deriv f t ≠ 0) (hS : Dynamics.schwarzian f =ᶠ[𝓝 t] 0) :
    SatisfiesEulerLagrange4At f t := by
  rw [← deriv_schwarzian_eq_zero_iff hf hp]; simp [hS.deriv_eq]

/-- Minimal-regularity local criterion: if $f$ is $C^3$ at $t$, $f'(t) \ne 0$, and $S(f) = 0$ on a
neighborhood of $t$, then $f''''(t)$ exists and $f$ satisfies the fourth-order Euler–Lagrange
equation at $t$. -/
theorem satisfiesEulerLagrange4At_of_contDiffAt_three_schwarzian_eventuallyEq_zero
    {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t) (hp : deriv f t ≠ 0)
    (hS : Dynamics.schwarzian f =ᶠ[𝓝 t] 0) :
    SatisfiesEulerLagrange4At f t := by
  have hp_ev : ∀ᶠ τ in 𝓝 t, deriv f τ ≠ 0 :=
    (hasDerivAt_deriv hf (n := 3) (by norm_num)).continuousAt.eventually_ne hp
  have hr_ev : iteratedDeriv 3 f =ᶠ[𝓝 t]
      fun τ ↦ (3 / 2 : ℝ) * iteratedDeriv 2 f τ ^ 2 / deriv f τ := by
    filter_upwards [hp_ev, hS] with τ hτ hSτ
    have h0 : Dynamics.schwarzian f τ = 0 := hSτ
    rw [Dynamics.schwarzian_def] at h0
    field_simp [hτ] at h0 ⊢
    linarith
  have hd1 := hasDerivAt_deriv hf (n := 3) (by norm_num)
  have hd2 := hasDerivAt_iteratedDeriv hf (n := 3) (k := 2) (by norm_num)
  have hd3 := (((hd2.fun_pow 2).const_mul (3 / 2 : ℝ)).fun_div hd1 hp)
  have h4 : iteratedDeriv 4 f t =
      (3 * iteratedDeriv 2 f t * iteratedDeriv 3 f t * deriv f t -
        (3 / 2 : ℝ) * iteratedDeriv 2 f t ^ 3) / deriv f t ^ 2 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hr_ev.deriv_eq, hd3.deriv]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hr_t : iteratedDeriv 3 f t = (3 / 2 : ℝ) * iteratedDeriv 2 f t ^ 2 / deriv f t :=
    hr_ev.eq_of_nhds
  rw [satisfiesEulerLagrange4At_iff, h4, hr_t]
  field_simp [hp]; ring

/-- **First integral property of $S(u)$**: on any open convex interval $I \subseteq \mathbb{R}$,
along any $C^4$ regular solution $u$ of the fourth-order Euler–Lagrange equation,
`Dynamics.schwarzian u` is constant on $I$. -/
theorem schwarzian_is_first_integral {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    ∀ s ∈ I, ∀ t ∈ I, Dynamics.schwarzian u s = Dynamics.schwarzian u t := by
  intro s hs t ht; exact hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun z hz ↦ (hasDerivAt_schwarzian (hu z hz) (hp z hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (deriv_schwarzian_eq_zero_iff (hu z hz) (hp z hz)).mpr (hel z hz)) hs ht

/-- **First integral property of $C(u)$**: on any open convex interval $I \subseteq \mathbb{R}$,
along any $C^4$ regular solution $u$ of the fourth-order Euler–Lagrange equation,
`mercatorIntegral u` is constant on $I$. -/
theorem mercatorIntegral_is_first_integral {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {u : ℝ → ℝ} (hu : ∀ t ∈ I, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ I, deriv u t ≠ 0)
    (hel : ∀ t ∈ I, SatisfiesEulerLagrange4At u t) :
    ∀ s ∈ I, ∀ t ∈ I, mercatorIntegral u s = mercatorIntegral u t := by
  intro s hs t ht; exact hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
    (fun z hz ↦
      (hasDerivAt_mercatorIntegral (hu z hz) (hp z hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (deriv_mercatorIntegral_eq_zero_iff (hu z hz) (hp z hz)).mpr (hel z hz)) hs ht

private lemma eqOn_const_Icc_of_Ioo {t₀ t₁ : ℝ} (ht : t₀ < t₁) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc t₀ t₁))
    (hf_const : ∀ s ∈ Set.Ioo t₀ t₁, ∀ t ∈ Set.Ioo t₀ t₁, f s = f t) :
    ∀ s ∈ Set.Icc t₀ t₁, ∀ t ∈ Set.Icc t₀ t₁, f s = f t := by
  have hc_mem : (t₀ + t₁) / 2 ∈ Set.Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
  have hIcc := Set.EqOn.of_subset_closure (fun x hx ↦ hf_const x hx _ hc_mem) hf_cont
    continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo ht.ne])
  intro s hs t ht'; rw [hIcc hs, hIcc ht']

/-- **Compact-interval first integral property of $S(u)$**: for $t_0 < t_1$, along any $C^4$
regular solution $u$ of the fourth-order Euler–Lagrange equation on $[t_0, t_1]$,
`Dynamics.schwarzian u` is constant on $[t_0, t_1]$. -/
theorem schwarzian_is_first_integral_Icc {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hel : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) :
    ∀ s ∈ Set.Icc t₀ t₁, ∀ t ∈ Set.Icc t₀ t₁,
      Dynamics.schwarzian u s = Dynamics.schwarzian u t := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 4) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)
  have h_cont : ContinuousOn (Dynamics.schwarzian u) (Set.Icc t₀ t₁) := by
    rw [show Dynamics.schwarzian u = fun t ↦ iteratedDeriv 3 u t / deriv u t - (3 / 2 : ℝ) *
      (iteratedDeriv 2 u t / deriv u t) ^ 2 from funext fun t ↦ Dynamics.schwarzian_def u t]
    fun_prop (disch := intro t ht'; simp [hp t ht'])
  exact eqOn_const_Icc_of_Ioo ht h_cont <| schwarzian_is_first_integral (convex_Ioo t₀ t₁)
    isOpen_Ioo (fun y hy ↦ hu y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hp y (Set.Ioo_subset_Icc_self hy)) (fun y hy ↦ hel y (Set.Ioo_subset_Icc_self hy))

/-- **Compact-interval first integral property of $C(u)$**: for $t_0 < t_1$, along any $C^4$
regular solution $u$ of the fourth-order Euler–Lagrange equation on $[t_0, t_1]$,
`mercatorIntegral u` is constant on $[t_0, t_1]$. -/
theorem mercatorIntegral_is_first_integral_Icc {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc t₀ t₁, ContDiffAt ℝ 4 u t) (hp : ∀ t ∈ Set.Icc t₀ t₁, deriv u t ≠ 0)
    (hel : ∀ t ∈ Set.Icc t₀ t₁, SatisfiesEulerLagrange4At u t) :
    ∀ s ∈ Set.Icc t₀ t₁, ∀ t ∈ Set.Icc t₀ t₁, mercatorIntegral u s = mercatorIntegral u t := by
  have hc1 := continuousOn_deriv_of_contDiffAt hu (n := 4) (by norm_num)
  have hc2 := continuousOn_iteratedDeriv hu (n := 4) (k := 2) (by norm_num)
  have hc3 := continuousOn_iteratedDeriv hu (n := 4) (k := 3) (by norm_num)
  have h_cont : ContinuousOn (mercatorIntegral u) (Set.Icc t₀ t₁) := by
    rw [show mercatorIntegral u = fun t ↦ (deriv u t)⁻¹ * (iteratedDeriv 3 u t / deriv u t -
      (iteratedDeriv 2 u t / deriv u t) ^ 2) from funext fun t ↦ mercatorIntegral_def u t]
    fun_prop (disch := intro t ht'; simp [hp t ht'])
  exact eqOn_const_Icc_of_Ioo ht h_cont <| mercatorIntegral_is_first_integral (convex_Ioo t₀ t₁)
    isOpen_Ioo (fun y hy ↦ hu y (Set.Ioo_subset_Icc_self hy))
    (fun y hy ↦ hp y (Set.Ioo_subset_Icc_self hy)) (fun y hy ↦ hel y (Set.Ioo_subset_Icc_self hy))

/-- Along `Real.exp`, the Mercator integral vanishes identically on $\mathbb{R}$. -/
theorem mercatorIntegral_exp (t : ℝ) : mercatorIntegral Real.exp t = 0 := by
  have hit (n : ℕ) : iteratedDeriv n Real.exp t = Real.exp t := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  rw [mercatorIntegral_def, Real.deriv_exp, hit 3, hit 2, div_self (Real.exp_ne_zero t)]; ring

/-- `Real.exp` satisfies the fourth-order Euler–Lagrange equation everywhere on $\mathbb{R}$. -/
theorem satisfiesEulerLagrange4At_exp (t : ℝ) : SatisfiesEulerLagrange4At Real.exp t := by
  have hp : deriv Real.exp t ≠ 0 := by rw [Real.deriv_exp]; exact Real.exp_ne_zero t
  rw [satisfiesEulerLagrange4At_iff_eulerLagrangeJetRHS hp]
  exact iteratedDeriv_four_exp_eq_eulerLagrangeJetRHS t

private lemma deriv_tan_iterates_zero :
    deriv Real.tan 0 = 1 ∧ iteratedDeriv 2 Real.tan 0 = 0 ∧
      iteratedDeriv 3 Real.tan 0 = 2 ∧ iteratedDeriv 4 Real.tan 0 = 0 := by
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), Real.cos t ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne (by simp)
  have htan : ∀ t, Real.cos t ≠ 0 → HasDerivAt Real.tan (1 + Real.tan t ^ 2) t := fun t ht ↦ by
    convert Real.hasDerivAt_tan ht using 1
    rw [Real.tan_eq_sin_div_cos]; have h1 := Real.sin_sq_add_cos_sq t; field_simp [ht]; linarith
  have hd1 : deriv Real.tan =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 1 + Real.tan t ^ 2 :=
    hopen.mono fun t ht ↦ (htan t ht).deriv
  have hd2 : deriv (deriv Real.tan) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 2 * Real.tan t * (1 + Real.tan t ^ 2) :=
    hd1.deriv.trans (hopen.mono fun t ht ↦ by
      convert ((hasDerivAt_const t (1 : ℝ)).fun_add ((htan t ht).fun_pow 2)).deriv using 1; ring)
  have hd3 : deriv (deriv (deriv Real.tan)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (2 + 6 * Real.tan t ^ 2) * (1 + Real.tan t ^ 2) :=
    hd2.deriv.trans (hopen.mono fun t ht ↦ by
      convert (((htan t ht).const_mul 2).fun_mul
        ((hasDerivAt_const t (1 : ℝ)).fun_add ((htan t ht).fun_pow 2))).deriv using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hd4_0 : deriv (deriv (deriv (deriv Real.tan))) 0 = 0 := by
    rw [hd3.deriv_eq]; have h0 := htan 0 (by simp)
    rw [(((hasDerivAt_const 0 (2 : ℝ)).fun_add ((h0.fun_pow 2).const_mul 6)).fun_mul
      ((hasDerivAt_const 0 (1 : ℝ)).fun_add (h0.fun_pow 2))).deriv, Real.tan_zero]; ring
  refine ⟨by simp [hd1.eq_of_nhds, Real.tan_zero], ?_, ?_, ?_⟩
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd2.eq_of_nhds, Real.tan_zero]; ring
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd3.eq_of_nhds, Real.tan_zero]; ring
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd4_0]

/-- At $t = 0$, the Schwarzian derivative of `Real.tan` equals $2$. -/
theorem schwarzian_tan_zero : Dynamics.schwarzian Real.tan 0 = 2 := by
  obtain ⟨hd1, hd2, hd3, -⟩ := deriv_tan_iterates_zero
  rw [Dynamics.schwarzian_def, hd1, hd2, hd3]; norm_num

/-- At $t = 0$, the Mercator integral of `Real.tan` equals $2$. -/
theorem mercatorIntegral_tan_zero : mercatorIntegral Real.tan 0 = 2 := by
  obtain ⟨hd1, hd2, hd3, -⟩ := deriv_tan_iterates_zero
  rw [mercatorIntegral_def, hd1, hd2, hd3]; norm_num

/-- `Real.tan` satisfies the fourth-order Euler–Lagrange equation at $t = 0$. -/
theorem satisfiesEulerLagrange4At_tan_zero : SatisfiesEulerLagrange4At Real.tan 0 := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := deriv_tan_iterates_zero
  rw [satisfiesEulerLagrange4At_iff, hd1, hd2, hd3, hd4]; norm_num

/-- **Non-vacuity and functional independence witness for the first integrals $S$ and $C$**:
both `Real.exp` and `Real.tan` are $C^4$ regular solutions of the fourth-order Euler–Lagrange
equation at $t = 0$ with $S(\exp)(0) = -1/2$, $C(\exp)(0) = 0$, and $S(\tan)(0) = C(\tan)(0) = 2$,
giving $S(\exp)(0) C(\tan)(0) - S(\tan)(0) C(\exp)(0) = -1 \ne 0$. -/
theorem firstIntegrals_exp_tan_witness :
    ContDiffAt ℝ 4 Real.exp 0 ∧ ContDiffAt ℝ 4 Real.tan 0 ∧
      deriv Real.exp 0 ≠ 0 ∧ deriv Real.tan 0 ≠ 0 ∧
      SatisfiesEulerLagrange4At Real.exp 0 ∧ SatisfiesEulerLagrange4At Real.tan 0 ∧
      Dynamics.schwarzian Real.exp 0 = -(1 / 2 : ℝ) ∧ mercatorIntegral Real.exp 0 = 0 ∧
      Dynamics.schwarzian Real.tan 0 = 2 ∧ mercatorIntegral Real.tan 0 = 2 ∧
      Dynamics.schwarzian Real.exp 0 * mercatorIntegral Real.tan 0 -
        Dynamics.schwarzian Real.tan 0 * mercatorIntegral Real.exp 0 ≠ 0 := by
  refine ⟨Real.contDiff_exp.contDiffAt, Real.contDiffAt_tan.mpr (by simp),
    by rw [Real.deriv_exp]; exact Real.exp_ne_zero 0,
    by rw [deriv_tan_iterates_zero.1]; exact one_ne_zero,
    satisfiesEulerLagrange4At_exp 0, satisfiesEulerLagrange4At_tan_zero,
    schwarzian_exp 0, mercatorIntegral_exp 0, schwarzian_tan_zero, mercatorIntegral_tan_zero, ?_⟩
  rw [schwarzian_exp 0, mercatorIntegral_exp 0, schwarzian_tan_zero, mercatorIntegral_tan_zero]
  norm_num

end FirstIntegrals

end Papers.arxiv_2112_08712
