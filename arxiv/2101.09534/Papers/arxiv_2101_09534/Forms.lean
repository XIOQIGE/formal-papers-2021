module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Munshi, Rongwei Yang, "Maxwell's
   Equations in Complex Variables", arXiv:2101.09534, https://arxiv.org/abs/2101.09534. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09534.Coords
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import PaperLib.Geometry.Manifold.ChartForm

/-!
# Complex Differential Forms on $\mathbb{C}^2$, Hodge Star, and Self-Duality

This module formalizes Section 2 of Munshi and Yang (`arXiv:2101.09534`) on complex differential
forms over $\mathbb{C}^2 \simeq \mathbb{R}^4$:

1. **Complex differential forms (`FormC2`, `FormFieldC2`)**: continuous alternating real-multilinear
   forms `C2 [⋀^Fin k]→L[ℝ] ℂ` and their coordinate bases $\{dz_1, dz_2, d\bar{z}_1, d\bar{z}_2\}$,
   $\{dz_1 \wedge dz_2, d\bar{z}_1 \wedge d\bar{z}_2, dz_1 \wedge d\bar{z}_1, dz_2 \wedge
   d\bar{z}_2, dz_1 \wedge d\bar{z}_2, dz_2 \wedge d\bar{z}_1\}$, and basis 3- and 4-forms.
2. **Exterior derivative `extDeriv` and Dolbeault decomposition (`delOp0`, `delBarOp0`)**:
   $df = \partial f + \bar{\partial} f$ and exterior differentiation of coefficient-weighted forms.
3. **Euclidean and Minkowski Hodge star operators** (`hodgeEucl1`, `hodgeEucl2`, `hodgeEucl3`,
   `hodgeEucl4`, `hodgeMink2`, `hodgeMink3`): explicit actions on all basis $(p,q)$-forms
   (Examples 2.8 and 2.9) and $\star_{\mathrm{Eucl}}^2 = 1$, $\star_{\mathrm{Mink}}^2 = -1$ on
   2-forms (Definition 2.6, Section 2.3).
4. **Self-dual and anti-self-dual 2-forms** (`IsEuclSelfDual2`, `IsEuclAntiSelfDual2`,
   `IsMinkSelfDual2`, `IsMinkAntiSelfDual2`) and their spanning bases (Section 2.3).
-/

@[expose] public section

namespace Papers.arxiv_2101_09534

noncomputable section

open ContinuousAlternatingMap

/-! ### 1. Complex Differential Forms and Coordinate Basis Forms on `C2` -/

section BasisForms

/-- Complex-valued alternating $k$-form at a point of $\mathbb{C}^2$. -/
abbrev FormC2 (k : ℕ) := C2 [⋀^Fin k]→L[ℝ] ℂ

/-- Complex-valued differential $k$-form field on $\mathbb{C}^2$. -/
abbrev FormFieldC2 (k : ℕ) := C2 → FormC2 k

/-- Constant $0$-form with value $c \in \mathbb{C}$. -/
def constZeroForm (c : ℂ) : FormC2 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ C2 (Fin 0) c

@[simp] theorem constZeroForm_apply (c : ℂ) (v : Fin 0 → C2) :
    constZeroForm c v = c := rfl

/-- Real coordinate linear functional $dx_0 : C2 \toL[\mathbb{R}] \mathbb{R}$. -/
def dx0CLM : C2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (0 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- Real coordinate linear functional $dx_1 : C2 \toL[\mathbb{R}] \mathbb{R}$. -/
def dx1CLM : C2 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (0 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- Real coordinate linear functional $dx_2 : C2 \toL[\mathbb{R}] \mathbb{R}$. -/
def dx2CLM : C2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)

/-- Real coordinate linear functional $dx_3 : C2 \toL[\mathbb{R}] \mathbb{R}$. -/
def dx3CLM : C2 →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj (1 : Fin 2) : C2 →L[ℂ] ℂ).restrictScalars ℝ)

@[simp] theorem dx0CLM_apply (v : C2) : dx0CLM v = (z1 v).re := rfl
@[simp] theorem dx1CLM_apply (v : C2) : dx1CLM v = (z1 v).im := rfl
@[simp] theorem dx2CLM_apply (v : C2) : dx2CLM v = (z2 v).re := rfl
@[simp] theorem dx3CLM_apply (v : C2) : dx3CLM v = (z2 v).im := rfl

/-- Real coordinate $1$-form $dx_0 \in \Omega^1(\mathbb{C}^2)$. -/
def dx0Form : FormC2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp dx0CLM)

/-- Real coordinate $1$-form $dx_1 \in \Omega^1(\mathbb{C}^2)$. -/
def dx1Form : FormC2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp dx1CLM)

/-- Real coordinate $1$-form $dx_2 \in \Omega^1(\mathbb{C}^2)$. -/
def dx2Form : FormC2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp dx2CLM)

/-- Real coordinate $1$-form $dx_3 \in \Omega^1(\mathbb{C}^2)$. -/
def dx3Form : FormC2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ C2 ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp dx3CLM)

@[simp] theorem dx0Form_apply (v : Fin 1 → C2) : dx0Form v = ((z1 (v 0)).re : ℂ) := rfl
@[simp] theorem dx1Form_apply (v : Fin 1 → C2) : dx1Form v = ((z1 (v 0)).im : ℂ) := rfl
@[simp] theorem dx2Form_apply (v : Fin 1 → C2) : dx2Form v = ((z2 (v 0)).re : ℂ) := rfl
@[simp] theorem dx3Form_apply (v : Fin 1 → C2) : dx3Form v = ((z2 (v 0)).im : ℂ) := rfl

/-- Complex $(1,0)$-basis $1$-form $dz_1 = dx_0 + i\,dx_1$. -/
def dz1Form : FormC2 1 := dx0Form + Complex.I • dx1Form

/-- Complex $(1,0)$-basis $1$-form $dz_2 = dx_2 + i\,dx_3$. -/
def dz2Form : FormC2 1 := dx2Form + Complex.I • dx3Form

/-- Complex $(0,1)$-basis $1$-form $d\bar{z}_1 = dx_0 - i\,dx_1$. -/
def dzBar1Form : FormC2 1 := dx0Form - Complex.I • dx1Form

/-- Complex $(0,1)$-basis $1$-form $d\bar{z}_2 = dx_2 - i\,dx_3$. -/
def dzBar2Form : FormC2 1 := dx2Form - Complex.I • dx3Form

/-- Definitional unfolding for `dz1Form`. -/
theorem dz1Form_def : dz1Form = dx0Form + Complex.I • dx1Form := rfl

/-- Definitional unfolding for `dz2Form`. -/
theorem dz2Form_def : dz2Form = dx2Form + Complex.I • dx3Form := rfl

/-- Definitional unfolding for `dzBar1Form`. -/
theorem dzBar1Form_def : dzBar1Form = dx0Form - Complex.I • dx1Form := rfl

/-- Definitional unfolding for `dzBar2Form`. -/
theorem dzBar2Form_def : dzBar2Form = dx2Form - Complex.I • dx3Form := rfl

@[simp] theorem dz1Form_apply (v : Fin 1 → C2) : dz1Form v = z1 (v 0) := by
  simp only [dz1Form, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dx0Form_apply, dx1Form_apply, smul_eq_mul]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

@[simp] theorem dz2Form_apply (v : Fin 1 → C2) : dz2Form v = z2 (v 0) := by
  simp only [dz2Form, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dx2Form_apply, dx3Form_apply, smul_eq_mul]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

@[simp] theorem dzBar1Form_apply (v : Fin 1 → C2) : dzBar1Form v = star (z1 (v 0)) := by
  simp only [dzBar1Form, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    dx0Form_apply, dx1Form_apply, smul_eq_mul, Complex.star_def]
  apply Complex.ext <;> simp

@[simp] theorem dzBar2Form_apply (v : Fin 1 → C2) : dzBar2Form v = star (z2 (v 0)) := by
  simp only [dzBar2Form, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    dx2Form_apply, dx3Form_apply, smul_eq_mul, Complex.star_def]
  apply Complex.ext <;> simp

/-- Underlying continuous $\mathbb{R}$-linear map of a complex $1$-form
$\eta \in \Omega^1(\mathbb{C}^2)$. -/
noncomputable def oneFormCLM (η : FormC2 1) : C2 →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm η

theorem oneFormCLM_apply (η : FormC2 1) (u : C2) :
    oneFormCLM η u = η ![u] := by
  change η (fun _ : Fin 1 ↦ u) = η ![u]
  congr 1; ext j; fin_cases j; rfl

/-- Left exterior product of a complex $1$-form $\eta \in \Omega^1(\mathbb{C}^2)$ with a complex
$k$-form $\beta \in \Omega^k(\mathbb{C}^2)$:
$(\eta \wedge \beta)(v_0, \dots, v_k) = \sum_{i=0}^k (-1)^i \eta(v_i)\,\beta(v_0, \dots,
\hat{v}_i, \dots, v_k)$. -/
noncomputable def wedge1 {k : ℕ} (η : FormC2 1) (β : FormC2 k) : FormC2 (k + 1) :=
  let reCLM : C2 →L[ℝ] ℝ := Complex.reCLM.comp (oneFormCLM η)
  let imCLM : C2 →L[ℝ] ℝ := Complex.imCLM.comp (oneFormCLM η)
  wedgeCovector reCLM β + Complex.I • wedgeCovector imCLM β

@[simp] theorem wedge1_apply {k : ℕ} (η : FormC2 1) (β : FormC2 k) (v : Fin (k + 1) → C2) :
    wedge1 η β v = ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) * η ![v i] * β (i.removeNth v) := by
  simp only [wedge1, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedgeCovector_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, oneFormCLM_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : ((η ![v i]).re : ℂ) + Complex.I * ((η ![v i]).im : ℂ) = η ![v i] := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  calc
    (((-1 : ℝ) ^ (i : ℕ) : ℝ) : ℂ) * (((η ![v i]).re : ℂ) * β (i.removeNth v)) +
        Complex.I * ((((-1 : ℝ) ^ (i : ℕ) : ℝ) : ℂ) *
          (((η ![v i]).im : ℂ) * β (i.removeNth v))) =
      (((-1 : ℝ) ^ (i : ℕ) : ℝ) : ℂ) *
        (((η ![v i]).re : ℂ) + Complex.I * ((η ![v i]).im : ℂ)) *
        β (i.removeNth v) := by ring
    _ = (-1 : ℂ) ^ (i : ℕ) * η ![v i] * β (i.removeNth v) := by
      simp only [hre, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

@[simp] theorem wedge1_zero_left {k : ℕ} (β : FormC2 k) :
    wedge1 (0 : FormC2 1) β = 0 := by
  ext v; simp

@[simp] theorem wedge1_zero_right {k : ℕ} (η : FormC2 1) :
    wedge1 η (0 : FormC2 k) = 0 := by
  ext v; simp

theorem wedge1_add_left {k : ℕ} (η₁ η₂ : FormC2 1) (β : FormC2 k) :
    wedge1 (η₁ + η₂) β = wedge1 η₁ β + wedge1 η₂ β := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem wedge1_add_right {k : ℕ} (η : FormC2 1) (β₁ β₂ : FormC2 k) :
    wedge1 η (β₁ + β₂) = wedge1 η β₁ + wedge1 η β₂ := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]

theorem wedge1_smul_left {k : ℕ} (c : ℂ) (η : FormC2 1) (β : FormC2 k) :
    wedge1 (c • η) β = c • wedge1 η β := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem wedge1_smul_right {k : ℕ} (c : ℂ) (η : FormC2 1) (β : FormC2 k) :
    wedge1 η (c • β) = c • wedge1 η β := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem wedge1_sub_left {k : ℕ} (η₁ η₂ : FormC2 1) (β : FormC2 k) :
    wedge1 (η₁ - η₂) β = wedge1 η₁ β - wedge1 η₂ β := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

@[simp] theorem wedge1_sub_right {k : ℕ} (η : FormC2 1) (β₁ β₂ : FormC2 k) :
    wedge1 η (β₁ - β₂) = wedge1 η β₁ - wedge1 η β₂ := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem wedgeCovector_I_smul_right {k : ℕ} (α : C2 →L[ℝ] ℝ) (γ : FormC2 k) :
    wedgeCovector α (Complex.I • γ) = Complex.I • wedgeCovector α γ := by
  ext v
  simp only [wedgeCovector_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem wedge1_wedge1_swap {k : ℕ} (η₁ η₂ : FormC2 1) (β : FormC2 k) :
    wedge1 η₁ (wedge1 η₂ β) = -(wedge1 η₂ (wedge1 η₁ β)) := by
  set r₁ := Complex.reCLM.comp (oneFormCLM η₁)
  set i₁ := Complex.imCLM.comp (oneFormCLM η₁)
  set r₂ := Complex.reCLM.comp (oneFormCLM η₂)
  set i₂ := Complex.imCLM.comp (oneFormCLM η₂)
  have hw1 : ∀ γ : FormC2 (k + 1),
      wedge1 η₁ γ = wedgeCovector r₁ γ + Complex.I • wedgeCovector i₁ γ := fun _ ↦ rfl
  have hw2 : ∀ γ : FormC2 k,
      wedge1 η₂ γ = wedgeCovector r₂ γ + Complex.I • wedgeCovector i₂ γ := fun _ ↦ rfl
  rw [hw1, hw2, wedgeCovector_add_right, wedgeCovector_I_smul_right,
    wedgeCovector_add_right, wedgeCovector_I_smul_right,
    wedgeCovector_wedgeCovector_swap r₁ r₂,
    wedgeCovector_wedgeCovector_swap r₁ i₂,
    wedgeCovector_wedgeCovector_swap i₁ r₂,
    wedgeCovector_wedgeCovector_swap i₁ i₂]
  have hw2' : ∀ γ : FormC2 (k + 1),
      wedge1 η₂ γ = wedgeCovector r₂ γ + Complex.I • wedgeCovector i₂ γ := fun _ ↦ rfl
  have hw1' : ∀ γ : FormC2 k,
      wedge1 η₁ γ = wedgeCovector r₁ γ + Complex.I • wedgeCovector i₁ γ := fun _ ↦ rfl
  rw [hw2', hw1', wedgeCovector_add_right, wedgeCovector_I_smul_right,
    wedgeCovector_add_right, wedgeCovector_I_smul_right]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem wedge1_self {k : ℕ} (η : FormC2 1) (β : FormC2 k) :
    wedge1 η (wedge1 η β) = 0 := by
  have h := wedge1_wedge1_swap η η β
  ext v
  have hv := congr_arg (fun ω : FormC2 (k + 2) ↦ ω v) h
  simp only [ContinuousAlternatingMap.neg_apply] at hv
  have hv2 : (2 : ℂ) * wedge1 η (wedge1 η β) v = 0 := by
    linear_combination hv
  exact (mul_eq_zero.mp hv2).resolve_left (by norm_num)

/-- Canonical complex basis $2$-form $dz_1 \wedge dz_2$. -/
noncomputable def dz1_dz2 : FormC2 2 := wedge1 dz1Form dz2Form

/-- Canonical complex basis $2$-form $dz_1 \wedge d\bar{z}_1$. -/
noncomputable def dz1_dzBar1 : FormC2 2 := wedge1 dz1Form dzBar1Form

/-- Canonical complex basis $2$-form $dz_1 \wedge d\bar{z}_2$. -/
noncomputable def dz1_dzBar2 : FormC2 2 := wedge1 dz1Form dzBar2Form

/-- Canonical complex basis $2$-form $dz_2 \wedge d\bar{z}_1$. -/
noncomputable def dz2_dzBar1 : FormC2 2 := wedge1 dz2Form dzBar1Form

/-- Canonical complex basis $2$-form $dz_2 \wedge d\bar{z}_2$. -/
noncomputable def dz2_dzBar2 : FormC2 2 := wedge1 dz2Form dzBar2Form

/-- Canonical complex basis $2$-form $d\bar{z}_1 \wedge d\bar{z}_2$. -/
noncomputable def dzBar1_dzBar2 : FormC2 2 := wedge1 dzBar1Form dzBar2Form

/-- Definitional unfolding for `dz1_dz2`. -/
theorem dz1_dz2_def : dz1_dz2 = wedge1 dz1Form dz2Form := rfl

/-- Definitional unfolding for `dz1_dzBar1`. -/
theorem dz1_dzBar1_def : dz1_dzBar1 = wedge1 dz1Form dzBar1Form := rfl

/-- Definitional unfolding for `dz1_dzBar2`. -/
theorem dz1_dzBar2_def : dz1_dzBar2 = wedge1 dz1Form dzBar2Form := rfl

/-- Definitional unfolding for `dz2_dzBar1`. -/
theorem dz2_dzBar1_def : dz2_dzBar1 = wedge1 dz2Form dzBar1Form := rfl

/-- Definitional unfolding for `dz2_dzBar2`. -/
theorem dz2_dzBar2_def : dz2_dzBar2 = wedge1 dz2Form dzBar2Form := rfl

/-- Definitional unfolding for `dzBar1_dzBar2`. -/
theorem dzBar1_dzBar2_def : dzBar1_dzBar2 = wedge1 dzBar1Form dzBar2Form := rfl

/-- Canonical complex basis $3$-form $dz_1 \wedge dz_2 \wedge d\bar{z}_1$. -/
noncomputable def dz1_dz2_dzBar1 : FormC2 3 := wedge1 dz1Form dz2_dzBar1

/-- Canonical complex basis $3$-form $dz_1 \wedge dz_2 \wedge d\bar{z}_2$. -/
noncomputable def dz1_dz2_dzBar2 : FormC2 3 := wedge1 dz1Form dz2_dzBar2

/-- Canonical complex basis $3$-form $dz_1 \wedge d\bar{z}_1 \wedge d\bar{z}_2$. -/
noncomputable def dz1_dzBar1_dzBar2 : FormC2 3 := wedge1 dz1Form dzBar1_dzBar2

/-- Canonical complex basis $3$-form $dz_2 \wedge d\bar{z}_1 \wedge d\bar{z}_2$. -/
noncomputable def dz2_dzBar1_dzBar2 : FormC2 3 := wedge1 dz2Form dzBar1_dzBar2

/-- Definitional unfolding for `dz1_dz2_dzBar1`. -/
theorem dz1_dz2_dzBar1_def : dz1_dz2_dzBar1 = wedge1 dz1Form dz2_dzBar1 := rfl

/-- Definitional unfolding for `dz1_dz2_dzBar2`. -/
theorem dz1_dz2_dzBar2_def : dz1_dz2_dzBar2 = wedge1 dz1Form dz2_dzBar2 := rfl

/-- Definitional unfolding for `dz1_dzBar1_dzBar2`. -/
theorem dz1_dzBar1_dzBar2_def : dz1_dzBar1_dzBar2 = wedge1 dz1Form dzBar1_dzBar2 := rfl

/-- Definitional unfolding for `dz2_dzBar1_dzBar2`. -/
theorem dz2_dzBar1_dzBar2_def : dz2_dzBar1_dzBar2 = wedge1 dz2Form dzBar1_dzBar2 := rfl

/-- Canonical $(2,2)$-volume form $dz_1 \wedge dz_2 \wedge d\bar{z}_1 \wedge d\bar{z}_2$. -/
noncomputable def dz1_dz2_dzBar1_dzBar2 : FormC2 4 := wedge1 dz1Form dz2_dzBar1_dzBar2

/-- Definitional unfolding for `dz1_dz2_dzBar1_dzBar2`. -/
theorem dz1_dz2_dzBar1_dzBar2_def :
    dz1_dz2_dzBar1_dzBar2 = wedge1 dz1Form dz2_dzBar1_dzBar2 := rfl

/-- Key identity used in Example 2.8:
$dz_1 \wedge d\bar{z}_1 = -2i\,dx_0 \wedge dx_1$ and
$dz_2 \wedge d\bar{z}_2 = -2i\,dx_2 \wedge dx_3$. -/
theorem dz1_dzBar1_eq_real :
    dz1_dzBar1 = (-2 * Complex.I) • wedge1 dx0Form dx1Form := by
  have h1 : dz1Form = dx0Form + Complex.I • dx1Form := rfl
  have h2 : dzBar1Form = dx0Form - Complex.I • dx1Form := rfl
  have hunit : ∀ η : FormC2 1, wedge1 η (constZeroForm 1) = η := fun η ↦ by
    ext v; have hv : v = ![v 0] := by ext j; fin_cases j; rfl
    rw [hv]; simp
  have hself : ∀ η : FormC2 1, wedge1 η η = 0 := fun η ↦ by
    have := wedge1_self η (constZeroForm 1); rwa [hunit] at this
  have hswap : wedge1 dx1Form dx0Form = -wedge1 dx0Form dx1Form := by
    have := wedge1_wedge1_swap dx1Form dx0Form (constZeroForm 1)
    rwa [hunit, hunit] at this
  rw [dz1_dzBar1, h1, h2, wedge1_add_left, wedge1_sub_right, wedge1_sub_right,
    wedge1_smul_left, wedge1_smul_left, wedge1_smul_right, wedge1_smul_right,
    hself dx0Form, hself dx1Form, hswap]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  change (0 : ℂ) - Complex.I * wedge1 dx0Form dx1Form v +
      (Complex.I * -wedge1 dx0Form dx1Form v - Complex.I * (Complex.I * 0)) = _
  ring

theorem dz2_dzBar2_eq_real :
    dz2_dzBar2 = (-2 * Complex.I) • wedge1 dx2Form dx3Form := by
  have h1 : dz2Form = dx2Form + Complex.I • dx3Form := rfl
  have h2 : dzBar2Form = dx2Form - Complex.I • dx3Form := rfl
  have hunit : ∀ η : FormC2 1, wedge1 η (constZeroForm 1) = η := fun η ↦ by
    ext v; have hv : v = ![v 0] := by ext j; fin_cases j; rfl
    rw [hv]; simp
  have hself : ∀ η : FormC2 1, wedge1 η η = 0 := fun η ↦ by
    have := wedge1_self η (constZeroForm 1); rwa [hunit] at this
  have hswap : wedge1 dx3Form dx2Form = -wedge1 dx2Form dx3Form := by
    have := wedge1_wedge1_swap dx3Form dx2Form (constZeroForm 1)
    rwa [hunit, hunit] at this
  rw [dz2_dzBar2, h1, h2, wedge1_add_left, wedge1_sub_right, wedge1_sub_right,
    wedge1_smul_left, wedge1_smul_left, wedge1_smul_right, wedge1_smul_right,
    hself dx2Form, hself dx3Form, hswap]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  change (0 : ℂ) - Complex.I * wedge1 dx2Form dx3Form v +
      (Complex.I * -wedge1 dx2Form dx3Form v - Complex.I * (Complex.I * 0)) = _
  ring

end BasisForms

/-! ### 2. Basis Uniqueness and Expansion for 1-, 2-, and 3-Forms -/

section BasisExpansion

/-- Two-vector evaluation helper for `wedge1 η₁ η₂`. -/
theorem wedge1_two_apply (η₁ η₂ : FormC2 1) (u w : C2) :
    wedge1 η₁ η₂ ![u, w] = η₁ ![u] * η₂ ![w] - η₁ ![w] * η₂ ![u] := by
  rw [wedge1_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
  have hu : (Fin.removeNth (0 : Fin 2) ![u, w]) = ![w] := by
    ext i; fin_cases i; rfl
  have hw : (Fin.removeNth (1 : Fin 2) ![u, w]) = ![u] := by
    ext i; fin_cases i; rfl
  rw [hu, hw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Three-vector evaluation helper for `wedge1 η₁ (wedge1 η₂ η₃)`. -/
theorem wedge1_three_apply (η₁ η₂ η₃ : FormC2 1) (u v w : C2) :
    wedge1 η₁ (wedge1 η₂ η₃) ![u, v, w] =
      η₁ ![u] * (η₂ ![v] * η₃ ![w] - η₂ ![w] * η₃ ![v]) -
      η₁ ![v] * (η₂ ![u] * η₃ ![w] - η₂ ![w] * η₃ ![u]) +
      η₁ ![w] * (η₂ ![u] * η₃ ![v] - η₂ ![v] * η₃ ![u]) := by
  rw [wedge1_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_mul,
    Fin.val_one, pow_one, neg_one_mul, Fin.val_two, neg_one_sq]
  have h0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    ext i; fin_cases i <;> rfl
  have h2v : (![u, v, w] : Fin 3 → C2) 2 = w := rfl
  rw [h0, h1, h2, h2v, wedge1_two_apply, wedge1_two_apply, wedge1_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Every complex $1$-form on $\mathbb{C}^2$ decomposes uniquely in `{dz1Form, dz2Form, dzBar1Form,
dzBar2Form}`. -/
theorem eq_complex_basis_1form (ω : FormC2 1) :
    ∃ a₁ a₂ b₁ b₂ : ℂ,
      ω = a₁ • dz1Form + a₂ • dz2Form + b₁ • dzBar1Form + b₂ • dzBar2Form := by
  refine ⟨(ω ![ez1] - Complex.I * ω ![Complex.I • ez1]) / 2,
          (ω ![ez2] - Complex.I * ω ![Complex.I • ez2]) / 2,
          (ω ![ez1] + Complex.I * ω ![Complex.I • ez1]) / 2,
          (ω ![ez2] + Complex.I * ω ![Complex.I • ez2]) / 2, ?_⟩
  have hconj : ∀ w : ℂ, starRingEnd ℂ w = (w.re : ℂ) - Complex.I * (w.im : ℂ) :=
    fun w ↦ by apply Complex.ext <;> simp
  ext v
  have h0 : v = ![v 0] := by ext j; fin_cases j; rfl
  have hlin : ω ![v 0] =
      ((z1 (v 0)).re : ℂ) * ω ![ez1] + ((z1 (v 0)).im : ℂ) * ω ![Complex.I • ez1] +
      ((z2 (v 0)).re : ℂ) * ω ![ez2] + ((z2 (v 0)).im : ℂ) * ω ![Complex.I • ez2] := by
    rw [← oneFormCLM_apply, ← oneFormCLM_apply, ← oneFormCLM_apply,
      ← oneFormCLM_apply, ← oneFormCLM_apply]
    conv_lhs => rw [c2_eq_real_basis (v 0)]
    simp only [map_add, map_smul, Complex.real_smul]
  rw [h0, hlin]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply,
    dzBar2Form_apply, Matrix.cons_val_zero, smul_eq_mul, Complex.star_def, hconj]
  generalize hr1 : (z1 (v 0)).re = r1, hi1 : (z1 (v 0)).im = i1
  generalize hr2 : (z2 (v 0)).re = r2, hi2 : (z2 (v 0)).im = i2
  have hz1 : z1 (v 0) = (r1 : ℂ) + Complex.I * (i1 : ℂ) := by
    rw [← hr1, ← hi1, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
  have hz2 : z2 (v 0) = (r2 : ℂ) + Complex.I * (i2 : ℂ) := by
    rw [← hr2, ← hi2, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
  rw [hz1, hz2]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Linear independence of `{dz1Form, dz2Form, dzBar1Form, dzBar2Form}`: equality of two $1$-forms
in this basis implies equality of all four coefficients. -/
theorem basis_1form_inj {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℂ}
    (h : a₁ • dz1Form + a₂ • dz2Form + b₁ • dzBar1Form + b₂ • dzBar2Form =
         a₁' • dz1Form + a₂' • dz2Form + b₁' • dzBar1Form + b₂' • dzBar2Form) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hev := fun u : C2 ↦ congr_arg (fun ω : FormC2 1 ↦ ω ![u]) h
  have h0 := hev ez1
  have h1 := hev (Complex.I • ez1)
  have h2 := hev ez2
  have h3 := hev (Complex.I • ez2)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex,
    z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero,
    star_one, star_zero, Complex.star_def, Complex.conj_I] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 2 : ℂ) * h0 - (Complex.I / 2) * h1
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 2 : ℂ) * h2 - (Complex.I / 2) * h3
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 2 : ℂ) * h0 + (Complex.I / 2) * h1
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 2 : ℂ) * h2 + (Complex.I / 2) * h3

private lemma basis2Form_eval_basis (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    let ω := c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1
    ω ![ez1, Complex.I • ez1] = -2 * Complex.I * c₁b₁ ∧
    ω ![ez2, Complex.I • ez2] = -2 * Complex.I * c₂b₂ ∧
    ω ![ez1, ez2] = c₁₂ + cb₁₂ + c₁b₂ - c₂b₁ ∧
    ω ![ez1, Complex.I • ez2] =
      Complex.I * c₁₂ - Complex.I * cb₁₂ - Complex.I * c₁b₂ - Complex.I * c₂b₁ ∧
    ω ![Complex.I • ez1, ez2] =
      Complex.I * c₁₂ - Complex.I * cb₁₂ + Complex.I * c₁b₂ + Complex.I * c₂b₁ ∧
    ω ![Complex.I • ez1, Complex.I • ez2] = -c₁₂ - cb₁₂ + c₁b₂ - c₂b₁ := by
  dsimp only
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1_dz2_def, dzBar1_dzBar2_def, dz1_dzBar1_def, dz2_dzBar2_def,
    dz1_dzBar2_def, dz2_dzBar1_def, wedge1_two_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2,
    mul_one, mul_zero, star_one, star_zero, Complex.star_def, Complex.conj_I]
  refine ⟨by ring_nf, by ring_nf, by ring_nf, by ring_nf, by ring_nf, ?_⟩
  ring_nf; simp only [Complex.I_sq]; ring

/-- Linear independence of the six canonical basis $2$-forms
$\{dz_1\wedge dz_2, d\bar{z}_1\wedge d\bar{z}_2, dz_1\wedge d\bar{z}_1,
dz_2\wedge d\bar{z}_2, dz_1\wedge d\bar{z}_2, dz_2\wedge d\bar{z}_1\}$. -/
theorem basis_2form_inj {c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ c₁₂' cb₁₂' c₁b₁' c₂b₂' c₁b₂' c₂b₁' : ℂ}
    (h : c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
         c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1 =
         c₁₂' • dz1_dz2 + cb₁₂' • dzBar1_dzBar2 + c₁b₁' • dz1_dzBar1 +
         c₂b₂' • dz2_dzBar2 + c₁b₂' • dz1_dzBar2 + c₂b₁' • dz2_dzBar1) :
    c₁₂ = c₁₂' ∧ cb₁₂ = cb₁₂' ∧ c₁b₁ = c₁b₁' ∧
    c₂b₂ = c₂b₂' ∧ c₁b₂ = c₁b₂' ∧ c₂b₁ = c₂b₁' := by
  have hev := fun u w : C2 ↦ congr_arg (fun ω : FormC2 2 ↦ ω ![u, w]) h
  have h01 := hev ez1 (Complex.I • ez1)
  have h23 := hev ez2 (Complex.I • ez2)
  have h02 := hev ez1 ez2
  have h03 := hev ez1 (Complex.I • ez2)
  have h12 := hev (Complex.I • ez1) ez2
  have h13 := hev (Complex.I • ez1) (Complex.I • ez2)
  obtain ⟨l01, l23, l02, l03, l12, l13⟩ := basis2Form_eval_basis c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁
  obtain ⟨r01, r23, r02, r03, r12, r13⟩ :=
    basis2Form_eval_basis c₁₂' cb₁₂' c₁b₁' c₂b₂' c₁b₂' c₂b₁'
  rw [l01, r01] at h01
  rw [l23, r23] at h23
  rw [l02, r02] at h02
  rw [l03, r03] at h03
  rw [l12, r12] at h12
  rw [l13, r13] at h13
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 4 : ℂ) * h02 - (Complex.I / 4) * h03 - (Complex.I / 4) * h12 - (1 / 4 : ℂ) * h13
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 4 : ℂ) * h02 + (Complex.I / 4) * h03 + (Complex.I / 4) * h12 - (1 / 4 : ℂ) * h13
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) (Complex.I / 2) * h01
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) (Complex.I / 2) * h23
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (1 / 4 : ℂ) * h02 + (Complex.I / 4) * h03 - (Complex.I / 4) * h12 + (1 / 4 : ℂ) * h13
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      -(1 / 4 : ℂ) * h02 + (Complex.I / 4) * h03 - (Complex.I / 4) * h12 - (1 / 4 : ℂ) * h13

/-- Linear independence of the four canonical basis $3$-forms
$\{dz_1 \wedge dz_2 \wedge d\bar{z}_1, dz_1 \wedge dz_2 \wedge d\bar{z}_2,
dz_1 \wedge d\bar{z}_1 \wedge d\bar{z}_2, dz_2 \wedge d\bar{z}_1 \wedge d\bar{z}_2\}$. -/
theorem basis_3form_inj {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : ℂ}
    (h : a₁ • dz1_dz2_dzBar1 + a₂ • dz1_dz2_dzBar2 +
         b₁ • dz1_dzBar1_dzBar2 + b₂ • dz2_dzBar1_dzBar2 =
         a₁' • dz1_dz2_dzBar1 + a₂' • dz1_dz2_dzBar2 +
         b₁' • dz1_dzBar1_dzBar2 + b₂' • dz2_dzBar1_dzBar2) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hev := fun u v w : C2 ↦ congr_arg (fun ω : FormC2 3 ↦ ω ![u, v, w]) h
  have h012 := hev ez1 (Complex.I • ez1) ez2
  have h013 := hev ez1 (Complex.I • ez1) (Complex.I • ez2)
  have h023 := hev ez1 ez2 (Complex.I • ez2)
  have h123 := hev (Complex.I • ez1) ez2 (Complex.I • ez2)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1_dz2_dzBar1, dz1_dz2_dzBar2, dz1_dzBar1_dzBar2,
    dz2_dzBar1_dzBar2, dz2_dzBar1, dz2_dzBar2, dzBar1_dzBar2, wedge1_three_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul,
    Matrix.cons_val_zero,
    z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero,
    star_one, star_zero, Complex.star_def, Complex.conj_I]
    at h012 h013 h023 h123
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      -(Complex.I / 4) * h012 - (1 / 4 : ℂ) * h013
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (Complex.I / 4) * h023 + (1 / 4 : ℂ) * h123
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (Complex.I / 4) * h012 - (1 / 4 : ℂ) * h013
  · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      -(Complex.I / 4) * h023 + (1 / 4 : ℂ) * h123

end BasisExpansion

/-! ### 3. Exterior Derivative `extDeriv` and Dolbeault Operators `∂` and `∂̄` -/

section ExteriorAndDolbeault

/-- Exterior derivative of a complex-valued function $f : \mathbb{C}^2 \to \mathbb{C}$ times a
constant $k$-form $\varphi \in \Omega^k(\mathbb{C}^2)$:
$d(f\,\varphi) = (\partial_1 f)\,dz_1 \wedge \varphi + (\partial_2 f)\,dz_2 \wedge \varphi +
(\bar{\partial}_1 f)\,d\bar{z}_1 \wedge \varphi +
(\bar{\partial}_2 f)\,d\bar{z}_2 \wedge \varphi$. -/
theorem extDeriv_complex_smul_const {k : ℕ} {f : C2 → ℂ} {z : C2}
    (hf : DifferentiableAt ℝ f z) (φ : FormC2 k) :
    extDeriv (fun y ↦ f y • φ) z =
      del1 f z • wedge1 dz1Form φ + del2 f z • wedge1 dz2Form φ +
      delBar1 f z • wedge1 dzBar1Form φ + delBar2 f z • wedge1 dzBar2Form φ := by
  have hre : DifferentiableAt ℝ (fun y ↦ (f y).re) z :=
    Complex.reCLM.differentiableAt.comp z hf
  have him : DifferentiableAt ℝ (fun y ↦ (f y).im) z :=
    Complex.imCLM.differentiableAt.comp z hf
  have hsplit : (fun y ↦ f y • φ) =
      (fun y ↦ ((f y).re : ℝ) • φ) + (fun y ↦ ((f y).im : ℝ) • (Complex.I • φ)) := by
    ext y v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Complex.real_smul, smul_eq_mul]
    have hri : ((f y).re : ℂ) + Complex.I * ((f y).im : ℂ) = f y := by
      rw [mul_comm Complex.I]; exact Complex.re_add_im _
    calc
      f y * φ v = (((f y).re : ℂ) + Complex.I * ((f y).im : ℂ)) * φ v := by rw [hri]
      _ = ((f y).re : ℂ) * φ v + ((f y).im : ℂ) * (Complex.I * φ v) := by ring
  rw [hsplit]
  change extDeriv (fun y ↦ ((f y).re : ℝ) • φ + ((f y).im : ℝ) • (Complex.I • φ)) z = _
  rw [extDeriv_fun_add (hre.smul_const φ) (him.smul_const (Complex.I • φ)),
    extDeriv_fun_smul_const hre φ, extDeriv_fun_smul_const him (Complex.I • φ)]
  have hconj : ∀ w : ℂ, starRingEnd ℂ w = (w.re : ℂ) - Complex.I * (w.im : ℂ) :=
    fun w ↦ by apply Complex.ext <;> simp
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    wedgeCovector_apply, wedge1_apply, smul_eq_mul,
    Complex.real_smul, dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply,
    Complex.star_def, Matrix.cons_val_zero, hconj,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    del1_eq, del2_eq, delBar1_eq, delBar2_eq,
    dx0Op_apply, dx1Op_apply, dx2Op_apply, dx3Op_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : v i = (z1 (v i)).re • ez1 + (z1 (v i)).im • (Complex.I • ez1) +
      (z2 (v i)).re • ez2 + (z2 (v i)).im • (Complex.I • ez2) := c2_eq_real_basis (v i)
  have hfre : fderiv ℝ (fun y ↦ (f y).re) z (v i) = (fderiv ℝ f z (v i)).re := by
    have hc : HasFDerivAt (fun y ↦ (f y).re) (Complex.reCLM.comp (fderiv ℝ f z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hfim : fderiv ℝ (fun y ↦ (f y).im) z (v i) = (fderiv ℝ f z (v i)).im := by
    have hc : HasFDerivAt (fun y ↦ (f y).im) (Complex.imCLM.comp (fderiv ℝ f z)) z :=
      Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
    rw [hc.fderiv]; rfl
  have hfvi : fderiv ℝ f z (v i) =
      ((z1 (v i)).re : ℂ) * fderiv ℝ f z ez1 +
      ((z1 (v i)).im : ℂ) * fderiv ℝ f z (Complex.I • ez1) +
      ((z2 (v i)).re : ℂ) * fderiv ℝ f z ez2 +
      ((z2 (v i)).im : ℂ) * fderiv ℝ f z (Complex.I • ez2) := by
    conv_lhs => rw [hvi]
    simp only [map_add, map_smul, Complex.real_smul]
  rw [hfre, hfim]
  have hreim : ((fderiv ℝ f z (v i)).re : ℂ) + Complex.I * ((fderiv ℝ f z (v i)).im : ℂ) =
      fderiv ℝ f z (v i) := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im _
  calc
    (-1 : ℂ) ^ (i : ℕ) * (((fderiv ℝ f z (v i)).re : ℂ) * φ (i.removeNth v)) +
        (-1 : ℂ) ^ (i : ℕ) * (((fderiv ℝ f z (v i)).im : ℂ) * (Complex.I * φ (i.removeNth v))) =
      (-1 : ℂ) ^ (i : ℕ) * fderiv ℝ f z (v i) * φ (i.removeNth v) := by
        linear_combination (-1 : ℂ) ^ (i : ℕ) * φ (i.removeNth v) * hreim
    _ = _ := by
        rw [hfvi]
        generalize hr1 : (z1 (v i)).re = r1, hi1 : (z1 (v i)).im = i1
        generalize hr2 : (z2 (v i)).re = r2, hi2 : (z2 (v i)).im = i2
        have hz1 : z1 (v i) = (r1 : ℂ) + Complex.I * (i1 : ℂ) := by
          rw [← hr1, ← hi1, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
        have hz2 : z2 (v i) = (r2 : ℂ) + Complex.I * (i2 : ℂ) := by
          rw [← hr2, ← hi2, mul_comm Complex.I]; exact (Complex.re_add_im _).symm
        rw [hz1, hz2]
        ring_nf
        simp only [Complex.I_sq]
        ring

/-- Dolbeault operator $\partial : \Omega^0(\mathbb{C}^2) \to \Omega^{1,0}(\mathbb{C}^2)$,
$\partial f = (\partial_1 f)\,dz_1 + (\partial_2 f)\,dz_2$. -/
def delOp0 (f : C2 → ℂ) : FormFieldC2 1 := fun z ↦
  del1 f z • dz1Form + del2 f z • dz2Form

theorem delOp0_apply (f : C2 → ℂ) (z : C2) :
    delOp0 f z = del1 f z • dz1Form + del2 f z • dz2Form := rfl

/-- Dolbeault operator $\bar{\partial} : \Omega^0(\mathbb{C}^2) \to \Omega^{0,1}(\mathbb{C}^2)$,
$\bar{\partial} f = (\bar{\partial}_1 f)\,d\bar{z}_1 + (\bar{\partial}_2 f)\,d\bar{z}_2$. -/
def delBarOp0 (f : C2 → ℂ) : FormFieldC2 1 := fun z ↦
  delBar1 f z • dzBar1Form + delBar2 f z • dzBar2Form

theorem delBarOp0_apply (f : C2 → ℂ) (z : C2) :
    delBarOp0 f z = delBar1 f z • dzBar1Form + delBar2 f z • dzBar2Form := rfl

/-- Exterior derivative of a $0$-form decomposes as $df = \partial f + \bar{\partial} f$. -/
theorem extDeriv_zeroForm_eq_del_add_delBar {f : C2 → ℂ} {z : C2} (hf : DifferentiableAt ℝ f z) :
    extDeriv (fun y ↦ constZeroForm (f y)) z = delOp0 f z + delBarOp0 f z := by
  have hfun : (fun y ↦ constZeroForm (f y)) = fun y ↦ f y • constZeroForm 1 := by
    ext y v; simp
  have hw : ∀ η : FormC2 1, wedge1 η (constZeroForm 1) = η := by
    intro η; ext v
    have hv : v = ![v 0] := by ext j; fin_cases j; rfl
    rw [hv]; simp
  rw [hfun, extDeriv_complex_smul_const hf (constZeroForm 1), hw, hw, hw, hw, delOp0, delBarOp0]
  ext v; simp only [ContinuousAlternatingMap.add_apply]; ring

/-- If $f$ is holomorphic, then $\bar{\partial} f = 0$ (Section 2.1). -/
theorem delBarOp0_eq_zero_of_holomorphic {f : C2 → ℂ} (hf : IsHolomorphicC2 f) :
    delBarOp0 f = 0 := by
  ext z v
  simp [delBarOp0, hf.2.1, hf.2.2]

theorem wedge1_unit (η : FormC2 1) : wedge1 η (constZeroForm 1) = η := by
  ext v
  have hv : v = ![v 0] := by ext j; fin_cases j; rfl
  rw [hv]; simp

theorem wedge1_self_one (η : FormC2 1) : wedge1 η η = 0 := by
  have h := wedge1_self η (constZeroForm 1)
  rwa [wedge1_unit] at h

theorem wedge1_swap_one (η₁ η₂ : FormC2 1) : wedge1 η₁ η₂ = -wedge1 η₂ η₁ := by
  have h := wedge1_wedge1_swap η₁ η₂ (constZeroForm 1)
  rwa [wedge1_unit, wedge1_unit] at h

private theorem wedge1_neg_right (η : FormC2 1) {k : ℕ} (ω : FormC2 k) :
    wedge1 η (-ω) = -wedge1 η ω := by
  ext v; simp [wedge1]; ring

@[simp] theorem wedge1_dz1_dz12 : wedge1 dz1Form dz1_dz2 = 0 := wedge1_self _ _
@[simp] theorem wedge1_dz1_dz1b1 : wedge1 dz1Form dz1_dzBar1 = 0 := wedge1_self _ _
@[simp] theorem wedge1_dz1_dz1b2 : wedge1 dz1Form dz1_dzBar2 = 0 := wedge1_self _ _
@[simp] theorem wedge1_dz1_dz2b1 : wedge1 dz1Form dz2_dzBar1 = dz1_dz2_dzBar1 := rfl
@[simp] theorem wedge1_dz1_dz2b2 : wedge1 dz1Form dz2_dzBar2 = dz1_dz2_dzBar2 := rfl
@[simp] theorem wedge1_dz1_dzb1b2 : wedge1 dz1Form dzBar1_dzBar2 = dz1_dzBar1_dzBar2 := rfl

@[simp] theorem wedge1_dz2_dz12 : wedge1 dz2Form dz1_dz2 = 0 := by
  rw [dz1_dz2_def, wedge1_wedge1_swap dz2Form dz1Form dz2Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]
@[simp] theorem wedge1_dz2_dz1b1 : wedge1 dz2Form dz1_dzBar1 = -dz1_dz2_dzBar1 :=
  wedge1_wedge1_swap _ _ _
@[simp] theorem wedge1_dz2_dz1b2 : wedge1 dz2Form dz1_dzBar2 = -dz1_dz2_dzBar2 :=
  wedge1_wedge1_swap _ _ _
@[simp] theorem wedge1_dz2_dz2b1 : wedge1 dz2Form dz2_dzBar1 = 0 := wedge1_self _ _
@[simp] theorem wedge1_dz2_dz2b2 : wedge1 dz2Form dz2_dzBar2 = 0 := wedge1_self _ _
@[simp] theorem wedge1_dz2_dzb1b2 : wedge1 dz2Form dzBar1_dzBar2 = dz2_dzBar1_dzBar2 := rfl

@[simp] theorem wedge1_dzb1_dz12 : wedge1 dzBar1Form dz1_dz2 = dz1_dz2_dzBar1 := by
  rw [dz1_dz2_def, wedge1_wedge1_swap dzBar1Form dz1Form dz2Form,
    wedge1_swap_one dzBar1Form dz2Form, wedge1_neg_right, neg_neg]
  rfl
@[simp] theorem wedge1_dzb1_dz1b1 : wedge1 dzBar1Form dz1_dzBar1 = 0 := by
  rw [dz1_dzBar1_def, wedge1_wedge1_swap dzBar1Form dz1Form dzBar1Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]
@[simp] theorem wedge1_dzb1_dz1b2 : wedge1 dzBar1Form dz1_dzBar2 = -dz1_dzBar1_dzBar2 :=
  wedge1_wedge1_swap _ _ _
@[simp] theorem wedge1_dzb1_dz2b1 : wedge1 dzBar1Form dz2_dzBar1 = 0 := by
  rw [dz2_dzBar1_def, wedge1_wedge1_swap dzBar1Form dz2Form dzBar1Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]
@[simp] theorem wedge1_dzb1_dz2b2 : wedge1 dzBar1Form dz2_dzBar2 = -dz2_dzBar1_dzBar2 :=
  wedge1_wedge1_swap _ _ _
@[simp] theorem wedge1_dzb1_dzb1b2 : wedge1 dzBar1Form dzBar1_dzBar2 = 0 := wedge1_self _ _

@[simp] theorem wedge1_dzb2_dz12 : wedge1 dzBar2Form dz1_dz2 = dz1_dz2_dzBar2 := by
  rw [dz1_dz2_def, wedge1_wedge1_swap dzBar2Form dz1Form dz2Form,
    wedge1_swap_one dzBar2Form dz2Form, wedge1_neg_right, neg_neg]
  rfl
@[simp] theorem wedge1_dzb2_dz1b1 : wedge1 dzBar2Form dz1_dzBar1 = dz1_dzBar1_dzBar2 := by
  rw [dz1_dzBar1_def, wedge1_wedge1_swap dzBar2Form dz1Form dzBar1Form,
    wedge1_swap_one dzBar2Form dzBar1Form, wedge1_neg_right, neg_neg]
  rfl
@[simp] theorem wedge1_dzb2_dz1b2 : wedge1 dzBar2Form dz1_dzBar2 = 0 := by
  rw [dz1_dzBar2_def, wedge1_wedge1_swap dzBar2Form dz1Form dzBar2Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]
@[simp] theorem wedge1_dzb2_dz2b1 : wedge1 dzBar2Form dz2_dzBar1 = dz2_dzBar1_dzBar2 := by
  rw [dz2_dzBar1_def, wedge1_wedge1_swap dzBar2Form dz2Form dzBar1Form,
    wedge1_swap_one dzBar2Form dzBar1Form, wedge1_neg_right, neg_neg]
  rfl
@[simp] theorem wedge1_dzb2_dz2b2 : wedge1 dzBar2Form dz2_dzBar2 = 0 := by
  rw [dz2_dzBar2_def, wedge1_wedge1_swap dzBar2Form dz2Form dzBar2Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]
@[simp] theorem wedge1_dzb2_dzb1b2 : wedge1 dzBar2Form dzBar1_dzBar2 = 0 := by
  rw [dzBar1_dzBar2_def, wedge1_wedge1_swap dzBar2Form dzBar1Form dzBar2Form, wedge1_self_one,
    wedge1_zero_right, neg_zero]

end ExteriorAndDolbeault

/-! ### 4. Euclidean & Minkowski Hodge Star Operators and Self-Duality (Section 2.2–2.3) -/

section HodgeStarAndDuality

/-- Euclidean Hodge star $\star_{\mathrm{Eucl}} : \Omega^1(\mathbb{C}^2) \to \Omega^3(\mathbb{C}^2)$
(Example 2.8):
$\star dz_1 = \frac{1}{2} dz_1 \wedge dz_2 \wedge d\bar{z}_2$,
$\star dz_2 = -\frac{1}{2} dz_1 \wedge dz_2 \wedge d\bar{z}_1$,
$\star d\bar{z}_1 = \frac{1}{2} dz_2 \wedge d\bar{z}_1 \wedge d\bar{z}_2$,
$\star d\bar{z}_2 = -\frac{1}{2} dz_1 \wedge d\bar{z}_1 \wedge d\bar{z}_2$. -/
def hodgeEucl1 (ω : FormC2 1) : FormC2 3 :=
  let a₁ := (ω ![ez1] - Complex.I * ω ![Complex.I • ez1]) / 2
  let a₂ := (ω ![ez2] - Complex.I * ω ![Complex.I • ez2]) / 2
  let b₁ := (ω ![ez1] + Complex.I * ω ![Complex.I • ez1]) / 2
  let b₂ := (ω ![ez2] + Complex.I * ω ![Complex.I • ez2]) / 2
  ((1 / 2 : ℂ) * a₁) • dz1_dz2_dzBar2 - ((1 / 2 : ℂ) * a₂) • dz1_dz2_dzBar1 +
  ((1 / 2 : ℂ) * b₁) • dz2_dzBar1_dzBar2 - ((1 / 2 : ℂ) * b₂) • dz1_dzBar1_dzBar2

theorem hodgeEucl1_basis (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeEucl1 (a₁ • dz1Form + a₂ • dz2Form + b₁ • dzBar1Form + b₂ • dzBar2Form) =
      ((1 / 2 : ℂ) * a₁) • dz1_dz2_dzBar2 - ((1 / 2 : ℂ) * a₂) • dz1_dz2_dzBar1 +
      ((1 / 2 : ℂ) * b₁) • dz2_dzBar1_dzBar2 - ((1 / 2 : ℂ) * b₂) • dz1_dzBar1_dzBar2 := by
  dsimp only [hodgeEucl1]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1Form_apply, dz2Form_apply, dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul,
    Matrix.cons_val_zero, z1_smul_complex, z2_smul_complex,
    z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero, star_one, star_zero,
    Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Euclidean Hodge star $\star_{\mathrm{Eucl}} : \Omega^2(\mathbb{C}^2) \to \Omega^2(\mathbb{C}^2)$
(Example 2.8, eqs. at line 257–262):
$\star(dz_1\wedge d\bar{z}_1) = dz_2\wedge d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_2) = dz_1\wedge d\bar{z}_1$,
$\star(dz_1\wedge d\bar{z}_2) = -dz_1\wedge d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_1) = -dz_2\wedge d\bar{z}_1$,
$\star(dz_1\wedge dz_2) = dz_1\wedge dz_2$,
$\star(d\bar{z}_1\wedge d\bar{z}_2) = d\bar{z}_1\wedge d\bar{z}_2$. -/
def hodgeEucl2 (ω : FormC2 2) : FormC2 2 :=
  let c₁₂ := (ω ![ez1, ez2] - Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let cb₁₂ := (ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] +
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let c₁b₁ := (Complex.I / 2) * ω ![ez1, Complex.I • ez1]
  let c₂b₂ := (Complex.I / 2) * ω ![ez2, Complex.I • ez2]
  let c₁b₂ := (ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] + ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let c₂b₁ := (-ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
  c₁b₁ • dz2_dzBar2 - c₁b₂ • dz1_dzBar2 - c₂b₁ • dz2_dzBar1

theorem hodgeEucl2_basis (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    hodgeEucl2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) =
    c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
    c₁b₁ • dz2_dzBar2 - c₁b₂ • dz1_dzBar2 - c₂b₁ • dz2_dzBar1 := by
  dsimp only [hodgeEucl2]
  obtain ⟨h01, h23, h02, h03, h12, h13⟩ := basis2Form_eval_basis c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁
  rw [h01, h23, h02, h03, h12, h13]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Involution property $\star_{\mathrm{Eucl}}^2 \omega = \omega$ on basis-expanded $2$-forms
(Section 2.3.1). -/
theorem hodgeEucl2_hodgeEucl2_basis (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    hodgeEucl2 (hodgeEucl2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1)) =
    c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
    c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1 := by
  rw [hodgeEucl2_basis]
  have heq : c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 - c₁b₂ • dz1_dzBar2 - c₂b₁ • dz2_dzBar1 =
      c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 + (-c₁b₂) • dz1_dzBar2 + (-c₂b₁) • dz2_dzBar1 := by module
  rw [heq, hodgeEucl2_basis]
  module

/-- Euclidean Hodge star $\star_{\mathrm{Eucl}} : \Omega^3(\mathbb{C}^2) \to \Omega^1(\mathbb{C}^2)$
(Example 2.8, eqs. at line 266–269):
$\star(dz_1\wedge dz_2\wedge d\bar{z}_1) = 2\,dz_2$,
$\star(dz_1\wedge dz_2\wedge d\bar{z}_2) = -2\,dz_1$,
$\star(dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2) = 2\,d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2) = -2\,d\bar{z}_1$. -/
def hodgeEucl3 (ω : FormC2 3) : FormC2 1 :=
  let a₁ := -(Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
    (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
  let a₂ := (Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
    (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
  let b₁ := (Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
    (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
  let b₂ := -(Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
    (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
  (-2 * a₂) • dz1Form + (2 * a₁) • dz2Form + (-2 * b₂) • dzBar1Form + (2 * b₁) • dzBar2Form

/-- Definitional unfolding for `hodgeEucl3`. -/
theorem hodgeEucl3_def (ω : FormC2 3) :
    hodgeEucl3 ω =
      let a₁ := -(Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
        (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
      let a₂ := (Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
        (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
      let b₁ := (Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
        (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
      let b₂ := -(Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
        (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
      (-2 * a₂) • dz1Form + (2 * a₁) • dz2Form + (-2 * b₂) • dzBar1Form + (2 * b₁) • dzBar2Form :=
  rfl

theorem hodgeEucl3_basis (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeEucl3 (a₁ • dz1_dz2_dzBar1 + a₂ • dz1_dz2_dzBar2 +
      b₁ • dz1_dzBar1_dzBar2 + b₂ • dz2_dzBar1_dzBar2) =
    (-2 * a₂) • dz1Form + (2 * a₁) • dz2Form + (-2 * b₂) • dzBar1Form + (2 * b₁) • dzBar2Form := by
  dsimp only [hodgeEucl3]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1_dz2_dzBar1, dz1_dz2_dzBar2, dz1_dzBar1_dzBar2, dz2_dzBar1_dzBar2,
    dz2_dzBar1, dz2_dzBar2, dzBar1_dzBar2, wedge1_three_apply, dz1Form_apply, dz2Form_apply,
    dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul, Matrix.cons_val_zero,
    z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero,
    star_one, star_zero, Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Euclidean Hodge star $\star_{\mathrm{Eucl}} : \Omega^4(\mathbb{C}^2) \to
\Omega^0(\mathbb{C}^2)$ satisfying $\star(dz_1\wedge dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2) = 4$
(Example 2.8, line 273). -/
def hodgeEucl4 (ω : FormC2 4) : ℂ :=
  ω ![ez1, Complex.I • ez1, ez2, Complex.I • ez2]

theorem hodgeEucl4_apply (ω : FormC2 4) :
    hodgeEucl4 ω = ω ![ez1, Complex.I • ez1, ez2, Complex.I • ez2] := rfl

/-- Minkowski Hodge star $\star_{\mathrm{Mink}} : \Omega^2(\mathbb{C}^2) \to \Omega^2(\mathbb{C}^2)$
(Example 2.9, line 293):
$\star(dz_1\wedge dz_2) = -dz_2\wedge d\bar{z}_1$,
$\star(dz_1\wedge d\bar{z}_2) = -d\bar{z}_1\wedge d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_1) = dz_1\wedge dz_2$,
$\star(d\bar{z}_1\wedge d\bar{z}_2) = dz_1\wedge d\bar{z}_2$,
$\star(dz_1\wedge d\bar{z}_1) = -dz_2\wedge d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_2) = dz_1\wedge d\bar{z}_1$. -/
def hodgeMink2 (ω : FormC2 2) : FormC2 2 :=
  let c₁₂ := (ω ![ez1, ez2] - Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let cb₁₂ := (ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] +
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let c₁b₁ := (Complex.I / 2) * ω ![ez1, Complex.I • ez1]
  let c₂b₂ := (Complex.I / 2) * ω ![ez2, Complex.I • ez2]
  let c₁b₂ := (ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] + ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  let c₂b₁ := (-ω ![ez1, ez2] + Complex.I * ω ![ez1, Complex.I • ez2] -
    Complex.I * ω ![Complex.I • ez1, ez2] - ω ![Complex.I • ez1, Complex.I • ez2]) / 4
  c₂b₁ • dz1_dz2 + (-c₁b₂) • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
  (-c₁b₁) • dz2_dzBar2 + cb₁₂ • dz1_dzBar2 + (-c₁₂) • dz2_dzBar1

theorem hodgeMink2_basis (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    hodgeMink2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) =
    c₂b₁ • dz1_dz2 + (-c₁b₂) • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
    (-c₁b₁) • dz2_dzBar2 + cb₁₂ • dz1_dzBar2 + (-c₁₂) • dz2_dzBar1 := by
  dsimp only [hodgeMink2]
  obtain ⟨h01, h23, h02, h03, h12, h13⟩ := basis2Form_eval_basis c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁
  rw [h01, h23, h02, h03, h12, h13]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/-- Square of Minkowski Hodge star on $2$-forms: $\star_{\mathrm{Mink}}^2 \omega = -\omega$
(Section 2.3.2). -/
theorem hodgeMink2_hodgeMink2_basis (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    hodgeMink2 (hodgeMink2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1)) =
    -(c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) := by
  rw [hodgeMink2_basis, hodgeMink2_basis]
  module

/-- Minkowski Hodge star $\star_{\mathrm{Mink}} : \Omega^3(\mathbb{C}^2) \to \Omega^1(\mathbb{C}^2)$
(Example 2.9, eqs. at line 297–299):
$\star(dz_1\wedge dz_2\wedge d\bar{z}_1) = 2\,dz_2$,
$\star(dz_1\wedge dz_2\wedge d\bar{z}_2) = 2\,d\bar{z}_1$,
$\star(dz_1\wedge d\bar{z}_1\wedge d\bar{z}_2) = 2\,d\bar{z}_2$,
$\star(dz_2\wedge d\bar{z}_1\wedge d\bar{z}_2) = 2\,dz_1$. -/
def hodgeMink3 (ω : FormC2 3) : FormC2 1 :=
  let a₁ := -(Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
    (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
  let a₂ := (Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
    (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
  let b₁ := (Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
    (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
  let b₂ := -(Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
    (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
  (2 * b₂) • dz1Form + (2 * a₁) • dz2Form + (2 * a₂) • dzBar1Form + (2 * b₁) • dzBar2Form

/-- Definitional unfolding for `hodgeMink3`. -/
theorem hodgeMink3_def (ω : FormC2 3) :
    hodgeMink3 ω =
      let a₁ := -(Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
        (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
      let a₂ := (Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
        (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
      let b₁ := (Complex.I / 4) * ω ![ez1, Complex.I • ez1, ez2] -
        (1 / 4 : ℂ) * ω ![ez1, Complex.I • ez1, Complex.I • ez2]
      let b₂ := -(Complex.I / 4) * ω ![ez1, ez2, Complex.I • ez2] +
        (1 / 4 : ℂ) * ω ![Complex.I • ez1, ez2, Complex.I • ez2]
      (2 * b₂) • dz1Form + (2 * a₁) • dz2Form + (2 * a₂) • dzBar1Form + (2 * b₁) • dzBar2Form :=
  rfl

theorem hodgeMink3_basis (a₁ a₂ b₁ b₂ : ℂ) :
    hodgeMink3 (a₁ • dz1_dz2_dzBar1 + a₂ • dz1_dz2_dzBar2 +
      b₁ • dz1_dzBar1_dzBar2 + b₂ • dz2_dzBar1_dzBar2) =
    (2 * b₂) • dz1Form + (2 * a₁) • dz2Form + (2 * a₂) • dzBar1Form + (2 * b₁) • dzBar2Form := by
  dsimp only [hodgeMink3]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    dz1_dz2_dzBar1, dz1_dz2_dzBar2, dz1_dzBar1_dzBar2, dz2_dzBar1_dzBar2,
    dz2_dzBar1, dz2_dzBar2, dzBar1_dzBar2, wedge1_three_apply, dz1Form_apply, dz2Form_apply,
    dzBar1Form_apply, dzBar2Form_apply, smul_eq_mul, Matrix.cons_val_zero,
    z1_smul_complex, z2_smul_complex, z1_ez1, z1_ez2, z2_ez1, z2_ez2, mul_one, mul_zero,
    star_one, star_zero, Complex.star_def, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

@[simp] theorem hodgeEucl1_zero : hodgeEucl1 0 = 0 := by
  ext v; simp [hodgeEucl1]
@[simp] theorem hodgeEucl2_zero : hodgeEucl2 0 = 0 := by
  ext v; simp [hodgeEucl2]
@[simp] theorem hodgeEucl3_zero : hodgeEucl3 0 = 0 := by
  ext v; simp [hodgeEucl3]
@[simp] theorem hodgeEucl4_zero : hodgeEucl4 0 = 0 := by
  simp [hodgeEucl4]
@[simp] theorem hodgeMink2_zero : hodgeMink2 0 = 0 := by
  ext v; simp [hodgeMink2]
@[simp] theorem hodgeMink3_zero : hodgeMink3 0 = 0 := by
  ext v; simp [hodgeMink3]

/-- **Definition 2.10** (Euclidean self-duality): $\star_{\mathrm{Eucl}} \omega = \omega$. -/
def IsEuclSelfDual2 (ω : FormC2 2) : Prop :=
  hodgeEucl2 ω = ω

/-- **Definition 2.10** (Euclidean anti-self-duality): $\star_{\mathrm{Eucl}} \omega = -\omega$. -/
def IsEuclAntiSelfDual2 (ω : FormC2 2) : Prop :=
  hodgeEucl2 ω = -ω

/-- **Section 2.3.2** (Minkowski self-duality, eigenvalue $+i$):
$\star_{\mathrm{Mink}} \omega = i\,\omega$. -/
def IsMinkSelfDual2 (ω : FormC2 2) : Prop :=
  hodgeMink2 ω = Complex.I • ω

/-- **Section 2.3.2** (Minkowski anti-self-duality, eigenvalue $-i$):
$\star_{\mathrm{Mink}} \omega = -i\,\omega$. -/
def IsMinkAntiSelfDual2 (ω : FormC2 2) : Prop :=
  hodgeMink2 ω = (-Complex.I) • ω

theorem isEuclSelfDual2_iff (ω : FormC2 2) : IsEuclSelfDual2 ω ↔ hodgeEucl2 ω = ω := Iff.rfl
theorem isEuclAntiSelfDual2_iff (ω : FormC2 2) :
    IsEuclAntiSelfDual2 ω ↔ hodgeEucl2 ω = -ω := Iff.rfl
theorem isMinkSelfDual2_iff (ω : FormC2 2) :
    IsMinkSelfDual2 ω ↔ hodgeMink2 ω = Complex.I • ω := Iff.rfl
theorem isMinkAntiSelfDual2_iff (ω : FormC2 2) :
    IsMinkAntiSelfDual2 ω ↔ hodgeMink2 ω = (-Complex.I) • ω := Iff.rfl

/-- Component characterization of Euclidean self-duality (Eq. (2.3), `\label{eq:2.5}`):
$\omega \in \Omega^2_+$ iff $c_{1\bar{1}} = c_{2\bar{2}}$ and $c_{1\bar{2}} = c_{2\bar{1}} = 0$. -/
theorem isEuclSelfDual2_basis_iff (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    IsEuclSelfDual2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) ↔
    c₁b₁ = c₂b₂ ∧ c₁b₂ = 0 ∧ c₂b₁ = 0 := by
  unfold IsEuclSelfDual2
  rw [hodgeEucl2_basis]
  have heq : c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 - c₁b₂ • dz1_dzBar2 - c₂b₁ • dz2_dzBar1 =
      c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 + (-c₁b₂) • dz1_dzBar2 + (-c₂b₁) • dz2_dzBar1 := by module
  rw [heq]
  constructor
  · intro h
    obtain ⟨_, _, h1, _, h3, h4⟩ := basis_2form_inj h
    refine ⟨h1.symm, ?_, ?_⟩
    · linear_combination -(1 / 2 : ℂ) * h3
    · linear_combination -(1 / 2 : ℂ) * h4
  · rintro ⟨h1, h3, h4⟩
    subst h1 h3 h4
    simp

/-- Component characterization of Euclidean anti-self-duality (Eq. (2.3), `\label{eq:2.5}`):
$\omega \in \Omega^2_-$ iff $c_{12} = c_{\bar{1}\bar{2}} = 0$ and $c_{1\bar{1}} + c_{2\bar{2}} = 0$.
-/
theorem isEuclAntiSelfDual2_basis_iff (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    IsEuclAntiSelfDual2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) ↔
    c₁₂ = 0 ∧ cb₁₂ = 0 ∧ c₁b₁ + c₂b₂ = 0 := by
  unfold IsEuclAntiSelfDual2
  rw [hodgeEucl2_basis]
  have heq1 : c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 - c₁b₂ • dz1_dzBar2 - c₂b₁ • dz2_dzBar1 =
      c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₂b₂ • dz1_dzBar1 +
      c₁b₁ • dz2_dzBar2 + (-c₁b₂) • dz1_dzBar2 + (-c₂b₁) • dz2_dzBar1 := by module
  have heq2 : -(c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) =
      (-c₁₂) • dz1_dz2 + (-cb₁₂) • dzBar1_dzBar2 + (-c₁b₁) • dz1_dzBar1 +
      (-c₂b₂) • dz2_dzBar2 + (-c₁b₂) • dz1_dzBar2 + (-c₂b₁) • dz2_dzBar1 := by module
  rw [heq1, heq2]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, _, _, _⟩ := basis_2form_inj h
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * h1
    · linear_combination (1 / 2 : ℂ) * h2
    · linear_combination h3
  · rintro ⟨h1, h2, h3⟩
    have hc2 : c₂b₂ = -c₁b₁ := eq_neg_of_add_eq_zero_right h3
    subst h1 h2 hc2
    module

/-- Component characterization of Minkowski self-duality (Section 2.3.2, eigenvalue $+i$):
$\star_{\mathrm{Mink}} \omega = i\omega$ iff
$c_{2\bar{1}} = i c_{12}$, $c_{2\bar{2}} = i c_{1\bar{1}}$, and
$c_{\bar{1}\bar{2}} = i c_{1\bar{2}}$. -/
theorem isMinkSelfDual2_basis_iff (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    IsMinkSelfDual2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) ↔
    c₂b₁ = Complex.I * c₁₂ ∧ c₂b₂ = Complex.I * c₁b₁ ∧ cb₁₂ = Complex.I * c₁b₂ := by
  unfold IsMinkSelfDual2
  rw [hodgeMink2_basis]
  have heq : Complex.I • (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) =
      (Complex.I * c₁₂) • dz1_dz2 + (Complex.I * cb₁₂) • dzBar1_dzBar2 +
      (Complex.I * c₁b₁) • dz1_dzBar1 + (Complex.I * c₂b₂) • dz2_dzBar2 +
      (Complex.I * c₁b₂) • dz1_dzBar2 + (Complex.I * c₂b₁) • dz2_dzBar1 := by module
  rw [heq]
  constructor
  · intro h
    obtain ⟨h1, _, h3, _, h5, _⟩ := basis_2form_inj h
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩
    subst h1 h3 h5
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Component characterization of Minkowski anti-self-duality (Section 2.3.2, eigenvalue $-i$):
$\star_{\mathrm{Mink}} \omega = -i\omega$ iff
$c_{2\bar{1}} = -i c_{12}$, $c_{2\bar{2}} = -i c_{1\bar{1}}$, and
$c_{\bar{1}\bar{2}} = -i c_{1\bar{2}}$. -/
theorem isMinkAntiSelfDual2_basis_iff (c₁₂ cb₁₂ c₁b₁ c₂b₂ c₁b₂ c₂b₁ : ℂ) :
    IsMinkAntiSelfDual2 (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) ↔
    c₂b₁ = -Complex.I * c₁₂ ∧ c₂b₂ = -Complex.I * c₁b₁ ∧ cb₁₂ = -Complex.I * c₁b₂ := by
  unfold IsMinkAntiSelfDual2
  rw [hodgeMink2_basis]
  have heq : (-Complex.I) • (c₁₂ • dz1_dz2 + cb₁₂ • dzBar1_dzBar2 + c₁b₁ • dz1_dzBar1 +
      c₂b₂ • dz2_dzBar2 + c₁b₂ • dz1_dzBar2 + c₂b₁ • dz2_dzBar1) =
      (-Complex.I * c₁₂) • dz1_dz2 + (-Complex.I * cb₁₂) • dzBar1_dzBar2 +
      (-Complex.I * c₁b₁) • dz1_dzBar1 + (-Complex.I * c₂b₂) • dz2_dzBar2 +
      (-Complex.I * c₁b₂) • dz1_dzBar2 + (-Complex.I * c₂b₁) • dz2_dzBar1 := by module
  rw [heq]
  constructor
  · intro h
    obtain ⟨h1, _, h3, _, h5, _⟩ := basis_2form_inj h
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩
    subst h1 h3 h5
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring

end HodgeStarAndDuality

end

end Papers.arxiv_2101_09534
