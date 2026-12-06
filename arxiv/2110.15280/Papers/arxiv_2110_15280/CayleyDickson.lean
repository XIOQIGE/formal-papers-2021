module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Younus Bhat and Aamir Hamid Dar, "Quaternion Offset Linear Canonical Transform in One
dimensional Setting", arXiv:2110.15280 (v1), https://arxiv.org/abs/2110.15280. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Quaternions, Cayley–Dickson Decomposition, and Quaternion $L^p(\mathbb{R}, \mathbb{H})$ Spaces

This module formalizes the quaternionic algebraic and function-space preliminaries of
M. Y. Bhat and A. H. Dar, *"Quaternion Offset Linear Canonical Transform in One dimensional
Setting"* (`arXiv:2110.15280v1`, Section 2):

1. **Hamilton's imaginary units and complex slices**: Standard imaginary units
   `quatE1`, `quatE2`, `quatE3` in `ℍ = Quaternion ℝ` satisfying Hamilton's multiplication rules
   ($e_1 e_2 = -e_2 e_1 = e_3$, $e_2 e_3 = -e_3 e_2 = e_1$, $e_3 e_1 = -e_1 e_3 = e_2$, and
   $e_1^2 = e_2^2 = e_3^2 = -1$, correcting the omitted minus sign in Section 2 of the preprint),
   together with the isometric unital $*$-algebra slice embeddings `quatSlice1` ($\mathbb{C}_{e_1}$)
   and `quatSlice2` ($\mathbb{C}_{e_2}$).
2. **Cayley–Dickson $(1, e_2)$ and kernel-slice $(1, e_1)$ splittings**: The continuous
   $\mathbb{R}$-linear equivalences `cayleyDicksonCLE : (ℂ × ℂ) ≃L[ℝ] ℍ`
   ($(z_1, z_2) \mapsto \iota_{e_1}(z_1) + e_2 \iota_{e_1}(z_2)$) and
   `kernelSliceCLE : (ℂ × ℂ) ≃L[ℝ] ℍ`
   ($(w_1, w_2) \mapsto \iota_{e_2}(w_1) + e_1 \iota_{e_2}(w_2)$), together with Cayley–Dickson
   multiplication, conjugation, modulus, and inverse formulas.
3. **Quaternion Bochner integrals, $L^p(\mathbb{R}, \mathbb{H})$, and inner product**: Componentwise
   Bochner integration, `Integrable` and `MemLp · 2` equivalences, `Lp ℍ 2 volume` splitting
   `lpOfKsParts` / `lpKsPart1` / `lpKsPart2`, and the quaternion-valued
   $L^2(\mathbb{R}, \mathbb{H})$ inner product `quatL2Inner f g = ∫ t, f t * star (g t)`.

## Main declarations

* `Papers.arxiv_2110_15280.quatE1`, `Papers.arxiv_2110_15280.quatE2`,
  `Papers.arxiv_2110_15280.quatE3`: standard imaginary units in `Quaternion ℝ`.
* `Papers.arxiv_2110_15280.quatSlice1`, `Papers.arxiv_2110_15280.quatSlice2`: isometric
  $*$-algebra embeddings $\mathbb{C} \to \mathbb{H}$ onto $\mathbb{C}_{e_1}$ and
  $\mathbb{C}_{e_2}$.
* `Papers.arxiv_2110_15280.cayleyDicksonCLE`, `Papers.arxiv_2110_15280.cayleyDickson_mul`,
  `Papers.arxiv_2110_15280.star_cayleyDickson`,
  `Papers.arxiv_2110_15280.norm_sq_cayleyDickson`,
  `Papers.arxiv_2110_15280.quat_inv_eq_norm_sq_inv_smul_star`: Cayley–Dickson form and
  quaternion algebra laws.
* `Papers.arxiv_2110_15280.kernelSliceCLE`, `Papers.arxiv_2110_15280.kernelSlice_mul`,
  `Papers.arxiv_2110_15280.star_kernelSlice`,
  `Papers.arxiv_2110_15280.norm_sq_kernelSlice`,
  `Papers.arxiv_2110_15280.kernelSlice_mul_quatSlice2_right`: orthogonal splitting over the
  kernel slice $\mathbb{C}_{e_2}$.
* `Papers.arxiv_2110_15280.cdPart1`, `Papers.arxiv_2110_15280.cdPart2`,
  `Papers.arxiv_2110_15280.ksPart1`, `Papers.arxiv_2110_15280.ksPart2`,
  `Papers.arxiv_2110_15280.lpKsPart1`, `Papers.arxiv_2110_15280.lpKsPart2`,
  `Papers.arxiv_2110_15280.lpOfKsParts`: slice component extractors on functions and
  `Lp ℍ 2 volume`.
* `Papers.arxiv_2110_15280.quatL2Inner`, `Papers.arxiv_2110_15280.quatL2Inner_eq_kernelSlice`,
  `Papers.arxiv_2110_15280.quatL2Inner_self_eq_integral_norm_sq`: quaternion
  $L^2(\mathbb{R}, \mathbb{H})$ inner product.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.15280v1`, Section 2):

* Hamilton's units and multiplication rules (Section 2): `Papers.arxiv_2110_15280.quatE1`,
  `Papers.arxiv_2110_15280.quatE2`, `Papers.arxiv_2110_15280.quatE3`,
  `Papers.arxiv_2110_15280.quatE1_sq`, `Papers.arxiv_2110_15280.quatE2_sq`,
  `Papers.arxiv_2110_15280.quatE3_sq`, `Papers.arxiv_2110_15280.quatE1_mul_quatE2`,
  `Papers.arxiv_2110_15280.quatE2_mul_quatE1`, `Papers.arxiv_2110_15280.quatE2_mul_quatE3`,
  `Papers.arxiv_2110_15280.quatE3_mul_quatE2`, `Papers.arxiv_2110_15280.quatE3_mul_quatE1`,
  `Papers.arxiv_2110_15280.quatE1_mul_quatE3`.
* Cayley–Dickson representation, multiplication, conjugate, norm, and inverse (Section 2):
  `Papers.arxiv_2110_15280.cayleyDicksonCLE`, `Papers.arxiv_2110_15280.cayleyDickson_mul`,
  `Papers.arxiv_2110_15280.star_cayleyDickson`,
  `Papers.arxiv_2110_15280.norm_sq_cayleyDickson`,
  `Papers.arxiv_2110_15280.cayleyDickson_mul_star`,
  `Papers.arxiv_2110_15280.quat_inv_eq_norm_sq_inv_smul_star`.
* Quaternion $L^p(\mathbb{R}, \mathbb{H})$ norm, inner product, and componentwise integral
  (Section 2): `Papers.arxiv_2110_15280.integral_cayleyDickson`,
  `Papers.arxiv_2110_15280.memLp_quat_two_iff_cd`,
  `Papers.arxiv_2110_15280.integral_norm_sq_quat_eq_ks`,
  `Papers.arxiv_2110_15280.quatL2Inner`,
  `Papers.arxiv_2110_15280.quatL2Inner_self_eq_integral_norm_sq`.
-/

public section

noncomputable section

open scoped ENNReal Quaternion RealInnerProductSpace

namespace Papers.arxiv_2110_15280

open MeasureTheory

/-! ### Standard imaginary units and complex slice embeddings -/

section UnitsAndSlices

/-- First standard imaginary unit $e_1 = \langle 0, 1, 0, 0 \rangle \in \mathbb{H}$. -/
def quatE1 : ℍ := ⟨0, 1, 0, 0⟩

/-- Second standard imaginary unit $e_2 = \langle 0, 0, 1, 0 \rangle \in \mathbb{H}$. -/
def quatE2 : ℍ := ⟨0, 0, 1, 0⟩

/-- Third standard imaginary unit $e_3 = \langle 0, 0, 0, 1 \rangle \in \mathbb{H}$. -/
def quatE3 : ℍ := ⟨0, 0, 0, 1⟩

theorem quatE1_def : quatE1 = ⟨0, 1, 0, 0⟩ := by rfl
theorem quatE2_def : quatE2 = ⟨0, 0, 1, 0⟩ := by rfl
theorem quatE3_def : quatE3 = ⟨0, 0, 0, 1⟩ := by rfl

@[simp, grind =] theorem quatE1_re : quatE1.re = 0 := by rfl
@[simp, grind =] theorem quatE1_imI : quatE1.imI = 1 := by rfl
@[simp, grind =] theorem quatE1_imJ : quatE1.imJ = 0 := by rfl
@[simp, grind =] theorem quatE1_imK : quatE1.imK = 0 := by rfl

@[simp, grind =] theorem quatE2_re : quatE2.re = 0 := by rfl
@[simp, grind =] theorem quatE2_imI : quatE2.imI = 0 := by rfl
@[simp, grind =] theorem quatE2_imJ : quatE2.imJ = 1 := by rfl
@[simp, grind =] theorem quatE2_imK : quatE2.imK = 0 := by rfl

@[simp, grind =] theorem quatE3_re : quatE3.re = 0 := by rfl
@[simp, grind =] theorem quatE3_imI : quatE3.imI = 0 := by rfl
@[simp, grind =] theorem quatE3_imJ : quatE3.imJ = 0 := by rfl
@[simp, grind =] theorem quatE3_imK : quatE3.imK = 1 := by rfl

/-- `quatE1` lies on the unit imaginary $2$-sphere $\mathbb{S} \subseteq \mathbb{H}$. -/
theorem quatE1_mem_imaginaryUnitSphere : quatE1 ∈ Quaternion.imaginaryUnitSphere :=
  Quaternion.imI_mem_imaginaryUnitSphere

/-- `quatE2` lies on the unit imaginary $2$-sphere $\mathbb{S} \subseteq \mathbb{H}$. -/
theorem quatE2_mem_imaginaryUnitSphere : quatE2 ∈ Quaternion.imaginaryUnitSphere :=
  Quaternion.imJ_mem_imaginaryUnitSphere

/-- `quatE3` lies on the unit imaginary $2$-sphere $\mathbb{S} \subseteq \mathbb{H}$. -/
theorem quatE3_mem_imaginaryUnitSphere : quatE3 ∈ Quaternion.imaginaryUnitSphere :=
  Quaternion.imK_mem_imaginaryUnitSphere

@[simp] theorem norm_quatE1 : ‖quatE1‖ = 1 :=
  Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere

@[simp] theorem norm_quatE2 : ‖quatE2‖ = 1 :=
  Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere

@[simp] theorem norm_quatE3 : ‖quatE3‖ = 1 :=
  Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere quatE3_mem_imaginaryUnitSphere

@[simp] theorem star_quatE1 : star quatE1 = -quatE1 :=
  Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere

@[simp] theorem star_quatE2 : star quatE2 = -quatE2 :=
  Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere

@[simp] theorem star_quatE3 : star quatE3 = -quatE3 :=
  Quaternion.star_eq_neg_of_mem_imaginaryUnitSphere quatE3_mem_imaginaryUnitSphere

/-- Hamilton's relation $e_1^2 = -1$. -/
@[simp] theorem quatE1_sq : quatE1 ^ 2 = -1 :=
  Quaternion.sq_eq_neg_one_of_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere

/-- Hamilton's relation $e_2^2 = -1$. -/
@[simp] theorem quatE2_sq : quatE2 ^ 2 = -1 :=
  Quaternion.sq_eq_neg_one_of_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere

/-- Hamilton's relation $e_3^2 = -1$. -/
@[simp] theorem quatE3_sq : quatE3 ^ 2 = -1 :=
  Quaternion.sq_eq_neg_one_of_mem_imaginaryUnitSphere quatE3_mem_imaginaryUnitSphere

@[simp] theorem quatE1_mul_self : quatE1 * quatE1 = -1 :=
  Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere

@[simp] theorem quatE2_mul_self : quatE2 * quatE2 = -1 :=
  Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere

@[simp] theorem quatE3_mul_self : quatE3 * quatE3 = -1 :=
  Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere quatE3_mem_imaginaryUnitSphere

/-- Hamilton's rule $e_1 e_2 = e_3$. -/
@[simp] theorem quatE1_mul_quatE2 : quatE1 * quatE2 = quatE3 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Hamilton's rule $e_2 e_1 = -e_3$. -/
@[simp] theorem quatE2_mul_quatE1 : quatE2 * quatE1 = -quatE3 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Hamilton's rule $e_2 e_3 = e_1$. -/
@[simp] theorem quatE2_mul_quatE3 : quatE2 * quatE3 = quatE1 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Hamilton's rule $e_3 e_2 = -e_1$. -/
@[simp] theorem quatE3_mul_quatE2 : quatE3 * quatE2 = -quatE1 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Hamilton's rule $e_3 e_1 = e_2$. -/
@[simp] theorem quatE3_mul_quatE1 : quatE3 * quatE1 = quatE2 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Hamilton's rule $e_1 e_3 = -e_2$. -/
@[simp] theorem quatE1_mul_quatE3 : quatE1 * quatE3 = -quatE2 := by
  ext <;> simp [quatE1_def, quatE2_def, quatE3_def]

/-- Orthogonality of $e_1$ and $e_2$ in $\mathbb{H}$. -/
theorem inner_quatE1_quatE2 : ⟪quatE1, quatE2⟫ = 0 := by
  rw [Quaternion.inner_def, star_quatE2, mul_neg, quatE1_mul_quatE2]
  simp

/-- Orthogonality of $e_2$ and $e_1$ in $\mathbb{H}$. -/
theorem inner_quatE2_quatE1 : ⟪quatE2, quatE1⟫ = 0 := by
  rw [real_inner_comm, inner_quatE1_quatE2]

/-- Unital $*$-algebra embedding $\iota_{e_1} : \mathbb{C} \to \mathbb{H}$ onto the standard
complex slice $\mathbb{C}_{e_1} = \mathbb{R} \oplus \mathbb{R} e_1$. -/
def quatSlice1 : StarAlgHom ℝ ℂ ℍ :=
  Quaternion.sliceStarAlgHom quatE1_mem_imaginaryUnitSphere

/-- Unital $*$-algebra embedding $\iota_{e_2} : \mathbb{C} \to \mathbb{H}$ onto the kernel
complex slice $\mathbb{C}_{e_2} = \mathbb{R} \oplus \mathbb{R} e_2$. -/
def quatSlice2 : StarAlgHom ℝ ℂ ℍ :=
  Quaternion.sliceStarAlgHom quatE2_mem_imaginaryUnitSphere

theorem quatSlice1_def (z : ℂ) : quatSlice1 z = Quaternion.sliceEmbed quatE1 z := by rfl
theorem quatSlice2_def (z : ℂ) : quatSlice2 z = Quaternion.sliceEmbed quatE2 z := by rfl

theorem quatSlice1_apply (z : ℂ) : quatSlice1 z = (z.re : ℍ) + z.im • quatE1 := by rfl

theorem quatSlice2_apply (z : ℂ) : quatSlice2 z = (z.re : ℍ) + z.im • quatE2 := by rfl

@[simp]
theorem quatSlice1_coe_real (r : ℝ) : quatSlice1 r = (r : ℍ) :=
  Quaternion.sliceEmbed_coe_real quatE1 r

@[simp]
theorem quatSlice2_coe_real (r : ℝ) : quatSlice2 r = (r : ℍ) :=
  Quaternion.sliceEmbed_coe_real quatE2 r

@[simp]
theorem quatSlice1_I : quatSlice1 Complex.I = quatE1 :=
  Quaternion.sliceEmbed_I quatE1

@[simp]
theorem quatSlice2_I : quatSlice2 Complex.I = quatE2 :=
  Quaternion.sliceEmbed_I quatE2

@[simp]
theorem norm_quatSlice1 (z : ℂ) : ‖quatSlice1 z‖ = ‖z‖ :=
  Quaternion.norm_sliceEmbed quatE1_mem_imaginaryUnitSphere z

@[simp]
theorem norm_quatSlice2 (z : ℂ) : ‖quatSlice2 z‖ = ‖z‖ :=
  Quaternion.norm_sliceEmbed quatE2_mem_imaginaryUnitSphere z

@[continuity, fun_prop]
theorem continuous_quatSlice1 : Continuous quatSlice1 :=
  Quaternion.continuous_sliceEmbed quatE1

@[continuity, fun_prop]
theorem continuous_quatSlice2 : Continuous quatSlice2 :=
  Quaternion.continuous_sliceEmbed quatE2

theorem quatSlice1_injective : Function.Injective quatSlice1 :=
  Quaternion.sliceEmbed_injective quatE1_mem_imaginaryUnitSphere

theorem quatSlice2_injective : Function.Injective quatSlice2 :=
  Quaternion.sliceEmbed_injective quatE2_mem_imaginaryUnitSphere

/-- Commutation law between $\mathbb{C}_{e_1}$ and $e_2$:
$\iota_{e_1}(z) e_2 = e_2 \iota_{e_1}(\bar{z})$. -/
theorem quatSlice1_mul_quatE2 (z : ℂ) : quatSlice1 z * quatE2 = quatE2 * quatSlice1 (star z) :=
  Quaternion.sliceEmbed_mul_symm_of_inner_eq_zero
    quatE1_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere inner_quatE1_quatE2 z

/-- Left-multiplication of $\mathbb{C}_{e_1}$ by $e_2$:
$e_2 \iota_{e_1}(z) = \iota_{e_1}(\bar{z}) e_2$. -/
theorem quatE2_mul_quatSlice1 (z : ℂ) : quatE2 * quatSlice1 z = quatSlice1 (star z) * quatE2 := by
  simpa using (quatSlice1_mul_quatE2 (star z)).symm

/-- Commutation law between $\mathbb{C}_{e_2}$ and $e_1$:
$\iota_{e_2}(z) e_1 = e_1 \iota_{e_2}(\bar{z})$. -/
theorem quatSlice2_mul_quatE1 (z : ℂ) : quatSlice2 z * quatE1 = quatE1 * quatSlice2 (star z) :=
  Quaternion.sliceEmbed_mul_symm_of_inner_eq_zero
    quatE2_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere inner_quatE2_quatE1 z

/-- Left-multiplication of $\mathbb{C}_{e_2}$ by $e_1$:
$e_1 \iota_{e_2}(z) = \iota_{e_2}(\bar{z}) e_1$. -/
theorem quatE1_mul_quatSlice2 (z : ℂ) : quatE1 * quatSlice2 z = quatSlice2 (star z) * quatE1 := by
  simpa using (quatSlice2_mul_quatE1 (star z)).symm

/-- The slices $\mathbb{C}_{e_1}$ and $\mathbb{C}_{e_2}$ intersect strictly along $\mathbb{R}$. -/
theorem quatSlice1_eq_quatSlice2_iff {z w : ℂ} :
    quatSlice1 z = quatSlice2 w ↔ z = (z.re : ℂ) ∧ w = (z.re : ℂ) := by
  constructor
  · intro h
    have hre : z.re = w.re := by
      have := congrArg QuaternionAlgebra.re h
      simpa [quatSlice1_apply, quatSlice2_apply] using this
    have himI : z.im = 0 := by
      have := congrArg QuaternionAlgebra.imI h
      simpa [quatSlice1_apply, quatSlice2_apply] using this
    have himJ : w.im = 0 := by
      have := congrArg QuaternionAlgebra.imJ h
      simpa [quatSlice1_apply, quatSlice2_apply] using this.symm
    exact ⟨Complex.ext rfl (by simp [himI]), Complex.ext hre.symm (by simp [himJ])⟩
  · rintro ⟨hz, hw⟩
    rw [hz, hw, quatSlice1_coe_real, quatSlice2_coe_real]

end UnitsAndSlices

/-! ### Cayley–Dickson $(1, e_2)$ and kernel-slice $(1, e_1)$ decompositions -/

section Splittings

/-- The Cayley–Dickson continuous $\mathbb{R}$-linear equivalence
$(\mathbb{C} \times \mathbb{C}) \simeq_L[\mathbb{R}] \mathbb{H}$ given by
$(z_1, z_2) \mapsto \iota_{e_1}(z_1) + e_2 \iota_{e_1}(z_2)$. -/
def cayleyDicksonCLE : (ℂ × ℂ) ≃L[ℝ] ℍ where
  toFun p := quatSlice1 p.1 + quatE2 * quatSlice1 p.2
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm, RingHom.id_apply, smul_add]
  invFun q := (⟨q.re, q.imI⟩, ⟨q.imJ, -q.imK⟩)
  left_inv := by
    rintro ⟨z₁, z₂⟩
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    · simp [quatSlice1_apply, quatE2_def]
    · simp [quatSlice1_apply, quatE2_def]
    · simp [quatSlice1_apply, quatE2_def]
    · simp [quatSlice1_apply, quatE2_def]
  right_inv q := by
    ext <;> simp [quatSlice1_apply, quatE2_def]
  continuous_toFun :=
    (continuous_quatSlice1.comp continuous_fst).add
      (continuous_const.mul (continuous_quatSlice1.comp continuous_snd))
  continuous_invFun := by
    have hmk : ∀ f g : ℍ → ℝ, Continuous f → Continuous g →
        Continuous (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) := fun f g hf hg ↦ by
      have heq : (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) =
          fun q ↦ (f q : ℂ) + (g q : ℂ) * Complex.I := by
        ext q : 1; exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp hg).mul continuous_const)
    exact (hmk _ _ Quaternion.continuous_re Quaternion.continuous_imI).prodMk
      (hmk _ _ Quaternion.continuous_imJ Quaternion.continuous_imK.neg)

theorem cayleyDicksonCLE_def (p : ℂ × ℂ) :
    cayleyDicksonCLE p = quatSlice1 p.1 + quatE2 * quatSlice1 p.2 := by rfl

theorem cayleyDicksonCLE_apply (p : ℂ × ℂ) :
    cayleyDicksonCLE p = quatSlice1 p.1 + quatE2 * quatSlice1 p.2 := by rfl

@[simp, grind =]
theorem cayleyDicksonCLE_symm_apply (q : ℍ) :
    cayleyDicksonCLE.symm q = (⟨q.re, q.imI⟩, ⟨q.imJ, -q.imK⟩) := by rfl

/-- Cayley–Dickson multiplication formula:
$(a_1 + e_2 a_2)(b_1 + e_2 b_2) =
(a_1 b_1 - \overline{a_2} b_2) + e_2(a_2 b_1 + \overline{a_1} b_2)$. -/
theorem cayleyDickson_mul (a₁ a₂ b₁ b₂ : ℂ) :
    cayleyDicksonCLE (a₁, a₂) * cayleyDicksonCLE (b₁, b₂) =
      cayleyDicksonCLE (a₁ * b₁ - star a₂ * b₂, a₂ * b₁ + star a₁ * b₂) := by
  simp only [cayleyDicksonCLE_apply, map_sub, map_add, map_mul, map_star]
  have h12 : quatSlice1 a₁ * (quatE2 * quatSlice1 b₂) =
      quatE2 * (star (quatSlice1 a₁) * quatSlice1 b₂) := by
    rw [← mul_assoc, quatSlice1_mul_quatE2, map_star, mul_assoc]
  have h21 : quatE2 * quatSlice1 a₂ * quatSlice1 b₁ =
      quatE2 * (quatSlice1 a₂ * quatSlice1 b₁) := by
    rw [mul_assoc]
  have h22 : quatE2 * quatSlice1 a₂ * (quatE2 * quatSlice1 b₂) =
      -(star (quatSlice1 a₂) * quatSlice1 b₂) := by
    calc quatE2 * quatSlice1 a₂ * (quatE2 * quatSlice1 b₂)
        = quatE2 * (quatSlice1 a₂ * quatE2) * quatSlice1 b₂ := by simp only [mul_assoc]
      _ = quatE2 * (quatE2 * star (quatSlice1 a₂)) * quatSlice1 b₂ := by
          rw [quatSlice1_mul_quatE2, map_star]
      _ = (quatE2 * quatE2) * (star (quatSlice1 a₂) * quatSlice1 b₂) := by simp only [mul_assoc]
      _ = -(star (quatSlice1 a₂) * quatSlice1 b₂) := by rw [quatE2_mul_self, neg_one_mul]
  calc (quatSlice1 a₁ + quatE2 * quatSlice1 a₂) * (quatSlice1 b₁ + quatE2 * quatSlice1 b₂)
      = quatSlice1 a₁ * quatSlice1 b₁ + quatSlice1 a₁ * (quatE2 * quatSlice1 b₂) +
          (quatE2 * quatSlice1 a₂ * quatSlice1 b₁ +
            quatE2 * quatSlice1 a₂ * (quatE2 * quatSlice1 b₂)) := by
          rw [add_mul, mul_add, mul_add]
    _ = quatSlice1 a₁ * quatSlice1 b₁ + quatE2 * (star (quatSlice1 a₁) * quatSlice1 b₂) +
          (quatE2 * (quatSlice1 a₂ * quatSlice1 b₁) -
            star (quatSlice1 a₂) * quatSlice1 b₂) := by
          rw [h12, h21, h22, sub_eq_add_neg]
    _ = (quatSlice1 a₁ * quatSlice1 b₁ - star (quatSlice1 a₂) * quatSlice1 b₂) +
          quatE2 * (quatSlice1 a₂ * quatSlice1 b₁ + star (quatSlice1 a₁) * quatSlice1 b₂) := by
          rw [mul_add]; abel

/-- Cayley–Dickson conjugation formula: $(a_1 + e_2 a_2)^c = \overline{a_1} - e_2 a_2$. -/
theorem star_cayleyDickson (a₁ a₂ : ℂ) :
    star (cayleyDicksonCLE (a₁, a₂)) = cayleyDicksonCLE (star a₁, -a₂) := by
  have hs : star (quatSlice1 a₂) = quatSlice1 (star a₂) := (map_star quatSlice1 a₂).symm
  simp only [cayleyDicksonCLE_apply, star_add, star_mul, star_quatE2, map_star, map_neg, mul_neg]
  rw [hs, quatSlice1_mul_quatE2, star_star]

/-- Cayley–Dickson squared modulus: $\|a_1 + e_2 a_2\|^2 = \|a_1\|^2 + \|a_2\|^2$. -/
theorem norm_sq_cayleyDickson (a₁ a₂ : ℂ) :
    ‖cayleyDicksonCLE (a₁, a₂)‖ ^ 2 = ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
  have heq : cayleyDicksonCLE (a₁, a₂) =
      Quaternion.sliceEmbed quatE1 a₁ + Quaternion.sliceEmbed quatE1 (star a₂) * quatE2 := by
    rw [cayleyDicksonCLE_apply, quatSlice1_def, quatSlice1_def,
      Quaternion.sliceEmbed_mul_symm_of_inner_eq_zero
        quatE1_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere inner_quatE1_quatE2,
      star_star]
  rw [heq, Quaternion.norm_sq_sliceEmbed_add_mul
    quatE1_mem_imaginaryUnitSphere quatE2_mem_imaginaryUnitSphere inner_quatE1_quatE2,
    norm_star]

/-- Product of a Cayley–Dickson quaternion with its conjugate:
$q \bar{q} = |a_1|^2 + |a_2|^2$. -/
theorem cayleyDickson_mul_star (a₁ a₂ : ℂ) :
    cayleyDicksonCLE (a₁, a₂) * star (cayleyDicksonCLE (a₁, a₂)) =
      ((‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 : ℝ) : ℍ) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq, norm_sq_cayleyDickson]

/-- Multiplicative inverse in $\mathbb{H}$: $q^{-1} = \|q\|^{-2} \cdot \bar{q}$. -/
theorem quat_inv_eq_norm_sq_inv_smul_star (q : ℍ) :
    q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, sq]

/-- Left multiplication by $e_2$ in Cayley–Dickson form:
$e_2 (a_1 + e_2 a_2) = -a_2 + e_2 a_1$. -/
theorem quatE2_mul_cayleyDickson (a₁ a₂ : ℂ) :
    quatE2 * cayleyDicksonCLE (a₁, a₂) = cayleyDicksonCLE (-a₂, a₁) := by
  simp only [cayleyDicksonCLE_apply, mul_add, ← mul_assoc, quatE2_mul_self, neg_one_mul,
    map_neg, add_comm]

/-- Orthogonal splitting equivalence
$(\mathbb{C} \times \mathbb{C}) \simeq_L[\mathbb{R}] \mathbb{H}$ along the kernel slice
$\mathbb{C}_{e_2}$: $(w_1, w_2) \mapsto \iota_{e_2}(w_1) + e_1 \iota_{e_2}(w_2)$. -/
def kernelSliceCLE : (ℂ × ℂ) ≃L[ℝ] ℍ where
  toFun p := quatSlice2 p.1 + quatE1 * quatSlice2 p.2
  map_add' p₁ p₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, mul_smul_comm, RingHom.id_apply, smul_add]
  invFun q := (⟨q.re, q.imJ⟩, ⟨q.imI, q.imK⟩)
  left_inv := by
    rintro ⟨w₁, w₂⟩
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
    · simp [quatSlice2_apply, quatE1_def]
    · simp [quatSlice2_apply, quatE1_def]
    · simp [quatSlice2_apply, quatE1_def]
    · simp [quatSlice2_apply, quatE1_def]
  right_inv q := by
    ext <;> simp [quatSlice2_apply, quatE1_def]
  continuous_toFun :=
    (continuous_quatSlice2.comp continuous_fst).add
      (continuous_const.mul (continuous_quatSlice2.comp continuous_snd))
  continuous_invFun := by
    have hmk : ∀ f g : ℍ → ℝ, Continuous f → Continuous g →
        Continuous (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) := fun f g hf hg ↦ by
      have heq : (fun q : ℍ ↦ (⟨f q, g q⟩ : ℂ)) =
          fun q ↦ (f q : ℂ) + (g q : ℂ) * Complex.I := by
        ext q : 1; exact Complex.ext (by simp) (by simp)
      rw [heq]
      exact (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp hg).mul continuous_const)
    exact (hmk _ _ Quaternion.continuous_re Quaternion.continuous_imJ).prodMk
      (hmk _ _ Quaternion.continuous_imI Quaternion.continuous_imK)

theorem kernelSliceCLE_def (p : ℂ × ℂ) :
    kernelSliceCLE p = quatSlice2 p.1 + quatE1 * quatSlice2 p.2 := by rfl

theorem kernelSliceCLE_apply (p : ℂ × ℂ) :
    kernelSliceCLE p = quatSlice2 p.1 + quatE1 * quatSlice2 p.2 := by rfl

@[simp, grind =]
theorem kernelSliceCLE_symm_apply (q : ℍ) :
    kernelSliceCLE.symm q = (⟨q.re, q.imJ⟩, ⟨q.imI, q.imK⟩) := by rfl

/-- Multiplication in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$:
$(\iota_{e_2}(a_1) + e_1 \iota_{e_2}(a_2))(\iota_{e_2}(b_1) + e_1 \iota_{e_2}(b_2)) =
\iota_{e_2}(a_1 b_1 - \overline{a_2} b_2) + e_1 \iota_{e_2}(a_2 b_1 + \overline{a_1} b_2)$. -/
theorem kernelSlice_mul (a₁ a₂ b₁ b₂ : ℂ) :
    kernelSliceCLE (a₁, a₂) * kernelSliceCLE (b₁, b₂) =
      kernelSliceCLE (a₁ * b₁ - star a₂ * b₂, a₂ * b₁ + star a₁ * b₂) := by
  simp only [kernelSliceCLE_apply, map_sub, map_add, map_mul, map_star]
  have h12 : quatSlice2 a₁ * (quatE1 * quatSlice2 b₂) =
      quatE1 * (star (quatSlice2 a₁) * quatSlice2 b₂) := by
    rw [← mul_assoc, quatSlice2_mul_quatE1, map_star, mul_assoc]
  have h21 : quatE1 * quatSlice2 a₂ * quatSlice2 b₁ =
      quatE1 * (quatSlice2 a₂ * quatSlice2 b₁) := by
    rw [mul_assoc]
  have h22 : quatE1 * quatSlice2 a₂ * (quatE1 * quatSlice2 b₂) =
      -(star (quatSlice2 a₂) * quatSlice2 b₂) := by
    calc quatE1 * quatSlice2 a₂ * (quatE1 * quatSlice2 b₂)
        = quatE1 * (quatSlice2 a₂ * quatE1) * quatSlice2 b₂ := by simp only [mul_assoc]
      _ = quatE1 * (quatE1 * star (quatSlice2 a₂)) * quatSlice2 b₂ := by
          rw [quatSlice2_mul_quatE1, map_star]
      _ = (quatE1 * quatE1) * (star (quatSlice2 a₂) * quatSlice2 b₂) := by simp only [mul_assoc]
      _ = -(star (quatSlice2 a₂) * quatSlice2 b₂) := by rw [quatE1_mul_self, neg_one_mul]
  calc (quatSlice2 a₁ + quatE1 * quatSlice2 a₂) * (quatSlice2 b₁ + quatE1 * quatSlice2 b₂)
      = quatSlice2 a₁ * quatSlice2 b₁ + quatSlice2 a₁ * (quatE1 * quatSlice2 b₂) +
          (quatE1 * quatSlice2 a₂ * quatSlice2 b₁ +
            quatE1 * quatSlice2 a₂ * (quatE1 * quatSlice2 b₂)) := by
          rw [add_mul, mul_add, mul_add]
    _ = quatSlice2 a₁ * quatSlice2 b₁ + quatE1 * (star (quatSlice2 a₁) * quatSlice2 b₂) +
          (quatE1 * (quatSlice2 a₂ * quatSlice2 b₁) -
            star (quatSlice2 a₂) * quatSlice2 b₂) := by
          rw [h12, h21, h22, sub_eq_add_neg]
    _ = (quatSlice2 a₁ * quatSlice2 b₁ - star (quatSlice2 a₂) * quatSlice2 b₂) +
          quatE1 * (quatSlice2 a₂ * quatSlice2 b₁ + star (quatSlice2 a₁) * quatSlice2 b₂) := by
          rw [mul_add]; abel

/-- Conjugation in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$:
$\overline{\iota_{e_2}(a_1) + e_1 \iota_{e_2}(a_2)} =
\iota_{e_2}(\overline{a_1}) - e_1 \iota_{e_2}(a_2)$. -/
theorem star_kernelSlice (a₁ a₂ : ℂ) :
    star (kernelSliceCLE (a₁, a₂)) = kernelSliceCLE (star a₁, -a₂) := by
  have hs : star (quatSlice2 a₂) = quatSlice2 (star a₂) := (map_star quatSlice2 a₂).symm
  simp only [kernelSliceCLE_apply, star_add, star_mul, star_quatE1, map_star, map_neg, mul_neg]
  rw [hs, quatSlice2_mul_quatE1, star_star]

/-- Squared Euclidean norm in the $(1, e_1)$ splitting:
$\|\iota_{e_2}(a_1) + e_1 \iota_{e_2}(a_2)\|^2 = \|a_1\|^2 + \|a_2\|^2$. -/
theorem norm_sq_kernelSlice (a₁ a₂ : ℂ) :
    ‖kernelSliceCLE (a₁, a₂)‖ ^ 2 = ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 := by
  have heq : kernelSliceCLE (a₁, a₂) =
      Quaternion.sliceEmbed quatE2 a₁ + Quaternion.sliceEmbed quatE2 (star a₂) * quatE1 := by
    rw [kernelSliceCLE_apply, quatSlice2_def, quatSlice2_def,
      Quaternion.sliceEmbed_mul_symm_of_inner_eq_zero
        quatE2_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere inner_quatE2_quatE1,
      star_star]
  rw [heq, Quaternion.norm_sq_sliceEmbed_add_mul
    quatE2_mem_imaginaryUnitSphere quatE1_mem_imaginaryUnitSphere inner_quatE2_quatE1,
    norm_star]

/-- Right $\mathbb{C}_{e_2}$-linearity of the $(1, e_1)$ splitting: multiplying on the right by
$\iota_{e_2}(c)$ acts diagonally on the two $\mathbb{C}_{e_2}$-slice components. -/
theorem kernelSlice_mul_quatSlice2_right (a₁ a₂ c : ℂ) :
    kernelSliceCLE (a₁, a₂) * quatSlice2 c = kernelSliceCLE (a₁ * c, a₂ * c) := by
  simpa [kernelSliceCLE_apply] using kernelSlice_mul a₁ a₂ c 0

/-- Conjugation by $e_3$ in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$:
$-e_3 (\iota_{e_2}(a_1) + e_1 \iota_{e_2}(a_2)) e_3 =
\iota_{e_2}(\overline{a_1}) - e_1 \iota_{e_2}(\overline{a_2})$. -/
theorem neg_quatE3_mul_kernelSlice_mul_quatE3 (a₁ a₂ : ℂ) :
    -quatE3 * kernelSliceCLE (a₁, a₂) * quatE3 = kernelSliceCLE (star a₁, -star a₂) := by
  ext <;> simp [kernelSliceCLE_apply, quatSlice2_apply, quatE1_def, quatE3_def]

/-- Relation between the Cayley–Dickson $(1, e_2)$ and kernel-slice $(1, e_1)$ coordinates of
any quaternion $q \in \mathbb{H}$. -/
theorem kernelSliceCLE_symm_eq_cayleyDicksonCLE_symm (q : ℍ) :
    kernelSliceCLE.symm q =
      (⟨(cayleyDicksonCLE.symm q).1.re, (cayleyDicksonCLE.symm q).2.re⟩,
       ⟨(cayleyDicksonCLE.symm q).1.im, -(cayleyDicksonCLE.symm q).2.im⟩) := by
  ext <;> simp

end Splittings

/-! ### Bochner integrals, $L^p(\mathbb{R}, \mathbb{H})$, and quaternion $L^2$ inner product -/

section FunctionSpaces

private def quatSlice1CLM : ℂ →L[ℝ] ℍ :=
  Quaternion.sliceEmbedCLM quatE1

private def quatSlice2CLM : ℂ →L[ℝ] ℍ :=
  Quaternion.sliceEmbedCLM quatE2

private def mulLeftQuatCLM (c : ℍ) : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.mul ℝ ℍ c

private lemma quatSlice1CLM_apply (z : ℂ) : quatSlice1CLM z = quatSlice1 z :=
  (Quaternion.sliceEmbedCLM_apply quatE1 z).trans
    (Quaternion.sliceStarAlgHom_apply quatE1_mem_imaginaryUnitSphere z).symm

private lemma quatSlice2CLM_apply (z : ℂ) : quatSlice2CLM z = quatSlice2 z :=
  (Quaternion.sliceEmbedCLM_apply quatE2 z).trans
    (Quaternion.sliceStarAlgHom_apply quatE2_mem_imaginaryUnitSphere z).symm

private lemma mulLeftQuatCLM_apply (c q : ℍ) : mulLeftQuatCLM c q = c * q := by
  simp [mulLeftQuatCLM]

/-- Bochner integration commutes with the $\mathbb{C}_{e_1}$ slice embedding. -/
theorem integral_quatSlice1 {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∫ t : ℝ, quatSlice1 (f t) = quatSlice1 (∫ t : ℝ, f t) := by
  simpa only [quatSlice1CLM_apply] using quatSlice1CLM.integral_comp_comm hf

/-- Bochner integration commutes with the $\mathbb{C}_{e_2}$ slice embedding. -/
theorem integral_quatSlice2 {f : ℝ → ℂ} (hf : Integrable f volume) :
    ∫ t : ℝ, quatSlice2 (f t) = quatSlice2 (∫ t : ℝ, f t) := by
  simpa only [quatSlice2CLM_apply] using quatSlice2CLM.integral_comp_comm hf

/-- Componentwise Bochner integral in Cayley–Dickson form:
$\int (f_1 + e_2 f_2)(t)\,dt = \int f_1(t)\,dt + e_2 \int f_2(t)\,dt$. -/
theorem integral_cayleyDickson {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    ∫ t : ℝ, cayleyDicksonCLE (f₁ t, f₂ t) =
      cayleyDicksonCLE (∫ t : ℝ, f₁ t, ∫ t : ℝ, f₂ t) := by
  have hint1 : Integrable (fun t : ℝ ↦ quatSlice1 (f₁ t)) volume := by
    simpa only [quatSlice1CLM_apply] using quatSlice1CLM.integrable_comp hf₁
  have hint2_slice : Integrable (fun t : ℝ ↦ quatSlice1 (f₂ t)) volume := by
    simpa only [quatSlice1CLM_apply] using quatSlice1CLM.integrable_comp hf₂
  have hint2 : Integrable (fun t : ℝ ↦ mulLeftQuatCLM quatE2 (quatSlice1 (f₂ t))) volume :=
    (mulLeftQuatCLM quatE2).integrable_comp hint2_slice
  simp only [cayleyDicksonCLE_apply, ← mulLeftQuatCLM_apply quatE2]
  rw [integral_add hint1 hint2, integral_quatSlice1 hf₁,
    (mulLeftQuatCLM quatE2).integral_comp_comm hint2_slice, integral_quatSlice1 hf₂]

/-- Componentwise Bochner integral in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$:
$\int (\iota_{e_2}(h_1(t)) + e_1 \iota_{e_2}(h_2(t)))\,dt =
\iota_{e_2}(\int h_1(t)\,dt) + e_1 \iota_{e_2}(\int h_2(t)\,dt)$. -/
theorem integral_kernelSlice {h₁ h₂ : ℝ → ℂ}
    (hh₁ : Integrable h₁ volume) (hh₂ : Integrable h₂ volume) :
    ∫ t : ℝ, kernelSliceCLE (h₁ t, h₂ t) =
      kernelSliceCLE (∫ t : ℝ, h₁ t, ∫ t : ℝ, h₂ t) := by
  have hint1 : Integrable (fun t : ℝ ↦ quatSlice2 (h₁ t)) volume := by
    simpa only [quatSlice2CLM_apply] using quatSlice2CLM.integrable_comp hh₁
  have hint2_slice : Integrable (fun t : ℝ ↦ quatSlice2 (h₂ t)) volume := by
    simpa only [quatSlice2CLM_apply] using quatSlice2CLM.integrable_comp hh₂
  have hint2 : Integrable (fun t : ℝ ↦ mulLeftQuatCLM quatE1 (quatSlice2 (h₂ t))) volume :=
    (mulLeftQuatCLM quatE1).integrable_comp hint2_slice
  simp only [kernelSliceCLE_apply, ← mulLeftQuatCLM_apply quatE1]
  rw [integral_add hint1 hint2, integral_quatSlice2 hh₁,
    (mulLeftQuatCLM quatE1).integral_comp_comm hint2_slice, integral_quatSlice2 hh₂]

/-- First Cayley–Dickson complex component $f_1 : \mathbb{R} \to \mathbb{C}$ of
$f : \mathbb{R} \to \mathbb{H}$. -/
def cdPart1 (f : ℝ → ℍ) (t : ℝ) : ℂ := (cayleyDicksonCLE.symm (f t)).1

/-- Second Cayley–Dickson complex component $f_2 : \mathbb{R} \to \mathbb{C}$ of
$f : \mathbb{R} \to \mathbb{H}$. -/
def cdPart2 (f : ℝ → ℍ) (t : ℝ) : ℂ := (cayleyDicksonCLE.symm (f t)).2

/-- First $\mathbb{C}_{e_2}$-slice component $h_1 : \mathbb{R} \to \mathbb{C}$ of
$f : \mathbb{R} \to \mathbb{H}$. -/
def ksPart1 (f : ℝ → ℍ) (t : ℝ) : ℂ := (kernelSliceCLE.symm (f t)).1

/-- Second $\mathbb{C}_{e_2}$-slice component $h_2 : \mathbb{R} \to \mathbb{C}$ of
$f : \mathbb{R} \to \mathbb{H}$. -/
def ksPart2 (f : ℝ → ℍ) (t : ℝ) : ℂ := (kernelSliceCLE.symm (f t)).2

theorem cdPart1_def (f : ℝ → ℍ) (t : ℝ) : cdPart1 f t = (cayleyDicksonCLE.symm (f t)).1 := by rfl
theorem cdPart2_def (f : ℝ → ℍ) (t : ℝ) : cdPart2 f t = (cayleyDicksonCLE.symm (f t)).2 := by rfl
theorem ksPart1_def (f : ℝ → ℍ) (t : ℝ) : ksPart1 f t = (kernelSliceCLE.symm (f t)).1 := by rfl
theorem ksPart2_def (f : ℝ → ℍ) (t : ℝ) : ksPart2 f t = (kernelSliceCLE.symm (f t)).2 := by rfl

@[simp, grind =]
theorem cayleyDicksonCLE_cdParts (f : ℝ → ℍ) (t : ℝ) :
    cayleyDicksonCLE (cdPart1 f t, cdPart2 f t) = f t :=
  cayleyDicksonCLE.apply_symm_apply (f t)

@[simp, grind =]
theorem kernelSliceCLE_ksParts (f : ℝ → ℍ) (t : ℝ) :
    kernelSliceCLE (ksPart1 f t, ksPart2 f t) = f t :=
  kernelSliceCLE.apply_symm_apply (f t)

@[simp]
theorem cdPart1_cayleyDickson (f₁ f₂ : ℝ → ℂ) (t : ℝ) :
    cdPart1 (fun s ↦ cayleyDicksonCLE (f₁ s, f₂ s)) t = f₁ t := by
  simp [cdPart1_def]

@[simp]
theorem cdPart2_cayleyDickson (f₁ f₂ : ℝ → ℂ) (t : ℝ) :
    cdPart2 (fun s ↦ cayleyDicksonCLE (f₁ s, f₂ s)) t = f₂ t := by
  simp [cdPart2_def]

@[simp]
theorem ksPart1_kernelSlice (h₁ h₂ : ℝ → ℂ) (t : ℝ) :
    ksPart1 (fun s ↦ kernelSliceCLE (h₁ s, h₂ s)) t = h₁ t := by
  simp [ksPart1_def]

@[simp]
theorem ksPart2_kernelSlice (h₁ h₂ : ℝ → ℂ) (t : ℝ) :
    ksPart2 (fun s ↦ kernelSliceCLE (h₁ s, h₂ s)) t = h₂ t := by
  simp [ksPart2_def]

@[simp]
theorem ksPart1_quatSlice2 (h : ℝ → ℂ) (t : ℝ) :
    ksPart1 (fun s ↦ quatSlice2 (h s)) t = h t := by
  have h1 : quatSlice2 (h t) = kernelSliceCLE (h t, 0) := by simp [kernelSliceCLE_apply]
  rw [ksPart1_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_quatSlice2 (h : ℝ → ℂ) (t : ℝ) :
    ksPart2 (fun s ↦ quatSlice2 (h s)) t = 0 := by
  have h1 : quatSlice2 (h t) = kernelSliceCLE (h t, 0) := by simp [kernelSliceCLE_apply]
  rw [ksPart2_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart1_quatSlice1 (g : ℝ → ℂ) (t : ℝ) :
    ksPart1 (fun s ↦ quatSlice1 (g s)) t = ((g t).re : ℂ) := by
  have h1 : quatSlice1 (g t) = kernelSliceCLE (((g t).re : ℂ), ((g t).im : ℂ)) := by
    ext <;> simp [quatSlice1_apply, kernelSliceCLE_apply, quatE1_def]
  rw [ksPart1_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_quatSlice1 (g : ℝ → ℂ) (t : ℝ) :
    ksPart2 (fun s ↦ quatSlice1 (g s)) t = ((g t).im : ℂ) := by
  have h1 : quatSlice1 (g t) = kernelSliceCLE (((g t).re : ℂ), ((g t).im : ℂ)) := by
    ext <;> simp [quatSlice1_apply, kernelSliceCLE_apply, quatE1_def]
  rw [ksPart2_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart1_ofReal (r : ℝ → ℝ) (t : ℝ) :
    ksPart1 (fun s ↦ (r s : ℍ)) t = (r t : ℂ) := by
  have h1 : (r t : ℍ) = kernelSliceCLE ((r t : ℂ), 0) := by
    simp [kernelSliceCLE_apply]
  rw [ksPart1_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_ofReal (r : ℝ → ℝ) (t : ℝ) :
    ksPart2 (fun s ↦ (r s : ℍ)) t = 0 := by
  have h1 : (r t : ℍ) = kernelSliceCLE ((r t : ℂ), 0) := by
    simp [kernelSliceCLE_apply]
  rw [ksPart2_def, h1, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart1_star (f : ℝ → ℍ) (t : ℝ) :
    ksPart1 (fun s ↦ star (f s)) t = star (ksPart1 f t) := by
  rw [ksPart1_def]
  conv_lhs => rw [← kernelSliceCLE_ksParts f t, star_kernelSlice, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_star (f : ℝ → ℍ) (t : ℝ) :
    ksPart2 (fun s ↦ star (f s)) t = -(ksPart2 f t) := by
  rw [ksPart2_def]
  conv_lhs => rw [← kernelSliceCLE_ksParts f t, star_kernelSlice, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart1_mul_quatSlice2_right (f : ℝ → ℍ) (c : ℝ → ℂ) (t : ℝ) :
    ksPart1 (fun s ↦ f s * quatSlice2 (c s)) t = ksPart1 f t * c t := by
  rw [ksPart1_def]
  conv_lhs =>
    rw [← kernelSliceCLE_ksParts f t, kernelSlice_mul_quatSlice2_right,
      kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_mul_quatSlice2_right (f : ℝ → ℍ) (c : ℝ → ℂ) (t : ℝ) :
    ksPart2 (fun s ↦ f s * quatSlice2 (c s)) t = ksPart2 f t * c t := by
  rw [ksPart2_def]
  conv_lhs =>
    rw [← kernelSliceCLE_ksParts f t, kernelSlice_mul_quatSlice2_right,
      kernelSliceCLE.symm_apply_apply]

theorem ksPart1_congr_ae {f g : ℝ → ℍ} (h : f =ᵐ[volume] g) :
    ksPart1 f =ᵐ[volume] ksPart1 g :=
  h.mono fun t ht ↦ by simp only [ksPart1_def, ht]

theorem ksPart2_congr_ae {f g : ℝ → ℍ} (h : f =ᵐ[volume] g) :
    ksPart2 f =ᵐ[volume] ksPart2 g :=
  h.mono fun t ht ↦ by simp only [ksPart2_def, ht]

private def cdPart1CLM : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp cayleyDicksonCLE.symm.toContinuousLinearMap

private def cdPart2CLM : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp cayleyDicksonCLE.symm.toContinuousLinearMap

private def ksPart1CLM : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp kernelSliceCLE.symm.toContinuousLinearMap

private def ksPart2CLM : ℍ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp kernelSliceCLE.symm.toContinuousLinearMap

private def kernelSliceFstCLM : ℂ →L[ℝ] ℍ :=
  kernelSliceCLE.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)

private def kernelSliceSndCLM : ℂ →L[ℝ] ℍ :=
  kernelSliceCLE.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)

/-- Integrability of $f : \mathbb{R} \to \mathbb{H}$ is equivalent to integrability of its two
Cayley–Dickson complex components. -/
theorem integrable_quat_iff_cd {f : ℝ → ℍ} :
    Integrable f volume ↔ Integrable (cdPart1 f) volume ∧ Integrable (cdPart2 f) volume := by
  constructor
  · intro hf
    exact ⟨cdPart1CLM.integrable_comp hf, cdPart2CLM.integrable_comp hf⟩
  · rintro ⟨h1, h2⟩
    have heq : f = fun t ↦
        quatSlice1CLM (cdPart1 f t) + mulLeftQuatCLM quatE2 (quatSlice1CLM (cdPart2 f t)) :=
      funext fun t ↦ by
        simp only [quatSlice1CLM_apply, mulLeftQuatCLM_apply]
        exact (cayleyDicksonCLE_cdParts f t).symm
    rw [heq]
    exact (quatSlice1CLM.integrable_comp h1).add
      ((mulLeftQuatCLM quatE2).integrable_comp (quatSlice1CLM.integrable_comp h2))

/-- $L^2$ membership of $f : \mathbb{R} \to \mathbb{H}$ is equivalent to $L^2$ membership of its
two Cayley–Dickson complex components. -/
theorem memLp_quat_two_iff_cd {f : ℝ → ℍ} :
    MemLp f 2 volume ↔ MemLp (cdPart1 f) 2 volume ∧ MemLp (cdPart2 f) 2 volume := by
  constructor
  · intro hf
    exact ⟨cdPart1CLM.comp_memLp' hf, cdPart2CLM.comp_memLp' hf⟩
  · rintro ⟨h1, h2⟩
    have heq : f = fun t ↦
        quatSlice1CLM (cdPart1 f t) + mulLeftQuatCLM quatE2 (quatSlice1CLM (cdPart2 f t)) :=
      funext fun t ↦ by
        simp only [quatSlice1CLM_apply, mulLeftQuatCLM_apply]
        exact (cayleyDicksonCLE_cdParts f t).symm
    rw [heq]
    exact (quatSlice1CLM.comp_memLp' h1).add
      ((mulLeftQuatCLM quatE2).comp_memLp' (quatSlice1CLM.comp_memLp' h2))

/-- Integrability of $f : \mathbb{R} \to \mathbb{H}$ is equivalent to integrability of its two
$\mathbb{C}_{e_2}$-slice components. -/
theorem integrable_quat_iff_ks {f : ℝ → ℍ} :
    Integrable f volume ↔ Integrable (ksPart1 f) volume ∧ Integrable (ksPart2 f) volume := by
  constructor
  · intro hf
    exact ⟨ksPart1CLM.integrable_comp hf, ksPart2CLM.integrable_comp hf⟩
  · rintro ⟨h1, h2⟩
    have heq : f = fun t ↦ kernelSliceFstCLM (ksPart1 f t) + kernelSliceSndCLM (ksPart2 f t) :=
      funext fun t ↦ by
        simpa [kernelSliceFstCLM, kernelSliceSndCLM, kernelSliceCLE_apply] using
          (kernelSliceCLE_ksParts f t).symm
    rw [heq]
    exact (kernelSliceFstCLM.integrable_comp h1).add (kernelSliceSndCLM.integrable_comp h2)

/-- $L^2$ membership of $f : \mathbb{R} \to \mathbb{H}$ is equivalent to $L^2$ membership of its
two $\mathbb{C}_{e_2}$-slice components. -/
theorem memLp_quat_two_iff_ks {f : ℝ → ℍ} :
    MemLp f 2 volume ↔ MemLp (ksPart1 f) 2 volume ∧ MemLp (ksPart2 f) 2 volume := by
  constructor
  · intro hf
    exact ⟨ksPart1CLM.comp_memLp' hf, ksPart2CLM.comp_memLp' hf⟩
  · rintro ⟨h1, h2⟩
    have heq : f = fun t ↦ kernelSliceFstCLM (ksPart1 f t) + kernelSliceSndCLM (ksPart2 f t) :=
      funext fun t ↦ by
        simpa [kernelSliceFstCLM, kernelSliceSndCLM, kernelSliceCLE_apply] using
          (kernelSliceCLE_ksParts f t).symm
    rw [heq]
    exact (kernelSliceFstCLM.comp_memLp' h1).add (kernelSliceSndCLM.comp_memLp' h2)

/-- Squared $L^2$ norm decomposition of $f \in L^2(\mathbb{R}, \mathbb{H})$ into its two
$\mathbb{C}_{e_2}$-slice components:
$\int \|f(t)\|^2\,dt = \int \|h_1(t)\|^2\,dt + \int \|h_2(t)\|^2\,dt$. -/
theorem integral_norm_sq_quat_eq_ks {f : ℝ → ℍ} (hf : MemLp f 2 volume) :
    ∫ t : ℝ, ‖f t‖ ^ 2 = (∫ t : ℝ, ‖ksPart1 f t‖ ^ 2) + (∫ t : ℝ, ‖ksPart2 f t‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := memLp_quat_two_iff_ks.mp hf
  have hint1 : Integrable (fun t : ℝ ↦ ‖ksPart1 f t‖ ^ 2) volume := h1.norm.integrable_sq
  have hint2 : Integrable (fun t : ℝ ↦ ‖ksPart2 f t‖ ^ 2) volume := h2.norm.integrable_sq
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← norm_sq_kernelSlice, kernelSliceCLE_ksParts]

/-- First $\mathbb{C}_{e_2}$-slice component in `Lp ℂ 2 volume` of `f : Lp ℍ 2 volume`. -/
def lpKsPart1 (f : Lp ℍ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ksPart1CLM.compLp f

/-- Second $\mathbb{C}_{e_2}$-slice component in `Lp ℂ 2 volume` of `f : Lp ℍ 2 volume`. -/
def lpKsPart2 (f : Lp ℍ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ksPart2CLM.compLp f

/-- Reconstruct an element of `Lp ℍ 2 volume` from its two $\mathbb{C}_{e_2}$-slice components
in `Lp ℂ 2 volume`. -/
def lpOfKsParts (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℍ 2 (volume : Measure ℝ) :=
  kernelSliceFstCLM.compLp h₁ + kernelSliceSndCLM.compLp h₂

theorem coeFn_lpKsPart1 (f : Lp ℍ 2 (volume : Measure ℝ)) :
    ⇑(lpKsPart1 f) =ᵐ[volume] ksPart1 f :=
  ksPart1CLM.coeFn_compLp f

theorem coeFn_lpKsPart2 (f : Lp ℍ 2 (volume : Measure ℝ)) :
    ⇑(lpKsPart2 f) =ᵐ[volume] ksPart2 f :=
  ksPart2CLM.coeFn_compLp f

theorem coeFn_lpOfKsParts (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(lpOfKsParts h₁ h₂) =ᵐ[volume] fun t : ℝ ↦ kernelSliceCLE (h₁ t, h₂ t) := by
  rw [lpOfKsParts]
  filter_upwards [Lp.coeFn_add (kernelSliceFstCLM.compLp h₁) (kernelSliceSndCLM.compLp h₂),
    kernelSliceFstCLM.coeFn_compLp h₁, kernelSliceSndCLM.coeFn_compLp h₂] with t hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  simp [kernelSliceFstCLM, kernelSliceSndCLM, kernelSliceCLE_apply]

@[simp]
theorem lpOfKsParts_lpKsPart (f : Lp ℍ 2 (volume : Measure ℝ)) :
    lpOfKsParts (lpKsPart1 f) (lpKsPart2 f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_lpOfKsParts (lpKsPart1 f) (lpKsPart2 f),
    coeFn_lpKsPart1 f, coeFn_lpKsPart2 f] with t ho h1 h2
  rw [ho, h1, h2, kernelSliceCLE_ksParts]

@[simp]
theorem lpKsPart1_lpOfKsParts (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    lpKsPart1 (lpOfKsParts h₁ h₂) = h₁ := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart1 (lpOfKsParts h₁ h₂), coeFn_lpOfKsParts h₁ h₂] with t h1 ho
  rw [h1, ksPart1_def, ho, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem lpKsPart2_lpOfKsParts (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    lpKsPart2 (lpOfKsParts h₁ h₂) = h₂ := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart2 (lpOfKsParts h₁ h₂), coeFn_lpOfKsParts h₁ h₂] with t h2 ho
  rw [h2, ksPart2_def, ho, kernelSliceCLE.symm_apply_apply]

theorem lpKsPart1_toLp {f : ℝ → ℍ} (hf : MemLp f 2 volume) :
    lpKsPart1 (hf.toLp f) = (memLp_quat_two_iff_ks.mp hf).1.toLp (ksPart1 f) := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart1 (hf.toLp f), hf.coeFn_toLp,
    (memLp_quat_two_iff_ks.mp hf).1.coeFn_toLp] with t h1 h2 h3
  rw [h1, h3, ksPart1_def, h2, ← ksPart1_def]

theorem lpKsPart2_toLp {f : ℝ → ℍ} (hf : MemLp f 2 volume) :
    lpKsPart2 (hf.toLp f) = (memLp_quat_two_iff_ks.mp hf).2.toLp (ksPart2 f) := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart2 (hf.toLp f), hf.coeFn_toLp,
    (memLp_quat_two_iff_ks.mp hf).2.coeFn_toLp] with t h1 h2 h3
  rw [h1, h3, ksPart2_def, h2, ← ksPart2_def]

theorem lpKsPart1_add (f g : Lp ℍ 2 (volume : Measure ℝ)) :
    lpKsPart1 (f + g) = lpKsPart1 f + lpKsPart1 g := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart1 (f + g), Lp.coeFn_add (lpKsPart1 f) (lpKsPart1 g),
    coeFn_lpKsPart1 f, coeFn_lpKsPart1 g, Lp.coeFn_add f g] with t hfg hadd hf hg hfg'
  rw [hfg, hadd, Pi.add_apply, hf, hg, ksPart1_def, ksPart1_def, ksPart1_def, hfg',
    Pi.add_apply, map_add, Prod.fst_add]

theorem lpKsPart2_add (f g : Lp ℍ 2 (volume : Measure ℝ)) :
    lpKsPart2 (f + g) = lpKsPart2 f + lpKsPart2 g := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart2 (f + g), Lp.coeFn_add (lpKsPart2 f) (lpKsPart2 g),
    coeFn_lpKsPart2 f, coeFn_lpKsPart2 g, Lp.coeFn_add f g] with t hfg hadd hf hg hfg'
  rw [hfg, hadd, Pi.add_apply, hf, hg, ksPart2_def, ksPart2_def, ksPart2_def, hfg',
    Pi.add_apply, map_add, Prod.snd_add]

theorem lpKsPart1_smul (r : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ)) :
    lpKsPart1 (r • f) = r • lpKsPart1 f := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart1 (r • f), Lp.coeFn_smul r (lpKsPart1 f),
    coeFn_lpKsPart1 f, Lp.coeFn_smul r f] with t hrf hsm hf hrf'
  rw [hrf, hsm, Pi.smul_apply, hf, ksPart1_def, ksPart1_def, hrf', Pi.smul_apply,
    map_smul, Prod.smul_fst]

theorem lpKsPart2_smul (r : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ)) :
    lpKsPart2 (r • f) = r • lpKsPart2 f := by
  apply Lp.ext
  filter_upwards [coeFn_lpKsPart2 (r • f), Lp.coeFn_smul r (lpKsPart2 f),
    coeFn_lpKsPart2 f, Lp.coeFn_smul r f] with t hrf hsm hf hrf'
  rw [hrf, hsm, Pi.smul_apply, hf, ksPart2_def, ksPart2_def, hrf', Pi.smul_apply,
    map_smul, Prod.smul_snd]

private lemma lp_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hint : ∫ t : ℝ, ‖f t‖ ^ 2 = ENNReal.toReal (∫⁻ t : ℝ, ‖f t‖ₑ ^ (2 : ℝ)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  rw [hint, Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  · rw [← ENNReal.rpow_natCast, Nat.cast_ofNat,
      eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
      eLpNorm', ← ENNReal.rpow_mul, one_div, h_two, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  · refine (lintegral_rpow_eNorm_lt_top_of_eLpNorm'_lt_top zero_lt_two ?_).ne
    rw [← h_two, ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
    exact Lp.eLpNorm_lt_top f

/-- Pythagorean norm identity on `Lp ℍ 2 volume`:
`‖lpOfKsParts h₁ h₂‖ ^ 2 = ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2`. -/
theorem norm_sq_lpOfKsParts (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖lpOfKsParts h₁ h₂‖ ^ 2 = ‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 := by
  rw [lp_norm_sq_eq_integral, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral,
    ← integral_add (Lp.memLp h₁).norm.integrable_sq (Lp.memLp h₂).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpOfKsParts h₁ h₂] with t ht
  rw [ht, norm_sq_kernelSlice]

/-- Quaternion-valued $L^2(\mathbb{R}, \mathbb{H})$ inner product:
$\langle f, g \rangle_{\mathbb{H}} = \int_{\mathbb{R}} f(t)\,\overline{g(t)}\,dt$. -/
def quatL2Inner (f g : ℝ → ℍ) : ℍ :=
  ∫ t : ℝ, f t * star (g t)

theorem quatL2Inner_def (f g : ℝ → ℍ) :
    quatL2Inner f g = ∫ t : ℝ, f t * star (g t) := by rfl

@[simp, grind =]
theorem quatL2Inner_apply (f g : ℝ → ℍ) :
    quatL2Inner f g = ∫ t : ℝ, f t * star (g t) := by rfl

theorem quatL2Inner_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℍ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    quatL2Inner f₁ g₁ = quatL2Inner f₂ g₂ := by
  rw [quatL2Inner_def, quatL2Inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with t h1 h2
  rw [h1, h2]

/-- For $f, g \in L^2(\mathbb{R}, \mathbb{H})$, $t \mapsto f(t)\,\overline{g(t)}$ is integrable. -/
theorem integrable_mul_star_of_memLp_two {f g : ℝ → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t : ℝ ↦ f t * star (g t)) volume := by
  have hg_star : MemLp (fun t : ℝ ↦ star (g t)) 2 volume :=
    hg.norm.mono' hg.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [Quaternion.norm_star])
  have hmul : Integrable (fun t : ℝ ↦ ‖f t‖ * ‖star (g t)‖) volume :=
    hf.norm.integrable_mul hg_star.norm
  refine hmul.mono' (hf.aestronglyMeasurable.mul hg_star.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul]

/-- Self inner product in $L^2(\mathbb{R}, \mathbb{H})$:
$\langle f, f \rangle_{\mathbb{H}} = \int_{\mathbb{R}} \|f(t)\|^2\,dt$. -/
theorem quatL2Inner_self_eq_integral_norm_sq {f : ℝ → ℍ} (hf : MemLp f 2 volume) :
    quatL2Inner f f = ((∫ t : ℝ, ‖f t‖ ^ 2 : ℝ) : ℍ) := by
  let toH : ℝ →L[ℝ] ℍ := ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ)
  have htoH : ∀ r : ℝ, toH r = (r : ℍ) := fun r ↦ by
    ext <;> simp [toH]
  have hcast : ((∫ t : ℝ, ‖f t‖ ^ 2 : ℝ) : ℍ) = ∫ t : ℝ, ((‖f t‖ ^ 2 : ℝ) : ℍ) := by
    rw [← htoH, ← toH.integral_comp_comm hf.norm.integrable_sq]
    simp [htoH]
  rw [quatL2Inner_def, hcast]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

/-- Decomposition of the quaternion $L^2(\mathbb{R}, \mathbb{H})$ inner product into its two
$\mathbb{C}_{e_2}$-slice components. -/
theorem quatL2Inner_eq_kernelSlice {f g : ℝ → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    quatL2Inner f g =
      kernelSliceCLE
        (∫ t : ℝ, ksPart1 f t * star (ksPart1 g t) + star (ksPart2 f t) * ksPart2 g t,
         ∫ t : ℝ, ksPart2 f t * star (ksPart1 g t) - star (ksPart1 f t) * ksPart2 g t) := by
  obtain ⟨hf1, hf2⟩ := memLp_quat_two_iff_ks.mp hf
  obtain ⟨hg1, hg2⟩ := memLp_quat_two_iff_ks.mp hg
  have hf1_star : MemLp (fun t : ℝ ↦ star (ksPart1 f t)) 2 volume :=
    hf1.norm.mono' hf1.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [norm_star])
  have hf2_star : MemLp (fun t : ℝ ↦ star (ksPart2 f t)) 2 volume :=
    hf2.norm.mono' hf2.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [norm_star])
  have hg1_star : MemLp (fun t : ℝ ↦ star (ksPart1 g t)) 2 volume :=
    hg1.norm.mono' hg1.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [norm_star])
  have hint_a : Integrable
      (fun t : ℝ ↦ ksPart1 f t * star (ksPart1 g t) + star (ksPart2 f t) * ksPart2 g t) volume :=
    (hf1.integrable_mul hg1_star).add (hf2_star.integrable_mul hg2)
  have hint_b : Integrable
      (fun t : ℝ ↦ ksPart2 f t * star (ksPart1 g t) - star (ksPart1 f t) * ksPart2 g t) volume :=
    (hf2.integrable_mul hg1_star).sub (hf1_star.integrable_mul hg2)
  rw [quatL2Inner_def, ← integral_kernelSlice hint_a hint_b]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  conv_lhs => rw [← kernelSliceCLE_ksParts f t, ← kernelSliceCLE_ksParts g t]
  rw [star_kernelSlice, kernelSlice_mul]
  congr 1
  simp only [mul_neg, neg_neg, sub_eq_add_neg]

end FunctionSpaces

end Papers.arxiv_2110_15280

end
