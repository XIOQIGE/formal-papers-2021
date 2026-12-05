module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric Algebra for Conics (GAC): Basis, Embedding, and IPNS Conic Matrices

This module formalizes Section 2 (``, lines 237–375) of Anna Derevianko and
Petr Vašík, *"Solver-free optimal control for Linear Dynamical Switched System by means of
Geometric Algebra"* (`arXiv:2103.13803v1`):

* The 8D space `ConicSpace` ($\mathbb{R}^{5,3}$) with basis
  $\bar{n}_+, \bar{n}_-, \bar{n}_\times, e_1, e_2, n_+, n_-, n_\times$ (`\eqref{basis}`, L251),
  nondegenerate `gacQuadraticForm` of signature $(5, 3)$, and `GAC` ($\mathbb{G}_{5,3}$, Def. 1).
* The plane embedding `conicEmbed` / `conicEmbedEuc` (`\eqref{embedding}`, L256), `gacEmbed`,
  conformal cone `conicCone` and homogeneous cone `homogConicCone` (L258), `\eqref{distance}`
  (L269), and injective CRA inclusion `craToGac : CRA →ₐ[ℝ] GAC`.
* The IPNS conic representation `ipnsSet` (lines 294–308), `conicMatrix` (`\eqref{conic_matrix}`,
  lines 313–315) and inner-product entries (lines 319–321, with repair and counterexample),
  axis-aligned and rotated ellipse IPNS vectors (`\eqref{ellipse_axis_aligned_IPNS}`, line 344;
  `\eqref{ellipse_IPNS}`, lines 348–352), and Remark 1 (``, lines 369–374).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

open Matrix

/-- The 8-dimensional underlying vector space $\mathbb{R}^{5,3}$ of Geometric Algebra for Conics
(GAC), equipped with coordinates in the ordered basis
$(\bar{n}_+, \bar{n}_-, \bar{n}_\times, e_1, e_2, n_+, n_-, n_\times)$ of `\eqref{basis}`
(`sws_plain.tex`, line 251). -/
abbrev ConicSpace : Type := Fin 8 → ℝ

/-- The standard basis vector $e_i \in \mathbb{R}^8$ at index $i \in \mathrm{Fin}\,8$. -/
def stdBasisVec (i : Fin 8) : ConicSpace :=
  Pi.single i 1

@[simp]
theorem stdBasisVec_apply (i j : Fin 8) :
    stdBasisVec i j = if j = i then 1 else 0 := by
  unfold stdBasisVec
  exact Pi.single_apply i (1 : ℝ) j

/-- First origin null basis vector $\bar{n}_+$ (index 0 in `\eqref{basis}`, line 251). -/
def nBarPlus : ConicSpace := stdBasisVec 0

/-- Second origin null basis vector $\bar{n}_-$ (index 1 in `\eqref{basis}`, line 251). -/
def nBarMinus : ConicSpace := stdBasisVec 1

/-- Third origin null basis vector $\bar{n}_\times$ (index 2 in `\eqref{basis}`, line 251). -/
def nBarCross : ConicSpace := stdBasisVec 2

/-- First Euclidean plane basis vector $e_1$ (index 3 in `\eqref{basis}`, line 251). -/
def e1 : ConicSpace := stdBasisVec 3

/-- Second Euclidean plane basis vector $e_2$ (index 4 in `\eqref{basis}`, line 251). -/
def e2 : ConicSpace := stdBasisVec 4

/-- First infinity null basis vector $n_+$ (index 5 in `\eqref{basis}`, line 251). -/
def nPlus : ConicSpace := stdBasisVec 5

/-- Second infinity null basis vector $n_-$ (index 6 in `\eqref{basis}`, line 251). -/
def nMinus : ConicSpace := stdBasisVec 6

/-- Third infinity null basis vector $n_\times$ (index 7 in `\eqref{basis}`, line 251). -/
def nCross : ConicSpace := stdBasisVec 7

theorem nBarPlus_def : nBarPlus = stdBasisVec 0 := by rfl
theorem nBarMinus_def : nBarMinus = stdBasisVec 1 := by rfl
theorem nBarCross_def : nBarCross = stdBasisVec 2 := by rfl
theorem e1_def : e1 = stdBasisVec 3 := by rfl
theorem e2_def : e2 = stdBasisVec 4 := by rfl
theorem nPlus_def : nPlus = stdBasisVec 5 := by rfl
theorem nMinus_def : nMinus = stdBasisVec 6 := by rfl
theorem nCross_def : nCross = stdBasisVec 7 := by rfl

@[simp]
theorem nBarPlus_apply (j : Fin 8) : nBarPlus j = if j = 0 then 1 else 0 :=
  stdBasisVec_apply 0 j

@[simp]
theorem nBarMinus_apply (j : Fin 8) : nBarMinus j = if j = 1 then 1 else 0 :=
  stdBasisVec_apply 1 j

@[simp]
theorem nBarCross_apply (j : Fin 8) : nBarCross j = if j = 2 then 1 else 0 :=
  stdBasisVec_apply 2 j

@[simp]
theorem e1_apply (j : Fin 8) : e1 j = if j = 3 then 1 else 0 :=
  stdBasisVec_apply 3 j

@[simp]
theorem e2_apply (j : Fin 8) : e2 j = if j = 4 then 1 else 0 :=
  stdBasisVec_apply 4 j

@[simp]
theorem nPlus_apply (j : Fin 8) : nPlus j = if j = 5 then 1 else 0 :=
  stdBasisVec_apply 5 j

@[simp]
theorem nMinus_apply (j : Fin 8) : nMinus j = if j = 6 then 1 else 0 :=
  stdBasisVec_apply 6 j

@[simp]
theorem nCross_apply (j : Fin 8) : nCross j = if j = 7 then 1 else 0 :=
  stdBasisVec_apply 7 j

/-- Coordinate expansion of any vector $v \in \mathbb{R}^{5,3}$ in the basis `\eqref{basis}`
(`sws_plain.tex`, line 297):
$v = \bar{v}^+\bar{n}_+ + \bar{v}^-\bar{n}_- + \bar{v}^\times\bar{n}_\times + v^1 e_1 + v^2 e_2
  + v^+ n_+ + v^- n_- + v^\times n_\times$. -/
theorem conicSpace_eq_basis_sum (v : ConicSpace) :
    v = v 0 • nBarPlus + v 1 • nBarMinus + v 2 • nBarCross +
        v 3 • e1 + v 4 • e2 + v 5 • nPlus + v 6 • nMinus + v 7 • nCross := by
  ext i
  fin_cases i <;> simp [Pi.add_apply, Pi.smul_apply]

/-- The GAC inner product on `ConicSpace` ($\mathbb{R}^{5,3}$) in the Witt basis `\eqref{basis}`
(lines 251–254, 269, 300), where $e_1 \cdot e_1 = e_2 \cdot e_2 = 1$, the Witt pairs satisfy
$\bar{n}_+ \cdot n_+ = \bar{n}_- \cdot n_- = \bar{n}_\times \cdot n_\times = -1$, and all other
pairs of basis vectors are orthogonal. -/
def gacInner (u v : ConicSpace) : ℝ :=
  u 3 * v 3 + u 4 * v 4 -
    (u 0 * v 5 + u 5 * v 0) -
    (u 1 * v 6 + u 6 * v 1) -
    (u 2 * v 7 + u 7 * v 2)

theorem gacInner_def (u v : ConicSpace) :
    gacInner u v =
      u 3 * v 3 + u 4 * v 4 -
        (u 0 * v 5 + u 5 * v 0) -
        (u 1 * v 6 + u 6 * v 1) -
        (u 2 * v 7 + u 7 * v 2) := by rfl

/-- The GAC inner product is symmetric. -/
theorem gacInner_comm (u v : ConicSpace) : gacInner u v = gacInner v u := by
  unfold gacInner
  ring

@[simp]
theorem gacInner_zero_left (v : ConicSpace) : gacInner 0 v = 0 := by
  simp [gacInner]

@[simp]
theorem gacInner_zero_right (u : ConicSpace) : gacInner u 0 = 0 := by
  simp [gacInner]

theorem gacInner_add_left (u₁ u₂ v : ConicSpace) :
    gacInner (u₁ + u₂) v = gacInner u₁ v + gacInner u₂ v := by
  unfold gacInner
  simp only [Pi.add_apply]
  ring

theorem gacInner_add_right (u v₁ v₂ : ConicSpace) :
    gacInner u (v₁ + v₂) = gacInner u v₁ + gacInner u v₂ := by
  unfold gacInner
  simp only [Pi.add_apply]
  ring

theorem gacInner_smul_left (c : ℝ) (u v : ConicSpace) :
    gacInner (c • u) v = c * gacInner u v := by
  unfold gacInner
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem gacInner_smul_right (c : ℝ) (u v : ConicSpace) :
    gacInner u (c • v) = c * gacInner u v := by
  unfold gacInner
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem gacInner_sub_left (u₁ u₂ v : ConicSpace) :
    gacInner (u₁ - u₂) v = gacInner u₁ v - gacInner u₂ v := by
  unfold gacInner
  simp only [Pi.sub_apply]
  ring

theorem gacInner_sub_right (u v₁ v₂ : ConicSpace) :
    gacInner u (v₁ - v₂) = gacInner u v₁ - gacInner u v₂ := by
  unfold gacInner
  simp only [Pi.sub_apply]
  ring

/-- The GAC inner product packaged as a symmetric bilinear form on `ConicSpace`. -/
def gacBilin : LinearMap.BilinForm ℝ ConicSpace :=
  LinearMap.mk₂ ℝ gacInner gacInner_add_left gacInner_smul_left
    gacInner_add_right gacInner_smul_right

@[simp]
theorem gacBilin_apply (u v : ConicSpace) : gacBilin u v = gacInner u v := by rfl

/-- The GAC quadratic form $Q(v) = v \cdot v$ on `ConicSpace` ($\mathbb{R}^{5,3}$). -/
def gacQuadraticForm : QuadraticForm ℝ ConicSpace :=
  gacBilin.toQuadraticMap

@[simp]
theorem gacQuadraticForm_apply (v : ConicSpace) :
    gacQuadraticForm v = gacInner v v := by rfl

/-- The polar bilinear form of `gacQuadraticForm` satisfies
$\mathrm{polar}(Q)(u, v) = 2(u \cdot v)$. -/
theorem gacQuadraticForm_polar (u v : ConicSpace) :
    QuadraticMap.polar gacQuadraticForm u v = 2 * gacInner u v := by
  simp only [QuadraticMap.polar, gacQuadraticForm_apply, gacInner_add_left, gacInner_add_right,
    gacInner_comm v u]
  ring

@[simp] theorem gacInner_e1_e1 : gacInner e1 e1 = 1 := by unfold gacInner; simp
@[simp] theorem gacInner_e2_e2 : gacInner e2 e2 = 1 := by unfold gacInner; simp
@[simp] theorem gacInner_e1_e2 : gacInner e1 e2 = 0 := by unfold gacInner; simp
@[simp] theorem gacInner_nBarPlus_nPlus : gacInner nBarPlus nPlus = -1 := by unfold gacInner; simp
@[simp] theorem gacInner_nPlus_nBarPlus : gacInner nPlus nBarPlus = -1 := by unfold gacInner; simp
@[simp] theorem gacInner_nBarMinus_nMinus : gacInner nBarMinus nMinus = -1 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nMinus_nBarMinus : gacInner nMinus nBarMinus = -1 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nBarCross_nCross : gacInner nBarCross nCross = -1 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nCross_nBarCross : gacInner nCross nBarCross = -1 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nBarPlus_self : gacInner nBarPlus nBarPlus = 0 := by unfold gacInner; simp
@[simp] theorem gacInner_nBarMinus_self : gacInner nBarMinus nBarMinus = 0 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nBarCross_self : gacInner nBarCross nBarCross = 0 := by
  unfold gacInner; simp
@[simp] theorem gacInner_nPlus_self : gacInner nPlus nPlus = 0 := by unfold gacInner; simp
@[simp] theorem gacInner_nMinus_self : gacInner nMinus nMinus = 0 := by unfold gacInner; simp
@[simp] theorem gacInner_nCross_self : gacInner nCross nCross = 0 := by unfold gacInner; simp

/-- Signature $(5, 3)$ decomposition of `gacQuadraticForm`: for every $v \in \mathbb{R}^{5,3}$,
$Q(v)$ decomposes as a sum of 5 positive squares minus 3 negative squares under the Witt change
of variables $\bar{n}_i, n_i \leftrightarrow \frac{1}{\sqrt{2}}(\bar{n}_i \mp n_i)$. -/
theorem gacQuadraticForm_signature_five_three (v : ConicSpace) :
    gacQuadraticForm v =
      (v 3) ^ 2 + (v 4) ^ 2 +
      ((v 0 - v 5) / Real.sqrt 2) ^ 2 +
      ((v 1 - v 6) / Real.sqrt 2) ^ 2 +
      ((v 2 - v 7) / Real.sqrt 2) ^ 2 -
      (((v 0 + v 5) / Real.sqrt 2) ^ 2 +
       ((v 1 + v 6) / Real.sqrt 2) ^ 2 +
       ((v 2 + v 7) / Real.sqrt 2) ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [gacQuadraticForm_apply, gacInner_def]
  simp only [div_pow, h2]
  ring

/-- `gacQuadraticForm` is equivalent to `QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, 1, 1, -1,
-1, -1]` via the explicit Witt change of variables and its inverse. -/
theorem gacQuadraticForm_equiv_weightedSumSquares :
    QuadraticMap.Equivalent gacQuadraticForm
      (QuadraticMap.weightedSumSquares ℝ (![1, 1, 1, 1, 1, -1, -1, -1] : Fin 8 → ℝ)) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨{
    toFun := fun v => ![v 3, v 4, (v 0 - v 5) / Real.sqrt 2, (v 1 - v 6) / Real.sqrt 2,
      (v 2 - v 7) / Real.sqrt 2, (v 0 + v 5) / Real.sqrt 2,
      (v 1 + v 6) / Real.sqrt 2, (v 2 + v 7) / Real.sqrt 2]
    invFun := fun w => ![(w 2 + w 5) / Real.sqrt 2, (w 3 + w 6) / Real.sqrt 2,
      (w 4 + w 7) / Real.sqrt 2, w 0, w 1, (w 5 - w 2) / Real.sqrt 2,
      (w 6 - w 3) / Real.sqrt 2, (w 7 - w 4) / Real.sqrt 2]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun _ => by ext i; fin_cases i <;> simp <;> field_simp <;> simp [h2] <;> ring
    right_inv := fun _ => by ext i; fin_cases i <;> simp <;> field_simp <;> simp [h2] <;> ring
    map_app' := fun v => by
      rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_eight,
        gacQuadraticForm_signature_five_three]; simp; ring }⟩

/-- Canonical Mathlib signature of `gacQuadraticForm`: `sigPos = 5` and `sigNeg = 3`. -/
theorem gacQuadraticForm_sigPos_sigNeg :
    sigPos gacQuadraticForm = 5 ∧ sigNeg gacQuadraticForm = 3 := by
  have hpos : {i : Fin 8 | 0 < (![1, 1, 1, 1, 1, -1, -1, -1] : Fin 8 → ℝ) i} =
      (({0, 1, 2, 3, 4} : Finset (Fin 8)) : Set (Fin 8)) := by ext i; fin_cases i <;> norm_num
  have hneg : {i : Fin 8 | (![1, 1, 1, 1, 1, -1, -1, -1] : Fin 8 → ℝ) i < 0} =
      (({5, 6, 7} : Finset (Fin 8)) : Set (Fin 8)) := by ext i; fin_cases i <;> norm_num
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares gacQuadraticForm_equiv_weightedSumSquares,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares gacQuadraticForm_equiv_weightedSumSquares,
    hpos, hneg, Set.ncard_coe_finset, Set.ncard_coe_finset]; decide

/-- The GAC inner product `gacInner` is nondegenerate on `ConicSpace`. -/
theorem gacInner_nondegenerate (u : ConicSpace) (hu : ∀ v, gacInner u v = 0) : u = 0 := by
  ext i; fin_cases i <;> first
    | simpa [gacInner] using hu nPlus | simpa [gacInner] using hu nMinus
    | simpa [gacInner] using hu nCross | simpa [gacInner] using hu e1
    | simpa [gacInner] using hu e2 | simpa [gacInner] using hu nBarPlus
    | simpa [gacInner] using hu nBarMinus | simpa [gacInner] using hu nBarCross

/-- The GAC quadratic form `gacQuadraticForm` is nondegenerate. -/
theorem gacQuadraticForm_nondegenerate : gacQuadraticForm.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    eq_bot_iff]
  intro u hu; rw [Submodule.mem_bot]
  exact gacInner_nondegenerate u fun v => by
    simpa [gacQuadraticForm_polar] using LinearMap.congr_fun hu v

/-- **Definition 1** (`sws_plain.tex`, lines 259–261): Geometric Algebra for Conics (GAC) is the
Clifford algebra $\mathbb{G}_{5,3} = \mathrm{Cl}(\mathbb{R}^{5,3}, Q_{\mathrm{GAC}})$. -/
abbrev GAC : Type := CliffordAlgebra gacQuadraticForm

/-- The canonical linear embedding $\iota : \mathbb{R}^{5,3} \to \mathbb{G}_{5,3}$ of 1-vectors
into `GAC`. -/
abbrev ιGAC : ConicSpace →ₗ[ℝ] GAC := CliffordAlgebra.ι gacQuadraticForm

/-- **Equation (2)** (`\eqref{embedding}`, `sws_plain.tex`, line 256): The GAC plane embedding
$\mathcal{C} : \mathbb{R}^2 \to \mathbb{R}^{5,3}$ defined by
$\mathcal{C}(x, y) = \bar{n}_+ + x e_1 + y e_2 + \frac{1}{2}(x^2 + y^2)n_+
  + \frac{1}{2}(x^2 - y^2)n_- + x y n_\times$. -/
def conicEmbed (p : ℝ × ℝ) : ConicSpace :=
  nBarPlus + p.1 • e1 + p.2 • e2 +
    ((1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) • nPlus +
    ((1 / 2 : ℝ) * (p.1 ^ 2 - p.2 ^ 2)) • nMinus +
    (p.1 * p.2) • nCross

theorem conicEmbed_def (p : ℝ × ℝ) :
    conicEmbed p =
      nBarPlus + p.1 • e1 + p.2 • e2 +
        ((1 / 2 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) • nPlus +
        ((1 / 2 : ℝ) * (p.1 ^ 2 - p.2 ^ 2)) • nMinus +
        (p.1 * p.2) • nCross := by rfl

@[simp] theorem conicEmbed_apply_zero (p : ℝ × ℝ) : conicEmbed p 0 = 1 := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_one (p : ℝ × ℝ) : conicEmbed p 1 = 0 := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_two (p : ℝ × ℝ) : conicEmbed p 2 = 0 := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_three (p : ℝ × ℝ) : conicEmbed p 3 = p.1 := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_four (p : ℝ × ℝ) : conicEmbed p 4 = p.2 := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_five (p : ℝ × ℝ) :
    conicEmbed p 5 = (1 / 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_six (p : ℝ × ℝ) :
    conicEmbed p 6 = (1 / 2) * (p.1 ^ 2 - p.2 ^ 2) := by
  simp [conicEmbed]
@[simp] theorem conicEmbed_apply_seven (p : ℝ × ℝ) :
    conicEmbed p 7 = p.1 * p.2 := by
  simp [conicEmbed]

/-- Basis expansion of `conicEmbed (x, y)` matching `\eqref{embedding}` (`sws_plain.tex`,
line 256). -/
theorem conicEmbed_eq_basis_sum (x y : ℝ) :
    conicEmbed (x, y) =
      nBarPlus + x • e1 + y • e2 +
        ((1 / 2) * (x ^ 2 + y ^ 2)) • nPlus +
        ((1 / 2) * (x ^ 2 - y ^ 2)) • nMinus +
        (x * y) • nCross := by rfl

/-- The origin $(0, 0) \in \mathbb{R}^2$ embeds to $\mathcal{C}(0, 0) = \bar{n}_+$
(`sws_plain.tex`, lines 253, 904). -/
@[simp]
theorem conicEmbed_origin : conicEmbed (0, 0) = nBarPlus := by
  rw [conicEmbed_eq_basis_sum]
  simp

/-- The conformal cone $\mathcal{C}one = \mathrm{im}(\mathcal{C}) \subset \mathbb{R}^{5,3}$
(`sws_plain.tex`, lines 254–258). -/
def conicCone : Set ConicSpace :=
  Set.range conicEmbed

theorem mem_conicCone_iff (v : ConicSpace) :
    v ∈ conicCone ↔ ∃ p : ℝ × ℝ, conicEmbed p = v := Iff.rfl

/-- Characterization of `conicCone` (`sws_plain.tex`, lines 256–258) by `v 0 = 1` and five
polynomial equations on `ConicSpace`. -/
theorem mem_conicCone_iff_equations (v : ConicSpace) :
    v ∈ conicCone ↔ v 0 = 1 ∧ v 1 = 0 ∧ v 2 = 0 ∧
      2 * v 5 = v 3 ^ 2 + v 4 ^ 2 ∧ 2 * v 6 = v 3 ^ 2 - v 4 ^ 2 ∧ v 7 = v 3 * v 4 :=
  ⟨fun ⟨_, h⟩ => by subst h; simp, fun ⟨h0, h1, h2, h5, h6, h7⟩ =>
    ⟨(v 3, v 4), by ext i; fin_cases i <;> simp <;> linarith⟩⟩

/-- Projective cone in `ConicSpace` (`sws_plain.tex`, line 258) cut out by five homogeneous
polynomials of degrees 1 and 2. -/
def homogConicCone : Set ConicSpace :=
  {v : ConicSpace | v 1 = 0 ∧ v 2 = 0 ∧ 2 * v 0 * v 5 - (v 3 ^ 2 + v 4 ^ 2) = 0 ∧
    2 * v 0 * v 6 - (v 3 ^ 2 - v 4 ^ 2) = 0 ∧ v 0 * v 7 - v 3 * v 4 = 0}

theorem mem_homogConicCone_iff (v : ConicSpace) :
    v ∈ homogConicCone ↔ v 1 = 0 ∧ v 2 = 0 ∧ 2 * v 0 * v 5 - (v 3 ^ 2 + v 4 ^ 2) = 0 ∧
      2 * v 0 * v 6 - (v 3 ^ 2 - v 4 ^ 2) = 0 ∧ v 0 * v 7 - v 3 * v 4 = 0 := Iff.rfl

/-- `homogConicCone` is closed under scalar multiplication. -/
theorem smul_mem_homogConicCone {c : ℝ} {v : ConicSpace} (hv : v ∈ homogConicCone) :
    c • v ∈ homogConicCone := by
  rcases hv with ⟨h1, h2, h5, h6, h7⟩
  refine ⟨by simp [h1], by simp [h2], ?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul] <;>
    first | linear_combination c ^ 2 * h5 | linear_combination c ^ 2 * h6 |
      linear_combination c ^ 2 * h7

/-- On the affine hyperplane $v_0 = 1$, `homogConicCone` coincides with `conicCone`. -/
theorem mem_conicCone_iff_mem_homogConicCone (v : ConicSpace) :
    v ∈ conicCone ↔ v ∈ homogConicCone ∧ v 0 = 1 := by
  rw [mem_conicCone_iff_equations, mem_homogConicCone_iff]
  refine ⟨fun ⟨h0, h1, h2, h5, h6, h7⟩ => ⟨⟨h1, h2, by rw [h0]; linarith,
    by rw [h0]; linarith, by rw [h0]; linarith⟩, h0⟩, fun ⟨⟨h1, h2, h5, h6, h7⟩, h0⟩ => ?_⟩
  rw [h0] at h5 h6 h7; exact ⟨h0, h1, h2, by linarith, by linarith, by linarith⟩

/-- On $v_0 \neq 0$, `homogConicCone` consists of nonzero scalar multiples of `conicEmbed`. -/
theorem mem_homogConicCone_iff_exists_smul_conicEmbed {v : ConicSpace} (hv0 : v 0 ≠ 0) :
    v ∈ homogConicCone ↔ ∃ (c : ℝ) (p : ℝ × ℝ), c ≠ 0 ∧ v = c • conicEmbed p := by
  refine ⟨fun ⟨h1, h2, h5, h6, h7⟩ => ⟨v 0, (v 3 / v 0, v 4 / v 0), hv0,
    by ext i; fin_cases i <;> simp [h1, h2] <;> field_simp [hv0] <;> linarith⟩, ?_⟩
  rintro ⟨c, p, _, rfl⟩
  exact smul_mem_homogConicCone ((mem_conicCone_iff_mem_homogConicCone _).mp ⟨p, rfl⟩).1

/-- Lift of the plane embedding $\mathcal{C} : \mathbb{R}^2 \to \mathbb{R}^{5,3}$ into the
Clifford algebra `GAC` ($\mathbb{G}_{5,3}$). -/
def gacEmbed (p : ℝ × ℝ) : GAC :=
  ιGAC (conicEmbed p)

theorem gacEmbed_apply (p : ℝ × ℝ) : gacEmbed p = ιGAC (conicEmbed p) := by rfl

theorem gacEmbed_origin : gacEmbed (0, 0) = ιGAC nBarPlus := by
  rw [gacEmbed_apply, conicEmbed_origin]

/-- The Compass Ruler Algebra (CRA, $\mathbb{G}_{3,1}$) plane embedding
$(x, y) \mapsto \bar{n}_+ + x e_1 + y e_2 + \frac{1}{2}(x^2 + y^2)n_+$
(`sws_plain.tex`, lines 243–246, 267). -/
def craEmbed (p : ℝ × ℝ) : ConicSpace :=
  nBarPlus + p.1 • e1 + p.2 • e2 + ((1 / 2) * (p.1 ^ 2 + p.2 ^ 2)) • nPlus

/-- Up to the last two terms $\frac{1}{2}(x^2 - y^2)n_- + x y n_\times$, the GAC embedding
`\eqref{embedding}` agrees with the CRA embedding (`sws_plain.tex`, line 267). -/
theorem conicEmbed_eq_craEmbed_add (x y : ℝ) :
    conicEmbed (x, y) =
      craEmbed (x, y) + ((1 / 2) * (x ^ 2 - y ^ 2)) • nMinus + (x * y) • nCross := by rfl

/-- **Equation (3)** (`\eqref{distance}`, `sws_plain.tex`, line 269): The GAC inner product of two
embedded planar points equals $-\frac{1}{2}\|\mathbf{x} - \mathbf{y}\|^2$. -/
theorem gacInner_conicEmbed (x y : ℝ × ℝ) :
    gacInner (conicEmbed x) (conicEmbed y) =
      -(1 / 2 : ℝ) * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by
  rw [gacInner_def]
  simp only [conicEmbed_apply_zero, conicEmbed_apply_one, conicEmbed_apply_two,
    conicEmbed_apply_three, conicEmbed_apply_four, conicEmbed_apply_five,
    conicEmbed_apply_six, conicEmbed_apply_seven]
  ring

/-- The GAC embedding `\eqref{embedding}` (`sws_plain.tex`, lines 256, 269) on
`EuclideanSpace ℝ (Fin 2)`. -/
def conicEmbedEuc (x : EuclideanSpace ℝ (Fin 2)) : ConicSpace := conicEmbed (x 0, x 1)

theorem conicEmbedEuc_def :
    conicEmbedEuc = fun x : EuclideanSpace ℝ (Fin 2) => conicEmbed (x 0, x 1) := by rfl

theorem conicEmbedEuc_apply (x : EuclideanSpace ℝ (Fin 2)) :
    conicEmbedEuc x = conicEmbed (x 0, x 1) := by rfl

/-- **Equation (3)** (`\eqref{distance}`, line 269) in `EuclideanSpace ℝ (Fin 2)` norm. -/
theorem gacInner_conicEmbedEuc (x y : EuclideanSpace ℝ (Fin 2)) :
    gacInner (conicEmbedEuc x) (conicEmbedEuc y) = -(1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [conicEmbedEuc_apply, conicEmbedEuc_apply, gacInner_conicEmbed,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]

/-- The GAC inner product of two embedded points coincides with their CRA inner product
(`sws_plain.tex`, lines 267–270). -/
theorem gacInner_craEmbed (x y : ℝ × ℝ) :
    gacInner (craEmbed x) (craEmbed y) = gacInner (conicEmbed x) (conicEmbed y) := by
  rw [gacInner_conicEmbed]
  unfold craEmbed gacInner
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nBarPlus_apply, e1_apply, e2_apply,
    nPlus_apply]
  norm_num
  ring

/-- Every embedded planar point $\mathcal{C}(\mathbf{x})$ is a null vector in $\mathbb{R}^{5,3}$
(`sws_plain.tex`, line 271). -/
@[simp]
theorem gacInner_conicEmbed_self (x : ℝ × ℝ) :
    gacInner (conicEmbed x) (conicEmbed x) = 0 := by
  rw [gacInner_conicEmbed]
  ring

theorem gacQuadraticForm_conicEmbed (x : ℝ × ℝ) :
    gacQuadraticForm (conicEmbed x) = 0 :=
  gacInner_conicEmbed_self x

/-- In the Clifford algebra `GAC`, every embedded planar point squares to zero:
$(\iota(\mathcal{C}(\mathbf{x})))^2 = 0$. -/
theorem gacEmbed_mul_self (x : ℝ × ℝ) :
    gacEmbed x * gacEmbed x = 0 := by
  rw [gacEmbed_apply, CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_conicEmbed, map_zero]

/-- Inner product of an embedded point $\mathcal{C}(\mathbf{x})$ with the origin vector
$\bar{n}_+ = \mathcal{C}(0, 0)$ equals $-\frac{1}{2}(x_1^2 + x_2^2)$. -/
theorem gacInner_nBarPlus_conicEmbed (x : ℝ × ℝ) :
    gacInner nBarPlus (conicEmbed x) = -(1 / 2 : ℝ) * (x.1 ^ 2 + x.2 ^ 2) := by
  rw [← conicEmbed_origin, gacInner_conicEmbed]
  ring

/-- The Inner Product Null Space (IPNS) planar geometric entity represented by a 1-vector
$A_I \in \mathbb{R}^{5,3}$ (`sws_plain.tex`, line 294):
$A = \{\mathbf{x} \in \mathbb{R}^2 : \mathcal{C}(\mathbf{x}) \cdot A_I = 0\}$. -/
def ipnsSet (v : ConicSpace) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | gacInner (conicEmbed p) v = 0}

@[simp]
theorem mem_ipnsSet_iff (v : ConicSpace) (p : ℝ × ℝ) :
    p ∈ ipnsSet v ↔ gacInner (conicEmbed p) v = 0 := Iff.rfl

/-- Polynomial formula for the inner product of an embedded point $\mathcal{C}(x, y)$ with a
general vector $v \in \mathbb{R}^{5,3}$ (`sws_plain.tex`, line 300):
$\mathcal{C}(x, y) \cdot v = -\frac{1}{2}(\bar{v}^+ + \bar{v}^-)x^2 - \bar{v}^\times x y
  - \frac{1}{2}(\bar{v}^+ - \bar{v}^-)y^2 + v^1 x + v^2 y - v^+$. -/
theorem gacInner_conicEmbed_eq_poly (p : ℝ × ℝ) (v : ConicSpace) :
    gacInner (conicEmbed p) v =
      -(1 / 2 : ℝ) * (v 0 + v 1) * p.1 ^ 2 -
        v 2 * p.1 * p.2 -
        (1 / 2 : ℝ) * (v 0 - v 1) * p.2 ^ 2 +
        v 3 * p.1 + v 4 * p.2 - v 5 := by
  rw [gacInner_def]
  simp only [conicEmbed_apply_zero, conicEmbed_apply_one, conicEmbed_apply_two,
    conicEmbed_apply_three, conicEmbed_apply_four, conicEmbed_apply_five,
    conicEmbed_apply_six, conicEmbed_apply_seven]
  ring

/-- The two-dimensional subspace generated by the infinities $n_-, n_\times$ is orthogonal to all
embedded planar points (`sws_plain.tex`, line 303). -/
@[simp]
theorem gacInner_conicEmbed_nMinus_nCross (p : ℝ × ℝ) (a b : ℝ) :
    gacInner (conicEmbed p) (a • nMinus + b • nCross) = 0 := by
  rw [gacInner_conicEmbed_eq_poly]
  simp [Pi.add_apply, Pi.smul_apply]

/-- **Equation (6)** (`\eqref{conic}`, `sws_plain.tex`, line 307): The 6-parameter IPNS conic
vector $Q_I = \bar{v}^+\bar{n}_+ + \bar{v}^-\bar{n}_- + \bar{v}^\times\bar{n}_\times
  + v^1 e_1 + v^2 e_2 + v^+ n_+$. -/
def conicIPNS (vBarP vBarM vBarX v1 v2 vP : ℝ) : ConicSpace :=
  vBarP • nBarPlus + vBarM • nBarMinus + vBarX • nBarCross +
    v1 • e1 + v2 • e2 + vP • nPlus

@[simp] theorem conicIPNS_zero (a b c d e f : ℝ) : conicIPNS a b c d e f 0 = a := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_one (a b c d e f : ℝ) : conicIPNS a b c d e f 1 = b := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_two (a b c d e f : ℝ) : conicIPNS a b c d e f 2 = c := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_three (a b c d e f : ℝ) : conicIPNS a b c d e f 3 = d := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_four (a b c d e f : ℝ) : conicIPNS a b c d e f 4 = e := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_five (a b c d e f : ℝ) : conicIPNS a b c d e f 5 = f := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_six (a b c d e f : ℝ) : conicIPNS a b c d e f 6 = 0 := by
  simp [conicIPNS]
@[simp] theorem conicIPNS_seven (a b c d e f : ℝ) : conicIPNS a b c d e f 7 = 0 := by
  simp [conicIPNS]

/-- **Equation (7)** (`\eqref{conic_matrix}`, `sws_plain.tex`, lines 313–315): The $3 \times 3$
symmetric matrix $Q$ associated to an IPNS conic vector $Q_I \in \mathbb{R}^{5,3}$. -/
def conicMatrix (v : ConicSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(1 / 2 : ℝ) * (v 0 + v 1), -(1 / 2 : ℝ) * v 2, (1 / 2 : ℝ) * v 3;
     -(1 / 2 : ℝ) * v 2, -(1 / 2 : ℝ) * (v 0 - v 1), (1 / 2 : ℝ) * v 4;
     (1 / 2 : ℝ) * v 3, (1 / 2 : ℝ) * v 4, -v 5]

theorem conicMatrix_def (v : ConicSpace) :
    conicMatrix v =
      !![-(1 / 2 : ℝ) * (v 0 + v 1), -(1 / 2 : ℝ) * v 2, (1 / 2 : ℝ) * v 3;
         -(1 / 2 : ℝ) * v 2, -(1 / 2 : ℝ) * (v 0 - v 1), (1 / 2 : ℝ) * v 4;
         (1 / 2 : ℝ) * v 3, (1 / 2 : ℝ) * v 4, -v 5] := by rfl

/-- The conic matrix $Q$ of `\eqref{conic_matrix}` is always symmetric (`sws_plain.tex`,
lines 313–315, 511). -/
theorem conicMatrix_isSymm (v : ConicSpace) : (conicMatrix v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Homogeneous planar coordinates $(x, y, 1)^T \in \mathbb{R}^3$ of a point $(x, y) \in
\mathbb{R}^2$. -/
def homogVec (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![p.1, p.2, 1]

@[simp] theorem homogVec_zero (p : ℝ × ℝ) : homogVec p 0 = p.1 := by rfl
@[simp] theorem homogVec_one (p : ℝ × ℝ) : homogVec p 1 = p.2 := by rfl
@[simp] theorem homogVec_two (p : ℝ × ℝ) : homogVec p 2 = 1 := by rfl

/-- The quadratic form of `conicMatrix v` on homogeneous coordinates $(x, y, 1)^T$ agrees with
the GAC inner product $\mathcal{C}(x, y) \cdot v$ (`sws_plain.tex`, lines 300–316). -/
theorem homogVec_conicMatrix_quad (p : ℝ × ℝ) (v : ConicSpace) :
    dotProduct (homogVec p) ((conicMatrix v).mulVec (homogVec p)) =
      gacInner (conicEmbed p) v := by
  rw [gacInner_conicEmbed_eq_poly]
  simp only [dotProduct, mulVec, Fin.sum_univ_three, homogVec_zero, homogVec_one, homogVec_two]
  change p.1 * (-(1 / 2 : ℝ) * (v 0 + v 1) * p.1 + -(1 / 2 : ℝ) * v 2 * p.2 +
      (1 / 2 : ℝ) * v 3 * 1) +
    p.2 * (-(1 / 2 : ℝ) * v 2 * p.1 + -(1 / 2 : ℝ) * (v 0 - v 1) * p.2 +
      (1 / 2 : ℝ) * v 4 * 1) +
    1 * ((1 / 2 : ℝ) * v 3 * p.1 + (1 / 2 : ℝ) * v 4 * p.2 + -v 5 * 1) = _
  ring

/-- Inner-product extraction formulas for the off-diagonal, linear, and constant entries
$q_{12}, q_{13}, q_{23}, q_{33}$ of `conicMatrix` (`sws_plain.tex`, lines 319–321), and the
sharp repaired extraction formulas $q_{11} = Q_I \cdot \frac{1}{2}(n_+ + n_-)$ and
$q_{22} = Q_I \cdot \frac{1}{2}(n_+ - n_-)$ matching `\eqref{conic_matrix}`. -/
theorem conicMatrix_entries_eq_gacInner (v : ConicSpace) :
    conicMatrix v 0 0 = gacInner v ((1 / 2 : ℝ) • (nPlus + nMinus)) ∧
    conicMatrix v 1 1 = gacInner v ((1 / 2 : ℝ) • (nPlus - nMinus)) ∧
    conicMatrix v 0 1 = gacInner v ((1 / 2 : ℝ) • nCross) ∧
    conicMatrix v 1 0 = gacInner v ((1 / 2 : ℝ) • nCross) ∧
    conicMatrix v 0 2 = gacInner v ((1 / 2 : ℝ) • e1) ∧
    conicMatrix v 2 0 = gacInner v ((1 / 2 : ℝ) • e1) ∧
    conicMatrix v 1 2 = gacInner v ((1 / 2 : ℝ) • e2) ∧
    conicMatrix v 2 1 = gacInner v ((1 / 2 : ℝ) • e2) ∧
    conicMatrix v 2 2 = gacInner v nBarPlus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold conicMatrix gacInner
     simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nPlus_apply,
       nMinus_apply, nCross_apply, e1_apply, e2_apply, nBarPlus_apply]
     norm_num) <;> ring

/-- Counterexample showing that the printed signs $\frac{1}{2}(n_+ - n_-)$ for $q_{11}$ and
$\frac{1}{2}(n_+ + n_-)$ for $q_{22}$ on lines 319–320 of `sws_plain.tex` are swapped relative to
`\eqref{conic_matrix}` whenever $\bar{v}^- \neq 0$ (e.g. for $Q_I = \bar{n}_-$). See
`README.md` (`## Formalization Notes`). -/
theorem errata_conicMatrix_q11_q22_sign_swap_counterexample :
    conicMatrix nBarMinus 0 0 ≠ gacInner nBarMinus ((1 / 2 : ℝ) • (nPlus - nMinus)) ∧
    conicMatrix nBarMinus 1 1 ≠ gacInner nBarMinus ((1 / 2 : ℝ) • (nPlus + nMinus)) := by
  unfold conicMatrix gacInner
  simp only [nBarMinus_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, nPlus_apply,
    nMinus_apply, smul_eq_mul]
  norm_num

/-- **Equation (8)** (`\eqref{ellipse_axis_aligned_IPNS}`, `sws_plain.tex`, line 344, and
normalized form in Examples 1 & 3, lines 607, 752): Unnormalized IPNS vector
$(a^2 + b^2)\bar{n}_+ - (a^2 - b^2)\bar{n}_- - a^2 b^2 n_+$ for an origin-centered axis-aligned
ellipse $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$ with semi-axes $a, b > 0$ (repairing the
printed signs `+(a^2 - b^2)\bar{n}_-` and missing minus before `a^2 b^2 n_+` on line 344). -/
def axisAlignedEllipseIPNS (a b : ℝ) : ConicSpace :=
  conicIPNS (a ^ 2 + b ^ 2) (b ^ 2 - a ^ 2) 0 0 0 (-(a ^ 2 * b ^ 2))

/-- Counterexample showing that taking `+(a^2 - b^2)\bar{n}_-` as printed on line 344 of
`sws_plain.tex` (`\eqref{ellipse_axis_aligned_IPNS}`) swaps the semi-axes $a$ and $b$: for
$(a, b) = (2, 4)$, the vertex $(2, 0)$ fails to lie on the IPNS zero set of
$(a^2 + b^2)\bar{n}_+ + (a^2 - b^2)\bar{n}_- - a^2 b^2 n_+$. See `README.md`
(`## Formalization Notes`). -/
theorem errata_axisAlignedEllipseIPNS_sign_counterexample :
    (2, 0) ∉ ipnsSet (conicIPNS ((2 : ℝ) ^ 2 + 4 ^ 2) (2 ^ 2 - 4 ^ 2) 0 0 0 (-(2 ^ 2 * 4 ^ 2))) ∧
    (2, 0) ∈ ipnsSet (axisAlignedEllipseIPNS 2 4) := by
  refine ⟨?_, ?_⟩
  · rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
    simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
      conicIPNS_five]
    norm_num
  · rw [mem_ipnsSet_iff, axisAlignedEllipseIPNS, gacInner_conicEmbed_eq_poly]
    simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
      conicIPNS_five]
    norm_num

/-- Counterexample for the omitted `-` before `a^2 b^2 n_+` in `\eqref{ellipse_axis_aligned_IPNS}`
(`sws_plain.tex`, line 344): with `+ a^2 b^2 n_+`, `(2, 0)` also fails to lie on the IPNS set. -/
theorem errata_axisAlignedEllipseIPNS_plus_nPlus_counterexample :
    (2, 0) ∉ ipnsSet
      (conicIPNS ((2 : ℝ) ^ 2 + 4 ^ 2) (2 ^ 2 - 4 ^ 2) 0 0 0 (2 ^ 2 * 4 ^ 2)) := by
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five]; norm_num

/-- A point $(x, y) \in \mathbb{R}^2$ lies on `ipnsSet (axisAlignedEllipseIPNS a b)` (for
$a, b \neq 0$) if and only if $\frac{x^2}{a^2} + \frac{y^2}{b^2} = 1$. -/
theorem mem_ipnsSet_axisAlignedEllipseIPNS_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : ℝ × ℝ) :
    p ∈ ipnsSet (axisAlignedEllipseIPNS a b) ↔
      p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 = 1 := by
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
  simp only [axisAlignedEllipseIPNS, conicIPNS_zero, conicIPNS_one, conicIPNS_two,
    conicIPNS_three, conicIPNS_four, conicIPNS_five]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  constructor <;> intro h
  · rw [div_add_div _ _ ha2 hb2, div_eq_iff (mul_ne_zero ha2 hb2)]
    linarith
  · have h' : p.1 ^ 2 * b ^ 2 + a ^ 2 * p.2 ^ 2 = a ^ 2 * b ^ 2 := by
      have h1 := h
      rw [div_add_div _ _ ha2 hb2, div_eq_iff (mul_ne_zero ha2 hb2)] at h1
      linarith
    linarith

/-- Literally printed **Equation (9)** (`\eqref{ellipse_IPNS}`, `sws_plain.tex`, lines 348–352),
which writes `+ u α cos(2θ)` in the $e_1$-coefficient. -/
def printedEllipseIPNS (a b u v θ : ℝ) : ConicSpace :=
  let α := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)
  let β := 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)
  conicIPNS
    1
    (-(α * Real.cos (2 * θ)))
    (-(α * Real.sin (2 * θ)))
    (u + u * α * Real.cos (2 * θ) - v * α * Real.sin (2 * θ))
    (v + v * α * Real.cos (2 * θ) - u * α * Real.sin (2 * θ))
    ((1 / 2 : ℝ) * (u ^ 2 + v ^ 2 - β - (u ^ 2 - v ^ 2) * α * Real.cos (2 * θ) -
      2 * u * v * α * Real.sin (2 * θ)))

/-- **Equation (9)** (`\eqref{ellipse_IPNS}`, `sws_plain.tex`, lines 348–352, repaired):
Normalized IPNS vector of an ellipse with semi-axes $a, b$, center $(u, v) \in \mathbb{R}^2$,
and rotation angle $\theta$, where $\alpha = \frac{a^2 - b^2}{a^2 + b^2}$,
$\beta = \frac{2 a^2 b^2}{a^2 + b^2}$, and the $e_1$-coefficient is
$u - u\alpha\cos(2\theta) - v\alpha\sin(2\theta)$. -/
def ellipseIPNS (a b u v θ : ℝ) : ConicSpace :=
  let α := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)
  let β := 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)
  conicIPNS
    1
    (-(α * Real.cos (2 * θ)))
    (-(α * Real.sin (2 * θ)))
    (u - u * α * Real.cos (2 * θ) - v * α * Real.sin (2 * θ))
    (v + v * α * Real.cos (2 * θ) - u * α * Real.sin (2 * θ))
    ((1 / 2 : ℝ) * (u ^ 2 + v ^ 2 - β - (u ^ 2 - v ^ 2) * α * Real.cos (2 * θ) -
      2 * u * v * α * Real.sin (2 * θ)))

/-- Counterexample showing that the printed `+ u α cos(2θ)` sign in the $e_1$-coefficient of
`\eqref{ellipse_IPNS}` (`sws_plain.tex`, line 349) fails for non-origin-centered ellipses: for
$a = 2, b = 1, (u, v) = (1, 0), \theta = 0$, the major-axis vertex $(3, 0) = (u + a, v)$ does not
lie on `ipnsSet (printedEllipseIPNS 2 1 1 0 0)`, whereas it lies on
`ipnsSet (ellipseIPNS 2 1 1 0 0)`. See `README.md` (`## Formalization Notes`). -/
theorem errata_ellipseIPNS_e1_sign_counterexample :
    (3, 0) ∉ ipnsSet (printedEllipseIPNS 2 1 1 0 0) ∧
    (3, 0) ∈ ipnsSet (ellipseIPNS 2 1 1 0 0) := by
  refine ⟨?_, ?_⟩
  · rw [mem_ipnsSet_iff, printedEllipseIPNS, gacInner_conicEmbed_eq_poly]
    simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
      conicIPNS_five, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  · rw [mem_ipnsSet_iff, ellipseIPNS, gacInner_conicEmbed_eq_poly]
    simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
      conicIPNS_five, mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num

/-- A point $(x, y) \in \mathbb{R}^2$ lies on the general rotated, translated ellipse
`ipnsSet (ellipseIPNS a b u v θ)` ($a, b \neq 0$) if and only if
$\frac{((x - u)\cos\theta + (y - v)\sin\theta)^2}{a^2} +
  \frac{(-(x - u)\sin\theta + (y - v)\cos\theta)^2}{b^2} = 1$. -/
theorem mem_ipnsSet_ellipseIPNS_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (u v θ : ℝ) (p : ℝ × ℝ) :
    p ∈ ipnsSet (ellipseIPNS a b u v θ) ↔
      ((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 / a ^ 2 +
        (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 / b ^ 2 = 1 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hab : a ^ 2 + b ^ 2 ≠ 0 :=
    ne_of_gt (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb))
  have hc2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]
    ring
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hid :
      -(a ^ 2 + b ^ 2) * gacInner (conicEmbed p) (ellipseIPNS a b u v θ) =
        b ^ 2 * ((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 +
          a ^ 2 * (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 - a ^ 2 * b ^ 2 := by
    rw [ellipseIPNS, gacInner_conicEmbed_eq_poly]
    simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
      conicIPNS_five]
    rw [hc2, hs2]
    field_simp [hab]
    ring_nf
    rw [hsin2]
    ring
  rw [mem_ipnsSet_iff]
  have hdiv :
      ((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 / a ^ 2 +
          (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 / b ^ 2 = 1 ↔
        b ^ 2 * ((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 +
          a ^ 2 * (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 - a ^ 2 * b ^ 2 = 0 := by
    rw [div_add_div _ _ ha2 hb2, div_eq_iff (mul_ne_zero ha2 hb2)]
    constructor <;> intro h <;> linarith
  rw [hdiv, ← hid, mul_eq_zero, neg_eq_zero, or_iff_right hab]

/-- For an origin-centered axis-aligned ellipse ($u = 0, v = 0, \theta = 0$), scaling the
normalized IPNS vector `ellipseIPNS a b 0 0 0` by $a^2 + b^2$ recovers
`axisAlignedEllipseIPNS a b`. -/
theorem smul_ellipseIPNS_origin_zero {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    (a ^ 2 + b ^ 2) • ellipseIPNS a b 0 0 0 = axisAlignedEllipseIPNS a b := by
  ext i
  fin_cases i
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 0) = axisAlignedEllipseIPNS a b 0
    simp [ellipseIPNS, axisAlignedEllipseIPNS]
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 1) = axisAlignedEllipseIPNS a b 1
    simp only [ellipseIPNS, axisAlignedEllipseIPNS, conicIPNS_one, mul_zero, Real.cos_zero,
      mul_one]
    field_simp [hab]
    ring
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 2) = axisAlignedEllipseIPNS a b 2
    simp [ellipseIPNS, axisAlignedEllipseIPNS]
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 3) = axisAlignedEllipseIPNS a b 3
    simp [ellipseIPNS, axisAlignedEllipseIPNS]
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 4) = axisAlignedEllipseIPNS a b 4
    simp [ellipseIPNS, axisAlignedEllipseIPNS]
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 5) = axisAlignedEllipseIPNS a b 5
    simp only [ellipseIPNS, axisAlignedEllipseIPNS, conicIPNS_five, mul_zero, Real.cos_zero,
      Real.sin_zero]
    field_simp [hab]
    ring
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 6) = axisAlignedEllipseIPNS a b 6
    simp [ellipseIPNS, axisAlignedEllipseIPNS]
  · change (a ^ 2 + b ^ 2) * (ellipseIPNS a b 0 0 0 7) = axisAlignedEllipseIPNS a b 7
    simp [ellipseIPNS, axisAlignedEllipseIPNS]

/-- **Remark 1** (``, `sws_plain.tex`, lines 369–374): The CRA IPNS representation
of a planar line $n_1 e_1 + n_2 e_2 + d n_+$ with normal vector $(n_1, n_2)$ and signed distance
$d$ from the origin. -/
def craLineIPNS (n₁ n₂ d : ℝ) : ConicSpace :=
  n₁ • e1 + n₂ • e2 + d • nPlus

/-- A planar point $(x, y)$ lies on the CRA line `ipnsSet (craLineIPNS n₁ n₂ d)` if and only if
$n_1 x + n_2 y - d = 0$ (`sws_plain.tex`, lines 300, 370–372). -/
theorem mem_ipnsSet_craLineIPNS_iff (n₁ n₂ d : ℝ) (p : ℝ × ℝ) :
    p ∈ ipnsSet (craLineIPNS n₁ n₂ d) ↔ n₁ * p.1 + n₂ * p.2 - d = 0 := by
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly]
  simp only [craLineIPNS, Pi.add_apply, Pi.smul_apply, e1_apply, e2_apply, nPlus_apply]
  norm_num

/-! ## Compass Ruler Algebra (CRA, $\mathbb{G}_{3,1}$) Subalgebra -/

/-- 4D space $\mathbb{R}^{3,1}$ of CRA in basis $(\bar{n}_+, e_1, e_2, n_+)$. -/
abbrev CRASpace : Type := Fin 4 → ℝ

/-- The CRA quadratic form on `CRASpace` ($\mathbb{R}^{3,1}$). -/
def craQuadraticForm : QuadraticForm ℝ CRASpace :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ ℝ
    (fun u v : CRASpace => u 1 * v 1 + u 2 * v 2 - (u 0 * v 3 + u 3 * v 0))
    (fun _ _ _ => by dsimp; ring) (fun _ _ _ => by dsimp; ring)
    (fun _ _ _ => by dsimp; ring) (fun _ _ _ => by dsimp; ring)

@[simp] theorem craQuadraticForm_apply (v : CRASpace) :
    craQuadraticForm v = v 1 * v 1 + v 2 * v 2 - (v 0 * v 3 + v 3 * v 0) := by
  simp [craQuadraticForm]

/-- `craQuadraticForm` is equivalent to `QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, -1]`. -/
theorem craQuadraticForm_equiv_weightedSumSquares :
    QuadraticMap.Equivalent craQuadraticForm
      (QuadraticMap.weightedSumSquares ℝ (![1, 1, 1, -1] : Fin 4 → ℝ)) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨{
    toFun := fun v => ![v 1, v 2, (v 0 - v 3) / Real.sqrt 2, (v 0 + v 3) / Real.sqrt 2]
    invFun := fun w => ![(w 2 + w 3) / Real.sqrt 2, w 0, w 1, (w 3 - w 2) / Real.sqrt 2]
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring
    left_inv := fun _ => by ext i; fin_cases i <;> simp <;> field_simp <;> simp [h2] <;> ring
    right_inv := fun _ => by ext i; fin_cases i <;> simp <;> field_simp <;> simp [h2] <;> ring
    map_app' := fun v => by
      rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, craQuadraticForm_apply]
      simp; field_simp; simp [h2]; ring }⟩

/-- Canonical Mathlib signature of `craQuadraticForm`: `sigPos = 3` and `sigNeg = 1`. -/
theorem craQuadraticForm_sigPos_sigNeg :
    sigPos craQuadraticForm = 3 ∧ sigNeg craQuadraticForm = 1 := by
  have hp : {i : Fin 4 | 0 < (![1, 1, 1, -1] : Fin 4 → ℝ) i} =
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  have hn : {i : Fin 4 | (![1, 1, 1, -1] : Fin 4 → ℝ) i < 0} =
      (({3} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares craQuadraticForm_equiv_weightedSumSquares,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares craQuadraticForm_equiv_weightedSumSquares,
    hp, hn, Set.ncard_coe_finset, Set.ncard_coe_finset]; decide

/-- Compass Ruler Algebra $\mathbb{G}_{3,1} = \mathrm{Cl}(\mathbb{R}^{3,1}, Q_{\mathrm{CRA}})$. -/
abbrev CRA : Type := CliffordAlgebra craQuadraticForm

/-- Canonical 1-vector embedding `CRASpace →ₗ[ℝ] CRA`. -/
abbrev ιCRA : CRASpace →ₗ[ℝ] CRA := CliffordAlgebra.ι craQuadraticForm

/-- Isometric embedding of `CRASpace` into `ConicSpace` (`(0, 3, 4, 5)` -> Witt basis). -/
def craToConicSpace : craQuadraticForm →qᵢ gacQuadraticForm where
  toFun w := w 0 • nBarPlus + w 1 • e1 + w 2 • e2 + w 3 • nPlus
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  map_app' w := by rw [gacQuadraticForm_apply, craQuadraticForm_apply, gacInner_def]; simp

@[simp] theorem craToConicSpace_apply (w : CRASpace) :
    craToConicSpace w = w 0 • nBarPlus + w 1 • e1 + w 2 • e2 + w 3 • nPlus := by rfl

/-- Canonical algebra morphism `CRA →ₐ[ℝ] GAC` via `CliffordAlgebra.map`. -/
def craToGac : CRA →ₐ[ℝ] GAC := CliffordAlgebra.map craToConicSpace

@[simp] theorem craToGac_ι (w : CRASpace) :
    craToGac (ιCRA w) = ιGAC (craToConicSpace w) := CliffordAlgebra.map_apply_ι craToConicSpace w

/-- `craToConicSpace` and `craToGac` agree with `craEmbed` on `ConicSpace`. -/
theorem craToConicSpace_craEmbed (p : ℝ × ℝ) :
    craToConicSpace ![1, p.1, p.2, (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)] = craEmbed p := by
  ext i; fin_cases i <;> simp [craEmbed]

theorem craToGac_ι_craEmbed (p : ℝ × ℝ) :
    craToGac (ιCRA ![1, p.1, p.2, (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)]) = ιGAC (craEmbed p) := by
  rw [craToGac_ι, craToConicSpace_craEmbed]

/-- The CRA-to-GAC Clifford algebra homomorphism `craToGac : CRA →ₐ[ℝ] GAC` is injective. -/
theorem craToGac_injective : Function.Injective craToGac := by
  let g : ConicSpace →ₗ[ℝ] CRASpace := ⟨⟨fun v => ![v 0, v 3, v 4, v 5],
    fun _ _ => by ext i; fin_cases i <;> rfl⟩, fun _ _ => by ext i; fin_cases i <;> rfl⟩
  let Q' : QuadraticForm ℝ ConicSpace := craQuadraticForm.comp g
  let B : LinearMap.BilinForm ℝ ConicSpace := LinearMap.mk₂ ℝ
    (fun u v => u 1 * v 6 + u 6 * v 1 + u 2 * v 7 + u 7 * v 2)
    (fun _ _ _ => by dsimp; ring) (fun _ _ _ => by dsimp; ring)
    (fun _ _ _ => by dsimp; ring) (fun _ _ _ => by dsimp; ring)
  have hBQ : B.toQuadraticMap = Q' - gacQuadraticForm := by
    ext v; simp [B, Q', g, craQuadraticForm_apply, gacQuadraticForm_apply, gacInner_def]; ring
  have hgf : ∀ w : CRASpace, g (craToConicSpace w) = w := fun w => by
    ext i; fin_cases i <;> simp [g]
  let f' : craQuadraticForm →qᵢ Q' :=
    ⟨craToConicSpace.toLinearMap, fun w => by simp [Q', g]⟩
  let g' : Q' →qᵢ craQuadraticForm := ⟨g, fun _ => rfl⟩
  have hret : ∀ x : CRA,
      CliffordAlgebra.changeForm hBQ (craToGac x) = CliffordAlgebra.map f' x := by
    intro x; induction x using CliffordAlgebra.left_induction with
    | algebraMap r => simp [craToGac, CliffordAlgebra.changeForm_algebraMap]
    | add _ _ ha hb => simp [map_add, ha, hb]
    | ι_mul _ w hy =>
      have hBw : B (craToConicSpace w) = 0 := by ext v; simp [B]
      rw [map_mul, craToGac_ι, CliffordAlgebra.changeForm_ι_mul, hBw, map_zero,
        LinearMap.zero_apply, sub_zero, hy, map_mul, CliffordAlgebra.map_apply_ι]; rfl
  refine Function.HasLeftInverse.injective
    ⟨fun z => CliffordAlgebra.map g' (CliffordAlgebra.changeForm hBQ z), fun x => ?_⟩
  have hcomp : g'.comp f' = .id craQuadraticForm := QuadraticMap.Isometry.ext hgf
  dsimp only; rw [hret, ← AlgHom.comp_apply, CliffordAlgebra.map_comp_map, hcomp,
    CliffordAlgebra.map_id, AlgHom.id_apply]

end Papers.arxiv_2103_13803

end
