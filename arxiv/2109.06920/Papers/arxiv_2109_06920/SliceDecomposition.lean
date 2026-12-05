module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Altavilla, Samuele Mongodi, "Slice
   regular functions as covering maps and global $\star$-roots", arXiv:2109.06920,
   https://arxiv.org/abs/2109.06920, DOI: https://doi.org/10.1007/s12220-022-00945-9. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.SliceRegular.StarProduct
public import Papers.arxiv_2109_06920.StemFunctions

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Slice Product, Slice-Preserving Functions, and Four-Component Decomposition

Section 2 (`\label{secpreliminaries}`, second part) of A. Altavilla and S. Mongodi, *Slice
regular functions as covering maps and global $\star$-roots* (`arXiv:2109.06920`): quaternionic
scalar-vector product decomposition, stem product `stemMul`, $k$-th stem and slice $\star$-powers
`stemPow` and `sliceStarPow`, slice-preserving predicates `IsSlicePreservingStem` and
`IsSlicePreservingOn`, regular conjugation `stemConj`, symmetrization `stemSymmetrize` and its
spherical zero characterization, four-component decomposition $f = f_0 + f_1 i + f_2 j + f_3 k$,
and inner/cross-product $\star$-multiplication formulas.

## Main declarations

* `Papers.«arxiv-2109.06920».quatCross`,
  `Papers.«arxiv-2109.06920».quat_mul_eq_scalar_vec_decomp`: scalar-vector quaternionic product
  decomposition $qp = q_0 p_0 - \langle q_v, p_v \rangle + q_0 p_v + p_0 q_v + q_v \wedge p_v$.
* `Papers.«arxiv-2109.06920».stemMul`, `Papers.«arxiv-2109.06920».stemPow`,
  `Papers.«arxiv-2109.06920».sliceStarPow`,
  `Papers.«arxiv-2109.06920».induceSlice_mul_eq_sliceMul`,
  `Papers.«arxiv-2109.06920».induceSlice_pow_eq_sliceStarPow`: biquaternion product and $k$-th
  $\star$-power transfer between stem and slice functions.
* `Papers.«arxiv-2109.06920».IsSlicePreservingStem`,
  `Papers.«arxiv-2109.06920».IsSlicePreservingOn`,
  `Papers.«arxiv-2109.06920».isSlicePreservingOn_induceSlice_iff`: slice-preserving functions
  and pointwise $\star$-multiplication commutativity.
* `Papers.«arxiv-2109.06920».stemConj`, `Papers.«arxiv-2109.06920».stemSymmetrize`,
  `Papers.«arxiv-2109.06920».induceSlice_stemSymmetrize_eq_zero_iff_exists`: regular
  conjugation, symmetrization, and spherical zero theorem.
* `Papers.«arxiv-2109.06920».stemCoord`, `Papers.«arxiv-2109.06920».sliceCoord`,
  `Papers.«arxiv-2109.06920».stemScalarPart`, `Papers.«arxiv-2109.06920».stemVecPart`,
  `Papers.«arxiv-2109.06920».existsUnique_sliceCoord_decomposition`,
  `Papers.«arxiv-2109.06920».stemStarInner`, `Papers.«arxiv-2109.06920».stemStarCross`,
  `Papers.«arxiv-2109.06920».sliceMul_eq_star_decomp`: canonical $4$-component decomposition
  $f = f_0 + f_1 i + f_2 j + f_3 k$ and inner/cross $\star$-product identity.

## Source correspondence

`main.tex` (`\label{secpreliminaries}`): lines 264--276,
`\label{def_starprod}` (lines 340--374), and `\label{twoapproaches}` (lines 387--403).
Source discrepancies: None.
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace

namespace Papers.arxiv_2109_06920

/-! ### 1. Quaternionic scalar-vector product decomposition -/

section QuatScalarVec

/-- Vector cross product $q_v \wedge p_v = \frac{1}{2}(q_v p_v - p_v q_v)$ on the imaginary parts
of two quaternions. -/
noncomputable def quatCross (q p : ℍ) : ℍ :=
  (2⁻¹ : ℝ) • (q.im * p.im - p.im * q.im)

/-- Definitional unfolding of `quatCross`. -/
theorem quatCross_def (q p : ℍ) :
    quatCross q p = (2⁻¹ : ℝ) • (q.im * p.im - p.im * q.im) :=
  rfl

/-- Real part of `quatCross q p` vanishes. -/
@[simp, grind =]
theorem quatCross_re (q p : ℍ) : (quatCross q p).re = 0 := by
  rw [quatCross_def, Quaternion.re_smul, Quaternion.re_sub]
  simp only [Quaternion.re_mul, Quaternion.re_im, zero_mul, zero_sub]
  ring

/-- `imI` coordinate of `quatCross q p`. -/
theorem quatCross_imI (q p : ℍ) :
    (quatCross q p).imI = q.imJ * p.imK - q.imK * p.imJ := by
  rw [quatCross_def, Quaternion.imI_smul, Quaternion.imI_sub]
  simp only [Quaternion.imI_mul, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
    Quaternion.imK_im]
  ring

/-- `imJ` coordinate of `quatCross q p`. -/
theorem quatCross_imJ (q p : ℍ) :
    (quatCross q p).imJ = q.imK * p.imI - q.imI * p.imK := by
  rw [quatCross_def, Quaternion.imJ_smul, Quaternion.imJ_sub]
  simp only [Quaternion.imJ_mul, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
    Quaternion.imK_im]
  ring

/-- `imK` coordinate of `quatCross q p`. -/
theorem quatCross_imK (q p : ℍ) :
    (quatCross q p).imK = q.imI * p.imJ - q.imJ * p.imI := by
  rw [quatCross_def, Quaternion.imK_smul, Quaternion.imK_sub]
  simp only [Quaternion.imK_mul, Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im,
    Quaternion.imK_im]
  ring

/-- Scalar-vector product formula $qp = q_0 p_0 - \langle q_v, p_v \rangle + q_0 p_v +
p_0 q_v + q_v \wedge p_v$. -/
theorem quat_mul_eq_scalar_vec_decomp (q p : ℍ) :
    q * p = ((q.re * p.re - ⟪q.im, p.im⟫ : ℝ) : ℍ) +
      q.re • p.im + p.re • q.im + quatCross q p := by
  have him : q.im * p.im = ((-⟪q.im, p.im⟫ : ℝ) : ℍ) + quatCross q p := by
    have hadd := Quaternion.mul_add_mul_eq_neg_two_inner_of_re_eq_zero
      (Quaternion.re_im q) (Quaternion.re_im p)
    have hcomb : ((2⁻¹ : ℝ) • (q.im * p.im + p.im * q.im)) + quatCross q p = q.im * p.im := by
      rw [quatCross_def, ← smul_add,
        show (q.im * p.im + p.im * q.im) + (q.im * p.im - p.im * q.im) =
          (2 : ℝ) • (q.im * p.im) by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [hadd, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul] at hcomb
    simpa only [← mul_assoc, show (2⁻¹ : ℝ) * (-2 * ⟪q.im, p.im⟫) = -⟪q.im, p.im⟫ by ring] using
      hcomb.symm
  calc q * p
      = ((q.re : ℍ) + q.im) * ((p.re : ℍ) + p.im) := by
        rw [Quaternion.re_add_im, Quaternion.re_add_im]
    _ = ((q.re * p.re : ℝ) : ℍ) + q.re • p.im + p.re • q.im + q.im * p.im := by
        rw [add_mul, mul_add, mul_add, ← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul,
          ← Quaternion.coe_commutes p.re q.im, Quaternion.coe_mul_eq_smul]
        abel
    _ = ((q.re * p.re - ⟪q.im, p.im⟫ : ℝ) : ℍ) +
          q.re • p.im + p.re • q.im + quatCross q p := by
        rw [him, sub_eq_add_neg, Quaternion.coe_add]
        abel

end QuatScalarVec

/-! ### 2. Stem product, $\star$-powers, and slice-preserving functions -/

section StarProductAndSlicePreserving

/-- Pointwise biquaternion product $(F \cdot G)(z) = F(z)\,G(z)$ on stem functions. -/
def stemMul (F G : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ F z * G z

/-- Definitional unfolding of `stemMul`. -/
theorem stemMul_def (F G : ℂ → ℍ[ℂ]) : stemMul F G = fun z ↦ F z * G z :=
  rfl

@[simp, grind =]
theorem stemMul_apply (F G : ℂ → ℍ[ℂ]) (z : ℂ) : stemMul F G z = F z * G z :=
  rfl

/-- The pointwise product of stem functions is a stem function. -/
theorem isStemFunction_stemMul {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (stemMul F G) :=
  hF.mul hG

private lemma isHolomorphicStem_iff_coords {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} :
    IsHolomorphicStem U₀ F ↔ ∀ m : Fin 4, DifferentiableOn ℂ (fun z ↦ phiLinearEquiv (F z) m) U₀ :=
  differentiableOn_pi

/-- Holomorphicity of stem functions is preserved by `stemMul`. -/
theorem isHolomorphicStem_stemMul {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]}
    (hF : IsHolomorphicStem U₀ F) (hG : IsHolomorphicStem U₀ G) :
    IsHolomorphicStem U₀ (stemMul F G) := by
  rw [isHolomorphicStem_iff_coords] at hF hG ⊢
  intro m; fin_cases m
  · have h : (fun z ↦ phiLinearEquiv (stemMul F G z) (0 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 0 * phiLinearEquiv (G z) 0 -
          phiLinearEquiv (F z) 1 * phiLinearEquiv (G z) 1 -
          phiLinearEquiv (F z) 2 * phiLinearEquiv (G z) 2 -
          phiLinearEquiv (F z) 3 * phiLinearEquiv (G z) 3 := by
      funext z; simp
    simpa only [Fin.zero_eta, h] using
      ((((hF 0).fun_mul (hG 0)).fun_sub ((hF 1).fun_mul (hG 1))).fun_sub
        ((hF 2).fun_mul (hG 2))).fun_sub ((hF 3).fun_mul (hG 3))
  · have h : (fun z ↦ phiLinearEquiv (stemMul F G z) (1 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 0 * phiLinearEquiv (G z) 1 +
          phiLinearEquiv (F z) 1 * phiLinearEquiv (G z) 0 +
          phiLinearEquiv (F z) 2 * phiLinearEquiv (G z) 3 -
          phiLinearEquiv (F z) 3 * phiLinearEquiv (G z) 2 := by
      funext z; simp
    simpa only [Fin.mk_one, h] using
      ((((hF 0).fun_mul (hG 1)).fun_add ((hF 1).fun_mul (hG 0))).fun_add
        ((hF 2).fun_mul (hG 3))).fun_sub ((hF 3).fun_mul (hG 2))
  · have h : (fun z ↦ phiLinearEquiv (stemMul F G z) (2 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 0 * phiLinearEquiv (G z) 2 -
          phiLinearEquiv (F z) 1 * phiLinearEquiv (G z) 3 +
          phiLinearEquiv (F z) 2 * phiLinearEquiv (G z) 0 +
          phiLinearEquiv (F z) 3 * phiLinearEquiv (G z) 1 := by
      funext z; simp
    simpa only [Fin.reduceFinMk, h] using
      ((((hF 0).fun_mul (hG 2)).fun_sub ((hF 1).fun_mul (hG 3))).fun_add
        ((hF 2).fun_mul (hG 0))).fun_add ((hF 3).fun_mul (hG 1))
  · have h : (fun z ↦ phiLinearEquiv (stemMul F G z) (3 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 0 * phiLinearEquiv (G z) 3 +
          phiLinearEquiv (F z) 1 * phiLinearEquiv (G z) 2 -
          phiLinearEquiv (F z) 2 * phiLinearEquiv (G z) 1 +
          phiLinearEquiv (F z) 3 * phiLinearEquiv (G z) 0 := by
      funext z; simp
    simpa only [Fin.reduceFinMk, h] using
      ((((hF 0).fun_mul (hG 3)).fun_add ((hF 1).fun_mul (hG 2))).fun_sub
        ((hF 2).fun_mul (hG 1))).fun_add ((hF 3).fun_mul (hG 0))

/-- Pointwise $k$-th power $z \mapsto F(z)^k$ on stem functions. -/
def stemPow (F : ℂ → ℍ[ℂ]) (k : ℕ) : ℂ → ℍ[ℂ] :=
  fun z ↦ F z ^ k

/-- Definitional unfolding of `stemPow`. -/
theorem stemPow_def (F : ℂ → ℍ[ℂ]) (k : ℕ) : stemPow F k = fun z ↦ F z ^ k :=
  rfl

@[simp, grind =]
theorem stemPow_apply (F : ℂ → ℍ[ℂ]) (k : ℕ) (z : ℂ) : stemPow F k z = F z ^ k :=
  rfl

@[simp, grind =]
theorem stemPow_zero (F : ℂ → ℍ[ℂ]) : stemPow F 0 = fun _ ↦ 1 := by
  funext z; simp

@[simp, grind =]
theorem stemPow_succ (F : ℂ → ℍ[ℂ]) (k : ℕ) :
    stemPow F (k + 1) = stemMul (stemPow F k) F := by
  funext z; simp [pow_succ]

/-- Every power of a stem function is a stem function. -/
theorem isStemFunction_stemPow {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) :
    IsStemFunction U₀ (stemPow F k) :=
  hF.pow k

/-- Constant stem functions are holomorphic. -/
theorem isHolomorphicStem_const (U₀ : Set ℂ) (w : ℍ[ℂ]) :
    IsHolomorphicStem U₀ (fun _ : ℂ ↦ w) :=
  differentiableOn_const (phiLinearEquiv w)

/-- Holomorphicity of stem functions is preserved by `stemPow`. -/
theorem isHolomorphicStem_stemPow {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsHolomorphicStem U₀ F) (k : ℕ) : IsHolomorphicStem U₀ (stemPow F k) := by
  induction k with
  | zero => rw [stemPow_zero]; exact isHolomorphicStem_const U₀ 1
  | succ k ih => rw [stemPow_succ]; exact isHolomorphicStem_stemMul ih hF

/-- Iterated quaternionic $\star$-power $f^{\star k}$. -/
noncomputable def sliceStarPow (f : ℍ → ℍ) : ℕ → ℍ → ℍ
  | 0 => fun _ ↦ 1
  | k + 1 => Quaternion.sliceMul (sliceStarPow f k) f

@[simp, grind =]
theorem sliceStarPow_zero (f : ℍ → ℍ) : sliceStarPow f 0 = fun _ ↦ 1 :=
  rfl

@[simp, grind =]
theorem sliceStarPow_succ (f : ℍ → ℍ) (k : ℕ) :
    sliceStarPow f (k + 1) = Quaternion.sliceMul (sliceStarPow f k) f :=
  rfl

/-- Left slice regularity is preserved by `sliceStarPow`. -/
theorem isLeftSliceRegularOn_sliceStarPow {U : Set ℍ} (hdom : Quaternion.IsSliceDomain U)
    (hsym : Quaternion.IsAxiallySymmetric U) {f : ℍ → ℍ}
    (hf : Quaternion.IsLeftSliceRegularOn f U) (k : ℕ) :
    Quaternion.IsLeftSliceRegularOn (sliceStarPow f k) U := by
  induction k with
  | zero => rw [sliceStarPow_zero]; exact Quaternion.isLeftSliceRegularOn_const 1 U
  | succ k ih => rw [sliceStarPow_succ]; exact ih.sliceMul hdom hsym hf

/-- On $\mathrm{axialDomain}(U_0)$, `induceSlice (stemMul F G)` equals `Quaternion.sliceMul`. -/
theorem induceSlice_mul_eq_sliceMul {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice (stemMul F G) q = Quaternion.sliceMul (induceSlice F) (induceSlice G) q := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩; have hz : z ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  set a₀ := (F z).realPart; set a₁ := (F z).imagPart
  set b₀ := (G z).realPart; set b₁ := (G z).imagPart
  have ha : induceSlice F q = a₀ + I * a₁ := by
    rw [← hIq, ← sliceEvalC_eq_sliceEmbed, induceSlice_sliceEvalC hF hz hI, biquatEval_def]
  have hFGq : induceSlice (stemMul F G) q = (a₀ * b₀ - a₁ * b₁) + I * (a₀ * b₁ + a₁ * b₀) := by
    rw [← hIq, ← sliceEvalC_eq_sliceEmbed,
      induceSlice_sliceEvalC (isStemFunction_stemMul hF hG) hz hI, biquatEval_def, stemMul_apply,
      Quaternion.realPart_mul, Quaternion.imagPart_mul]
  by_cases ha0 : induceSlice F q = 0
  · have ha₀ : a₀ = -(I * a₁) := eq_neg_of_add_eq_zero_left (ha ▸ ha0)
    rw [Quaternion.sliceMul_of_eq_zero ha0, hFGq, ha₀]
    simp only [neg_mul, mul_add, mul_neg, mul_assoc]
    simp_rw [← mul_assoc I I, hII, neg_one_mul, neg_neg]
    abel
  · set a := induceSlice F q; set L : ℍ := a⁻¹ * I * a
    have hL : L ∈ Quaternion.imaginaryUnitSphere := by
      rw [Quaternion.mem_imaginaryUnitSphere_iff_mul_self_eq_neg_one]
      calc L * L = a⁻¹ * (I * (a * a⁻¹) * I) * a := by simp only [L, mul_assoc]
        _ = a⁻¹ * (I * I) * a := by rw [mul_inv_cancel₀ ha0, mul_one, mul_assoc]
        _ = -1 := by rw [hII, mul_neg_one, neg_mul, inv_mul_cancel₀ ha0]
    have hconj : a⁻¹ * q * a = sliceEvalC z L := by
      simpa only [inv_inv, hIq, sliceEvalC_eq_sliceEmbed] using
        Quaternion.conj_sliceEmbed_of_conj_eq (inv_ne_zero ha0) (by rw [inv_inv] :
          a⁻¹ * I * (a⁻¹)⁻¹ = L) z
    have hGp : induceSlice G (a⁻¹ * q * a) = b₀ + L * b₁ := by
      rw [hconj, induceSlice_sliceEvalC hG hz hL, biquatEval_def]
    have haL : a * L = I * a := by simp only [L, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
    rw [Quaternion.sliceMul_def]; change _ = a * induceSlice G (a⁻¹ * q * a)
    rw [hGp, hFGq, mul_add a, ← mul_assoc a L b₁, haL, ha]
    simp only [add_mul, mul_add, ← mul_assoc, hII, one_mul, neg_mul]
    abel

/-- On $\mathrm{axialDomain}(U_0)$, `induceSlice (stemPow F k)` equals `sliceStarPow`. -/
theorem induceSlice_pow_eq_sliceStarPow {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice (stemPow F k) q = sliceStarPow (induceSlice F) k q := by
  induction k with
  | zero => rw [stemPow_zero, sliceStarPow_zero, induceSlice_def]; simp
  | succ k ih =>
      rw [stemPow_succ, induceSlice_mul_eq_sliceMul hsym (isStemFunction_stemPow hF k) hF hq,
        sliceStarPow_succ, Quaternion.sliceMul_def, Quaternion.sliceMul_def, ih]

/-- A stem function $F$ is *slice-preserving* on $U_0$ if its values lie in
$\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \subseteq \mathbb{H}[\mathbb{C}]$. -/
def IsSlicePreservingStem (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ U₀ → F z ∈ Set.range (Algebra.ofId ℂ ℍ[ℂ])

/-- Definitional unfolding of `IsSlicePreservingStem`. -/
theorem isSlicePreservingStem_def (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ F = ∀ ⦃z : ℂ⦄, z ∈ U₀ → F z ∈ Set.range (Algebra.ofId ℂ ℍ[ℂ]) :=
  rfl

@[simp, grind =]
theorem isSlicePreservingStem_iff {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} :
    IsSlicePreservingStem U₀ F ↔ ∀ z ∈ U₀, F z ∈ Set.range (Algebra.ofId ℂ ℍ[ℂ]) :=
  Iff.rfl

/-- Membership in $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{R} \subseteq \mathbb{H}[\mathbb{C}]$
iff the `imI`, `imJ`, `imK` coordinates vanish. -/
theorem mem_range_ofId_iff_im_eq_zero {w : ℍ[ℂ]} :
    w ∈ Set.range (Algebra.ofId ℂ ℍ[ℂ]) ↔ w.imI = 0 ∧ w.imJ = 0 ∧ w.imK = 0 := by
  constructor
  · rintro ⟨c, rfl⟩; simp [Algebra.ofId_apply]
  · rintro ⟨h1, h2, h3⟩; refine ⟨w.re, ?_⟩; ext <;> simp [Algebra.ofId_apply, h1, h2, h3]

/-- A function $f : \mathbb{H} \to \mathbb{H}$ is *slice-preserving* on $U$ if
$f(\iota_I(U_I)) \subseteq \iota_I(\mathbb{C})$ for every $I \in \mathbb{S}$. -/
def IsSlicePreservingOn (U : Set ℍ) (f : ℍ → ℍ) : Prop :=
  ∀ ⦃I : ℍ⦄, I ∈ Quaternion.imaginaryUnitSphere → ∀ ⦃z : ℂ⦄, z ∈ Quaternion.slicePreimage I U →
    f (Quaternion.sliceEmbed I z) ∈ Set.range (Quaternion.sliceEmbed I)

/-- Definitional unfolding of `IsSlicePreservingOn`. -/
theorem isSlicePreservingOn_def (U : Set ℍ) (f : ℍ → ℍ) :
    IsSlicePreservingOn U f =
      ∀ ⦃I : ℍ⦄, I ∈ Quaternion.imaginaryUnitSphere → ∀ ⦃z : ℂ⦄, z ∈ Quaternion.slicePreimage I U →
        f (Quaternion.sliceEmbed I z) ∈ Set.range (Quaternion.sliceEmbed I) :=
  rfl

@[simp, grind =]
theorem isSlicePreservingOn_iff {U : Set ℍ} {f : ℍ → ℍ} :
    IsSlicePreservingOn U f ↔
      ∀ I ∈ Quaternion.imaginaryUnitSphere, ∀ z ∈ Quaternion.slicePreimage I U,
        f (Quaternion.sliceEmbed I z) ∈ Set.range (Quaternion.sliceEmbed I) :=
  Iff.rfl

private lemma slice_pair_extract {p q I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (hp : p + I * q ∈ Set.range (Quaternion.sliceEmbed I))
    (hn : p - I * q ∈ Set.range (Quaternion.sliceEmbed (-I))) :
    (2 : ℝ) • p ∈ Set.range (Quaternion.sliceEmbed I) ∧
      (2 : ℝ) • q ∈ Set.range (Quaternion.sliceEmbed I) := by
  rcases hp with ⟨c₁, hc₁⟩; rcases hn with ⟨c₂, hc₂⟩; rw [Quaternion.sliceEmbed_neg_left] at hc₂
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  refine ⟨⟨c₁ + star c₂, ?_⟩, ⟨-(Complex.I * (c₁ - star c₂)), ?_⟩⟩
  · rw [Quaternion.sliceEmbed_add, hc₁, hc₂, two_smul]; abel
  · rw [Quaternion.sliceEmbed_neg, Quaternion.sliceEmbed_mul hI, Quaternion.sliceEmbed_I,
      Quaternion.sliceEmbed_sub, hc₁, hc₂, show p + I * q - (p - I * q) = (2 : ℝ) • (I * q) by
        rw [two_smul]; abel, mul_smul_comm, ← mul_assoc, hII, neg_one_mul, smul_neg, neg_neg]

/-- `induceSlice F` is slice-preserving on $\mathrm{axialDomain}(U_0)$ iff $F$ is slice-preserving
on $U_0$. -/
theorem isSlicePreservingOn_induceSlice_iff {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsSlicePreservingOn (axialDomain U₀) (induceSlice F) ↔ IsSlicePreservingStem U₀ F := by
  constructor
  · intro hpres z hz
    have hpair {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
        (2 : ℝ) • (F z).realPart ∈ Set.range (Quaternion.sliceEmbed I) ∧
          (2 : ℝ) • (F z).imagPart ∈ Set.range (Quaternion.sliceEmbed I) := by
      have hnI := Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hI
      have hp := hpres hI (by rwa [slicePreimage_axialDomain hsym hI])
      have hn := hpres hnI (by rwa [slicePreimage_axialDomain hsym hnI])
      simp_rw [← sliceEvalC_eq_sliceEmbed] at hp hn
      rw [induceSlice_sliceEvalC hF hz hI, biquatEval_def] at hp
      rw [induceSlice_sliceEvalC hF hz hnI, biquatEval_def, neg_mul, ← sub_eq_add_neg] at hn
      exact slice_pair_extract hI hp hn
    obtain ⟨⟨_, hc₁p⟩, ⟨_, hc₁q⟩⟩ := hpair Quaternion.imI_mem_imaginaryUnitSphere
    obtain ⟨⟨_, hc₂p⟩, ⟨_, hc₂q⟩⟩ := hpair Quaternion.imJ_mem_imaginaryUnitSphere
    rw [mem_range_ofId_iff_im_eq_zero]
    exact ⟨Complex.ext
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imI hc₂p.symm)
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imI hc₂q.symm),
      Complex.ext
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imJ hc₁p.symm)
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imJ hc₁q.symm),
      Complex.ext
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imK hc₁p.symm)
        (by simpa [Quaternion.sliceEmbed_def] using congrArg QuaternionAlgebra.imK hc₁q.symm)⟩
  · intro hpres I hI z hz
    rw [slicePreimage_axialDomain hsym hI] at hz; obtain ⟨c, hc⟩ := hpres hz
    rw [← sliceEvalC_eq_sliceEmbed, induceSlice_sliceEvalC hF hz hI, ← hc, Algebra.ofId_apply,
      Quaternion.algebraMap_def, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]
    exact ⟨c, rfl⟩

/-- Left slice multiplication by a slice-preserving function equals pointwise multiplication. -/
theorem sliceMul_eq_mul_of_isSlicePreservingStem_left {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    (hpres : IsSlicePreservingStem U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul (induceSlice F) (induceSlice G) q = induceSlice F q * induceSlice G q := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  obtain ⟨c, hc⟩ := hpres hz
  rw [← induceSlice_mul_eq_sliceMul hsym hF hG hq, ← hIq, ← sliceEvalC_eq_sliceEmbed,
    induceSlice_sliceEvalC (isStemFunction_stemMul hF hG) hz hI, induceSlice_sliceEvalC hF hz hI,
    induceSlice_sliceEvalC hG hz hI, stemMul_apply, ← hc, Algebra.ofId_apply,
    Quaternion.algebraMap_def, Quaternion.coe_mul_eq_smul, biquatEval_smul_complex hI,
    biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

/-- Right slice multiplication by a slice-preserving function equals pointwise multiplication. -/
theorem sliceMul_eq_mul_of_isSlicePreservingStem_right {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    (hpres : IsSlicePreservingStem U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul (induceSlice G) (induceSlice F) q = induceSlice F q * induceSlice G q := by
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  obtain ⟨c, hc⟩ := hpres hz
  rw [← induceSlice_mul_eq_sliceMul hsym hG hF hq, ← hIq, ← sliceEvalC_eq_sliceEmbed,
    induceSlice_sliceEvalC (isStemFunction_stemMul hG hF) hz hI, induceSlice_sliceEvalC hF hz hI,
    induceSlice_sliceEvalC hG hz hI, stemMul_apply, ← hc, Algebra.ofId_apply,
    Quaternion.algebraMap_def, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
    biquatEval_smul_complex hI, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed]

end StarProductAndSlicePreserving

/-! ### 3. Regular conjugation, symmetrization, and 4-component decomposition -/

section ConjugationAndDecomposition

/-- Regular conjugate of a stem function $F$: $F^c(z) = \overline{F(z)}^{\,\mathbb{H}}$. -/
def stemConj (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ star (F z)

/-- Definitional unfolding of `stemConj`. -/
theorem stemConj_def (F : ℂ → ℍ[ℂ]) : stemConj F = fun z ↦ star (F z) :=
  rfl

@[simp, grind =]
theorem stemConj_apply (F : ℂ → ℍ[ℂ]) (z : ℂ) : stemConj F z = star (F z) :=
  rfl

/-- Regular conjugation preserves stem functions. -/
theorem isStemFunction_stemConj {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemConj F) :=
  hF.star

/-- Regular conjugation preserves holomorphicity of stem functions. -/
theorem isHolomorphicStem_stemConj {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsHolomorphicStem U₀ F) :
    IsHolomorphicStem U₀ (stemConj F) := by
  rw [isHolomorphicStem_iff_coords] at hF ⊢
  intro m; fin_cases m
  · have h : (fun z ↦ phiLinearEquiv (stemConj F z) (0 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 0 := by funext z; simp
    simpa only [Fin.zero_eta, h] using hF 0
  · have h : (fun z ↦ phiLinearEquiv (stemConj F z) (1 : Fin 4)) =
        fun z ↦ -(phiLinearEquiv (F z) 1) := by funext z; simp
    simpa only [Fin.mk_one, h] using (hF 1).fun_neg
  · have h : (fun z ↦ phiLinearEquiv (stemConj F z) (2 : Fin 4)) =
        fun z ↦ -(phiLinearEquiv (F z) 2) := by funext z; simp
    simpa only [Fin.reduceFinMk, h] using (hF 2).fun_neg
  · have h : (fun z ↦ phiLinearEquiv (stemConj F z) (3 : Fin 4)) =
        fun z ↦ -(phiLinearEquiv (F z) 3) := by funext z; simp
    simpa only [Fin.reduceFinMk, h] using (hF 3).fun_neg

/-- Slice-preserving stem functions are fixed by `stemConj`. -/
theorem stemConj_eq_self_of_isSlicePreservingStem {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hpres : IsSlicePreservingStem U₀ F) {z : ℂ} (hz : z ∈ U₀) : stemConj F z = F z := by
  obtain ⟨c, hc⟩ := hpres hz
  rw [stemConj_apply, ← hc, Algebra.ofId_apply, Quaternion.algebraMap_def, Quaternion.star_coe]

private lemma induceSlice_imI_parts' {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) :
    let I₀ : ℍ := ⟨0, 1, 0, 0⟩
    (2⁻¹ : ℝ) • (induceSlice F (Quaternion.sliceEmbed I₀ z) +
      induceSlice F (Quaternion.sliceEmbed I₀ (star z))) = (F z).realPart ∧
    (2⁻¹ : ℝ) • (I₀ * (induceSlice F (Quaternion.sliceEmbed I₀ (star z)) -
      induceSlice F (Quaternion.sliceEmbed I₀ z))) = (F z).imagPart := by
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI₀
  have h1 : induceSlice F (Quaternion.sliceEmbed I₀ z) = (F z).realPart + I₀ * (F z).imagPart := by
    simpa only [sliceEvalC_eq_sliceEmbed, biquatEval_def] using induceSlice_sliceEvalC hF hz hI₀
  have h2 : induceSlice F (Quaternion.sliceEmbed I₀ (star z)) =
      (F z).realPart - I₀ * (F z).imagPart := by
    have htmp := induceSlice_sliceEvalC hF (hsym hz) hI₀
    rwa [sliceEvalC_eq_sliceEmbed, hF hz, biquatEval_def, Quaternion.realPart_complexConj,
      Quaternion.imagPart_complexConj, mul_neg, ← sub_eq_add_neg] at htmp
  refine ⟨?_, ?_⟩
  · rw [h1, h2, show (F z).realPart + I₀ * (F z).imagPart + ((F z).realPart - I₀ * (F z).imagPart) =
      (2 : ℝ) • (F z).realPart by rw [two_smul]; abel, smul_smul]; norm_num
  · rw [h1, h2, show (F z).realPart - I₀ * (F z).imagPart - ((F z).realPart + I₀ * (F z).imagPart) =
      -((2 : ℝ) • (I₀ * (F z).imagPart)) by rw [two_smul]; abel, mul_neg, mul_smul_comm,
      ← mul_assoc, hII, neg_one_mul, smul_neg, smul_smul, smul_neg, neg_neg]; norm_num

/-- On $\mathrm{axialDomain}(U_0)$, `induceSlice (stemConj F)` equals `Quaternion.regularConj`. -/
theorem induceSlice_stemConj_eq_regularConj {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice (stemConj F) q = Quaternion.regularConj (induceSlice F) q := by
  obtain ⟨hα, hβ⟩ := induceSlice_imI_parts' hsym hF ((mem_axialDomain_iff_re_norm_im hsym).mp hq)
  rw [Quaternion.regularConj_def, induceSlice_def, stemConj_apply, Quaternion.realPart_star,
    Quaternion.imagPart_star, ← hα, ← hβ]

/-- Symmetrization $F^{\mathsf{s}}(z) = F(z)\,\overline{F(z)}^{\,\mathbb{H}}$ of a stem function.
-/
def stemSymmetrize (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ F z * star (F z)

/-- Definitional unfolding of `stemSymmetrize`. -/
theorem stemSymmetrize_def (F : ℂ → ℍ[ℂ]) :
    stemSymmetrize F = fun z ↦ F z * star (F z) :=
  rfl

@[simp, grind =]
theorem stemSymmetrize_apply (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemSymmetrize F z = F z * star (F z) :=
  rfl

/-- Symmetrization preserves stem functions. -/
theorem isStemFunction_stemSymmetrize {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemSymmetrize F) :=
  isStemFunction_stemMul hF (isStemFunction_stemConj hF)

/-- Symmetrization preserves holomorphicity of stem functions. -/
theorem isHolomorphicStem_stemSymmetrize {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsHolomorphicStem U₀ F) : IsHolomorphicStem U₀ (stemSymmetrize F) :=
  isHolomorphicStem_stemMul hF (isHolomorphicStem_stemConj hF)

/-- The symmetrization of any stem function is slice-preserving. -/
theorem isSlicePreservingStem_stemSymmetrize (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ (stemSymmetrize F) := fun z _ ↦ ⟨(F z).normSq, by
  rw [stemSymmetrize_apply, Quaternion.self_mul_star, Algebra.ofId_apply,
    Quaternion.algebraMap_def]⟩

/-- On $\mathrm{axialDomain}(U_0)$, `induceSlice (stemSymmetrize F)` equals
`Quaternion.sliceSymmetrize`. -/
theorem induceSlice_stemSymmetrize_eq_sliceSymmetrize {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    induceSlice (stemSymmetrize F) q = Quaternion.sliceSymmetrize (induceSlice F) q := by
  have hsym_eq : stemSymmetrize F = stemMul F (stemConj F) := rfl
  rw [hsym_eq, induceSlice_mul_eq_sliceMul hsym hF (isStemFunction_stemConj hF) hq,
    Quaternion.sliceSymmetrize_def, Quaternion.sliceMul_def, Quaternion.sliceMul_def]
  by_cases hfq : induceSlice F q = 0
  · simp [hfq]
  · have hconj_mem : (induceSlice F q)⁻¹ * q * induceSlice F q ∈ axialDomain U₀ :=
      isAxiallySymmetric_axialDomain U₀ hq (Quaternion.mem_sAxialSphere_iff_exists_isUnit_conj.mpr
        ⟨(Units.mk0 _ hfq)⁻¹, by simp [Units.val_inv_eq_inv_val]⟩)
    rw [induceSlice_stemConj_eq_regularConj hsym hF hconj_mem]

/-- Spherical zero characterization: $\mathcal{I}(F^{\mathsf{s}})(\pi(z, I)) = 0$ iff
$\mathcal{I}(F)(\pi(z, J)) = 0$ for some $J \in \mathbb{S}$. -/
theorem induceSlice_stemSymmetrize_eq_zero_iff_exists {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice (stemSymmetrize F) (sliceEvalC z I) = 0 ↔
      ∃ J ∈ Quaternion.imaginaryUnitSphere, induceSlice F (sliceEvalC z J) = 0 := by
  have hnorm_iff : induceSlice (stemSymmetrize F) (sliceEvalC z I) = 0 ↔ (F z).normSq = 0 := by
    rw [induceSlice_sliceEvalC (isStemFunction_stemSymmetrize hF) hz hI, stemSymmetrize_apply,
      Quaternion.self_mul_star, biquatEval_coe_complex, sliceEvalC_eq_sliceEmbed,
      ← Quaternion.sliceEmbed_zero I]
    exact (Quaternion.sliceEmbed_injective hI).eq_iff
  rw [hnorm_iff, Quaternion.normSq_complex_eq_zero_iff]
  set p := (F z).realPart; set q := (F z).imagPart
  constructor
  · rintro ⟨hnorm, horth⟩; by_cases hq0 : q = 0
    · refine ⟨I, hI, ?_⟩; rw [induceSlice_sliceEvalC hF hz hI, biquatEval_def]
      change p + I * q = 0; simp [show p = 0 by simpa [hq0] using hnorm, hq0]
    · set J : ℍ := -(p * q⁻¹)
      have hJ : J ∈ Quaternion.imaginaryUnitSphere := Quaternion.mem_imaginaryUnitSphere_iff.mpr
        ⟨by rw [Quaternion.re_neg, Quaternion.inv_def q, mul_smul_comm, Quaternion.re_smul,
            ← Quaternion.inner_def, horth, smul_zero, neg_zero],
         by have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
            have hnpq : ‖p‖ = ‖q‖ := by
              have hsq : ‖p‖ ^ 2 = ‖q‖ ^ 2 := by
                simpa [sq, Quaternion.normSq_eq_norm_mul_self] using hnorm
              nlinarith [norm_nonneg p, norm_nonneg q]
            rw [norm_neg, norm_mul, norm_inv, hnpq, mul_inv_cancel₀ hnq]⟩
      refine ⟨J, hJ, ?_⟩; rw [induceSlice_sliceEvalC hF hz hJ, biquatEval_def]
      change p + J * q = 0; rw [show J * q = -p by simp [J, mul_assoc, inv_mul_cancel₀ hq0]]
      exact add_neg_cancel p
  · rintro ⟨J, hJ, hFJ⟩; rw [induceSlice_sliceEvalC hF hz hJ, biquatEval_def] at hFJ
    have hp : p = -(J * q) := eq_neg_of_add_eq_zero_left hFJ
    exact ⟨by rw [hp, Quaternion.normSq_neg, map_mul, show Quaternion.normSq J = 1 by
          rw [Quaternion.normSq_eq_norm_mul_self, hJ.2, mul_one], one_mul],
      by rw [Quaternion.inner_def, hp, neg_mul, Quaternion.re_neg, mul_assoc,
        Quaternion.self_mul_star, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul,
        Quaternion.re_smul, hJ.1, smul_zero, neg_zero]⟩

/-- Coordinate stem component $z \mapsto (\phi(F(z))_m : \mathbb{H}[\mathbb{C}])$. -/
def stemCoord (m : Fin 4) (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ (phiLinearEquiv (F z) m : ℍ[ℂ])

/-- Definitional unfolding of `stemCoord`. -/
theorem stemCoord_def (m : Fin 4) (F : ℂ → ℍ[ℂ]) :
    stemCoord m F = fun z ↦ (phiLinearEquiv (F z) m : ℍ[ℂ]) :=
  rfl

@[simp, grind =]
theorem stemCoord_apply (m : Fin 4) (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemCoord m F z = (phiLinearEquiv (F z) m : ℍ[ℂ]) :=
  rfl

/-- Coordinate slice function $f_m = \mathcal{I}(\mathrm{stemCoord}_m(F))$. -/
noncomputable def sliceCoord (m : Fin 4) (F : ℂ → ℍ[ℂ]) : ℍ → ℍ :=
  induceSlice (stemCoord m F)

/-- Definitional unfolding of `sliceCoord`. -/
theorem sliceCoord_def (m : Fin 4) (F : ℂ → ℍ[ℂ]) :
    sliceCoord m F = induceSlice (stemCoord m F) :=
  rfl

@[simp, grind =]
theorem sliceCoord_apply (m : Fin 4) (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    sliceCoord m F q = induceSlice (stemCoord m F) q :=
  rfl

/-- Scalar part $F_0$ of a stem function $F$. -/
def stemScalarPart (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  stemCoord 0 F

/-- Definitional unfolding of `stemScalarPart`. -/
theorem stemScalarPart_def (F : ℂ → ℍ[ℂ]) : stemScalarPart F = stemCoord 0 F :=
  rfl

@[simp, grind =]
theorem stemScalarPart_apply (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemScalarPart F z = ((F z).re : ℍ[ℂ]) :=
  rfl

/-- Vector part $F_v = F - F_0$ of a stem function $F$. -/
def stemVecPart (F : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ F z - stemScalarPart F z

/-- Definitional unfolding of `stemVecPart`. -/
theorem stemVecPart_def (F : ℂ → ℍ[ℂ]) :
    stemVecPart F = fun z ↦ F z - stemScalarPart F z :=
  rfl

@[simp, grind =]
theorem stemVecPart_apply (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemVecPart F z = F z - ((F z).re : ℍ[ℂ]) :=
  rfl

/-- Each coordinate component `stemCoord m F` of a stem function is a stem function. -/
theorem isStemFunction_stemCoord (m : Fin 4) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) : IsStemFunction U₀ (stemCoord m F) := fun z hz ↦ by
  rw [stemCoord_apply, hF hz, phiLinearEquiv_complexConj, Pi.star_apply, stemCoord_apply,
    Quaternion.complexConj_def]
  ext <;> simp

/-- Every coordinate component `stemCoord m F` is slice-preserving. -/
theorem isSlicePreservingStem_stemCoord (m : Fin 4) (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ (stemCoord m F) := fun z _ ↦ ⟨phiLinearEquiv (F z) m, rfl⟩

/-- Holomorphicity of $F$ transfers to each coordinate stem function `stemCoord m F`. -/
theorem isHolomorphicStem_stemCoord (m : Fin 4) {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsHolomorphicStem U₀ F) : IsHolomorphicStem U₀ (stemCoord m F) := by
  rw [isHolomorphicStem_iff_coords] at hF ⊢
  intro n; fin_cases n
  · change DifferentiableOn ℂ (fun z ↦ phiLinearEquiv (F z) m) U₀; exact hF m
  · change DifferentiableOn ℂ (fun _ ↦ (0 : ℂ)) U₀; exact differentiableOn_const 0
  · change DifferentiableOn ℂ (fun _ ↦ (0 : ℂ)) U₀; exact differentiableOn_const 0
  · change DifferentiableOn ℂ (fun _ ↦ (0 : ℂ)) U₀; exact differentiableOn_const 0

/-- Each `sliceCoord m F` is left slice regular on $\mathrm{axialDomain}(U_0)$ when $F$ is
holomorphic on $U_0$. -/
theorem isLeftSliceRegularOn_sliceCoord (m : Fin 4) {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hdiff : IsHolomorphicStem U₀ F) :
    Quaternion.IsLeftSliceRegularOn (sliceCoord m F) (axialDomain U₀) :=
  (isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym
    (isStemFunction_stemCoord m hF)).mp (isHolomorphicStem_stemCoord m hdiff)

/-- The scalar part `stemScalarPart F` is a stem function. -/
theorem isStemFunction_stemScalarPart {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemScalarPart F) :=
  isStemFunction_stemCoord 0 hF

/-- The vector part `stemVecPart F` is a stem function. -/
theorem isStemFunction_stemVecPart {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (stemVecPart F) :=
  hF.sub (isStemFunction_stemScalarPart hF)

private lemma induceSlice_mul_toComplex_right (G : ℂ → ℍ[ℂ]) (e q : ℍ) :
    induceSlice (fun z ↦ G z * Quaternion.toComplex e) q = induceSlice G q * e := by
  simp only [induceSlice_def, Quaternion.realPart_mul, Quaternion.imagPart_mul,
    Quaternion.realPart_toComplex, Quaternion.imagPart_toComplex, mul_zero, sub_zero, zero_add,
    add_mul, mul_assoc]

/-- Canonical $4$-component decomposition $\mathcal{I}(F) = f_0 + f_1 i + f_2 j + f_3 k$. -/
theorem induceSlice_eq_sum_sliceCoord (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice F q = sliceCoord 0 F q + sliceCoord 1 F q * ⟨0, 1, 0, 0⟩ +
      sliceCoord 2 F q * ⟨0, 0, 1, 0⟩ + sliceCoord 3 F q * ⟨0, 0, 0, 1⟩ := by
  have hF_split : F = fun z ↦
      stemCoord 0 F z + stemCoord 1 F z * Quaternion.toComplex ⟨0, 1, 0, 0⟩ +
        stemCoord 2 F z * Quaternion.toComplex ⟨0, 0, 1, 0⟩ +
        stemCoord 3 F z * Quaternion.toComplex ⟨0, 0, 0, 1⟩ := by
    funext z; ext <;> simp
  conv_lhs => rw [hF_split]
  rw [induceSlice_add, induceSlice_add, induceSlice_add, induceSlice_mul_toComplex_right,
    induceSlice_mul_toComplex_right, induceSlice_mul_toComplex_right]
  rfl

/-- Uniqueness of the $4$-component decomposition into slice-preserving slice functions on
$\mathrm{axialDomain}(U_0)$. -/
theorem eqOn_sliceCoord_of_decomposition {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {g : Fin 4 → ℍ → ℍ}
    (hg_slice : ∀ m, IsSliceFunctionOn U₀ (g m))
    (hg_pres : ∀ m, IsSlicePreservingOn (axialDomain U₀) (g m))
    (hsum : ∀ q ∈ axialDomain U₀,
      induceSlice F q =
        g 0 q + g 1 q * ⟨0, 1, 0, 0⟩ + g 2 q * ⟨0, 0, 1, 0⟩ + g 3 q * ⟨0, 0, 0, 1⟩)
    (m : Fin 4) : Set.EqOn (g m) (sliceCoord m F) (axialDomain U₀) := by
  choose G hG_stem hG_eq using hg_slice
  have hG_pres : ∀ k, IsSlicePreservingStem U₀ (G k) := fun k ↦
    (isSlicePreservingOn_induceSlice_iff hsym (hG_stem k)).mp fun I hI z hz ↦ by
      rw [← hG_eq k (hz : Quaternion.sliceEmbed I z ∈ axialDomain U₀)]; exact hg_pres k hI hz
  set H : ℂ → ℍ[ℂ] := fun z ↦ G 0 z + G 1 z * Quaternion.toComplex ⟨0, 1, 0, 0⟩ +
    G 2 z * Quaternion.toComplex ⟨0, 0, 1, 0⟩ + G 3 z * Quaternion.toComplex ⟨0, 0, 0, 1⟩
  have hH_stem : IsStemFunction U₀ H :=
    (((hG_stem 0).add ((hG_stem 1).mul (isStemFunction_const_toComplex U₀ ⟨0, 1, 0, 0⟩))).add
      ((hG_stem 2).mul (isStemFunction_const_toComplex U₀ ⟨0, 0, 1, 0⟩))).add
      ((hG_stem 3).mul (isStemFunction_const_toComplex U₀ ⟨0, 0, 0, 1⟩))
  have hFH : Set.EqOn F H U₀ := eqOn_of_induceSlice_eqOn hF hH_stem fun q hq ↦ by
    rw [hsum q hq, hG_eq 0 hq, hG_eq 1 hq, hG_eq 2 hq, hG_eq 3 hq]; dsimp only [H]
    rw [induceSlice_add, induceSlice_add, induceSlice_add, induceSlice_mul_toComplex_right,
      induceSlice_mul_toComplex_right, induceSlice_mul_toComplex_right]
  intro q hq; rw [hG_eq m hq, sliceCoord_apply]
  obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩; have hz : z ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  obtain ⟨c0, hc0⟩ := hG_pres 0 hz; obtain ⟨c1, hc1⟩ := hG_pres 1 hz
  obtain ⟨c2, hc2⟩ := hG_pres 2 hz; obtain ⟨c3, hc3⟩ := hG_pres 3 hz
  have hH_coords : H z = ⟨c0, c1, c2, c3⟩ := by
    simp only [H, ← hc0, ← hc1, ← hc2, ← hc3, Algebra.ofId_apply, Quaternion.algebraMap_def]
    ext <;> simp
  have hGm : G m z = stemCoord m F z := by
    rw [stemCoord_apply, hFH hz, hH_coords]; fin_cases m <;> dsimp
    · rw [← hc0, Algebra.ofId_apply, Quaternion.algebraMap_def]
    · rw [← hc1, Algebra.ofId_apply, Quaternion.algebraMap_def]
    · rw [← hc2, Algebra.ofId_apply, Quaternion.algebraMap_def]
    · rw [← hc3, Algebra.ofId_apply, Quaternion.algebraMap_def]
  rw [← hIq, ← sliceEvalC_eq_sliceEmbed, induceSlice_sliceEvalC (hG_stem m) hz hI,
    induceSlice_sliceEvalC (isStemFunction_stemCoord m hF) hz hI, hGm]

/-- Existence and uniqueness of the $4$-component decomposition $f = f_0 + f_1 i + f_2 j + f_3 k$
into slice-preserving left slice-regular functions on $\mathrm{axialDomain}(U_0)$. -/
theorem existsUnique_sliceCoord_decomposition {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hconn : IsPreconnected U₀)
    (hreal : (U₀ ∩ Set.range Complex.ofReal).Nonempty) {f : ℍ → ℍ}
    (hf : Quaternion.IsLeftSliceRegularOn f (axialDomain U₀)) :
    ∃ g : Fin 4 → ℍ → ℍ,
      (∀ m, Quaternion.IsLeftSliceRegularOn (g m) (axialDomain U₀)) ∧
      (∀ m, IsSlicePreservingOn (axialDomain U₀) (g m)) ∧
      (∀ q ∈ axialDomain U₀,
        f q = g 0 q + g 1 q * ⟨0, 1, 0, 0⟩ + g 2 q * ⟨0, 0, 1, 0⟩ + g 3 q * ⟨0, 0, 0, 1⟩) ∧
      (∀ g' : Fin 4 → ℍ → ℍ,
        (∀ m, Quaternion.IsLeftSliceRegularOn (g' m) (axialDomain U₀)) →
        (∀ m, IsSlicePreservingOn (axialDomain U₀) (g' m)) →
        (∀ q ∈ axialDomain U₀, f q = g' 0 q + g' 1 q * ⟨0, 1, 0, 0⟩ + g' 2 q * ⟨0, 0, 1, 0⟩ +
            g' 3 q * ⟨0, 0, 0, 1⟩) → ∀ m, Set.EqOn (g' m) (g m) (axialDomain U₀)) := by
  set F := stemOfSlice f; have hF_stem := isStemFunction_stemOfSlice U₀ f
  have hEq := eqOn_induceSlice_stemOfSlice hopen hsym hconn hreal hf
  have hF_diff : IsHolomorphicStem U₀ F :=
    (isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice hopen hsym hF_stem).mpr
      fun I hI z hz ↦ by
        obtain ⟨b, hb⟩ := hf hI hz; refine ⟨b, hb.congr_of_eventuallyEq ?_⟩
        filter_upwards [(Quaternion.isOpen_slicePreimage I
          (isOpen_axialDomain hopen hsym)).mem_nhds hz] with w hw; exact hEq hw
  refine ⟨fun m ↦ sliceCoord m F,
    fun m ↦ isLeftSliceRegularOn_sliceCoord m hopen hsym hF_stem hF_diff,
    fun m ↦ (isSlicePreservingOn_induceSlice_iff hsym (isStemFunction_stemCoord m hF_stem)).mpr
      (isSlicePreservingStem_stemCoord m U₀ F),
    fun q hq ↦ (hEq hq).symm.trans (induceSlice_eq_sum_sliceCoord F q),
    fun g' hg'_reg hg'_pres hg'_sum m q hq ↦ eqOn_sliceCoord_of_decomposition hsym hF_stem
      (fun k ↦ isSliceFunctionOn_of_isLeftSliceRegularOn hopen hsym hconn hreal (hg'_reg k))
      hg'_pres (fun p hp ↦ (hEq hp).trans (hg'_sum p hp)) m hq⟩

/-- Scalar part identity $F_0 = \frac{1}{2}(F + F^c)$ at the stem level. -/
theorem stemScalarPart_eq_half_add_stemConj (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemScalarPart F z = (2⁻¹ : ℝ) • (F z + stemConj F z) := by
  have hadd : F z + star (F z) = (2 : ℝ) • ((F z).re : ℍ[ℂ]) := by rw [two_smul]; ext <;> simp
  rw [stemScalarPart_apply, stemConj_apply, hadd, smul_smul]; norm_num

/-- Vector part identity $F_v = \frac{1}{2}(F - F^c)$ at the stem level. -/
theorem stemVecPart_eq_half_sub_stemConj (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemVecPart F z = (2⁻¹ : ℝ) • (F z - stemConj F z) := by
  have hsub : F z - star (F z) = (2 : ℝ) • (F z - ((F z).re : ℍ[ℂ])) := by
    rw [two_smul]; ext <;> simp
  rw [stemVecPart_apply, stemConj_apply, hsub, smul_smul]; norm_num

/-- Induced scalar part identity $f_0 = \frac{1}{2}(f + f^c)$ on $\mathrm{axialDomain}(U_0)$. -/
theorem induceSlice_stemScalarPart_eq_half_add_regularConj {U₀ : Set ℂ}
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ}
    (hq : q ∈ axialDomain U₀) :
    induceSlice (stemScalarPart F) q =
      (2⁻¹ : ℝ) • (induceSlice F q + Quaternion.regularConj (induceSlice F) q) := by
  have hsp : stemScalarPart F = fun z ↦ (2⁻¹ : ℝ) • (F z + stemConj F z) :=
    funext (stemScalarPart_eq_half_add_stemConj F)
  rw [hsp, induceSlice_real_smul, induceSlice_add, induceSlice_stemConj_eq_regularConj hsym hF hq]

/-- Induced vector part identity $f_v = \frac{1}{2}(f - f^c)$ on $\mathrm{axialDomain}(U_0)$. -/
theorem induceSlice_stemVecPart_eq_half_sub_regularConj {U₀ : Set ℂ}
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ}
    (hq : q ∈ axialDomain U₀) :
    induceSlice (stemVecPart F) q =
      (2⁻¹ : ℝ) • (induceSlice F q - Quaternion.regularConj (induceSlice F) q) := by
  have hvp : stemVecPart F = fun z ↦ (2⁻¹ : ℝ) • (F z + (-stemConj F z)) := by
    funext z; rw [stemVecPart_eq_half_sub_stemConj, sub_eq_add_neg]
  rw [hvp, induceSlice_real_smul, induceSlice_add, induceSlice_neg, ← sub_eq_add_neg,
    induceSlice_stemConj_eq_regularConj hsym hF hq]

/-- Induced vector part expansion $f_v = f_1 i + f_2 j + f_3 k$. -/
theorem induceSlice_stemVecPart_eq_sum (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice (stemVecPart F) q = sliceCoord 1 F q * ⟨0, 1, 0, 0⟩ +
      sliceCoord 2 F q * ⟨0, 0, 1, 0⟩ + sliceCoord 3 F q * ⟨0, 0, 0, 1⟩ := by
  have hv_split : stemVecPart F = fun z ↦
      stemCoord 1 F z * Quaternion.toComplex ⟨0, 1, 0, 0⟩ +
        stemCoord 2 F z * Quaternion.toComplex ⟨0, 0, 1, 0⟩ +
        stemCoord 3 F z * Quaternion.toComplex ⟨0, 0, 0, 1⟩ := by funext z; ext <;> simp
  conv_lhs => rw [hv_split]
  rw [induceSlice_add, induceSlice_add, induceSlice_mul_toComplex_right,
    induceSlice_mul_toComplex_right, induceSlice_mul_toComplex_right]; rfl

/-- Regular conjugate decomposition $f^c = f_0 - f_v$ on $\mathrm{axialDomain}(U_0)$. -/
theorem induceSlice_stemConj_eq_scalar_sub_vec {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.regularConj (induceSlice F) q =
      induceSlice (stemScalarPart F) q - induceSlice (stemVecPart F) q := by
  have hc_split : stemConj F = fun z ↦ stemScalarPart F z + (-stemVecPart F z) := by
    funext z; ext <;> simp
  rw [← induceSlice_stemConj_eq_regularConj hsym hF hq, hc_split, induceSlice_add,
    induceSlice_neg, sub_eq_add_neg]

/-- Symmetrization decomposition $f^{\mathsf{s}} = f_0^2 + f_1^2 + f_2^2 + f_3^2$ on
$\mathrm{axialDomain}(U_0)$. -/
theorem induceSlice_stemSymmetrize_eq_sum_sq {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceSymmetrize (induceSlice F) q = sliceCoord 0 F q ^ 2 + sliceCoord 1 F q ^ 2 +
      sliceCoord 2 F q ^ 2 + sliceCoord 3 F q ^ 2 := by
  have hs_split : stemSymmetrize F = fun z ↦
      stemPow (stemCoord 0 F) 2 z + stemPow (stemCoord 1 F) 2 z +
        stemPow (stemCoord 2 F) 2 z + stemPow (stemCoord 3 F) 2 z := by
    funext z; rw [stemSymmetrize_apply, Quaternion.self_mul_star, Quaternion.normSq_def',
      stemPow_apply, stemPow_apply, stemPow_apply, stemPow_apply]
    simp only [stemCoord_apply, phiLinearEquiv_apply_zero, phiLinearEquiv_apply_one,
      phiLinearEquiv_apply_two, phiLinearEquiv_apply_three, Quaternion.coe_mul,
      Quaternion.coe_add, sq]
  have hsq : ∀ m : Fin 4, induceSlice (stemPow (stemCoord m F) 2) q = sliceCoord m F q ^ 2 := by
    intro m; have hm_stem := isStemFunction_stemCoord m hF
    have hm_pres := isSlicePreservingStem_stemCoord m U₀ F
    have hpow2 : stemPow (stemCoord m F) 2 = stemMul (stemCoord m F) (stemCoord m F) := by
      funext z; simp [sq]
    rw [hpow2, induceSlice_mul_eq_sliceMul hsym hm_stem hm_stem hq,
      sliceMul_eq_mul_of_isSlicePreservingStem_left hsym hm_stem hm_stem hm_pres hq,
      sq, sliceCoord_apply]
  rw [← induceSlice_stemSymmetrize_eq_sliceSymmetrize hsym hF hq, hs_split, induceSlice_add,
    induceSlice_add, induceSlice_add, hsq 0, hsq 1, hsq 2, hsq 3]

/-- Symmetrization decomposition $f^{\mathsf{s}} = f_0^2 + f_v^{\mathsf{s}}$ on
$\mathrm{axialDomain}(U_0)$. -/
theorem induceSlice_stemSymmetrize_eq_scalar_sq_add_vec_symmetrize {U₀ : Set ℂ}
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceSymmetrize (induceSlice F) q =
      induceSlice (stemScalarPart F) q ^ 2 +
        Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) q := by
  have hv_sum : Quaternion.sliceSymmetrize (induceSlice (stemVecPart F)) q =
      sliceCoord 1 F q ^ 2 + sliceCoord 2 F q ^ 2 + sliceCoord 3 F q ^ 2 := by
    have h0 : sliceCoord 0 (stemVecPart F) q = 0 := by simp [induceSlice_def]
    have h123 : ∀ m : Fin 4, m ≠ 0 → sliceCoord m (stemVecPart F) q = sliceCoord m F q := by
      intro m hm; have hcoord : stemCoord m (stemVecPart F) = stemCoord m F := by
        funext z; fin_cases m <;> first | exact absurd rfl hm | simp
      rw [sliceCoord_def, hcoord, ← sliceCoord_def]
    rw [induceSlice_stemSymmetrize_eq_sum_sq hsym (isStemFunction_stemVecPart hF) hq, h0,
      zero_pow two_ne_zero, zero_add, h123 1 (by decide), h123 2 (by decide), h123 3 (by decide)]
  rw [induceSlice_stemSymmetrize_eq_sum_sq hsym hF hq, hv_sum]
  change sliceCoord 0 F q ^ 2 + sliceCoord 1 F q ^ 2 + sliceCoord 2 F q ^ 2 +
      sliceCoord 3 F q ^ 2 =
    sliceCoord 0 F q ^ 2 + (sliceCoord 1 F q ^ 2 + sliceCoord 2 F q ^ 2 + sliceCoord 3 F q ^ 2)
  abel

/-! ### 4. Inner and cross $\star$-product decomposition -/

/-- The $\star$-inner product stem function $\langle F_v, G_v \rangle_{\star}(z) =
F_1(z) G_1(z) + F_2(z) G_2(z) + F_3(z) G_3(z)$ in $\mathbb{C} \otimes \mathbb{R}$. -/
def stemStarInner (F G : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ (((F z).imI * (G z).imI + (F z).imJ * (G z).imJ + (F z).imK * (G z).imK : ℂ) : ℍ[ℂ])

/-- Definitional unfolding of `stemStarInner`. -/
theorem stemStarInner_def (F G : ℂ → ℍ[ℂ]) :
    stemStarInner F G = fun z ↦
      (((F z).imI * (G z).imI + (F z).imJ * (G z).imJ + (F z).imK * (G z).imK : ℂ) : ℍ[ℂ]) :=
  rfl

@[simp, grind =]
theorem stemStarInner_apply (F G : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemStarInner F G z =
      (((F z).imI * (G z).imI + (F z).imJ * (G z).imJ + (F z).imK * (G z).imK : ℂ) : ℍ[ℂ]) :=
  rfl

/-- `stemStarInner` preserves stem functions. -/
theorem isStemFunction_stemStarInner {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (stemStarInner F G) := fun z hz ↦ by
  rw [stemStarInner_apply, hF hz, hG hz]
  simp only [Quaternion.imI_complexConj, Quaternion.imJ_complexConj, Quaternion.imK_complexConj]
  ext <;> simp

/-- `stemStarInner` is slice-preserving on every set. -/
theorem isSlicePreservingStem_stemStarInner (U₀ : Set ℂ) (F G : ℂ → ℍ[ℂ]) :
    IsSlicePreservingStem U₀ (stemStarInner F G) := fun z _ ↦
  ⟨(F z).imI * (G z).imI + (F z).imJ * (G z).imJ + (F z).imK * (G z).imK, rfl⟩

/-- `stemStarInner` preserves holomorphicity. -/
theorem isHolomorphicStem_stemStarInner {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]}
    (hF : IsHolomorphicStem U₀ F) (hG : IsHolomorphicStem U₀ G) :
    IsHolomorphicStem U₀ (stemStarInner F G) := by
  rw [isHolomorphicStem_iff_coords] at hF hG ⊢
  intro m; fin_cases m
  · have h : (fun z ↦ phiLinearEquiv (stemStarInner F G z) (0 : Fin 4)) =
        fun z ↦ phiLinearEquiv (F z) 1 * phiLinearEquiv (G z) 1 +
          phiLinearEquiv (F z) 2 * phiLinearEquiv (G z) 2 +
          phiLinearEquiv (F z) 3 * phiLinearEquiv (G z) 3 := by
      funext z; simp
    simpa only [Fin.zero_eta, h] using
      (((hF 1).fun_mul (hG 1)).fun_add ((hF 2).fun_mul (hG 2))).fun_add ((hF 3).fun_mul (hG 3))
  · have h : (fun z ↦ phiLinearEquiv (stemStarInner F G z) (1 : Fin 4)) = fun _ ↦ 0 := by
      funext z; simp
    simpa only [Fin.mk_one, h] using differentiableOn_const (0 : ℂ)
  · have h : (fun z ↦ phiLinearEquiv (stemStarInner F G z) (2 : Fin 4)) = fun _ ↦ 0 := by
      funext z; simp
    simpa only [Fin.reduceFinMk, h] using differentiableOn_const (0 : ℂ)
  · have h : (fun z ↦ phiLinearEquiv (stemStarInner F G z) (3 : Fin 4)) = fun _ ↦ 0 := by
      funext z; simp
    simpa only [Fin.reduceFinMk, h] using differentiableOn_const (0 : ℂ)

/-- Induced $\star$-inner product $\langle f_v, g_v \rangle_{\star}$ on slice functions. -/
noncomputable def sliceStarInner (F G : ℂ → ℍ[ℂ]) : ℍ → ℍ :=
  induceSlice (stemStarInner F G)

/-- Definitional unfolding of `sliceStarInner`. -/
theorem sliceStarInner_def (F G : ℂ → ℍ[ℂ]) :
    sliceStarInner F G = induceSlice (stemStarInner F G) :=
  rfl

/-- Coordinate $\star$-product identity $\langle f_v, g_v \rangle_{\star} = f_1 \star g_1 +
f_2 \star g_2 + f_3 \star g_3$. -/
theorem sliceStarInner_eq_sum_sliceMul {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    {q : ℍ} (hq : q ∈ axialDomain U₀) :
    sliceStarInner F G q =
      Quaternion.sliceMul (sliceCoord 1 F) (sliceCoord 1 G) q +
      Quaternion.sliceMul (sliceCoord 2 F) (sliceCoord 2 G) q +
      Quaternion.sliceMul (sliceCoord 3 F) (sliceCoord 3 G) q := by
  have h1 := induceSlice_mul_eq_sliceMul hsym (isStemFunction_stemCoord 1 hF)
    (isStemFunction_stemCoord 1 hG) hq
  have h2 := induceSlice_mul_eq_sliceMul hsym (isStemFunction_stemCoord 2 hF)
    (isStemFunction_stemCoord 2 hG) hq
  have h3 := induceSlice_mul_eq_sliceMul hsym (isStemFunction_stemCoord 3 hF)
    (isStemFunction_stemCoord 3 hG) hq
  have hs : stemStarInner F G = fun z ↦
      stemMul (stemCoord 1 F) (stemCoord 1 G) z +
      stemMul (stemCoord 2 F) (stemCoord 2 G) z +
      stemMul (stemCoord 3 F) (stemCoord 3 G) z := by
    funext z; ext <;> simp
  rw [sliceStarInner_def, hs, induceSlice_add, induceSlice_add, h1, h2, h3]
  rfl

/-- The $\star$-cross product stem function $(F_v \wedge_{\star} G_v)(z) =
\frac{1}{2}(F_v(z) G_v(z) - G_v(z) F_v(z))$. -/
noncomputable def stemStarCross (F G : ℂ → ℍ[ℂ]) : ℂ → ℍ[ℂ] :=
  fun z ↦ (2⁻¹ : ℝ) • ((F z).im * (G z).im - (G z).im * (F z).im)

/-- Definitional unfolding of `stemStarCross`. -/
theorem stemStarCross_def (F G : ℂ → ℍ[ℂ]) :
    stemStarCross F G = fun z ↦ (2⁻¹ : ℝ) • ((F z).im * (G z).im - (G z).im * (F z).im) :=
  rfl

/-- `stemStarCross` preserves stem functions. -/
theorem isStemFunction_stemStarCross {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (stemStarCross F G) := fun z hz ↦ by
  rw [stemStarCross_def]
  have himF : (F (star z)).im = Quaternion.complexConj (F z).im := by
    rw [hF hz]; ext <;> simp
  have himG : (G (star z)).im = Quaternion.complexConj (G z).im := by
    rw [hG hz]; ext <;> simp
  dsimp only
  rw [himF, himG, map_smul, map_sub, map_mul, map_mul]

/-- Induced $\star$-cross product $f_v \wedge_{\star} g_v$ on slice functions. -/
noncomputable def sliceStarCross (F G : ℂ → ℍ[ℂ]) : ℍ → ℍ :=
  induceSlice (stemStarCross F G)

/-- Definitional unfolding of `sliceStarCross`. -/
theorem sliceStarCross_def (F G : ℂ → ℍ[ℂ]) :
    sliceStarCross F G = induceSlice (stemStarCross F G) :=
  rfl

/-- `stemMul` decomposes into scalar and vector parts using `stemStarInner` and `stemStarCross`. -/
theorem stemMul_eq_star_decomp (F G : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemMul F G z =
      stemMul (stemScalarPart F) (stemScalarPart G) z - stemStarInner F G z +
      stemMul (stemScalarPart F) (stemVecPart G) z +
      stemMul (stemScalarPart G) (stemVecPart F) z + stemStarCross F G z := by
  have him : (F z).im * (G z).im = -stemStarInner F G z + stemStarCross F G z := by
    rw [stemStarInner_apply, stemStarCross_def]
    ext <;> simp <;> ring
  have hFz : F z = stemScalarPart F z + (F z).im := by
    rw [stemScalarPart_apply]; exact (Quaternion.re_add_im (F z)).symm
  have hGz : G z = stemScalarPart G z + (G z).im := by
    rw [stemScalarPart_apply]; exact (Quaternion.re_add_im (G z)).symm
  have hGv : stemVecPart G z = (G z).im := by ext <;> simp
  have hFv : stemVecPart F z = (F z).im := by ext <;> simp
  have hcomm : (G z).im * ((F z).re : ℍ[ℂ]) = ((F z).re : ℍ[ℂ]) * (G z).im :=
    (Quaternion.coe_commutes (F z).re (G z).im).symm
  have hcomm2 : (F z).im * ((G z).re : ℍ[ℂ]) = ((G z).re : ℍ[ℂ]) * (F z).im :=
    (Quaternion.coe_commutes (G z).re (F z).im).symm
  rw [stemMul_apply]
  conv_lhs => rw [hFz, hGz, add_mul, mul_add, mul_add]
  simp only [stemMul_apply, hGv, hFv, stemScalarPart_apply] at hcomm2 ⊢
  rw [hcomm2, him]
  abel

/-- **Inner/cross $\star$-product decomposition**: for stem functions $F, G$ on $U_0$,
$(f \star g)(q) = f_0(q) g_0(q) - \langle f_v, g_v \rangle_{\star}(q) +
f_0(q) g_v(q) + g_0(q) f_v(q) + (f_v \wedge_{\star} g_v)(q)$ on $\mathrm{axialDomain}(U_0)$. -/
theorem sliceMul_eq_star_decomp {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    {q : ℍ} (hq : q ∈ axialDomain U₀) :
    Quaternion.sliceMul (induceSlice F) (induceSlice G) q =
      induceSlice (stemScalarPart F) q * induceSlice (stemScalarPart G) q - sliceStarInner F G q +
      induceSlice (stemScalarPart F) q * induceSlice (stemVecPart G) q +
      induceSlice (stemScalarPart G) q * induceSlice (stemVecPart F) q + sliceStarCross F G q := by
  have hF0 := isStemFunction_stemScalarPart hF
  have hG0 := isStemFunction_stemScalarPart hG
  have hFv := isStemFunction_stemVecPart hF
  have hGv := isStemFunction_stemVecPart hG
  have hF0_pres := isSlicePreservingStem_stemCoord 0 U₀ F
  have hG0_pres := isSlicePreservingStem_stemCoord 0 U₀ G
  have hmul : stemMul F G = fun z ↦
      stemMul (stemScalarPart F) (stemScalarPart G) z + (-stemStarInner F G z) +
      stemMul (stemScalarPart F) (stemVecPart G) z +
      stemMul (stemScalarPart G) (stemVecPart F) z + stemStarCross F G z := by
    funext z; rw [stemMul_eq_star_decomp F G z, sub_eq_add_neg]
  rw [← induceSlice_mul_eq_sliceMul hsym hF hG hq, hmul, induceSlice_add, induceSlice_add,
    induceSlice_add, induceSlice_add, induceSlice_neg, ← sub_eq_add_neg,
    induceSlice_mul_eq_sliceMul hsym hF0 hG0 hq,
    sliceMul_eq_mul_of_isSlicePreservingStem_left hsym hF0 hG0 hF0_pres hq,
    induceSlice_mul_eq_sliceMul hsym hF0 hGv hq,
    sliceMul_eq_mul_of_isSlicePreservingStem_left hsym hF0 hGv hF0_pres hq,
    induceSlice_mul_eq_sliceMul hsym hG0 hFv hq,
    sliceMul_eq_mul_of_isSlicePreservingStem_left hsym hG0 hFv hG0_pres hq]
  rfl

end ConjugationAndDecomposition

end Papers.arxiv_2109_06920
