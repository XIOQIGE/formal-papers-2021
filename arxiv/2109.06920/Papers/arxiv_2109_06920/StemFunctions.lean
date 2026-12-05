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

public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.Analysis.Quaternion.SliceRegular.Basic
public import PaperLib.Analysis.Quaternion.SliceRegular.Representation

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Stem Functions, Complexified Quaternions, and Slice Regularity

Section 2 (`\label{secpreliminaries}`) of A. Altavilla and S. Mongodi, *Slice regular functions as
covering maps and global $\star$-roots* (`arXiv:2109.06920`), first part: coordinate isomorphism
$\phi : \mathbb{H}[\mathbb{C}] \simeq_{\mathbb{C}} \mathbb{C}^4$, evaluation maps `sliceEvalC`
and `biquatEval`, conjugate-symmetric domains `IsConjSymmetric`, axial domains `axialDomain`,
stem functions `IsStemFunction`, holomorphic stem functions `IsHolomorphicStem`, induced slice
functions `induceSlice`, canonical recovery `stemOfSlice`, and equivalence between complex
holomorphicity of $\phi \circ F$ and left slice regularity of $\mathcal{I}(F)$.

## Main declarations

* `Papers.«arxiv-2109.06920».phiLinearEquiv`: $\mathbb{C}$-linear coordinate isomorphism
  $\mathbb{H}[\mathbb{C}] \simeq_{\mathbb{C}} (\mathrm{Fin}\ 4 \to \mathbb{C})$.
* `Papers.«arxiv-2109.06920».sliceEvalC`, `Papers.«arxiv-2109.06920».biquatEval`: evaluation
  maps $\pi : \mathbb{C} \times \mathbb{H} \to \mathbb{H}$ and
  $\pi : \mathbb{H}[\mathbb{C}] \times \mathbb{H} \to \mathbb{H}$.
* `Papers.«arxiv-2109.06920».IsConjSymmetric`, `Papers.«arxiv-2109.06920».axialDomain`,
  `Papers.«arxiv-2109.06920».isSliceDomain_axialDomain`: conjugate-symmetric planar domains and
  their axially symmetric slice domains in $\mathbb{H}$.
* `Papers.«arxiv-2109.06920».IsStemFunction`, `Papers.«arxiv-2109.06920».IsHolomorphicStem`,
  `Papers.«arxiv-2109.06920».stemDeriv`, `Papers.«arxiv-2109.06920».induceSlice`,
  `Papers.«arxiv-2109.06920».stemOfSlice`, `Papers.«arxiv-2109.06920».IsSliceFunctionOn`,
  `Papers.«arxiv-2109.06920».isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice`: stem
  functions, induced slice functions, slice derivative formula, and holomorphicity equivalence.

## Source correspondence

`main.tex` (`\label{secpreliminaries}`): `\label{pi}`,
`\label{phimap}` (lines 285--316), and lines 323--336. Source discrepancies: None.
-/

@[expose] public section

open Filter Topology
open scoped Quaternion RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2109_06920

/-! ### 1. Coordinate isomorphism $\phi$ and evaluation maps -/

section EvalAndPhi

/-- Coordinate isomorphism $\phi : \mathbb{H}[\mathbb{C}] \simeq_{\mathbb{C}} \mathbb{C}^4$. -/
def phiLinearEquiv : ℍ[ℂ] ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun w := ![w.re, w.imI, w.imJ, w.imK]
  invFun z := ⟨z 0, z 1, z 2, z 3⟩
  left_inv _ := by ext <;> rfl
  right_inv z := by ext m; fin_cases m <;> rfl
  map_add' _ _ := by ext m; fin_cases m <;> rfl
  map_smul' _ _ := by ext m; fin_cases m <;> rfl

/-- Definitional unfolding of `phiLinearEquiv`. -/
theorem phiLinearEquiv_def (w : ℍ[ℂ]) :
    phiLinearEquiv w = ![w.re, w.imI, w.imJ, w.imK] :=
  rfl

/-- Explicit coordinate application of `phiLinearEquiv`. -/
theorem phiLinearEquiv_apply (w : ℍ[ℂ]) :
    phiLinearEquiv w = ![w.re, w.imI, w.imJ, w.imK] :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_apply_zero (w : ℍ[ℂ]) : phiLinearEquiv w 0 = w.re :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_apply_one (w : ℍ[ℂ]) : phiLinearEquiv w 1 = w.imI :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_apply_two (w : ℍ[ℂ]) : phiLinearEquiv w 2 = w.imJ :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_apply_three (w : ℍ[ℂ]) : phiLinearEquiv w 3 = w.imK :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_symm_apply (z : Fin 4 → ℂ) :
    phiLinearEquiv.symm z = ⟨z 0, z 1, z 2, z 3⟩ :=
  rfl

/-- Coordinate expansion of `phiLinearEquiv` on $p + \sqrt{-1}\,q \in \mathbb{H}[\mathbb{C}]$. -/
theorem phiLinearEquiv_toComplex_add_I_smul (p q : ℍ) :
    phiLinearEquiv (Quaternion.toComplex p + Complex.I • Quaternion.toComplex q) =
      ![(p.re : ℂ) + Complex.I * q.re, (p.imI : ℂ) + Complex.I * q.imI,
        (p.imJ : ℂ) + Complex.I * q.imJ, (p.imK : ℂ) + Complex.I * q.imK] := by
  ext m; fin_cases m <;> simp

@[simp, grind =]
theorem phiLinearEquiv_complexConj (w : ℍ[ℂ]) :
    phiLinearEquiv (Quaternion.complexConj w) = star (phiLinearEquiv w) := by
  ext m; fin_cases m <;> simp

/-- Quaternion conjugation commutes with `Quaternion.complexConj` on $\mathbb{H}[\mathbb{C}]$. -/
theorem star_complexConj (w : ℍ[ℂ]) :
    star (Quaternion.complexConj w) = Quaternion.complexConj (star w) :=
  (Quaternion.complexConj_star w).symm

/-- Slice evaluation $\pi(z, I) = \mathrm{Re}(z) + I\,\mathrm{Im}(z)$. -/
noncomputable def sliceEvalC (z : ℂ) (I : ℍ) : ℍ :=
  Quaternion.sliceEmbed I z

/-- Definitional unfolding of `sliceEvalC`. -/
theorem sliceEvalC_def (z : ℂ) (I : ℍ) :
    sliceEvalC z I = Quaternion.sliceEmbed I z :=
  rfl

@[simp, grind =]
theorem sliceEvalC_eq_sliceEmbed (z : ℂ) (I : ℍ) :
    sliceEvalC z I = Quaternion.sliceEmbed I z :=
  rfl

/-- Coordinate formula $\pi(z, I) = \mathrm{Re}(z) + I\,\mathrm{Im}(z)$. -/
theorem sliceEvalC_eq_re_add_mul_im (z : ℂ) (I : ℍ) :
    sliceEvalC z I = (z.re : ℍ) + I * (z.im : ℍ) := by
  rw [sliceEvalC_def, Quaternion.sliceEmbed_def, Quaternion.mul_coe_eq_smul]

/-- Evaluation map $\pi : \mathbb{H}[\mathbb{C}] \times \mathbb{H} \to \mathbb{H}$,
$\pi(w, I) = w_0 + I w_1$. -/
noncomputable def biquatEval (w : ℍ[ℂ]) (I : ℍ) : ℍ :=
  w.realPart + I * w.imagPart

/-- Definitional unfolding of `biquatEval`. -/
theorem biquatEval_def (w : ℍ[ℂ]) (I : ℍ) :
    biquatEval w I = w.realPart + I * w.imagPart :=
  rfl

@[simp, grind =]
theorem biquatEval_zero (I : ℍ) : biquatEval 0 I = 0 := by
  simp [biquatEval_def]

/-- Additivity of `biquatEval`. -/
theorem biquatEval_add (v w : ℍ[ℂ]) (I : ℍ) :
    biquatEval (v + w) I = biquatEval v I + biquatEval w I := by
  simp only [biquatEval_def, map_add, mul_add]; abel

/-- Subtraction law for `biquatEval`. -/
theorem biquatEval_sub (v w : ℍ[ℂ]) (I : ℍ) :
    biquatEval (v - w) I = biquatEval v I - biquatEval w I := by
  simp only [biquatEval_def, map_sub, mul_sub]; abel

/-- Negation law for `biquatEval`. -/
theorem biquatEval_neg (w : ℍ[ℂ]) (I : ℍ) :
    biquatEval (-w) I = -biquatEval w I := by
  simp only [biquatEval_def, map_neg, mul_neg]; abel

/-- Real homogeneity of `biquatEval`. -/
theorem biquatEval_smul_real (r : ℝ) (w : ℍ[ℂ]) (I : ℍ) :
    biquatEval (r • w) I = r • biquatEval w I := by
  simp only [biquatEval_def, map_smul, mul_smul_comm, smul_add]

@[simp, grind =]
theorem biquatEval_toComplex (q I : ℍ) :
    biquatEval (Quaternion.toComplex q) I = q := by
  simp [biquatEval_def]

/-- Evaluation on `Complex.I • Quaternion.toComplex q` equals $I q$. -/
theorem biquatEval_I_smul_toComplex (q I : ℍ) :
    biquatEval (Complex.I • Quaternion.toComplex q) I = I * q := by
  simp [biquatEval_def]

/-- Evaluation on $p + \sqrt{-1}\,q$ equals $p + I q$. -/
theorem biquatEval_toComplex_add_I_smul (p q I : ℍ) :
    biquatEval (Quaternion.toComplex p + Complex.I • Quaternion.toComplex q) I = p + I * q := by
  rw [biquatEval_add, biquatEval_toComplex, biquatEval_I_smul_toComplex]

private lemma complex_smul_decomp {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] (c : ℂ) (v : E) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by simp [Complex.re_add_im]
  have hs (r : ℝ) (x : E) : (r : ℂ) • x = r • x := algebraMap_smul (R := ℝ) (A := ℂ) r x
  conv_lhs => rw [hc, add_smul, mul_smul, hs, hs]

/-- On pure tensors $z \otimes q$, $\pi(z \otimes q, I) = \pi(z, I) q$. -/
theorem biquatEval_baseChange_tmul (z : ℂ) (q I : ℍ) :
    biquatEval (Quaternion.baseChangeRealComplex (z ⊗ₜ[ℝ] q)) I = sliceEvalC z I * q := by
  rw [Quaternion.baseChangeRealComplex_tmul, complex_smul_decomp, biquatEval_add,
    biquatEval_smul_real, biquatEval_smul_real, biquatEval_toComplex, biquatEval_I_smul_toComplex,
    sliceEvalC_eq_re_add_mul_im, add_mul, Quaternion.coe_mul_eq_smul, mul_assoc,
    Quaternion.coe_commutes z.im q, ← mul_assoc, Quaternion.mul_coe_eq_smul, ← mul_smul_comm]

/-- Evaluation on `(z : ℍ[ℂ])` coincides with `sliceEvalC z I`. -/
theorem biquatEval_coe_complex (z : ℂ) (I : ℍ) :
    biquatEval (z : ℍ[ℂ]) I = sliceEvalC z I := by
  rw [biquatEval_def, Quaternion.realPart_coe, Quaternion.imagPart_coe,
    sliceEvalC_eq_re_add_mul_im]

/-- Evaluation intertwines `Quaternion.complexConj` with sign reversal. -/
theorem biquatEval_complexConj_neg (w : ℍ[ℂ]) (I : ℍ) :
    biquatEval (Quaternion.complexConj w) (-I) = biquatEval w I := by
  simp [biquatEval_def]

/-- Complex scalar multiplication intertwines with left multiplication by $\iota_I(c)$. -/
theorem biquatEval_smul_complex {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (c : ℂ) (w : ℍ[ℂ]) :
    biquatEval (c • w) I = Quaternion.sliceEmbed I c * biquatEval w I := by
  have hI_act : biquatEval (Complex.I • w) I = I * biquatEval w I := by
    have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
    rw [biquatEval_def, Quaternion.realPart_I_smul, Quaternion.imagPart_I_smul,
      biquatEval_def, mul_add, ← mul_assoc, hII, neg_one_mul, add_comm]
  rw [complex_smul_decomp, biquatEval_add, biquatEval_smul_real, biquatEval_smul_real, hI_act,
    Quaternion.sliceEmbed_def, add_mul, Quaternion.coe_mul_eq_smul, ← smul_mul_assoc]

private lemma norm_part_le {p : ℍ} {M : ℝ} (hM : 0 ≤ M) (h0 : |p.re| ≤ M)
    (h1 : |p.imI| ≤ M) (h2 : |p.imJ| ≤ M) (h3 : |p.imK| ≤ M) : ‖p‖ ≤ 2 * M := by
  have hs (x : ℝ) (hx : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hns : ‖p‖ ^ 2 = p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hsq : ‖p‖ ^ 2 ≤ (2 * M) ^ 2 := by linarith [hs _ h0, hs _ h1, hs _ h2, hs _ h3]
  nlinarith [norm_nonneg p]

private lemma real_smul_eq_coe_smul (r : ℝ) (w : ℍ[ℂ]) : r • w = (r : ℂ) • w :=
  (algebraMap_smul (R := ℝ) (A := ℂ) r w).symm

private lemma norm_biquatEval_phiSymm_le (I : ℍ) (z : Fin 4 → ℂ) :
    ‖biquatEval (phiLinearEquiv.symm z) I‖ ≤ 2 * (1 + ‖I‖) * ‖z‖ := by
  have hc (m : Fin 4) : ‖z m‖ ≤ ‖z‖ := norm_le_pi_norm z m
  have hr := norm_part_le (p := (phiLinearEquiv.symm z).realPart) (norm_nonneg z)
    (by simpa only [Quaternion.re_realPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_re_le_norm (z 0)).trans (hc 0))
    (by simpa only [Quaternion.imI_realPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_re_le_norm (z 1)).trans (hc 1))
    (by simpa only [Quaternion.imJ_realPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_re_le_norm (z 2)).trans (hc 2))
    (by simpa only [Quaternion.imK_realPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_re_le_norm (z 3)).trans (hc 3))
  have hi := norm_part_le (p := (phiLinearEquiv.symm z).imagPart) (norm_nonneg z)
    (by simpa only [Quaternion.re_imagPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_im_le_norm (z 0)).trans (hc 0))
    (by simpa only [Quaternion.imI_imagPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_im_le_norm (z 1)).trans (hc 1))
    (by simpa only [Quaternion.imJ_imagPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_im_le_norm (z 2)).trans (hc 2))
    (by simpa only [Quaternion.imK_imagPart, phiLinearEquiv_symm_apply] using
      (Complex.abs_im_le_norm (z 3)).trans (hc 3))
  calc ‖biquatEval (phiLinearEquiv.symm z) I‖
      ≤ ‖(phiLinearEquiv.symm z).realPart‖ + ‖I‖ * ‖(phiLinearEquiv.symm z).imagPart‖ := by
        simpa only [biquatEval_def, norm_mul] using
          norm_add_le (phiLinearEquiv.symm z).realPart (I * (phiLinearEquiv.symm z).imagPart)
    _ ≤ 2 * ‖z‖ + ‖I‖ * (2 * ‖z‖) := by gcongr
    _ = 2 * (1 + ‖I‖) * ‖z‖ := by ring

private noncomputable def biquatEvalPhiSymmCLM (I : ℍ) : (Fin 4 → ℂ) →L[ℝ] ℍ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ biquatEval (phiLinearEquiv.symm z) I
      map_add' := fun z w ↦ by rw [map_add, biquatEval_add]
      map_smul' := fun r z ↦ by
        have hrz : r • z = (r : ℂ) • z := (algebraMap_smul (R := ℝ) (A := ℂ) r z).symm
        rw [hrz, map_smul, RingHom.id_apply, ← real_smul_eq_coe_smul, biquatEval_smul_real] }
    (2 * (1 + ‖I‖)) (norm_biquatEval_phiSymm_le I)

private lemma norm_toComplexFin4_le (q : ℍ) :
    ‖phiLinearEquiv (Quaternion.toComplex q)‖ ≤ 1 * ‖q‖ := by
  have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
    simpa only [← sq] using
      (Quaternion.normSq_def' q).symm.trans (Quaternion.normSq_eq_norm_mul_self q)
  have hle (x : ℝ) (hx : x ^ 2 ≤ ‖q‖ ^ 2) : ‖(x : ℂ)‖ ≤ ‖q‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hx (norm_nonneg q))
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg q)]
  intro m; fin_cases m
  · change ‖phiLinearEquiv (Quaternion.toComplex q) 0‖ ≤ _
    simp only [phiLinearEquiv_apply_zero, Quaternion.re_toComplex]
    exact hle q.re (by linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
  · change ‖phiLinearEquiv (Quaternion.toComplex q) 1‖ ≤ _
    simp only [phiLinearEquiv_apply_one, Quaternion.imI_toComplex]
    exact hle q.imI (by linarith [sq_nonneg q.re, sq_nonneg q.imJ, sq_nonneg q.imK])
  · change ‖phiLinearEquiv (Quaternion.toComplex q) 2‖ ≤ _
    simp only [phiLinearEquiv_apply_two, Quaternion.imJ_toComplex]
    exact hle q.imJ (by linarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imK])
  · change ‖phiLinearEquiv (Quaternion.toComplex q) 3‖ ≤ _
    simp only [phiLinearEquiv_apply_three, Quaternion.imK_toComplex]
    exact hle q.imK (by linarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ])

private noncomputable def toComplexFin4CLM : ℍ →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.mkContinuous
    (phiLinearEquiv.toLinearMap.restrictScalars ℝ |>.comp Quaternion.toComplex.toLinearMap)
    1 norm_toComplexFin4_le

end EvalAndPhi

/-! ### 2. Conjugate-symmetric domains, stem functions, and slice regularity -/

section StemAndSliceRegular

/-- A subset $U_0 \subseteq \mathbb{C}$ is conjugate-symmetric if $z \in U_0 \implies \bar{z} \in
U_0$. -/
def IsConjSymmetric (U₀ : Set ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ U₀ → star z ∈ U₀

/-- Definitional unfolding of `IsConjSymmetric`. -/
theorem isConjSymmetric_def (U₀ : Set ℂ) :
    IsConjSymmetric U₀ = ∀ ⦃z : ℂ⦄, z ∈ U₀ → star z ∈ U₀ :=
  rfl

@[simp, grind =]
theorem isConjSymmetric_iff {U₀ : Set ℂ} :
    IsConjSymmetric U₀ ↔ ∀ z ∈ U₀, star z ∈ U₀ :=
  Iff.rfl

/-- Conjugate invariance in iff form on a conjugate-symmetric set. -/
theorem IsConjSymmetric.star_mem_iff {U₀ : Set ℂ} (hU₀ : IsConjSymmetric U₀) (z : ℂ) :
    star z ∈ U₀ ↔ z ∈ U₀ :=
  ⟨fun hz ↦ star_star z ▸ hU₀ hz, fun hz ↦ hU₀ hz⟩

/-- Axial domain $\mathrm{axialDomain}(U_0) = \{\pi(z, I) \mid z \in U_0,\ I \in \mathbb{S}\}$. -/
def axialDomain (U₀ : Set ℂ) : Set ℍ :=
  {q : ℍ | ∃ z ∈ U₀, ∃ I ∈ Quaternion.imaginaryUnitSphere, sliceEvalC z I = q}

/-- Definitional unfolding of `axialDomain`. -/
theorem axialDomain_def (U₀ : Set ℂ) :
    axialDomain U₀ = {q : ℍ | ∃ z ∈ U₀, ∃ I ∈ Quaternion.imaginaryUnitSphere, sliceEvalC z I = q} :=
  rfl

@[simp, grind =]
theorem mem_axialDomain_iff {U₀ : Set ℂ} {q : ℍ} :
    q ∈ axialDomain U₀ ↔ ∃ z ∈ U₀, ∃ I ∈ Quaternion.imaginaryUnitSphere, sliceEvalC z I = q :=
  Iff.rfl

private lemma upperSliceCoord_sliceEmbed {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    (z : ℂ) :
    (⟨(Quaternion.sliceEmbed I z).re, ‖(Quaternion.sliceEmbed I z).im‖⟩ : ℂ) =
      if 0 ≤ z.im then z else star z := by
  have hre := Quaternion.re_sliceEmbed hI z
  have him : ‖(Quaternion.sliceEmbed I z).im‖ = |z.im| := by
    simp [Quaternion.im_sliceEmbed hI, norm_smul,
      Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hI]
  split_ifs with h
  · exact Complex.ext hre (by simp [him, abs_of_nonneg h])
  · exact Complex.ext hre (by simp [him, abs_of_neg (not_le.mp h)])

/-- Every axial domain $\mathrm{axialDomain}(U_0)$ is axially symmetric. -/
theorem isAxiallySymmetric_axialDomain (U₀ : Set ℂ) :
    Quaternion.IsAxiallySymmetric (axialDomain U₀) := by
  rintro p ⟨z, hz, I, hI, rfl⟩ q hq
  rw [sliceEvalC_eq_sliceEmbed, Quaternion.mem_sAxialSphere_iff_re_eq_and_norm_im_eq] at hq
  obtain ⟨J, hJ, hJq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hc : (⟨q.re, ‖q.im‖⟩ : ℂ) = if 0 ≤ z.im then z else star z := by
    rw [← upperSliceCoord_sliceEmbed hI z, ← hq.1, ← hq.2]
  split_ifs at hc with hzim
  · exact ⟨z, hz, J, hJ, by rw [sliceEvalC_eq_sliceEmbed, ← hc, hJq]⟩
  · exact ⟨z, hz, -J, Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hJ, by
      rw [sliceEvalC_eq_sliceEmbed, Quaternion.sliceEmbed_neg_left, ← hc, hJq]⟩

/-- For conjugate-symmetric $U_0$, $q \in \mathrm{axialDomain}(U_0)$ iff
$\mathrm{Re}(q) + i \|\mathrm{Im}(q)\| \in U_0$. -/
theorem mem_axialDomain_iff_re_norm_im {U₀ : Set ℂ} (hU₀ : IsConjSymmetric U₀) {q : ℍ} :
    q ∈ axialDomain U₀ ↔ (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ U₀ := by
  constructor
  · rintro ⟨z, hz, I, hI, rfl⟩; have hc := upperSliceCoord_sliceEmbed hI z; split_ifs at hc with h
    · simpa [sliceEvalC_eq_sliceEmbed, hc] using hz
    · simpa [sliceEvalC_eq_sliceEmbed, hc] using hU₀ hz
  · intro hmem; obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
    exact ⟨⟨q.re, ‖q.im‖⟩, hmem, I, hI, hIq⟩

/-- Slice preimage of $\mathrm{axialDomain}(U_0)$ along $I \in \mathbb{S}$ equals $U_0$. -/
theorem slicePreimage_axialDomain {U₀ : Set ℂ} (hU₀ : IsConjSymmetric U₀) {I : ℍ}
    (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    Quaternion.slicePreimage I (axialDomain U₀) = U₀ := by
  ext z; rw [Quaternion.mem_slicePreimage_iff, mem_axialDomain_iff_re_norm_im hU₀,
    upperSliceCoord_sliceEmbed hI z]; split_ifs; exacts [Iff.rfl, hU₀.star_mem_iff z]

/-- For open conjugate-symmetric $U_0 \subseteq \mathbb{C}$, $\mathrm{axialDomain}(U_0)$ is open.
-/
theorem isOpen_axialDomain {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀) :
    IsOpen (axialDomain U₀) := by
  have him : Continuous (fun q : ℍ ↦ q.im) := by
    rw [show (fun q : ℍ ↦ q.im) = fun q : ℍ ↦ q - (q.re : ℍ) from
      funext fun q ↦ eq_sub_of_add_eq' (Quaternion.re_add_im q)]
    exact continuous_id.sub (Quaternion.continuous_coe.comp Quaternion.continuous_re)
  have hc : Continuous (fun q : ℍ ↦ (⟨q.re, ‖q.im‖⟩ : ℂ)) := by
    rw [show (fun q : ℍ ↦ (⟨q.re, ‖q.im‖⟩ : ℂ)) = fun q ↦ (q.re : ℂ) + (‖q.im‖ : ℂ) * Complex.I
      from funext fun q ↦ Complex.ext (by simp) (by simp)]
    exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
      ((Complex.continuous_ofReal.comp him.norm).mul continuous_const)
  rw [show axialDomain U₀ = (fun q : ℍ ↦ (⟨q.re, ‖q.im‖⟩ : ℂ)) ⁻¹' U₀ from
    Set.ext fun _ ↦ mem_axialDomain_iff_re_norm_im hsym]; exact hopen.preimage hc

/-- For open, conjugate-symmetric, preconnected $U_0$ meeting $\mathbb{R}$,
$\mathrm{axialDomain}(U_0)$ is a slice domain in $\mathbb{H}$. -/
theorem isSliceDomain_axialDomain {U₀ : Set ℂ} (hopen : IsOpen U₀) (hsym : IsConjSymmetric U₀)
    (hconn : IsPreconnected U₀) (hreal : (U₀ ∩ Set.range Complex.ofReal).Nonempty) :
    Quaternion.IsSliceDomain (axialDomain U₀) := by
  obtain ⟨_, hx₀U, x₀, rfl⟩ := hreal; refine ⟨isOpen_axialDomain hopen hsym, ?_, ?_⟩
  · have hEq : axialDomain U₀ =
        ⋃₀ ((fun I ↦ Quaternion.sliceEmbed I '' U₀) '' Quaternion.imaginaryUnitSphere) := by
      ext q; exact ⟨fun ⟨z, hz, I, hI, hq⟩ ↦ ⟨_, ⟨I, hI, rfl⟩, z, hz, hq⟩,
        fun ⟨_, ⟨I, hI, rfl⟩, z, hz, hq⟩ ↦ ⟨z, hz, I, hI, hq⟩⟩
    rw [hEq]; refine isPreconnected_sUnion (x₀ : ℍ) _ ?_ ?_
    · rintro _ ⟨I, -, rfl⟩; exact ⟨(x₀ : ℂ), hx₀U, Quaternion.sliceEmbed_coe_real I x₀⟩
    · rintro _ ⟨I, -, rfl⟩
      exact hconn.image (Quaternion.sliceEmbed I) (Quaternion.continuous_sliceEmbed I).continuousOn
  · exact ⟨(x₀ : ℍ), ⟨(x₀ : ℂ), hx₀U, ⟨0, 1, 0, 0⟩, Quaternion.imI_mem_imaginaryUnitSphere,
      by simp⟩, x₀, rfl⟩

/-- $F : \mathbb{C} \to \mathbb{H}[\mathbb{C}]$ is a *stem function* on $U_0$ if
$F(\bar{z}) = \overline{F(z)}$ on $U_0$. -/
def IsStemFunction (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ U₀ → F (star z) = Quaternion.complexConj (F z)

/-- Definitional unfolding of `IsStemFunction`. -/
theorem isStemFunction_def (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsStemFunction U₀ F = ∀ ⦃z : ℂ⦄, z ∈ U₀ → F (star z) = Quaternion.complexConj (F z) :=
  rfl

@[simp, grind =]
theorem isStemFunction_iff {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} :
    IsStemFunction U₀ F ↔ ∀ z ∈ U₀, F (star z) = Quaternion.complexConj (F z) :=
  Iff.rfl

/-- Restriction of a stem function to a smaller domain. -/
theorem IsStemFunction.mono {U₀ V₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction V₀ F)
    (hUV : U₀ ⊆ V₀) : IsStemFunction U₀ F :=
  fun _ hz ↦ hF (hUV hz)

/-- Sum of stem functions is a stem function. -/
theorem IsStemFunction.add {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (fun z ↦ F z + G z) := fun _ hz ↦ by
  dsimp only; rw [hF hz, hG hz, map_add]

/-- Difference of stem functions is a stem function. -/
theorem IsStemFunction.sub {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (fun z ↦ F z - G z) := fun _ hz ↦ by
  dsimp only; rw [hF hz, hG hz, map_sub]

/-- Negation of a stem function is a stem function. -/
theorem IsStemFunction.neg {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (fun z ↦ -F z) := fun _ hz ↦ by
  dsimp only; rw [hF hz, map_neg]

/-- Real scalar multiple of a stem function is a stem function. -/
theorem IsStemFunction.real_smul {U₀ : Set ℂ} (r : ℝ) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (fun z ↦ r • F z) := fun _ hz ↦ by
  dsimp only; rw [hF hz, map_smul]

/-- Product of stem functions is a stem function. -/
theorem IsStemFunction.mul {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    (hG : IsStemFunction U₀ G) : IsStemFunction U₀ (fun z ↦ F z * G z) := fun _ hz ↦ by
  dsimp only; rw [hF hz, hG hz, map_mul]

/-- Natural power of a stem function is a stem function. -/
theorem IsStemFunction.pow {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) (k : ℕ) :
    IsStemFunction U₀ (fun z ↦ F z ^ k) := fun _ hz ↦ by
  dsimp only; rw [hF hz, map_pow]

/-- Quaternionic conjugation of a stem function is a stem function. -/
theorem IsStemFunction.star {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsStemFunction U₀ (fun z ↦ star (F z)) := fun _ hz ↦ by
  dsimp only; rw [hF hz, Quaternion.complexConj_star]

/-- Constant real quaternions define stem functions on any domain. -/
theorem isStemFunction_const_toComplex (U₀ : Set ℂ) (q : ℍ) :
    IsStemFunction U₀ (fun _ : ℂ ↦ Quaternion.toComplex q) := fun _ _ ↦ by
  rw [Quaternion.complexConj_toComplex]

/-- At any real point $x \in U_0 \cap \mathbb{R}$, a stem function has vanishing `imagPart`. -/
theorem imagPart_eq_zero_of_isStemFunction_ofReal {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {x : ℝ} (hx : (x : ℂ) ∈ U₀) :
    (F (x : ℂ)).imagPart = 0 := by
  have hconj := hF hx; rw [Complex.star_def, Complex.conj_ofReal] at hconj
  have him : (F (x : ℂ)).imagPart = -(F (x : ℂ)).imagPart := by
    simpa only [Quaternion.imagPart_complexConj] using congrArg Quaternion.imagPart hconj
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr him :
    (2 : ℝ) • (F (x : ℂ)).imagPart = 0)).resolve_left two_ne_zero

/-- Holomorphicity of $F : \mathbb{C} \to \mathbb{H}[\mathbb{C}]$ on $U_0 \subseteq \mathbb{C}$
via the complex coordinate isomorphism $\phi : \mathbb{H}[\mathbb{C}] \simeq_{\mathbb{C}}
\mathbb{C}^4$. -/
def IsHolomorphicStem (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) : Prop :=
  DifferentiableOn ℂ (fun z ↦ phiLinearEquiv (F z)) U₀

/-- Definitional unfolding of `IsHolomorphicStem`. -/
theorem isHolomorphicStem_def (U₀ : Set ℂ) (F : ℂ → ℍ[ℂ]) :
    IsHolomorphicStem U₀ F = DifferentiableOn ℂ (fun z ↦ phiLinearEquiv (F z)) U₀ :=
  rfl

@[simp, grind =]
theorem isHolomorphicStem_iff {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} :
    IsHolomorphicStem U₀ F ↔ DifferentiableOn ℂ (fun z ↦ phiLinearEquiv (F z)) U₀ :=
  Iff.rfl

/-- Holomorphicity of a stem function restricts to subsets. -/
theorem IsHolomorphicStem.mono {U₀ V₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsHolomorphicStem V₀ F)
    (hUV : U₀ ⊆ V₀) : IsHolomorphicStem U₀ F :=
  DifferentiableOn.mono hF hUV

/-- Complex derivative $F'(z) \in \mathbb{H}[\mathbb{C}]$ of $F : \mathbb{C} \to
\mathbb{H}[\mathbb{C}]$ via $\phi$. -/
noncomputable def stemDeriv (F : ℂ → ℍ[ℂ]) (z : ℂ) : ℍ[ℂ] :=
  phiLinearEquiv.symm (deriv (fun w ↦ phiLinearEquiv (F w)) z)

/-- Definitional unfolding of `stemDeriv`. -/
theorem stemDeriv_def (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    stemDeriv F z = phiLinearEquiv.symm (deriv (fun w ↦ phiLinearEquiv (F w)) z) :=
  rfl

@[simp, grind =]
theorem phiLinearEquiv_stemDeriv (F : ℂ → ℍ[ℂ]) (z : ℂ) :
    phiLinearEquiv (stemDeriv F z) = deriv (fun w ↦ phiLinearEquiv (F w)) z :=
  phiLinearEquiv.apply_symm_apply _

/-- Induced slice function $\mathcal{I}(F) : \mathbb{H} \to \mathbb{H}$. -/
noncomputable def induceSlice (F : ℂ → ℍ[ℂ]) (q : ℍ) : ℍ :=
  (F ⟨q.re, ‖q.im‖⟩).realPart + (‖q.im‖⁻¹ • q.im) * (F ⟨q.re, ‖q.im‖⟩).imagPart

/-- Definitional unfolding of `induceSlice`. -/
theorem induceSlice_def (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice F q =
      (F ⟨q.re, ‖q.im‖⟩).realPart + (‖q.im‖⁻¹ • q.im) * (F ⟨q.re, ‖q.im‖⟩).imagPart :=
  rfl

/-- Additivity of `induceSlice` in the stem function. -/
theorem induceSlice_add (A B : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice (fun z ↦ A z + B z) q = induceSlice A q + induceSlice B q := by
  simp only [induceSlice_def, map_add, mul_add]; abel

/-- Negation pulls out of `induceSlice`. -/
theorem induceSlice_neg (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice (fun z ↦ -F z) q = -induceSlice F q := by
  simp only [induceSlice_def, map_neg, mul_neg]; abel

/-- Real scalar multiplication pulls out of `induceSlice`. -/
theorem induceSlice_real_smul (r : ℝ) (F : ℂ → ℍ[ℂ]) (q : ℍ) :
    induceSlice (fun z ↦ r • F z) q = r • induceSlice F q := by
  simp only [induceSlice_def, map_smul, mul_smul_comm, smul_add]

/-- Along any slice $I \in \mathbb{S}$, $\mathcal{I}(F)(\pi(z, I)) = \pi(F(z), I)$. -/
theorem induceSlice_sliceEvalC {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F)
    {z : ℂ} (hz : z ∈ U₀) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) :
    induceSlice F (sliceEvalC z I) = biquatEval (F z) I := by
  rw [sliceEvalC_eq_sliceEmbed]
  have hpos : ∀ {L : ℍ}, L ∈ Quaternion.imaginaryUnitSphere → ∀ {w : ℂ}, 0 < w.im →
      induceSlice F (Quaternion.sliceEmbed L w) = biquatEval (F w) L := by
    intro L hL w hw
    have hc : (⟨(Quaternion.sliceEmbed L w).re, ‖(Quaternion.sliceEmbed L w).im‖⟩ : ℂ) = w := by
      rw [upperSliceCoord_sliceEmbed hL w, ite_eq_left_iff.mpr fun h ↦ absurd hw.le h]
    have him := Quaternion.im_sliceEmbed hL w
    have hn : ‖(Quaternion.sliceEmbed L w).im‖ = w.im := by
      rw [him, norm_smul, Quaternion.norm_eq_one_of_mem_imaginaryUnitSphere hL, mul_one,
        Real.norm_eq_abs, abs_of_pos hw]
    rw [induceSlice_def, hc, hn, him, smul_smul, inv_mul_cancel₀ hw.ne', one_smul, biquatEval_def]
  rcases lt_trichotomy z.im 0 with hzim | hzim | hzim
  · rw [← star_star z, ← Quaternion.sliceEmbed_neg_left,
      hpos (Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hI)
        (by simp only [Complex.star_def, Complex.conj_im]; linarith),
      star_star, hF hz, biquatEval_complexConj_neg]
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
    have him0 : (Quaternion.sliceEmbed I z).im = 0 := by simp [Quaternion.im_sliceEmbed hI, hzim]
    have hc : (⟨(Quaternion.sliceEmbed I z).re, ‖(Quaternion.sliceEmbed I z).im‖⟩ : ℂ) = z := by
      rw [upperSliceCoord_sliceEmbed hI z, ite_eq_left_iff.mpr fun h ↦ absurd hzim.ge h]
    rw [induceSlice_def, hc, him0, norm_zero, inv_zero, zero_smul, zero_mul, add_zero,
      biquatEval_def, show (F z).imagPart = 0 from
        hz_eq ▸ imagPart_eq_zero_of_isStemFunction_ofReal hF (hz_eq ▸ hz), mul_zero, add_zero]
  · exact hpos hI hzim

/-- Two stem functions inducing the same slice function on $\mathrm{axialDomain}(U_0)$ agree on
$U_0$. -/
theorem eqOn_of_induceSlice_eqOn {U₀ : Set ℂ} {F G : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) (hG : IsStemFunction U₀ G)
    (hEq : Set.EqOn (induceSlice F) (induceSlice G) (axialDomain U₀)) :
    Set.EqOn F G U₀ := by
  intro z hz; set I₀ : ℍ := ⟨0, 1, 0, 0⟩; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  have hnI₀ := Quaternion.neg_mem_imaginaryUnitSphere_iff.mpr hI₀
  have hpos := hEq ⟨z, hz, I₀, hI₀, rfl⟩; have hneg := hEq ⟨z, hz, -I₀, hnI₀, rfl⟩
  rw [induceSlice_sliceEvalC hF hz hI₀, induceSlice_sliceEvalC hG hz hI₀,
    biquatEval_def, biquatEval_def] at hpos
  rw [induceSlice_sliceEvalC hF hz hnI₀, induceSlice_sliceEvalC hG hz hnI₀,
    biquatEval_def, biquatEval_def, neg_mul, neg_mul] at hneg
  have hre : (F z).realPart = (G z).realPart := smul_right_injective ℍ (two_ne_zero : (2 : ℝ) ≠ 0)
    (by dsimp only; rw [two_smul, two_smul]
        calc (F z).realPart + (F z).realPart
            = ((F z).realPart + I₀ * (F z).imagPart) +
                ((F z).realPart + -(I₀ * (F z).imagPart)) := by abel
          _ = ((G z).realPart + I₀ * (G z).imagPart) +
                ((G z).realPart + -(I₀ * (G z).imagPart)) := by rw [hpos, hneg]
          _ = (G z).realPart + (G z).realPart := by abel)
  have him_mul : I₀ * (F z).imagPart = I₀ * (G z).imagPart := add_left_cancel (hre ▸ hpos)
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI₀
  exact Quaternion.ext_realPart_imagPart hre (by
    calc (F z).imagPart
        = -(I₀ * (I₀ * (F z).imagPart)) := by rw [← mul_assoc, hII, neg_one_mul, neg_neg]
      _ = -(I₀ * (I₀ * (G z).imagPart)) := by rw [him_mul]
      _ = (G z).imagPart := by rw [← mul_assoc, hII, neg_one_mul, neg_neg])

private lemma induceSlice_imI_parts {U₀ : Set ℂ} (hsym : IsConjSymmetric U₀)
    {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) {z : ℂ} (hz : z ∈ U₀) :
    let I₀ : ℍ := ⟨0, 1, 0, 0⟩
    (2⁻¹ : ℝ) • (induceSlice F (Quaternion.sliceEmbed I₀ z) +
      induceSlice F (Quaternion.sliceEmbed I₀ (star z))) = (F z).realPart ∧
    (2⁻¹ : ℝ) • (I₀ * (induceSlice F (Quaternion.sliceEmbed I₀ (star z)) -
      induceSlice F (Quaternion.sliceEmbed I₀ z))) = (F z).imagPart ∧
    (2⁻¹ : ℝ) • ((-I₀) * (induceSlice F (Quaternion.sliceEmbed I₀ z) -
      induceSlice F (Quaternion.sliceEmbed I₀ (star z)))) = (F z).imagPart := by
  set I₀ : ℍ := ⟨0, 1, 0, 0⟩; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI₀
  have h1 : induceSlice F (Quaternion.sliceEmbed I₀ z) = (F z).realPart + I₀ * (F z).imagPart := by
    simpa only [sliceEvalC_eq_sliceEmbed, biquatEval_def] using induceSlice_sliceEvalC hF hz hI₀
  have h2 : induceSlice F (Quaternion.sliceEmbed I₀ (star z)) =
      (F z).realPart - I₀ * (F z).imagPart := by
    have htmp := induceSlice_sliceEvalC hF (hsym hz) hI₀
    rwa [sliceEvalC_eq_sliceEmbed, hF hz, biquatEval_def, Quaternion.realPart_complexConj,
      Quaternion.imagPart_complexConj, mul_neg, ← sub_eq_add_neg] at htmp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, show (F z).realPart + I₀ * (F z).imagPart + ((F z).realPart - I₀ * (F z).imagPart) =
      (2 : ℝ) • (F z).realPart by rw [two_smul]; abel, smul_smul]; norm_num
  · rw [h1, h2, show (F z).realPart - I₀ * (F z).imagPart - ((F z).realPart + I₀ * (F z).imagPart) =
      -((2 : ℝ) • (I₀ * (F z).imagPart)) by rw [two_smul]; abel, mul_neg, mul_smul_comm,
      ← mul_assoc, hII, neg_one_mul, smul_neg, smul_smul, smul_neg, neg_neg]; norm_num
  · rw [h1, h2, show (F z).realPart + I₀ * (F z).imagPart - ((F z).realPart - I₀ * (F z).imagPart) =
      (2 : ℝ) • (I₀ * (F z).imagPart) by rw [two_smul]; abel, mul_smul_comm, neg_mul,
      ← mul_assoc, hII, neg_one_mul, neg_neg, smul_smul]; norm_num

/-- Canonical stem function associated to $f : \mathbb{H} \to \mathbb{H}$ along
$\mathbf{i} = \langle 0, 1, 0, 0 \rangle$. -/
noncomputable def stemOfSlice (f : ℍ → ℍ) (z : ℂ) : ℍ[ℂ] :=
  let I₀ : ℍ := ⟨0, 1, 0, 0⟩
  Quaternion.toComplex ((2⁻¹ : ℝ) • (f (sliceEvalC z I₀) + f (sliceEvalC (star z) I₀))) +
    Complex.I • Quaternion.toComplex
      ((2⁻¹ : ℝ) • (I₀ * (f (sliceEvalC (star z) I₀) - f (sliceEvalC z I₀))))

/-- Definitional unfolding of `stemOfSlice`. -/
theorem stemOfSlice_def (f : ℍ → ℍ) (z : ℂ) :
    stemOfSlice f z =
      Quaternion.toComplex ((2⁻¹ : ℝ) •
        (f (sliceEvalC z ⟨0, 1, 0, 0⟩) + f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩))) +
      Complex.I • Quaternion.toComplex ((2⁻¹ : ℝ) • ((⟨0, 1, 0, 0⟩ : ℍ) *
        (f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩) - f (sliceEvalC z ⟨0, 1, 0, 0⟩)))) :=
  rfl

/-- `stemOfSlice f` is a stem function on every set $U_0$. -/
theorem isStemFunction_stemOfSlice (U₀ : Set ℂ) (f : ℍ → ℍ) :
    IsStemFunction U₀ (stemOfSlice f) := fun z _ ↦ by
  have h1 : f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩) + f (sliceEvalC (star (star z)) ⟨0, 1, 0, 0⟩) =
      f (sliceEvalC z ⟨0, 1, 0, 0⟩) + f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩) := by
    rw [star_star, add_comm]
  have h2 : (⟨0, 1, 0, 0⟩ : ℍ) *
      (f (sliceEvalC (star (star z)) ⟨0, 1, 0, 0⟩) - f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩)) =
      -((⟨0, 1, 0, 0⟩ : ℍ) *
        (f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩) - f (sliceEvalC z ⟨0, 1, 0, 0⟩))) := by
    rw [star_star, ← neg_sub (f (sliceEvalC (star z) ⟨0, 1, 0, 0⟩)), mul_neg]
  rw [stemOfSlice_def, h1, h2, smul_neg, map_neg, smul_neg, ← sub_eq_add_neg,
    Quaternion.complexConj_eq_toComplex_realPart_sub_I_smul_toComplex_imagPart]
  simp only [stemOfSlice_def, map_add, Quaternion.realPart_toComplex, Quaternion.realPart_I_smul,
    Quaternion.imagPart_toComplex, neg_zero, add_zero, Quaternion.imagPart_I_smul, zero_add]

/-- For left slice-regular $f$ on $\mathrm{axialDomain}(U_0)$, `induceSlice (stemOfSlice f)` agrees
with $f$ on $\mathrm{axialDomain}(U_0)$. -/
theorem eqOn_induceSlice_stemOfSlice {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hconn : IsPreconnected U₀)
    (hreal : (U₀ ∩ Set.range Complex.ofReal).Nonempty) {f : ℍ → ℍ}
    (hf : Quaternion.IsLeftSliceRegularOn f (axialDomain U₀)) :
    Set.EqOn (induceSlice (stemOfSlice f)) f (axialDomain U₀) := by
  have hdom := isSliceDomain_axialDomain hopen hsym hconn hreal
  have hax := isAxiallySymmetric_axialDomain U₀; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
  intro q hq; obtain ⟨I, hI, hIq⟩ := Quaternion.exists_mem_imaginaryUnitSphere_sliceEmbed q
  set z : ℂ := ⟨q.re, ‖q.im‖⟩; have hz : z ∈ U₀ := (mem_axialDomain_iff_re_norm_im hsym).mp hq
  have hzI : z ∈ Quaternion.slicePreimage I (axialDomain U₀) := by
    rwa [slicePreimage_axialDomain hsym hI]
  calc induceSlice (stemOfSlice f) q
      = induceSlice (stemOfSlice f) (sliceEvalC z I) := by rw [sliceEvalC_eq_sliceEmbed, hIq]
    _ = biquatEval (stemOfSlice f z) I :=
        induceSlice_sliceEvalC (isStemFunction_stemOfSlice U₀ f) hz hI
    _ = f (Quaternion.sliceEmbed I z) := by
        rw [stemOfSlice_def, biquatEval_toComplex_add_I_smul, mul_smul_comm,
          sliceEvalC_eq_sliceEmbed, sliceEvalC_eq_sliceEmbed]
        exact (Quaternion.leftSliceRegular_representation_formula hdom hax hf hI hI₀ hzI).symm
    _ = f q := by rw [hIq]

/-- $f : \mathbb{H} \to \mathbb{H}$ is a *slice function* on $\mathrm{axialDomain}(U_0)$ if it is
induced by a stem function $F$ on $U_0$. -/
def IsSliceFunctionOn (U₀ : Set ℂ) (f : ℍ → ℍ) : Prop :=
  ∃ F : ℂ → ℍ[ℂ], IsStemFunction U₀ F ∧ Set.EqOn f (induceSlice F) (axialDomain U₀)

/-- Definitional unfolding of `IsSliceFunctionOn`. -/
theorem isSliceFunctionOn_def (U₀ : Set ℂ) (f : ℍ → ℍ) :
    IsSliceFunctionOn U₀ f =
      ∃ F : ℂ → ℍ[ℂ], IsStemFunction U₀ F ∧ Set.EqOn f (induceSlice F) (axialDomain U₀) :=
  rfl

@[simp, grind =]
theorem isSliceFunctionOn_iff {U₀ : Set ℂ} {f : ℍ → ℍ} :
    IsSliceFunctionOn U₀ f ↔
      ∃ F : ℂ → ℍ[ℂ], IsStemFunction U₀ F ∧ Set.EqOn f (induceSlice F) (axialDomain U₀) :=
  Iff.rfl

/-- Every stem function induces a slice function on `axialDomain U₀`. -/
theorem isSliceFunctionOn_induceSlice {U₀ : Set ℂ} {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsSliceFunctionOn U₀ (induceSlice F) :=
  ⟨F, hF, fun _ _ ↦ rfl⟩

/-- Every left slice-regular function on $\mathrm{axialDomain}(U_0)$ is a slice function. -/
theorem isSliceFunctionOn_of_isLeftSliceRegularOn {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) (hconn : IsPreconnected U₀)
    (hreal : (U₀ ∩ Set.range Complex.ofReal).Nonempty) {f : ℍ → ℍ}
    (hf : Quaternion.IsLeftSliceRegularOn f (axialDomain U₀)) : IsSliceFunctionOn U₀ f :=
  ⟨stemOfSlice f, isStemFunction_stemOfSlice U₀ f,
    (eqOn_induceSlice_stemOfSlice hopen hsym hconn hreal hf).symm⟩

/-- Pointwise left slice derivative $(\mathcal{I}(F))'_I(z) = \pi(F'(z), I)$. -/
theorem hasLeftSliceDerivAt_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ U₀) (hdiff : DifferentiableAt ℂ (fun w ↦ phiLinearEquiv (F w)) z) :
    Quaternion.HasLeftSliceDerivAt (induceSlice F) I z (biquatEval (stemDeriv F z) I) := by
  have hcomp := (biquatEvalPhiSymmCLM I).hasFDerivAt.comp z
    (hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hclm : (biquatEvalPhiSymmCLM I).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w ↦ phiLinearEquiv (F w)) z)).restrictScalars ℝ) =
      Quaternion.sliceRightMulCLM I (biquatEval (stemDeriv F z) I) := by
    ext1 h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, Quaternion.sliceRightMulCLM_apply]
    change biquatEval (phiLinearEquiv.symm (h • deriv (fun w ↦ phiLinearEquiv (F w)) z)) I = _
    rw [map_smul, stemDeriv_def]
    exact biquatEval_smul_complex hI h _
  rw [hclm] at hcomp
  refine Quaternion.hasLeftSliceDerivAt_iff.mpr (hcomp.congr_of_eventuallyEq ?_)
  filter_upwards [hopen.mem_nhds hz] with w hw
  change induceSlice F (sliceEvalC w I) =
    biquatEval (phiLinearEquiv.symm (phiLinearEquiv (F w))) I
  rw [phiLinearEquiv.symm_apply_apply]
  exact induceSlice_sliceEvalC hF hw hI

/-- Formula for `Quaternion.leftSliceDeriv` of `induceSlice F`. -/
theorem leftSliceDeriv_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀) {F : ℂ → ℍ[ℂ]}
    (hF : IsStemFunction U₀ F) {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ U₀) (hdiff : DifferentiableAt ℂ (fun w ↦ phiLinearEquiv (F w)) z) :
    Quaternion.leftSliceDeriv (induceSlice F) I z = biquatEval (stemDeriv F z) I :=
  (hasLeftSliceDerivAt_induceSlice hopen hF hI hz hdiff).leftSliceDeriv_eq

/-- **Complex holomorphicity vs. quaternionic slice regularity**: $\phi \circ F$ is holomorphic on
$U_0$ iff $\mathcal{I}(F)$ is left slice regular on $\mathrm{axialDomain}(U_0)$. -/
theorem isHolomorphicStem_iff_isLeftSliceRegularOn_induceSlice {U₀ : Set ℂ} (hopen : IsOpen U₀)
    (hsym : IsConjSymmetric U₀) {F : ℂ → ℍ[ℂ]} (hF : IsStemFunction U₀ F) :
    IsHolomorphicStem U₀ F ↔
      Quaternion.IsLeftSliceRegularOn (induceSlice F) (axialDomain U₀) := by
  constructor
  · intro hdiff I hI z hz; rw [slicePreimage_axialDomain hsym hI] at hz
    exact ⟨biquatEval (stemDeriv F z) I,
      hasLeftSliceDerivAt_induceSlice hopen hF hI hz (hdiff.differentiableAt (hopen.mem_nhds hz))⟩
  · intro hreg z hz; set I₀ : ℍ := ⟨0, 1, 0, 0⟩; have hI₀ := Quaternion.imI_mem_imaginaryUnitSphere
    have hII := Quaternion.mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI₀
    obtain ⟨b₁, hb₁⟩ := hreg hI₀ (by rwa [slicePreimage_axialDomain hsym hI₀])
    obtain ⟨b₂, hb₂⟩ := hreg hI₀ (by rwa [slicePreimage_axialDomain hsym hI₀, hsym.star_mem_iff])
    set L₁ := Quaternion.sliceRightMulCLM I₀ b₁
    set L₂ := (Quaternion.sliceRightMulCLM I₀ b₂).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    set Lre := (2⁻¹ : ℝ) • (L₁ + L₂)
    set Lim := (2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℍ (-I₀)).comp (L₁ - L₂))
    set iFin4 : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ (Fin 4 → ℂ)).restrictScalars ℝ
    set L : ℂ →L[ℝ] (Fin 4 → ℂ) :=
      toComplexFin4CLM.comp Lre + iFin4.comp (toComplexFin4CLM.comp Lim)
    have hf₁ : HasFDerivAt (fun w ↦ induceSlice F (Quaternion.sliceEmbed I₀ w)) L₁ z :=
      Quaternion.hasLeftSliceDerivAt_iff.mp hb₁
    have hf₂ : HasFDerivAt (fun w ↦ induceSlice F (Quaternion.sliceEmbed I₀ (star w))) L₂ z :=
      HasFDerivAt.comp z (Quaternion.hasLeftSliceDerivAt_iff.mp hb₂) Complex.conjCLE.hasFDerivAt
    have hF_ev : (fun w ↦ phiLinearEquiv (F w)) =ᶠ[𝓝 z] (fun w : ℂ ↦
        toComplexFin4CLM ((2⁻¹ : ℝ) • (induceSlice F (Quaternion.sliceEmbed I₀ w) +
          induceSlice F (Quaternion.sliceEmbed I₀ (star w)))) +
        iFin4 (toComplexFin4CLM ((2⁻¹ : ℝ) • ((-I₀) * (induceSlice F (Quaternion.sliceEmbed I₀ w) -
          induceSlice F (Quaternion.sliceEmbed I₀ (star w))))))) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      obtain ⟨hr, -, hi⟩ := induceSlice_imI_parts hsym hF hw
      change phiLinearEquiv (F w) =
        phiLinearEquiv (Quaternion.toComplex _) +
          Complex.I • phiLinearEquiv (Quaternion.toComplex _)
      rw [hr, hi, ← map_smul, ← map_add]
      exact congrArg phiLinearEquiv
        (Quaternion.eq_toComplex_realPart_add_I_smul_toComplex_imagPart (F w))
    have hL_fd : HasFDerivAt (fun w ↦ phiLinearEquiv (F w)) L z := by
      have hmul := (ContinuousLinearMap.mul ℝ ℍ (-I₀)).hasFDerivAt.comp z (hf₁.sub hf₂)
      have hre_fd := toComplexFin4CLM.hasFDerivAt.comp z ((hf₁.add hf₂).const_smul (2⁻¹ : ℝ))
      have him_fd := iFin4.hasFDerivAt.comp z
        (toComplexFin4CLM.hasFDerivAt.comp z (hmul.const_smul (2⁻¹ : ℝ)))
      exact (hre_fd.add him_fd).congr_of_eventuallyEq hF_ev
    have hLI : L Complex.I = Complex.I • L 1 := by
      have hreI : Lre Complex.I = -Lim 1 := by
        simp only [Lre, Lim, L₁, L₂, smul_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I, map_one,
          Quaternion.sliceRightMulCLM_apply, Quaternion.sliceEmbed_I, Quaternion.sliceEmbed_neg,
          Quaternion.sliceEmbed_one, one_mul, neg_mul, mul_sub]
        rw [← smul_neg]; congr 1; abel
      have himI : Lim Complex.I = Lre 1 := by
        simp only [Lre, Lim, L₁, L₂, smul_apply, add_apply, sub_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_I, map_one,
          Quaternion.sliceRightMulCLM_apply, Quaternion.sliceEmbed_I, Quaternion.sliceEmbed_neg,
          Quaternion.sliceEmbed_one, one_mul, neg_mul]
        congr 1; rw [sub_neg_eq_add, mul_add, ← mul_assoc, ← mul_assoc, hII]
        simp only [neg_one_mul]; abel
      have hiFin4 (v : Fin 4 → ℂ) : iFin4 v = Complex.I • v := rfl
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, hreI, himI, map_neg, hiFin4,
        smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]; rw [add_comm]
    have hLC_eq : (ContinuousLinearMap.toSpanSingleton ℂ (L 1)).restrictScalars ℝ = L := by
      ext1 h; have hh : h = h.re • (1 : ℂ) + h.im • Complex.I := by simp [Complex.real_smul]
      have hs (r : ℝ) (x : Fin 4 → ℂ) : (r : ℂ) • x = r • x :=
        algebraMap_smul (R := ℝ) (A := ℂ) r x
      conv_rhs => rw [hh, map_add, map_smul, map_smul, hLI]
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply]
      conv_lhs => rw [hh]
      rw [add_smul, Complex.real_smul, Complex.real_smul, mul_one, mul_smul, hs, hs]
    exact (hasFDerivAt_of_restrictScalars ℝ hL_fd hLC_eq).differentiableAt.differentiableWithinAt

end StemAndSliceRegular

end Papers.arxiv_2109_06920
