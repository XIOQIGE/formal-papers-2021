module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "A Generalized Cross
   Ratio", arXiv:2106.10570, https://arxiv.org/abs/2106.10570, DOI:
   https://doi.org/10.1090/conm/799/16019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10570.LinearFractional
public import Papers.arxiv_2106_10570.MobiusBackground
public import PaperLib.Geometry.Complex.GeneralizedCircle.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Geometry of the 1D Cross Ratio and the Cowen–MacCluer Ellipsoid Theorem

Formalization of Section 6 of Michael R. Pilla, *A Generalized Cross Ratio* (`arXiv:2106.10570`),
covering both geometric theorems under standard Lean axioms:

1. **Theorem 7**: The 1D cross ratio $(z_1, z_2, z_3, z_4)$ lies on `extRealLine` (is real for
   distinct points) iff $z_1, z_2, z_3, z_4$ lie on an extended generalized circle, together with
   equivalence to `EuclideanGeometry.Cospherical` or `Collinear ℝ` in $\mathbb{C}$.
2. **Theorem 8 (Cowen–MacCluer Theorem 6)**: Any linear fractional map $\phi$ on $\mathbb{C}^N$
   defined on $\overline{\mathbb{B}}$ and injective on $\mathbb{B}$ (or $\overline{\mathbb{B}}$)
   maps $\mathbb{B}$ onto an ellipsoid, with a concrete $N = 2$ witness on `examplePhi`.

## Main declarations

- `Papers.arxiv_2106_10570.extRealLine`, `Papers.arxiv_2106_10570.IsExtGeneralizedCircle`,
  `Papers.arxiv_2106_10570.IsExtGeneralizedCircle.gl_smul`,
  `Papers.arxiv_2106_10570.IsExtGeneralizedCircle.pgl_smul`: extended real line, extended
  generalized circles on `OnePoint ℂ`, and Möbius invariance.
- `Papers.arxiv_2106_10570.exists_isExtGeneralizedCircle_of_three`,
  `Papers.arxiv_2106_10570.crossRatio1D_mem_extRealLine_iff_isExtGeneralizedCircle`,
  `Papers.arxiv_2106_10570.crossRatio1D_mem_real_iff_isExtGeneralizedCircle`,
  `Papers.arxiv_2106_10570.crossRatio_finite_im_eq_zero_iff_isGeneralizedCircle`,
  `Papers.arxiv_2106_10570.exists_isGeneralizedCircle_four_iff_cospherical_or_collinear`:
  Theorem 7 and its cospherical/collinear reformulation.
- `Papers.arxiv_2106_10570.IsEllipsoid`, `Papers.arxiv_2106_10570.definedOn_closedBall_iff`,
  `Papers.arxiv_2106_10570.injOn_ball_imp_det_ne_zero`,
  `Papers.arxiv_2106_10570.evalEuclidean_image_ball_isEllipsoid`,
  `Papers.arxiv_2106_10570.examplePhi_image_ball_isEllipsoid`: Theorem 8 and witness.

## Source correspondence

From `main.tex` (`arXiv:2106.10570`), Section 6:
- Theorem 7 (lines 653–659): `extRealLine`, `IsExtGeneralizedCircle`, `gl_smul`/`pgl_smul`,
  `exists_isExtGeneralizedCircle_of_three`, `crossRatio1D_mem_*`, `crossRatio_finite_*`.
- Ellipsoids & Theorem 8 (lines 661–669): `IsEllipsoid`, `definedOn_closedBall_iff`,
  `injOn_ball_imp_det_ne_zero`, `evalEuclidean_image_ball_isEllipsoid*`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10570

open scoped OnePoint InnerProductSpace MatrixGroups LinearAlgebra.Projectivization Matrix

/-! ### Extended real line, extended generalized circles, and Möbius invariance -/

/-- Extended real line $\mathbb{R} \cup \{\infty\} \subseteq \mathrm{OnePoint}\;\mathbb{C}$. -/
def extRealLine : Set (OnePoint ℂ) :=
  {z : OnePoint ℂ | z = ∞ ∨ ∃ r : ℝ, z = ((r : ℂ) : OnePoint ℂ)}

/-- Explicit defining formula for `extRealLine`. -/
theorem extRealLine_def :
    extRealLine = {z : OnePoint ℂ | z = ∞ ∨ ∃ r : ℝ, z = ((r : ℂ) : OnePoint ℂ)} := by rfl

/-- Membership characterization for `extRealLine`. -/
theorem mem_extRealLine_iff {z : OnePoint ℂ} :
    z ∈ extRealLine ↔ z = ∞ ∨ ∃ r : ℝ, z = ((r : ℂ) : OnePoint ℂ) := by
  rw [extRealLine_def]; rfl

/-- $\infty$ belongs to the extended real line. -/
@[simp]
theorem infty_mem_extRealLine : (∞ : OnePoint ℂ) ∈ extRealLine := by
  rw [mem_extRealLine_iff]; exact Or.inl rfl

/-- A finite complex number lies on `extRealLine` iff its imaginary part vanishes. -/
@[simp, grind =]
theorem coe_mem_extRealLine_iff (w : ℂ) : (w : OnePoint ℂ) ∈ extRealLine ↔ w.im = 0 := by
  rw [mem_extRealLine_iff]
  refine ⟨fun h ↦ ?_, fun hw ↦ Or.inr ⟨w.re, congrArg OnePoint.some
    (Complex.ext rfl (by simp [hw]))⟩⟩
  rcases h with hinf | ⟨r, hr⟩
  · exact absurd hinf (OnePoint.coe_ne_infty w)
  · simp [OnePoint.coe_injective hr]

/-- Every real number embeds into `extRealLine`. -/
theorem ofReal_mem_extRealLine (r : ℝ) : ((r : ℂ) : OnePoint ℂ) ∈ extRealLine := by
  rw [coe_mem_extRealLine_iff]; simp

/-- An extended generalized circle on `OnePoint ℂ`: the closure in `OnePoint ℂ` of
`Complex.genCircle a b c` with $ac < \|b\|^2$, containing $\infty$ iff $a = 0$. -/
def IsExtGeneralizedCircle (S : Set (OnePoint ℂ)) : Prop :=
  ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧
    S = {z : OnePoint ℂ |
      z.rec (C := fun _ ↦ Prop) (a = 0) (fun w ↦ w ∈ Complex.genCircle a b c)}

/-- Explicit defining formula for `IsExtGeneralizedCircle`. -/
theorem isExtGeneralizedCircle_def (S : Set (OnePoint ℂ)) :
    IsExtGeneralizedCircle S =
      ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧
        S = {z : OnePoint ℂ |
          z.rec (C := fun _ ↦ Prop) (a = 0) (fun w ↦ w ∈ Complex.genCircle a b c)} := by
  rfl

/-- Logical characterization of `IsExtGeneralizedCircle`. -/
@[simp, grind =]
theorem isExtGeneralizedCircle_iff {S : Set (OnePoint ℂ)} :
    IsExtGeneralizedCircle S ↔
      ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧
        S = {z : OnePoint ℂ |
          z.rec (C := fun _ ↦ Prop) (a = 0) (fun w ↦ w ∈ Complex.genCircle a b c)} := by
  rw [isExtGeneralizedCircle_def]

/-- The extended real line is an extended generalized circle (`a = 0, b = I, c = 0`). -/
theorem isExtGeneralizedCircle_extRealLine : IsExtGeneralizedCircle extRealLine := by
  refine isExtGeneralizedCircle_iff.mpr ⟨0, Complex.I, 0, by norm_num, ?_⟩
  ext z; induction z with
  | infty => change (∞ : OnePoint ℂ) ∈ extRealLine ↔ (0 : ℝ) = 0; simp
  | coe w =>
    simp only [coe_mem_extRealLine_iff, Set.mem_ofPred_eq]
    change w.im = 0 ↔ w ∈ Complex.genCircle 0 Complex.I 0
    rw [Complex.mem_genCircle_zero_iff]; simp [Complex.mul_re]

private def circleMatrix (a : ℝ) (b : ℂ) (c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), -b; -star b, (c : ℂ)]

private def hermForm (H : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℂ :=
  star v ⬝ᵥ H.mulVec v

private lemma hermForm_smul (H : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) (v : Fin 2 → ℂ) :
    hermForm H (s • v) = (star s * s) * hermForm H v := by
  simp only [hermForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    star_smul]; ring

private lemma hermForm_conjTranspose_mul (M H : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    hermForm (Mᴴ * H * M) v = hermForm H (M.mulVec v) := by
  simp only [hermForm, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Pi.star_apply, star_add, star_mul]; ring

private lemma circleMatrix_conjTranspose (a : ℝ) (b : ℂ) (c : ℝ) :
    (circleMatrix a b c)ᴴ = circleMatrix a b c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [circleMatrix]

private lemma circleMatrix_det (a : ℝ) (b : ℂ) (c : ℝ) :
    (circleMatrix a b c).det = ((a * c - ‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [circleMatrix, Matrix.det_fin_two_of]
  have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      ← Complex.star_def, mul_comm]
  rw [show (a : ℂ) * (c : ℂ) - -b * -star b = (a : ℂ) * (c : ℂ) - b * star b by ring, hb]
  push_cast; ring

private lemma eq_circleMatrix_of_conjTranspose {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : Hᴴ = H) :
    H = circleMatrix (H 0 0).re (-(H 0 1)) (H 1 1).re := by
  have hre (i : Fin 2) : ((H i i).re : ℂ) = H i i := by
    have hz : star (H i i) = H i i := congrFun (congrFun hH i) i
    apply Complex.ext <;> simp
    have him := congrArg Complex.im hz; simp at him; linarith
  have h10 : star (H 0 1) = H 1 0 := congrFun (congrFun hH 1) 0
  ext i j; fin_cases i <;> fin_cases j
  · simp [circleMatrix, hre 0]
  · simp [circleMatrix]
  · simp [circleMatrix, h10]
  · simp [circleMatrix, hre 1]

private def pointRep (z : OnePoint ℂ) : Fin 2 → ℂ :=
  z.rec (C := fun _ ↦ Fin 2 → ℂ) ![1, 0] (fun w ↦ ![w, 1])

private lemma pointRep_ne_zero (z : OnePoint ℂ) : pointRep z ≠ 0 := by
  induction z with
  | infty => exact fun h ↦ by have h0 := congrFun h 0; change (1 : ℂ) = 0 at h0; norm_num at h0
  | coe w => exact fun h ↦ by have h1 := congrFun h 1; change (1 : ℂ) = 0 at h1; norm_num at h1

private lemma mk_pointRep (z : OnePoint ℂ) :
    Projectivization.mk ℂ (pointRep z) (pointRep_ne_zero z) =
      OnePoint.equivProjectivization ℂ z := by
  induction z with
  | infty => rw [OnePoint.equivProjectivization_apply_infinity]; rfl
  | coe w => rw [OnePoint.equivProjectivization_apply_coe]; rfl

private lemma hermForm_circleMatrix_pointRep_eq_zero_iff (a : ℝ) (b : ℂ) (c : ℝ)
    (z : OnePoint ℂ) :
    hermForm (circleMatrix a b c) (pointRep z) = 0 ↔
      z.rec (C := fun _ ↦ Prop) (a = 0) (fun w ↦ w ∈ Complex.genCircle a b c) := by
  induction z with
  | infty =>
    change hermForm (circleMatrix a b c) ![1, 0] = 0 ↔ a = 0
    simp [hermForm, circleMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  | coe w =>
    change hermForm (circleMatrix a b c) ![w, 1] = 0 ↔ w ∈ Complex.genCircle a b c
    have hq : hermForm (circleMatrix a b c) ![w, 1] = (Complex.genCircleQuad a b c w : ℂ) := by
      simp only [hermForm, circleMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Pi.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
        mul_one, Complex.ofReal_genCircleQuad]; ring
    rw [hq, Complex.ofReal_eq_zero, Complex.mem_genCircle_iff]

private lemma smul_pointRep_eq_mulVec (g : GL (Fin 2) ℂ) (w : OnePoint ℂ) :
    ∃ s : ℂ, s ≠ 0 ∧ s • pointRep (g⁻¹ • w) = (g⁻¹ : GL (Fin 2) ℂ).val.mulVec (pointRep w) := by
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero (g⁻¹ : GL (Fin 2) ℂ)
  have hmk : Projectivization.mk ℂ ((g⁻¹ : GL (Fin 2) ℂ).val.mulVec (pointRep w))
      (fun h0 ↦ pointRep_ne_zero w (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)) =
      Projectivization.mk ℂ (pointRep (g⁻¹ • w)) (pointRep_ne_zero (g⁻¹ • w)) := by
    have h1 : Projectivization.mk ℂ ((g⁻¹ : GL (Fin 2) ℂ).val.mulVec (pointRep w))
        (fun h0 ↦ pointRep_ne_zero w (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)) =
        (g⁻¹ : GL (Fin 2) ℂ) • Projectivization.mk ℂ (pointRep w) (pointRep_ne_zero w) := by
      rw [Projectivization.smul_mk]; rfl
    rw [h1, mk_pointRep, ← OnePoint.equivProjectivization_smul, ← mk_pointRep]
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hmk
  exact ⟨s, s.ne_zero, by simpa [Units.smul_def] using hs⟩

/-- Every Möbius transformation in `GL (Fin 2) ℂ` maps extended generalized circles to extended
generalized circles. -/
theorem IsExtGeneralizedCircle.gl_smul {S : Set (OnePoint ℂ)}
    (hS : IsExtGeneralizedCircle S) (g : GL (Fin 2) ℂ) :
    IsExtGeneralizedCircle ((fun z ↦ g • z) '' S) := by
  rcases isExtGeneralizedCircle_iff.mp hS with ⟨a, b, c, hdisc, rfl⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : GL (Fin 2) ℂ).val
  let H' : Matrix (Fin 2) (Fin 2) ℂ := Mᴴ * circleMatrix a b c * M
  have hH'_herm : H'ᴴ = H' := by
    dsimp [H']; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, circleMatrix_conjTranspose, Matrix.mul_assoc]
  let a' : ℝ := (H' 0 0).re; let b' : ℂ := -(H' 0 1); let c' : ℝ := (H' 1 1).re
  have hH'_eq : H' = circleMatrix a' b' c' := eq_circleMatrix_of_conjTranspose hH'_herm
  have hdetM_ne : M.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g⁻¹
  have hdet_eq : H'.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) * (circleMatrix a b c).det := by
    dsimp [H']; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hnorm : star M.det * M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [mul_assoc, mul_comm (circleMatrix a b c).det, ← mul_assoc, hnorm]
  have hdisc' : a' * c' < ‖b'‖ ^ 2 := by
    have hre := congrArg Complex.re hdet_eq
    conv_lhs at hre => rw [hH'_eq, circleMatrix_det, Complex.ofReal_re]
    rw [circleMatrix_det, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    nlinarith [mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hdetM_ne) 2) (sub_neg.mpr hdisc)]
  refine isExtGeneralizedCircle_iff.mpr ⟨a', b', c', hdisc', ?_⟩
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hq_z := (hermForm_circleMatrix_pointRep_eq_zero_iff a b c z).mpr hz
    obtain ⟨s, -, hs⟩ := smul_pointRep_eq_mulVec g (g • z); rw [inv_smul_smul] at hs
    have hq_w : hermForm (circleMatrix a' b' c') (pointRep (g • z)) = 0 := by
      rw [← hH'_eq]; dsimp [H']
      rw [hermForm_conjTranspose_mul, ← hs, hermForm_smul, hq_z, mul_zero]
    exact (hermForm_circleMatrix_pointRep_eq_zero_iff a' b' c' (g • z)).mp hq_w
  · intro hw; refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
    have hq_mw : hermForm (circleMatrix a b c) (M.mulVec (pointRep w)) = 0 := by
      rw [← hermForm_conjTranspose_mul]; change hermForm H' (pointRep w) = 0; rw [hH'_eq]
      exact (hermForm_circleMatrix_pointRep_eq_zero_iff a' b' c' w).mpr hw
    obtain ⟨s, hs0, hs⟩ := smul_pointRep_eq_mulVec g w
    have h0 : (star s * s) * hermForm (circleMatrix a b c) (pointRep (g⁻¹ • w)) = 0 := by
      rw [← hermForm_smul, hs, hq_mw]
    exact (hermForm_circleMatrix_pointRep_eq_zero_iff a b c (g⁻¹ • w)).mp
      ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (star_ne_zero.mpr hs0) hs0))

/-- Every Möbius transformation in `PGL(2, ℂ)` preserves extended generalized circles. -/
theorem IsExtGeneralizedCircle.pgl_smul {S : Set (OnePoint ℂ)}
    (hS : IsExtGeneralizedCircle S) (g : PGL(2, ℂ)) :
    IsExtGeneralizedCircle ((fun z ↦ g • z) '' S) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with
  | mk g₀ => simpa only [OnePoint.pglMk_smul] using hS.gl_smul g₀

private lemma eq_extRealLine_of_mem_zero_one_infty {S : Set (OnePoint ℂ)}
    (hS : IsExtGeneralizedCircle S) (h0 : ((0 : ℂ) : OnePoint ℂ) ∈ S)
    (h1 : ((1 : ℂ) : OnePoint ℂ) ∈ S) (hinf : (∞ : OnePoint ℂ) ∈ S) :
    S = extRealLine := by
  rcases isExtGeneralizedCircle_iff.mp hS with ⟨a, b, c, hdisc, rfl⟩
  have ha : a = 0 := hinf; subst ha
  have hc : c = 0 := by
    have h0' : (0 : ℂ) ∈ Complex.genCircle 0 b c := h0
    rw [Complex.mem_genCircle_zero_iff, mul_zero, Complex.zero_re] at h0'; linarith
  subst hc
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, norm_zero, zero_pow two_ne_zero, zero_mul] at hdisc; exact lt_irrefl 0 hdisc
  have hbre : b.re = 0 := by
    have h1' : (1 : ℂ) ∈ Complex.genCircle 0 b 0 := h1
    rw [Complex.mem_genCircle_zero_iff, mul_one, Complex.star_def, Complex.conj_re] at h1'
    linarith
  have hbim_ne : b.im ≠ 0 := fun hbim ↦ hb_ne (Complex.ext hbre hbim)
  ext z; induction z with
  | infty => change (0 : ℝ) = 0 ↔ (∞ : OnePoint ℂ) ∈ extRealLine; simp
  | coe w =>
    simp only [coe_mem_extRealLine_iff, Set.mem_ofPred_eq]
    change w ∈ Complex.genCircle 0 b 0 ↔ w.im = 0
    rw [Complex.mem_genCircle_zero_iff, zero_div, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, hbre, zero_mul, zero_sub]
    simp [hbim_ne]

/-! ### Theorem 7: Reality of the 1D cross ratio and generalized circles -/

/-- Any three pairwise distinct points of `OnePoint ℂ` lie on an extended generalized circle. -/
theorem exists_isExtGeneralizedCircle_of_three {z₂ z₃ z₄ : OnePoint ℂ} (h₂₃ : z₂ ≠ z₃)
    (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    ∃ S : Set (OnePoint ℂ), IsExtGeneralizedCircle S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₄ ∈ S := by
  obtain ⟨g, hg₃, hg₂, hg₄⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty h₂₃.symm h₃₄ h₂₄
  exact ⟨(fun w ↦ g⁻¹ • w) '' extRealLine, isExtGeneralizedCircle_extRealLine.pgl_smul g⁻¹,
    ⟨_, ofReal_mem_extRealLine 1, by dsimp; rw [← hg₂, inv_smul_smul]⟩,
    ⟨_, ofReal_mem_extRealLine 0, by dsimp; rw [← hg₃, inv_smul_smul]⟩,
    ⟨_, infty_mem_extRealLine, by dsimp; rw [← hg₄, inv_smul_smul]⟩⟩

/-- Extended $\mathbb{CP}^1$ circle characterization: for pairwise distinct $z_2, z_3, z_4$ and
any $z_1 \in \mathrm{OnePoint}\;\mathbb{C}$, $(z_1, z_2, z_3, z_4) \in \mathrm{extRealLine}$ iff
$z_1, z_2, z_3, z_4$ lie on a common extended generalized circle. -/
theorem crossRatio1D_mem_extRealLine_iff_isExtGeneralizedCircle {z₁ z₂ z₃ z₄ : OnePoint ℂ}
    (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    crossRatio1D z₁ z₂ z₃ z₄ ∈ extRealLine ↔
      ∃ S : Set (OnePoint ℂ), IsExtGeneralizedCircle S ∧
        z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₄ ∈ S := by
  obtain ⟨g, hg₃, hg₂, hg₄⟩ := OnePoint.exists_pgl_smul_eq_zero_one_infty h₂₃.symm h₃₄ h₂₄
  have hphi : ∀ z : OnePoint ℂ, crossRatio1D z z₂ z₃ z₄ = g • z := fun z ↦ by
    rw [crossRatio1D_def, OnePoint.crossRatio_eq_smul z hg₃ hg₂ hg₄]
  refine ⟨fun hcr ↦ ⟨(fun w ↦ g⁻¹ • w) '' extRealLine,
      isExtGeneralizedCircle_extRealLine.pgl_smul g⁻¹,
      ⟨_, hcr, by dsimp; rw [hphi z₁, inv_smul_smul]⟩,
      ⟨_, ofReal_mem_extRealLine 1, by dsimp; rw [← hg₂, inv_smul_smul]⟩,
      ⟨_, ofReal_mem_extRealLine 0, by dsimp; rw [← hg₃, inv_smul_smul]⟩,
      ⟨_, infty_mem_extRealLine, by dsimp; rw [← hg₄, inv_smul_smul]⟩⟩, ?_⟩
  rintro ⟨S, hS, hz₁, hz₂, hz₃, hz₄⟩
  have heq : (fun z ↦ g • z) '' S = extRealLine :=
    eq_extRealLine_of_mem_zero_one_infty (hS.pgl_smul g)
      ⟨z₃, hz₃, hg₃⟩ ⟨z₂, hz₂, hg₂⟩ ⟨z₄, hz₄, hg₄⟩
  rw [hphi z₁, ← heq]; exact ⟨z₁, hz₁, rfl⟩

/-- Reality of the 1D cross ratio on $\mathbb{CP}^1$: when $z_1 \neq z_4$ and $z_2, z_3, z_4$ are
pairwise distinct, $(z_1, z_2, z_3, z_4)$ is real iff $z_1, z_2, z_3, z_4$ lie on an extended
generalized circle. -/
theorem crossRatio1D_mem_real_iff_isExtGeneralizedCircle {z₁ z₂ z₃ z₄ : OnePoint ℂ}
    (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    (∃ r : ℝ, crossRatio1D z₁ z₂ z₃ z₄ = ((r : ℂ) : OnePoint ℂ)) ↔
      ∃ S : Set (OnePoint ℂ), IsExtGeneralizedCircle S ∧
        z₁ ∈ S ∧ z₂ ∈ S ∧ z₃ ∈ S ∧ z₄ ∈ S := by
  rw [← crossRatio1D_mem_extRealLine_iff_isExtGeneralizedCircle h₂₃ h₂₄ h₃₄, mem_extRealLine_iff]
  have hne : crossRatio1D z₁ z₂ z₃ z₄ ≠ ∞ := by
    rw [crossRatio1D_def, ne_eq, OnePoint.crossRatio_eq_infty_iff]; push Not
    exact ⟨⟨h₂₃.symm, h₃₄, h₂₄⟩, h₁₄⟩
  exact ⟨fun hr ↦ Or.inr hr, fun h ↦ h.resolve_left hne⟩

/-- Finite complex plane cross-ratio circle characterization: for $z_1 \neq z_4$ and pairwise
distinct $z_2, z_3, z_4 \in \mathbb{C}$, the cross ratio has imaginary part $0$ iff the four
points lie on a `Complex.IsGeneralizedCircle`. -/
theorem crossRatio_finite_im_eq_zero_iff_isGeneralizedCircle {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 ↔
      ∃ G : Set ℂ, Complex.IsGeneralizedCircle G ∧ z₁ ∈ G ∧ z₂ ∈ G ∧ z₃ ∈ G ∧ z₄ ∈ G := by
  have hne {u v : ℂ} (huv : u ≠ v) : (u : OnePoint ℂ) ≠ v :=
    fun h ↦ huv (OnePoint.coe_injective h)
  let w : ℂ := ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))
  have him : w.im = 0 ↔ ∃ r : ℝ, (w : OnePoint ℂ) = ((r : ℂ) : OnePoint ℂ) := by
    rw [← coe_mem_extRealLine_iff w, mem_extRealLine_iff]
    exact ⟨fun h ↦ h.resolve_left (OnePoint.coe_ne_infty w), fun h ↦ Or.inr h⟩
  rw [show (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = w.im from rfl,
    him, ← crossRatio1D_coe h₂₃ h₃₄ h₂₄ h₁₄,
    crossRatio1D_mem_real_iff_isExtGeneralizedCircle (hne h₁₄) (hne h₂₃) (hne h₂₄) (hne h₃₄)]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, h₁, h₂, h₃, h₄⟩
    rcases isExtGeneralizedCircle_iff.mp hS with ⟨a, b, c, hdisc, rfl⟩
    exact ⟨Complex.genCircle a b c, Complex.isGeneralizedCircle_genCircle hdisc, h₁, h₂, h₃, h₄⟩
  · rintro ⟨G, hG, h₁, h₂, h₃, h₄⟩
    rcases Complex.isGeneralizedCircle_iff.mp hG with ⟨a, b, c, hdisc, rfl⟩
    exact ⟨{z : OnePoint ℂ |
        z.rec (C := fun _ ↦ Prop) (a = 0) (fun u ↦ u ∈ Complex.genCircle a b c)},
      isExtGeneralizedCircle_iff.mpr ⟨a, b, c, hdisc, rfl⟩, h₁, h₂, h₃, h₄⟩

/-- Four points in $\mathbb{C}$ lie on a `Complex.IsGeneralizedCircle` iff they are cospherical
or collinear over $\mathbb{R}$. -/
theorem exists_isGeneralizedCircle_four_iff_cospherical_or_collinear (z₁ z₂ z₃ z₄ : ℂ) :
    (∃ G : Set ℂ, Complex.IsGeneralizedCircle G ∧ z₁ ∈ G ∧ z₂ ∈ G ∧ z₃ ∈ G ∧ z₄ ∈ G) ↔
      EuclideanGeometry.Cospherical ({z₁, z₂, z₃, z₄} : Set ℂ) ∨
        Collinear ℝ ({z₁, z₂, z₃, z₄} : Set ℂ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, h₁, h₂, h₃, h₄⟩
    rcases Complex.isGeneralizedCircle_iff.mp hG with ⟨a, b, c, hdisc, rfl⟩
    by_cases ha : a = 0
    · right; subst ha
      have hb : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
      rw [collinear_iff_of_mem (p₀ := z₁) (by simp)]
      refine ⟨Complex.I * b, fun p hp ↦ ?_⟩
      have hpG : p ∈ Complex.genCircle 0 b c := by
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨t, ht⟩ := (Complex.mem_genCircle_zero_iff_exists_add_smul hb c p).mp hpG
      obtain ⟨t₁, ht₁⟩ := (Complex.mem_genCircle_zero_iff_exists_add_smul hb c z₁).mp h₁
      exact ⟨t - t₁, by change p = (t - t₁) • (Complex.I * b) + z₁; rw [ht, ht₁, sub_smul]; abel⟩
    · left; rw [Complex.genCircle_eq_sphere ha hdisc] at h₁ h₂ h₃ h₄
      rw [EuclideanGeometry.cospherical_def]
      refine ⟨Complex.genCircleCenter a b, Complex.genCircleRadius a b c, fun p hp ↦ ?_⟩
      exact Metric.mem_sphere.mp (by rcases hp with rfl | rfl | rfl | rfl <;> assumption)
  · rintro (hcosph | hcoll)
    · rw [EuclideanGeometry.cospherical_def] at hcosph
      rcases hcosph with ⟨center, r, hr⟩
      by_cases hr0 : r = 0
      · have hm : ∀ p ∈ ({z₁, z₂, z₃, z₄} : Set ℂ),
            p ∈ Complex.genCircle 0 1 (2 * center.re) := fun p hp ↦ by
          rw [Complex.mem_genCircle_zero_iff, (dist_eq_zero.mp (hr0 ▸ hr p hp) : p = center)]
          simp
        exact ⟨_, Complex.isGeneralizedCircle_genCircle (by norm_num),
          hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
      · have hr_pos : 0 < r :=
          lt_of_le_of_ne (by rw [← hr z₁ (by simp)]; exact dist_nonneg) (Ne.symm hr0)
        have hdisc : 1 * (‖center‖ ^ 2 - r ^ 2) < ‖center‖ ^ 2 := by
          nlinarith [sq_pos_of_pos hr_pos]
        have hsphere : Complex.genCircle 1 center (‖center‖ ^ 2 - r ^ 2) =
            Metric.sphere center r := by
          rw [Complex.genCircle_eq_sphere one_ne_zero hdisc, Complex.genCircleCenter_def,
            Complex.genCircleRadius_def]
          simp [Real.sqrt_sq hr_pos.le]
        refine ⟨_, Complex.isGeneralizedCircle_genCircle hdisc, ?_, ?_, ?_, ?_⟩ <;>
          · rw [hsphere, Metric.mem_sphere]; exact hr _ (by simp)
    · rw [collinear_iff_of_mem (p₀ := z₁) (by simp)] at hcoll
      rcases hcoll with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · have hm : ∀ p ∈ ({z₁, z₂, z₃, z₄} : Set ℂ),
            p ∈ Complex.genCircle 0 1 (2 * z₁.re) := fun p hp ↦ by
          obtain ⟨t, ht⟩ := hv p hp
          rw [Complex.mem_genCircle_zero_iff, show p = z₁ by simpa [hv0] using ht]; simp
        exact ⟨_, Complex.isGeneralizedCircle_genCircle (by norm_num),
          hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩
      · let b : ℂ := Complex.I * v; let c : ℝ := 2 * (star b * z₁).re
        have hb_norm : 0 < ‖b‖ ^ 2 :=
          pow_pos (norm_pos_iff.mpr (mul_ne_zero Complex.I_ne_zero hv0)) 2
        have hbv : (star b * v).re = 0 := by
          dsimp [b]
          rw [map_mul, Complex.conj_I, show -Complex.I * (starRingEnd ℂ) v * v =
            -Complex.I * ((starRingEnd ℂ) v * v) by ring, ← Complex.normSq_eq_conj_mul_self]
          simp [Complex.mul_re]
        have hline : ∀ p ∈ ({z₁, z₂, z₃, z₄} : Set ℂ),
            p ∈ Complex.genCircle 0 b c := fun p hp ↦ by
          obtain ⟨t, ht⟩ := hv p hp
          change p = t • v + z₁ at ht
          rw [ht, Complex.mem_genCircle_zero_iff, mul_add, Complex.add_re, Complex.real_smul,
            mul_left_comm, Complex.re_ofReal_mul, hbv, mul_zero, zero_add]
          dsimp [c]; ring
        exact ⟨_, Complex.isGeneralizedCircle_genCircle (by simpa using hb_norm),
          hline _ (by simp), hline _ (by simp), hline _ (by simp), hline _ (by simp)⟩

/-- Four complex numbers with $z_1 \neq z_4$ and pairwise distinct $z_2, z_3, z_4$ have real
cross ratio iff they are cospherical or collinear over $\mathbb{R}$. -/
theorem crossRatio_finite_im_eq_zero_iff_cospherical_or_collinear {z₁ z₂ z₃ z₄ : ℂ}
    (h₁₄ : z₁ ≠ z₄) (h₂₃ : z₂ ≠ z₃) (h₂₄ : z₂ ≠ z₄) (h₃₄ : z₃ ≠ z₄) :
    (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))).im = 0 ↔
      EuclideanGeometry.Cospherical ({z₁, z₂, z₃, z₄} : Set ℂ) ∨
        Collinear ℝ ({z₁, z₂, z₃, z₄} : Set ℂ) := by
  rw [crossRatio_finite_im_eq_zero_iff_isGeneralizedCircle h₁₄ h₂₃ h₂₄ h₃₄,
    exists_isGeneralizedCircle_four_iff_cospherical_or_collinear]

/-! ### Ellipsoids and the Cowen–MacCluer image theorem -/

/-- An ellipsoid in $\mathbb{C}^N$ (`EuclideanSpace ℂ (Fin N)`) is a translate of the image of the
open unit ball under an invertible continuous $\mathbb{C}$-linear automorphism. -/
def IsEllipsoid {N : ℕ} (S : Set (EuclideanSpace ℂ (Fin N))) : Prop :=
  ∃ (c : EuclideanSpace ℂ (Fin N))
    (T : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N)),
    S = (fun z ↦ T z + c) '' Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1

/-- Explicit defining formula for `IsEllipsoid`. -/
theorem isEllipsoid_def {N : ℕ} (S : Set (EuclideanSpace ℂ (Fin N))) :
    IsEllipsoid S =
      ∃ (c : EuclideanSpace ℂ (Fin N))
        (T : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N)),
        S = (fun z ↦ T z + c) '' Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1 := by rfl

/-- Logical characterization of `IsEllipsoid`. -/
@[simp, grind =]
theorem isEllipsoid_iff {N : ℕ} {S : Set (EuclideanSpace ℂ (Fin N))} :
    IsEllipsoid S ↔
      ∃ (c : EuclideanSpace ℂ (Fin N))
        (T : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N)),
        S = (fun z ↦ T z + c) '' Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  rw [isEllipsoid_def]

private lemma inner_self_ofReal_norm_sq {N : ℕ} (x : EuclideanSpace ℂ (Fin N)) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma one_sub_inv_one_add_mul {x : ℂ} (hx : x + 1 ≠ 0) :
    1 - (x + 1)⁻¹ * x = (x + 1)⁻¹ := by
  field_simp [hx]; ring

/-- A linear fractional map $\phi(z) = (Az + B) / (\langle z, C \rangle + D)$ is defined on the
closed unit ball $\overline{\mathbb{B}}$ iff $\|C\| < |D|$. -/
theorem definedOn_closedBall_iff {N : ℕ} (φ : LinearFractionalMap N) :
    φ.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1) ↔
      ‖WithLp.toLp 2 φ.C‖ < ‖φ.D‖ := by
  let C₀ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 φ.C
  rw [LinearFractionalMap.definedOn_iff]
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · have hD : φ.D ≠ 0 := by
      simpa [LinearFractionalMap.denom_eq_inner] using h 0 (by simp)
    by_contra hle
    have hle' : ‖φ.D‖ ≤ ‖C₀‖ := not_lt.mp hle
    have hC₀_pos : 0 < ‖C₀‖ := lt_of_lt_of_le (norm_pos_iff.mpr hD) hle'
    have hC₀_sq : ((‖C₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hC₀_pos.ne')
    let α : ℂ := -(φ.D / ((‖C₀‖ ^ 2 : ℝ) : ℂ))
    have hz_mem : α • C₀ ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [α]
      rw [norm_smul, norm_neg, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg ‖C₀‖), div_mul_eq_mul_div, sq,
        mul_div_mul_right _ _ hC₀_pos.ne']
      exact (div_le_one hC₀_pos).mpr hle'
    apply h (α • C₀) hz_mem
    rw [LinearFractionalMap.denom_eq_inner]
    change ⟪C₀, α • C₀⟫_ℂ + φ.D = 0
    rw [inner_smul_right, inner_self_ofReal_norm_sq]
    dsimp [α]; rw [neg_mul, div_mul_cancel₀ _ hC₀_sq, neg_add_cancel]
  · rw [LinearFractionalMap.denom_eq_inner, WithLp.toLp_ofLp]
    intro h0
    have hnorm : ‖⟪C₀, z⟫_ℂ‖ = ‖φ.D‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    have hcs : ‖⟪C₀, z⟫_ℂ‖ ≤ ‖C₀‖ * ‖z‖ := norm_inner_le_norm C₀ z
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hle : ‖C₀‖ * ‖z‖ ≤ ‖C₀‖ := mul_le_of_le_one_right (norm_nonneg C₀) hz
    linarith

private def normalizedC {N : ℕ} (φ : LinearFractionalMap N) : EuclideanSpace ℂ (Fin N) :=
  (star φ.D)⁻¹ • WithLp.toLp 2 φ.C

private def normalizedB {N : ℕ} (φ : LinearFractionalMap N) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (φ.D⁻¹ • φ.B)

private def linearPart {N : ℕ} (φ : LinearFractionalMap N) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun v := WithLp.toLp 2 (φ.D⁻¹ • φ.A.mulVec v.ofLp) -
    ⟪normalizedC φ, v⟫_ℂ • normalizedB φ
  map_add' u v := by ext i; simp [Matrix.mulVec_add, inner_add_right, add_smul]; ring
  map_smul' s v := by ext i; simp [Matrix.mulVec_smul, inner_smul_right]; ring

private lemma evalEuclidean_eq_linearPart_add {N : ℕ} {φ : LinearFractionalMap N}
    (hD : φ.D ≠ 0) {z : EuclideanSpace ℂ (Fin N)} (hz : φ.denom z.ofLp ≠ 0) :
    let η : EuclideanSpace ℂ (Fin N) := (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ • z
    φ.evalEuclidean z = linearPart φ η + normalizedB φ := by
  intro η
  have hden : φ.denom z.ofLp = φ.D * (⟪normalizedC φ, z⟫_ℂ + 1) := by
    rw [LinearFractionalMap.denom_eq_inner, WithLp.toLp_ofLp]; dsimp [normalizedC]
    rw [inner_smul_left, map_inv₀, starRingEnd_self_apply]; field_simp [hD]
  have hd1 : ⟪normalizedC φ, z⟫_ℂ + 1 ≠ 0 := fun h0 ↦ hz (by rw [hden, h0, mul_zero])
  have hc_eta : 1 - ⟪normalizedC φ, η⟫_ℂ = (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ := by
    dsimp [η]; rw [inner_smul_right]; exact one_sub_inv_one_add_mul hd1
  ext i
  simp only [LinearFractionalMap.ofLp_evalEuclidean, LinearFractionalMap.eval_apply, hden,
    linearPart, normalizedB, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
  have hmul : φ.A.mulVec η.ofLp i = (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ * φ.A.mulVec z.ofLp i := by
    rw [show η.ofLp = (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ • z.ofLp from rfl, Matrix.mulVec_smul]; rfl
  rw [hmul,
    show φ.D⁻¹ * ((⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ * φ.A.mulVec z.ofLp i) -
        ⟪normalizedC φ, η⟫_ℂ * (φ.D⁻¹ * φ.B i) + φ.D⁻¹ * φ.B i =
      (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ * (φ.D⁻¹ * φ.A.mulVec z.ofLp i) +
        (1 - ⟪normalizedC φ, η⟫_ℂ) * (φ.D⁻¹ * φ.B i) from by ring, hc_eta]
  field_simp [hD, hd1]

private lemma linearPart_injective_of_injOn_ball {N : ℕ} {φ : LinearFractionalMap N}
    (hdef : φ.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1))
    (hinj : Set.InjOn φ.evalEuclidean (Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1)) :
    Function.Injective (linearPart φ) := by
  have hD : φ.D ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _)
    ((definedOn_closedBall_iff φ).mp hdef))
  have hdef' := LinearFractionalMap.definedOn_iff.mp hdef
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
  let t : ℝ := (2 * ‖v‖)⁻¹
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  let z : EuclideanSpace ℂ (Fin N) := t • v
  have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [z, t]
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, inv_mul_eq_div, div_lt_one (by positivity)]
    linarith
  have hev0 : φ.evalEuclidean 0 = normalizedB φ := by
    simpa using evalEuclidean_eq_linearPart_add hD (hdef' 0 (by simp))
  have hevz : φ.evalEuclidean z = normalizedB φ := by
    have hz :=
      evalEuclidean_eq_linearPart_add hD (hdef' z (Metric.ball_subset_closedBall hz_ball))
    change φ.evalEuclidean z = linearPart φ ((⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ • z) +
      normalizedB φ at hz
    have hzv : (⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ • z =
        ((⟪normalizedC φ, z⟫_ℂ + 1)⁻¹ * (t : ℂ)) • v := by
      dsimp [z]; ext i; simp [Complex.real_smul]; ring
    rw [hz, hzv, map_smul, hv, smul_zero, zero_add]
  rcases smul_eq_zero.mp (hinj hz_ball (by simp) (hevz.trans hev0.symm) : (t : ℝ) • v = 0)
    with ht0 | hv0'
  · exact ht_pos.ne' ht0
  · exact hv0 hv0'

/-- If $\phi$ is defined on $\overline{\mathbb{B}}$ and injective on $\mathbb{B}$, then its
associated matrix $m_\phi$ is invertible ($\det m_\phi \neq 0$). -/
theorem injOn_ball_imp_det_ne_zero {N : ℕ} {φ : LinearFractionalMap N}
    (hdef : φ.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1))
    (hinj : Set.InjOn φ.evalEuclidean (Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1)) :
    φ.assocMatrix.det ≠ 0 := by
  have hD : φ.D ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _)
    ((definedOn_closedBall_iff φ).mp hdef))
  have hT₀_inj := linearPart_injective_of_injOn_ball hdef hinj
  let Bcol : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun r _ ↦ φ.B r
  let Crow : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ c ↦ star (φ.C c)
  let Dmat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ φ.D
  let invD : Invertible Dmat := ⟨Matrix.of fun _ _ ↦ φ.D⁻¹,
    by ext i j; fin_cases i; fin_cases j; simp [Dmat, Matrix.mul_apply, inv_mul_cancel₀ hD],
    by ext i j; fin_cases i; fin_cases j; simp [Dmat, Matrix.mul_apply, mul_inv_cancel₀ hD]⟩
  let Mblk : Matrix (Fin N ⊕ Fin 1) (Fin N ⊕ Fin 1) ℂ := Matrix.fromBlocks φ.A Bcol Crow Dmat
  have hMblk_eq : Mblk.reindex finSumFinEquiv finSumFinEquiv = φ.assocMatrix := by
    ext i j; rw [Matrix.reindex_apply]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [Mblk, Dmat, Crow, Bcol, finSumFinEquiv_symm_last]
  let Smat : Matrix (Fin N) (Fin N) ℂ := φ.A - Bcol * ⅟Dmat * Crow
  have hdet_blk : φ.assocMatrix.det = Dmat.det * Smat.det := by
    rw [← hMblk_eq, Matrix.det_reindex_self]; exact Matrix.det_fromBlocks₂₂ φ.A Bcol Crow Dmat
  let M₀ : Matrix (Fin N) (Fin N) ℂ := φ.D⁻¹ • Smat
  have hSmat_entry (r c : Fin N) : Smat r c = φ.A r c - φ.B r * φ.D⁻¹ * star (φ.C c) := by
    have hinvD : (⅟Dmat) 0 0 = φ.D⁻¹ := rfl
    change φ.A r c - (Bcol * ⅟Dmat * Crow) r c = _
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Bcol, Crow,
      Matrix.of_apply]; rw [hinvD]
  have hM₀_mulVec : Function.Injective M₀.mulVec := by
    intro u₁ u₂ hu
    have hT (v : EuclideanSpace ℂ (Fin N)) :
        linearPart φ v = WithLp.toLp 2 (M₀.mulVec v.ofLp) := by
      have hinner : ⟪normalizedC φ, v⟫_ℂ = φ.D⁻¹ * ∑ c : Fin N, star (φ.C c) * v.ofLp c := by
        dsimp [normalizedC]
        rw [inner_smul_left, map_inv₀, starRingEnd_self_apply, PiLp.inner_apply]
        refine congrArg (φ.D⁻¹ * ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
        rw [RCLike.inner_apply]; exact mul_comm _ _
      ext r
      change φ.D⁻¹ * (∑ c : Fin N, φ.A r c * v.ofLp c) -
          ⟪normalizedC φ, v⟫_ℂ * (φ.D⁻¹ * φ.B r) = ∑ c : Fin N, (φ.D⁻¹ * Smat r c) * v.ofLp c
      rw [hinner]
      simp only [hSmat_entry, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    exact congrArg WithLp.ofLp (hT₀_inj (by
      rw [hT (WithLp.toLp 2 u₁), hT (WithLp.toLp 2 u₂)]; simp [hu]))
  have hSmat_det : Smat.det ≠ 0 := by
    have hM₀_det : M₀.det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det M₀).mp (Matrix.mulVec_injective_iff_isUnit.mp hM₀_mulVec)
        |>.ne_zero
    rw [show M₀ = φ.D⁻¹ • Smat from rfl, Matrix.det_smul] at hM₀_det
    exact fun h0 ↦ hM₀_det (by rw [h0, mul_zero])
  rw [hdet_blk, Matrix.det_fin_one]; exact mul_ne_zero hD hSmat_det

private def skewBallMap {N : ℕ} (C' : EuclideanSpace ℂ (Fin N)) (a : ℝ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun w := a • w - (a / (1 + a)) • (⟪C', w⟫_ℂ • C')
  map_add' u v := by ext i; simp [inner_add_right, Complex.real_smul]; ring
  map_smul' s w := by ext i; simp [inner_smul_right, Complex.real_smul]; ring

private def skewBallInv {N : ℕ} (C' : EuclideanSpace ℂ (Fin N)) (a : ℝ) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun y := a⁻¹ • y + (a ^ 2 * (1 + a))⁻¹ • (⟪C', y⟫_ℂ • C')
  map_add' u v := by ext i; simp [inner_add_right, Complex.real_smul]; ring
  map_smul' s y := by ext i; simp [inner_smul_right, Complex.real_smul]; ring

private lemma inner_add_smul_C {N : ℕ} (C' w : EuclideanSpace ℂ (Fin N)) (s t : ℝ) :
    ⟪C', s • w + t • (⟪C', w⟫_ℂ • C')⟫_ℂ = ((s + t * ‖C'‖ ^ 2 : ℝ) : ℂ) * ⟪C', w⟫_ℂ := by
  rw [inner_add_right, inner_smul_right_eq_smul, inner_smul_right_eq_smul, inner_smul_right,
    Complex.real_smul, Complex.real_smul, inner_self_ofReal_norm_sq]
  push_cast; ring

private lemma skewBallInv_skewBallMap {N : ℕ} {C' : EuclideanSpace ℂ (Fin N)} {a : ℝ}
    (ha : 0 < a) (ha_sq : a ^ 2 = 1 - ‖C'‖ ^ 2) (w : EuclideanSpace ℂ (Fin N)) :
    skewBallInv C' a (skewBallMap C' a w) = w := by
  have h1a : 1 + a ≠ 0 := by linarith
  have hinner : ⟪C', skewBallMap C' a w⟫_ℂ = ((a ^ 2 : ℝ) : ℂ) * ⟪C', w⟫_ℂ := by
    rw [show skewBallMap C' a w = a • w + (-(a / (1 + a))) • (⟪C', w⟫_ℂ • C') by
      dsimp [skewBallMap]; rw [sub_eq_add_neg, neg_smul], inner_add_smul_C,
      show ‖C'‖ ^ 2 = 1 - a ^ 2 by linarith [ha_sq]]
    congr 1; exact_mod_cast (by field_simp [h1a]; ring : a + -(a / (1 + a)) * (1 - a ^ 2) = a ^ 2)
  change (skewBallInv C' a).toFun (skewBallMap C' a w) = w
  dsimp [skewBallInv]; rw [hinner]; ext i
  simp only [skewBallMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne', (by exact_mod_cast h1a : (1 + a : ℂ) ≠ 0)]; ring

private lemma skewBallMap_skewBallInv {N : ℕ} {C' : EuclideanSpace ℂ (Fin N)} {a : ℝ}
    (ha : 0 < a) (ha_sq : a ^ 2 = 1 - ‖C'‖ ^ 2) (y : EuclideanSpace ℂ (Fin N)) :
    skewBallMap C' a (skewBallInv C' a y) = y := by
  have h1a : 1 + a ≠ 0 := by linarith
  have hinner : ⟪C', skewBallInv C' a y⟫_ℂ = (((a ^ 2)⁻¹ : ℝ) : ℂ) * ⟪C', y⟫_ℂ := by
    change ⟪C', a⁻¹ • y + (a ^ 2 * (1 + a))⁻¹ • (⟪C', y⟫_ℂ • C')⟫_ℂ = _
    rw [inner_add_smul_C, show ‖C'‖ ^ 2 = 1 - a ^ 2 by linarith [ha_sq]]
    congr 1; exact_mod_cast (by field_simp [ha.ne', h1a]; ring :
      a⁻¹ + (a ^ 2 * (1 + a))⁻¹ * (1 - a ^ 2) = (a ^ 2)⁻¹)
  change (skewBallMap C' a).toFun (skewBallInv C' a y) = y
  dsimp [skewBallMap]; rw [hinner]; ext i
  simp only [skewBallInv, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne', (by exact_mod_cast h1a : (1 + a : ℂ) ≠ 0)]; ring

private lemma norm_sq_skewBallMap {N : ℕ} {C' w : EuclideanSpace ℂ (Fin N)} (hC' : ‖C'‖ < 1) :
    let a : ℝ := Real.sqrt (1 - ‖C'‖ ^ 2)
    ‖skewBallMap C' a w‖ ^ 2 = a ^ 2 * (‖w‖ ^ 2 - ‖⟪C', w⟫_ℂ‖ ^ 2) := by
  intro a
  have ha_sq : a ^ 2 = 1 - ‖C'‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg C'])
  have h1a : 1 + a ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖C'‖ ^ 2)]
  have hns : (starRingEnd ℂ) ⟪C', w⟫_ℂ * ⟪C', w⟫_ℂ = ((‖⟪C', w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  let u : EuclideanSpace ℂ (Fin N) := a • w
  let v : EuclideanSpace ℂ (Fin N) := (a / (1 + a)) • (⟪C', w⟫_ℂ • C')
  have huu : ⟪u, u⟫_ℂ = ((a ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [u]; rw [inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, starRingEnd_apply,
      star_trivial, Complex.real_smul, Complex.real_smul, inner_self_ofReal_norm_sq]; push_cast
    ring
  have huv : ⟪u, v⟫_ℂ = (((a ^ 2 / (1 + a)) * ‖⟪C', w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [u, v]; rw [inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, inner_smul_right,
      starRingEnd_apply, star_trivial, Complex.real_smul, Complex.real_smul,
      ← inner_conj_symm (𝕜 := ℂ) w C', mul_comm ⟪C', w⟫_ℂ, hns]; push_cast; ring
  have hvv : ⟪v, v⟫_ℂ = (((a ^ 2 / (1 + a) ^ 2) * (1 - a ^ 2) * ‖⟪C', w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [v]; rw [inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, Complex.real_smul, Complex.real_smul,
      inner_self_ofReal_norm_sq, show ‖C'‖ ^ 2 = 1 - a ^ 2 by linarith [ha_sq],
      ← mul_assoc ((starRingEnd ℂ) ⟪C', w⟫_ℂ), hns]
    push_cast; field_simp [(by exact_mod_cast h1a : (1 + a : ℂ) ≠ 0)]
  have hvu : ⟪v, u⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) v u, huv, Complex.conj_ofReal]
  have hre : ‖skewBallMap C' a w‖ ^ 2 = (⟪u - v, u - v⟫_ℂ).re := by
    rw [← Complex.ofReal_re (‖skewBallMap C' a w‖ ^ 2), ← inner_self_ofReal_norm_sq]; rfl
  rw [hre, inner_sub_left, inner_sub_right, inner_sub_right, hvu, huu, huv, hvv]
  simp only [Complex.sub_re, Complex.ofReal_re]; field_simp [h1a]; ring

private lemma norm_sq_skewBallMap_sub_center {N : ℕ} {C' η : EuclideanSpace ℂ (Fin N)}
    (hC' : ‖C'‖ < 1) :
    let a : ℝ := Real.sqrt (1 - ‖C'‖ ^ 2)
    let c₀ : EuclideanSpace ℂ (Fin N) := (-a ^ 2)⁻¹ • C'
    ‖skewBallMap C' a (η - c₀)‖ ^ 2 = 1 - a ^ 2 * (‖1 - ⟪C', η⟫_ℂ‖ ^ 2 - ‖η‖ ^ 2) := by
  intro a c₀
  have ha_sq : a ^ 2 = 1 - ‖C'‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg C'])
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg C'])
  have hc_sub : η - c₀ = η + (a ^ 2)⁻¹ • C' := by dsimp [c₀]; ext i; simp
  have hC_sq : ‖C'‖ ^ 2 = 1 - a ^ 2 := by linarith [ha_sq]
  rw [norm_sq_skewBallMap hC']
  have hnorm_w : ‖η - c₀‖ ^ 2 =
      ‖η‖ ^ 2 + 2 * (a ^ 2)⁻¹ * (⟪C', η⟫_ℂ).re + (a ^ 2)⁻¹ ^ 2 * (1 - a ^ 2) := by
    rw [← Complex.ofReal_re (‖η - c₀‖ ^ 2), ← inner_self_ofReal_norm_sq, hc_sub,
      inner_add_left, inner_add_right, inner_add_right, inner_self_ofReal_norm_sq]
    have hηc : ⟪η, (a ^ 2)⁻¹ • C'⟫_ℂ = (((a ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) ⟪C', η⟫_ℂ := by
      rw [inner_smul_right_eq_smul, Complex.real_smul, ← inner_conj_symm (𝕜 := ℂ) η C']
    have hcη : ⟪(a ^ 2)⁻¹ • C', η⟫_ℂ = (((a ^ 2)⁻¹ : ℝ) : ℂ) * ⟪C', η⟫_ℂ := by
      rw [inner_smul_left_eq_star_smul, starRingEnd_apply, star_trivial, Complex.real_smul]
    have hcc : ⟪(a ^ 2)⁻¹ • C', (a ^ 2)⁻¹ • C'⟫_ℂ = (((a ^ 2)⁻¹ ^ 2 * (1 - a ^ 2) : ℝ) : ℂ) := by
      rw [inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, starRingEnd_apply, star_trivial,
        Complex.real_smul, Complex.real_smul, inner_self_ofReal_norm_sq, hC_sq]; push_cast; ring
    rw [hηc, hcη, hcc]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.conj_re]; ring
  have hinner_w : ⟪C', η - c₀⟫_ℂ = ⟪C', η⟫_ℂ + (((a ^ 2)⁻¹ - 1 : ℝ) : ℂ) := by
    rw [hc_sub, inner_add_right, inner_smul_right_eq_smul, Complex.real_smul,
      inner_self_ofReal_norm_sq, hC_sq]
    push_cast; congr 1; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne']
  have hnorm_inner : ‖⟪C', η - c₀⟫_ℂ‖ ^ 2 =
      ‖1 - ⟪C', η⟫_ℂ‖ ^ 2 + 2 * (a ^ 2)⁻¹ * (⟪C', η⟫_ℂ).re + ((a ^ 2)⁻¹ - 1) ^ 2 - 1 := by
    rw [hinner_w, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]; ring
  rw [hnorm_w, hnorm_inner]; field_simp [pow_ne_zero 2 ha_pos.ne']; ring

private lemma norm_sq_skewBallMap_sub_center_lt_one_iff {N : ℕ}
    {C' η : EuclideanSpace ℂ (Fin N)} (hC' : ‖C'‖ < 1) :
    let a : ℝ := Real.sqrt (1 - ‖C'‖ ^ 2)
    let c₀ : EuclideanSpace ℂ (Fin N) := (-a ^ 2)⁻¹ • C'
    ‖skewBallMap C' a (η - c₀)‖ ^ 2 < 1 ↔ ‖η‖ < ‖1 - ⟪C', η⟫_ℂ‖ := by
  intro a c₀
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg C'])
  rw [norm_sq_skewBallMap_sub_center (η := η) hC']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdiff : 0 < ‖1 - ⟪C', η⟫_ℂ‖ ^ 2 - ‖η‖ ^ 2 := by nlinarith [sq_pos_of_pos ha_pos]
    nlinarith [norm_nonneg η, norm_nonneg (1 - ⟪C', η⟫_ℂ)]
  · have hdiff : 0 < ‖1 - ⟪C', η⟫_ℂ‖ ^ 2 - ‖η‖ ^ 2 := by
      nlinarith [norm_nonneg η, norm_nonneg (1 - ⟪C', η⟫_ℂ)]
    nlinarith [sq_pos_of_pos ha_pos]

/-- Sharp Cowen–MacCluer ellipsoid image theorem: if a linear fractional map $\phi$ on
$\mathbb{C}^N$ is defined on the closed unit ball $\overline{\mathbb{B}}$ and injective on the
open unit ball $\mathbb{B}$, then $\phi(\mathbb{B})$ is an ellipsoid. -/
theorem evalEuclidean_image_ball_isEllipsoid_of_injOn_ball {N : ℕ} {φ : LinearFractionalMap N}
    (hdef : φ.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1))
    (hinj : Set.InjOn φ.evalEuclidean (Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1)) :
    IsEllipsoid (φ.evalEuclidean '' Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1) := by
  have hdef' := LinearFractionalMap.definedOn_iff.mp hdef
  have hC_lt : ‖WithLp.toLp 2 φ.C‖ < ‖φ.D‖ := (definedOn_closedBall_iff φ).mp hdef
  have hD : φ.D ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hC_lt)
  let C' : EuclideanSpace ℂ (Fin N) := normalizedC φ
  have hC' : ‖C'‖ < 1 := by
    dsimp [C', normalizedC]
    rw [norm_smul, norm_inv, Complex.norm_conj, inv_mul_lt_one₀ (norm_pos_iff.mpr hD)]
    exact hC_lt
  let T₀e : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N) :=
    (LinearEquiv.ofInjectiveEndo (linearPart φ)
      (linearPart_injective_of_injOn_ball hdef hinj)).toContinuousLinearEquiv
  let a : ℝ := Real.sqrt (1 - ‖C'‖ ^ 2)
  have ha_sq : a ^ 2 = 1 - ‖C'‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg C'])
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg C'])
  let Se : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N) :=
    LinearEquiv.toContinuousLinearEquiv ⟨skewBallMap C' a, skewBallInv C' a,
      skewBallInv_skewBallMap ha_pos ha_sq, skewBallMap_skewBallInv ha_pos ha_sq⟩
  let c₀ : EuclideanSpace ℂ (Fin N) := (-a ^ 2)⁻¹ • C'
  let T : EuclideanSpace ℂ (Fin N) ≃L[ℂ] EuclideanSpace ℂ (Fin N) := Se.symm.trans T₀e
  let c : EuclideanSpace ℂ (Fin N) := normalizedB φ + linearPart φ c₀
  refine isEllipsoid_iff.mpr ⟨c, T, ?_⟩
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz_ball : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    let d : ℂ := ⟪C', z⟫_ℂ + 1
    have hd_ne : d ≠ 0 := fun h0 ↦ by
      have hcs : ‖⟪C', z⟫_ℂ‖ < 1 :=
        (norm_inner_le_norm C' z).trans_lt (by nlinarith [norm_nonneg C', norm_nonneg z])
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_one] at hcs; exact lt_irrefl 1 hcs
    let η : EuclideanSpace ℂ (Fin N) := d⁻¹ • z
    have h1η : 1 - ⟪C', η⟫_ℂ = d⁻¹ := by
      dsimp [η, d]; rw [inner_smul_right]; exact one_sub_inv_one_add_mul hd_ne
    have hnorm_η : ‖η‖ < ‖1 - ⟪C', η⟫_ℂ‖ := by
      rw [h1η]; dsimp [η]; rw [norm_smul, norm_inv]
      exact mul_lt_of_lt_one_right (inv_pos.mpr (norm_pos_iff.mpr hd_ne)) hz_ball
    have hy_sq := (norm_sq_skewBallMap_sub_center_lt_one_iff (η := η) hC').mpr hnorm_η
    refine ⟨skewBallMap C' a (η - c₀), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (skewBallMap C' a (η - c₀))]
    · have hT_eq : T (skewBallMap C' a (η - c₀)) = linearPart φ (η - c₀) := by
        change T₀e (skewBallInv C' a (skewBallMap C' a (η - c₀))) = linearPart φ (η - c₀)
        rw [skewBallInv_skewBallMap ha_pos ha_sq]; rfl
      have heval :=
        evalEuclidean_eq_linearPart_add hD (hdef' z (Metric.ball_subset_closedBall hz))
      change φ.evalEuclidean z = linearPart φ η + normalizedB φ at heval
      dsimp only; rw [heval, hT_eq, map_sub]; dsimp [c]; abel
  · rintro ⟨y, hy, rfl⟩
    let η : EuclideanSpace ℂ (Fin N) := skewBallInv C' a y + c₀
    have hy_sq : ‖skewBallMap C' a (η - c₀)‖ ^ 2 < 1 := by
      have hy_ball : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [show skewBallMap C' a (η - c₀) = y by
        dsimp [η]; rw [add_sub_cancel_right]; exact skewBallMap_skewBallInv ha_pos ha_sq y]
      nlinarith [norm_nonneg y]
    have hnorm_lt := (norm_sq_skewBallMap_sub_center_lt_one_iff (η := η) hC').mp hy_sq
    have h1η_ne : 1 - ⟪C', η⟫_ℂ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm_lt; linarith [norm_nonneg η]
    let z : EuclideanSpace ℂ (Fin N) := (1 - ⟪C', η⟫_ℂ)⁻¹ • η
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [z]
      rw [norm_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.mpr h1η_ne)]; exact hnorm_lt
    have hz_inv : (⟪C', z⟫_ℂ + 1)⁻¹ • z = η := by
      have hcz : ⟪C', z⟫_ℂ + 1 = (1 - ⟪C', η⟫_ℂ)⁻¹ := by
        dsimp [z]; rw [inner_smul_right]; field_simp [h1η_ne]; ring
      rw [hcz, inv_inv]; dsimp [z]; rw [smul_smul, mul_inv_cancel₀ h1η_ne, one_smul]
    refine ⟨z, hz_ball, ?_⟩
    have heval :=
      evalEuclidean_eq_linearPart_add hD (hdef' z (Metric.ball_subset_closedBall hz_ball))
    change φ.evalEuclidean z = linearPart φ ((⟪C', z⟫_ℂ + 1)⁻¹ • z) + normalizedB φ at heval
    dsimp only; rw [heval, hz_inv, show T y = linearPart φ (skewBallInv C' a y) from rfl]
    dsimp [η, c]; rw [map_add]; abel

/-- Cowen–MacCluer ellipsoid image theorem: if a linear fractional map $\phi$ on $\mathbb{C}^N$
is defined and injective on the closed unit ball $\overline{\mathbb{B}}$, then
$\phi(\mathbb{B})$ is an ellipsoid. -/
theorem evalEuclidean_image_ball_isEllipsoid {N : ℕ} {φ : LinearFractionalMap N}
    (hdef : φ.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1))
    (hinj : Set.InjOn φ.evalEuclidean (Metric.closedBall (0 : EuclideanSpace ℂ (Fin N)) 1)) :
    IsEllipsoid (φ.evalEuclidean '' Metric.ball (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  evalEuclidean_image_ball_isEllipsoid_of_injOn_ball hdef
    (hinj.mono Metric.ball_subset_closedBall)

/-! ### Concrete $N = 2$ non-vacuity witness on `examplePhi` -/

/-- `examplePhi` ($N = 2$) is defined throughout the closed unit ball $\overline{\mathbb{B}}$. -/
theorem examplePhi_definedOn_closedBall :
    examplePhi.DefinedOn (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  rw [definedOn_closedBall_iff]
  have hsq : ‖WithLp.toLp 2 examplePhi.C‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [examplePhi_def, Fin.sum_univ_two]
  have hC : ‖WithLp.toLp 2 examplePhi.C‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 examplePhi.C)]
  rw [hC, show ‖examplePhi.D‖ = 3 by simp [examplePhi_def]]; norm_num

/-- `examplePhi` is injective on the closed unit ball $\overline{\mathbb{B}}$. -/
theorem examplePhi_injOn_closedBall :
    Set.InjOn examplePhi.evalEuclidean (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  examplePhi.injOn_of_det_ne_zero examplePhi_assocMatrix_det_ne_zero
    examplePhi_definedOn_closedBall

/-- Non-vacuity witness: the image of the open unit ball in $\mathbb{C}^2$ under `examplePhi` is
an ellipsoid. -/
theorem examplePhi_image_ball_isEllipsoid :
    IsEllipsoid (examplePhi.evalEuclidean '' Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
  evalEuclidean_image_ball_isEllipsoid examplePhi_definedOn_closedBall examplePhi_injOn_closedBall

end Papers.arxiv_2106_10570
