module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Younus Bhat and Aamir Hamid Dar, "Quaternion Offset Linear Canonical Transform in One
dimensional Setting", arXiv:2110.15280 (v1), https://arxiv.org/abs/2110.15280. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.LinearCanonicalTransform.OffsetConvolution
public import Papers.arxiv_2110_15280.Transform
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convolution and Product Theorems for the One-Dimensional QOLCT

This module formalizes the chirp-weighted convolution and dual convolution operators and proves
the 1D-QOLCT convolution and product theorems from M. Y. Bhat and A. H. Dar, *"Quaternion Offset
Linear Canonical Transform in One dimensional Setting"* (`arXiv:2110.15280v1`, Section 3):

1. **Conjugate-intertwining involutions (`Papers.arxiv_2110_15280.olctConjPullbackLp`,
   `Papers.arxiv_2110_15280.olctConjPullbackSchwartz`,
   `Papers.arxiv_2110_15280.olctConjDualLp`)**:
   Unitarily conjugate complex signals through `olct1DLIE M p q` and `olct1DSchwartzEquiv M p q`
   for any `M : SL(2, ℝ)` and `p, q : ℝ`, avoiding the degeneracy of $\Lambda^{-2}$ when
   $M_{0,0} + M_{1,1} = 0$ (such as the 1D-QFT matrix).
2. **1D-QOLCT chirp-weighted convolution (`Papers.arxiv_2110_15280.qolctConv1D`,
   `Papers.arxiv_2110_15280.qolctConv1DLp`, `Papers.arxiv_2110_15280.qolctConv1DSchwartz`)**:
   Defined on $L^2(\mathbb{R}, \mathbb{H}) \times L^1(\mathbb{R}, \mathbb{H})$ in the $(1, e_1)$
   kernel-slice splitting over $\mathbb{C}_{e_2}$ so as to account for non-commutativity of
   $e_1$ and $e_2$. We prove $L^2(\mathbb{R}, \mathbb{H})$ membership (`memLp_qolctConv1D_two`),
   Young's $L^2 \times L^1 \to L^2$ inequality (`norm_qolctConv1D_le`), the almost-everywhere
   $L^2 \times L^1$ convolution theorem (`coeFn_qolct1DLIE_qolctConv1DLp`), the pointwise
   $L^1 \times L^1$ specialization on $\mathbb{C}_{e_2}$-valued signals
   (`qolct1D_quatSlice2_olctConv1D_of_integrable`), and the pointwise Schwartz-class quaternion
   convolution theorem (`qolct1D_qolctConv1DSchwartz`).
3. **Dual 1D-QOLCT convolution and product theorems (`Papers.arxiv_2110_15280.qolctDualConv1D`,
   `Papers.arxiv_2110_15280.qolct1D_star_mul_chirp_eq_qolctDualConv1D`)**:
   For all $f, g \in L^2(\mathbb{R}, \mathbb{H})$ and every $w \in \mathbb{R}$, we prove the
   exact pointwise product identity for $\overline{f(t)}\,g(t)\,\exp\!\left(\frac{e_2}{2B}
   (A t^2 + 2 p t)\right)$ in terms of `qolctDualConv1D`, together with its
   $(L^1 \cap L^2) \times (L^1 \cap L^2)$ integral form and the unconjugated product formula.

## Main declarations

* `Papers.arxiv_2110_15280.complexConjSchwartz`,
  `Papers.arxiv_2110_15280.olctConjPullbackSchwartz`,
  `Papers.arxiv_2110_15280.complexConjLpLIE`, `Papers.arxiv_2110_15280.olctConjPullbackLp`,
  `Papers.arxiv_2110_15280.olctConjDualLp`: conjugate-intertwining involutions on `𝓢(ℝ, ℂ)`
  and `Lp ℂ 2 volume`.
* `Papers.arxiv_2110_15280.qolctConv1D`, `Papers.arxiv_2110_15280.memLp_qolctConv1D_two`,
  `Papers.arxiv_2110_15280.norm_qolctConv1D_le`, `Papers.arxiv_2110_15280.qolctConv1DLp`:
  quaternion OLCT convolution on $L^2(\mathbb{R}, \mathbb{H}) \times L^1(\mathbb{R}, \mathbb{H})$
  and Young boundedness.
* `Papers.arxiv_2110_15280.coeFn_qolct1DLIE_qolctConv1DLp`,
  `Papers.arxiv_2110_15280.coeFn_qolct1DLIE_qolctConv1DLp_of_integrable`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2_olctConv1D_of_integrable`,
  `Papers.arxiv_2110_15280.qolctConv1DSchwartz`,
  `Papers.arxiv_2110_15280.qolct1D_qolctConv1DSchwartz`: $L^2 \times L^1$ and pointwise 1D-QOLCT
  convolution theorems.
* `Papers.arxiv_2110_15280.qolctDualConv1D`,
  `Papers.arxiv_2110_15280.qolct1D_star_mul_chirp_eq_qolctDualConv1D`,
  `Papers.arxiv_2110_15280.qolct1D_star_mul_chirp_eq_of_integrable`,
  `Papers.arxiv_2110_15280.qolct1D_mul_chirp_eq`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2_mul_chirp`: dual 1D-QOLCT convolution and
  pointwise $L^2 \times L^2$ product theorems.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.15280v1`, Section 3); see
`README.md#formalization-notes` for statement adjustments:

* `\label{def con}`, `\label{lemma con}`, `\label{thm con}`:
  `Papers.arxiv_2110_15280.qolctConv1D`, `Papers.arxiv_2110_15280.qolctConv1DLp`,
  `Papers.arxiv_2110_15280.memLp_qolctConv1D_two`,
  `Papers.arxiv_2110_15280.norm_qolctConv1D_le`,
  `Papers.arxiv_2110_15280.coeFn_qolct1DLIE_qolctConv1DLp`,
  `Papers.arxiv_2110_15280.coeFn_qolct1DLIE_qolctConv1DLp_of_integrable`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2_olctConv1D_of_integrable`,
  `Papers.arxiv_2110_15280.qolct1D_qolctConv1DSchwartz`.
* `\label{def pro}`, `\label{lem pro}`, `\label{thm pro}`:
  `Papers.arxiv_2110_15280.qolctDualConv1D`,
  `Papers.arxiv_2110_15280.qolct1D_star_mul_chirp_eq_qolctDualConv1D`,
  `Papers.arxiv_2110_15280.qolct1D_star_mul_chirp_eq_of_integrable`,
  `Papers.arxiv_2110_15280.qolct1D_mul_chirp_eq`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2_mul_chirp`.
-/

public section

noncomputable section

open Filter Matrix Matrix.SpecialLinearGroup SchwartzMap
open scoped Convolution ENNReal InnerProductSpace MatrixGroups NNReal Quaternion Real Topology

namespace Papers.arxiv_2110_15280

open MeasureTheory

/-! ### Conjugate-Intertwining Involutions on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section ConjugateIntertwining

/-- Pointwise complex conjugation as a continuous $\mathbb{R}$-linear equivalence on `𝓢(ℝ, ℂ)`.
-/
def complexConjSchwartz : 𝓢(ℝ, ℂ) ≃L[ℝ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap)
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap)
    (fun φ ↦ by ext t; simp)
    (fun φ ↦ by ext t; simp)

theorem complexConjSchwartz_def :
    complexConjSchwartz =
      ContinuousLinearEquiv.equivOfInverse
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap)
        (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap)
        (fun φ ↦ by ext t; simp)
        (fun φ ↦ by ext t; simp) := by
  rfl

@[simp, grind =]
theorem complexConjSchwartz_apply (φ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    complexConjSchwartz φ t = star (φ t) := by
  rfl

/-- Pullback of pointwise frequency-domain complex conjugation through `olct1DSchwartzEquiv M p q`
on `𝓢(ℝ, ℂ)`. -/
def olctConjPullbackSchwartz (M : SL(2, ℝ)) (p q : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℝ] 𝓢(ℝ, ℂ) :=
  ((olct1DSchwartzEquiv M p q).restrictScalars ℝ).trans
    (complexConjSchwartz.trans ((olct1DSchwartzEquiv M p q).symm.restrictScalars ℝ))

theorem olctConjPullbackSchwartz_def (M : SL(2, ℝ)) (p q : ℝ) :
    olctConjPullbackSchwartz M p q =
      ((olct1DSchwartzEquiv M p q).restrictScalars ℝ).trans
        (complexConjSchwartz.trans ((olct1DSchwartzEquiv M p q).symm.restrictScalars ℝ)) := by
  rfl

@[simp]
theorem olct1DSchwartz_olctConjPullbackSchwartz (M : SL(2, ℝ)) (p q : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    olct1DSchwartz M p q (olctConjPullbackSchwartz M p q φ) =
      complexConjSchwartz (olct1DSchwartz M p q φ) := by
  rw [olctConjPullbackSchwartz_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.restrictScalars_apply,
    ContinuousLinearEquiv.restrictScalars_apply, ← olct1DSchwartzEquiv_apply,
    ← olct1DSchwartzEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Pointwise complex conjugation as an $\mathbb{R}$-linear isometric equivalence on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def complexConjLpLIE : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := complexConjLp
  map_add' x y := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (x + y), Lp.coeFn_add x y,
      Lp.coeFn_add (complexConjLp x) (complexConjLp y),
      coeFn_complexConjLp x, coeFn_complexConjLp y] with t hxy hadd1 hadd2 hx hy
    rw [hxy, hadd1, Pi.add_apply, star_add, hadd2, Pi.add_apply, hx, hy]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (r • x), Lp.coeFn_smul r x,
      Lp.coeFn_smul r (complexConjLp x), coeFn_complexConjLp x] with t hrx hsm1 hsm2 hx
    rw [hrx, hsm1, Pi.smul_apply, star_smul, star_trivial, RingHom.id_apply,
      hsm2, Pi.smul_apply, hx]
  invFun := complexConjLp
  left_inv x := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (complexConjLp x), coeFn_complexConjLp x] with t h1 h2
    rw [h1, h2, star_star]
  right_inv x := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (complexConjLp x), coeFn_complexConjLp x] with t h1 h2
    rw [h1, h2, star_star]
  norm_map' x := by
    change ‖complexConjLp x‖ = ‖x‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_complexConjLp x] with t ht
    rw [ht, norm_star]

@[simp]
theorem complexConjLpLIE_apply (u : Lp ℂ 2 (volume : Measure ℝ)) :
    complexConjLpLIE u = complexConjLp u := by
  rfl

@[simp]
theorem complexConjLpLIE_symm_eq : complexConjLpLIE.symm = complexConjLpLIE :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

@[simp]
theorem complexConjLp_toLp_schwartz (φ : 𝓢(ℝ, ℂ)) :
    complexConjLp (φ.toLp 2 volume) = (complexConjSchwartz φ).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [coeFn_complexConjLp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
    (complexConjSchwartz φ).coeFn_toLp 2 volume] with t h1 h2 h3
  rw [h1, h2, h3, complexConjSchwartz_apply]

/-- Pullback of frequency-domain complex conjugation through `olct1DLIE M p q` as an
$\mathbb{R}$-linear isometric equivalence on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def olctConjPullbackLp (M : SL(2, ℝ)) (p q : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := (olct1DLIE M p q).symm (complexConjLpLIE (olct1DLIE M p q u))
  map_add' u v := by simp only [map_add]
  map_smul' r u := by
    rw [← algebraMap_smul ℂ r u, map_smul, algebraMap_smul, map_smul, ← algebraMap_smul ℂ r,
      map_smul, algebraMap_smul, RingHom.id_apply]
  invFun u := (olct1DLIE M p q).symm (complexConjLpLIE (olct1DLIE M p q u))
  left_inv u := by
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply]
    nth_rw 1 [← complexConjLpLIE_symm_eq]
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  right_inv u := by
    dsimp only
    rw [LinearIsometryEquiv.apply_symm_apply]
    nth_rw 1 [← complexConjLpLIE_symm_eq]
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  norm_map' u := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]

theorem olctConjPullbackLp_def (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjPullbackLp M p q u = (olct1DLIE M p q).symm (complexConjLp (olct1DLIE M p q u)) := by
  rfl

theorem olctConjPullbackLp_apply (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjPullbackLp M p q u = (olct1DLIE M p q).symm (complexConjLp (olct1DLIE M p q u)) := by
  rfl

@[simp]
theorem olct1DLIE_olctConjPullbackLp (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olct1DLIE M p q (olctConjPullbackLp M p q u) = complexConjLp (olct1DLIE M p q u) := by
  rw [olctConjPullbackLp_apply, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem olctConjPullbackLp_involutive (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjPullbackLp M p q (olctConjPullbackLp M p q u) = u := by
  apply (olct1DLIE M p q).injective
  rw [olct1DLIE_olctConjPullbackLp, olct1DLIE_olctConjPullbackLp, ← complexConjLpLIE_apply,
    ← complexConjLpLIE_apply]
  nth_rw 1 [← complexConjLpLIE_symm_eq]
  exact complexConjLpLIE.symm_apply_apply _

theorem norm_olctConjPullbackLp (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖olctConjPullbackLp M p q u‖ = ‖u‖ :=
  (olctConjPullbackLp M p q).norm_map u

@[simp]
theorem olctConjPullbackLp_toLp (M : SL(2, ℝ)) (p q : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    olctConjPullbackLp M p q (φ.toLp 2 volume) =
      (olctConjPullbackSchwartz M p q φ).toLp 2 volume := by
  rw [olctConjPullbackLp_apply, olct1DLIE_toLp, complexConjLp_toLp_schwartz, olct1DLIE_symm_toLp,
    olctConjPullbackSchwartz_def]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.restrictScalars_apply,
    olct1DSchwartzEquiv_apply]

/-- Pushforward of time-domain complex conjugation through `olct1DLIE M p q` as an
$\mathbb{R}$-linear isometric equivalence on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def olctConjDualLp (M : SL(2, ℝ)) (p q : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun U := olct1DLIE M p q (complexConjLpLIE ((olct1DLIE M p q).symm U))
  map_add' U V := by simp only [map_add]
  map_smul' r U := by
    rw [← algebraMap_smul ℂ r U, map_smul, algebraMap_smul, map_smul, ← algebraMap_smul ℂ r,
      map_smul, algebraMap_smul, RingHom.id_apply]
  invFun U := olct1DLIE M p q (complexConjLpLIE ((olct1DLIE M p q).symm U))
  left_inv U := by
    dsimp only
    rw [LinearIsometryEquiv.symm_apply_apply]
    nth_rw 1 [← complexConjLpLIE_symm_eq]
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  right_inv U := by
    dsimp only
    rw [LinearIsometryEquiv.symm_apply_apply]
    nth_rw 1 [← complexConjLpLIE_symm_eq]
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  norm_map' U := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]

theorem olctConjDualLp_def (M : SL(2, ℝ)) (p q : ℝ) (U : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjDualLp M p q U = olct1DLIE M p q (complexConjLp ((olct1DLIE M p q).symm U)) := by
  rfl

theorem olctConjDualLp_apply (M : SL(2, ℝ)) (p q : ℝ) (U : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjDualLp M p q U = olct1DLIE M p q (complexConjLp ((olct1DLIE M p q).symm U)) := by
  rfl

@[simp]
theorem olctConjDualLp_olct1DLIE (M : SL(2, ℝ)) (p q : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjDualLp M p q (olct1DLIE M p q u) = olct1DLIE M p q (complexConjLp u) := by
  rw [olctConjDualLp_apply, LinearIsometryEquiv.symm_apply_apply]

theorem olctConjDualLp_olct1DLIE_eq_conj_offsetConj {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    olctConjDualLp M p q (olct1DLIE M p q u) =
      complexConjLp (olct1DLIE (offsetConj M) p (-q) u) := by
  rw [olctConjDualLp_olct1DLIE, olct1DLIE_complexConjLp hb p q u]

end ConjugateIntertwining

/-! ### Quaternion OLCT Chirp-Weighted Convolution and Convolution Theorems -/

section QuaternionConvolution

/-- Chirp-weighted convolution for the 1D-QOLCT on $L^2(\mathbb{R}, \mathbb{H}) \times
L^1(\mathbb{R}, \mathbb{H})$, defined in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$ by
`qolctConv1D M p q f g t =`
`kernelSliceCLE (olctConv1D M p (lpKsPart1 f) (ksPart1 g) t -`
`olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) t,`
`olctConv1D M p (lpKsPart2 f) (ksPart1 g) t +`
`olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) t)`. -/
def qolctConv1D (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    (g : ℝ → ℍ) (t : ℝ) : ℍ :=
  kernelSliceCLE
    (olctConv1D M p (lpKsPart1 f) (ksPart1 g) t -
       olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) t,
     olctConv1D M p (lpKsPart2 f) (ksPart1 g) t +
       olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) t)

theorem qolctConv1D_def (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    (g : ℝ → ℍ) (t : ℝ) :
    qolctConv1D M p q f g t =
      kernelSliceCLE
        (olctConv1D M p (lpKsPart1 f) (ksPart1 g) t -
           olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) t,
         olctConv1D M p (lpKsPart2 f) (ksPart1 g) t +
           olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) t) := by
  rfl

@[simp, grind =]
theorem qolctConv1D_apply (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    (g : ℝ → ℍ) (t : ℝ) :
    qolctConv1D M p q f g t =
      kernelSliceCLE
        (olctConv1D M p (lpKsPart1 f) (ksPart1 g) t -
           olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) t,
         olctConv1D M p (lpKsPart2 f) (ksPart1 g) t +
           olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) t) := by
  rfl

@[simp]
theorem ksPart1_qolctConv1D (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    (g : ℝ → ℍ) (t : ℝ) :
    ksPart1 (qolctConv1D M p q f g) t =
      olctConv1D M p (lpKsPart1 f) (ksPart1 g) t -
        olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) t := by
  rw [ksPart1_def, qolctConv1D_def, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_qolctConv1D (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    (g : ℝ → ℍ) (t : ℝ) :
    ksPart2 (qolctConv1D M p q f g) t =
      olctConv1D M p (lpKsPart2 f) (ksPart1 g) t +
        olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) t := by
  rw [ksPart2_def, qolctConv1D_def, kernelSliceCLE.symm_apply_apply]

private lemma olctConv1D_zero_right (M : SL(2, ℝ)) (p : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    olctConv1D M p u 0 t = 0 := by
  rw [olctConv1D_def]
  simp

/-- Reduction of `qolctConv1D` to `olctConv1D` when both signals lie in the kernel slice
$\mathbb{C}_{e_2}$. -/
theorem qolctConv1D_quatSlice2 (M : SL(2, ℝ)) (p q : ℝ) {u v : ℝ → ℂ}
    (hu : MemLp u 2 volume) :
    qolctConv1D M p q
        ((memLp_quat_two_iff_ks.mpr
          ⟨hu.ae_eq (.of_forall fun t ↦ (ksPart1_quatSlice2 u t).symm),
           (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume).ae_eq
             (.of_forall fun t ↦ (ksPart2_quatSlice2 u t).symm)⟩).toLp
          (fun t : ℝ ↦ quatSlice2 (u t)))
        (fun t : ℝ ↦ quatSlice2 (v t)) =ᵐ[volume]
      fun t : ℝ ↦ quatSlice2 (olctConv1D M p u v t) := by
  let huq : MemLp (fun t : ℝ ↦ quatSlice2 (u t)) 2 volume :=
    memLp_quat_two_iff_ks.mpr
      ⟨hu.ae_eq (.of_forall fun t ↦ (ksPart1_quatSlice2 u t).symm),
       (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 volume).ae_eq
         (.of_forall fun t ↦ (ksPart2_quatSlice2 u t).symm)⟩
  have hp1 : lpKsPart1 (huq.toLp (fun t : ℝ ↦ quatSlice2 (u t))) = hu.toLp u := by
    apply Lp.ext
    filter_upwards [coeFn_lpKsPart1 (huq.toLp (fun t : ℝ ↦ quatSlice2 (u t))),
      huq.coeFn_toLp, hu.coeFn_toLp] with t h1 h2 h3
    have hks : quatSlice2 (u t) = kernelSliceCLE (u t, 0) := by simp [kernelSliceCLE_apply]
    rw [h1, ksPart1_def, h2, hks, kernelSliceCLE.symm_apply_apply, h3]
  have hp2 : lpKsPart2 (huq.toLp (fun t : ℝ ↦ quatSlice2 (u t))) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_lpKsPart2 (huq.toLp (fun t : ℝ ↦ quatSlice2 (u t))),
      huq.coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with t h1 h2 h3
    have hks : quatSlice2 (u t) = kernelSliceCLE (u t, 0) := by simp [kernelSliceCLE_apply]
    rw [h1, ksPart2_def, h2, hks, kernelSliceCLE.symm_apply_apply, h3, Pi.zero_apply]
  have hg1 : ksPart1 (fun t : ℝ ↦ quatSlice2 (v t)) = v :=
    funext fun t ↦ ksPart1_quatSlice2 v t
  have hg2 : ksPart2 (fun t : ℝ ↦ quatSlice2 (v t)) = 0 :=
    funext fun t ↦ ksPart2_quatSlice2 v t
  filter_upwards [olctConv1D_congr_ae (M := M) (p := p)
      hu.coeFn_toLp Filter.EventuallyEq.rfl] with t ht
  change qolctConv1D M p q (huq.toLp (fun t : ℝ ↦ quatSlice2 (u t)))
    (fun t : ℝ ↦ quatSlice2 (v t)) t = _
  rw [qolctConv1D_def, hp1, hp2, hg1, hg2, map_zero, olctConv1D_zero_right,
    olctConv1D_zero_right, sub_zero, add_zero, ht]
  simp [kernelSliceCLE_apply]

/-- For `f ∈ L²(ℝ, ℍ)` and `g ∈ L¹(ℝ, ℍ)`, `qolctConv1D M p q f g` lies in `L²(ℝ, ℍ)`. -/
theorem memLp_qolctConv1D_two (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    {g : ℝ → ℍ} (hg : Integrable g volume) :
    MemLp (qolctConv1D M p q f g) 2 volume := by
  obtain ⟨hg1, hg2⟩ := integrable_quat_iff_ks.mp hg
  have hc11 : MemLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have hc22 :
      MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  have hc21 : MemLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have hc12 :
      MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  refine memLp_quat_two_iff_ks.mpr ⟨?_, ?_⟩
  · have heq : ksPart1 (qolctConv1D M p q f g) =
        olctConv1D M p (lpKsPart1 f) (ksPart1 g) -
          olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g) :=
      funext fun t ↦ ksPart1_qolctConv1D M p q f g t
    rw [heq]
    exact hc11.sub hc22
  · have heq : ksPart2 (qolctConv1D M p q f g) =
        olctConv1D M p (lpKsPart2 f) (ksPart1 g) +
          olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g) :=
      funext fun t ↦ ksPart2_qolctConv1D M p q f g t
    rw [heq]
    exact hc21.add hc12

/-- Young $L^2 \times L^1 \to L^2$ norm inequality for `qolctConv1D`: for `f ∈ L²(ℝ, ℍ)` and
`g ∈ L¹(ℝ, ℍ)`,
`‖(memLp_qolctConv1D_two M p q f hg).toLp (qolctConv1D M p q f g)‖ ≤`
`2 * ‖lctNormConst (M 0 1)‖ * (∫ t, ‖g t‖) * ‖f‖`. -/
theorem norm_qolctConv1D_le (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    {g : ℝ → ℍ} (hg : Integrable g volume) :
    ‖(memLp_qolctConv1D_two M p q f hg).toLp (qolctConv1D M p q f g)‖ ≤
      2 * ‖lctNormConst (M 0 1)‖ * (∫ t : ℝ, ‖g t‖) * ‖f‖ := by
  obtain ⟨hg1, hg2⟩ := integrable_quat_iff_ks.mp hg
  let c : ℝ := ‖lctNormConst (M 0 1)‖
  have h11 : MemLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have h22 :
      MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  have h21 : MemLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have h12 :
      MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  let k1 : Lp ℂ 2 (volume : Measure ℝ) :=
    h11.toLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g)) -
      h22.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g))
  let k2 : Lp ℂ 2 (volume : Measure ℝ) :=
    h21.toLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g)) +
      h12.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g))
  have hlp_eq : (memLp_qolctConv1D_two M p q f hg).toLp (qolctConv1D M p q f g) =
      lpOfKsParts k1 k2 := by
    apply Lp.ext
    filter_upwards [(memLp_qolctConv1D_two M p q f hg).coeFn_toLp, coeFn_lpOfKsParts k1 k2,
      Lp.coeFn_sub (h11.toLp _) (h22.toLp _), h11.coeFn_toLp, h22.coeFn_toLp,
      Lp.coeFn_add (h21.toLp _) (h12.toLp _), h21.coeFn_toLp, h12.coeFn_toLp]
      with t h0 hof hs1 ha1 hb1 hs2 ha2 hb2
    rw [h0, hof, qolctConv1D_def]
    congr 1
    exact Prod.ext (by rw [hs1, Pi.sub_apply, ha1, hb1]) (by rw [hs2, Pi.add_apply, ha2, hb2])
  have h_eLp_to_norm :
      ∀ {u : ℝ → ℂ} (hu : MemLp u 2 volume) {v : ℝ → ℂ} (hv : Integrable v volume),
      ‖(memLp_olctConv1D_two M p hu hv).toLp (olctConv1D M p u v)‖ ≤
        c * (∫ t : ℝ, ‖v t‖) * ‖hu.toLp u‖ := fun {u} hu {v} hv ↦ by
    have hy := eLpNorm_olctConv1D_le M p hu.aestronglyMeasurable hv.aestronglyMeasurable
    have h1 :
        (eLpNorm ((memLp_olctConv1D_two M p hu hv).toLp (olctConv1D M p u v)) 2 volume).toReal =
        ‖(memLp_olctConv1D_two M p hu hv).toLp (olctConv1D M p u v)‖ := (Lp.norm_def _).symm
    have h2 : (eLpNorm (olctConv1D M p u v) 2 volume).toReal =
        ‖(memLp_olctConv1D_two M p hu hv).toLp (olctConv1D M p u v)‖ := by
      rw [← h1, eLpNorm_congr_ae (memLp_olctConv1D_two M p hu hv).coeFn_toLp]
    have h3 : (eLpNorm v 1 volume).toReal = ∫ t : ℝ, ‖v t‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hv.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hv,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h4 : (eLpNorm u 2 volume).toReal = ‖hu.toLp u‖ := by
      rw [Lp.norm_def (hu.toLp u), eLpNorm_congr_ae hu.coeFn_toLp]
    have hne : ‖lctNormConst (M 0 1)‖ₑ * eLpNorm v 1 volume * eLpNorm u 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top eNorm_lt_top.ne (memLp_one_iff_integrable.mpr hv).eLpNorm_ne_top)
        hu.eLpNorm_ne_top
    have htr := ENNReal.toReal_mono hne hy
    rw [h2, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, h3, h4] at htr
    exact htr
  have hg1_le : ∫ t : ℝ, ‖ksPart1 g t‖ ≤ ∫ t : ℝ, ‖g t‖ := by
    refine integral_mono hg1.norm hg.norm fun t ↦ ?_
    have hsq : ‖ksPart1 g t‖ ^ 2 ≤ ‖g t‖ ^ 2 := by
      conv_rhs => rw [← kernelSliceCLE_ksParts g t, norm_sq_kernelSlice]
      linarith [sq_nonneg ‖ksPart2 g t‖]
    nlinarith [norm_nonneg (ksPart1 g t), norm_nonneg (g t)]
  have hg2_le : ∫ t : ℝ, ‖ksPart2 g t‖ ≤ ∫ t : ℝ, ‖g t‖ := by
    refine integral_mono hg2.norm hg.norm fun t ↦ ?_
    have hsq : ‖ksPart2 g t‖ ^ 2 ≤ ‖g t‖ ^ 2 := by
      conv_rhs => rw [← kernelSliceCLE_ksParts g t, norm_sq_kernelSlice]
      linarith [sq_nonneg ‖ksPart1 g t‖]
    nlinarith [norm_nonneg (ksPart2 g t), norm_nonneg (g t)]
  have hf_pyth : ‖f‖ ^ 2 = ‖lpKsPart1 f‖ ^ 2 + ‖lpKsPart2 f‖ ^ 2 := by
    conv_lhs => rw [← lpOfKsParts_lpKsPart f, norm_sq_lpOfKsParts]
  let a1 : ℝ := ∫ t : ℝ, ‖ksPart1 g t‖
  let a2 : ℝ := ∫ t : ℝ, ‖ksPart2 g t‖
  let b1 : ℝ := ‖lpKsPart1 f‖
  let b2 : ℝ := ‖lpKsPart2 f‖
  have hb11 : ‖h11.toLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g))‖ ≤ c * a1 * b1 := by
    have h0 := h_eLp_to_norm (Lp.memLp (lpKsPart1 f)) hg1
    rwa [Lp.toLp_coeFn] at h0
  have hb22 :
      ‖h22.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g))‖ ≤
        c * a2 * b2 := by
    have h0 := h_eLp_to_norm (Lp.memLp (olctConjPullbackLp M p q (lpKsPart2 f))) hg2
    rwa [Lp.toLp_coeFn, norm_olctConjPullbackLp] at h0
  have hb21 : ‖h21.toLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g))‖ ≤ c * a1 * b2 := by
    have h0 := h_eLp_to_norm (Lp.memLp (lpKsPart2 f)) hg1
    rwa [Lp.toLp_coeFn] at h0
  have hb12 :
      ‖h12.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g))‖ ≤
        c * a2 * b1 := by
    have h0 := h_eLp_to_norm (Lp.memLp (olctConjPullbackLp M p q (lpKsPart1 f))) hg2
    rwa [Lp.toLp_coeFn, norm_olctConjPullbackLp] at h0
  have hk1_le : ‖k1‖ ≤ c * (a1 * b1 + a2 * b2) := by
    calc ‖k1‖ ≤ ‖h11.toLp _‖ + ‖h22.toLp _‖ := norm_sub_le _ _
      _ ≤ c * a1 * b1 + c * a2 * b2 := add_le_add hb11 hb22
      _ = c * (a1 * b1 + a2 * b2) := by ring
  have hk2_le : ‖k2‖ ≤ c * (a1 * b2 + a2 * b1) := by
    calc ‖k2‖ ≤ ‖h21.toLp _‖ + ‖h12.toLp _‖ := norm_add_le _ _
      _ ≤ c * a1 * b2 + c * a2 * b1 := add_le_add hb21 hb12
      _ = c * (a1 * b2 + a2 * b1) := by ring
  have hk1_sq : ‖k1‖ ^ 2 ≤ (c * (a1 * b1 + a2 * b2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg k1) hk1_le 2
  have hk2_sq : ‖k2‖ ^ 2 ≤ (c * (a1 * b2 + a2 * b1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg k2) hk2_le 2
  have ha_sq : a1 ^ 2 + a2 ^ 2 ≤ 2 * (∫ t : ℝ, ‖g t‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hg1_le 2
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hg2_le 2
    linarith
  have hsq_bound : ‖lpOfKsParts k1 k2‖ ^ 2 ≤ (2 * c * (∫ t : ℝ, ‖g t‖) * ‖f‖) ^ 2 := by
    rw [norm_sq_lpOfKsParts]
    have halg : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2 ≤
        2 * (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
      nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b1 - a2 * b2)]
    have hprod_le : c ^ 2 * ((a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2) ≤
        c ^ 2 * (2 * (2 * (∫ t : ℝ, ‖g t‖) ^ 2) * (b1 ^ 2 + b2 ^ 2)) := by
      have h1 : (a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2 ≤
          2 * (2 * (∫ t : ℝ, ‖g t‖) ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
        nlinarith [sq_nonneg b1, sq_nonneg b2]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    calc ‖k1‖ ^ 2 + ‖k2‖ ^ 2
      _ ≤ (c * (a1 * b1 + a2 * b2)) ^ 2 + (c * (a1 * b2 + a2 * b1)) ^ 2 := add_le_add hk1_sq hk2_sq
      _ = c ^ 2 * ((a1 * b1 + a2 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2) := by ring
      _ ≤ c ^ 2 * (2 * (2 * (∫ t : ℝ, ‖g t‖) ^ 2) * (b1 ^ 2 + b2 ^ 2)) := hprod_le
      _ = (2 * c * (∫ t : ℝ, ‖g t‖) * ‖f‖) ^ 2 := by
          have hpyth : b1 ^ 2 + b2 ^ 2 = ‖f‖ ^ 2 := hf_pyth.symm
          rw [hpyth]; ring
  rw [hlp_eq]
  have hnonneg : 0 ≤ 2 * c * (∫ t : ℝ, ‖g t‖) * ‖f‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (integral_nonneg fun _ ↦ norm_nonneg _)) (norm_nonneg _)
  nlinarith [norm_nonneg (lpOfKsParts k1 k2)]

/-- Bundled `Lp ℍ 2 (volume : Measure ℝ)` element of `qolctConv1D M p q f g` for `f ∈ L²(ℝ, ℍ)`
and `g ∈ L¹(ℝ, ℍ)`. -/
def qolctConv1DLp (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    {g : ℝ → ℍ} (hg : Integrable g volume) : Lp ℍ 2 (volume : Measure ℝ) :=
  (memLp_qolctConv1D_two M p q f hg).toLp (qolctConv1D M p q f g)

theorem qolctConv1DLp_def (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    {g : ℝ → ℍ} (hg : Integrable g volume) :
    qolctConv1DLp M p q f hg = (memLp_qolctConv1D_two M p q f hg).toLp (qolctConv1D M p q f g) := by
  rfl

theorem coeFn_qolctConv1DLp (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ))
    {g : ℝ → ℍ} (hg : Integrable g volume) :
    ⇑(qolctConv1DLp M p q f hg) =ᵐ[volume] qolctConv1D M p q f g :=
  (memLp_qolctConv1D_two M p q f hg).coeFn_toLp

/-- **1D-QOLCT Convolution Theorem on $L^2(\mathbb{R}, \mathbb{H}) \times
L^1(\mathbb{R}, \mathbb{H})$**: for `M : SL(2, ℝ)` with `M 0 1 ≠ 0`, `f ∈ Lp ℍ 2 volume`, and
`g ∈ L¹(ℝ, ℍ)`,
`qolct1DLIE M p q (qolctConv1DLp M p q f hg)` agrees almost everywhere with
`fun w ↦ (qolct1DLIE M p q f) w * qolct1D M p q g w *`
`quatSlice2 (exp(i (2 w (Dp - Bq) - D w²) / (2B)))`. -/
theorem coeFn_qolct1DLIE_qolctConv1DLp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (f : Lp ℍ 2 (volume : Measure ℝ)) {g : ℝ → ℍ} (hg : Integrable g volume) :
    ⇑(qolct1DLIE M p q (qolctConv1DLp M p q f hg)) =ᵐ[volume]
      fun w : ℝ ↦ (qolct1DLIE M p q f) w * qolct1D M p q g w *
        quatSlice2 (Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨hg1, hg2⟩ := integrable_quat_iff_ks.mp hg
  have h11 : MemLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have h22 : MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  have h21 : MemLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg1
  have h12 : MemLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g)) 2 volume :=
    memLp_olctConv1D_two M p (Lp.memLp _) hg2
  have hp1_conv : lpKsPart1 (qolctConv1DLp M p q f hg) =
      h11.toLp (olctConv1D M p (lpKsPart1 f) (ksPart1 g)) -
        h22.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart2 f)) (ksPart2 g)) := by
    apply Lp.ext
    filter_upwards [coeFn_lpKsPart1 (qolctConv1DLp M p q f hg),
      ksPart1_congr_ae (coeFn_qolctConv1DLp M p q f hg),
      Lp.coeFn_sub (h11.toLp _) (h22.toLp _), h11.coeFn_toLp, h22.coeFn_toLp]
      with t h1 h2 hs ha hb'
    rw [h1, h2, ksPart1_qolctConv1D, hs, Pi.sub_apply, ha, hb']
  have hp2_conv : lpKsPart2 (qolctConv1DLp M p q f hg) =
      h21.toLp (olctConv1D M p (lpKsPart2 f) (ksPart1 g)) +
        h12.toLp (olctConv1D M p (olctConjPullbackLp M p q (lpKsPart1 f)) (ksPart2 g)) := by
    apply Lp.ext
    filter_upwards [coeFn_lpKsPart2 (qolctConv1DLp M p q f hg),
      ksPart2_congr_ae (coeFn_qolctConv1DLp M p q f hg),
      Lp.coeFn_add (h21.toLp _) (h12.toLp _), h21.coeFn_toLp, h12.coeFn_toLp]
      with t h1 h2 hs ha hb'
    rw [h1, h2, ksPart2_qolctConv1D, hs, Pi.add_apply, ha, hb']
  have hF_ae : ⇑(qolct1DLIE M p q f) =ᵐ[volume]
      fun w : ℝ ↦ kernelSliceCLE ((olct1DLIE M p q (lpKsPart1 f)) w,
        (olct1DLIE M p q (lpKsPart2 f)) w) := by
    rw [qolct1DLIE_def]; exact coeFn_lpOfKsParts _ _
  have hL_ae : ⇑(qolct1DLIE M p q (qolctConv1DLp M p q f hg)) =ᵐ[volume]
      fun w : ℝ ↦ kernelSliceCLE
        ((olct1DLIE M p q (h11.toLp _) - olct1DLIE M p q (h22.toLp _)) w,
         (olct1DLIE M p q (h21.toLp _) + olct1DLIE M p q (h12.toLp _)) w) := by
    rw [qolct1DLIE_def, hp1_conv, hp2_conv, map_sub, map_add]
    exact coeFn_lpOfKsParts _ _
  have hc11 := coeFn_olct1DLIE_olctConv1D hb p q (lpKsPart1 f) hg1
  have hc22 := coeFn_olct1DLIE_olctConv1D hb p q (olctConjPullbackLp M p q (lpKsPart2 f)) hg2
  have hc21 := coeFn_olct1DLIE_olctConv1D hb p q (lpKsPart2 f) hg1
  have hc12 := coeFn_olct1DLIE_olctConv1D hb p q (olctConjPullbackLp M p q (lpKsPart1 f)) hg2
  have hconj1 : ⇑(olct1DLIE M p q (olctConjPullbackLp M p q (lpKsPart1 f))) =ᵐ[volume]
      fun w : ℝ ↦ star ((olct1DLIE M p q (lpKsPart1 f)) w) := by
    rw [olct1DLIE_olctConjPullbackLp]
    exact coeFn_complexConjLp _
  have hconj2 : ⇑(olct1DLIE M p q (olctConjPullbackLp M p q (lpKsPart2 f))) =ᵐ[volume]
      fun w : ℝ ↦ star ((olct1DLIE M p q (lpKsPart2 f)) w) := by
    rw [olct1DLIE_olctConjPullbackLp]
    exact coeFn_complexConjLp _
  filter_upwards [hL_ae, hF_ae,
    Lp.coeFn_sub (olct1DLIE M p q (h11.toLp _)) (olct1DLIE M p q (h22.toLp _)),
    Lp.coeFn_add (olct1DLIE M p q (h21.toLp _)) (olct1DLIE M p q (h12.toLp _)),
    hc11, hc22, hc21, hc12, hconj1, hconj2]
    with w hL hF hsub hadd e11 e22 e21 e12 cj1 cj2
  rw [hL, hsub, Pi.sub_apply, hadd, Pi.add_apply, e11, e22, e21, e12, cj1, cj2, hF,
    qolct1D_eq_kernelSlice hb p q hg w, kernelSlice_mul, kernelSlice_mul_quatSlice2_right]
  congr 1
  exact Prod.ext (by ring) (by ring)

/-- **1D-QOLCT Convolution Theorem on $(L^1 \cap L^2) \times L^1$**: when `f ∈ L¹(ℝ, ℍ) ∩ L²(ℝ, ℍ)`
and `g ∈ L¹(ℝ, ℍ)`, `qolct1DLIE M p q (qolctConv1DLp M p q (hf₂.toLp f) hg)` agrees almost
everywhere with `fun w ↦ qolct1D M p q f w * qolct1D M p q g w * exp(...)`. -/
theorem coeFn_qolct1DLIE_qolctConv1DLp_of_integrable {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f g : ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g volume) :
    ⇑(qolct1DLIE M p q (qolctConv1DLp M p q (hf₂.toLp f) hg)) =ᵐ[volume]
      fun w : ℝ ↦ qolct1D M p q f w * qolct1D M p q g w *
        quatSlice2 (Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
  filter_upwards [coeFn_qolct1DLIE_qolctConv1DLp hb p q (hf₂.toLp f) hg,
    coeFn_qolct1DLIE_toLp hb p q hf₁ hf₂] with w hw hf_ae
  rw [hw, hf_ae]

/-- **Pointwise $L^1 \times L^1$ 1D-QOLCT Convolution Theorem on $\mathbb{C}_{e_2}$-valued
signals**: for `u, v ∈ L¹(ℝ, ℂ)` and every `w : ℝ`,
`qolct1D M p q (fun t ↦ quatSlice2 (olctConv1D M p u v t)) w =`
`qolct1D M p q (fun t ↦ quatSlice2 (u t)) w * qolct1D M p q (fun t ↦ quatSlice2 (v t)) w *`
`quatSlice2 (exp(i (2 w (Dp - Bq) - D w²) / (2B)))`. -/
theorem qolct1D_quatSlice2_olctConv1D_of_integrable {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {u v : ℝ → ℂ} (hu : Integrable u volume) (hv : Integrable v volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ quatSlice2 (olctConv1D M p u v t)) w =
      qolct1D M p q (fun t : ℝ ↦ quatSlice2 (u t)) w *
        qolct1D M p q (fun t : ℝ ↦ quatSlice2 (v t)) w *
        quatSlice2 (Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
  have hconv_int : Integrable (olctConv1D M p u v) volume := integrable_olctConv1D M p hu hv
  rw [qolct1D_quatSlice2 hb p q hconv_int w, qolct1D_quatSlice2 hb p q hu w,
    qolct1D_quatSlice2 hb p q hv w, ← map_mul, ← map_mul,
    olct1D_olctConv1D_of_integrable hb p q hu hv w]

/-- Pointwise Schwartz-class quaternion OLCT convolution for `φ₁, φ₂ : 𝓢(ℝ, ℂ)` and `g : ℝ → ℍ`.
-/
def qolctConv1DSchwartz (M : SL(2, ℝ)) (p q : ℝ) (φ₁ φ₂ : 𝓢(ℝ, ℂ)) (g : ℝ → ℍ) (t : ℝ) : ℍ :=
  kernelSliceCLE
    (olctConv1D M p φ₁ (ksPart1 g) t -
       olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g) t,
     olctConv1D M p φ₂ (ksPart1 g) t +
       olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g) t)

theorem qolctConv1DSchwartz_def (M : SL(2, ℝ)) (p q : ℝ) (φ₁ φ₂ : 𝓢(ℝ, ℂ))
    (g : ℝ → ℍ) (t : ℝ) :
    qolctConv1DSchwartz M p q φ₁ φ₂ g t =
      kernelSliceCLE
        (olctConv1D M p φ₁ (ksPart1 g) t -
           olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g) t,
         olctConv1D M p φ₂ (ksPart1 g) t +
           olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g) t) := by
  rfl

/-- Integrability of `qolctConv1DSchwartz M p q φ₁ φ₂ g` whenever `g ∈ L¹(ℝ, ℍ)`. -/
theorem integrable_qolctConv1DSchwartz (M : SL(2, ℝ)) (p q : ℝ) (φ₁ φ₂ : 𝓢(ℝ, ℂ))
    {g : ℝ → ℍ} (hg : Integrable g volume) :
    Integrable (qolctConv1DSchwartz M p q φ₁ φ₂ g) volume := by
  obtain ⟨hg1, hg2⟩ := integrable_quat_iff_ks.mp hg
  refine integrable_quat_iff_ks.mpr ⟨?_, ?_⟩
  · have heq : ksPart1 (qolctConv1DSchwartz M p q φ₁ φ₂ g) =
        olctConv1D M p φ₁ (ksPart1 g) -
          olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g) :=
      funext fun t ↦ by
        rw [ksPart1_def, qolctConv1DSchwartz_def, kernelSliceCLE.symm_apply_apply, Pi.sub_apply]
    rw [heq]
    exact (integrable_olctConv1D M p φ₁.integrable hg1).sub
      (integrable_olctConv1D M p (olctConjPullbackSchwartz M p q φ₂).integrable hg2)
  · have heq : ksPart2 (qolctConv1DSchwartz M p q φ₁ φ₂ g) =
        olctConv1D M p φ₂ (ksPart1 g) +
          olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g) :=
      funext fun t ↦ by
        rw [ksPart2_def, qolctConv1DSchwartz_def, kernelSliceCLE.symm_apply_apply, Pi.add_apply]
    rw [heq]
    exact (integrable_olctConv1D M p φ₂.integrable hg1).add
      (integrable_olctConv1D M p (olctConjPullbackSchwartz M p q φ₁).integrable hg2)

/-- **Pointwise Schwartz-class 1D-QOLCT Convolution Theorem**: for `M 0 1 ≠ 0`, `φ₁, φ₂ : 𝓢(ℝ, ℂ)`,
`g ∈ L¹(ℝ, ℍ)`, and **every** `w : ℝ`,
`qolct1D M p q (qolctConv1DSchwartz M p q φ₁ φ₂ g) w =`
`qolct1D M p q (fun t ↦ kernelSliceCLE (φ₁ t, φ₂ t)) w * qolct1D M p q g w *`
`quatSlice2 (exp(i (2 w (Dp - Bq) - D w²) / (2B)))`. -/
theorem qolct1D_qolctConv1DSchwartz {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (φ₁ φ₂ : 𝓢(ℝ, ℂ)) {g : ℝ → ℍ} (hg : Integrable g volume) (w : ℝ) :
    qolct1D M p q (qolctConv1DSchwartz M p q φ₁ φ₂ g) w =
      qolct1D M p q (fun t : ℝ ↦ kernelSliceCLE (φ₁ t, φ₂ t)) w *
        qolct1D M p q g w *
        quatSlice2 (Complex.exp ((((2 * w * (M 1 1 * p - M 0 1 * q) - M 1 1 * w ^ 2) /
          (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨hg1, hg2⟩ := integrable_quat_iff_ks.mp hg
  have hconv_int := integrable_qolctConv1DSchwartz M p q φ₁ φ₂ hg
  have hf_int : Integrable (fun t : ℝ ↦ kernelSliceCLE (φ₁ t, φ₂ t)) volume :=
    integrable_quat_iff_ks.mpr
      ⟨φ₁.integrable.congr (.of_forall fun t ↦ (ksPart1_kernelSlice φ₁ φ₂ t).symm),
       φ₂.integrable.congr (.of_forall fun t ↦ (ksPart2_kernelSlice φ₁ φ₂ t).symm)⟩
  have hks1 : ksPart1 (qolctConv1DSchwartz M p q φ₁ φ₂ g) =
      fun t : ℝ ↦ olctConv1D M p φ₁ (ksPart1 g) t -
        olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g) t :=
    funext fun t ↦ by rw [ksPart1_def, qolctConv1DSchwartz_def, kernelSliceCLE.symm_apply_apply]
  have hks2 : ksPart2 (qolctConv1DSchwartz M p q φ₁ φ₂ g) =
      fun t : ℝ ↦ olctConv1D M p φ₂ (ksPart1 g) t +
        olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g) t :=
    funext fun t ↦ by rw [ksPart2_def, qolctConv1DSchwartz_def, kernelSliceCLE.symm_apply_apply]
  have hsub : olct1D M p q (fun t : ℝ ↦ olctConv1D M p φ₁ (ksPart1 g) t -
        olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g) t) w =
      olct1D M p q (olctConv1D M p φ₁ (ksPart1 g)) w -
        olct1D M p q (olctConv1D M p (olctConjPullbackSchwartz M p q φ₂) (ksPart2 g)) w := by
    rw [olct1D_def, olct1D_def, olct1D_def,
      ← integral_sub
        (integrable_olctKernel1D_mul hb p q (integrable_olctConv1D M p φ₁.integrable hg1) w)
        (integrable_olctKernel1D_mul hb p q
          (integrable_olctConv1D M p (olctConjPullbackSchwartz M p q φ₂).integrable hg2) w)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  have hadd : olct1D M p q (fun t : ℝ ↦ olctConv1D M p φ₂ (ksPart1 g) t +
        olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g) t) w =
      olct1D M p q (olctConv1D M p φ₂ (ksPart1 g)) w +
        olct1D M p q (olctConv1D M p (olctConjPullbackSchwartz M p q φ₁) (ksPart2 g)) w := by
    rw [olct1D_def, olct1D_def, olct1D_def,
      ← integral_add
        (integrable_olctKernel1D_mul hb p q (integrable_olctConv1D M p φ₂.integrable hg1) w)
        (integrable_olctKernel1D_mul hb p q
          (integrable_olctConv1D M p (olctConjPullbackSchwartz M p q φ₁).integrable hg2) w)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  have hcj1 : olct1D M p q (olctConjPullbackSchwartz M p q φ₁) w =
      star (olct1D M p q φ₁ w) := by
    rw [olct1D_schwartz hb p q, olct1DSchwartz_olctConjPullbackSchwartz,
      complexConjSchwartz_apply, olct1D_schwartz hb p q]
  have hcj2 : olct1D M p q (olctConjPullbackSchwartz M p q φ₂) w =
      star (olct1D M p q φ₂ w) := by
    rw [olct1D_schwartz hb p q, olct1DSchwartz_olctConjPullbackSchwartz,
      complexConjSchwartz_apply, olct1D_schwartz hb p q]
  have hf_ks1 : ksPart1 (fun t : ℝ ↦ kernelSliceCLE (φ₁ t, φ₂ t)) = φ₁ :=
    funext fun t ↦ ksPart1_kernelSlice φ₁ φ₂ t
  have hf_ks2 : ksPart2 (fun t : ℝ ↦ kernelSliceCLE (φ₁ t, φ₂ t)) = φ₂ :=
    funext fun t ↦ ksPart2_kernelSlice φ₁ φ₂ t
  rw [qolct1D_eq_kernelSlice hb p q hconv_int w, hks1, hks2, hsub, hadd,
    olct1D_olctConv1D_of_integrable hb p q φ₁.integrable hg1 w,
    olct1D_olctConv1D_of_integrable hb p q
      (olctConjPullbackSchwartz M p q φ₂).integrable hg2 w,
    olct1D_olctConv1D_of_integrable hb p q φ₂.integrable hg1 w,
    olct1D_olctConv1D_of_integrable hb p q
      (olctConjPullbackSchwartz M p q φ₁).integrable hg2 w,
    hcj1, hcj2,
    qolct1D_eq_kernelSlice hb p q hf_int w, hf_ks1, hf_ks2,
    qolct1D_eq_kernelSlice hb p q hg w, kernelSlice_mul, kernelSlice_mul_quatSlice2_right]
  congr 1
  exact Prod.ext (by ring) (by ring)

end QuaternionConvolution

/-! ### Dual 1D-QOLCT Convolution and Product Theorems -/

section QuaternionProduct

/-- Dual chirp-weighted convolution associated with the 1D-QOLCT for `F, G ∈ L²(ℝ, ℍ)`,
matching the $(1, e_1)$ splitting of $\overline{f} g$:
`qolctDualConv1D M p q F G w =`
`kernelSliceCLE`
`  (olctDualConv1D M p (olctConjDualLp M p q (lpKsPart1 F)) (lpKsPart1 G) w +`
`     olctDualConv1D M p (olctConjDualLp M p q (lpKsPart2 F)) (lpKsPart2 G) w,`
`   olctDualConv1D M p (lpKsPart1 F) (lpKsPart2 G) w -`
`     olctDualConv1D M p (lpKsPart2 F) (lpKsPart1 G) w)`. -/
def qolctDualConv1D (M : SL(2, ℝ)) (p q : ℝ)
    (F G : Lp ℍ 2 (volume : Measure ℝ)) (w : ℝ) : ℍ :=
  kernelSliceCLE
    (olctDualConv1D M p (olctConjDualLp M p q (lpKsPart1 F)) (lpKsPart1 G) w +
       olctDualConv1D M p (olctConjDualLp M p q (lpKsPart2 F)) (lpKsPart2 G) w,
     olctDualConv1D M p (lpKsPart1 F) (lpKsPart2 G) w -
       olctDualConv1D M p (lpKsPart2 F) (lpKsPart1 G) w)

theorem qolctDualConv1D_def (M : SL(2, ℝ)) (p q : ℝ)
    (F G : Lp ℍ 2 (volume : Measure ℝ)) (w : ℝ) :
    qolctDualConv1D M p q F G w =
      kernelSliceCLE
        (olctDualConv1D M p (olctConjDualLp M p q (lpKsPart1 F)) (lpKsPart1 G) w +
           olctDualConv1D M p (olctConjDualLp M p q (lpKsPart2 F)) (lpKsPart2 G) w,
         olctDualConv1D M p (lpKsPart1 F) (lpKsPart2 G) w -
           olctDualConv1D M p (lpKsPart2 F) (lpKsPart1 G) w) := by
  rfl

@[simp, grind =]
theorem qolctDualConv1D_apply (M : SL(2, ℝ)) (p q : ℝ)
    (F G : Lp ℍ 2 (volume : Measure ℝ)) (w : ℝ) :
    qolctDualConv1D M p q F G w =
      kernelSliceCLE
        (olctDualConv1D M p (olctConjDualLp M p q (lpKsPart1 F)) (lpKsPart1 G) w +
           olctDualConv1D M p (olctConjDualLp M p q (lpKsPart2 F)) (lpKsPart2 G) w,
         olctDualConv1D M p (lpKsPart1 F) (lpKsPart2 G) w -
           olctDualConv1D M p (lpKsPart2 F) (lpKsPart1 G) w) := by
  rfl

@[simp]
theorem ksPart1_qolctDualConv1D (M : SL(2, ℝ)) (p q : ℝ)
    (F G : Lp ℍ 2 (volume : Measure ℝ)) (w : ℝ) :
    ksPart1 (qolctDualConv1D M p q F G) w =
      olctDualConv1D M p (olctConjDualLp M p q (lpKsPart1 F)) (lpKsPart1 G) w +
        olctDualConv1D M p (olctConjDualLp M p q (lpKsPart2 F)) (lpKsPart2 G) w := by
  rw [ksPart1_def, qolctDualConv1D_def, kernelSliceCLE.symm_apply_apply]

@[simp]
theorem ksPart2_qolctDualConv1D (M : SL(2, ℝ)) (p q : ℝ)
    (F G : Lp ℍ 2 (volume : Measure ℝ)) (w : ℝ) :
    ksPart2 (qolctDualConv1D M p q F G) w =
      olctDualConv1D M p (lpKsPart1 F) (lpKsPart2 G) w -
        olctDualConv1D M p (lpKsPart2 F) (lpKsPart1 G) w := by
  rw [ksPart2_def, qolctDualConv1D_def, kernelSliceCLE.symm_apply_apply]

private lemma integrable_star_mul_chirp {M : SL(2, ℝ)} (p : ℝ) {f g : ℝ → ℍ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t : ℝ ↦ star (f t) * g t *
      quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
        Complex.I))) volume := by
  have hprod : Integrable (fun t : ℝ ↦ star (f t) * g t) volume := by
    have hf_star : MemLp (fun t : ℝ ↦ star (f t)) 2 volume :=
      hf.norm.mono' hf.aestronglyMeasurable.star
        (.of_forall fun t ↦ by rw [Quaternion.norm_star])
    have hg_star : MemLp (fun t : ℝ ↦ star (g t)) 2 volume :=
      hg.norm.mono' hg.aestronglyMeasurable.star
        (.of_forall fun t ↦ by rw [Quaternion.norm_star])
    simpa only [star_star] using integrable_mul_star_of_memLp_two hf_star hg_star
  have hcont : Continuous (fun t : ℝ ↦
      quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
        Complex.I))) :=
    continuous_quatSlice2.comp (by fun_prop)
  refine hprod.norm.mono' (hprod.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_quatSlice2, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Pointwise $L^2 \times L^2$ 1D-QOLCT Product Theorem**: for `M : SL(2, ℝ)` with `M 0 1 ≠ 0`,
`f, g ∈ L²(ℝ, ℍ)`, and **every** `w : ℝ`,
`qolct1D M p q (fun t ↦ star (f t) * g t * quatSlice2 (exp(i (A t² + 2 p t) / (2B)))) w =`
`qolctDualConv1D M p q (qolct1DLIE M p q (hf.toLp f)) (qolct1DLIE M p q (hg.toLp g)) w`. -/
theorem qolct1D_star_mul_chirp_eq_qolctDualConv1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f g : ℝ → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ star (f t) * g t *
        quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
          Complex.I))) w =
      qolctDualConv1D M p q (qolct1DLIE M p q (hf.toLp f)) (qolct1DLIE M p q (hg.toLp g)) w := by
  let χ : ℝ → ℂ := fun t : ℝ ↦
    Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℍ := fun t : ℝ ↦ star (f t) * g t * quatSlice2 (χ t)
  have hh_int : Integrable h volume := integrable_star_mul_chirp p hf hg
  obtain ⟨hf1, hf2⟩ := memLp_quat_two_iff_ks.mp hf
  obtain ⟨hg1, hg2⟩ := memLp_quat_two_iff_ks.mp hg
  have hf1_star : MemLp (fun t : ℝ ↦ star (ksPart1 f t)) 2 volume :=
    hf1.norm.mono' hf1.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [norm_star])
  have hf2_star : MemLp (fun t : ℝ ↦ star (ksPart2 f t)) 2 volume :=
    hf2.norm.mono' hf2.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [norm_star])
  have hks1 : ksPart1 h = fun t : ℝ ↦
      star (ksPart1 f t) * ksPart1 g t * χ t + star (ksPart2 f t) * ksPart2 g t * χ t := by
    funext t
    dsimp only [h]
    rw [ksPart1_mul_quatSlice2_right, ksPart1_def]
    conv_lhs =>
      rw [← kernelSliceCLE_ksParts f t, ← kernelSliceCLE_ksParts g t, star_kernelSlice,
        kernelSlice_mul, kernelSliceCLE.symm_apply_apply]
    simp only [star_neg]
    ring
  have hks2 : ksPart2 h = fun t : ℝ ↦
      ksPart1 f t * ksPart2 g t * χ t - ksPart2 f t * ksPart1 g t * χ t := by
    funext t
    dsimp only [h]
    rw [ksPart2_mul_quatSlice2_right, ksPart2_def]
    conv_lhs =>
      rw [← kernelSliceCLE_ksParts f t, ← kernelSliceCLE_ksParts g t, star_kernelSlice,
        kernelSlice_mul, kernelSliceCLE.symm_apply_apply]
    simp only [star_star]
    ring
  have h11_int : Integrable (fun t : ℝ ↦ star (ksPart1 f t) * ksPart1 g t * χ t) volume := by
    refine (hf1_star.integrable_mul hg1).norm.mono'
      (((hf1_star.aestronglyMeasurable.mul hg1.aestronglyMeasurable)).mul
        (Continuous.aestronglyMeasurable (by dsimp only [χ]; fun_prop)))
      (.of_forall fun t ↦ ?_)
    dsimp only [χ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
  have h22_int : Integrable (fun t : ℝ ↦ star (ksPart2 f t) * ksPart2 g t * χ t) volume := by
    refine (hf2_star.integrable_mul hg2).norm.mono'
      (((hf2_star.aestronglyMeasurable.mul hg2.aestronglyMeasurable)).mul
        (Continuous.aestronglyMeasurable (by dsimp only [χ]; fun_prop)))
      (.of_forall fun t ↦ ?_)
    dsimp only [χ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
  have h12_int : Integrable (fun t : ℝ ↦ ksPart1 f t * ksPart2 g t * χ t) volume := by
    refine (hf1.integrable_mul hg2).norm.mono'
      (((hf1.aestronglyMeasurable.mul hg2.aestronglyMeasurable)).mul
        (Continuous.aestronglyMeasurable (by dsimp only [χ]; fun_prop)))
      (.of_forall fun t ↦ ?_)
    dsimp only [χ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
  have h21_int : Integrable (fun t : ℝ ↦ ksPart2 f t * ksPart1 g t * χ t) volume := by
    refine (hf2.integrable_mul hg1).norm.mono'
      (((hf2.aestronglyMeasurable.mul hg1.aestronglyMeasurable)).mul
        (Continuous.aestronglyMeasurable (by dsimp only [χ]; fun_prop)))
      (.of_forall fun t ↦ ?_)
    dsimp only [χ]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
  have hp1_F :
      lpKsPart1 (qolct1DLIE M p q (hf.toLp f)) = olct1DLIE M p q (hf1.toLp (ksPart1 f)) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hf]
  have hp2_F :
      lpKsPart2 (qolct1DLIE M p q (hf.toLp f)) = olct1DLIE M p q (hf2.toLp (ksPart2 f)) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hf]
  have hp1_G :
      lpKsPart1 (qolct1DLIE M p q (hg.toLp g)) = olct1DLIE M p q (hg1.toLp (ksPart1 g)) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hg]
  have hp2_G :
      lpKsPart2 (qolct1DLIE M p q (hg.toLp g)) = olct1DLIE M p q (hg2.toLp (ksPart2 g)) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hg]
  have hcj_lp1 :
      complexConjLp (hf1.toLp (ksPart1 f)) = hf1_star.toLp (fun t ↦ star (ksPart1 f t)) := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (hf1.toLp (ksPart1 f)), hf1.coeFn_toLp,
      hf1_star.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  have hcj_lp2 :
      complexConjLp (hf2.toLp (ksPart2 f)) = hf2_star.toLp (fun t ↦ star (ksPart2 f t)) := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (hf2.toLp (ksPart2 f)), hf2.coeFn_toLp,
      hf2_star.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  have holct_add : olct1D M p q (fun t : ℝ ↦
        star (ksPart1 f t) * ksPart1 g t * χ t + star (ksPart2 f t) * ksPart2 g t * χ t) w =
      olct1D M p q (fun t : ℝ ↦ star (ksPart1 f t) * ksPart1 g t * χ t) w +
        olct1D M p q (fun t : ℝ ↦ star (ksPart2 f t) * ksPart2 g t * χ t) w := by
    rw [olct1D_def, olct1D_def, olct1D_def,
      ← integral_add (integrable_olctKernel1D_mul hb p q h11_int w)
        (integrable_olctKernel1D_mul hb p q h22_int w)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  have holct_sub : olct1D M p q (fun t : ℝ ↦
        ksPart1 f t * ksPart2 g t * χ t - ksPart2 f t * ksPart1 g t * χ t) w =
      olct1D M p q (fun t : ℝ ↦ ksPart1 f t * ksPart2 g t * χ t) w -
        olct1D M p q (fun t : ℝ ↦ ksPart2 f t * ksPart1 g t * χ t) w := by
    rw [olct1D_def, olct1D_def, olct1D_def,
      ← integral_sub (integrable_olctKernel1D_mul hb p q h12_int w)
        (integrable_olctKernel1D_mul hb p q h21_int w)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  change qolct1D M p q h w = _
  rw [qolct1D_eq_kernelSlice hb p q hh_int w, hks1, hks2, holct_add, holct_sub,
    qolctDualConv1D_def, hp1_F, hp2_F, hp1_G, hp2_G,
    olctConjDualLp_olct1DLIE, olctConjDualLp_olct1DLIE, hcj_lp1, hcj_lp2,
    olct1D_mul_chirp_eq_olctDualConv1D hb p q hf1_star hg1 w,
    olct1D_mul_chirp_eq_olctDualConv1D hb p q hf2_star hg2 w,
    olct1D_mul_chirp_eq_olctDualConv1D hb p q hf1 hg2 w,
    olct1D_mul_chirp_eq_olctDualConv1D hb p q hf2 hg1 w]

/-- **Pointwise $(L^1 \cap L^2) \times (L^1 \cap L^2)$ 1D-QOLCT Product Theorem**: expressed
directly via the pointwise integral operators `qolct1D M p q` and `qolct1D (offsetConj M) p (-q)`.
-/
theorem qolct1D_star_mul_chirp_eq_of_integrable {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f g : ℝ → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ star (f t) * g t *
        quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
          Complex.I))) w =
      kernelSliceCLE
        (olctDualConv1D M p (fun ξ : ℝ ↦ star (olct1D (offsetConj M) p (-q) (ksPart1 f) ξ))
            (olct1D M p q (ksPart1 g)) w +
          olctDualConv1D M p (fun ξ : ℝ ↦ star (olct1D (offsetConj M) p (-q) (ksPart2 f) ξ))
            (olct1D M p q (ksPart2 g)) w,
         olctDualConv1D M p (olct1D M p q (ksPart1 f)) (olct1D M p q (ksPart2 g)) w -
          olctDualConv1D M p (olct1D M p q (ksPart2 f)) (olct1D M p q (ksPart1 g)) w) := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  obtain ⟨hf1_int, hf2_int⟩ := integrable_quat_iff_ks.mp hf₁
  obtain ⟨hf1_mem, hf2_mem⟩ := memLp_quat_two_iff_ks.mp hf₂
  obtain ⟨hg1_int, hg2_int⟩ := integrable_quat_iff_ks.mp hg₁
  obtain ⟨hg1_mem, hg2_mem⟩ := memLp_quat_two_iff_ks.mp hg₂
  rw [qolct1D_star_mul_chirp_eq_qolctDualConv1D hb p q hf₂ hg₂ w, qolctDualConv1D_def]
  have hp1_F :
      lpKsPart1 (qolct1DLIE M p q (hf₂.toLp f)) = olct1DLIE M p q (hf1_mem.toLp (ksPart1 f)) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hf₂]
  have hp2_F :
      lpKsPart2 (qolct1DLIE M p q (hf₂.toLp f)) = olct1DLIE M p q (hf2_mem.toLp (ksPart2 f)) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hf₂]
  have hp1_G :
      lpKsPart1 (qolct1DLIE M p q (hg₂.toLp g)) = olct1DLIE M p q (hg1_mem.toLp (ksPart1 g)) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hg₂]
  have hp2_G :
      lpKsPart2 (qolct1DLIE M p q (hg₂.toLp g)) = olct1DLIE M p q (hg2_mem.toLp (ksPart2 g)) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hg₂]
  rw [hp1_F, hp2_F, hp1_G, hp2_G,
    olctConjDualLp_olct1DLIE_eq_conj_offsetConj hb p q,
    olctConjDualLp_olct1DLIE_eq_conj_offsetConj hb p q]
  have hcj1 :
      ⇑(complexConjLp (olct1DLIE (offsetConj M) p (-q) (hf1_mem.toLp (ksPart1 f)))) =ᵐ[volume]
        fun ξ : ℝ ↦ star (olct1D (offsetConj M) p (-q) (ksPart1 f) ξ) := by
    filter_upwards
      [coeFn_complexConjLp (olct1DLIE (offsetConj M) p (-q) (hf1_mem.toLp (ksPart1 f))),
       coeFn_olct1DLIE_toLp hb' p (-q) hf1_int hf1_mem] with ξ h1 h2
    rw [h1, h2]
  have hcj2 :
      ⇑(complexConjLp (olct1DLIE (offsetConj M) p (-q) (hf2_mem.toLp (ksPart2 f)))) =ᵐ[volume]
        fun ξ : ℝ ↦ star (olct1D (offsetConj M) p (-q) (ksPart2 f) ξ) := by
    filter_upwards
      [coeFn_complexConjLp (olct1DLIE (offsetConj M) p (-q) (hf2_mem.toLp (ksPart2 f))),
       coeFn_olct1DLIE_toLp hb' p (-q) hf2_int hf2_mem] with ξ h1 h2
    rw [h1, h2]
  congr 1
  exact Prod.ext
    (by
      rw [olctDualConv1D_congr_ae hcj1 (coeFn_olct1DLIE_toLp hb p q hg1_int hg1_mem) w,
        olctDualConv1D_congr_ae hcj2 (coeFn_olct1DLIE_toLp hb p q hg2_int hg2_mem) w])
    (by
      rw [olctDualConv1D_congr_ae (coeFn_olct1DLIE_toLp hb p q hf1_int hf1_mem)
          (coeFn_olct1DLIE_toLp hb p q hg2_int hg2_mem) w,
        olctDualConv1D_congr_ae (coeFn_olct1DLIE_toLp hb p q hf2_int hf2_mem)
          (coeFn_olct1DLIE_toLp hb p q hg1_int hg1_mem) w])

private lemma olctDualConv1D_neg_left (M : SL(2, ℝ)) (p : ℝ) (u v : ℝ → ℂ) (w : ℝ) :
    olctDualConv1D M p (fun ξ : ℝ ↦ -u ξ) v w = -olctDualConv1D M p u v w := by
  rw [olctDualConv1D_def, olctDualConv1D_def]
  have hneg : (∫ ξ : ℝ, -u ξ * v (w - ξ) *
        Complex.exp ((((M 1 1 * ξ * (w - ξ)) / M 0 1 : ℝ) : ℂ) * Complex.I)) =
      -(∫ ξ : ℝ, u ξ * v (w - ξ) *
        Complex.exp ((((M 1 1 * ξ * (w - ξ)) / M 0 1 : ℝ) : ℂ) * Complex.I)) := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; ring
  rw [hneg, mul_neg]

/-- **Pointwise $L^2 \times L^2$ 1D-QOLCT Unconjugated Product Theorem**: for `M 0 1 ≠ 0`,
`f, g ∈ L²(ℝ, ℍ)`, and every `w : ℝ`,
`qolct1D M p q (fun t ↦ f t * g t * quatSlice2 (exp(i (A t² + 2 p t) / (2B)))) w`
in $(1, e_1)$ coordinates. -/
theorem qolct1D_mul_chirp_eq {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f g : ℝ → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ f t * g t *
        quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
          Complex.I))) w =
      kernelSliceCLE
        (olctDualConv1D M p (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hf).1.toLp (ksPart1 f)))
            (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hg).1.toLp (ksPart1 g))) w -
          olctDualConv1D M p
            (olctConjDualLp M p q
              (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hf).2.toLp (ksPart2 f))))
            (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hg).2.toLp (ksPart2 g))) w,
         olctDualConv1D M p (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hf).2.toLp (ksPart2 f)))
            (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hg).1.toLp (ksPart1 g))) w +
          olctDualConv1D M p
            (olctConjDualLp M p q
              (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hf).1.toLp (ksPart1 f))))
            (olct1DLIE M p q ((memLp_quat_two_iff_ks.mp hg).2.toLp (ksPart2 g))) w) := by
  let f' : ℝ → ℍ := fun t : ℝ ↦ star (f t)
  have hf' : MemLp f' 2 volume :=
    hf.norm.mono' hf.aestronglyMeasurable.star (.of_forall fun t ↦ by rw [Quaternion.norm_star])
  have heq : (fun t : ℝ ↦ f t * g t *
      quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
        Complex.I))) =
      fun t : ℝ ↦ star (f' t) * g t *
        quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) *
          Complex.I)) :=
    funext fun t ↦ by simp only [f', star_star]
  rw [heq, qolct1D_star_mul_chirp_eq_qolctDualConv1D hb p q hf' hg w, qolctDualConv1D_def]
  obtain ⟨hf1, hf2⟩ := memLp_quat_two_iff_ks.mp hf
  obtain ⟨hf'1, hf'2⟩ := memLp_quat_two_iff_ks.mp hf'
  obtain ⟨hg1, hg2⟩ := memLp_quat_two_iff_ks.mp hg
  have hp1_f' : lpKsPart1 (qolct1DLIE M p q (hf'.toLp f')) =
      olct1DLIE M p q (hf'1.toLp (ksPart1 f')) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hf']
  have hp2_f' : lpKsPart2 (qolct1DLIE M p q (hf'.toLp f')) =
      olct1DLIE M p q (hf'2.toLp (ksPart2 f')) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hf']
  have hp1_G : lpKsPart1 (qolct1DLIE M p q (hg.toLp g)) =
      olct1DLIE M p q (hg1.toLp (ksPart1 g)) := by
    rw [qolct1DLIE_def, lpKsPart1_lpOfKsParts, lpKsPart1_toLp hg]
  have hp2_G : lpKsPart2 (qolct1DLIE M p q (hg.toLp g)) =
      olct1DLIE M p q (hg2.toLp (ksPart2 g)) := by
    rw [qolct1DLIE_def, lpKsPart2_lpOfKsParts, lpKsPart2_toLp hg]
  have h1_eq : hf'1.toLp (ksPart1 f') = complexConjLp (hf1.toLp (ksPart1 f)) := by
    apply Lp.ext
    filter_upwards [hf'1.coeFn_toLp, coeFn_complexConjLp (hf1.toLp (ksPart1 f)),
      hf1.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
    exact ksPart1_star f t
  have h2_eq : hf'2.toLp (ksPart2 f') = -(hf2.toLp (ksPart2 f)) := by
    apply Lp.ext
    filter_upwards [hf'2.coeFn_toLp, Lp.coeFn_neg (hf2.toLp (ksPart2 f)),
      hf2.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, Pi.neg_apply, h3]
    exact ksPart2_star f t
  have hc1 : olctConjDualLp M p q (olct1DLIE M p q (hf'1.toLp (ksPart1 f'))) =
      olct1DLIE M p q (hf1.toLp (ksPart1 f)) := by
    rw [olctConjDualLp_olct1DLIE, h1_eq]
    congr 1
    exact complexConjLpLIE.left_inv _
  have hc2 : olctConjDualLp M p q (olct1DLIE M p q (hf'2.toLp (ksPart2 f'))) =
      -(olctConjDualLp M p q (olct1DLIE M p q (hf2.toLp (ksPart2 f)))) := by
    rw [h2_eq, map_neg, map_neg]
  have hneg_dual : olctDualConv1D M p
        (⇑(-(olctConjDualLp M p q (olct1DLIE M p q (hf2.toLp (ksPart2 f))))))
        (olct1DLIE M p q (hg2.toLp (ksPart2 g))) w =
      -(olctDualConv1D M p
        (olctConjDualLp M p q (olct1DLIE M p q (hf2.toLp (ksPart2 f))))
        (olct1DLIE M p q (hg2.toLp (ksPart2 g))) w) := by
    have hae :
        (⇑(-(olctConjDualLp M p q (olct1DLIE M p q (hf2.toLp (ksPart2 f))))) : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ -(olctConjDualLp M p q (olct1DLIE M p q (hf2.toLp (ksPart2 f)))) ξ :=
      Lp.coeFn_neg _
    rw [olctDualConv1D_congr_ae hae Filter.EventuallyEq.rfl w, olctDualConv1D_neg_left]
  have hneg_f2 : olctDualConv1D M p (olct1DLIE M p q (hf'2.toLp (ksPart2 f')))
        (olct1DLIE M p q (hg1.toLp (ksPart1 g))) w =
      -(olctDualConv1D M p (olct1DLIE M p q (hf2.toLp (ksPart2 f)))
        (olct1DLIE M p q (hg1.toLp (ksPart1 g))) w) := by
    rw [h2_eq, map_neg]
    have hae : (⇑(-(olct1DLIE M p q (hf2.toLp (ksPart2 f)))) : ℝ → ℂ) =ᵐ[volume]
        fun ξ : ℝ ↦ -(olct1DLIE M p q (hf2.toLp (ksPart2 f))) ξ :=
      Lp.coeFn_neg _
    rw [olctDualConv1D_congr_ae hae Filter.EventuallyEq.rfl w, olctDualConv1D_neg_left]
  rw [hp1_f', hp2_f', hp1_G, hp2_G, hc1, hc2, hneg_dual, h1_eq,
    olctConjDualLp_olct1DLIE, olctConjDualLp_olct1DLIE, hneg_f2]
  congr 1
  exact Prod.ext (by ring) (by ring)

/-- **Pointwise $L^2 \times L^2$ 1D-QOLCT Product Theorem on $\mathbb{C}_{e_2}$-valued signals**:
for `u, v ∈ L²(ℝ, ℂ)` and every `w : ℝ`,
`qolct1D M p q (fun t ↦ quatSlice2 (u t * v t * exp(i (A t² + 2 p t) / (2B)))) w =`
`quatSlice2 (olctDualConv1D M p (olct1DLIE M p q (hu.toLp u)) (olct1DLIE M p q (hv.toLp v)) w)`. -/
theorem qolct1D_quatSlice2_mul_chirp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {u v : ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ quatSlice2 (u t * v t *
        Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))) w =
      quatSlice2 (olctDualConv1D M p (olct1DLIE M p q (hu.toLp u))
        (olct1DLIE M p q (hv.toLp v)) w) := by
  have hint : Integrable (fun t : ℝ ↦ u t * v t *
      Complex.exp ((((M 0 0 * t ^ 2 + 2 * p * t) / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) volume := by
    refine (hu.integrable_mul hv).norm.mono'
      ((hu.aestronglyMeasurable.mul hv.aestronglyMeasurable).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact le_rfl
  rw [qolct1D_quatSlice2 hb p q hint w, olct1D_mul_chirp_eq_olctDualConv1D hb p q hu hv w]

end QuaternionProduct

end Papers.arxiv_2110_15280

end
