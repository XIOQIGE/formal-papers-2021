module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Younus Bhat and Aamir Hamid Dar, "Quaternion Offset Linear Canonical Transform in One
dimensional Setting", arXiv:2110.15280 (v1), https://arxiv.org/abs/2110.15280. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.LinearCanonicalTransform.Offset
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import Papers.arxiv_2110_15280.CayleyDickson
import Mathlib.MeasureTheory.Function.L2Space

/-!
# One-Dimensional Quaternion Offset Linear Canonical Transform (1D-QOLCT)

This module formalizes the one-dimensional Quaternion Offset Linear Canonical Transform
(1D-QOLCT) on $L^1(\mathbb{R}, \mathbb{H})$ and $L^2(\mathbb{R}, \mathbb{H})$, its special cases,
left $\mathbb{H}$-linearity, $L^2$ unitarity and Moyal's inner-product identity, inversion
formulas, and conjugation symmetries from M. Y. Bhat and A. H. Dar, *"Quaternion Offset Linear
Canonical Transform in One dimensional Setting"* (`arXiv:2110.15280v1`, Section 3).

For $M \in \mathrm{SL}(2, \mathbb{R})$ with $B = M_{0,1} \neq 0$ and offsets $p, q \in \mathbb{R}$,
the 1D-QOLCT kernel takes values in the imaginary slice $\mathbb{C}_{e_2} \subset \mathbb{H}$:
$$\mathcal{K}^{e_2}_\Lambda(t, w) = \iota_{e_2}\!\left(\mathcal{K}_\Lambda(t, w)\right),$$
and the transform of $f : \mathbb{R} \to \mathbb{H}$ is defined by right-kernel Bochner integration
$$\mathcal{O}^{\mathbb{H}}_\Lambda[f](w) = \int f(t)\,\mathcal{K}^{e_2}_\Lambda(t, w)\,dt.$$
Using the $(1, e_1)$ splitting $\mathbb{H} = \mathbb{C}_{e_2} \oplus e_1 \mathbb{C}_{e_2}$,
$\mathcal{O}^{\mathbb{H}}_\Lambda$ decouples diagonally into a pair of complex 1D OLCTs, yielding
the unitary equivalence `qolct1DLIE : Lp ℍ 2 volume ≃ₗᵢ[ℝ] Lp ℍ 2 volume`, Moyal's formula on
$L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$ and $L^2(\mathbb{R}, \mathbb{H})$,
conjugate-kernel and phase-compensated inverse-matrix inversion, and exact conjugation symmetries
under `offsetConj`.

## Main declarations

* `Papers.arxiv_2110_15280.qolctKernel1D`,
  `Papers.arxiv_2110_15280.qolctKernel1D_eq_quatSlice2_exp`,
  `Papers.arxiv_2110_15280.norm_qolctKernel1D`, `Papers.arxiv_2110_15280.star_qolctKernel1D`,
  `Papers.arxiv_2110_15280.qolctKernel1D_inv`: the $\mathbb{C}_{e_2}$-valued 1D-QOLCT kernel and
  its norm, conjugation, and inverse-parameter identities.
* `Papers.arxiv_2110_15280.qolct1D`, `Papers.arxiv_2110_15280.qolct1D_eq_kernelSlice`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2`, `Papers.arxiv_2110_15280.qolct1D_quatSlice1`,
  `Papers.arxiv_2110_15280.qolct1D_cayleyDickson`, `Papers.arxiv_2110_15280.qolct1D_ofReal`:
  pointwise 1D-QOLCT, diagonal $\mathbb{C}_{e_2}$-splitting, Cayley–Dickson decomposition, and
  real-signal kernel commutation.
* `Papers.arxiv_2110_15280.qolctKernel1D_fourierMatrix`,
  `Papers.arxiv_2110_15280.qolctKernel1D_zero_offset`,
  `Papers.arxiv_2110_15280.qolctKernel1D_rotation`,
  `Papers.arxiv_2110_15280.qolct1D_fourierMatrix`,
  `Papers.arxiv_2110_15280.qolct1D_zero_offset`, `Papers.arxiv_2110_15280.qolct1D_rotation`:
  reductions to 1D-QFT, 1D-QLCT, and 1D-QFrFT.
* `Papers.arxiv_2110_15280.qolct1D_add`, `Papers.arxiv_2110_15280.qolct1D_smul_left`: left
  $\mathbb{H}$-linearity on $L^1(\mathbb{R}, \mathbb{H})$.
* `Papers.arxiv_2110_15280.qolct1DLIE`, `Papers.arxiv_2110_15280.coeFn_qolct1DLIE_toLp`,
  `Papers.arxiv_2110_15280.memLp_qolct1D_two`, `Papers.arxiv_2110_15280.eLpNorm_qolct1D_two`:
  unitary $L^2$ 1D-QOLCT equivalence and Plancherel norm identity.
* `Papers.arxiv_2110_15280.moyal_qolct1D`, `Papers.arxiv_2110_15280.quatL2Inner_qolct1DLIE`:
  Moyal's inner-product theorem on $L^1 \cap L^2$ and $L^2$.
* `Papers.arxiv_2110_15280.qolct1D_inv_ae`, `Papers.arxiv_2110_15280.qolct1D_inv_of_continuous`,
  `Papers.arxiv_2110_15280.qolct1D_inv_compensated_of_continuous`,
  `Papers.arxiv_2110_15280.qolct1DLIE_symm_apply`: inversion formulas for the 1D-QOLCT.
* `Papers.arxiv_2110_15280.qolct1D_star_quatSlice2`,
  `Papers.arxiv_2110_15280.qolct1D_star_quatSlice1`,
  `Papers.arxiv_2110_15280.qolct1D_star_kernelSlice`,
  `Papers.arxiv_2110_15280.olct1DLIE_complexConjLp`: conjugation symmetry identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.15280v1`, Section 3); see
`README.md#formalization-notes` for statement adjustments:

* `\label{def 1D-QOLCT}` (`\label{eqn 1D-QOLCT}`) and special-case bullets:
  `Papers.arxiv_2110_15280.qolctKernel1D`, `Papers.arxiv_2110_15280.qolct1D`,
  `Papers.arxiv_2110_15280.qolct1D_ofReal`, `Papers.arxiv_2110_15280.qolct1D_fourierMatrix`,
  `Papers.arxiv_2110_15280.qolct1D_zero_offset`, `Papers.arxiv_2110_15280.qolct1D_rotation`.
* `\label{def inverse}` (`\label{eqn inverse}`): `Papers.arxiv_2110_15280.qolctKernel1D_inv`,
  `Papers.arxiv_2110_15280.qolct1D_inv_ae`, `Papers.arxiv_2110_15280.qolct1D_inv_of_continuous`,
  `Papers.arxiv_2110_15280.qolct1D_inv_compensated_of_continuous`.
* `\label{def2 1D-QOLCT}` (`\label{eqn2 1D-QOLCT }`):
  `Papers.arxiv_2110_15280.qolct1D_cayleyDickson`,
  `Papers.arxiv_2110_15280.qolct1D_quatSlice2`, `Papers.arxiv_2110_15280.qolct1D_quatSlice1`,
  `Papers.arxiv_2110_15280.qolct1D_eq_kernelSlice`.
* `\label{linear}`: `Papers.arxiv_2110_15280.qolct1D_add`,
  `Papers.arxiv_2110_15280.qolct1D_smul_left`.
* `\label{moyal}`: `Papers.arxiv_2110_15280.moyal_qolct1D`,
  `Papers.arxiv_2110_15280.quatL2Inner_qolct1DLIE`.
* `\label{lem conju}` and Remark 3.3: `Papers.arxiv_2110_15280.qolct1D_star_quatSlice2`,
  `Papers.arxiv_2110_15280.qolct1D_star_quatSlice1`,
  `Papers.arxiv_2110_15280.qolct1D_star_kernelSlice`.
-/

public section

noncomputable section

open Filter Matrix Matrix.SpecialLinearGroup SchwartzMap
open scoped ENNReal InnerProductSpace MatrixGroups NNReal Quaternion Real Topology

namespace Papers.arxiv_2110_15280

open MeasureTheory

/-! ### 1D-QOLCT Kernel and Pointwise Integral Transform -/

section KernelAndTransform

private def mulLeftQuatCLM' (c : ℍ) : ℍ →L[ℝ] ℍ :=
  ContinuousLinearMap.mul ℝ ℍ c

private def mulRightQuatCLM' (c : ℍ) : ℍ →L[ℝ] ℍ :=
  (ContinuousLinearMap.mul ℝ ℍ).flip c

private lemma mulLeftQuatCLM'_apply (c q : ℍ) : mulLeftQuatCLM' c q = c * q := by
  simp [mulLeftQuatCLM']

private lemma mulRightQuatCLM'_apply (c q : ℍ) : mulRightQuatCLM' c q = q * c := by
  simp [mulRightQuatCLM']

/-- Kernel $\mathcal{K}^{e_2}_\Lambda(t, w) = \iota_{e_2}(\mathcal{K}_\Lambda(t, w))$ of the
one-dimensional Quaternion Offset Linear Canonical Transform. -/
def qolctKernel1D (M : SL(2, ℝ)) (p q t w : ℝ) : ℍ :=
  quatSlice2 (olctKernel1D M p q t w)

theorem qolctKernel1D_def (M : SL(2, ℝ)) (p q t w : ℝ) :
    qolctKernel1D M p q t w = quatSlice2 (olctKernel1D M p q t w) := by
  rfl

@[simp, grind =]
theorem qolctKernel1D_apply (M : SL(2, ℝ)) (p q t w : ℝ) :
    qolctKernel1D M p q t w = quatSlice2 (olctKernel1D M p q t w) := by
  rfl

/-- Expanded quadratic-exponential form of `qolctKernel1D` when `M 0 1 ≠ 0`. -/
theorem qolctKernel1D_eq_quatSlice2_exp (M : SL(2, ℝ)) (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    qolctKernel1D M p q t w =
      quatSlice2 (lctNormConst (M 0 1)) *
        quatSlice2 (Complex.exp ((((M 0 0 * t ^ 2 - 2 * t * (w - p) -
          2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * (w ^ 2 + p ^ 2)) /
            (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by
  rw [qolctKernel1D_def, olctKernel1D_eq_exp M hb, map_mul]

/-- Constant Euclidean norm `(√(2π |M 0 1|))⁻¹` of `qolctKernel1D` when `M 0 1 ≠ 0`. -/
theorem norm_qolctKernel1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    ‖qolctKernel1D M p q t w‖ = (Real.sqrt (2 * π * |M 0 1|))⁻¹ := by
  rw [qolctKernel1D_def, norm_quatSlice2, norm_olctKernel1D hb]

@[continuity, fun_prop]
theorem continuous_qolctKernel1D_fst (M : SL(2, ℝ)) (p q w : ℝ) :
    Continuous (fun t : ℝ ↦ qolctKernel1D M p q t w) :=
  continuous_quatSlice2.comp (continuous_olctKernel1D_fst M p q w)

@[continuity, fun_prop]
theorem continuous_qolctKernel1D_snd (M : SL(2, ℝ)) (p q t : ℝ) :
    Continuous (fun w : ℝ ↦ qolctKernel1D M p q t w) :=
  continuous_quatSlice2.comp (continuous_olctKernel1D_snd M p q t)

/-- Conjugation symmetry of the 1D-QOLCT kernel:
`star (qolctKernel1D M p q t w) = qolctKernel1D (offsetConj M) p (-q) t w`. -/
theorem star_qolctKernel1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    star (qolctKernel1D M p q t w) = qolctKernel1D (offsetConj M) p (-q) t w := by
  rw [qolctKernel1D_def, qolctKernel1D_def, ← map_star, star_olctKernel1D hb]

/-- Exact relation between the inverse-parameter 1D-QOLCT kernel and
`star (qolctKernel1D M p q t w)`: they differ by `quatSlice2 (exp(-i * offsetInvPhase M p q))`.
-/
theorem qolctKernel1D_inv {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    qolctKernel1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) w t =
      star (qolctKernel1D M p q t w) *
        quatSlice2 (Complex.exp (-(((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I))) := by
  rw [qolctKernel1D_def, qolctKernel1D_def, olctKernel1D_inv hb, map_mul, map_star]

/-- Special case `p = 0, q = 0`: reduction of `qolctKernel1D` to the 1D-QLCT kernel. -/
theorem qolctKernel1D_zero_offset (M : SL(2, ℝ)) (t w : ℝ) :
    qolctKernel1D M 0 0 t w = quatSlice2 (lctKernel1D M t w) := by
  simp

/-- Special case `Λ = (0, 1, -1, 0, 0, 0)`: reduction of `qolctKernel1D` to the 1D-QFT kernel. -/
theorem qolctKernel1D_fourierMatrix (t w : ℝ) :
    qolctKernel1D fourierMatrix 0 0 t w =
      quatSlice2 (lctNormConst 1 * Complex.exp (-(((w * t : ℝ) : ℂ) * Complex.I))) := by
  rw [qolctKernel1D_zero_offset, lctKernel1D_apply]
  simp

/-- Special case `Λ = (cos θ, sin θ, -sin θ, cos θ, 0, 0)`: reduction of `qolctKernel1D` to the
1D-QFrFT kernel. -/
theorem qolctKernel1D_rotation (θ t w : ℝ) :
    qolctKernel1D (rotation θ) 0 0 t w =
      quatSlice2 (lctKernel1D (rotation θ) t w) :=
  qolctKernel1D_zero_offset (rotation θ) t w

/-- Pointwise Bochner integral definition of the one-dimensional Quaternion Offset Linear
Canonical Transform (1D-QOLCT):
`qolct1D M p q f w = ∫ t : ℝ, f t * qolctKernel1D M p q t w`. -/
def qolct1D (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℍ) (w : ℝ) : ℍ :=
  ∫ t : ℝ, f t * qolctKernel1D M p q t w

theorem qolct1D_def (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℍ) (w : ℝ) :
    qolct1D M p q f w = ∫ t : ℝ, f t * qolctKernel1D M p q t w := by
  rfl

@[simp, grind =]
theorem qolct1D_apply (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℍ) (w : ℝ) :
    qolct1D M p q f w = ∫ t : ℝ, f t * qolctKernel1D M p q t w := by
  rfl

theorem qolct1D_congr_ae {M : SL(2, ℝ)} {p q : ℝ} {f g : ℝ → ℍ} (h : f =ᵐ[volume] g) (w : ℝ) :
    qolct1D M p q f w = qolct1D M p q g w := by
  rw [qolct1D_def, qolct1D_def]
  exact integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])

/-- For an integrable signal `f : ℝ → ℍ` and `M 0 1 ≠ 0`, the 1D-QOLCT integrand
`t ↦ f t * qolctKernel1D M p q t w` is integrable at every `w : ℝ`. -/
theorem integrable_mul_qolctKernel1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    Integrable (fun t : ℝ ↦ f t * qolctKernel1D M p q t w) volume := by
  refine (hf.norm.const_mul (Real.sqrt (2 * π * |M 0 1|))⁻¹).mono'
    (hf.aestronglyMeasurable.mul (continuous_qolctKernel1D_fst M p q w).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_qolctKernel1D hb, mul_comm]

/-- Uniform $L^1 \to L^\infty$ bound for the 1D-QOLCT:
`‖qolct1D M p q f w‖ ≤ (√(2π |M 0 1|))⁻¹ * ∫ t, ‖f t‖` when `M 0 1 ≠ 0`. -/
theorem norm_qolct1D_le {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (f : ℝ → ℍ) (w : ℝ) :
    ‖qolct1D M p q f w‖ ≤ (Real.sqrt (2 * π * |M 0 1|))⁻¹ * ∫ t : ℝ, ‖f t‖ := by
  rw [qolct1D_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
  dsimp only
  rw [norm_mul, norm_qolctKernel1D hb, mul_comm]

/-- Diagonal decomposition of the 1D-QOLCT in the $(1, e_1)$ splitting over $\mathbb{C}_{e_2}$:
for `f ∈ L¹(ℝ, ℍ)` and `M 0 1 ≠ 0`,
`qolct1D M p q f w = kernelSliceCLE (olct1D M p q (ksPart1 f) w, olct1D M p q (ksPart2 f) w)`.
-/
theorem qolct1D_eq_kernelSlice {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    qolct1D M p q f w =
      kernelSliceCLE (olct1D M p q (ksPart1 f) w, olct1D M p q (ksPart2 f) w) := by
  obtain ⟨h1, h2⟩ := integrable_quat_iff_ks.mp hf
  have hk1 := integrable_olctKernel1D_mul hb p q h1 w
  have hk2 := integrable_olctKernel1D_mul hb p q h2 w
  rw [qolct1D_def, olct1D_def, olct1D_def, ← integral_kernelSlice hk1 hk2]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  conv_lhs => rw [← kernelSliceCLE_ksParts f t, qolctKernel1D_def, kernelSlice_mul_quatSlice2_right]

/-- Compatibility of `qolct1D` with the $\mathbb{C}_{e_2}$ slice embedding:
for `h ∈ L¹(ℝ, ℂ)` and `M 0 1 ≠ 0`,
`qolct1D M p q (quatSlice2 ∘ h) w = quatSlice2 (olct1D M p q h w)`. -/
theorem qolct1D_quatSlice2 {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {h : ℝ → ℂ} (hh : Integrable h volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ quatSlice2 (h t)) w = quatSlice2 (olct1D M p q h w) := by
  have hk1 : Integrable (ksPart1 (fun t : ℝ ↦ quatSlice2 (h t))) volume :=
    hh.congr (.of_forall fun t ↦ (ksPart1_quatSlice2 h t).symm)
  have hk2 : Integrable (ksPart2 (fun t : ℝ ↦ quatSlice2 (h t))) volume :=
    (integrable_zero ℝ ℂ volume).congr (.of_forall fun t ↦ (ksPart2_quatSlice2 h t).symm)
  have hint : Integrable (fun t : ℝ ↦ quatSlice2 (h t)) volume :=
    integrable_quat_iff_ks.mpr ⟨hk1, hk2⟩
  have heq1 : ksPart1 (fun t : ℝ ↦ quatSlice2 (h t)) = h :=
    funext fun t ↦ ksPart1_quatSlice2 h t
  have heq2 : ksPart2 (fun t : ℝ ↦ quatSlice2 (h t)) = 0 :=
    funext fun t ↦ ksPart2_quatSlice2 h t
  have hz : olct1D M p q 0 w = 0 := by simp
  rw [qolct1D_eq_kernelSlice hb p q hint w, heq1, heq2, hz]
  simp [kernelSliceCLE_apply]

private lemma integrable_quatSlice1_comp {g : ℝ → ℂ} (hg : Integrable g volume) :
    Integrable (fun t : ℝ ↦ quatSlice1 (g t)) volume := by
  have h0 : (fun t : ℝ ↦ quatSlice1 (g t)) =
      fun t : ℝ ↦ cayleyDicksonCLE (g t, (0 : ℝ → ℂ) t) :=
    funext fun t ↦ by simp [cayleyDicksonCLE_apply]
  refine integrable_quat_iff_cd.mpr ⟨?_, ?_⟩
  · exact hg.congr (.of_forall fun t ↦ by rw [h0, cdPart1_cayleyDickson g 0 t])
  · exact (integrable_zero ℝ ℂ volume).congr (.of_forall fun t ↦ by
      rw [h0, cdPart2_cayleyDickson g 0 t])

/-- Action of `qolct1D` on $\mathbb{C}_{e_1}$-valued signals `g : ℝ → ℂ`:
for `g ∈ L¹(ℝ, ℂ)` and `M 0 1 ≠ 0`,
`qolct1D M p q (quatSlice1 ∘ g) w =`
`kernelSliceCLE (olct1D M p q (re ∘ g) w, olct1D M p q (im ∘ g) w)`. -/
theorem qolct1D_quatSlice1 {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {g : ℝ → ℂ} (hg : Integrable g volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ quatSlice1 (g t)) w =
      kernelSliceCLE (olct1D M p q (fun t : ℝ ↦ ((g t).re : ℂ)) w,
        olct1D M p q (fun t : ℝ ↦ ((g t).im : ℂ)) w) := by
  have hint := integrable_quatSlice1_comp hg
  have heq1 : ksPart1 (fun t : ℝ ↦ quatSlice1 (g t)) = fun t : ℝ ↦ ((g t).re : ℂ) :=
    funext fun t ↦ ksPart1_quatSlice1 g t
  have heq2 : ksPart2 (fun t : ℝ ↦ quatSlice1 (g t)) = fun t : ℝ ↦ ((g t).im : ℂ) :=
    funext fun t ↦ ksPart2_quatSlice1 g t
  rw [qolct1D_eq_kernelSlice hb p q hint w, heq1, heq2]

/-- For a real-valued signal `r : ℝ → ℝ`, `r t` commutes with the 1D-QOLCT kernel inside the
integral: `qolct1D M p q (fun t ↦ (r t : ℍ)) w = ∫ t, qolctKernel1D M p q t w * (r t : ℍ)`. -/
theorem qolct1D_ofReal (M : SL(2, ℝ)) (p q : ℝ) (r : ℝ → ℝ) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ (r t : ℍ)) w =
      ∫ t : ℝ, qolctKernel1D M p q t w * (r t : ℍ) := by
  rw [qolct1D_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  exact Algebra.commutes (r t) (qolctKernel1D M p q t w)

/-- Continuity of `w ↦ qolct1D M p q f w` whenever `f ∈ L¹(ℝ, ℍ)` and `M 0 1 ≠ 0`. -/
theorem continuous_qolct1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℍ} (hf : Integrable f volume) : Continuous (qolct1D M p q f) := by
  obtain ⟨h1, h2⟩ := integrable_quat_iff_ks.mp hf
  have heq : qolct1D M p q f =
      fun w : ℝ ↦ kernelSliceCLE (olct1D M p q (ksPart1 f) w, olct1D M p q (ksPart2 f) w) :=
    funext fun w ↦ qolct1D_eq_kernelSlice hb p q hf w
  rw [heq]
  exact kernelSliceCLE.continuous.comp
    ((continuous_olct1D hb p q h1).prodMk (continuous_olct1D hb p q h2))

/-- Special case `p = 0, q = 0`: reduction of `qolct1D` to the 1D-QLCT. -/
theorem qolct1D_zero_offset (M : SL(2, ℝ)) (f : ℝ → ℍ) (w : ℝ) :
    qolct1D M 0 0 f w = ∫ t : ℝ, f t * quatSlice2 (lctKernel1D M t w) := by
  simp only [qolct1D_def, qolctKernel1D_zero_offset]

/-- Special case `Λ = (0, 1, -1, 0, 0, 0)`: reduction of `qolct1D` to the 1D-QFT. -/
theorem qolct1D_fourierMatrix (f : ℝ → ℍ) (w : ℝ) :
    qolct1D fourierMatrix 0 0 f w =
      ∫ t : ℝ, f t *
        quatSlice2 (lctNormConst 1 * Complex.exp (-(((w * t : ℝ) : ℂ) * Complex.I))) := by
  simp only [qolct1D_def, qolctKernel1D_fourierMatrix]

/-- Special case `Λ = (cos θ, sin θ, -sin θ, cos θ, 0, 0)`: reduction of `qolct1D` to the
1D-QFrFT. -/
theorem qolct1D_rotation (θ : ℝ) (f : ℝ → ℍ) (w : ℝ) :
    qolct1D (rotation θ) 0 0 f w =
      ∫ t : ℝ, f t * quatSlice2 (lctKernel1D (rotation θ) t w) :=
  qolct1D_zero_offset (rotation θ) f w

end KernelAndTransform

/-! ### Left $\mathbb{H}$-Linearity and Cayley–Dickson Decomposition -/

section Linearity

/-- Additivity of `qolct1D` on $L^1(\mathbb{R}, \mathbb{H})$ (first part of left
$\mathbb{H}$-linearity). -/
theorem qolct1D_add {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f g : ℝ → ℍ}
    (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ) :
    qolct1D M p q (f + g) w = qolct1D M p q f w + qolct1D M p q g w := by
  rw [qolct1D_def, qolct1D_def, qolct1D_def,
    ← integral_add (integrable_mul_qolctKernel1D hb p q hf w)
      (integrable_mul_qolctKernel1D hb p q hg w)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [add_mul]

/-- Left $\mathbb{H}$-homogeneity of `qolct1D` on $L^1(\mathbb{R}, \mathbb{H})$:
`qolct1D M p q (fun t ↦ c * f t) w = c * qolct1D M p q f w` for every `c : ℍ`. -/
theorem qolct1D_smul_left {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (c : ℍ) {f : ℝ → ℍ}
    (hf : Integrable f volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ c * f t) w = c * qolct1D M p q f w := by
  have hint := integrable_mul_qolctKernel1D hb p q hf w
  rw [qolct1D_def, qolct1D_def, ← mulLeftQuatCLM'_apply c,
    ← (mulLeftQuatCLM' c).integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mulLeftQuatCLM'_apply, mul_assoc]

/-- Cayley–Dickson decomposition of the 1D-QOLCT on $L^1(\mathbb{R}, \mathbb{H})$:
for $f_1, f_2 \in L^1(\mathbb{R}, \mathbb{C})$ and $M_{0,1} \neq 0$,
`qolct1D M p q (fun t ↦ cayleyDicksonCLE (f₁ t, f₂ t)) w =`
`qolct1D M p q (fun t ↦ quatSlice1 (f₁ t)) w +`
`quatE2 * qolct1D M p q (fun t ↦ quatSlice1 (f₂ t)) w`. -/
theorem qolct1D_cayleyDickson {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f₁ f₂ : ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ cayleyDicksonCLE (f₁ t, f₂ t)) w =
      qolct1D M p q (fun t : ℝ ↦ quatSlice1 (f₁ t)) w +
        quatE2 * qolct1D M p q (fun t : ℝ ↦ quatSlice1 (f₂ t)) w := by
  have hi1 := integrable_quatSlice1_comp hf₁
  have hi2 := integrable_quatSlice1_comp hf₂
  have hi2' : Integrable (fun t : ℝ ↦ quatE2 * quatSlice1 (f₂ t)) volume := by
    simpa only [mulLeftQuatCLM'_apply] using (mulLeftQuatCLM' quatE2).integrable_comp hi2
  have hfun : (fun t : ℝ ↦ cayleyDicksonCLE (f₁ t, f₂ t)) =
      (fun t : ℝ ↦ quatSlice1 (f₁ t)) + (fun t : ℝ ↦ quatE2 * quatSlice1 (f₂ t)) :=
    funext fun t ↦ cayleyDicksonCLE_apply (f₁ t, f₂ t)
  rw [hfun, qolct1D_add hb p q hi1 hi2' w, qolct1D_smul_left hb p q quatE2 hi2 w]

end Linearity

/-! ### Unitary $L^2(\mathbb{R}, \mathbb{H})$ Operator and Moyal's Formula -/

section L2Theory

private lemma lpOfKsParts_add (h₁ h₂ k₁ k₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    lpOfKsParts (h₁ + k₁) (h₂ + k₂) = lpOfKsParts h₁ h₂ + lpOfKsParts k₁ k₂ := by
  apply Lp.ext
  filter_upwards [coeFn_lpOfKsParts (h₁ + k₁) (h₂ + k₂),
    Lp.coeFn_add (lpOfKsParts h₁ h₂) (lpOfKsParts k₁ k₂),
    coeFn_lpOfKsParts h₁ h₂, coeFn_lpOfKsParts k₁ k₂,
    Lp.coeFn_add h₁ k₁, Lp.coeFn_add h₂ k₂] with t ho hadd h1 h2 hk1 hk2
  rw [ho, hadd, Pi.add_apply, h1, h2, hk1, hk2, ← map_add]
  rfl

private lemma lpOfKsParts_smul (r : ℝ) (h₁ h₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    lpOfKsParts (r • h₁) (r • h₂) = r • lpOfKsParts h₁ h₂ := by
  apply Lp.ext
  filter_upwards [coeFn_lpOfKsParts (r • h₁) (r • h₂),
    Lp.coeFn_smul r (lpOfKsParts h₁ h₂),
    coeFn_lpOfKsParts h₁ h₂,
    Lp.coeFn_smul r h₁, Lp.coeFn_smul r h₂] with t ho hsm h1 hk1 hk2
  rw [ho, hsm, Pi.smul_apply, h1, hk1, hk2, ← map_smul]
  rfl

/-- The 1D Quaternion Offset Linear Canonical Transform as an $\mathbb{R}$-linear isometric
equivalence on `Lp ℍ 2 (volume : Measure ℝ)`, acting diagonally on the two $\mathbb{C}_{e_2}$-slice
components via `olct1DLIE`. -/
def qolct1DLIE (M : SL(2, ℝ)) (p q : ℝ) :
    Lp ℍ 2 (volume : Measure ℝ) ≃ₗᵢ[ℝ] Lp ℍ 2 (volume : Measure ℝ) where
  toFun f := lpOfKsParts (olct1DLIE M p q (lpKsPart1 f)) (olct1DLIE M p q (lpKsPart2 f))
  map_add' f g := by
    rw [lpKsPart1_add, lpKsPart2_add, map_add, map_add, lpOfKsParts_add]
  map_smul' r f := by
    rw [lpKsPart1_smul, lpKsPart2_smul, ← algebraMap_smul ℂ r (lpKsPart1 f),
      ← algebraMap_smul ℂ r (lpKsPart2 f), map_smul, map_smul, algebraMap_smul, algebraMap_smul,
      lpOfKsParts_smul, RingHom.id_apply]
  invFun F :=
    lpOfKsParts ((olct1DLIE M p q).symm (lpKsPart1 F)) ((olct1DLIE M p q).symm (lpKsPart2 F))
  left_inv f := by
    simp only [lpKsPart1_lpOfKsParts, lpKsPart2_lpOfKsParts,
      LinearIsometryEquiv.symm_apply_apply, lpOfKsParts_lpKsPart]
  right_inv F := by
    simp only [lpKsPart1_lpOfKsParts, lpKsPart2_lpOfKsParts,
      LinearIsometryEquiv.apply_symm_apply, lpOfKsParts_lpKsPart]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖lpOfKsParts (olct1DLIE M p q (lpKsPart1 f)) (olct1DLIE M p q (lpKsPart2 f))‖ ^ 2 =
      ‖f‖ ^ 2
    rw [norm_sq_lpOfKsParts, norm_olct1DLIE, norm_olct1DLIE, ← norm_sq_lpOfKsParts,
      lpOfKsParts_lpKsPart]

theorem qolct1DLIE_def (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ)) :
    qolct1DLIE M p q f =
      lpOfKsParts (olct1DLIE M p q (lpKsPart1 f)) (olct1DLIE M p q (lpKsPart2 f)) := by
  rfl

@[simp, grind =]
theorem qolct1DLIE_apply (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ)) :
    qolct1DLIE M p q f =
      lpOfKsParts (olct1DLIE M p q (lpKsPart1 f)) (olct1DLIE M p q (lpKsPart2 f)) := by
  rfl

theorem qolct1DLIE_symm_apply (M : SL(2, ℝ)) (p q : ℝ) (F : Lp ℍ 2 (volume : Measure ℝ)) :
    (qolct1DLIE M p q).symm F =
      lpOfKsParts ((olct1DLIE M p q).symm (lpKsPart1 F))
        ((olct1DLIE M p q).symm (lpKsPart2 F)) := by
  rfl

/-- Plancherel $L^2(\mathbb{R}, \mathbb{H})$ norm preservation for `qolct1DLIE`. -/
theorem norm_qolct1DLIE (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℍ 2 (volume : Measure ℝ)) :
    ‖qolct1DLIE M p q f‖ = ‖f‖ :=
  (qolct1DLIE M p q).norm_map f

/-- On $L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$, `qolct1DLIE` agrees almost
everywhere with the pointwise integral `qolct1D` whenever `M 0 1 ≠ 0`. -/
theorem coeFn_qolct1DLIE_toLp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(qolct1DLIE M p q (hf₂.toLp f)) =ᵐ[volume] qolct1D M p q f := by
  obtain ⟨h1_int, h2_int⟩ := integrable_quat_iff_ks.mp hf₁
  obtain ⟨h1_mem, h2_mem⟩ := memLp_quat_two_iff_ks.mp hf₂
  have hp1 : lpKsPart1 (hf₂.toLp f) = h1_mem.toLp (ksPart1 f) := lpKsPart1_toLp hf₂
  have hp2 : lpKsPart2 (hf₂.toLp f) = h2_mem.toLp (ksPart2 f) := lpKsPart2_toLp hf₂
  rw [qolct1DLIE_def, hp1, hp2]
  filter_upwards [coeFn_lpOfKsParts (olct1DLIE M p q (h1_mem.toLp (ksPart1 f)))
      (olct1DLIE M p q (h2_mem.toLp (ksPart2 f))),
    coeFn_olct1DLIE_toLp hb p q h1_int h1_mem,
    coeFn_olct1DLIE_toLp hb p q h2_int h2_mem] with w hw hw1 hw2
  rw [hw, hw1, hw2, ← qolct1D_eq_kernelSlice hb p q hf₁ w]

/-- The 1D-QOLCT of a signal in $L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$
lies in $L^2(\mathbb{R}, \mathbb{H})$ whenever `M 0 1 ≠ 0`. -/
theorem memLp_qolct1D_two {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (qolct1D M p q f) 2 volume :=
  (Lp.memLp (qolct1DLIE M p q (hf₂.toLp f))).ae_eq (coeFn_qolct1DLIE_toLp hb p q hf₁ hf₂)

/-- Plancherel $L^2$ seminorm identity on
$L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$:
`eLpNorm (qolct1D M p q f) 2 volume = eLpNorm f 2 volume` when `M 0 1 ≠ 0`. -/
theorem eLpNorm_qolct1D_two {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (qolct1D M p q f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_qolct1DLIE_toLp hb p q hf₁ hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_qolct1DLIE]

private lemma integral_star_mul_olct1DLIE (M : SL(2, ℝ)) (p q : ℝ)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ w : ℝ, star ((olct1DLIE M p q u) w) * (olct1DLIE M p q v) w =
      ∫ t : ℝ, star (u t) * v t := by
  have hinner := inner_olct1DLIE M p q u v
  rw [L2.inner_def, L2.inner_def] at hinner
  simpa only [RCLike.inner_apply, Complex.star_def, mul_comm] using hinner

private lemma memLp_star_lp (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun w : ℝ ↦ star (u w)) 2 volume :=
  (Lp.memLp u).norm.mono' (Lp.aestronglyMeasurable u).star
    (.of_forall fun w ↦ by rw [norm_star])

/-- **Moyal's formula on $L^2(\mathbb{R}, \mathbb{H})$**: the unitary 1D-QOLCT preserves the
quaternion-valued $L^2(\mathbb{R}, \mathbb{H})$ inner product
`quatL2Inner (qolct1DLIE M p q f) (qolct1DLIE M p q g) = quatL2Inner f g`. -/
theorem quatL2Inner_qolct1DLIE (M : SL(2, ℝ)) (p q : ℝ)
    (f g : Lp ℍ 2 (volume : Measure ℝ)) :
    quatL2Inner (qolct1DLIE M p q f) (qolct1DLIE M p q g) = quatL2Inner f g := by
  have hL_ae : ⇑(qolct1DLIE M p q f) =ᵐ[volume]
      fun w : ℝ ↦ kernelSliceCLE ((olct1DLIE M p q (lpKsPart1 f)) w,
        (olct1DLIE M p q (lpKsPart2 f)) w) := by
    rw [qolct1DLIE_def]; exact coeFn_lpOfKsParts _ _
  have hR_ae : ⇑(qolct1DLIE M p q g) =ᵐ[volume]
      fun w : ℝ ↦ kernelSliceCLE ((olct1DLIE M p q (lpKsPart1 g)) w,
        (olct1DLIE M p q (lpKsPart2 g)) w) := by
    rw [qolct1DLIE_def]; exact coeFn_lpOfKsParts _ _
  have h11 : ∫ w : ℝ, (olct1DLIE M p q (lpKsPart1 f)) w *
        star ((olct1DLIE M p q (lpKsPart1 g)) w) =
      ∫ t : ℝ, (lpKsPart1 f) t * star ((lpKsPart1 g) t) := by
    simpa only [mul_comm] using integral_star_mul_olct1DLIE M p q (lpKsPart1 g) (lpKsPart1 f)
  have h22 : ∫ w : ℝ, star ((olct1DLIE M p q (lpKsPart2 f)) w) *
        (olct1DLIE M p q (lpKsPart2 g)) w =
      ∫ t : ℝ, star ((lpKsPart2 f) t) * (lpKsPart2 g) t :=
    integral_star_mul_olct1DLIE M p q (lpKsPart2 f) (lpKsPart2 g)
  have h21 : ∫ w : ℝ, (olct1DLIE M p q (lpKsPart2 f)) w *
        star ((olct1DLIE M p q (lpKsPart1 g)) w) =
      ∫ t : ℝ, (lpKsPart2 f) t * star ((lpKsPart1 g) t) := by
    simpa only [mul_comm] using integral_star_mul_olct1DLIE M p q (lpKsPart1 g) (lpKsPart2 f)
  have h12 : ∫ w : ℝ, star ((olct1DLIE M p q (lpKsPart1 f)) w) *
        (olct1DLIE M p q (lpKsPart2 g)) w =
      ∫ t : ℝ, star ((lpKsPart1 f) t) * (lpKsPart2 g) t :=
    integral_star_mul_olct1DLIE M p q (lpKsPart1 f) (lpKsPart2 g)
  have hks1 : ksPart1 (qolct1DLIE M p q f) =ᵐ[volume] ⇑(olct1DLIE M p q (lpKsPart1 f)) := by
    filter_upwards [ksPart1_congr_ae hL_ae] with w hw
    rw [hw, ksPart1_kernelSlice]
  have hks2 : ksPart2 (qolct1DLIE M p q f) =ᵐ[volume] ⇑(olct1DLIE M p q (lpKsPart2 f)) := by
    filter_upwards [ksPart2_congr_ae hL_ae] with w hw
    rw [hw, ksPart2_kernelSlice]
  have hks3 : ksPart1 (qolct1DLIE M p q g) =ᵐ[volume] ⇑(olct1DLIE M p q (lpKsPart1 g)) := by
    filter_upwards [ksPart1_congr_ae hR_ae] with w hw
    rw [hw, ksPart1_kernelSlice]
  have hks4 : ksPart2 (qolct1DLIE M p q g) =ᵐ[volume] ⇑(olct1DLIE M p q (lpKsPart2 g)) := by
    filter_upwards [ksPart2_congr_ae hR_ae] with w hw
    rw [hw, ksPart2_kernelSlice]
  have hf_ks1 : ksPart1 f =ᵐ[volume] ⇑(lpKsPart1 f) := (coeFn_lpKsPart1 f).symm
  have hf_ks2 : ksPart2 f =ᵐ[volume] ⇑(lpKsPart2 f) := (coeFn_lpKsPart2 f).symm
  have hg_ks1 : ksPart1 g =ᵐ[volume] ⇑(lpKsPart1 g) := (coeFn_lpKsPart1 g).symm
  have hg_ks2 : ksPart2 g =ᵐ[volume] ⇑(lpKsPart2 g) := (coeFn_lpKsPart2 g).symm
  have hint_a_L : Integrable (fun w : ℝ ↦
      (olct1DLIE M p q (lpKsPart1 f)) w * star ((olct1DLIE M p q (lpKsPart1 g)) w)) volume :=
    (Lp.memLp _).integrable_mul (memLp_star_lp _)
  have hint_b_L : Integrable (fun w : ℝ ↦
      star ((olct1DLIE M p q (lpKsPart2 f)) w) * (olct1DLIE M p q (lpKsPart2 g)) w) volume :=
    (memLp_star_lp _).integrable_mul (Lp.memLp _)
  have hint_c_L : Integrable (fun w : ℝ ↦
      (olct1DLIE M p q (lpKsPart2 f)) w * star ((olct1DLIE M p q (lpKsPart1 g)) w)) volume :=
    (Lp.memLp _).integrable_mul (memLp_star_lp _)
  have hint_d_L : Integrable (fun w : ℝ ↦
      star ((olct1DLIE M p q (lpKsPart1 f)) w) * (olct1DLIE M p q (lpKsPart2 g)) w) volume :=
    (memLp_star_lp _).integrable_mul (Lp.memLp _)
  have hint_a_R : Integrable (fun t : ℝ ↦ (lpKsPart1 f) t * star ((lpKsPart1 g) t)) volume :=
    (Lp.memLp _).integrable_mul (memLp_star_lp _)
  have hint_b_R : Integrable (fun t : ℝ ↦ star ((lpKsPart2 f) t) * (lpKsPart2 g) t) volume :=
    (memLp_star_lp _).integrable_mul (Lp.memLp _)
  have hint_c_R : Integrable (fun t : ℝ ↦ (lpKsPart2 f) t * star ((lpKsPart1 g) t)) volume :=
    (Lp.memLp _).integrable_mul (memLp_star_lp _)
  have hint_d_R : Integrable (fun t : ℝ ↦ star ((lpKsPart1 f) t) * (lpKsPart2 g) t) volume :=
    (memLp_star_lp _).integrable_mul (Lp.memLp _)
  rw [quatL2Inner_eq_kernelSlice (Lp.memLp _) (Lp.memLp _),
    quatL2Inner_eq_kernelSlice (Lp.memLp _) (Lp.memLp _)]
  congr 1
  refine Prod.ext ?_ ?_
  · have hc1 : ∫ w : ℝ, ksPart1 (qolct1DLIE M p q f) w * star (ksPart1 (qolct1DLIE M p q g) w) +
        star (ksPart2 (qolct1DLIE M p q f) w) * ksPart2 (qolct1DLIE M p q g) w =
        (∫ w : ℝ, (olct1DLIE M p q (lpKsPart1 f)) w * star ((olct1DLIE M p q (lpKsPart1 g)) w)) +
          ∫ w : ℝ, star ((olct1DLIE M p q (lpKsPart2 f)) w) *
            (olct1DLIE M p q (lpKsPart2 g)) w := by
      rw [← integral_add hint_a_L hint_b_L]
      refine integral_congr_ae ?_
      filter_upwards [hks1, hks2, hks3, hks4] with w e1 e2 e3 e4
      rw [e1, e2, e3, e4]
    have hc2 : ∫ t : ℝ, ksPart1 f t * star (ksPart1 g t) + star (ksPart2 f t) * ksPart2 g t =
        (∫ t : ℝ, (lpKsPart1 f) t * star ((lpKsPart1 g) t)) +
          ∫ t : ℝ, star ((lpKsPart2 f) t) * (lpKsPart2 g) t := by
      rw [← integral_add hint_a_R hint_b_R]
      refine integral_congr_ae ?_
      filter_upwards [hf_ks1, hf_ks2, hg_ks1, hg_ks2] with t e1 e2 e3 e4
      rw [e1, e2, e3, e4]
    rw [hc1, hc2, h11, h22]
  · have hd1 : ∫ w : ℝ, ksPart2 (qolct1DLIE M p q f) w * star (ksPart1 (qolct1DLIE M p q g) w) -
        star (ksPart1 (qolct1DLIE M p q f) w) * ksPart2 (qolct1DLIE M p q g) w =
        (∫ w : ℝ, (olct1DLIE M p q (lpKsPart2 f)) w * star ((olct1DLIE M p q (lpKsPart1 g)) w)) -
          ∫ w : ℝ, star ((olct1DLIE M p q (lpKsPart1 f)) w) *
            (olct1DLIE M p q (lpKsPart2 g)) w := by
      rw [← integral_sub hint_c_L hint_d_L]
      refine integral_congr_ae ?_
      filter_upwards [hks1, hks2, hks3, hks4] with w e1 e2 e3 e4
      rw [e1, e2, e3, e4]
    have hd2 : ∫ t : ℝ, ksPart2 f t * star (ksPart1 g t) - star (ksPart1 f t) * ksPart2 g t =
        (∫ t : ℝ, (lpKsPart2 f) t * star ((lpKsPart1 g) t)) -
          ∫ t : ℝ, star ((lpKsPart1 f) t) * (lpKsPart2 g) t := by
      rw [← integral_sub hint_c_R hint_d_R]
      refine integral_congr_ae ?_
      filter_upwards [hf_ks1, hf_ks2, hg_ks1, hg_ks2] with t e1 e2 e3 e4
      rw [e1, e2, e3, e4]
    rw [hd1, hd2, h21, h12]

/-- **Moyal's formula on $L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$**:
for `M 0 1 ≠ 0` and $f, g \in L^1(\mathbb{R}, \mathbb{H}) \cap L^2(\mathbb{R}, \mathbb{H})$,
`quatL2Inner (qolct1D M p q f) (qolct1D M p q g) = quatL2Inner f g`. -/
theorem moyal_qolct1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f g : ℝ → ℍ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    quatL2Inner (qolct1D M p q f) (qolct1D M p q g) = quatL2Inner f g := by
  rw [← quatL2Inner_congr_ae (coeFn_qolct1DLIE_toLp hb p q hf₁ hf₂)
        (coeFn_qolct1DLIE_toLp hb p q hg₁ hg₂),
    quatL2Inner_qolct1DLIE,
    quatL2Inner_congr_ae hf₂.coeFn_toLp hg₂.coeFn_toLp]

end L2Theory

/-! ### Inversion Formulas for the 1D-QOLCT -/

section Inversion

/-- Almost-everywhere conjugate-kernel inversion for `qolct1D`: if `M 0 1 ≠ 0`, `f ∈ L¹(ℝ, ℍ)`,
and `qolct1D M p q f ∈ L¹(ℝ, ℍ)`, then
`(fun t ↦ ∫ w, qolct1D M p q f w * star (qolctKernel1D M p q t w)) =ᵐ[volume] f`. -/
theorem qolct1D_inv_ae {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℍ}
    (hf : Integrable f volume) (hF : Integrable (qolct1D M p q f) volume) :
    (fun t : ℝ ↦ ∫ w : ℝ, qolct1D M p q f w * star (qolctKernel1D M p q t w)) =ᵐ[volume] f := by
  obtain ⟨h1, h2⟩ := integrable_quat_iff_ks.mp hf
  have hF_ks : qolct1D M p q f =
      fun w : ℝ ↦ kernelSliceCLE (olct1D M p q (ksPart1 f) w, olct1D M p q (ksPart2 f) w) :=
    funext fun w ↦ qolct1D_eq_kernelSlice hb p q hf w
  have hF1 : Integrable (olct1D M p q (ksPart1 f)) volume := by
    have hk := (integrable_quat_iff_ks.mp hF).1
    have heq : ksPart1 (qolct1D M p q f) = olct1D M p q (ksPart1 f) :=
      funext fun w ↦ by rw [hF_ks, ksPart1_kernelSlice]
    rwa [heq] at hk
  have hF2 : Integrable (olct1D M p q (ksPart2 f)) volume := by
    have hk := (integrable_quat_iff_ks.mp hF).2
    have heq : ksPart2 (qolct1D M p q f) = olct1D M p q (ksPart2 f) :=
      funext fun w ↦ by rw [hF_ks, ksPart2_kernelSlice]
    rwa [heq] at hk
  filter_upwards [olct1D_inv_ae hb p q h1 hF1, olct1D_inv_ae hb p q h2 hF2] with t ht1 ht2
  have hstar_ker : ∀ w : ℝ,
      star (qolctKernel1D M p q t w) = quatSlice2 (star (olctKernel1D M p q t w)) := fun w ↦ by
    rw [qolctKernel1D_def, ← map_star]
  have hint1 : Integrable (fun w : ℝ ↦
      olct1D M p q (ksPart1 f) w * star (olctKernel1D M p q t w)) volume := by
    refine (hF1.norm.const_mul (Real.sqrt (2 * π * |M 0 1|))⁻¹).mono'
      (hF1.aestronglyMeasurable.mul
        ((continuous_olctKernel1D_snd M p q t).star.aestronglyMeasurable))
      (.of_forall fun w ↦ ?_)
    rw [norm_mul, norm_star, norm_olctKernel1D hb, mul_comm]
  have hint2 : Integrable (fun w : ℝ ↦
      olct1D M p q (ksPart2 f) w * star (olctKernel1D M p q t w)) volume := by
    refine (hF2.norm.const_mul (Real.sqrt (2 * π * |M 0 1|))⁻¹).mono'
      (hF2.aestronglyMeasurable.mul
        ((continuous_olctKernel1D_snd M p q t).star.aestronglyMeasurable))
      (.of_forall fun w ↦ ?_)
    rw [norm_mul, norm_star, norm_olctKernel1D hb, mul_comm]
  have hsplit : ∫ w : ℝ, qolct1D M p q f w * star (qolctKernel1D M p q t w) =
      kernelSliceCLE
        (∫ w : ℝ, olct1D M p q (ksPart1 f) w * star (olctKernel1D M p q t w),
         ∫ w : ℝ, olct1D M p q (ksPart2 f) w * star (olctKernel1D M p q t w)) := by
    rw [← integral_kernelSlice hint1 hint2]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [hF_ks, hstar_ker w, kernelSlice_mul_quatSlice2_right]
  rw [hsplit, ht1, ht2, kernelSliceCLE_ksParts]

/-- Pointwise conjugate-kernel inversion for `qolct1D` on continuous integrable signals:
if `M 0 1 ≠ 0`, `f : ℝ → ℍ` is continuous and integrable, and `qolct1D M p q f` is integrable,
then `∫ w, qolct1D M p q f w * star (qolctKernel1D M p q t w) = f t` for every `t : ℝ`. -/
theorem qolct1D_inv_of_continuous {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℍ}
    (hcont : Continuous f) (hf : Integrable f volume) (hF : Integrable (qolct1D M p q f) volume)
    (t : ℝ) :
    ∫ w : ℝ, qolct1D M p q f w * star (qolctKernel1D M p q t w) = f t := by
  have hcont_inv : Continuous (fun s : ℝ ↦
      ∫ w : ℝ, qolct1D M p q f w * star (qolctKernel1D M p q s w)) := by
    refine continuous_of_dominated (bound := fun w : ℝ ↦
        (Real.sqrt (2 * π * |M 0 1|))⁻¹ * ‖qolct1D M p q f w‖) ?_ ?_ ?_ ?_
    · exact fun s ↦ hF.aestronglyMeasurable.mul
        ((continuous_qolctKernel1D_snd M p q s).star.aestronglyMeasurable)
    · exact fun s ↦ .of_forall fun w ↦ by
        rw [norm_mul, norm_star, norm_qolctKernel1D hb, mul_comm]
    · exact hF.norm.const_mul _
    · refine .of_forall fun w ↦ ?_
      exact continuous_const.mul (continuous_qolctKernel1D_fst M p q w).star
  exact congrFun ((hcont_inv.ae_eq_iff_eq volume hcont).mp (qolct1D_inv_ae hb p q hf hF)) t

/-- Phase-compensated inverse-parameter 1D-QOLCT inversion on continuous integrable signals:
`qolct1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) (qolct1D M p q f) t *`
`quatSlice2 (exp(i * offsetInvPhase M p q)) = f t` for every `t : ℝ`. -/
theorem qolct1D_inv_compensated_of_continuous {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℍ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (qolct1D M p q f) volume) (t : ℝ) :
    qolct1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) (qolct1D M p q f) t *
      quatSlice2 (Complex.exp (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I)) = f t := by
  have hb_inv : (M⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simpa using neg_ne_zero.mpr hb
  let c : ℍ := quatSlice2 (Complex.exp (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I))
  have hint := integrable_mul_qolctKernel1D hb_inv (offsetInvP M p q) (offsetInvQ M p q) hF t
  rw [qolct1D_def, ← mulRightQuatCLM'_apply c,
    ← (mulRightQuatCLM' c).integral_comp_comm hint]
  have hceq : ∫ w : ℝ, mulRightQuatCLM' c
        (qolct1D M p q f w * qolctKernel1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) w t) =
      ∫ w : ℝ, qolct1D M p q f w * star (qolctKernel1D M p q t w) := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [c]
    rw [mulRightQuatCLM'_apply, qolctKernel1D_inv hb, mul_assoc (qolct1D M p q f w)]
    congr 1
    rw [mul_assoc (star (qolctKernel1D M p q t w)), ← map_mul, ← Complex.exp_add]
    have h0 : -(((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) +
        (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) = 0 := neg_add_cancel _
    rw [h0, Complex.exp_zero, map_one, mul_one]
  exact hceq.trans (qolct1D_inv_of_continuous hb p q hcont hf hF t)

end Inversion

/-! ### Conjugation Symmetry Identities -/

section Conjugation

/-- Conjugation symmetry of `qolct1D` on $\mathbb{C}_{e_2}$-valued signals:
`qolct1D M p q (fun t ↦ star (quatSlice2 (h t))) w =`
`star (qolct1D (offsetConj M) p (-q) (fun t ↦ quatSlice2 (h t)) w)`. -/
theorem qolct1D_star_quatSlice2 {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {h : ℝ → ℂ} (hh : Integrable h volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ star (quatSlice2 (h t))) w =
      star (qolct1D (offsetConj M) p (-q) (fun t : ℝ ↦ quatSlice2 (h t)) w) := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  have hh_star : Integrable (fun t : ℝ ↦ star (h t)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hh
  have h1 : (fun t : ℝ ↦ star (quatSlice2 (h t))) =
      fun t : ℝ ↦ quatSlice2 (star (h t)) :=
    funext fun t ↦ (map_star quatSlice2 (h t)).symm
  rw [h1, qolct1D_quatSlice2 hb p q hh_star w, qolct1D_quatSlice2 hb' p (-q) hh w,
    ← map_star, olct1D_star hb p q h w]

/-- Conjugation symmetry of `qolct1D` on $\mathbb{C}_{e_1}$-valued signals (the paper's
$\mathbb{C}$): conjugating the input corresponds to conjugating the parameter
$\Lambda \mapsto \tilde{\Lambda} = (A, -B, -C, D, p, -q)$ together with the quaternion inner
automorphism $x \mapsto -e_3 x e_3$. -/
theorem qolct1D_star_quatSlice1 {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {g : ℝ → ℂ} (hg : Integrable g volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ star (quatSlice1 (g t))) w =
      -quatE3 * qolct1D (offsetConj M) p (-q) (fun t : ℝ ↦ quatSlice1 (g t)) w * quatE3 := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  have hg_star : Integrable (fun t : ℝ ↦ star (g t)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have h1 : (fun t : ℝ ↦ star (quatSlice1 (g t))) =
      fun t : ℝ ↦ quatSlice1 (star (g t)) :=
    funext fun t ↦ (map_star quatSlice1 (g t)).symm
  have hre : (fun t : ℝ ↦ ((star (g t)).re : ℂ)) =
      fun t : ℝ ↦ star ((g t).re : ℂ) := by
    funext t; simp
  have him : (fun t : ℝ ↦ ((star (g t)).im : ℂ)) =
      fun t : ℝ ↦ -(star ((g t).im : ℂ)) := by
    funext t; simp
  have hneg_olct : olct1D M p q (fun t : ℝ ↦ -(star ((g t).im : ℂ))) w =
      -(olct1D M p q (fun t : ℝ ↦ star ((g t).im : ℂ)) w) := by
    rw [olct1D_def, olct1D_def, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  rw [h1, qolct1D_quatSlice1 hb p q hg_star w, qolct1D_quatSlice1 hb' p (-q) hg w,
    hre, him, hneg_olct, olct1D_star hb p q (fun t : ℝ ↦ ((g t).re : ℂ)) w,
    olct1D_star hb p q (fun t : ℝ ↦ ((g t).im : ℂ)) w,
    neg_quatE3_mul_kernelSlice_mul_quatE3]

/-- General conjugation symmetry of `qolct1D` on $L^1(\mathbb{R}, \mathbb{H})$ in the $(1, e_1)$
splitting over $\mathbb{C}_{e_2}$. -/
theorem qolct1D_star_kernelSlice {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℍ} (hf : Integrable f volume) (w : ℝ) :
    qolct1D M p q (fun t : ℝ ↦ star (f t)) w =
      kernelSliceCLE (star (olct1D (offsetConj M) p (-q) (ksPart1 f) w),
        -(olct1D M p q (ksPart2 f) w)) := by
  obtain ⟨h1, h2⟩ := integrable_quat_iff_ks.mp hf
  have hk1 : Integrable (ksPart1 (fun t : ℝ ↦ star (f t))) volume :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp h1).congr
      (.of_forall fun t ↦ (ksPart1_star f t).symm)
  have hk2 : Integrable (ksPart2 (fun t : ℝ ↦ star (f t))) volume :=
    h2.neg.congr (.of_forall fun t ↦ (ksPart2_star f t).symm)
  have hstar_int : Integrable (fun t : ℝ ↦ star (f t)) volume :=
    integrable_quat_iff_ks.mpr ⟨hk1, hk2⟩
  have heq1 : ksPart1 (fun t : ℝ ↦ star (f t)) = fun t : ℝ ↦ star (ksPart1 f t) :=
    funext fun t ↦ ksPart1_star f t
  have heq2 : ksPart2 (fun t : ℝ ↦ star (f t)) = fun t : ℝ ↦ -(ksPart2 f t) :=
    funext fun t ↦ ksPart2_star f t
  have hneg_olct : olct1D M p q (fun t : ℝ ↦ -(ksPart2 f t)) w =
      -(olct1D M p q (ksPart2 f) w) := by
    rw [olct1D_def, olct1D_def, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; ring
  rw [qolct1D_eq_kernelSlice hb p q hstar_int w, heq1, heq2,
    olct1D_star hb p q (ksPart1 f) w, hneg_olct]

/-- Pointwise complex conjugation as a bounded $\mathbb{R}$-linear operator on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def complexConjLp (h : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLp h

theorem coeFn_complexConjLp (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(complexConjLp h) =ᵐ[volume] fun t : ℝ ↦ star (h t) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp h

/-- $L^2$ conjugation symmetry of `olct1DLIE`:
`olct1DLIE M p q (complexConjLp h) = complexConjLp (olct1DLIE (offsetConj M) p (-q) h)`. -/
theorem olct1DLIE_complexConjLp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    olct1DLIE M p q (complexConjLp h) = complexConjLp (olct1DLIE (offsetConj M) p (-q) h) := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  have hconj_cont : Continuous complexConjLp := (Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (complexConjLp x) (complexConjLp y),
      coeFn_complexConjLp x, coeFn_complexConjLp y, Lp.coeFn_sub x y] with t hs h1 h2 hxy
    rw [hs, Pi.sub_apply, h1, h2, hxy, Pi.sub_apply, ← star_sub, norm_star]).continuous
  let T₁ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun x ↦ olct1DLIE M p q (complexConjLp x)
  let T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun x ↦ complexConjLp (olct1DLIE (offsetConj M) p (-q) x)
  have hT₁_cont : Continuous T₁ := (olct1DLIE M p q).continuous.comp hconj_cont
  have hT₂_cont : Continuous T₂ := hconj_cont.comp (olct1DLIE (offsetConj M) p (-q)).continuous
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun x ↦ T₁ x = T₂ x) h (isClosed_eq hT₁_cont hT₂_cont)
    fun φ ↦ ?_
  dsimp only [T₁, T₂]
  rw [SchwartzMap.toLpCLM_apply]
  let φs : ℝ → ℂ := fun t : ℝ ↦ star (φ t)
  have hφs_int : Integrable φs volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp φ.integrable
  have hφs_mem : MemLp φs 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (φ.memLp 2 volume)
  have hconj_toLp : complexConjLp (φ.toLp 2 volume) = hφs_mem.toLp φs := by
    apply Lp.ext
    filter_upwards [coeFn_complexConjLp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hφs_mem.coeFn_toLp] with t h1 h2 h3
    rw [h1, h3, h2]
  have hφ_toLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) := rfl
  rw [hconj_toLp]
  apply Lp.ext
  filter_upwards [coeFn_olct1DLIE_toLp hb p q hφs_int hφs_mem,
    coeFn_complexConjLp (olct1DLIE (offsetConj M) p (-q) (φ.toLp 2 volume)),
    coeFn_olct1DLIE_toLp hb' p (-q) φ.integrable (φ.memLp 2 volume)] with w h1 h2 h3
  rw [h1, h2, hφ_toLp, h3, olct1D_star hb p q φ w]

end Conjugation

end Papers.arxiv_2110_15280

end
