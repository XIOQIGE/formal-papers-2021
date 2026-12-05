module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill Serkh, Vladimir Rokhlin, "A Provably
   Componentwise Backward Stable $O(n^2)$ QR Algorithm for the Diagonalization of Colleague
   Matrices", arXiv:2102.12186 (v1), https://arxiv.org/abs/2102.12186. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Complex Floating-Point Arithmetic and $\mathrm{SU}(2)$ Plane Rotations

IEEE-style real and complex floating-point operations, exact and floating-point $\mathrm{SU}(2)$
coordinate-eliminating plane rotations, forward error bounds (`\label{lem:su2}`, eq. `\label{qerr}`,
`\label{lem:rot}`), and $n \times n$ adjacent-plane embeddings and sweep products under standard
Lean axioms (`arXiv:2102.12186v1`, `manuscript.tex`, lines 535–615).
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2102_12186
open Matrix
open scoped Matrix Matrix.Norms.Frobenius
/-! ### 1. Real and complex IEEE floating-point operations -/
/-- Floating-point division. -/ noncomputable def flDiv (a b δ : ℝ) : ℝ := (a / b) * (1 + δ)
@[simp, grind =] theorem flDiv_def (a b δ : ℝ) : flDiv a b δ = (a / b) * (1 + δ) := by rfl
theorem isFloatRound_flDiv {u a b δ : ℝ} (hδ : |δ| ≤ u) :
    FloatingPoint.IsFloatRound u (a / b) (flDiv a b δ) :=
  (FloatingPoint.isFloatRound_iff _ _ _).mpr ⟨δ, hδ, rfl⟩
/-- Floating-point square root. -/ noncomputable def flSqrt (a δ : ℝ) : ℝ := Real.sqrt a * (1 + δ)
@[simp, grind =] theorem flSqrt_def (a δ : ℝ) : flSqrt a δ = Real.sqrt a * (1 + δ) := by rfl
theorem isFloatRound_flSqrt {u a δ : ℝ} (hδ : |δ| ≤ u) :
    FloatingPoint.IsFloatRound u (Real.sqrt a) (flSqrt a δ) :=
  (FloatingPoint.isFloatRound_iff _ _ _).mpr ⟨δ, hδ, rfl⟩
private lemma re_sq_add_im_sq (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
private lemma norm_mk_mul_le (w : ℂ) {δ₁ δ₂ u : ℝ} (hu : 0 ≤ u) (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) :
    ‖(⟨w.re * δ₁, w.im * δ₂⟩ : ℂ)‖ ≤ u * ‖w‖ := by
  have h1' : δ₁ ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hu])
  have h2' : δ₂ ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hu])
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  nlinarith [re_sq_add_im_sq w, sq_nonneg w.re, sq_nonneg w.im]
private lemma abs_mul_add_abs_mul_le_norm_mul (z w : ℂ) :
    |z.re * w.re| + |z.im * w.im| ≤ ‖z‖ * ‖w‖ ∧ |z.re * w.im| + |z.im * w.re| ≤ ‖z‖ * ‖w‖ := by
  refine ⟨?_, ?_⟩ <;> rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    ← re_sq_add_im_sq z, ← re_sq_add_im_sq w, abs_mul, abs_mul]
  · nlinarith [sq_nonneg (|z.re| * |w.im| - |z.im| * |w.re|), sq_abs z.re, sq_abs z.im,
      sq_abs w.re, sq_abs w.im]
  · nlinarith [sq_nonneg (|z.re| * |w.re| - |z.im| * |w.im|), sq_abs z.re, sq_abs z.im,
      sq_abs w.re, sq_abs w.im]
/-- Rounding-error parameters for complex floating-point addition. -/
@[ext] structure ComplexAddRound where
  /-- Real-part addition error. -/ re : ℝ
  /-- Imaginary-part addition error. -/ im : ℝ
/-- Error bound. -/ def ComplexAddRound.BoundedBy (ρ : ComplexAddRound) (u : ℝ) : Prop :=
  |ρ.re| ≤ u ∧ |ρ.im| ≤ u
/-- Zero record. -/ def ComplexAddRound.zero : ComplexAddRound := ⟨0, 0⟩
/-- Uniform record. -/ def ComplexAddRound.uniform (δ : ℝ) : ComplexAddRound := ⟨δ, δ⟩
@[simp] theorem ComplexAddRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    ComplexAddRound.zero.BoundedBy u := ⟨by simpa [zero], by simpa [zero]⟩
theorem ComplexAddRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ComplexAddRound.uniform δ).BoundedBy u := ⟨hδ, hδ⟩
/-- Complex addition `fl(z + w)`. -/ def flCAdd (z w : ℂ) (ρ : ComplexAddRound) : ℂ :=
  ⟨FloatingPoint.flAdd z.re w.re ρ.re, FloatingPoint.flAdd z.im w.im ρ.im⟩
@[simp] theorem flCAdd_zero (z w : ℂ) : flCAdd z w ComplexAddRound.zero = z + w := by
  apply Complex.ext <;> simp [flCAdd, ComplexAddRound.zero]
/-- Forward error bound for complex floating-point addition. -/
theorem norm_flCAdd_sub_le {u : ℝ} (hu : 0 ≤ u) {ρ : ComplexAddRound} (hρ : ρ.BoundedBy u)
    (z w : ℂ) : ‖flCAdd z w ρ - (z + w)‖ ≤ u * ‖z + w‖ := by
  rw [show flCAdd z w ρ - (z + w) = ⟨(z + w).re * ρ.re, (z + w).im * ρ.im⟩ by
    apply Complex.ext <;> simp [flCAdd] <;> ring]
  exact norm_mk_mul_le (z + w) hu hρ.1 hρ.2
/-- Rounding-error parameters for complex floating-point subtraction. -/
@[ext] structure ComplexSubRound where
  /-- Real-part subtraction error. -/ re : ℝ
  /-- Imaginary-part subtraction error. -/ im : ℝ
/-- Error bound. -/ def ComplexSubRound.BoundedBy (ρ : ComplexSubRound) (u : ℝ) : Prop :=
  |ρ.re| ≤ u ∧ |ρ.im| ≤ u
/-- Zero record. -/ def ComplexSubRound.zero : ComplexSubRound := ⟨0, 0⟩
/-- Uniform record. -/ def ComplexSubRound.uniform (δ : ℝ) : ComplexSubRound := ⟨δ, δ⟩
@[simp] theorem ComplexSubRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    ComplexSubRound.zero.BoundedBy u := ⟨by simpa [zero], by simpa [zero]⟩
theorem ComplexSubRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ComplexSubRound.uniform δ).BoundedBy u := ⟨hδ, hδ⟩
/-- Complex subtraction `fl(z - w)`. -/ def flCSub (z w : ℂ) (ρ : ComplexSubRound) : ℂ :=
  ⟨FloatingPoint.flSub z.re w.re ρ.re, FloatingPoint.flSub z.im w.im ρ.im⟩
@[simp] theorem flCSub_zero (z w : ℂ) : flCSub z w ComplexSubRound.zero = z - w := by
  apply Complex.ext <;> simp [flCSub, ComplexSubRound.zero]
/-- Forward error bound for complex floating-point subtraction. -/
theorem norm_flCSub_sub_le {u : ℝ} (hu : 0 ≤ u) {ρ : ComplexSubRound} (hρ : ρ.BoundedBy u)
    (z w : ℂ) : ‖flCSub z w ρ - (z - w)‖ ≤ u * ‖z - w‖ := by
  rw [show flCSub z w ρ - (z - w) = ⟨(z - w).re * ρ.re, (z - w).im * ρ.im⟩ by
    apply Complex.ext <;> simp [flCSub] <;> ring]
  exact norm_mk_mul_le (z - w) hu hρ.1 hρ.2
/-- Rounding-error parameters for a complex floating-point multiplication. -/
@[ext] structure ComplexMulRound where
  /-- Rounding error of `z.re * w.re`. -/ m1 : ℝ
  /-- Rounding error of `z.im * w.im`. -/ m2 : ℝ
  /-- Rounding error of `z.re * w.im`. -/ m3 : ℝ
  /-- Rounding error of `z.im * w.re`. -/ m4 : ℝ
  /-- Rounding error of real-part subtraction. -/ sRe : ℝ
  /-- Rounding error of imaginary-part addition. -/ aIm : ℝ
/-- Error bound. -/ def ComplexMulRound.BoundedBy (ρ : ComplexMulRound) (u : ℝ) : Prop :=
  |ρ.m1| ≤ u ∧ |ρ.m2| ≤ u ∧ |ρ.m3| ≤ u ∧ |ρ.m4| ≤ u ∧ |ρ.sRe| ≤ u ∧ |ρ.aIm| ≤ u
/-- Zero record. -/ def ComplexMulRound.zero : ComplexMulRound := ⟨0, 0, 0, 0, 0, 0⟩
/-- Uniform record. -/ def ComplexMulRound.uniform (δ : ℝ) : ComplexMulRound := ⟨δ, δ, δ, δ, δ, δ⟩
@[simp] theorem ComplexMulRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    ComplexMulRound.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
theorem ComplexMulRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ComplexMulRound.uniform δ).BoundedBy u := ⟨hδ, hδ, hδ, hδ, hδ, hδ⟩
/-- Complex multiplication `fl(z * w)`. -/ def flCMul (z w : ℂ) (ρ : ComplexMulRound) : ℂ :=
  ⟨FloatingPoint.flSub (FloatingPoint.flMul z.re w.re ρ.m1)
      (FloatingPoint.flMul z.im w.im ρ.m2) ρ.sRe,
    FloatingPoint.flAdd (FloatingPoint.flMul z.re w.im ρ.m3)
      (FloatingPoint.flMul z.im w.re ρ.m4) ρ.aIm⟩
@[simp] theorem flCMul_zero (z w : ℂ) : flCMul z w ComplexMulRound.zero = z * w := by
  apply Complex.ext <;> simp [flCMul, ComplexMulRound.zero]
private lemma abs_bilinear_two_step_le {a b δ₁ δ₂ η u B : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (hη : |η| ≤ u) (hB : |a| + |b| ≤ B) :
    |a * (δ₁ + η + δ₁ * η) + b * (δ₂ + η + δ₂ * η)| ≤ 3 * u * B := by
  have he1 : |δ₁ + η + δ₁ * η| ≤ 3 * u := by
    nlinarith [abs_add_le (δ₁ + η) (δ₁ * η), abs_add_le δ₁ η, abs_mul δ₁ η,
      mul_le_mul h1 hη (abs_nonneg _) hu0, abs_nonneg δ₁]
  have he2 : |δ₂ + η + δ₂ * η| ≤ 3 * u := by
    nlinarith [abs_add_le (δ₂ + η) (δ₂ * η), abs_add_le δ₂ η, abs_mul δ₂ η,
      mul_le_mul h2 hη (abs_nonneg _) hu0, abs_nonneg δ₂]
  have htri : |a * (δ₁ + η + δ₁ * η) + b * (δ₂ + η + δ₂ * η)| ≤
      |a| * |δ₁ + η + δ₁ * η| + |b| * |δ₂ + η + δ₂ * η| := by
    simpa [abs_mul] using abs_add_le (a * (δ₁ + η + δ₁ * η)) (b * (δ₂ + η + δ₂ * η))
  nlinarith [abs_nonneg a, abs_nonneg b]
/-- Forward error bound for complex floating-point multiplication (`0 ≤ u ≤ 1`). -/
theorem norm_flCMul_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {ρ : ComplexMulRound}
    (hρ : ρ.BoundedBy u) (z w : ℂ) : ‖flCMul z w ρ - z * w‖ ≤ 6 * u * ‖z‖ * ‖w‖ := by
  rcases hρ with ⟨hm1, hm2, hm3, hm4, hsRe, haIm⟩; have hcs := abs_mul_add_abs_mul_le_norm_mul z w
  have hre : |(flCMul z w ρ - z * w).re| ≤ 3 * u * (‖z‖ * ‖w‖) := by
    rw [show (flCMul z w ρ - z * w).re = (z.re * w.re) * (ρ.m1 + ρ.sRe + ρ.m1 * ρ.sRe) +
      (-(z.im * w.im)) * (ρ.m2 + ρ.sRe + ρ.m2 * ρ.sRe) by simp [flCMul]; ring]
    exact abs_bilinear_two_step_le hu0 hu1 hm1 hm2 hsRe (by simpa using hcs.1)
  have him : |(flCMul z w ρ - z * w).im| ≤ 3 * u * (‖z‖ * ‖w‖) := by
    rw [show (flCMul z w ρ - z * w).im = (z.re * w.im) * (ρ.m3 + ρ.aIm + ρ.m3 * ρ.aIm) +
      (z.im * w.re) * (ρ.m4 + ρ.aIm + ρ.m4 * ρ.aIm) by simp [flCMul]; ring]
    exact abs_bilinear_two_step_le hu0 hu1 hm3 hm4 haIm hcs.2
  linarith [Complex.norm_le_abs_re_add_abs_im (flCMul z w ρ - z * w)]
/-- Rounding-error parameters for complex division `fl((z * star w) / (w.re² + w.im²))`. -/
@[ext] structure ComplexDivRound where
  /-- Rounding errors of `z * star w`. -/ num : ComplexMulRound
  /-- Rounding error of `w.re * w.re`. -/ sqRe : ℝ
  /-- Rounding error of `w.im * w.im`. -/ sqIm : ℝ
  /-- Rounding error of `w.re² + w.im²`. -/ addDen : ℝ
  /-- Rounding error of real-part division. -/ divRe : ℝ
  /-- Rounding error of imaginary-part division. -/ divIm : ℝ
/-- Error bound. -/ def ComplexDivRound.BoundedBy (ρ : ComplexDivRound) (u : ℝ) : Prop :=
  ρ.num.BoundedBy u ∧ |ρ.sqRe| ≤ u ∧ |ρ.sqIm| ≤ u ∧ |ρ.addDen| ≤ u ∧ |ρ.divRe| ≤ u ∧ |ρ.divIm| ≤ u
/-- Exact rounding record for complex division. -/
def ComplexDivRound.zero : ComplexDivRound := ⟨ComplexMulRound.zero, 0, 0, 0, 0, 0⟩
/-- Uniform rounding record for complex division. -/
def ComplexDivRound.uniform (δ : ℝ) : ComplexDivRound := ⟨ComplexMulRound.uniform δ, δ, δ, δ, δ, δ⟩
@[simp] theorem ComplexDivRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    ComplexDivRound.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
theorem ComplexDivRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ComplexDivRound.uniform δ).BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_uniform hδ, hδ, hδ, hδ, hδ, hδ⟩
/-- Denominator `fl(w.re² + w.im²)`. -/ def flCDivDen (w : ℂ) (ρ : ComplexDivRound) : ℝ :=
  FloatingPoint.flAdd (FloatingPoint.flMul w.re w.re ρ.sqRe)
    (FloatingPoint.flMul w.im w.im ρ.sqIm) ρ.addDen
/-- Complex division `fl(z / w)`. -/ noncomputable def flCDiv (z w : ℂ) (ρ : ComplexDivRound) : ℂ :=
  let num := flCMul z (star w) ρ.num; let den := flCDivDen w ρ
  ⟨flDiv num.re den ρ.divRe, flDiv num.im den ρ.divIm⟩
@[simp] theorem flCDiv_zero (z w : ℂ) : flCDiv z w ComplexDivRound.zero = z / w := by
  apply Complex.ext <;> simp [flCDiv, flCDivDen, ComplexDivRound.zero, Complex.div_re,
    Complex.div_im, Complex.normSq_apply] <;> ring
private lemma flAdd_bounds {a b x y c₁ c₂ η u : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u ≤ 1) (hη : |η| ≤ u)
    (ha : c₁ * x ≤ a ∧ a ≤ c₂ * x) (hb : c₁ * y ≤ b ∧ b ≤ c₂ * y) :
    c₁ * (1 - u) * (x + y) ≤ FloatingPoint.flAdd a b η ∧
      FloatingPoint.flAdd a b η ≤ c₂ * (1 + u) * (x + y) := by
  have hd := abs_le.mp hη; simp only [FloatingPoint.flAdd_def]
  rw [mul_right_comm c₁, mul_right_comm c₂]
  exact ⟨mul_le_mul (by linarith) (by linarith) (by linarith) (by nlinarith),
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)⟩
private lemma flSqNorm_bounds {a b δ₁ δ₂ η u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (h3 : |η| ≤ u) :
    (1 - u) ^ 2 * (a * a + b * b) ≤
      FloatingPoint.flAdd (FloatingPoint.flMul a a δ₁) (FloatingPoint.flMul b b δ₂) η ∧
    FloatingPoint.flAdd (FloatingPoint.flMul a a δ₁) (FloatingPoint.flMul b b δ₂) η ≤
      (1 + u) ^ 2 * (a * a + b * b) := by
  have hd1 := abs_le.mp h1; have hd2 := abs_le.mp h2
  simpa [sq, FloatingPoint.flMul_def] using flAdd_bounds (c₁ := 1 - u) (c₂ := 1 + u)
    (by linarith) (by linarith) (mul_self_nonneg a) (mul_self_nonneg b) hu1 h3
    ⟨by nlinarith [mul_self_nonneg a], by nlinarith [mul_self_nonneg a]⟩
    ⟨by nlinarith [mul_self_nonneg b], by nlinarith [mul_self_nonneg b]⟩
private lemma norm_flDiv_pair_sub_mul_le {N Nhat : ℂ} {D Dhat δ₁ δ₂ u : ℝ}
    (hu0 : 0 ≤ u) (hD : 0 < D) (hDh : 0 < Dhat) (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) :
    ‖(⟨flDiv Nhat.re Dhat δ₁, flDiv Nhat.im Dhat δ₂⟩ : ℂ) - N / (D : ℂ)‖ * Dhat ≤
      u * ‖Nhat‖ + ‖Nhat - N‖ + ‖N / (D : ℂ)‖ * |D - Dhat| := by
  let v : ℂ := ⟨flDiv Nhat.re Dhat δ₁, flDiv Nhat.im Dhat δ₂⟩; let q : ℂ := Nhat / (Dhat : ℂ)
  have hvq : ‖v - q‖ * Dhat ≤ u * ‖Nhat‖ := by
    have hstep : ‖v - q‖ ≤ u * (‖Nhat‖ / Dhat) := by
      rw [show v - q = ⟨q.re * δ₁, q.im * δ₂⟩ by apply Complex.ext <;> simp [v, q, flDiv] <;> ring]
      simpa [q, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDh] using
        norm_mk_mul_le q hu0 h1 h2
    exact (mul_le_mul_of_nonneg_right hstep hDh.le).trans_eq (by field_simp [hDh.ne'])
  have hq : ‖q - N / (D : ℂ)‖ * Dhat ≤ ‖Nhat - N‖ + ‖N / (D : ℂ)‖ * |D - Dhat| := by
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hDhC : (Dhat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDh.ne'
    have hsub : q - N / (D : ℂ) =
        (Nhat - N) / (Dhat : ℂ) + (N / (D : ℂ)) * (((D - Dhat : ℝ) : ℂ) / (Dhat : ℂ)) := by
      dsimp [q]; push_cast; field_simp; ring
    rw [← le_div_iff₀ hDh, hsub]; refine (norm_add_le _ _).trans ?_
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hDh]
    exact le_of_eq (by ring)
  linarith [mul_le_mul_of_nonneg_right (by simpa using norm_add_le (v - q) (q - N / (D : ℂ)))
    hDh.le]
theorem flCDivDen_pos {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ComplexDivRound}
    (hρ : ρ.BoundedBy u) {w : ℂ} (hw : w ≠ 0) : 0 < flCDivDen w ρ := by
  rcases hρ with ⟨_, hs1, hs2, ha, _, _⟩
  have hb := (flSqNorm_bounds hu0 (by linarith) hs1 hs2 ha (a := w.re) (b := w.im)).1
  rw [re_sq_add_im_sq] at hb
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by linarith))
    (sq_pos_of_pos (norm_pos_iff.mpr hw))) hb
/-- Forward error bound for complex floating-point division (`w ≠ 0`, `0 ≤ u ≤ 1 / 16`). -/
theorem norm_flCDiv_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ComplexDivRound}
    (hρ : ρ.BoundedBy u) (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ‖flCDiv z w ρ - z / w‖ ≤ 16 * u * ‖z / w‖ := by
  have hu1 : u ≤ 1 := by linarith
  have hDpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hDenPos : 0 < flCDivDen w ρ := flCDivDen_pos hu0 hu16 hρ hw
  rcases hρ with ⟨hnum, hs1, hs2, ha, hdRe, hdIm⟩
  set N : ℂ := z * star w; set Nhat : ℂ := flCMul z (star w) ρ.num
  set D : ℝ := ‖w‖ ^ 2; set Dhat : ℝ := flCDivDen w ρ
  have hDenBds : (1 - u) ^ 2 * D ≤ Dhat ∧ Dhat ≤ (1 + u) ^ 2 * D := by
    have hb := flSqNorm_bounds hu0 hu1 hs1 hs2 ha (a := w.re) (b := w.im)
    rwa [re_sq_add_im_sq] at hb
  have hNnorm : ‖N‖ = D * ‖z / w‖ := by
    simp only [N, D, norm_mul, norm_star, norm_div]
    have hwnz : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw; field_simp
  have hNerr : ‖Nhat - N‖ ≤ 6 * u * (D * ‖z / w‖) :=
    (norm_flCMul_sub_le hu0 hu1 hnum z (star w)).trans_eq (by rw [← hNnorm]; simp [N, mul_assoc])
  have hNhat_le : ‖Nhat‖ ≤ 2 * (D * ‖z / w‖) := by
    have htri : ‖Nhat‖ ≤ ‖N‖ + ‖Nhat - N‖ := by simpa using norm_add_le N (Nhat - N)
    linarith [mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 by linarith)
      (show 0 ≤ D * ‖z / w‖ by positivity)]
  have hwD : w * star w = (D : ℂ) := by
    rw [RCLike.star_def, RCLike.mul_conj]; dsimp only [D]; norm_cast
  have hm := norm_flDiv_pair_sub_mul_le hu0 hDpos hDenPos hdRe hdIm (N := N) (Nhat := Nhat)
  rw [show N / (D : ℂ) = z / w by rw [← hwD, mul_div_mul_right z w (star_ne_zero.mpr hw)]] at hm
  change ‖flCDiv z w ρ - z / w‖ * Dhat ≤ _ at hm
  have hDerr : |D - Dhat| ≤ 3 * u * D :=
    abs_le.mpr ⟨by nlinarith [hDenBds.2, sq_nonneg u], by nlinarith [hDenBds.1, sq_nonneg u]⟩
  have h11 : (11 / 16 : ℝ) * D ≤ Dhat :=
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) hDpos.le).trans hDenBds.1
  have huN : u * ‖Nhat‖ ≤ 2 * (u * D * ‖z / w‖) :=
    (mul_le_mul_of_nonneg_left hNhat_le hu0).trans_eq (by ring)
  have hNe : ‖Nhat - N‖ ≤ 6 * (u * D * ‖z / w‖) := hNerr.trans_eq (by ring)
  have hDe : ‖z / w‖ * |D - Dhat| ≤ 3 * (u * D * ‖z / w‖) :=
    (mul_le_mul_of_nonneg_left hDerr (norm_nonneg (z / w))).trans_eq (by ring)
  have h11' : 11 * (u * D * ‖z / w‖) ≤ (16 * u * ‖z / w‖) * Dhat := by
    rw [show 11 * (u * D * ‖z / w‖) = (16 * u * ‖z / w‖) * ((11 / 16) * D) by ring]
    exact mul_le_mul_of_nonneg_left h11 (by positivity)
  exact le_of_mul_le_mul_right (by linarith) hDenPos
/-! ### 2. Exact and floating-point $\mathrm{SU}(2)$ plane rotations -/
/-- Standard $2 \times 2$ $\mathrm{SU}(2)$ parameterization from `(c, s)`. -/
noncomputable def su2FromCS (c s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j ↦ if i = 0 then (if j = 0 then c else -s) else (if j = 0 then star s else star c)
@[simp, grind =] theorem su2FromCS_apply_zero_zero (c s : ℂ) : su2FromCS c s 0 0 = c := by rfl
@[simp, grind =] theorem su2FromCS_apply_zero_one (c s : ℂ) : su2FromCS c s 0 1 = -s := by rfl
@[simp, grind =] theorem su2FromCS_apply_one_zero (c s : ℂ) : su2FromCS c s 1 0 = star s := by rfl
@[simp, grind =] theorem su2FromCS_apply_one_one (c s : ℂ) : su2FromCS c s 1 1 = star c := by rfl
@[simp] theorem su2FromCS_one_zero : su2FromCS 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2FromCS]
theorem su2FromCS_map_star (c s : ℂ) :
    (su2FromCS c s).map star = su2FromCS (star c) (star s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2FromCS]
@[simp] theorem su2FromCS_conjTranspose (c s : ℂ) : (su2FromCS c s)ᴴ = su2FromCS (star c) (-s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2FromCS]
private lemma star_mul_add_eq_one {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    star c * c + star s * s = 1 ∧ c * star c + s * star s = 1 :=
  ⟨by rw [RCLike.star_def, RCLike.conj_mul, RCLike.conj_mul]; norm_cast; rw [hcs]; rfl,
   by rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj]; norm_cast; rw [hcs]; rfl⟩
theorem su2FromCS_mem_unitaryGroup {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    su2FromCS c s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; have h1 := (star_mul_add_eq_one hcs).1
  rw [Complex.star_def] at h1; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h1
  · ring
  · ring
  · linear_combination h1
theorem su2FromCS_mem_specialUnitaryGroup {c s : ℂ} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    su2FromCS c s ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [mem_specialUnitaryGroup_iff]; refine ⟨su2FromCS_mem_unitaryGroup hcs, ?_⟩
  rw [det_fin_two]; simpa [sub_neg_eq_add] using (star_mul_add_eq_one hcs).2
theorem map_star_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.unitaryGroup n ℂ) : M.map star ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hM ⊢
  rw [show (M.map star)ᴴ = Mᴴ.map star by ext i j; simp [conjTranspose_apply],
    show Mᴴ.map star * M.map star = (Mᴴ * M).map star by ext i j; simp [Matrix.mul_apply], hM]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
theorem map_star_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M ∈ Matrix.specialUnitaryGroup n ℂ) : M.map star ∈ Matrix.specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff] at hM ⊢; refine ⟨map_star_mem_unitaryGroup hM.1, ?_⟩
  change ((starRingEnd ℂ).mapMatrix M).det = 1; rw [← RingHom.map_det, hM.2, map_one]
private lemma norm_sq_add_pos_of_ne_zero {x : Fin 2 → ℂ} (hx : x ≠ 0) :
    0 < ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  by_contra hle
  have h0 : x 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 1‖, norm_nonneg (x 0)])
  have h1 : x 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x 0‖, norm_nonneg (x 1)])
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
/-- Exact $\mathrm{SU}(2)$ plane rotation eliminating coordinate `0` of `x : Fin 2 → ℂ`. -/
noncomputable def elimRot2 (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x = 0 then su2FromCS 1 0
  else let r : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2); su2FromCS (x 1 / (r : ℂ)) (x 0 / (r : ℂ))
@[simp] theorem elimRot2_zero : elimRot2 0 = 1 := by simp [elimRot2]
theorem elimRot2_mem_specialUnitaryGroup (x : Fin 2 → ℂ) :
    elimRot2 x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold elimRot2; split_ifs with hx
  · exact su2FromCS_mem_specialUnitaryGroup (by norm_num)
  · apply su2FromCS_mem_specialUnitaryGroup; have hpos := norm_sq_add_pos_of_ne_zero hx
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hpos),
      div_pow, ← add_div, Real.sq_sqrt hpos.le, add_comm (‖x 1‖ ^ 2), div_self hpos.ne']
theorem elimRot2_mem_unitaryGroup (x : Fin 2 → ℂ) : elimRot2 x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  specialUnitaryGroup_le_unitaryGroup (elimRot2_mem_specialUnitaryGroup x)
@[simp] theorem elimRot2_mulVec_zero (x : Fin 2 → ℂ) : (elimRot2 x *ᵥ x) 0 = 0 := by
  unfold elimRot2; split_ifs with hx; · subst hx; simp
  simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
@[simp] theorem elimRot2_mulVec_one (x : Fin 2 → ℂ) :
    (elimRot2 x *ᵥ x) 1 = (Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) : ℂ) := by
  unfold elimRot2; split_ifs with hx
  · subst hx; simp
  · have hpos := norm_sq_add_pos_of_ne_zero hx; set r : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hnum : (starRingEnd ℂ) (x 0) * x 0 + (starRingEnd ℂ) (x 1) * x 1 = (r : ℂ) ^ 2 := by
      rw [RCLike.conj_mul, RCLike.conj_mul]; norm_cast
      exact congrArg Complex.ofReal (Real.sq_sqrt hpos.le).symm
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, su2FromCS_apply_one_zero,
      su2FromCS_apply_one_one, star_div₀]
    rw [Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      hnum, sq, mul_div_cancel_right₀ _ hrC]
/-- Rounding-error parameters for computing `flElimRot2`. -/
@[ext] structure ElimRotRound where
  /-- Rounding error of `(x 0).re ^ 2`. -/ sq0Re : ℝ
  /-- Rounding error of `(x 0).im ^ 2`. -/ sq0Im : ℝ
  /-- Rounding error of `(x 1).re ^ 2`. -/ sq1Re : ℝ
  /-- Rounding error of `(x 1).im ^ 2`. -/ sq1Im : ℝ
  /-- Rounding error of `(x 0).re² + (x 0).im²`. -/ add0 : ℝ
  /-- Rounding error of `(x 1).re² + (x 1).im²`. -/ add1 : ℝ
  /-- Rounding error of adding `|x 0|² + |x 1|²`. -/ addSum : ℝ
  /-- Rounding error of `√(|x 0|² + |x 1|²)`. -/ sqrtR : ℝ
  /-- Rounding error of `(x 1).re / r_hat`. -/ divCRe : ℝ
  /-- Rounding error of `(x 1).im / r_hat`. -/ divCIm : ℝ
  /-- Rounding error of `(x 0).re / r_hat`. -/ divSRe : ℝ
  /-- Rounding error of `(x 0).im / r_hat`. -/ divSIm : ℝ
/-- Error bound. -/ def ElimRotRound.BoundedBy (ρ : ElimRotRound) (u : ℝ) : Prop :=
  |ρ.sq0Re| ≤ u ∧ |ρ.sq0Im| ≤ u ∧ |ρ.sq1Re| ≤ u ∧ |ρ.sq1Im| ≤ u ∧ |ρ.add0| ≤ u ∧ |ρ.add1| ≤ u ∧
    |ρ.addSum| ≤ u ∧ |ρ.sqrtR| ≤ u ∧ |ρ.divCRe| ≤ u ∧ |ρ.divCIm| ≤ u ∧
    |ρ.divSRe| ≤ u ∧ |ρ.divSIm| ≤ u
/-- Zero record. -/ def ElimRotRound.zero : ElimRotRound := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Uniform record. -/ def ElimRotRound.uniform (δ : ℝ) : ElimRotRound :=
  ⟨δ, δ, δ, δ, δ, δ, δ, δ, δ, δ, δ, δ⟩
@[simp] theorem ElimRotRound.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    ElimRotRound.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
theorem ElimRotRound.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (ElimRotRound.uniform δ).BoundedBy u := ⟨hδ, hδ, hδ, hδ, hδ, hδ, hδ, hδ, hδ, hδ, hδ, hδ⟩
/-- Radius. -/ noncomputable def flElimRot2Rad (x : Fin 2 → ℂ) (ρ : ElimRotRound) : ℝ :=
  let s0 := FloatingPoint.flAdd (FloatingPoint.flMul (x 0).re (x 0).re ρ.sq0Re)
    (FloatingPoint.flMul (x 0).im (x 0).im ρ.sq0Im) ρ.add0
  let s1 := FloatingPoint.flAdd (FloatingPoint.flMul (x 1).re (x 1).re ρ.sq1Re)
    (FloatingPoint.flMul (x 1).im (x 1).im ρ.sq1Im) ρ.add1
  flSqrt (FloatingPoint.flAdd s0 s1 ρ.addSum) ρ.sqrtR
/-- Floating-point approximation `flElimRot2 x ρ` to `elimRot2 x`. -/
noncomputable def flElimRot2 (x : Fin 2 → ℂ) (ρ : ElimRotRound) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x = 0 then su2FromCS 1 0
  else let rHat := flElimRot2Rad x ρ
    su2FromCS ⟨flDiv (x 1).re rHat ρ.divCRe, flDiv (x 1).im rHat ρ.divCIm⟩
      ⟨flDiv (x 0).re rHat ρ.divSRe, flDiv (x 0).im rHat ρ.divSIm⟩
@[simp] theorem flElimRot2_zero_round (x : Fin 2 → ℂ) :
    flElimRot2 x ElimRotRound.zero = elimRot2 x := by
  unfold flElimRot2 elimRot2; split_ifs with hx; · rfl
  have hdiv (z : ℂ) (r : ℝ) : (⟨flDiv z.re r 0, flDiv z.im r 0⟩ : ℂ) = z / (r : ℂ) := by
    apply Complex.ext <;> simp [flDiv]
  dsimp only; rw [show flElimRot2Rad x ElimRotRound.zero = Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) by
    simp [flElimRot2Rad, ElimRotRound.zero, Complex.sq_norm, Complex.normSq_apply]]
  exact congrArg₂ su2FromCS (hdiv _ _) (hdiv _ _)
private lemma flElimRot2Rad_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ElimRotRound}
    (hρ : ρ.BoundedBy u) (x : Fin 2 → ℂ) :
    (13 / 16) * Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ flElimRot2Rad x ρ ∧
      |Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) - flElimRot2Rad x ρ| ≤
        (7 / 2) * u * Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
  rcases hρ with ⟨h0r, h0i, h1r, h1i, ha0, ha1, has, hsq, _, _, _, _⟩
  have hu1 : u ≤ 1 := hu16.trans (by norm_num); have hu2 : u ^ 2 ≤ u := by nlinarith
  set r : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2); have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  set s0 : ℝ := FloatingPoint.flAdd (FloatingPoint.flMul (x 0).re (x 0).re ρ.sq0Re)
    (FloatingPoint.flMul (x 0).im (x 0).im ρ.sq0Im) ρ.add0
  set s1 : ℝ := FloatingPoint.flAdd (FloatingPoint.flMul (x 1).re (x 1).re ρ.sq1Re)
    (FloatingPoint.flMul (x 1).im (x 1).im ρ.sq1Im) ρ.add1
  set S : ℝ := FloatingPoint.flAdd s0 s1 ρ.addSum
  have hb0 : (1 - u) ^ 2 * ‖x 0‖ ^ 2 ≤ s0 ∧ s0 ≤ (1 + u) ^ 2 * ‖x 0‖ ^ 2 := by
    have h := flSqNorm_bounds hu0 hu1 h0r h0i ha0 (a := (x 0).re) (b := (x 0).im)
    rwa [re_sq_add_im_sq] at h
  have hb1 : (1 - u) ^ 2 * ‖x 1‖ ^ 2 ≤ s1 ∧ s1 ≤ (1 + u) ^ 2 * ‖x 1‖ ^ 2 := by
    have h := flSqNorm_bounds hu0 hu1 h1r h1i ha1 (a := (x 1).re) (b := (x 1).im)
    rwa [re_sq_add_im_sq] at h
  have hS : (1 - u) ^ 2 * (1 - u) * r ^ 2 ≤ S ∧ S ≤ (1 + u) ^ 2 * (1 + u) * r ^ 2 := by
    have h := flAdd_bounds (sq_nonneg (1 - u)) (sq_nonneg (1 + u)) (sq_nonneg ‖x 0‖)
      (sq_nonneg ‖x 1‖) hu1 has hb0 hb1
    rwa [hr2] at h
  have hlo : (1 - 2 * u) * r ≤ Real.sqrt S := by
    have hid : (1 - u) ^ 2 * (1 - u) * r ^ 2 - ((1 - 2 * u) * r) ^ 2 =
        u * r ^ 2 * (1 - u - u ^ 2) := by ring
    have h0 := mul_nonneg (mul_nonneg hu0 (sq_nonneg r)) (show 0 ≤ 1 - u - u ^ 2 by linarith)
    have hle : ((1 - 2 * u) * r) ^ 2 ≤ S := by linarith [hS.1]
    rw [← Real.sqrt_sq (mul_nonneg (by linarith) hr0)]; exact Real.sqrt_le_sqrt hle
  have hhi : Real.sqrt S ≤ (1 + 2 * u) * r := by
    have hid : ((1 + 2 * u) * r) ^ 2 - (1 + u) ^ 2 * (1 + u) * r ^ 2 =
        u * r ^ 2 * (1 + u - u ^ 2) := by ring
    have h0 := mul_nonneg (mul_nonneg hu0 (sq_nonneg r)) (show 0 ≤ 1 + u - u ^ 2 by linarith)
    have hle : S ≤ ((1 + 2 * u) * r) ^ 2 := by linarith [hS.2]
    rw [← Real.sqrt_sq (mul_nonneg (by linarith) hr0)]; exact Real.sqrt_le_sqrt hle
  have hsq_b := abs_le.mp hsq
  have hrLo : (1 - 2 * u) * (1 - u) * r ≤ flElimRot2Rad x ρ := by
    change _ ≤ Real.sqrt S * (1 + ρ.sqrtR); rw [mul_right_comm]
    exact mul_le_mul hlo (by linarith) (by linarith) (Real.sqrt_nonneg S)
  have hrHi : flElimRot2Rad x ρ ≤ (1 + 2 * u) * (1 + u) * r := by
    change Real.sqrt S * (1 + ρ.sqrtR) ≤ _; rw [mul_right_comm]
    exact mul_le_mul hhi (by linarith) (by linarith) (mul_nonneg (by linarith) hr0)
  have hp13 : (13 / 16 : ℝ) * r ≤ (1 - 2 * u) * (1 - u) * r :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) hr0
  have hpHi : (1 + 2 * u) * (1 + u) * r - r ≤ (7 / 2) * u * r := by
    rw [show (1 + 2 * u) * (1 + u) * r - r = ((1 + 2 * u) * (1 + u) - 1) * r by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr0
  have hpLo : r - (1 - 2 * u) * (1 - u) * r ≤ (7 / 2) * u * r := by
    rw [show r - (1 - 2 * u) * (1 - u) * r = (1 - (1 - 2 * u) * (1 - u)) * r by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr0
  exact ⟨hp13.trans hrLo, abs_le.mpr ⟨by linarith, by linarith⟩⟩
theorem flElimRot2Rad_pos {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ElimRotRound}
    (hρ : ρ.BoundedBy u) {x : Fin 2 → ℂ} (hx : x ≠ 0) : 0 < flElimRot2Rad x ρ :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (norm_sq_add_pos_of_ne_zero hx)))
    (flElimRot2Rad_bounds hu0 hu16 hρ x).1
private lemma sq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    show (∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ)) = ∑ i, ∑ j, ‖A i j‖ ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Real.rpow_two _,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
private lemma flDiv_cpx_rad_err {r rHat δ₁ δ₂ u : ℝ} (hu0 : 0 ≤ u) (hr : 0 < r)
    (h13 : (13 / 16) * r ≤ rHat) (hrErr : |r - rHat| ≤ (7 / 2) * u * r)
    (h1 : |δ₁| ≤ u) (h2 : |δ₂| ≤ u) (z : ℂ) :
    ‖(⟨flDiv z.re rHat δ₁, flDiv z.im rHat δ₂⟩ : ℂ) - z / (r : ℂ)‖ ≤
      (72 / 13) * u * (‖z‖ / r) := by
  have hrHat : 0 < rHat := lt_of_lt_of_le (by positivity) h13
  have hm := norm_flDiv_pair_sub_mul_le hu0 hr hrHat h1 h2 (N := z) (Nhat := z)
  simp only [sub_self, norm_zero, add_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at hm
  have h9 : u * ‖z‖ + ‖z‖ / r * |r - rHat| ≤ ((72 / 13) * u * (‖z‖ / r)) * ((13 / 16) * r) := by
    have := mul_le_mul_of_nonneg_left hrErr (show 0 ≤ ‖z‖ / r by positivity)
    have hzr : ‖z‖ / r * ((7 / 2) * u * r) = (7 / 2) * u * ‖z‖ := by field_simp [hr.ne']
    have h72 : (9 / 2) * u * ‖z‖ = ((72 / 13) * u * (‖z‖ / r)) * ((13 / 16) * r) := by
      field_simp [hr.ne']; ring
    linarith
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left h13 (norm_nonneg _)).trans (hm.trans h9)) (by positivity)
/-- Forward Frobenius-norm error bound for `flElimRot2`: `‖flElimRot2 x ρ - elimRot2 x‖ ≤ 8 * u`. -/
theorem norm_flElimRot2_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ElimRotRound}
    (hρ : ρ.BoundedBy u) (x : Fin 2 → ℂ) : ‖flElimRot2 x ρ - elimRot2 x‖ ≤ 8 * u := by
  unfold flElimRot2 elimRot2; split_ifs with hx
  · rw [sub_self, norm_zero]; positivity
  · have hpos := norm_sq_add_pos_of_ne_zero hx; set r : ℝ := Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos; have hb := flElimRot2Rad_bounds hu0 hu16 hρ x
    rcases hρ with ⟨_, _, _, _, _, _, _, _, hd1, hd2, hd3, hd4⟩
    have hc := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (flDiv_cpx_rad_err hu0 hr hb.1 hb.2 hd1 hd2 (x 1))
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (flDiv_cpx_rad_err hu0 hr hb.1 hb.2 hd3 hd4 (x 0))
    have hneg (a b : ℂ) : ‖-a - -b‖ = ‖a - b‖ := by rw [show -a - -b = -(a - b) by ring, norm_neg]
    have hcomb : ((72 / 13) * u * (‖x 1‖ / r)) ^ 2 + ((72 / 13) * u * (‖x 0‖ / r)) ^ 2 =
        (72 / 13) ^ 2 * u ^ 2 := by
      rw [show ((72 / 13) * u * (‖x 1‖ / r)) ^ 2 + ((72 / 13) * u * (‖x 0‖ / r)) ^ 2 =
        (72 / 13) ^ 2 * u ^ 2 * ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) / r ^ 2) by ring,
        ← Real.sq_sqrt hpos.le, div_self (pow_ne_zero 2 hr.ne'), mul_one]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), sq_frobenius_norm]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, su2FromCS_apply_zero_zero,
      su2FromCS_apply_zero_one, su2FromCS_apply_one_zero, su2FromCS_apply_one_one, hneg,
      ← star_sub, norm_star]
    nlinarith [sq_nonneg u]
/-- Combined denominator-positivity and Frobenius forward error bound for `flElimRot2`. -/
theorem lem_su2 {u : ℝ} (hu0 : 0 ≤ u) (hu16 : u ≤ 1 / 16) {ρ : ElimRotRound}
    (hρ : ρ.BoundedBy u) (x : Fin 2 → ℂ) :
    (x ≠ 0 → 0 < flElimRot2Rad x ρ) ∧ ‖flElimRot2 x ρ - elimRot2 x‖ ≤ 8 * u :=
  ⟨fun hx ↦ flElimRot2Rad_pos hu0 hu16 hρ hx, norm_flElimRot2_sub_le hu0 hu16 hρ x⟩
/-- Rounding-error parameters for a $2 \times 2$ complex floating-point matrix-vector product. -/
@[ext] structure MatVec2Round where
  /-- Rounding errors of `Qhat 0 0 * x 0`. -/ m00 : ComplexMulRound
  /-- Rounding errors of `Qhat 0 1 * x 1`. -/ m01 : ComplexMulRound
  /-- Rounding errors of `Qhat 1 0 * x 0`. -/ m10 : ComplexMulRound
  /-- Rounding errors of `Qhat 1 1 * x 1`. -/ m11 : ComplexMulRound
  /-- Rounding errors of row `0` sum. -/ a0 : ComplexAddRound
  /-- Rounding errors of row `1` sum. -/ a1 : ComplexAddRound
/-- Error bound. -/ def MatVec2Round.BoundedBy (ρ : MatVec2Round) (u : ℝ) : Prop :=
  ρ.m00.BoundedBy u ∧ ρ.m01.BoundedBy u ∧ ρ.m10.BoundedBy u ∧ ρ.m11.BoundedBy u ∧
    ρ.a0.BoundedBy u ∧ ρ.a1.BoundedBy u
/-- Zero record. -/ def MatVec2Round.zero : MatVec2Round :=
  ⟨ComplexMulRound.zero, ComplexMulRound.zero, ComplexMulRound.zero, ComplexMulRound.zero,
    ComplexAddRound.zero, ComplexAddRound.zero⟩
/-- Uniform record. -/ def MatVec2Round.uniform (δ : ℝ) : MatVec2Round :=
  ⟨ComplexMulRound.uniform δ, ComplexMulRound.uniform δ, ComplexMulRound.uniform δ,
    ComplexMulRound.uniform δ, ComplexAddRound.uniform δ, ComplexAddRound.uniform δ⟩
@[simp] theorem MatVec2Round.boundedBy_zero {u : ℝ} (hu : 0 ≤ u) :
    MatVec2Round.zero.BoundedBy u := by simp [BoundedBy, zero, hu]
theorem MatVec2Round.boundedBy_uniform {δ u : ℝ} (hδ : |δ| ≤ u) :
    (MatVec2Round.uniform δ).BoundedBy u :=
  ⟨ComplexMulRound.boundedBy_uniform hδ, ComplexMulRound.boundedBy_uniform hδ,
    ComplexMulRound.boundedBy_uniform hδ, ComplexMulRound.boundedBy_uniform hδ,
    ComplexAddRound.boundedBy_uniform hδ, ComplexAddRound.boundedBy_uniform hδ⟩
/-- Matrix-vector product `fl(Qhat *ᵥ x)`. -/
def flMatVec2 (Qhat : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) (ρ : MatVec2Round) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then flCAdd (flCMul (Qhat 0 0) (x 0) ρ.m00) (flCMul (Qhat 0 1) (x 1) ρ.m01) ρ.a0
    else flCAdd (flCMul (Qhat 1 0) (x 0) ρ.m10) (flCMul (Qhat 1 1) (x 1) ρ.m11) ρ.a1
@[simp] theorem flMatVec2_zero_round (Qhat : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    flMatVec2 Qhat x MatVec2Round.zero = Qhat *ᵥ x := by
  ext i; fin_cases i <;> simp [flMatVec2, MatVec2Round.zero, mulVec, dotProduct, Fin.sum_univ_two]
private lemma norm_toLp_mulVec_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (x : n → ℂ) : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← frobenius_norm_replicateCol (ι := Unit), ← frobenius_norm_replicateCol (ι := Unit) x,
    show replicateCol Unit (A *ᵥ x) = A * replicateCol Unit x by
      ext i ⟨⟩; simp [mulVec, dotProduct, Matrix.mul_apply]]
  exact frobenius_norm_mul A (replicateCol Unit x)
private lemma frobenius_norm_of_mem_unitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖M‖ = Real.sqrt 2 := by
  have hMM : Mᴴ * M = 1 := by rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at hM
  have hconj (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]
  have h00 := congrArg Complex.re (congrFun (congrFun hMM 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hMM 1) 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.add_re, hconj,
    Matrix.one_apply_eq, Complex.one_re] at h00 h11
  have hsq : ‖M‖ ^ 2 = 2 := by rw [sq_frobenius_norm]; simp only [Fin.sum_univ_two]; linarith
  rw [← sq_eq_sq₀ (norm_nonneg M) (Real.sqrt_nonneg 2), hsq, Real.sq_sqrt (by norm_num)]
private lemma row_flMatVec2_err (q0 q1 x0 x1 : ℂ) {m0 m1 : ComplexMulRound} {a : ComplexAddRound}
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hm0 : m0.BoundedBy u) (hm1 : m1.BoundedBy u)
    (ha : a.BoundedBy u) :
    ‖flCAdd (flCMul q0 x0 m0) (flCMul q1 x1 m1) a - (q0 * x0 + q1 * x1)‖ ^ 2 ≤
      (13 * u) ^ 2 * ((‖q0‖ ^ 2 + ‖q1‖ ^ 2) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2)) := by
  set p0 := flCMul q0 x0 m0; set p1 := flCMul q1 x1 m1; set S : ℝ := ‖q0‖ * ‖x0‖ + ‖q1‖ * ‖x1‖
  set e : ℂ := (p0 - q0 * x0) + (p1 - q1 * x1)
  have he : ‖e‖ ≤ 6 * u * S := (norm_add_le _ _).trans
    (by linarith [norm_flCMul_sub_le hu0 hu1 hm0 q0 x0, norm_flCMul_sub_le hu0 hu1 hm1 q1 x1])
  have hsum_p : ‖p0 + p1‖ ≤ 7 * S := by
    rw [show p0 + p1 = (q0 * x0 + q1 * x1) + e by dsimp [e]; ring]
    have hqx : ‖q0 * x0 + q1 * x1‖ ≤ S := by
      simpa [S, norm_mul] using norm_add_le (q0 * x0) (q1 * x1)
    linarith [norm_add_le (q0 * x0 + q1 * x1) e,
      mul_le_mul_of_nonneg_right (show 6 * u ≤ 6 by linarith) (show 0 ≤ S by positivity)]
  have htot : ‖flCAdd p0 p1 a - (q0 * x0 + q1 * x1)‖ ≤ 13 * u * S := by
    rw [show flCAdd p0 p1 a - (q0 * x0 + q1 * x1) = (flCAdd p0 p1 a - (p0 + p1)) + e by
      dsimp [e]; ring]
    linarith [norm_add_le (flCAdd p0 p1 a - (p0 + p1)) e, norm_flCAdd_sub_le hu0 ha p0 p1,
      mul_le_mul_of_nonneg_left hsum_p hu0]
  have hcs : S ^ 2 ≤ (‖q0‖ ^ 2 + ‖q1‖ ^ 2) * (‖x0‖ ^ 2 + ‖x1‖ ^ 2) := by
    dsimp [S]; nlinarith [sq_nonneg (‖q0‖ * ‖x1‖ - ‖q1‖ * ‖x0‖)]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htot).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg (13 * u)))
/-- Rounding-only Euclidean error bound for $2 \times 2$ floating-point matrix-vector products. -/
theorem norm_flMatVec2_sub_mulVec_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {ρ : MatVec2Round}
    (hρ : ρ.BoundedBy u) (Qhat : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (flMatVec2 Qhat x ρ - Qhat *ᵥ x)‖ ≤ 13 * ‖Qhat‖ * ‖WithLp.toLp 2 x‖ * u := by
  rcases hρ with ⟨hm00, hm01, hm10, hm11, ha0, ha1⟩
  have hcomb : (13 * u) ^ 2 * ((‖Qhat 0 0‖ ^ 2 + ‖Qhat 0 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) +
      (13 * u) ^ 2 * ((‖Qhat 1 0‖ ^ 2 + ‖Qhat 1 1‖ ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)) =
      (13 * ‖Qhat‖ * ‖WithLp.toLp 2 x‖ * u) ^ 2 := by
    rw [show (13 * ‖Qhat‖ * ‖WithLp.toLp 2 x‖ * u) ^ 2 =
        (13 * u) ^ 2 * ‖Qhat‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 by ring,
      sq_frobenius_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two]; ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply]
  have hr0 : flMatVec2 Qhat x ρ 0 - (Qhat *ᵥ x) 0 =
      flCAdd (flCMul (Qhat 0 0) (x 0) ρ.m00) (flCMul (Qhat 0 1) (x 1) ρ.m01) ρ.a0 -
        (Qhat 0 0 * x 0 + Qhat 0 1 * x 1) := by simp [flMatVec2, mulVec, dotProduct]
  have hr1 : flMatVec2 Qhat x ρ 1 - (Qhat *ᵥ x) 1 =
      flCAdd (flCMul (Qhat 1 0) (x 0) ρ.m10) (flCMul (Qhat 1 1) (x 1) ρ.m11) ρ.a1 -
        (Qhat 1 0 * x 0 + Qhat 1 1 * x 1) := by simp [flMatVec2, mulVec, dotProduct]
  rw [hr0, hr1]
  linarith [row_flMatVec2_err (Qhat 0 0) (Qhat 0 1) (x 0) (x 1) hu0 hu1 hm00 hm01 ha0,
    row_flMatVec2_err (Qhat 1 0) (Qhat 1 1) (x 0) (x 1) hu0 hu1 hm10 hm11 ha1]
section LemRot
variable {Q Qhat : Matrix (Fin 2) (Fin 2) ℂ} {cQ u : ℝ} {ρ : MatVec2Round}
/-- Forward error bound for applying an approximate $\mathrm{SU}(2)$ plane rotation `Qhat`. -/
theorem lem_rot (hQ : Q ∈ specialUnitaryGroup (Fin 2) ℂ) (hcQ : 0 ≤ cQ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hQerr : ‖Qhat - Q‖ ≤ cQ * u) (x : Fin 2 → ℂ) (hρ : ρ.BoundedBy u) :
    ‖WithLp.toLp 2 (flMatVec2 Qhat x ρ - Q *ᵥ x)‖ ≤
      (cQ + 20 * (1 + cQ)) * ‖WithLp.toLp 2 x‖ * u := by
  have hQnorm := frobenius_norm_of_mem_unitaryGroup (specialUnitaryGroup_le_unitaryGroup hQ)
  have htri : ‖Qhat‖ ≤ ‖Q‖ + ‖Qhat - Q‖ := by simpa using norm_add_le Q (Qhat - Q)
  have hsqrt2 : 13 * Real.sqrt 2 ≤ 20 := by
    rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h13 : 13 * ‖Qhat‖ ≤ 20 * (1 + cQ) := by rw [hQnorm] at htri; nlinarith
  have hexact : ‖WithLp.toLp 2 ((Qhat - Q) *ᵥ x)‖ ≤ cQ * ‖WithLp.toLp 2 x‖ * u :=
    (norm_toLp_mulVec_le (Qhat - Q) x).trans
      ((mul_le_mul_of_nonneg_right hQerr (norm_nonneg _)).trans_eq (by ring))
  rw [show WithLp.toLp 2 (flMatVec2 Qhat x ρ - Q *ᵥ x) =
      WithLp.toLp 2 (flMatVec2 Qhat x ρ - Qhat *ᵥ x) + WithLp.toLp 2 ((Qhat - Q) *ᵥ x) by
    ext i; simp [sub_mulVec]]
  linarith [norm_add_le (WithLp.toLp 2 (flMatVec2 Qhat x ρ - Qhat *ᵥ x))
      (WithLp.toLp 2 ((Qhat - Q) *ᵥ x)), norm_flMatVec2_sub_mulVec_le hu0 hu1 hρ Qhat x,
    mul_le_mul_of_nonneg_right h13 (show 0 ≤ ‖WithLp.toLp 2 x‖ * u by positivity)]
private lemma norm_apply_le_toLp (v : Fin 2 → ℂ) (i : Fin 2) : ‖v i‖ ≤ ‖WithLp.toLp 2 v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp [Fin.sum_univ_two]
theorem lem_rot_apply (hQ : Q ∈ specialUnitaryGroup (Fin 2) ℂ) (hcQ : 0 ≤ cQ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hQerr : ‖Qhat - Q‖ ≤ cQ * u) (x : Fin 2 → ℂ) (hρ : ρ.BoundedBy u) (i : Fin 2) :
    ‖flMatVec2 Qhat x ρ i - (Q *ᵥ x) i‖ ≤ (cQ + 20 * (1 + cQ)) * ‖WithLp.toLp 2 x‖ * u :=
  (norm_apply_le_toLp (flMatVec2 Qhat x ρ - Q *ᵥ x) i).trans (lem_rot hQ hcQ hu0 hu1 hQerr x hρ)
theorem lem_rot_map_star (hQ : Q ∈ specialUnitaryGroup (Fin 2) ℂ) (hcQ : 0 ≤ cQ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hQerr : ‖Qhat - Q‖ ≤ cQ * u) (x : Fin 2 → ℂ) (hρ : ρ.BoundedBy u) :
    ‖WithLp.toLp 2 (flMatVec2 (Qhat.map star) x ρ - Q.map star *ᵥ x)‖ ≤
      (cQ + 20 * (1 + cQ)) * ‖WithLp.toLp 2 x‖ * u :=
  lem_rot (map_star_mem_specialUnitaryGroup hQ) hcQ hu0 hu1 (by
    rwa [show Qhat.map star - Q.map star = (Qhat - Q).map star by ext i j; simp,
      frobenius_norm_map_eq _ star norm_star]) x hρ
theorem lem_rot_map_star_apply (hQ : Q ∈ specialUnitaryGroup (Fin 2) ℂ) (hcQ : 0 ≤ cQ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hQerr : ‖Qhat - Q‖ ≤ cQ * u) (x : Fin 2 → ℂ)
    (hρ : ρ.BoundedBy u) (i : Fin 2) :
    ‖flMatVec2 (Qhat.map star) x ρ i - (Q.map star *ᵥ x) i‖ ≤
      (cQ + 20 * (1 + cQ)) * ‖WithLp.toLp 2 x‖ * u :=
  (norm_apply_le_toLp (flMatVec2 (Qhat.map star) x ρ - Q.map star *ᵥ x) i).trans
    (lem_rot_map_star hQ hcQ hu0 hu1 hQerr x hρ)
end LemRot
/-! ### 3. Adjacent plane embedding `planeEmbed` and sweep product `planeSweepProd` -/
section PlaneEmbed
variable {n : ℕ} (k : Fin (n - 1)) (M M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ)
  (B : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
/-- Embeds a $2 \times 2$ complex matrix `M` into the adjacent `(k, k + 1)` principal block. -/
def planeEmbed : Matrix (Fin n) (Fin n) ℂ :=
  let k₀ : Fin n := ⟨k.1, by omega⟩; let k₁ : Fin n := ⟨k.1 + 1, by omega⟩
  of fun i j ↦ if i = k₀ then if j = k₀ then M 0 0 else if j = k₁ then M 0 1 else 0
    else if i = k₁ then if j = k₀ then M 1 0 else if j = k₁ then M 1 1 else 0
    else if i = j then 1 else 0
theorem planeEmbed_def : planeEmbed k M = of fun i j ↦
    if i = ⟨k.1, by omega⟩ then
      if j = ⟨k.1, by omega⟩ then M 0 0 else if j = ⟨k.1 + 1, by omega⟩ then M 0 1 else 0
    else if i = ⟨k.1 + 1, by omega⟩ then
      if j = ⟨k.1, by omega⟩ then M 1 0 else if j = ⟨k.1 + 1, by omega⟩ then M 1 1 else 0
    else if i = j then 1 else 0 := by rfl
@[simp, grind =] theorem planeEmbed_apply_of_ne_row {i : Fin n} (hi0 : i ≠ ⟨k.1, by omega⟩)
    (hi1 : i ≠ ⟨k.1 + 1, by omega⟩) (j : Fin n) :
    planeEmbed k M i j = if i = j then 1 else 0 := by simp [planeEmbed, hi0, hi1]
@[simp, grind =] theorem planeEmbed_apply_of_ne_col (i : Fin n) {j : Fin n}
    (hj0 : j ≠ ⟨k.1, by omega⟩) (hj1 : j ≠ ⟨k.1 + 1, by omega⟩) :
    planeEmbed k M i j = if i = j then 1 else 0 := by
  by_cases hi0 : i = ⟨k.1, by omega⟩; · subst hi0; simp [planeEmbed, hj0, hj1, Ne.symm hj0]
  by_cases hi1 : i = ⟨k.1 + 1, by omega⟩; · subst hi1; simp [planeEmbed, hi0, hj0, hj1, Ne.symm hj1]
  simp [planeEmbed, hi0, hi1]
@[simp] theorem planeEmbed_one : planeEmbed k 1 = 1 := by
  ext i j; simp only [planeEmbed, of_apply, Matrix.one_apply]; split_ifs <;> first | rfl | omega
@[simp] theorem planeEmbed_conjTranspose : (planeEmbed k M)ᴴ = planeEmbed k Mᴴ := by
  ext i j; by_cases hi0 : i = ⟨k.1, by omega⟩
  · subst hi0
    by_cases hj0 : j = ⟨k.1, by omega⟩; · subst hj0; simp [planeEmbed]
    by_cases hj1 : j = ⟨k.1 + 1, by omega⟩; · subst hj1; simp [planeEmbed, Fin.ext_iff]
    simp [planeEmbed, hj0, hj1]
  by_cases hi1 : i = ⟨k.1 + 1, by omega⟩
  · subst hi1
    by_cases hj0 : j = ⟨k.1, by omega⟩; · subst hj0; simp [planeEmbed, Fin.ext_iff]
    by_cases hj1 : j = ⟨k.1 + 1, by omega⟩; · subst hj1; simp [planeEmbed, Fin.ext_iff]
    simp [planeEmbed, hi0, hj0, hj1]
  by_cases hj0 : j = ⟨k.1, by omega⟩; · subst hj0; simp [planeEmbed, hi0, hi1]
  by_cases hj1 : j = ⟨k.1 + 1, by omega⟩; · subst hj1; simp [planeEmbed, hi0, hi1]
  simp [planeEmbed, hi0, hi1, hj0, hj1, eq_comm]
private lemma sum_fin_pair (f : Fin n → ℂ)
    (hf : ∀ l : Fin n, l ≠ ⟨k.1, by omega⟩ → l ≠ ⟨k.1 + 1, by omega⟩ → f l = 0) :
    ∑ l : Fin n, f l = f ⟨k.1, by omega⟩ + f ⟨k.1 + 1, by omega⟩ := by
  let k₀ : Fin n := ⟨k.1, by omega⟩; let k₁ : Fin n := ⟨k.1 + 1, by omega⟩
  rw [show ∑ l : Fin n, f l = ∑ l ∈ ({k₀, k₁} : Finset (Fin n)), f l from
    (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl; exact hf l hl.1 hl.2).symm,
    Finset.sum_pair (by simp [k₀, k₁, Fin.ext_iff])]
theorem planeEmbed_mul_apply_k0 (j : Fin n) : (planeEmbed k M * B) ⟨k.1, by omega⟩ j =
    (M *ᵥ ![B ⟨k.1, by omega⟩ j, B ⟨k.1 + 1, by omega⟩ j]) 0 := by
  rw [Matrix.mul_apply, sum_fin_pair k]
  · simp [planeEmbed, Fin.ext_iff, mulVec, dotProduct, Fin.sum_univ_two]
  · intro l hl0 hl1; rw [planeEmbed_apply_of_ne_col k M _ hl0 hl1,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl0, zero_mul]
theorem planeEmbed_mul_apply_k1 (j : Fin n) : (planeEmbed k M * B) ⟨k.1 + 1, by omega⟩ j =
    (M *ᵥ ![B ⟨k.1, by omega⟩ j, B ⟨k.1 + 1, by omega⟩ j]) 1 := by
  rw [Matrix.mul_apply, sum_fin_pair k]
  · simp [planeEmbed, Fin.ext_iff, mulVec, dotProduct, Fin.sum_univ_two]
  · intro l hl0 hl1; rw [planeEmbed_apply_of_ne_col k M _ hl0 hl1,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl1, zero_mul]
theorem planeEmbed_mul_apply_of_ne {i : Fin n} (hi0 : i ≠ ⟨k.1, by omega⟩)
    (hi1 : i ≠ ⟨k.1 + 1, by omega⟩) (j : Fin n) : (planeEmbed k M * B) i j = B i j := by
  have hc (l : Fin n) : planeEmbed k M i l * B l j = if i = l then B l j else 0 := by
    rw [planeEmbed_apply_of_ne_row k M hi0 hi1 l]; split_ifs <;> simp
  rw [Matrix.mul_apply]; simp_rw [hc]; simp
private lemma planeEmbed_mul_row (r : Fin 2) (j : Fin n) :
    (M₁ *ᵥ ![planeEmbed k M₂ ⟨k.1, by omega⟩ j, planeEmbed k M₂ ⟨k.1 + 1, by omega⟩ j]) r =
      if j = ⟨k.1, by omega⟩ then (M₁ * M₂) r 0
      else if j = ⟨k.1 + 1, by omega⟩ then (M₁ * M₂) r 1 else 0 := by
  by_cases hj0 : j = ⟨k.1, by omega⟩
  · subst hj0; fin_cases r <;>
      simp [planeEmbed, Fin.ext_iff, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  by_cases hj1 : j = ⟨k.1 + 1, by omega⟩
  · subst hj1; fin_cases r <;>
      simp [planeEmbed, Fin.ext_iff, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  fin_cases r <;> simp [hj0, hj1, Ne.symm hj0, Ne.symm hj1, mulVec, dotProduct, Fin.sum_univ_two]
/-- `planeEmbed k` preserves matrix multiplication. -/
theorem planeEmbed_mul : planeEmbed k (M₁ * M₂) = planeEmbed k M₁ * planeEmbed k M₂ := by
  ext i j; by_cases hi0 : i = ⟨k.1, by omega⟩
  · subst hi0; rw [planeEmbed_mul_apply_k0, planeEmbed_mul_row]; simp [planeEmbed]
  by_cases hi1 : i = ⟨k.1 + 1, by omega⟩
  · subst hi1; rw [planeEmbed_mul_apply_k1, planeEmbed_mul_row]; simp [planeEmbed, hi0]
  rw [planeEmbed_mul_apply_of_ne k M₁ _ hi0 hi1, planeEmbed_apply_of_ne_row k _ hi0 hi1,
    planeEmbed_apply_of_ne_row k _ hi0 hi1]
theorem planeEmbed_mulVec_k0 : (planeEmbed k M *ᵥ v) ⟨k.1, by omega⟩ =
    (M *ᵥ ![v ⟨k.1, by omega⟩, v ⟨k.1 + 1, by omega⟩]) 0 := by
  simpa [mulVec, dotProduct, Matrix.mul_apply] using
    planeEmbed_mul_apply_k0 k M (of fun i (_ : Fin n) ↦ v i) ⟨k.1, by omega⟩
theorem planeEmbed_mulVec_k1 : (planeEmbed k M *ᵥ v) ⟨k.1 + 1, by omega⟩ =
    (M *ᵥ ![v ⟨k.1, by omega⟩, v ⟨k.1 + 1, by omega⟩]) 1 := by
  simpa [mulVec, dotProduct, Matrix.mul_apply] using
    planeEmbed_mul_apply_k1 k M (of fun i (_ : Fin n) ↦ v i) ⟨k.1, by omega⟩
theorem planeEmbed_mulVec_of_ne {i : Fin n} (hi0 : i ≠ ⟨k.1, by omega⟩)
    (hi1 : i ≠ ⟨k.1 + 1, by omega⟩) : (planeEmbed k M *ᵥ v) i = v i := by
  simpa [mulVec, dotProduct, Matrix.mul_apply] using
    planeEmbed_mul_apply_of_ne k M (of fun r (_ : Fin n) ↦ v r) hi0 hi1 ⟨k.1, by omega⟩
private lemma mul_planeEmbed_ct_eq (i j : Fin n) :
    (B * (planeEmbed k M)ᴴ) i j = star ((planeEmbed k M * Bᴴ) j i) := by
  change _ = (planeEmbed k M * Bᴴ)ᴴ i j; rw [conjTranspose_mul, conjTranspose_conjTranspose]
theorem mul_planeEmbed_conjTranspose_apply_k0 (i : Fin n) :
    (B * (planeEmbed k M)ᴴ) i ⟨k.1, by omega⟩ =
      ((M.map star) *ᵥ ![B i ⟨k.1, by omega⟩, B i ⟨k.1 + 1, by omega⟩]) 0 := by
  rw [mul_planeEmbed_ct_eq, planeEmbed_mul_apply_k0]
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
theorem mul_planeEmbed_conjTranspose_apply_k1 (i : Fin n) :
    (B * (planeEmbed k M)ᴴ) i ⟨k.1 + 1, by omega⟩ =
      ((M.map star) *ᵥ ![B i ⟨k.1, by omega⟩, B i ⟨k.1 + 1, by omega⟩]) 1 := by
  rw [mul_planeEmbed_ct_eq, planeEmbed_mul_apply_k1]
  simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
theorem mul_planeEmbed_conjTranspose_apply_of_ne (i : Fin n) {j : Fin n}
    (hj0 : j ≠ ⟨k.1, by omega⟩) (hj1 : j ≠ ⟨k.1 + 1, by omega⟩) :
    (B * (planeEmbed k M)ᴴ) i j = B i j := by
  rw [mul_planeEmbed_ct_eq, planeEmbed_mul_apply_of_ne k M Bᴴ hj0 hj1]; simp
theorem planeEmbed_su2FromCS_eq_givensMatrix (c s : ℂ) : planeEmbed k (su2FromCS c s) =
    givensMatrix ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ c (-s) := by
  rw [planeEmbed_def, givensMatrix_def]; ext i j; simp
/-- `planeEmbed k` preserves `Matrix.unitaryGroup`. -/
theorem planeEmbed_mem_unitaryGroup {M' : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M' ∈ unitaryGroup (Fin 2) ℂ) : planeEmbed k M' ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hM ⊢
  rw [planeEmbed_conjTranspose, ← planeEmbed_mul, hM, planeEmbed_one]
end PlaneEmbed
section PlaneSweep
variable {n : ℕ} (Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ)
/-- Full sweep product $U = U_2 U_3 \cdots U_n$ of $n - 1$ adjacent-plane transformations. -/
def planeSweepProd : Matrix (Fin n) (Fin n) ℂ := (List.ofFn fun k ↦ planeEmbed k (Q k)).prod
theorem planeSweepProd_def : planeSweepProd Q = (List.ofFn fun k ↦ planeEmbed k (Q k)).prod := by
  rfl
/-- Partial suffix sweep product $U_s \cdots U_n$ starting at 0-indexed plane index `s : ℕ`. -/
def planeSweepSuffix (s : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ((List.ofFn fun k ↦ planeEmbed k (Q k)).drop s).prod
@[simp] theorem planeSweepSuffix_zero : planeSweepSuffix Q 0 = planeSweepProd Q := by rfl
theorem planeSweepSuffix_of_ge {s : ℕ} (hs : n - 1 ≤ s) : planeSweepSuffix Q s = 1 := by
  unfold planeSweepSuffix; rw [List.drop_of_length_le (by simpa using hs), List.prod_nil]
theorem planeSweepSuffix_step (k : Fin (n - 1)) :
    planeSweepSuffix Q k.1 = planeEmbed k (Q k) * planeSweepSuffix Q (k.1 + 1) := by
  unfold planeSweepSuffix; set L := List.ofFn fun j ↦ planeEmbed j (Q j)
  have hk : k.1 < L.length := by simp [L]
  rw [List.drop_eq_getElem_cons hk, List.prod_cons]; simp [L]
end PlaneSweep
theorem planeSweepSuffix_mem_unitaryGroup {n : ℕ} {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ unitaryGroup (Fin 2) ℂ) (s : ℕ) :
    planeSweepSuffix Q s ∈ unitaryGroup (Fin n) ℂ := by
  refine Submonoid.list_prod_mem _ fun A hA ↦ ?_
  rcases List.mem_ofFn.mp (List.mem_of_mem_drop hA) with ⟨k, rfl⟩
  exact planeEmbed_mem_unitaryGroup k (hQ k)
/-- `planeSweepProd Q` is unitary whenever every `Q k` is unitary. -/
theorem planeSweepProd_mem_unitaryGroup {n : ℕ} {Q : Fin (n - 1) → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : ∀ k, Q k ∈ unitaryGroup (Fin 2) ℂ) : planeSweepProd Q ∈ unitaryGroup (Fin n) ℂ :=
  planeSweepSuffix_mem_unitaryGroup hQ 0
end Papers.arxiv_2102_12186
