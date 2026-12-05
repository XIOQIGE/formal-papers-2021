module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireFunction.TijdemanZeroBound
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.Oscillation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero Concentration, IVT Sign-Change Bounds, and Gaussian Total Positivity Bridges

This module provides the paper-specific bridges connecting `arXiv:2109.01566v1` to the canonical
zero-counting, sign-change, Rolle, Karlin oscillation, Gaussian total-positivity, and Tijdeman
machinery in `PaperLib.Analysis.TotalPositivity.{Basic,Oscillation}` and
`PaperLib.Analysis.Complex.EntireFunction.TijdemanZeroBound`, under standard Lean axioms.

## Main declarations

* Zero concentration and Rolle/complex-disk bridges on canonical `Real.zeroCountOn`:
  - `Papers.arxiv_2109_01566.zeroCountOn_eq_of_forall_sdiff_ne_zero`
  - `Papers.arxiv_2109_01566.zeroCountOn_univ_eq_Icc_of_forall_abs_gt_ne_zero`
  - `Papers.arxiv_2109_01566.zeroCountOn_add_const_Icc_le_deriv_add_one`
  - `Papers.arxiv_2109_01566.zeroCountOn_Icc_le_encard_complex_closedBall`
  - `Papers.arxiv_2109_01566.zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall`
* Intermediate Value Theorem sign-change bound on canonical `Function.signChangesOn` and
  `Function.signChanges`:
  - `Papers.arxiv_2109_01566.signChangesOn_le_zeroCountOn_of_continuousOn`
  - `Papers.arxiv_2109_01566.signChanges_le_zeroCountOn_univ`
* Strict total positivity of the shifted Gaussian density kernel on canonical
  `Matrix.IsTotallyPositive`:
  - `Papers.arxiv_2109_01566.isTotallyPositive_gaussianPDFReal_of_pos`
  - `Papers.arxiv_2109_01566.isTotallyPositive_gaussianPDFReal_on`
  - `Papers.arxiv_2109_01566.isTotallyPositive_gaussianPDFReal`
  - `Papers.arxiv_2109_01566.isTotallyPositive_gaussianExp`
  - `Papers.arxiv_2109_01566.zeroCountOn_integral_gaussianPDFReal_le_signChanges`

## Source correspondence

* `arxiv.tex`:
  - Line 264 -> `Real.zeroCountOn` ($\mathrm{N}(\mathcal{I}, f)$) and `{z ∈ D | f z = 0}.ncard`
    ($\mathrm{N}(\mathcal{D}, f)$)
  - Lines 395–400 (Definition 1) -> `Function.signChanges`, `Function.signChangesOn`
    ($\mathscr{S}(\xi)$)
  - Lines 407–416 (Theorem 2, `\label{thm:OscillationThoerem}` and Footnote 1) ->
    `Matrix.IsTotallyPositive`, `Real.zeroCountOn_integral_le_signChanges`,
    `isTotallyPositive_gaussianPDFReal`, `zeroCountOn_integral_gaussianPDFReal_le_signChanges`
  - Lines 423–428 (eq. (44)) ->
    `signChangesOn_le_zeroCountOn_of_continuousOn`, `signChanges_le_zeroCountOn_univ`,
    `zeroCountOn_eq_of_forall_sdiff_ne_zero`
  - Lines 441–447 (Lemma 3) ->
    `Complex.tijdeman_zeroSet_ncard_le`, `Complex.tijdeman_zeroSet_ncard_le_ball`
  - Lines 468–470 ->
    `Real.zeroCountOn_Icc_le_deriv_add_one`, `Real.zeroCountOn_mul_of_ne_zero`
  - Line 625 ->
    `zeroCountOn_Icc_le_encard_complex_closedBall`,
    `zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall`

## Formalization Notes

None in the scope of this module.
-/

public section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal Matrix BigOperators Topology

namespace Papers.arxiv_2109_01566

/-! ### 1. Zero-Concentration, Rolle Shift, and Real-to-Complex Disk Bridges -/

section ZeroCountingBridges

/-- If `J ⊆ I` and `f` has no zeros on `I \ J`, then `Real.zeroCountOn I f =
Real.zeroCountOn J f`. -/
theorem zeroCountOn_eq_of_forall_sdiff_ne_zero {I J : Set ℝ} {f : ℝ → ℝ}
    (hJI : J ⊆ I) (hnz : ∀ y ∈ I \ J, f y ≠ 0) :
    Real.zeroCountOn I f = Real.zeroCountOn J f := by
  rw [Real.zeroCountOn_def, Real.zeroCountOn_def]
  congr 1
  ext y
  refine ⟨fun ⟨hyI, hfy⟩ ↦ ⟨?_, hfy⟩, fun ⟨hyJ, hfy⟩ ↦ ⟨hJI hyJ, hfy⟩⟩
  by_contra hyJ
  exact hnz y ⟨hyI, hyJ⟩ hfy

/-- If `f y ≠ 0` whenever `R < |y|`, then the zero count of `f` on `ℝ` coincides with its zero
count on `[-R, R]`. -/
theorem zeroCountOn_univ_eq_Icc_of_forall_abs_gt_ne_zero {R : ℝ} {f : ℝ → ℝ}
    (hnz : ∀ y : ℝ, R < |y| → f y ≠ 0) :
    Real.zeroCountOn Set.univ f = Real.zeroCountOn (Set.Icc (-R) R) f := by
  refine zeroCountOn_eq_of_forall_sdiff_ne_zero (Set.subset_univ _) fun y hy ↦ hnz y ?_
  have hy' : ¬ (-R ≤ y ∧ y ≤ R) := hy.2
  rw [← abs_le] at hy'
  exact lt_of_not_ge hy'

/-- Rolle's zero-count inequality on `[a, b]` for a constant shift `fun y ↦ f y + κ`. -/
theorem zeroCountOn_add_const_Icc_le_deriv_add_one {a b : ℝ} {f : ℝ → ℝ} (κ : ℝ)
    (hcont : ContinuousOn f (Set.Icc a b)) (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    Real.zeroCountOn (Set.Icc a b) (fun y ↦ f y + κ) ≤
      Real.zeroCountOn (Set.Icc a b) (deriv f) + 1 := by
  have hderiv : deriv (fun y ↦ f y + κ) = deriv f := funext fun _ ↦ deriv_add_const κ
  rw [← hderiv]
  exact Real.zeroCountOn_Icc_le_deriv_add_one (hcont.add continuousOn_const)
    (hdiff.add (differentiableOn_const κ))

/-- **Real-to-complex disk zero-count bound (`ℕ∞` form)**: if `f_ext : ℂ → ℂ` extends `f : ℝ → ℝ`
on `[-R, R]`, then `Real.zeroCountOn (Set.Icc (-R) R) f` is bounded above by the extended
cardinality of `{z ∈ Metric.closedBall 0 R | f_ext z = 0}`. -/
theorem zeroCountOn_Icc_le_encard_complex_closedBall {R : ℝ} {f : ℝ → ℝ} {f_ext : ℂ → ℂ}
    (hext : ∀ y ∈ Set.Icc (-R) R, f_ext (y : ℂ) = (f y : ℂ)) :
    Real.zeroCountOn (Set.Icc (-R) R) f ≤
      {z ∈ Metric.closedBall (0 : ℂ) R | f_ext z = 0}.encard := by
  have himg : Complex.ofReal '' {y ∈ Set.Icc (-R) R | f y = 0} ⊆
      {z ∈ Metric.closedBall (0 : ℂ) R | f_ext z = 0} := by
    rintro _ ⟨y, ⟨hyI, hfy⟩, rfl⟩
    refine ⟨?_, by rw [hext y hyI, hfy, Complex.ofReal_zero]⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hyI
  rw [Real.zeroCountOn_def, ← Complex.ofReal_injective.encard_image]
  exact Set.encard_le_encard himg

/-- **Real-to-complex disk zero-count bound (finite `ncard` form)**: extending from `[-R, R] ⊆ ℝ`
to `Metric.closedBall (0 : ℂ) R` with finitely many complex zeros proves
`Real.zeroCountOn (Set.Icc (-R) R) f < ⊤` and
`(Real.zeroCountOn (Set.Icc (-R) R) f).toNat ≤ {z ∈ Metric.closedBall 0 R | f_ext z = 0}.ncard`.
-/
theorem zeroCountOn_Icc_lt_top_and_toNat_le_complex_closedBall {R : ℝ}
    {f : ℝ → ℝ} {f_ext : ℂ → ℂ}
    (hext : ∀ y ∈ Set.Icc (-R) R, f_ext (y : ℂ) = (f y : ℂ))
    (hfin : {z ∈ Metric.closedBall (0 : ℂ) R | f_ext z = 0}.Finite) :
    Real.zeroCountOn (Set.Icc (-R) R) f < ⊤ ∧
      (Real.zeroCountOn (Set.Icc (-R) R) f).toNat ≤
        {z ∈ Metric.closedBall (0 : ℂ) R | f_ext z = 0}.ncard := by
  have hle := zeroCountOn_Icc_le_encard_complex_closedBall hext
  have hlt : Real.zeroCountOn (Set.Icc (-R) R) f < ⊤ :=
    lt_of_le_of_lt hle (Set.encard_lt_top_iff.mpr hfin)
  refine ⟨hlt, ?_⟩
  rw [← hfin.cast_ncard_eq] at hle
  exact ENat.toNat_le_of_le_natCast hle

end ZeroCountingBridges

/-! ### 2. Intermediate Value Theorem Sign-Change Bound -/

section SignChangeIVT

/-- If `f u * f v < 0` and `f : ℝ → ℝ` is continuous on `[u, v]` (`u < v`), then `f` has a zero in
the open interval `(u, v)`. -/
private lemma exists_mem_Ioo_eq_zero_of_mul_neg {u v : ℝ} {f : ℝ → ℝ}
    (huv : u < v) (hcont : ContinuousOn f (Set.Icc u v)) (hmul : f u * f v < 0) :
    ∃ w ∈ Set.Ioo u v, f w = 0 := by
  have hfu : f u ≠ 0 := fun h ↦ by simp [h] at hmul
  have hfv : f v ≠ 0 := fun h ↦ by simp [h] at hmul
  have h0_mem : (0 : ℝ) ∈ f '' Set.Icc u v := by
    rcases lt_or_gt_of_ne hfu with hneg | hpos
    · exact intermediate_value_Icc huv.le hcont ⟨hneg.le, (by nlinarith : 0 < f v).le⟩
    · exact intermediate_value_Icc' huv.le hcont ⟨(by nlinarith : f v < 0).le, hpos.le⟩
  rcases h0_mem with ⟨w, ⟨hw1, hw2⟩, hfw⟩
  exact ⟨w, ⟨lt_of_le_of_ne hw1 (by rintro rfl; exact hfu hfw),
    lt_of_le_of_ne hw2 (by rintro rfl; exact hfv hfw)⟩, hfw⟩

/-- **Intermediate Value Theorem sign-change bound** (`arxiv.tex`, eq. (44), line 426):
for any continuous function `ξ : ℝ → ℝ` on a convex domain `Ω ⊆ ℝ`,
`Function.signChangesOn Ω ξ ≤ Real.zeroCountOn Ω ξ`. -/
theorem signChangesOn_le_zeroCountOn_of_continuousOn {Ω : Set ℝ} {ξ : ℝ → ℝ}
    (hconv : Convex ℝ Ω) (hcont : ContinuousOn ξ Ω) :
    Function.signChangesOn Ω ξ ≤ Real.zeroCountOn Ω ξ := by
  cases hcount : Real.zeroCountOn Ω ξ with
  | top => exact le_top
  | coe m =>
    by_contra hgt; push Not at hgt
    obtain ⟨z, hz_mono, halt⟩ :=
      (Function.natCast_le_signChanges_iff_exists_strictMono (Nat.succ_pos m)).mp
        (Order.add_one_le_of_lt hgt)
    have hstep : ∀ j : Fin (m + 1),
        ∃ w ∈ Set.Ioo (z j.castSucc).1 (z j.succ).1, ξ w = 0 := fun j ↦ by
      have hlt : (z j.castSucc).1 < (z j.succ).1 := hz_mono j.castSucc_lt_succ
      have hsub : Set.Icc (z j.castSucc).1 (z j.succ).1 ⊆ Ω :=
        hconv.ordConnected.out (z j.castSucc).2 (z j.succ).2
      exact exists_mem_Ioo_eq_zero_of_mul_neg hlt (hcont.mono hsub) (halt j)
    choose w hw_mem hw_zero using hstep
    have hw_mono : StrictMono w := fun j₁ j₂ hj ↦
      lt_trans (hw_mem j₁).2
        (lt_of_le_of_lt (hz_mono.monotone (Fin.succ_le_castSucc_iff.mpr hj)) (hw_mem j₂).1)
    have hw_in : ∀ j, w j ∈ {x ∈ Ω | ξ x = 0} := fun j ↦
      ⟨hconv.ordConnected.out (z j.castSucc).2 (z j.succ).2
        ⟨(hw_mem j).1.le, (hw_mem j).2.le⟩, hw_zero j⟩
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ Real.zeroCountOn Ω ξ := by
      rw [Real.zeroCountOn_def, Set.le_encard_iff_exists_fin_injective]
      exact ⟨w, hw_in, hw_mono.injective⟩
    rw [hcount] at hge
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).not_ge hge

/-- Special case of the Intermediate Value Theorem sign-change bound on `ℝ = Set.univ`:
$\mathscr{S}(\xi) \le \mathrm{N}(\mathbb{R}, \xi)$ for every continuous function `ξ : ℝ → ℝ`. -/
theorem signChanges_le_zeroCountOn_univ {ξ : ℝ → ℝ} (hcont : Continuous ξ) :
    Function.signChanges ξ ≤ Real.zeroCountOn Set.univ ξ := by
  rw [← Function.signChangesOn_univ]
  exact signChangesOn_le_zeroCountOn_of_continuousOn convex_univ hcont.continuousOn

end SignChangeIVT

/-! ### 3. Strict Total Positivity of the Gaussian Kernel (`arxiv.tex`, Footnote 1) -/

section GaussianTotalPositivity

/-- The shifted Gaussian probability density kernel $(x, y) \mapsto \phi_v(y - x)$ with variance
`v > 0` is totally positive (`Matrix.IsTotallyPositive`) on `I₁ × ℝ` for any domain `I₁ : Set ℝ`. -/
theorem isTotallyPositive_gaussianPDFReal_of_pos {v : ℝ≥0} (hv : 0 < v) (I₁ : Set ℝ) :
    (Matrix.of fun (x : I₁) (y : ℝ) ↦
      ProbabilityTheory.gaussianPDFReal 0 v (y - x.1)).IsTotallyPositive := by
  intro k rows cols hrows hcols
  have hv_real : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  let d₁ : Fin k → ℝ := fun i ↦
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(rows i).1 ^ 2 / (2 * (v : ℝ)))
  let d₂ : Fin k → ℝ := fun j ↦ Real.exp (-(cols j) ^ 2 / (2 * (v : ℝ)))
  let x' : Fin k → ℝ := fun i ↦ (rows i).1 / (v : ℝ)
  have hx' : StrictMono x' := fun _ _ hij ↦ div_lt_div_of_pos_right (hrows hij) hv_real
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ Real.exp (x' i * cols j)
  have hscaled : (Matrix.diagonal d₁ * A * Matrix.diagonal d₂).IsTotallyPositive :=
    (Matrix.isTotallyPositive_diagonal_mul_mul_diagonal_iff A
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mpr
      (Matrix.isTotallyPositive_exp_mul hx' hcols)
  have hmat :
      (Matrix.of fun (x : I₁) (y : ℝ) ↦
        ProbabilityTheory.gaussianPDFReal 0 v (y - x.1)).submatrix rows cols =
      Matrix.diagonal d₁ * A * Matrix.diagonal d₂ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, ProbabilityTheory.gaussianPDFReal,
      sub_zero, Matrix.mul_diagonal, Matrix.diagonal_mul, A, d₁, d₂, x']
    simp_rw [mul_assoc, ← Real.exp_add]
    congr 2; have hv_ne : (v : ℝ) ≠ 0 := hv_real.ne'; field_simp; ring
  rw [hmat]
  simpa [Matrix.submatrix_id_id] using hscaled strictMono_id strictMono_id

/-- The shifted Gaussian probability density kernel with variance `v > 0` is totally positive on
`I₁ × I₂` for any domains `I₁ I₂ : Set ℝ`. -/
theorem isTotallyPositive_gaussianPDFReal_on {v : ℝ≥0} (hv : 0 < v) (I₁ I₂ : Set ℝ) :
    (Matrix.of fun (x : I₁) (y : I₂) ↦
      ProbabilityTheory.gaussianPDFReal 0 v (y.1 - x.1)).IsTotallyPositive :=
  fun _ _ _ hrows hcols ↦
    isTotallyPositive_gaussianPDFReal_of_pos hv I₁ hrows fun _ _ hij ↦ hcols hij

/-- The shifted Gaussian probability density kernel $(x, y) \mapsto \phi_\sigma(y - x)$ with
variance $(\sigma^2).\mathrm{toNNReal}$ for $\sigma > 0$ is totally positive on `I₁ × ℝ`. -/
theorem isTotallyPositive_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (I₁ : Set ℝ) :
    (Matrix.of fun (x : I₁) (y : ℝ) ↦
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal (y - x.1)).IsTotallyPositive :=
  isTotallyPositive_gaussianPDFReal_of_pos (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)) I₁

/-- Explicit formula form of strict total positivity of the Gaussian density kernel on `I₁ × ℝ` for
$\sigma > 0$. -/
theorem isTotallyPositive_gaussianExp {σ : ℝ} (hσ : 0 < σ) (I₁ : Set ℝ) :
    (Matrix.of fun (x : I₁) (y : ℝ) ↦
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(y - x.1) ^ 2 / (2 * σ ^ 2))).IsTotallyPositive := by
  have hcongr :
      (Matrix.of fun (x : I₁) (y : ℝ) ↦
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y - x.1) ^ 2 / (2 * σ ^ 2))) =
      Matrix.of fun (x : I₁) (y : ℝ) ↦
        ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal (y - x.1) := by
    ext x y
    simp [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
  rw [hcongr]
  exact isTotallyPositive_gaussianPDFReal hσ I₁

/-- **Theorem 2 (`\label{thm:OscillationThoerem}` + Footnote 1, Gaussian Kernel Specialization)**:
for $\sigma > 0$, any integrable function `ξ : ℝ → ℝ`, and any domain `I₁ : Set ℝ` on which the
Gaussian convolution `x ↦ ∫ y, ξ y * φ_σ(y - x)` does not vanish identically,
`Real.zeroCountOn I₁ (fun x ↦ ∫ y, ξ y * φ_σ(y - x)) ≤ Function.signChanges ξ`. -/
theorem zeroCountOn_integral_gaussianPDFReal_le_signChanges {σ : ℝ} (hσ : 0 < σ)
    (I₁ : Set ℝ) {ξ : ℝ → ℝ}
    (hInt : ∀ x ∈ I₁,
      Integrable (fun y ↦ ξ y * ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal (y - x))
        volume)
    (hne : ∃ x ∈ I₁,
      ∫ y, ξ y * ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal (y - x) ≠ 0) :
    Real.zeroCountOn I₁
        (fun x ↦ ∫ y, ξ y * ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal (y - x)) ≤
      Function.signChanges ξ :=
  Real.zeroCountOn_integral_le_signChanges_of_exists_ne_zero I₁ volume
    (isTotallyPositive_gaussianPDFReal hσ I₁)
    (fun _ _ ↦ (ProbabilityTheory.measurable_gaussianPDFReal _ _).comp (measurable_id.sub_const _))
    hInt hne

end GaussianTotalPositivity

end Papers.arxiv_2109_01566
