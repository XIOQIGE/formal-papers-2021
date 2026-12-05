module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_00492.BILSSuccessProb

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Thin QR Factorization, Gaussian Noise Invariance, and Original-Model Equivalence

This module formalizes the full-column-rank thin QR factorization `\eqref{e:qr}`, the Gaussian
distributional reduction `\tilde{v} = Q^T v \sim \mathcal{N}(0, \sigma^2 I_n)`
(`\eqref{e:modelqr}`), the unconstrained real least-squares optimality of `d = R^{-1} \tilde{y}`
(`\eqref{e:d}`), and exact equality of deterministic and random-parameter detector success
probabilities between the original `m \times n` linear model `\eqref{e:model}` and the QR-reduced
`n \times n` model `\eqref{e:modelqr}` of Jinming Wen and Xiao-Wen Chang, *"On the Success
Probability of Three Detectors for the Box-Constrained Integer Linear Model"*
(`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.exists_qr_of_linearIndependent_cols`: thin QR factorization
  `A = Q R` (`\eqref{e:qr}`) with `Q^T Q = I_n` and upper triangular `R` with positive diagonal
  entries for any full-column-rank matrix `A \in \mathbb{R}^{m \times n}`.
* `Papers.arxiv_2108_00492.isMinOn_bilsObjective_univ_iff_qrBilsObjective`: equivalence of OILS
  minimizers between `\eqref{e:OILS}` and its QR-reduced form.
* `Papers.arxiv_2108_00492.bilsRealLS_isUniqueMin`,
  `Papers.arxiv_2108_00492.bilsRealLS_qr_isUniqueMin`: unconstrained real least-squares
  optimality of `d = R^{-1} \tilde{y}` (`\eqref{e:d}`).
* `Papers.arxiv_2108_00492.map_transpose_mulVec_gaussianVecMeasure`,
  `Papers.arxiv_2108_00492.hasLaw_transpose_mulVec_gaussianVecMeasure`: distributional invariance
  `\tilde{v} = Q^T v \sim \mathcal{N}(0, \sigma^2 I_n)` (`\eqref{e:modelqr}`).
* `Papers.arxiv_2108_00492.detOriginalSuccessProb_eq_qr`,
  `Papers.arxiv_2108_00492.randOriginalSuccessProb_eq_qr`,
  `Papers.arxiv_2108_00492.detOriginalBILSSuccessProb_eq_qr`,
  `Papers.arxiv_2108_00492.randOriginalBILSSuccessProb_eq_qr`: exact equality of deterministic
  and random-parameter success probabilities between `\eqref{e:model}` and `\eqref{e:modelqr}`,
  including arbitrary original-model BILS minimizers of `\eqref{e:BILS}`.

## Source correspondence

* Section I (`\label{s:introduction}`), `\eqref{e:model}`, `\eqref{e:BILS}`, `\eqref{e:OILS}`.
* Section II-A (`\label{ss:BRBB}`), `\eqref{e:qr}`, `\eqref{e:modelqr}`, `\eqref{e:BILSR}`,
  `\eqref{e:d}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix InnerProductSpace
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2108_00492

/-! ### 1. Thin QR factorization `\eqref{e:qr}` and real least-squares optimality `\eqref{e:d}` -/

/-- Thin QR factorization `\eqref{e:qr}` (Section II-A, `\label{ss:BRBB}`): every matrix
`A \in \mathbb{R}^{m \times n}` with linearly independent columns admits a factorization
`A = Q R` where `Q \in \mathbb{R}^{m \times n}` has orthonormal columns (`Qᵀ Q = I_n`) and
`R \in \mathbb{R}^{n \times n}` is upper triangular with strictly positive diagonal entries. -/
theorem exists_qr_of_linearIndependent_cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : LinearIndependent ℝ (fun j : Fin n => WithLp.toLp 2 (fun i : Fin m => A i j))) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ),
      A = Q * R ∧ Q.transpose * Q = 1 ∧ R.BlockTriangular id ∧ ∀ i, 0 < R i i := by
  let f : Fin n → EuclideanSpace ℝ (Fin m) := fun j => WithLp.toLp 2 (fun i => A i j)
  let g : Fin n → EuclideanSpace ℝ (Fin m) := gramSchmidt ℝ f
  let q : Fin n → EuclideanSpace ℝ (Fin m) := gramSchmidtNormed ℝ f
  have hgnz : ∀ i : Fin n, g i ≠ 0 := fun i => gramSchmidt_ne_zero i hA
  have hgnorm_pos : ∀ i : Fin n, 0 < ‖g i‖ := fun i => norm_pos_iff.mpr (hgnz i)
  have hortho : Orthonormal ℝ q := gramSchmidtNormed_orthonormal hA
  let Q : Matrix (Fin m) (Fin n) ℝ := fun i j => q j i
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j => if i ≤ j then ⟪q i, f j⟫ else 0
  have hinner_diag : ∀ j : Fin n, ⟪q j, f j⟫ = ‖g j‖ := fun j => by
    have hq_def : q j = (‖g j‖)⁻¹ • g j := rfl
    rw [gramSchmidt_def'' (𝕜 := ℝ) f j, inner_add_right, inner_sum]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hsum0 : ∑ k ∈ Finset.Iio j,
        ⟪q j, (⟪gramSchmidt ℝ f k, f j⟫ / ‖gramSchmidt ℝ f k‖ ^ 2) •
          gramSchmidt ℝ f k⟫ = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [inner_smul_right, hq_def, inner_smul_left,
        gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hk).ne', mul_zero, mul_zero]
    rw [hsum0, add_zero, hq_def]
    change ⟪(‖g j‖)⁻¹ • g j, g j⟫ = ‖g j‖
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    have hne : ‖g j‖ ≠ 0 := (hgnorm_pos j).ne'
    field_simp
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · ext i j
    have hq_def : ∀ k : Fin n, q k = (‖g k‖)⁻¹ • g k := fun k => rfl
    have hcoeff : ∀ k : Fin n,
        (⟪g k, f j⟫ / ‖g k‖ ^ 2) • g k = ⟪q k, f j⟫ • q k := fun k => by
      rw [hq_def k, inner_smul_left, smul_smul]
      congr 1
      simp only [conj_trivial]
      ring
    have hg_eq : g j = ⟪q j, f j⟫ • q j := by
      rw [hinner_diag j, hq_def j, smul_smul, mul_inv_cancel₀ (hgnorm_pos j).ne', one_smul]
    have hfj : f j = ∑ k : Fin n, R k j • q k := by
      have hdecomp : f j = ⟪q j, f j⟫ • q j + ∑ k ∈ Finset.Iio j, ⟪q k, f j⟫ • q k := by
        calc f j = g j + ∑ k ∈ Finset.Iio j, (⟪g k, f j⟫ / ‖g k‖ ^ 2) • g k :=
              gramSchmidt_def'' ℝ f j
          _ = ⟪q j, f j⟫ • q j + ∑ k ∈ Finset.Iio j, ⟪q k, f j⟫ • q k := by
              rw [← hg_eq]
              congr 1
              exact Finset.sum_congr rfl fun k _ => hcoeff k
      have hIic : Finset.Iic j = insert j (Finset.Iio j) := by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; omega
      have hj_not : j ∉ Finset.Iio j := by simp
      calc f j = ⟪q j, f j⟫ • q j + ∑ k ∈ Finset.Iio j, ⟪q k, f j⟫ • q k := hdecomp
        _ = ∑ k ∈ Finset.Iic j, ⟪q k, f j⟫ • q k := by
            rw [hIic, Finset.sum_insert hj_not]
        _ = ∑ k : Fin n, if k ≤ j then ⟪q k, f j⟫ • q k else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k; simp
        _ = ∑ k : Fin n, R k j • q k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [R]; split_ifs <;> simp
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) hfj
    rw [Matrix.mul_apply]
    simpa [f, Q, mul_comm] using hcoord
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin m, Q.transpose i k * Q k j = ⟪q i, q j⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change Q k i * Q k j = (q j).ofLp k * (q i).ofLp k
      dsimp only [Q]
      ring
    rw [hdot, orthonormal_iff_ite.mp hortho i j]
  · intro i j hij
    dsimp [R]
    exact ite_eq_right (not_le.mpr hij)
  · intro i
    dsimp [R]
    rw [ite_eq_left le_rfl, hinner_diag i]
    exact hgnorm_pos i

/-- Equivalence of unconstrained OILS minimizers over `\mathbb{Z}^n` between `\eqref{e:OILS}` and
its QR-reduced form under `A = Q R` with `Qᵀ Q = I_n`. -/
theorem isMinOn_bilsObjective_univ_iff_qrBilsObjective {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (y : Fin m → ℝ) (xstar : Fin n → ℤ) :
    (∀ x : Fin n → ℤ, bilsObjective A y xstar ≤ bilsObjective A y x) ↔
      (∀ x : Fin n → ℤ,
        qrBilsObjective R (Q.transpose *ᵥ y) xstar ≤ qrBilsObjective R (Q.transpose *ᵥ y) x) :=
  forall_congr' fun x => bilsObjective_le_iff_qrBilsObjective_le hA hQ y xstar x

/-- Section II-A (`\eqref{e:d}`, line 374): For nonsingular `R`, `d = R⁻¹ \tilde{y}` is the unique
real least-squares minimizer of `\|\tilde{y} - R x\|_2^2` over `x \in \mathbb{R}^n`. -/
theorem bilsRealLS_isUniqueMin {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R.det)
    (ytilde x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (ytilde - R *ᵥ bilsRealLS R ytilde)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (ytilde - R *ᵥ x)‖ ^ 2 ∧
      (‖WithLp.toLp 2 (ytilde - R *ᵥ x)‖ ^ 2 =
          ‖WithLp.toLp 2 (ytilde - R *ᵥ bilsRealLS R ytilde)‖ ^ 2 ↔
        x = bilsRealLS R ytilde) := by
  have hzero : ytilde - R *ᵥ bilsRealLS R ytilde = 0 := by
    rw [bilsRealLS_def, mulVec_mulVec, Matrix.mul_nonsing_inv R hR, one_mulVec, sub_self]
  rw [hzero, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero]
  refine ⟨sq_nonneg _, ⟨fun h => ?_, fun h => by rw [h, hzero, WithLp.toLp_zero, norm_zero,
    zero_pow two_ne_zero]⟩⟩
  have hnorm0 : ‖WithLp.toLp 2 (ytilde - R *ᵥ x)‖ = 0 := sq_eq_zero_iff.mp h
  have hsub0 : ytilde - R *ᵥ x = 0 := (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hnorm0)
  have hRx : R *ᵥ x = ytilde := (sub_eq_zero.mp hsub0).symm
  calc x = R⁻¹ *ᵥ (R *ᵥ x) := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul R hR, one_mulVec]
    _ = bilsRealLS R ytilde := by rw [hRx, bilsRealLS_def]

/-- Section II-A (`\eqref{e:d}`, line 374): Under `A = Q R` with `Qᵀ Q = I_n` and nonsingular `R`,
`d = R⁻¹ Qᵀ y` is the unique real least-squares minimizer of `\|y - A x\|_2^2` over
`x \in \mathbb{R}^n`. -/
theorem bilsRealLS_qr_isUniqueMin {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (hR : IsUnit R.det) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (y - A *ᵥ bilsRealLS R (Q.transpose *ᵥ y))‖ ^ 2 ≤
        ‖WithLp.toLp 2 (y - A *ᵥ x)‖ ^ 2 ∧
      (‖WithLp.toLp 2 (y - A *ᵥ x)‖ ^ 2 =
          ‖WithLp.toLp 2 (y - A *ᵥ bilsRealLS R (Q.transpose *ᵥ y))‖ ^ 2 ↔
        x = bilsRealLS R (Q.transpose *ᵥ y)) := by
  have hsplit : ∀ z : Fin n → ℝ,
      ‖WithLp.toLp 2 (y - A *ᵥ z)‖ ^ 2 =
        ‖WithLp.toLp 2 (Q.transpose *ᵥ y - R *ᵥ z)‖ ^ 2 +
          (‖WithLp.toLp 2 y‖ ^ 2 - ‖WithLp.toLp 2 (Q.transpose *ᵥ y)‖ ^ 2) := fun z => by
    have hnorm : ∀ {k : ℕ} (u : Fin k → ℝ), ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := fun u => by
      rw [PiLp.norm_sq_eq_of_L2, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
    rw [hA, ← mulVec_mulVec]
    set w : Fin n → ℝ := R *ᵥ z
    repeat rw [hnorm]
    have hQw : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
      rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]
    have hQy : y ⬝ᵥ (Q *ᵥ w) = (Q.transpose *ᵥ y) ⬝ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have hyQ : (Q *ᵥ w) ⬝ᵥ y = w ⬝ᵥ (Q.transpose *ᵥ y) := by
      rw [dotProduct_comm, hQy, dotProduct_comm]
    simp only [sub_dotProduct, dotProduct_sub, hQw, hQy, hyQ]
    ring
  rw [hsplit (bilsRealLS R (Q.transpose *ᵥ y)), hsplit x, add_le_add_iff_right, add_left_inj]
  exact bilsRealLS_isUniqueMin hR (Q.transpose *ᵥ y) x

/-! ### 2. Gaussian distributional invariance `\tilde{v} = Q^T v \sim \mathcal{N}(0, \sigma^2 I_n)`
-/

private def toEuclideanMeasurableEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := WithLp.measurable_toLp 2 _
  measurable_invFun := WithLp.measurable_ofLp 2 _

private theorem charFun_map_toLp_gaussianVecMeasure (n : ℕ) (σ : ℝ)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun (Measure.map (toEuclideanMeasurableEquiv n) (gaussianVecMeasure n σ)) t =
      Complex.exp (-((σ ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) / 2) := by
  let e := toEuclideanMeasurableEquiv n
  rw [charFun_apply, integral_map e.measurable.aemeasurable
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)).aestronglyMeasurable]
  have hlaw := hasLaw_dotProduct_gaussianVecMeasure (WithLp.ofLp t) σ
  have hinner : ∀ x : Fin n → ℝ, ⟪e x, t⟫ = (WithLp.ofLp t) ⬝ᵥ x := fun x => by
    change ⟪WithLp.toLp 2 x, t⟫ = _
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by simp
  simp_rw [hinner]
  have hcf := charFun_gaussianReal (μ := 0)
    (v := (⟨σ ^ 2 * ‖WithLp.toLp 2 (WithLp.ofLp t)‖ ^ 2, by positivity⟩ : ℝ≥0)) (1 : ℝ)
  rw [charFun_apply_real] at hcf
  have hmap : (∫ x : Fin n → ℝ, Complex.exp (((WithLp.ofLp t ⬝ᵥ x : ℝ) : ℂ) * Complex.I)
        ∂gaussianVecMeasure n σ) =
      ∫ y : ℝ, Complex.exp (((1 : ℝ) : ℂ) * (y : ℂ) * Complex.I)
        ∂gaussianReal 0
          (⟨σ ^ 2 * ‖WithLp.toLp 2 (WithLp.ofLp t)‖ ^ 2, by positivity⟩ : ℝ≥0) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
      (by fun_prop : Continuous fun y : ℝ =>
        Complex.exp (((1 : ℝ) : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable]
    simp
  rw [hmap, hcf]
  congr 1
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow,
    mul_one, neg_div]
  congr 2

/-- Section II-A (`\eqref{e:modelqr}`): If `Q \in \mathbb{R}^{m \times n}` has orthonormal columns
(`Qᵀ Q = I_n`) and `v \sim \mathcal{N}(0, \sigma^2 I_m)`, then `\tilde{v} = Qᵀ v \sim
\mathcal{N}(0, \sigma^2 I_n)`. -/
theorem map_transpose_mulVec_gaussianVecMeasure {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.transpose * Q = 1) (σ : ℝ) :
    Measure.map (fun v : Fin m → ℝ => Q.transpose *ᵥ v) (gaussianVecMeasure m σ) =
      gaussianVecMeasure n σ := by
  let e := toEuclideanMeasurableEquiv n
  have hQt_meas : Measurable (fun v : Fin m → ℝ => Q.transpose *ᵥ v) :=
    (LinearMap.continuous_on_pi (toLin' Q.transpose)).measurable
  have hmap_eq : Measure.map e (Measure.map (fun v => Q.transpose *ᵥ v) (gaussianVecMeasure m σ)) =
      Measure.map e (gaussianVecMeasure n σ) := by
    have : IsProbabilityMeasure
        (Measure.map (fun v => Q.transpose *ᵥ v) (gaussianVecMeasure m σ)) :=
      ⟨by rw [Measure.map_apply hQt_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure
        (Measure.map e (Measure.map (fun v => Q.transpose *ᵥ v) (gaussianVecMeasure m σ))) :=
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (Measure.map e (gaussianVecMeasure n σ)) :=
      ⟨by rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_map_toLp_gaussianVecMeasure n σ t, Measure.map_map e.measurable hQt_meas,
      charFun_apply, integral_map (e.measurable.comp hQt_meas).aemeasurable
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
          Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)).aestronglyMeasurable]
    have hinner : ∀ v : Fin m → ℝ, ⟪e (Q.transpose *ᵥ v), t⟫ = (Q *ᵥ WithLp.ofLp t) ⬝ᵥ v :=
      fun v => by
        change ⟪WithLp.toLp 2 (Q.transpose *ᵥ v), t⟫ = _
        have hdot : ⟪WithLp.toLp 2 (Q.transpose *ᵥ v), t⟫ =
            WithLp.ofLp t ⬝ᵥ (Q.transpose *ᵥ v) := by
          rw [PiLp.inner_apply, dotProduct]
          exact Finset.sum_congr rfl fun i _ => by simp
        rw [hdot, dotProduct_mulVec, vecMul_transpose]
    simp_rw [Function.comp_apply, hinner]
    have hlaw := hasLaw_dotProduct_gaussianVecMeasure (Q *ᵥ WithLp.ofLp t) σ
    have hnorm_eq : ‖WithLp.toLp 2 (Q *ᵥ WithLp.ofLp t)‖ ^ 2 = ‖t‖ ^ 2 := by
      have hnorm : ∀ {k : ℕ} (u : Fin k → ℝ), ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := fun u => by
        rw [PiLp.norm_sq_eq_of_L2, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
      rw [hnorm (Q *ᵥ WithLp.ofLp t), dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]
      exact (hnorm (WithLp.ofLp t)).symm
    have hcf := charFun_gaussianReal (μ := 0)
      (v := (⟨σ ^ 2 * ‖WithLp.toLp 2 (Q *ᵥ WithLp.ofLp t)‖ ^ 2, by positivity⟩ : ℝ≥0)) (1 : ℝ)
    rw [charFun_apply_real] at hcf
    have hmap : (∫ v : Fin m → ℝ,
          Complex.exp ((((Q *ᵥ WithLp.ofLp t) ⬝ᵥ v : ℝ) : ℂ) * Complex.I)
          ∂gaussianVecMeasure m σ) =
        ∫ y : ℝ, Complex.exp (((1 : ℝ) : ℂ) * (y : ℂ) * Complex.I)
          ∂gaussianReal 0
            (⟨σ ^ 2 * ‖WithLp.toLp 2 (Q *ᵥ WithLp.ofLp t)‖ ^ 2, by positivity⟩ : ℝ≥0) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
        (by fun_prop : Continuous fun y : ℝ =>
          Complex.exp (((1 : ℝ) : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable]
      simp
    rw [hmap, hcf]
    congr 1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow,
      mul_one, neg_div]
    congr 2
    exact congrArg Complex.ofReal (by
      change σ ^ 2 * ‖WithLp.toLp 2 (Q *ᵥ WithLp.ofLp t)‖ ^ 2 = σ ^ 2 * ‖t‖ ^ 2
      rw [hnorm_eq])
  have hback := congrArg (Measure.map e.symm) hmap_eq
  simpa [Measure.map_map e.symm.measurable e.measurable] using hback

/-- `HasLaw` form of `\tilde{v} = Qᵀ v \sim \mathcal{N}(0, \sigma^2 I_n)` (`\eqref{e:modelqr}`). -/
theorem hasLaw_transpose_mulVec_gaussianVecMeasure {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.transpose * Q = 1) (σ : ℝ) :
    HasLaw (fun v : Fin m → ℝ => Q.transpose *ᵥ v) (gaussianVecMeasure n σ)
      (gaussianVecMeasure m σ) :=
  ⟨(LinearMap.continuous_on_pi (toLin' Q.transpose)).measurable.aemeasurable,
    map_transpose_mulVec_gaussianVecMeasure hQ σ⟩

/-! ### 3. Success-probability equivalence between `\eqref{e:model}` and `\eqref{e:modelqr}` -/

/-- Under `A = Q R` with `Qᵀ Q = I_n`, the deterministic success probability of any measurable
QR-reduced detector `D ∘ (Qᵀ *ᵥ ·)` under the original `m \times n` model `y = A \hat{x} + v`
(`v \sim \mathcal{N}(0, \sigma^2 I_m)`, `\eqref{e:model}`) equals `detDetectorSuccessProb R σ D
\hat{x}` under `\eqref{e:modelqr}`. -/
theorem detOriginalSuccessProb_eq_qr {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hA : A = Q * R) (hQ : Q.transpose * Q = 1)
    (σ : ℝ) {D : (Fin n → ℝ) → (Fin n → ℤ)} (hD : Measurable D) (xhat : Fin n → ℤ) :
    (gaussianVecMeasure m σ).real
        {v : Fin m → ℝ | D (Q.transpose *ᵥ (A *ᵥ intVecToReal xhat + v)) = xhat} =
      detDetectorSuccessProb R σ D xhat := by
  have hQt_meas : Measurable (fun v : Fin m → ℝ => Q.transpose *ᵥ v) :=
    (LinearMap.continuous_on_pi (toLin' Q.transpose)).measurable
  let S : Set (Fin n → ℝ) := {vtilde : Fin n → ℝ | D (R *ᵥ intVecToReal xhat + vtilde) = xhat}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (hD.comp (measurable_const.add measurable_id)) measurable_const
  have hpre : {v : Fin m → ℝ | D (Q.transpose *ᵥ (A *ᵥ intVecToReal xhat + v)) = xhat} =
      (fun v : Fin m → ℝ => Q.transpose *ᵥ v) ⁻¹' S := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, qr_transformed_model hA hQ rfl]
  rw [detDetectorSuccessProb_def, hpre, measureReal_def, measureReal_def,
    ← map_transpose_mulVec_gaussianVecMeasure hQ σ, Measure.map_apply hQt_meas hS]

/-- Under `A = Q R` with `Qᵀ Q = I_n`, the random-parameter success probability of any measurable
QR-reduced detector `D ∘ (Qᵀ *ᵥ ·)` under `\eqref{e:model}` (`\hat{x} \sim
\mathrm{Unif}(\mathcal{B})` independent of `v \sim \mathcal{N}(0, \sigma^2 I_m)`) equals
`randDetectorSuccessProb \ell u R \sigma D` under `\eqref{e:modelqr}`. -/
theorem randOriginalSuccessProb_eq_qr {m n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i)
    {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Q * R) (hQ : Q.transpose * Q = 1) (σ : ℝ)
    {D : (Fin n → ℝ) → (Fin n → ℤ)} (hD : Measurable D) :
    ((uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure m σ)).real
        {p : (Fin n → ℤ) × (Fin m → ℝ) |
          D (Q.transpose *ᵥ (A *ᵥ intVecToReal p.1 + p.2)) = p.1} =
      randDetectorSuccessProb ℓ u R σ D := by
  have hQt_meas : Measurable (fun v : Fin m → ℝ => Q.transpose *ᵥ v) :=
    (LinearMap.continuous_on_pi (toLin' Q.transpose)).measurable
  let f : (Fin n → ℤ) × (Fin m → ℝ) → (Fin n → ℤ) × (Fin n → ℝ) :=
    Prod.map id (fun v => Q.transpose *ᵥ v)
  have hf_meas : Measurable f := measurable_id.prodMap hQt_meas
  let S : Set ((Fin n → ℤ) × (Fin n → ℝ)) := {p | D (R *ᵥ intVecToReal p.1 + p.2) = p.1}
  have hS : MeasurableSet S := by
    have hmul : Measurable fun p : (Fin n → ℤ) × (Fin n → ℝ) => R *ᵥ intVecToReal p.1 :=
      (Measurable.of_discrete (f := fun x : Fin n → ℤ => R *ᵥ intVecToReal x)).comp measurable_fst
    exact measurableSet_eq_fun (hD.comp (hmul.add measurable_snd)) measurable_fst
  have hpre : {p : (Fin n → ℤ) × (Fin m → ℝ) |
        D (Q.transpose *ᵥ (A *ᵥ intVecToReal p.1 + p.2)) = p.1} = f ⁻¹' S := by
    ext ⟨x, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, Prod.map_apply, id_eq, S,
      qr_transformed_model hA hQ rfl]
  have : IsProbabilityMeasure (uniformOn (bilsBox ℓ u)) := by
    rw [← coe_bilsFinbox, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    refine ⟨?_⟩
    have hcard : ((bilsFinbox ℓ u).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (bilsFinbox_nonempty hlu).card_pos.ne'
    simp only [Measure.uniformOfFinset, sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _)
  have hprod_map : Measure.map f ((uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure m σ)) =
      (uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure n σ) := by
    rw [← Measure.map_prod_map _ _ measurable_id hQt_meas, Measure.map_id,
      map_transpose_mulVec_gaussianVecMeasure hQ σ]
  rw [randDetectorSuccessProb_def, hpre, measureReal_def, measureReal_def, ← hprod_map,
    Measure.map_apply hf_meas hS]

/-- Under `A = Q R` with `Qᵀ Q = I_n` and nonsingular `R`, any measurable minimizer
`xBL_orig : (Fin m → ℝ) → (Fin n → ℤ)` of the original `m \times n` BILS problem `\eqref{e:BILS}`
has the same deterministic success probability under `\eqref{e:model}` as any QR-reduced BILS
solution `xBL` under `\eqref{e:modelqr}`. -/
theorem detOriginalBILSSuccessProb_eq_qr {m n : ℕ} {ℓ u : Fin n → ℤ}
    {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Q * R) (hQ : Q.transpose * Q = 1) (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL_orig : (Fin m → ℝ) → (Fin n → ℤ)}
    (hBL_orig : ∀ y : Fin m → ℝ, xBL_orig y ∈ bilsBox ℓ u ∧
      ∀ x ∈ bilsBox ℓ u, bilsObjective A y (xBL_orig y) ≤ bilsObjective A y x)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL)
    {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) :
    (gaussianVecMeasure m σ).real
        {v : Fin m → ℝ | xBL_orig (A *ᵥ intVecToReal xhat + v) = xhat} =
      detBILSSuccessProb R σ xBL xhat := by
  have hQt_meas : Measurable (fun v : Fin m → ℝ => Q.transpose *ᵥ v) :=
    (LinearMap.continuous_on_pi (toLin' Q.transpose)).measurable
  let f : (Fin m → ℝ) → (Fin n → ℝ) := fun v => Q.transpose *ᵥ v
  have hsub₁ : {v : Fin m → ℝ | xBL_orig (A *ᵥ intVecToReal xhat + v) = xhat} ⊆
      f ⁻¹' bilsVoronoiRegion ℓ u R xhat := by
    intro v hv x hx
    simp only [Set.mem_ofPred_eq] at hv
    have hmin := (hBL_orig (A *ᵥ intVecToReal xhat + v)).2 x hx
    rw [hv, bilsObjective_le_iff_qrBilsObjective_le hA hQ, qr_transformed_model hA hQ rfl] at hmin
    exact (qrBilsObjective_model_le_iff R xhat x (f v)).mp hmin
  have hsub₂ : f ⁻¹' (bilsVoronoiRegion ℓ u R xhat \ bilsBoundaryTieSet ℓ u R xhat) ⊆
      {v : Fin m → ℝ | xBL_orig (A *ᵥ intVecToReal xhat + v) = xhat} := by
    rintro v ⟨hS₂, hS₃⟩
    simp only [Set.mem_ofPred_eq]
    set x := xBL_orig (A *ᵥ intVecToReal xhat + v)
    have hx_mem : x ∈ bilsBox ℓ u := (hBL_orig _).1
    have hx_min : bilsObjective A (A *ᵥ intVecToReal xhat + v) x ≤
        bilsObjective A (A *ᵥ intVecToReal xhat + v) xhat := (hBL_orig _).2 xhat hxhat
    rw [bilsObjective_le_iff_qrBilsObjective_le hA hQ, qr_transformed_model hA hQ rfl] at hx_min
    have hle₁ := (qrBilsObjective_model_le_iff R xhat x (f v)).mpr (hS₂ x hx_mem)
    have heq : qrBilsObjective R (R *ᵥ intVecToReal xhat + f v) xhat =
        qrBilsObjective R (R *ᵥ intVecToReal xhat + f v) x := le_antisymm hle₁ hx_min
    by_contra hne
    have htie : 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ f v)) =
        ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 := by
      have hle' := (qrBilsObjective_model_le_iff R xhat x (f v)).mp heq.le
      have hge' : ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 ≤
          2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ f v)) := by
        have hsub : qrBilsObjective R (R *ᵥ intVecToReal xhat + f v) x -
            qrBilsObjective R (R *ᵥ intVecToReal xhat + f v) xhat = 0 := by linarith
        have hnorm : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := fun u => by
          rw [PiLp.norm_sq_eq_of_L2, dotProduct]
          exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
        rw [qrBilsObjective_def, qrBilsObjective_def, add_sub_cancel_left] at hsub
        set w : Fin n → ℝ := R *ᵥ (intVecToReal x - intVecToReal xhat)
        have hrew : R *ᵥ intVecToReal xhat + f v - R *ᵥ intVecToReal x = f v - w := by
          dsimp [w]; rw [mulVec_sub]; abel
        have hwv : (intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ f v) = w ⬝ᵥ f v := by
          dsimp [w]; rw [dotProduct_mulVec, vecMul_transpose]
        rw [hrew, hnorm (f v - w), hnorm (f v), sub_dotProduct, dotProduct_sub, dotProduct_sub,
          dotProduct_comm (f v) w, ← hwv, ← hnorm w] at hsub
        linarith
      exact le_antisymm hle' hge'
    exact hS₃ ⟨x, hx_mem, hne, htie⟩
  have htie_meas : MeasurableSet (bilsBoundaryTieSet ℓ u R xhat) := by
    have h : bilsBoundaryTieSet ℓ u R xhat = ⋃ x ∈ bilsBox ℓ u, ⋃ (_ : x ≠ xhat),
        {ξ : Fin n → ℝ | 2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) =
          ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2} := by
      ext ξ
      simp only [bilsBoundaryTieSet_def, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [h]
    refine (bilsBox_finite ℓ u).measurableSet_biUnion fun x _ => MeasurableSet.iUnion fun _ => ?_
    have hm : Measurable fun ξ : Fin n → ℝ =>
        2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ)) := by
      have hrew : (fun ξ : Fin n → ℝ =>
            2 * ((intVecToReal x - intVecToReal xhat) ⬝ᵥ (Rᵀ *ᵥ ξ))) =
          fun ξ : Fin n → ℝ =>
            2 * ∑ i : Fin n, (R *ᵥ (intVecToReal x - intVecToReal xhat)) i * ξ i := by
        ext ξ; rw [dotProduct_mulVec, vecMul_transpose, dotProduct]
      rw [hrew]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
    exact measurableSet_eq_fun hm measurable_const
  have hnull : gaussianVecMeasure m σ (f ⁻¹' bilsBoundaryTieSet ℓ u R xhat) = 0 := by
    rw [← Measure.map_apply hQt_meas htie_meas, map_transpose_mulVec_gaussianVecMeasure hQ σ]
    exact gaussianVecMeasure_bilsBoundaryTieSet_eq_zero ℓ u hR hσ xhat
  rw [detBILSSuccessProb_eq_measureReal hR hσ hBL hxhat, measureReal_def, measureReal_def,
    ← map_transpose_mulVec_gaussianVecMeasure hQ σ,
    Measure.map_apply hQt_meas (measurableSet_bilsVoronoiRegion ℓ u R xhat)]
  congr 1
  apply le_antisymm (measure_mono hsub₁)
  calc
    gaussianVecMeasure m σ (f ⁻¹' bilsVoronoiRegion ℓ u R xhat)
        ≤ gaussianVecMeasure m σ
            (f ⁻¹' bilsVoronoiRegion ℓ u R xhat \ f ⁻¹' bilsBoundaryTieSet ℓ u R xhat) +
          gaussianVecMeasure m σ (f ⁻¹' bilsBoundaryTieSet ℓ u R xhat) :=
      (measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)
    _ = gaussianVecMeasure m σ
          (f ⁻¹' (bilsVoronoiRegion ℓ u R xhat \ bilsBoundaryTieSet ℓ u R xhat)) := by
      rw [hnull, add_zero]; rfl
    _ ≤ gaussianVecMeasure m σ {v : Fin m → ℝ | xBL_orig (A *ᵥ intVecToReal xhat + v) = xhat} :=
      measure_mono hsub₂

/-- Under `A = Q R` with `Qᵀ Q = I_n` and nonsingular `R`, any measurable minimizer
`xBL_orig : (Fin m → ℝ) → (Fin n → ℤ)` of the original `m \times n` BILS problem `\eqref{e:BILS}`
has the same random-parameter success probability under `\eqref{e:model}` as any QR-reduced BILS
solution `xBL` under `\eqref{e:modelqr}`. -/
theorem randOriginalBILSSuccessProb_eq_qr {m n : ℕ} {ℓ u : Fin n → ℤ} (hlu : ∀ i, ℓ i ≤ u i)
    {A Q : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Q * R) (hQ : Q.transpose * Q = 1) (hR : IsUnit R.det) {σ : ℝ} (hσ : 0 < σ)
    {xBL_orig : (Fin m → ℝ) → (Fin n → ℤ)} (hxBL_meas : Measurable xBL_orig)
    (hBL_orig : ∀ y : Fin m → ℝ, xBL_orig y ∈ bilsBox ℓ u ∧
      ∀ x ∈ bilsBox ℓ u, bilsObjective A y (xBL_orig y) ≤ bilsObjective A y x)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    ((uniformOn (bilsBox ℓ u)).prod (gaussianVecMeasure m σ)).real
        {p : (Fin n → ℤ) × (Fin m → ℝ) | xBL_orig (A *ᵥ intVecToReal p.1 + p.2) = p.1} =
      randBILSSuccessProb ℓ u R σ xBL := by
  let S : Set ((Fin n → ℤ) × (Fin m → ℝ)) := {p | xBL_orig (A *ᵥ intVecToReal p.1 + p.2) = p.1}
  have hS : MeasurableSet S := by
    have hmul : Measurable fun p : (Fin n → ℤ) × (Fin m → ℝ) => A *ᵥ intVecToReal p.1 :=
      (Measurable.of_discrete (f := fun x : Fin n → ℤ => A *ᵥ intVecToReal x)).comp measurable_fst
    exact measurableSet_eq_fun (hxBL_meas.comp (hmul.add measurable_snd)) measurable_fst
  have hunif : uniformOn (bilsBox ℓ u) = Measure.uniformOfFinset (bilsFinbox ℓ u) := by
    rw [← coe_bilsFinbox, Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  rw [measureReal_def, Measure.prod_apply hS, hunif, Measure.uniformOfFinset,
    lintegral_finsetSum_measure]
  have hdirac : ∀ xbar ∈ bilsFinbox ℓ u,
      ∫⁻ x, gaussianVecMeasure m σ (Prod.mk x ⁻¹' S) ∂
          ((bilsFinbox ℓ u).card : ℝ≥0∞)⁻¹ • Measure.dirac xbar =
        ((bilsFinbox ℓ u).card : ℝ≥0∞)⁻¹ *
          gaussianVecMeasure m σ
            {v : Fin m → ℝ | xBL_orig (A *ᵥ intVecToReal xbar + v) = xbar} := by
    intro xbar _; rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]; rfl
  rw [Finset.sum_congr rfl hdirac, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, card_bilsFinbox_eq_prod hlu,
    ENNReal.toReal_sum (fun xbar _ => measure_ne_top (gaussianVecMeasure m σ) _),
    randBILSSuccessProb_eq_sum_detBILSSuccessProb hlu R σ hBL]
  congr 1
  refine Finset.sum_congr rfl fun xbar hxbar => ?_
  exact detOriginalBILSSuccessProb_eq_qr hA hQ hR hσ hBL_orig hBL
    (mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hxbar))

end Papers.arxiv_2108_00492
