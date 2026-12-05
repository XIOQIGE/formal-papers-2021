module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, David P. Woodruff,
   "The Product of Gaussian Matrices is Close to Gaussian", arXiv:2108.09887 (v1, 2021),
   https://arxiv.org/abs/2108.09887. Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09887.Preliminaries

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quadratic Trace Functionals, Derivatives, and Gaussian Monomial Moments

Shared foundation for the conditional variance bounds in Section 4.2 (`lowerbound.tex`) and
Appendix B (`appendix.tex`) of Yi Li and David P. Woodruff, *The Product of Gaussian Matrices is
Close to Gaussian* (`arXiv:2108.09887v1`), under standard Lean axioms:

- **Law of total variance and covariance combinations**:
  `variance_prod_eq_integral_variance_add_variance_integral`, `variance_add_mul_le`.
- **Quadratic trace functionals, smoothness, $L^2$ membership, and Fréchet derivatives**:
  `quadTraceFour`, `quadTraceSq`, `contDiff_quadTraceFour`, `contDiff_quadTraceSq`,
  `memLp_quadTraceFour_stdGaussianMatrix`, `memLp_quadTraceSq_stdGaussianMatrix`,
  `fderiv_quadTraceFour_single`, `fderiv_quadTraceSq_single`,
  `memLp_norm_fderiv_quadTraceFour_stdGaussianMatrix`,
  `memLp_norm_fderiv_quadTraceSq_stdGaussianMatrix`.
- **Spectral diagonalization and Gaussian monomial moments**:
  `variance_quadTraceFour_eq_diagonal`, `variance_quadTraceSq_eq_diagonal`,
  `integral_eigenvector_quadForm_eq`, `integral_prod_entries_stdGaussianMatrix`,
  `integral_four_stdGaussianMatrix`, `sum_p3_three_sq`, `sum_q3_comb`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2108_09887

/-! ### 1. Product-Measure Law of Total Variance -/

section LawOfTotalVariance

/-- **Product-measure law of total variance**:
for probability measures $\mu$ on $\alpha$ and $\nu$ on $\beta$ and any square-integrable
$F \in L^2(\mu \otimes \nu)$,
$\mathrm{Var}_{\mu \otimes \nu}(F) = \int \mathrm{Var}_\nu(F(a, \cdot)) \, d\mu(a) +
\mathrm{Var}_\mu\left(a \mapsto \int F(a, b) \, d\nu(b)\right)$. -/
theorem variance_prod_eq_integral_variance_add_variance_integral
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} (hF : MemLp F 2 (μ.prod ν)) :
    Var[F; μ.prod ν] =
      (∫ a, Var[fun b ↦ F (a, b); ν] ∂μ) + Var[fun a ↦ ∫ b, F (a, b) ∂ν; μ] := by
  let m : α → ℝ := fun a ↦ ∫ b, F (a, b) ∂ν
  let s : α → ℝ := fun a ↦ ∫ b, (F (a, b)) ^ 2 ∂ν
  have hF_int : Integrable F (μ.prod ν) := hF.integrable one_le_two
  have hF_sq : Integrable (fun z ↦ (F z) ^ 2) (μ.prod ν) := hF.integrable_sq
  have hm_int : Integrable m μ := hF_int.integral_prod_left
  have hs_int : Integrable s μ := hF_sq.integral_prod_left
  have hae_var : ∀ᵐ a ∂μ, Var[fun b ↦ F (a, b); ν] = s a - (m a) ^ 2 := by
    filter_upwards [hF.ae_memLp_prod_right] with a ha; exact variance_eq_sub ha
  have hm_sq_int : Integrable (fun a ↦ (m a) ^ 2) μ := by
    refine hs_int.mono' (hm_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hae_var] with a ha
    have hv : 0 ≤ Var[fun b ↦ F (a, b); ν] := variance_nonneg _ ν
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  have hm_mem : MemLp m 2 μ :=
    (memLp_two_iff_integrable_sq hm_int.aestronglyMeasurable).mpr hm_sq_int
  rw [variance_eq_sub hF, variance_eq_sub hm_mem, integral_congr_ae hae_var,
    integral_sub hs_int hm_sq_int, ← integral_prod (fun z ↦ (F z) ^ 2) hF_sq,
    ← integral_prod F hF_int]
  simp only [Pi.pow_apply]; ring

/-- Cauchy--Schwarz variance bound for a non-negative linear combination $a X + b Y$:
$\mathrm{Var}(a X + b Y) \le a^2 \mathrm{Var}(X) + b^2 \mathrm{Var}(Y)
+ 2 a b \sqrt{\mathrm{Var}(X)\mathrm{Var}(Y)}$. -/
theorem variance_add_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Var[fun x ↦ a * X x + b * Y x; μ] ≤
      a ^ 2 * Var[X; μ] + b ^ 2 * Var[Y; μ] +
        2 * a * b * Real.sqrt (Var[X; μ] * Var[Y; μ]) := by
  rw [show (fun x ↦ a * X x + b * Y x) = (fun x ↦ a * X x) + (fun x ↦ b * Y x) from rfl,
    variance_add (hX.const_mul a) (hY.const_mul b), variance_const_mul, variance_const_mul]
  have hcov_smul : cov[fun x ↦ a * X x, fun x ↦ b * Y x; μ] = a * b * cov[X, Y; μ] := by
    change cov[a • X, b • Y; μ] = a * b * cov[X, Y; μ]
    rw [covariance_smul_left, covariance_smul_right]; ring
  have hcs : cov[X, Y; μ] ≤ Real.sqrt (Var[X; μ] * Var[Y; μ]) := by
    rw [Real.sqrt_mul (variance_nonneg X μ)]
    exact (le_abs_self _).trans (abs_covariance_le_sqrt_variance_mul hX hY)
  rw [hcov_smul]; have hab : 0 ≤ a * b := mul_nonneg ha hb; nlinarith

end LawOfTotalVariance

/-! ### 2. Quadratic Trace Functionals, Smoothness, $L^2$ Bounds, and Fréchet Derivatives -/

section QuadraticTraceDerivatives

/-- Weighted Schatten-$4$ quadratic trace functional
$f_M(X) = \mathrm{tr}((X^\top M X)^2)$. -/
def quadTraceFour {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) : ℝ := ((Xᵀ * M * X) ^ 2).trace

/-- Definitional unfolding of `quadTraceFour`. -/
theorem quadTraceFour_def {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) : quadTraceFour M X = ((Xᵀ * M * X) ^ 2).trace := rfl

/-- Squared trace of the $M$-weighted Gram matrix
$g_M(X) = (\mathrm{tr}(X^\top M X))^2$. -/
def quadTraceSq {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) : ℝ := ((Xᵀ * M * X).trace) ^ 2

/-- Definitional unfolding of `quadTraceSq`. -/
theorem quadTraceSq_def {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) : quadTraceSq M X = ((Xᵀ * M * X).trace) ^ 2 := rfl

@[simp]
theorem quadTraceFour_one {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    quadTraceFour 1 X = schattenFourPow X := by simp [quadTraceFour_def, schattenFourPow_def]

@[simp]
theorem quadTraceSq_one {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ) :
    quadTraceSq 1 X = gramTraceSq X := by simp [quadTraceSq_def, gramTraceSq_def]

private def entryCLM {p q : ℕ} (i : Fin p) (j : Fin q) : Matrix (Fin p) (Fin q) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ G i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun G ↦ by
      change ‖G i j‖ ≤ 1 * ‖G‖
      simpa [one_mul] using Matrix.norm_apply_le_l2_opNorm G i j)

private lemma quadForm_apply_eq {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    (Xᵀ * M * X) i j = ∑ k : Fin p, ∑ l : Fin p, M k l * X k i * X l j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma contDiff_quadForm_apply {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin q) :
    ContDiff ℝ ∞ (fun X : Matrix (Fin p) (Fin q) ℝ ↦ (Xᵀ * M * X) i j) := by
  rw [show (fun X : Matrix (Fin p) (Fin q) ℝ ↦ (Xᵀ * M * X) i j) =
      fun X ↦ ∑ k : Fin p, ∑ l : Fin p, M k l * X k i * X l j from
    funext fun X ↦ quadForm_apply_eq M X i j]
  exact ContDiff.sum fun k _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_const.mul (entryCLM k i).contDiff).mul (entryCLM l j).contDiff

/-- `quadTraceFour M` is $C^\infty$-smooth on `Matrix (Fin p) (Fin q) ℝ`. -/
theorem contDiff_quadTraceFour {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ContDiff ℝ ∞ (quadTraceFour M : Matrix (Fin p) (Fin q) ℝ → ℝ) := by
  rw [show (quadTraceFour M : Matrix (Fin p) (Fin q) ℝ → ℝ) =
      fun X ↦ ∑ i : Fin q, ∑ j : Fin q, (Xᵀ * M * X) i j * (Xᵀ * M * X) j i from
    funext fun X ↦ by simp [quadTraceFour_def, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_quadForm_apply M i j).mul (contDiff_quadForm_apply M j i)

/-- `quadTraceSq M` is $C^\infty$-smooth on `Matrix (Fin p) (Fin q) ℝ`. -/
theorem contDiff_quadTraceSq {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ContDiff ℝ ∞ (quadTraceSq M : Matrix (Fin p) (Fin q) ℝ → ℝ) := by
  rw [show (quadTraceSq M : Matrix (Fin p) (Fin q) ℝ → ℝ) =
      fun X ↦ (∑ i : Fin q, (Xᵀ * M * X) i i) ^ 2 from
    funext fun X ↦ by simp [quadTraceSq_def, Matrix.trace, Matrix.diag]]
  exact (ContDiff.sum fun i _ ↦ contDiff_quadForm_apply M i i).pow 2

/-- Continuity of the matrix power trace $A \mapsto \mathrm{tr}(A^k)$. -/
theorem continuous_trace_pow {q : ℕ} (k : ℕ) :
    Continuous (fun A : Matrix (Fin q) (Fin q) ℝ ↦ (A ^ k).trace) := by
  rw [show (fun A : Matrix (Fin q) (Fin q) ℝ ↦ (A ^ k).trace) =
      fun A ↦ ∑ i : Fin q, (A ^ k) i i from funext fun A ↦ by simp [Matrix.trace, Matrix.diag]]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_id.pow k))

private lemma memLp_all_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, ∀ r : ℝ≥0, 0 < r → MemLp (f i) r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun x ↦ ∑ i ∈ s, f i x) r μ := fun r hr ↦
  memLp_finsetSum s fun i hi ↦ hf i hi r hr

private lemma memLp_all_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : ∀ r : ℝ≥0, 0 < r → MemLp f r μ) (hg : ∀ r : ℝ≥0, 0 < r → MemLp g r μ) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun x ↦ f x * g x) r μ := fun r hr ↦ by
  have hht : ENNReal.HolderTriple ((2 * r : ℝ≥0) : ℝ≥0∞) ((2 * r : ℝ≥0) : ℝ≥0∞) (r : ℝ≥0∞) := by
    rw [ENNReal.holderTriple_coe_iff hr.ne', ← NNReal.holderTriple_coe_iff, Real.holderTriple_iff]
    have hr_pos : (0 : ℝ) < r := hr
    refine ⟨?_, by positivity, by positivity⟩; push_cast; field_simp; ring
  exact (hf (2 * r) (mul_pos two_pos hr)).fun_mul (hg (2 * r) (mul_pos two_pos hr))

private lemma memLp_all_entry_stdGaussianMatrix (p q : ℕ) (i : Fin p) (j : Fin q) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i j) r
      (stdGaussianMatrix p q) := fun r _ ↦
  (memLp_id_gaussianReal r).comp_measurePreserving
    ((measurePreserving_eval (fun _ : Fin p × Fin q ↦ gaussianReal 0 1) (i, j)).comp
      (measurePreserving_entry_stdGaussianMatrix p q))

private lemma memLp_all_quadForm_apply {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (i j : Fin q) :
    ∀ r : ℝ≥0, 0 < r → MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * M * G) i j) r
      (stdGaussianMatrix p q) := by
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * M * G) i j) =
      fun G ↦ ∑ k : Fin p, ∑ l : Fin p, M k l * (G k i * G l j) from funext fun G ↦ by
    rw [quadForm_apply_eq]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring]
  exact memLp_all_finsetSum Finset.univ fun k _ ↦ memLp_all_finsetSum Finset.univ fun l _ ↦
    fun r hr ↦ (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q k i)
      (memLp_all_entry_stdGaussianMatrix p q l j) r hr).const_mul (M k l)

/-- `quadTraceFour M` belongs to $L^2(\mathcal{G}_{p, q})$. -/
theorem memLp_quadTraceFour_stdGaussianMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (quadTraceFour M : Matrix (Fin p) (Fin q) ℝ → ℝ) 2 (stdGaussianMatrix p q) := by
  rw [show (quadTraceFour M : Matrix (Fin p) (Fin q) ℝ → ℝ) =
      fun G ↦ ∑ i : Fin q, ∑ j : Fin q, (Gᵀ * M * G) i j * (Gᵀ * M * G) j i from
    funext fun G ↦ by simp [quadTraceFour_def, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]]
  exact memLp_all_finsetSum Finset.univ (fun i _ ↦ memLp_all_finsetSum Finset.univ fun j _ ↦
    memLp_all_mul (memLp_all_quadForm_apply M i j) (memLp_all_quadForm_apply M j i)) 2 two_pos

/-- `quadTraceSq M` belongs to $L^2(\mathcal{G}_{p, q})$. -/
theorem memLp_quadTraceSq_stdGaussianMatrix {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    MemLp (quadTraceSq M : Matrix (Fin p) (Fin q) ℝ → ℝ) 2 (stdGaussianMatrix p q) := by
  have htr : ∀ r : ℝ≥0, 0 < r →
      MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * M * G).trace) r (stdGaussianMatrix p q) := by
    rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦ (Gᵀ * M * G).trace) =
        fun G ↦ ∑ i : Fin q, (Gᵀ * M * G) i i from
      funext fun G ↦ by simp [Matrix.trace, Matrix.diag]]
    exact memLp_all_finsetSum Finset.univ fun i _ ↦ memLp_all_quadForm_apply M i i
  rw [show (quadTraceSq M : Matrix (Fin p) (Fin q) ℝ → ℝ) =
      fun G ↦ (Gᵀ * M * G).trace * (Gᵀ * M * G).trace from
    funext fun G ↦ by simp [quadTraceSq_def, sq]]
  exact memLp_all_mul htr htr 2 two_pos

private lemma hasDerivAt_quartic_zero (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) (0 + c₁ * 1) 0 :=
    (hasDerivAt_const 0 c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)
  have h2 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2)
      (0 + c₁ * 1 + c₂ * (2 * (0 : ℝ) ^ 1)) 0 :=
    h1.add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)
  have h3 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3)
      (0 + c₁ * 1 + c₂ * (2 * (0 : ℝ) ^ 1) + c₃ * (3 * (0 : ℝ) ^ 2)) 0 :=
    h2.add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c₃)
  have h4 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
      (0 + c₁ * 1 + c₂ * (2 * (0 : ℝ) ^ 1) + c₃ * (3 * (0 : ℝ) ^ 2) + c₄ * (4 * (0 : ℝ) ^ 3)) 0 :=
    h3.add ((hasDerivAt_pow 4 (0 : ℝ)).const_mul c₄)
  convert h4 using 1; ring

private lemma hasDerivAt_comp_add_single_zero {p q : ℕ} {f : Matrix (Fin p) (Fin q) ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (X : Matrix (Fin p) (Fin q) ℝ) (r : Fin p) (s : Fin q) :
    HasDerivAt (fun t : ℝ ↦ f (X + t • Matrix.single r s 1))
      (fderiv ℝ f X (Matrix.single r s 1)) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ X + t • Matrix.single r s 1) (Matrix.single r s 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Matrix.single r s 1)).const_add X
  have hfX : HasFDerivAt f (fderiv ℝ f X) (X + (0 : ℝ) • Matrix.single r s 1) := by
    simpa using (hf.differentiable (by simp) X).hasFDerivAt
  exact hfX.comp_hasDerivAt 0 hγ

private lemma quadForm_add_smul {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (X H : Matrix (Fin p) (Fin q) ℝ) (t : ℝ) :
    (X + t • H)ᵀ * M * (X + t • H) =
      Xᵀ * M * X + t • (Hᵀ * M * X + Xᵀ * M * H) + (t ^ 2) • (Hᵀ * M * H) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, sq, add_assoc]

private lemma trace_mul_single_one {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin n) (s : Fin m) : (P * Matrix.single r s (1 : ℝ)).trace = P s r := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single r]; · simp
    · intro k _ hkr; simp [Ne.symm hkr]
    · simp
  · intro i _ his; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm his]
  · simp

/-- **Directional Fréchet derivative of `quadTraceFour M` along $E_{r s}$**:
for any symmetric matrix $M \in \mathbb{R}^{p \times p}$ ($M^\top = M$),
$D(\mathrm{tr}((X^\top M X)^2))(X)[E_{r s}] = 4 (M X X^\top M X)_{r s}$. -/
theorem fderiv_quadTraceFour_single {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : Mᵀ = M) (X : Matrix (Fin p) (Fin q) ℝ) (r : Fin p) (s : Fin q) :
    fderiv ℝ (quadTraceFour M) X (Matrix.single r s 1) = 4 * (M * X * Xᵀ * M * X) r s := by
  let H : Matrix (Fin p) (Fin q) ℝ := Matrix.single r s 1
  let A := Xᵀ * M * X; let B := Hᵀ * M * X + Xᵀ * M * H; let C := Hᵀ * M * H
  have hd1 := hasDerivAt_comp_add_single_zero (contDiff_quadTraceFour M) X r s
  have hd2 : HasDerivAt (fun t : ℝ ↦ quadTraceFour M (X + t • H)) (A * B + B * A).trace 0 := by
    rw [show (fun t : ℝ ↦ quadTraceFour M (X + t • H)) =
        fun t ↦ (A * A).trace + (A * B + B * A).trace * t +
          (B * B + A * C + C * A).trace * t ^ 2 + (B * C + C * B).trace * t ^ 3 +
          (C * C).trace * t ^ 4 from funext fun t ↦ by
      rw [quadTraceFour_def, quadForm_add_smul, sq]
      simp only [A, B, C, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring]
    exact hasDerivAt_quartic_zero _ _ _ _ _
  have hA_symm : Aᵀ = A := by simp [A, Matrix.transpose_mul, hM, Matrix.mul_assoc]
  have hterm1 : (A * (Hᵀ * M * X)).trace = (A * (Xᵀ * M * H)).trace := by
    calc (A * (Hᵀ * M * X)).trace = ((A * (Hᵀ * M * X))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((Xᵀ * M * H) * A).trace := by
          simp [Matrix.transpose_mul, hM, hA_symm, Matrix.mul_assoc]
      _ = (A * (Xᵀ * M * H)).trace := Matrix.trace_mul_comm _ _
  have hsingle : (A * (Xᵀ * M * H)).trace = (M * X * Xᵀ * M * X) r s := by
    rw [show A * (Xᵀ * M * H) = (Xᵀ * M * X * Xᵀ * M) * H by simp [A, Matrix.mul_assoc],
      trace_mul_single_one]
    have htr : (Xᵀ * M * X * Xᵀ * M)ᵀ = M * X * Xᵀ * M * X := by
      simp [Matrix.transpose_mul, hM, Matrix.mul_assoc]
    simpa [Matrix.transpose_apply] using congrArg (fun Q : Matrix (Fin p) (Fin q) ℝ ↦ Q r s) htr
  rw [hd1.unique hd2, Matrix.trace_add, Matrix.trace_mul_comm B A]
  simp only [B, Matrix.mul_add, Matrix.trace_add, hterm1, hsingle]; ring

/-- **Directional Fréchet derivative of `quadTraceSq M` along $E_{r s}$**:
for any symmetric matrix $M \in \mathbb{R}^{p \times p}$ ($M^\top = M$),
$D((\mathrm{tr}(X^\top M X))^2)(X)[E_{r s}] = 4 \, \mathrm{tr}(X^\top M X) (M X)_{r s}$. -/
theorem fderiv_quadTraceSq_single {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : Mᵀ = M) (X : Matrix (Fin p) (Fin q) ℝ) (r : Fin p) (s : Fin q) :
    fderiv ℝ (quadTraceSq M) X (Matrix.single r s 1) =
      4 * (Xᵀ * M * X).trace * (M * X) r s := by
  let H : Matrix (Fin p) (Fin q) ℝ := Matrix.single r s 1
  let a := (Xᵀ * M * X).trace; let b := (Hᵀ * M * X + Xᵀ * M * H).trace; let c := (Hᵀ * M * H).trace
  have hd1 := hasDerivAt_comp_add_single_zero (contDiff_quadTraceSq M) X r s
  have hd2 : HasDerivAt (fun t : ℝ ↦ quadTraceSq M (X + t • H)) (2 * a * b) 0 := by
    rw [show (fun t : ℝ ↦ quadTraceSq M (X + t • H)) =
        fun t ↦ a ^ 2 + (2 * a * b) * t + (b ^ 2 + 2 * a * c) * t ^ 2 +
          (2 * b * c) * t ^ 3 + c ^ 2 * t ^ 4 from funext fun t ↦ by
      rw [quadTraceSq_def, quadForm_add_smul]
      simp only [a, b, c, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring]
    exact hasDerivAt_quartic_zero _ _ _ _ _
  have hcross : (Hᵀ * M * X).trace = (Xᵀ * M * H).trace := by
    calc (Hᵀ * M * X).trace = ((Hᵀ * M * X)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Xᵀ * M * H).trace := by simp [Matrix.transpose_mul, hM, Matrix.mul_assoc]
  have hsingle : (Xᵀ * M * H).trace = (M * X) r s := by
    rw [trace_mul_single_one]
    have htr : (Xᵀ * M)ᵀ = M * X := by simp [Matrix.transpose_mul, hM]
    simpa [Matrix.transpose_apply] using congrArg (fun Q : Matrix (Fin p) (Fin q) ℝ ↦ Q r s) htr
  rw [hd1.unique hd2]; dsimp [a, b]; rw [Matrix.trace_add, hcross, hsingle]; ring

private lemma memLp_norm_fderiv_of_single {p q : ℕ} {f : Matrix (Fin p) (Fin q) ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hs : ∀ r s, MemLp (fun G ↦ fderiv ℝ f G (Matrix.single r s 1)) 2 (stdGaussianMatrix p q)) :
    MemLp (fun G ↦ ‖fderiv ℝ f G‖) 2 (stdGaussianMatrix p q) := by
  have hop (T : Matrix (Fin p) (Fin q) ℝ →L[ℝ] ℝ) :
      ‖T‖ ≤ ∑ r : Fin p, ∑ s : Fin q, |T (Matrix.single r s 1)| := by
    refine ContinuousLinearMap.opNorm_le_bound T
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun H ↦ ?_
    have hH : H = ∑ r : Fin p, ∑ s : Fin q, H r s • Matrix.single r s (1 : ℝ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single H]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ext i j; simp [Matrix.single_apply]
    have hTH : T H = ∑ r : Fin p, ∑ s : Fin q, H r s * T (Matrix.single r s 1) := by
      conv_lhs => rw [hH]
      simp only [map_sum, map_smul, smul_eq_mul]
    calc ‖T H‖ = |∑ r : Fin p, ∑ s : Fin q, H r s * T (Matrix.single r s 1)| := by
          rw [Real.norm_eq_abs, hTH]
      _ ≤ ∑ r : Fin p, ∑ s : Fin q, |H r s * T (Matrix.single r s 1)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ r : Fin p, ∑ s : Fin q, ‖H‖ * |T (Matrix.single r s 1)| :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right
              ((Real.norm_eq_abs _).symm.trans_le (Matrix.norm_apply_le_l2_opNorm H r s))
              (abs_nonneg _)
      _ = (∑ r : Fin p, ∑ s : Fin q, |T (Matrix.single r s 1)|) * ‖H‖ := by
          simp_rw [← Finset.mul_sum]; ring
  have hsum : MemLp (fun G : Matrix (Fin p) (Fin q) ℝ ↦
      ∑ r : Fin p, ∑ s : Fin q, |fderiv ℝ f G (Matrix.single r s 1)|) 2 (stdGaussianMatrix p q) :=
    memLp_finsetSum Finset.univ fun r _ ↦ memLp_finsetSum Finset.univ fun s _ ↦ (hs r s).abs
  exact hsum.mono' ((hf.continuous_fderiv (by simp)).norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun G ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ f G))]
      exact hop (fderiv ℝ f G))

/-- For symmetric $M$, `‖fderiv ℝ (quadTraceFour M) ·‖` lies in $L^2(\mathcal{G}_{p, q})$. -/
theorem memLp_norm_fderiv_quadTraceFour_stdGaussianMatrix {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) :
    MemLp (fun G ↦ ‖fderiv ℝ (quadTraceFour M) G‖) 2 (stdGaussianMatrix p q) := by
  refine memLp_norm_fderiv_of_single (contDiff_quadTraceFour M) fun r s ↦ ?_
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
      fderiv ℝ (quadTraceFour M) G (Matrix.single r s 1)) =
      fun G ↦ ∑ j : Fin q, ∑ l : Fin p, (4 * M r l) * ((Gᵀ * M * G) s j * G l j) from
    funext fun G ↦ by
      rw [fderiv_quadTraceFour_single hM G r s,
        show M * G * Gᵀ * M * G = (M * G) * (Gᵀ * M * G) by simp [Matrix.mul_assoc]]
      have hsym : (Gᵀ * M * G)ᵀ = Gᵀ * M * G := by
        simp [Matrix.transpose_mul, hM, Matrix.mul_assoc]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hjs : (Gᵀ * M * G) j s = (Gᵀ * M * G) s j := by
        simpa [Matrix.transpose_apply] using
          congrArg (fun Q : Matrix (Fin q) (Fin q) ℝ ↦ Q s j) hsym
      rw [hjs]; ring]
  exact memLp_all_finsetSum Finset.univ (fun j _ ↦ memLp_all_finsetSum Finset.univ fun l _ ↦
    fun r' hr' ↦ (memLp_all_mul (memLp_all_quadForm_apply M s j)
      (memLp_all_entry_stdGaussianMatrix p q l j) r' hr').const_mul (4 * M r l)) 2 two_pos

/-- For symmetric $M$, `‖fderiv ℝ (quadTraceSq M) ·‖` lies in $L^2(\mathcal{G}_{p, q})$. -/
theorem memLp_norm_fderiv_quadTraceSq_stdGaussianMatrix {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) :
    MemLp (fun G ↦ ‖fderiv ℝ (quadTraceSq M) G‖) 2 (stdGaussianMatrix p q) := by
  refine memLp_norm_fderiv_of_single (contDiff_quadTraceSq M) fun r s ↦ ?_
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦
      fderiv ℝ (quadTraceSq M) G (Matrix.single r s 1)) =
      fun G ↦ ∑ j : Fin q, ∑ l : Fin p, (4 * M r l) * ((Gᵀ * M * G) j j * G l s) from
    funext fun G ↦ by
      have hMG : (M * G) r s = ∑ l : Fin p, M r l * G l s := Matrix.mul_apply
      have htr : (Gᵀ * M * G).trace = ∑ j : Fin q, (Gᵀ * M * G) j j := by
        simp [Matrix.trace, Matrix.diag]
      rw [fderiv_quadTraceSq_single hM G r s, htr, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hMG, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring]
  exact memLp_all_finsetSum Finset.univ (fun j _ ↦ memLp_all_finsetSum Finset.univ fun l _ ↦
    fun r' hr' ↦ (memLp_all_mul (memLp_all_quadForm_apply M j j)
      (memLp_all_entry_stdGaussianMatrix p q l s) r' hr').const_mul (4 * M r l)) 2 two_pos

end QuadraticTraceDerivatives

/-! ### 3. Spectral Diagonalization and Gaussian Monomial Moments -/

section SpectralAndGaussianMoments

private lemma measurePreserving_eigenvectorUnitary_transpose_mul {p q : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    MeasurePreserving
      (fun G : Matrix (Fin p) (Fin q) ℝ ↦
        (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * G)
      (stdGaussianMatrix p q) (stdGaussianMatrix p q) := by
  let U : Matrix (Fin p) (Fin p) ℝ := hM.eigenvectorUnitary
  have hU : (Uᵀ)ᵀ * Uᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.transpose_transpose] using
      (Matrix.mem_unitaryGroup_iff).mp hM.eigenvectorUnitary.2
  exact measurePreserving_mul_left_stdGaussianMatrix hU

private lemma quadForm_eigenvector_eq {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) (G : Matrix (Fin p) (Fin q) ℝ) :
    Gᵀ * M * G = ((hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * G)ᵀ *
      diagonal hM.eigenvalues * ((hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * G) := by
  have hspec := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  conv_lhs => rw [hspec]
  simp [Matrix.star_eq_conjTranspose, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Spectral diagonalization of `Var[quadTraceFour M]`**:
for any real symmetric matrix $M$, orthogonal invariance of $\mathcal{G}_{p, q}$ reduces
$\mathrm{Var}(\mathrm{tr}((G^\top M G)^2))$ to the diagonal matrix of eigenvalues of $M$. -/
theorem variance_quadTraceFour_eq_diagonal {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) :
    Var[quadTraceFour M; stdGaussianMatrix p q] =
      Var[quadTraceFour (diagonal hM.eigenvalues); stdGaussianMatrix p q] := by
  have hmp := measurePreserving_eigenvectorUnitary_transpose_mul (q := q) hM
  have hcomp : quadTraceFour M =
      quadTraceFour (diagonal hM.eigenvalues) ∘
        fun G : Matrix (Fin p) (Fin q) ℝ ↦
          (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * G := funext fun G ↦ by
    simp only [Function.comp_apply, quadTraceFour_def, quadForm_eigenvector_eq hM G]
  rw [hcomp, ← variance_map (contDiff_quadTraceFour _).continuous.measurable.aemeasurable
    hmp.measurable.aemeasurable, hmp.map_eq]

/-- **Spectral diagonalization of `Var[quadTraceSq M]`**:
for any real symmetric matrix $M$, orthogonal invariance of $\mathcal{G}_{p, q}$ reduces
$\mathrm{Var}((\mathrm{tr}(G^\top M G))^2)$ to the diagonal matrix of eigenvalues of $M$. -/
theorem variance_quadTraceSq_eq_diagonal {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) :
    Var[quadTraceSq M; stdGaussianMatrix p q] =
      Var[quadTraceSq (diagonal hM.eigenvalues); stdGaussianMatrix p q] := by
  have hmp := measurePreserving_eigenvectorUnitary_transpose_mul (q := q) hM
  have hcomp : quadTraceSq M =
      quadTraceSq (diagonal hM.eigenvalues) ∘
        fun G : Matrix (Fin p) (Fin q) ℝ ↦
          (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * G := funext fun G ↦ by
    simp only [Function.comp_apply, quadTraceSq_def, quadForm_eigenvector_eq hM G]
  rw [hcomp, ← variance_map (contDiff_quadTraceSq _).continuous.measurable.aemeasurable
    hmp.measurable.aemeasurable, hmp.map_eq]

/-- Spectral diagonalization of expectations of continuous functions of $G^\top M G$ under
$\mathcal{G}_{p, q}$. -/
theorem integral_eigenvector_quadForm_eq {p q : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsHermitian) {f : Matrix (Fin q) (Fin q) ℝ → ℝ} (hf : Continuous f) :
    ∫ G, f (Gᵀ * M * G) ∂(stdGaussianMatrix p q) =
      ∫ G, f (Gᵀ * diagonal hM.eigenvalues * G) ∂(stdGaussianMatrix p q) := by
  have hmp := measurePreserving_eigenvectorUnitary_transpose_mul (q := q) hM
  have hcont : Continuous fun G : Matrix (Fin p) (Fin q) ℝ ↦
      f (Gᵀ * diagonal hM.eigenvalues * G) :=
    hf.comp ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)
  have hmap := integral_map (μ := stdGaussianMatrix p q) hmp.measurable.aemeasurable
    hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun G ↦ by
    dsimp only [Function.comp_apply]; rw [quadForm_eigenvector_eq hM G])

/-- Entry formula for the diagonal quadratic form $G^\top \mathrm{diag}(\lambda) G$. -/
theorem quadForm_diagonal_apply {p q : ℕ} (lam : Fin p → ℝ)
    (G : Matrix (Fin p) (Fin q) ℝ) (i j : Fin q) :
    (Gᵀ * diagonal lam * G) i j = ∑ k : Fin p, lam k * G k i * G k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [mul_comm, mul_left_comm]

/-- Cauchy--Schwarz bound $\sum_i \lambda_i^3 \le \sqrt{\sum_i \lambda_i^2}
\sqrt{\sum_i \lambda_i^4}$ for non-negative $\lambda_i \ge 0$. -/
theorem sum_cube_le_sqrt_sum_sq_mul_sqrt_sum_pow_four {p : ℕ} {lam : Fin p → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) :
    ∑ i : Fin p, (lam i) ^ 3 ≤
      Real.sqrt (∑ i : Fin p, (lam i) ^ 2) * Real.sqrt (∑ i : Fin p, (lam i) ^ 4) := by
  have hsq := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin p ↦ lam i) (fun i : Fin p ↦ (lam i) ^ 2))
  rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _)),
    Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  refine (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)).trans (hsq.trans (le_of_eq ?_))
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integral_sq_g01 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1

private lemma integral_pow_four_g01 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := integral_sub_pow_two_mul_gaussianReal 0 1 2
  norm_num [Nat.doubleFactorial] at h; simpa using h

private lemma integral_pow_six_g01 : ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h := integral_sub_pow_two_mul_gaussianReal 0 1 3
  norm_num [Nat.doubleFactorial] at h; simpa using h

private lemma prod_gaussian_pow_subset {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (S : Finset ι) (hS : ∀ k ∉ S, e k = 0) :
    (∏ k : ι, ∫ t : ℝ, t ^ e k ∂(gaussianReal 0 1)) =
      ∏ k ∈ S, ∫ t : ℝ, t ^ e k ∂(gaussianReal 0 1) := by
  rw [← Finset.prod_subset (Finset.subset_univ S)]; intro k _ hkS; simp [hS k hkS]

/-- Product-moment factorization for monomials of independent Gaussian matrix entries. -/
theorem integral_prod_entries_stdGaussianMatrix {p q : ℕ} (c : Fin p × Fin q → ℕ) :
    (∫ G : Matrix (Fin p) (Fin q) ℝ, ∏ k : Fin p × Fin q, G k.1 k.2 ^ c k
        ∂(stdGaussianMatrix p q)) =
      ∏ k : Fin p × Fin q, ∫ t : ℝ, t ^ c k ∂(gaussianReal 0 1) := by
  have hmp := measurePreserving_entry_stdGaussianMatrix p q
  have hcont : Continuous fun x : Fin p × Fin q → ℝ ↦ ∏ k, x k ^ c k := by fun_prop
  have h1 := integral_map (μ := stdGaussianMatrix p q) hmp.measurable.aemeasurable
    hcont.aestronglyMeasurable
  rw [hmp.map_eq, integral_fintype_prod_eq_prod (fun k t ↦ t ^ c k)] at h1
  exact h1.symm

private lemma prod_pow_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (a : ι) (m : ℕ) : ∏ k : ι, x k ^ (if k = a then m else 0) = x a ^ m := by
  simp [Finset.prod_ite_eq']

private lemma ite_and_one_zero (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma prod_three_sq_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι) :
    (∏ k : ι, ∫ t : ℝ,
        t ^ ((if k = a then 2 else 0) + (if k = b then 2 else 0) + (if k = c then 2 else 0))
        ∂(gaussianReal 0 1)) =
      1 + 2 * (if a = b then 1 else 0) + 2 * (if a = c then 1 else 0) +
        2 * (if b = c then 1 else 0) + 8 * (if a = b ∧ a = c then 1 else 0) := by
  let e : ι → ℕ := fun k ↦
    (if k = a then 2 else 0) + (if k = b then 2 else 0) + (if k = c then 2 else 0)
  change (∏ k : ι, ∫ t : ℝ, t ^ e k ∂(gaussianReal 0 1)) = _
  rw [prod_gaussian_pow_subset e {a, b, c} (fun k hk ↦ by simp_all [e])]
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
  · subst hab hac; simp [e, integral_pow_six_g01]; norm_num
  · exact absurd (hab.symm.trans hac) hbc
  · exact absurd (hab.trans hbc) hac
  · subst hab; simp [Finset.prod_pair hac, e, hac, Ne.symm hac, integral_pow_four_g01,
      integral_sq_g01]; norm_num
  · exact absurd (hac.trans hbc.symm) hab
  · subst hac; simp [e, hab, Ne.symm hab, integral_pow_four_g01, integral_sq_g01]; norm_num
  · subst hbc
    rw [show ({a, b, b} : Finset ι) = {a, b} by ext; simp, Finset.prod_pair hab]
    simp [e, hab, Ne.symm hab, integral_sq_g01, integral_pow_four_g01]; norm_num
  · have h1 : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]
    rw [Finset.prod_insert h1, Finset.prod_pair hbc]
    simp [e, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc, integral_sq_g01]

private lemma integral_three_sq_stdGaussianMatrix {p q : ℕ}
    (r₁ r₂ r₃ : Fin p) (s₁ s₂ s₃ : Fin q) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G r₁ s₁ ^ 2 * G r₂ s₂ ^ 2 * G r₃ s₃ ^ 2
        ∂(stdGaussianMatrix p q) =
      1 + 2 * (if r₁ = r₂ ∧ s₁ = s₂ then 1 else 0) +
        2 * (if r₁ = r₃ ∧ s₁ = s₃ then 1 else 0) +
        2 * (if r₂ = r₃ ∧ s₂ = s₃ then 1 else 0) +
        8 * (if (r₁ = r₂ ∧ s₁ = s₂) ∧ (r₁ = r₃ ∧ s₁ = s₃) then 1 else 0) := by
  let a := (r₁, s₁); let b := (r₂, s₂); let c := (r₃, s₃)
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G r₁ s₁ ^ 2 * G r₂ s₂ ^ 2 * G r₃ s₃ ^ 2) =
      fun G ↦ ∏ k : Fin p × Fin q, G k.1 k.2 ^
        ((if k = a then 2 else 0) + (if k = b then 2 else 0) + (if k = c then 2 else 0)) from
    funext fun G ↦ by
      simp only [pow_add, Finset.prod_mul_distrib,
        prod_pow_ite_eq (fun k : Fin p × Fin q ↦ G k.1 k.2)]; rfl,
    integral_prod_entries_stdGaussianMatrix, prod_three_sq_gaussian]
  simp [a, b, c, Prod.ext_iff]

private lemma prod_four_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (a₁ a₂ a₃ a₄ : ι) :
    (∏ k : ι, ∫ t : ℝ,
        t ^ ((if k = a₁ then 1 else 0) + (if k = a₂ then 1 else 0) +
          (if k = a₃ then 1 else 0) + (if k = a₄ then 1 else 0))
        ∂(gaussianReal 0 1)) =
      (if a₁ = a₂ ∧ a₃ = a₄ then 1 else 0) + (if a₁ = a₃ ∧ a₂ = a₄ then 1 else 0) +
        (if a₁ = a₄ ∧ a₂ = a₃ then 1 else 0) := by
  let c : ι → ℕ := fun k ↦
    (if k = a₁ then 1 else 0) + (if k = a₂ then 1 else 0) +
    (if k = a₃ then 1 else 0) + (if k = a₄ then 1 else 0)
  change (∏ k : ι, ∫ t : ℝ, t ^ c k ∂(gaussianReal 0 1)) = _
  have hzero (u : ι) (hu : c u = 1) : ∏ k, ∫ t : ℝ, t ^ c k ∂gaussianReal 0 1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
  have hpair {u v : ι} (huv : u ≠ v) (hu : c u = 2) (hv : c v = 2)
      (hrest : ∀ k, k ≠ u → k ≠ v → c k = 0) :
      ∏ k, ∫ t : ℝ, t ^ c k ∂gaussianReal 0 1 = 1 := by
    rw [prod_gaussian_pow_subset c {u, v} (fun k hk ↦ by simp_all),
      Finset.prod_pair huv, hu, hv, integral_sq_g01, mul_one]
  by_cases h12 : a₁ = a₂
  · subst h12; by_cases h13 : a₁ = a₃
    · subst h13; by_cases h14 : a₁ = a₄
      · subst h14; rw [prod_gaussian_pow_subset c {a₁} (fun k hk ↦ by simp_all [c])]
        simp [c, integral_pow_four_g01]; norm_num
      · rw [hzero a₄ (by simp [c, Ne.symm h14])]; simp [h14]
    · by_cases h34 : a₃ = a₄
      · subst h34; rw [hpair h13 (by simp [c, h13]) (by simp [c, Ne.symm h13])
          (fun k hk1 hk3 ↦ by simp [c, hk1, hk3])]; simp [h13]
      · rw [hzero a₃ (by simp [c, Ne.symm h13, h34])]; simp [h13, h34]
  · by_cases h13 : a₁ = a₃
    · subst h13; by_cases h24 : a₂ = a₄
      · subst h24; rw [hpair h12 (by simp [c, h12]) (by simp [c, Ne.symm h12])
          (fun k hk1 hk2 ↦ by simp [c, hk1, hk2])]; simp [h12]
      · rw [hzero a₂ (by simp [c, Ne.symm h12, h24])]; simp [h12, Ne.symm h12, h24]
    · by_cases h14 : a₁ = a₄
      · subst h14; by_cases h23 : a₂ = a₃
        · subst h23; rw [hpair h12 (by simp [c, h12]) (by simp [c, Ne.symm h12])
            (fun k hk1 hk2 ↦ by simp [c, hk1, hk2])]; simp [h12]
        · rw [hzero a₂ (by simp [c, Ne.symm h12, h23])]; simp [h12, Ne.symm h12, h23]
      · rw [hzero a₁ (by simp [c, h12, h13, h14])]; simp [h12, h13, h14]

/-- 4-point Wick formula for entries of `stdGaussianMatrix p q`. -/
theorem integral_four_stdGaussianMatrix {p q : ℕ}
    (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    ∫ G : Matrix (Fin p) (Fin q) ℝ, G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄
        ∂(stdGaussianMatrix p q) =
      (if i₁ = i₂ ∧ j₁ = j₂ ∧ i₃ = i₄ ∧ j₃ = j₄ then 1 else 0) +
      (if i₁ = i₃ ∧ j₁ = j₃ ∧ i₂ = i₄ ∧ j₂ = j₄ then 1 else 0) +
      (if i₁ = i₄ ∧ j₁ = j₄ ∧ i₂ = i₃ ∧ j₂ = j₃ then 1 else 0) := by
  let a₁ := (i₁, j₁); let a₂ := (i₂, j₂); let a₃ := (i₃, j₃); let a₄ := (i₄, j₄)
  rw [show (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄) =
      fun G ↦ ∏ k : Fin p × Fin q, G k.1 k.2 ^
        ((if k = a₁ then 1 else 0) + (if k = a₂ then 1 else 0) +
          (if k = a₃ then 1 else 0) + (if k = a₄ then 1 else 0)) from funext fun G ↦ by
    simp only [pow_add, pow_one, Finset.prod_mul_distrib,
      prod_pow_ite_eq (fun k : Fin p × Fin q ↦ G k.1 k.2)]; rfl,
    integral_prod_entries_stdGaussianMatrix, prod_four_gaussian]
  simp only [a₁, a₂, a₃, a₄, Prod.ext_iff, and_assoc]

/-- Any product of 4 Gaussian matrix entries is integrable under `stdGaussianMatrix p q`. -/
theorem integrable_four_entries_stdGaussianMatrix {p q : ℕ}
    (i₁ i₂ i₃ i₄ : Fin p) (j₁ j₂ j₃ j₄ : Fin q) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦ G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄)
      (stdGaussianMatrix p q) := by
  have hm := memLp_all_mul
    (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q i₁ j₁)
      (memLp_all_entry_stdGaussianMatrix p q i₂ j₂))
    (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q i₃ j₃)
      (memLp_all_entry_stdGaussianMatrix p q i₄ j₄)) 1 one_pos
  exact (memLp_one_iff_integrable.mp (by simpa using hm)).congr
    (Filter.Eventually.of_forall fun G ↦ by ring)

/-- Any product of 6 Gaussian matrix entries is integrable under `stdGaussianMatrix p q`. -/
theorem integrable_six_entries_stdGaussianMatrix {p q : ℕ}
    (i₁ i₂ i₃ i₄ i₅ i₆ : Fin p) (j₁ j₂ j₃ j₄ j₅ j₆ : Fin q) :
    Integrable (fun G : Matrix (Fin p) (Fin q) ℝ ↦
      G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄ * G i₅ j₅ * G i₆ j₆)
      (stdGaussianMatrix p q) := by
  have hm := memLp_all_mul (memLp_all_mul
      (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q i₁ j₁)
        (memLp_all_entry_stdGaussianMatrix p q i₂ j₂))
      (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q i₃ j₃)
        (memLp_all_entry_stdGaussianMatrix p q i₄ j₄)))
    (memLp_all_mul (memLp_all_entry_stdGaussianMatrix p q i₅ j₅)
      (memLp_all_entry_stdGaussianMatrix p q i₆ j₆)) 1 one_pos
  exact (memLp_one_iff_integrable.mp (by simpa using hm)).congr
    (Filter.Eventually.of_forall fun G ↦ by ring)

/-- Commutes integration with a four-fold finite sum over `Fin q` and `Fin p`. -/
theorem integral_finsetSum4_stdGaussianMatrix {p q : ℕ}
    (f : Fin q → Fin q → Fin p → Fin p → Matrix (Fin p) (Fin q) ℝ → ℝ)
    (hint : ∀ i j k l, Integrable (f i j k l) (stdGaussianMatrix p q)) :
    (∫ G, ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p, f i j k l G
        ∂(stdGaussianMatrix p q)) =
      ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
        ∫ G, f i j k l G ∂(stdGaussianMatrix p q) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      hint i j k l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint i j k l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    hint i j k l]
  exact Finset.sum_congr rfl fun k _ ↦ integral_finsetSum Finset.univ fun l _ ↦ hint i j k l

/-- Expansion of the square of a double sum into a four-fold sum. -/
theorem sq_sum2_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i : ι, ∑ k : κ, f i k) ^ 2 =
      ∑ i : ι, ∑ j : ι, ∑ k : κ, ∑ l : κ, f i k * f j l := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

private lemma sum_p3_const {p : ℕ} (lam : Fin p → ℝ) :
    ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p, (lam r) ^ 2 * lam u * lam u' =
      (∑ i : Fin p, lam i) ^ 2 * (∑ i : Fin p, (lam i) ^ 2) := by
  simp only [sq, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Diagonal-pair cubic-linear identity $\sum_{r, u, u'} \lambda_r^2 \lambda_u \lambda_{u'}
\mathbf{1}_{r=u} = (\sum_i \lambda_i) (\sum_i \lambda_i^3)$. -/
theorem sum_p3_ru {p : ℕ} (lam : Fin p → ℝ) :
    ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        (lam r) ^ 2 * lam u * lam u' * (if r = u then (1 : ℝ) else 0) =
      (∑ i : Fin p, lam i) * (∑ i : Fin p, (lam i) ^ 3) := by
  have h1 (r u : Fin p) : ∑ u' : Fin p,
      (lam r) ^ 2 * lam u * lam u' * (if r = u then (1 : ℝ) else 0) =
      (if r = u then (lam r) ^ 3 * (∑ u' : Fin p, lam u') else 0) := by
    by_cases h : r = u
    · subst h; simp only [ite_true, mul_one, ← Finset.mul_sum]; ring
    · simp [h]
  simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, mul_comm]

/-- Diagonal-pair quadratic identity $\sum_{r, u, u'} \lambda_r^2 \lambda_u \lambda_{u'}
\mathbf{1}_{u=u'} = (\sum_i \lambda_i^2)^2$. -/
theorem sum_p3_uu' {p : ℕ} (lam : Fin p → ℝ) :
    ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        (lam r) ^ 2 * lam u * lam u' * (if u = u' then (1 : ℝ) else 0) =
      (∑ i : Fin p, (lam i) ^ 2) ^ 2 := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

private lemma sum_p3_all {p : ℕ} (lam : Fin p → ℝ) :
    ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        (lam r) ^ 2 * lam u * lam u' *
          (if r = u then (1 : ℝ) else 0) * (if r = u' then 1 else 0) =
      ∑ i : Fin p, (lam i) ^ 4 := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Closed-form three-index Gaussian sixth-moment sum weighted by $16 \lambda_r^2 \lambda_u
\lambda_{u'}$. -/
theorem sum_p3_three_sq {p q : ℕ} (lam : Fin p → ℝ) (s j j' : Fin q) :
    ∑ r : Fin p, ∑ u : Fin p, ∑ u' : Fin p,
        16 * (lam r) ^ 2 * lam u * lam u' *
          ∫ G : Matrix (Fin p) (Fin q) ℝ, G r s ^ 2 * G u j ^ 2 * G u' j' ^ 2
            ∂(stdGaussianMatrix p q) =
      16 * (∑ i : Fin p, lam i) ^ 2 * (∑ i : Fin p, (lam i) ^ 2) +
      (if s = j then 32 * (∑ i : Fin p, lam i) * (∑ i : Fin p, (lam i) ^ 3) else 0) +
      (if s = j' then 32 * (∑ i : Fin p, lam i) * (∑ i : Fin p, (lam i) ^ 3) else 0) +
      (if j = j' then 32 * (∑ i : Fin p, (lam i) ^ 2) ^ 2 else 0) +
      (if s = j ∧ s = j' then 128 * (∑ i : Fin p, (lam i) ^ 4) else 0) := by
  simp_rw [integral_three_sq_stdGaussianMatrix]
  have hterm (r u u' : Fin p) :
      16 * (lam r) ^ 2 * lam u * lam u' *
        (1 + 2 * (if r = u ∧ s = j then (1 : ℝ) else 0) +
          2 * (if r = u' ∧ s = j' then 1 else 0) +
          2 * (if u = u' ∧ j = j' then 1 else 0) +
          8 * (if (r = u ∧ s = j) ∧ (r = u' ∧ s = j') then 1 else 0)) =
      16 * ((lam r) ^ 2 * lam u * lam u') +
      (32 * (if s = j then 1 else 0)) *
        ((lam r) ^ 2 * lam u * lam u' * (if r = u then 1 else 0)) +
      (32 * (if s = j' then 1 else 0)) *
        ((lam r) ^ 2 * lam u * lam u' * (if r = u' then 1 else 0)) +
      (32 * (if j = j' then 1 else 0)) *
        ((lam r) ^ 2 * lam u * lam u' * (if u = u' then 1 else 0)) +
      (128 * (if s = j ∧ s = j' then 1 else 0)) *
        ((lam r) ^ 2 * lam u * lam u' *
          (if r = u then 1 else 0) * (if r = u' then 1 else 0)) := by
    simp only [ite_and_one_zero]; ring
  have hswap (r : Fin p) : ∑ u : Fin p, ∑ u' : Fin p,
      (lam r) ^ 2 * lam u * lam u' * (if r = u' then (1 : ℝ) else 0) =
      ∑ u : Fin p, ∑ u' : Fin p,
      (lam r) ^ 2 * lam u * lam u' * (if r = u then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ by ring
  have hpull (c : ℝ) (f : Fin p → Fin p → Fin p → ℝ) :
      (∑ r, ∑ u, ∑ u', c * f r u u') = c * ∑ r, ∑ u, ∑ u', f r u u' := by
    simp only [← Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, hpull, hswap, sum_p3_const, sum_p3_ru,
    sum_p3_uu', sum_p3_all]
  split_ifs <;> ring

/-- Evaluates a triple column sum with constant, pairwise equality, and triple equality terms. -/
theorem sum_q3_comb (q : ℕ) (a b c d e : ℝ) :
    ∑ s : Fin q, ∑ j : Fin q, ∑ j' : Fin q,
      (a + (if s = j then b else 0) + (if s = j' then c else 0) +
        (if j = j' then d else 0) + (if s = j ∧ s = j' then e else 0)) =
    (q : ℝ) ^ 3 * a + (q : ℝ) ^ 2 * (b + c + d) + (q : ℝ) * e := by
  have h1 (x : Fin q) (v : ℝ) : (∑ y : Fin q, if x = y then v else 0) = v := by simp
  have hall (s : Fin q) : (∑ j : Fin q, ∑ j' : Fin q, if s = j ∧ s = j' then e else 0) = e := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hjs
      exact Finset.sum_eq_zero fun j' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hjs
    · intro h; exact absurd (Finset.mem_univ s) h
  simp only [Finset.sum_add_distrib, h1, hall, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Four-fold constant sum over `Fin q` and `Fin p`: $\sum_{i,j,k,l} \lambda_k \lambda_l
= q^2 (\sum_k \lambda_k)^2$. -/
theorem sum4_const {p q : ℕ} (lam : Fin p → ℝ) :
    ∑ _i : Fin q, ∑ _j : Fin q, ∑ k : Fin p, ∑ l : Fin p, lam k * lam l =
      (q : ℝ) ^ 2 * (∑ k : Fin p, lam k) ^ 2 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Four-fold sum with column equality constraint: $\sum_{i,j,k,l} \lambda_k \lambda_l
\mathbf{1}_{i=j} = q (\sum_k \lambda_k)^2$. -/
theorem sum4_eq_col {p q : ℕ} (lam : Fin p → ℝ) :
    ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
        lam k * lam l * (if i = j then (1 : ℝ) else 0) =
      (q : ℝ) * (∑ k : Fin p, lam k) ^ 2 := by
  have h1 (i : Fin q) (v : ℝ) : (∑ j : Fin q, if i = j then v else 0) = v := by simp
  simp_rw [← Finset.sum_mul, mul_ite, mul_one, mul_zero, h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Four-fold sum with row equality constraint: $\sum_{i,j,k,l} \lambda_k \lambda_l
\mathbf{1}_{k=l} = q^2 \sum_k \lambda_k^2$. -/
theorem sum4_eq_row {p q : ℕ} (lam : Fin p → ℝ) :
    ∑ _i : Fin q, ∑ _j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
        lam k * lam l * (if k = l then (1 : ℝ) else 0) =
      (q : ℝ) ^ 2 * (∑ k : Fin p, (lam k) ^ 2) := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; ring

/-- Four-fold sum with both row and column equality constraints:
$\sum_{i,j,k,l} \lambda_k \lambda_l \mathbf{1}_{k=l \land i=j} = q \sum_k \lambda_k^2$. -/
theorem sum4_eq_both {p q : ℕ} (lam : Fin p → ℝ) :
    ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin p, ∑ l : Fin p,
        lam k * lam l * (if k = l ∧ i = j then (1 : ℝ) else 0) =
      (q : ℝ) * (∑ k : Fin p, (lam k) ^ 2) := by
  have hite (k l : Fin p) (i j : Fin q) :
      lam k * lam l * (if k = l ∧ i = j then (1 : ℝ) else 0) =
        (if i = j then (1 : ℝ) else 0) * (if k = l then lam k * lam l else 0) := by
    by_cases h1 : k = l <;> by_cases h2 : i = j <;> simp [h1, h2]
  have h1 (i : Fin q) (v : ℝ) : (∑ j : Fin q, if i = j then v else 0) = v := by simp
  simp_rw [hite, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ite_mul, zero_mul, one_mul, h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

end SpectralAndGaussianMoments

end Papers.arxiv_2108_09887

end
