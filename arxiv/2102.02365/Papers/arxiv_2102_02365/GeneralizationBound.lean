module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02365.Defs
public import Papers.arxiv_2102_02365.EmpiricalLossSystem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Generalization Bound for Adaptive Random Fourier Features
Formalizes Appendix Proposition (a) of Kiessling, Ström, and Tempone (2021) for random Fourier
features over i.i.d. discrete frequency distributions $\rho \in \mathcal{P}(C, d)$ on
$\mathbb{Z}^2$, under standard Lean axioms (`main.tex`, L438–523).
Source discrepancies:
* **Line 508**: $\int_X |\sum_k a_k e^{i \omega_k \cdot x}|^2\,\mathrm{d}x \le \sum_k (2\pi)^2
  |a_k|^2$ fails when frequencies repeat; the exact expectation adds $\lambda (1 - K^{-1})
  \|\mathcal{L}f\|_{L^2(X)}^2$ and recovers the unamended bound when $\mathcal{L}f = 0$.
* **Line 518**: $\overline{C}$ includes the square root so $\sqrt{\mathbb{E}[r(\omega)^2]} \le
  \overline{C}/(2\pi)^2$, guarded by `Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)`. -/

public section
namespace Papers.arxiv_2102_02365
open MeasureTheory
open scoped InnerProductSpace BigOperators

private abbrev Z2 := Fin 2 → ℤ
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev C2 := EuclideanSpace ℂ (Fin 2)
private noncomputable abbrev cexpI (u x : R2) : ℂ := Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ))
private lemma aesm_disc {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {μ : Measure α} {f : α → β} :
    AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable
private lemma prob_int_c {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (c : ℝ) : ∫ _ : α, c ∂μ = c := by simp

section DiffOpCalculus
/-- Mixed partial derivative $\partial_1^a \partial_2^b h(x)$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def partialPow (a b : ℕ) (h : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  iteratedDeriv a (fun t ↦ iteratedDeriv b (fun s ↦ h (WithLp.toLp 2 ![t, s])) (x 1)) (x 0)
/-- Definitional unfolding of `partialPow`. -/
lemma partialPow_def (a b : ℕ) (h : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : partialPow a b h x = iteratedDeriv a
      (fun t ↦ iteratedDeriv b (fun s ↦ h (WithLp.toLp 2 ![t, s])) (x 1)) (x 0) := by rfl
/-- Constant-coefficient linear differential operator
$\mathcal{L} g(x) = \sum_{m=1}^M \sum_{j=0}^1 c_{m,j} \partial_1^{\alpha_{m,0}}
\partial_2^{\alpha_{m,1}} g_j(x)$ of total order at most `d`. -/
structure ConstCoeffDiffOp (d : ℕ) where
  /-- Number of differential monomial terms. -/
  numTerms : ℕ
  /-- Complex coefficient multiplying component `j` in term `m`. -/
  coeff : Fin numTerms → Fin 2 → ℂ
  /-- Derivative orders $(\alpha_{m,0}, \alpha_{m,1})$. -/
  order : Fin numTerms → Fin 2 → ℕ
  /-- Total order bound $\alpha_{m,0} + \alpha_{m,1} \le d$. -/
  order_le : ∀ m : Fin numTerms, order m 0 + order m 1 ≤ d
/-- Evaluation $(\mathcal{L} g)(x)$ on a 2D complex vector field `g`. -/
noncomputable def ConstCoeffDiffOp.apply {d : ℕ} (L : ConstCoeffDiffOp d)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ℂ := ∑ m : Fin L.numTerms, ∑ j : Fin 2,
  L.coeff m j * partialPow (L.order m 0) (L.order m 1) (fun y ↦ g y j) x
/-- Definitional unfolding of `ConstCoeffDiffOp.apply`. -/
lemma ConstCoeffDiffOp.apply_def {d : ℕ} (L : ConstCoeffDiffOp d)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    L.apply g x = ∑ m : Fin L.numTerms, ∑ j : Fin 2,
      L.coeff m j * partialPow (L.order m 0) (L.order m 1) (fun y ↦ g y j) x := by rfl
/-- Applying `L` to the identically zero field vanishes everywhere. -/
@[simp] lemma ConstCoeffDiffOp.apply_zero {d : ℕ} (L : ConstCoeffDiffOp d)
    (x : EuclideanSpace ℝ (Fin 2)) : L.apply 0 x = 0 := by
  rw [L.apply_def]; simp [partialPow_def]
/-- Fourier symbol $\ell_j(\omega) = \sum_{m=1}^M c_{m,j} (i \omega_0)^{\alpha_{m,0}}
(i \omega_1)^{\alpha_{m,1}}$ for component `j`. -/
noncomputable def ConstCoeffDiffOp.symbol {d : ℕ} (L : ConstCoeffDiffOp d) (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) : ℂ := ∑ m : Fin L.numTerms,
  L.coeff m j * (Complex.I * (ω 0 : ℂ)) ^ L.order m 0 * (Complex.I * (ω 1 : ℂ)) ^ L.order m 1
/-- Definitional unfolding of `ConstCoeffDiffOp.symbol`. -/
lemma ConstCoeffDiffOp.symbol_def {d : ℕ} (L : ConstCoeffDiffOp d) (j : Fin 2)
    (ω : EuclideanSpace ℝ (Fin 2)) : L.symbol j ω = ∑ m : Fin L.numTerms, L.coeff m j *
      (Complex.I * (ω 0 : ℂ)) ^ L.order m 0 * (Complex.I * (ω 1 : ℂ)) ^ L.order m 1 := by rfl
/-- Squared norm $r(\omega) = |\ell_0(\omega)|^2 + |\ell_1(\omega)|^2$ of the symbol vector. -/
noncomputable def ConstCoeffDiffOp.symbolNormSq {d : ℕ} (L : ConstCoeffDiffOp d)
    (ω : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖L.symbol 0 ω‖ ^ 2 + ‖L.symbol 1 ω‖ ^ 2
/-- Definitional unfolding of `ConstCoeffDiffOp.symbolNormSq`. -/
lemma ConstCoeffDiffOp.symbolNormSq_def {d : ℕ} (L : ConstCoeffDiffOp d)
    (ω : EuclideanSpace ℝ (Fin 2)) :
    L.symbolNormSq ω = ‖L.symbol 0 ω‖ ^ 2 + ‖L.symbol 1 ω‖ ^ 2 := by rfl
/-- `ConstCoeffDiffOp.symbolNormSq` is nonnegative. -/
lemma ConstCoeffDiffOp.symbolNormSq_nonneg {d : ℕ} (L : ConstCoeffDiffOp d)
    (ω : EuclideanSpace ℝ (Fin 2)) : 0 ≤ L.symbolNormSq ω := by
  rw [L.symbolNormSq_def]; positivity
private lemma cexp_toLp (ω : R2) (t s : ℝ) : cexpI ω (WithLp.toLp 2 ![t, s]) = Complex.exp
    (Complex.I * (ω 0 : ℂ) * (t : ℂ)) * Complex.exp (Complex.I * (ω 1 : ℂ) * (s : ℂ)) := by
  simp [cexpI, PiLp.inner_apply, Fin.sum_univ_two, mul_add, Complex.exp_add]; congr 2 <;> ring
private lemma cexp_split (ω x : R2) : cexpI ω x = Complex.exp (Complex.I * (ω 0 : ℂ) *
    (x 0 : ℂ)) * Complex.exp (Complex.I * (ω 1 : ℂ) * (x 1 : ℂ)) := by
  nth_rw 1 [← show WithLp.toLp 2 ![x 0, x 1] = x by ext i; fin_cases i <;> rfl]
  exact cexp_toLp ω (x 0) (x 1)
private lemma cd_cexp (c : ℂ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) :=
  (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).restrict_scalars ℝ
private lemma idrv_sum {K : ℕ} (n : ℕ) (c d : Fin K → ℂ) (x : ℝ) : iteratedDeriv n
    (fun s : ℝ ↦ ∑ k : Fin K, c k * Complex.exp (d k * (s : ℂ))) x =
      ∑ k : Fin K, c k * d k ^ n * Complex.exp (d k * (x : ℂ)) := by
  rw [iteratedDeriv_fun_sum fun k _ ↦ (contDiff_const.mul (cd_cexp _)).contDiffAt.of_le le_top]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iteratedDeriv_const_mul_field, mul_assoc]
  congr 1; induction n generalizing x with | zero => simp | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, ((HasDerivAt.ofReal_comp (hasDerivAt_id' x)).const_mul
      (d k) |>.cexp.const_mul (d k ^ n)).deriv]; simp; ring
private lemma mul4_rot (a b c d : ℂ) : a * b * c * d = b * c * d * a := by ring
private lemma ppow_ffe (a b K : ℕ) (ω : Fin K → R2) (β : Fin K → C2) (j : Fin 2) (x : R2) :
    partialPow a b (fun y ↦ fourierFeatureEval ω β y j) x = ∑ k : Fin K,
      (Complex.I * (ω k 0 : ℂ)) ^ a * (Complex.I * (ω k 1 : ℂ)) ^ b * cexpI (ω k) x * β k j := by
  rw [partialPow_def]; simp_rw [fourierFeatureEval_apply, cexp_toLp, mul_right_comm _ _ (β _ j),
    idrv_sum, mul4_rot (Complex.exp _), idrv_sum, cexp_split]
  exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Partial derivative `partialPow a b` applied to a plane wave
$y \mapsto e^{i \omega \cdot y}$. -/
theorem partialPow_cexp_inner (a b : ℕ) (ω x : EuclideanSpace ℝ (Fin 2)) :
    partialPow a b (fun y ↦ Complex.exp (Complex.I * (⟪ω, y⟫_ℝ : ℂ))) x =
      (Complex.I * (ω 0 : ℂ)) ^ a * (Complex.I * (ω 1 : ℂ)) ^ b *
        Complex.exp (Complex.I * (⟪ω, x⟫_ℝ : ℂ)) := by
  simpa [fourierFeatureEval_apply] using
    ppow_ffe a b 1 (fun _ ↦ ω) (fun _ ↦ WithLp.toLp 2 ![1, 0]) 0 x
/-- Applying `L` to a Fourier feature expansion multiplies each term by `L.symbol j (ω k)`. -/
theorem ConstCoeffDiffOp.apply_fourierFeatureEval {d K : ℕ} (L : ConstCoeffDiffOp d)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : L.apply (fourierFeatureEval ω β) x = ∑ k : Fin K,
      (L.symbol 0 (ω k) * β k 0 + L.symbol 1 (ω k) * β k 1) *
        Complex.exp (Complex.I * (⟪ω k, x⟫_ℝ : ℂ)) := by
  rw [L.apply_def]; simp_rw [ppow_ffe, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_add_distrib, L.symbol_def, add_mul, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
/-- Two-dimensional divergence operator $\nabla \cdot g = \partial_1 g_0 + \partial_2 g_1$. -/
noncomputable def divDiffOp : ConstCoeffDiffOp 1 where
  numTerms := 2; coeff := fun m j ↦ if m = j then 1 else 0
  order := fun m j ↦ if m = j then 1 else 0; order_le := fun m ↦ by fin_cases m <;> simp
/-- Explicit action of `divDiffOp` on a vector field. -/
lemma divDiffOp_apply (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : divDiffOp.apply g x =
      partialPow 1 0 (fun y ↦ g y 0) x + partialPow 0 1 (fun y ↦ g y 1) x := by
  rw [ConstCoeffDiffOp.apply_def]; change (∑ m : Fin 2, _) = _; simp [divDiffOp, Fin.sum_univ_two]
private lemma div_sym (j : Fin 2) (ω : R2) : divDiffOp.symbol j ω = Complex.I * (ω j : ℂ) := by
  rw [ConstCoeffDiffOp.symbol_def]; change (∑ m : Fin 2, _) = _
  fin_cases j <;> simp [divDiffOp, Fin.sum_univ_two]
/-- First symbol component of `divDiffOp`. -/
@[simp] lemma divDiffOp_symbol_zero (ω : EuclideanSpace ℝ (Fin 2)) :
    divDiffOp.symbol 0 ω = Complex.I * (ω 0 : ℂ) := div_sym 0 ω
/-- Second symbol component of `divDiffOp`. -/
@[simp] lemma divDiffOp_symbol_one (ω : EuclideanSpace ℝ (Fin 2)) :
    divDiffOp.symbol 1 ω = Complex.I * (ω 1 : ℂ) := div_sym 1 ω
/-- The symbol squared norm of `divDiffOp` equals `‖ω‖ ^ 2`. -/
@[simp] lemma divDiffOp_symbolNormSq (ω : EuclideanSpace ℝ (Fin 2)) :
    divDiffOp.symbolNormSq ω = ‖ω‖ ^ 2 := by
  rw [ConstCoeffDiffOp.symbolNormSq_def, divDiffOp_symbol_zero, divDiffOp_symbol_one]
  simp [EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
/-- Explicit positive uniform bound constant $\overline{C}(L, C) > 0$ depending on `L` and `C`. -/
noncomputable def diffOpBoundConst {d : ℕ} (L : ConstCoeffDiffOp d) (C : ℝ) : ℝ :=
  (2 * Real.pi) ^ 2 * Real.sqrt (27 * (((∑ m : Fin L.numTerms, ‖L.coeff m 0‖) ^ 2 +
    (∑ m : Fin L.numTerms, ‖L.coeff m 1‖) ^ 2) ^ 2 + 1) * (1 + 2 * max C 0))
/-- Definitional unfolding of `diffOpBoundConst`. -/
lemma diffOpBoundConst_def {d : ℕ} (L : ConstCoeffDiffOp d) (C : ℝ) : diffOpBoundConst L C =
    (2 * Real.pi) ^ 2 * Real.sqrt (27 * (((∑ m : Fin L.numTerms, ‖L.coeff m 0‖) ^ 2 +
      (∑ m : Fin L.numTerms, ‖L.coeff m 1‖) ^ 2) ^ 2 + 1) * (1 + 2 * max C 0)) := by rfl
/-- `diffOpBoundConst L C` is strictly positive for all `L` and `C`. -/
lemma diffOpBoundConst_pos {d : ℕ} (L : ConstCoeffDiffOp d) (C : ℝ) :
    0 < diffOpBoundConst L C := by
  have := le_max_right C 0; rw [diffOpBoundConst_def]; positivity
end DiffOpCalculus

section TargetAndDomain
/-- Canonical embedding of `ω : Fin 2 → ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latToVec (ω : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ (ω i : ℝ))
/-- Definitional unfolding of `latToVec`. -/
lemma latToVec_def (ω : Fin 2 → ℤ) : latToVec ω = WithLp.toLp 2 (fun i ↦ (ω i : ℝ)) := by rfl
/-- Coordinatewise evaluation of `latToVec`. -/
@[simp, grind =] lemma latToVec_apply (ω : Fin 2 → ℤ) (i : Fin 2) :
    latToVec ω i = (ω i : ℝ) := by rfl
/-- `latToVec` is injective. -/
lemma latToVec_injective : Function.Injective latToVec := fun _ _ h ↦
  funext fun i ↦ by simpa only [latToVec_apply, Int.cast_inj] using congrArg (fun v ↦ v i) h
/-- Target periodic function $f(x) = \frac{1}{2\pi} \sum_{\omega \in \mathbb{Z}^2}
\hat{f}(\omega) e^{i \omega \cdot x}$ on $\mathbb{R}^2$. -/
noncomputable def fourierSeriesTarget (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := ((2 * Real.pi : ℂ)⁻¹) •
  ∑' ω : Fin 2 → ℤ, Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) • fHat ω
/-- Definitional unfolding of `fourierSeriesTarget`. -/
lemma fourierSeriesTarget_def (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : fourierSeriesTarget fHat x = ((2 * Real.pi : ℂ)⁻¹) •
      ∑' ω : Fin 2 → ℤ, Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) • fHat ω := by rfl
private lemma norm_cexpI (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma norm_2pi_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
  simp [Real.norm_of_nonneg Real.pi_pos.le]
private lemma cont_cexpI (v : R2) : Continuous (cexpI v) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Continuous.inner continuous_const continuous_id)))
/-- Coordinatewise expansion of `fourierSeriesTarget` when `‖fHat ·‖` is summable. -/
lemma fourierSeriesTarget_apply {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    fourierSeriesTarget fHat x i = (2 * Real.pi : ℂ)⁻¹ *
      ∑' ω : Fin 2 → ℤ, Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) * fHat ω i := by
  rw [fourierSeriesTarget_def, PiLp.smul_apply, smul_eq_mul]; congr 1
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i).map_tsum (Summable.of_norm (by
    simpa only [norm_smul, norm_cexpI, one_mul] using hf))).trans (tsum_congr fun _ ↦ rfl)
/-- Continuity of `fourierSeriesTarget fHat` when `‖fHat ·‖` is summable. -/
lemma continuous_fourierSeriesTarget {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) : Continuous (fourierSeriesTarget fHat) :=
  ((continuous_const (y := (2 * Real.pi : ℂ)⁻¹)).smul (continuous_tsum (u := fun ω ↦ ‖fHat ω‖)
    (fun ω : Z2 ↦ (cont_cexpI (latToVec ω)).smul continuous_const) hf fun ω x ↦ by
      change ‖Complex.exp _ • fHat ω‖ ≤ _; rw [norm_smul, norm_cexpI, one_mul])).congr
    fun x ↦ (fourierSeriesTarget_def fHat x).symm
/-- Pointwise norm bound on `fourierSeriesTarget fHat` when `‖fHat ·‖` is summable. -/
lemma norm_fourierSeriesTarget_le {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fourierSeriesTarget fHat x‖ ≤ (2 * Real.pi)⁻¹ * ∑' ω : Fin 2 → ℤ, ‖fHat ω‖ := by
  rw [fourierSeriesTarget_def, norm_smul, norm_2pi_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [norm_smul, norm_cexpI] using norm_tsum_le_tsum_norm
    (f := fun ω ↦ cexpI (latToVec ω) x • fHat ω) (by simpa [norm_smul, norm_cexpI] using hf)
/-- Membership in $\mathcal{P}(C, d)$: strictly positive discrete distributions on $\mathbb{Z}^2$
with moments up to order $4d$ strictly bounded by `C`. -/
def IsBoundedMomentDist (C : ℝ) (d : ℕ) (ρ : PMF (Fin 2 → ℤ)) : Prop :=
  (∀ ω : Fin 2 → ℤ, 0 < ρ ω) ∧ (∀ (i : Fin 2) (m : ℕ), m ≤ 4 * d →
    Summable (fun ω : Fin 2 → ℤ ↦ |(ω i : ℝ)| ^ m * (ρ ω).toReal) ∧
      ∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * (ρ ω).toReal < C)
/-- Characterization of `IsBoundedMomentDist`. -/
@[simp, grind =] lemma isBoundedMomentDist_iff (C : ℝ) (d : ℕ) (ρ : PMF (Fin 2 → ℤ)) :
    IsBoundedMomentDist C d ρ ↔ (∀ ω : Fin 2 → ℤ, 0 < ρ ω) ∧ (∀ (i : Fin 2) (m : ℕ),
      m ≤ 4 * d → Summable (fun ω : Fin 2 → ℤ ↦ |(ω i : ℝ)| ^ m * (ρ ω).toReal) ∧
        ∑' ω : Fin 2 → ℤ, |(ω i : ℝ)| ^ m * (ρ ω).toReal < C) := Iff.rfl
private lemma pmf_pos {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) (ω : Z2) : 0 < (ρ ω).toReal :=
  ENNReal.toReal_pos (hρ ω).ne' (ρ.apply_ne_top ω)
private lemma int_pmf {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ρ : PMF Z2) {f : Z2 → E}
    (hf : Summable (fun ω : Z2 ↦ (ρ ω).toReal * ‖f ω‖)) : Integrable f ρ.toMeasure := by
  refine ⟨aesm_disc, ?_⟩; rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  simp_rw [fun ω ↦ show ‖f ω‖ₑ * ρ.toMeasure {ω} = ENNReal.ofReal ((ρ ω).toReal * ‖f ω‖) by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), ← ofReal_norm, mul_comm,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ρ.apply_ne_top _)],
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hf]; exact ENNReal.ofReal_lt_top
/-- Any `C` admitting a distribution in `IsBoundedMomentDist C d ρ` satisfies `1 < C`. -/
lemma one_lt_of_isBoundedMomentDist {C : ℝ} {d : ℕ} {ρ : PMF (Fin 2 → ℤ)}
    (hρ : IsBoundedMomentDist C d ρ) : 1 < C := by
  linarith [((isBoundedMomentDist_iff C d ρ).mp hρ).2 0 0 (Nat.zero_le _) |>.2,
    show ∑' ω : Z2, |(ω 0 : ℝ)| ^ 0 * (ρ ω).toReal = 1 by
      simp [← ENNReal.tsum_toReal_eq (fun ω ↦ ρ.apply_ne_top ω), ρ.tsum_coe]]
private noncomputable abbrev L_coeffSq {d : ℕ} (L : ConstCoeffDiffOp d) : ℝ :=
  27 * (((∑ m, ‖L.coeff m 0‖) ^ 2 + (∑ m, ‖L.coeff m 1‖) ^ 2) ^ 2 + 1)
private lemma pow_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {a b d : ℕ} (hab : a + b ≤ d) :
    u ^ a * v ^ b ≤ 1 + u ^ d + v ^ d := by
  wlog h : u ≤ v generalizing u v a b
  · linarith [this hv hu (add_comm b a ▸ hab) (le_of_not_ge h), mul_comm (u ^ a) (v ^ b)]
  have hm := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h a)
    (pow_nonneg (hu.trans h) b)).trans_eq (pow_add v a b).symm
  rcases le_total v 1 with hv1 | hv1 <;> [linarith [hm, pow_le_one₀ (n := a + b) hv hv1,
    pow_nonneg hu d, pow_nonneg hv d]; linarith [hm, pow_le_pow_right₀ hv1 hab, pow_nonneg hu d]]
private lemma sym_le {d : ℕ} (L : ConstCoeffDiffOp d) (j : Fin 2) (ω : Z2) :
    ‖L.symbol j (latToVec ω)‖ ≤
      (∑ m, ‖L.coeff m j‖) * (1 + |(ω 0 : ℝ)| ^ d + |(ω 1 : ℝ)| ^ d) := by
  rw [L.symbol_def, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (pow_mul_le (abs_nonneg _)
      (abs_nonneg _) (L.order_le m)) (norm_nonneg _))
private lemma r_sq_le {d : ℕ} (L : ConstCoeffDiffOp d) (ω : Z2) :
    (L.symbolNormSq (latToVec ω)) ^ 2 ≤
      L_coeffSq L * (1 + |(ω 0 : ℝ)| ^ (4 * d) + |(ω 1 : ℝ)| ^ (4 * d)) := by
  set u := |(ω 0 : ℝ)| ^ d; set v := |(ω 1 : ℝ)| ^ d
  have sq3 (a b : ℝ) : (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
  have hr : L.symbolNormSq (latToVec ω) ≤ ((∑ m, ‖L.coeff m 0‖) ^ 2 +
      (∑ m, ‖L.coeff m 1‖) ^ 2) * (1 + u + v) ^ 2 := by
    rw [L.symbolNormSq_def]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) (sym_le L 0 ω) 2,
      pow_le_pow_left₀ (norm_nonneg _) (sym_le L 1 ω) 2]
  have hpow4 : (1 + u + v) ^ 4 ≤ 27 * (1 + |(ω 0 : ℝ)| ^ (4 * d) + |(ω 1 : ℝ)| ^ (4 * d)) := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg _) (sq3 u v) 2, sq3 (u ^ 2) (v ^ 2),
      show (u ^ 2) ^ 2 = |(ω 0 : ℝ)| ^ (4 * d) by dsimp [u]; ring,
      show (v ^ 2) ^ 2 = |(ω 1 : ℝ)| ^ (4 * d) by dsimp [v]; ring]
  refine (pow_le_pow_left₀ (L.symbolNormSq_nonneg _) hr 2).trans ?_
  dsimp [L_coeffSq]; nlinarith [hpow4, show (0 : ℝ) ≤ (1 + u + v) ^ 4 by positivity]
private lemma sum_pmf_r2 {d : ℕ} (L : ConstCoeffDiffOp d) {C : ℝ} {ρ : PMF Z2}
    (hρ : IsBoundedMomentDist C d ρ) : Summable (fun ω : Z2 ↦ (ρ ω).toReal *
      (L.symbolNormSq (latToVec ω)) ^ 2) := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
  (fun ω ↦ by nlinarith [r_sq_le L ω, ENNReal.toReal_nonneg (a := ρ ω)])
  (((ENNReal.summable_toReal ρ.tsum_coe_ne_top).add (hρ.2 0 (4 * d) le_rfl).1 |>.add
    (hρ.2 1 (4 * d) le_rfl).1).mul_left (L_coeffSq L))
/-- Under `IsBoundedMomentDist C d ρ`, `(L.symbolNormSq (latToVec ω)) ^ 2` is
`ρ.toMeasure`-integrable. -/
lemma integrable_symbolNormSq_sq_of_isBoundedMomentDist {d : ℕ} (L : ConstCoeffDiffOp d)
    {C : ℝ} {ρ : PMF (Fin 2 → ℤ)} (hρ : IsBoundedMomentDist C d ρ) :
    Integrable (fun ω : Fin 2 → ℤ ↦ (L.symbolNormSq (latToVec ω)) ^ 2) ρ.toMeasure :=
  int_pmf ρ (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using sum_pmf_r2 L hρ)
/-- Uniform second-moment bound $\sqrt{\mathbb{E}_\rho[r(\omega)^2]} \le
\overline{C}(L, C) / (2\pi)^2$ for $\rho \in \mathcal{P}(C, d)$. -/
theorem sqrt_integral_symbolNormSq_sq_le {d : ℕ} (L : ConstCoeffDiffOp d)
    {C : ℝ} {ρ : PMF (Fin 2 → ℤ)} (hρ : IsBoundedMomentDist C d ρ) :
    Real.sqrt (∫ ω : Fin 2 → ℤ, (L.symbolNormSq (latToVec ω)) ^ 2 ∂ρ.toMeasure) ≤
      diffOpBoundConst L C / (2 * Real.pi) ^ 2 := by
  rw [diffOpBoundConst_def, mul_div_cancel_left₀ _ (by positivity)]; refine Real.sqrt_le_sqrt ?_
  have hint (i : Fin 2) : Integrable (fun ω : Z2 ↦ |(ω i : ℝ)| ^ (4 * d)) ρ.toMeasure :=
    int_pmf ρ <| (hρ.2 i (4 * d) le_rfl).1.congr fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
  have hsum (i : Fin 2) : ∫ ω, |(ω i : ℝ)| ^ (4 * d) ∂ρ.toMeasure ≤ C := by
    rw [PMF.integral_eq_tsum ρ _ (hint i)]; simpa [mul_comm] using (hρ.2 i (4 * d) le_rfl).2.le
  have h01 : Integrable (fun ω : Z2 ↦ (1 : ℝ) + |(ω 0 : ℝ)| ^ (4 * d)) ρ.toMeasure :=
    (integrable_const 1).add (hint 0)
  have hle := integral_mono (integrable_symbolNormSq_sq_of_isBoundedMomentDist L hρ)
    ((h01.add (hint 1)).const_mul (L_coeffSq L)) (r_sq_le L)
  simp only [Pi.add_apply] at hle; rw [integral_const_mul, integral_add h01 (hint 1),
    integral_add (integrable_const 1) (hint 0), prob_int_c] at hle
  nlinarith [show (0 : ℝ) ≤ L_coeffSq L by positivity, hsum 0, hsum 1, le_max_left C 0]
/-- Witness estimator amplitudes $\beta_k = \hat{f}(\omega_k) / (2\pi K \rho(\omega_k))$. -/
noncomputable def rffWitnessBeta {K : ℕ}
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) (ρ : PMF (Fin 2 → ℤ))
    (ωs : Fin K → (Fin 2 → ℤ)) (k : Fin K) : EuclideanSpace ℂ (Fin 2) :=
  ((2 * Real.pi * (K : ℂ) * ((ρ (ωs k)).toReal : ℂ))⁻¹) • fHat (ωs k)
/-- Definitional unfolding of `rffWitnessBeta`. -/
lemma rffWitnessBeta_def {K : ℕ} (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (ρ : PMF (Fin 2 → ℤ)) (ωs : Fin K → (Fin 2 → ℤ)) (k : Fin K) : rffWitnessBeta fHat ρ ωs k =
      ((2 * Real.pi * (K : ℂ) * ((ρ (ωs k)).toReal : ℂ))⁻¹) • fHat (ωs k) := by rfl
/-- Coordinatewise evaluation of `rffWitnessBeta`. -/
@[simp, grind =] lemma rffWitnessBeta_apply {K : ℕ}
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) (ρ : PMF (Fin 2 → ℤ))
    (ωs : Fin K → (Fin 2 → ℤ)) (k : Fin K) (i : Fin 2) : rffWitnessBeta fHat ρ ωs k i =
      (2 * Real.pi * (K : ℂ) * ((ρ (ωs k)).toReal : ℂ))⁻¹ * fHat (ωs k) i := by
  rw [rffWitnessBeta_def, PiLp.smul_apply, smul_eq_mul]
private lemma cmp_box : IsCompact squareDomain2D := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph
  rw [show squareDomain2D = e ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc 0 (2 * Real.pi)) from
    Set.ext fun x ↦ by simp only [mem_squareDomain2D_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl,
    e.isCompact_preimage]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
private lemma mul_star_cexp (a b : ℂ) (u v x : R2) :
    a * cexpI u x * star (b * cexpI v x) = a * star b * cexpI (u - v) x := by
  dsimp only [cexpI]; rw [star_mul', Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]; ring
private lemma int_cexp_re (a b : ℂ) (v : R2) : Integrable (fun x ↦ (a * star b * cexpI v x).re)
    (volume.restrict squareDomain2D) := (Complex.continuous_re.comp
  (continuous_const.mul (cont_cexpI v))).continuousOn.integrableOn_compact cmp_box
private lemma int_box_cexp (a b : ℂ) (ω₁ ω₂ : Z2) :
    ∫ x in squareDomain2D, (a * star b * cexpI (latToVec ω₁ - latToVec ω₂) x).re =
      if ω₁ = ω₂ then (2 * Real.pi) ^ 2 * (a * star b).re else 0 := by
  have hint : Integrable (fun x ↦ a * star b * cexpI (latToVec ω₁ - latToVec ω₂) x)
      (volume.restrict squareDomain2D) :=
    (continuous_const.mul (cont_cexpI _)).continuousOn.integrableOn_compact cmp_box
  have hsum (x : R2) : (⟪latToVec ω₁ - latToVec ω₂, x⟫_ℝ : ℂ) =
      ∑ i : Fin 2, ((ω₁ i - ω₂ i : ℤ) : ℂ) * (x i : ℂ) := by simp [PiLp.inner_apply, mul_comm]
  change ∫ x in squareDomain2D, RCLike.re (a * star b * cexpI _ x) = _
  simp_rw [cexpI, hsum] at hint ⊢
  rw [integral_re hint, integral_const_mul, integral_squareDomain2D_cexp_sub ω₁ ω₂]
  have h2 : (2 * (Real.pi : ℂ)) ^ 2 = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  split_ifs <;> [rw [h2, mul_comm, RCLike.re_to_complex, Complex.re_ofReal_mul]; simp]
/-- Squared $L^2(X)$ differential penalty norm $\int_X \|\mathcal{L} g(x)\|^2\,\mathrm{d}x$. -/
noncomputable def diffOpL2NormSq {d : ℕ} (L : ConstCoeffDiffOp d)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ x in squareDomain2D, ‖L.apply g x‖ ^ 2
/-- Definitional unfolding of `diffOpL2NormSq`. -/
lemma diffOpL2NormSq_def {d : ℕ} (L : ConstCoeffDiffOp d)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    diffOpL2NormSq L g = ∫ x in squareDomain2D, ‖L.apply g x‖ ^ 2 := by rfl
/-- `diffOpL2NormSq` is nonnegative. -/
lemma diffOpL2NormSq_nonneg {d : ℕ} (L : ConstCoeffDiffOp d)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : 0 ≤ diffOpL2NormSq L g := by
  rw [diffOpL2NormSq_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
/-- `diffOpL2NormSq` vanishes on the zero field. -/
@[simp] lemma diffOpL2NormSq_zero {d : ℕ} (L : ConstCoeffDiffOp d) : diffOpL2NormSq L 0 = 0 := by
  rw [diffOpL2NormSq_def]; simp
/-- Spectral representation $\sum_{\omega \in \mathbb{Z}^2} |\ell_0(\omega) \hat{f}_0(\omega) +
\ell_1(\omega) \hat{f}_1(\omega)|^2$ of $\|\mathcal{L} f\|_{L^2(X)}^2$. -/
noncomputable def targetDiffOpL2NormSq {d : ℕ} (L : ConstCoeffDiffOp d)
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) : ℝ := ∑' ω : Fin 2 → ℤ,
  ‖L.symbol 0 (latToVec ω) * fHat ω 0 + L.symbol 1 (latToVec ω) * fHat ω 1‖ ^ 2
/-- Definitional unfolding of `targetDiffOpL2NormSq`. -/
lemma targetDiffOpL2NormSq_def {d : ℕ} (L : ConstCoeffDiffOp d)
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) : targetDiffOpL2NormSq L fHat =
      ∑' ω : Fin 2 → ℤ,
        ‖L.symbol 0 (latToVec ω) * fHat ω 0 + L.symbol 1 (latToVec ω) * fHat ω 1‖ ^ 2 := by rfl
/-- `targetDiffOpL2NormSq` is nonnegative. -/
lemma targetDiffOpL2NormSq_nonneg {d : ℕ} (L : ConstCoeffDiffOp d)
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) : 0 ≤ targetDiffOpL2NormSq L fHat := by
  rw [targetDiffOpL2NormSq_def]; exact tsum_nonneg fun _ ↦ sq_nonneg _
private lemma idrv_tsum (n : ℕ) (k : Z2 → ℤ) (c : Z2 → ℂ)
    (hsum : ∀ m ≤ n, Summable (fun ω ↦ |(k ω : ℝ)| ^ m * ‖c ω‖)) (t : ℝ) : iteratedDeriv n
      (fun s : ℝ ↦ ∑' ω, c ω * Complex.exp (Complex.I * (k ω : ℂ) * (s : ℂ))) t = ∑' ω, c ω *
        (Complex.I * (k ω : ℂ)) ^ n * Complex.exp (Complex.I * (k ω : ℂ) * (t : ℂ)) := by
  induction n generalizing t with | zero => simp | succ n ih =>
    rw [iteratedDeriv_succ, funext (ih fun m hm ↦ hsum m (Nat.le_succ_of_le hm))]
    have hgd (ω s) : deriv (fun r : ℝ ↦ (c ω * (Complex.I * (k ω : ℂ)) ^ n) * Complex.exp
        (Complex.I * (k ω : ℂ) * (r : ℂ))) s = c ω * (Complex.I * (k ω : ℂ)) ^ (n + 1) *
          Complex.exp (Complex.I * (k ω : ℂ) * (s : ℂ)) := by
      rw [((HasDerivAt.ofReal_comp (hasDerivAt_id' s)).const_mul _ |>.cexp.const_mul
        _).deriv]; simp; ring
    have hs0 : Summable (fun ω ↦ (c ω * (Complex.I * (k ω : ℂ)) ^ n) * Complex.exp
        (Complex.I * (k ω : ℂ) * ((0 : ℝ) : ℂ))) :=
      Summable.of_norm (by simpa [norm_cexpI, mul_comm] using hsum n (Nat.le_succ n))
    rw [deriv_tsum_apply (hsum (n + 1) le_rfl)
      (fun ω ↦ (contDiff_const.mul (cd_cexp _)).differentiable (by simp))
      (fun ω s ↦ by rw [hgd]; simp [mul_assoc Complex.I, ← Complex.ofReal_intCast,
        ← Complex.ofReal_mul, mul_comm]) hs0 t]
    exact tsum_congr fun ω ↦ hgd ω t
private lemma sum_mul_norm {fHat : Z2 → C2} {d k₀ k₁ : ℕ} (hk : k₀ + k₁ ≤ d)
    (hf0 : Summable (fun ω ↦ ‖fHat ω‖)) (hfd : ∀ i : Fin 2, Summable (fun ω ↦ |(ω i : ℝ)| ^ d *
      ‖fHat ω‖)) : Summable (fun ω ↦ |(ω 0 : ℝ)| ^ k₀ * |(ω 1 : ℝ)| ^ k₁ * ‖fHat ω‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ω ↦ by
    nlinarith [pow_mul_le (abs_nonneg (ω 0 : ℝ)) (abs_nonneg (ω 1 : ℝ)) hk,
      norm_nonneg (fHat ω)]) ((hf0.add (hfd 0)).add (hfd 1))
private lemma ppow_tgt {d : ℕ} {fHat : Z2 → C2} (hf0 : Summable (fun ω ↦ ‖fHat ω‖))
    (hfd : ∀ i : Fin 2, Summable (fun ω ↦ |(ω i : ℝ)| ^ d * ‖fHat ω‖)) {a b : ℕ}
    (hab : a + b ≤ d) (j : Fin 2) (x : R2) : partialPow a b (fun y ↦ fourierSeriesTarget fHat
      y j) x = (2 * Real.pi : ℂ)⁻¹ * ∑' ω : Z2, (Complex.I * (ω 0 : ℂ)) ^ a *
        (Complex.I * (ω 1 : ℂ)) ^ b * cexpI (latToVec ω) x * fHat ω j := by
  have hsm (k₀ k₁ : ℕ) (hk : k₀ + k₁ ≤ d) : Summable (fun ω : Z2 ↦ |(ω 0 : ℝ)| ^ k₀ *
      |(ω 1 : ℝ)| ^ k₁ * ‖fHat ω j‖) := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun ω ↦ mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (fHat ω) j) (by positivity))
    (sum_mul_norm hk hf0 hfd)
  rw [partialPow_def]; simp_rw [fourierSeriesTarget_apply hf0, iteratedDeriv_const_mul_field,
    cexp_toLp, latToVec_apply, Complex.ofReal_intCast, mul_right_comm _ _ (fHat _ j),
    fun t : ℝ ↦ idrv_tsum b (fun ω ↦ ω 1) (fun ω ↦ Complex.exp (Complex.I * (ω 0 : ℂ) *
      (t : ℂ)) * fHat ω j) (fun m hm ↦ (hsm 0 m (by omega)).congr fun ω ↦ by
      simp [mul_assoc Complex.I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]) (x 1),
    mul4_rot (Complex.exp _)]
  congr 1; rw [idrv_tsum a (fun ω ↦ ω 0) _ (fun m hm ↦ (hsm m b (by omega)).congr fun ω ↦ by
    simp [mul_assoc Complex.I, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]; ring) (x 0)]
  exact tsum_congr fun ω ↦ by rw [cexp_split]; simp [latToVec_apply]; ring
private noncomputable def diffSym {d : ℕ} (L : ConstCoeffDiffOp d) (fHat : Z2 → C2) (ω : Z2) :
    ℂ := L.symbol 0 (latToVec ω) * fHat ω 0 + L.symbol 1 (latToVec ω) * fHat ω 1
/-- Action of `L` on the Fourier series target `fourierSeriesTarget fHat`. -/
theorem ConstCoeffDiffOp.apply_fourierSeriesTarget {d : ℕ} (L : ConstCoeffDiffOp d)
    {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)} (hf0 : Summable (fun ω ↦ ‖fHat ω‖))
    (hfd : ∀ i : Fin 2, Summable (fun ω ↦ |(ω i : ℝ)| ^ d * ‖fHat ω‖))
    (x : EuclideanSpace ℝ (Fin 2)) : L.apply (fourierSeriesTarget fHat) x = (2 * Real.pi : ℂ)⁻¹ *
      ∑' ω : Fin 2 → ℤ, (L.symbol 0 (latToVec ω) * fHat ω 0 + L.symbol 1 (latToVec ω) * fHat ω 1)
        * Complex.exp (Complex.I * (⟪latToVec ω, x⟫_ℝ : ℂ)) := by
  rw [L.apply_def]
  let tm (m : Fin L.numTerms) (j : Fin 2) (ω : Z2) := L.coeff m j * ((Complex.I * (ω 0 : ℂ)) ^
    L.order m 0 * (Complex.I * (ω 1 : ℂ)) ^ L.order m 1 * cexpI (latToVec ω) x * fHat ω j)
  have htm (m j) : Summable (tm m j) := Summable.of_norm <| Summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun ω ↦ by
      simpa [tm, norm_cexpI] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (PiLp.norm_apply_le (fHat ω) j) (by positivity)) (norm_nonneg _))
    ((sum_mul_norm (L.order_le m) hf0 hfd).mul_left _)
  have h1 (m : Fin L.numTerms) : ∑ j : Fin 2, L.coeff m j * partialPow (L.order m 0)
      (L.order m 1) (fun y ↦ fourierSeriesTarget fHat y j) x = (2 * Real.pi : ℂ)⁻¹ *
      ∑' ω : Z2, ∑ j : Fin 2, tm m j ω := by
    simp_rw [ppow_tgt hf0 hfd (L.order_le m) _ x, mul_left_comm (L.coeff m _), ← Finset.mul_sum]
    congr 1; exact (Finset.sum_congr rfl fun j _ ↦ tsum_mul_left.symm).trans
      (Summable.tsum_finsetSum fun j _ ↦ htm m j).symm
  simp_rw [h1, ← Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun m _ ↦ summable_sum fun j _ ↦ htm m j]; congr 1
  refine tsum_congr fun ω ↦ ?_; simp_rw [tm, Fin.sum_univ_two, Finset.sum_add_distrib,
    L.symbol_def, latToVec_apply, Complex.ofReal_intCast, add_mul, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
private lemma norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
/-- Parseval identity for `diffOpL2NormSq` on `fourierSeriesTarget fHat`. -/
theorem diffOpL2NormSq_fourierSeriesTarget {d : ℕ} (L : ConstCoeffDiffOp d)
    {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)} (hf0 : Summable (fun ω ↦ ‖fHat ω‖))
    (hfd : ∀ i : Fin 2, Summable (fun ω ↦ |(ω i : ℝ)| ^ d * ‖fHat ω‖)) :
    diffOpL2NormSq L (fourierSeriesTarget fHat) = targetDiffOpL2NormSq L fHat := by
  rw [diffOpL2NormSq_def, targetDiffOpL2NormSq_def]; let g := diffSym L fHat
  have hg_sum : Summable (fun ω : Z2 ↦ ‖g ω‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun ω ↦ (norm_add_le _ _).trans (by
      have h (j : Fin 2) := (norm_mul _ _).trans_le (mul_le_mul (sym_le L j ω)
        (PiLp.norm_apply_le (fHat ω) j) (norm_nonneg _) (by positivity))
      linarith [h 0, h 1])) (((hf0.add (hfd 0)).add (hfd 1)).mul_left
        ((∑ m, ‖L.coeff m 0‖) + ∑ m, ‖L.coeff m 1‖))
  let F : Z2 × Z2 → R2 → ℝ :=
    fun p x ↦ (g p.1 * star (g p.2) * cexpI (latToVec p.1 - latToVec p.2) x).re
  have hnorm_sq (x : R2) : ‖L.apply (fourierSeriesTarget fHat) x‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 * ∑' p : Z2 × Z2, F p x := by
    rw [L.apply_fourierSeriesTarget hf0 hfd x, norm_mul, norm_2pi_inv, mul_pow]; congr 1
    let u : Z2 → ℂ := fun ω ↦ g ω * cexpI (latToVec ω) x
    have ht : Summable (fun ω ↦ ‖u ω‖) := by simpa [u, norm_mul, norm_cexpI] using hg_sum
    have hst : Summable (fun ω ↦ ‖star (u ω)‖) := by simpa only [norm_star] using ht
    change ‖∑' ω, u ω‖ ^ 2 = _; rw [norm_sq_re, show star (∑' ω, u ω) = ∑' ω, star (u ω) by
      simpa [Complex.star_def] using Complex.conj_tsum u, tsum_mul_tsum_of_summable_norm ht hst,
      Complex.re_tsum (summable_mul_of_summable_norm ht hst)]
    exact tsum_congr fun p ↦ congrArg Complex.re (mul_star_cexp _ _ _ _ x)
  simp_rw [hnorm_sq, integral_const_mul]
  have : IsFiniteMeasure (volume.restrict squareDomain2D) := ⟨by simp [cmp_box.measure_lt_top]⟩
  have hF_int (p : Z2 × Z2) : Integrable (F p) (volume.restrict squareDomain2D) :=
    int_cexp_re (g p.1) (g p.2) (latToVec p.1 - latToVec p.2)
  have hF_sum : Summable (fun p : Z2 × Z2 ↦ ∫ x in squareDomain2D, ‖F p x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun p ↦
      (integral_mono (hF_int p).norm (integrable_const (‖g p.1‖ * ‖g p.2‖)) fun x ↦
        (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans_eq (by simp))).trans_eq
        (by simp [integral_const, smul_eq_mul, show volume.real squareDomain2D =
          (2 * Real.pi) ^ 2 by simpa [cexpI, integral_const] using int_box_cexp 1 1 0 0]))
      ((hg_sum.mul_of_nonneg hg_sum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left
        ((2 * Real.pi) ^ 2))
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [F, int_box_cexp, ← (Function.Injective.tsum_eq (g := fun ω : Z2 ↦ (ω, ω))
    (fun _ _ h ↦ congrArg Prod.fst h) (f := fun p : Z2 × Z2 ↦ if p.1 = p.2 then
      (2 * Real.pi) ^ 2 * (g p.1 * star (g p.2)).re else 0) fun ⟨a, b⟩ h ↦
        ⟨a, Prod.ext rfl (by by_contra hab; simp [hab] at h)⟩)]
  simp only [ite_true, ← norm_sq_re, tsum_mul_left]; field_simp [Real.pi_ne_zero]; rfl
end TargetAndDomain

section GeneralizationBounds
private noncomputable abbrev piM (ρ : PMF Z2) (K : ℕ) := Measure.pi (fun _ : Fin K ↦ ρ.toMeasure)
private noncomputable abbrev rffWit {K : ℕ} (fHat : Z2 → C2) (ρ : PMF Z2) (ωs : Fin K → Z2) :=
  fourierFeatureEval (latToVec ∘ ωs) (rffWitnessBeta fHat ρ ωs)
private lemma sum_of_f4 {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) {fHat : Z2 → C2}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    Summable (fun ω ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal) ∧ Summable (fun ω ↦ ‖fHat ω‖) := by
  have step (a : Z2 → ℝ) (ha : ∀ ω, 0 ≤ a ω) (hs : Summable (fun ω ↦ a ω ^ 2 / (ρ ω).toReal)) :
      Summable a := Summable.of_nonneg_of_le ha (fun ω ↦ by
    have hp := pmf_pos hρ ω; rw [← mul_le_mul_iff_left₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    nlinarith [sq_nonneg (a ω - (ρ ω).toReal)])
    ((ENNReal.summable_toReal ρ.tsum_coe_ne_top).add hs)
  have h2 := step (fun ω ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal) (fun _ ↦ by positivity)
    (hf4.congr fun ω ↦ by have hp := pmf_pos hρ ω; field_simp [hp.ne'])
  exact ⟨h2, step _ (fun _ ↦ norm_nonneg _) h2⟩
private noncomputable def rffPhi (fHat : Z2 → C2) (ρ : PMF Z2) (K : ℕ) (ω : Z2) (x : R2) : C2 :=
  ((2 * Real.pi * (K : ℂ) * ((ρ ω).toReal : ℂ))⁻¹ * cexpI (latToVec ω) x) • fHat ω
private lemma phi_norm {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) (K : ℕ) (fHat : Z2 → C2) (ω : Z2)
    (x : R2) : ‖rffPhi fHat ρ K ω x‖ = (2 * Real.pi * (K : ℝ) * (ρ ω).toReal)⁻¹ * ‖fHat ω‖ := by
  dsimp [rffPhi, cexpI]
  simp [norm_smul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (pmf_pos hρ ω).le]
private lemma wit_eq_sum {K : ℕ} (fHat : Z2 → C2) (ρ : PMF Z2) (ωs : Fin K → Z2) (x : R2) :
    rffWit fHat ρ ωs x = ∑ k : Fin K, rffPhi fHat ρ K (ωs k) x := by
  simp [rffWit, fourierFeatureEval_def, rffWitnessBeta_def, rffPhi, smul_smul, mul_comm]
private lemma cont_ffe {K : ℕ} (ω : Fin K → R2) (β : Fin K → C2) :
    Continuous (fourierFeatureEval ω β) := (continuous_finsetSum _ fun k _ ↦
  (cont_cexpI (ω k)).smul continuous_const).congr fun x ↦ (fourierFeatureEval_def ω β x).symm
private lemma int_rffPhi {K : ℕ} (hK : K ≠ 0) {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) {fHat : Z2 → C2}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) (x : R2) : Integrable (fun ω ↦ rffPhi fHat ρ K ω x)
      ρ.toMeasure ∧ ∫ ω, rffPhi fHat ρ K ω x ∂ρ.toMeasure = (K : ℂ)⁻¹ •
        fourierSeriesTarget fHat x := by
  have hint : Integrable (fun ω ↦ rffPhi fHat ρ K ω x) ρ.toMeasure := int_pmf ρ ((hf.mul_left
    (2 * Real.pi * (K : ℝ))⁻¹).congr fun ω ↦ by
      rw [phi_norm hρ]; field_simp [(pmf_pos hρ ω).ne', Nat.cast_ne_zero.mpr hK])
  refine ⟨hint, (PMF.integral_eq_tsum ρ _ hint).trans ?_⟩
  simp_rw [fun ω ↦ show (ρ ω).toReal • rffPhi fHat ρ K ω x = ((2 * Real.pi * (K : ℂ))⁻¹) •
      (cexpI (latToVec ω) x • fHat ω) by
    dsimp [rffPhi]; rw [← Complex.coe_smul, smul_smul, smul_smul]; congr 1
    field_simp [Complex.ofReal_ne_zero.mpr (pmf_pos hρ ω).ne'], tsum_const_smul'' _,
    fourierSeriesTarget_def, smul_smul]; congr 1; field_simp [Nat.cast_ne_zero.mpr hK]
/-- Unbiasedness of the witness Fourier features estimator `rffWitnessBeta`. -/
theorem integral_rffWitness_eq_target {K : ℕ} (hK : K ≠ 0) {ρ : PMF (Fin 2 → ℤ)}
    (hρ_pos : ∀ ω, 0 < ρ ω) {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ωs : Fin K → (Fin 2 → ℤ),
        fourierFeatureEval (latToVec ∘ ωs) (rffWitnessBeta fHat ρ ωs) x
        ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) = fourierSeriesTarget fHat x := by
  have hr := int_rffPhi hK hρ_pos hf x; simp_rw [wit_eq_sum]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_comp_eval (μ := fun _ ↦ ρ.toMeasure) hr.1]
  simp [integral_comp_eval (μ := fun _ ↦ ρ.toMeasure) hr.1.aestronglyMeasurable, hr.2,
    ← Nat.cast_smul_eq_nsmul ℂ K, smul_smul, Nat.cast_ne_zero.mpr hK]
/-- Mean-zero independent noise decomposition: when $\int \varepsilon\,\mathrm{d}\mu_\varepsilon
= 0$, $\int \|v - \varepsilon\|^2\,\mathrm{d}\mu_\varepsilon = \|v\|^2 +
\int \|\varepsilon\|^2\,\mathrm{d}\mu_\varepsilon$. -/
theorem integral_noise_decomp {μEps : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μEps] (hEps_mean : ∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0)
    (hEps_int : Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps)
    (v : EuclideanSpace ℂ (Fin 2)) :
    ∫ ε : EuclideanSpace ℝ (Fin 2), ‖v - realToComplexVec ε‖ ^ 2 ∂μEps =
      ‖v‖ ^ 2 + ∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂μEps := by
  have hEps_id : Integrable (fun ε : R2 ↦ ε) μEps := ((integrable_const (1 : ℝ)).add
    hEps_int).mono' continuous_id.aestronglyMeasurable (Filter.Eventually.of_forall fun ε ↦ by
      change ‖ε‖ ≤ 1 + ‖ε‖ ^ 2; nlinarith [sq_nonneg (‖ε‖ - 1)])
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
  have hpi (i : Fin 2) := ((p i).integrable_comp hEps_id).const_mul (v i).re
  simp_rw [fun ε : R2 ↦ show ‖v - realToComplexVec ε‖ ^ 2 = (‖v‖ ^ 2 + ‖ε‖ ^ 2) - 2 *
      ∑ i : Fin 2, (v i).re * p i ε by simp [p, EuclideanSpace.norm_sq_eq,
      realToComplexVec_apply, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]; ring]
  have h12 : Integrable (fun ε ↦ ‖v‖ ^ 2 + ‖ε‖ ^ 2) μEps := (integrable_const _).add hEps_int
  rw [integral_sub h12 ((integrable_finsetSum _ fun i _ ↦ hpi i).const_mul 2),
    integral_add (integrable_const _) hEps_int, prob_int_c, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hpi i]
  simp [integral_const_mul, fun i ↦ (p i).integral_comp_comm hEps_id, hEps_mean]
private lemma int_pi_dbl (ρ : PMF Z2) (K : ℕ) (F : Z2 → Z2 → ℝ)
    (hdiag : Integrable (fun ω ↦ F ω ω) ρ.toMeasure)
    (hoff : Integrable (fun p : Z2 × Z2 ↦ F p.1 p.2) (ρ.toMeasure.prod ρ.toMeasure)) :
    Integrable (fun ωs : Fin K → Z2 ↦ ∑ j : Fin K, ∑ k : Fin K, F (ωs j) (ωs k)) (piM ρ K) ∧
      ∫ ωs : Fin K → Z2, (∑ j : Fin K, ∑ k : Fin K, F (ωs j) (ωs k)) ∂(piM ρ K) =
        (K : ℝ) * (∫ ω, F ω ω ∂ρ.toMeasure) + ((K : ℝ) * ((K : ℝ) - 1)) *
          (∫ p : Z2 × Z2, F p.1 p.2 ∂(ρ.toMeasure.prod ρ.toMeasure)) := by
  let D := ∫ ω, F ω ω ∂ρ.toMeasure
  let O := ∫ p : Z2 × Z2, F p.1 p.2 ∂(ρ.toMeasure.prod ρ.toMeasure)
  have hint (j k : Fin K) : Integrable (fun ωs ↦ F (ωs j) (ωs k)) (piM ρ K) :=
    (eq_or_ne j k).elim (fun h ↦ h ▸ integrable_comp_eval (μ := fun _ ↦ ρ.toMeasure) hdiag)
      fun h ↦ (TauCeti.measurePreserving_eval_pair (fun _ ↦ ρ.toMeasure)
        h).integrable_comp_of_integrable hoff
  have hjk (j k : Fin K) : ∫ ωs, F (ωs j) (ωs k) ∂(piM ρ K) = O + ite (k = j) (D - O) 0 :=
    (eq_or_ne j k).elim (fun h ↦ by subst h; simp [D, integral_comp_eval
      (μ := fun _ ↦ ρ.toMeasure) (aesm_disc (f := fun ω ↦ F ω ω))]) fun h ↦ by
        have mp := TauCeti.measurePreserving_eval_pair (fun _ ↦ ρ.toMeasure) h; dsimp only [O]
        rw [← mp.map_eq, integral_map mp.measurable.aemeasurable aesm_disc]; simp [Ne.symm h]
  refine ⟨integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k, ?_⟩
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hint _ _]
  simp [fun j ↦ (integral_finsetSum Finset.univ fun k _ ↦ hint j k).trans (Finset.sum_congr
    rfl fun k _ ↦ hjk j k), Finset.sum_add_distrib]; ring
private noncomputable def rInner (v : C2) : C2 →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
private lemma ri_apply (u v : C2) : rInner u v = RCLike.re ⟪u, v⟫_ℂ := rfl
private lemma ri_symm (u v : C2) : rInner u v = rInner v u := inner_re_symm (𝕜 := ℂ) u v
private lemma ri_self (u : C2) : rInner u u = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
private lemma int_prod_ri {ρ : PMF Z2} {h : Z2 → C2} (hh : Integrable h ρ.toMeasure) :
    Integrable (fun p : Z2 × Z2 ↦ rInner (h p.2) (h p.1)) (ρ.toMeasure.prod ρ.toMeasure) ∧
      ∫ p : Z2 × Z2, rInner (h p.2) (h p.1) ∂(ρ.toMeasure.prod ρ.toMeasure) =
        ‖∫ ω, h ω ∂ρ.toMeasure‖ ^ 2 := by
  have hint : Integrable (fun p : Z2 × Z2 ↦ rInner (h p.2) (h p.1))
      (ρ.toMeasure.prod ρ.toMeasure) := (hh.norm.mul_prod hh.norm).mono' aesm_disc
    (Filter.Eventually.of_forall fun ⟨ω₁, ω₂⟩ ↦ (Real.norm_eq_abs _).trans_le
      ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm (h ω₂) (h ω₁)).trans_eq (mul_comm _ _))))
  refine ⟨hint, (integral_prod _ hint).trans ?_⟩
  simp_rw [fun ω₁ ↦ show ∫ ω₂, rInner (h ω₂) (h ω₁) ∂ρ.toMeasure =
      rInner (∫ ω₂, h ω₂ ∂ρ.toMeasure) (h ω₁) by
    simp_rw [ri_symm _ (h ω₁)]; exact (rInner (h ω₁)).integral_comp_comm hh]
  rw [(rInner (∫ ω₂, h ω₂ ∂ρ.toMeasure)).integral_comp_comm hh, ri_self]
private lemma int_f2 {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) {fHat : Z2 → C2}
    (hf2 : Summable (fun ω ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal)) :
    Integrable (fun ω : Z2 ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2) ρ.toMeasure := int_pmf ρ
  (hf2.congr fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; field_simp [(pmf_pos hρ ω).ne'])
private lemma int_wit_data {K : ℕ} {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω)
    {fHat : Z2 → C2} (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3))
    {μX : Measure R2} [IsProbabilityMeasure μX] : Integrable (fun p : (Fin K → Z2) × R2 ↦
      ‖rffWit fHat ρ p.1 p.2 - fourierSeriesTarget fHat p.2‖ ^ 2) ((piM ρ K).prod μX) := by
  have h21 := sum_of_f4 hρ hf4; set Bf := (2 * Real.pi)⁻¹ * ∑' ω, ‖fHat ω‖
  let B (ωs : Fin K → Z2) := ((2 * Real.pi * (K : ℝ)) ^ 2)⁻¹ * ∑ k : Fin K,
    ‖fHat (ωs k)‖ ^ 2 / (ρ (ωs k)).toReal ^ 2
  have hmaj : Integrable (fun p : (Fin K → Z2) × R2 ↦ 2 * (K : ℝ) * B p.1 + 2 * Bf ^ 2)
      ((piM ρ K).prod μX) := ((((integrable_finsetSum _ fun k _ ↦ integrable_comp_eval
    (μ := fun _ ↦ ρ.toMeasure) (i := k) (int_f2 hρ h21.1)).const_mul _).const_mul _).comp_fst
      μX).add (integrable_const _)
  refine hmaj.mono' (measurable_from_prod_countable_right fun ωs ↦ (((cont_ffe (latToVec ∘ ωs)
    (rffWitnessBeta fHat ρ ωs)).sub (continuous_fourierSeriesTarget h21.2)).norm.pow
      2).measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨ωs, x⟩ ↦ ?_)
  dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hβ : ‖rffWit fHat ρ ωs x‖ ^ 2 ≤ (K : ℝ) * B ωs := by
    rw [wit_eq_sum]; refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ))).trans_eq ?_
    simp [B, Finset.mul_sum, phi_norm hρ, mul_pow, inv_pow, div_eq_mul_inv, mul_left_comm,
      mul_comm, mul_assoc]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (rffWit fHat ρ ωs x)
    (fourierSeriesTarget fHat x)).trans (add_le_add le_rfl (norm_fourierSeriesTarget_le h21.2 x)))
    2, sq_nonneg (‖rffWit fHat ρ ωs x‖ - Bf)]
private lemma int_f4 {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω) {fHat : Z2 → C2}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    Integrable (fun ω : Z2 ↦ (‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2) ^ 2) ρ.toMeasure := int_pmf ρ
  (hf4.congr fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; field_simp [(pmf_pos hρ ω).ne'])
/-- Variance bound on the approximation term $\mathbb{E}_{\omega, x}[\|\beta(x) - f(x)\|^2]$. -/
theorem integral_rffWitness_data_error_le {K : ℕ} (hK : K ≠ 0) {ρ : PMF (Fin 2 → ℤ)}
    (hρ_pos : ∀ ω, 0 < ρ ω) {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3))
    {μX : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX] :
    ∫ ωs : Fin K → (Fin 2 → ℤ), (∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierFeatureEval
        (latToVec ∘ ωs) (rffWitnessBeta fHat ρ ωs) x - fourierSeriesTarget fHat x‖ ^ 2 ∂μX)
      ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤ ((2 * Real.pi) ^ 2 * (K : ℝ))⁻¹ *
        Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) -
        (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX := by
  have h21 := sum_of_f4 hρ_pos hf4; let tgt := fourierSeriesTarget fHat
  let wit := rffWit (K := K) fHat ρ; have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  rw [integral_integral_swap (f := fun ωs x ↦ ‖wit ωs x - tgt x‖ ^ 2) (int_wit_data hρ_pos hf4)]
  have hx_eval (x : R2) : ∫ ωs, ‖wit ωs x - tgt x‖ ^ 2 ∂(piM ρ K) = ((2 * Real.pi) ^ 2 *
      (K : ℝ))⁻¹ * ∫ ω, ‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2 ∂ρ.toMeasure -
        (K : ℝ)⁻¹ * ‖tgt x‖ ^ 2 := by
    have hr := int_rffPhi hK hρ_pos h21.2 x
    let Fx := fun ω₁ ω₂ ↦ rInner (rffPhi fHat ρ K ω₂ x) (rffPhi fHat ρ K ω₁ x)
    have hsplit (ωs : Fin K → Z2) : ‖wit ωs x - tgt x‖ ^ 2 = (∑ j, ∑ k, Fx (ωs j) (ωs k)) -
        2 * rInner (tgt x) (wit ωs x) + ‖tgt x‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), ← ri_apply, ri_symm (wit ωs x), ← ri_self (wit ωs x)]
      dsimp [wit]; rw [wit_eq_sum, map_sum]; congr 2; simp_rw [ri_symm (∑ _, _), map_sum]
      exact Finset.sum_comm
    have hFx (ω : Z2) : Fx ω ω = ((2 * Real.pi * (K : ℝ)) ^ 2)⁻¹ *
        (‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2) := by
      dsimp [Fx]; rw [ri_self, phi_norm hρ_pos, mul_pow, mul_pow, inv_pow, div_eq_mul_inv]; ring
    have hdbl := int_pi_dbl ρ K Fx
      (by simp_rw [hFx]; exact (int_f2 hρ_pos h21.1).const_mul _) (int_prod_ri hr.1).1
    have hβ_int : Integrable (fun ωs ↦ wit ωs x) (piM ρ K) := by
      simpa only [wit, wit_eq_sum] using
        integrable_finsetSum _ fun _ _ ↦ integrable_comp_eval (μ := fun _ ↦ ρ.toMeasure) hr.1
    have hpi_c := ((rInner (tgt x)).integrable_comp hβ_int).const_mul 2
    have hpi_sub : Integrable (fun ωs ↦ (∑ j : Fin K, ∑ k : Fin K, Fx (ωs j) (ωs k)) -
        2 * rInner (tgt x) (wit ωs x)) (piM ρ K) := hdbl.1.sub hpi_c
    simp_rw [hsplit]; rw [integral_add hpi_sub (integrable_const _), integral_sub hdbl.1 hpi_c,
      prob_int_c, integral_const_mul, (rInner (tgt x)).integral_comp_comm hβ_int,
      integral_rffWitness_eq_target hK hρ_pos h21.2 x, ri_self, hdbl.2, (int_prod_ri hr.1).2,
      hr.2, norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hFx, integral_const_mul]; field_simp [hKr, Real.pi_ne_zero]; ring
  simp_rw [hx_eval]
  have hf_sq : Integrable (fun x ↦ ‖tgt x‖ ^ 2) μX := Integrable.of_bound
    ((continuous_fourierSeriesTarget h21.2).norm.pow 2).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierSeriesTarget_le h21.2 x) 2))
  rw [integral_sub (integrable_const _) (hf_sq.const_mul _), prob_int_c, integral_const_mul]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (by positivity)) _
  simpa [prob_int_c, div_pow, ← pow_mul] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (f := fun _ ↦ (1 : ℝ))
      (g := fun ω ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2) (memLp_const 1)
      ((memLp_two_iff_integrable_sq aesm_disc).mpr (int_f4 hρ_pos hf4))
private noncomputable def diffCoeff {d : ℕ} (L : ConstCoeffDiffOp d) (fHat : Z2 → C2) (ρ : PMF Z2)
    (K : ℕ) (ω : Z2) : ℂ :=
  diffSym L fHat ω / ((2 * Real.pi : ℂ) * (K : ℂ) * ((ρ ω).toReal : ℂ))
private lemma diffCoeff_norm {d : ℕ} (L : ConstCoeffDiffOp d) {ρ : PMF Z2} (hρ : ∀ ω, 0 < ρ ω)
    (K : ℕ) (fHat : Z2 → C2) (ω : Z2) : ‖diffCoeff L fHat ρ K ω‖ =
      ‖diffSym L fHat ω‖ / (2 * Real.pi * (K : ℝ) * (ρ ω).toReal) := by
  simp [diffCoeff, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (pmf_pos hρ ω).le]
private lemma diffSym_sq_le {d : ℕ} (L : ConstCoeffDiffOp d) (fHat : Z2 → C2) (ω : Z2) :
    ‖diffSym L fHat ω‖ ^ 2 ≤ L.symbolNormSq (latToVec ω) * ‖fHat ω‖ ^ 2 := by
  dsimp [diffSym]; rw [L.symbolNormSq_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (L.symbol 0 (latToVec ω) *
    fHat ω 0) (L.symbol 1 (latToVec ω) * fHat ω 1)).trans_eq (by rw [norm_mul, norm_mul])) 2,
    sq_nonneg (‖L.symbol 0 (latToVec ω)‖ * ‖fHat ω 1‖ - ‖L.symbol 1 (latToVec ω)‖ * ‖fHat ω 0‖)]
private lemma int_diffCoeff_sq {d K : ℕ} (hK : K ≠ 0) (L : ConstCoeffDiffOp d) {C : ℝ}
    {ρ : PMF Z2} (hρ : IsBoundedMomentDist C d ρ) {fHat : Z2 → C2}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    Integrable (fun ω ↦ ‖diffCoeff L fHat ρ K ω‖ ^ 2) ρ.toMeasure := by
  have hsum : Summable (fun ω ↦ ‖diffSym L fHat ω‖ ^ 2 / (ρ ω).toReal) := Summable.of_nonneg_of_le
    (fun _ ↦ by positivity) (fun ω ↦ by
      have hp := pmf_pos hρ.1 ω; refine (div_le_div_of_nonneg_right (diffSym_sq_le L fHat ω)
        hp.le).trans ((mul_le_mul_iff_left₀ (pow_pos hp 3)).mp ?_); field_simp [hp.ne']
      nlinarith [sq_nonneg (2 * (ρ ω).toReal ^ 2 * L.symbolNormSq (latToVec ω) - ‖fHat ω‖ ^ 2),
        sq_nonneg ‖fHat ω‖]) ((sum_pmf_r2 L hρ).add hf4)
  exact int_pmf ρ ((hsum.mul_left ((2 * Real.pi * (K : ℝ)) ^ 2)⁻¹).congr fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), diffCoeff_norm L hρ.1]
    field_simp [(pmf_pos hρ.1 ω).ne', Nat.cast_ne_zero.mpr hK])
private lemma int_diff_aux {d K : ℕ} (hK : K ≠ 0) (L : ConstCoeffDiffOp d) {C : ℝ} {ρ : PMF Z2}
    (hρ : IsBoundedMomentDist C d ρ) {fHat : Z2 → C2}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    Integrable (fun ωs : Fin K → Z2 ↦ diffOpL2NormSq L (rffWit fHat ρ ωs)) (piM ρ K) ∧
      ∫ ωs : Fin K → Z2, diffOpL2NormSq L (rffWit fHat ρ ωs) ∂(piM ρ K) =
        (2 * Real.pi) ^ 2 * (K : ℝ) * (∫ ω, ‖diffCoeff L fHat ρ K ω‖ ^ 2 ∂ρ.toMeasure) +
          (1 - (K : ℝ)⁻¹) * targetDiffOpL2NormSq L fHat := by
  let c := diffCoeff L fHat ρ K; have haux := int_diffCoeff_sq hK L hρ hf4
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  let F : Z2 → Z2 → ℝ := fun ω₁ ω₂ ↦ if ω₁ = ω₂ then (2 * Real.pi) ^ 2 * ‖c ω₁‖ ^ 2 else 0
  have hfixed (ωs : Fin K → Z2) : diffOpL2NormSq L (rffWit fHat ρ ωs) =
      ∑ j : Fin K, ∑ k : Fin K, F (ωs j) (ωs k) := by
    rw [diffOpL2NormSq_def]; simp_rw [L.apply_fourierFeatureEval, fun k : Fin K ↦ show L.symbol 0
        ((latToVec ∘ ωs) k) * rffWitnessBeta fHat ρ ωs k 0 + L.symbol 1 ((latToVec ∘ ωs) k) *
        rffWitnessBeta fHat ρ ωs k 1 = c (ωs k) by
      simp [rffWitnessBeta_apply, c, diffCoeff, diffSym]; ring]; dsimp only [Function.comp_apply]
    simp_rw [norm_sq_re, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum, mul_star_cexp]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ int_cexp_re _ _ _]
    simp_rw [integral_finsetSum _ fun _ _ ↦ int_cexp_re _ _ _, int_box_cexp]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      dsimp [F]; split_ifs with h <;> [rw [h, ← Complex.star_def, ← norm_sq_re]; rfl]
  have hoff : Integrable (fun p : Z2 × Z2 ↦ F p.1 p.2) (ρ.toMeasure.prod ρ.toMeasure) :=
    ((haux.const_mul ((2 * Real.pi) ^ 2)).comp_fst ρ.toMeasure).mono' aesm_disc
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp [F]; split_ifs <;> [exact (abs_of_nonneg (by positivity)).le;
          (rw [abs_zero]; positivity)])
  have hdbl := int_pi_dbl ρ K F (by simpa [F] using haux.const_mul _) hoff
  simp_rw [hfixed]; refine ⟨hdbl.1, hdbl.2.trans ?_⟩
  have hinner (ω₁ : Z2) :
      ∫ ω₂, F ω₁ ω₂ ∂ρ.toMeasure = (ρ ω₁).toReal * ((2 * Real.pi) ^ 2 * ‖c ω₁‖ ^ 2) := by
    rw [show (fun ω₂ ↦ F ω₁ ω₂) = Set.indicator {ω₁} (fun _ ↦ (2 * Real.pi) ^ 2 * ‖c ω₁‖ ^ 2)
        from funext fun ω₂ ↦ by by_cases h : ω₁ = ω₂ <;> simp [F, h, eq_comm],
      integral_indicator (MeasurableSet.singleton _)]; simp [PMF.toMeasure_apply_singleton]
  simp_rw [F, ite_true, integral_const_mul] at hdbl ⊢
  rw [integral_prod _ hoff, PMF.integral_eq_tsum ρ _ hoff.integral_prod_left]
  simp_rw [hinner, smul_eq_mul, show ∀ ω₁, (ρ ω₁).toReal * ((ρ ω₁).toReal * ((2 * Real.pi) ^ 2 *
      ‖c ω₁‖ ^ 2)) = ((K : ℝ) ^ 2)⁻¹ * ‖diffSym L fHat ω₁‖ ^ 2 from fun ω₁ ↦ by
    rw [diffCoeff_norm L hρ.1]; field_simp [(pmf_pos hρ.1 ω₁).ne', hKr, Real.pi_ne_zero],
    tsum_mul_left, targetDiffOpL2NormSq_def]; dsimp only [c, diffSym]; field_simp [hKr]
/-- Exact penalty expectation identity accounting for repeated frequencies. -/
theorem integral_diffOp_rffWitness_eq {d K : ℕ} (hK : K ≠ 0) (L : ConstCoeffDiffOp d)
    {C : ℝ} {ρ : PMF (Fin 2 → ℤ)} (hρ : IsBoundedMomentDist C d ρ) {fHat : (Fin 2 → ℤ) →
      EuclideanSpace ℂ (Fin 2)} (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    let g : (Fin 2 → ℤ) → ℂ := fun ω ↦ (L.symbol 0 (latToVec ω) * fHat ω 0 + L.symbol 1
      (latToVec ω) * fHat ω 1) / ((2 * Real.pi : ℂ) * (K : ℂ) * ((ρ ω).toReal : ℂ))
    ∫ ωs : Fin K → (Fin 2 → ℤ), diffOpL2NormSq L (fourierFeatureEval (latToVec ∘ ωs)
        (rffWitnessBeta fHat ρ ωs)) ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) =
      (2 * Real.pi) ^ 2 * (K : ℝ) * (∫ ω, ‖g ω‖ ^ 2 ∂ρ.toMeasure) +
        (1 - (K : ℝ)⁻¹) * targetDiffOpL2NormSq L fHat := by
  intro _; exact (int_diff_aux hK L hρ hf4).2
/-- Uniform upper bound on the expected differential penalty of the witness estimator. -/
theorem integral_diffOp_rffWitness_le {d K : ℕ} (hK : K ≠ 0) (L : ConstCoeffDiffOp d) {C : ℝ}
    {ρ : PMF (Fin 2 → ℤ)} (hρ : IsBoundedMomentDist C d ρ) {fHat : (Fin 2 → ℤ) →
      EuclideanSpace ℂ (Fin 2)} (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3)) :
    ∫ ωs : Fin K → (Fin 2 → ℤ), diffOpL2NormSq L (fourierFeatureEval (latToVec ∘ ωs)
        (rffWitnessBeta fHat ρ ωs)) ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤
      (diffOpBoundConst L C / ((2 * Real.pi) ^ 2 * (K : ℝ))) *
        Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) +
        (1 - (K : ℝ)⁻¹) * targetDiffOpL2NormSq L fHat := by
  rw [integral_diffOp_rffWitness_eq hK L hρ hf4]; refine add_le_add ?_ le_rfl
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  let r : Z2 → ℝ := fun ω ↦ L.symbolNormSq (latToVec ω)
  let q : Z2 → ℝ := fun ω ↦ ‖fHat ω‖ ^ 2 / (ρ ω).toReal ^ 2
  have hr_lp : MemLp r 2 ρ.toMeasure := (memLp_two_iff_integrable_sq aesm_disc).mpr
    (integrable_symbolNormSq_sq_of_isBoundedMomentDist L hρ)
  have hf_lp : MemLp q 2 ρ.toMeasure :=
    (memLp_two_iff_integrable_sq aesm_disc).mpr (int_f4 hρ.1 hf4)
  have hle1 : (2 * Real.pi) ^ 2 * (K : ℝ) * ∫ ω, ‖diffCoeff L fHat ρ K ω‖ ^ 2 ∂ρ.toMeasure ≤
      (K : ℝ)⁻¹ * ∫ ω, r ω * q ω ∂ρ.toMeasure := by
    rw [← integral_const_mul, ← integral_const_mul]; refine integral_mono
      ((int_diffCoeff_sq hK L hρ hf4).const_mul _) ((hr_lp.integrable_mul hf_lp).const_mul _)
      fun ω ↦ ?_; have hp := pmf_pos hρ.1 ω; rw [diffCoeff_norm L hρ.1, div_pow]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (diffSym_sq_le L fHat ω)
      (sq_nonneg _)) (by positivity)).trans_eq ?_
    dsimp [r, q]; field_simp [hp.ne', hKr, Real.pi_ne_zero]
  refine hle1.trans ((mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hr_lp hf_lp)).trans_eq
    (Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _)) (by positivity)).trans ?_)
  simp only [q, div_pow, ← pow_mul]; exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sqrt_integral_symbolNormSq_sq_le L hρ) (Real.sqrt_nonneg _))
    (by positivity)).trans_eq (by field_simp [hKr, Real.pi_ne_zero])
/-- Conditional expected regularized loss
$\mathbb{E}[\ell(\beta(x), f(x) + \varepsilon) \mid \omega]$. -/
noncomputable def expectedLossCond {d K : ℕ} (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
    (L : ConstCoeffDiffOp d) (lam : ℝ) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), (‖fourierFeatureEval ω β p.1 -
    (fourierSeriesTarget fHat p.1 + realToComplexVec p.2)‖ ^ 2 +
    lam * diffOpL2NormSq L (fourierFeatureEval ω β)) ∂(μX.prod μEps)
/-- Definitional unfolding of `expectedLossCond`. -/
lemma expectedLossCond_def {d K : ℕ} (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
    (L : ConstCoeffDiffOp d) (lam : ℝ) (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2))
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    expectedLossCond μX μEps L lam fHat ω β = ∫ p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2), (‖fourierFeatureEval ω β p.1 - (fourierSeriesTarget fHat p.1 +
        realToComplexVec p.2)‖ ^ 2 + lam * diffOpL2NormSq L (fourierFeatureEval ω β))
      ∂(μX.prod μEps) := by rfl
/-- `expectedLossCond` is nonnegative when `0 ≤ lam`. -/
lemma expectedLossCond_nonneg {d K : ℕ} (μX μEps : Measure (EuclideanSpace ℝ (Fin 2)))
    (L : ConstCoeffDiffOp d) {lam : ℝ} (hlam : 0 ≤ lam)
    (fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)) (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) : 0 ≤ expectedLossCond μX μEps L lam fHat ω β := by
  rw [expectedLossCond_def]; exact integral_nonneg fun _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (diffOpL2NormSq_nonneg L _))
private lemma loss_eq_add {d K : ℕ} {μX μEps : Measure R2} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μEps] (L : ConstCoeffDiffOp d) (lam : ℝ) {fHat : Z2 → C2}
    (hf : Summable (fun ω ↦ ‖fHat ω‖)) (hEps_mean : ∫ ε : R2, ε ∂μEps = 0)
    (hEps_int : Integrable (fun ε : R2 ↦ ‖ε‖ ^ 2) μEps) (ω : Fin K → R2) (β : Fin K → C2) :
    expectedLossCond μX μEps L lam fHat ω β = (∫ x, ‖fourierFeatureEval ω β x -
      fourierSeriesTarget fHat x‖ ^ 2 ∂μX) + (∫ ε, ‖ε‖ ^ 2 ∂μEps) +
      lam * diffOpL2NormSq L (fourierFeatureEval ω β) := by
  rw [expectedLossCond_def]; simp_rw [sub_add_eq_sub_sub]
  let Δ := fun x ↦ fourierFeatureEval ω β x - fourierSeriesTarget fHat x
  have hrc : Continuous realToComplexVec := by simp_rw [funext realToComplexVec_def]; continuity
  have hΔc : Continuous Δ := (cont_ffe ω β).sub (continuous_fourierSeriesTarget hf)
  set B := ∑ k : Fin K, ‖β k‖ + (2 * Real.pi)⁻¹ * ∑' ω', ‖fHat ω'‖
  have hdiff_le (x : R2) : ‖Δ x‖ ≤ B := (norm_sub_le _ _).trans <| add_le_add (by
    rw [fourierFeatureEval_def]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦
      by rw [norm_smul, norm_cexpI, one_mul])) (norm_fourierSeriesTarget_le hf x)
  have hdata_int : Integrable (fun p : R2 × R2 ↦ ‖Δ p.1 - realToComplexVec p.2‖ ^ 2)
      (μX.prod μEps) := ((integrable_const (2 * B ^ 2)).add ((hEps_int.comp_snd μX).const_mul
    2)).mono' (Continuous.aestronglyMeasurable <| by fun_prop) (Filter.Eventually.of_forall
      fun ⟨x, ε⟩ ↦ by rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]; nlinarith
        [pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hdiff_le x)
          (norm_realToComplexVec ε).le)) 2, sq_nonneg (B - ‖ε‖)])
  have hx_int : Integrable (fun x ↦ ‖Δ x‖ ^ 2) μX := Integrable.of_bound (hΔc.norm.pow
    2).aestronglyMeasurable (B ^ 2) (Filter.Eventually.of_forall fun x ↦ (Real.norm_of_nonneg
      (sq_nonneg _)).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hdiff_le x) 2))
  rw [integral_add hdata_int (integrable_const _), prob_int_c, integral_prod _ hdata_int]
  simp_rw [fun x ↦ integral_noise_decomp hEps_mean hEps_int (Δ x)]
  rw [integral_add hx_int (integrable_const _), prob_int_c]
/-- Repaired Appendix Proposition (a) of Kiessling, Ström, and Tempone (2021). -/
theorem rff_expected_min_loss_le {d K : ℕ} (hK : K ≠ 0) {C lam σ : ℝ} (hlam : 0 ≤ lam)
    (L : ConstCoeffDiffOp d) {ρ : PMF (Fin 2 → ℤ)} (hρ : IsBoundedMomentDist C d ρ)
    {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)} (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 /
      (ρ ω).toReal ^ 3)) {μX μEps : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μEps] (hEps_mean : ∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0)
    (hEps_int : Integrable (fun ε : EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps) (hEps_var :
      ∫ ε : EuclideanSpace ℝ (Fin 2), ‖ε‖ ^ 2 ∂μEps = σ ^ 2) : ∃ C_bar : ℝ, 0 < C_bar ∧
      C_bar = diffOpBoundConst L C ∧ ∫ ωs : Fin K → (Fin 2 → ℤ), (⨅ β : Fin K →
        EuclideanSpace ℂ (Fin 2), expectedLossCond μX μEps L lam fHat (latToVec ∘ ωs) β)
        ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤ (1 + lam * C_bar) / ((2 * Real.pi) ^ 2 *
          (K : ℝ)) * Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
          (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX + lam * (1 - (K : ℝ)⁻¹) *
          targetDiffOpL2NormSq L fHat := by
  refine ⟨diffOpBoundConst L C, diffOpBoundConst_pos L C, rfl, ?_⟩
  have hf_sum := (sum_of_f4 hρ.1 hf4).2; let Lc := expectedLossCond (K := K) μX μEps L lam fHat
  let err (ωs : Fin K → Z2) := ∫ x, ‖rffWit fHat ρ ωs x - fourierSeriesTarget fHat x‖ ^ 2 ∂μX
  have hbdd (ωs : Fin K → Z2) : BddBelow (Set.range (fun β ↦ Lc (latToVec ∘ ωs) β)) :=
    ⟨0, by rintro _ ⟨β, rfl⟩; exact expectedLossCond_nonneg μX μEps L hlam fHat _ β⟩
  have hinf_int : Integrable (fun ωs ↦ ⨅ β, Lc (latToVec ∘ ωs) β) (piM ρ K) :=
    Integrable.of_bound aesm_disc ((∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX) + σ ^ 2)
      (Filter.Eventually.of_forall fun ωs ↦ by
        rw [Real.norm_of_nonneg (le_ciInf fun β ↦ expectedLossCond_nonneg _ _ _ hlam _ _ _)]
        simpa [Lc, loss_eq_add L lam hf_sum hEps_mean hEps_int, hEps_var,
          show fourierFeatureEval (latToVec ∘ ωs) 0 = 0 from funext (fourierFeatureEval_zero _)]
          using ciInf_le (hbdd ωs) 0)
  have hwit_eq (ωs : Fin K → Z2) : Lc (latToVec ∘ ωs) (rffWitnessBeta fHat ρ ωs) =
      err ωs + σ ^ 2 + lam * diffOpL2NormSq L (rffWit fHat ρ ωs) :=
    (loss_eq_add L lam hf_sum hEps_mean hEps_int _ _).trans (by rw [hEps_var])
  have hdata_int : Integrable err (piM ρ K) := (int_wit_data hρ.1 hf4).integral_prod_left
  have h12 : Integrable (fun ωs ↦ err ωs + σ ^ 2) (piM ρ K) := hdata_int.add (integrable_const _)
  have hpen := (int_diff_aux hK L hρ hf4).1.const_mul lam
  refine (integral_mono hinf_int ((h12.add hpen).congr <| Filter.Eventually.of_forall fun ωs ↦
    (hwit_eq ωs).symm) fun ωs ↦ ciInf_le (hbdd ωs) _).trans ?_
  simp_rw [hwit_eq]; rw [integral_add h12 hpen, integral_add hdata_int (integrable_const _),
    prob_int_c, integral_const_mul]
  exact (add_le_add (add_le_add (integral_rffWitness_data_error_le hK hρ.1 hf4) le_rfl)
    (mul_le_mul_of_nonneg_left (integral_diffOp_rffWitness_le hK L hρ hf4) hlam)).trans_eq
    (by ring)
/-- Unamended Appendix Proposition (a) specialization when $\mathcal{L}f = 0$. -/
theorem rff_expected_min_loss_le_of_diffOp_zero {d K : ℕ} (hK : K ≠ 0) {C lam σ : ℝ}
    (hlam : 0 ≤ lam) (L : ConstCoeffDiffOp d) {ρ : PMF (Fin 2 → ℤ)}
    (hρ : IsBoundedMomentDist C d ρ) {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hf4 : Summable (fun ω ↦ ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 3))
    (hLf : targetDiffOpL2NormSq L fHat = 0) {μX μEps : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μEps] (hEps_mean :
      ∫ ε : EuclideanSpace ℝ (Fin 2), ε ∂μEps = 0) (hEps_int : Integrable (fun ε :
        EuclideanSpace ℝ (Fin 2) ↦ ‖ε‖ ^ 2) μEps) (hEps_var : ∫ ε : EuclideanSpace ℝ (Fin 2),
          ‖ε‖ ^ 2 ∂μEps = σ ^ 2) : ∃ C_bar : ℝ, 0 < C_bar ∧ C_bar = diffOpBoundConst L C ∧
      ∫ ωs : Fin K → (Fin 2 → ℤ), (⨅ β : Fin K → EuclideanSpace ℂ (Fin 2),
        expectedLossCond μX μEps L lam fHat (latToVec ∘ ωs) β)
        ∂(Measure.pi fun _ : Fin K ↦ ρ.toMeasure) ≤ (1 + lam * C_bar) / ((2 * Real.pi) ^ 2 *
          (K : ℝ)) * Real.sqrt (∫ ω, ‖fHat ω‖ ^ 4 / (ρ ω).toReal ^ 4 ∂ρ.toMeasure) + σ ^ 2 -
          (K : ℝ)⁻¹ * ∫ x, ‖fourierSeriesTarget fHat x‖ ^ 2 ∂μX := by
  obtain ⟨C_bar, hpos, heq, hle⟩ := rff_expected_min_loss_le hK hlam L hρ hf4 (μX := μX)
    (μEps := μEps) hEps_mean hEps_int hEps_var; exact ⟨C_bar, hpos, heq, by simpa [hLf] using hle⟩
/-- Every frequency-wise orthogonal Fourier field `∑ i, ω i * fHat ω i = 0` satisfies
`targetDiffOpL2NormSq divDiffOp fHat = 0`. -/
theorem targetDiffOpL2NormSq_divDiffOp_eq_zero_of_orthogonal
    {fHat : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin 2)}
    (hdiv : ∀ ω : Fin 2 → ℤ, (ω 0 : ℂ) * fHat ω 0 + (ω 1 : ℂ) * fHat ω 1 = 0) :
    targetDiffOpL2NormSq divDiffOp fHat = 0 := by
  rw [targetDiffOpL2NormSq_def]; simp [mul_assoc, ← mul_add, hdiv]
end GeneralizationBounds
end Papers.arxiv_2102_02365
