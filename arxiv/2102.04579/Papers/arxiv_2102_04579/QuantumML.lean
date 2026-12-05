module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2102_04579.FockSpace

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Kernel Methods, Support Vector Machines, Hoeffding Estimation, and Appendix A

This module formalizes Section 2 (Definitions 1–4, quantum kernels, and Hoeffding probability
estimation), Section 3.3 (support vector machines with quantum kernels, dual SVM concavity, and
explicit Boson Sampling binning observable and projectors), and Appendix A (classical
probability estimation for Shor's period-finding subroutine) of
*Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`).

## Main definitions

- `FeatureMap` (Definition 1, `main.tex:181-183`), `IsKernel` (Definition 2, `main.tex:187-189`),
  `quantumKernel` (Eq. `eq:fMapKernel`, `main.tex:194`), `variationalProb` (`main.tex:212`),
  `unitaryKernel` (`main.tex:219`).
- `IsProbEstimate` (Definition 3, `main.tex:236-244`), `IsOverlapEstimate`
  (Definition 4, `main.tex:252-260`), `empiricalFreq`.
- `dualSvmObjective` (Eq. `eq:lagSVMOpt`, `main.tex:532`), `binningObservable`,
  `binningProjector` (`main.tex:616-619`).
- `shorOutcomeProb`, `shorEstimatorFun` (Appendix A, `main.tex:992-1004`).

## Main results

- `isKernel_quantumKernel`, `isKernel_unitaryKernel`: squared inner-product quantum kernels
  produce positive semidefinite Gram matrices via the Schur product theorem.
- `hoeffding_empiricalFreq`, `hoeffding_empiricalFreq_lt_delta`: Hoeffding sample-complexity
  guarantee for probability estimation (`main.tex:246`).
- `uniform_complex_avg_hoeffding`, `uniform_complex_avg_hoeffding_le_delta`: complex Hoeffding
  concentration for empirical averages over finite uniform spaces.
- `hilbertSchmidt_quantumKernel_eq`, `dualSvmQuadForm_nonneg`, `concaveOn_dualSvmObjective`,
  `explicitSvmProb_eq` (Eq. `eq:probSVM`, `main.tex:625-627`).
- `sum_shorOutcomeProb_eq_one`, `shorOutcomeProb_eq_norm_expect_sq`,
  `shor_classical_prob_estimation` (Appendix A, `main.tex:986-1007`).
-/

public section

namespace Papers.arxiv_2102_04579

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Section 2.1: Feature maps and positive semidefinite quantum kernels -/

/-- Definition 1 (Feature map, `main.tex:181-183`, `def:fMap`):
a map from a nonempty input set `X` into a complex Hilbert space `F`. -/
@[ext]
structure FeatureMap (X F : Type*) [Nonempty X] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] where
  /-- Underlying map encoding classical inputs as feature Hilbert-space vectors. -/
  toFun : X → F

/-- Gram matrix `K_{l, l'} = κ(x_l, x_{l'})` associated to a kernel function `κ` and points `x`. -/
def kernelGram {ι X : Type*} (κ : X → X → ℂ) (x : ι → X) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ κ (x i) (x j)

/-- Definition 2 (Kernel, `main.tex:187-189`, `def:kernel`):
a function `κ : X × X → ℂ` whose Gram matrix on every finite dataset of size `M ≥ 2` is positive
semidefinite. -/
def IsKernel {X : Type*} (κ : X → X → ℂ) : Prop :=
  ∀ (M : ℕ), 2 ≤ M → ∀ (x : Fin M → X), (kernelGram κ x).PosSemidef

/-- Quantum kernel induced by a feature map (`main.tex:194`, Eq. `eq:fMapKernel`):
`κ(x, y) = |⟨φ(x) | φ(y)⟩_F|^2`. -/
noncomputable def quantumKernel {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ : X → F) (x y : X) : ℂ :=
  ((‖inner ℂ (φ x) (φ y)‖ ^ 2 : ℝ) : ℂ)

/-- The inner-product Gram matrix `G_{i, j} = ⟨φ(x_i) | φ(x_j)⟩` is positive semidefinite. -/
theorem posSemidef_innerGram {ι X F : Type*} [Finite ι] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (φ : X → F) (x : ι → X) :
    (Matrix.of fun i j : ι ↦ inner ℂ (φ (x i)) (φ (x j))).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  let G : Matrix ι ι ℂ := Matrix.of fun i j ↦ inner ℂ (φ (x i)) (φ (x j))
  have hH : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v ↦ ?_⟩
  have hnorm : (star v ⬝ᵥ (G *ᵥ v)) =
      inner ℂ (∑ i : ι, v i • φ (x i)) (∑ j : ι, v j • φ (x j)) := by
    rw [sum_inner]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, G, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, Complex.star_def]
    ring
  rw [hnorm, inner_self_eq_norm_sq_to_K, ← map_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

/-- The transpose of a positive semidefinite complex matrix is positive semidefinite. -/
theorem posSemidef_transpose {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : Aᵀ.PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have h := congrFun (congrFun hA.1 j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · let w : ι → ℂ := fun i ↦ star (v i)
    have hv : (0 : ℂ) ≤ star w ⬝ᵥ (A *ᵥ w) := hA.2 w
    have heq : star v ⬝ᵥ (Aᵀ *ᵥ v) = star (star w ⬝ᵥ (A *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.transpose_apply, w,
        Finset.mul_sum, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hH := congrFun (congrFun hA.1 j) i
      simp only [Matrix.conjTranspose_apply] at hH
      rw [hH]
    rw [heq, Complex.nonneg_iff, Complex.star_def, Complex.conj_re, Complex.conj_im]
    exact ⟨(Complex.nonneg_iff.mp hv).1, by rw [← (Complex.nonneg_iff.mp hv).2]; simp⟩

/-- Every quantum kernel `κ(x, y) = |⟨φ(x) | φ(y)⟩|^2` has positive semidefinite Gram matrices on
every finite index type (`main.tex:191-195`). -/
theorem posSemidef_kernelGram_quantumKernel {ι X F : Type*} [Finite ι]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (φ : X → F) (x : ι → X) :
    (kernelGram (quantumKernel φ) x).PosSemidef := by
  let G : Matrix ι ι ℂ := Matrix.of fun i j ↦ inner ℂ (φ (x i)) (φ (x j))
  have hG : G.PosSemidef := posSemidef_innerGram φ x
  have hGT : Gᵀ.PosSemidef := posSemidef_transpose hG
  have hhad : (G ⊙ Gᵀ).PosSemidef := hG.hadamard hGT
  have heq : kernelGram (quantumKernel φ) x = G ⊙ Gᵀ := by
    ext i j
    simp only [kernelGram, quantumKernel, G, Matrix.hadamard_apply, Matrix.of_apply,
      Matrix.transpose_apply]
    rw [← inner_conj_symm (φ (x i)) (φ (x j)), Complex.norm_conj, ← Complex.normSq_eq_norm_sq,
      mul_comm, Complex.mul_conj]
  rw [heq]
  exact hhad

/-- Every quantum kernel `κ(x, y) = |⟨φ(x) | φ(y)⟩|^2` satisfies Definition 2 (`IsKernel`,
`main.tex:187-195`). -/
theorem isKernel_quantumKernel {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ : X → F) : IsKernel (quantumKernel φ) :=
  fun _ _ x ↦ posSemidef_kernelGram_quantumKernel φ x

/-- Variational classification output probability (`main.tex:212`, Eq. `eq:ibmprob`):
`Pr(b) = |⟨b | W U_{φ(x)} | 0⟩|^2`. -/
noncomputable def variationalProb {ι : Type*} [Fintype ι]
    (W Uφ : Matrix ι ι ℂ) (init out : EuclideanSpace ℂ ι) : ℝ :=
  ‖inner ℂ out ((WithLp.equiv 2 (ι → ℂ)).symm ((W * Uφ) *ᵥ init.ofLp))‖ ^ 2

/-- Quantum circuit kernel (`main.tex:219`, Eq. `eq:ibmkernel`):
`K_{l, l'} = |⟨0 | U_{φ(x_l)}† U_{φ(x_{l'})} | 0⟩|^2`. -/
noncomputable def unitaryKernel {ι X : Type*} [Fintype ι]
    (U : X → Matrix ι ι ℂ) (init : EuclideanSpace ℂ ι) (x y : X) : ℂ :=
  ((‖inner ℂ init ((WithLp.equiv 2 (ι → ℂ)).symm (((U x)ᴴ * U y) *ᵥ init.ofLp))‖ ^ 2 : ℝ) : ℂ)

/-- Eq. `eq:ibmkernel` (`main.tex:219`) agrees with `quantumKernel` for the feature map
`x ↦ U_x |init⟩`. -/
theorem unitaryKernel_eq_quantumKernel {ι X : Type*} [Fintype ι]
    (U : X → Matrix ι ι ℂ) (init : EuclideanSpace ℂ ι) (x y : X) :
    unitaryKernel U init x y =
      quantumKernel (fun z ↦ (WithLp.equiv 2 (ι → ℂ)).symm (U z *ᵥ init.ofLp)) x y := by
  unfold unitaryKernel quantumKernel
  congr 3
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [WithLp.equiv_symm_apply]
  rw [← Matrix.mulVec_mulVec]
  have h1 : ∀ a b : ι, inner ℂ (init.ofLp a) ((U x)ᴴ a b * (U y *ᵥ init.ofLp) b) =
      inner ℂ (U x b a * init.ofLp a) ((U y *ᵥ init.ofLp) b) := fun a b ↦ by
    simp [RCLike.inner_apply, Matrix.conjTranspose_apply]
    ring
  calc
    ∑ a : ι, inner ℂ (init.ofLp a) (((U x)ᴴ *ᵥ (U y *ᵥ init.ofLp)) a)
        = ∑ a : ι, inner ℂ (init.ofLp a) (∑ b : ι, (U x)ᴴ a b * (U y *ᵥ init.ofLp) b) := rfl
    _ = ∑ a : ι, ∑ b : ι, inner ℂ (init.ofLp a) ((U x)ᴴ a b * (U y *ᵥ init.ofLp) b) := by
          refine Finset.sum_congr rfl fun a _ ↦ inner_sum ..
    _ = ∑ a : ι, ∑ b : ι, inner ℂ (U x b a * init.ofLp a) ((U y *ᵥ init.ofLp) b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 a b
    _ = ∑ b : ι, ∑ a : ι, inner ℂ (U x b a * init.ofLp a) ((U y *ᵥ init.ofLp) b) :=
          Finset.sum_comm
    _ = ∑ b : ι, inner ℂ ((U x *ᵥ init.ofLp) b) ((U y *ᵥ init.ofLp) b) := by
          refine Finset.sum_congr rfl fun b _ ↦ (sum_inner ..).symm

/-- Every unitary circuit kernel `K_{l, l'} = |⟨0 | U_{x_l}† U_{x_{l'}} | 0⟩|^2` is a valid
kernel. -/
theorem isKernel_unitaryKernel {ι X : Type*} [Fintype ι]
    (U : X → Matrix ι ι ℂ) (init : EuclideanSpace ℂ ι) :
    IsKernel (unitaryKernel U init) := by
  have h : unitaryKernel U init =
      quantumKernel (fun z ↦ (WithLp.equiv 2 (ι → ℂ)).symm (U z *ᵥ init.ofLp)) := by
    funext x y; exact unitaryKernel_eq_quantumKernel U init x y
  rw [h]
  exact isKernel_quantumKernel _

/-! ### Section 2.2: Probability estimation, overlap estimation, and Hoeffding bounds -/

/-- Definition 3 (Probability estimation, `main.tex:236-244`):
an estimator `est : Ω → ℝ` over a randomness distribution `μ` estimates `P(x)` within additive
error `ε` with failure probability strictly less than `δ`. -/
def IsProbEstimate {α Ω : Type*} (P : PMF α) (x : α) (ε δ : ℝ)
    (μ : PMF Ω) (est : Ω → ℝ) : Prop :=
  μ.toOuterMeasure {ω | ε < |est ω - (P x).toReal|} < ENNReal.ofReal δ

/-- Definition 4 (Overlap estimation, `main.tex:252-260`):
an estimator `est : Ω → ℝ` over a randomness distribution `μ` estimates `|⟨φ | ψ⟩|^2` within
additive error `ε` with failure probability strictly less than `δ`. -/
def IsOverlapEstimate {F Ω : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (φ ψ : F) (ε δ : ℝ) (μ : PMF Ω) (est : Ω → ℝ) : Prop :=
  μ.toOuterMeasure {ω | ε < |est ω - ‖inner ℂ φ ψ‖ ^ 2|} < ENNReal.ofReal δ

/-- Empirical frequency `(1 / T) ∑_{j=1}^T 1_{ω_j = x}` of outcome `x` in `T` i.i.d. samples
(`main.tex:246`). -/
noncomputable def empiricalFreq {α : Type*} [DecidableEq α] {T : ℕ}
    (x : α) (ω : Fin T → α) : ℝ :=
  (∑ j : Fin T, if ω j = x then (1 : ℝ) else 0) / (T : ℝ)

/-- Hoeffding tail bound for `empiricalFreq` (`main.tex:246`):
for `T ≥ 1` i.i.d. draws from `P`, the empirical frequency deviates from `P(x)` by at least `ε`
with probability at most `2 exp(-2 T ε²)`. -/
theorem hoeffding_empiricalFreq {α : Type*} [Finite α] [DecidableEq α]
    (P : PMF α) (x : α) {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi fun _ : Fin T ↦ P).toOuterMeasure
      {ω | ε ≤ |empiricalFreq x ω - (P x).toReal|}).toReal ≤
      2 * Real.exp (-2 * (T : ℝ) * ε ^ 2) := by
  have : Fintype α := Fintype.ofFinite α
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (p := fun _ : Fin T ↦ P)
    (score := fun _ a ↦ if a = x then (1 : ℝ) else 0)
    (hscore := fun _ a _ ↦ by split_ifs <;> simp)
    (γ := ε) hε
  have hmean : ∑ a : α, (P a).toReal * (if a = x then (1 : ℝ) else 0) = (P x).toReal := by
    simp
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hevent : {ω : Fin T → α | ε ≤ |empiricalFreq x ω - (P x).toReal|} =
      {ω : Fin T → α | (T : ℝ) * ε ≤
        |(∑ j : Fin T, if ω j = x then (1 : ℝ) else 0) - (T : ℝ) * (P x).toReal|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalFreq]
    have hdiff : (∑ j : Fin T, if ω j = x then (1 : ℝ) else 0) - (T : ℝ) * (P x).toReal =
        (T : ℝ) * ((∑ j : Fin T, if ω j = x then (1 : ℝ) else 0) / (T : ℝ) - (P x).toReal) := by
      field_simp [hTR.ne']
    rw [hdiff, abs_mul, abs_of_pos hTR, mul_le_mul_iff_right₀ hTR]
  rw [hevent]
  exact h

/-- Sample complexity for Definition 3 (`main.tex:246`):
whenever `ε > 0`, `δ > 0`, and `Real.log (2 / δ) / (2 * ε ^ 2) < T`, `empiricalFreq` satisfies
`IsProbEstimate P x ε δ`. -/
theorem hoeffding_empiricalFreq_isProbEstimate {α : Type*} [Finite α] [DecidableEq α]
    (P : PMF α) (x : α) {T : ℕ} (hT : 0 < T) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : Real.log (2 / δ) / (2 * ε ^ 2) < (T : ℝ)) :
    IsProbEstimate P x ε δ (Cslib.Probability.PMF.pi fun _ : Fin T ↦ P) (empiricalFreq x) := by
  unfold IsProbEstimate
  have hsub : {ω : Fin T → α | ε < |empiricalFreq x ω - (P x).toReal|} ⊆
      {ω : Fin T → α | ε ≤ |empiricalFreq x ω - (P x).toReal|} :=
    fun _ h ↦ le_of_lt (show ε < _ from h)
  have hmono := MeasureTheory.measure_mono
    (μ := (Cslib.Probability.PMF.pi fun _ : Fin T ↦ P).toOuterMeasure) hsub
  have hne : (Cslib.Probability.PMF.pi fun _ : Fin T ↦ P).toOuterMeasure
      {ω | ε ≤ |empiricalFreq x ω - (P x).toReal|} ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have htail := hoeffding_empiricalFreq P x hT hε.le
  have hexp_lt : 2 * Real.exp (-2 * (T : ℝ) * ε ^ 2) < δ := by
    have hmul : Real.log (2 / δ) < 2 * (T : ℝ) * ε ^ 2 := by
      have hpos : 0 < 2 * ε ^ 2 := by positivity
      have := (div_lt_iff₀ hpos).mp hsample
      linarith
    have hlt1 : -(2 * (T : ℝ) * ε ^ 2) < Real.log (δ / 2) := by
      have hinv : Real.log (2 / δ) = -Real.log (δ / 2) := by
        rw [Real.log_div (by norm_num) hδ.ne', Real.log_div hδ.ne' (by norm_num)]
        ring
      linarith
    have hexp : Real.exp (-2 * (T : ℝ) * ε ^ 2) < δ / 2 := by
      calc
        Real.exp (-2 * (T : ℝ) * ε ^ 2) = Real.exp (-(2 * (T : ℝ) * ε ^ 2)) := by ring_nf
        _ < Real.exp (Real.log (δ / 2)) := Real.exp_lt_exp.mpr hlt1
        _ = δ / 2 := Real.exp_log (by positivity)
    linarith
  have hle_ofReal : (Cslib.Probability.PMF.pi fun _ : Fin T ↦ P).toOuterMeasure
      {ω | ε ≤ |empiricalFreq x ω - (P x).toReal|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (T : ℝ) * ε ^ 2)) :=
    (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).mpr htail
  exact lt_of_le_of_lt (hmono.trans hle_ofReal)
    ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hexp_lt)

/-- Complex-valued Hoeffding concentration for empirical averages over finite uniform spaces:
if `‖f a‖ ≤ B` for all `a : α`, then the empirical mean of `T` i.i.d. uniform samples deviates
from the uniform mean `(card α)⁻¹ ∑ a, f a` by strictly more than `γ * B` with probability at most
`4 exp(-T γ² / 4)`. -/
theorem uniform_complex_avg_hoeffding {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, ‖f a‖ ≤ B)
    (T : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let μ : ℂ := ((Fintype.card α : ℂ)⁻¹) * ∑ a : α, f a
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → α)).toOuterMeasure
      {ω | γ * B < ‖(∑ j : Fin T, f (ω j)) / (T : ℂ) - μ‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(T : ℝ) * γ ^ 2 / 4)) := by
  intro μ
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · have hf0 : ∀ a, f a = 0 := fun a ↦ norm_le_zero_iff.mp (hf a)
    have hμ0 : μ = 0 := by simp [μ, hf0]
    have hempty : {ω : Fin T → α | γ * 0 < ‖(∑ j : Fin T, f (ω j)) / (T : ℂ) - μ‖} = ∅ := by
      ext ω
      simp [hf0, hμ0]
    rw [hempty]
    simp
  · let sr : α → ℝ := fun a ↦ (f a).re / B
    let si : α → ℝ := fun a ↦ (f a).im / B
    have hsr : ∀ a, |sr a| ≤ 1 := fun a ↦ by
      dsimp [sr]
      rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
      exact (Complex.abs_re_le_norm (f a)).trans (hf a)
    have hsi : ∀ a, |si a| ≤ 1 := fun a ↦ by
      dsimp [si]
      rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
      exact (Complex.abs_im_le_norm (f a)).trans (hf a)
    have hγ' : 0 ≤ γ / Real.sqrt 2 := by positivity
    let Er : Set (Fin T → α) := {ω | γ / Real.sqrt 2 ≤ |(∑ j, sr (ω j)) / T - 𝔼 a, sr a|}
    let Ei : Set (Fin T → α) := {ω | γ / Real.sqrt 2 ≤ |(∑ j, si (ω j)) / T - 𝔼 a, si a|}
    have hre_eq : ∀ ω : Fin T → α,
        ((∑ j : Fin T, f (ω j)) / (T : ℂ) - μ).re / B =
          (∑ j : Fin T, sr (ω j)) / (T : ℝ) - 𝔼 a : α, sr a := fun ω ↦ by
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      have hμre : μ.re = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (f a).re := by
        dsimp [μ]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
      have hexp_re : (𝔼 a : α, sr a) = (∑ a : α, (f a).re) / (B * (Fintype.card α : ℝ)) := by
        rw [Finset.expect_eq_sum_div_card]
        simp only [sr, Finset.card_univ, ← Finset.sum_div, div_div]
      simp only [sr, Complex.sub_re, Complex.div_natCast_re, Complex.re_sum, hμre, hexp_re]
      simp_rw [← Finset.sum_div]
      field_simp [hBpos.ne', hcard, hTR]
    have him_eq : ∀ ω : Fin T → α,
        ((∑ j : Fin T, f (ω j)) / (T : ℂ) - μ).im / B =
          (∑ j : Fin T, si (ω j)) / (T : ℝ) - 𝔼 a : α, si a := fun ω ↦ by
      have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      have hμim : μ.im = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, (f a).im := by
        dsimp [μ]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
      have hexp_im : (𝔼 a : α, si a) = (∑ a : α, (f a).im) / (B * (Fintype.card α : ℝ)) := by
        rw [Finset.expect_eq_sum_div_card]
        simp only [si, Finset.card_univ, ← Finset.sum_div, div_div]
      simp only [si, Complex.sub_im, Complex.div_natCast_im, Complex.im_sum, hμim, hexp_im]
      simp_rw [← Finset.sum_div]
      field_simp [hBpos.ne', hcard, hTR]
    have hsub : {ω : Fin T → α | γ * B < ‖(∑ j : Fin T, f (ω j)) / (T : ℂ) - μ‖} ⊆ Er ∪ Ei := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_union, Er, Ei, Set.mem_ofPred_eq, not_or, not_le] at hnot
      obtain ⟨h1, h2⟩ := hnot
      rw [← hre_eq ω] at h1
      rw [← him_eq ω] at h2
      let z : ℂ := (∑ j : Fin T, f (ω j)) / (T : ℂ) - μ
      have hsq1 : (z.re / B) ^ 2 < (γ / Real.sqrt 2) ^ 2 := by
        have habs := abs_lt.mp (show |z.re / B| < γ / Real.sqrt 2 from h1)
        nlinarith [habs.1, habs.2]
      have hsq2 : (z.im / B) ^ 2 < (γ / Real.sqrt 2) ^ 2 := by
        have habs := abs_lt.mp (show |z.im / B| < γ / Real.sqrt 2 from h2)
        nlinarith [habs.1, habs.2]
      have hsum_lt : (z.re / B) ^ 2 + (z.im / B) ^ 2 < γ ^ 2 := by
        have h2sq : (γ / Real.sqrt 2) ^ 2 + (γ / Real.sqrt 2) ^ 2 = γ ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
        linarith
      have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hlt_sq : ‖z‖ ^ 2 < (γ * B) ^ 2 := by
        have hmul : (z.re / B) ^ 2 + (z.im / B) ^ 2 = ‖z‖ ^ 2 / B ^ 2 := by
          rw [hnorm_sq]; field_simp [hBpos.ne']
        rw [hmul, div_lt_iff₀ (sq_pos_of_pos hBpos)] at hsum_lt
        linarith [mul_pow γ B 2]
      have hlt : ‖z‖ < γ * B := by nlinarith [norm_nonneg z, mul_nonneg hγ hBpos.le]
      exact not_lt_of_ge hlt.le hω
    have h1 := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := T) sr hsr hγ'
    have h2 := Cslib.Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := T) si hsi hγ'
    have hmono := MeasureTheory.measure_mono
      (μ := (Cslib.Probability.PMF.uniformOfFintype (Fin T → α)).toOuterMeasure) hsub
    have hunion := MeasureTheory.measure_union_le
      (μ := (Cslib.Probability.PMF.uniformOfFintype (Fin T → α)).toOuterMeasure) Er Ei
    have hstep := hmono.trans (hunion.trans (add_le_add h1 h2))
    refine hstep.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hexp : -((T : ℝ) * (γ / Real.sqrt 2) ^ 2) / 2 = -(T : ℝ) * γ ^ 2 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hexp]
    ring

/-- Sample-complexity corollary of `uniform_complex_avg_hoeffding`: whenever `γ > 0`, `δ > 0`,
and `4 * Real.log (4 / δ) / γ ^ 2 < T`, the failure probability is strictly less than `δ`. -/
theorem uniform_complex_avg_hoeffding_lt_delta {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℂ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ a, ‖f a‖ ≤ B)
    {T : ℕ} {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hsample : 4 * Real.log (4 / δ) / γ ^ 2 < (T : ℝ)) :
    let μ : ℂ := ((Fintype.card α : ℂ)⁻¹) * ∑ a : α, f a
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → α)).toOuterMeasure
      {ω | γ * B < ‖(∑ j : Fin T, f (ω j)) / (T : ℂ) - μ‖} <
      ENNReal.ofReal δ := by
  intro μ
  have htail := uniform_complex_avg_hoeffding f hB hf T hγ.le
  refine lt_of_le_of_lt htail ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr ?_)
  have hmul : 4 * Real.log (4 / δ) < (T : ℝ) * γ ^ 2 := by
    have hpos : 0 < γ ^ 2 := by positivity
    have := (div_lt_iff₀ hpos).mp hsample
    linarith
  have hlt1 : -(T : ℝ) * γ ^ 2 / 4 < Real.log (δ / 4) := by
    have hinv : Real.log (4 / δ) = -Real.log (δ / 4) := by
      rw [Real.log_div (by norm_num) hδ.ne', Real.log_div hδ.ne' (by norm_num)]
      ring
    linarith
  have hexp : Real.exp (-(T : ℝ) * γ ^ 2 / 4) < δ / 4 := by
    calc
      Real.exp (-(T : ℝ) * γ ^ 2 / 4) < Real.exp (Real.log (δ / 4)) := Real.exp_lt_exp.mpr hlt1
      _ = δ / 4 := Real.exp_log (by positivity)
  linarith

/-! ### Section 3.3: Support vector machines with quantum kernels and Boson Sampling -/

/-- Hilbert–Schmidt inner product representation of the quantum kernel decision score
(`main.tex:515-524`): in density-matrix feature space,
`Tr((∑_l α_l y_l |φ(x_l)⟩⟨φ(x_l)|) * |φ(x)⟩⟨φ(x)|) = ∑_l α_l y_l |⟨φ(x_l) | φ(x)⟩|^2`. -/
theorem hilbertSchmidt_quantumKernel_eq {ι X : Type*} [Fintype ι] {L : ℕ}
    (φ : X → EuclideanSpace ℂ ι) (x : Fin L → X) (α y : Fin L → ℂ) (xNew : X) :
    ((∑ l : Fin L, (α l * y l) • Cslib.Quantum.pureState (φ (x l))) *
      Cslib.Quantum.pureState (φ xNew)).trace =
      ∑ l : Fin L, α l * y l * quantumKernel φ (x l) xNew := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    quantumKernel]
  have hfactor : ∑ i : ι, ∑ j : ι,
      (φ (x l)).ofLp i * star ((φ (x l)).ofLp j) *
        ((φ xNew).ofLp j * star ((φ xNew).ofLp i)) =
      (∑ j : ι, star ((φ (x l)).ofLp j) * (φ xNew).ofLp j) *
        (∑ i : ι, star ((φ xNew).ofLp i) * (φ (x l)).ofLp i) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor]
  have hin1 : ∑ j : ι, star ((φ (x l)).ofLp j) * (φ xNew).ofLp j = inner ℂ (φ (x l)) (φ xNew) := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have hin2 : ∑ i : ι, star ((φ xNew).ofLp i) * (φ (x l)).ofLp i =
      star (inner ℂ (φ (x l)) (φ xNew)) := by
    rw [← inner_conj_symm, PiLp.inner_apply]; simp [mul_comm]
  rw [hin1, hin2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Dual SVM quadratic objective (`main.tex:532`, Eq. `eq:lagSVMOpt`):
`W(α) = ∑_l α_l - (1/2) ∑_{l, l'} α_l y_l α_{l'} y_{l'} Re(κ(x_l, x_{l'}))`. -/
noncomputable def dualSvmObjective {L : ℕ} {X : Type*} (κ : X → X → ℂ) (x : Fin L → X)
    (y : Fin L → ℝ) (α : Fin L → ℝ) : ℝ :=
  (∑ l, α l) - (1 / 2 : ℝ) * ∑ l, ∑ l', α l * y l * α l' * y l' * (κ (x l) (x l')).re

/-- Nonnegativity of the quadratic form in the dual SVM objective for any kernel `κ`
(when `2 ≤ L`, matching Definition 2). -/
theorem dualSvmQuadForm_nonneg {L : ℕ} (hL : 2 ≤ L) {X : Type*} {κ : X → X → ℂ}
    (hκ : IsKernel κ) (x : Fin L → X) (y α : Fin L → ℝ) :
    0 ≤ ∑ l, ∑ l', α l * y l * α l' * y l' * (κ (x l) (x l')).re := by
  have hpsd := hκ L hL x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
  let v : Fin L → ℂ := fun l ↦ ((α l * y l : ℝ) : ℂ)
  have hre : 0 ≤ (star v ⬝ᵥ (kernelGram κ x *ᵥ v)).re := (Complex.nonneg_iff.mp (hpsd.2 v)).1
  have heq : (star v ⬝ᵥ (kernelGram κ x *ᵥ v)).re =
      ∑ l, ∑ l', α l * y l * α l' * y l' * (κ (x l) (x l')).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, kernelGram, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    have hmul : ((α l * y l : ℝ) : ℂ) * (κ (x l) (x l') * ((α l' * y l' : ℝ) : ℂ)) =
        (((α l * y l * α l' * y l' : ℝ) : ℂ)) * κ (x l) (x l') := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rwa [← heq]

/-- Concavity of the dual SVM objective (`main.tex:532`, Eq. `eq:lagSVMOpt`) on any convex set
(in particular on the soft-margin feasible region `{α | ∑ α_l y_l = 0 ∧ 0 ≤ α_l ≤ 1/(2nλ)}`). -/
theorem concaveOn_dualSvmObjective {L : ℕ} (hL : 2 ≤ L) {X : Type*} {κ : X → X → ℂ}
    (hκ : IsKernel κ) (x : Fin L → X) (y : Fin L → ℝ) {S : Set (Fin L → ℝ)} (hS : Convex ℝ S) :
    ConcaveOn ℝ S (dualSvmObjective κ x y) := by
  have hH : (kernelGram κ x).IsHermitian := (hκ L hL x).isHermitian
  have hsymm : ∀ l l', (κ (x l) (x l')).re = (κ (x l') (x l)).re := fun l l' ↦ by
    have h := congrFun (congrFun hH l') l
    simp only [kernelGram, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def] at h
    have hre := congrArg Complex.re h
    simpa using hre
  refine ⟨hS, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  let Q : (Fin L → ℝ) → ℝ := fun α ↦ ∑ l, ∑ l', α l * y l * α l' * y l' * (κ (x l) (x l')).re
  have hQ_diff : 0 ≤ Q (α₁ - α₂) := dualSvmQuadForm_nonneg hL hκ x y (α₁ - α₂)
  have hQ_id : a * Q α₁ + b * Q α₂ - Q (a • α₁ + b • α₂) = a * b * Q (α₁ - α₂) := by
    have hba : a = 1 - b := by linarith
    have hcross : ∑ l, ∑ l', α₁ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re =
        ∑ l, ∑ l', α₂ l * y l * α₁ l' * y l' * (κ (x l) (x l')).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
      rw [hsymm l' l]; ring
    simp only [Q, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have h1 : ∑ l, ∑ l', (a * α₁ l + b * α₂ l) * y l * (a * α₁ l' + b * α₂ l') * y l' *
          (κ (x l) (x l')).re =
        a ^ 2 * Q α₁ + 2 * a * b * (∑ l, ∑ l', α₁ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) +
          b ^ 2 * Q α₂ := by
      simp only [Q]
      have hexp : ∀ l l',
          (a * α₁ l + b * α₂ l) * y l * (a * α₁ l' + b * α₂ l') * y l' * (κ (x l) (x l')).re =
          a ^ 2 * (α₁ l * y l * α₁ l' * y l' * (κ (x l) (x l')).re) +
          a * b * (α₁ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) +
          a * b * (α₂ l * y l * α₁ l' * y l' * (κ (x l) (x l')).re) +
          b ^ 2 * (α₂ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) := fun l l' ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← hcross]
      ring
    have h2 : ∑ l, ∑ l', (α₁ l - α₂ l) * y l * (α₁ l' - α₂ l') * y l' * (κ (x l) (x l')).re =
        Q α₁ - 2 * (∑ l, ∑ l', α₁ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) + Q α₂ := by
      simp only [Q]
      have hexp : ∀ l l',
          (α₁ l - α₂ l) * y l * (α₁ l' - α₂ l') * y l' * (κ (x l) (x l')).re =
          (α₁ l * y l * α₁ l' * y l' * (κ (x l) (x l')).re) -
          (α₁ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) -
          (α₂ l * y l * α₁ l' * y l' * (κ (x l) (x l')).re) +
          (α₂ l * y l * α₂ l' * y l' * (κ (x l) (x l')).re) := fun l l' ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← hcross]
      ring
    change a * Q α₁ + b * Q α₂ - _ = a * b * _
    rw [h1, h2]
    have ha2 : a - a ^ 2 = a * b := by nlinarith
    have hb2 : b - b ^ 2 = a * b := by nlinarith
    linear_combination Q α₁ * ha2 + Q α₂ * hb2
  have hlin : ∑ l, (a • α₁ + b • α₂) l = a * (∑ l, α₁ l) + b * (∑ l, α₂ l) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  change a * dualSvmObjective κ x y α₁ + b * dualSvmObjective κ x y α₂ ≤
    dualSvmObjective κ x y (a • α₁ + b • α₂)
  unfold dualSvmObjective
  change a * ((∑ l, α₁ l) - 1 / 2 * Q α₁) + b * ((∑ l, α₂ l) - 1 / 2 * Q α₂) ≤
    (∑ l, (a • α₁ + b • α₂) l) - 1 / 2 * Q (a • α₁ + b • α₂)
  rw [hlin]
  have hprod : 0 ≤ a * b * Q (α₁ - α₂) := mul_nonneg (mul_nonneg ha hb) hQ_diff
  linarith [hQ_id]

/-- Binning observable `𝒩 = ∑_{s ∈ Φ_{m, n}} g(s) |s⟩⟨s|` for explicit Boson Sampling SVM
(`main.tex:616`, Eq. `eq:qmeasBSSVM`), where `g : FockIndex m n → ℝ` takes values in `{-1, +1}`. -/
def binningObservable {m n : ℕ} (g : FockIndex m n → ℝ) :
    Matrix (FockIndex m n) (FockIndex m n) ℂ :=
  Matrix.diagonal fun s ↦ (g s : ℂ)

/-- Label projector `Π_y = (1 + y 𝒩) / 2` (`main.tex:619`). -/
noncomputable def binningProjector {m n : ℕ} (g : FockIndex m n → ℝ) (y : ℝ) :
    Matrix (FockIndex m n) (FockIndex m n) ℂ :=
  ((1 / 2 : ℂ)) • ((1 : Matrix (FockIndex m n) (FockIndex m n) ℂ) + (y : ℂ) • binningObservable g)

/-- `𝒩` is Hermitian. -/
theorem binningObservable_isHermitian {m n : ℕ} (g : FockIndex m n → ℝ) :
    (binningObservable g).IsHermitian := by
  ext s t
  simp [binningObservable, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> simp_all

/-- `𝒩^2 = 1` whenever `g(s) ∈ {-1, +1}` for all `s`. -/
theorem binningObservable_sq_eq_one {m n : ℕ} {g : FockIndex m n → ℝ}
    (hg : ∀ s, g s = 1 ∨ g s = -1) :
    binningObservable g * binningObservable g = 1 := by
  unfold binningObservable
  rw [Matrix.diagonal_mul_diagonal]
  ext s t
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rcases hg s with hs | hs <;> simp [hs]
  · rfl

/-- Decomposition `𝒩 = Π_{+1} - Π_{-1}` (`main.tex:619`). -/
theorem binningProjector_sub {m n : ℕ} (g : FockIndex m n → ℝ) :
    binningProjector g 1 - binningProjector g (-1) = binningObservable g := by
  ext s t
  simp only [binningProjector, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Completeness `Π_{+1} + Π_{-1} = 1`. -/
theorem binningProjector_add {m n : ℕ} (g : FockIndex m n → ℝ) :
    binningProjector g 1 + binningProjector g (-1) = 1 := by
  ext s t
  simp only [binningProjector, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_one, Complex.ofReal_neg]
  ring

/-- Idempotence `Π_y^2 = Π_y` for `y ∈ {-1, +1}` and `g(s) ∈ {-1, +1}`. -/
theorem binningProjector_sq {m n : ℕ} {g : FockIndex m n → ℝ}
    (hg : ∀ s, g s = 1 ∨ g s = -1) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    binningProjector g y * binningProjector g y = binningProjector g y := by
  have hy2 : (y : ℂ) * (y : ℂ) = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hN2 : binningObservable g * binningObservable g = 1 := binningObservable_sq_eq_one hg
  have hsq : ((y : ℂ) • binningObservable g) * ((y : ℂ) • binningObservable g) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hy2, one_smul, hN2]
  unfold binningProjector
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq]
  ext s t
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Explicit method output probability (`main.tex:625-627`, Eq. `eq:probSVM`):
for any normalized state `χ ∈ FockSpace m n` (in particular `χ = BS(θ) Û_x |t⟩`),
`Tr[Π_y |χ⟩⟨χ|] = (1 / 2) * (1 + y * ⟨χ | 𝒩 | χ⟩)`. -/
theorem explicitSvmProb_eq {m n : ℕ} (g : FockIndex m n → ℝ) (y : ℝ)
    {χ : FockSpace m n} (hχ : ‖χ‖ = 1) :
    (binningProjector g y * Cslib.Quantum.pureState χ).trace =
      (1 / 2 : ℂ) * (1 + (y : ℂ) *
        inner ℂ χ ((WithLp.equiv 2 (FockIndex m n → ℂ)).symm (binningObservable g *ᵥ χ.ofLp))) := by
  unfold binningProjector
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Cslib.Quantum.trace_pureState,
    hχ]
  have hN : (binningObservable g * Cslib.Quantum.pureState χ).trace =
      inner ℂ χ ((WithLp.equiv 2 (FockIndex m n → ℂ)).symm (binningObservable g *ᵥ χ.ofLp)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
      PiLp.inner_apply, WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.star_def]
    ring
  rw [hN]
  simp

/-! ### Appendix A: Classical probability estimation for Shor's period-finding algorithm -/

/-- Phase factor `exp(2πi x y / N)` appearing in Shor's period-finding output state
(`main.tex:986`). -/
noncomputable def shorPhase (N : ℕ) (x y : Fin N) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I * (x.1 : ℂ) * (y.1 : ℂ)) / (N : ℂ))

/-- Measurement outcome probability `Pr[y₀, v]` in Shor's period-finding subroutine
(`main.tex:992`). -/
noncomputable def shorOutcomeProb {α : Type*} [DecidableEq α] (N : ℕ)
    (f : Fin N → α) (y₀ : Fin N) (v : α) : ℝ :=
  ‖((N : ℂ)⁻¹) * ∑ x ∈ Finset.univ.filter fun x : Fin N ↦ f x = v, shorPhase N x y₀‖ ^ 2

/-- Normalization of Shor's period-finding output distribution (`main.tex:986-992`):
`∑_{y, v} Pr[y, v] = 1` for every `N ≥ 1` and `f : Fin N → α`. -/
theorem sum_shorOutcomeProb_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 0 < N) (f : Fin N → α) :
    ∑ y : Fin N, ∑ v : α, shorOutcomeProb N f y v = 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have horth : ∀ x₁ x₂ : Fin N,
      ∑ y : Fin N, star (shorPhase N x₁ y) * shorPhase N x₂ y =
        if x₁ = x₂ then (N : ℂ) else 0 := by
    intro x₁ x₂
    let ζ : ℂ := Complex.exp ((2 * Real.pi * Complex.I * ((x₂.1 : ℂ) - (x₁.1 : ℂ))) / (N : ℂ))
    have hterm : ∀ y : Fin N, star (shorPhase N x₁ y) * shorPhase N x₂ y = ζ ^ y.1 := fun y ↦ by
      unfold shorPhase
      dsimp [ζ]
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) N]
    by_cases hx : x₁ = x₂
    · subst hx
      have hζ1 : ζ = 1 := by simp [ζ]
      simp [hζ1]
    · simp only [hx, ↓reduceIte]
      have hζN : ζ ^ N = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (N : ℂ) * (2 * Real.pi * Complex.I * ((x₂.1 : ℂ) - (x₁.1 : ℂ)) / (N : ℂ)) =
            ((x₂.1 : ℤ) - (x₁.1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
          field_simp [hN0]; push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have hζne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have := Real.pi_ne_zero
          simp [Complex.I_ne_zero, this]
        have hdiff : ((x₂.1 : ℂ) - (x₁.1 : ℂ)) = (k : ℂ) * (N : ℂ) := by
          have hk' : (2 * Real.pi * Complex.I) * (((x₂.1 : ℂ) - (x₁.1 : ℂ)) / (N : ℂ)) =
              (2 * Real.pi * Complex.I) * (k : ℂ) := by
            linear_combination hk
          have hdiv := mul_left_cancel₀ hpi hk'
          exact (div_eq_iff hN0).mp hdiv
        have hint : ((x₂.1 : ℤ) - (x₁.1 : ℤ)) = k * (N : ℤ) := by
          exact_mod_cast hdiff
        have hlt1 : -(N : ℤ) < (x₂.1 : ℤ) - (x₁.1 : ℤ) := by omega
        have hlt2 : (x₂.1 : ℤ) - (x₁.1 : ℤ) < (N : ℤ) := by omega
        have hk0 : k = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have : k * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
            omega
          · have : (N : ℤ) ≤ k * (N : ℤ) := by nlinarith
            omega
        rw [hk0, zero_mul] at hint
        exact hx (Fin.ext (by omega))
      have hgeom := mul_geom_sum ζ N
      rw [hζN, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζne)
  have hsumC : ∑ y : Fin N, ∑ v : α, ((shorOutcomeProb N f y v : ℝ) : ℂ) = 1 := by
    have hterm : ∀ y : Fin N, ∀ v : α, ((shorOutcomeProb N f y v : ℝ) : ℂ) =
        ((N : ℂ) * (N : ℂ))⁻¹ *
          ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
            ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
              star (shorPhase N x₁ y) * shorPhase N x₂ y := fun y v ↦ by
      unfold shorOutcomeProb
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_mul, map_inv₀,
        Complex.conj_natCast, map_sum]
      have hpull : (N : ℂ)⁻¹ * (∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
            star (shorPhase N x₁ y)) *
          ((N : ℂ)⁻¹ * ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v), shorPhase N x₂ y) =
          ((N : ℂ) * (N : ℂ))⁻¹ *
            ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
              ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
                star (shorPhase N x₁ y) * shorPhase N x₂ y := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [mul_inv, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
        ring
      simpa [Complex.star_def] using hpull
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ v : α,
        ∑ y : Fin N, ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
          ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
            star (shorPhase N x₁ y) * shorPhase N x₂ y =
        ((Finset.univ.filter fun x : Fin N ↦ f x = v).card : ℂ) * (N : ℂ) := fun v ↦ by
      rw [Finset.sum_comm]
      calc
        ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
            ∑ y : Fin N, ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
              star (shorPhase N x₁ y) * shorPhase N x₂ y
            = ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
                ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
                  ∑ y : Fin N, star (shorPhase N x₁ y) * shorPhase N x₂ y := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
        _ = ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
              ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
                if x₁ = x₂ then (N : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ horth x₁ x₂
        _ = ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v), (N : ℂ) := by
              refine Finset.sum_congr rfl fun x₁ hx₁ ↦ by simp [hx₁]
        _ = ((Finset.univ.filter fun x : Fin N ↦ f x = v).card : ℂ) * (N : ℂ) := by
              simp
    have hsum_v : ∑ v : α, ((N : ℂ) * (N : ℂ))⁻¹ *
        ∑ y : Fin N, ∑ x₁ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
          ∑ x₂ ∈ Finset.univ.filter (fun x : Fin N ↦ f x = v),
            star (shorPhase N x₁ y) * shorPhase N x₂ y = 1 := by
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
      have hcard : ∑ v : α, (Finset.univ.filter fun x : Fin N ↦ f x = v).card = N := by
        have hpart := Finset.sum_card_fiberwise_eq_card_filter
          (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset α)) (g := f)
        simpa using hpart
      have hcardC : ∑ v : α, ((Finset.univ.filter fun x : Fin N ↦ f x = v).card : ℂ) =
          (N : ℂ) := by
        exact_mod_cast hcard
      rw [hcardC]
      field_simp [hN0]
    simpa [← Finset.mul_sum] using hsum_v
  have hre := congrArg Complex.re hsumC
  simpa [Complex.re_sum] using hre

/-- Classical indicator-phase function `g_{x₀, y₀}(x)` (`main.tex:998`). -/
noncomputable def shorEstimatorFun {α : Type*} [DecidableEq α] (N : ℕ)
    (f : Fin N → α) (x₀ y₀ : Fin N) (x : Fin N) : ℂ :=
  if f x = f x₀ then shorPhase N x y₀ else 0

/-- Every value of `g_{x₀, y₀}` has complex norm at most `1`. -/
theorem norm_shorEstimatorFun_le_one {α : Type*} [DecidableEq α] (N : ℕ)
    (f : Fin N → α) (x₀ y₀ x : Fin N) :
    ‖shorEstimatorFun N f x₀ y₀ x‖ ≤ 1 := by
  unfold shorEstimatorFun shorPhase
  split_ifs
  · have harg : (2 * Real.pi * Complex.I * (x.1 : ℂ) * (y₀.1 : ℂ)) / (N : ℂ) =
        (((2 * Real.pi * (x.1 : ℝ) * (y₀.1 : ℝ)) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  · simp

/-- Eq. `main.tex:1004`: `Pr[y₀, f(x₀)] = |𝔼_{x ← Unif(Fin N)}[g_{x₀, y₀}(x)]|^2`. -/
theorem shorOutcomeProb_eq_norm_expect_sq {α : Type*} [DecidableEq α] (N : ℕ)
    (f : Fin N → α) (x₀ y₀ : Fin N) :
    shorOutcomeProb N f y₀ (f x₀) =
      ‖((N : ℂ)⁻¹) * ∑ x : Fin N, shorEstimatorFun N f x₀ y₀ x‖ ^ 2 := by
  unfold shorOutcomeProb shorEstimatorFun
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Classical Monte Carlo probability estimation for Shor's period-finding subroutine
(Appendix A, `main.tex:1007`): the squared modulus of the empirical mean of `g_{x₀, y₀}` over `T`
i.i.d. uniform samples in `Fin N` estimates `Pr[y₀, f(x₀)]` within additive error `ε` with
failure probability strictly less than `δ` whenever `16 * log(4 / δ) / ε² < T`. -/
theorem shor_classical_prob_estimation {α : Type*} [DecidableEq α]
    {N : ℕ} [NeZero N] (f : Fin N → α) (x₀ y₀ : Fin N)
    {T : ℕ} (hT : 0 < T) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsample : 16 * Real.log (4 / δ) / ε ^ 2 < (T : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin N)).toOuterMeasure
      {ω | ε < |‖(∑ j : Fin T, shorEstimatorFun N f x₀ y₀ (ω j)) / (T : ℂ)‖ ^ 2 -
        shorOutcomeProb N f y₀ (f x₀)|} <
      ENNReal.ofReal δ := by
  let g := shorEstimatorFun N f x₀ y₀
  let μ : ℂ := ((N : ℂ)⁻¹) * ∑ x : Fin N, g x
  have hμ_norm : ‖μ‖ ≤ 1 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    dsimp [μ]
    calc
      ‖((N : ℂ)⁻¹) * ∑ x : Fin N, g x‖
          = (N : ℝ)⁻¹ * ‖∑ x : Fin N, g x‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (N : ℝ)⁻¹ * ∑ x : Fin N, ‖g x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _x : Fin N, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ ↦ norm_shorEstimatorFun_le_one N f x₀ y₀ x)
              (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hNpos.ne']
  have hemp_norm : ∀ ω : Fin T → Fin N, ‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ ≤ 1 := fun ω ↦ by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    calc
      ‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖
          = ‖∑ j : Fin T, g (ω j)‖ / (T : ℝ) := by
            rw [norm_div, Complex.norm_natCast]
      _ ≤ (∑ j : Fin T, ‖g (ω j)‖) / (T : ℝ) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) hTpos.le
      _ ≤ (∑ _j : Fin T, (1 : ℝ)) / (T : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun j _ ↦ norm_shorEstimatorFun_le_one N f x₀ y₀ (ω j))
              hTpos.le
      _ = 1 := by simp [div_self hTpos.ne']
  have hsub :
      {ω : Fin T → Fin N | ε < |‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ ^ 2 -
        shorOutcomeProb N f y₀ (f x₀)|} ⊆
      {ω : Fin T → Fin N | (ε / 2) * 1 < ‖(∑ j : Fin T, g (ω j)) / (T : ℂ) - μ‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [shorOutcomeProb_eq_norm_expect_sq] at hω
    change ε < |‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ ^ 2 - ‖μ‖ ^ 2| at hω
    have hdiff : |‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ ^ 2 - ‖μ‖ ^ 2| ≤
        2 * ‖(∑ j : Fin T, g (ω j)) / (T : ℂ) - μ‖ := by
      have hfac : ‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ ^ 2 - ‖μ‖ ^ 2 =
          (‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ - ‖μ‖) *
            (‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ + ‖μ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ - ‖μ‖| ≤
          ‖(∑ j : Fin T, g (ω j)) / (T : ℂ) - μ‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ + ‖μ‖ ≤ 2 := by
        linarith [hemp_norm ω, hμ_norm]
      nlinarith [abs_nonneg (‖(∑ j : Fin T, g (ω j)) / (T : ℂ)‖ - ‖μ‖),
        norm_nonneg ((∑ j : Fin T, g (ω j)) / (T : ℂ) - μ)]
    linarith
  have hmono := MeasureTheory.measure_mono
    (μ := (Cslib.Probability.PMF.uniformOfFintype (Fin T → Fin N)).toOuterMeasure) hsub
  have hsample' : 4 * Real.log (4 / δ) / (ε / 2) ^ 2 < (T : ℝ) := by
    have : 4 * Real.log (4 / δ) / (ε / 2) ^ 2 = 16 * Real.log (4 / δ) / ε ^ 2 := by ring
    rwa [this]
  have hhoeff := uniform_complex_avg_hoeffding_lt_delta g zero_le_one
    (fun x ↦ norm_shorEstimatorFun_le_one N f x₀ y₀ x) (by positivity : 0 < ε / 2) hδ hsample'
  dsimp only at hhoeff
  simp only [Fintype.card_fin] at hhoeff
  exact lt_of_le_of_lt hmono hhoeff

end Papers.arxiv_2102_04579

end
