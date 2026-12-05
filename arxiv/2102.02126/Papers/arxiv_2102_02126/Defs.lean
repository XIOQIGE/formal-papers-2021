module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Guo, Erik Mårtensson, Paul Stankovski
   Wagner, "On the Sample Complexity of solving LWE using BKW-Style Algorithms",
   arXiv:2102.02126, https://arxiv.org/abs/2102.02126. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for BKW-Style LWE Distinguishers (`arXiv:2102.02126`)

Core definitions and foundational properties for the formalization of
Qian Guo, Erik Mårtensson, and Paul Stankovski Wagner,
*On the Sample Complexity of solving LWE using BKW-Style Algorithms* (`arXiv:2102.02126`).

## Main definitions

* `Papers.arxiv_2102_02126.IsLWESample` & `lweSampleMatrix`: sample-wise (`eq:LWE`) and
  matrix-form (`eq:LWEMatrix`) Search LWE relations from Section 2.1 (Definition 1).
* `Papers.arxiv_2102_02126.lweSamplePMF` & `lweSamplesPMF`: independent reduced LWE sample
  distributions over `ZMod q`.
* `Papers.arxiv_2102_02126.roundedGaussianProb` & `roundedGaussianPMF`: the rounded Gaussian
  distribution `Ψ̄_{σ, q}` wrapped modulo `q` (Section 2.2).
* `Papers.arxiv_2102_02126.addPMF`, `subPMF`, `iteratedAddPMF`: exact discrete noise
  convolution corresponding to plain BKW reduction steps (Section 3.1).
* `Papers.arxiv_2102_02126.errorCount` & `llrDistinguisherScore`: the optimal log-likelihood
  ratio distinguisher (`eq:LLR`, Section 4.1).
* `Papers.arxiv_2102_02126.fftSampleTable` & `fftDistinguisher`: the FFT distinguisher
  (`eq:f`, `eq:FFT`, Section 4.2).
* `Papers.arxiv_2102_02126.prunedHypotheses`, `fftBiasLowerBound`,
  `fftSampleComplexityBound`, `prunedFFTSampleComplexityBound`: pruned hypothesis box and
  theoretical sample complexity upper bounds (`eq:SamplesTheory`, `eq:SamplesLimHypTheory`,
  Sections 4.2–4.3).
-/

public section

namespace Papers.arxiv_2102_02126

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

/-! ### Section 2.1: LWE Sample and Matrix Representations -/

/-- A single LWE sample `(a, b)` satisfies `b = ⟨a, s⟩ + e` over `ZMod q`
(`arXiv:2102.02126`, Definition 1, `eq:LWE`). -/
def IsLWESample {n q : ℕ} (a s : Fin n → ZMod q) (e b : ZMod q) : Prop :=
  b = dotProduct a s + e

/-- The matrix `A = [a₁ᵀ, …, aₘᵀ] ∈ ZMod q^{n × m}` whose columns are the sample vectors
(`arXiv:2102.02126`, Section 2.1, `eq:LWEMatrix`). -/
def lweSampleMatrix {n m q : ℕ} (a : Fin m → Fin n → ZMod q) :
    Matrix (Fin n) (Fin m) (ZMod q) :=
  Matrix.of fun i j => a j i

/-- Equivalence between the `m` sample-wise LWE equations `eq:LWE` and the matrix form
`b = s A + e` (`eq:LWEMatrix`). -/
theorem isLWESample_iff_matrixForm {n m q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e b : Fin m → ZMod q) :
    (∀ i : Fin m, IsLWESample (a i) s (e i) (b i)) ↔
      b = Matrix.vecMul s (lweSampleMatrix a) + e := by
  constructor
  · intro h
    funext i
    simp only [Pi.add_apply, Matrix.vecMul, lweSampleMatrix, Matrix.of_apply]
    have hi : b i = dotProduct (a i) s + e i := h i
    rw [hi, dotProduct_comm]
  · intro h i
    have hi := congrFun h i
    simp only [Pi.add_apply, Matrix.vecMul, lweSampleMatrix, Matrix.of_apply] at hi
    rw [IsLWESample, dotProduct_comm]
    exact hi

/-- Equivalence between `eq:LWE` and the row-major matrix-vector form `b = A *ᵥ s + e`,
matching `Cslib.Crypto.LWE.publicMatrix`. -/
theorem isLWESample_iff_mulVec {n m q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e b : Fin m → ZMod q) :
    (∀ i : Fin m, IsLWESample (a i) s (e i) (b i)) ↔
      b = (Matrix.of a).mulVec s + e := by
  constructor
  · intro h
    funext i
    simpa [IsLWESample, Matrix.mulVec, Pi.add_apply] using h i
  · intro h i
    simpa [IsLWESample, Matrix.mulVec, Pi.add_apply] using congrFun h i

/-- Bridge between the sample-wise LWE equations and the first column of
`Cslib.Crypto.LWE.publicMatrix`. -/
theorem isLWESample_iff_publicMatrix_colZero {n m q : ℕ} (a : Fin m → Fin n → ZMod q)
    (s : Fin n → ZMod q) (e b : Fin m → ZMod q) :
    (∀ i : Fin m, IsLWESample (a i) s (e i) (b i)) ↔
      ∀ i : Fin m, b i = Cslib.Crypto.LWE.publicMatrix (Matrix.of a) s e i 0 := by
  simp only [IsLWESample, Cslib.Crypto.LWE.publicMatrix, Fin.cons_zero, Matrix.mulVec,
    Matrix.of_apply]

/-- Distribution of a single LWE sample `(a, ⟨a, s⟩ + e)` with uniform `a ∈ ZMod q^k` and
independent error `e ~ χ`. -/
noncomputable def lweSamplePMF {k q : ℕ} [NeZero q] (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) : PMF ((Fin k → ZMod q) × ZMod q) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).bind fun a =>
    χ.map fun e => (a, dotProduct a s + e)

/-- Distribution of `m` independent LWE samples `(aⱼ, bⱼ)` with secret `s` and noise `χ`. -/
noncomputable def lweSamplesPMF {k q : ℕ} [NeZero q] (m : ℕ) (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) : PMF (Fin m → (Fin k → ZMod q) × ZMod q) :=
  Cslib.Probability.PMF.pi (fun _ : Fin m => lweSamplePMF s χ)

/-- Evaluation of `lweSamplePMF` at a pair `(a, b)`. -/
theorem lweSamplePMF_apply {k q : ℕ} [NeZero q] (s : Fin k → ZMod q) (χ : PMF (ZMod q))
    (a : Fin k → ZMod q) (b : ZMod q) :
    lweSamplePMF s χ (a, b) =
      (Fintype.card (Fin k → ZMod q) : ℝ≥0∞)⁻¹ * χ (b - dotProduct a s) := by
  classical
  simp only [lweSamplePMF, PMF.bind_apply, PMF.map_apply,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [tsum_eq_single a]
  · congr 1
    rw [tsum_eq_single (b - dotProduct a s)]
    · simp
    · intro e he
      rw [ite_eq_right]
      intro hpair
      have hb : dotProduct a s + e = b := (congrArg Prod.snd hpair).symm
      exact absurd (eq_sub_of_add_eq' hb) he
  · intro a' ha'
    simp [ha'.symm]

/-! ### Section 2.2: Rounded Gaussian Distribution `Ψ̄_{σ, q}` -/

/-- Nonnegative variance `σ² : ℝ≥0` associated with standard deviation `σ : ℝ`. -/
def gaussianVar (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- Real coercion of `gaussianVar σ`. -/
@[simp]
theorem gaussianVar_coe (σ : ℝ) : (gaussianVar σ : ℝ) = σ ^ 2 := by
  rfl

/-- `gaussianVar σ` is nonzero whenever `σ ≠ 0`. -/
theorem gaussianVar_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : gaussianVar σ ≠ 0 := by
  intro h
  have hsq : σ ^ 2 = 0 := by simpa [gaussianVar_coe] using congrArg NNReal.toReal h
  exact hσ (sq_eq_zero_iff.mp hsq)

/-- The Gaussian probability mass of the rounding cell `[z - 1/2, z + 1/2]` around an integer
`z ∈ ℤ` for `𝓝(0, σ²)` (`arXiv:2102.02126`, Section 2.2). -/
noncomputable def roundedGaussianIntervalProb (σ : ℝ) (z : ℤ) : ℝ :=
  ∫ x in ((z : ℝ) - 1 / 2)..((z : ℝ) + 1 / 2),
    ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) x

/-- Nonnegativity of `roundedGaussianIntervalProb`. -/
theorem roundedGaussianIntervalProb_nonneg (σ : ℝ) (z : ℤ) :
    0 ≤ roundedGaussianIntervalProb σ z := by
  unfold roundedGaussianIntervalProb
  refine intervalIntegral.integral_nonneg (by linarith) ?_
  intro x _
  exact ProbabilityTheory.gaussianPDFReal_nonneg 0 (gaussianVar σ) x

/-- Equality between the interval integral defining `roundedGaussianIntervalProb` and the
Lebesgue integral over the half-open interval `[z - 1/2, z + 1/2)`. -/
theorem roundedGaussianIntervalProb_eq_setIntegral_Ico (σ : ℝ) (z : ℤ) :
    roundedGaussianIntervalProb σ z =
      ∫ x in Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2),
        ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) x := by
  unfold roundedGaussianIntervalProb
  rw [intervalIntegral.integral_of_le (by linarith : (z : ℝ) - 1 / 2 ≤ (z : ℝ) + 1 / 2)]
  exact (MeasureTheory.integral_Ico_eq_integral_Ioc).symm

/-- Strict positivity of `roundedGaussianIntervalProb` when `0 < σ`. -/
theorem roundedGaussianIntervalProb_pos {σ : ℝ} (hσ : 0 < σ) (z : ℤ) :
    0 < roundedGaussianIntervalProb σ z := by
  rw [roundedGaussianIntervalProb_eq_setIntegral_Ico]
  have hv : gaussianVar σ ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  have hpos : ∀ x ∈ Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2),
      0 < ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) x := fun x _ =>
    ProbabilityTheory.gaussianPDFReal_pos 0 (gaussianVar σ) x hv
  have hvol : 0 < volume (Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) := by
    rw [Real.volume_Ico]
    norm_num
  have hint : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ))
      (Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) volume :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (gaussianVar σ)).integrableOn
  exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 _ x) hint).mpr <| by
    have hsub : Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2) ⊆
        Function.support (ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ)) ∩
          Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2) := fun x hx => ⟨(hpos x hx).ne', hx⟩
    exact hvol.trans_le (measure_mono hsub)

/-- Symmetry of the Gaussian rounding cell mass under negation `z ↦ -z`. -/
theorem roundedGaussianIntervalProb_neg (σ : ℝ) (z : ℤ) :
    roundedGaussianIntervalProb σ (-z) = roundedGaussianIntervalProb σ z := by
  unfold roundedGaussianIntervalProb
  have hsymm : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) (-x) =
        ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) x := by
    intro x
    simp [ProbabilityTheory.gaussianPDFReal]
  have h := intervalIntegral.integral_comp_neg (a := (z : ℝ) - 1 / 2) (b := (z : ℝ) + 1 / 2)
    (f := ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ))
  simp_rw [hsymm] at h
  have ha : (↑(-z) : ℝ) - 1 / 2 = -((z : ℝ) + 1 / 2) := by push_cast; ring
  have hb : (↑(-z) : ℝ) + 1 / 2 = -((z : ℝ) - 1 / 2) := by push_cast; ring
  rw [ha, hb, ← h]

private theorem pairwise_disjoint_roundingCells :
    Pairwise (Function.onFun Disjoint fun z : ℤ =>
      Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) := by
  intro z₁ z₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 : (z₁ : ℝ) < (z₂ : ℝ) + 1 := by linarith [hx₁.1, hx₂.2]
  have h2 : (z₂ : ℝ) < (z₁ : ℝ) + 1 := by linarith [hx₂.1, hx₁.2]
  have h1' : z₁ < z₂ + 1 := by exact_mod_cast h1
  have h2' : z₂ < z₁ + 1 := by exact_mod_cast h2
  omega

private theorem iUnion_roundingCells :
    (⋃ z : ℤ, Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
  refine ⟨⌊x + 1 / 2⌋, ?_, ?_⟩
  · have h := Int.floor_le (x + 1 / 2)
    linarith
  · have h := Int.lt_floor_add_one (x + 1 / 2)
    linarith

/-- The Gaussian rounding cell masses over all integers `z ∈ ℤ` are summable and sum to `1`
when `0 < σ`. -/
theorem hasSum_roundedGaussianIntervalProb {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun z : ℤ => roundedGaussianIntervalProb σ z) 1 := by
  have hv : gaussianVar σ ≠ 0 := by
    intro h
    exact hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have h_enn : ∑' z : ℤ, ENNReal.ofReal (roundedGaussianIntervalProb σ z) = 1 := by
    have hterm : ∀ z : ℤ,
        ENNReal.ofReal (roundedGaussianIntervalProb σ z) =
          ∫⁻ x in Set.Ico ((z : ℝ) - 1 / 2) ((z : ℝ) + 1 / 2),
            ProbabilityTheory.gaussianPDF 0 (gaussianVar σ) x := by
      intro z
      rw [roundedGaussianIntervalProb_eq_setIntegral_Ico,
        ofReal_integral_eq_lintegral_ofReal
          (ProbabilityTheory.integrable_gaussianPDFReal 0 (gaussianVar σ)).integrableOn
          (ae_of_all _ fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 _ x)]
      rfl
    simp_rw [hterm]
    rw [← MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ico)
      pairwise_disjoint_roundingCells, iUnion_roundingCells, Measure.restrict_univ]
    exact ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 hv
  have hsum_toReal : Summable (fun z : ℤ =>
      (ENNReal.ofReal (roundedGaussianIntervalProb σ z)).toReal) :=
    ENNReal.summable_toReal (by rw [h_enn]; exact ENNReal.one_ne_top)
  have hsum : Summable (fun z : ℤ => roundedGaussianIntervalProb σ z) := by
    refine hsum_toReal.congr fun z => ?_
    exact ENNReal.toReal_ofReal (roundedGaussianIntervalProb_nonneg σ z)
  refine hsum.hasSum_iff.mpr ?_
  have htoReal : (∑' z : ℤ, ENNReal.ofReal (roundedGaussianIntervalProb σ z)).toReal =
      ∑' z : ℤ, roundedGaussianIntervalProb σ z := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => roundedGaussianIntervalProb_nonneg σ z) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun z => roundedGaussianIntervalProb_nonneg σ z)]
  rw [← htoReal, h_enn, ENNReal.toReal_one]

/-- Summability of `roundedGaussianIntervalProb σ` over `ℤ` for `0 < σ`. -/
theorem summable_roundedGaussianIntervalProb {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun z : ℤ => roundedGaussianIntervalProb σ z) :=
  (hasSum_roundedGaussianIntervalProb hσ).summable

/-- Probability mass `Pr_{Ψ̄_{σ, q}}(e)` of the rounded Gaussian distribution wrapped modulo `q`
(`arXiv:2102.02126`, Section 2.2):
`∑_{k = -∞}^{∞} ∫_{e - 1/2 + k q}^{e + 1/2 + k q} f(x | 0, σ²) dx`. -/
noncomputable def roundedGaussianProb (σ : ℝ) (q : ℕ) (e : ZMod q) : ℝ :=
  ∑' k : ℤ, roundedGaussianIntervalProb σ (e.valMinAbs + k * (q : ℤ))

/-- Bijection `ZMod q × ℤ ≃ ℤ` sending `(e, k)` to `e.valMinAbs + k * q`. -/
private def zmodProdIntEquiv (q : ℕ) [NeZero q] : ZMod q × ℤ ≃ ℤ where
  toFun p := p.1.valMinAbs + p.2 * (q : ℤ)
  invFun z := ((z : ZMod q), (z - ((z : ZMod q).valMinAbs)) / (q : ℤ))
  left_inv p := by
    rcases p with ⟨e, k⟩
    have hcast : ((e.valMinAbs + k * (q : ℤ) : ℤ) : ZMod q) = e := by
      simp [ZMod.coe_valMinAbs]
    ext
    · exact hcast
    · simp only [hcast, add_sub_cancel_left]
      have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
      exact Int.mul_ediv_cancel k hq
  right_inv z := by
    have hdvd : (q : ℤ) ∣ z - ((z : ZMod q).valMinAbs) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.coe_valMinAbs]
    have hmul := Int.ediv_mul_cancel hdvd
    linarith

/-- Summability of the wrapped series defining `roundedGaussianProb σ q e`. -/
theorem summable_roundedGaussianProb_terms {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q]
    (e : ZMod q) :
    Summable (fun k : ℤ => roundedGaussianIntervalProb σ (e.valMinAbs + k * (q : ℤ))) := by
  have hinj : Function.Injective (fun k : ℤ => e.valMinAbs + k * (q : ℤ)) := by
    intro k₁ k₂ h
    have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne q)
    exact mul_right_cancel₀ hq (add_left_cancel h)
  exact (summable_roundedGaussianIntervalProb hσ).comp_injective hinj

/-- `roundedGaussianProb` depends only on the residue class modulo `q`, so any integer lift `z`
of `e` (including `e.val` or `e.valMinAbs`) yields the exact same wrapped sum. -/
theorem roundedGaussianProb_eq_tsum_of_intCast (σ : ℝ) {q : ℕ} (e : ZMod q)
    (z : ℤ) (hz : (z : ZMod q) = e) :
    roundedGaussianProb σ q e =
      ∑' k : ℤ, roundedGaussianIntervalProb σ (z + k * (q : ℤ)) := by
  have hdvd : (q : ℤ) ∣ z - e.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hz, ZMod.coe_valMinAbs]
  obtain ⟨m, hm⟩ := hdvd
  have hz_eq : z = e.valMinAbs + m * (q : ℤ) := by linarith
  unfold roundedGaussianProb
  rw [← Equiv.tsum_eq (Equiv.addLeft m)]
  refine tsum_congr fun k => ?_
  congr 1
  change e.valMinAbs + (m + k) * (q : ℤ) = z + k * (q : ℤ)
  rw [hz_eq]
  ring

/-- Nonnegativity of `roundedGaussianProb`. -/
theorem roundedGaussianProb_nonneg (σ : ℝ) (q : ℕ) (e : ZMod q) :
    0 ≤ roundedGaussianProb σ q e :=
  tsum_nonneg fun _ => roundedGaussianIntervalProb_nonneg σ _

/-- Strict positivity of `roundedGaussianProb` when `0 < σ` and `q ≠ 0`. -/
theorem roundedGaussianProb_pos {σ : ℝ} (hσ : 0 < σ) {q : ℕ} [NeZero q] (e : ZMod q) :
    0 < roundedGaussianProb σ q e := by
  unfold roundedGaussianProb
  exact (summable_roundedGaussianProb_terms hσ e).tsum_pos
    (fun k => roundedGaussianIntervalProb_nonneg σ _) 0
    (by simpa using roundedGaussianIntervalProb_pos hσ e.valMinAbs)

/-- Symmetry of the rounded Gaussian distribution: `Pr_{Ψ̄_{σ, q}}(-e) = Pr_{Ψ̄_{σ, q}}(e)`. -/
theorem roundedGaussianProb_neg (σ : ℝ) {q : ℕ} (e : ZMod q) :
    roundedGaussianProb σ q (-e) = roundedGaussianProb σ q e := by
  have hlift : ((-e.valMinAbs : ℤ) : ZMod q) = -e := by
    simp [ZMod.coe_valMinAbs]
  rw [roundedGaussianProb_eq_tsum_of_intCast σ (-e) (-e.valMinAbs) hlift]
  unfold roundedGaussianProb
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply]
  have heq : -e.valMinAbs + -k * (q : ℤ) = -(e.valMinAbs + k * (q : ℤ)) := by ring
  rw [heq, roundedGaussianIntervalProb_neg]

/-- The rounded Gaussian probabilities sum to `1` over `ZMod q`. -/
theorem sum_roundedGaussianProb_eq_one {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [NeZero q] :
    ∑ e : ZMod q, roundedGaussianProb σ q e = 1 := by
  have h1 : HasSum (fun p : ZMod q × ℤ =>
      roundedGaussianIntervalProb σ (zmodProdIntEquiv q p)) 1 :=
    (Equiv.hasSum_iff (zmodProdIntEquiv q)).mpr (hasSum_roundedGaussianIntervalProb hσ)
  have h2 : ∑' p : ZMod q × ℤ,
      roundedGaussianIntervalProb σ (p.1.valMinAbs + p.2 * (q : ℤ)) = 1 :=
    h1.tsum_eq
  rw [← h2]
  have hsum : Summable (fun p : ZMod q × ℤ =>
      roundedGaussianIntervalProb σ (p.1.valMinAbs + p.2 * (q : ℤ))) := h1.summable
  rw [hsum.tsum_prod, tsum_fintype]
  rfl

/-- The rounded Gaussian probability mass function `Ψ̄_{σ, q}` on `ZMod q`
(`arXiv:2102.02126`, Section 2.2). -/
noncomputable def roundedGaussianPMF (σ : ℝ) (hσ : 0 < σ) (q : ℕ) [NeZero q] : PMF (ZMod q) :=
  ⟨fun e => ENNReal.ofReal (roundedGaussianProb σ q e), by
    have hsum : ∑ e : ZMod q, ENNReal.ofReal (roundedGaussianProb σ q e) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => roundedGaussianProb_nonneg σ q e),
        sum_roundedGaussianProb_eq_one hσ q, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Pointwise evaluation of `roundedGaussianPMF`. -/
@[simp]
theorem roundedGaussianPMF_apply {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [NeZero q] (e : ZMod q) :
    roundedGaussianPMF σ hσ q e = ENNReal.ofReal (roundedGaussianProb σ q e) := by
  rfl

/-- Real-valued probability mass of `roundedGaussianPMF`. -/
theorem roundedGaussianPMF_toReal {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [NeZero q] (e : ZMod q) :
    (roundedGaussianPMF σ hσ q e).toReal = roundedGaussianProb σ q e :=
  ENNReal.toReal_ofReal (roundedGaussianProb_nonneg σ q e)

/-- Symmetry of `roundedGaussianPMF` under negation. -/
theorem roundedGaussianPMF_neg {σ : ℝ} (hσ : 0 < σ) (q : ℕ) [NeZero q] (e : ZMod q) :
    roundedGaussianPMF σ hσ q (-e) = roundedGaussianPMF σ hσ q e := by
  simp [roundedGaussianProb_neg]

/-! ### Section 3.1: BKW Discrete Noise Convolutions -/

/-- Sum of two independent `ZMod q`-valued random variables. -/
noncomputable def addPMF {q : ℕ} (p₁ p₂ : PMF (ZMod q)) : PMF (ZMod q) :=
  p₁.bind fun x => p₂.map fun y => x + y

/-- Difference of two independent `ZMod q`-valued random variables. -/
noncomputable def subPMF {q : ℕ} (p₁ p₂ : PMF (ZMod q)) : PMF (ZMod q) :=
  p₁.bind fun x => p₂.map fun y => x - y

/-- Exact noise distribution after `t` plain BKW reduction steps on independent samples:
the `2^t`-fold self-convolution of `D` in `ZMod q`. -/
noncomputable def iteratedAddPMF {q : ℕ} : ℕ → PMF (ZMod q) → PMF (ZMod q)
  | 0, D => D
  | t + 1, D => addPMF (iteratedAddPMF t D) (iteratedAddPMF t D)

@[simp]
theorem iteratedAddPMF_zero {q : ℕ} (D : PMF (ZMod q)) :
    iteratedAddPMF 0 D = D := by
  rfl

@[simp]
theorem iteratedAddPMF_succ {q : ℕ} (t : ℕ) (D : PMF (ZMod q)) :
    iteratedAddPMF (t + 1) D = addPMF (iteratedAddPMF t D) (iteratedAddPMF t D) := by
  rfl

/-- Equivalence unpacking `IsLWESample`. -/
theorem isLWESample_iff {n q : ℕ} (a s : Fin n → ZMod q) (e b : ZMod q) :
    IsLWESample a s e b ↔ b = dotProduct a s + e :=
  Iff.rfl

/-- Evaluation of `lweSamplesPMF` as a product PMF. -/
theorem lweSamplesPMF_eq_pi {k q : ℕ} [NeZero q] (m : ℕ) (s : Fin k → ZMod q)
    (χ : PMF (ZMod q)) :
    lweSamplesPMF m s χ = Cslib.Probability.PMF.pi (fun _ : Fin m => lweSamplePMF s χ) := by
  rfl

/-- Interval-integral formula for `roundedGaussianIntervalProb`. -/
theorem roundedGaussianIntervalProb_eq_integral (σ : ℝ) (z : ℤ) :
    roundedGaussianIntervalProb σ z =
      ∫ x in ((z : ℝ) - 1 / 2)..((z : ℝ) + 1 / 2),
        ProbabilityTheory.gaussianPDFReal 0 (gaussianVar σ) x := by
  rfl

/-- Product-bind characterization of `addPMF`. -/
theorem addPMF_eq_bind {q : ℕ} (p₁ p₂ : PMF (ZMod q)) :
    addPMF p₁ p₂ = p₁.bind fun x => p₂.map fun y => x + y := by
  rfl

/-- Product-bind characterization of `subPMF`. -/
theorem subPMF_eq_bind {q : ℕ} (p₁ p₂ : PMF (ZMod q)) :
    subPMF p₁ p₂ = p₁.bind fun x => p₂.map fun y => x - y := by
  rfl

/-- When `p₂` is symmetric (`p₂ (-y) = p₂ y`), `subPMF p₁ p₂ = addPMF p₁ p₂`. -/
theorem subPMF_eq_addPMF_of_symm {q : ℕ} (p₁ p₂ : PMF (ZMod q))
    (hsymm : ∀ y : ZMod q, p₂ (-y) = p₂ y) :
    subPMF p₁ p₂ = addPMF p₁ p₂ := by
  ext z
  simp only [subPMF, addPMF, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  congr 1
  rw [← Equiv.tsum_eq (Equiv.neg (ZMod q))]
  refine tsum_congr fun y => ?_
  simp only [Equiv.neg_apply, sub_neg_eq_add, hsymm]
  split_ifs <;> rfl

/-- Convolution of two symmetric distributions on `ZMod q` is symmetric. -/
theorem addPMF_neg {q : ℕ} (p₁ p₂ : PMF (ZMod q))
    (h₁ : ∀ x, p₁ (-x) = p₁ x) (h₂ : ∀ y, p₂ (-y) = p₂ y) (z : ZMod q) :
    addPMF p₁ p₂ (-z) = addPMF p₁ p₂ z := by
  simp only [addPMF, PMF.bind_apply, PMF.map_apply]
  rw [← Equiv.tsum_eq (Equiv.neg (ZMod q))]
  refine tsum_congr fun x => ?_
  simp only [Equiv.neg_apply, h₁]
  congr 1
  rw [← Equiv.tsum_eq (Equiv.neg (ZMod q))]
  refine tsum_congr fun y => ?_
  have heq : (-z = -x + -y) ↔ (z = x + y) := by
    constructor <;> intro h <;> linear_combination -h
  simp [Equiv.neg_apply, h₂, heq]

/-- Iterated BKW self-convolution preserves symmetry of the error distribution. -/
theorem iteratedAddPMF_neg {q : ℕ} (t : ℕ) (D : PMF (ZMod q))
    (hD : ∀ x, D (-x) = D x) (z : ZMod q) :
    iteratedAddPMF t D (-z) = iteratedAddPMF t D z := by
  induction t generalizing z with
  | zero => exact hD z
  | succ t ih => exact addPMF_neg _ _ ih ih z

/-! ### Section 4: Optimal LLR Distinguisher, FFT Distinguisher & Pruned FFT -/

/-- Number of samples `N(e)` whose candidate error `bⱼ - ⟨aⱼ, ŝ⟩` equals `e` for guess `ŝ`
(`arXiv:2102.02126`, Section 4.1, `eq:LLR`). -/
def errorCount {m k q : ℕ} (samples : Fin m → (Fin k → ZMod q) × ZMod q)
    (sHat : Fin k → ZMod q) (e : ZMod q) : ℕ :=
  (Finset.univ.filter fun j : Fin m => (samples j).2 - dotProduct (samples j).1 sHat = e).card

/-- Log-likelihood ratio score of the optimal distinguisher (`arXiv:2102.02126`, Section 4.1,
`eq:LLR`):
`∑_{e ∈ ZMod q} N(e) log (Pr_D(e) / Pr_{U(0, q - 1)}(e))`. -/
noncomputable def llrDistinguisherScore {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) : ℝ :=
  ∑ e : ZMod q,
    (errorCount samples sHat e : ℝ) *
      Real.log ((D e).toReal / (Cslib.Probability.PMF.uniformOfFintype (ZMod q) e).toReal)

/-- Sample accumulation function `f(x) = ∑_{j=1}^m 1_{aⱼ = x} θ_q^{bⱼ}` for the FFT distinguisher
(`arXiv:2102.02126`, Section 4.2, `eq:f`), using `θ_q^r = ZMod.stdAddChar r = exp(2πi r / q)`. -/
noncomputable def fftSampleTable {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (x : Fin k → ZMod q) : ℂ :=
  ∑ j : Fin m, if (samples j).1 = x then ZMod.stdAddChar (samples j).2 else 0

/-- Multidimensional discrete Fourier transform `f̂(α) = ∑_{x ∈ ZMod q^k} f(x) θ_q^{-⟨x, α⟩}`
used by the FFT distinguisher (`arXiv:2102.02126`, Section 4.2, `eq:FFT`). -/
noncomputable def fftDistinguisher {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (α : Fin k → ZMod q) : ℂ :=
  ∑ x : Fin k → ZMod q, fftSampleTable samples x * ZMod.stdAddChar (-(dotProduct x α))

/-- Hypothesis subset of secret candidates `α ∈ ZMod q^k` whose centered coordinates satisfy
`|αᵢ| ≤ d` (`arXiv:2102.02126`, Sections 4.1 and 4.3). -/
def prunedHypotheses (q k d : ℕ) [NeZero q] : Finset (Fin k → ZMod q) :=
  Finset.univ.filter fun α => ∀ i : Fin k, |(α i).valMinAbs| ≤ (d : ℤ)

/-- Membership criterion for `prunedHypotheses`. -/
theorem mem_prunedHypotheses {q k d : ℕ} [NeZero q] {α : Fin k → ZMod q} :
    α ∈ prunedHypotheses q k d ↔ ∀ i : Fin k, |(α i).valMinAbs| ≤ (d : ℤ) := by
  simp [prunedHypotheses]

/-- Cosine Fourier bias `𝔼_{e ~ χ}[Re(θ_q^e)] = 𝔼_{e ~ χ}[cos(2π e / q)]` of an error
distribution `χ` on `ZMod q`. -/
noncomputable def fftCosineBias {q : ℕ} [NeZero q] (χ : PMF (ZMod q)) : ℝ :=
  ∑ e : ZMod q, (χ e).toReal * (ZMod.stdAddChar e).re

/-- Single-step theoretical bias lower bound `(q / π) sin(π / q) exp(-2 π² σ² / q²)` appearing in
`eq:SamplesTheory` and `eq:SamplesLimHypTheory` (`arXiv:2102.02126`, Sections 4.2–4.3). -/
noncomputable def fftBiasLowerBound (σ : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) / Real.pi * Real.sin (Real.pi / (q : ℝ)) *
    Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2)

/-- Strict positivity of `fftBiasLowerBound σ q` for `2 ≤ q`. -/
theorem fftBiasLowerBound_pos (σ : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    0 < fftBiasLowerBound σ q := by
  unfold fftBiasLowerBound
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hsin : 0 < Real.sin (Real.pi / (q : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hpi : 0 < Real.pi := Real.pi_pos
      exact (div_lt_iff₀ hqR).mpr (by nlinarith)
  positivity

/-- Theoretical upper bound on the sample complexity of the full FFT distinguisher
(`arXiv:2102.02126`, Section 4.2, `eq:SamplesTheory`, after Duc–Tramèr–Vaudenay EC'15 Thm. 16):
`8 ln(q^k / ε) ((q / π) sin(π / q) exp(-2 π² σ² / q²))^{-2^{t + 1}}`. -/
noncomputable def fftSampleComplexityBound (q k t : ℕ) (σ ε : ℝ) : ℝ :=
  8 * Real.log ((q : ℝ) ^ k / ε) * (fftBiasLowerBound σ q) ^ (-((2 ^ (t + 1) : ℕ) : ℤ))

/-- Theoretical upper bound on the sample complexity of the pruned FFT distinguisher with
coordinate bound `d` (`arXiv:2102.02126`, Section 4.3, `eq:SamplesLimHypTheory`):
`8 ln((2d + 1)^k / ε) ((q / π) sin(π / q) exp(-2 π² σ² / q²))^{-2^{t + 1}}`. -/
noncomputable def prunedFFTSampleComplexityBound (q k d t : ℕ) (σ ε : ℝ) : ℝ :=
  8 * Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) *
    (fftBiasLowerBound σ q) ^ (-((2 ^ (t + 1) : ℕ) : ℤ))

/-- Rewriting the negative integer power in `fftSampleComplexityBound` as a division. -/
theorem fftSampleComplexityBound_eq_div (q k t : ℕ) (σ ε : ℝ) :
    fftSampleComplexityBound q k t σ ε =
      8 * Real.log ((q : ℝ) ^ k / ε) / ((fftBiasLowerBound σ q) ^ (2 ^ t)) ^ 2 := by
  unfold fftSampleComplexityBound
  rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm (2 ^ t) 2, ← pow_succ', ← div_eq_mul_inv]

/-- Rewriting the negative integer power in `prunedFFTSampleComplexityBound` as a division. -/
theorem prunedFFTSampleComplexityBound_eq_div (q k d t : ℕ) (σ ε : ℝ) :
    prunedFFTSampleComplexityBound q k d t σ ε =
      8 * Real.log (((2 * d + 1 : ℕ) : ℝ) ^ k / ε) / ((fftBiasLowerBound σ q) ^ (2 ^ t)) ^ 2 := by
  unfold prunedFFTSampleComplexityBound
  rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm (2 ^ t) 2, ← pow_succ', ← div_eq_mul_inv]

/-- Expansion of `errorCount` as a filtered cardinality. -/
theorem errorCount_eq_card {m k q : ℕ} (samples : Fin m → (Fin k → ZMod q) × ZMod q)
    (sHat : Fin k → ZMod q) (e : ZMod q) :
    errorCount samples sHat e =
      (Finset.univ.filter fun j : Fin m =>
        (samples j).2 - dotProduct (samples j).1 sHat = e).card := by
  rfl

/-- Expansion of `llrDistinguisherScore` as the sum over `ZMod q`. -/
theorem llrDistinguisherScore_eq_sum {m k q : ℕ} [NeZero q] (D : PMF (ZMod q))
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (sHat : Fin k → ZMod q) :
    llrDistinguisherScore D samples sHat =
      ∑ e : ZMod q, (errorCount samples sHat e : ℝ) *
        Real.log ((D e).toReal / (Cslib.Probability.PMF.uniformOfFintype (ZMod q) e).toReal) := by
  rfl

/-- Expansion of `fftSampleTable` at `x`. -/
theorem fftSampleTable_eq_sum {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (x : Fin k → ZMod q) :
    fftSampleTable samples x =
      ∑ j : Fin m, if (samples j).1 = x then ZMod.stdAddChar (samples j).2 else 0 := by
  rfl

/-- Expansion of `fftDistinguisher` at `α`. -/
theorem fftDistinguisher_eq_sum {m k q : ℕ} [NeZero q]
    (samples : Fin m → (Fin k → ZMod q) × ZMod q) (α : Fin k → ZMod q) :
    fftDistinguisher samples α =
      ∑ x : Fin k → ZMod q, fftSampleTable samples x * ZMod.stdAddChar (-(dotProduct x α)) := by
  rfl

/-- Expansion of `fftCosineBias`. -/
theorem fftCosineBias_eq_sum {q : ℕ} [NeZero q] (χ : PMF (ZMod q)) :
    fftCosineBias χ = ∑ e : ZMod q, (χ e).toReal * (ZMod.stdAddChar e).re := by
  rfl

/-- Formula for `fftBiasLowerBound`. -/
theorem fftBiasLowerBound_eq (σ : ℝ) (q : ℕ) :
    fftBiasLowerBound σ q =
      (q : ℝ) / Real.pi * Real.sin (Real.pi / (q : ℝ)) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 / (q : ℝ) ^ 2) := by
  rfl

end Papers.arxiv_2102_02126
