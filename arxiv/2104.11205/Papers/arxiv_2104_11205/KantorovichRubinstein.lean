module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, Nik Weaver, "Lipschitz Bernoulli
   utility functions", arXiv:2104.11205, https://arxiv.org/abs/2104.11205, DOI:
   https://doi.org/10.1287/moor.2022.1270. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11205.WassersteinDuality
public import PaperLib.MeasureTheory.OptimalTransport.LipschitzFree
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import TauCeti.Analysis.Normed.Module.WeakDual.Metric

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Section 2.2: The Kantorovich–Rubinstein Space and Duality

Formalizes Section 2.2 of Ok & Weaver, *Lipschitz Bernoulli utility functions*
(`arXiv:2104.11205`, lines 326–461):

1. Carrier `KRSpace X` of finite signed Borel measures $\mu$ with $\mu(X) = 0$ and finite first
   moment of $|\mu|$, `krIntegral`, `krNorm`, and `NormedAddCommGroup` / `NormedSpace ℝ`.
2. Proposition 2.2 (`main.tex:359-428`): `pDiffKR`, `krNorm_pDiffKR_eq_w1Dist`,
   `krNorm_smul_pDiffKR`, `mem_krSpace_iff_exists_nonneg_smul_pDiffKR`,
   `mem_krSpace_iff_eq_zero_or_exists_nonneg_smul_pDiffKR`, `zeroMassToKR`,
   `dense_finSupp_krSpace`.
3. Separability of `OptimalTransport.ArensEellsSpace X` (`separableSpace_arensEellsSpace` as a
   `theorem`) and canonical dense isometric embedding `krToArensEells`.
4. Theorem 2.3 (`main.tex:447-453`): isometric linear duality
   `krDualEquiv e : StrongDual ℝ (KRSpace X) ≃ₗᵢ[ℝ] OptimalTransport.LipZero X e`.
5. Bounded weak* vs pointwise convergence on `OptimalTransport.LipZero X e`, uniform convergence
   for compact `X`, weak* compactness of closed balls, and metrizability/separability of
   norm-bounded weak*-closed subsets (`main.tex:455-460`).
-/

public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open OptimalTransport (LipZero ArensEellsSpace ZeroMassSignedMeasure FiniteProbMeasure
  arensEellsDualEquiv arensEellsDualEquiv_apply arensEellsDualEquiv_symm_apply_coe
  arensEellsDualEquiv_symm_apply_molecule)
open TauCeti (WassersteinSpace HasFiniteMoment)
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2104_11205

/-! ### 1. Carrier `KRSpace X` and real vector space structure -/

section Carrier

/-- The Kantorovich–Rubinstein space $\mathrm{KR}(X)$ of finite signed Borel measures $\mu$
with $\mu(X) = 0$ and finite first moment $\int_X d(\cdot, e)\,d|\mu| < \infty$ for every
$e \in X$. -/
@[ext]
structure KRSpace (X : Type*) [MetricSpace X] [MeasurableSpace X] where
  /-- The underlying finite signed measure on `X`. -/
  toSignedMeasure : SignedMeasure X
  /-- Total signed mass vanishes: `μ(X) = 0`. -/
  univ_eq_zero : toSignedMeasure Set.univ = 0
  /-- Finite first moment with respect to every basepoint `e : X`. -/
  integrable_dist : ∀ e : X, Integrable (fun x ↦ dist x e) toSignedMeasure.totalVariation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
theorem KRSpace.toSignedMeasure_injective :
    Function.Injective (KRSpace.toSignedMeasure (X := X)) := fun μ ν h ↦ by
  cases μ; cases ν; congr
omit [MetricSpace X] in
private theorem signedMeasure_eq_zero_of_isEmpty [IsEmpty X] (σ : SignedMeasure X) : σ = 0 := by
  ext s _; rw [Subsingleton.elim s ∅, VectorMeasure.empty, VectorMeasure.empty]
omit [MetricSpace X] in
private theorem totalVariation_add_le (σ₁ σ₂ : SignedMeasure X) :
    (σ₁ + σ₂).totalVariation ≤ σ₁.totalVariation + σ₂.totalVariation := by
  simp only [SignedMeasure.totalVariation_eq_variation]; exact VectorMeasure.variation_add_le
omit [MetricSpace X] in
private theorem totalVariation_smul (c : ℝ) (σ : SignedMeasure X) :
    (c • σ).totalVariation = ‖c‖₊ • σ.totalVariation := by
  simp only [SignedMeasure.totalVariation_eq_variation]; exact VectorMeasure.variation_smul

instance KRSpace.instZero : Zero (KRSpace X) where
  zero := ⟨0, rfl, fun _ ↦ by
    rw [SignedMeasure.totalVariation_zero]; exact integrable_zero_measure⟩

instance KRSpace.instAdd : Add (KRSpace X) where
  add μ ν := ⟨μ.toSignedMeasure + ν.toSignedMeasure, by simp [μ.univ_eq_zero, ν.univ_eq_zero],
    fun e ↦ ((μ.integrable_dist e).add_measure (ν.integrable_dist e)).mono_measure (by
      simp only [SignedMeasure.totalVariation_eq_variation]
      exact VectorMeasure.variation_add_le)⟩

instance KRSpace.instNeg : Neg (KRSpace X) where
  neg μ := ⟨-μ.toSignedMeasure, by simp [μ.univ_eq_zero],
    fun e ↦ by rw [SignedMeasure.totalVariation_neg]; exact μ.integrable_dist e⟩

instance KRSpace.instSub : Sub (KRSpace X) where
  sub μ ν := ⟨μ.toSignedMeasure - ν.toSignedMeasure, by simp [μ.univ_eq_zero, ν.univ_eq_zero],
    fun e ↦ ((μ.integrable_dist e).add_measure (ν.integrable_dist e)).mono_measure (by
      simp only [SignedMeasure.totalVariation_eq_variation]
      exact VectorMeasure.variation_sub_le)⟩

instance KRSpace.instSMul : SMul ℝ (KRSpace X) where
  smul c μ := ⟨c • μ.toSignedMeasure, by simp [μ.univ_eq_zero], fun e ↦ by
    rw [totalVariation_smul, ← Measure.coe_nnreal_smul]
    exact (μ.integrable_dist e).smul_measure ENNReal.coe_ne_top⟩
@[simp] theorem toSignedMeasure_zero : (0 : KRSpace X).toSignedMeasure = 0 := by rfl
@[simp] theorem toSignedMeasure_add (μ ν : KRSpace X) :
    (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := by rfl
@[simp] theorem toSignedMeasure_neg (μ : KRSpace X) :
    (-μ).toSignedMeasure = -μ.toSignedMeasure := by rfl
@[simp] theorem toSignedMeasure_sub (μ ν : KRSpace X) :
    (μ - ν).toSignedMeasure = μ.toSignedMeasure - ν.toSignedMeasure := by rfl
@[simp] theorem toSignedMeasure_smul (c : ℝ) (μ : KRSpace X) :
    (c • μ).toSignedMeasure = c • μ.toSignedMeasure := by rfl

instance KRSpace.instAddCommGroup : AddCommGroup (KRSpace X) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := by ext s _; simp [add_assoc]
  zero_add a := by ext s _; simp
  add_zero a := by ext s _; simp
  neg_add_cancel a := by ext s _; simp
  add_comm a b := by ext s _; simp [add_comm]
  sub_eq_add_neg a b := by ext s _; simp [sub_eq_add_neg]

instance KRSpace.instModule : Module ℝ (KRSpace X) where
  one_smul a := by ext s _; simp
  mul_smul c d a := by ext s _; simp [mul_smul]
  smul_zero c := by ext s _; simp
  smul_add c a b := by ext s _; simp [smul_add]
  add_smul c d a := by ext s _; simp [add_smul]
  zero_smul a := by ext s _; simp
theorem KRSpace.eq_zero_of_isEmpty [IsEmpty X] (μ : KRSpace X) : μ = 0 :=
  KRSpace.toSignedMeasure_injective (signedMeasure_eq_zero_of_isEmpty μ.toSignedMeasure)
theorem KRSpace.hasFiniteMoment_totalVariation [Nonempty X] (μ : KRSpace X) :
    HasFiniteMoment 1 μ.toSignedMeasure.totalVariation := by
  obtain ⟨e⟩ := ‹Nonempty X›
  refine TauCeti.hasFiniteMoment_def.2 ⟨e, ?_⟩
  rw [← memLp_dist_iff_memLp_edist]; exact memLp_one_iff_integrable.2 (μ.integrable_dist e)
theorem KRSpace.hasFiniteMoment_totalVariation_of_ne_zero {μ : KRSpace X} (hμ : μ ≠ 0) :
    HasFiniteMoment 1 μ.toSignedMeasure.totalVariation := by
  have : Nonempty X := by
    by_contra h; exact hμ (@KRSpace.eq_zero_of_isEmpty _ _ _ (not_nonempty_iff.1 h) μ)
  exact μ.hasFiniteMoment_totalVariation
theorem KRSpace.integrable_of_lipschitzWith [OpensMeasurableSpace X] (μ : KRSpace X)
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    Integrable f μ.toSignedMeasure.totalVariation := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [μ.eq_zero_of_isEmpty, toSignedMeasure_zero, SignedMeasure.totalVariation_zero]
    exact integrable_zero_measure
  · exact μ.hasFiniteMoment_totalVariation.integrable_of_lipschitzWith hf
theorem KRSpace.integrable_of_lipZero [OpensMeasurableSpace X] (μ : KRSpace X)
    {e : X} (f : LipZero X e) : Integrable f μ.toSignedMeasure.totalVariation :=
  μ.integrable_of_lipschitzWith f.lipschitzWith_lipschitzConst
theorem mem_range_krSpace_toSignedMeasure_iff [OpensMeasurableSpace X] [Nonempty X]
    (σ : SignedMeasure X) :
    σ ∈ Set.range (KRSpace.toSignedMeasure (X := X)) ↔
      σ Set.univ = 0 ∧ HasFiniteMoment 1 σ.totalVariation :=
  ⟨fun ⟨μ, h⟩ ↦ h ▸ ⟨μ.univ_eq_zero, μ.hasFiniteMoment_totalVariation⟩,
    fun ⟨hu, hm⟩ ↦ ⟨⟨σ, hu, fun e ↦ hm.integrable_of_lipschitzWith (.dist_left e)⟩, rfl⟩⟩
theorem mem_range_krSpace_toSignedMeasure_iff_prod [SecondCountableTopology X] [BorelSpace X]
    (σ : SignedMeasure X) :
    σ ∈ Set.range (KRSpace.toSignedMeasure (X := X)) ↔
      σ Set.univ = 0 ∧
        Integrable (fun z : X × X ↦ dist z.1 z.2) (σ.totalVariation.prod σ.totalVariation) := by
  constructor
  · rintro ⟨μ, rfl⟩; refine ⟨μ.univ_eq_zero, ?_⟩
    rcases isEmpty_or_nonempty X with _ | ⟨⟨e⟩⟩
    · rw [signedMeasure_eq_zero_of_isEmpty μ.toSignedMeasure, SignedMeasure.totalVariation_zero,
        Measure.prod_zero]; exact integrable_zero_measure
    · exact (prop2_1_prod_iff_dist e).2 (μ.integrable_dist e)
  · rintro ⟨huniv, hprod⟩; exact ⟨⟨σ, huniv, fun e ↦ (prop2_1_prod_iff_dist e).1 hprod⟩, rfl⟩

end Carrier

/-! ### 2. `krIntegral`, `krNorm`, `pDiffKR`, and `NormedSpace ℝ (KRSpace X)` -/

section IntegralAndNorm
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Integration of `f : X → ℝ` against `μ : KRSpace X` via its Jordan decomposition
`∫ f dμ⁺ - ∫ f dμ⁻`. -/
def krIntegral (μ : KRSpace X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
    ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart
theorem krIntegral_def (μ : KRSpace X) (f : X → ℝ) :
    krIntegral μ f = ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
      ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart := by rw [krIntegral]
omit [MetricSpace X] in
private theorem integrable_posPart_of_totalVariation {σ : SignedMeasure X} {f : X → ℝ}
    (hf : Integrable f σ.totalVariation) : Integrable f σ.toJordanDecomposition.posPart :=
  hf.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl)
omit [MetricSpace X] in
private theorem integrable_negPart_of_totalVariation {σ : SignedMeasure X} {f : X → ℝ}
    (hf : Integrable f σ.totalVariation) : Integrable f σ.toJordanDecomposition.negPart :=
  hf.mono_measure (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl)
private theorem krIntegral_eq_vectorIntegral (μ : KRSpace X) {f : X → ℝ}
    (hf : Integrable f μ.toSignedMeasure.totalVariation) :
    krIntegral μ f = ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hvi : μ.toSignedMeasure.Integrable f := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  rw [krIntegral_def, VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _ hvi]
@[simp] theorem krIntegral_zero_left (f : X → ℝ) : krIntegral (0 : KRSpace X) f = 0 := by
  rw [krIntegral_def, toSignedMeasure_zero, SignedMeasure.toJordanDecomposition_zero]
  simp
@[simp] theorem krIntegral_zero_right (μ : KRSpace X) : krIntegral μ (fun _ ↦ 0) = 0 := by
  simp [krIntegral_def]
theorem krIntegral_const (μ : KRSpace X) (c : ℝ) : krIntegral μ (fun _ ↦ c) = 0 := by
  rw [krIntegral_def, integral_const, integral_const, smul_eq_mul, smul_eq_mul, ← sub_mul,
    ← μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ,
    μ.univ_eq_zero, zero_mul]
theorem krIntegral_sub_const (μ : KRSpace X) {f : X → ℝ}
    (hf : Integrable f μ.toSignedMeasure.totalVariation) (c : ℝ) :
    krIntegral μ (fun x ↦ f x - c) = krIntegral μ f := by
  rw [krIntegral_def, integral_sub (integrable_posPart_of_totalVariation hf) (integrable_const c),
    integral_sub (integrable_negPart_of_totalVariation hf) (integrable_const c), krIntegral_def]
  have hc := krIntegral_const μ c; rw [krIntegral_def] at hc; linarith
theorem krIntegral_add (μ ν : KRSpace X) {f : X → ℝ}
    (hfμ : Integrable f μ.toSignedMeasure.totalVariation)
    (hfν : Integrable f ν.toSignedMeasure.totalVariation) :
    krIntegral (μ + ν) f = krIntegral μ f + krIntegral ν f := by
  have hfμν : Integrable f (μ + ν).toSignedMeasure.totalVariation :=
    (hfμ.add_measure hfν).mono_measure (by
      rw [toSignedMeasure_add]; exact totalVariation_add_le _ _)
  have hμ : μ.toSignedMeasure.Integrable f := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  have hν : ν.toSignedMeasure.Integrable f := by
    rwa [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  rw [krIntegral_eq_vectorIntegral (μ + ν) hfμν, krIntegral_eq_vectorIntegral μ hfμ,
    krIntegral_eq_vectorIntegral ν hfν, toSignedMeasure_add,
    VectorMeasure.integral_add_vectorMeasure hμ hν]
theorem krIntegral_neg (μ : KRSpace X) (f : X → ℝ) : krIntegral (-μ) f = -krIntegral μ f := by
  simp only [krIntegral_def, toSignedMeasure_neg, SignedMeasure.toJordanDecomposition_neg]
  change ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.negPart -
    ∫ x, f x ∂μ.toSignedMeasure.toJordanDecomposition.posPart = _; ring
theorem krIntegral_sub (μ ν : KRSpace X) {f : X → ℝ}
    (hfμ : Integrable f μ.toSignedMeasure.totalVariation)
    (hfν : Integrable f ν.toSignedMeasure.totalVariation) :
    krIntegral (μ - ν) f = krIntegral μ f - krIntegral ν f := by
  rw [sub_eq_add_neg, krIntegral_add μ (-ν) hfμ
    (by simpa [SignedMeasure.totalVariation_neg] using hfν), krIntegral_neg, sub_eq_add_neg]
theorem krIntegral_smul (c : ℝ) (μ : KRSpace X) {f : X → ℝ}
    (hf : Integrable f μ.toSignedMeasure.totalVariation) :
    krIntegral (c • μ) f = c * krIntegral μ f := by
  have hfc : Integrable f (c • μ).toSignedMeasure.totalVariation := by
    rw [toSignedMeasure_smul, totalVariation_smul, ← Measure.coe_nnreal_smul]
    exact hf.smul_measure ENNReal.coe_ne_top
  rw [krIntegral_eq_vectorIntegral (c • μ) hfc, krIntegral_eq_vectorIntegral μ hf,
    toSignedMeasure_smul, VectorMeasure.integral_smul_vectorMeasure_mul]
theorem krIntegral_add_fun (μ : KRSpace X) {f g : X → ℝ}
    (hf : Integrable f μ.toSignedMeasure.totalVariation)
    (hg : Integrable g μ.toSignedMeasure.totalVariation) :
    krIntegral μ (fun x ↦ f x + g x) = krIntegral μ f + krIntegral μ g := by
  rw [krIntegral_def, integral_add (integrable_posPart_of_totalVariation hf)
      (integrable_posPart_of_totalVariation hg),
    integral_add (integrable_negPart_of_totalVariation hf)
      (integrable_negPart_of_totalVariation hg), krIntegral_def, krIntegral_def]; ring
theorem krIntegral_sub_fun (μ : KRSpace X) {f g : X → ℝ}
    (hf : Integrable f μ.toSignedMeasure.totalVariation)
    (hg : Integrable g μ.toSignedMeasure.totalVariation) :
    krIntegral μ (fun x ↦ f x - g x) = krIntegral μ f - krIntegral μ g := by
  rw [krIntegral_def, integral_sub (integrable_posPart_of_totalVariation hf)
      (integrable_posPart_of_totalVariation hg),
    integral_sub (integrable_negPart_of_totalVariation hf)
      (integrable_negPart_of_totalVariation hg), krIntegral_def, krIntegral_def]; ring
theorem krIntegral_smul_fun (μ : KRSpace X) (c : ℝ) (f : X → ℝ) :
    krIntegral μ (fun x ↦ c * f x) = c * krIntegral μ f := by
  rw [krIntegral_def, integral_const_mul, integral_const_mul, krIntegral_def]; ring

section LipschitzIntegral
variable [OpensMeasurableSpace X]
theorem krIntegral_add_of_lipschitzWith (μ ν : KRSpace X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : krIntegral (μ + ν) f = krIntegral μ f + krIntegral ν f :=
  krIntegral_add μ ν (μ.integrable_of_lipschitzWith hf) (ν.integrable_of_lipschitzWith hf)
theorem krIntegral_sub_of_lipschitzWith (μ ν : KRSpace X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : krIntegral (μ - ν) f = krIntegral μ f - krIntegral ν f :=
  krIntegral_sub μ ν (μ.integrable_of_lipschitzWith hf) (ν.integrable_of_lipschitzWith hf)
theorem krIntegral_smul_of_lipschitzWith (c : ℝ) (μ : KRSpace X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : krIntegral (c • μ) f = c * krIntegral μ f :=
  krIntegral_smul c μ (μ.integrable_of_lipschitzWith hf)
theorem krIntegral_add_lipZero (μ ν : KRSpace X) {e : X} (f : LipZero X e) :
    krIntegral (μ + ν) f = krIntegral μ f + krIntegral ν f :=
  krIntegral_add_of_lipschitzWith μ ν f.lipschitzWith_lipschitzConst
theorem krIntegral_sub_lipZero (μ ν : KRSpace X) {e : X} (f : LipZero X e) :
    krIntegral (μ - ν) f = krIntegral μ f - krIntegral ν f :=
  krIntegral_sub_of_lipschitzWith μ ν f.lipschitzWith_lipschitzConst
theorem krIntegral_smul_lipZero (c : ℝ) (μ : KRSpace X) {e : X} (f : LipZero X e) :
    krIntegral (c • μ) f = c * krIntegral μ f :=
  krIntegral_smul_of_lipschitzWith c μ f.lipschitzWith_lipschitzConst
theorem krIntegral_lipZero_add (μ : KRSpace X) {e : X} (f g : LipZero X e) :
    krIntegral μ ⇑(f + g) = krIntegral μ f + krIntegral μ g := by
  rw [show (⇑(f + g) : X → ℝ) = fun x ↦ f x + g x from funext (LipZero.add_apply f g)]
  exact krIntegral_add_fun μ (μ.integrable_of_lipZero f) (μ.integrable_of_lipZero g)
theorem krIntegral_lipZero_sub (μ : KRSpace X) {e : X} (f g : LipZero X e) :
    krIntegral μ ⇑(f - g) = krIntegral μ f - krIntegral μ g := by
  rw [show (⇑(f - g) : X → ℝ) = fun x ↦ f x - g x from funext (LipZero.sub_apply f g)]
  exact krIntegral_sub_fun μ (μ.integrable_of_lipZero f) (μ.integrable_of_lipZero g)
omit [OpensMeasurableSpace X] in
theorem krIntegral_lipZero_smul (μ : KRSpace X) (c : ℝ) {e : X} (f : LipZero X e) :
    krIntegral μ ⇑(c • f) = c * krIntegral μ f := by
  rw [show (⇑(c • f) : X → ℝ) = fun x ↦ c * f x from funext (LipZero.smul_apply c f)]
  exact krIntegral_smul_fun μ c f

/-- Bound `|∫ f dμ| ≤ ∫ d(·, e) d|μ|` for `1`-Lipschitz `f`. -/
theorem abs_krIntegral_le_integral_dist (μ : KRSpace X) (e : X) {f : X → ℝ}
    (hf : LipschitzWith 1 f) :
    |krIntegral μ f| ≤ ∫ x, dist x e ∂μ.toSignedMeasure.totalVariation := by
  have hf_int := μ.integrable_of_lipschitzWith hf
  rw [← krIntegral_sub_const μ hf_int (f e), krIntegral_def]
  have hpt (x : X) : |f x - f e| ≤ dist x e := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x e
  have h_bd (ρ : Measure X) (hρ : Integrable (fun x ↦ f x - f e) ρ)
      (hd : Integrable (fun x ↦ dist x e) ρ) : |∫ x, (f x - f e) ∂ρ| ≤ ∫ x, dist x e ∂ρ :=
    calc |∫ x, (f x - f e) ∂ρ| = ‖∫ x, (f x - f e) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x - f e‖ ∂ρ := norm_integral_le_integral_norm _
      _ = ∫ x, |f x - f e| ∂ρ := by simp only [Real.norm_eq_abs]
      _ ≤ ∫ x, dist x e ∂ρ := integral_mono hρ.abs hd hpt
  have hp_d := integrable_posPart_of_totalVariation (μ.integrable_dist e)
  have hn_d := integrable_negPart_of_totalVariation (μ.integrable_dist e)
  calc |∫ x, (f x - f e) ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, (f x - f e) ∂μ.toSignedMeasure.toJordanDecomposition.negPart|
      ≤ |∫ x, (f x - f e) ∂μ.toSignedMeasure.toJordanDecomposition.posPart| +
          |∫ x, (f x - f e) ∂μ.toSignedMeasure.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ ∫ x, dist x e ∂μ.toSignedMeasure.toJordanDecomposition.posPart +
          ∫ x, dist x e ∂μ.toSignedMeasure.toJordanDecomposition.negPart :=
        add_le_add
          (h_bd _ ((integrable_posPart_of_totalVariation hf_int).sub (integrable_const _)) hp_d)
          (h_bd _ ((integrable_negPart_of_totalVariation hf_int).sub (integrable_const _)) hn_d)
    _ = ∫ x, dist x e ∂μ.toSignedMeasure.totalVariation := by
        rw [SignedMeasure.totalVariation, integral_add_measure hp_d hn_d]

end LipschitzIntegral

/-- The Kantorovich–Rubinstein norm `‖μ‖_KR := sup { |∫ f dμ| : Lip(f) ≤ 1 }`. -/
def krNorm (μ : KRSpace X) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |krIntegral μ f| = r}
theorem krNorm_def (μ : KRSpace X) :
    krNorm μ = sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |krIntegral μ f| = r} := by
  rw [krNorm]
private theorem krNormSet_nonempty (μ : KRSpace X) :
    {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |krIntegral μ f| = r}.Nonempty :=
  ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one, by simp⟩

section NormProps
variable [OpensMeasurableSpace X]
private theorem krNormSet_bddAbove (μ : KRSpace X) :
    BddAbove {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |krIntegral μ f| = r} := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨e⟩⟩
  · exact ⟨0, by rintro _ ⟨_, -, rfl⟩; rw [μ.eq_zero_of_isEmpty, krIntegral_zero_left, abs_zero]⟩
  · exact ⟨∫ x, dist x e ∂μ.toSignedMeasure.totalVariation,
      by rintro _ ⟨f, hf, rfl⟩; exact abs_krIntegral_le_integral_dist μ e hf⟩
theorem abs_krIntegral_le_krNorm (μ : KRSpace X) {f : X → ℝ} (hf : LipschitzWith 1 f) :
    |krIntegral μ f| ≤ krNorm μ := le_csSup (krNormSet_bddAbove μ) ⟨f, hf, rfl⟩
theorem abs_krIntegral_le_mul_krNorm (μ : KRSpace X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) : |krIntegral μ f| ≤ (K : ℝ) * krNorm μ := by
  by_cases hK : K = 0
  · subst hK; rcases isEmpty_or_nonempty X with _ | ⟨⟨e⟩⟩
    · rw [μ.eq_zero_of_isEmpty, krIntegral_zero_left, abs_zero, NNReal.coe_zero, zero_mul]
    · have hc : f = fun _ ↦ f e := funext fun x ↦ by simpa using hf.dist_le_mul x e
      rw [hc, krIntegral_const, abs_zero, NNReal.coe_zero, zero_mul]
  · have hKp : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    have hg : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * f x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKp)]
        simpa [Real.dist_eq] using
          (mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_pos.2 hKp).le).trans_eq
            (by rw [← mul_assoc, inv_mul_cancel₀ hKp.ne', one_mul])
    have hbd := abs_krIntegral_le_krNorm μ hg
    rwa [krIntegral_smul_fun μ _ f, abs_mul, abs_of_pos (inv_pos.2 hKp),
      inv_mul_le_iff₀ hKp] at hbd
theorem abs_krIntegral_lipZero_le (μ : KRSpace X) {e : X} (f : LipZero X e) :
    |krIntegral μ f| ≤ ‖f‖ * krNorm μ := by
  rw [LipZero.norm_def]; exact abs_krIntegral_le_mul_krNorm μ f.lipschitzWith_lipschitzConst
theorem krNorm_le_integral_dist (μ : KRSpace X) (e : X) :
    krNorm μ ≤ ∫ x, dist x e ∂μ.toSignedMeasure.totalVariation :=
  csSup_le (krNormSet_nonempty μ) fun _ ⟨_, hf, hr⟩ ↦ hr ▸ abs_krIntegral_le_integral_dist μ e hf
theorem krNorm_nonneg (μ : KRSpace X) : 0 ≤ krNorm μ := by
  simpa using abs_krIntegral_le_krNorm μ ((LipschitzWith.const (0 : ℝ)).weaken zero_le_one)
@[simp] theorem krNorm_zero : krNorm (0 : KRSpace X) = 0 :=
  le_antisymm (csSup_le (krNormSet_nonempty 0) (by rintro _ ⟨_, -, rfl⟩; simp)) (krNorm_nonneg 0)
theorem krNorm_add_le (μ ν : KRSpace X) : krNorm (μ + ν) ≤ krNorm μ + krNorm ν :=
  csSup_le (krNormSet_nonempty _) fun _ ⟨f, hf, hr⟩ ↦ by
    rw [← hr, krIntegral_add_of_lipschitzWith μ ν hf]
    exact (abs_add_le _ _).trans (add_le_add (abs_krIntegral_le_krNorm μ hf)
      (abs_krIntegral_le_krNorm ν hf))
theorem krNorm_smul (c : ℝ) (μ : KRSpace X) : krNorm (c • μ) = |c| * krNorm μ := by
  by_cases hc : c = 0
  · subst hc; simp
  have hle (a : ℝ) (η : KRSpace X) : krNorm (a • η) ≤ |a| * krNorm η :=
    csSup_le (krNormSet_nonempty _) fun _ ⟨f, hf, hr⟩ ↦ by
      rw [← hr, krIntegral_smul_of_lipschitzWith a η hf, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_krIntegral_le_krNorm η hf) (abs_nonneg a)
  refine le_antisymm (hle c μ) ?_
  have hpos : 0 < |c| := abs_pos.2 hc
  have hinv := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • μ)) hpos.le
  rwa [inv_smul_smul₀ hc, abs_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hinv
theorem krNorm_neg (μ : KRSpace X) : krNorm (-μ) = krNorm μ := by
  simpa using krNorm_smul (-1 : ℝ) μ
theorem krNorm_eq_iSup_lipZero (e : X) (μ : KRSpace X) :
    krNorm μ = sSup {r : ℝ | ∃ f : LipZero X e, ‖f‖ ≤ 1 ∧ |krIntegral μ f| = r} := by
  let S : Set ℝ := {r : ℝ | ∃ f : LipZero X e, ‖f‖ ≤ 1 ∧ |krIntegral μ f| = r}
  have hS_ne : S.Nonempty := ⟨0, 0, by simp, by
    rw [show (⇑(0 : LipZero X e) : X → ℝ) = fun _ ↦ 0 from funext LipZero.zero_apply]; simp⟩
  have hS_bdd : BddAbove S := ⟨krNorm μ, fun _ ⟨f, hf, hr⟩ ↦ hr ▸
    abs_krIntegral_le_krNorm μ ((LipZero.norm_le_one_iff_lipschitzWith f).1 hf)⟩
  refine le_antisymm (csSup_le (krNormSet_nonempty μ) ?_) (csSup_le hS_ne ?_)
  · rintro _ ⟨f, hf, rfl⟩
    have hg : LipschitzWith 1 (fun x ↦ f x - f e) := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
    let g : LipZero X e := ⟨fun x ↦ f x - f e, ⟨1, hg⟩, sub_self (f e)⟩
    rw [← krIntegral_sub_const μ (μ.integrable_of_lipschitzWith hf) (f e)]
    exact le_csSup hS_bdd ⟨g, (LipZero.norm_le_one_iff_lipschitzWith g).2 hg, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact abs_krIntegral_le_krNorm μ ((LipZero.norm_le_one_iff_lipschitzWith f).1 hf)

end NormProps

section PDiffAndJordan
omit [MetricSpace X] in
private theorem totalVariation_sub_toSignedMeasure_le (ν₁ ν₂ : Measure X)
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    (ν₁.toSignedMeasure - ν₂.toSignedMeasure).totalVariation ≤ ν₁ + ν₂ := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_sub_le.trans ?_
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]

/-- Difference `p - q` of two laws in `TauCeti.WassersteinSpace 1 X`, viewed in `KRSpace X`. -/
def pDiffKR [OpensMeasurableSpace X] (p q : WassersteinSpace 1 X) : KRSpace X where
  toSignedMeasure := (deltaOneMeasure p).toSignedMeasure - (deltaOneMeasure q).toSignedMeasure
  univ_eq_zero := by
    simp only [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      probReal_univ, sub_self]
  integrable_dist e := ((integrable_dist p e).add_measure (integrable_dist q e)).mono_measure
    (totalVariation_sub_toSignedMeasure_le (deltaOneMeasure p) (deltaOneMeasure q))
theorem pDiffKR_def [OpensMeasurableSpace X] (p q : WassersteinSpace 1 X) :
    (pDiffKR p q).toSignedMeasure =
      (deltaOneMeasure p).toSignedMeasure - (deltaOneMeasure q).toSignedMeasure := by rw [pDiffKR]
@[simp] theorem toSignedMeasure_pDiffKR [OpensMeasurableSpace X] (p q : WassersteinSpace 1 X) :
    (pDiffKR p q).toSignedMeasure =
      (deltaOneMeasure p).toSignedMeasure - (deltaOneMeasure q).toSignedMeasure := pDiffKR_def p q
@[simp] theorem pDiffKR_self [OpensMeasurableSpace X] (p : WassersteinSpace 1 X) :
    pDiffKR p p = 0 := KRSpace.toSignedMeasure_injective (by simp [toSignedMeasure_pDiffKR])
theorem pDiffKR_neg [OpensMeasurableSpace X] (p q : WassersteinSpace 1 X) :
    -pDiffKR p q = pDiffKR q p :=
  KRSpace.toSignedMeasure_injective (by simp [toSignedMeasure_pDiffKR, neg_sub])
theorem pDiffKR_add_pDiffKR [OpensMeasurableSpace X] (p q r : WassersteinSpace 1 X) :
    pDiffKR p q + pDiffKR q r = pDiffKR p r :=
  KRSpace.toSignedMeasure_injective (by
    simp only [toSignedMeasure_add, toSignedMeasure_pDiffKR]; exact sub_add_sub_cancel _ _ _)
theorem krIntegral_pDiffKR [OpensMeasurableSpace X] (p q : WassersteinSpace 1 X) {f : X → ℝ}
    (hfp : Integrable f (deltaOneMeasure p)) (hfq : Integrable f (deltaOneMeasure q)) :
    krIntegral (pDiffKR p q) f =
      ∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q) := by
  have hftv : Integrable f (pDiffKR p q).toSignedMeasure.totalVariation :=
    (hfp.add_measure hfq).mono_measure
      (totalVariation_sub_toSignedMeasure_le (deltaOneMeasure p) (deltaOneMeasure q))
  rw [krIntegral_eq_vectorIntegral (pDiffKR p q) hftv, toSignedMeasure_pDiffKR,
    VectorMeasure.integral_mul_toSignedMeasure_sub hfp hfq]
theorem krIntegral_pDiffKR_of_lipschitzWith [OpensMeasurableSpace X]
    (p q : WassersteinSpace 1 X) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    krIntegral (pDiffKR p q) f =
      ∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q) :=
  krIntegral_pDiffKR p q (integrable_of_lipschitzWith p hf) (integrable_of_lipschitzWith q hf)
@[simp] theorem krIntegral_pDiffKR_lipZero [OpensMeasurableSpace X]
    (p q : WassersteinSpace 1 X) {e : X} (f : LipZero X e) :
    krIntegral (pDiffKR p q) f =
      ∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q) :=
  krIntegral_pDiffKR_of_lipschitzWith p q f.lipschitzWith_lipschitzConst
theorem krNorm_pDiffKR_eq_w1Dist [SecondCountableTopology X] [BorelSpace X]
    (p q : WassersteinSpace 1 X) : krNorm (pDiffKR p q) = w1Dist p q := by
  rw [krNorm_def, w1Dist_eq_iSup_abs]; congr 1; ext r
  constructor <;> rintro ⟨f, hf, rfl⟩ <;>
    exact ⟨f, hf, by rw [krIntegral_pDiffKR_of_lipschitzWith p q hf]⟩
theorem krNorm_smul_pDiffKR [SecondCountableTopology X] [BorelSpace X] {α : ℝ} (hα : 0 ≤ α)
    (p q : WassersteinSpace 1 X) : krNorm (α • pDiffKR p q) = α * w1Dist p q := by
  rw [krNorm_smul, abs_of_nonneg hα, krNorm_pDiffKR_eq_w1Dist]
private theorem eq_smul_pDiffKR_of_ne_zero [OpensMeasurableSpace X] {μ : KRSpace X} (hμ : μ ≠ 0) :
    ∃ (α : ℝ) (p q : WassersteinSpace 1 X), 0 < α ∧ μ = α • pDiffKR p q := by
  set j := μ.toSignedMeasure.toJordanDecomposition
  have hmass : j.posPart.real Set.univ = j.negPart.real Set.univ := by
    have h0 := μ.univ_eq_zero
    rw [μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ] at h0
    linarith
  set α : ℝ := j.posPart.real Set.univ
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hμ (KRSpace.toSignedMeasure_injective ?_)
    have hp0 : j.posPart = 0 :=
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm)
    have hn0 : j.negPart = 0 := Measure.measure_univ_eq_zero.1
      ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 (hmass.symm.trans h0.symm))
    ext s hs; rw [toSignedMeasure_zero,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs, hp0, hn0]; simp
  have hα_ne_top : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_inv_ne_top : (ENNReal.ofReal α)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hα_pos).ne'
  let pM : Measure X := (ENNReal.ofReal α)⁻¹ • j.posPart
  let qM : Measure X := (ENNReal.ofReal α)⁻¹ • j.negPart
  have hp_prob : IsProbabilityMeasure pM := ⟨by
    rw [smul_apply, smul_eq_mul, show j.posPart Set.univ = ENNReal.ofReal α from by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; rfl,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hα_pos).ne' hα_ne_top]⟩
  have hq_prob : IsProbabilityMeasure qM := ⟨by
    rw [smul_apply, smul_eq_mul, show j.negPart Set.univ = ENNReal.ofReal α from by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact congrArg ENNReal.ofReal hmass.symm,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hα_pos).ne' hα_ne_top]⟩
  have hmom_of {ρ : Measure X} (hle : ρ ≤ μ.toSignedMeasure.totalVariation) :
      HasFiniteMoment 1 ((ENNReal.ofReal α)⁻¹ • ρ) := by
    obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure pM
    refine TauCeti.hasFiniteMoment_def.2 ⟨e, ?_⟩
    rw [← memLp_dist_iff_memLp_edist]
    exact memLp_one_iff_integrable.2
      (((μ.integrable_dist e).mono_measure hle).smul_measure hα_inv_ne_top)
  let pProb : ProbabilityMeasure X := ⟨pM, hp_prob⟩
  let qProb : ProbabilityMeasure X := ⟨qM, hq_prob⟩
  let p : WassersteinSpace 1 X := WassersteinSpace.mk pProb
    (hmom_of (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_right le_rfl))
  let q : WassersteinSpace 1 X := WassersteinSpace.mk qProb
    (hmom_of (by rw [SignedMeasure.totalVariation]; exact Measure.le_add_left le_rfl))
  have hdp : deltaOneMeasure p = pM :=
    congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X))
      (WassersteinSpace.coe_mk pProb _)
  have hdq : deltaOneMeasure q = qM :=
    congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X))
      (WassersteinSpace.coe_mk qProb _)
  refine ⟨α, p, q, hα_pos, KRSpace.toSignedMeasure_injective ?_⟩
  ext s hs
  rw [toSignedMeasure_smul, smul_apply, smul_eq_mul, toSignedMeasure_pDiffKR, sub_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
    hdp, hdq, measureReal_def, measureReal_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hα_pos.le,
    μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs]
  dsimp only [j]; rw [measureReal_def, measureReal_def]; field_simp [hα_pos.ne']

/-- Every `μ : KRSpace X` equals `α • pDiffKR p q` with `0 ≤ α` when `X` is nonempty. -/
theorem exists_nonneg_smul_pDiffKR [OpensMeasurableSpace X] [Nonempty X] (μ : KRSpace X) :
    ∃ (α : ℝ) (p q : WassersteinSpace 1 X), 0 ≤ α ∧ μ = α • pDiffKR p q := by
  by_cases hμ : μ = 0
  · subst hμ; obtain ⟨e⟩ := ‹Nonempty X›
    exact ⟨0, diracDeltaOne e, diracDeltaOne e, le_rfl, by simp⟩
  · obtain ⟨α, p, q, hα, heq⟩ := eq_smul_pDiffKR_of_ne_zero hμ; exact ⟨α, p, q, hα.le, heq⟩

/-- Without `[Nonempty X]`, every `μ : KRSpace X` either vanishes or equals `α • pDiffKR p q`
with `0 ≤ α`. -/
theorem eq_zero_or_exists_nonneg_smul_pDiffKR [OpensMeasurableSpace X] (μ : KRSpace X) :
    μ = 0 ∨ ∃ (α : ℝ) (p q : WassersteinSpace 1 X), 0 ≤ α ∧ μ = α • pDiffKR p q := by
  by_cases hμ : μ = 0
  · exact Or.inl hμ
  · obtain ⟨α, p, q, hα, heq⟩ := eq_smul_pDiffKR_of_ne_zero hμ; exact Or.inr ⟨α, p, q, hα.le, heq⟩

/-- Characterization of `KRSpace X` as `{α (p - q) : α ≥ 0, p, q ∈ Δ₁(X)}` for nonempty `X`. -/
theorem mem_krSpace_iff_exists_nonneg_smul_pDiffKR [OpensMeasurableSpace X] [Nonempty X]
    (σ : SignedMeasure X) :
    (σ Set.univ = 0 ∧ ∀ e : X, Integrable (fun x ↦ dist x e) σ.totalVariation) ↔
      ∃ (α : ℝ) (p q : WassersteinSpace 1 X), 0 ≤ α ∧ σ = (α • pDiffKR p q).toSignedMeasure := by
  constructor
  · rintro ⟨hu, hd⟩
    obtain ⟨α, p, q, hα, hμ⟩ := exists_nonneg_smul_pDiffKR (⟨σ, hu, hd⟩ : KRSpace X)
    exact ⟨α, p, q, hα, congrArg KRSpace.toSignedMeasure hμ⟩
  · rintro ⟨α, p, q, -, rfl⟩
    exact ⟨(α • pDiffKR p q).univ_eq_zero, (α • pDiffKR p q).integrable_dist⟩

/-- General characterization of `KRSpace X` without `[Nonempty X]`. -/
theorem mem_krSpace_iff_eq_zero_or_exists_nonneg_smul_pDiffKR [OpensMeasurableSpace X]
    (σ : SignedMeasure X) :
    (σ Set.univ = 0 ∧ ∀ e : X, Integrable (fun x ↦ dist x e) σ.totalVariation) ↔
      σ = 0 ∨ ∃ (α : ℝ) (p q : WassersteinSpace 1 X),
        0 ≤ α ∧ σ = (α • pDiffKR p q).toSignedMeasure := by
  constructor
  · rintro ⟨hu, hd⟩
    rcases eq_zero_or_exists_nonneg_smul_pDiffKR (⟨σ, hu, hd⟩ : KRSpace X) with
      h0 | ⟨α, p, q, hα, hμ⟩
    · exact Or.inl (congrArg KRSpace.toSignedMeasure h0)
    · exact Or.inr ⟨α, p, q, hα, congrArg KRSpace.toSignedMeasure hμ⟩
  · rintro (rfl | ⟨α, p, q, -, rfl⟩)
    · exact ⟨(0 : KRSpace X).univ_eq_zero, (0 : KRSpace X).integrable_dist⟩
    · exact ⟨(α • pDiffKR p q).univ_eq_zero, (α • pDiffKR p q).integrable_dist⟩

end PDiffAndJordan

section NormedInstance
variable [BorelSpace X]

/-- Positive definiteness of `krNorm`: `krNorm μ = 0` implies `μ = 0`. -/
theorem eq_zero_of_krNorm_eq_zero {μ : KRSpace X} (h : krNorm μ = 0) : μ = 0 := by
  by_contra hμ
  obtain ⟨α, p, q, hα, rfl⟩ := eq_smul_pDiffKR_of_ne_zero hμ
  have hagree : ∀ {K : ℝ≥0} (f : X → ℝ), LipschitzWith K f → (∀ x, |f x| ≤ 1) →
      ∫ x, f x ∂(deltaOneMeasure p) = ∫ x, f x ∂(deltaOneMeasure q) := by
    intro K f hf _
    have hint := abs_krIntegral_le_mul_krNorm (α • pDiffKR p q) hf
    rw [h, mul_zero, abs_nonpos_iff, krIntegral_smul_of_lipschitzWith α (pDiffKR p q) hf,
      krIntegral_pDiffKR_of_lipschitzWith p q hf, mul_eq_zero] at hint
    exact hint.elim (fun h0 ↦ False.elim (hα.ne' h0)) sub_eq_zero.1
  have hpq := WassersteinSpace.ext
    (ProbabilityMeasure.toMeasure_injective (eq_of_forall_lipschitzWith_integral_eq hagree))
  rw [hpq, pDiffKR_self, smul_zero] at hμ; exact hμ rfl

instance KRSpace.instNormedAddCommGroup : NormedAddCommGroup (KRSpace X) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := krNorm, map_zero' := krNorm_zero, add_le' := krNorm_add_le, neg' := krNorm_neg,
      eq_zero_of_map_eq_zero' := fun _ ↦ eq_zero_of_krNorm_eq_zero }
theorem KRSpace.norm_def (μ : KRSpace X) : ‖μ‖ = krNorm μ := by rfl

instance KRSpace.instNormedSpace : NormedSpace ℝ (KRSpace X) where
  norm_smul_le c μ := by rw [KRSpace.norm_def, KRSpace.norm_def, Real.norm_eq_abs, krNorm_smul]
theorem abs_krIntegral_lipZero_le_norm (μ : KRSpace X) {e : X} (f : LipZero X e) :
    |krIntegral μ f| ≤ ‖f‖ * ‖μ‖ := abs_krIntegral_lipZero_le μ f
theorem norm_pDiffKR_eq_w1Dist [SecondCountableTopology X] (p q : WassersteinSpace 1 X) :
    ‖pDiffKR p q‖ = w1Dist p q := krNorm_pDiffKR_eq_w1Dist p q
theorem norm_smul_pDiffKR [SecondCountableTopology X] {α : ℝ} (hα : 0 ≤ α)
    (p q : WassersteinSpace 1 X) : ‖α • pDiffKR p q‖ = α * w1Dist p q :=
  krNorm_smul_pDiffKR hα p q

end NormedInstance
end IntegralAndNorm

/-! ### 3. Finitely supported embedding and density (`krprop`, `main.tex:392-428`) -/

section Prop2_2_Density

private def zeroMassSignedMeasureMap (X : Type*) [MeasurableSpace X] :
    ZeroMassSignedMeasure X →ₗ[ℝ] SignedMeasure X :=
  (Finsupp.linearCombination ℝ fun x : X ↦ (Measure.dirac x).toSignedMeasure).comp
    ({ toFun := ZeroMassSignedMeasure.toFun, map_add' := ZeroMassSignedMeasure.add_toFun
       map_smul' := fun c ν ↦ ZeroMassSignedMeasure.smul_toFun c ν } :
      ZeroMassSignedMeasure X →ₗ[ℝ] (X →₀ ℝ))

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
omit [MetricSpace X] in
private theorem zeroMassSignedMeasureMap_apply (ν : ZeroMassSignedMeasure X) :
    zeroMassSignedMeasureMap X ν =
      ∑ x ∈ ν.toFun.support, ν.toFun x • (Measure.dirac x).toSignedMeasure := by
  rw [zeroMassSignedMeasureMap, LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum]; rfl
omit [MetricSpace X] in
private theorem zeroMassSignedMeasureMap_univ (ν : ZeroMassSignedMeasure X) :
    zeroMassSignedMeasureMap X ν Set.univ = 0 := by
  rw [zeroMassSignedMeasureMap_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
    probReal_univ, mul_one]
  exact ν.sum_eq_zero
omit [MetricSpace X] in
private theorem totalVariation_zeroMassSignedMeasureMap_le (ν : ZeroMassSignedMeasure X) :
    (zeroMassSignedMeasureMap X ν).totalVariation ≤
      ∑ x ∈ ν.toFun.support, ‖ν.toFun x‖₊ • Measure.dirac x := by
  rw [zeroMassSignedMeasureMap_apply, SignedMeasure.totalVariation_eq_variation]
  refine (VectorMeasure.variation_finsetSum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [VectorMeasure.variation_smul, Measure.variation_toSignedMeasure]
private theorem integrable_smul_dirac [OpensMeasurableSpace X] (f : X → ℝ) (x : X) (c : ℝ≥0) :
    Integrable f (c • Measure.dirac x) := by
  rw [← Measure.coe_nnreal_smul]
  exact (integrable_dirac (a := x) (by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top)).smul_measure ENNReal.coe_ne_top
private theorem integrable_dist_zeroMassSignedMeasureMap [OpensMeasurableSpace X]
    (ν : ZeroMassSignedMeasure X) (e : X) :
    Integrable (fun y ↦ dist y e) (zeroMassSignedMeasureMap X ν).totalVariation :=
  (integrable_finsetSum_measure.2 fun x _ ↦ integrable_smul_dirac _ x _).mono_measure
    (totalVariation_zeroMassSignedMeasureMap_le ν)
private theorem krIntegral_zeroMassSignedMeasureMap [OpensMeasurableSpace X]
    (ν : ZeroMassSignedMeasure X) {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    krIntegral ⟨zeroMassSignedMeasureMap X ν, zeroMassSignedMeasureMap_univ ν,
        integrable_dist_zeroMassSignedMeasureMap ν⟩ f = ν.integral f := by
  let μ : KRSpace X := ⟨zeroMassSignedMeasureMap X ν, zeroMassSignedMeasureMap_univ ν,
    integrable_dist_zeroMassSignedMeasureMap ν⟩
  rw [krIntegral_eq_vectorIntegral μ (μ.integrable_of_lipschitzWith hf)]
  change ∫ᵛ y, f y ∂[ContinuousLinearMap.mul ℝ ℝ; zeroMassSignedMeasureMap X ν] = ν.integral f
  rw [zeroMassSignedMeasureMap_apply, ZeroMassSignedMeasure.integral_def, Finsupp.sum]
  classical
  have hsum : ∀ (s : Finset X) (w : X → ℝ),
      ∫ᵛ y, f y ∂[ContinuousLinearMap.mul ℝ ℝ;
        ∑ x ∈ s, w x • (Measure.dirac x).toSignedMeasure] = ∑ x ∈ s, w x * f x := fun s w ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have h1 : (w a • (Measure.dirac a).toSignedMeasure).Integrable f := by
        rw [VectorMeasure.Integrable, VectorMeasure.variation_smul,
          Measure.variation_toSignedMeasure]; exact integrable_smul_dirac f a _
      have h2 : (∑ x ∈ s, w x • (Measure.dirac x).toSignedMeasure).Integrable f := by
        rw [VectorMeasure.Integrable]
        refine (integrable_finsetSum_measure.2 fun x _ ↦ ?_).mono_measure
          (VectorMeasure.variation_finsetSum_le s _)
        rw [VectorMeasure.variation_smul, Measure.variation_toSignedMeasure]
        exact integrable_smul_dirac f x _
      rw [Finset.sum_insert ha, VectorMeasure.integral_add_vectorMeasure h1 h2,
        VectorMeasure.integral_smul_vectorMeasure_mul, VectorMeasure.integral_mul_toSignedMeasure,
        integral_dirac, ih, Finset.sum_insert ha]
  exact hsum ν.toFun.support ν.toFun

/-- Canonical isometric linear embedding of finitely supported zero-mass signed measures
`OptimalTransport.ZeroMassSignedMeasure X` into `KRSpace X`. -/
def zeroMassToKR [BorelSpace X] : ZeroMassSignedMeasure X →ₗᵢ[ℝ] KRSpace X where
  toFun ν := ⟨zeroMassSignedMeasureMap X ν, zeroMassSignedMeasureMap_univ ν,
    integrable_dist_zeroMassSignedMeasureMap ν⟩
  map_add' μ ν := KRSpace.toSignedMeasure_injective ((zeroMassSignedMeasureMap X).map_add μ ν)
  map_smul' c ν := KRSpace.toSignedMeasure_injective ((zeroMassSignedMeasureMap X).map_smul c ν)
  norm_map' ν := by
    rw [KRSpace.norm_def, krNorm_def, ZeroMassSignedMeasure.norm_def,
      ZeroMassSignedMeasure.krNorm_def]
    congr 1; ext r; constructor <;> rintro ⟨f, hf, rfl⟩
    · exact ⟨f, hf, (congrArg abs (krIntegral_zeroMassSignedMeasureMap ν hf)).symm⟩
    · exact ⟨f, hf, congrArg abs (krIntegral_zeroMassSignedMeasureMap ν hf)⟩
theorem zeroMassToKR_def [BorelSpace X] (ν : ZeroMassSignedMeasure X) :
    (zeroMassToKR ν).toSignedMeasure =
      ∑ x ∈ ν.toFun.support, ν.toFun x • (Measure.dirac x).toSignedMeasure := by
  change zeroMassSignedMeasureMap X ν = _; exact zeroMassSignedMeasureMap_apply ν
@[simp] theorem toSignedMeasure_zeroMassToKR [BorelSpace X] (ν : ZeroMassSignedMeasure X) :
    (zeroMassToKR ν).toSignedMeasure =
      ∑ x ∈ ν.toFun.support, ν.toFun x • (Measure.dirac x).toSignedMeasure := zeroMassToKR_def ν
theorem krIntegral_zeroMassToKR [BorelSpace X] (ν : ZeroMassSignedMeasure X) {K : ℝ≥0}
    {f : X → ℝ} (hf : LipschitzWith K f) : krIntegral (zeroMassToKR ν) f = ν.integral f :=
  krIntegral_zeroMassSignedMeasureMap ν hf

@[simp]
theorem zeroMassToKR_ofSub_dirac [BorelSpace X] (x e : X) :
    zeroMassToKR (ZeroMassSignedMeasure.ofSub (FiniteProbMeasure.dirac x)
      (FiniteProbMeasure.dirac e)) = pDiffKR (diracDeltaOne x) (diracDeltaOne e) := by
  apply KRSpace.toSignedMeasure_injective
  have h1 : (zeroMassToKR (ZeroMassSignedMeasure.ofSub (FiniteProbMeasure.dirac x)
      (FiniteProbMeasure.dirac e))).toSignedMeasure =
      (Measure.dirac x).toSignedMeasure - (Measure.dirac e).toSignedMeasure := by
    change zeroMassSignedMeasureMap X _ = _; rw [zeroMassSignedMeasureMap, LinearMap.comp_apply]
    change (Finsupp.linearCombination ℝ fun y : X ↦ (Measure.dirac y).toSignedMeasure)
      (Finsupp.single x (1 : ℝ) - Finsupp.single e (1 : ℝ)) = _
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
  ext s hs
  rw [h1, toSignedMeasure_pDiffKR, sub_apply, sub_apply,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs, Measure.toSignedMeasure_apply_measurable hs,
    deltaOneMeasure_dirac, deltaOneMeasure_dirac]

/-- Finitely supported measures in `KRSpace X` are norm-dense in `KRSpace X`. -/
theorem dense_finSupp_krSpace [SecondCountableTopology X] [BorelSpace X] :
    DenseRange (zeroMassToKR (X := X)) := by
  rw [Metric.denseRange_iff]; intro μ ε hε
  rcases isEmpty_or_nonempty X with _ | ⟨⟨e⟩⟩
  · exact ⟨0, by rw [map_zero, μ.eq_zero_of_isEmpty, dist_self]; exact hε⟩
  · have : Nonempty X := ⟨e⟩
    let a : ℕ → X := TopologicalSpace.denseSeq X
    set M : ℝ := μ.toSignedMeasure.totalVariation.real Set.univ
    set ε' : ℝ := (ε / 2) / (M + 1)
    have hM1_pos : 0 < M + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
    have hε'_pos : 0 < ε' := div_pos (half_pos hε) hM1_pos
    let U : ℕ → Set X := disjointed (fun n ↦ Metric.ball (a n) ε')
    have hU_meas (n : ℕ) : MeasurableSet (U n) :=
      MeasurableSet.disjointed (fun _ ↦ Metric.isOpen_ball.measurableSet) n
    have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := disjoint_disjointed _
    have hU_sub (n : ℕ) : U n ⊆ Metric.ball (a n) ε' := disjointed_subset _ n
    have hU_univ : (⋃ n : ℕ, U n) = Set.univ := by
      refine iUnion_disjointed.trans (eq_univ_iff_forall.2 fun y ↦ mem_iUnion.2 ?_)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt y hε'_pos
      exact ⟨n, by simpa [Metric.mem_ball, dist_comm] using hn⟩
    let XN : ℕ → Set X := fun N ↦ ⋃ n ∈ Finset.range N, U n
    have hXN_meas (N : ℕ) : MeasurableSet (XN N) :=
      MeasurableSet.biUnion (Finset.range N).countable_toSet fun n _ ↦ hU_meas n
    have ht_tail : Tendsto (fun N : ℕ ↦
        ∫ x in (XN N)ᶜ, dist x e ∂μ.toSignedMeasure.totalVariation) atTop (𝓝 0) := by
      let g : ℕ → X → ℝ := fun N x ↦ (XN N)ᶜ.indicator (fun y ↦ dist y e) x
      have hg_lim (x : X) : Tendsto (fun N : ℕ ↦ g N x) atTop (𝓝 0) := by
        obtain ⟨n₀, hn₀⟩ := mem_iUnion.1 (hU_univ.symm ▸ mem_univ x)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n₀ + 1, fun N hN ↦ ?_⟩)
        have hmem : x ∈ XN N :=
          mem_biUnion (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_self n₀) hN)) hn₀
        simp [g, hmem]
      simpa [g, integral_indicator (hXN_meas _).compl] using
        tendsto_integral_of_dominated_convergence (fun x ↦ dist x e)
          (fun N ↦ (continuous_id.dist continuous_const).aestronglyMeasurable.indicator
            (hXN_meas N).compl) (μ.integrable_dist e)
          (fun N ↦ .of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ dist_nonneg) x)]
            by_cases hx : x ∈ (XN N)ᶜ <;> simp [hx, dist_nonneg])
          (.of_forall hg_lim)
    obtain ⟨N, hN_lt⟩ := (Metric.tendsto_atTop.1 ht_tail) ε' hε'_pos
    have h_tail_le : ∫ x in (XN N)ᶜ, dist x e ∂μ.toSignedMeasure.totalVariation ≤ ε' := by
      have h := hN_lt N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg (hXN_meas N).compl fun _ _ ↦ dist_nonneg)] at h; exact h.le
    let νFun : X →₀ ℝ := (∑ n ∈ Finset.range N, Finsupp.single (a n) (μ.toSignedMeasure (U n))) +
      Finsupp.single e (μ.toSignedMeasure (XN N)ᶜ)
    have hdisjN : (Finset.range N : Set ℕ).PairwiseDisjoint U := fun i _ j _ hij ↦ hU_disj hij
    have hν_sum : νFun.sum (fun _ w ↦ w) = 0 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp only [Finsupp.sum_single_index]
      rw [← VectorMeasure.of_biUnion_finset hdisjN fun n _ ↦ hU_meas n]
      change μ.toSignedMeasure (XN N) + μ.toSignedMeasure (XN N)ᶜ = 0
      rw [← VectorMeasure.of_union disjoint_compl_right (hXN_meas N) (hXN_meas N).compl,
        union_compl_self, μ.univ_eq_zero]
    let ν : ZeroMassSignedMeasure X := ⟨νFun, hν_sum⟩
    refine ⟨ν, ?_⟩; rw [dist_eq_norm, KRSpace.norm_def]
    refine (csSup_le (krNormSet_nonempty _) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨f, hf, rfl⟩
    let g : X → ℝ := fun x ↦ f x - f e
    have hg_lip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq, g, sub_sub_sub_cancel_right] using hf.dist_le_mul x y
    have hge : g e = 0 := sub_self (f e)
    rw [← krIntegral_sub_const (μ - zeroMassToKR ν)
        ((μ - zeroMassToKR ν).integrable_of_lipschitzWith hf) (f e),
      krIntegral_sub_of_lipschitzWith μ (zeroMassToKR ν) hg_lip,
      krIntegral_zeroMassToKR ν hg_lip]
    have hν_int : ν.integral g = ∑ n ∈ Finset.range N, μ.toSignedMeasure (U n) * g (a n) := by
      rw [ZeroMassSignedMeasure.integral_def]; change νFun.sum (fun x w ↦ w * g x) = _
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        ← Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
      have hsingle (x : X) (c : ℝ) : (Finsupp.single x c).sum (fun y w ↦ w * g y) = c * g x :=
        Finsupp.sum_single_index (zero_mul (g x))
      simp only [hsingle, hge, mul_zero, add_zero]
    set j := μ.toSignedMeasure.toJordanDecomposition
    have h_rho (ρ : Measure X) [IsFiniteMeasure ρ] (hgρ : Integrable g ρ)
        (hdρ : Integrable (fun x ↦ dist x e) ρ) :
        |∫ x, g x ∂ρ - ∑ n ∈ Finset.range N, ρ.real (U n) * g (a n)| ≤
          ε' * ρ.real (XN N) + ∫ x in (XN N)ᶜ, dist x e ∂ρ := by
      have h_abs {s : Set X} {h b : X → ℝ} (hs : MeasurableSet s) (hh : IntegrableOn h s ρ)
          (hb : IntegrableOn b s ρ) (hpt : ∀ x ∈ s, |h x| ≤ b x) :
          |∫ x in s, h x ∂ρ| ≤ ∫ x in s, b x ∂ρ :=
        calc |∫ x in s, h x ∂ρ| = ‖∫ x in s, h x ∂ρ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x in s, ‖h x‖ ∂ρ := norm_integral_le_integral_norm _
          _ = ∫ x in s, |h x| ∂ρ := by simp only [Real.norm_eq_abs]
          _ ≤ ∫ x in s, b x ∂ρ := setIntegral_mono_on hh.abs hb hs hpt
      have hsplit : ∫ x, g x ∂ρ - ∑ n ∈ Finset.range N, ρ.real (U n) * g (a n) =
          (∑ n ∈ Finset.range N, ∫ x in U n, (g x - g (a n)) ∂ρ) + ∫ x in (XN N)ᶜ, g x ∂ρ := by
        rw [← integral_add_compl (hXN_meas N) hgρ,
          integral_biUnion_finset (Finset.range N) (fun n _ ↦ hU_meas n) hdisjN
            (fun _ _ ↦ hgρ.integrableOn),
          add_sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_sub hgρ.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul]
      have hsum :
          |∑ n ∈ Finset.range N, ∫ x in U n, (g x - g (a n)) ∂ρ| ≤ ε' * ρ.real (XN N) :=
        calc |∑ n ∈ Finset.range N, ∫ x in U n, (g x - g (a n)) ∂ρ|
            ≤ ∑ n ∈ Finset.range N, |∫ x in U n, (g x - g (a n)) ∂ρ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range N, ε' * ρ.real (U n) := Finset.sum_le_sum fun n _ ↦
              (h_abs (b := fun _ ↦ ε') (hU_meas n) (hgρ.sub (integrable_const _)).integrableOn
                integrableOn_const fun x hx ↦ by
                  have hgl := hg_lip.dist_le_mul x (a n)
                  rw [NNReal.coe_one, one_mul, Real.dist_eq] at hgl
                  exact hgl.trans (Metric.mem_ball.1 (hU_sub n hx)).le).trans_eq
                (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          _ = ε' * ρ.real (XN N) := by
              rw [← Finset.mul_sum, ← measureReal_biUnion_finset hdisjN
                (fun n _ ↦ hU_meas n) (fun n _ ↦ measure_ne_top _ _)]
      have htail : |∫ x in (XN N)ᶜ, g x ∂ρ| ≤ ∫ x in (XN N)ᶜ, dist x e ∂ρ :=
        h_abs (hXN_meas N).compl hgρ.integrableOn hdρ.integrableOn fun x _ ↦ by
          simpa [Real.dist_eq, hge, sub_zero, NNReal.coe_one, one_mul] using
            hg_lip.dist_le_mul x e
      rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hsum htail)
    have hdiff : krIntegral μ g - ν.integral g =
        (∫ x, g x ∂j.posPart - ∑ n ∈ Finset.range N, j.posPart.real (U n) * g (a n)) -
          (∫ x, g x ∂j.negPart - ∑ n ∈ Finset.range N, j.negPart.real (U n) * g (a n)) := by
      have hse : ∑ n ∈ Finset.range N, μ.toSignedMeasure (U n) * g (a n) =
          ∑ n ∈ Finset.range N, j.posPart.real (U n) * g (a n) -
            ∑ n ∈ Finset.range N, j.negPart.real (U n) * g (a n) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by
          rw [μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real (hU_meas n), sub_mul]
      rw [krIntegral_def, hν_int, hse]; ring
    have hp_d := integrable_posPart_of_totalVariation (μ.integrable_dist e)
    have hn_d := integrable_negPart_of_totalVariation (μ.integrable_dist e)
    rw [hdiff]
    calc |(∫ x, g x ∂j.posPart - ∑ n ∈ Finset.range N, j.posPart.real (U n) * g (a n)) -
          (∫ x, g x ∂j.negPart - ∑ n ∈ Finset.range N, j.negPart.real (U n) * g (a n))|
        ≤ |∫ x, g x ∂j.posPart - ∑ n ∈ Finset.range N, j.posPart.real (U n) * g (a n)| +
            |∫ x, g x ∂j.negPart - ∑ n ∈ Finset.range N, j.negPart.real (U n) * g (a n)| :=
          abs_sub _ _
      _ ≤ (ε' * j.posPart.real (XN N) + ∫ x in (XN N)ᶜ, dist x e ∂j.posPart) +
            (ε' * j.negPart.real (XN N) + ∫ x in (XN N)ᶜ, dist x e ∂j.negPart) :=
          add_le_add
            (h_rho j.posPart (integrable_posPart_of_totalVariation
              (μ.integrable_of_lipschitzWith hg_lip)) hp_d)
            (h_rho j.negPart (integrable_negPart_of_totalVariation
              (μ.integrable_of_lipschitzWith hg_lip)) hn_d)
      _ = ε' * μ.toSignedMeasure.totalVariation.real (XN N) +
            ∫ x in (XN N)ᶜ, dist x e ∂μ.toSignedMeasure.totalVariation := by
          rw [SignedMeasure.totalVariation,
            measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
            Measure.restrict_add, integral_add_measure hp_d.integrableOn hn_d.integrableOn]
          dsimp only [j]; ring
      _ ≤ ε' * M + ε' := add_le_add
          (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hε'_pos.le) h_tail_le
      _ = ε / 2 := by dsimp [ε']; field_simp [hM1_pos.ne']

end Prop2_2_Density

/-! ### 4. Separability of `ArensEellsSpace X` and `krToArensEells` (`main.tex:430-445`) -/

section CompletionAndSeparability
variable {X : Type*} [MetricSpace X]

/-- **Separability of `ArensEellsSpace X`** proved as a `theorem` (not a global `instance`)
to keep global instance synthesis hygienic: finite rational linear combinations of pointed
Dirac molecules at a dense sequence in `X` are dense in `ArensEellsSpace X`. -/
theorem separableSpace_arensEellsSpace [SecondCountableTopology X] :
    TopologicalSpace.SeparableSpace (ArensEellsSpace X) := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have : Subsingleton (ZeroMassSignedMeasure X) := ⟨fun μ ν ↦ by ext x; exact hEmpty.elim x⟩
    refine ⟨{0}, Set.countable_singleton 0, fun z ↦ ?_⟩
    have hz0 : z = 0 := UniformSpace.Completion.induction_on z
      (isClosed_eq continuous_id continuous_const) fun ν ↦ by
        rw [Subsingleton.elim ν 0, UniformSpace.Completion.coe_zero]
    rw [hz0, closure_singleton]; exact Set.mem_singleton 0
  · have : Nonempty X := hNe; obtain ⟨e⟩ := hNe
    let a : ℕ → X := TopologicalSpace.denseSeq X
    let mol (k : ℕ) := ArensEellsSpace.molecule e (a k)
    let evalL (l : List (ℕ × ℚ)) : ArensEellsSpace X := (l.map fun p ↦ (p.2 : ℝ) • mol p.1).sum
    refine ⟨Set.range evalL, Set.countable_range evalL,
      fun z ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
    have hz_cl : z ∈ closure (Submodule.span ℝ (Set.range (ArensEellsSpace.molecule e)) :
        Set (ArensEellsSpace X)) := by
      rw [(ArensEellsSpace.dense_span_range_molecule e).closure_eq]; trivial
    obtain ⟨y, hy_span, hzy⟩ := Metric.mem_closure_iff.1 hz_cl (ε / 2) (half_pos hε)
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
    obtain ⟨f, rfl⟩ := hy_span
    rcases eq_or_ne f.support ∅ with hemp | hsupp_ne
    · exact ⟨0, ⟨[], by simp [evalL]⟩,
        by simpa [hemp, Finsupp.sum] using hzy.trans (half_lt_self hε)⟩
    · let M : ℝ := ∑ x ∈ f.support, |f x| + 1
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
      let N : ℕ := f.support.card
      have hN_pos : 0 < (N : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hsupp_ne))
      have hk_ex : ∀ x : X, ∃ k, dist x (a k) < min 1 (ε / (4 * M)) := fun x ↦
        (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
          (lt_min zero_lt_one (div_pos hε (by positivity)))
      choose k hk using hk_ex
      have hq_ex : ∀ x : X, ∃ q : ℚ, |(q : ℝ) - f x| < ε / (4 * (N : ℝ) * (dist x e + 1)) :=
        fun x ↦ by
          have hd1 : 0 < dist x e + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
          have hpos : 0 < ε / (4 * (N : ℝ) * (dist x e + 1)) := by positivity
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (f x) hpos)
          exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      choose q hq using hq_ex
      have hex_list : ∃ l : List (ℕ × ℚ), evalL l = ∑ x ∈ f.support, (q x : ℝ) • mol (k x) := by
        induction f.support using Finset.induction with
        | empty => exact ⟨[], by simp [evalL]⟩
        | insert x s hx ih =>
          obtain ⟨l, hl⟩ := ih; exact ⟨(k x, q x) :: l, by simp [evalL, hl, Finset.sum_insert hx]⟩
      obtain ⟨l, hl⟩ := hex_list
      refine ⟨evalL l, ⟨l, rfl⟩, ?_⟩
      have hterm (x : X) :
          ‖f x • ArensEellsSpace.molecule e x - (q x : ℝ) • mol (k x)‖ <
            |f x| * (ε / (4 * M)) + ε / (4 * (N : ℝ)) := by
        have hde_pos : 0 < dist x e + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
        have hde : dist (a (k x)) e < dist x e + 1 := by
          have hkx : dist (a (k x)) x < 1 := by
            rw [dist_comm]; exact (hk x).trans_le (min_le_left _ _)
          linarith [dist_triangle (a (k x)) x e]
        have hp1 : |f x| * dist x (a (k x)) ≤ |f x| * (ε / (4 * M)) :=
          mul_le_mul_of_nonneg_left ((hk x).trans_le (min_le_right _ _)).le (abs_nonneg _)
        have hp2 : |f x - (q x : ℝ)| * dist (a (k x)) e < ε / (4 * (N : ℝ)) := by
          have hq' : |f x - (q x : ℝ)| < ε / (4 * (N : ℝ) * (dist x e + 1)) := by
            simpa [abs_sub_comm] using hq x
          calc |f x - (q x : ℝ)| * dist (a (k x)) e
              ≤ |f x - (q x : ℝ)| * (dist x e + 1) :=
                mul_le_mul_of_nonneg_left hde.le (abs_nonneg _)
            _ < (ε / (4 * (N : ℝ) * (dist x e + 1))) * (dist x e + 1) :=
                mul_lt_mul_of_pos_right hq' hde_pos
            _ = ε / (4 * (N : ℝ)) := by field_simp [hN_pos.ne', hde_pos.ne']
        have hdec : f x • ArensEellsSpace.molecule e x - (q x : ℝ) • mol (k x) =
            f x • (ArensEellsSpace.molecule e x - mol (k x)) +
              (f x - (q x : ℝ)) • mol (k x) := by rw [smul_sub, sub_smul]; abel
        calc ‖f x • ArensEellsSpace.molecule e x - (q x : ℝ) • mol (k x)‖
            ≤ ‖f x • (ArensEellsSpace.molecule e x - mol (k x))‖ +
                ‖(f x - (q x : ℝ)) • mol (k x)‖ := by rw [hdec]; exact norm_add_le _ _
          _ = |f x| * dist x (a (k x)) + |f x - (q x : ℝ)| * dist (a (k x)) e := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  ArensEellsSpace.norm_molecule_sub_molecule, ArensEellsSpace.norm_molecule]
          _ < |f x| * (ε / (4 * M)) + ε / (4 * (N : ℝ)) := by linarith
      have hy_dist :
          dist (f.sum fun x c ↦ c • ArensEellsSpace.molecule e x) (evalL l) < ε / 2 := by
        rw [dist_eq_norm, Finsupp.sum, hl, ← Finset.sum_sub_distrib]
        calc ‖∑ x ∈ f.support,
                (f x • ArensEellsSpace.molecule e x - (q x : ℝ) • mol (k x))‖
            ≤ ∑ x ∈ f.support, ‖f x • ArensEellsSpace.molecule e x - (q x : ℝ) • mol (k x)‖ :=
              norm_sum_le _ _
          _ < ∑ x ∈ f.support, (|f x| * (ε / (4 * M)) + ε / (4 * (N : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.2 hsupp_ne)
                fun x _ ↦ hterm x
          _ = (∑ x ∈ f.support, |f x|) * (ε / (4 * M)) + (N : ℝ) * (ε / (4 * (N : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
          _ ≤ M * (ε / (4 * M)) + ε / 4 := by
              have h1 : (∑ x ∈ f.support, |f x|) * (ε / (4 * M)) ≤ M * (ε / (4 * M)) := by
                gcongr; dsimp [M]; linarith
              have h2 : (N : ℝ) * (ε / (4 * (N : ℝ))) = ε / 4 := by field_simp [hN_pos.ne']
              linarith
          _ = ε / 2 := by field_simp [hM_pos.ne']; ring
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add hzy hy_dist).trans_eq (add_halves ε))

end CompletionAndSeparability

/-- Canonical dense isometric linear embedding `KRSpace X →ₗᵢ[ℝ] ArensEellsSpace X` extending
the identity on finitely supported zero-mass signed measures. -/
def krToArensEells (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : KRSpace X →ₗᵢ[ℝ] ArensEellsSpace X :=
  let clm : KRSpace X →L[ℝ] ArensEellsSpace X :=
    (UniformSpace.Completion.toComplₗᵢ :
      ZeroMassSignedMeasure X →ₗᵢ[ℝ] ArensEellsSpace X).toContinuousLinearMap.extend
      (zeroMassToKR (X := X)).toContinuousLinearMap
  { toLinearMap := clm.toLinearMap
    norm_map' := fun μ ↦ by
      refine DenseRange.induction_on dense_finSupp_krSpace μ
        (isClosed_eq (continuous_norm.comp clm.continuous) continuous_norm) fun ν ↦ ?_
      change ‖clm (zeroMassToKR ν)‖ = ‖zeroMassToKR ν‖
      rw [show clm (zeroMassToKR ν) = (ν : ArensEellsSpace X) from
        ContinuousLinearMap.extend_eq _ dense_finSupp_krSpace
          zeroMassToKR.isometry.isUniformInducing ν]; simp }

section KrToArensEells
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem krToArensEells_def (μ : KRSpace X) :
    krToArensEells X μ = ((UniformSpace.Completion.toComplₗᵢ :
      ZeroMassSignedMeasure X →ₗᵢ[ℝ] ArensEellsSpace X).toContinuousLinearMap.extend
        (zeroMassToKR (X := X)).toContinuousLinearMap) μ := by rw [krToArensEells]; rfl
@[simp] theorem krToArensEells_zeroMassToKR (ν : ZeroMassSignedMeasure X) :
    krToArensEells X (zeroMassToKR ν) = (ν : ArensEellsSpace X) := by
  rw [krToArensEells_def]
  exact ContinuousLinearMap.extend_eq _ dense_finSupp_krSpace
    zeroMassToKR.isometry.isUniformInducing ν
@[simp] theorem krToArensEells_pDiffKR_dirac (x e : X) :
    krToArensEells X (pDiffKR (diracDeltaOne x) (diracDeltaOne e)) =
      ArensEellsSpace.molecule e x := by
  rw [← zeroMassToKR_ofSub_dirac, krToArensEells_zeroMassToKR, ArensEellsSpace.molecule_def]
theorem krToArensEells_denseRange : DenseRange (krToArensEells X) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨ν, rfl⟩; exact ⟨zeroMassToKR ν, krToArensEells_zeroMassToKR ν⟩
theorem arensEellsDualEquiv_symm_krToArensEells (e : X) (f : LipZero X e) (μ : KRSpace X) :
    (arensEellsDualEquiv X e).symm f (krToArensEells X μ) = krIntegral μ f := by
  have hcont_rhs : Continuous fun μ : KRSpace X ↦ krIntegral μ f := by
    refine LipschitzWith.continuous (K := ‖f‖₊) (LipschitzWith.of_dist_le_mul fun μ η ↦ ?_)
    rw [Real.dist_eq, dist_eq_norm, ← krIntegral_sub_lipZero μ η f, coe_nnNorm]
    exact abs_krIntegral_lipZero_le_norm (μ - η) f
  refine DenseRange.induction_on dense_finSupp_krSpace μ
    (isClosed_eq (((arensEellsDualEquiv X e).symm f).continuous.comp
      (krToArensEells X).continuous) hcont_rhs) fun ν ↦ ?_
  rw [krToArensEells_zeroMassToKR, arensEellsDualEquiv_symm_apply_coe,
    krIntegral_zeroMassToKR ν f.lipschitzWith_lipschitzConst]

end KrToArensEells

/-! ### 5. Theorem 2.3 (`duality`, `main.tex:447-453`) -/

section DualityHelpers
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
private theorem krToArensEells_clm_denseRange :
    DenseRange (krToArensEells X).toContinuousLinearMap := krToArensEells_denseRange
private theorem extend_krToArensEells_apply (Φ : StrongDual ℝ (KRSpace X)) (μ : KRSpace X) :
    Φ.extend (krToArensEells X).toContinuousLinearMap (krToArensEells X μ) = Φ μ :=
  ContinuousLinearMap.extend_eq _ krToArensEells_clm_denseRange
    (krToArensEells X).isometry.isUniformInducing μ
private theorem norm_comp_krToArensEells (Ψ : StrongDual ℝ (ArensEellsSpace X)) :
    ‖Ψ.comp (krToArensEells X).toContinuousLinearMap‖ = ‖Ψ‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ψ) fun μ ↦ ?_
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map] using Ψ.le_opNorm (krToArensEells X μ)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦
      DenseRange.induction_on krToArensEells_denseRange z
        (isClosed_le (by fun_prop) (by fun_prop)) fun μ ↦ ?_
    calc ‖Ψ (krToArensEells X μ)‖
        ≤ ‖Ψ.comp (krToArensEells X).toContinuousLinearMap‖ * ‖μ‖ :=
          (Ψ.comp (krToArensEells X).toContinuousLinearMap).le_opNorm μ
      _ = ‖Ψ.comp (krToArensEells X).toContinuousLinearMap‖ * ‖krToArensEells X μ‖ := by
          rw [(krToArensEells X).norm_map]

end DualityHelpers

/-- Isometric identification `StrongDual ℝ (KRSpace X) ≃ₗᵢ[ℝ] StrongDual ℝ (ArensEellsSpace X)`
via unique extension across the dense isometric embedding `krToArensEells X`. -/
def dualEquivArensEells (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    StrongDual ℝ (KRSpace X) ≃ₗᵢ[ℝ] StrongDual ℝ (ArensEellsSpace X) where
  toFun Φ := Φ.extend (krToArensEells X).toContinuousLinearMap
  invFun Ψ := Ψ.comp (krToArensEells X).toContinuousLinearMap
  map_add' Φ₁ Φ₂ :=
    ContinuousLinearMap.extend_unique (e := (krToArensEells X).toContinuousLinearMap)
      (Φ₁ + Φ₂) krToArensEells_clm_denseRange (krToArensEells X).isometry.isUniformInducing _
      (by ext μ; simp [extend_krToArensEells_apply])
  map_smul' c Φ :=
    ContinuousLinearMap.extend_unique (e := (krToArensEells X).toContinuousLinearMap)
      (c • Φ) krToArensEells_clm_denseRange (krToArensEells X).isometry.isUniformInducing _
      (by ext μ; simp [extend_krToArensEells_apply])
  left_inv Φ := by ext μ; exact extend_krToArensEells_apply Φ μ
  right_inv Ψ :=
    ContinuousLinearMap.extend_unique (e := (krToArensEells X).toContinuousLinearMap)
      _ krToArensEells_clm_denseRange (krToArensEells X).isometry.isUniformInducing Ψ rfl
  norm_map' Φ := by
    set Ψ := Φ.extend (krToArensEells X).toContinuousLinearMap
    have hcomp : Ψ.comp (krToArensEells X).toContinuousLinearMap = Φ := by
      ext μ; exact extend_krToArensEells_apply Φ μ
    change ‖Ψ‖ = ‖Φ‖; rw [← norm_comp_krToArensEells Ψ, hcomp]

section DualityTheorem
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
@[simp] theorem dualEquivArensEells_apply_krToArensEells (Φ : StrongDual ℝ (KRSpace X))
    (μ : KRSpace X) : dualEquivArensEells X Φ (krToArensEells X μ) = Φ μ := by
  rw [dualEquivArensEells]; exact extend_krToArensEells_apply Φ μ

/-- **Kantorovich–Rubinstein dual identification**: for any separable pointed Borel metric space
`(X, e)`, the continuous dual of `KRSpace X` is isometrically linearly isomorphic to
`OptimalTransport.LipZero X e`. -/
def krDualEquiv (e : X) : StrongDual ℝ (KRSpace X) ≃ₗᵢ[ℝ] LipZero X e :=
  (dualEquivArensEells X).trans (arensEellsDualEquiv X e)
theorem krDualEquiv_def (e : X) (Φ : StrongDual ℝ (KRSpace X)) :
    krDualEquiv e Φ = arensEellsDualEquiv X e (dualEquivArensEells X Φ) := by
  rw [krDualEquiv]; rfl
@[simp] theorem krDualEquiv_apply (e : X) (Φ : StrongDual ℝ (KRSpace X)) (x : X) :
    krDualEquiv e Φ x = Φ (pDiffKR (diracDeltaOne x) (diracDeltaOne e)) := by
  rw [krDualEquiv_def, arensEellsDualEquiv_apply, ← krToArensEells_pDiffKR_dirac x e,
    dualEquivArensEells_apply_krToArensEells]
@[simp] theorem krDualEquiv_symm_apply (e : X) (f : LipZero X e) (μ : KRSpace X) :
    (krDualEquiv e).symm f μ = krIntegral μ f := arensEellsDualEquiv_symm_krToArensEells e f μ
theorem krDualEquiv_symm_apply_pDiffKR (e : X) (f : LipZero X e)
    (p q : WassersteinSpace 1 X) :
    (krDualEquiv e).symm f (pDiffKR p q) =
      ∫ x, f x ∂(deltaOneMeasure p) - ∫ x, f x ∂(deltaOneMeasure q) := by
  rw [krDualEquiv_symm_apply, krIntegral_pDiffKR_lipZero]
theorem exists_lipZero_of_strongDual (e : X) (Φ : StrongDual ℝ (KRSpace X)) :
    ∃ f : LipZero X e, ‖f‖ = ‖Φ‖ ∧ ∀ μ : KRSpace X, Φ μ = krIntegral μ f := by
  refine ⟨krDualEquiv e Φ, (krDualEquiv e).norm_map Φ, fun μ ↦ ?_⟩
  rw [← krDualEquiv_symm_apply e (krDualEquiv e Φ) μ, (krDualEquiv e).symm_apply_apply]

end DualityTheorem

/-! ### 6. Weak* topology vs pointwise convergence on `LipZero X e` (`main.tex:455-460`) -/

section WeakStarPointwise
variable {X : Type*} [MetricSpace X]

/-- Canonical linear identification between `OptimalTransport.LipZero X e` and the weak* dual
`WeakDual ℝ (OptimalTransport.ArensEellsSpace X)` via `arensEellsDualEquiv`. -/
def lipZeroToWeakDual (e : X) : LipZero X e ≃ₗ[ℝ] WeakDual ℝ (ArensEellsSpace X) :=
  ((arensEellsDualEquiv X e).symm.toLinearEquiv).trans StrongDual.toWeakDual
theorem lipZeroToWeakDual_def (e : X) (f : LipZero X e) :
    lipZeroToWeakDual e f = StrongDual.toWeakDual ((arensEellsDualEquiv X e).symm f) := by
  rw [lipZeroToWeakDual]; rfl
@[simp] theorem lipZeroToWeakDual_apply (e : X) (f : LipZero X e) (z : ArensEellsSpace X) :
    lipZeroToWeakDual e f z = (arensEellsDualEquiv X e).symm f z := by
  rw [lipZeroToWeakDual_def]; rfl
theorem lipZeroToWeakDual_apply_molecule (e : X) (f : LipZero X e) (x : X) :
    lipZeroToWeakDual e f (ArensEellsSpace.molecule e x) = f x := by
  simp [lipZeroToWeakDual_apply]
@[simp] theorem lipZeroToWeakDual_symm_apply (e : X) (Ψ : WeakDual ℝ (ArensEellsSpace X))
    (x : X) : (lipZeroToWeakDual e).symm Ψ x = Ψ (ArensEellsSpace.molecule e x) := by
  rw [lipZeroToWeakDual]
  change (arensEellsDualEquiv X e (WeakDual.toStrongDual Ψ)) x = _
  rw [arensEellsDualEquiv_apply]; rfl
private theorem lipZeroToWeakDual_mem_closedBall (e : X) {R : ℝ} {f : LipZero X e}
    (hf : ‖f‖ ≤ R) :
    lipZeroToWeakDual e f ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (ArensEellsSpace X)) R := by
  simpa [lipZeroToWeakDual_def, Metric.mem_closedBall, dist_zero_right] using hf
theorem lipZeroToWeakDual_image_closedBall (e : X) (f₀ : LipZero X e) (r : ℝ) :
    lipZeroToWeakDual e '' Metric.closedBall f₀ r =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall ((arensEellsDualEquiv X e).symm f₀) r := by
  ext Ψ; constructor
  · rintro ⟨f, hf, rfl⟩
    simpa [lipZeroToWeakDual_def, Metric.mem_closedBall, dist_eq_norm, ← map_sub] using hf
  · intro hΨ
    refine ⟨(lipZeroToWeakDual e).symm Ψ, ?_, (lipZeroToWeakDual e).apply_symm_apply Ψ⟩
    change dist (arensEellsDualEquiv X e (WeakDual.toStrongDual Ψ)) f₀ ≤ r
    rw [← (arensEellsDualEquiv X e).symm.isometry.dist_eq,
      (arensEellsDualEquiv X e).symm_apply_apply]; exact hΨ

/-- On any norm-bounded family in `OptimalTransport.LipZero X e`, weak* convergence (via
`lipZeroToWeakDual e`) is equivalent to pointwise convergence on `X`. -/
theorem tendsto_lipZeroToWeakDual_iff_forall_tendsto {ι : Type*} {L : Filter ι} (e : X)
    {f : ι → LipZero X e} {g : LipZero X e} {R : ℝ}
    (hf_bdd : ∀ᶠ i in L, ‖f i‖ ≤ R) (hg_bdd : ‖g‖ ≤ R) :
    Tendsto (fun i ↦ lipZeroToWeakDual e (f i)) L (𝓝 (lipZeroToWeakDual e g)) ↔
      ∀ x : X, Tendsto (fun i ↦ f i x) L (𝓝 (g x)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  have htop (Ψ : WeakDual ℝ (ArensEellsSpace X)) (z : ArensEellsSpace X) :
      topDualPairing ℝ (ArensEellsSpace X) Ψ z = Ψ z := rfl
  let φ := (arensEellsDualEquiv X e).symm
  constructor
  · intro h x; simpa only [htop, lipZeroToWeakDual_apply_molecule] using
      h (ArensEellsSpace.molecule e x)
  · intro hpt z
    simp only [htop, lipZeroToWeakDual_apply]; rw [Metric.tendsto_nhds]; intro ε hε
    have hz_cl : z ∈ closure (Submodule.span ℝ (Set.range (ArensEellsSpace.molecule e)) :
        Set (ArensEellsSpace X)) := by
      rw [(ArensEellsSpace.dense_span_range_molecule e).closure_eq]; trivial
    let M : ℝ := max R 0 + 1
    have hM_pos : 0 < M := by positivity
    have hRM : R ≤ M := (le_max_left R 0).trans (by linarith)
    obtain ⟨y, hy_span, hzy⟩ :=
      Metric.mem_closure_iff.1 hz_cl (ε / (3 * M)) (div_pos hε (by positivity))
    have hlin (h : LipZero X e) (hb : ‖h‖ ≤ R) : |φ h z - φ h y| < ε / 3 := by
      have h1 : |φ h z - φ h y| ≤ ‖h‖ * dist z y := by
        rw [← map_sub, ← Real.norm_eq_abs]
        exact ((φ h).le_opNorm (z - y)).trans_eq (by rw [φ.norm_map, ← dist_eq_norm])
      calc |φ h z - φ h y| ≤ ‖h‖ * dist z y := h1
        _ ≤ M * dist z y := mul_le_mul_of_nonneg_right (hb.trans hRM) dist_nonneg
        _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hzy hM_pos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    have hy_tend : Tendsto (fun i ↦ φ (f i) y) L (𝓝 (φ g y)) := by
      refine Submodule.span_induction (p := fun w _ ↦
        Tendsto (fun i ↦ φ (f i) w) L (𝓝 (φ g w))) ?_
        (by simp only [map_zero]; exact tendsto_const_nhds)
        (fun u v _ _ hu hv ↦ by simp only [map_add]; exact hu.add hv)
        (fun c u _ hu ↦ by simp only [map_smul, smul_eq_mul]; exact hu.const_mul c) hy_span
      rintro _ ⟨x, rfl⟩
      simpa only [φ, arensEellsDualEquiv_symm_apply_molecule] using hpt x
    filter_upwards [hf_bdd, (Metric.tendsto_nhds.1 hy_tend) (ε / 3) (by positivity)] with
      i hi_b hi
    rw [Real.dist_eq] at hi ⊢
    have hg_err : |φ g y - φ g z| < ε / 3 := by simpa [abs_sub_comm] using hlin g hg_bdd
    calc |φ (f i) z - φ g z|
        = |(φ (f i) z - φ (f i) y) + (φ (f i) y - φ g y) + (φ g y - φ g z)| := by ring_nf
      _ ≤ |φ (f i) z - φ (f i) y| + |φ (f i) y - φ g y| + |φ g y - φ g z| := by
          linarith [abs_add_le ((φ (f i) z - φ (f i) y) + (φ (f i) y - φ g y)) (φ g y - φ g z),
            abs_add_le (φ (f i) z - φ (f i) y) (φ (f i) y - φ g y)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hlin (f i) hi_b]
      _ = ε := by ring

/-- On any norm-bounded subset `B ⊆ LipZero X e`, the subspace weak* topology (induced via
`lipZeroToWeakDual e`) equals the topology of pointwise convergence. -/
theorem induced_lipZeroToWeakDual_eq_induced_eval_on_isBounded (e : X) {B : Set (LipZero X e)}
    (hB : Bornology.IsBounded B) :
    TopologicalSpace.induced (fun f : B ↦ lipZeroToWeakDual e f.1) inferInstance =
      TopologicalSpace.induced (fun f : B ↦ (fun x : X ↦ f.1 x)) inferInstance := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipZero X e)).1 hB
  have hB_norm : ∀ f : B, ‖f.1‖ ≤ R := fun f ↦ by simpa [dist_zero_right] using hR f.2
  refine TopologicalSpace.ext_nhds fun g ↦ le_antisymm ?_ ?_
  · rw [nhds_induced, nhds_induced, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
    exact (tendsto_lipZeroToWeakDual_iff_forall_tendsto e (.of_forall hB_norm) (hB_norm g)).1
      Filter.tendsto_comap
  · rw [nhds_induced, nhds_induced, ← Filter.tendsto_iff_comap]
    exact (tendsto_lipZeroToWeakDual_iff_forall_tendsto e (.of_forall hB_norm) (hB_norm g)).2
      (tendsto_pi_nhds.1 Filter.tendsto_comap)

/-- On a compact metric space `X`, bounded weak* convergence on `LipZero X e` agrees with
uniform convergence on `X`. -/
theorem tendsto_uniformly_iff_tendsto_lipZeroToWeakDual [CompactSpace X] {ι : Type*}
    {L : Filter ι} (e : X) {f : ι → LipZero X e} {g : LipZero X e} {R : ℝ}
    (hf_bdd : ∀ᶠ i in L, ‖f i‖ ≤ R) (hg_bdd : ‖g‖ ≤ R) :
    (∀ ε > 0, ∀ᶠ i in L, ∀ x : X, |f i x - g x| < ε) ↔
      Tendsto (fun i ↦ lipZeroToWeakDual e (f i)) L (𝓝 (lipZeroToWeakDual e g)) := by
  rw [tendsto_lipZeroToWeakDual_iff_forall_tendsto e hf_bdd hg_bdd]
  refine ⟨fun h x ↦ Metric.tendsto_nhds.2 fun ε hε ↦ (h ε hε).mono fun i hi ↦ hi x,
    fun hpt ε hε ↦ ?_⟩
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hRM : R ≤ M := (le_max_left R 0).trans (by linarith)
  set δ : ℝ := ε / (3 * M)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun c : X ↦ Metric.ball c δ)
    (fun _ ↦ Metric.isOpen_ball) fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hδ_pos⟩
  have hpt_s : ∀ᶠ i in L, ∀ c ∈ s, |f i c - g c| < ε / 3 := by
    rw [Filter.eventually_all_finset]
    exact fun c _ ↦ (Metric.tendsto_nhds.1 (hpt c)) (ε / 3) (by positivity)
  filter_upwards [hf_bdd, hpt_s] with i hi_bdd hi_s x
  obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  rw [Metric.mem_ball] at hxc
  have h_lip (h : LipZero X e) (hb : ‖h‖ ≤ R) (u v : X) (huv : dist u v < δ) :
      |h u - h v| < ε / 3 :=
    calc |h u - h v| ≤ h.lipschitzConst * dist u v :=
          LipZero.abs_sub_le_lipschitzConst_mul_dist h u v
      _ ≤ M * dist u v := mul_le_mul_of_nonneg_right (hb.trans hRM) dist_nonneg
      _ < M * δ := mul_lt_mul_of_pos_left huv hM_pos
      _ = ε / 3 := by dsimp [δ]; field_simp [hM_pos.ne']
  calc |f i x - g x|
      = |(f i x - f i c) + (f i c - g c) + (g c - g x)| := by ring_nf
    _ ≤ |f i x - f i c| + |f i c - g c| + |g c - g x| := by
        linarith [abs_add_le ((f i x - f i c) + (f i c - g c)) (g c - g x),
          abs_add_le (f i x - f i c) (f i c - g c)]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        linarith [h_lip (f i) hi_bdd x c hxc, hi_s c hcs, h_lip g hg_bdd c x (by rwa [dist_comm])]
    _ = ε := by ring

/-- Bounded weak* convergence in `LipZero X e` also coincides with pointwise convergence against
`KRSpace X` functionals when `X` is separable Borel. -/
theorem tendsto_krIntegral_iff_forall_tendsto [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} {L : Filter ι} (e : X)
    {f : ι → LipZero X e} {g : LipZero X e} {R : ℝ}
    (hf_bdd : ∀ᶠ i in L, ‖f i‖ ≤ R) (hg_bdd : ‖g‖ ≤ R) :
    (∀ μ : KRSpace X, Tendsto (fun i ↦ krIntegral μ (f i)) L (𝓝 (krIntegral μ g))) ↔
      ∀ x : X, Tendsto (fun i ↦ f i x) L (𝓝 (g x)) := by
  constructor
  · intro h x; simpa only [krIntegral_pDiffKR_lipZero, integral_diracDeltaOne,
      LipZero.apply_basepoint, sub_zero] using h (pDiffKR (diracDeltaOne x) (diracDeltaOne e))
  · intro hpt μ
    have hweak := (tendsto_lipZeroToWeakDual_iff_forall_tendsto e hf_bdd hg_bdd).2 hpt
    have h_ae := (tendsto_iff_forall_eval_tendsto_topDualPairing.1 hweak) (krToArensEells X μ)
    have htop (Ψ : WeakDual ℝ (ArensEellsSpace X)) (z : ArensEellsSpace X) :
        topDualPairing ℝ (ArensEellsSpace X) Ψ z = Ψ z := rfl
    simpa only [htop, lipZeroToWeakDual_apply, arensEellsDualEquiv_symm_krToArensEells] using h_ae

/-- Closed norm balls in `OptimalTransport.LipZero X e` are weak*-compact (Banach–Alaoglu). -/
theorem isCompact_closedBall_lipZero (e : X) (f₀ : LipZero X e) (r : ℝ) :
    IsCompact (lipZeroToWeakDual e '' Metric.closedBall f₀ r) := by
  rw [lipZeroToWeakDual_image_closedBall]
  exact WeakDual.isCompact_closedBall ((arensEellsDualEquiv X e).symm f₀) r

/-- Any norm-bounded weak*-closed subset of `OptimalTransport.LipZero X e` is weak*-compact. -/
theorem isCompact_of_isBounded_of_isClosed_weakDual (e : X) {K : Set (LipZero X e)}
    (hb : Bornology.IsBounded K) (hc : IsClosed (lipZeroToWeakDual e '' K)) :
    IsCompact (lipZeroToWeakDual e '' K) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipZero X e)).1 hb
  refine WeakDual.isCompact_of_bounded_of_closed
    ((WeakDual.isBounded_closedBall 0 R).subset ?_) hc
  rintro _ ⟨f, hf, rfl⟩
  exact lipZeroToWeakDual_mem_closedBall e (by simpa [dist_zero_right] using hR hf)

/-- When `X` is separable, every norm-bounded weak*-closed subset of `LipZero X e` is metrizable
in the relative weak* topology. -/
theorem metrizableSpace_of_isBounded_of_isClosed_weakDual [SecondCountableTopology X] (e : X)
    {K : Set (LipZero X e)} (hb : Bornology.IsBounded K)
    (hc : IsClosed (lipZeroToWeakDual e '' K)) :
    TopologicalSpace.MetrizableSpace (lipZeroToWeakDual e '' K) := by
  have : TopologicalSpace.SeparableSpace (ArensEellsSpace X) := separableSpace_arensEellsSpace
  exact WeakDual.metrizable_of_isCompact ℝ (ArensEellsSpace X) _
    (isCompact_of_isBounded_of_isClosed_weakDual e hb hc)

/-- Explicit `MetricSpace` on any norm-bounded subset of `LipZero X e` (for separable `X`),
inducing the relative weak* topology (`WeakDual.metricSpaceOfDenseSeq`). -/
@[expose, instance_reducible]
noncomputable def metricSpaceOfWeakStarCompact [SecondCountableTopology X] (e : X)
    {K : Set (LipZero X e)} (R : ℝ) (hb : ∀ f ∈ K, ‖f‖ ≤ R) :
    MetricSpace (lipZeroToWeakDual e '' K) := by
  have : TopologicalSpace.SeparableSpace (ArensEellsSpace X) := separableSpace_arensEellsSpace
  have : Nonempty (Metric.closedBall (0 : ArensEellsSpace X) 1) := ⟨⟨0, by simp⟩⟩
  let B : Set (WeakDual ℝ (ArensEellsSpace X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (ArensEellsSpace X)) R
  let ballM : MetricSpace B := WeakDual.metricSpaceOfDenseSeq
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (ArensEellsSpace X)) R)
    (denseRange_denseSeq (Metric.closedBall (0 : ArensEellsSpace X) 1))
  have htop : ballM.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace B) :=
    WeakDual.metricSpaceOfDenseSeq_toTopologicalSpace _ _
  let ballM' : MetricSpace B := ballM.replaceTopology htop.symm
  let incl : (lipZeroToWeakDual e '' K) → B := fun ⟨Ψ, hΨ⟩ ↦ ⟨Ψ, by
    rcases hΨ with ⟨f, hf, rfl⟩; exact lipZeroToWeakDual_mem_closedBall e (hb f hf)⟩
  have hEmb : Topology.IsEmbedding incl :=
    Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  exact @Topology.IsEmbedding.comapMetricSpace _ _ inferInstance ballM' incl hEmb
theorem metricSpaceOfWeakStarCompact_toTopologicalSpace [SecondCountableTopology X] (e : X)
    {K : Set (LipZero X e)} (R : ℝ) (hb : ∀ f ∈ K, ‖f‖ ≤ R) :
    (metricSpaceOfWeakStarCompact e R hb).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (lipZeroToWeakDual e '' K)) := by
  rw [metricSpaceOfWeakStarCompact]; rfl

/-- When `X` is separable, every norm-bounded weak*-closed subset of `LipZero X e` is separable
in the relative weak* topology. -/
theorem separableSpace_of_isBounded_of_isClosed_weakDual [SecondCountableTopology X] (e : X)
    {K : Set (LipZero X e)} (hb : Bornology.IsBounded K)
    (hc : IsClosed (lipZeroToWeakDual e '' K)) :
    TopologicalSpace.SeparableSpace (lipZeroToWeakDual e '' K) := by
  have : CompactSpace (lipZeroToWeakDual e '' K) :=
    isCompact_iff_compactSpace.1 (isCompact_of_isBounded_of_isClosed_weakDual e hb hc)
  have : TopologicalSpace.MetrizableSpace (lipZeroToWeakDual e '' K) :=
    metrizableSpace_of_isBounded_of_isClosed_weakDual e hb hc
  let _ : MetricSpace (lipZeroToWeakDual e '' K) := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

/-- When `X` is separable, every norm-bounded weak*-closed subset of `LipZero X e` is
sequentially compact in the weak* topology. -/
theorem isSeqCompact_of_isBounded_of_isClosed_weakDual [SecondCountableTopology X] (e : X)
    {K : Set (LipZero X e)} (hb : Bornology.IsBounded K)
    (hc : IsClosed (lipZeroToWeakDual e '' K)) : IsSeqCompact (lipZeroToWeakDual e '' K) := by
  have : TopologicalSpace.SeparableSpace (ArensEellsSpace X) := separableSpace_arensEellsSpace
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : LipZero X e)).1 hb
  refine WeakDual.isSeqCompact_of_isBounded_of_isClosed ℝ (ArensEellsSpace X)
    ((WeakDual.isBounded_closedBall 0 R).subset ?_) hc
  rintro _ ⟨f, hf, rfl⟩
  exact lipZeroToWeakDual_mem_closedBall e (by simpa [dist_zero_right] using hR hf)
theorem metrizableSpace_closedBall_lipZero [SecondCountableTopology X] (e : X) (f₀ : LipZero X e)
    (r : ℝ) : TopologicalSpace.MetrizableSpace (lipZeroToWeakDual e '' Metric.closedBall f₀ r) :=
  metrizableSpace_of_isBounded_of_isClosed_weakDual e Metric.isBounded_closedBall (by
    rw [lipZeroToWeakDual_image_closedBall]; exact WeakDual.isClosed_closedBall _ _)
theorem separableSpace_closedBall_lipZero [SecondCountableTopology X] (e : X) (f₀ : LipZero X e)
    (r : ℝ) : TopologicalSpace.SeparableSpace (lipZeroToWeakDual e '' Metric.closedBall f₀ r) :=
  separableSpace_of_isBounded_of_isClosed_weakDual e Metric.isBounded_closedBall (by
    rw [lipZeroToWeakDual_image_closedBall]; exact WeakDual.isClosed_closedBall _ _)
theorem isSeqCompact_closedBall_lipZero [SecondCountableTopology X] (e : X) (f₀ : LipZero X e)
    (r : ℝ) : IsSeqCompact (lipZeroToWeakDual e '' Metric.closedBall f₀ r) := by
  have : TopologicalSpace.SeparableSpace (ArensEellsSpace X) := separableSpace_arensEellsSpace
  rw [lipZeroToWeakDual_image_closedBall]
  exact WeakDual.isSeqCompact_closedBall ℝ (ArensEellsSpace X) _ _

end WeakStarPointwise
attribute [nolint defsWithUnderscore]
  KRSpace.instAdd KRSpace.instAddCommGroup KRSpace.instModule KRSpace.instNeg
  KRSpace.instNormedAddCommGroup KRSpace.instNormedSpace KRSpace.instSMul KRSpace.instSub
  KRSpace.instZero KRSpace.toSignedMeasure dualEquivArensEells krDualEquiv krIntegral krNorm
  krToArensEells lipZeroToWeakDual metricSpaceOfWeakStarCompact pDiffKR zeroMassToKR

end Papers.arxiv_2104_11205
