module

public import PaperLib.MeasureTheory.Measure.SignedStieltjesIBP
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2112_14189.Semimartingale

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 4 Foundation: Class `𝒞`, Stieltjes Pairing, and Stochastic IBP Bridge

Foundational definitions and stochastic integration-by-parts infrastructure for Section 4 of
`arXiv:2112.14189v1` (`main.tex`, lines 676–749):

1. **Path restriction and non-anticipative functionals**:
   `pathToIcc`, `IsNonAnticipativeIcc`, `IsContinuousNonAnticipativeIcc`.
2. **Finite-horizon Lebesgue–Stieltjes pairing**:
   `stieltjesPairingIcc` and `stieltjesPairingIccCLM` (`StrongDual ℝ C(Set.Icc (0 : ℝ) T, ℝ)`),
   together with linearity, norm bound, negation, non-anticipativity, and identification on
   continuous bounded-variation paths with `stieltjesProcessIntegral`.
3. **Class `𝒞` and kernel representation predicates**:
   `evalNonAnticipativeExp`, `IsInClassC`, `SolvesNonAnticipativeEq`,
   `IsKernelSolutionCondition`, `IsKernelSolutionRep`, and `kernelFunctional`.
4. **Stochastic integration-by-parts bridge (`stieltjesPairingIcc_localItoIntegral_ae_eq`)**:
   identifies `-stieltjesPairingIcc` on `hW.localItoIntegral H` with
   `hW.localItoIntegral (fun s ω ↦ K (s : ℝ) * H s ω) t` almost surely for every càdlàg
   bounded-variation kernel `K` vanishing on `[t, ∞)`.

## Main declarations

* `Papers.arxiv_2112_14189.pathToIcc`, `Papers.arxiv_2112_14189.IsNonAnticipativeIcc`,
  `Papers.arxiv_2112_14189.IsContinuousNonAnticipativeIcc`,
  `Papers.arxiv_2112_14189.stieltjesPairingIcc`,
  `Papers.arxiv_2112_14189.stieltjesPairingIccCLM`,
  `Papers.arxiv_2112_14189.evalNonAnticipativeExp`,
  `Papers.arxiv_2112_14189.IsInClassC`, `Papers.arxiv_2112_14189.SolvesNonAnticipativeEq`,
  `Papers.arxiv_2112_14189.IsKernelSolutionCondition`,
  `Papers.arxiv_2112_14189.IsKernelSolutionRep`,
  `Papers.arxiv_2112_14189.kernelFunctional`.
* `Papers.arxiv_2112_14189.brownianIntegrable_kernel_mul`,
  `Papers.arxiv_2112_14189.stieltjesPairingIcc_localItoIntegral_ae_eq`.

## Source correspondence

* `main.tex` (Section 4, lines 676–749):
  non-anticipative functionals (`678–681`), class `𝒞` (`683–686`), functional equation
  (`689–691`), and integration-by-parts kernel bridge (`693–700`, `721–735`).

## Formalization notes

None (formalization notes witnesses for Section 4 are recorded in
`Papers.arxiv_2112_14189.Section4`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-! ### Path restrictions, non-anticipative functionals, Stieltjes pairing, and class `𝒞` -/

section NonAnticipativeClassC

/-- Restrict a path `f : ℝ≥0 → ℝ` to `C(Set.Icc (0 : ℝ) T, ℝ)`, defaulting to `0` if not
continuous on `[0, T]`. -/
def pathToIcc (T : ℝ) (f : ℝ≥0 → ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) := by
  classical
  exact if h : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ f ⟨s.1, s.2.1⟩) then
    ⟨fun s ↦ f ⟨s.1, s.2.1⟩, h⟩
  else 0

theorem pathToIcc_def (T : ℝ) (f : ℝ≥0 → ℝ) :
    pathToIcc T f = by
      classical
      exact if h : Continuous (fun s : Set.Icc (0 : ℝ) T ↦ f ⟨s.1, s.2.1⟩) then
        ⟨fun s ↦ f ⟨s.1, s.2.1⟩, h⟩
      else 0 := rfl

@[simp]
theorem pathToIcc_of_continuous {T : ℝ} {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (s : Set.Icc (0 : ℝ) T) : pathToIcc T f s = f ⟨s.1, s.2.1⟩ := by
  classical
  have hc : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
    hf.comp (Continuous.subtype_mk continuous_subtype_val _)
  rw [pathToIcc_def, dite_eq_left hc]; rfl

@[simp]
theorem pathToIcc_zero (T : ℝ) : pathToIcc T 0 = 0 := by
  ext s; rw [pathToIcc_of_continuous continuous_zero]; rfl

theorem pathToIcc_congr_on {T : ℝ} {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ s : Set.Icc (0 : ℝ) T, f ⟨s.1, s.2.1⟩ = g ⟨s.1, s.2.1⟩) :
    pathToIcc T f = pathToIcc T g := by
  ext s; rw [pathToIcc_of_continuous hf, pathToIcc_of_continuous hg, hfg s]

theorem pathToIcc_add_of_continuous {T : ℝ} {f g : ℝ≥0 → ℝ} (hf : Continuous f)
    (hg : Continuous g) : pathToIcc T (f + g) = pathToIcc T f + pathToIcc T g := by
  ext s; rw [ContinuousMap.add_apply, pathToIcc_of_continuous (hf.add hg),
    pathToIcc_of_continuous hf, pathToIcc_of_continuous hg]; rfl

/-- A functional `h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ` is non-anticipative if `h t ω` depends
only on `{ω(s) | s ≤ t}` for every `t ∈ [0, T]`. -/
def IsNonAnticipativeIcc (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω ω' : C(Set.Icc (0 : ℝ) T, ℝ),
    (∀ s : Set.Icc (0 : ℝ) T, s.1 ≤ t → ω s = ω' s) → h t ω = h t ω'

theorem isNonAnticipativeIcc_def (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) :
    IsNonAnticipativeIcc T h =
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω ω' : C(Set.Icc (0 : ℝ) T, ℝ),
        (∀ s : Set.Icc (0 : ℝ) T, s.1 ≤ t → ω s = ω' s) → h t ω = h t ω' := rfl

@[simp, grind =]
theorem isNonAnticipativeIcc_iff {T : ℝ} {h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ} :
    IsNonAnticipativeIcc T h ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ω ω' : C(Set.Icc (0 : ℝ) T, ℝ),
        (∀ s : Set.Icc (0 : ℝ) T, s.1 ≤ t → ω s = ω' s) → h t ω = h t ω' := Iff.rfl

/-- Jointly continuous and non-anticipative functionals on `Set.Icc (0 : ℝ) T × C([0, T], ℝ)`. -/
def IsContinuousNonAnticipativeIcc (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) : Prop :=
  Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, ℝ) ↦ h p.1.1 p.2) ∧
    IsNonAnticipativeIcc T h

theorem isContinuousNonAnticipativeIcc_def (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ) :
    IsContinuousNonAnticipativeIcc T h =
      (Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, ℝ) ↦ h p.1.1 p.2) ∧
        IsNonAnticipativeIcc T h) := rfl

@[simp, grind =]
theorem isContinuousNonAnticipativeIcc_iff {T : ℝ} {h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ} :
    IsContinuousNonAnticipativeIcc T h ↔
      Continuous (fun p : Set.Icc (0 : ℝ) T × C(Set.Icc (0 : ℝ) T, ℝ) ↦ h p.1.1 p.2) ∧
        IsNonAnticipativeIcc T h := Iff.rfl

theorem IsContinuousNonAnticipativeIcc.continuous_eval_left {T : ℝ}
    {h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ} (hh : IsContinuousNonAnticipativeIcc T h)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : Continuous (h t) :=
  hh.1.comp (continuous_const.prodMk continuous_id :
    Continuous fun ω : C(Set.Icc (0 : ℝ) T, ℝ) ↦ ((⟨t, ht⟩ : Set.Icc (0 : ℝ) T), ω))

/-- Finite-horizon Lebesgue–Stieltjes pairing `ω(0) * K(0) + ∫_{(0, T]} ω(s) dK(s)`. -/
def stieltjesPairingIcc (T : ℝ) (hT : 0 ≤ T) (K : ℝ → ℝ)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) : ℝ :=
  ω ⟨0, left_mem_Icc.mpr hT⟩ * K 0 +
    ∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s ∂• (hK.vectorMeasureIcc hT)

theorem stieltjesPairingIcc_def (T : ℝ) (hT : 0 ≤ T) (K : ℝ → ℝ)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    stieltjesPairingIcc T hT K hK ω =
      ω ⟨0, left_mem_Icc.mpr hT⟩ * K 0 +
        ∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s
          ∂• (hK.vectorMeasureIcc hT) := rfl

private lemma vectorMeasureIcc_integrableOn_extend {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    (hK.vectorMeasureIcc hT).IntegrableOn (Function.extend Subtype.val ω 0)
      (Set.Ioc 0 T) := by
  have hcont : ContinuousOn (Function.extend Subtype.val ω 0) (Set.Icc 0 T) :=
    (ω.continuous.Icc_extend'.continuousOn).congr fun x hx ↦ by
      rw [Set.IccExtend_of_mem hT ω hx]; exact Subtype.val_injective.extend_apply ω 0 ⟨x, hx⟩
  rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    VectorMeasure.variation_restrict measurableSet_Ioc]
  exact (hcont.integrableOn_Icc (μ := (hK.vectorMeasureIcc hT).variation)).mono_set
    Ioc_subset_Icc_self

private lemma extend_apply_Ioc {T : ℝ} (ω : C(Set.Icc (0 : ℝ) T, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Ioc 0 T) :
    Function.extend Subtype.val ω 0 s = ω ⟨s, Ioc_subset_Icc_self hs⟩ :=
  Subtype.val_injective.extend_apply ω 0 ⟨s, Ioc_subset_Icc_self hs⟩

@[simp]
theorem stieltjesPairingIcc_zero (T : ℝ) (hT : 0 ≤ T) (K : ℝ → ℝ)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) :
    stieltjesPairingIcc T hT K hK 0 = 0 := by
  rw [stieltjesPairingIcc_def, ContinuousMap.zero_apply, zero_mul, zero_add]
  refine VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  rw [extend_apply_Ioc 0 hs]; rfl

theorem stieltjesPairingIcc_add {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω₁ ω₂ : C(Set.Icc (0 : ℝ) T, ℝ)) :
    stieltjesPairingIcc T hT K hK (ω₁ + ω₂) =
      stieltjesPairingIcc T hT K hK ω₁ + stieltjesPairingIcc T hT K hK ω₂ := by
  have heq : Set.EqOn (Function.extend Subtype.val (ω₁ + ω₂) 0)
      (fun s ↦ Function.extend Subtype.val ω₁ 0 s +
        Function.extend Subtype.val ω₂ 0 s) (Set.Ioc 0 T) := fun s hs ↦ by
    dsimp only; rw [extend_apply_Ioc (ω₁ + ω₂) hs, extend_apply_Ioc ω₁ hs, extend_apply_Ioc ω₂ hs]
    rfl
  rw [stieltjesPairingIcc_def, stieltjesPairingIcc_def, stieltjesPairingIcc_def,
    VectorMeasure.setIntegral_congr_fun heq,
    VectorMeasure.integral_fun_add (vectorMeasureIcc_integrableOn_extend hT hK ω₁)
      (vectorMeasureIcc_integrableOn_extend hT hK ω₂)]
  simp only [ContinuousMap.add_apply]; ring

theorem stieltjesPairingIcc_smul {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (c : ℝ) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    stieltjesPairingIcc T hT K hK (c • ω) = c * stieltjesPairingIcc T hT K hK ω := by
  have heq : Set.EqOn (Function.extend Subtype.val (c • ω) 0)
      (fun s ↦ c • Function.extend Subtype.val ω 0 s) (Set.Ioc 0 T) := fun s hs ↦ by
    dsimp only; rw [extend_apply_Ioc (c • ω) hs, extend_apply_Ioc ω hs]; rfl
  rw [stieltjesPairingIcc_def, stieltjesPairingIcc_def,
    VectorMeasure.setIntegral_congr_fun heq,
    VectorMeasure.integral_fun_smul_of_smul_left (fun r x y ↦ by simp [mul_assoc])]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

theorem stieltjesPairingIcc_abs_le {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    |stieltjesPairingIcc T hT K hK ω| ≤
      (|K 0| + (hK.vectorMeasureIcc hT).variation.real (Set.Ioc 0 T)) * ‖ω‖ := by
  let μ := hK.vectorMeasureIcc hT
  have hfin : IsFiniteMeasure (μ.variation.restrict (Set.Ioc 0 T)) := inferInstance
  have h1 : |ω ⟨0, left_mem_Icc.mpr hT⟩ * K 0| ≤ |K 0| * ‖ω‖ := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ω _)
      (abs_nonneg _)
  have hle := VectorMeasure.norm_setIntegral_le_of_norm_le_const_ae
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (μ := μ)
    (s := Set.Ioc 0 T) (C := ‖ω‖) (f := Function.extend Subtype.val ω 0)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦ by
      change ‖Function.extend Subtype.val ω 0 s‖ ≤ ‖ω‖
      rw [extend_apply_Ioc ω hs]; exact ContinuousMap.norm_coe_le_norm ω _))
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun _ ↦ by
        simp [ContinuousLinearMap.lsmul_apply]
  rw [Real.norm_eq_abs] at hle
  have h2 : |∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s ∂• μ| ≤
      μ.variation.real (Set.Ioc 0 T) * ‖ω‖ :=
    hle.trans (by calc ‖ω‖ * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ *
          μ.variation.real (Set.Ioc 0 T)
        ≤ ‖ω‖ * 1 * μ.variation.real (Set.Ioc 0 T) := by gcongr
      _ = μ.variation.real (Set.Ioc 0 T) * ‖ω‖ := by ring)
  calc |stieltjesPairingIcc T hT K hK ω|
      ≤ |ω ⟨0, left_mem_Icc.mpr hT⟩ * K 0| +
          |∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s ∂• μ| := abs_add_le _ _
    _ ≤ (|K 0| + μ.variation.real (Set.Ioc 0 T)) * ‖ω‖ := by linarith

/-- Continuous linear functional on `C(Set.Icc (0 : ℝ) T, ℝ)` induced by `stieltjesPairingIcc`. -/
def stieltjesPairingIccCLM (T : ℝ) (hT : 0 ≤ T) (K : ℝ → ℝ)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) : StrongDual ℝ C(Set.Icc (0 : ℝ) T, ℝ) :=
  LinearMap.mkContinuous
    { toFun := stieltjesPairingIcc T hT K hK
      map_add' := stieltjesPairingIcc_add hT hK
      map_smul' := fun c ω ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using
        stieltjesPairingIcc_smul hT hK c ω }
    (|K 0| + (hK.vectorMeasureIcc hT).variation.real (Set.Ioc 0 T))
    (fun ω ↦ by rw [Real.norm_eq_abs]; exact stieltjesPairingIcc_abs_le hT hK ω)

@[simp]
theorem stieltjesPairingIccCLM_apply (T : ℝ) (hT : 0 ≤ T) (K : ℝ → ℝ)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    stieltjesPairingIccCLM T hT K hK ω = stieltjesPairingIcc T hT K hK ω := rfl

theorem stieltjesPairingIcc_neg_left {T : ℝ} (hT : 0 ≤ T) {K : ℝ → ℝ}
    (hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt K (Set.Icc s T) s)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) (hnegK : BoundedVariationOn (-K) (Set.Icc 0 T))
    (ω : C(Set.Icc (0 : ℝ) T, ℝ)) :
    stieltjesPairingIcc T hT (-K) hnegK ω = -stieltjesPairingIcc T hT K hK ω := by
  have hvm : hnegK.vectorMeasureIcc hT = -(hK.vectorMeasureIcc hT) := by
    rw [eq_comm, hnegK.eq_vectorMeasureIcc_iff hT fun s hs ↦ (hK_rc s hs).neg]
    refine ⟨by rw [VectorMeasure.restrict_neg, hK.vectorMeasureIcc_restrict hT], fun x hx ↦ ?_⟩
    rw [neg_apply, hK.vectorMeasureIcc_Ioc hT (hK_rc 0 (left_mem_Icc.mpr hT)) (hK_rc x hx)
      (left_mem_Icc.mpr hT) hx hx.1]
    simp [Pi.neg_apply]; ring
  rw [stieltjesPairingIcc_def, stieltjesPairingIcc_def, hvm, Pi.neg_apply,
    show ∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s
        ∂• (-(hK.vectorMeasureIcc hT)) =
      -∫ᵛ s in Set.Ioc 0 T, Function.extend Subtype.val ω 0 s
        ∂• (hK.vectorMeasureIcc hT) from by
      rw [VectorMeasure.restrict_neg, VectorMeasure.integral_neg_vectorMeasure]]
  ring

theorem stieltjesPairingIcc_nonanticipative {T t : ℝ} (ht : t ∈ Set.Icc 0 T) {K : ℝ → ℝ}
    (hK : BoundedVariationOn K (Set.Icc 0 T))
    (hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt K (Set.Icc s T) s)
    (hconst : ∀ s ∈ Set.Icc t T, K s = K t)
    {ω ω' : C(Set.Icc (0 : ℝ) T, ℝ)}
    (heq : ∀ s : Set.Icc (0 : ℝ) T, s.1 ≤ t → ω s = ω' s) :
    stieltjesPairingIcc T (ht.1.trans ht.2) K hK ω =
      stieltjesPairingIcc T (ht.1.trans ht.2) K hK ω' := by
  let hT := ht.1.trans ht.2
  rw [stieltjesPairingIcc_def, stieltjesPairingIcc_def, heq ⟨0, left_mem_Icc.mpr hT⟩ ht.1,
    setIntegral_Ioc_vectorMeasureIcc_eq_of_eqOn_right ht _ hK hK_rc hconst,
    setIntegral_Ioc_vectorMeasureIcc_eq_of_eqOn_right ht _ hK hK_rc hconst]
  congr 1
  refine VectorMeasure.setIntegral_congr_fun fun s hs ↦ ?_
  have hs_ioc := Set.mem_Ioc.mp hs
  have hs' : s ∈ Set.Ioc 0 T := ⟨hs_ioc.1, hs_ioc.2.trans ht.2⟩
  rw [extend_apply_Ioc ω hs', extend_apply_Ioc ω' hs']
  exact heq ⟨s, ⟨hs'.1.le, hs'.2⟩⟩ hs_ioc.2

theorem stieltjesPairingIcc_neg_eq_stieltjesProcessIntegral {T : ℝ} (hT : 0 ≤ T) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ T) {K : ℝ → ℝ} (hK : BoundedVariationOn K (Set.Icc 0 T))
    (hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt K (Set.Icc s T) s)
    (hK_zero : ∀ s : ℝ, (t : ℝ) ≤ s → K s = 0)
    {f : ℝ≥0 → ℝ} (hf0 : f 0 = 0) (hf_cont : Continuous f)
    (hf_bv : BoundedVariationOn (fun r : ℝ ↦ f r.toNNReal) (Set.Icc 0 T)) :
    -stieltjesPairingIcc T hT K hK (pathToIcc T f) =
      stieltjesProcessIntegral (fun s (_ : Unit) ↦ K s) (fun s (_ : Unit) ↦ f s) t () := by
  let fr : ℝ → ℝ := fun r ↦ f r.toNNReal
  have hfr_cont : ContinuousOn fr (Set.Icc 0 T) :=
    (hf_cont.comp continuous_real_toNNReal).continuousOn
  have hfr_bv_t : BoundedVariationOn fr (Set.Icc 0 (t : ℝ)) := hf_bv.mono (Icc_subset_Icc_right ht)
  have hext : EqOn (Function.extend Subtype.val (pathToIcc T f) 0) fr (Set.Ioc 0 T) :=
    fun s hs ↦ by
      rw [extend_apply_Ioc _ hs, pathToIcc_of_continuous hf_cont]
      change f ⟨s, hs.1.le⟩ = f s.toNNReal; congr 1; ext; exact (Real.coe_toNNReal s hs.1.le).symm
  have h0 : pathToIcc T f ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
    rw [pathToIcc_of_continuous hf_cont]; exact hf0
  rw [stieltjesPairingIcc_def, h0, zero_mul, zero_add, VectorMeasure.setIntegral_congr_fun hext,
    setIntegral_Ioc_vectorMeasureIcc_eq_of_eqOn_right ⟨t.coe_nonneg, ht⟩ fr hK hK_rc
      (fun s hs ↦ by rw [hK_zero s hs.1, hK_zero t le_rfl]),
    setIntegral_Ioc_stieltjes_ibp t.coe_nonneg hfr_bv_t (hfr_cont.mono (Icc_subset_Icc_right ht))
      (hK.mono (Icc_subset_Icc_right ht))
      (fun s hs ↦ (hK_rc s ⟨hs.1, hs.2.trans ht⟩).mono (Icc_subset_Icc_right ht))]
  have hfr0 : fr 0 = 0 := by simp [fr, hf0]
  rw [hfr0, zero_mul, zero_add, hK_zero t le_rfl]
  simp_rw [zero_sub, VectorMeasure.integral_fun_neg, neg_neg]
  rw [stieltjesProcessIntegral_def, dite_eq_left hfr_bv_t]
  refine VectorMeasure.setIntegral_congr_fun fun r hr ↦ ?_
  rw [Real.coe_toNNReal r hr.1.le]

/-- Exponential evaluation `exp(h(t, X - ½ Q))` on `[0, T]`. -/
def evalNonAnticipativeExp {Ω : Type*} (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ)
    (X Q : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (h t (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)))

theorem evalNonAnticipativeExp_def {Ω : Type*} (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ)
    (X Q : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    evalNonAnticipativeExp T h X Q t ω =
      Real.exp (h t (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))) := rfl

@[simp, grind =]
theorem evalNonAnticipativeExp_apply {Ω : Type*} (T : ℝ) (h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ)
    (X Q : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    evalNonAnticipativeExp T h X Q t ω =
      Real.exp (h t (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))) := rfl

/-- Class `𝒞` of functionals `F(t, X) = exp(h(t, X - ½⟨X⟩))` with jointly continuous
non-anticipative `h`. -/
def IsInClassC {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : Prop :=
  ∃ h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ, IsContinuousNonAnticipativeIcc T h ∧
    ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
      ∀ t ∈ Set.Icc (0 : ℝ) T, F t X =ᵐ[P] evalNonAnticipativeExp T h X Q t

theorem isInClassC_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ) :
    IsInClassC ℱ P T F =
      (∃ h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ, IsContinuousNonAnticipativeIcc T h ∧
        ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
          ∀ t ∈ Set.Icc (0 : ℝ) T, F t X =ᵐ[P] evalNonAnticipativeExp T h X Q t) := rfl

@[simp, grind =]
theorem isInClassC_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ} {F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ} :
    IsInClassC ℱ P T F ↔
      ∃ h : ℝ → C(Set.Icc (0 : ℝ) T, ℝ) → ℝ, IsContinuousNonAnticipativeIcc T h ∧
        ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
          ∀ t ∈ Set.Icc (0 : ℝ) T, F t X =ᵐ[P] evalNonAnticipativeExp T h X Q t := Iff.rfl

/-- Multiplicative functional equation `F(t, X) * F(t, Y) = F(t, X + Y + ⟨X, Y⟩)` `P`-a.e. -/
def SolvesNonAnticipativeEq {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ) : Prop :=
  ∀ ⦃X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY : ℝ≥0 → Ω → ℝ⦄,
    IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
    IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
    IsLocalCovariation ℱ P M_X M_Y C →
    IsContinuousSemimartingaleDecomp ℱ P (fun s ω ↦ X s ω + Y s ω + C s ω) M_XY A_XY Q_XY →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (fun ω ↦ F t X ω * F t Y ω) =ᵐ[P] F t (fun s ω ↦ X s ω + Y s ω + C s ω)

theorem solvesNonAnticipativeEq_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ) :
    SolvesNonAnticipativeEq ℱ P T F =
      (∀ ⦃X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY : ℝ≥0 → Ω → ℝ⦄,
        IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
        IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
        IsLocalCovariation ℱ P M_X M_Y C →
        IsContinuousSemimartingaleDecomp ℱ P (fun s ω ↦ X s ω + Y s ω + C s ω) M_XY A_XY Q_XY →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          (fun ω ↦ F t X ω * F t Y ω) =ᵐ[P] F t (fun s ω ↦ X s ω + Y s ω + C s ω)) := rfl

@[simp, grind =]
theorem solvesNonAnticipativeEq_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {T : ℝ} {F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ} :
    SolvesNonAnticipativeEq ℱ P T F ↔
      ∀ ⦃X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY : ℝ≥0 → Ω → ℝ⦄,
        IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X →
        IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y →
        IsLocalCovariation ℱ P M_X M_Y C →
        IsContinuousSemimartingaleDecomp ℱ P (fun s ω ↦ X s ω + Y s ω + C s ω) M_XY A_XY Q_XY →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          (fun ω ↦ F t X ω * F t Y ω) =ᵐ[P] F t (fun s ω ↦ X s ω + Y s ω + C s ω) := Iff.rfl

/-- Kernel regularity conditions on `[0, T]`: vanishing on `t ≤ s`, càdlàg and bounded variation in
`s`, and continuity in `t` of the Stieltjes pairing against each `ω ∈ C([0, T], ℝ)`. -/
def IsKernelSolutionCondition (T : ℝ) (hT : 0 ≤ T) (𝒦 : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, t ≤ s → 𝒦 t s = 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, IsCadlag (𝒦 t)) ∧
    ∃ hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T),
      ∀ ω : C(Set.Icc (0 : ℝ) T, ℝ), Continuous (fun t : Set.Icc (0 : ℝ) T ↦
        stieltjesPairingIcc T hT (𝒦 t.1) (hK_bv t.1 t.2) ω)

theorem isKernelSolutionCondition_def (T : ℝ) (hT : 0 ≤ T) (𝒦 : ℝ → ℝ → ℝ) :
    IsKernelSolutionCondition T hT 𝒦 =
      ((∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, t ≤ s → 𝒦 t s = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, IsCadlag (𝒦 t)) ∧
        ∃ hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T),
          ∀ ω : C(Set.Icc (0 : ℝ) T, ℝ), Continuous (fun t : Set.Icc (0 : ℝ) T ↦
            stieltjesPairingIcc T hT (𝒦 t.1) (hK_bv t.1 t.2) ω)) := rfl

@[simp, grind =]
theorem isKernelSolutionCondition_iff (T : ℝ) (hT : 0 ≤ T) (𝒦 : ℝ → ℝ → ℝ) :
    IsKernelSolutionCondition T hT 𝒦 ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, t ≤ s → 𝒦 t s = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, IsCadlag (𝒦 t)) ∧
        ∃ hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T),
          ∀ ω : C(Set.Icc (0 : ℝ) T, ℝ), Continuous (fun t : Set.Icc (0 : ℝ) T ↦
            stieltjesPairingIcc T hT (𝒦 t.1) (hK_bv t.1 t.2) ω) := Iff.rfl

/-- Representation of `F` on `𝒮` via a deterministic kernel `𝒦` satisfying
`IsKernelSolutionCondition T hT 𝒦`. -/
def IsKernelSolutionRep {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (hT : 0 ≤ T) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ)
    (𝒦 : ℝ → ℝ → ℝ) : Prop :=
  IsKernelSolutionCondition T hT 𝒦 ∧
    ∀ (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
      ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        F t X =ᵐ[P] fun ω ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
          (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)))

theorem isKernelSolutionRep_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (hT : 0 ≤ T) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ)
    (𝒦 : ℝ → ℝ → ℝ) :
    IsKernelSolutionRep ℱ P T hT F 𝒦 =
      (IsKernelSolutionCondition T hT 𝒦 ∧
        ∀ (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
          ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
          ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
            F t X =ᵐ[P] fun ω ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
              (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)))) := rfl

@[simp, grind =]
theorem isKernelSolutionRep_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (hT : 0 ≤ T) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ)
    (𝒦 : ℝ → ℝ → ℝ) :
    IsKernelSolutionRep ℱ P T hT F 𝒦 ↔
      IsKernelSolutionCondition T hT 𝒦 ∧
        ∀ (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
          ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
          ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
            F t X =ᵐ[P] fun ω ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
              (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))) := Iff.rfl

/-- Canonical functional `exp (-stieltjesPairingIcc T hT (𝒦 t) _ (X - ½⟨X⟩))` on `𝒮`. -/
def kernelFunctional {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (hT : 0 ≤ T) (𝒦 : ℝ → ℝ → ℝ)
    (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
    (t : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ht : t ∈ Set.Icc (0 : ℝ) T then
    if hX : ∃ M A Q, IsContinuousSemimartingaleDecomp ℱ P X M A Q then
      let Q := hX.choose_spec.choose_spec.choose
      Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
        (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)))
    else 0
  else 0

theorem kernelFunctional_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ) (hT : 0 ≤ T) (𝒦 : ℝ → ℝ → ℝ)
    (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
    (t : ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    kernelFunctional ℱ P T hT 𝒦 hK_bv t X ω = by
      classical
      exact if ht : t ∈ Set.Icc (0 : ℝ) T then
        if hX : ∃ M A Q, IsContinuousSemimartingaleDecomp ℱ P X M A Q then
          let Q := hX.choose_spec.choose_spec.choose
          Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
            (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω)))
        else 0
      else 0 := rfl

theorem kernelFunctional_ae_eq_of_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {𝒦 : ℝ → ℝ → ℝ} (hK_bv : ∀ t ∈ Set.Icc (0 : ℝ) T, BoundedVariationOn (𝒦 t) (Set.Icc 0 T))
    {X M A Q : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomp ℱ P X M A Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    kernelFunctional ℱ P T hT 𝒦 hK_bv t X =ᵐ[P]
      fun ω ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht)
        (pathToIcc T (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω))) := by
  classical
  have hex : ∃ M A Q, IsContinuousSemimartingaleDecomp ℱ P X M A Q := ⟨M, A, Q, hX⟩
  let Q₀ := hex.choose_spec.choose_spec.choose
  have hQ₀ := hex.choose_spec.choose_spec.choose_spec
  filter_upwards [(hX.indist hQ₀).2.2, hX.ae_continuous_process,
    hX.isLocalPredictableQuadVar.ae_continuous, hQ₀.isLocalPredictableQuadVar.ae_continuous]
    with ω hq hxc hqc hq0c
  rw [kernelFunctional_def, dite_eq_left ht, dite_eq_left hex]
  refine congrArg (fun x ↦ Real.exp (-stieltjesPairingIcc T hT (𝒦 t) (hK_bv t ht) x)) ?_
  exact pathToIcc_congr_on (hxc.sub (continuous_const.mul hq0c))
    (hxc.sub (continuous_const.mul hqc)) fun s ↦ by rw [hq ⟨s.1, s.2.1⟩]

end NonAnticipativeClassC

/-! ### Pathwise-to-stochastic Itô integration-by-parts bridge -/

section StochasticIBPBridge

private lemma measurable_of_isRightContinuous {f : ℝ → ℝ} (hf : IsRightContinuous f) :
    Measurable f := by
  let g (n : ℕ) (x : ℝ) : ℝ := f (((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n)
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (measurable_from_top : Measurable fun k : ℤ ↦ f (((k : ℝ) + 1) / (2 : ℝ) ^ n)).comp
      (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hlim (x : ℝ) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    have hgt (n : ℕ) : x < (((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n) := by
      rw [lt_div_iff₀ (by positivity), mul_comm]; exact Int.lt_floor_add_one _
    have hle (n : ℕ) : (((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1) / (2 : ℝ) ^ n) ≤ x + 1 / (2 : ℝ) ^ n := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) ≤ (2 : ℝ) ^ n * x := Int.floor_le _
      have h2 : (x + 1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * x + 1 := by field_simp
      linarith
    have hpow0 : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [one_div_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact (hf x).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using tendsto_const_nhds.add hpow0)
        (fun n ↦ (hgt n).le) hle)
      (.of_forall hgt))
  exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hlim)

private lemma bounded_on_Icc_of_boundedVariationOn {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : BoundedVariationOn K (Set.Icc 0 T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, |K s| ≤ B := by
  refine ⟨|K 0| + (eVariationOn K (Set.Icc 0 T)).toReal, by positivity, fun s hs ↦ ?_⟩
  have hd : dist (K s) (K 0) ≤ (eVariationOn K (Set.Icc 0 T)).toReal :=
    hK.dist_le hs (left_mem_Icc.mpr hT)
  rw [Real.dist_eq] at hd
  linarith [abs_sub_abs_le_abs_sub (K s) (K 0), abs_nonneg (K 0)]

private lemma abel_summation_range (b f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, b (i + 1) * (f (i + 1) - f i) =
      b n * f n - b 0 * f 0 - ∑ i ∈ Finset.range n, f i * (b (i + 1) - b i) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

/-- Multiplying a `BrownianIntegrable` or `LocallyBrownianIntegrable` integrand by a
deterministic càdlàg bounded-variation kernel vanishing on `[t, ∞)` preserves integrability. -/
theorem brownianIntegrable_kernel_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ} (hT : 0 ≤ T)
    {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {K : ℝ → ℝ} (hK_cad : IsCadlag K)
    (hK_bv : BoundedVariationOn K (Set.Icc 0 T)) (hK_zero : ∀ s, (t : ℝ) ≤ s → K s = 0) :
    (∀ {H : ℝ≥0 → Ω → ℝ}, BrownianIntegrable ℱ P H →
      BrownianIntegrable ℱ P (fun s ω ↦ K (s : ℝ) * H s ω)) ∧
    (∀ {H : ℝ≥0 → Ω → ℝ}, LocallyBrownianIntegrable ℱ P H →
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ K (s : ℝ) * H s ω)) := by
  have hKm : Measurable (fun s : ℝ≥0 ↦ K (s : ℝ)) :=
    (measurable_of_isRightContinuous hK_cad.isRightContinuous).comp NNReal.continuous_coe.measurable
  have hK_pred : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ K (s : ℝ)) :=
    hKm.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable
  obtain ⟨B, hB0, hB⟩ := bounded_on_Icc_of_boundedVariationOn hT hK_bv
  have hK_bdd (s : ℝ≥0) : |K (s : ℝ)| ≤ B := by
    rcases le_or_gt (s : ℝ) T with hsT | hTs
    · exact hB s ⟨s.coe_nonneg, hsT⟩
    · rw [hK_zero s (ht.trans hTs.le), abs_zero]; exact hB0
  constructor
  · intro H hH
    refine ⟨hK_pred.mul hH.isStronglyPredictable, fun u ↦ ?_⟩
    exact (hH.memLp u).of_le_mul (c := B)
      ((hK_pred.mul hH.isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
      (.of_forall fun p ↦ by
        change |K (p.1 : ℝ) * H p.1 p.2| ≤ B * |H p.1 p.2|
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_bdd p.1) (abs_nonneg _))
  · intro H hH
    have hH_sm (ω : Ω) : StronglyMeasurable (fun s : ℝ≥0 ↦ H s ω) :=
      (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)
    refine ⟨hK_pred.mul hH.isStronglyPredictable, hH.ae_memLp.mono fun ω hω u ↦ ?_⟩
    exact (hω u).of_le_mul (c := B) (hKm.stronglyMeasurable.mul (hH_sm ω)).aestronglyMeasurable
      (.of_forall fun s ↦ by
        change |K (s : ℝ) * H s ω| ≤ B * |H s ω|
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_bdd s) (abs_nonneg _))

private lemma itoIntegral_kernel_mul_eq_neg_stieltjesPairingIcc {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {K : ℝ → ℝ} (hK_cad : IsCadlag K)
    (hK_bv : BoundedVariationOn K (Set.Icc 0 T)) (hK_zero : ∀ s, (t : ℝ) ≤ s → K s = 0)
    (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral (fun s ω ↦ K (s : ℝ) * H s ω) t =ᵐ[P]
      fun ω ↦ -stieltjesPairingIcc T hT K hK_bv
        (pathToIcc T (fun s ↦ hW.itoIntegral H s ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := hW.itoIntegral H
  let KH : ℝ≥0 → Ω → ℝ := fun s ω ↦ K (s : ℝ) * H s ω
  have hKH_bi : BrownianIntegrable ℱ P KH :=
    (brownianIntegrable_kernel_mul hT ht hK_cad hK_bv hK_zero).1 hH
  have hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt K (Set.Icc s T) s := fun s _ ↦
    (continuousWithinAt_Ioi_iff_Ici.mp (hK_cad.isRightContinuous s)).mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le t.coe_nonneg with ht0_eq | ht_pos
  · have ht0 : t = 0 := NNReal.eq ht0_eq.symm
    subst ht0
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hKH_bi] with ω hkh0
    have hK0 : K 0 = 0 := hK_zero 0 le_rfl
    have hvm0 : hK_bv.vectorMeasureIcc hT = 0 := by
      rw [eq_comm, hK_bv.eq_vectorMeasureIcc_iff hT hK_rc]
      exact ⟨VectorMeasure.restrict_zero, fun x hx ↦ by simp [hK_zero x hx.1, hK0]⟩
    rw [hkh0, stieltjesPairingIcc_def, hK0, mul_zero, zero_add, hvm0]; simp
  · let u (m i : ℕ) : ℝ≥0 := ⟨((min i (2 ^ m) : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m, by positivity⟩
    have hu_coe (m i : ℕ) : (u m i : ℝ) = ((min i (2 ^ m) : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m := rfl
    have hu_mono (m : ℕ) : Monotone (u m) := fun i j hij ↦ by
      rw [← NNReal.coe_le_coe, hu_coe, hu_coe]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ hij)) t.coe_nonneg)
        (by positivity)
    have hu_zero (m : ℕ) : u m 0 = 0 := by
      ext; change ((min 0 (2 ^ m) : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m = 0; simp
    have hu_last (m : ℕ) : u m (2 ^ m) = t := by
      ext; change ((min (2 ^ m) (2 ^ m) : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m = (t : ℝ)
      rw [min_self]; push_cast; exact mul_div_cancel_left₀ _ (by positivity)
    have hu_le_t (m i : ℕ) : u m i ≤ t := by
      rw [← NNReal.coe_le_coe, hu_coe]
      calc ((min i (2 ^ m) : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m
          ≤ ((2 ^ m : ℕ) : ℝ) * (t : ℝ) / (2 : ℝ) ^ m := by gcongr; exact min_le_right _ _
        _ = (t : ℝ) := by push_cast; exact mul_div_cancel_left₀ _ (by positivity)
    have hu_succ_sub (m i : ℕ) (hi : i < 2 ^ m) :
        (u m (i + 1) : ℝ) - u m i = (t : ℝ) / (2 : ℝ) ^ m := by
      rw [hu_coe, hu_coe, min_eq_left (Nat.succ_le_of_lt hi), min_eq_left hi.le]; push_cast; ring
    let K_step (m : ℕ) (s : ℝ≥0) : ℝ :=
      ∑ i ∈ Finset.range (2 ^ m),
        K (u m (i + 1) : ℝ) * (Set.Ioc (u m i) (u m (i + 1))).indicator 1 s
    let term (m i : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := K (u m (i + 1) : ℝ) *
      ((if s ≤ u m (i + 1) then H s ω else 0) - (if s ≤ u m i then H s ω else 0))
    have hK_step_eq (m : ℕ) (s : ℝ≥0) (ω : Ω) :
        K_step m s * H s ω = ∑ i ∈ Finset.range (2 ^ m), term m i s ω := by
      dsimp only [K_step, term]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle := hu_mono m (Nat.le_succ i)
      by_cases h1 : s ≤ u m (i + 1) <;> by_cases h2 : s ≤ u m i
      · simp [h1, h2, show s ∉ Set.Ioc (u m i) (u m (i + 1)) from fun h ↦ h.1.not_ge h2]
      · simp [h1, h2, show s ∈ Set.Ioc (u m i) (u m (i + 1)) from ⟨lt_of_not_ge h2, h1⟩]
      · exact absurd (h2.trans hle) h1
      · simp [h1, h2, show s ∉ Set.Ioc (u m i) (u m (i + 1)) from fun h ↦ h1 h.2]
    have hterm_bi (m i : ℕ) : BrownianIntegrable ℱ P (term m i) :=
      ((hH.ite_le_const (u m (i + 1))).sub (hH.ite_le_const (u m i))).const_mul _
    have hterm_ae (m i : ℕ) :
        hW.itoIntegral (term m i) t =ᵐ[P] fun ω ↦ K (u m (i + 1) : ℝ) *
          (M (u m (i + 1)) ω - M (u m i) ω) := by
      filter_upwards [(hW.itoIntegral_const_mul_indist hc
          ((hH.ite_le_const (u m (i + 1))).sub (hH.ite_le_const (u m i)))
          (K (u m (i + 1) : ℝ))).ae_eq_eval t,
        (hW.itoIntegral_sub_indist hc (hH.ite_le_const (u m (i + 1)))
          (hH.ite_le_const (u m i))).ae_eq_eval t,
        (hW.itoIntegral_indicator_Iic_indist hc hH (u m (i + 1))).ae_eq_eval t,
        (hW.itoIntegral_indicator_Iic_indist hc hH (u m i)).ae_eq_eval t]
        with ω hcm hsub h1 h2
      have hterm_eq : term m i = fun s ω ↦ K (u m (i + 1) : ℝ) *
          ((fun s ω ↦ if s ≤ u m (i + 1) then H s ω else 0) -
            fun s ω ↦ if s ≤ u m i then H s ω else 0) s ω := rfl
      rw [hterm_eq, hcm, hsub]
      dsimp only [Pi.sub_apply] at h1 h2 ⊢
      rw [h1, h2, min_eq_right (hu_le_t m (i + 1)), min_eq_right (hu_le_t m i)]
    have hsum_bi_ind (m k : ℕ) :
        BrownianIntegrable ℱ P (fun s ω ↦ ∑ i ∈ Finset.range k, term m i s ω) ∧
          hW.itoIntegral (fun s ω ↦ ∑ i ∈ Finset.range k, term m i s ω) t =ᵐ[P]
            fun ω ↦ ∑ i ∈ Finset.range k, K (u m (i + 1) : ℝ) *
              (M (u m (i + 1)) ω - M (u m i) ω) := by
      induction k with
      | zero =>
        have h0_eq : (fun s ω ↦ ∑ i ∈ Finset.range 0, term m i s ω) = (0 : ℝ≥0 → Ω → ℝ) := by
          ext; simp
        refine ⟨(brownianIntegrable_const_iff (P := P)).mpr
          ⟨stronglyMeasurable_const, memLp_const 0⟩ |>.congr (by
            simpa using ((brownianIntegrable_const_iff (P := P)).mpr
              ⟨stronglyMeasurable_const, memLp_const 0⟩).isStronglyPredictable)
            (fun _ ↦ .of_forall fun _ ↦ by simp), ?_⟩
        rw [h0_eq]
        exact ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hω ↦ by simpa using hω
      | succ k ih =>
        have hsum_eq : (fun s ω ↦ ∑ i ∈ Finset.range (k + 1), term m i s ω) =
            (fun s ω ↦ ∑ i ∈ Finset.range k, term m i s ω) + term m k := by
          ext s ω; simp [Finset.sum_range_succ]
        refine ⟨by rw [hsum_eq]; exact ih.1.add (hterm_bi m k), ?_⟩
        filter_upwards [(hW.itoIntegral_add_indist hc ih.1 (hterm_bi m k)).ae_eq_eval t,
          ih.2, hterm_ae m k] with ω hadd hih hlast
        rw [hsum_eq, hadd]; dsimp only [Pi.add_apply]; rw [hih, hlast, Finset.sum_range_succ]
    have hK_step_bi (m : ℕ) : BrownianIntegrable ℱ P (fun s ω ↦ K_step m s * H s ω) := by
      simpa only [hK_step_eq] using (hsum_bi_ind m (2 ^ m)).1
    have hstep_ae (m : ℕ) :
        hW.itoIntegral (fun s ω ↦ K_step m s * H s ω) t =ᵐ[P] fun ω ↦
          ∑ i ∈ Finset.range (2 ^ m), K (u m (i + 1) : ℝ) * (M (u m (i + 1)) ω - M (u m i) ω) := by
      simpa only [hK_step_eq] using (hsum_bi_ind m (2 ^ m)).2
    have hpow0 : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      rw [show (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) = fun m ↦ (t : ℝ) * ((1 / 2 : ℝ) ^ m) from
        funext fun m ↦ by rw [one_div_pow, div_eq_mul_inv, one_div]]
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (t : ℝ)
    have hstep_path_lim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ ∑ i ∈ Finset.range (2 ^ m),
        K (u m (i + 1) : ℝ) * (M (u m (i + 1)) ω - M (u m i) ω)) atTop
        (𝓝 (-stieltjesPairingIcc T hT K hK_bv (pathToIcc T (fun s ↦ M s ω)))) := by
      have hK_t : BoundedVariationOn K (Set.Icc 0 (t : ℝ)) := hK_bv.mono (Icc_subset_Icc_right ht)
      have hK_rc_t : ∀ s ∈ Set.Icc 0 (t : ℝ), ContinuousWithinAt K (Set.Icc s (t : ℝ)) s :=
        fun s hs ↦ (hK_rc s ⟨hs.1, hs.2.trans ht⟩).mono (Icc_subset_Icc_right ht)
      filter_upwards [hW.ae_continuous_itoIntegral hc hH,
        hW.itoIntegral_zero_ae_eq hc hH] with ω hM_cont hM0
      have hM0' : M 0 ω = 0 := hM0
      have hsum_riem : Tendsto (fun m ↦ ∑ i ∈ Finset.range (2 ^ m),
          (ContinuousLinearMap.lsmul ℝ ℝ) (M (u m i) ω)
            ((hK_t.vectorMeasureIcc t.coe_nonneg)
              (Set.Ioc (u m i : ℝ) (u m (i + 1) : ℝ)))) atTop
          (𝓝 (∫ᵛ s in Set.Ioc 0 (t : ℝ), M s.toNNReal ω
            ∂• (hK_t.vectorMeasureIcc t.coe_nonneg))) := by
        simpa only [Real.toNNReal_coe] using
          MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc (a := 0) (b := (t : ℝ))
            (μ := hK_t.vectorMeasureIcc t.coe_nonneg) (B := ContinuousLinearMap.lsmul ℝ ℝ)
            (f := fun r : ℝ ↦ M r.toNNReal ω) (hM_cont.comp continuous_real_toNNReal).continuousOn
            (τ := fun m i ↦ (u m i : ℝ)) (ξ := fun m i ↦ (u m i : ℝ)) (n := (2 ^ ·))
            (fun m _ _ hij ↦ NNReal.coe_le_coe.mpr (hu_mono m hij))
            (fun m ↦ by simp [hu_zero m]) (fun m ↦ by simp [hu_last m])
            (fun m i _ ↦ ⟨le_rfl, NNReal.coe_le_coe.mpr (hu_mono m (Nat.le_succ i))⟩)
            (fun m i hi ↦ (hu_succ_sub m i hi).le) hpow0
      refine hsum_riem.neg.congr (fun m ↦ ?_) |>.trans_eq ?_
      · have hab := abel_summation_range (fun i ↦ K (u m i : ℝ)) (fun i ↦ M (u m i) ω) (2 ^ m)
        rw [hu_last m, hK_zero (t : ℝ) le_rfl, zero_mul, hu_zero m, hM0', mul_zero, sub_zero,
          zero_sub] at hab
        rw [hab]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmem1 : (u m i : ℝ) ∈ Set.Icc 0 (t : ℝ) := ⟨(u m i).coe_nonneg, hu_le_t m i⟩
        have hmem2 : (u m (i + 1) : ℝ) ∈ Set.Icc 0 (t : ℝ) :=
          ⟨(u m (i + 1)).coe_nonneg, hu_le_t m (i + 1)⟩
        rw [hK_t.vectorMeasureIcc_Ioc t.coe_nonneg (hK_rc_t _ hmem1) (hK_rc_t _ hmem2) hmem1 hmem2
          (NNReal.coe_le_coe.mpr (hu_mono m (Nat.le_succ i))),
          ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      · have hext : EqOn (Function.extend Subtype.val (pathToIcc T (fun s ↦ M s ω)) 0)
            (fun r : ℝ ↦ M r.toNNReal ω) (Set.Ioc 0 T) := fun s hs ↦ by
          rw [extend_apply_Ioc _ hs, pathToIcc_of_continuous hM_cont]
          congr 1; ext; exact (Real.coe_toNNReal s hs.1.le).symm
        have hm0_val : pathToIcc T (fun s ↦ M s ω) ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
          rw [pathToIcc_of_continuous hM_cont]; exact hM0'
        rw [stieltjesPairingIcc_def, hm0_val, zero_mul, zero_add,
          VectorMeasure.setIntegral_congr_fun hext,
          setIntegral_Ioc_vectorMeasureIcc_eq_of_eqOn_right ⟨t.coe_nonneg, ht⟩
            (fun r : ℝ ↦ M r.toNNReal ω) hK_bv hK_rc
            (fun s hs ↦ by rw [hK_zero s hs.1, hK_zero (t : ℝ) le_rfl])]
    obtain ⟨B, hB0, hB⟩ := bounded_on_Icc_of_boundedVariationOn hT hK_bv
    have hK_bdd (s : ℝ≥0) : |K (s : ℝ)| ≤ B := by
      rcases le_or_gt (s : ℝ) T with hsT | hTs
      · exact hB s ⟨s.coe_nonneg, hsT⟩
      · rw [hK_zero s (ht.trans hTs.le), abs_zero]; exact hB0
    have hK_step_bdd (m : ℕ) (s : ℝ≥0) : |K_step m s| ≤ B := by
      by_cases hs : ∃ i ∈ Finset.range (2 ^ m), s ∈ Set.Ioc (u m i) (u m (i + 1))
      · obtain ⟨i, hi, his⟩ := hs
        have hsum_eq : K_step m s = K (u m (i + 1) : ℝ) := by
          dsimp only [K_step]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            have hnot : s ∉ Set.Ioc (u m j) (u m (j + 1)) := fun hj ↦ by
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · exact his.1.not_ge (hj.2.trans (hu_mono m (Nat.succ_le_of_lt hlt)))
              · exact hj.1.not_ge (his.2.trans (hu_mono m (Nat.succ_le_of_lt hgt)))
            simp [hnot]) (fun hni ↦ absurd hi hni),
            indicator_of_mem his, Pi.one_apply, mul_one]
        rw [hsum_eq]; exact hK_bdd _
      · push Not at hs; rw [show K_step m s = 0 from Finset.sum_eq_zero fun i hi ↦ by
          simp [hs i hi], abs_zero]; exact hB0
    have hK_step_tendsto : ∀ᵐ p ∂((timeMeasure t).prod P),
        Tendsto (fun m ↦ ((K_step m p.1 - K (p.1 : ℝ)) * H p.1 p.2) ^ 2) atTop (𝓝 0) := by
      have hcomp_eq : (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω))ᶜ =
          (Set.Ioc (0 : ℝ≥0) t)ᶜ ×ˢ (Set.univ : Set Ω) := by
        ext ⟨a, b⟩; simp
      have hcomp_null :
          ((timeMeasure t).prod P) (Set.Ioc (0 : ℝ≥0) t ×ˢ (Set.univ : Set Ω))ᶜ = 0 := by
        rw [hcomp_eq, Measure.prod_prod, timeMeasure_def, ← nnvolume_def,
          Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self, measure_empty, zero_mul]
      filter_upwards [compl_mem_ae_iff.mpr hcomp_null] with ⟨s, ω⟩ hmem
      have hs : s ∈ Set.Ioc (0 : ℝ≥0) t := by by_contra hnot; exact hmem (by simp [hnot])
      have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.mpr hs.1
      have ht_pos_r : (0 : ℝ) < t := NNReal.coe_pos.mpr ht_pos
      have hs_le_t : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hs.2
      let idx (m : ℕ) : ℕ := ⌈(2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)⌉₊ - 1
      have hidx_pos (m : ℕ) : 1 ≤ ⌈(2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)⌉₊ := by
        rw [Nat.one_le_ceil_iff]; positivity
      have hidx_le (m : ℕ) : ⌈(2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)⌉₊ ≤ 2 ^ m := by
        rw [Nat.ceil_le]
        calc (2 : ℝ) ^ m * (s : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) / (t : ℝ) := by gcongr
          _ = ((2 ^ m : ℕ) : ℝ) := by rw [mul_div_cancel_right₀ _ ht_pos_r.ne']; push_cast; rfl
      have hidx_lt (m : ℕ) : idx m < 2 ^ m := by
        have := hidx_pos m; have := hidx_le m; dsimp [idx]; omega
      have hs_in (m : ℕ) : s ∈ Set.Ioc (u m (idx m)) (u m (idx m + 1)) := by
        have hsucc : idx m + 1 = ⌈(2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)⌉₊ := by
          have := hidx_pos m; dsimp [idx]; omega
        have hlow : (idx m : ℝ) < (2 : ℝ) ^ m * (s : ℝ) / (t : ℝ) := by
          by_contra hle; push Not at hle
          have := Nat.ceil_le.mpr hle; omega
        have hhi : (2 : ℝ) ^ m * (s : ℝ) / (t : ℝ) ≤ ((idx m + 1 : ℕ) : ℝ) := by
          simpa only [← hsucc] using Nat.le_ceil ((2 : ℝ) ^ m * (s : ℝ) / (t : ℝ))
        refine ⟨?_, ?_⟩
        · rw [← NNReal.coe_lt_coe, hu_coe, min_eq_left (hidx_lt m).le, div_lt_iff₀ (by positivity)]
          calc ((idx m : ℝ) * (t : ℝ)) < ((2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)) * (t : ℝ) := by gcongr
            _ = (s : ℝ) * (2 : ℝ) ^ m := by rw [div_mul_cancel₀ _ ht_pos_r.ne', mul_comm]
        · rw [← NNReal.coe_le_coe, hu_coe, min_eq_left (Nat.succ_le_of_lt (hidx_lt m)),
            le_div_iff₀ (by positivity)]
          calc (s : ℝ) * (2 : ℝ) ^ m = ((2 : ℝ) ^ m * (s : ℝ) / (t : ℝ)) * (t : ℝ) := by
                rw [div_mul_cancel₀ _ ht_pos_r.ne', mul_comm]
            _ ≤ ((idx m + 1 : ℕ) : ℝ) * (t : ℝ) := by gcongr
      have hstep_eq (m : ℕ) : K_step m s = K (u m (idx m + 1) : ℝ) := by
        dsimp only [K_step]
        rw [Finset.sum_eq_single (idx m) (fun j _ hji ↦ by
          have hnot : s ∉ Set.Ioc (u m j) (u m (j + 1)) := fun hj ↦ by
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · exact (hs_in m).1.not_ge (hj.2.trans (hu_mono m (Nat.succ_le_of_lt hlt)))
            · exact hj.1.not_ge ((hs_in m).2.trans (hu_mono m (Nat.succ_le_of_lt hgt)))
          simp [hnot]) (fun hni ↦ absurd (Finset.mem_range.mpr (hidx_lt m)) hni),
          indicator_of_mem (hs_in m), Pi.one_apply, mul_one]
      have hK_lim : Tendsto (fun m ↦ K_step m s) atTop (𝓝 (K (s : ℝ))) :=
        ((continuousWithinAt_Ioi_iff_Ici.mp (hK_cad.isRightContinuous s)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa only [add_zero] using tendsto_const_nhds.add hpow0)
              (fun m ↦ (hs_in m).2)
              (fun m ↦ calc (u m (idx m + 1) : ℝ)
                  = (u m (idx m) : ℝ) + ((u m (idx m + 1) : ℝ) - u m (idx m)) := by ring
                _ = (u m (idx m) : ℝ) + (t : ℝ) / (2 : ℝ) ^ m := by
                    rw [hu_succ_sub m (idx m) (hidx_lt m)]
                _ ≤ (s : ℝ) + (t : ℝ) / (2 : ℝ) ^ m :=
                    add_le_add (NNReal.coe_le_coe.mpr (hs_in m).1.le) le_rfl))
            (.of_forall fun m ↦ (hs_in m).2))).congr fun m ↦ (hstep_eq m).symm
      simpa only [sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        using (((hK_lim.sub (tendsto_const_nhds (x := K (s : ℝ)))).mul
          (tendsto_const_nhds (x := H s ω))).pow 2)
    have hL2_zero : Tendsto (fun m ↦ eLpNorm
        (Function.uncurry (fun s ω ↦ K_step m s * H s ω) - Function.uncurry KH) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
        (fun m ↦ ((hK_step_bi m).memLp_timeMeasure t).sub (hKH_bi.memLp_timeMeasure t)) ?_
      have hlim_dom := tendsto_integral_of_dominated_convergence
        (fun p : ℝ≥0 × Ω ↦ (2 * B) ^ 2 * (H p.1 p.2) ^ 2)
        (fun m ↦ ((((hK_step_bi m).memLp_timeMeasure t).sub
          (hKH_bi.memLp_timeMeasure t)).aestronglyMeasurable.pow 2))
        ((hH.memLp_timeMeasure t).integrable_sq.const_mul ((2 * B) ^ 2))
        (fun m ↦ .of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.pow_apply, Pi.sub_apply,
            Function.uncurry_apply_pair, Function.uncurry_apply_pair,
            show K_step m p.1 * H p.1 p.2 - KH p.1 p.2 =
              (K_step m p.1 - K (p.1 : ℝ)) * H p.1 p.2 by dsimp [KH]; ring, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (K_step m p.1 - K (p.1 : ℝ)), ← sq_abs (2 * B),
            abs_of_nonneg (by positivity : 0 ≤ 2 * B)]
          exact sq_le_sq' (by linarith [abs_nonneg (K_step m p.1 - K (p.1 : ℝ))])
            ((abs_sub _ _).trans (by linarith [hK_step_bdd m p.1, hK_bdd p.1])))
        (hK_step_tendsto.mono fun p hp ↦ hp.congr fun m ↦ by
          dsimp only [Pi.pow_apply, Pi.sub_apply, Function.uncurry, KH]; ring)
      rwa [integral_zero] at hlim_dom
    have hL2_ito : Tendsto (fun m ↦ eLpNorm
        (hW.itoIntegral (fun s ω ↦ K_step m s * H s ω) t - hW.itoIntegral KH t) 2 P)
        atTop (𝓝 0) := hL2_zero.congr fun m ↦ by
      rw [show hW.itoIntegral (fun s ω ↦ K_step m s * H s ω) t - hW.itoIntegral KH t =
            (hW.itoIntegral (fun s ω ↦ K_step m s * H s ω) - hW.itoIntegral KH) t from rfl,
        eLpNorm_congr_ae (((hW.itoIntegral_sub_indist hc (hK_step_bi m) hKH_bi).ae_eq_eval t).symm),
        hW.eLpNorm_itoIntegral_eq hc ((hK_step_bi m).sub hKH_bi) t]
      rfl
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2_ito).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, ae_all_iff.mpr fun m ↦ hstep_ae (φ m), hstep_path_lim]
      with ω hlim_ito hsteps hpath
    exact tendsto_nhds_unique hlim_ito
      ((hpath.comp hφ_mono.tendsto_atTop).congr fun m ↦ (hsteps m).symm)

/-- **Stochastic integration-by-parts bridge for `localItoIntegral`**:
`hW.localItoIntegral (fun s ω ↦ K s * H s ω) t` equals
`-stieltjesPairingIcc T hT K hK (hW.localItoIntegral H)` almost surely. -/
theorem stieltjesPairingIcc_localItoIntegral_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ≥0} (ht : (t : ℝ) ≤ T) {K : ℝ → ℝ} (hK_cad : IsCadlag K)
    (hK_bv : BoundedVariationOn K (Set.Icc 0 T)) (hK_zero : ∀ s, (t : ℝ) ≤ s → K s = 0)
    (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (fun s ω ↦ K (s : ℝ) * H s ω) t =ᵐ[P]
      fun ω ↦ -stieltjesPairingIcc T hT K hK_bv
        (pathToIcc T (fun s ↦ hW.localItoIntegral H s ω)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let KH : ℝ≥0 → Ω → ℝ := fun s ω ↦ K (s : ℝ) * H s ω
  have hKH_loc : LocallyBrownianIntegrable ℱ P KH :=
    (brownianIntegrable_kernel_mul hT ht hK_cad hK_bv hK_zero).2 hH
  have hK_rc : ∀ s ∈ Set.Icc 0 T, ContinuousWithinAt K (Set.Icc s T) s := fun s _ ↦
    (continuousWithinAt_Ioi_iff_Ici.mp (hK_cad.isRightContinuous s)).mono Icc_subset_Ici_self
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  let KHn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := K (s : ℝ) * Hn n s ω
  have hKHn_eq (n : ℕ) :
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then KH s ω else 0) = KHn n := by
    ext s ω; dsimp only [KH, KHn, Hn]; split_ifs <;> simp
  have hKHn_bi (n : ℕ) : BrownianIntegrable ℱ P (KHn n) :=
    (brownianIntegrable_kernel_mul hT ht hK_cad hK_bv hK_zero).1 (hτ_bi n)
  filter_upwards [hW.ae_continuous_localItoIntegral hc hH, hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hτ_loc.isStoppingTime n) (hτ_bi n),
    ae_all_iff.mpr fun n ↦ hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hKH_loc
      (hτ_loc.isStoppingTime n) (hKHn_eq n ▸ hKHn_bi n),
    ae_all_iff.mpr fun n ↦ hW.ae_continuous_itoIntegral hc (hτ_bi n),
    ae_all_iff.mpr fun n ↦ itoIntegral_kernel_mul_eq_neg_stieltjesPairingIcc hW hc hT ht hK_cad
      hK_bv hK_zero (hτ_bi n)] with ω hM_cont htop hstopH hstopKH hMn_cont hbridge
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hstop_t : hW.localItoIntegral KH t ω = hW.itoIntegral (KHn n) t ω := by
    have hs := hstopKH n t
    rw [stoppedProcess_eq_of_le hn.le] at hs; rw [hs]; congr 1; exact hKHn_eq n
  rw [hstop_t, hbridge n]; congr 1
  refine stieltjesPairingIcc_nonanticipative ⟨t.coe_nonneg, ht⟩ hK_bv hK_rc
    (fun s hs ↦ by rw [hK_zero s hs.1, hK_zero (t : ℝ) le_rfl]) fun s hs ↦ ?_
  rw [pathToIcc_of_continuous (hMn_cont n), pathToIcc_of_continuous hM_cont]
  let s_nn : ℝ≥0 := ⟨s.1, s.2.1⟩
  have hs_nn_le : s_nn ≤ t := show (s_nn : ℝ) ≤ (t : ℝ) from hs
  have hs_le : (s_nn : WithTop ℝ≥0) ≤ τ n ω := (WithTop.coe_le_coe.mpr hs_nn_le).trans hn.le
  exact (hstopH n s_nn).symm.trans (stoppedProcess_eq_of_le hs_le)

end StochasticIBPBridge

end Papers.arxiv_2112_14189
