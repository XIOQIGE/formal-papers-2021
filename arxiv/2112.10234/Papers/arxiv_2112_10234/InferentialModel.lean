module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cella, Ryan Martin, "Valid
   inferential models for prediction in supervised learning problems", arXiv:2112.10234v2,
   https://arxiv.org/abs/2112.10234, DOI: https://doi.org/10.1016/j.ijar.2022.08.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10234.RankScore
public import Papers.arxiv_2112_10234.Validity

/-!
# Generalized Inferential Model Construction and Conformal Rank Calibration

This module formalizes the generalized Bayes upper-envelope predictor, the three-step generalized
Inferential Model (IM) construction for supervised prediction, finite-nested consonance and uniform
predictive validity of IM predictors, and the rank-association conformal transducer bridge from
Leonardo Cella and Ryan Martin, *Valid inferential models for prediction in supervised learning
problems* (`arXiv:2112.10234v2`, Sections 5 and 6).

## Main declarations

* **Generalized Bayes envelope**: `kernelEnvelopePredictor`, `kernelEnvelopePredictor_lower`,
  `isValidPredictor_kernelEnvelopePredictor`.
* **Three-step IM capacities and contours**: `imPointFocal`, `imCombinedFocal`, `imLower`,
  `imUpper`, `prsContour`, `imContour`, `imContour_eq_prsContour`,
  `imUpper_eq_sSup_imContour_of_finite_nested`, `exists_imContour_eq_one_of_finite_nested`,
  `sSup_imContour_eq_one_of_finite_nested`.
* **Bundled IM predictors and uniform validity**: `imPredictor`, `imPredictorAE`,
  `isConsonantPredictor_imPredictor_of_finite_nested`,
  `map_imPredictorAE_contour_eq_discreteUnifGrid`, `isUniformlyValidPredictor_imPredictorAE`,
  `isUniformlyValidPredictor_imPredictor`,
  `isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe`,
  `isUniformlyValidPredictor_imPredictor_of_stochasticallyLe`.
* **Rank association, prefix PRS, and conformal transducer**: `rankAssoc`, `prefixPRS`,
  `conformalTransducer`, `imContour_rankAssoc_prefixPRS_eq_conformalTransducer`,
  `imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer`,
  `map_conformalTransducer_eq_discreteUnifGrid`,
  `stochasticallyLe_discreteUnifGrid_map_conformalTransducer`,
  `measureReal_conformalTransducer_le_floor_div`, `measureReal_conformalTransducer_le`.

## Source correspondence

* Section 5, `\eqref{eq:gbayes}`: `kernelEnvelopePredictor`, `kernelEnvelopePredictor_upper`,
  `kernelEnvelopePredictor_lower`, `isValidPredictor_kernelEnvelopePredictor`.
* Section 5 (`\label{S:IM}`), `\eqref{eq:astep}`, `\eqref{eq:im.output}`, `\eqref{eq:contour}`,
  `\eqref{eq:prs.valid}`, `\label{thm:valid}`: `imPointFocal`, `imCombinedFocal`, `imLower`,
  `imLower_eq_measureReal_subset`, `imUpper`, `imUpper_eq_plausibility`,
  `imLower_eq_one_sub_imUpper_compl`, `prsContour`, `imContour`, `imContour_eq_prsContour`,
  `imUpper_eq_sSup_imContour_of_finite_nested`, `exists_imContour_eq_one_of_finite_nested`,
  `sSup_imContour_eq_one_of_finite_nested`, `imPredictor`, `imPredictorAE`,
  `isConsonantPredictor_imPredictor_of_finite_nested`,
  `map_imPredictorAE_contour_eq_discreteUnifGrid`, `isUniformlyValidPredictor_imPredictorAE`,
  `isUniformlyValidPredictor_imPredictor`,
  `isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe`,
  `isUniformlyValidPredictor_imPredictor_of_stochasticallyLe`.
* Section 6, `\eqref{eq:astepCPrank}`, `\eqref{eq:S}`, `\eqref{eq:contourfunc}`: `rankAssoc`,
  `prefixPRS`, `map_prsContour_prefixPRS_unifRankMeasure`, `conformalTransducer`,
  `imContour_rankAssoc_prefixPRS_eq_conformalTransducer`,
  `imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer`,
  `map_conformalTransducer_eq_discreteUnifGrid`,
  `stochasticallyLe_discreteUnifGrid_map_conformalTransducer`,
  `measureReal_conformalTransducer_le_floor_div`, `measureReal_conformalTransducer_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal ProbabilityTheory

namespace Papers.arxiv_2112_10234

/-! ### 1. Generalized Bayes upper-envelope probabilistic predictor -/

section KernelEnvelope

variable {𝒳 𝒴 ι : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Nonempty ι]
variable (κ : ι → ∀ n : ℕ, Kernel ((Fin n → 𝒳 × 𝒴) × 𝒳) 𝒴) [∀ i n, IsMarkovKernel (κ i n)]
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ sSup (Set.range fun i : ι ↦ (κ i n p).real A)))

/-- Generalized Bayes upper-envelope probabilistic predictor taking the pointwise supremum
`sSup (Set.range fun i ↦ (κ i n (z, x)).real A)` across a nonempty family of Markov kernels. -/
noncomputable def kernelEnvelopePredictor : ProbabilisticPredictor 𝒳 𝒴 where
  upper n z x A := sSup (Set.range fun i : ι ↦ (κ i n (z, x)).real A)
  upper_empty _ _ _ := by simp [measureReal_empty]
  upper_univ _ _ _ := by simp [probReal_univ]
  upper_mono n z x {_ B} _ _ hAB := by
    have hB : BddAbove (Set.range fun i : ι ↦ (κ i n (z, x)).real B) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩; exact (measureReal_mono hAB).trans (le_csSup hB ⟨i, rfl⟩)
  upper_union_le n z x {A B} _ _ := by
    have hA : BddAbove (Set.range fun i : ι ↦ (κ i n (z, x)).real A) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one⟩
    have hB : BddAbove (Set.range fun i : ι ↦ (κ i n (z, x)).real B) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact (measureReal_union_le A B).trans
      (add_le_add (le_csSup hA ⟨i, rfl⟩) (le_csSup hB ⟨i, rfl⟩))
  measurable_upper := h_meas

theorem kernelEnvelopePredictor_def (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (kernelEnvelopePredictor κ h_meas).upper n z x A =
      sSup (Set.range fun i : ι ↦ (κ i n (z, x)).real A) := rfl

@[simp, grind =] theorem kernelEnvelopePredictor_upper (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : (kernelEnvelopePredictor κ h_meas).upper n z x A =
      sSup (Set.range fun i : ι ↦ (κ i n (z, x)).real A) := rfl

/-- On any measurable assertion `A`, the conjugate lower probability of `kernelEnvelopePredictor`
equals `sInf (Set.range fun i ↦ (κ i n (z, x)).real A)`. -/
theorem kernelEnvelopePredictor_lower (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴}
    (hA : MeasurableSet A) : (kernelEnvelopePredictor κ h_meas).lower n z x A =
      sInf (Set.range fun i : ι ↦ (κ i n (z, x)).real A) := by
  rw [ProbabilisticPredictor.lower_def, kernelEnvelopePredictor_upper]
  have hCompl : (fun i : ι ↦ (κ i n (z, x)).real Aᶜ) =
      fun i : ι ↦ 1 - (κ i n (z, x)).real A := funext fun _ ↦ probReal_compl_eq_one_sub hA
  rw [hCompl]
  have hBddSup : BddAbove (Set.range fun i : ι ↦ 1 - (κ i n (z, x)).real A) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; linarith [@measureReal_nonneg _ _ (κ i n (z, x)) A]⟩
  have hBddInf : BddBelow (Set.range fun i : ι ↦ (κ i n (z, x)).real A) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact measureReal_nonneg⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨i, rfl⟩; linarith [le_csSup hBddSup ⟨i, rfl⟩]
  · have hSupLe : sSup (Set.range fun i : ι ↦ 1 - (κ i n (z, x)).real A) ≤
        1 - sInf (Set.range fun i : ι ↦ (κ i n (z, x)).real A) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨i, rfl⟩; linarith [csInf_le hBddInf ⟨i, rfl⟩]
    linarith

/-- Marginal predictive validity of `kernelEnvelopePredictor` when each model law's conditional
response probability given `obsContext n` is realized a.e. by some member `κ i n`. -/
theorem isValidPredictor_kernelEnvelopePredictor
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hModel : ∀ P ∈ M, ∀ n ≥ 1, ∃ i : ι, ∀ {A : Set 𝒴}, MeasurableSet A →
      (fun ω ↦ (κ i n (obsContext n ω)).real A) =ᵐ[P]
        P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n | obsContextMeasurableSpace 𝒳 𝒴 n]) :
    IsValidPredictor M (kernelEnvelopePredictor κ h_meas) := by
  rw [isValidPredictor_iff_condExp hProb]
  intro α hα n hn A hA P hP
  have : IsProbabilityMeasure P := hProb P hP
  obtain ⟨i, hi⟩ := hModel P hP n hn
  let pred := kernelEnvelopePredictor κ h_meas
  let S : Set (ℕ → 𝒳 × 𝒴) := {ω | pred.upper n (obsPrefix n ω) (nextFeature n ω) A ≤ α}
  have hS_eq : S = ((fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ pred.upper n p.1 p.2 A) ∘ obsContext n) ⁻¹'
      Set.Iic α := by ext ω; simp [S, obsContext_fst, obsContext_snd]
  have hS_meas : MeasurableSet S :=
    hS_eq ▸ measurableSet_Iic.preimage ((pred.measurable_upper n hA).comp (measurable_obsContext n))
  have hAE : ∀ᵐ ω ∂P.restrict S,
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ≤ α := by
    rw [ae_restrict_iff' hS_meas]
    filter_upwards [(hi hA).symm] with ω hω hωS
    rw [hω, obsContext_def]
    have hBdd : BddAbove (Set.range fun j : ι ↦
        (κ j n (obsPrefix n ω, nextFeature n ω)).real A) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩
    exact (le_csSup hBdd ⟨i, rfl⟩).trans hωS
  calc
    ∫ ω in S, P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ nextResponse n |
        obsContextMeasurableSpace 𝒳 𝒴 n] ω ∂P ≤ ∫ _ in S, α ∂P :=
      setIntegral_mono_ae_restrict integrable_condExp.integrableOn
        (integrableOn_const (by finiteness)) hAE
    _ = P.real S * α := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * α := mul_le_mul_of_nonneg_right measureReal_le_one hα.1
    _ = α := one_mul α

end KernelEnvelope

/-! ### 2. Three-step generalized IM construction: A-step, P-step, and C-step -/

section FocalSets

variable {𝒳 𝒴 𝒰 : Type*} {n : ℕ}

/-- A-step point-focal response set `𝒴_x^n(u) = {y ∈ 𝒴 | φ z (x, y) = u}` induced by `φ`. -/
def imPointFocal (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (u : 𝒰) :
    Set 𝒴 := {y : 𝒴 | φ z (x, y) = u}

theorem imPointFocal_def (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (u : 𝒰) : imPointFocal φ z x u = {y : 𝒴 | φ z (x, y) = u} := rfl

@[simp, grind =] theorem mem_imPointFocal_iff {φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰}
    {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {u : 𝒰} {y : 𝒴} :
    y ∈ imPointFocal φ z x u ↔ φ z (x, y) = u := Iff.rfl

/-- C-step combined response focal set `𝒴_x^n(S) = ⋃ u ∈ S, 𝒴_x^n(u)` bridged to
`ProbabilityTheory.combinedFocalSet`. -/
def imCombinedFocal (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (S : Set 𝒰) : Set 𝒴 :=
  combinedFocalSet (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) (z, x) S

theorem imCombinedFocal_def (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (S : Set 𝒰) : imCombinedFocal φ z x S =
      combinedFocalSet (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) (z, x) S := rfl

@[simp, grind =] theorem mem_imCombinedFocal_iff {φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰}
    {z : Fin n → 𝒳 × 𝒴} {x : 𝒳} {S : Set 𝒰} {y : 𝒴} :
    y ∈ imCombinedFocal φ z x S ↔ φ z (x, y) ∈ S := by
  rw [imCombinedFocal_def, mem_combinedFocalSet_iff]; simp

/-- Explicit fiber-preimage characterization `imCombinedFocal φ z x S = {y | φ z (x, y) ∈ S}`. -/
theorem imCombinedFocal_eq_setOf (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (z : Fin n → 𝒳 × 𝒴)
    (x : 𝒳) (S : Set 𝒰) : imCombinedFocal φ z x S = {y : 𝒴 | φ z (x, y) ∈ S} :=
  Set.ext fun _ ↦ mem_imCombinedFocal_iff

/-- Monotonicity of `imCombinedFocal` in the auxiliary subset `S`. -/
theorem imCombinedFocal_mono {φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳}
    {S₁ S₂ : Set 𝒰} (h : S₁ ⊆ S₂) : imCombinedFocal φ z x S₁ ⊆ imCombinedFocal φ z x S₂ :=
  combinedFocalSet_mono h

end FocalSets

section Capacities

variable {Ω_aux 𝒳 𝒴 𝒰 : Type*} [MeasurableSpace Ω_aux] {n : ℕ}

section GeneralMeasure

variable (R : Measure Ω_aux) (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰)
variable (U : PredictiveRandomSet Ω_aux 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)

/-- Lower predictive probability (belief) `Π̲_x^n(A)` of the three-step IM construction. -/
noncomputable def imLower (A : Set 𝒴) : ℝ :=
  belief R (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) U A (z, x)

theorem imLower_def (A : Set 𝒴) : imLower R φ U z x A =
    belief R (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) U A (z, x) := rfl

/-- C-step containment representation `imLower R φ U z x A = R.real {ω' | 𝒴_x^n(U(ω')) ⊆ A}`. -/
theorem imLower_eq_measureReal_subset (A : Set 𝒴) :
    imLower R φ U z x A = R.real {ω' | imCombinedFocal φ z x (U.carrier ω') ⊆ A} := by
  rw [imLower_def, belief_eq_measureReal_combinedFocalSet]; rfl

/-- Upper predictive probability `Π̅_x^n(A) = R.real {ω' | (𝒴_x^n(U(ω')) ∩ A).Nonempty}`. -/
noncomputable def imUpper (A : Set 𝒴) : ℝ :=
  R.real {ω' | (imCombinedFocal φ z x (U.carrier ω') ∩ A).Nonempty}

theorem imUpper_def : imUpper R φ U z x =
    fun A ↦ R.real {ω' | (imCombinedFocal φ z x (U.carrier ω') ∩ A).Nonempty} := rfl

@[simp, grind =] theorem imUpper_apply (A : Set 𝒴) :
    imUpper R φ U z x A = R.real {ω' | (imCombinedFocal φ z x (U.carrier ω') ∩ A).Nonempty} := rfl

/-- `imUpper` assigns `0` to the empty response assertion. -/
theorem imUpper_empty : imUpper R φ U z x ∅ = 0 := by simp

/-- `imUpper` is nonnegative for any auxiliary measure `R`. -/
theorem imUpper_nonneg (A : Set 𝒴) : 0 ≤ imUpper R φ U z x A := by
  rw [imUpper_apply]; exact measureReal_nonneg

/-- Binary subadditivity of `imUpper` under any auxiliary measure `R`. -/
theorem imUpper_union_le (A B : Set 𝒴) :
    imUpper R φ U z x (A ∪ B) ≤ imUpper R φ U z x A + imUpper R φ U z x B := by
  rw [imUpper_apply, imUpper_apply, imUpper_apply]
  have hEq : {ω' : Ω_aux | (imCombinedFocal φ z x (U.carrier ω') ∩ (A ∪ B)).Nonempty} =
      {ω' : Ω_aux | (imCombinedFocal φ z x (U.carrier ω') ∩ A).Nonempty} ∪
        {ω' : Ω_aux | (imCombinedFocal φ z x (U.carrier ω') ∩ B).Nonempty} := by
    ext ω'; simp [Set.inter_union_distrib_left, Set.union_nonempty]
  rw [hEq]; exact measureReal_union_le _ _

end GeneralMeasure

/-- Monotonicity of `imUpper` across arbitrary subsets `A ⊆ B` under a finite measure `R`. -/
theorem imUpper_mono (R : Measure Ω_aux) [IsFiniteMeasure R]
    (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (U : PredictiveRandomSet Ω_aux 𝒰)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A B : Set 𝒴} (hAB : A ⊆ B) :
    imUpper R φ U z x A ≤ imUpper R φ U z x B := by
  rw [imUpper_apply, imUpper_apply]
  exact measureReal_mono fun _ hω' ↦ hω'.mono (Set.inter_subset_inter_right _ hAB)

section ProbabilityMeasure

variable (R : Measure Ω_aux) [IsProbabilityMeasure R] (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰)
variable (U : PredictiveRandomSet Ω_aux 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)

/-- Under a probability measure `R`, `imUpper` never exceeds `1`. -/
theorem imUpper_le_one (A : Set 𝒴) : imUpper R φ U z x A ≤ 1 := by
  rw [imUpper_apply]; exact measureReal_le_one

/-- When `imCombinedFocal` is `R`-a.e. nonempty under `R`, `imUpper` at `Set.univ` equals `1`. -/
theorem imUpper_univ_eq_one (h_ne : ∀ᵐ ω' ∂R, (imCombinedFocal φ z x (U.carrier ω')).Nonempty) :
    imUpper R φ U z x Set.univ = 1 := by
  rw [imUpper_apply]; simp only [Set.inter_univ]
  let E : Set Ω_aux := {ω' | (imCombinedFocal φ z x (U.carrier ω')).Nonempty}
  have hCompl : R Eᶜ = 0 := mem_ae_iff.mp h_ne
  have hGe : (1 : ℝ≥0∞) ≤ R E := calc
    (1 : ℝ≥0∞) = R (E ∪ Eᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ R E + R Eᶜ := measure_union_le E Eᶜ
    _ = R E := by rw [hCompl, add_zero]
  simp [E, measureReal_def, le_antisymm prob_le_one hGe]

/-- When `{ω' | imCombinedFocal φ z x (U.carrier ω') ⊆ Aᶜ}` is measurable, `imUpper` agrees with
`ProbabilityTheory.plausibility`. -/
theorem imUpper_eq_plausibility (A : Set 𝒴)
    (hm : MeasurableSet {ω' : Ω_aux | imCombinedFocal φ z x (U.carrier ω') ⊆ Aᶜ}) :
    imUpper R φ U z x A =
      plausibility R (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) U A (z, x) := by
  have hm' : MeasurableSet {ω' : Ω_aux | U.carrier ω' ⊆
      aEvent (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) Aᶜ (z, x)} := by
    simpa only [imCombinedFocal_def, combinedFocalSet_subset_iff] using hm
  exact (plausibility_eq_measureReal_inter R
    (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imPointFocal φ p.1 p.2) U A (z, x) hm').symm

/-- Conjugacy `imLower R φ U z x A = 1 - imUpper R φ U z x Aᶜ` when `{ω' | 𝒴_x^n(U(ω')) ⊆ A}` is
measurable under `R`. -/
theorem imLower_eq_one_sub_imUpper_compl (A : Set 𝒴)
    (hm : MeasurableSet {ω' : Ω_aux | imCombinedFocal φ z x (U.carrier ω') ⊆ A}) :
    imLower R φ U z x A = 1 - imUpper R φ U z x Aᶜ := by
  have hmCompl : MeasurableSet {ω' : Ω_aux | imCombinedFocal φ z x (U.carrier ω') ⊆ Aᶜᶜ} := by
    simpa only [compl_compl] using hm
  rw [imUpper_eq_plausibility R φ U z x Aᶜ hmCompl, plausibility_def, compl_compl, ← imLower_def]
  ring

end ProbabilityMeasure

end Capacities

/-! ### 3. Auxiliary/response plausibility contours and finite-nested consonance -/

/-- Contour function `f(u) = R.real {ω' | u ∈ U.carrier ω'}` of an auxiliary random set `U`. -/
noncomputable def prsContour {Ω_aux 𝒰 : Type*} [MeasurableSpace Ω_aux]
    (R : Measure Ω_aux) (U : PredictiveRandomSet Ω_aux 𝒰) (u : 𝒰) : ℝ :=
  R.real {ω' | u ∈ U.carrier ω'}

theorem prsContour_def {Ω_aux 𝒰 : Type*} [MeasurableSpace Ω_aux]
    (R : Measure Ω_aux) (U : PredictiveRandomSet Ω_aux 𝒰) :
    prsContour R U = fun u ↦ R.real {ω' | u ∈ U.carrier ω'} := rfl

@[simp, grind =] theorem prsContour_apply {Ω_aux 𝒰 : Type*} [MeasurableSpace Ω_aux]
    (R : Measure Ω_aux) (U : PredictiveRandomSet Ω_aux 𝒰) (u : 𝒰) :
    prsContour R U u = R.real {ω' | u ∈ U.carrier ω'} := rfl

/-- Under a probability measure `R`, `prsContour` is bounded above by `1`. -/
theorem prsContour_le_one {Ω_aux 𝒰 : Type*} [MeasurableSpace Ω_aux]
    (R : Measure Ω_aux) [IsProbabilityMeasure R] (U : PredictiveRandomSet Ω_aux 𝒰) (u : 𝒰) :
    prsContour R U u ≤ 1 := by rw [prsContour_apply]; exact measureReal_le_one

section ResponseContour

variable {Ω_aux 𝒳 𝒴 𝒰 : Type*} [MeasurableSpace Ω_aux] {n : ℕ}

section GeneralContour

variable (R : Measure Ω_aux) (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰)
variable (U : PredictiveRandomSet Ω_aux 𝒰) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴)

/-- Plausibility contour `π_x^n(y) = R.real {ω' | y ∈ 𝒴_x^n(U(ω'))}` of the C-step random set. -/
noncomputable def imContour : ℝ := R.real {ω' | y ∈ imCombinedFocal φ z x (U.carrier ω')}

theorem imContour_def :
    imContour R φ U z x y = R.real {ω' | y ∈ imCombinedFocal φ z x (U.carrier ω')} := rfl

/-- The C-step plausibility contour at `y` coincides with `imUpper` evaluated at `{y}`. -/
theorem imContour_eq_imUpper_singleton : imContour R φ U z x y = imUpper R φ U z x {y} := by
  rw [imContour_def, imUpper_apply]; congr 1; ext ω'; simp

/-- Fundamental A/P/C contour composition `imContour R φ U z x y = prsContour R U (φ z (x, y))`. -/
@[simp, grind =] theorem imContour_eq_prsContour :
    imContour R φ U z x y = prsContour R U (φ z (x, y)) := by
  rw [imContour_def, prsContour_apply]; simp only [mem_imCombinedFocal_iff]

end GeneralContour

private lemma sSup_imContour_le_imUpper (R : Measure Ω_aux) [IsFiniteMeasure R]
    (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (U : PredictiveRandomSet Ω_aux 𝒰)
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    sSup (imContour R φ U z x '' A) ≤ imUpper R φ U z x A := by
  refine Real.sSup_le (Set.forall_mem_image.2 fun y hy ↦ ?_) (imUpper_nonneg R φ U z x A)
  rw [imContour_eq_imUpper_singleton]
  exact imUpper_mono R φ U z x (Set.singleton_subset_iff.mpr hy)

end ResponseContour

private lemma measureReal_le_of_forall_mem_finset {Ω : Type*} [MeasurableSpace Ω]
    {R : Measure Ω} [IsFiniteMeasure R] {F : Finset Ω} (hF : R (F : Set Ω)ᶜ = 0)
    {E₁ E₂ : Set Ω} (h : ∀ ω' ∈ F, R {ω'} ≠ 0 → ω' ∈ E₁ → ω' ∈ E₂) : R.real E₁ ≤ R.real E₂ := by
  classical
  let Z : Finset Ω := F.filter fun ω' ↦ R {ω'} = 0
  have hZ_null : R (Z : Set Ω) = 0 := by
    have hUnion : (Z : Set Ω) = ⋃ ω' ∈ (Z : Set Ω), {ω'} := by ext ω'; simp
    rw [hUnion, measure_biUnion_null_iff Z.finite_toSet.countable]
    exact fun _ hω' ↦ (Finset.mem_filter.mp hω').2
  have hSub : E₁ ⊆ E₂ ∪ (Z : Set Ω) ∪ (F : Set Ω)ᶜ := fun ω' hω'₁ ↦ by
    by_cases hω'F : ω' ∈ F
    · by_cases hω'0 : R {ω'} = 0
      · exact Or.inl (Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hω'F, hω'0⟩)))
      · exact Or.inl (Or.inl (h ω' hω'F hω'0 hω'₁))
    · exact Or.inr hω'F
  have hMeasLe : R E₁ ≤ R E₂ := calc
    R E₁ ≤ R (E₂ ∪ (Z : Set Ω) ∪ (F : Set Ω)ᶜ) := measure_mono hSub
    _ ≤ R (E₂ ∪ (Z : Set Ω)) + R (F : Set Ω)ᶜ := measure_union_le _ _
    _ ≤ R E₂ + R (Z : Set Ω) + R (F : Set Ω)ᶜ := add_le_add (measure_union_le _ _) le_rfl
    _ = R E₂ := by rw [hZ_null, hF, add_zero, add_zero]
  exact ENNReal.toReal_mono (measure_ne_top R E₂) hMeasLe

private lemma exists_mem_finset_carrier_subset_of_isNestedFamily {Ω Aux : Type*}
    {c : Ω → Set Aux} {G : Finset Ω} (hG : G.Nonempty)
    (hNest : IsNestedFamily (c '' (G : Set Ω))) : ∃ ω₀ ∈ G, ∀ ω' ∈ G, c ω₀ ⊆ c ω' := by
  induction G using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hG).elim
  | cons a s has ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, Finset.mem_cons_self a ∅, fun ω' hω' ↦ ?_⟩
      simp only [Finset.cons_empty, Finset.mem_singleton] at hω'; rw [hω']
    · have hsNest : IsNestedFamily (c '' (s : Set Ω)) :=
        hNest.mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_cons has)))
      obtain ⟨ω₀, hω₀s, hmin⟩ := ih hs hsNest
      rcases hNest (c a) ⟨a, Finset.mem_coe.mpr (Finset.mem_cons_self a s), rfl⟩
        (c ω₀) ⟨ω₀, Finset.mem_coe.mpr (Finset.mem_cons_of_mem hω₀s), rfl⟩ with ha₀ | h₀a
      · refine ⟨a, Finset.mem_cons_self a s, fun ω' hω' ↦ ?_⟩
        rcases Finset.mem_cons.mp hω' with rfl | hω's
        exacts [Set.Subset.rfl, ha₀.trans (hmin ω' hω's)]
      · refine ⟨ω₀, Finset.mem_cons_of_mem hω₀s, fun ω' hω' ↦ ?_⟩
        rcases Finset.mem_cons.mp hω' with rfl | hω's
        exacts [h₀a, hmin ω' hω's]

section FiniteNested

variable {Ω_aux 𝒳 𝒴 𝒰 : Type*} [MeasurableSpace Ω_aux]
variable (R : Measure Ω_aux) [IsProbabilityMeasure R] {n : ℕ}
variable (φ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰) (U : PredictiveRandomSet Ω_aux 𝒰)

private lemma exists_mem_imContour_ge_imUpper_of_pos {F : Finset Ω_aux}
    (hF_supp : R (F : Set Ω_aux)ᶜ = 0) (hF_nest : IsNestedFamily (U.carrier '' (F : Set Ω_aux)))
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) {A : Set 𝒴} (hPosUpper : 0 < imUpper R φ U z x A) :
    ∃ y₀ ∈ A, imUpper R φ U z x A ≤ imContour R φ U z x y₀ := by
  classical
  let Fpos := F.filter fun ω' ↦ R {ω'} ≠ 0 ∧ (imCombinedFocal φ z x (U.carrier ω') ∩ A).Nonempty
  have hPos : Fpos.Nonempty := by
    by_contra hNotPos; rw [Finset.not_nonempty_iff_eq_empty] at hNotPos
    have hLeZero : imUpper R φ U z x A ≤ 0 := by
      rw [imUpper_apply, ← measureReal_empty (μ := R)]
      exact measureReal_le_of_forall_mem_finset hF_supp fun ω' hω'F hω'0 hω'Hit ↦
        (Finset.notMem_empty ω' (hNotPos ▸ Finset.mem_filter.mpr ⟨hω'F, hω'0, hω'Hit⟩)).elim
    linarith
  have hPosNest : IsNestedFamily (U.carrier '' (Fpos : Set Ω_aux)) :=
    hF_nest.mono (Set.image_mono (Finset.coe_subset.mpr (Finset.filter_subset _ F)))
  obtain ⟨ω₀, hω₀, hmin⟩ := exists_mem_finset_carrier_subset_of_isNestedFamily hPos hPosNest
  obtain ⟨y₀, hy₀Focal, hy₀A⟩ := (Finset.mem_filter.mp hω₀).2.2
  refine ⟨y₀, hy₀A, ?_⟩
  rw [imUpper_apply, imContour_def]
  exact measureReal_le_of_forall_mem_finset hF_supp fun ω' hω'F hω'0 hω'Hit ↦
    imCombinedFocal_mono (hmin ω' (Finset.mem_filter.mpr ⟨hω'F, hω'0, hω'Hit⟩)) hy₀Focal

/-- Finite-support nested consonance: if `R` is supported on `F : Finset Ω_aux` on which `U.carrier`
is nested, then `imUpper R φ U z x A = sSup (imContour R φ U z x '' A)` for every `A : Set 𝒴`. -/
theorem imUpper_eq_sSup_imContour_of_finite_nested {F : Finset Ω_aux}
    (hF_supp : R (F : Set Ω_aux)ᶜ = 0) (hF_nest : IsNestedFamily (U.carrier '' (F : Set Ω_aux)))
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    imUpper R φ U z x A = sSup (imContour R φ U z x '' A) := by
  refine le_antisymm ?_ (sSup_imContour_le_imUpper R φ U z x A)
  rcases eq_or_lt_of_le (imUpper_nonneg R φ U z x A) with hZero | hPos
  · rw [← hZero]; refine Real.sSup_nonneg (Set.forall_mem_image.2 fun _ _ ↦ ?_)
    rw [imContour_def]; exact measureReal_nonneg
  · obtain ⟨y₀, hy₀A, hLe⟩ :=
      exists_mem_imContour_ge_imUpper_of_pos R φ U hF_supp hF_nest z x hPos
    have hBdd : BddAbove (imContour R φ U z x '' A) :=
      ⟨1, Set.forall_mem_image.2 fun _ _ ↦ imContour_eq_prsContour R φ U z x _ ▸
        prsContour_le_one R U _⟩
    exact hLe.trans (le_csSup hBdd ⟨y₀, hy₀A, rfl⟩)

/-- Under a finitely supported nested predictive random set whose combined focal set is `R`-almost
surely nonempty, some response `y : 𝒴` attains `imContour R φ U z x y = 1`. -/
theorem exists_imContour_eq_one_of_finite_nested {F : Finset Ω_aux}
    (hF_supp : R (F : Set Ω_aux)ᶜ = 0) (hF_nest : IsNestedFamily (U.carrier '' (F : Set Ω_aux)))
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (h_ne : ∀ᵐ ω' ∂R, (imCombinedFocal φ z x (U.carrier ω')).Nonempty) :
    ∃ y : 𝒴, imContour R φ U z x y = 1 := by
  have hOne := imUpper_univ_eq_one R φ U z x h_ne
  obtain ⟨y₀, _, hLe⟩ := exists_mem_imContour_ge_imUpper_of_pos R φ U hF_supp hF_nest z x
    (hOne.symm ▸ zero_lt_one)
  exact ⟨y₀, le_antisymm (imContour_eq_prsContour R φ U z x y₀ ▸ prsContour_le_one R U _)
    (hOne ▸ hLe)⟩

/-- Under a finitely supported nested predictive random set whose combined focal set is `R`-almost
surely nonempty, `sSup (Set.range (imContour R φ U z x)) = 1`. -/
theorem sSup_imContour_eq_one_of_finite_nested {F : Finset Ω_aux}
    (hF_supp : R (F : Set Ω_aux)ᶜ = 0) (hF_nest : IsNestedFamily (U.carrier '' (F : Set Ω_aux)))
    (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (h_ne : ∀ᵐ ω' ∂R, (imCombinedFocal φ z x (U.carrier ω')).Nonempty) :
    sSup (Set.range (imContour R φ U z x)) = 1 := by
  rw [← Set.image_univ, ← imUpper_eq_sSup_imContour_of_finite_nested R φ U hF_supp hF_nest z x,
    imUpper_univ_eq_one R φ U z x h_ne]

end FiniteNested

/-! ### 4. Bundled IM probabilistic predictors and uniform predictive validity -/

section BundledIMPredictors

variable {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
variable {Ω_aux 𝒰 : ℕ → Type*} [∀ n, MeasurableSpace (Ω_aux n)]

private lemma measurable_assoc_obsPrefix [∀ n, MeasurableSpace (𝒰 n)]
    (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n) {n : ℕ}
    (hMeasφ : Measurable (Function.uncurry (φ n))) :
    Measurable (fun ω : ℕ → 𝒳 × 𝒴 ↦ φ n (obsPrefix n ω) (ω n)) :=
  hMeasφ.comp ((measurable_obsPrefix n).prodMk (measurable_pi_apply n))

private lemma measurable_prsContour_comp_assoc [∀ n, MeasurableSpace (𝒰 n)]
    (R : ∀ n, Measure (Ω_aux n)) (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n)
    (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n)) {n : ℕ}
    (hMeasφ : Measurable (Function.uncurry (φ n)))
    (hMeasContour : Measurable (prsContour (R n) (U n))) :
    Measurable (fun ω : ℕ → 𝒳 × 𝒴 ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))) :=
  hMeasContour.comp (measurable_assoc_obsPrefix φ hMeasφ)

section EverywhereNonempty

variable (R : ∀ n, Measure (Ω_aux n)) [∀ n, IsProbabilityMeasure (R n)]
variable (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n) (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n))
variable (h_ne : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
  ∀ᵐ ω' ∂(R n), (imCombinedFocal (φ n) z x ((U n).carrier ω')).Nonempty)
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imUpper (R n) (φ n) (U n) p.1 p.2 A))

/-- Bundled `ProbabilisticPredictor` produced by the three-step IM construction when the combined
random focal set is `R n`-almost surely nonempty at every context `(z, x)`. -/
noncomputable def imPredictor : ProbabilisticPredictor 𝒳 𝒴 where
  upper n z x A := imUpper (R n) (φ n) (U n) z x A
  upper_empty n z x := imUpper_empty (R n) (φ n) (U n) z x
  upper_univ n z x := imUpper_univ_eq_one (R n) (φ n) (U n) z x (h_ne n z x)
  upper_mono n z x {_ _} _ _ hAB := imUpper_mono (R n) (φ n) (U n) z x hAB
  upper_union_le n z x {A B} _ _ := imUpper_union_le (R n) (φ n) (U n) z x A B
  measurable_upper := h_meas

theorem imPredictor_def (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (imPredictor R φ U h_ne h_meas).upper n z x A = imUpper (R n) (φ n) (U n) z x A := rfl

@[simp, grind =] theorem imPredictor_upper (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (imPredictor R φ U h_ne h_meas).upper n z x A = imUpper (R n) (φ n) (U n) z x A := rfl

@[simp, grind =] theorem imPredictor_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (imPredictor R φ U h_ne h_meas).contour n z x y = imContour (R n) (φ n) (U n) z x y := by
  rw [ProbabilisticPredictor.contour_def, imPredictor_upper, ← imContour_eq_imUpper_singleton]

/-- Whenever each `R n` is supported on `F n : Finset (Ω_aux n)` on which `U n` is nested,
`imPredictor` satisfies `IsConsonantPredictor`. -/
theorem isConsonantPredictor_imPredictor_of_finite_nested {F : ∀ n, Finset (Ω_aux n)}
    (hF_supp : ∀ n, R n (F n : Set (Ω_aux n))ᶜ = 0)
    (hF_nest : ∀ n, IsNestedFamily ((U n).carrier '' (F n : Set (Ω_aux n)))) :
    IsConsonantPredictor (imPredictor R φ U h_ne h_meas) := by
  rw [isConsonantPredictor_iff]; intro n z x
  rw [show (imPredictor R φ U h_ne h_meas).contour n z x = imContour (R n) (φ n) (U n) z x from
    funext fun _ ↦ imPredictor_contour R φ U h_ne h_meas n z x _]
  exact ⟨sSup_imContour_eq_one_of_finite_nested (R n) (φ n) (U n) (hF_supp n) (hF_nest n) z x
    (h_ne n z x), fun _ ↦ imUpper_eq_sSup_imContour_of_finite_nested (R n) (φ n) (U n)
      (hF_supp n) (hF_nest n) z x _⟩

/-- Stochastic-dominance uniform predictive validity of the everywhere-nonempty `imPredictor`. -/
theorem isUniformlyValidPredictor_imPredictor_of_stochasticallyLe [∀ n, MeasurableSpace (𝒰 n)]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    IsUniformlyValidPredictor M (imPredictor R φ U h_ne h_meas) := by
  rw [isUniformlyValidPredictor_iff]; intro α hα n hn P hP
  have : IsProbabilityMeasure P := hProb P hP
  have hg := measurable_prsContour_comp_assoc R φ U (hMeasφ n hn) (hMeasContour n hn)
  have hEvent : {ω | (imPredictor R φ U h_ne h_meas).contour n
        (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} =
      (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))) ⁻¹' Set.Iic α := by ext ω; simp
  rw [hEvent, ← map_measureReal_apply hg measurableSet_Iic]
  exact StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid (Nat.le_add_left 1 n)
    (hStoch n hn P hP) hα

/-- Uniform predictive validity of `imPredictor` under exact auxiliary contour calibration. -/
theorem isUniformlyValidPredictor_imPredictor [∀ n, MeasurableSpace (𝒰 n)]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1)) :
    IsUniformlyValidPredictor M (imPredictor R φ U h_ne h_meas) := by
  refine isUniformlyValidPredictor_imPredictor_of_stochasticallyLe R φ U h_ne h_meas
    hProb hMeasφ hMeasContour fun n hn P hP ↦ ?_
  have hComp : (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))) =
      prsContour (R n) (U n) ∘ fun ω ↦ φ n (obsPrefix n ω) (ω n) := rfl
  rw [hComp, ← Measure.map_map (hMeasContour n hn) (measurable_assoc_obsPrefix φ (hMeasφ n hn)),
    hAssoc n hn P hP, hPRS n hn]
  exact fun _ ↦ le_rfl

end EverywhereNonempty

section AlmostEverywhere

variable [Nonempty 𝒴] (R : ∀ n, Measure (Ω_aux n)) [∀ n, IsProbabilityMeasure (R n)]
variable (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n) (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n))
variable (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
  Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imUpper (R n) (φ n) (U n) p.1 p.2 A))

/-- Almost-everywhere normalized IM `ProbabilisticPredictor` evaluating to `imUpper` on contexts
where `imUpper (R n) (φ n) (U n) z x Set.univ = 1` and `vacuousPredictor 𝒳 𝒴` otherwise. -/
noncomputable def imPredictorAE : ProbabilisticPredictor 𝒳 𝒴 where
  upper n z x A := @ite ℝ (imUpper (R n) (φ n) (U n) z x Set.univ = 1) (Classical.propDecidable _)
    (imUpper (R n) (φ n) (U n) z x A) ((vacuousPredictor 𝒳 𝒴).upper n z x A)
  upper_empty _ _ _ := by classical split_ifs <;> simp
  upper_univ _ _ _ := by
    classical split_ifs with h; exacts [h, (vacuousPredictor 𝒳 𝒴).upper_univ _ _ _]
  upper_mono n z x {_ _} hA hB hAB := by
    classical split_ifs
    exacts [imUpper_mono (R n) (φ n) (U n) z x hAB,
      (vacuousPredictor 𝒳 𝒴).upper_mono n z x hA hB hAB]
  upper_union_le n z x {A B} hA hB := by
    classical split_ifs
    exacts [imUpper_union_le (R n) (φ n) (U n) z x A B,
      (vacuousPredictor 𝒳 𝒴).upper_union_le n z x hA hB]
  measurable_upper n {A} hA :=
    Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (h_meas n MeasurableSet.univ))
      (h_meas n hA) ((vacuousPredictor 𝒳 𝒴).measurable_upper n hA)

theorem imPredictorAE_def (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (A : Set 𝒴) :
    (imPredictorAE R φ U h_meas).upper n z x A =
      @ite ℝ (imUpper (R n) (φ n) (U n) z x Set.univ = 1) (Classical.propDecidable _)
        (imUpper (R n) (φ n) (U n) z x A) ((vacuousPredictor 𝒳 𝒴).upper n z x A) := rfl

/-- When `imCombinedFocal` is `R n`-a.e. nonempty at `(z, x)`, `imPredictorAE` equals `imUpper`. -/
theorem imPredictorAE_upper_of_ae_nonempty {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳}
    (h_ne : ∀ᵐ ω' ∂(R n), (imCombinedFocal (φ n) z x ((U n).carrier ω')).Nonempty) (A : Set 𝒴) :
    (imPredictorAE R φ U h_meas).upper n z x A = imUpper (R n) (φ n) (U n) z x A := by
  rw [imPredictorAE_def, ite_eq_left (imUpper_univ_eq_one (R n) (φ n) (U n) z x h_ne)]

/-- When `imCombinedFocal` is `R n`-a.e. nonempty at `(z, x)`, `(imPredictorAE …).contour` equals
`imContour`. -/
theorem imPredictorAE_contour_of_ae_nonempty {n : ℕ} {z : Fin n → 𝒳 × 𝒴} {x : 𝒳}
    (h_ne : ∀ᵐ ω' ∂(R n), (imCombinedFocal (φ n) z x ((U n).carrier ω')).Nonempty) (y : 𝒴) :
    (imPredictorAE R φ U h_meas).contour n z x y = imContour (R n) (φ n) (U n) z x y := by
  rw [ProbabilisticPredictor.contour_def, imPredictorAE_upper_of_ae_nonempty R φ U h_meas h_ne,
    ← imContour_eq_imUpper_singleton]

/-- Pointwise dominance `prsContour ≤ (imPredictorAE …).contour` across all contexts. -/
theorem prsContour_le_imPredictorAE_contour (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    prsContour (R n) (U n) (φ n z (x, y)) ≤ (imPredictorAE R φ U h_meas).contour n z x y := by
  classical rw [ProbabilisticPredictor.contour_def, imPredictorAE_def]
  split_ifs with h
  · rw [← imContour_eq_imUpper_singleton, imContour_eq_prsContour]
  · rw [← ProbabilisticPredictor.contour_def, vacuousPredictor_contour]
    exact prsContour_le_one (R n) (U n) _

/-- Exact discrete-uniform contour pushforward law for `imPredictorAE` under auxiliary contour
calibration and `P`-a.e. `R n`-a.e. nonemptiness of `imCombinedFocal`. -/
theorem map_imPredictorAE_contour_eq_discreteUnifGrid [∀ n, MeasurableSpace (𝒰 n)]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)}
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty)
    {n : ℕ} (hn : n ≥ 1) {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ M) :
    P.map (fun ω ↦ (imPredictorAE R φ U h_meas).contour n
        (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω)) = discreteUnifGrid (n + 1) := by
  have hAE : (fun ω ↦ (imPredictorAE R φ U h_meas).contour n
        (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω)) =ᵐ[P]
      (prsContour (R n) (U n) ∘ fun ω ↦ φ n (obsPrefix n ω) (ω n)) := by
    filter_upwards [hNonempty n hn P hP] with ω hω
    simp only [Function.comp_apply, imPredictorAE_contour_of_ae_nonempty R φ U h_meas hω,
      imContour_eq_prsContour, prod_nextFeature_nextResponse_eq]
  rw [Measure.map_congr hAE, ← Measure.map_map (hMeasContour n hn)
    (measurable_assoc_obsPrefix φ (hMeasφ n hn)), hAssoc n hn P hP, hPRS n hn]

/-- Stochastic-dominance uniform validity of `imPredictorAE`. -/
theorem isUniformlyValidPredictor_imPredictorAE_of_stochasticallyLe [∀ n, MeasurableSpace (𝒰 n)]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hStoch : ∀ n ≥ 1, ∀ P ∈ M, StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))))) :
    IsUniformlyValidPredictor M (imPredictorAE R φ U h_meas) := by
  rw [isUniformlyValidPredictor_iff]; intro α hα n hn P hP
  have : IsProbabilityMeasure P := hProb P hP
  let g : (ℕ → 𝒳 × 𝒴) → ℝ := fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n))
  have hg := measurable_prsContour_comp_assoc R φ U (hMeasφ n hn) (hMeasContour n hn)
  have hSub : {ω | (imPredictorAE R φ U h_meas).contour n
        (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ⊆ g ⁻¹' Set.Iic α := fun ω hω ↦ by
    change prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n)) ≤ α
    rw [← prod_nextFeature_nextResponse_eq n ω]
    exact (prsContour_le_imPredictorAE_contour R φ U h_meas n _ _ _).trans hω
  exact (measureReal_mono hSub).trans ((map_measureReal_apply hg measurableSet_Iic).symm.trans_le
    (StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid (Nat.le_add_left 1 n)
      (hStoch n hn P hP) hα))

/-- Uniform predictive validity of `imPredictorAE` under exact auxiliary contour calibration and
`P`-a.e. `R n`-a.e. nonemptiness of `imCombinedFocal`. -/
theorem isUniformlyValidPredictor_imPredictorAE [∀ n, MeasurableSpace (𝒰 n)]
    {M : Set (Measure (ℕ → 𝒳 × 𝒴))} {Q : ∀ n, Measure (𝒰 n)}
    (hProb : ∀ P ∈ M, IsProbabilityMeasure P)
    (hMeasφ : ∀ n ≥ 1, Measurable (Function.uncurry (φ n)))
    (hMeasContour : ∀ n ≥ 1, Measurable (prsContour (R n) (U n)))
    (hAssoc : ∀ n ≥ 1, ∀ P ∈ M, P.map (fun ω ↦ φ n (obsPrefix n ω) (ω n)) = Q n)
    (hPRS : ∀ n ≥ 1, (Q n).map (prsContour (R n) (U n)) = discreteUnifGrid (n + 1))
    (hNonempty : ∀ n ≥ 1, ∀ P ∈ M, ∀ᵐ ω ∂P, ∀ᵐ ω' ∂(R n),
      (imCombinedFocal (φ n) (obsPrefix n ω) (nextFeature n ω) ((U n).carrier ω')).Nonempty) :
    IsUniformlyValidPredictor M (imPredictorAE R φ U h_meas) := by
  rw [isUniformlyValidPredictor_iff]; intro α hα n hn P hP
  have : IsProbabilityMeasure P := hProb P hP
  let f : (ℕ → 𝒳 × 𝒴) → ℝ := fun ω ↦
    (imPredictorAE R φ U h_meas).contour n (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω)
  have hg := measurable_prsContour_comp_assoc R φ U (hMeasφ n hn) (hMeasContour n hn)
  have hAE : f =ᵐ[P] fun ω ↦ prsContour (R n) (U n) (φ n (obsPrefix n ω) (ω n)) := by
    filter_upwards [hNonempty n hn P hP] with ω hω
    simp only [f, imPredictorAE_contour_of_ae_nonempty R φ U h_meas hω,
      imContour_eq_prsContour, prod_nextFeature_nextResponse_eq]
  have hf : AEMeasurable f P := hg.aemeasurable.congr hAE.symm
  have hMap := map_imPredictorAE_contour_eq_discreteUnifGrid R φ U h_meas
    hMeasφ hMeasContour hAssoc hPRS hNonempty hn hP
  have hStoch : StochasticallyLe (discreteUnifGrid (n + 1)) (P.map f) := hMap ▸ fun _ ↦ le_rfl
  have hEq : P.real {ω | f ω ≤ α} = (P.map f).real (Set.Iic α) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hf measurableSet_Iic]
    rfl
  exact hEq ▸ StochasticallyLe.measureReal_Iic_le_of_discreteUnifGrid (Nat.le_add_left 1 n)
    hStoch hα

end AlmostEverywhere

/-- When `imCombinedFocal` is `R n`-a.e. nonempty everywhere, `imPredictorAE = imPredictor`. -/
theorem imPredictorAE_eq_imPredictor [Nonempty 𝒴]
    (R : ∀ n, Measure (Ω_aux n)) [∀ n, IsProbabilityMeasure (R n)]
    (φ : ∀ n, (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → 𝒰 n) (U : ∀ n, PredictiveRandomSet (Ω_aux n) (𝒰 n))
    (h_ne : ∀ (n : ℕ) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      ∀ᵐ ω' ∂(R n), (imCombinedFocal (φ n) z x ((U n).carrier ω')).Nonempty)
    (h_meas : ∀ (n : ℕ) {A : Set 𝒴}, MeasurableSet A →
      Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 ↦ imUpper (R n) (φ n) (U n) p.1 p.2 A)) :
    imPredictorAE R φ U h_meas = imPredictor R φ U h_ne h_meas :=
  ProbabilisticPredictor.ext fun n z x A ↦
    imPredictorAE_upper_of_ae_nonempty R φ U h_meas (h_ne n z x) A

end BundledIMPredictors

/-! ### 5. Rank association, prefix predictive random set, and conformal transducer -/

section RankAssoc

variable {𝒳 𝒴 β : Type*} [LT β] {n : ℕ} (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)

/-- Ascending-rank association `φ_n(z, zx) = r_{n+1}(T(snoc z zx))` induced by `Ψ`. -/
noncomputable def rankAssoc (z : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) : ℕ :=
  ascendingRank (nonconformityVec Ψ (Fin.snoc z zx)) (Fin.last n)

theorem rankAssoc_def :
    rankAssoc Ψ = fun z zx ↦ ascendingRank (nonconformityVec Ψ (Fin.snoc z zx)) (Fin.last n) := rfl

@[simp, grind =] theorem rankAssoc_apply (z : Fin n → 𝒳 × 𝒴) (zx : 𝒳 × 𝒴) :
    rankAssoc Ψ z zx = ascendingRank (nonconformityVec Ψ (Fin.snoc z zx)) (Fin.last n) := rfl

/-- Along `ω : ℕ → 𝒳 × 𝒴`, `rankAssoc` evaluates `ascendingRank` on `obsPrefix (n + 1) ω`. -/
theorem rankAssoc_obsPrefix_eq (ω : ℕ → 𝒳 × 𝒴) : rankAssoc Ψ (obsPrefix n ω) (ω n) =
      ascendingRank (nonconformityVec Ψ (obsPrefix (n + 1) ω)) (Fin.last n) := by
  rw [rankAssoc_apply, snoc_obsPrefix_eq]

end RankAssoc

/-- Canonical discrete nested predictive random set `prefixPRS n` with carrier `prefixRandomSet`. -/
def prefixPRS (_ : ℕ) : PredictiveRandomSet ℕ ℕ := ⟨prefixRandomSet, Set.range prefixRandomSet⟩

theorem prefixPRS_def (n : ℕ) : prefixPRS n = ⟨prefixRandomSet, Set.range prefixRandomSet⟩ := rfl

@[simp, grind =] theorem prefixPRS_carrier (n u' : ℕ) :
    (prefixPRS n).carrier u' = prefixRandomSet u' := rfl

@[simp, grind =] theorem prefixPRS_support (n : ℕ) :
    (prefixPRS n).support = Set.range prefixRandomSet := rfl

/-- Any image of `(prefixPRS n).carrier` is a nested family (`IsNestedFamily`). -/
theorem isNestedFamily_prefixPRS_image (n : ℕ) (S : Set ℕ) :
    IsNestedFamily ((prefixPRS n).carrier '' S) :=
  isNestedFamily_range_prefixRandomSet.mono (Set.image_subset_range _ _)

/-- Explicit hitting contour of `prefixPRS n` under `unifRankMeasure (n + 1)` on `{1, …, n + 1}`. -/
theorem prsContour_prefixPRS {n u : ℕ} (hu : u ∈ Finset.Icc 1 (n + 1)) :
    prsContour (unifRankMeasure (n + 1)) (prefixPRS n) u = ((n + 2 - u : ℕ) : ℝ) / (n + 1) := by
  rw [prsContour_apply]; exact unifRankMeasure_real_mem_prefixRandomSet hu

/-- Exact P-step calibration of `prefixPRS n` under `unifRankMeasure (n + 1)`. -/
theorem map_prsContour_prefixPRS_unifRankMeasure (n : ℕ) :
    (unifRankMeasure (n + 1)).map (prsContour (unifRankMeasure (n + 1)) (prefixPRS n)) =
      discreteUnifGrid (n + 1) :=
  map_prefixRandomSet_contour_unifRankMeasure n

section LE

variable {𝒳 𝒴 β : Type*} [LE β] {n : ℕ} (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)

/-- Conformal p-value transducer
`π_x^n(y) = |{i ∈ Fin (n + 1) | T_{n+1}(z, (x, y)) ≤ T_i(z, (x, y))}| / (n + 1)`. -/
noncomputable def conformalTransducer (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) : ℝ :=
  (geScoreCount (nonconformityVec Ψ (Fin.snoc z (x, y))) (Fin.last n) : ℝ) / (n + 1)

theorem conformalTransducer_def : conformalTransducer Ψ = fun z x y ↦
    (geScoreCount (nonconformityVec Ψ (Fin.snoc z (x, y))) (Fin.last n) : ℝ) / (n + 1) := rfl

@[simp, grind =] theorem conformalTransducer_apply (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    conformalTransducer Ψ z x y =
      (geScoreCount (nonconformityVec Ψ (Fin.snoc z (x, y))) (Fin.last n) : ℝ) / (n + 1) := rfl

/-- Along `ω : ℕ → 𝒳 × 𝒴`, `conformalTransducer` evaluates on `obsPrefix (n + 1) ω`. -/
theorem conformalTransducer_obsPrefix_eq (ω : ℕ → 𝒳 × 𝒴) :
    conformalTransducer Ψ (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) =
      (geScoreCount (nonconformityVec Ψ (obsPrefix (n + 1) ω)) (Fin.last n) : ℝ) / (n + 1) := by
  rw [conformalTransducer_apply, prod_nextFeature_nextResponse_eq, snoc_obsPrefix_eq]

/-- The conformal transducer is nonnegative. -/
theorem conformalTransducer_nonneg (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    0 ≤ conformalTransducer Ψ z x y := by
  rw [conformalTransducer_apply]; exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- The conformal transducer is bounded above by `1`. -/
theorem conformalTransducer_le_one (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    conformalTransducer Ψ z x y ≤ 1 := by
  rw [conformalTransducer_apply, div_le_one (by positivity)]
  exact_mod_cast geScoreCount_le (nonconformityVec Ψ (Fin.snoc z (x, y))) (Fin.last n)

end LE

/-- On a preorder `β`, the conformal transducer is bounded below by `1 / (n + 1)`. -/
theorem one_div_le_conformalTransducer {𝒳 𝒴 β : Type*} [Preorder β] {n : ℕ}
    (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β) (z : Fin n → 𝒳 × 𝒴) (x : 𝒳) (y : 𝒴) :
    (1 : ℝ) / (n + 1) ≤ conformalTransducer Ψ z x y := by
  rw [conformalTransducer_apply]; gcongr
  exact_mod_cast one_le_geScoreCount (nonconformityVec Ψ (Fin.snoc z (x, y))) (Fin.last n)

section LinearOrder

variable {𝒳 𝒴 β : Type*} [LinearOrder β] {n : ℕ} (Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β)

/-- Exact identity between the three-step IM contour of `(rankAssoc Ψ, prefixPRS n)` and
`conformalTransducer Ψ`. -/
theorem imContour_rankAssoc_prefixPRS_eq_conformalTransducer (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (y : 𝒴) : imContour (unifRankMeasure (n + 1)) (rankAssoc Ψ) (prefixPRS n) z x y =
      conformalTransducer Ψ z x y := by
  rw [imContour_eq_prsContour, prsContour_apply, rankAssoc_apply, conformalTransducer_apply]
  simp_rw [prefixPRS_carrier]
  exact unifRankMeasure_real_ascendingRank_mem_prefixRandomSet
    (nonconformityVec Ψ (Fin.snoc z (x, y)))

/-- Exact consonance identity `imUpper … A = sSup (conformalTransducer Ψ z x '' A)` for every
response subset `A : Set 𝒴`. -/
theorem imUpper_rankAssoc_prefixPRS_eq_sSup_conformalTransducer (z : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (A : Set 𝒴) : imUpper (unifRankMeasure (n + 1)) (rankAssoc Ψ) (prefixPRS n) z x A =
      sSup (conformalTransducer Ψ z x '' A) := by
  have : IsProbabilityMeasure (unifRankMeasure (n + 1)) :=
    isProbabilityMeasure_unifRankMeasure (Nat.le_add_left 1 n)
  have hSupp : unifRankMeasure (n + 1) (Finset.Icc 1 (n + 1) : Set ℕ)ᶜ = 0 := by
    rw [unifRankMeasure_def, ← uniformOn_inter_self (Finset.finite_toSet _),
      Set.inter_compl_self, measure_empty]
  have hNest := isNestedFamily_prefixPRS_image n (Finset.Icc 1 (n + 1) : Set ℕ)
  have hContour : imContour (unifRankMeasure (n + 1)) (rankAssoc Ψ) (prefixPRS n) z x =
      conformalTransducer Ψ z x :=
    funext fun y ↦ imContour_rankAssoc_prefixPRS_eq_conformalTransducer Ψ z x y
  rw [imUpper_eq_sSup_imContour_of_finite_nested (unifRankMeasure (n + 1)) (rankAssoc Ψ)
    (prefixPRS n) hSupp hNest z x A, hContour]

end LinearOrder

private lemma measurable_snoc_pair {𝒵 : Type*} [MeasurableSpace 𝒵] {n : ℕ} :
    Measurable (fun p : (Fin n → 𝒵) × 𝒵 ↦ Fin.snoc (α := fun _ ↦ 𝒵) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc_last] using measurable_snd
  · simpa [Fin.snoc_castSucc, Function.comp_def] using (measurable_pi_apply j).comp measurable_fst

private lemma isExchangeable_nonconformityVec_obsPrefix {𝒳 𝒴 β : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace β] {n : ℕ}
    {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β} (hΨ_symm : IsSymmetricNonconformity Ψ)
    (hΨ_meas : Measurable (Function.uncurry Ψ)) {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) :
    IsExchangeable (fun ω ↦ nonconformityVec Ψ (obsPrefix (n + 1) ω)) P := by
  have hEq : obsPrefix (𝒳 := 𝒳) (𝒴 := 𝒴) (n + 1) = fun ω i ↦ ω i.val :=
    funext fun ω ↦ obsPrefix_def (n + 1) ω
  have hExchPrefix : IsExchangeable (obsPrefix (n + 1)) P :=
    hEq ▸ isExchangeable_prefix_of_fullyExchangeable
      (fullyExchangeable_of_mem_exchangeableModels hP) (n + 1)
  exact IsExchangeable.nonconformityVec hExchPrefix (measurable_obsPrefix (n + 1)) hΨ_symm hΨ_meas

section ExchangeableCalibration

variable {𝒳 𝒴 β : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace β]
variable [LinearOrder β] {n : ℕ} {Ψ : (Fin n → 𝒳 × 𝒴) → 𝒳 × 𝒴 → β}

/-- Joint measurability of `rankAssoc Ψ` when `Ψ` is jointly measurable and `<` is measurable. -/
theorem measurable_rankAssoc (hΨ : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) : Measurable (Function.uncurry (rankAssoc Ψ)) :=
  (measurable_ascendingRank hOrd (Fin.last n)).comp
    ((measurable_nonconformityVec hΨ).comp measurable_snoc_pair)

/-- Joint measurability of `(z, x, y) ↦ conformalTransducer Ψ z x y`. -/
theorem measurable_conformalTransducer (hΨ : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) :
    Measurable (fun p : (Fin n → 𝒳 × 𝒴) × 𝒳 × 𝒴 ↦ conformalTransducer Ψ p.1 p.2.1 p.2.2) :=
  (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) / (n + 1))).comp
    ((measurable_geScoreCount hOrd (Fin.last n)).comp
      ((measurable_nonconformityVec hΨ).comp measurable_snoc_pair))

/-- Tie-free exact discrete-uniform grid calibration of `conformalTransducer` along exchangeable
data paths when `nonconformityVec Ψ (obsPrefix (n + 1) ω)` is `P`-almost surely injective. -/
theorem map_conformalTransducer_eq_discreteUnifGrid (hΨ_symm : IsSymmetricNonconformity Ψ)
    (hΨ_meas : Measurable (Function.uncurry Ψ)) (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ exchangeableModels 𝒳 𝒴)
    (hInj : ∀ᵐ ω ∂P, Function.Injective (nonconformityVec Ψ (obsPrefix (n + 1) ω))) :
    P.map (fun ω ↦ conformalTransducer Ψ (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω)) =
      discreteUnifGrid (n + 1) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_exchangeableModels hP
  simp_rw [conformalTransducer_obsPrefix_eq]
  exact IsExchangeable.map_geScoreCount_div_eq_discreteUnifGrid
    (isExchangeable_nonconformityVec_obsPrefix hΨ_symm hΨ_meas hP)
    ((measurable_nonconformityVec hΨ_meas).comp (measurable_obsPrefix (n + 1))) hOrd hInj

/-- Tie-tolerant stochastic dominance of `conformalTransducer` over `discreteUnifGrid (n + 1)`. -/
theorem stochasticallyLe_discreteUnifGrid_map_conformalTransducer
    (hΨ_symm : IsSymmetricNonconformity Ψ) (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hOrd : MeasurableSet {p : β × β | p.1 < p.2}) {P : Measure (ℕ → 𝒳 × 𝒴)}
    (hP : P ∈ exchangeableModels 𝒳 𝒴) : StochasticallyLe (discreteUnifGrid (n + 1))
      (P.map (fun ω ↦
        conformalTransducer Ψ (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω))) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_exchangeableModels hP
  simp_rw [conformalTransducer_obsPrefix_eq]
  exact IsExchangeable.stochasticallyLe_discreteUnifGrid_map_geScoreCount_div
    (isExchangeable_nonconformityVec_obsPrefix hΨ_symm hΨ_meas hP)
    ((measurable_nonconformityVec hΨ_meas).comp (measurable_obsPrefix (n + 1))) hOrd

/-- Exact finite-sample floor tail bound `⌊(n + 1) α⌋₊ / (n + 1)` for `conformalTransducer`. -/
theorem measureReal_conformalTransducer_le_floor_div (hΨ_symm : IsSymmetricNonconformity Ψ)
    (hΨ_meas : Measurable (Function.uncurry Ψ)) (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ exchangeableModels 𝒳 𝒴) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | conformalTransducer Ψ (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ≤
      (⌊(n + 1 : ℝ) * α⌋₊ : ℝ) / (n + 1) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_exchangeableModels hP
  simp_rw [conformalTransducer_obsPrefix_eq]
  exact IsExchangeable.measureReal_geScoreCount_div_le_floor_div
    (isExchangeable_nonconformityVec_obsPrefix hΨ_symm hΨ_meas hP)
    ((measurable_nonconformityVec hΨ_meas).comp (measurable_obsPrefix (n + 1))) hOrd hα

/-- Nonparametric conformal transducer validity bound `P.real {conformalTransducer … ≤ α} ≤ α`. -/
theorem measureReal_conformalTransducer_le (hΨ_symm : IsSymmetricNonconformity Ψ)
    (hΨ_meas : Measurable (Function.uncurry Ψ)) (hOrd : MeasurableSet {p : β × β | p.1 < p.2})
    {P : Measure (ℕ → 𝒳 × 𝒴)} (hP : P ∈ exchangeableModels 𝒳 𝒴) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | conformalTransducer Ψ (obsPrefix n ω) (nextFeature n ω) (nextResponse n ω) ≤ α} ≤
      α := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_exchangeableModels hP
  simp_rw [conformalTransducer_obsPrefix_eq]
  exact IsExchangeable.measureReal_geScoreCount_div_le
    (isExchangeable_nonconformityVec_obsPrefix hΨ_symm hΨ_meas hP)
    ((measurable_nonconformityVec hΨ_meas).comp (measurable_obsPrefix (n + 1))) hOrd hα

end ExchangeableCalibration

end Papers.arxiv_2112_10234

end
