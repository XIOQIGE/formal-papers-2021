module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue M. Lu, "Householder Dice: A Matrix-Free
   Algorithm for Simulating Dynamics on Gaussian and Random Orthogonal Ensembles",
   arXiv:2101.07464, https://arxiv.org/abs/2101.07464, DOI:
   https://doi.org/10.1109/tit.2021.3114351. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07464.EnsemblesStep
public import Papers.arxiv_2101_07464.EnsemblesSymm
public import Papers.arxiv_2101_07464.EnsemblesBiHaar
public import Papers.arxiv_2101_07464.EnsemblesApps

import Mathlib.Tactic.Ring

/-!
# Other Random Matrix Ensembles and Joint Witness Checks

Top-level formalization for Section 3.4 (`GOE(n)`, `GUE(n)`, bi-invariant `Q = U Σ V` with
``), re-exporting Section 2 end-to-end equivalences (`EnsemblesApps`), and providing
non-vacuous joint witness theorems for `arXiv:2101.07464` (Yue M. Lu, "Householder Dice"),
proved under standard Lean axioms.

## Main declarations

* `hdGoeTrajectory`, `hdGueTrajectory`, `goe_directTrajectory_eq`, `gue_directTrajectory_eq`,
  `thm_goe_hdGaussian`, `thm_gue_hdGaussian`: two-step `GOE(n)` and `GUE(n)` Householder Dice
  equivalences (`2 * T ≤ n`).
* `thm_biHaar_real`, `thm_biHaar_complex`, `thm_uSigmaV_hd_real`: real, complex, and random
  singular-value bi-invariant ensemble equivalences (`Q = U * rectDiagMatrix m n σ * V`).
* `thm_gaussian_real_witness`, `thm_gaussian_complex_witness`, `thm_haar_real_witness`,
  `thm_haar_complex_witness`, `thm_goe_hdGaussian_witness`, `thm_gue_hdGaussian_witness`,
  `thm_uSigmaV_hd_real_witness`: non-vacuous joint witness checks on nontrivial parameters.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07464

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal Matrix NNReal

/-! ### Two-step GOE(n) and GUE(n) equivalences (Section 3.4, ``) -/

section GOEAndGUE

/-- Two-step Householder Dice algorithm for `GOE(n)` (`2 * T ≤ n`). -/
def hdGoeTrajectory {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℝ n n T d initMode mode finalMode)
    (xInit : InitVec ℝ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℝ n n (2 * T) (goeStepMode T)) :
    TrajVec ℝ n n T d initMode mode finalMode :=
  hdSymmGaussTrajectory hT (Real.sqrt 2)⁻¹ f xInit g

theorem hdGoeTrajectory_def {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℝ n n T d initMode mode finalMode)
    (xInit : InitVec ℝ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℝ n n (2 * T) (goeStepMode T)) :
    hdGoeTrajectory hT f xInit g = hdSymmGaussTrajectory hT (Real.sqrt 2)⁻¹ f xInit g := (rfl)

/-- Two-step Householder Dice algorithm for `GUE(n)` (`2 * T ≤ n`). -/
def hdGueTrajectory {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℂ n n T d initMode mode finalMode)
    (xInit : InitVec ℂ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℂ n n (2 * T) (goeStepMode T)) :
    TrajVec ℂ n n T d initMode mode finalMode :=
  hdSymmGaussTrajectory hT (2 : ℝ)⁻¹ f xInit g

theorem hdGueTrajectory_def {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℂ n n T d initMode mode finalMode)
    (xInit : InitVec ℂ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℂ n n (2 * T) (goeStepMode T)) :
    hdGueTrajectory hT f xInit g = hdSymmGaussTrajectory hT (2 : ℝ)⁻¹ f xInit g := (rfl)

/-- Pathwise coupling for `GOE(n)`: direct simulation on `(√2)⁻¹ • (rep + repᵀ)` matches
`hdGoeTrajectory`. -/
theorem goe_directTrajectory_eq {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℝ n n T d initMode mode finalMode)
    (xInit : InitVec ℝ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℝ n n (2 * T) (goeStepMode T)) (G : Matrix (Fin n) (Fin n) ℝ) :
    let fSq : Fin T → (Fin n → ℝ) → (Fin (d + 1) → Fin n → ℝ) → (Fin n → ℝ) :=
      fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
        (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
          (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
    let xInitSq : Fin (d + 1) → Fin n → ℝ :=
      fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
    let rep := symmGaussRep hT (Real.sqrt 2)⁻¹ fSq T le_rfl xInitSq
      (restrictStepVecs (2 * T) le_rfl g) G
    directTrajectory ((Real.sqrt 2)⁻¹ • (rep + repᵀ)) f xInit = hdGoeTrajectory hT f xInit g := by
  intro fSq xInitSq rep
  rw [hdGoeTrajectory_def]
  have h := directTrajectory_symmGaussRep_eq hT (Real.sqrt 2)⁻¹ f xInit g G
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Pathwise coupling for `GUE(n)`: direct simulation on `(1 / 2) • (rep + repᴴ)` matches
`hdGueTrajectory`. -/
theorem gue_directTrajectory_eq {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℂ n n T d initMode mode finalMode)
    (xInit : InitVec ℂ n n T d initMode mode finalMode)
    (g : GaussStepVecs ℂ n n (2 * T) (goeStepMode T)) (G : Matrix (Fin n) (Fin n) ℂ) :
    let fSq : Fin T → (Fin n → ℂ) → (Fin (d + 1) → Fin n → ℂ) → (Fin n → ℂ) :=
      fun t y win ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨d + t.1 + 1, by omega⟩)
        (f t (castVec (outDim_square n (mode t)).symm y) (fun j ↦ castVec
          (trajDim_square n T d initMode mode finalMode ⟨d + t.1 - j.1, by omega⟩).symm (win j)))
    let xInitSq : Fin (d + 1) → Fin n → ℂ :=
      fun i ↦ castVec (trajDim_square n T d initMode mode finalMode ⟨i.1, by omega⟩) (xInit i)
    let rep := symmGaussRep hT (2 : ℝ)⁻¹ fSq T le_rfl xInitSq
      (restrictStepVecs (2 * T) le_rfl g) G
    directTrajectory (((2 : ℝ)⁻¹ : ℂ) • (rep + repᴴ)) f xInit = hdGueTrajectory hT f xInit g := by
  intro fSq xInitSq rep
  rw [hdGueTrajectory_def]
  have h := directTrajectory_symmGaussRep_eq hT (2 : ℝ)⁻¹ f xInit g G
  simpa only [Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_ofNat] using h

/-- **GOE(n) trajectory equivalence** (Section 3.4, ``): for `2 * T ≤ n`,
two-step Gaussian Householder Dice (`hdGoeTrajectory`) matches `directTrajectory` under `GOE(n)`. -/
theorem thm_goe_hdGaussian {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (ν : Measure (InitVec ℝ n n T d initMode mode finalMode))
    (f : StepFn ℝ n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure (gaussianReal 0 1) n n (2 * T) (goeStepMode T))).map
        (fun p ↦ hdGoeTrajectory hT f p.1 p.2) =
      (ν.prod (goeMeasure n)).map (fun p ↦ directTrajectory p.2 f p.1) := by
  have hgoe : (matMeasure (gaussianReal 0 1) n n).map
      (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Real.sqrt 2)⁻¹ • (Q + Qᴴ)) = goeMeasure n := by
    rw [← stdRealMatrixMeasure_eq_matMeasure]
    have hfn : (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ (Real.sqrt 2)⁻¹ • (Q + Qᴴ)) =
        fun Q ↦ (Real.sqrt 2)⁻¹ • (Q + Qᵀ) := by
      funext Q; simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hfn]; exact stdRealMatrixMeasure_symm_eq_goeMeasure n
  have hhd : (fun p : InitVec ℝ n n T d initMode mode finalMode ×
        GaussStepVecs ℝ n n (2 * T) (goeStepMode T) ↦ hdGoeTrajectory hT f p.1 p.2) =
      fun p ↦ hdSymmGaussTrajectory hT (Real.sqrt 2)⁻¹ f p.1 p.2 := by
    funext p; rw [hdGoeTrajectory_def]
  rw [hhd, ← hgoe]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    thm_symmGauss hT (Real.sqrt 2)⁻¹ ν (gaussianReal 0 1) Measure.map_id
      (fun _ _ hU ↦ by rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure hU) f hf

/-- **GUE(n) trajectory equivalence** (Section 3.4, ``): for `2 * T ≤ n`,
two-step Gaussian Householder Dice (`hdGueTrajectory`) matches `directTrajectory` under `GUE(n)`. -/
theorem thm_gue_hdGaussian {n T d : ℕ} (hT : 2 * T ≤ n) {initMode : Fin d → AccessMode}
    {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (ν : Measure (InitVec ℂ n n T d initMode mode finalMode))
    (f : StepFn ℂ n n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t))) :
    (ν.prod (gaussStepMeasure stdComplexGaussian n n (2 * T) (goeStepMode T))).map
        (fun p ↦ hdGueTrajectory hT f p.1 p.2) =
      (ν.prod (gueMeasure n)).map (fun p ↦ directTrajectory p.2 f p.1) := by
  have hgue : (matMeasure stdComplexGaussian n n).map
      (fun Q : Matrix (Fin n) (Fin n) ℂ ↦ ((2 : ℝ)⁻¹ : ℂ) • (Q + Qᴴ)) = gueMeasure n := by
    rw [← stdComplexMatrixMeasure_eq_matMeasure]
    exact stdComplexMatrixMeasure_herm_eq_gueMeasure n
  have hhd : (fun p : InitVec ℂ n n T d initMode mode finalMode ×
        GaussStepVecs ℂ n n (2 * T) (goeStepMode T) ↦ hdGueTrajectory hT f p.1 p.2) =
      fun p ↦ hdSymmGaussTrajectory hT (2 : ℝ)⁻¹ f p.1 p.2 := by
    funext p; rw [hdGueTrajectory_def]
  rw [hhd, ← hgue]
  simpa only [Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_ofNat] using
    thm_symmGauss hT (2 : ℝ)⁻¹ ν stdComplexGaussian map_star_stdComplexGaussian
      (fun _ _ hU ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hU)
      f hf

end GOEAndGUE

/-! ### Bi-invariant `Q = U Σ V` specializations (Section 3.4, ``) -/

section BiHaarSpecializations

/-- Real bi-invariant equivalence (``): `U ~ Haar(O(m))`, `V ~ Haar(O(n))`. -/
theorem thm_biHaar_real {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) ℝ) (f : StepFn ℝ m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec ℝ m n T d initMode mode finalMode)) [IsProbabilityMeasure ν] :
    (ν.prod ((haarStepMeasure (gaussianReal 0 1) m T).prod
        (haarStepMeasure (gaussianReal 0 1) n T))).map
        (fun p ↦ hdBiHaarTrajectory hm hn S f p.1 p.2.1 p.2.2) =
      (ν.prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℝ)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * S * p.2.2.1) f p.1) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact thm_biHaar hm hn S f hf ν (measure_singleton 0) fun p U ↦ by
    rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure_unitary U

/-- Complex bi-invariant equivalence (``): `U ~ Haar(U(m))`, `V ~ Haar(U(n))`. -/
theorem thm_biHaar_complex {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (S : Matrix (Fin m) (Fin n) ℂ) (f : StepFn ℂ m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec ℂ m n T d initMode mode finalMode)) [IsProbabilityMeasure ν] :
    (ν.prod ((haarStepMeasure stdComplexGaussian m T).prod
        (haarStepMeasure stdComplexGaussian n T))).map
        (fun p ↦ hdBiHaarTrajectory hm hn S f p.1 p.2.1 p.2.2) =
      (ν.prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℂ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * S * p.2.2.1) f p.1) :=
  thm_biHaar hm hn S f hf ν stdComplexGaussian_singleton_zero fun p U ↦ by
    rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure_unitary U

/-- Full bi-invariant ensemble equivalence (``, Section 3.4) with random rectangular
diagonal matrix `S = rectDiagMatrix m n σ` drawn from any probability measure `μ_σ`: for
`T ≤ min m n`, coupled two-matrix Householder Dice has the exact same trajectory distribution as
direct simulation on `Q = U * rectDiagMatrix m n σ * V`. -/
theorem thm_uSigmaV_hd_real {m n T d : ℕ} (hm : T ≤ m) (hn : T ≤ n)
    {initMode : Fin d → AccessMode} {mode : Fin T → AccessMode} {finalMode : AccessMode}
    (f : StepFn ℝ m n T d initMode mode finalMode)
    (hf : ∀ t : Fin T, Measurable (Function.uncurry (f t)))
    (ν : Measure (InitVec ℝ m n T d initMode mode finalMode)) [IsProbabilityMeasure ν]
    (μ_σ : Measure (Fin (min m n) → ℝ)) [IsProbabilityMeasure μ_σ] :
    ((ν.prod μ_σ).prod ((haarStepMeasure (gaussianReal 0 1) m T).prod
        (haarStepMeasure (gaussianReal 0 1) n T))).map
        (fun p ↦ hdBiHaarTrajectory hm hn (rectDiagMatrix m n p.1.2) f p.1.1 p.2.1 p.2.2) =
      ((ν.prod μ_σ).prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℝ)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * rectDiagMatrix m n p.1.2 * p.2.2.1) f p.1.1) := by
  let H := (haarStepMeasure (gaussianReal 0 1) m T).prod
    (haarStepMeasure (gaussianReal 0 1) n T)
  let U := (TauCeti.haarProb (Matrix.unitaryGroup (Fin m) ℝ)).prod
    (TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℝ))
  let swL := (measurePreserving_prodAssoc μ_σ ν H).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ_σ)).prod (MeasurePreserving.id H))
  let swR := (measurePreserving_prodAssoc μ_σ ν U).comp
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ_σ)).prod (MeasurePreserving.id U))
  let swLFn : (InitVec ℝ m n T d initMode mode finalMode × (Fin (min m n) → ℝ)) ×
        (HaarStepVecs ℝ m T × HaarStepVecs ℝ n T) →
      (Fin (min m n) → ℝ) × (InitVec ℝ m n T d initMode mode finalMode ×
        (HaarStepVecs ℝ m T × HaarStepVecs ℝ n T)) :=
    MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id
  let swRFn : (InitVec ℝ m n T d initMode mode finalMode × (Fin (min m n) → ℝ)) ×
        (Matrix.unitaryGroup (Fin m) ℝ × Matrix.unitaryGroup (Fin n) ℝ) →
      (Fin (min m n) → ℝ) × (InitVec ℝ m n T d initMode mode finalMode ×
        (Matrix.unitaryGroup (Fin m) ℝ × Matrix.unitaryGroup (Fin n) ℝ)) :=
    MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id
  let F_L : (Fin (min m n) → ℝ) × (InitVec ℝ m n T d initMode mode finalMode ×
      (HaarStepVecs ℝ m T × HaarStepVecs ℝ n T)) →
      TrajVec ℝ m n T d initMode mode finalMode :=
    fun q ↦ hdBiHaarTrajectory hm hn (rectDiagMatrix m n q.1) f q.2.1 q.2.2.1 q.2.2.2
  let F_R : (Fin (min m n) → ℝ) × (InitVec ℝ m n T d initMode mode finalMode ×
      (Matrix.unitaryGroup (Fin m) ℝ × Matrix.unitaryGroup (Fin n) ℝ)) →
      TrajVec ℝ m n T d initMode mode finalMode :=
    fun q ↦ directTrajectory (q.2.2.1.1 * rectDiagMatrix m n q.1 * q.2.2.2.1) f q.2.1
  have hFL : Measurable F_L :=
    (measurable_hdBiHaarTrajectory hm hn f hf).comp
      (((measurable_fst.comp measurable_snd).prodMk
        ((measurable_rectDiagMatrix m n).comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
  have hFR : Measurable F_R := by
    have hmul : Measurable fun q : (Fin (min m n) → ℝ) ×
        (InitVec ℝ m n T d initMode mode finalMode ×
          (Matrix.unitaryGroup (Fin m) ℝ × Matrix.unitaryGroup (Fin n) ℝ)) ↦
        q.2.2.1.1 * rectDiagMatrix m n q.1 * q.2.2.2.1 := by
      refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        (Finset.measurable_sum Finset.univ fun r _ ↦
          ((measurable_matrix_entry i r).comp (measurable_subtype_coe.comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
            ((measurable_matrix_entry r l).comp
              ((measurable_rectDiagMatrix m n).comp measurable_fst))).mul
          ((measurable_matrix_entry l j).comp (measurable_subtype_coe.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    exact (measurable_directTrajectory f hf).comp (hmul.prodMk (measurable_fst.comp measurable_snd))
  have hcompL :
      (fun p : (InitVec ℝ m n T d initMode mode finalMode × (Fin (min m n) → ℝ)) ×
          (HaarStepVecs ℝ m T × HaarStepVecs ℝ n T) ↦
        hdBiHaarTrajectory hm hn (rectDiagMatrix m n p.1.2) f p.1.1 p.2.1 p.2.2) =
      F_L ∘ swLFn := by
    funext ⟨⟨xInit, σ⟩, ⟨gU, gV⟩⟩; rfl
  have hcompR :
      (fun p : (InitVec ℝ m n T d initMode mode finalMode × (Fin (min m n) → ℝ)) ×
          (Matrix.unitaryGroup (Fin m) ℝ × Matrix.unitaryGroup (Fin n) ℝ) ↦
        directTrajectory (p.2.1.1 * rectDiagMatrix m n p.1.2 * p.2.2.1) f p.1.1) =
      F_R ∘ swRFn := by
    funext ⟨⟨xInit, σ⟩, ⟨Um, Vn⟩⟩; rfl
  have hswL_mp : MeasurePreserving swLFn ((ν.prod μ_σ).prod H) (μ_σ.prod (ν.prod H)) := swL
  have hswR_mp : MeasurePreserving swRFn ((ν.prod μ_σ).prod U) (μ_σ.prod (ν.prod U)) := swR
  rw [hcompL, hcompR, ← Measure.map_map hFL hswL_mp.measurable,
    ← Measure.map_map hFR hswR_mp.measurable, hswL_mp.map_eq, hswR_mp.map_eq]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hFL hs, Measure.map_apply hFR hs, Measure.prod_apply (hFL hs),
    Measure.prod_apply (hFR hs)]
  refine lintegral_congr fun σ ↦ ?_
  have hmeasL : Measurable (F_L ∘ Prod.mk σ) := hFL.comp (measurable_const.prodMk measurable_id)
  have hmeasR : Measurable (F_R ∘ Prod.mk σ) := hFR.comp (measurable_const.prodMk measurable_id)
  rw [← Set.preimage_comp, ← Set.preimage_comp, ← Measure.map_apply hmeasL hs,
    ← Measure.map_apply hmeasR hs]
  exact congrArg (fun μ ↦ μ s) (thm_biHaar_real hm hn (rectDiagMatrix m n σ) f hf ν)

end BiHaarSpecializations

/-! ### Non-vacuity joint witness theorems -/

section NonVacuityWitnesses

/-- Mixed access-mode schedule `![.direct, .adjoint]` (`T = 2`). -/
def witnessMode : Fin 2 → AccessMode := ![.direct, .adjoint]

/-- Non-degenerate real nonlinear `StepFn` using `Real.softThreshold` and lag history (`T = 2`,
`d = 1`, `mode = ![.direct, .adjoint]`). -/
def witnessRealStepFn (m n : ℕ) : StepFn ℝ m n 2 1 (fun _ ↦ .direct) witnessMode .direct :=
  fun t yMul win i ↦
    if hi : i.1 < outDim m n (witnessMode t) then
      Real.softThreshold (1 / 2) (yMul ⟨i.1, hi⟩) +
        (if h0 : 0 < trajDim m n (fun _ ↦ .direct) witnessMode .direct ⟨1 + t.1 - 0, by omega⟩ then
          (win 0 ⟨0, h0⟩) ^ 2 else 0) +
        (if h1 : 0 < trajDim m n (fun _ ↦ .direct) witnessMode .direct ⟨1 + t.1 - 1, by omega⟩ then
          (win 1 ⟨0, h1⟩) / 2 else 0)
    else 0

private lemma measurable_witnessRealStepFn (m n : ℕ) :
    ∀ t : Fin 2, Measurable (Function.uncurry (witnessRealStepFn m n t)) := by
  intro t; refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 < outDim m n (witnessMode t)
  · simp only [Function.uncurry_def, witnessRealStepFn, dite_eq_left hi]
    have hA : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦
        Real.softThreshold (1 / 2) (p.1 ⟨i.1, hi⟩) :=
      (Real.continuous_softThreshold (1 / 2)).measurable.comp
        ((measurable_pi_apply (⟨i.1, hi⟩ : Fin (outDim m n (witnessMode t)))).comp
          measurable_fst)
    have hB : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦
        if h0 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
            ⟨1 + t.1 - 0, by omega⟩ then
          (p.2 0 ⟨0, h0⟩) ^ 2 else 0 := by
      by_cases h0 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - 0, by omega⟩
      · simp only [dite_eq_left h0]
        exact ((measurable_pi_apply (⟨0, h0⟩ : Fin _)).comp
          ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)).pow_const 2
      · simp only [dite_eq_right h0]; exact measurable_const
    have hC : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℝ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℝ) ↦
        if h1 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
            ⟨1 + t.1 - 1, by omega⟩ then
          (p.2 1 ⟨0, h1⟩) / 2 else 0 := by
      by_cases h1 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - 1, by omega⟩
      · simp only [dite_eq_left h1]
        exact ((measurable_pi_apply (⟨0, h1⟩ : Fin _)).comp
          ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)).div_const 2
      · simp only [dite_eq_right h1]; exact measurable_const
    exact (hA.add hB).add hC
  · simp only [Function.uncurry_def, witnessRealStepFn, dite_eq_right hi]; exact measurable_const

/-- Non-degenerate complex nonlinear `StepFn` using `Complex.I`, `star`, and lag history
(`T = 2`, `d = 1`, `mode = ![.direct, .adjoint]`). -/
def witnessComplexStepFn (m n : ℕ) : StepFn ℂ m n 2 1 (fun _ ↦ .direct) witnessMode .direct :=
  fun t yMul win i ↦
    if hi : i.1 < outDim m n (witnessMode t) then
      yMul ⟨i.1, hi⟩ * star (yMul ⟨i.1, hi⟩) +
        (if h0 : 0 < trajDim m n (fun _ ↦ .direct) witnessMode .direct ⟨1 + t.1 - 0, by omega⟩ then
          Complex.I * win 0 ⟨0, h0⟩ else 0) +
        (if h1 : 0 < trajDim m n (fun _ ↦ .direct) witnessMode .direct ⟨1 + t.1 - 1, by omega⟩ then
          win 1 ⟨0, h1⟩ / 2 else 0)
    else 0

private lemma measurable_witnessComplexStepFn (m n : ℕ) :
    ∀ t : Fin 2, Measurable (Function.uncurry (witnessComplexStepFn m n t)) := by
  intro t; refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i.1 < outDim m n (witnessMode t)
  · simp only [Function.uncurry_def, witnessComplexStepFn, dite_eq_left hi]
    have hy : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℂ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℂ) ↦ p.1 ⟨i.1, hi⟩ :=
      (measurable_pi_apply (⟨i.1, hi⟩ : Fin (outDim m n (witnessMode t)))).comp measurable_fst
    have hA := hy.mul (continuous_star.measurable.comp hy)
    have hB : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℂ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℂ) ↦
        if h0 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
            ⟨1 + t.1 - 0, by omega⟩ then
          Complex.I * p.2 0 ⟨0, h0⟩ else 0 := by
      by_cases h0 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - 0, by omega⟩
      · simp only [dite_eq_left h0]
        exact measurable_const.mul ((measurable_pi_apply (⟨0, h0⟩ : Fin _)).comp
          ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd))
      · simp only [dite_eq_right h0]; exact measurable_const
    have hC : Measurable fun p : (Fin (outDim m n (witnessMode t)) → ℂ) ×
        (∀ j : Fin 2, Fin (trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - j.1, by omega⟩) → ℂ) ↦
        if h1 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
            ⟨1 + t.1 - 1, by omega⟩ then
          p.2 1 ⟨0, h1⟩ / 2 else 0 := by
      by_cases h1 : 0 < trajDim m n (fun _ : Fin 1 ↦ .direct) witnessMode .direct
          ⟨1 + t.1 - 1, by omega⟩
      · simp only [dite_eq_left h1]
        exact ((measurable_pi_apply (⟨0, h1⟩ : Fin _)).comp
          ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)).div_const 2
      · simp only [dite_eq_right h1]; exact measurable_const
    exact (hA.add hB).add hC
  · simp only [Function.uncurry_def, witnessComplexStepFn, dite_eq_right hi]; exact measurable_const

/-- Nonzero initial history for real/complex rectangular/square witnesses (`d = 1`, `T = 2`). -/
def witnessInitVec (𝕜 : Type*) [RCLike 𝕜] (m n : ℕ) :
    InitVec 𝕜 m n 2 1 (fun _ ↦ .direct) witnessMode .direct :=
  fun i j ↦ ((i.1 + j.1 + 1 : ℕ) : 𝕜)

/-- Nontrivial rectangular singular values `σ = ![2, 1, 1/2]` for `4 × 3` `Q = U Σ V` witness. -/
def witnessSigma : Fin (min 4 3) → ℝ := ![2, 1, (1 / 2 : ℝ)]

/-- Non-degenerate real nonlinear square step function (`n = 4`, `T = 2`, `d = 1`) for
`thm_haar_real`. -/
def witnessSqRealStepFn : Fin 2 → (Fin 4 → ℝ) → (Fin 2 → Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ yMul win i ↦ Real.softThreshold (1 / 2) (yMul i) + (win 0 i) ^ 2 + (win 1 i) / 2

private lemma measurable_witnessSqRealStepFn :
    ∀ t : Fin 2, Measurable (Function.uncurry (witnessSqRealStepFn t)) := fun _ ↦ by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Function.uncurry_def, witnessSqRealStepFn]
  have hy : Measurable fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 4 → ℝ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h1 := (Real.continuous_softThreshold (1 / 2)).measurable.comp hy
  have h2 : Measurable fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 4 → ℝ) ↦ (p.2 0 i) ^ 2 :=
    ((measurable_pi_apply i).comp
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)).pow_const 2
  have h3 : Measurable fun p : (Fin 4 → ℝ) × (Fin 2 → Fin 4 → ℝ) ↦ p.2 1 i / 2 :=
    ((measurable_pi_apply i).comp
      ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)).div_const 2
  exact (h1.add h2).add h3

/-- Non-degenerate complex nonlinear square step function (`n = 4`, `T = 2`, `d = 1`) for
`thm_haar_complex`. -/
def witnessSqComplexStepFn : Fin 2 → (Fin 4 → ℂ) → (Fin 2 → Fin 4 → ℂ) → (Fin 4 → ℂ) :=
  fun _ yMul win i ↦ yMul i * star (yMul i) + Complex.I * win 0 i + win 1 i / 2

private lemma measurable_witnessSqComplexStepFn :
    ∀ t : Fin 2, Measurable (Function.uncurry (witnessSqComplexStepFn t)) := fun _ ↦ by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Function.uncurry_def, witnessSqComplexStepFn]
  have hy : Measurable fun p : (Fin 4 → ℂ) × (Fin 2 → Fin 4 → ℂ) ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h1 := hy.mul (continuous_star.measurable.comp hy)
  have h2 : Measurable fun p : (Fin 4 → ℂ) × (Fin 2 → Fin 4 → ℂ) ↦ Complex.I * p.2 0 i :=
    measurable_const.mul ((measurable_pi_apply i).comp
      ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd))
  have h3 : Measurable fun p : (Fin 4 → ℂ) × (Fin 2 → Fin 4 → ℂ) ↦ p.2 1 i / 2 :=
    ((measurable_pi_apply i).comp
      ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)).div_const 2
  exact (h1.add h2).add h3

/-- Joint witness for `thm_gaussian_real` (`m = 4, n = 3, T = 2, d = 1`, mixed modes). -/
theorem thm_gaussian_real_witness :
    let ν : Measure (InitVec ℝ 4 3 2 1 (fun _ ↦ .direct) witnessMode .direct) :=
      Measure.dirac (witnessInitVec ℝ 4 3)
    (ν.prod (gaussStepMeasure (gaussianReal 0 1) 4 3 2 witnessMode)).map
        (fun p ↦ hdGaussianTrajectory (by decide : 2 ≤ 4) (by decide : 2 ≤ 3)
          (witnessRealStepFn 4 3) p.1 p.2) =
      (ν.prod (stdRealMatrixMeasure 4 3)).map
        (fun p ↦ directTrajectory p.2 (witnessRealStepFn 4 3) p.1) :=
  thm_gaussian_real (by decide) (by decide) _ (witnessRealStepFn 4 3)
    (measurable_witnessRealStepFn 4 3)

/-- Joint witness for `thm_gaussian_complex` (`m = 4, n = 3, T = 2, d = 1`, mixed modes). -/
theorem thm_gaussian_complex_witness :
    let ν : Measure (InitVec ℂ 4 3 2 1 (fun _ ↦ .direct) witnessMode .direct) :=
      Measure.dirac (witnessInitVec ℂ 4 3)
    (ν.prod (gaussStepMeasure stdComplexGaussian 4 3 2 witnessMode)).map
        (fun p ↦ hdGaussianTrajectory (by decide : 2 ≤ 4) (by decide : 2 ≤ 3)
          (witnessComplexStepFn 4 3) p.1 p.2) =
      (ν.prod (stdComplexMatrixMeasure 4 3)).map
        (fun p ↦ directTrajectory p.2 (witnessComplexStepFn 4 3) p.1) :=
  thm_gaussian_complex (by decide) (by decide) _ (witnessComplexStepFn 4 3)
    (measurable_witnessComplexStepFn 4 3)

/-- Joint witness for `thm_haar_real` (`n = 4, T = 2, d = 1`, mixed modes). -/
theorem thm_haar_real_witness :
    let ν : Measure (Fin 2 → Fin 4 → ℝ) :=
      Measure.dirac fun i j ↦ ((i.1 + j.1 + 1 : ℕ) : ℝ)
    (ν.prod (haarStepMeasure (gaussianReal 0 1) 4 2)).map
        (fun p ↦ hdHaarTrajectory (by decide : 2 ≤ 4) witnessMode witnessSqRealStepFn p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 4) ℝ))).map
        (fun p ↦ squareDirectTrajectory witnessMode p.2.1 witnessSqRealStepFn p.1) :=
  thm_haar_real (by decide) witnessMode witnessSqRealStepFn measurable_witnessSqRealStepFn _

/-- Joint witness for `thm_haar_complex` (`n = 4, T = 2, d = 1`, mixed modes). -/
theorem thm_haar_complex_witness :
    let ν : Measure (Fin 2 → Fin 4 → ℂ) :=
      Measure.dirac fun i j ↦ ((i.1 + j.1 + 1 : ℕ) : ℂ)
    (ν.prod (haarStepMeasure stdComplexGaussian 4 2)).map
        (fun p ↦ hdHaarTrajectory (by decide : 2 ≤ 4) witnessMode
          witnessSqComplexStepFn p.1 p.2) =
      (ν.prod (TauCeti.haarProb (Matrix.unitaryGroup (Fin 4) ℂ))).map
        (fun p ↦ squareDirectTrajectory witnessMode p.2.1 witnessSqComplexStepFn p.1) :=
  thm_haar_complex (by decide) witnessMode witnessSqComplexStepFn
    measurable_witnessSqComplexStepFn _

/-- Joint witness for `thm_goe_hdGaussian` (`n = 4, T = 2, d = 1`, `2 * T = 4 ≤ 4`, mixed modes).
-/
theorem thm_goe_hdGaussian_witness :
    let ν : Measure (InitVec ℝ 4 4 2 1 (fun _ ↦ .direct) witnessMode .direct) :=
      Measure.dirac (witnessInitVec ℝ 4 4)
    (ν.prod (gaussStepMeasure (gaussianReal 0 1) 4 4 (2 * 2) (goeStepMode 2))).map
        (fun p ↦ hdGoeTrajectory (by decide : 2 * 2 ≤ 4) (witnessRealStepFn 4 4) p.1 p.2) =
      (ν.prod (goeMeasure 4)).map (fun p ↦ directTrajectory p.2 (witnessRealStepFn 4 4) p.1) :=
  thm_goe_hdGaussian (by decide) _ (witnessRealStepFn 4 4) (measurable_witnessRealStepFn 4 4)

/-- Joint witness for `thm_gue_hdGaussian` (`n = 4, T = 2, d = 1`, `2 * T = 4 ≤ 4`, mixed modes).
-/
theorem thm_gue_hdGaussian_witness :
    let ν : Measure (InitVec ℂ 4 4 2 1 (fun _ ↦ .direct) witnessMode .direct) :=
      Measure.dirac (witnessInitVec ℂ 4 4)
    (ν.prod (gaussStepMeasure stdComplexGaussian 4 4 (2 * 2) (goeStepMode 2))).map
        (fun p ↦ hdGueTrajectory (by decide : 2 * 2 ≤ 4) (witnessComplexStepFn 4 4) p.1 p.2) =
      (ν.prod (gueMeasure 4)).map
        (fun p ↦ directTrajectory p.2 (witnessComplexStepFn 4 4) p.1) :=
  thm_gue_hdGaussian (by decide) _ (witnessComplexStepFn 4 4) (measurable_witnessComplexStepFn 4 4)

/-- Joint witness for `thm_uSigmaV_hd_real` (`m = 4, n = 3, T = 2, d = 1`, mixed modes,
`σ = ![2, 1, 1/2]`). -/
theorem thm_uSigmaV_hd_real_witness :
    let ν : Measure (InitVec ℝ 4 3 2 1 (fun _ ↦ .direct) witnessMode .direct) :=
      Measure.dirac (witnessInitVec ℝ 4 3)
    let μ_σ : Measure (Fin (min 4 3) → ℝ) := Measure.dirac witnessSigma
    ((ν.prod μ_σ).prod ((haarStepMeasure (gaussianReal 0 1) 4 2).prod
        (haarStepMeasure (gaussianReal 0 1) 3 2))).map
        (fun p ↦ hdBiHaarTrajectory (by decide : 2 ≤ 4) (by decide : 2 ≤ 3)
          (rectDiagMatrix 4 3 p.1.2) (witnessRealStepFn 4 3) p.1.1 p.2.1 p.2.2) =
      ((ν.prod μ_σ).prod ((TauCeti.haarProb (Matrix.unitaryGroup (Fin 4) ℝ)).prod
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin 3) ℝ)))).map
        (fun p ↦ directTrajectory (p.2.1.1 * rectDiagMatrix 4 3 p.1.2 * p.2.2.1)
          (witnessRealStepFn 4 3) p.1.1) ∧
      rectDiagMatrix 4 3 witnessSigma ≠ 0 :=
  ⟨thm_uSigmaV_hd_real (by decide) (by decide) (witnessRealStepFn 4 3)
    (measurable_witnessRealStepFn 4 3) _ _, fun h ↦ by
      have h0 := congrFun (congrFun h 0) 0
      have hne : rectDiagMatrix 4 3 witnessSigma (0 : Fin 4) (0 : Fin 3) = 2 := by
        rw [rectDiagMatrix_apply_eq witnessSigma rfl]; rfl
      rw [hne] at h0; norm_num at h0⟩

end NonVacuityWitnesses

end Papers.arxiv_2101_07464
