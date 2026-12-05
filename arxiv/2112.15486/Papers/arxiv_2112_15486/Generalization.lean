module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalization and Step-Size Convolution Bounds for Decentralized Federated Learning

This module formalizes the uniform-stability generalization bound, the topology-dependent
stability constant `C_λ` and its strict monotonicity on `(0, 1)`, and a repaired step-size
convolution bound from Yifan Hua, Kevin Miller, Andrea L. Bertozzi, Chen Qian, and Bao Wang,
*"Efficient and Reliable Overlay Networks for Decentralized Federated Learning"*
(`arXiv:2112.15486v1`, CC0 1.0), `main.tex`.

## Main declarations

- **Uniform stability and generalization error**:
  - `Papers.«arxiv-2112.15486».NeighborDatasets`: two indexed datasets differing in at most one
    coordinate.
  - `Papers.«arxiv-2112.15486».trueRisk`, `Papers.«arxiv-2112.15486».empRisk`, and
    `Papers.«arxiv-2112.15486».genError`:
    population risk, empirical risk, and generalization error of a model.
  - `Papers.«arxiv-2112.15486».IsUniformlyStable`: `ε`-uniform stability of a randomized learning
    algorithm.
  - `Papers.«arxiv-2112.15486».abs_expected_genError_le_of_isUniformlyStable`,
    `Papers.«arxiv-2112.15486».abs_expected_genError_le_of_isUniformlyStable_of_bound`, and
    `Papers.«arxiv-2112.15486».abs_expected_genError_le_of_isUniformlyStable_fintype`:
    the expected generalization error of an `ε`-uniformly stable algorithm has absolute value at
    most `ε`.
- **Topology-dependent stability constant `C_λ`**:
  - `Papers.«arxiv-2112.15486».paperStabilityConst`,
    `Papers.«arxiv-2112.15486».paperStabilityConstMin`, and
    `Papers.«arxiv-2112.15486».paperStabilityConstSqMin`: the explicit stability constants in terms
    of the
    second-largest singular/eigenvalue modulus `λ ∈ (0, 1)`.
  - `Papers.«arxiv-2112.15486».paperStabilityConst_pos` and
    `Papers.«arxiv-2112.15486».strictMonoOn_paperStabilityConst`: positivity and strict monotonicity
    of
    `C_λ` on `(0, 1)`.
  - `Papers.«arxiv-2112.15486».paperStabilityConstSqMin_le_paperStabilityConst` and
    `Papers.«arxiv-2112.15486».not_paperStabilityConstMin_le_paperStabilityConst`: comparison
    between the
    min-form expressions and `C_λ`.
- **Repaired step-size convolution bound**:
  - `Papers.«arxiv-2112.15486».repairedStepConst`: the repaired constant `2 λ (2 - λ) / (1 - λ) ^ 2`
    with
    positivity and strict monotonicity on `(0, 1)`.
  - `Papers.«arxiv-2112.15486».sum_inv_mul_pow_le`,
    `Papers.«arxiv-2112.15486».sum_stepsize_mul_pow_le`, and its
    shifted/reversed index variants (`sum_stepsize_mul_pow_Ico_le`,
    `sum_stepsize_mul_pow_range_le`, `sum_stepsize_mul_pow_rev_Icc_le`,
    `sum_stepsize_mul_pow_rev_range_le`): bound on `∑_{j=1}^{t-1} η_{t-j} λ^j` for `η_s ≤ c / s`.
  - `Papers.«arxiv-2112.15486».exists_not_sum_stepsize_mul_pow_le_paperStabilityConst`:
    concrete counterexample showing that the un-repaired bound with `C_λ / t` fails at
    `λ = 49 / 50`, `t = 80`.

## Source correspondence

- Section 2.2 (lines 287–298), Definition 2.3: `Papers.«arxiv-2112.15486».NeighborDatasets`,
  `Papers.«arxiv-2112.15486».trueRisk`, `Papers.«arxiv-2112.15486».empRisk`,
  `Papers.«arxiv-2112.15486».genError`,
  `Papers.«arxiv-2112.15486».IsUniformlyStable`.
- Section 2.2, Lemma 2.4 (`\label{lemma:gen-unif-stab}`):
  `Papers.«arxiv-2112.15486».abs_expected_genError_le_of_isUniformlyStable`.
- Section 2.2, Theorem 2.3 (`\label{thm:main}`, eq. (3.18) and line 326):
  `Papers.«arxiv-2112.15486».paperStabilityConst`,
  `Papers.«arxiv-2112.15486».paperStabilityConst_pos`,
  `Papers.«arxiv-2112.15486».strictMonoOn_paperStabilityConst`.
- Appendix A, Lemma A.3 (`\label{lemma:bd-stepsize}`, lines 978–1038):
  `Papers.«arxiv-2112.15486».paperStabilityConstMin`,
  `Papers.«arxiv-2112.15486».paperStabilityConstSqMin`,
  `Papers.«arxiv-2112.15486».repairedStepConst`, `Papers.«arxiv-2112.15486».sum_inv_mul_pow_le`,
  `Papers.«arxiv-2112.15486».sum_stepsize_mul_pow_le`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15486

section UniformStability

/-- Two indexed datasets `D, D' : ι → Ξ` are neighboring if they agree at all coordinates
except possibly one index `i₀ : ι`. -/
def NeighborDatasets {ι Ξ : Type*} (D D' : ι → Ξ) : Prop :=
  ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → D i = D' i

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».NeighborDatasets`. -/
theorem neighborDatasets_def {ι Ξ : Type*} (D D' : ι → Ξ) :
    NeighborDatasets D D' = (∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → D i = D' i) := rfl

/-- Characterization of `Papers.«arxiv-2112.15486».NeighborDatasets`. -/
@[simp, grind =]
theorem neighborDatasets_iff {ι Ξ : Type*} {D D' : ι → Ξ} :
    NeighborDatasets D D' ↔ ∃ i₀ : ι, ∀ i : ι, i ≠ i₀ → D i = D' i := Iff.rfl

/-- Any dataset on a nonempty index type is a neighbor of itself. -/
theorem NeighborDatasets.refl {ι Ξ : Type*} [Nonempty ι] (D : ι → Ξ) :
    NeighborDatasets D D :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ⟨i₀, fun _ _ ↦ rfl⟩

/-- The neighboring-datasets relation is symmetric. -/
theorem NeighborDatasets.symm {ι Ξ : Type*} {D D' : ι → Ξ}
    (h : NeighborDatasets D D') : NeighborDatasets D' D :=
  let ⟨i₀, hi₀⟩ := h
  ⟨i₀, fun i hi ↦ (hi₀ i hi).symm⟩

/-- Updating a dataset at a single coordinate produces a neighboring dataset. -/
theorem neighborDatasets_update {ι Ξ : Type*} [DecidableEq ι] (D : ι → Ξ)
    (i₀ : ι) (ξ' : Ξ) : NeighborDatasets D (Function.update D i₀ ξ') :=
  ⟨i₀, fun _ hi ↦ (Function.update_of_ne hi ξ' D).symm⟩

/-- The population (true) risk `∫ ξ, loss w ξ ∂ν` of model `w` under data distribution `ν`. -/
noncomputable def trueRisk {Ξ E : Type*} {mΞ : MeasurableSpace Ξ}
    (ν : MeasureTheory.Measure Ξ) (loss : E → Ξ → ℝ) (w : E) : ℝ :=
  ∫ ξ, loss w ξ ∂ν

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».trueRisk`. -/
theorem trueRisk_def {Ξ E : Type*} {mΞ : MeasurableSpace Ξ}
    (ν : MeasureTheory.Measure Ξ) (loss : E → Ξ → ℝ) (w : E) :
    trueRisk ν loss w = ∫ ξ, loss w ξ ∂ν := rfl

/-- The empirical risk `(card ι)⁻¹ * ∑ i, loss w (D i)` of model `w` on dataset `D`. -/
noncomputable def empRisk {ι Ξ E : Type*} [Fintype ι] (loss : E → Ξ → ℝ)
    (D : ι → Ξ) (w : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, loss w (D i)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».empRisk`. -/
theorem empRisk_def {ι Ξ E : Type*} [Fintype ι] (loss : E → Ξ → ℝ) (D : ι → Ξ) (w : E) :
    empRisk loss D w = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, loss w (D i) := rfl

/-- The generalization error `trueRisk ν loss w - empRisk loss D w` of model `w` on dataset `D`. -/
noncomputable def genError {ι Ξ E : Type*} [Fintype ι] {mΞ : MeasurableSpace Ξ}
    (ν : MeasureTheory.Measure Ξ) (loss : E → Ξ → ℝ) (D : ι → Ξ) (w : E) : ℝ :=
  trueRisk ν loss w - empRisk loss D w

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».genError`. -/
theorem genError_def {ι Ξ E : Type*} [Fintype ι] {mΞ : MeasurableSpace Ξ}
    (ν : MeasureTheory.Measure Ξ) (loss : E → Ξ → ℝ) (D : ι → Ξ) (w : E) :
    genError ν loss D w = trueRisk ν loss w - empRisk loss D w := rfl

/-- A randomized algorithm `alg : (ι → Ξ) → Ω → E` is `ε`-uniformly stable with respect to
randomness distribution `μ` and loss `loss` if for any two neighboring datasets `D, D'` and any
sample `ξ`, `∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ ≤ ε`. -/
def IsUniformlyStable {ι Ξ Ω E : Type*} {mΩ : MeasurableSpace Ω}
    (μ : MeasureTheory.Measure Ω) (loss : E → Ξ → ℝ)
    (alg : (ι → Ξ) → Ω → E) (ε : ℝ) : Prop :=
  ∀ D D' : ι → Ξ, NeighborDatasets D D' → ∀ ξ : Ξ,
    ∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ ≤ ε

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».IsUniformlyStable`. -/
theorem isUniformlyStable_def {ι Ξ Ω E : Type*} {mΩ : MeasurableSpace Ω}
    (μ : MeasureTheory.Measure Ω) (loss : E → Ξ → ℝ)
    (alg : (ι → Ξ) → Ω → E) (ε : ℝ) :
    IsUniformlyStable μ loss alg ε =
      (∀ D D' : ι → Ξ, NeighborDatasets D D' → ∀ ξ : Ξ,
        ∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ ≤ ε) := rfl

/-- Characterization of `Papers.«arxiv-2112.15486».IsUniformlyStable`. -/
@[simp, grind =]
theorem isUniformlyStable_iff {ι Ξ Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {loss : E → Ξ → ℝ}
    {alg : (ι → Ξ) → Ω → E} {ε : ℝ} :
    IsUniformlyStable μ loss alg ε ↔
      ∀ D D' : ι → Ξ, NeighborDatasets D D' → ∀ ξ : Ξ,
        ∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ ≤ ε := Iff.rfl

/-- Symmetry of neighboring datasets yields the two-sided bound
`|∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ| ≤ ε` for any `ε`-uniformly stable algorithm. -/
theorem IsUniformlyStable.abs_integral_sub_le {ι Ξ Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {loss : E → Ξ → ℝ}
    {alg : (ι → Ξ) → Ω → E} {ε : ℝ}
    (h : IsUniformlyStable μ loss alg ε) {D D' : ι → Ξ}
    (hDD' : NeighborDatasets D D') (ξ : Ξ) :
    |∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ| ≤ ε := by
  refine abs_le.mpr ⟨?_, h D D' hDD' ξ⟩
  have hsym := h D' D hDD'.symm ξ
  have hneg : ∫ ω, (loss (alg D' ω) ξ - loss (alg D ω) ξ) ∂μ =
      -∫ ω, (loss (alg D ω) ξ - loss (alg D' ω) ξ) ∂μ := by
    rw [← MeasureTheory.integral_neg]
    congr 1 with ω
    ring
  linarith

private lemma piOptionEquivProd_apply {ι Ξ : Type*} [MeasurableSpace Ξ]
    (f : Option ι → Ξ) :
    MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ) f =
      (fun i ↦ f (some i), f none) := by
  ext <;> rfl

private lemma piOptionEquivProd_symm_apply {ι Ξ : Type*} [MeasurableSpace Ξ]
    (p : (ι → Ξ) × Ξ) (a : Option ι) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ)).symm p a =
      Option.casesOn a p.2 p.1 := by
  cases a <;> rfl

private noncomputable def swapCoordEquiv {ι Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ξ]
    (i : ι) : (ι → Ξ) × Ξ ≃ᵐ (ι → Ξ) × Ξ :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ)).symm.trans <|
    (MeasurableEquiv.piCongrLeft (fun _ : Option ι ↦ Ξ) (Equiv.swap none (some i))).trans <|
      MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ)

private lemma swapCoordEquiv_apply {ι Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ξ]
    (i : ι) (p : (ι → Ξ) × Ξ) :
    swapCoordEquiv i p = (Function.update p.1 i p.2, p.1 i) := by
  ext j
  · simp only [swapCoordEquiv, MeasurableEquiv.trans_apply, piOptionEquivProd_apply]
    have hswap_j : (some j : Option ι) =
        (Equiv.swap (none : Option ι) (some i)) ((Equiv.swap none (some i)) (some j)) := by
      simp
    conv_lhs => rw [hswap_j]
    rw [MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap (none : Option ι) (some i))
      (β := fun _ : Option ι ↦ Ξ), piOptionEquivProd_symm_apply]
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self]
    · have hne : (some j : Option ι) ≠ some i := (Option.some_injective ι).ne_iff.mpr hji
      rw [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none j) hne]
      simp [Function.update_of_ne hji]
  · simp only [swapCoordEquiv, MeasurableEquiv.trans_apply, piOptionEquivProd_apply]
    have hswap_none : (none : Option ι) =
        (Equiv.swap (none : Option ι) (some i)) (some i) := by
      simp
    nth_rw 2 [hswap_none]
    rw [MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap (none : Option ι) (some i))
      (β := fun _ : Option ι ↦ Ξ), piOptionEquivProd_symm_apply]

private lemma measurePreserving_swapCoordEquiv {ι Ξ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (i : ι) :
    MeasureTheory.MeasurePreserving (swapCoordEquiv i)
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν)
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν) := by
  let μ_opt : Option ι → MeasureTheory.Measure Ξ := fun _ ↦ ν
  have h1 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ)).symm
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν) (MeasureTheory.Measure.pi μ_opt) :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      MeasureTheory.Measure.pi_map_piOptionEquivProd μ_opt⟩
  have h2 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Option ι ↦ Ξ) (Equiv.swap none (some i)))
      (MeasureTheory.Measure.pi μ_opt) (MeasureTheory.Measure.pi μ_opt) :=
    MeasureTheory.measurePreserving_piCongrLeft μ_opt (Equiv.swap none (some i))
  have h3 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ Ξ))
      (MeasureTheory.Measure.pi μ_opt) ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν) :=
    h1.symm
  exact h3.comp (h2.comp h1)

private lemma measurePreserving_assocPermEquiv {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ₁ : MeasureTheory.Measure α) (μ₂ : MeasureTheory.Measure β) (μ₃ : MeasureTheory.Measure γ)
    [MeasureTheory.SigmaFinite μ₁] [MeasureTheory.SigmaFinite μ₂] [MeasureTheory.SigmaFinite μ₃] :
    MeasureTheory.MeasurePreserving
      (((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm (α := β) (β := γ))).trans
        (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β)).symm)
      (μ₁.prod (μ₂.prod μ₃)) ((μ₁.prod μ₃).prod μ₂) := by
  have h1 : MeasureTheory.MeasurePreserving
      ((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodComm (α := β) (β := γ)))
      (μ₁.prod (μ₂.prod μ₃)) (μ₁.prod (μ₃.prod μ₂)) :=
    (MeasureTheory.MeasurePreserving.id μ₁).prod MeasureTheory.Measure.measurePreserving_swap
  have h2 : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β)).symm
      (μ₁.prod (μ₃.prod μ₂)) ((μ₁.prod μ₃).prod μ₂) :=
    (MeasureTheory.measurePreserving_prodAssoc μ₁ μ₃ μ₂).symm
  exact h2.comp h1

private lemma abs_expected_trueRisk_sub_coord_le {ι Ξ Ω E : Type*}
    [Fintype ι]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (loss : E → Ξ → ℝ) (alg : (ι → Ξ) → Ω → E) (ε : ℝ)
    (h_stab : IsUniformlyStable μ loss alg ε)
    (hG_int : MeasureTheory.Integrable
      (fun r : ((ι → Ξ) × Ξ) × Ω ↦ loss (alg r.1.1 r.2) r.1.2)
      (((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν).prod μ))
    (h_int_emp : ∀ i : ι, MeasureTheory.Integrable
      (fun p : (ι → Ξ) × Ω ↦ loss (alg p.1 p.2) (p.1 i))
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod μ))
    (i : ι) :
    |∫ s : (ι → Ξ) × Ξ, (∫ ω, loss (alg s.1 ω) s.2 ∂μ)
        ∂((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod ν) -
      ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i)
        ∂((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod μ)| ≤ ε := by
  classical
  let P : MeasureTheory.Measure (ι → Ξ) := MeasureTheory.Measure.pi fun _ : ι ↦ ν
  let G : ((ι → Ξ) × Ξ) × Ω → ℝ := fun r ↦ loss (alg r.1.1 r.2) r.1.2
  let g_true : (ι → Ξ) × Ξ → ℝ := fun s ↦ ∫ ω, loss (alg s.1 ω) s.2 ∂μ
  have hg_true_int : MeasureTheory.Integrable g_true (P.prod ν) := hG_int.integral_prod_left
  let e_swap_prod : ((ι → Ξ) × Ξ) × Ω ≃ᵐ ((ι → Ξ) × Ξ) × Ω :=
    (swapCoordEquiv i).prodCongr (MeasurableEquiv.refl Ω)
  have hmp_swap_prod :
      MeasureTheory.MeasurePreserving e_swap_prod ((P.prod ν).prod μ) ((P.prod ν).prod μ) :=
    (measurePreserving_swapCoordEquiv ν i).prod (MeasureTheory.MeasurePreserving.id μ)
  let e_perm2 : ((ι → Ξ) × Ξ) × Ω ≃ᵐ ((ι → Ξ) × Ω) × Ξ :=
    (MeasurableEquiv.prodAssoc (α := ι → Ξ) (β := Ξ) (γ := Ω)).trans <|
      ((MeasurableEquiv.refl (ι → Ξ)).prodCongr
        (MeasurableEquiv.prodComm (α := Ξ) (β := Ω))).trans
        (MeasurableEquiv.prodAssoc (α := ι → Ξ) (β := Ω) (γ := Ξ)).symm
  have hmp_perm2 :
      MeasureTheory.MeasurePreserving e_perm2 ((P.prod ν).prod μ) ((P.prod μ).prod ν) :=
    (measurePreserving_assocPermEquiv P ν μ).comp
      (MeasureTheory.measurePreserving_prodAssoc P ν μ)
  let H_i : ((ι → Ξ) × Ξ) × Ω → ℝ := fun r ↦ loss (alg r.1.1 r.2) (r.1.1 i)
  let K_i : ((ι → Ξ) × Ω) × Ξ → ℝ := fun q ↦ loss (alg q.1.1 q.1.2) (q.1.1 i)
  have hKi_int : MeasureTheory.Integrable K_i ((P.prod μ).prod ν) :=
    (MeasureTheory.measurePreserving_fst (μ := P.prod μ) (ν := ν)).integrable_comp_of_integrable
      (h_int_emp i)
  have hH_int : MeasureTheory.Integrable H_i ((P.prod ν).prod μ) := by
    have hcomp : K_i ∘ e_perm2 = H_i := rfl
    rw [← hcomp]
    exact hmp_perm2.integrable_comp_of_integrable hKi_int
  let G_i : ((ι → Ξ) × Ξ) × Ω → ℝ :=
    fun r ↦ loss (alg (Function.update r.1.1 i r.1.2) r.2) r.1.2
  have hGi_eq : G_i = H_i ∘ e_swap_prod := by
    ext ⟨⟨D, ξ'⟩, ω⟩
    change loss (alg (Function.update D i ξ') ω) ξ' =
      loss (alg (swapCoordEquiv i (D, ξ')).1 ω) ((swapCoordEquiv i (D, ξ')).1 i)
    rw [swapCoordEquiv_apply]
    dsimp only
    rw [Function.update_self]
  have hGi_int : MeasureTheory.Integrable G_i ((P.prod ν).prod μ) := by
    rw [hGi_eq]
    exact hmp_swap_prod.integrable_comp_of_integrable hH_int
  let g_emp : (ι → Ξ) × Ξ → ℝ :=
    fun s ↦ ∫ ω, loss (alg (Function.update s.1 i s.2) ω) s.2 ∂μ
  have hg_emp_int : MeasureTheory.Integrable g_emp (P.prod ν) := hGi_int.integral_prod_left
  have hemp_i_val :
      (∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ)) =
        ∫ s : (ι → Ξ) × Ξ, g_emp s ∂(P.prod ν) := by
    calc
      (∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ))
          = ∫ p : (ι → Ξ) × Ω, ∫ _ξ' : Ξ, loss (alg p.1 p.2) (p.1 i) ∂ν ∂(P.prod μ) := by
            simp
      _ = ∫ q : ((ι → Ξ) × Ω) × Ξ, K_i q ∂((P.prod μ).prod ν) :=
            (MeasureTheory.integral_prod K_i hKi_int).symm
      _ = ∫ r : ((ι → Ξ) × Ξ) × Ω, K_i (e_perm2 r) ∂((P.prod ν).prod μ) :=
            (hmp_perm2.integral_comp e_perm2.measurableEmbedding K_i).symm
      _ = ∫ r : ((ι → Ξ) × Ξ) × Ω, H_i (e_swap_prod r) ∂((P.prod ν).prod μ) :=
            (hmp_swap_prod.integral_comp e_swap_prod.measurableEmbedding H_i).symm
      _ = ∫ r : ((ι → Ξ) × Ξ) × Ω, (H_i ∘ e_swap_prod) r ∂((P.prod ν).prod μ) := rfl
      _ = ∫ r : ((ι → Ξ) × Ξ) × Ω, G_i r ∂((P.prod ν).prod μ) := by
            rw [← hGi_eq]
      _ = ∫ s : (ι → Ξ) × Ξ, g_emp s ∂(P.prod ν) :=
            MeasureTheory.integral_prod G_i hGi_int
  rw [hemp_i_val, ← MeasureTheory.integral_sub hg_true_int hg_emp_int]
  have hae_G : ∀ᵐ s ∂(P.prod ν), MeasureTheory.Integrable (fun ω ↦ G (s, ω)) μ :=
    hG_int.prod_right_ae
  have hae_Gi : ∀ᵐ s ∂(P.prod ν), MeasureTheory.Integrable (fun ω ↦ G_i (s, ω)) μ :=
    hGi_int.prod_right_ae
  have hae_le : ∀ᵐ s ∂(P.prod ν), ‖g_true s - g_emp s‖ ≤ ε := by
    filter_upwards [hae_G, hae_Gi] with s hsG hsGi
    rw [Real.norm_eq_abs]
    have hsub : g_true s - g_emp s =
        ∫ ω, (loss (alg s.1 ω) s.2 - loss (alg (Function.update s.1 i s.2) ω) s.2) ∂μ := by
      simpa [g_true, g_emp, G, G_i] using (MeasureTheory.integral_sub hsG hsGi).symm
    rw [hsub]
    exact h_stab.abs_integral_sub_le (neighborDatasets_update s.1 i s.2) s.2
  calc
    |∫ s : (ι → Ξ) × Ξ, (g_true s - g_emp s) ∂(P.prod ν)|
        = ‖∫ s : (ι → Ξ) × Ξ, (g_true s - g_emp s) ∂(P.prod ν)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s : (ι → Ξ) × Ξ, ‖g_true s - g_emp s‖ ∂(P.prod ν) :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _s : (ι → Ξ) × Ξ, ε ∂(P.prod ν) :=
          MeasureTheory.integral_mono_ae (hg_true_int.sub hg_emp_int).norm
            (MeasureTheory.integrable_const ε) hae_le
    _ = ε := by simp

/-- Expected generalization error bound from uniform stability: if `alg` is `ε`-uniformly stable
and the loss is jointly integrable on `(ι → Ξ) × Ω × Ξ` and on `(ι → Ξ) × Ω` at each sample
coordinate, then the expected generalization error over i.i.d. samples `D` from `ν` and algorithm
randomness `ω` from `μ` has absolute value at most `ε`. -/
theorem abs_expected_genError_le_of_isUniformlyStable {ι Ξ Ω E : Type*}
    [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (loss : E → Ξ → ℝ) (alg : (ι → Ξ) → Ω → E) (ε : ℝ)
    (h_stab : IsUniformlyStable μ loss alg ε)
    (h_int : MeasureTheory.Integrable
      (fun p : (ι → Ξ) × Ω × Ξ ↦ loss (alg p.1 p.2.1) p.2.2)
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod (μ.prod ν)))
    (h_int_emp : ∀ i : ι, MeasureTheory.Integrable
      (fun p : (ι → Ξ) × Ω ↦ loss (alg p.1 p.2) (p.1 i))
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod μ)) :
    |∫ D, ∫ ω, genError ν loss D (alg D ω) ∂μ ∂(MeasureTheory.Measure.pi fun _ : ι ↦ ν)| ≤ ε := by
  classical
  let P : MeasureTheory.Measure (ι → Ξ) := MeasureTheory.Measure.pi fun _ : ι ↦ ν
  let e_assoc : (ι → Ξ) × Ω × Ξ ≃ᵐ ((ι → Ξ) × Ω) × Ξ :=
    (MeasurableEquiv.prodAssoc (α := ι → Ξ) (β := Ω) (γ := Ξ)).symm
  have hmp_assoc :
      MeasureTheory.MeasurePreserving e_assoc (P.prod (μ.prod ν)) ((P.prod μ).prod ν) :=
    (MeasureTheory.measurePreserving_prodAssoc P μ ν).symm
  let F : ((ι → Ξ) × Ω) × Ξ → ℝ := fun q ↦ loss (alg q.1.1 q.1.2) q.2
  have hF_int : MeasureTheory.Integrable F ((P.prod μ).prod ν) := by
    rw [← hmp_assoc.integrable_comp_emb e_assoc.measurableEmbedding]
    exact h_int
  have htrue_int : MeasureTheory.Integrable
      (fun p : (ι → Ξ) × Ω ↦ trueRisk ν loss (alg p.1 p.2)) (P.prod μ) :=
    hF_int.integral_prod_left
  have hemp_int : MeasureTheory.Integrable
      (fun p : (ι → Ξ) × Ω ↦ empRisk loss p.1 (alg p.1 p.2)) (P.prod μ) := by
    simp only [empRisk_def]
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ h_int_emp i).const_mul _
  have hgen_eq :
      (∫ D, ∫ ω, genError ν loss D (alg D ω) ∂μ ∂P) =
        (∫ p : (ι → Ξ) × Ω, trueRisk ν loss (alg p.1 p.2) ∂(P.prod μ)) -
          (∫ p : (ι → Ξ) × Ω, empRisk loss p.1 (alg p.1 p.2) ∂(P.prod μ)) := by
    simp only [genError_def]
    rw [← MeasureTheory.integral_prod
      (fun p : (ι → Ξ) × Ω ↦ trueRisk ν loss (alg p.1 p.2) - empRisk loss p.1 (alg p.1 p.2))
      (htrue_int.sub hemp_int)]
    exact MeasureTheory.integral_sub htrue_int hemp_int
  let e_perm : (ι → Ξ) × Ω × Ξ ≃ᵐ ((ι → Ξ) × Ξ) × Ω :=
    ((MeasurableEquiv.refl (ι → Ξ)).prodCongr (MeasurableEquiv.prodComm (α := Ω) (β := Ξ))).trans
      (MeasurableEquiv.prodAssoc (α := ι → Ξ) (β := Ξ) (γ := Ω)).symm
  have hmp_perm : MeasureTheory.MeasurePreserving e_perm (P.prod (μ.prod ν)) ((P.prod ν).prod μ) :=
    measurePreserving_assocPermEquiv P μ ν
  let G : ((ι → Ξ) × Ξ) × Ω → ℝ := fun r ↦ loss (alg r.1.1 r.2) r.1.2
  have hG_int : MeasureTheory.Integrable G ((P.prod ν).prod μ) := by
    rw [← hmp_perm.integrable_comp_emb e_perm.measurableEmbedding]
    exact h_int
  let g_true : (ι → Ξ) × Ξ → ℝ := fun s ↦ ∫ ω, loss (alg s.1 ω) s.2 ∂μ
  have htrue_val :
      (∫ p : (ι → Ξ) × Ω, trueRisk ν loss (alg p.1 p.2) ∂(P.prod μ)) =
        ∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν) := by
    calc
      (∫ p : (ι → Ξ) × Ω, trueRisk ν loss (alg p.1 p.2) ∂(P.prod μ))
          = ∫ q : ((ι → Ξ) × Ω) × Ξ, F q ∂((P.prod μ).prod ν) :=
            (MeasureTheory.integral_prod F hF_int).symm
      _ = ∫ p : (ι → Ξ) × Ω × Ξ, F (e_assoc p) ∂(P.prod (μ.prod ν)) :=
            (hmp_assoc.integral_comp e_assoc.measurableEmbedding F).symm
      _ = ∫ p : (ι → Ξ) × Ω × Ξ, G (e_perm p) ∂(P.prod (μ.prod ν)) := rfl
      _ = ∫ r : ((ι → Ξ) × Ξ) × Ω, G r ∂((P.prod ν).prod μ) :=
            hmp_perm.integral_comp e_perm.measurableEmbedding G
      _ = ∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν) :=
            MeasureTheory.integral_prod G hG_int
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := hcard_pos.ne'
  have hemp_val :
      (∫ p : (ι → Ξ) × Ω, empRisk loss p.1 (alg p.1 p.2) ∂(P.prod μ)) =
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ) := by
    simp only [empRisk_def]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ h_int_emp i]
  rw [hgen_eq, htrue_val, hemp_val]
  have hdiff_eq :
      (∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν)) -
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ) =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, (∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν) -
          ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
    field_simp [hcard_ne]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  calc
    (Fintype.card ι : ℝ)⁻¹ *
        |∑ i : ι, (∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν) -
          ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ))|
        ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, |∫ s : (ι → Ξ) × Ξ, g_true s ∂(P.prod ν) -
            ∫ p : (ι → Ξ) × Ω, loss (alg p.1 p.2) (p.1 i) ∂(P.prod μ)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, ε := by
          gcongr with i _
          exact abs_expected_trueRisk_sub_coord_le ν μ loss alg ε h_stab hG_int h_int_emp i
    _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hcard_ne]

/-- Expected generalization error bound from uniform stability for uniformly bounded, jointly
measurable losses. -/
theorem abs_expected_genError_le_of_isUniformlyStable_of_bound {ι Ξ Ω E : Type*}
    [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (loss : E → Ξ → ℝ) (alg : (ι → Ξ) → Ω → E) (ε M : ℝ)
    (h_stab : IsUniformlyStable μ loss alg ε)
    (h_meas : MeasureTheory.AEStronglyMeasurable
      (fun p : (ι → Ξ) × Ω × Ξ ↦ loss (alg p.1 p.2.1) p.2.2)
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod (μ.prod ν)))
    (h_meas_emp : ∀ i : ι, MeasureTheory.AEStronglyMeasurable
      (fun p : (ι → Ξ) × Ω ↦ loss (alg p.1 p.2) (p.1 i))
      ((MeasureTheory.Measure.pi fun _ : ι ↦ ν).prod μ))
    (h_bd : ∀ w : E, ∀ ξ : Ξ, |loss w ξ| ≤ M) :
    |∫ D, ∫ ω, genError ν loss D (alg D ω) ∂μ ∂(MeasureTheory.Measure.pi fun _ : ι ↦ ν)| ≤ ε := by
  refine abs_expected_genError_le_of_isUniformlyStable ν μ loss alg ε h_stab ?_ ?_
  · refine MeasureTheory.Integrable.of_bound h_meas M ?_
    exact Filter.Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (h_bd _ _)
  · intro i
    refine MeasureTheory.Integrable.of_bound (h_meas_emp i) M ?_
    exact Filter.Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).trans_le (h_bd _ _)

/-- Expected generalization error bound from uniform stability on finite discrete sample and
randomness spaces, where joint integrability is automatic. -/
theorem abs_expected_genError_le_of_isUniformlyStable_fintype {ι Ξ Ω E : Type*}
    [Fintype ι] [Nonempty ι]
    [Finite Ξ] [Finite Ω]
    [MeasurableSpace Ξ] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ξ] [MeasurableSingletonClass Ω]
    (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (loss : E → Ξ → ℝ) (alg : (ι → Ξ) → Ω → E) (ε : ℝ)
    (h_stab : IsUniformlyStable μ loss alg ε) :
    |∫ D, ∫ ω, genError ν loss D (alg D ω) ∂μ ∂(MeasureTheory.Measure.pi fun _ : ι ↦ ν)| ≤ ε :=
  abs_expected_genError_le_of_isUniformlyStable ν μ loss alg ε h_stab
    MeasureTheory.Integrable.of_finite fun _ ↦ MeasureTheory.Integrable.of_finite

end UniformStability

section StabilityConstant

/-- The topology-dependent stability constant
`C_λ = 2 λ ^ 2 + 4 λ ^ 2 log (1 / λ) + 2 λ + 2 / log (1 / λ)`. -/
noncomputable def paperStabilityConst (lam : ℝ) : ℝ :=
  2 * lam ^ 2 + 4 * lam ^ 2 * Real.log (1 / lam) + 2 * lam + 2 / Real.log (1 / lam)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».paperStabilityConst`. -/
theorem paperStabilityConst_def (lam : ℝ) :
    paperStabilityConst lam =
      2 * lam ^ 2 + 4 * lam ^ 2 * Real.log (1 / lam) + 2 * lam + 2 / Real.log (1 / lam) := rfl

/-- The min-form stability expression written in the statement of the step-size bound in the
appendix of the source preprint (with `2 λ` and `4 λ log (1 / λ)` in the first two `min` terms). -/
noncomputable def paperStabilityConstMin (lam : ℝ) : ℝ :=
  min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
    min (4 * lam * Real.log (1 / lam))
      ((4 / Real.log (1 / lam)) * lam ^ (2 / Real.log (1 / lam))) +
    min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
    2 / Real.log (1 / lam)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».paperStabilityConstMin`. -/
theorem paperStabilityConstMin_def (lam : ℝ) :
    paperStabilityConstMin lam =
      min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
        min (4 * lam * Real.log (1 / lam))
          ((4 / Real.log (1 / lam)) * lam ^ (2 / Real.log (1 / lam))) +
        min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
        2 / Real.log (1 / lam) := rfl

/-- The squared-min stability expression appearing in the proof of the step-size bound (with
`2 λ ^ 2` and `4 λ ^ 2 log (1 / λ)` in the first two `min` terms). -/
noncomputable def paperStabilityConstSqMin (lam : ℝ) : ℝ :=
  min (2 * lam ^ 2) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
    min (4 * lam ^ 2 * Real.log (1 / lam))
      ((4 / Real.log (1 / lam)) * lam ^ (2 / Real.log (1 / lam))) +
    min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
    2 / Real.log (1 / lam)

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».paperStabilityConstSqMin`. -/
theorem paperStabilityConstSqMin_def (lam : ℝ) :
    paperStabilityConstSqMin lam =
      min (2 * lam ^ 2) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
        min (4 * lam ^ 2 * Real.log (1 / lam))
          ((4 / Real.log (1 / lam)) * lam ^ (2 / Real.log (1 / lam))) +
        min (2 * lam) ((1 / Real.log (1 / lam)) * lam ^ (1 / Real.log (1 / lam))) +
        2 / Real.log (1 / lam) := rfl

/-- For every `λ ∈ (0, 1)`, `paperStabilityConst λ` is strictly positive. -/
theorem paperStabilityConst_pos : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, 0 < paperStabilityConst lam := by
  rintro lam ⟨h0, h1⟩
  have hlog : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div h0 h1)
  rw [paperStabilityConst_def]
  positivity

/-- The squared-min expression `paperStabilityConstSqMin λ` is bounded above by
`paperStabilityConst λ` for all `λ ∈ (0, 1)`. -/
theorem paperStabilityConstSqMin_le_paperStabilityConst :
    ∀ lam ∈ Set.Ioo (0 : ℝ) 1, paperStabilityConstSqMin lam ≤ paperStabilityConst lam := by
  intro lam _
  rw [paperStabilityConstSqMin_def, paperStabilityConst_def]
  gcongr
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact min_le_left _ _

/-- The squared-min expression `paperStabilityConstSqMin λ` is bounded above by
`paperStabilityConstMin λ` for all `λ ∈ (0, 1)`. -/
theorem paperStabilityConstSqMin_le_paperStabilityConstMin :
    ∀ lam ∈ Set.Ioo (0 : ℝ) 1, paperStabilityConstSqMin lam ≤ paperStabilityConstMin lam := by
  rintro lam ⟨h0, h1⟩
  have hlog : 0 ≤ Real.log (1 / lam) := (Real.log_pos (one_lt_one_div h0 h1)).le
  have hsq : lam ^ 2 ≤ lam := by nlinarith
  rw [paperStabilityConstSqMin_def, paperStabilityConstMin_def]
  gcongr

private lemma hasDerivAt_paperStabilityConst {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    HasDerivAt paperStabilityConst
      (8 * lam * Real.log (1 / lam) + 2 + 2 / (lam * (Real.log (1 / lam)) ^ 2)) lam := by
  have hlam_ne : lam ≠ 0 := h0.ne'
  have hinv_ne : (1 / lam : ℝ) ≠ 0 := one_div_ne_zero hlam_ne
  have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div h0 h1)
  have hlog_ne : Real.log (1 / lam) ≠ 0 := hlog_pos.ne'
  have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-1 / lam ^ 2) lam := by
    have hfun : ((fun _ : ℝ ↦ (1 : ℝ)) / id) = (fun x : ℝ ↦ 1 / x) := rfl
    rw [← hfun]
    simpa using (hasDerivAt_const lam (1 : ℝ)).div (hasDerivAt_id lam) hlam_ne
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 / x)) (-lam⁻¹) lam := by
    convert hd_inv.log hinv_ne using 1
    field_simp [hlam_ne]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * lam) lam := by
    convert (hasDerivAt_pow 2 lam).const_mul (2 : ℝ) using 1
    ring
  have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 * Real.log (1 / x))
      (8 * lam * Real.log (1 / lam) + 4 * lam ^ 2 * (-lam⁻¹)) lam := by
    have hd_4x2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (8 * lam) lam := by
      convert (hasDerivAt_pow 2 lam).const_mul (4 : ℝ) using 1
      ring
    exact hd_4x2.mul hd_log
  have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 lam := by
    simpa using (hasDerivAt_id lam).const_mul (2 : ℝ)
  have hd4 : HasDerivAt (fun x : ℝ ↦ 2 / Real.log (1 / x))
      ((0 * Real.log (1 / lam) - 2 * (-lam⁻¹)) / (Real.log (1 / lam)) ^ 2) lam :=
    (hasDerivAt_const lam (2 : ℝ)).div hd_log hlog_ne
  have hsum : HasDerivAt paperStabilityConst
      ((4 * lam + (8 * lam * Real.log (1 / lam) + 4 * lam ^ 2 * (-lam⁻¹))) + 2 +
        (0 * Real.log (1 / lam) - 2 * (-lam⁻¹)) / (Real.log (1 / lam)) ^ 2) lam :=
    ((hd1.add hd2).add hd3).add hd4
  convert hsum using 1
  field_simp [hlam_ne, hlog_ne]
  ring

/-- `paperStabilityConst` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_paperStabilityConst : StrictMonoOn paperStabilityConst (Set.Ioo 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
    (f' := fun lam ↦ 8 * lam * Real.log (1 / lam) + 2 + 2 / (lam * (Real.log (1 / lam)) ^ 2))
    ?_ ?_ ?_
  · intro lam hlam
    exact (hasDerivAt_paperStabilityConst hlam.1 hlam.2).continuousAt.continuousWithinAt
  · intro lam hlam
    rw [interior_Ioo] at hlam
    exact (hasDerivAt_paperStabilityConst hlam.1 hlam.2).hasDerivWithinAt
  · intro lam hlam
    rw [interior_Ioo] at hlam
    have hlog : 0 < Real.log (1 / lam) := Real.log_pos (one_lt_one_div hlam.1 hlam.2)
    have h0 : 0 < lam := hlam.1
    positivity

/-- At `λ = 1 / 10 ∈ (0, 1)`, `paperStabilityConst λ < paperStabilityConstMin λ`, so the
min-form expression from the appendix statement is not bounded above by `paperStabilityConst`. -/
theorem not_paperStabilityConstMin_le_paperStabilityConst :
    ¬ ∀ lam ∈ Set.Ioo (0 : ℝ) 1, paperStabilityConstMin lam ≤ paperStabilityConst lam := by
  intro h
  have hmem : (1 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hle := h (1 / 10) hmem
  have h10 : (1 : ℝ) / (1 / 10 : ℝ) = 10 := by norm_num
  have hlog_gt : (2 : ℝ) < Real.log 10 := by
    have hexp2 : Real.exp 2 < 10 := by
      have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc
        Real.exp 2 = Real.exp (1 + 1) := by norm_num
        _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
        _ < 2.8 * 2.8 := by nlinarith [Real.exp_pos 1]
        _ < 10 := by norm_num
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hlog_lt : Real.log 10 < 3 := by
    have hexp3 : (10 : ℝ) < Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc
        (10 : ℝ) < 2.7 * 2.7 * 2.7 := by norm_num
        _ < Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
        _ = Real.exp (1 + 1 + 1) := by rw [Real.exp_add, Real.exp_add]
        _ = Real.exp 3 := by norm_num
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (by norm_num) hexp3
  have hlog_pos : 0 < Real.log 10 := by linarith
  have hlog_ne : Real.log 10 ≠ 0 := hlog_pos.ne'
  have hrpow1 : (1 / 10 : ℝ) ^ (1 / Real.log 10) = (Real.exp 1)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hlog_inv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv]
    have harg : -Real.log 10 * (1 / Real.log 10) = -1 := by
      field_simp [hlog_ne]
    rw [harg, Real.exp_neg]
  have hrpow2 : (1 / 10 : ℝ) ^ (2 / Real.log 10) = ((Real.exp 1) ^ 2)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hlog_inv : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv]
    have harg : -Real.log 10 * (2 / Real.log 10) = -(2 : ℝ) := by
      field_simp [hlog_ne]
    rw [harg, Real.exp_neg]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv_e_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr he_pos
  have hinv_log_pos : 0 < 1 / Real.log 10 := one_div_pos.mpr hlog_pos
  have hmin1 : min (2 * (1 / 10 : ℝ)) ((1 / Real.log 10) * (1 / 10 : ℝ) ^ (1 / Real.log 10)) =
      (1 / Real.log 10) * (Real.exp 1)⁻¹ := by
    rw [hrpow1]
    refine min_eq_right ?_
    have hinv_e : (Real.exp 1)⁻¹ < 1 / 2.7 := by
      rw [inv_lt_comm₀ he_pos (by norm_num)]
      linarith
    have hinv_log : 1 / Real.log 10 < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hlog_gt
    nlinarith
  have hmin2 : min (4 * (1 / 10 : ℝ) * Real.log 10)
      ((4 / Real.log 10) * (1 / 10 : ℝ) ^ (2 / Real.log 10)) =
      (4 / Real.log 10) * ((Real.exp 1) ^ 2)⁻¹ := by
    rw [hrpow2]
    refine min_eq_right ?_
    have he2_gt : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have hinv_e2 : ((Real.exp 1) ^ 2)⁻¹ < 1 / 7 := by
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have h4_log : 4 / Real.log 10 < 2 := by
      rw [div_lt_iff₀ hlog_pos]
      linarith
    have h_rhs : 4 * (1 / 10 : ℝ) * Real.log 10 > 4 / 5 := by linarith
    have h_lhs : (4 / Real.log 10) * ((Real.exp 1) ^ 2)⁻¹ < 2 / 7 := by
      have : 0 < ((Real.exp 1) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    linarith
  rw [paperStabilityConstMin_def, paperStabilityConst_def, h10, hmin1, hmin2] at hle
  have hinv_e_gt : (5 / 14 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) he_pos]
    linarith
  have hinv_e2_gt : (25 / 196 : ℝ) < ((Real.exp 1) ^ 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  have hnum_gt : (60 / 49 : ℝ) < 2 * (Real.exp 1)⁻¹ + 4 * ((Real.exp 1) ^ 2)⁻¹ := by linarith
  have hdiv_gt : (20 / 49 : ℝ) < (2 * (Real.exp 1)⁻¹ + 4 * ((Real.exp 1) ^ 2)⁻¹) / Real.log 10 := by
    rw [lt_div_iff₀ hlog_pos]
    nlinarith
  have h_eq : (1 / Real.log 10) * (Real.exp 1)⁻¹ + (4 / Real.log 10) * ((Real.exp 1) ^ 2)⁻¹ +
      (1 / Real.log 10) * (Real.exp 1)⁻¹ =
      (2 * (Real.exp 1)⁻¹ + 4 * ((Real.exp 1) ^ 2)⁻¹) / Real.log 10 := by
    ring
  linarith

end StabilityConstant

section RepairedStepsizeBound

/-- The repaired topology-dependent constant `2 λ (2 - λ) / (1 - λ) ^ 2` for the step-size
convolution bound. -/
noncomputable def repairedStepConst (lam : ℝ) : ℝ :=
  2 * lam * (2 - lam) / (1 - lam) ^ 2

/-- Definitional unfolding of `Papers.«arxiv-2112.15486».repairedStepConst`. -/
theorem repairedStepConst_def (lam : ℝ) :
    repairedStepConst lam = 2 * lam * (2 - lam) / (1 - lam) ^ 2 := rfl

/-- `repairedStepConst λ` is nonnegative for `0 ≤ λ ≤ 1`. -/
theorem repairedStepConst_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ repairedStepConst lam := by
  rw [repairedStepConst_def]
  have h2 : 0 ≤ 2 - lam := by linarith
  positivity

/-- `repairedStepConst λ` is strictly positive for `λ ∈ (0, 1)`. -/
theorem repairedStepConst_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < repairedStepConst lam := by
  rw [repairedStepConst_def]
  have h1' : 0 < 1 - lam := by linarith
  have h2 : 0 < 2 - lam := by linarith
  positivity

/-- `repairedStepConst` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_repairedStepConst : StrictMonoOn repairedStepConst (Set.Ioo 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hx1' : 0 < 1 - x := by linarith
  have hy1' : 0 < 1 - y := by linarith
  have hdiff : repairedStepConst y - repairedStepConst x =
      2 * (y - x) * (2 - x - y) / ((1 - x) ^ 2 * (1 - y) ^ 2) := by
    rw [repairedStepConst_def, repairedStepConst_def]
    field_simp [hx1'.ne', hy1'.ne']
    ring
  have hpos : 0 < repairedStepConst y - repairedStepConst x := by
    rw [hdiff]
    have hyx : 0 < y - x := by linarith
    have h2xy : 0 < 2 - x - y := by linarith
    positivity
  linarith

private lemma pow_half_succ_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {t : ℕ} (ht : 2 ≤ t) :
    lam ^ (t / 2 + 1) ≤ 2 * lam / ((t : ℝ) * (1 - lam)) := by
  have h1' : 0 < 1 - lam := by linarith
  have hx_ge : (-2 : ℝ) ≤ (1 - lam) / lam := by
    have : 0 ≤ (1 - lam) / lam := by positivity
    linarith
  have hbern := one_add_mul_le_pow hx_ge (t / 2 + 1)
  have hbase : 1 + (1 - lam) / lam = lam⁻¹ := by
    field_simp [h0.ne']
    ring
  rw [hbase, inv_pow] at hbern
  have ht_le_nat : t ≤ 2 * (t / 2 + 1) := by omega
  have ht_le_real : (t : ℝ) ≤ 2 * ((t / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast ht_le_nat
  have hm_ge : (t : ℝ) / 2 ≤ ((t / 2 + 1 : ℕ) : ℝ) := by linarith
  have hprod_ge : (t : ℝ) * (1 - lam) / (2 * lam) ≤ ((t / 2 + 1 : ℕ) : ℝ) * ((1 - lam) / lam) := by
    calc
      (t : ℝ) * (1 - lam) / (2 * lam) = ((t : ℝ) / 2) * ((1 - lam) / lam) := by ring
      _ ≤ ((t / 2 + 1 : ℕ) : ℝ) * ((1 - lam) / lam) := by gcongr
  have hinv_ge : (t : ℝ) * (1 - lam) / (2 * lam) ≤ (lam ^ (t / 2 + 1))⁻¹ := by
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_pow_pos : 0 < lam ^ (t / 2 + 1) := pow_pos h0 _
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hinv_ge h_pow_pos.le
  rw [mul_inv_cancel₀ h_pow_pos.ne'] at hmul
  calc
    lam ^ (t / 2 + 1) * ((t : ℝ) * (1 - lam))
        = (lam ^ (t / 2 + 1) * ((t : ℝ) * (1 - lam) / (2 * lam))) * (2 * lam) := by
          field_simp [h0.ne']
    _ ≤ 1 * (2 * lam) := by gcongr
    _ = 2 * lam := one_mul _

private lemma geom_sum_le_inv_one_sub {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, lam ^ k ≤ 1 / (1 - lam) := by
  have h1' : 0 < 1 - lam := by linarith
  rw [geom_sum_eq h1.ne]
  have hrew : (lam ^ n - 1) / (lam - 1) = (1 - lam ^ n) / (1 - lam) := by
    have hne1 : lam - 1 ≠ 0 := by linarith
    have hne2 : 1 - lam ≠ 0 := h1'.ne'
    field_simp [hne1, hne2]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0.le n]) h1'.le

/-- Core convolution bound: for `λ ∈ (0, 1)` and `t ≥ 1`,
`∑_{j=1}^{t-1} (t - j)⁻¹ λ^j ≤ repairedStepConst λ / t`. -/
theorem sum_inv_mul_pow_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 (t - 1), ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j ≤
      repairedStepConst lam / (t : ℝ) := by
  rcases eq_or_lt_of_le ht with ht1 | ht2
  · subst ht1
    simp only [tsub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty, Nat.cast_one, div_one]
    exact repairedStepConst_nonneg h0.le h1.le
  · have ht2' : 2 ≤ t := ht2
    let m : ℕ := t / 2
    have hm1 : 1 ≤ m := by omega
    have hmt : m ≤ t - 1 := by omega
    have hsplit : Finset.Icc 1 (t - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (t - 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (t - 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h1' : 0 < 1 - lam := by linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS1 : ∑ j ∈ Finset.Icc 1 m, ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j ≤
        2 * lam / ((t : ℝ) * (1 - lam)) := by
      have hterm1 : ∀ j ∈ Finset.Icc 1 m,
          ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j ≤ (2 / (t : ℝ)) * lam ^ j := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have htj_pos : (0 : ℝ) < ((t - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_nat : t ≤ 2 * (t - j) := by omega
        have hle_real : (t : ℝ) ≤ 2 * ((t - j : ℕ) : ℝ) := by exact_mod_cast hle_nat
        have hinv : ((t - j : ℕ) : ℝ)⁻¹ ≤ 2 / (t : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ htj_pos ht_pos]
          linarith
        exact mul_le_mul_of_nonneg_right hinv (pow_nonneg h0.le j)
      have hgeom1 : ∑ j ∈ Finset.Icc 1 m, lam ^ j ≤ lam / (1 - lam) := by
        have hIcc_eq : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
        have hm_sub : m + 1 - 1 = m := by omega
        rw [hm_sub]
        calc
          ∑ k ∈ Finset.range m, lam ^ (1 + k)
              = lam * ∑ k ∈ Finset.range m, lam ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [add_comm, pow_succ']
          _ ≤ lam * (1 / (1 - lam)) :=
                mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub h0 h1 m) h0.le
          _ = lam / (1 - lam) := by ring
      calc
        ∑ j ∈ Finset.Icc 1 m, ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j
            ≤ ∑ j ∈ Finset.Icc 1 m, (2 / (t : ℝ)) * lam ^ j := Finset.sum_le_sum hterm1
        _ = (2 / (t : ℝ)) * ∑ j ∈ Finset.Icc 1 m, lam ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / (t : ℝ)) * (lam / (1 - lam)) := by gcongr
        _ = 2 * lam / ((t : ℝ) * (1 - lam)) := div_mul_div_comm 2 (t : ℝ) lam (1 - lam)
    have hS2 : ∑ j ∈ Finset.Icc (m + 1) (t - 1), ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j ≤
        2 * lam / ((t : ℝ) * (1 - lam) ^ 2) := by
      have hterm2 : ∀ j ∈ Finset.Icc (m + 1) (t - 1),
          ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j ≤ lam ^ j := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        have h1_le : (1 : ℝ) ≤ ((t - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - j)
        have hinv : ((t - j : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
        simpa using mul_le_mul_of_nonneg_right hinv (pow_nonneg h0.le j)
      let shiftEmb : ℕ ↪ ℕ := ⟨fun k ↦ (m + 1) + k, fun _ _ h ↦ Nat.add_left_cancel h⟩
      have hshift_apply : ∀ k : ℕ, shiftEmb k = (m + 1) + k := fun _ ↦ rfl
      have hsub : Finset.Icc (m + 1) (t - 1) ⊆ (Finset.range t).map shiftEmb := by
        intro j hj
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range] at hj ⊢
        exact ⟨j - (m + 1), by omega, by rw [hshift_apply]; omega⟩
      have htail : ∑ j ∈ Finset.Icc (m + 1) (t - 1), lam ^ j ≤ lam ^ (m + 1) / (1 - lam) := by
        calc
          ∑ j ∈ Finset.Icc (m + 1) (t - 1), lam ^ j
              ≤ ∑ j ∈ (Finset.range t).map shiftEmb, lam ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg h0.le _
          _ = ∑ k ∈ Finset.range t, lam ^ ((m + 1) + k) := by
                simp only [Finset.sum_map, hshift_apply]
          _ = lam ^ (m + 1) * ∑ k ∈ Finset.range t, lam ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [pow_add]
          _ ≤ lam ^ (m + 1) * (1 / (1 - lam)) :=
                mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub h0 h1 t) (pow_nonneg h0.le _)
          _ = lam ^ (m + 1) / (1 - lam) := by ring
      have hpow_m : lam ^ (m + 1) ≤ 2 * lam / ((t : ℝ) * (1 - lam)) :=
        pow_half_succ_le h0 h1 ht2'
      calc
        ∑ j ∈ Finset.Icc (m + 1) (t - 1), ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j
            ≤ ∑ j ∈ Finset.Icc (m + 1) (t - 1), lam ^ j := Finset.sum_le_sum hterm2
        _ ≤ lam ^ (m + 1) / (1 - lam) := htail
        _ ≤ (2 * lam / ((t : ℝ) * (1 - lam))) / (1 - lam) :=
              div_le_div_of_nonneg_right hpow_m h1'.le
        _ = 2 * lam / ((t : ℝ) * (1 - lam) ^ 2) := by rw [div_div, sq, mul_assoc]
    have hcomb : 2 * lam / ((t : ℝ) * (1 - lam)) + 2 * lam / ((t : ℝ) * (1 - lam) ^ 2) =
        repairedStepConst lam / (t : ℝ) := by
      have h1_rew : 2 * lam / ((t : ℝ) * (1 - lam)) =
          2 * lam * (1 - lam) / ((t : ℝ) * (1 - lam) ^ 2) := by
        rw [sq, ← mul_assoc, mul_div_mul_right _ _ h1'.ne']
      rw [h1_rew, ← add_div, repairedStepConst_def, div_div, mul_comm (t : ℝ)]
      congr 1
      ring
    linarith

/-- Repaired step-size convolution bound over `Finset.Icc 1 (t - 1)`: if `0 ≤ η s ≤ c / s` for all
`s ≥ 1` and `λ ∈ (0, 1)`, then `∑_{j=1}^{t-1} η_{t-j} λ^j ≤ c * repairedStepConst λ / t`. -/
theorem sum_stepsize_mul_pow_le {lam c : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ c / (s : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j ≤ c * repairedStepConst lam / (t : ℝ) := by
  have hterm : ∀ j ∈ Finset.Icc 1 (t - 1),
      η (t - j) * lam ^ j ≤ c * (((t - j : ℕ) : ℝ)⁻¹ * lam ^ j) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hη_le := (hη (t - j) (by omega)).2
    calc
      η (t - j) * lam ^ j ≤ (c / ((t - j : ℕ) : ℝ)) * lam ^ j :=
        mul_le_mul_of_nonneg_right hη_le (pow_nonneg h0.le j)
      _ = c * (((t - j : ℕ) : ℝ)⁻¹ * lam ^ j) := by ring
  calc
    ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j
        ≤ ∑ j ∈ Finset.Icc 1 (t - 1), c * (((t - j : ℕ) : ℝ)⁻¹ * lam ^ j) :=
          Finset.sum_le_sum hterm
    _ = c * ∑ j ∈ Finset.Icc 1 (t - 1), ((t - j : ℕ) : ℝ)⁻¹ * lam ^ j :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ c * (repairedStepConst lam / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_pow_le h0 h1 ht) hc
    _ = c * repairedStepConst lam / (t : ℝ) := (mul_div_assoc _ _ _).symm

/-- Repaired step-size convolution bound over `Finset.Ico 1 t`. -/
theorem sum_stepsize_mul_pow_Ico_le {lam c : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ c / (s : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Ico 1 t, η (t - j) * lam ^ j ≤ c * repairedStepConst lam / (t : ℝ) := by
  have hIco : Finset.Ico 1 t = Finset.Icc 1 (t - 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco]
  exact sum_stepsize_mul_pow_le h0 h1 hc hη ht

private lemma sum_range_pred_eq_sum_Icc (g : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t - 1), g (k + 1) = ∑ j ∈ Finset.Icc 1 (t - 1), g j := by
  refine Finset.sum_nbij (fun k ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    exact Nat.add_right_cancel h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro _ _
    rfl

/-- Repaired step-size convolution bound shifted to `Finset.range (t - 1)`. -/
theorem sum_stepsize_mul_pow_range_le {lam c : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ c / (s : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (t - 1), η (t - (k + 1)) * lam ^ (k + 1) ≤
      c * repairedStepConst lam / (t : ℝ) := by
  rw [sum_range_pred_eq_sum_Icc (fun j ↦ η (t - j) * lam ^ j) t]
  exact sum_stepsize_mul_pow_le h0 h1 hc hη ht

/-- Repaired step-size convolution bound in reversed index order `∑_{s=1}^{t-1} η_s λ^{t-s}`. -/
theorem sum_stepsize_mul_pow_rev_Icc_le {lam c : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ c / (s : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 (t - 1), η s * lam ^ (t - s) ≤ c * repairedStepConst lam / (t : ℝ) := by
  have hrev : ∑ s ∈ Finset.Icc 1 (t - 1), η s * lam ^ (t - s) =
      ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j := by
    refine Finset.sum_nbij (fun s ↦ t - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hs₁ hs₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨t - j, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      have hts : t - (t - s) = s := by omega
      rw [hts]
  rw [hrev]
  exact sum_stepsize_mul_pow_le h0 h1 hc hη ht

/-- Repaired step-size convolution bound in reversed `Finset.range (t - 1)` form
`∑_{k=0}^{t-2} η_{k+1} λ^{t-(k+1)}`. -/
theorem sum_stepsize_mul_pow_rev_range_le {lam c : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (hc : 0 ≤ c)
    {η : ℕ → ℝ} (hη : ∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ c / (s : ℝ))
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ Finset.range (t - 1), η (k + 1) * lam ^ (t - (k + 1)) ≤
      c * repairedStepConst lam / (t : ℝ) := by
  rw [sum_range_pred_eq_sum_Icc (fun s ↦ η s * lam ^ (t - s)) t]
  exact sum_stepsize_mul_pow_rev_Icc_le h0 h1 hc hη ht

private lemma block_sum_ge_of_le {a b : ℕ} {q : ℝ} (hb : b ≤ 80)
    (hq : q ≤ (∑ k ∈ Finset.range (b - a), ((80 - (a + k) : ℕ) : ℝ)⁻¹) *
      (49 / 50 : ℝ) ^ (b - 1)) :
    q ≤ ∑ j ∈ Finset.Ico a b, ((80 - j : ℕ) : ℝ)⁻¹ * (49 / 50 : ℝ) ^ j := by
  refine hq.trans ?_
  rw [← Finset.sum_Ico_eq_sum_range (fun x : ℕ ↦ ((80 - x : ℕ) : ℝ)⁻¹) a b, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp only [Finset.mem_Ico] at hj
  have hpow : (49 / 50 : ℝ) ^ (b - 1) ≤ (49 / 50 : ℝ) ^ j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Counterexample showing that for `c = 1`, `η s = (s : ℝ)⁻¹`, `λ = 49 / 50 ∈ (0, 1)`, and
`t = 80`, the step-size convolution sum `∑_{j=1}^{t-1} η_{t-j} λ^j` exceeds both
`paperStabilityConst λ / t` and `paperStabilityConstMin λ / t`. -/
theorem exists_not_sum_stepsize_mul_pow_le_paperStabilityConst :
    ∃ (lam : ℝ) (η : ℕ → ℝ) (t : ℕ),
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 ≤ t ∧
      (∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ 1 / (s : ℝ)) ∧
      paperStabilityConst lam / (t : ℝ) < ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j ∧
      paperStabilityConstMin lam / (t : ℝ) < ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j := by
  refine ⟨49 / 50, fun s ↦ (s : ℝ)⁻¹, 80, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_⟩
  · intro s hs
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨inv_nonneg.mpr hs_pos.le, by rw [one_div]⟩
  all_goals
    have h10 : (1 : ℝ) / (49 / 50 : ℝ) = 50 / 49 := by norm_num
    have hx_pos : (0 : ℝ) < (50 / 49 : ℝ) := by norm_num
    have hlog_ge : (1 / 50 : ℝ) ≤ Real.log (50 / 49) := by
      have h1 := Real.one_sub_inv_le_log_of_pos hx_pos
      linarith
    have hlog_le : Real.log (50 / 49) ≤ 1 / 49 := by
      have h1 := Real.log_le_sub_one_of_pos hx_pos
      linarith
    have hlog_pos : 0 < Real.log (50 / 49) := by linarith
    have hinv_log : 2 / Real.log (50 / 49) ≤ 100 := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    have hsum_gt : (133 / 100 : ℝ) <
        ∑ j ∈ Finset.Icc 1 (80 - 1), ((80 - j : ℕ) : ℝ)⁻¹ * (49 / 50 : ℝ) ^ j := by
      have hIcc : Finset.Icc 1 (80 - 1) = Finset.Ico 1 80 := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIcc]
      let f : ℕ → ℝ := fun j ↦ ((80 - j : ℕ) : ℝ)⁻¹ * (49 / 50 : ℝ) ^ j
      have hsplit : ∑ j ∈ Finset.Ico 1 80, f j =
          ∑ j ∈ Finset.Ico 1 17, f j + ∑ j ∈ Finset.Ico 17 33, f j +
          ∑ j ∈ Finset.Ico 33 49, f j + ∑ j ∈ Finset.Ico 49 65, f j +
          ∑ j ∈ Finset.Ico 65 76, f j + ∑ j ∈ Finset.Ico 76 80, f j := by
        have h1 := Finset.sum_Ico_consecutive f (by omega : 1 ≤ 17) (by omega : 17 ≤ 80)
        have h2 := Finset.sum_Ico_consecutive f (by omega : 17 ≤ 33) (by omega : 33 ≤ 80)
        have h3 := Finset.sum_Ico_consecutive f (by omega : 33 ≤ 49) (by omega : 49 ≤ 80)
        have h4 := Finset.sum_Ico_consecutive f (by omega : 49 ≤ 65) (by omega : 65 ≤ 80)
        have h5 := Finset.sum_Ico_consecutive f (by omega : 65 ≤ 76) (by omega : 76 ≤ 80)
        linarith
      have hb1 : (16 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 1 17, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hb2 : (15 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 17 33, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hb3 : (15 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 33 49, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hb4 : (19 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 49 65, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hb5 : (27 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 65 76, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hb6 : (42 / 100 : ℝ) ≤ ∑ j ∈ Finset.Ico 76 80, f j :=
        block_sum_ge_of_le (by omega) (by norm_num [Finset.sum_range_succ])
      have hsum_f : (133 / 100 : ℝ) < ∑ j ∈ Finset.Ico 1 80, f j := by linarith
      exact hsum_f
  · rw [paperStabilityConst_def, h10]
    have hconst_le : 2 * (49 / 50 : ℝ) ^ 2 + 4 * (49 / 50 : ℝ) ^ 2 * Real.log (50 / 49) +
        2 * (49 / 50 : ℝ) + 2 / Real.log (50 / 49) ≤ 104 := by
      have hterm_log : 4 * (49 / 50 : ℝ) ^ 2 * Real.log (50 / 49) ≤
          4 * (49 / 50 : ℝ) ^ 2 * (1 / 49) := by gcongr
      linarith
    have hrhs_le : (2 * (49 / 50 : ℝ) ^ 2 + 4 * (49 / 50 : ℝ) ^ 2 * Real.log (50 / 49) +
        2 * (49 / 50 : ℝ) + 2 / Real.log (50 / 49)) / ((80 : ℕ) : ℝ) ≤ 104 / 80 :=
      div_le_div_of_nonneg_right hconst_le (by norm_num)
    linarith
  · rw [paperStabilityConstMin_def, h10]
    have hm1 : min (2 * (49 / 50 : ℝ))
        ((1 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (1 / Real.log (50 / 49))) ≤ 98 / 50 :=
      (min_le_left _ _).trans (by norm_num)
    have hm2 : min (4 * (49 / 50 : ℝ) * Real.log (50 / 49))
        ((4 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (2 / Real.log (50 / 49))) ≤ 4 / 50 := by
      refine (min_le_left _ _).trans ?_
      have : 4 * (49 / 50 : ℝ) * Real.log (50 / 49) ≤ 4 * (49 / 50 : ℝ) * (1 / 49) := by gcongr
      linarith
    have hconst_le : min (2 * (49 / 50 : ℝ))
        ((1 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (1 / Real.log (50 / 49))) +
        min (4 * (49 / 50 : ℝ) * Real.log (50 / 49))
          ((4 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (2 / Real.log (50 / 49))) +
        min (2 * (49 / 50 : ℝ))
          ((1 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (1 / Real.log (50 / 49))) +
        2 / Real.log (50 / 49) ≤ 104 := by linarith
    have hrhs_le : (min (2 * (49 / 50 : ℝ))
        ((1 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (1 / Real.log (50 / 49))) +
        min (4 * (49 / 50 : ℝ) * Real.log (50 / 49))
          ((4 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (2 / Real.log (50 / 49))) +
        min (2 * (49 / 50 : ℝ))
          ((1 / Real.log (50 / 49)) * (49 / 50 : ℝ) ^ (1 / Real.log (50 / 49))) +
        2 / Real.log (50 / 49)) / ((80 : ℕ) : ℝ) ≤ 104 / 80 :=
      div_le_div_of_nonneg_right hconst_le (by norm_num)
    linarith

end RepairedStepsizeBound

end Papers.arxiv_2112_15486
