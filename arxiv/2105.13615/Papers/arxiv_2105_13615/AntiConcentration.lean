module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

/-!
# Anti-Concentration on the Sign Cube and Coordinate Sign Measures

This module formalizes the uniform sign-cube anti-concentration bounds and the coordinate sign-law
and product-variance foundations for Gal Yehuda and Amir Yehudayoff, *A lower bound for essential
covers of the cube* (`arXiv:2105.13615v1`), Sections 2.3 and 2.4:

- **Littlewood–Offord–Erdős on `{-1, 1}^ι`**: `uniformSignCubeMeasure_dotProduct_eq_le`, bounding
  `Pr[x ⬝ᵥ v = a] ≤ 1 / √(Function.support v).ncard` under `uniformSignCubeMeasure ι`.
- **Many-scales anti-concentration on `{-1, 1}^ι`**:
  `exists_antiConcentration_hasManyScales_signCube` and its cube specialization
  `exists_antiConcentration_hasManyScalesCube`.
- **Coordinate sign distribution `signCoordMeasure`**: Probability measure on `{1, -1}` with mean
  `w` and variance `1 - w^2` for `w ∈ [-1, 1]`, used for randomized rounding in Phase III.
- **Product-measure characterization and variance on `{1, -1}^ι`**: Bernoulli and `SignCube.vertex`
  pushforward representations for arbitrary `{1, -1}`-supported probability measures, together with
  `variance_sum_pi_of_sign_support` computing `Var[fun z ↦ ∑ j, z j; Measure.pi μ]`.

## Main declarations

- `Papers.arxiv_2105_13615.uniformSignCubeMeasure_dotProduct_eq_le`
- `Papers.arxiv_2105_13615.exists_antiConcentration_hasManyScales_signCube`
- `Papers.arxiv_2105_13615.exists_antiConcentration_hasManyScalesCube`
- `Papers.arxiv_2105_13615.signCoordMeasure`
- `Papers.arxiv_2105_13615.integral_id_signCoordMeasure`
- `Papers.arxiv_2105_13615.integral_sub_sq_signCoordMeasure`
- `Papers.arxiv_2105_13615.variance_id_signCoordMeasure`
- `Papers.arxiv_2105_13615.pi_eq_map_signCubeVertex_of_sign_support`
- `Papers.arxiv_2105_13615.variance_sum_pi_of_sign_support`

## Source correspondence

- `main.tex`:
  - Section 2.3 (`Claim 5`, ``):
    `uniformSignCubeMeasure_dotProduct_eq_le`.
  - Section 2.3 (`Lemma 6`, ``):
    `exists_antiConcentration_hasManyScales_signCube`,
    `exists_antiConcentration_hasManyScalesCube`.
  - Section 2.4 (Phase III randomized rounding marginals and coordinate-sum variance, lines
    452–469 and 498–509): `signCoordMeasure`, `integral_id_signCoordMeasure`,
    `integral_sub_sq_signCoordMeasure`, `variance_id_signCoordMeasure`,
    `variance_sum_pi_of_sign_support`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Finset NNReal ENNReal unitInterval

private lemma measurable_dotProduct_right {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Measurable (fun x : ι → ℝ ↦ x ⬝ᵥ v) := by
  simp_rw [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

/-! ### 1. Littlewood–Offord–Erdős anti-concentration on `{-1, 1}^ι` -/

section SparseAntiConcentration

/-- Littlewood–Offord–Erdős anti-concentration on `{-1, 1}^ι`: for every `v : ι → ℝ` with positive
support size and every `a : ℝ`, the probability under `uniformSignCubeMeasure ι` that `x ⬝ᵥ v = a`
is at most `1 / √(Function.support v).ncard`. -/
theorem uniformSignCubeMeasure_dotProduct_eq_le {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : 0 < (Function.support v).ncard) (a : ℝ) :
    (uniformSignCubeMeasure ι).real {x | x ⬝ᵥ v = a} ≤
      1 / Real.sqrt (Function.support v).ncard := by
  have hv0 : v ≠ 0 := (ncard_support_pos_iff v).mp hv
  have hmeas : MeasurableSet {x : ι → ℝ | x ⬝ᵥ v = a} :=
    (measurable_dotProduct_right v) (measurableSet_singleton a)
  rw [uniformSignCubeMeasure_real_apply ι hmeas]
  have hpre : SignCube.vertex ⁻¹' {x : ι → ℝ | x ⬝ᵥ v = a} =
      {b : ι → Bool | (∑ j : ι, if b j then v j else 0) = (a + ∑ j : ι, v j) / 2} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dotProduct_signCubeVertex]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact littlewood_offord_real_le hv0 ((a + ∑ j : ι, v j) / 2)

end SparseAntiConcentration

/-! ### 2. Exponential anti-concentration for many-scales vectors on `{-1, 1}^ι` -/

section ManyScalesSignCube

/-- Exponential anti-concentration on `{-1, 1}^ι` for vectors with many scales: there exists a
constant `C₁ > 1` such that whenever `HasManyScalesWithSmallest v S δ` holds with `0 < δ`, for
every `a : ℝ` and `2 ≤ b` the probability under `uniformSignCubeMeasure ι` that
`|x ⬝ᵥ v - a| ≤ b * δ` is strictly less than `C₁ * exp (-S / C₁ + C₁ * log b)`. -/
theorem exists_antiConcentration_hasManyScales_signCube :
    ∃ C₁ : ℝ, 1 < C₁ ∧
      ∀ {ι : Type*} [Fintype ι] {S : ℕ} {v : ι → ℝ} {δ : ℝ},
        HasManyScalesWithSmallest v S δ → 0 < δ → ∀ (a : ℝ) {b : ℝ}, 2 ≤ b →
          (uniformSignCubeMeasure ι).real {x | |x ⬝ᵥ v - a| ≤ b * δ} <
            C₁ * Real.exp (-(S : ℝ) / C₁ + C₁ * Real.log b) := by
  obtain ⟨C₁, hC₁_gt, hC₁⟩ := exists_antiConcentration_hasManyScales
  refine ⟨C₁, hC₁_gt, fun {ι} _ {S} {v} {δ} hv hδ a {b} hb ↦ ?_⟩
  have hmeas : MeasurableSet {x : ι → ℝ | |x ⬝ᵥ v - a| ≤ b * δ} :=
    ((measurable_dotProduct_right v).sub measurable_const).norm measurableSet_Iic
  rw [uniformSignCubeMeasure_real_apply ι hmeas]
  have hsub : SignCube.vertex ⁻¹' {x : ι → ℝ | |x ⬝ᵥ v - a| ≤ b * δ} ⊆
      {x : ι → Bool | |(∑ j : ι, if x j then v j else 0) - (a + ∑ j : ι, v j) / 2| < b * δ} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, dotProduct_signCubeVertex] at hx ⊢
    have hlin : 2 * (∑ j : ι, if x j then v j else 0) - (∑ j : ι, v j) - a =
        2 * ((∑ j : ι, if x j then v j else 0) - (a + ∑ j : ι, v j) / 2) := by ring
    rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hx
    exact lt_of_le_of_lt
      (by linarith :
        |(∑ j : ι, if x j then v j else 0) - (a + ∑ j : ι, v j) / 2| ≤ (b / 2) * δ)
      (mul_lt_mul_of_pos_right (by linarith) hδ)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans_lt ?_
  rw [uniformBoolCubeMeasure_def]
  exact hC₁ hv hδ ((a + ∑ j : ι, v j) / 2) hb

/-- Cube-dimension specialization of many-scales anti-concentration: there exists `C₁ > 1` such
that whenever `HasManyScalesCubeWithSmallest v n δ` holds with `0 < δ`, for every `a : ℝ` and
`2 ≤ b`, `(uniformSignCubeMeasure (Fin n)).real {x | |x ⬝ᵥ v - a| ≤ b * δ} <
C₁ * exp (-scaleCount n / C₁ + C₁ * log b)`. -/
theorem exists_antiConcentration_hasManyScalesCube :
    ∃ C₁ : ℝ, 1 < C₁ ∧
      ∀ {n : ℕ} {v : Fin n → ℝ} {δ : ℝ},
        HasManyScalesCubeWithSmallest v n δ → 0 < δ → ∀ (a : ℝ) {b : ℝ}, 2 ≤ b →
          (uniformSignCubeMeasure (Fin n)).real {x | |x ⬝ᵥ v - a| ≤ b * δ} <
            C₁ * Real.exp (-(scaleCount n : ℝ) / C₁ + C₁ * Real.log b) := by
  obtain ⟨C₁, hC₁_gt, hC₁⟩ := exists_antiConcentration_hasManyScales_signCube
  exact ⟨C₁, hC₁_gt, fun hv ↦ hC₁ ((hasManyScalesCubeWithSmallest_iff _ _ _).mp hv)⟩

end ManyScalesSignCube

/-! ### 3. Coordinate sign probability measure `signCoordMeasure` -/

section SignCoordMeasure

private noncomputable def signCoordBias (w : ℝ) : unitInterval :=
  ⟨(1 + max (-1) (min 1 w)) / 2,
    by linarith [le_max_left (-1) (min 1 w)],
    by linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 w)]⟩

private lemma coe_signCoordBias {w : ℝ} (hw : |w| ≤ 1) :
    (signCoordBias w : ℝ) = (1 + w) / 2 := by
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  simp [signCoordBias, min_eq_right hw2, max_eq_right hw1]

/-- Coordinate sign probability measure on `ℝ` supported on `{1, -1}`, assigning mass
`(1 + w) / 2` to `{1}` and `(1 - w) / 2` to `{-1}` after clamping `w` to `[-1, 1]`. -/
noncomputable def signCoordMeasure (w : ℝ) : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (-1 : ℝ)
    ⟨(1 + max (-1) (min 1 w)) / 2,
      by linarith [le_max_left (-1) (min 1 w)],
      by linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 w)]⟩

/-- Definitional expansion of `signCoordMeasure` as a two-point `bernoulliMeasure` on `{1, -1}`. -/
theorem signCoordMeasure_def (w : ℝ) :
    signCoordMeasure w =
      bernoulliMeasure (1 : ℝ) (-1 : ℝ)
        ⟨(1 + max (-1) (min 1 w)) / 2,
          by linarith [le_max_left (-1) (min 1 w)],
          by linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 w)]⟩ := by
  rfl

private lemma signCoordMeasure_eq_bernoulli (w : ℝ) :
    signCoordMeasure w = bernoulliMeasure (1 : ℝ) (-1 : ℝ) (signCoordBias w) := rfl

/-- `signCoordMeasure w` is a probability measure on `ℝ` for every `w : ℝ`. -/
instance instIsProbabilityMeasureSignCoordMeasure (w : ℝ) :
    IsProbabilityMeasure (signCoordMeasure w) := by
  rw [signCoordMeasure_eq_bernoulli]
  infer_instance

/-- `signCoordMeasure w` assigns full probability `1` to `{1, -1}` for every `w : ℝ`. -/
theorem signCoordMeasure_support (w : ℝ) :
    signCoordMeasure w ({1, -1} : Set ℝ) = 1 := by
  rw [signCoordMeasure_eq_bernoulli]
  exact bernoulliMeasure_apply_of_mem_of_mem (signCoordBias w)
    ((measurableSet_singleton (-1)).insert 1)
    (Set.mem_insert 1 {-1}) (Set.mem_insert_of_mem 1 rfl)

/-- For `|w| ≤ 1`, `signCoordMeasure w` assigns real probability `(1 + w) / 2` to `{1}`. -/
theorem signCoordMeasure_real_one {w : ℝ} (hw : |w| ≤ 1) :
    (signCoordMeasure w).real {1} = (1 + w) / 2 := by
  rw [signCoordMeasure_eq_bernoulli,
    bernoulliMeasure_real_apply_of_mem_of_notMem (signCoordBias w)
      (measurableSet_singleton 1) rfl (by norm_num),
    coe_signCoordBias hw]

/-- For `|w| ≤ 1`, `signCoordMeasure w` assigns real probability `(1 - w) / 2` to `{-1}`. -/
theorem signCoordMeasure_real_neg_one {w : ℝ} (hw : |w| ≤ 1) :
    (signCoordMeasure w).real {-1} = (1 - w) / 2 := by
  rw [signCoordMeasure_eq_bernoulli,
    bernoulliMeasure_real_apply_of_notMem_of_mem (signCoordBias w)
      (measurableSet_singleton (-1)) (by norm_num) rfl,
    coe_signCoordBias hw]
  ring

/-- Every Banach-space-valued function is integrable with respect to `signCoordMeasure w`. -/
theorem integrable_signCoordMeasure {E : Type*} [NormedAddCommGroup E] (w : ℝ) (f : ℝ → E) :
    Integrable f (signCoordMeasure w) := by
  rw [signCoordMeasure_eq_bernoulli]
  exact integrable_bernoulliMeasure (1 : ℝ) (-1 : ℝ) (signCoordBias w) f

/-- Explicit two-point expectation formula under `signCoordMeasure w` when `|w| ≤ 1`. -/
theorem integral_signCoordMeasure {w : ℝ} (hw : |w| ≤ 1) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂signCoordMeasure w = ((1 + w) / 2) * f 1 + ((1 - w) / 2) * f (-1) := by
  rw [signCoordMeasure_eq_bernoulli, integral_bernoulliMeasure, coe_signCoordBias hw]
  simp only [smul_eq_mul]
  ring

/-- For `|w| ≤ 1`, the mean `∫ x, x ∂signCoordMeasure w` equals `w`. -/
theorem integral_id_signCoordMeasure {w : ℝ} (hw : |w| ≤ 1) :
    ∫ x : ℝ, x ∂signCoordMeasure w = w := by
  rw [integral_signCoordMeasure hw (fun x ↦ x)]
  ring

/-- For `|w| ≤ 1`, the centered second moment `∫ x, (x - w)^2 ∂signCoordMeasure w` equals
`1 - w^2`. -/
theorem integral_sub_sq_signCoordMeasure {w : ℝ} (hw : |w| ≤ 1) :
    ∫ x : ℝ, (x - w) ^ 2 ∂signCoordMeasure w = 1 - w ^ 2 := by
  rw [integral_signCoordMeasure hw (fun x ↦ (x - w) ^ 2)]
  ring

/-- For `|w| ≤ 1`, the variance `Var[id; signCoordMeasure w]` equals `1 - w^2`. -/
theorem variance_id_signCoordMeasure {w : ℝ} (hw : |w| ≤ 1) :
    Var[id; signCoordMeasure w] = 1 - w ^ 2 := by
  have hmean : (signCoordMeasure w)[id] = w := integral_id_signCoordMeasure hw
  rw [variance_eq_integral measurable_id.aemeasurable, hmean]
  exact integral_sub_sq_signCoordMeasure hw

end SignCoordMeasure

/-! ### 4. Probability measures supported on `{1, -1}` and product-measure variance -/

section SignSupportVariance

/-- For any probability measure `ν` on `ℝ` supported on `{1, -1}`,
`ν.real {-1} = 1 - ν.real {1}`. -/
theorem measureReal_neg_one_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    ν.real {-1} = 1 - ν.real {1} := by
  have hpair : ({1, -1} : Set ℝ) = {1} ∪ {-1} := by ext x; simp [or_comm]
  have hdisj : Disjoint ({1} : Set ℝ) {-1} := Set.disjoint_singleton.mpr (by norm_num)
  have hsum : ν.real ({1, -1} : Set ℝ) = ν.real {1} + ν.real {-1} := by
    rw [hpair, measureReal_union hdisj (measurableSet_singleton (-1))]
  have hone : ν.real ({1, -1} : Set ℝ) = 1 := by
    rw [measureReal_def, hsupp, ENNReal.toReal_one]
  linarith

/-- Every probability measure `ν` on `ℝ` with `ν {1, -1} = 1` coincides with
`bernoulliMeasure 1 (-1) ⟨ν.real {1}, measureReal_nonneg, measureReal_le_one⟩`. -/
theorem eq_bernoulliMeasure_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    ν = bernoulliMeasure (1 : ℝ) (-1 : ℝ)
      ⟨ν.real {1}, measureReal_nonneg, measureReal_le_one⟩ := by
  let u : unitInterval := ⟨ν.real {1}, measureReal_nonneg, measureReal_le_one⟩
  have hpair_meas : MeasurableSet ({1, -1} : Set ℝ) := (measurableSet_singleton (-1)).insert 1
  have hcompl : ν ({1, -1} : Set ℝ)ᶜ = 0 := (prob_compl_eq_zero_iff hpair_meas).mpr hsupp
  refine eq_bernoulliMeasure (x := (1 : ℝ)) (y := (-1 : ℝ)) (p := u) ?_ ?_ ?_ ?_
  · intro s _ h1 hm1
    have hsub : ({1, -1} : Set ℝ) ⊆ s := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact h1
      · rwa [Set.mem_singleton_iff.mp hz']
    exact le_antisymm prob_le_one (hsupp ▸ measure_mono hsub)
  · intro s _ h1 hm1
    have hle1 : ν {1} ≤ ν s := measure_mono (Set.singleton_subset_iff.mpr h1)
    have hsub : s ⊆ {1} ∪ ({1, -1} : Set ℝ)ᶜ := fun z hzs ↦ by
      by_cases hz1 : z = 1
      · exact Or.inl (Set.mem_singleton_iff.mpr hz1)
      · refine Or.inr fun hmem ↦ ?_
        rcases Set.mem_insert_iff.mp hmem with rfl | hz'
        · exact hz1 rfl
        · exact hm1 (Set.mem_singleton_iff.mp hz' ▸ hzs)
    have hle2 : ν s ≤ ν {1} :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hcompl]))
    have hs_eq : ν s = ν {1} := le_antisymm hle2 hle1
    have hu : (↑(unitInterval.toNNReal u) : ℝ≥0∞) = ν {1} := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (ν.real {1}) = ν {1}
      exact ENNReal.ofReal_toReal (measure_ne_top ν {1})
    exact hs_eq.trans hu.symm
  · intro s _ h1 hm1
    have hle1 : ν {-1} ≤ ν s := measure_mono (Set.singleton_subset_iff.mpr hm1)
    have hsub : s ⊆ {-1} ∪ ({1, -1} : Set ℝ)ᶜ := fun z hzs ↦ by
      by_cases hzm1 : z = -1
      · exact Or.inl (Set.mem_singleton_iff.mpr hzm1)
      · refine Or.inr fun hmem ↦ ?_
        rcases Set.mem_insert_iff.mp hmem with rfl | hz'
        · exact h1 hzs
        · exact hzm1 (Set.mem_singleton_iff.mp hz')
    have hle2 : ν s ≤ ν {-1} :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hcompl]))
    have hs_eq : ν s = ν {-1} := le_antisymm hle2 hle1
    have hsu : (↑(unitInterval.toNNReal (unitInterval.symm u)) : ℝ≥0∞) = ν {-1} := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change ENNReal.ofReal (1 - ν.real {1}) = ν {-1}
      rw [← measureReal_neg_one_of_sign_support hsupp]
      exact ENNReal.ofReal_toReal (measure_ne_top ν {-1})
    exact hs_eq.trans hsu.symm
  · intro s _ h1 hm1
    have hsub : s ⊆ ({1, -1} : Set ℝ)ᶜ := fun z hzs hmem ↦ by
      rcases Set.mem_insert_iff.mp hmem with rfl | hz'
      · exact h1 hzs
      · exact hm1 (Set.mem_singleton_iff.mp hz' ▸ hzs)
    exact measure_mono_null hsub hcompl

/-- Every probability measure `ν` on `ℝ` with `ν {1, -1} = 1` is the pushforward of
`bernoulliMeasure true false ⟨ν.real {1}, ...⟩` under `fun b : Bool ↦ if b then 1 else -1`. -/
theorem eq_map_bernoulliMeasure_bool_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    ν = (bernoulliMeasure true false
      ⟨ν.real {1}, measureReal_nonneg, measureReal_le_one⟩).map
        (fun b : Bool ↦ if b then (1 : ℝ) else -1) := by
  rw [map_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact eq_bernoulliMeasure_of_sign_support hsupp

/-- Any product probability measure `Measure.pi μ` whose marginals satisfy `μ j {1, -1} = 1`
equals the pushforward of the product Bernoulli measure on `ι → Bool` under `SignCube.vertex`. -/
theorem pi_eq_map_signCubeVertex_of_sign_support {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1) :
    Measure.pi μ =
      (Measure.pi fun j : ι ↦
        bernoulliMeasure true false
          ⟨(μ j).real {1}, measureReal_nonneg, measureReal_le_one⟩).map SignCube.vertex := by
  let u : ι → unitInterval := fun j ↦ ⟨(μ j).real {1}, measureReal_nonneg, measureReal_le_one⟩
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hmap_j : ∀ j : ι, (bernoulliMeasure true false (u j)).map g = μ j := fun j ↦
    (eq_map_bernoulliMeasure_bool_of_sign_support (hsupp j)).symm
  have hsf : ∀ j : ι, SigmaFinite ((bernoulliMeasure true false (u j)).map g) := fun j ↦ by
    rw [hmap_j j]
    infer_instance
  have hpi := Measure.pi_map_pi (μ := fun j : ι ↦ bernoulliMeasure true false (u j))
    (f := fun _ ↦ g) (fun _ ↦ (measurable_of_countable g).aemeasurable)
  have hfun : (fun (b : ι → Bool) (j : ι) ↦ g (b j)) = SignCube.vertex :=
    funext fun b ↦ (SignCube.vertex_def b).symm
  change Measure.pi μ = (Measure.pi fun j : ι ↦ bernoulliMeasure true false (u j)).map
    SignCube.vertex
  rw [← hfun, hpi]
  exact congr_arg Measure.pi (funext fun j ↦ (hmap_j j).symm)

/-- Almost surely under any probability measure `ν` on `ℝ` with `ν {1, -1} = 1`,
`x = 1 ∨ x = -1`. -/
theorem ae_eq_one_or_neg_one_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    ∀ᵐ x ∂ν, x = 1 ∨ x = -1 := by
  rw [ae_iff]
  have hpair_meas : MeasurableSet ({1, -1} : Set ℝ) := (measurableSet_singleton (-1)).insert 1
  have hcompl : ν ({1, -1} : Set ℝ)ᶜ = 0 := (prob_compl_eq_zero_iff hpair_meas).mpr hsupp
  have hsub : {x : ℝ | ¬(x = 1 ∨ x = -1)} ⊆ ({1, -1} : Set ℝ)ᶜ := fun x hx hmem ↦
    hx (by simpa using hmem)
  exact measure_mono_null hsub hcompl

/-- Every coordinate vector sampled from `Measure.pi μ` with `μ j {1, -1} = 1` satisfies
`SignCube.IsSignVec` almost surely. -/
theorem ae_isSignVec_pi_of_sign_support {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1) :
    ∀ᵐ z ∂Measure.pi μ, SignCube.IsSignVec z := by
  simp_rw [SignCube.isSignVec_iff, ae_all_iff]
  intro j
  exact (measurePreserving_eval μ j).quasiMeasurePreserving.ae
    (ae_eq_one_or_neg_one_of_sign_support (hsupp j))

/-- For any probability measure `ν` on `ℝ` with `ν {1, -1} = 1`, the identity map belongs to
`MemLp id 2 ν`. -/
theorem memLp_two_id_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    MemLp id 2 ν := by
  rw [eq_bernoulliMeasure_of_sign_support hsupp,
    memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  exact integrable_bernoulliMeasure (1 : ℝ) (-1 : ℝ) _ _

/-- Two-point expectation formula for any probability measure `ν` on `ℝ` with `ν {1, -1} = 1`. -/
theorem integral_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂ν = ν.real {1} * f 1 + (1 - ν.real {1}) * f (-1) := by
  conv_lhs => rw [eq_bernoulliMeasure_of_sign_support hsupp]
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]

/-- For any probability measure `ν` on `ℝ` with `ν {1, -1} = 1`,
`∫ x, x ∂ν = 2 * ν.real {1} - 1`. -/
theorem integral_id_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    ∫ x : ℝ, x ∂ν = 2 * ν.real {1} - 1 := by
  rw [integral_of_sign_support hsupp (fun x ↦ x)]
  ring

/-- For any probability measure `ν` on `ℝ` with `ν {1, -1} = 1`,
`Var[id; ν] = 4 * ν.real {1} * (1 - ν.real {1})`. -/
theorem variance_id_of_sign_support {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν ({1, -1} : Set ℝ) = 1) :
    Var[id; ν] = 4 * ν.real {1} * (1 - ν.real {1}) := by
  have hmean : ν[id] = 2 * ν.real {1} - 1 := integral_id_of_sign_support hsupp
  rw [variance_eq_integral measurable_id.aemeasurable, hmean,
    integral_of_sign_support hsupp (fun x ↦ (id x - (2 * ν.real {1} - 1)) ^ 2)]
  simp only [id_eq]
  ring

/-- For any product probability measure `Measure.pi μ` on `ι → ℝ` whose marginals are supported on
`{1, -1}`, the variance of the coordinate sum `∑ j, z j` equals
`∑ j, 4 * (μ j).real {1} * (1 - (μ j).real {1})`. -/
theorem variance_sum_pi_of_sign_support {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ j)] (hsupp : ∀ j : ι, μ j ({1, -1} : Set ℝ) = 1) :
    Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi μ] =
      ∑ j : ι, 4 * (μ j).real {1} * (1 - (μ j).real {1}) := by
  have hfun : (fun z : ι → ℝ ↦ ∑ j : ι, z j) = ∑ j : ι, fun z : ι → ℝ ↦ id (z j) := by
    ext z
    simp
  rw [hfun, variance_sum_pi (fun j ↦ memLp_two_id_of_sign_support (hsupp j))]
  exact Finset.sum_congr rfl fun j _ ↦ variance_id_of_sign_support (hsupp j)

/-- When `|w j| ≤ 1` for all `j : ι`, the variance of `∑ j, z j` under
`Measure.pi (fun j ↦ signCoordMeasure (w j))` equals `∑ j, (1 - w j ^ 2)`. -/
theorem variance_sum_pi_signCoordMeasure {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ j : ι, |w j| ≤ 1) :
    Var[fun z : ι → ℝ ↦ ∑ j : ι, z j; Measure.pi fun j ↦ signCoordMeasure (w j)] =
      ∑ j : ι, (1 - w j ^ 2) := by
  rw [variance_sum_pi_of_sign_support (fun j ↦ signCoordMeasure_support (w j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signCoordMeasure_real_one (hw j)]
  ring

end SignSupportVariance

end Papers.arxiv_2105_13615
