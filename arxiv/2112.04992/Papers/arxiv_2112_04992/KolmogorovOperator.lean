module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_04992.AgeTestFunctions
public import Papers.arxiv_2112_04992.ConfigObservables
public import Papers.arxiv_2112_04992.MarkedConfig
public import Papers.arxiv_2112_04992.PotentialCharacteristics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Kolmogorov Operator and Action on Configuration Observables

Formalization of the backward Kolmogorov operator $L = L_1 + L_2 + L_3$ on marked configuration
observables, its action on general exponential observables $\exp(-\sum_{\hat{x} \in \hat{\gamma}}
g(\hat{x}))$ and on the countable test family $\mathcal{F}_\Theta$, uniform pointwise estimates,
and the corrected Proposition 2.11 under standard Lean axioms.

## Main declarations

- **Kolmogorov operator**: `Papers.arxiv_2112_04992.kolmogorovL₁`,
  `Papers.arxiv_2112_04992.kolmogorovL₂`, `Papers.arxiv_2112_04992.kolmogorovL₃`,
  `Papers.arxiv_2112_04992.kolmogorovOp`, linearity lemmas, and general exponential-observable
  action (`kolmogorovL₁_exp_neg_markedSum`, `kolmogorovL₂_exp_neg_markedSum`,
  `kolmogorovL₃_exp_neg_markedSum`, `kolmogorovOp_exp_neg_markedSum`).
- **Action on $\mathcal{F}_\Theta$ and uniform estimates (`\label{JJ1}`–`\label{JJ7}`)**:
  `kolmogorovL₁_configObs`,
  `Papers.arxiv_2112_04992.kolmogorovL₂_configObs`,
  `Papers.arxiv_2112_04992.kolmogorovL₃_configObs`,
  `Papers.arxiv_2112_04992.kolmogorovOp_configObs`,
  `Papers.arxiv_2112_04992.abs_kolmogorovL₁_configObs_le`,
  `Papers.arxiv_2112_04992.kolmogorovL₂_configObs_nonneg`,
  `Papers.arxiv_2112_04992.kolmogorovL₂_configObs_le`,
  `Papers.arxiv_2112_04992.abs_kolmogorovL₃_configObs_le`,
  `Papers.arxiv_2112_04992.abs_kolmogorovOp_configObs_le`.
- **Repaired Proposition 2.11**:
  `Papers.arxiv_2112_04992.kolmogorovOpConfigObsBorel`,
  `Papers.arxiv_2112_04992.measurable_kolmogorovOp_configObs`,
  `Papers.arxiv_2112_04992.continuous_kolmogorovOp_configObs_of_compactAge`,
  `Papers.arxiv_2112_04992.kolmogorovOpConfigObsBCF`,
  `Papers.arxiv_2112_04992.continuous_prod_compactAge_iff`,
  `Papers.arxiv_2112_04992.not_continuous_kolmogorovOp_configObs_real`.

## Source correspondence

`main.tex` (`arXiv:2112.04992v1`, Section 1 lines 145–173 and
Section 2.3 lines 883–985):
- `\label{S1}`: `kolmogorovL₁`, `kolmogorovL₂`, `kolmogorovL₃`, `kolmogorovOp`.
- `\label{JJ1}`–`\label{JJ7}`, `\label{Est1}`: explicit formulas and uniform
  bounds for `L₁`, `L₂`, `L₃`, and `L` on `configObs V σ θ`.
- `\label{Ju1pn}`: repaired range `BoundedBorelMap`, conditional continuity under `CompactAge`
  continuity of `m`, and counterexample on `ℝ` (`m(x, α) = α / (1 + α)`).

## Formalization Notes

In `arXiv:2112.04992v1` Proposition 2.11, the authors assert $L :
\mathcal{F}_\Theta \to C_{\mathrm{b}}(\widehat{\Gamma})$ under Assumption `\label{Jass}` alone.
However, Assumption `\label{Jass}` only assumes continuity of $m$ on $X \times \mathbb{R}_+$ with
the Euclidean age topology, whereas $\widehat{X} = X \times (\mathbb{R}_+, r)$ carries the
compactified age topology where $\alpha \to \infty$ converges to $0$. Consequently, $L_2 F^\theta$
and $L F^\theta$ are bounded Borel maps (`BoundedBorelMap`) in general, not necessarily continuous
on $\widehat{\Gamma}$; see `not_continuous_kolmogorovOp_configObs_real` for the counterexample
$m(x, \alpha) = \alpha / (1 + \alpha)$ on $\mathbb{R}$, and
`continuous_kolmogorovOp_configObs_of_compactAge` for the sharp continuity restoration.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Kolmogorov operator `L = L₁ + L₂ + L₃` -/

section KolmogorovOperator

variable {X : Type*} [TopologicalSpace X] {V : SpatialTestFamily X} {σ : AgeExponentSeq}

/-- Aging term $L_1 F(\hat{\gamma}) = \sum_{(x, \alpha) \in \hat{\gamma}} \partial_\alpha
F(\hat{\gamma})$ of the Kolmogorov operator. -/
def kolmogorovL₁ (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) : ℝ :=
  markedSum γ fun x α ↦ ageDeriv (fun β ↦ F (markedInsert x β (markedErase x α γ))) α

/-- Definitional unfolding of `kolmogorovL₁`. -/
theorem kolmogorovL₁_def (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) :
    kolmogorovL₁ F γ =
      markedSum γ fun x α ↦ ageDeriv (fun β ↦ F (markedInsert x β (markedErase x α γ))) α := by
  rfl

/-- Departure term $L_2 F(\hat{\gamma}) = \sum_{(x, \alpha) \in \hat{\gamma}} m(x, \alpha)
[F(\hat{\gamma} \setminus (x, \alpha)) - F(\hat{\gamma})]$. -/
def kolmogorovL₂ (m : X → ℝ≥0 → ℝ) (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) : ℝ :=
  markedSum γ fun x α ↦ m x α * (F (markedErase x α γ) - F γ)

/-- Definitional unfolding of `kolmogorovL₂`. -/
theorem kolmogorovL₂_def (m : X → ℝ≥0 → ℝ) (F : MarkedConfig V σ → ℝ)
    (γ : MarkedConfig V σ) :
    kolmogorovL₂ m F γ = markedSum γ fun x α ↦ m x α * (F (markedErase x α γ) - F γ) := by
  rfl

/-- Arrival term $L_3 F(\hat{\gamma}) = \int_X [F(\hat{\gamma} \cup (x, 0)) - F(\hat{\gamma})]\,
\chi(dx)$. -/
def kolmogorovL₃ [MeasurableSpace X] (χ : Measure X) (F : MarkedConfig V σ → ℝ)
    (γ : MarkedConfig V σ) : ℝ :=
  ∫ x, (F (markedInsert x 0 γ) - F γ) ∂χ

/-- Definitional unfolding of `kolmogorovL₃`. -/
theorem kolmogorovL₃_def [MeasurableSpace X] (χ : Measure X) (F : MarkedConfig V σ → ℝ)
    (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ F γ = ∫ x, (F (markedInsert x 0 γ) - F γ) ∂χ := by rfl

/-- Full backward Kolmogorov operator $L F = L_1 F + L_2 F + L_3 F$. -/
def kolmogorovOp [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) : ℝ :=
  kolmogorovL₁ F γ + kolmogorovL₂ m F γ + kolmogorovL₃ χ F γ

/-- Definitional unfolding of `kolmogorovOp`. -/
theorem kolmogorovOp_def [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ F γ = kolmogorovL₁ F γ + kolmogorovL₂ m F γ + kolmogorovL₃ χ F γ := by rfl

private lemma markedSum_congr_mem (γ : MarkedConfig V σ) {h₁ h₂ : X → ℝ≥0 → ℝ}
    (h : ∀ x, ∀ α ∈ (γ.marks x).ages, h₁ x α = h₂ x α) :
    markedSum γ h₁ = markedSum γ h₂ := by
  rw [markedSum_def, markedSum_def]
  congr 1; ext x
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun α hα ↦ h x α hα)

private lemma markedSum_add_of_summable (γ : MarkedConfig V σ) {h₁ h₂ : X → ℝ≥0 → ℝ}
    (hs₁ : Summable fun x ↦ ((γ.marks x).ages.map (h₁ x)).sum)
    (hs₂ : Summable fun x ↦ ((γ.marks x).ages.map (h₂ x)).sum) :
    markedSum γ (fun x α ↦ h₁ x α + h₂ x α) = markedSum γ h₁ + markedSum γ h₂ := by
  rw [markedSum_def, markedSum_def, markedSum_def, ← hs₁.tsum_add hs₂]
  congr 1; ext x
  simp [Multiset.sum_map_add]

private lemma markedSum_const_mul (γ : MarkedConfig V σ) (c : ℝ) (h : X → ℝ≥0 → ℝ) :
    markedSum γ (fun x α ↦ c * h x α) = c * markedSum γ h := by
  rw [markedSum_def, markedSum_def, ← tsum_mul_left]
  congr 1; ext x
  exact Multiset.sum_map_mul_left

private lemma markedSum_neg (γ : MarkedConfig V σ) (h : X → ℝ≥0 → ℝ) :
    markedSum γ (fun x α ↦ -h x α) = -markedSum γ h := by
  rw [markedSum_def, markedSum_def, ← tsum_neg]
  congr 1; ext x
  simp [Multiset.sum_map_neg]

private lemma markedSum_le_of_support_subset_compact (γ : MarkedConfig V σ) {h₁ h₂ : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs₁ : ∀ x ∉ K, ∀ α, h₁ x α = 0)
    (hs₂ : ∀ x ∉ K, ∀ α, h₂ x α = 0) (hle : ∀ x α, h₁ x α ≤ h₂ x α) :
    markedSum γ h₁ ≤ markedSum γ h₂ := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hs₁,
    markedSum_eq_sum_of_support_subset_compact γ hK hs₂]
  exact Finset.sum_le_sum fun x _ ↦ Multiset.sum_map_le_sum_map _ _ fun α _ ↦ hle x α

private lemma abs_markedSum_le_of_support_subset_compact (γ : MarkedConfig V σ) {h : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hs : ∀ x ∉ K, ∀ α, h x α = 0) :
    |markedSum γ h| ≤ markedSum γ (fun x α ↦ |h x α|) := by
  rw [markedSum_eq_sum_of_support_subset_compact γ hK hs,
    markedSum_eq_sum_of_support_subset_compact γ hK fun x hx α ↦ by rw [hs x hx α, abs_zero]]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
    Multiset.abs_sum_le_sum_abs.trans_eq (by rw [Multiset.map_map]; rfl))

/-- Any function with compact spatial support has summable site contributions on any `γ`. -/
theorem summable_markedSum_of_support_subset_compact (γ : MarkedConfig V σ) {g : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hg : ∀ x ∉ K, ∀ α, g x α = 0) :
    Summable fun x ↦ ((γ.marks x).ages.map (g x)).sum := by
  refine summable_of_ne_finset_zero (s := (γ.locallyFinite hK).toFinset) fun x hx ↦ ?_
  rw [Set.Finite.mem_toFinset] at hx
  by_cases hxK : x ∈ K
  · simp [show γ.marks x = ∅ from by_contra fun hne ↦ hx ⟨hxK, hne⟩]
  · simp [hg x hxK]

/-- Action of `kolmogorovL₁` on the zero observable. -/
@[simp] theorem kolmogorovL₁_zero (γ : MarkedConfig V σ) :
    kolmogorovL₁ (0 : MarkedConfig V σ → ℝ) γ = 0 := by
  simp [kolmogorovL₁_def, ageDeriv_def]

/-- Action of `kolmogorovL₂` on the zero observable. -/
@[simp] theorem kolmogorovL₂_zero (m : X → ℝ≥0 → ℝ) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (0 : MarkedConfig V σ → ℝ) γ = 0 := by
  simp [kolmogorovL₂_def]

/-- Action of `kolmogorovL₃` on the zero observable. -/
@[simp] theorem kolmogorovL₃_zero [MeasurableSpace X] (χ : Measure X) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (0 : MarkedConfig V σ → ℝ) γ = 0 := by
  simp [kolmogorovL₃_def]

/-- Action of `kolmogorovOp` on the zero observable. -/
@[simp] theorem kolmogorovOp_zero [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    (γ : MarkedConfig V σ) : kolmogorovOp m χ (0 : MarkedConfig V σ → ℝ) γ = 0 := by
  simp [kolmogorovOp_def]

/-- Action of `kolmogorovL₁` on constant observables. -/
@[simp] theorem kolmogorovL₁_const (c : ℝ) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (fun _ : MarkedConfig V σ ↦ c) γ = 0 := by
  simp [kolmogorovL₁_def, ageDeriv_def]

/-- Action of `kolmogorovL₂` on constant observables. -/
@[simp] theorem kolmogorovL₂_const (m : X → ℝ≥0 → ℝ) (c : ℝ) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (fun _ : MarkedConfig V σ ↦ c) γ = 0 := by
  simp [kolmogorovL₂_def]

/-- Action of `kolmogorovL₃` on constant observables. -/
@[simp] theorem kolmogorovL₃_const [MeasurableSpace X] (χ : Measure X) (c : ℝ)
    (γ : MarkedConfig V σ) : kolmogorovL₃ χ (fun _ : MarkedConfig V σ ↦ c) γ = 0 := by
  simp [kolmogorovL₃_def]

/-- Action of `kolmogorovOp` on constant observables. -/
@[simp] theorem kolmogorovOp_const [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X) (c : ℝ)
    (γ : MarkedConfig V σ) : kolmogorovOp m χ (fun _ : MarkedConfig V σ ↦ c) γ = 0 := by
  simp [kolmogorovOp_def]

/-- Scalar homogeneity of `kolmogorovL₁`. -/
theorem kolmogorovL₁_smul (c : ℝ) (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (c • F) γ = c * kolmogorovL₁ F γ := by
  rw [kolmogorovL₁_def, kolmogorovL₁_def, ← markedSum_const_mul]
  congr 1; ext x α
  simp only [Pi.smul_apply, smul_eq_mul, ageDeriv_def]
  exact derivWithin_const_mul_field c

/-- Scalar homogeneity of `kolmogorovL₂`. -/
theorem kolmogorovL₂_smul (c : ℝ) (m : X → ℝ≥0 → ℝ) (F : MarkedConfig V σ → ℝ)
    (γ : MarkedConfig V σ) : kolmogorovL₂ m (c • F) γ = c * kolmogorovL₂ m F γ := by
  rw [kolmogorovL₂_def, kolmogorovL₂_def, ← markedSum_const_mul]
  congr 1; ext x α
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity of `kolmogorovL₃`. -/
theorem kolmogorovL₃_smul [MeasurableSpace X] (c : ℝ) (χ : Measure X) (F : MarkedConfig V σ → ℝ)
    (γ : MarkedConfig V σ) : kolmogorovL₃ χ (c • F) γ = c * kolmogorovL₃ χ F γ := by
  rw [kolmogorovL₃_def, kolmogorovL₃_def, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Scalar homogeneity of `kolmogorovOp`. -/
theorem kolmogorovOp_smul [MeasurableSpace X] (c : ℝ) (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    (F : MarkedConfig V σ → ℝ) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (c • F) γ = c * kolmogorovOp m χ F γ := by
  rw [kolmogorovOp_def, kolmogorovOp_def, kolmogorovL₁_smul, kolmogorovL₂_smul, kolmogorovL₃_smul]
  ring

/-- Additivity of `kolmogorovL₁` under pointwise age-differentiability and summability. -/
theorem kolmogorovL₁_add {F₁ F₂ : MarkedConfig V σ → ℝ} {γ : MarkedConfig V σ}
    (hdiff₁ : ∀ x, ∀ α ∈ (γ.marks x).ages, DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F₁ (markedInsert x (Real.toNNReal u) (markedErase x α γ)))
      (Set.Ici 0) (α : ℝ))
    (hdiff₂ : ∀ x, ∀ α ∈ (γ.marks x).ages, DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F₂ (markedInsert x (Real.toNNReal u) (markedErase x α γ)))
      (Set.Ici 0) (α : ℝ))
    (hsum₁ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ ageDeriv (fun β ↦ F₁ (markedInsert x β (markedErase x α γ))) α).sum)
    (hsum₂ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ ageDeriv (fun β ↦ F₂ (markedInsert x β (markedErase x α γ))) α).sum) :
    kolmogorovL₁ (F₁ + F₂) γ = kolmogorovL₁ F₁ γ + kolmogorovL₁ F₂ γ := by
  rw [kolmogorovL₁_def, kolmogorovL₁_def, kolmogorovL₁_def,
    ← markedSum_add_of_summable γ hsum₁ hsum₂]
  refine markedSum_congr_mem γ fun x α hα ↦ ?_
  rw [ageDeriv_def, ageDeriv_def, ageDeriv_def]
  exact derivWithin_add (hdiff₁ x α hα) (hdiff₂ x α hα)

/-- Additivity of `kolmogorovL₂` under summability of site contributions. -/
theorem kolmogorovL₂_add (m : X → ℝ≥0 → ℝ) {F₁ F₂ : MarkedConfig V σ → ℝ}
    {γ : MarkedConfig V σ}
    (hsum₁ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ m x α * (F₁ (markedErase x α γ) - F₁ γ)).sum)
    (hsum₂ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ m x α * (F₂ (markedErase x α γ) - F₂ γ)).sum) :
    kolmogorovL₂ m (F₁ + F₂) γ = kolmogorovL₂ m F₁ γ + kolmogorovL₂ m F₂ γ := by
  rw [kolmogorovL₂_def, kolmogorovL₂_def, kolmogorovL₂_def,
    ← markedSum_add_of_summable γ hsum₁ hsum₂]
  congr 1; ext x α
  simp only [Pi.add_apply]
  ring

/-- Additivity of `kolmogorovL₃` under `χ`-integrability of the jump increments. -/
theorem kolmogorovL₃_add [MeasurableSpace X] (χ : Measure X) {F₁ F₂ : MarkedConfig V σ → ℝ}
    {γ : MarkedConfig V σ}
    (hint₁ : Integrable (fun x ↦ F₁ (markedInsert x 0 γ) - F₁ γ) χ)
    (hint₂ : Integrable (fun x ↦ F₂ (markedInsert x 0 γ) - F₂ γ) χ) :
    kolmogorovL₃ χ (F₁ + F₂) γ = kolmogorovL₃ χ F₁ γ + kolmogorovL₃ χ F₂ γ := by
  rw [kolmogorovL₃_def, kolmogorovL₃_def, kolmogorovL₃_def, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

/-- Additivity of `kolmogorovOp`. -/
theorem kolmogorovOp_add [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    {F₁ F₂ : MarkedConfig V σ → ℝ} {γ : MarkedConfig V σ}
    (hdiff₁ : ∀ x, ∀ α ∈ (γ.marks x).ages, DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F₁ (markedInsert x (Real.toNNReal u) (markedErase x α γ)))
      (Set.Ici 0) (α : ℝ))
    (hdiff₂ : ∀ x, ∀ α ∈ (γ.marks x).ages, DifferentiableWithinAt ℝ
      (fun u : ℝ ↦ F₂ (markedInsert x (Real.toNNReal u) (markedErase x α γ)))
      (Set.Ici 0) (α : ℝ))
    (hsum1₁ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ ageDeriv (fun β ↦ F₁ (markedInsert x β (markedErase x α γ))) α).sum)
    (hsum1₂ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ ageDeriv (fun β ↦ F₂ (markedInsert x β (markedErase x α γ))) α).sum)
    (hsum2₁ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ m x α * (F₁ (markedErase x α γ) - F₁ γ)).sum)
    (hsum2₂ : Summable fun x ↦ ((γ.marks x).ages.map
      fun α ↦ m x α * (F₂ (markedErase x α γ) - F₂ γ)).sum)
    (hint₁ : Integrable (fun x ↦ F₁ (markedInsert x 0 γ) - F₁ γ) χ)
    (hint₂ : Integrable (fun x ↦ F₂ (markedInsert x 0 γ) - F₂ γ) χ) :
    kolmogorovOp m χ (F₁ + F₂) γ = kolmogorovOp m χ F₁ γ + kolmogorovOp m χ F₂ γ := by
  rw [kolmogorovOp_def, kolmogorovOp_def, kolmogorovOp_def,
    kolmogorovL₁_add hdiff₁ hdiff₂ hsum1₁ hsum1₂, kolmogorovL₂_add m hsum2₁ hsum2₂,
    kolmogorovL₃_add χ hint₁ hint₂]
  ring

/-- Action of `kolmogorovL₁` on a general exponential observable $\exp(-\sum g)$. -/
theorem kolmogorovL₁_exp_neg_markedSum {g : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, ∀ α, g x α = 0)
    (hdiff : ∀ (x : X) (α : ℝ≥0), DifferentiableWithinAt ℝ (fun u : ℝ ↦ g x (Real.toNNReal u))
      (Set.Ici 0) (α : ℝ))
    (γ : MarkedConfig V σ) :
    kolmogorovL₁ (fun η ↦ Real.exp (-markedSum η g)) γ =
      (-markedSum γ fun x α ↦ ageDeriv (g x) α) * Real.exp (-markedSum γ g) := by
  rw [kolmogorovL₁_def]
  have hcongr : markedSum γ (fun x α ↦ ageDeriv (fun β ↦
        Real.exp (-markedSum (markedInsert x β (markedErase x α γ)) g)) α) =
      markedSum γ fun x α ↦ (-ageDeriv (g x) α) * Real.exp (-markedSum γ g) := by
    refine markedSum_congr_mem γ fun x α hα ↦ ?_
    have herase := markedSum_markedErase_of_support_subset_compact hα hK hsupp
    have hfun : (fun u : ℝ ↦
        Real.exp (-markedSum (markedInsert x (Real.toNNReal u) (markedErase x α γ)) g)) =
        fun u : ℝ ↦ Real.exp (-markedSum (markedErase x α γ) g) *
          Real.exp (-g x (Real.toNNReal u)) := by
      ext u
      rw [markedSum_markedInsert_of_support_subset_compact x (Real.toNNReal u)
        (markedErase x α γ) hK hsupp, neg_add, Real.exp_add]
    have hd : HasDerivWithinAt
        (fun u : ℝ ↦ Real.exp (-markedSum (markedErase x α γ) g) *
          Real.exp (-g x (Real.toNNReal u)))
        (Real.exp (-markedSum (markedErase x α γ) g) *
          (-ageDeriv (g x) α * Real.exp (-g x α)))
        (Set.Ici 0) (α : ℝ) := by
      have hg : HasDerivWithinAt (fun u : ℝ ↦ g x (Real.toNNReal u))
          (ageDeriv (g x) α) (Set.Ici 0) (α : ℝ) := by
        rw [ageDeriv_def]; exact (hdiff x α).hasDerivWithinAt
      have hexp := hg.neg.exp.const_mul (Real.exp (-markedSum (markedErase x α γ) g))
      simpa only [Pi.neg_apply, Real.toNNReal_coe, mul_comm (-ageDeriv (g x) α)] using hexp
    rw [ageDeriv_def, hfun, hd.derivWithin (uniqueDiffOn_Ici 0 (α : ℝ) α.coe_nonneg)]
    have hexp_eq : Real.exp (-markedSum (markedErase x α γ) g) * Real.exp (-g x α) =
        Real.exp (-markedSum γ g) := by
      rw [← Real.exp_add, herase]
      congr 1; ring
    calc Real.exp (-markedSum (markedErase x α γ) g) *
          (-ageDeriv (g x) α * Real.exp (-g x α))
        = (-ageDeriv (g x) α) *
            (Real.exp (-markedSum (markedErase x α γ) g) * Real.exp (-g x α)) := by ring
      _ = (-ageDeriv (g x) α) * Real.exp (-markedSum γ g) := by rw [hexp_eq]
  rw [hcongr]
  have hrhs : markedSum γ (fun x α ↦ -ageDeriv (g x) α * Real.exp (-markedSum γ g)) =
      Real.exp (-markedSum γ g) * markedSum γ (fun x α ↦ -ageDeriv (g x) α) := by
    rw [← markedSum_const_mul]
    congr 1; ext x α; ring
  rw [hrhs, markedSum_neg, mul_comm]

/-- Action of `kolmogorovL₂` on a general exponential observable $\exp(-\sum g)$. -/
theorem kolmogorovL₂_exp_neg_markedSum (m : X → ℝ≥0 → ℝ) {g : X → ℝ≥0 → ℝ} {K : Set X}
    (hK : IsCompact K) (hsupp : ∀ x ∉ K, ∀ α, g x α = 0) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (fun η ↦ Real.exp (-markedSum η g)) γ =
      (markedSum γ fun x α ↦ m x α * (Real.exp (g x α) - 1)) * Real.exp (-markedSum γ g) := by
  rw [kolmogorovL₂_def]
  have hcongr : markedSum γ (fun x α ↦ m x α *
        (Real.exp (-markedSum (markedErase x α γ) g) - Real.exp (-markedSum γ g))) =
      markedSum γ fun x α ↦
        Real.exp (-markedSum γ g) * (m x α * (Real.exp (g x α) - 1)) := by
    refine markedSum_congr_mem γ fun x α hα ↦ ?_
    rw [markedSum_markedErase_of_support_subset_compact hα hK hsupp,
      show -(markedSum γ g - g x α) = g x α + -markedSum γ g by ring, Real.exp_add]
    ring
  rw [hcongr, markedSum_const_mul, mul_comm]

/-- Action of `kolmogorovL₃` on a general exponential observable $\exp(-\sum g)$. -/
theorem kolmogorovL₃_exp_neg_markedSum [MeasurableSpace X] (χ : Measure X) {g : X → ℝ≥0 → ℝ}
    {K : Set X} (hK : IsCompact K) (hsupp : ∀ x ∉ K, ∀ α, g x α = 0) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (fun η ↦ Real.exp (-markedSum η g)) γ =
      (∫ x, (Real.exp (-g x 0) - 1) ∂χ) * Real.exp (-markedSum γ g) := by
  rw [kolmogorovL₃_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [markedSum_markedInsert_of_support_subset_compact x 0 γ hK hsupp, neg_add, Real.exp_add]
  ring

/-- Action of `kolmogorovOp` on a general exponential observable $\exp(-\sum g)$. -/
theorem kolmogorovOp_exp_neg_markedSum [MeasurableSpace X] (m : X → ℝ≥0 → ℝ) (χ : Measure X)
    {g : X → ℝ≥0 → ℝ} {K : Set X} (hK : IsCompact K) (hsupp : ∀ x ∉ K, ∀ α, g x α = 0)
    (hdiff : ∀ (x : X) (α : ℝ≥0), DifferentiableWithinAt ℝ (fun u : ℝ ↦ g x (Real.toNNReal u))
      (Set.Ici 0) (α : ℝ))
    (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (fun η ↦ Real.exp (-markedSum η g)) γ =
      ((-markedSum γ fun x α ↦ ageDeriv (g x) α) +
        (markedSum γ fun x α ↦ m x α * (Real.exp (g x α) - 1)) +
        ∫ x, (Real.exp (-g x 0) - 1) ∂χ) * Real.exp (-markedSum γ g) := by
  rw [kolmogorovOp_def, kolmogorovL₁_exp_neg_markedSum hK hsupp hdiff γ,
    kolmogorovL₂_exp_neg_markedSum m hK hsupp γ, kolmogorovL₃_exp_neg_markedSum χ hK hsupp γ]
  ring

end KolmogorovOperator

/-! ### Explicit action on `configObs` (`\label{JJ1}`–`\label{JJ7}`) and pointwise bounds -/

section ConfigObsAction

variable {X : Type*} [TopologicalSpace X]

private lemma real_mul_exp_neg_le_inv_exp_one (u : ℝ) : u * Real.exp (-u) ≤ 1 / Real.exp 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  calc u * Real.exp (-u)
      ≤ Real.exp (u - 1) * Real.exp (-u) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    _ = Real.exp (-1) := by rw [← Real.exp_add, show u - 1 + -u = -1 by ring]
    _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]

/-- Explicit action of `kolmogorovL₁` on `configObs V σ θ`. -/
theorem kolmogorovL₁_configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    kolmogorovL₁ (configObs V σ θ) γ =
      (-markedSum γ fun x α ↦ ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α) *
        configObs V σ θ γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hfun : configObs V σ θ =
      fun η ↦ Real.exp (-markedSum η (testPotentialG V.toSpatialTestSeq σ θ)) :=
    funext (configObs_def V σ θ)
  rw [hfun]
  exact kolmogorovL₁_exp_neg_markedSum hK hsupp
    (fun x α ↦ (hasDerivWithinAt_testPotentialG V.toSpatialTestSeq σ θ x α).differentiableWithinAt)
    γ

/-- Explicit action of `kolmogorovL₂` on `configObs V σ θ`. -/
theorem kolmogorovL₂_configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (configObs V σ θ) γ =
      (markedSum γ fun x α ↦ m x α * (Real.exp (testPotentialG V.toSpatialTestSeq σ θ x α) - 1)) *
        configObs V σ θ γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hfun : configObs V σ θ =
      fun η ↦ Real.exp (-markedSum η (testPotentialG V.toSpatialTestSeq σ θ)) :=
    funext (configObs_def V σ θ)
  rw [hfun]
  exact kolmogorovL₂_exp_neg_markedSum m hK hsupp γ

/-- Explicit action of `kolmogorovL₃` on `configObs V σ θ`. -/
theorem kolmogorovL₃_configObs [MeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (χ : Measure X) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    kolmogorovL₃ χ (configObs V σ θ) γ =
      (∫ x, testPotentialTheta V.toSpatialTestSeq σ θ x 0 ∂χ) * configObs V σ θ γ := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hfun : configObs V σ θ =
      fun η ↦ Real.exp (-markedSum η (testPotentialG V.toSpatialTestSeq σ θ)) :=
    funext (configObs_def V σ θ)
  rw [hfun, kolmogorovL₃_exp_neg_markedSum χ hK hsupp γ]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (testPotentialTheta_def V.toSpatialTestSeq σ θ x 0).symm)

/-- Explicit action of `kolmogorovOp` on `configObs V σ θ`. -/
theorem kolmogorovOp_configObs [MeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    kolmogorovOp m χ (configObs V σ θ) γ =
      ((-markedSum γ fun x α ↦ ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α) +
        (markedSum γ fun x α ↦
          m x α * (Real.exp (testPotentialG V.toSpatialTestSeq σ θ x α) - 1)) +
        ∫ x, testPotentialTheta V.toSpatialTestSeq σ θ x 0 ∂χ) * configObs V σ θ γ := by
  rw [kolmogorovOp_def, kolmogorovL₁_configObs, kolmogorovL₂_configObs, kolmogorovL₃_configObs]
  ring

/-- Uniform pointwise estimate $|(L_1 F^\theta)(\hat{\gamma})| \le \bar{\sigma} c / e$. -/
theorem abs_kolmogorovL₁_configObs_le (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    |kolmogorovL₁ (configObs V σ θ) γ| ≤ σ.upper * markTestUDerivConst / Real.exp 1 := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hsupp' : ∀ x ∉ K, ∀ α,
      ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α = 0 := fun x hx α ↦ by
    have hzero : (fun u : ℝ ↦ testPotentialG V.toSpatialTestSeq σ θ x (Real.toNNReal u)) =
        fun _ ↦ 0 := funext fun u ↦ hsupp x hx (Real.toNNReal u)
    rw [ageDeriv_def, hzero]
    simp
  rw [kolmogorovL₁_configObs, abs_mul, abs_neg, abs_of_pos (configObs_pos V σ θ γ)]
  have hsum_le : |markedSum γ fun x α ↦ ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α| ≤
      σ.upper * markTestUDerivConst *
        markedSum γ (testPotentialG V.toSpatialTestSeq σ θ) := by
    refine (abs_markedSum_le_of_support_subset_compact γ hK hsupp').trans ?_
    rw [← markedSum_const_mul]
    exact markedSum_le_of_support_subset_compact γ hK
      (fun x hx α ↦ by rw [hsupp' x hx α, abs_zero])
      (fun x hx α ↦ by rw [hsupp x hx α, mul_zero])
      (abs_ageDeriv_testPotentialG_le V.toSpatialTestSeq σ θ)
  have hsc_nn : 0 ≤ σ.upper * markTestUDerivConst :=
    mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le
  calc |markedSum γ fun x α ↦ ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α| *
        configObs V σ θ γ
      ≤ (σ.upper * markTestUDerivConst *
          markedSum γ (testPotentialG V.toSpatialTestSeq σ θ)) *
          Real.exp (-markedSum γ (testPotentialG V.toSpatialTestSeq σ θ)) := by
        rw [configObs_def]
        exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    _ = (σ.upper * markTestUDerivConst) *
          (markedSum γ (testPotentialG V.toSpatialTestSeq σ θ) *
            Real.exp (-markedSum γ (testPotentialG V.toSpatialTestSeq σ θ))) := by ring
    _ ≤ (σ.upper * markTestUDerivConst) * (1 / Real.exp 1) :=
        mul_le_mul_of_nonneg_left (real_mul_exp_neg_le_inv_exp_one _) hsc_nn
    _ = σ.upper * markTestUDerivConst / Real.exp 1 := by ring

/-- Nonnegativity of `kolmogorovL₂ m (configObs V σ θ)` under a departure rate `m`. -/
theorem kolmogorovL₂_configObs_nonneg (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) : 0 ≤ kolmogorovL₂ m (configObs V σ θ) γ := by
  rw [kolmogorovL₂_configObs]
  refine mul_nonneg (markedSum_nonneg γ fun x α ↦ mul_nonneg (hm.nonneg x α) ?_)
    (configObs_pos V σ θ γ).le
  exact sub_nonneg.mpr (Real.one_le_exp (testPotentialG_nonneg V.toSpatialTestSeq σ θ x α))

/-- Uniform upper bound $(L_2 F^\theta)(\hat{\gamma}) \le m_* e^{J_\theta - 1}$. -/
theorem kolmogorovL₂_configObs_le (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    kolmogorovL₂ m (configObs V σ θ) γ ≤
      departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  let g := testPotentialG V.toSpatialTestSeq σ θ
  let mStar := departureUpperBound hm
  let J : ℝ := (potentialTermCount θ : ℝ)
  let β := markedSum γ fun x α ↦ m x α * (Real.exp (g x α) - 1)
  have hmStar_pos : 0 < mStar := departureUpperBound_pos hm
  have hpt : ∀ x α, m x α * (Real.exp (g x α) - 1) ≤ (mStar * Real.exp J) * g x α := fun x α ↦ by
    have hg_nn : 0 ≤ g x α := testPotentialG_nonneg V.toSpatialTestSeq σ θ x α
    have hg_le : g x α ≤ J := testPotentialG_le_potentialTermCount V.toSpatialTestSeq σ θ x α
    have hexp_sub : Real.exp (g x α) - 1 ≤ Real.exp J * g x α := by
      have hid : Real.exp (g x α) - 1 = Real.exp (g x α) * (1 - Real.exp (-g x α)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1 : 1 - Real.exp (-g x α) ≤ g x α := by linarith [Real.add_one_le_exp (-g x α)]
      have h1_nn : 0 ≤ 1 - Real.exp (-g x α) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg_nn))
      rw [hid]
      exact mul_le_mul (Real.exp_le_exp.mpr hg_le) h1 h1_nn (Real.exp_pos _).le
    have hexp_nn : 0 ≤ Real.exp (g x α) - 1 := sub_nonneg.mpr (Real.one_le_exp hg_nn)
    exact (mul_le_mul (le_departureUpperBound hm x α) hexp_sub hexp_nn hmStar_pos.le).trans_eq
      (by ring)
  have hβ_le : β ≤ (mStar * Real.exp J) * markedSum γ g := by
    rw [← markedSum_const_mul]
    exact markedSum_le_of_support_subset_compact γ hK
      (fun x hx α ↦ by simp [g, hsupp x hx α]) (fun x hx α ↦ by simp [g, hsupp x hx α]) hpt
  let τ : ℝ := (mStar * Real.exp J)⁻¹
  have hτ_pos : 0 < τ := inv_pos.mpr (mul_pos hmStar_pos (Real.exp_pos J))
  have hτβ : τ * β ≤ markedSum γ g := by
    calc τ * β ≤ τ * ((mStar * Real.exp J) * markedSum γ g) :=
          mul_le_mul_of_nonneg_left hβ_le hτ_pos.le
      _ = markedSum γ g := by dsimp [τ]; field_simp [(mul_pos hmStar_pos (Real.exp_pos J)).ne']
  rw [kolmogorovL₂_configObs, configObs_def]
  calc β * Real.exp (-markedSum γ g)
      ≤ β * Real.exp (-(τ * β)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hτβ)) ?_
        exact markedSum_nonneg γ fun x α ↦ mul_nonneg (hm.nonneg x α)
          (sub_nonneg.mpr (Real.one_le_exp (testPotentialG_nonneg V.toSpatialTestSeq σ θ x α)))
    _ = (mStar * Real.exp J) * ((τ * β) * Real.exp (-(τ * β))) := by
        dsimp [τ]; field_simp [(mul_pos hmStar_pos (Real.exp_pos J)).ne']
    _ ≤ (mStar * Real.exp J) * (1 / Real.exp 1) :=
        mul_le_mul_of_nonneg_left (real_mul_exp_neg_le_inv_exp_one _)
          (mul_pos hmStar_pos (Real.exp_pos J)).le
    _ = mStar * Real.exp (J - 1) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, one_div]; ring

/-- Uniform bound on `kolmogorovL₃ χ (configObs V σ θ)`. -/
theorem abs_kolmogorovL₃_configObs_le [MeasurableSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) (χ : Measure X) (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    |kolmogorovL₃ χ (configObs V σ θ) γ| ≤
      ∫ x, |testPotentialTheta V.toSpatialTestSeq σ θ x 0| ∂χ := by
  rw [kolmogorovL₃_configObs, abs_mul, abs_of_pos (configObs_pos V σ θ γ)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (configObs_le_one V σ θ γ)).trans ?_
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (fun x ↦ testPotentialTheta V.toSpatialTestSeq σ θ x 0)

/-- Upper bound on `kolmogorovL₃ χ (configObs V σ θ)` in terms of `testPotentialG`. -/
theorem abs_kolmogorovL₃_configObs_le_testPotentialG [MeasurableSpace X] [OpensMeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) (χ : Measure X) [IsLocallyFiniteMeasure χ]
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    |kolmogorovL₃ χ (configObs V σ θ) γ| ≤ ∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ :=
  (abs_kolmogorovL₃_configObs_le V σ χ θ γ).trans
    (integral_abs_testPotentialTheta_le χ V.toSpatialTestSeq σ θ 0)

/-- Combined uniform estimate on `kolmogorovOp m χ (configObs V σ θ)`. -/
theorem abs_kolmogorovOp_configObs_le [MeasurableSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    |kolmogorovOp m χ (configObs V σ θ) γ| ≤
      (∫ x, |testPotentialTheta V.toSpatialTestSeq σ θ x 0| ∂χ) +
        departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
        σ.upper * markTestUDerivConst / Real.exp 1 := by
  rw [kolmogorovOp_def]
  have h1 := abs_kolmogorovL₁_configObs_le V σ θ γ
  have h2 : |kolmogorovL₂ m (configObs V σ θ) γ| ≤
      departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) := by
    rw [abs_of_nonneg (kolmogorovL₂_configObs_nonneg V σ hm θ γ)]
    exact kolmogorovL₂_configObs_le V σ hm θ γ
  have h3 := abs_kolmogorovL₃_configObs_le V σ χ θ γ
  linarith [abs_add_le (kolmogorovL₁ (configObs V σ θ) γ +
      kolmogorovL₂ m (configObs V σ θ) γ) (kolmogorovL₃ χ (configObs V σ θ) γ),
    abs_add_le (kolmogorovL₁ (configObs V σ θ) γ) (kolmogorovL₂ m (configObs V σ θ) γ)]

/-- Combined uniform estimate on `kolmogorovOp` in terms of `testPotentialG`. -/
theorem abs_kolmogorovOp_configObs_le_testPotentialG [MeasurableSpace X] [OpensMeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsLocallyFiniteMeasure χ] (θ : TestPotentialIdx) (γ : MarkedConfig V σ) :
    |kolmogorovOp m χ (configObs V σ θ) γ| ≤
      (∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
        departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
        σ.upper * markTestUDerivConst / Real.exp 1 := by
  have h := abs_kolmogorovOp_configObs_le V σ hm χ θ γ
  have h3 := integral_abs_testPotentialTheta_le χ V.toSpatialTestSeq σ θ 0
  linarith

end ConfigObsAction

/-! ### Proposition 2.11: Borel regularity, conditional continuity, and
counterexample on `ℝ` -/

section Proposition2_11

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]

/-- Continuity of `kolmogorovL₁ (configObs V σ θ)` on `MarkedConfig V σ`. -/
theorem continuous_kolmogorovL₁_configObs (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (θ : TestPotentialIdx) : Continuous (kolmogorovL₁ (configObs V σ θ)) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  have hsupp' : ∀ x ∉ K, ∀ α,
      ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α = 0 := fun x hx α ↦ by
    have hzero : (fun u : ℝ ↦ testPotentialG V.toSpatialTestSeq σ θ x (Real.toNNReal u)) =
        fun _ ↦ 0 := funext fun u ↦ hsupp x hx (Real.toNNReal u)
    rw [ageDeriv_def, hzero]; simp
  have hsum_cont : Continuous fun γ : MarkedConfig V σ ↦
      markedSum γ fun x α ↦ ageDeriv (testPotentialG V.toSpatialTestSeq σ θ x) α :=
    continuous_markedSum_compactAge V σ
      (continuous_ageDeriv_testPotentialG_compactAge V.toSpatialTestSeq σ θ) hK hsupp'
  refine (hsum_cont.neg.mul (continuous_configObs V σ θ)).congr fun γ ↦ ?_
  exact (kolmogorovL₁_configObs V σ θ γ).symm

/-- Continuity of `kolmogorovL₃ χ (configObs V σ θ)` on `MarkedConfig V σ`. -/
theorem continuous_kolmogorovL₃_configObs [MeasurableSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) (χ : Measure X) (θ : TestPotentialIdx) :
    Continuous (kolmogorovL₃ χ (configObs V σ θ)) := by
  have heq : kolmogorovL₃ χ (configObs V σ θ) =
      fun γ ↦ (∫ x, testPotentialTheta V.toSpatialTestSeq σ θ x 0 ∂χ) * configObs V σ θ γ :=
    funext (kolmogorovL₃_configObs V σ χ θ)
  rw [heq]
  exact continuous_const.mul (continuous_configObs V σ θ)

/-- Borel measurability of `kolmogorovL₂ m (configObs V σ θ)` on `MarkedConfig V σ`. -/
theorem measurable_kolmogorovL₂_configObs [MeasurableSpace X] [BorelSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (θ : TestPotentialIdx) : Measurable (kolmogorovL₂ m (configObs V σ θ)) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  let ψ : X → ℝ≥0 → ℝ := fun x α ↦
    m x α * (Real.exp (testPotentialG V.toSpatialTestSeq σ θ x α) - 1)
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have hg : Continuous fun p : X × ℝ≥0 ↦ testPotentialG V.toSpatialTestSeq σ θ p.1 p.2 :=
      (continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ).comp
        (continuous_fst.prodMk (continuous_ofNNReal_compactAge.comp continuous_snd))
    exact hm.continuous.mul ((Real.continuous_exp.comp hg).sub continuous_const)
  have hψ_supp : ∀ x ∉ K, ∀ α, ψ x α = 0 := fun x hx α ↦ by
    dsimp only [ψ]; rw [hsupp x hx α, Real.exp_zero, sub_self, mul_zero]
  have hsum_meas : Measurable fun γ : MarkedConfig V σ ↦ markedSum γ ψ :=
    measurable_markedSum V σ hψ_cont.measurable hK hψ_supp
  have heq : kolmogorovL₂ m (configObs V σ θ) = fun γ ↦ markedSum γ ψ * configObs V σ θ γ :=
    funext (kolmogorovL₂_configObs V σ m θ)
  rw [heq]
  exact hsum_meas.mul (continuous_configObs V σ θ).measurable

/-- Repaired Proposition 2.11: `kolmogorovOp m χ (configObs V σ θ)` is Borel
measurable on `MarkedConfig V σ` under `IsDepartureRate m`. -/
theorem measurable_kolmogorovOp_configObs [MeasurableSpace X] [BorelSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) (θ : TestPotentialIdx) :
    Measurable (kolmogorovOp m χ (configObs V σ θ)) := by
  have heq : kolmogorovOp m χ (configObs V σ θ) = fun γ ↦
      kolmogorovL₁ (configObs V σ θ) γ + kolmogorovL₂ m (configObs V σ θ) γ +
        kolmogorovL₃ χ (configObs V σ θ) γ :=
    funext (kolmogorovOp_def m χ (configObs V σ θ))
  rw [heq]
  exact ((continuous_kolmogorovL₁_configObs V σ θ).measurable.add
    (measurable_kolmogorovL₂_configObs V σ hm θ)).add
    (continuous_kolmogorovL₃_configObs V σ χ θ).measurable

/-- Repaired Proposition 2.11: under `IsDepartureRate m` and a Radon measure
`χ`, `kolmogorovOp m χ (configObs V σ θ)` belongs to `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def kolmogorovOpConfigObsBorel [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  BoundedBorelMap.ofFunction (kolmogorovOp m χ (configObs V σ θ))
    (measurable_kolmogorovOp_configObs V σ hm χ θ)
    ⟨(∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
        departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
        σ.upper * markTestUDerivConst / Real.exp 1,
      add_nonneg (add_nonneg (integral_nonneg fun _ ↦
        testPotentialG_nonneg V.toSpatialTestSeq σ θ _ _)
        (mul_nonneg (departureUpperBound_pos hm).le (Real.exp_pos _).le))
        (div_nonneg (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le) (Real.exp_pos _).le),
      fun γ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_kolmogorovOp_configObs_le_testPotentialG V σ hm χ θ γ⟩

/-- Definitional unfolding of `kolmogorovOpConfigObsBorel`. -/
theorem kolmogorovOpConfigObsBorel_def [MeasurableSpace X] [BorelSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) :
    kolmogorovOpConfigObsBorel V σ hm χ θ = BoundedBorelMap.ofFunction
      (kolmogorovOp m χ (configObs V σ θ))
      (measurable_kolmogorovOp_configObs V σ hm χ θ)
      ⟨(∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
          departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
          σ.upper * markTestUDerivConst / Real.exp 1,
        add_nonneg (add_nonneg (integral_nonneg fun _ ↦
          testPotentialG_nonneg V.toSpatialTestSeq σ θ _ _)
          (mul_nonneg (departureUpperBound_pos hm).le (Real.exp_pos _).le))
          (div_nonneg (mul_nonneg (upper_pos σ).le markTestUDerivConst_pos.le) (Real.exp_pos _).le),
        fun γ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_kolmogorovOp_configObs_le_testPotentialG V σ hm χ θ γ⟩ := by rfl

/-- Evaluation of `kolmogorovOpConfigObsBorel`. -/
@[simp, grind =] theorem kolmogorovOpConfigObsBorel_apply [MeasurableSpace X] [BorelSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) :
    kolmogorovOpConfigObsBorel V σ hm χ θ γ = kolmogorovOp m χ (configObs V σ θ) γ := by
  rw [kolmogorovOpConfigObsBorel_def, BoundedBorelMap.ofFunction_apply]

/-- Characterization of continuity on `X × CompactAge`: $m$ extends continuously to
$X \times (\mathbb{R}_+, r)$ iff $m$ is continuous on $X \times \mathbb{R}_+$ and
$\lim_{\alpha \to \infty} m(x, \alpha) = m(x, 0)$ uniformly on compact subsets of $X$. -/
theorem continuous_prod_compactAge_iff {Y : Type*} [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace Y] (m : Y → ℝ≥0 → ℝ) :
    Continuous (fun p : Y × CompactAge ↦ m p.1 p.2.toNNReal) ↔
      Continuous (Function.uncurry m) ∧
        ∀ K : Set Y, IsCompact K → ∀ ε > 0, ∃ M : ℝ≥0, ∀ x ∈ K, ∀ α ≥ M,
          |m x α - m x 0| < ε := by
  have htend_ca : Filter.Tendsto CompactAge.ofNNReal Filter.atTop (𝓝 (CompactAge.ofNNReal 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp tendsto_ageOmega_atTop) ε hε] with α hα
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ageOmega_nonneg α)] at hα
    simpa [compactAge_dist_def] using hα
  constructor
  · intro hc
    refine ⟨hc.comp (continuous_fst.prodMk (continuous_ofNNReal_compactAge.comp continuous_snd)),
      fun K hK ε hε ↦ ?_⟩
    let a0 : CompactAge := CompactAge.ofNNReal 0
    have hex : ∀ x ∈ K, ∃ (U : Set Y) (V : Set CompactAge),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ a0 ∈ V ∧
          ∀ y ∈ U, ∀ b ∈ V, |m y b.toNNReal - m x 0| < ε / 2 := fun x _ ↦ by
      have hopen : IsOpen ((fun p : Y × CompactAge ↦ m p.1 p.2.toNNReal) ⁻¹'
          Metric.ball (m x 0) (ε / 2)) :=
        Metric.isOpen_ball.preimage hc
      obtain ⟨U, V, hU, hV, hxU, haV, hsub⟩ := isOpen_prod_iff.mp hopen x a0 (by
        change m x a0.toNNReal ∈ Metric.ball (m x 0) (ε / 2)
        simp [a0, half_pos hε])
      exact ⟨U, V, hU, hV, hxU, haV, fun y hy b hb ↦ by
        simpa [Real.dist_eq] using hsub (Set.mk_mem_prod hy hb)⟩
    choose U V hUo hVo hxU haV hUV using fun x : K ↦ hex x.1 x.2
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ U x) (fun x ↦ hUo x)
      fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
    have hV_nhd : (⋂ x ∈ t, V x) ∈ 𝓝 a0 :=
      (Filter.biInter_mem t.finite_toSet).mpr fun x _ ↦ (hVo x).mem_nhds (haV x)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend_ca.eventually hV_nhd)
    refine ⟨M, fun y hy α hα ↦ ?_⟩
    obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht hy)
    have h1 := hUV x y hyU (CompactAge.ofNNReal α) (Set.mem_iInter₂.mp (hM α hα) x hxt)
    have h2 := hUV x y hyU a0 (haV x)
    rw [CompactAge.toNNReal_ofNNReal] at h1
    simpa [a0] using (abs_sub_le (m y α) (m x.1 0) (m y 0)).trans_lt (by
      rw [abs_sub_comm (m x.1 0) (m y 0)]; linarith)
  · rintro ⟨hc, hunif⟩
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, a₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rcases eq_or_ne a₀.toNNReal 0 with h0 | hpos
    · have ha₀ : a₀ = CompactAge.ofNNReal 0 := CompactAge.ext h0
      rw [ha₀, CompactAge.toNNReal_ofNNReal]
      obtain ⟨K, hK, hKx₀⟩ := exists_compact_mem_nhds x₀
      obtain ⟨M, hM⟩ := hunif K hK (ε / 2) (half_pos hε)
      have hc0 : ContinuousAt (fun y : Y ↦ m y 0) x₀ :=
        (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
      let U₁ : Set Y := {y : Y | dist (m y 0) (m x₀ 0) < ε / 2}
      have hU₁_nhd : U₁ ∈ 𝓝 x₀ := (Metric.tendsto_nhds.mp hc0) (ε / 2) (half_pos hε)
      have hc00 : ContinuousAt (Function.uncurry m) (x₀, (0 : ℝ≥0)) := hc.continuousAt
      have h_prod_nhd :
          {q : Y × ℝ≥0 | dist (m q.1 q.2) (m x₀ 0) < ε} ∈ 𝓝 x₀ ×ˢ 𝓝 (0 : ℝ≥0) := by
        rw [← nhds_prod_eq]
        exact (Metric.tendsto_nhds.mp hc00) ε hε
      obtain ⟨U₂, hU₂_nhd, W₂, hW₂_nhd, hU₂W₂⟩ := Filter.mem_prod_iff.mp h_prod_nhd
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hW₂_nhd
      let U : Set Y := K ∩ U₁ ∩ U₂
      have hU_nhd : U ∈ 𝓝 x₀ := Filter.inter_mem (Filter.inter_mem hKx₀ hU₁_nhd) hU₂_nhd
      let r₀ : ℝ := min δ (min 1 ((M : ℝ) + 1)⁻¹)
      have hr₀_pos : 0 < r₀ := lt_min hδ_pos (lt_min zero_lt_one (inv_pos.mpr (by positivity)))
      have hV_nhd : Metric.ball (CompactAge.ofNNReal 0) r₀ ∈ 𝓝 (CompactAge.ofNNReal 0) :=
        Metric.ball_mem_nhds _ hr₀_pos
      filter_upwards [prod_mem_nhds hU_nhd hV_nhd] with p hp
      rcases hp with ⟨⟨⟨hpK, hpU₁⟩, hpU₂⟩, hpV⟩
      have h_om : ageOmega p.2.toNNReal < r₀ := by
        simpa [Metric.mem_ball, compactAge_dist_def] using hpV
      rw [Real.dist_eq]
      rcases le_or_gt (p.2.toNNReal : ℝ) 1 with hb1 | hb1
      · have h_coe_lt : (p.2.toNNReal : ℝ) < δ := by
          by_cases hp0 : p.2.toNNReal = 0
          · simp [hp0, hδ_pos]
          · have h_le_inv : (p.2.toNNReal : ℝ) ≤ (p.2.toNNReal : ℝ)⁻¹ := by
              have hpos' : 0 < (p.2.toNNReal : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hp0)
              rw [← one_div, le_div_iff₀ hpos']; nlinarith
            have h_eq : ageOmega p.2.toNNReal = (p.2.toNNReal : ℝ) := by
              rw [ageOmega_of_pos (pos_iff_ne_zero.mpr hp0), min_eq_left h_le_inv]
            exact h_eq ▸ lt_of_lt_of_le h_om (min_le_left _ _)
        have hpW₂ : p.2.toNNReal ∈ W₂ := hδ (by
          simpa [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg p.2.toNNReal.coe_nonneg]
            using h_coe_lt)
        have hres := hU₂W₂ (Set.mk_mem_prod hpU₂ hpW₂)
        simpa [Real.dist_eq] using hres
      · have hp_ne0 : p.2.toNNReal ≠ 0 := by
          intro h; rw [h, NNReal.coe_zero] at hb1; linarith
        have h_inv_le : (p.2.toNNReal : ℝ)⁻¹ ≤ (p.2.toNNReal : ℝ) :=
          (inv_le_one_of_one_le₀ hb1.le).trans hb1.le
        have h_eq : ageOmega p.2.toNNReal = (p.2.toNNReal : ℝ)⁻¹ := by
          rw [ageOmega_of_pos (pos_iff_ne_zero.mpr hp_ne0), min_eq_right h_inv_le]
        have h_lt_inv : (p.2.toNNReal : ℝ)⁻¹ < ((M : ℝ) + 1)⁻¹ :=
          h_eq ▸ lt_of_lt_of_le h_om ((min_le_right _ _).trans (min_le_right _ _))
        have hM_le : M ≤ p.2.toNNReal := by
          have h1 : (M : ℝ) + 1 < (p.2.toNNReal : ℝ) :=
            (inv_lt_inv₀ (lt_trans zero_lt_one hb1) (by positivity)).mp h_lt_inv
          exact NNReal.coe_le_coe.mp (by linarith)
        have h1 := hM p.1 hpK p.2.toNNReal hM_le
        have h2 : |m p.1 0 - m x₀ 0| < ε / 2 := by
          simpa [U₁, Real.dist_eq] using hpU₁
        exact (abs_sub_le (m p.1 p.2.toNNReal) (m p.1 0) (m x₀ 0)).trans_lt (by linarith)
    · have ha₀_pos : 0 < a₀.toNNReal := pos_iff_ne_zero.mpr hpos
      have hω_pos : 0 < ageOmega a₀.toNNReal :=
        lt_of_le_of_ne (ageOmega_nonneg _) (Ne.symm (mt ageOmega_eq_zero_iff.mp hpos))
      have hca : ContinuousAt (Function.uncurry m) (x₀, a₀.toNNReal) := hc.continuousAt
      have h_prod_nhd :
          {q : Y × ℝ≥0 | dist (m q.1 q.2) (m x₀ a₀.toNNReal) < ε} ∈ 𝓝 x₀ ×ˢ 𝓝 a₀.toNNReal := by
        rw [← nhds_prod_eq]
        exact (Metric.tendsto_nhds.mp hca) ε hε
      obtain ⟨U, hU_nhd, W, hW_nhd, hUW⟩ := Filter.mem_prod_iff.mp h_prod_nhd
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hW_nhd
      let r₀ : ℝ := min δ (ageOmega a₀.toNNReal)
      have hr₀_pos : 0 < r₀ := lt_min hδ_pos hω_pos
      have hV_nhd : Metric.ball a₀ r₀ ∈ 𝓝 a₀ := Metric.ball_mem_nhds _ hr₀_pos
      filter_upwards [prod_mem_nhds hU_nhd hV_nhd] with p hp
      rcases hp with ⟨hpU, hpV⟩
      have h_dist : min |(p.2.toNNReal : ℝ) - (a₀.toNNReal : ℝ)|
          (ageOmega p.2.toNNReal + ageOmega a₀.toNNReal) < r₀ := by
        simpa [Metric.mem_ball, compactAge_dist_def, ageMetricDist_def] using hpV
      have h_min_eq : min |(p.2.toNNReal : ℝ) - (a₀.toNNReal : ℝ)|
          (ageOmega p.2.toNNReal + ageOmega a₀.toNNReal) =
          |(p.2.toNNReal : ℝ) - (a₀.toNNReal : ℝ)| := by
        rcases min_cases |(p.2.toNNReal : ℝ) - (a₀.toNNReal : ℝ)|
            (ageOmega p.2.toNNReal + ageOmega a₀.toNNReal) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exfalso
          rw [h] at h_dist
          have hlt := lt_of_lt_of_le h_dist (min_le_right _ _)
          linarith [ageOmega_nonneg p.2.toNNReal]
      have hpW : p.2.toNNReal ∈ W := hδ (by
        rw [Metric.mem_ball, NNReal.dist_eq, ← h_min_eq]
        exact lt_of_lt_of_le h_dist (min_le_left _ _))
      exact hUW (Set.mk_mem_prod hpU hpW)

/-- Conditional continuity of `kolmogorovL₂ m (configObs V σ θ)` when `m` extends continuously to
`X × CompactAge`. -/
theorem continuous_kolmogorovL₂_configObs_of_compactAge (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm_ca : Continuous fun p : X × CompactAge ↦ m p.1 p.2.toNNReal) (θ : TestPotentialIdx) :
    Continuous (kolmogorovL₂ m (configObs V σ θ)) := by
  obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
  let ψ : X → ℝ≥0 → ℝ := fun x α ↦
    m x α * (Real.exp (testPotentialG V.toSpatialTestSeq σ θ x α) - 1)
  have hψ_cont : Continuous fun p : X × CompactAge ↦ ψ p.1 p.2.toNNReal :=
    hm_ca.mul ((Real.continuous_exp.comp
      (continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ)).sub continuous_const)
  have hψ_supp : ∀ x ∉ K, ∀ α, ψ x α = 0 := fun x hx α ↦ by
    dsimp only [ψ]; rw [hsupp x hx α, Real.exp_zero, sub_self, mul_zero]
  refine ((continuous_markedSum_compactAge V σ hψ_cont hK hψ_supp).mul
    (continuous_configObs V σ θ)).congr fun γ ↦ ?_
  exact (kolmogorovL₂_configObs V σ m θ γ).symm

/-- Conditional continuity of `kolmogorovOp m χ (configObs V σ θ)` (`\label{Ju1pn}` sharp repair)
when `m` extends continuously to `X × CompactAge`. -/
theorem continuous_kolmogorovOp_configObs_of_compactAge [MeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm_ca : Continuous fun p : X × CompactAge ↦ m p.1 p.2.toNNReal) (χ : Measure X)
    (θ : TestPotentialIdx) : Continuous (kolmogorovOp m χ (configObs V σ θ)) := by
  have heq : kolmogorovOp m χ (configObs V σ θ) = fun γ ↦
      kolmogorovL₁ (configObs V σ θ) γ + kolmogorovL₂ m (configObs V σ θ) γ +
        kolmogorovL₃ χ (configObs V σ θ) γ :=
    funext (kolmogorovOp_def m χ (configObs V σ θ))
  rw [heq]
  exact ((continuous_kolmogorovL₁_configObs V σ θ).add
    (continuous_kolmogorovL₂_configObs_of_compactAge V σ hm_ca θ)).add
    (continuous_kolmogorovL₃_configObs V σ χ θ)

/-- Bundled bounded continuous function `kolmogorovOp m χ (configObs V σ θ)` in
`MarkedConfig V σ →ᵇ ℝ` under `IsDepartureRate m` and `CompactAge`-continuity of `m`. -/
def kolmogorovOpConfigObsBCF [MeasurableSpace X] [OpensMeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (hm_ca : Continuous fun p : X × CompactAge ↦ m p.1 p.2.toNNReal) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) : MarkedConfig V σ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kolmogorovOp m χ (configObs V σ θ))
    (continuous_kolmogorovOp_configObs_of_compactAge V σ hm_ca χ θ)
    ((∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
      departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
      σ.upper * markTestUDerivConst / Real.exp 1)
    fun γ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_kolmogorovOp_configObs_le_testPotentialG V σ hm χ θ γ

/-- Definitional unfolding of `kolmogorovOpConfigObsBCF`. -/
theorem kolmogorovOpConfigObsBCF_def [MeasurableSpace X] [OpensMeasurableSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (hm_ca : Continuous fun p : X × CompactAge ↦ m p.1 p.2.toNNReal) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx) :
    kolmogorovOpConfigObsBCF V σ hm hm_ca χ θ =
      BoundedContinuousFunction.ofNormedAddCommGroup (kolmogorovOp m χ (configObs V σ θ))
        (continuous_kolmogorovOp_configObs_of_compactAge V σ hm_ca χ θ)
        ((∫ x, testPotentialG V.toSpatialTestSeq σ θ x 0 ∂χ) +
          departureUpperBound hm * Real.exp ((potentialTermCount θ : ℝ) - 1) +
          σ.upper * markTestUDerivConst / Real.exp 1)
        fun γ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_kolmogorovOp_configObs_le_testPotentialG V σ hm χ θ γ := by rfl

/-- Evaluation of `kolmogorovOpConfigObsBCF`. -/
@[simp, grind =] theorem kolmogorovOpConfigObsBCF_apply [MeasurableSpace X]
    [OpensMeasurableSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ}
    (hm : IsDepartureRate m) (hm_ca : Continuous fun p : X × CompactAge ↦ m p.1 p.2.toNNReal)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (θ : TestPotentialIdx)
    (γ : MarkedConfig V σ) :
    kolmogorovOpConfigObsBCF V σ hm hm_ca χ θ γ = kolmogorovOp m χ (configObs V σ θ) γ := by rfl

private lemma exists_finset_tail_two_zpow_triple_lt_op {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (ℕ+ × ℕ+ × ℕ+),
      (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G},
        (2 : ℝ) ^ (-((p.1.1 : ℕ) + (p.1.2.1 : ℕ) + (p.1.2.2 : ℕ) : ℕ) : ℤ)) < ε := by
  let wt : ℕ+ × ℕ+ × ℕ+ → ℝ :=
    fun p ↦ (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ)
  obtain ⟨G, hG⟩ := eventually_atTop.mp ((tendsto_order.mp summable_two_zpow_neg_triple.hasSum).1
    (1 - ε) (by rw [tsum_two_zpow_neg_triple]; linarith))
  have hsplit := summable_two_zpow_neg_triple.sum_add_tsum_compl (s := G)
  rw [tsum_two_zpow_neg_triple] at hsplit
  change ∑ p ∈ G, wt p + (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, wt p.1) = 1 at hsplit
  exact ⟨G, by linarith [hG G le_rfl]⟩

/-- Continuity of singleton configurations `X × CompactAge → MarkedConfig V σ`. -/
theorem continuous_markedSingleton_compactAge (V : SpatialTestFamily X) (σ : AgeExponentSeq) :
    Continuous fun p : X × CompactAge ↦ markedSingleton V σ p.1 p.2.toNNReal := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, a⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨G, hG_tail⟩ := exists_finset_tail_two_zpow_triple_lt_op (half_pos hε)
  have hcont_g : ∀ p : ℕ+ × ℕ+ × ℕ+,
      Continuous fun q : X × CompactAge ↦
        compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 q.1 q.2.toNNReal := fun p ↦ by
    simp_rw [compoundTestG_def]
    exact ((V.continuous_seq p.1).comp continuous_fst).mul
      ((isContAgeDiff_markTestW σ p.2.1 p.2.2).continuous.comp continuous_snd)
  have hall : ∀ᶠ q in 𝓝 (x, a), ∀ p ∈ G,
      |compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 q.1 q.2.toNNReal -
        compoundTestG V.toSpatialTestSeq σ p.1 p.2.1 p.2.2 x a.toNNReal| < ε / 2 :=
    (eventually_all_finset G).mpr fun p _ ↦
      (Metric.tendsto_nhds.mp ((hcont_g p).continuousAt (x := (x, a))).tendsto)
        (ε / 2) (half_pos hε)
  filter_upwards [hall] with q hq
  rw [markedConfig_dist_def, markedConfigDist_def]
  let term : ℕ+ × ℕ+ × ℕ+ → ℝ := fun p ↦
    (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ) *
      (markedConfigDistPart V σ p.1 p.2.1 p.2.2
        (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal) /
        (1 + markedConfigDistPart V σ p.1 p.2.1 p.2.2
          (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal)))
  have hsplit := (summable_markedConfigDist V σ
    (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal)).sum_add_tsum_compl
    (s := G)
  change ∑ p ∈ G, term p + ∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, term p.1 = ∑' p, term p at hsplit
  rw [← hsplit]
  have hhead : ∑ p ∈ G, term p ≤ ε / 2 := by
    refine (Finset.sum_le_sum (g := fun p ↦
        (2 : ℝ) ^ (-((p.1 : ℕ) + (p.2.1 : ℕ) + (p.2.2 : ℕ) : ℕ) : ℤ) * (ε / 2))
        fun p hp ↦ ?_).trans ?_
    · have hd : 0 ≤ markedConfigDistPart V σ p.1 p.2.1 p.2.2
          (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal) := by
        rw [markedConfigDistPart_def]; exact abs_nonneg _
      have hpart : markedConfigDistPart V σ p.1 p.2.1 p.2.2
          (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal) ≤ ε / 2 := by
        simpa [markedConfigDistPart_def] using (hq p hp).le
      exact mul_le_mul_of_nonneg_left ((div_le_self hd (by linarith)).trans hpart) (by positivity)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (half_pos hε).le
        ((summable_two_zpow_neg_triple.sum_le_tsum G fun _ _ ↦ by positivity).trans_eq
          tsum_two_zpow_neg_triple)
  have htail : (∑' p : {p : ℕ+ × ℕ+ × ℕ+ // p ∉ G}, term p.1) < ε / 2 := by
    refine (Summable.tsum_le_tsum (fun p ↦ ?_)
      ((summable_markedConfigDist V σ _ _).subtype _)
      (summable_two_zpow_neg_triple.subtype _)).trans_lt hG_tail
    have hd : 0 ≤ markedConfigDistPart V σ p.1.1 p.1.2.1 p.1.2.2
        (markedSingleton V σ q.1 q.2.toNNReal) (markedSingleton V σ x a.toNNReal) := by
      rw [markedConfigDistPart_def]; exact abs_nonneg _
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  linarith

/-- Genuine counterexample to Proposition 2.11 on `X = ℝ`: the departure rate
$m(x, \alpha) = \frac{\alpha}{1 + \alpha}$ satisfies Assumption `\label{Jass}` (`IsDepartureRate`),
yet `kolmogorovOp m volume (configObs V σ θ)` fails to be continuous on `MarkedConfig V σ` for a
suitable `θ : TestPotentialIdx`. -/
theorem not_continuous_kolmogorovOp_configObs_real :
    IsDepartureRate (fun (_ : ℝ) (α : ℝ≥0) ↦ (α : ℝ) / (1 + (α : ℝ))) ∧
      ∃ θ : TestPotentialIdx,
        ¬ Continuous (kolmogorovOp (fun (_ : ℝ) (α : ℝ≥0) ↦ (α : ℝ) / (1 + (α : ℝ)))
          (volume : Measure ℝ)
          (configObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq θ)) := by
  let m : ℝ → ℝ≥0 → ℝ := fun _ α ↦ (α : ℝ) / (1 + (α : ℝ))
  let V := canonicalSpatialTestFamily ℝ
  let σ := canonicalAgeExponentSeq
  have hm : IsDepartureRate m := by
    rw [isDepartureRate_iff]
    refine ⟨?_, fun _ α ↦ by positivity, ⟨1, zero_lt_one, fun _ α ↦ ?_⟩,
      ⟨id, fun ε hε ↦ hε.1, tendsto_id.mono_left nhdsWithin_le_nhds, fun _ α α' _ ↦ ?_⟩⟩
    · exact (NNReal.continuous_coe.comp continuous_snd).div
        (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
        fun p ↦ ne_of_gt (by positivity)
    · exact div_le_one_of_le₀ (by linarith) (by positivity)
    · have hA : (1 : ℝ) ≤ 1 + (α : ℝ) := by linarith [α.coe_nonneg]
      have hB : (1 : ℝ) ≤ 1 + (α' : ℝ) := by linarith [α'.coe_nonneg]
      have hsub : (α : ℝ) / (1 + (α : ℝ)) - (α' : ℝ) / (1 + (α' : ℝ)) =
          ((α : ℝ) - (α' : ℝ)) / ((1 + (α : ℝ)) * (1 + (α' : ℝ))) := by
        field_simp; ring
      rw [hsub, abs_div, abs_of_pos (show 0 < (1 + (α : ℝ)) * (1 + (α' : ℝ)) by positivity)]
      exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hA hB)
  refine ⟨hm, ?_⟩
  obtain ⟨s, c, hc_pos, hge⟩ := V.exists_ge_on_compact (isCompact_singleton (x := (0 : ℝ)))
  have hVs_pos : 0 < V s 0 := lt_of_lt_of_le hc_pos (hge 0 rfl)
  let θ : TestPotentialIdx := TestPotentialIdx.single (s, 1, 1)
  refine ⟨θ, fun hcont ↦ ?_⟩
  have hcont_L2 : Continuous (kolmogorovL₂ m (configObs V σ θ)) := by
    have heq : kolmogorovL₂ m (configObs V σ θ) = fun γ ↦
        kolmogorovOp m (volume : Measure ℝ) (configObs V σ θ) γ -
          kolmogorovL₁ (configObs V σ θ) γ -
          kolmogorovL₃ (volume : Measure ℝ) (configObs V σ θ) γ := funext fun γ ↦ by
      rw [kolmogorovOp_def]; ring
    rw [heq]
    exact (hcont.sub (continuous_kolmogorovL₁_configObs V σ θ)).sub
      (continuous_kolmogorovL₃_configObs V σ volume θ)
  have h_tend_ca : Filter.Tendsto (fun n : ℕ ↦ CompactAge.ofNNReal (n : ℝ≥0))
      Filter.atTop (𝓝 (CompactAge.ofNNReal 0)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 := (Metric.tendsto_nhds.mp tendsto_ageOmega_atTop) ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h1] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ageOmega_nonneg _)] at hn
    simpa [compactAge_dist_def] using hn
  have h_tend_sing : Filter.Tendsto (fun n : ℕ ↦ markedSingleton V σ (0 : ℝ) (n : ℝ≥0))
      Filter.atTop (𝓝 (markedSingleton V σ (0 : ℝ) 0)) :=
    ((continuous_markedSingleton_compactAge V σ).comp
      (continuous_const.prodMk continuous_id)).tendsto (CompactAge.ofNNReal 0) |>.comp h_tend_ca
  have h_lim0 : Filter.Tendsto
      (fun n : ℕ ↦ kolmogorovL₂ m (configObs V σ θ) (markedSingleton V σ (0 : ℝ) (n : ℝ≥0)))
      Filter.atTop (𝓝 (kolmogorovL₂ m (configObs V σ θ) (markedSingleton V σ (0 : ℝ) 0))) :=
    (hcont_L2.tendsto _).comp h_tend_sing
  have heval : ∀ α : ℝ≥0,
      kolmogorovL₂ m (configObs V σ θ) (markedSingleton V σ (0 : ℝ) α) =
        (((α : ℝ) / (1 + (α : ℝ))) * (Real.exp (V s 0) - 1)) * Real.exp (-V s 0) := fun α ↦ by
    rw [kolmogorovL₂_configObs, markedSum_markedSingleton, configObs_def, markedSum_markedSingleton]
    simp [θ, m, compoundTestG_def]
  have hval0 : kolmogorovL₂ m (configObs V σ θ) (markedSingleton V σ (0 : ℝ) 0) = 0 := by
    rw [heval 0]; simp
  have h_lim_pos : Filter.Tendsto
      (fun n : ℕ ↦ kolmogorovL₂ m (configObs V σ θ) (markedSingleton V σ (0 : ℝ) (n : ℝ≥0)))
      Filter.atTop (𝓝 ((Real.exp (V s 0) - 1) * Real.exp (-V s 0))) := by
    simp_rw [heval]
    have hm_lim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : ℝ) / (1 + ((n : ℝ≥0) : ℝ)))
        Filter.atTop (𝓝 1) := by
      have hev : (fun n : ℕ ↦ 1 - (1 + (n : ℝ))⁻¹) =ᶠ[Filter.atTop]
          fun n : ℕ ↦ ((n : ℝ≥0) : ℝ) / (1 + ((n : ℝ≥0) : ℝ)) := by
        filter_upwards with n
        simp only [NNReal.coe_natCast]
        have hpos : (0 : ℝ) < 1 + n := by positivity
        field_simp; ring
      refine Filter.Tendsto.congr' hev ?_
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    simpa using ((hm_lim.mul tendsto_const_nhds).mul tendsto_const_nhds)
  have heq_lim := tendsto_nhds_unique h_lim0 h_lim_pos
  rw [hval0] at heq_lim
  have hpos : 0 < (Real.exp (V s 0) - 1) * Real.exp (-V s 0) :=
    mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hVs_pos)) (Real.exp_pos _)
  linarith

end Proposition2_11

end

end Papers.arxiv_2112_04992
