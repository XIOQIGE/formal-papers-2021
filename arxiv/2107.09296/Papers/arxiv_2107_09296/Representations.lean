module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Generalized maximum likelihood estimation of the mean of parameters of mixtures, with
   applications to sampling", arXiv:2107.09296, https://arxiv.org/abs/2107.09296. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09296.Defs
public import PaperLib.Statistics.ExponentialFamily.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Equivalent Representations, Exponential Families, and Non-Identifiability Examples
(`arXiv:2107.09296`, Sections 3.1.2 & 3.2)

This module formalizes Section 3.1.2 (Example 1) and Section 3.2 (Theorem 2, Theorem 3, and
Example 2) of Eitan Greenshtein and Ya'acov Ritov, *Generalized maximum likelihood estimation of
the mean of parameters of mixtures, with applications to sampling* (`arXiv:2107.09296`).

All results are proved under standard Lean axioms using the canonical upstream
`PaperLib.Statistics.Bayesian.MixtureLikelihood` and
`PaperLib.Statistics.ExponentialFamily.Basic` APIs.

## Main Definitions and Results

* `exampleOneG₁`, `exampleOneG₂`, `not_isMixtureIdentifiable_modelOneKernel_one`,
  `exampleOne_gmle_and_disagreement`: Example 1, exhibiting two distinct Model
  (i) mixing distributions at $\kappa = 1$ with identical mixture densities that are both GMLEs on
  any sample with empirical frequencies $(1/4, 1/4, 1/2)$ on $((1,1), (0,1), (0,0))$, yet yield
  different target expectations $1/2 \neq 3/4$.
* `theorem_agreement` and `theorem_agreement_of_integrable`: Theorem 2,
  the equivalent representation $\eta^*(G) = n^{-1} \sum_i E_G[\eta(\theta) \mid Y_i]$ for
  bounded measurable functionals and its dominated-convergence extension to integrable functionals.
* `theorem_expfam_multi`, `theorem_expfam`, and `theorem_expfam_gaussian_witness`: Theorem 3,
  proving $n E_G[\eta(\theta)] = \sum_i T(Y_i)$ for general
  $q$-dimensional exponential family mixtures and $n E_G[\eta(\theta)] = \sum_i Y_i$ in the
  one-dimensional canonical form, together with a concrete Gaussian $N(\theta, 1)$ witness.
* `exampleTwoG₁`, `exampleTwoG₂`, `exampleTwo_gmle_and_unique_mean`: Example 2, exhibiting two
  distinct Bernoulli-mixture GMLEs on balanced binary samples whose mean functionals both equal
  $1/2$.
-/

public section

namespace Papers.arxiv_2107_09296

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal unitInterval BigOperators Pointwise

private lemma integrable_diracProba {Θ : Type*} [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (x : Θ) (φ : Θ → ℝ) :
    Integrable φ (diracProba x : Measure Θ) :=
  integrable_dirac eNorm_lt_top

private lemma ennreal_half_toReal : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
  simp

private lemma tendsto_finset_sum' {α β : Type*} {l : Filter α} {s : Finset β}
    {f : β → α → ℝ} {a : β → ℝ} (h : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun x ↦ ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))

/-! ### Section 3.1.2, Example 1: Non-Identifiability and Inconsistency in Model (i) -/

section ExampleOne

/-- The degenerate mixing distribution $\hat{G}_1 = \delta_{(1/2, 1/2)}$ on $[0,1]^2$ in
Example 1. -/
noncomputable def exampleOneG₁ : ProbabilityMeasure (I × I) :=
  diracProba (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)

private lemma exampleOneG₁_def :
    exampleOneG₁ =
      diracProba (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rfl

/-- The three-point mixing distribution
$\hat{G}_2 = \frac{1}{2}\delta_{(0,1)} + \frac{1}{4}\delta_{(1,0)} + \frac{1}{4}\delta_{(1,1)}$
on $[0,1]^2$ in Example 1. -/
noncomputable def exampleOneG₂ : ProbabilityMeasure (I × I) :=
  (diracProba ((⟨0, by norm_num, by norm_num⟩ : I), (⟨1, by norm_num, by norm_num⟩ : I))).convexComb
    (ENNReal.add_halves 1)
    ((diracProba ((⟨1, by norm_num, by norm_num⟩ : I),
        (⟨0, by norm_num, by norm_num⟩ : I))).convexComb
      (ENNReal.add_halves 1)
      (diracProba ((⟨1, by norm_num, by norm_num⟩ : I), (⟨1, by norm_num, by norm_num⟩ : I))))

private lemma exampleOneG₂_def :
    exampleOneG₂ =
      (diracProba ((⟨0, by norm_num, by norm_num⟩ : I),
          (⟨1, by norm_num, by norm_num⟩ : I))).convexComb
        (ENNReal.add_halves 1)
        ((diracProba ((⟨1, by norm_num, by norm_num⟩ : I),
            (⟨0, by norm_num, by norm_num⟩ : I))).convexComb
          (ENNReal.add_halves 1)
          (diracProba ((⟨1, by norm_num, by norm_num⟩ : I),
            (⟨1, by norm_num, by norm_num⟩ : I)))) := by
  rfl

private lemma integrable_convexComb_dirac {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] (x y : Θ) (φ : Θ → ℝ) :
    Integrable φ
      (((diracProba x).convexComb (ENNReal.add_halves 1) (diracProba y) :
        ProbabilityMeasure Θ) : Measure Θ) := by
  rw [ProbabilityMeasure.toMeasure_convexComb]
  have hne : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  exact ((integrable_diracProba x φ).smul_measure hne).add_measure
    ((integrable_diracProba y φ).smul_measure hne)

private lemma etaFunctional_exampleOneG₂ (φ : I × I → ℝ) :
    etaFunctional φ exampleOneG₂ =
      (1 / 2 : ℝ) * φ (⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) +
      (1 / 4 : ℝ) * φ (⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) +
      (1 / 4 : ℝ) * φ (⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) := by
  rw [exampleOneG₂_def,
    etaFunctional_convexComb (ENNReal.add_halves 1) (integrable_diracProba _ φ)
      (integrable_convexComb_dirac _ _ φ),
    etaFunctional_convexComb (ENNReal.add_halves 1) (integrable_diracProba _ φ)
      (integrable_diracProba _ φ),
    etaFunctional_dirac, etaFunctional_dirac, etaFunctional_dirac, ennreal_half_toReal]
  ring

private lemma mixingDensity_exampleOneG₂ (y : ℕ × ℕ) :
    mixingDensity (modelOneKernel 1) exampleOneG₂ y =
      (1 / 2 : ℝ) * modelOneKernel 1 y
        (⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) +
      (1 / 4 : ℝ) * modelOneKernel 1 y
        (⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩) +
      (1 / 4 : ℝ) * modelOneKernel 1 y
        (⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩) := by
  simpa [mixingDensity_apply, etaFunctional_apply] using
    etaFunctional_exampleOneG₂ (modelOneKernel 1 y)

private lemma modelOneKernel_one_eq_zero_of_other {x k : ℕ}
    (h11 : (x, k) ≠ (1, 1)) (h01 : (x, k) ≠ (0, 1)) (h00 : (x, k) ≠ (0, 0)) (θ : I × I) :
    modelOneKernel 1 (x, k) θ = 0 := by
  rw [modelOneKernel_eq_choose]
  rcases k with _ | _ | k
  · have hx : 0 < x := by
      rcases x with _ | x
      · exact absurd rfl h00
      · exact Nat.succ_pos x
    simp [Nat.choose_eq_zero_of_lt hx]
  · have hx : 1 < x := by
      rcases x with _ | _ | x
      · exact absurd rfl h01
      · exact absurd rfl h11
      · omega
    simp [Nat.choose_eq_zero_of_lt hx]
  · have hk : 1 < k + 2 := by omega
    simp [Nat.choose_eq_zero_of_lt hk]

/-- Target expectation $E_{\hat{G}_1}[p] = 1/2$ in Example 1. -/
theorem etaFunctional_exampleOneG₁ :
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₁ = 1 / 2 := by
  rw [exampleOneG₁_def, etaFunctional_dirac]

/-- Target expectation $E_{\hat{G}_2}[p] = 3/4$ in Example 1. -/
theorem etaFunctional_exampleOneG₂_snd :
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₂ = 3 / 4 := by
  rw [etaFunctional_exampleOneG₂]
  norm_num

/-- The two mixing distributions $\hat{G}_1$ and $\hat{G}_2$ in Example 1 are distinct. -/
theorem exampleOneG₁_ne_exampleOneG₂ : exampleOneG₁ ≠ exampleOneG₂ := by
  intro h
  have h1 := etaFunctional_exampleOneG₁
  have h2 := etaFunctional_exampleOneG₂_snd
  rw [h] at h1
  linarith

/-- In Model (i) with $\kappa = 1$, $\hat{G}_1$ and $\hat{G}_2$ induce identical mixture
densities on every $(x, k) \in \mathbb{N} \times \mathbb{N}$. -/
theorem mixingDensity_exampleOneG₁_eq_exampleOneG₂ :
    mixingDensity (modelOneKernel 1) exampleOneG₁ =
      mixingDensity (modelOneKernel 1) exampleOneG₂ := by
  funext y
  rcases y with ⟨x, k⟩
  by_cases h11 : (x, k) = (1, 1)
  · rw [h11, exampleOneG₁_def, mixingDensity_dirac, mixingDensity_exampleOneG₂]
    simp only [modelOneKernel_one_one_one]
    norm_num
  · by_cases h01 : (x, k) = (0, 1)
    · rw [h01, exampleOneG₁_def, mixingDensity_dirac, mixingDensity_exampleOneG₂]
      simp only [modelOneKernel_one_zero_one]
      norm_num
    · by_cases h00 : (x, k) = (0, 0)
      · rw [h00, exampleOneG₁_def, mixingDensity_dirac, mixingDensity_exampleOneG₂]
        simp only [modelOneKernel_one_zero_zero]
        norm_num
      · rw [exampleOneG₁_def, mixingDensity_dirac, mixingDensity_exampleOneG₂]
        simp only [modelOneKernel_one_eq_zero_of_other h11 h01 h00]
        norm_num

/-- Non-identifiability of Model (i) at $\kappa = 1$ (Example 1). -/
theorem not_isMixtureIdentifiable_modelOneKernel_one :
    ¬ IsMixtureIdentifiable (modelOneKernel 1) := by
  intro hid
  exact exampleOneG₁_ne_exampleOneG₂
    (isMixtureIdentifiable_iff.mp hid exampleOneG₁ exampleOneG₂
      mixingDensity_exampleOneG₁_eq_exampleOneG₂)

private lemma mixingDensity_modelOneKernel_one_sum (H : ProbabilityMeasure (I × I)) :
    mixingDensity (modelOneKernel 1) H (1, 1) +
    mixingDensity (modelOneKernel 1) H (0, 1) +
    mixingDensity (modelOneKernel 1) H (0, 0) = 1 := by
  have hint : ∀ y : ℕ × ℕ, Integrable (modelOneKernel 1 y) (H : Measure (I × I)) := fun y ↦
    (continuous_modelOneKernel 1 y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint12 : Integrable (fun θ ↦ modelOneKernel 1 (1, 1) θ + modelOneKernel 1 (0, 1) θ)
      (H : Measure (I × I)) :=
    (hint (1, 1)).add (hint (0, 1))
  simp only [mixingDensity_apply]
  rw [← integral_add (hint (1, 1)) (hint (0, 1)), ← integral_add hint12 (hint (0, 0))]
  have hsum : (fun θ : I × I ↦
      modelOneKernel 1 (1, 1) θ + modelOneKernel 1 (0, 1) θ + modelOneKernel 1 (0, 0) θ) =
      fun _ ↦ (1 : ℝ) := by
    funext θ
    rw [modelOneKernel_one_one_one, modelOneKernel_one_zero_one, modelOneKernel_one_zero_zero]
    ring
  rw [hsum, integral_const]
  simp

private lemma multinomial_quarter_quarter_half_le {q₁ q₂ q₃ : ℝ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) (hsum : q₁ + q₂ + q₃ = 1) :
    q₁ * q₂ * q₃ ^ 2 ≤ 1 / 64 := by
  have h1 : 4 * q₁ * q₂ ≤ (1 - q₃) ^ 2 := by
    nlinarith [sq_nonneg (q₁ - q₂)]
  have h2 : 4 * (1 - q₃) * q₃ ≤ 1 := by
    nlinarith [sq_nonneg (1 - 2 * q₃)]
  have h3 : 0 ≤ 4 * (1 - q₃) * q₃ := by nlinarith
  have h4 : (4 * (1 - q₃) * q₃) ^ 2 ≤ 1 := by nlinarith
  have h5 : 0 ≤ q₃ ^ 2 := sq_nonneg q₃
  nlinarith

/-- **Example 1**: On any finite sample `y : ι → ℕ × ℕ` with empirical
frequencies $(1/4, 1/4, 1/2)$ on $((1, 1), (0, 1), (0, 0))$, both $\hat{G}_1$ and $\hat{G}_2$ are
GMLEs for Model (i) with $\kappa = 1$, yet they yield distinct target expectations
$E_{\hat{G}_1}[p] = 1/2 \neq 3/4 = E_{\hat{G}_2}[p]$. -/
theorem exampleOne_gmle_and_disagreement {ι : Type*} [Fintype ι]
    (y : ι → ℕ × ℕ) (m : ℕ)
    (h11 : (Finset.univ.filter fun i ↦ y i = (1, 1)).card = m)
    (h01 : (Finset.univ.filter fun i ↦ y i = (0, 1)).card = m)
    (h00 : (Finset.univ.filter fun i ↦ y i = (0, 0)).card = 2 * m)
    (hcard : Fintype.card ι = 4 * m) :
    IsGMLE (modelOneKernel 1) y exampleOneG₁ ∧
    IsGMLE (modelOneKernel 1) y exampleOneG₂ ∧
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₁ = 1 / 2 ∧
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₂ = 3 / 4 := by
  classical
  let s11 : Finset ι := Finset.univ.filter fun i ↦ y i = (1, 1)
  let s01 : Finset ι := Finset.univ.filter fun i ↦ y i = (0, 1)
  let s00 : Finset ι := Finset.univ.filter fun i ↦ y i = (0, 0)
  have hd12 : Disjoint s11 s01 :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by simp [h₁] at h₂
  have hd13 : Disjoint s11 s00 :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by simp [h₁] at h₂
  have hd23 : Disjoint s01 s00 :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by simp [h₁] at h₂
  have hd12_3 : Disjoint (s11 ∪ s01) s00 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hunion : s11 ∪ s01 ∪ s00 = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      Finset.card_univ, h11, h01, h00, hcard]
    omega
  have hlik_eq : ∀ H : ProbabilityMeasure (I × I),
      mixtureLikelihood (modelOneKernel 1) y H =
        (mixingDensity (modelOneKernel 1) H (1, 1) *
         mixingDensity (modelOneKernel 1) H (0, 1) *
         mixingDensity (modelOneKernel 1) H (0, 0) ^ 2) ^ m := by
    intro H
    rw [mixtureLikelihood_def, ← hunion, Finset.prod_union hd12_3, Finset.prod_union hd12]
    have hp11 : ∏ i ∈ s11, mixingDensity (modelOneKernel 1) H (y i) =
        mixingDensity (modelOneKernel 1) H (1, 1) ^ m := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.prod_const, h11]
    have hp01 : ∏ i ∈ s01, mixingDensity (modelOneKernel 1) H (y i) =
        mixingDensity (modelOneKernel 1) H (0, 1) ^ m := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.prod_const, h01]
    have hp00 : ∏ i ∈ s00, mixingDensity (modelOneKernel 1) H (y i) =
        mixingDensity (modelOneKernel 1) H (0, 0) ^ (2 * m) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.prod_const, h00]
    rw [hp11, hp01, hp00, pow_mul, ← mul_pow, ← mul_pow]
  have hG1_val :
      mixingDensity (modelOneKernel 1) exampleOneG₁ (1, 1) *
      mixingDensity (modelOneKernel 1) exampleOneG₁ (0, 1) *
      mixingDensity (modelOneKernel 1) exampleOneG₁ (0, 0) ^ 2 = 1 / 64 := by
    rw [exampleOneG₁_def, mixingDensity_dirac, mixingDensity_dirac, mixingDensity_dirac,
      modelOneKernel_one_one_one, modelOneKernel_one_zero_one, modelOneKernel_one_zero_zero]
    norm_num
  have hGMLE1 : IsGMLE (modelOneKernel 1) y exampleOneG₁ := by
    rw [isGMLE_iff]
    intro H
    rw [hlik_eq H, hlik_eq exampleOneG₁, hG1_val]
    have hq1 : 0 ≤ mixingDensity (modelOneKernel 1) H (1, 1) :=
      mixingDensity_nonneg fun θ ↦ modelOneKernel_nonneg 1 (1, 1) θ
    have hq2 : 0 ≤ mixingDensity (modelOneKernel 1) H (0, 1) :=
      mixingDensity_nonneg fun θ ↦ modelOneKernel_nonneg 1 (0, 1) θ
    have hq3 : 0 ≤ mixingDensity (modelOneKernel 1) H (0, 0) :=
      mixingDensity_nonneg fun θ ↦ modelOneKernel_nonneg 1 (0, 0) θ
    have hle : mixingDensity (modelOneKernel 1) H (1, 1) *
        mixingDensity (modelOneKernel 1) H (0, 1) *
        mixingDensity (modelOneKernel 1) H (0, 0) ^ 2 ≤ 1 / 64 :=
      multinomial_quarter_quarter_half_le hq1 hq2 hq3 (mixingDensity_modelOneKernel_one_sum H)
    have hnn : 0 ≤ mixingDensity (modelOneKernel 1) H (1, 1) *
        mixingDensity (modelOneKernel 1) H (0, 1) *
        mixingDensity (modelOneKernel 1) H (0, 0) ^ 2 := by positivity
    exact pow_le_pow_left₀ hnn hle m
  have hGMLE2 : IsGMLE (modelOneKernel 1) y exampleOneG₂ := by
    rw [isGMLE_iff] at hGMLE1 ⊢
    intro H
    have heq : mixtureLikelihood (modelOneKernel 1) y exampleOneG₁ =
        mixtureLikelihood (modelOneKernel 1) y exampleOneG₂ := by
      simp only [mixtureLikelihood_def, mixingDensity_exampleOneG₁_eq_exampleOneG₂]
    exact heq ▸ hGMLE1 H
  exact ⟨hGMLE1, hGMLE2, etaFunctional_exampleOneG₁, etaFunctional_exampleOneG₂_snd⟩

/-- Concrete `Fin 4` sample witness for Example 1 with frequencies $(1/4, 1/4, 1/2)$ on
$((1, 1), (0, 1), (0, 0))$. -/
def exampleOneSample : Fin 4 → ℕ × ℕ :=
  ![(1, 1), (0, 1), (0, 0), (0, 0)]

/-- Concrete `Fin 4` instantiation of Example 1 confirming non-vacuity. -/
theorem exampleOne_witness_fin4 :
    IsGMLE (modelOneKernel 1) exampleOneSample exampleOneG₁ ∧
    IsGMLE (modelOneKernel 1) exampleOneSample exampleOneG₂ ∧
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₁ = 1 / 2 ∧
    etaFunctional (fun θ : I × I ↦ (θ.2 : ℝ)) exampleOneG₂ = 3 / 4 :=
  exampleOne_gmle_and_disagreement exampleOneSample 1
    (by decide) (by decide) (by decide) (by decide)

end ExampleOne

/-! ### Section 3.2, Theorem 2: Equivalent Representation for GMLEs -/

section TheoremAgreement

/-- **Theorem 2**: For a bounded measurable functional $\eta$ and a
GMLE $G$ with nonnegative integrable component densities and strictly positive fitted sample
densities, the plug-in estimate $\eta^*(G) = E_G[\eta(\theta)]$ equals the sample average of
the empirical Bayes posterior expectations $E_G[\eta(\theta) \mid Y_i]$. -/
theorem theorem_agreement {ι Y Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G)
    (hη_meas : Measurable η)
    (hη_bdd : ∃ B, ∀ θ, |η θ| ≤ B) :
    etaFunctional η G = (Fintype.card ι : ℝ)⁻¹ * ∑ i, mixturePosteriorMean f G η (y i) := by
  rw [etaFunctional_apply]
  exact (avg_mixturePosteriorMean_eq_integral_of_isGMLE hf_nn hf_int hf_pos hG hη_meas hη_bdd).symm

private lemma sum_agreement_of_integrable {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G)
    (hη_meas : Measurable η)
    (hη_int : Integrable η (G : Measure Θ))
    (hηf_int : ∀ i, Integrable (fun θ ↦ η θ * f (y i) θ) (G : Measure Θ)) :
    (Fintype.card ι : ℝ) * etaFunctional η G = ∑ i, mixturePosteriorMean f G η (y i) := by
  let trunc : ℕ → Θ → ℝ := fun n θ ↦ max (-(n : ℝ)) (min (n : ℝ) (η θ))
  have htrunc_meas : ∀ n, Measurable (trunc n) := fun n ↦
    measurable_const.max (measurable_const.min hη_meas)
  have htrunc_bdd : ∀ n θ, |trunc n θ| ≤ (n : ℝ) := fun n θ ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have htrunc_le_abs : ∀ n θ, |trunc n θ| ≤ |η θ| := fun n θ ↦ by
    dsimp only [trunc]
    rcases le_total 0 (η θ) with h0 | h0
    · have hmin : 0 ≤ min (n : ℝ) (η θ) := le_min (Nat.cast_nonneg n) h0
      have hmax : max (-(n : ℝ)) (min (n : ℝ) (η θ)) = min (n : ℝ) (η θ) :=
        max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [hmax, abs_of_nonneg hmin, abs_of_nonneg h0]
      exact min_le_right _ _
    · have hmin : min (n : ℝ) (η θ) = η θ := min_eq_right (h0.trans (Nat.cast_nonneg n))
      rw [hmin]
      have hnonpos : max (-(n : ℝ)) (η θ) ≤ 0 :=
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) h0
      rw [abs_of_nonpos hnonpos, abs_of_nonpos h0]
      linarith [le_max_right (-(n : ℝ)) (η θ)]
  have htrunc_tendsto : ∀ θ, Tendsto (fun n ↦ trunc n θ) atTop (𝓝 (η θ)) := fun θ ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|η θ|⌉₊) fun n hn ↦ ?_
    have hle : |η θ| ≤ (n : ℝ) := (Nat.le_ceil |η θ|).trans (Nat.cast_le.mpr hn)
    have ⟨hlo, hhi⟩ := abs_le.mp hle
    dsimp only [trunc]
    rw [min_eq_right hhi, max_eq_right hlo]
  have hlhs : Tendsto (fun n ↦ (Fintype.card ι : ℝ) * ∫ θ, trunc n θ ∂(G : Measure Θ))
      atTop (𝓝 ((Fintype.card ι : ℝ) * ∫ θ, η θ ∂(G : Measure Θ))) := by
    refine (tendsto_integral_of_dominated_convergence (fun θ ↦ |η θ|)
      (fun n ↦ (htrunc_meas n).aestronglyMeasurable) hη_int.abs
      (fun n ↦ ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).trans_le (htrunc_le_abs n θ))
      (ae_of_all _ htrunc_tendsto)).const_mul _
  have hrhs : Tendsto (fun n ↦ ∑ i, mixturePosteriorMean f G (trunc n) (y i))
      atTop (𝓝 (∑ i, mixturePosteriorMean f G η (y i))) := by
    refine tendsto_finset_sum' fun i _ ↦ ?_
    simp only [mixturePosteriorMean_apply]
    refine (tendsto_integral_of_dominated_convergence (fun θ ↦ ‖η θ * f (y i) θ‖)
      (fun n ↦ (htrunc_meas n).aestronglyMeasurable.mul (hf_int i).aestronglyMeasurable)
      (hηf_int i).norm
      (fun n ↦ ae_of_all _ fun θ ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (htrunc_le_abs n θ) (abs_nonneg _))
      (ae_of_all _ fun θ ↦ (htrunc_tendsto θ).mul_const (f (y i) θ))).div_const _
  have heq : ∀ n, (Fintype.card ι : ℝ) * ∫ θ, trunc n θ ∂(G : Measure Θ) =
      ∑ i, mixturePosteriorMean f G (trunc n) (y i) := fun n ↦
    (sum_mixturePosteriorMean_eq_card_mul_integral_of_isGMLE hf_nn hf_int hf_pos hG
      (htrunc_meas n) ⟨n, htrunc_bdd n⟩).symm
  rw [etaFunctional_apply]
  exact tendsto_nhds_unique (hlhs.congr heq) hrhs

/-- **Theorem 2 (Integrable extension)**: The equivalent representation
$\eta^*(G) = n^{-1} \sum_i E_G[\eta(\theta) \mid Y_i]$ extends from bounded measurable
functionals to arbitrary (possibly unbounded) measurable functionals $\eta$ that are
$G$-integrable and satisfy $G$-integrability of $\theta \mapsto \eta(\theta) f(Y_i \mid \theta)$
for each $i$, by truncation and dominated convergence. -/
theorem theorem_agreement_of_integrable {ι Y Θ : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G)
    (hη_meas : Measurable η)
    (hη_int : Integrable η (G : Measure Θ))
    (hηf_int : ∀ i, Integrable (fun θ ↦ η θ * f (y i) θ) (G : Measure Θ)) :
    etaFunctional η G = (Fintype.card ι : ℝ)⁻¹ * ∑ i, mixturePosteriorMean f G η (y i) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← sum_agreement_of_integrable hf_nn hf_int hf_pos hG hη_meas hη_int hηf_int,
    inv_mul_cancel_left₀ hcard]

private lemma sum_agreement_of_integrable_on {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]
    {f : Y → Θ → ℝ} {y : ι → Y} {S : Set Θ} (hS : MeasurableSet S)
    {G : ProbabilityMeasure Θ} (hG_supp : (G : Measure Θ) Sᶜ = 0) {η : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_meas : ∀ i, Measurable (S.indicator (f (y i))))
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : ∀ H : ProbabilityMeasure Θ, (H : Measure Θ) Sᶜ = 0 →
      mixtureLikelihood f y H ≤ mixtureLikelihood f y G)
    (hη_meas : Measurable η)
    (hη_int : Integrable η (G : Measure Θ))
    (hηf_int : ∀ i, Integrable (fun θ ↦ η θ * f (y i) θ) (G : Measure Θ)) :
    (Fintype.card ι : ℝ) * etaFunctional η G = ∑ i, mixturePosteriorMean f G η (y i) := by
  let μS : Measure S := (G : Measure Θ).comap Subtype.val
  have hmapS : μS.map Subtype.val = (G : Measure Θ) := by
    ext t ht
    rw [Measure.map_apply measurable_subtype_coe ht,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hs) _
        (measurable_subtype_coe ht),
      Subtype.image_preimage_coe]
    have hrestrict : ((G : Measure Θ).restrict S) t = (G : Measure Θ) t := by
      rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hG_supp)]
    rw [← hrestrict, Measure.restrict_apply ht, Set.inter_comm]
  have hprobS : IsProbabilityMeasure μS := by
    refine ⟨?_⟩
    have huniv : μS.map Subtype.val Set.univ = 1 := by rw [hmapS]; exact measure_univ
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ] at huniv
  let GS : ProbabilityMeasure S := ⟨μS, hprobS⟩
  have hGS_toMeasure : ((GS : Measure S).map (Subtype.val : S → Θ)) = (G : Measure Θ) := hmapS
  let fS : Y → S → ℝ := fun x θ ↦ f x θ.1
  let ηS : S → ℝ := η ∘ Subtype.val
  have hmap_supp : ∀ H : ProbabilityMeasure S,
      ((H.map (Subtype.val : S → Θ) : ProbabilityMeasure Θ) : Measure Θ) Sᶜ = 0 := fun H ↦ by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe hS.compl]
    have hempty : (Subtype.val : S → Θ) ⁻¹' Sᶜ = ∅ := by ext ⟨x, hx⟩; simp
    rw [hempty, measure_empty]
  have hmix_map : ∀ (H : ProbabilityMeasure S) (i : ι),
      mixingDensity fS H (y i) = mixingDensity f (H.map (Subtype.val : S → Θ)) (y i) := fun H i ↦ by
    rw [mixingDensity_apply, mixingDensity_apply, ProbabilityMeasure.toMeasure_map]
    have hae : ∀ᵐ θ ∂((H : Measure S).map (Subtype.val : S → Θ)), θ ∈ S :=
      mem_ae_iff.mpr (by simpa [ProbabilityMeasure.toMeasure_map] using hmap_supp H)
    have hmeas : AEStronglyMeasurable (f (y i)) ((H : Measure S).map (Subtype.val : S → Θ)) :=
      (hf_meas i).aestronglyMeasurable.congr (hae.mono fun θ hθ ↦ Set.indicator_of_mem hθ _)
    exact (integral_map measurable_subtype_coe.aemeasurable hmeas).symm
  have hGS_map : GS.map (Subtype.val : S → Θ) = G := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact hGS_toMeasure
  have hGS_mix : ∀ i, mixingDensity fS GS (y i) = mixingDensity f G (y i) := fun i ↦ by
    rw [hmix_map GS i, hGS_map]
  have hGS_gmle : IsGMLE fS y GS := by
    rw [isGMLE_iff]
    intro H
    have h1 : mixtureLikelihood fS y H =
        mixtureLikelihood f y (H.map (Subtype.val : S → Θ)) := by
      simp only [mixtureLikelihood_def, hmix_map H]
    have h2 : mixtureLikelihood fS y GS = mixtureLikelihood f y G := by
      simp only [mixtureLikelihood_def, hGS_mix]
    rw [h1, h2]
    exact hG (H.map (Subtype.val : S → Θ)) (hmap_supp H)
  have hfS_int : ∀ i, Integrable (fS (y i)) (GS : Measure S) := fun i ↦ by
    refine (integrable_map_measure ?_ measurable_subtype_coe.aemeasurable).mp (by
      simpa only [hGS_toMeasure] using hf_int i)
    rw [hGS_toMeasure]; exact (hf_int i).aestronglyMeasurable
  have hηS_int : Integrable ηS (GS : Measure S) := by
    refine (integrable_map_measure ?_ measurable_subtype_coe.aemeasurable).mp (by
      simpa only [hGS_toMeasure] using hη_int)
    rw [hGS_toMeasure]; exact hη_int.aestronglyMeasurable
  have hηfS_int : ∀ i, Integrable (fun θ ↦ ηS θ * fS (y i) θ) (GS : Measure S) := fun i ↦ by
    refine (integrable_map_measure (g := fun θ ↦ η θ * f (y i) θ) ?_
      measurable_subtype_coe.aemeasurable).mp (by
      simpa only [hGS_toMeasure] using hηf_int i)
    rw [hGS_toMeasure]; exact (hηf_int i).aestronglyMeasurable
  have hagree := sum_agreement_of_integrable (fun i θ ↦ hf_nn i θ.1) hfS_int
    (fun i ↦ by rw [hGS_mix i]; exact hf_pos i) hGS_gmle
    (hη_meas.comp measurable_subtype_coe) hηS_int hηfS_int
  have heta_eq : etaFunctional ηS GS = etaFunctional η G := by
    rw [etaFunctional_apply, etaFunctional_apply, ← hGS_toMeasure]
    exact (integral_map measurable_subtype_coe.aemeasurable
      (by rw [hGS_toMeasure]; exact hη_int.aestronglyMeasurable)).symm
  have hpost_eq : ∀ i, mixturePosteriorMean fS GS ηS (y i) =
      mixturePosteriorMean f G η (y i) := fun i ↦ by
    rw [mixturePosteriorMean_apply, mixturePosteriorMean_apply, hGS_mix i]
    congr 1
    rw [← hGS_toMeasure]
    exact (integral_map (f := fun θ ↦ η θ * f (y i) θ) measurable_subtype_coe.aemeasurable
      (by rw [hGS_toMeasure]; exact (hηf_int i).aestronglyMeasurable)).symm
  rw [← heta_eq, hagree]
  exact Finset.sum_congr rfl fun i _ ↦ hpost_eq i

end TheoremAgreement

/-! ### Section 3.2, Theorem 3: Exponential Family GMLE Mean Identity -/

section TheoremExpFam

private lemma measurable_indicator_of_continuousOn_open {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {g : E → ℝ}
    (hg : ContinuousOn g Ω) :
    Measurable (Ω.indicator g) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : (Ω.indicator g) ⁻¹' U =
      (Ω ∩ g ⁻¹' U) ∪ if (0 : ℝ) ∈ U then Ωᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx]
  rw [hpre]
  have h1 : IsOpen (Ω ∩ g ⁻¹' U) := by
    rw [continuousOn_open_iff hΩ] at hg
    exact hg U hU
  split_ifs
  · exact h1.measurableSet.union hΩ.measurableSet.compl
  · simpa using h1.measurableSet

private lemma hasDerivAt_expFamilyPDFReal_shift {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (x : 𝒳) (j : Fin q) {θ : Fin q → ℝ} {Δ : ℝ}
    (hmem : θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ) ∈ Ω) :
    HasDerivAt (fun t : ℝ ↦ expFamilyPDFReal μ a T (θ + t • (Pi.single j (1 : ℝ) : Fin q → ℝ)) x)
      ((T x j - expFamilyMeanParam μ a T (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) j) *
        expFamilyPDFReal μ a T (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) x) Δ := by
  let e : Fin q → ℝ := Pi.single j (1 : ℝ)
  let θ' : Fin q → ℝ := θ + Δ • e
  have hupd : ∀ t : ℝ, θ + t • e = Function.update θ' j (θ j + t) := by
    intro t
    ext m
    by_cases hm : m = j
    · subst hm; simp [θ', e, Function.update_self]
    · simp [θ', e, hm]
  have hA : HasDerivAt (fun t : ℝ ↦ logPartition μ a T (θ + t • e))
      (expFamilyMeanParam μ a T θ' j) Δ := by
    have hpd : HasDerivAt (fun t ↦ logPartition μ a T (Function.update θ' j t))
        (expFamilyMeanParam μ a T θ' j) (θ' j) :=
      partialDeriv_logPartition_eq_meanParam ha_meas ha_nn hT hΩ hΩ_sub hmem j
    have hlin : HasDerivAt (fun t : ℝ ↦ θ j + t) 1 Δ := by
      simpa using (hasDerivAt_id Δ).const_add (θ j)
    have hval : θ j + Δ = θ' j := by simp [θ', e]
    rw [← hval] at hpd
    have hcomp := hpd.comp Δ hlin
    simp only [mul_one] at hcomp
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]
      rw [hupd t])
  have hlinSum : HasDerivAt
      (fun t : ℝ ↦ ∑ m : Fin q, (θ + t • e) m * T x m)
      (T x j) Δ := by
    have hsum_eq : (fun t : ℝ ↦ ∑ m : Fin q, (θ + t • e) m * T x m) =
        fun t : ℝ ↦ (∑ m : Fin q, θ m * T x m) + t * T x j := by
      funext t
      have hterm : ∀ m : Fin q, (θ + t • e) m * T x m =
          θ m * T x m + (if m = j then t * T x j else 0) := by
        intro m
        by_cases hm : m = j
        · subst hm; simp [e]; ring
        · simp [e, hm]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    rw [hsum_eq]
    simpa using ((hasDerivAt_id Δ).mul_const (T x j)).const_add (∑ m : Fin q, θ m * T x m)
  have hexp := (hlinSum.sub hA).exp.const_mul (a x)
  have hpdf_eq : (fun t : ℝ ↦ expFamilyPDFReal μ a T (θ + t • e) x) =
      fun t : ℝ ↦ a x * Real.exp ((∑ m : Fin q, (θ + t • e) m * T x m) -
        logPartition μ a T (θ + t • e)) := by
    funext t
    rw [expFamilyPDFReal_apply]
  change HasDerivAt (fun t : ℝ ↦ expFamilyPDFReal μ a T (θ + t • e) x)
    ((T x j - expFamilyMeanParam μ a T θ' j) * expFamilyPDFReal μ a T θ' x) Δ
  rw [hpdf_eq]
  refine hexp.congr_deriv ?_
  dsimp only [Pi.sub_apply]
  rw [expFamilyPDFReal_apply]
  ring

private lemma continuousOn_logPartition {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) :
    ContinuousOn (logPartition μ a T) Ω :=
  fun _ hη ↦
    (hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη).continuousAt.continuousWithinAt

private lemma continuousOn_expFamilyMeanParam {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (j : Fin q) :
    ContinuousOn (fun η ↦ expFamilyMeanParam μ a T η j) Ω :=
  fun _ hη ↦
    (hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη j).continuousAt.continuousWithinAt

private lemma continuousOn_expFamilyPDFReal_param {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (x : 𝒳) :
    ContinuousOn (fun η ↦ expFamilyPDFReal μ a T η x) Ω := by
  have hlin : ContinuousOn (fun η : Fin q → ℝ ↦ ∑ m : Fin q, η m * T x m) Ω :=
    (by fun_prop : Continuous fun η : Fin q → ℝ ↦ ∑ m : Fin q, η m * T x m).continuousOn
  have hlog : ContinuousOn (logPartition μ a T) Ω :=
    continuousOn_logPartition ha_meas ha_nn hT hΩ hΩ_sub
  have hexp : ContinuousOn (fun η : Fin q → ℝ ↦
      a x * Real.exp ((∑ m : Fin q, η m * T x m) - logPartition μ a T η)) Ω :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hlin.sub hlog))
  exact hexp.congr fun η _ ↦ expFamilyPDFReal_apply μ a T η x

private lemma expfam_sum_posterior_eq_sum_stat {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    {q : ℕ} {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {y : ι → 𝒳} {G : ProbabilityMeasure (Fin q → ℝ)}
    (hG_supp : (G : Measure (Fin q → ℝ)) Ωᶜ = 0)
    (hf_int : ∀ i, Integrable (fun θ ↦ expFamilyPDFReal μ a T θ (y i)) (G : Measure (Fin q → ℝ)))
    (hf_pos : ∀ i, 0 < mixingDensity (fun x θ ↦ expFamilyPDFReal μ a T θ x) G (y i))
    (hG : ∀ H : ProbabilityMeasure (Fin q → ℝ), (H : Measure (Fin q → ℝ)) Ωᶜ = 0 →
      mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y H ≤
        mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y G)
    (j : Fin q)
    (hηf_int : ∀ i, Integrable
      (fun θ ↦ expFamilyMeanParam μ a T θ j * expFamilyPDFReal μ a T θ (y i))
      (G : Measure (Fin q → ℝ))) :
    ∑ i, T (y i) j =
      ∑ i, mixturePosteriorMean (fun x θ ↦ expFamilyPDFReal μ a T θ x) G
        (fun θ ↦ expFamilyMeanParam μ a T θ j) (y i) := by
  classical
  let f : 𝒳 → (Fin q → ℝ) → ℝ := fun x θ ↦ expFamilyPDFReal μ a T θ x
  let K : ℕ → Set (Fin q → ℝ) := fun k ↦
    if Ω = Set.univ then Metric.closedBall 0 (k : ℝ)
    else Metric.closedBall 0 (k : ℝ) ∩ {θ | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist θ Ωᶜ}
  have hK_compact : ∀ k, IsCompact (K k) := fun k ↦ by
    dsimp only [K]
    split_ifs
    · exact isCompact_closedBall 0 (k : ℝ)
    · exact (isCompact_closedBall 0 (k : ℝ)).inter_right
        (isClosed_Ici.preimage (Metric.continuous_infDist_pt Ωᶜ))
  have hK_meas : ∀ k, MeasurableSet (K k) := fun k ↦ (hK_compact k).measurableSet
  have hK_ball_sub : ∀ k, ∀ θ ∈ K k,
      Metric.closedBall θ ((((k : ℝ) + 1)⁻¹) / 2) ⊆ Ω := fun k θ hθ θ' hθ' ↦ by
    dsimp only [K] at hθ
    split_ifs at hθ with huniv
    · rw [huniv]; exact Set.mem_univ θ'
    · by_contra hnot
      have hle1 : Metric.infDist θ Ωᶜ ≤ dist θ θ' := Metric.infDist_le_dist_of_mem hnot
      have hle2 : dist θ θ' ≤ (((k : ℝ) + 1)⁻¹) / 2 := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hθ'
      have hle3 : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist θ Ωᶜ := hθ.2
      have hpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hK_ev : ∀ θ ∈ Ω, ∀ᶠ k in atTop, θ ∈ K k := fun θ hθ ↦ by
    by_cases huniv : Ω = Set.univ
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖θ‖⌉₊] with k hk
      dsimp only [K]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd huniv h, Metric.mem_closedBall, dist_zero_right]
      exact (Nat.le_ceil ‖θ‖).trans (Nat.cast_le.mpr hk)
    · have hne : Ωᶜ.Nonempty := Set.nonempty_compl.mpr huniv
      have hdist_pos : 0 < Metric.infDist θ Ωᶜ :=
        (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hθ)
      filter_upwards [Filter.eventually_ge_atTop (max ⌈‖θ‖⌉₊ ⌈(Metric.infDist θ Ωᶜ)⁻¹⌉₊)]
        with k hk
      have hk1 : ⌈‖θ‖⌉₊ ≤ k := (le_max_left _ _).trans hk
      have hk2 : ⌈(Metric.infDist θ Ωᶜ)⁻¹⌉₊ ≤ k := (le_max_right _ _).trans hk
      dsimp only [K]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huniv]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖θ‖).trans (Nat.cast_le.mpr hk1)
      · have hle : (Metric.infDist θ Ωᶜ)⁻¹ ≤ (k : ℝ) + 1 := by
          have := (Nat.le_ceil (Metric.infDist θ Ωᶜ)⁻¹).trans (Nat.cast_le.mpr hk2)
          linarith
        exact (inv_le_comm₀ (by positivity) hdist_pos).mpr hle
  have hG_ae_mem : ∀ᵐ θ ∂(G : Measure (Fin q → ℝ)), θ ∈ Ω :=
    mem_ae_iff.mpr hG_supp
  have hf_ind_meas : ∀ i, Measurable (Ω.indicator (f (y i))) := fun i ↦
    measurable_indicator_of_continuousOn_open hΩ
      (continuousOn_expFamilyPDFReal_param ha_meas ha_nn hT hΩ hΩ_sub (y i))
  have hG_log : ∀ H : ProbabilityMeasure (Fin q → ℝ), (H : Measure (Fin q → ℝ)) Ωᶜ = 0 →
      (∀ i, 0 < mixingDensity f H (y i)) →
      mixtureLogLikelihood f y H ≤ mixtureLogLikelihood f y G := fun H hH_supp hH_pos ↦ by
    have hlik : mixtureLikelihood f y H ≤ mixtureLikelihood f y G := hG H hH_supp
    have hposH : 0 < mixtureLikelihood f y H := Finset.prod_pos fun i _ ↦ hH_pos i
    rw [mixtureLogLikelihood_def, mixtureLogLikelihood_def,
      ← Real.log_prod fun i _ ↦ (hH_pos i).ne', ← Real.log_prod fun i _ ↦ (hf_pos i).ne']
    exact Real.log_le_log hposH hlik
  have hstep : ∀ k : ℕ,
      ∑ i, (∫ θ, (K k).indicator
        (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) θ
        ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i) = 0 := by
    intro k
    let r : ℝ := (((k : ℝ) + 1)⁻¹) / 2
    have hr_pos : 0 < r := by positivity
    let L : Set (Fin q → ℝ) := K k + Metric.closedBall (0 : Fin q → ℝ) r
    have hL_compact : IsCompact L := (hK_compact k).add (isCompact_closedBall (0 : Fin q → ℝ) r)
    have hL_sub : L ⊆ Ω := by
      rintro η ⟨θ, hθ, v, hv, rfl⟩
      apply hK_ball_sub k θ hθ
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    let shift : ℝ → (Fin q → ℝ) → (Fin q → ℝ) := fun Δ θ ↦
      if θ ∈ K k then θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ) else θ
    have hshift_meas : ∀ Δ, Measurable (shift Δ) := fun Δ ↦
      Measurable.ite (hK_meas k) (measurable_id.add measurable_const) measurable_id
    have hshift_mem_L : ∀ Δ, |Δ| ≤ r → ∀ θ ∈ K k,
        θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ) ∈ L :=
      fun Δ hΔ θ hθ ↦ by
        refine ⟨θ, hθ, Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ), ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, Pi.norm_single,
          norm_one, mul_one]
        exact hΔ
    have hshift_maps_Ω : ∀ Δ, |Δ| ≤ r → ∀ θ ∈ Ω, shift Δ θ ∈ Ω := fun Δ hΔ θ hθ ↦ by
      dsimp only [shift]
      split_ifs with hmem
      · exact hL_sub (hshift_mem_L Δ hΔ θ hmem)
      · exact hθ
    let g : ι → ℝ → ℝ := fun i Δ ↦ ∫ θ, f (y i) (shift Δ θ) ∂(G : Measure (Fin q → ℝ))
    have hg_eq_mix : ∀ Δ, |Δ| ≤ r → ∀ i,
        g i Δ = mixingDensity f (G.map (shift Δ)) (y i) := fun Δ hΔ i ↦ by
      rw [mixingDensity_apply, ProbabilityMeasure.toMeasure_map]
      have hmap_ae : ∀ᵐ η ∂((G : Measure (Fin q → ℝ)).map (shift Δ)), η ∈ Ω :=
        mem_ae_iff.mpr (by
          change ((G : Measure (Fin q → ℝ)).map (shift Δ)) Ωᶜ = 0
          rw [Measure.map_apply (hshift_meas Δ) hΩ.measurableSet.compl]
          have hsub : shift Δ ⁻¹' Ωᶜ ⊆ Ωᶜ := fun θ hθ hΩθ ↦ hθ (hshift_maps_Ω Δ hΔ θ hΩθ)
          exact measure_mono_null hsub hG_supp)
      have hmeas_map : AEStronglyMeasurable (f (y i))
          ((G : Measure (Fin q → ℝ)).map (shift Δ)) :=
        (hf_ind_meas i).aestronglyMeasurable.congr
          (hmap_ae.mono fun η hη ↦ Set.indicator_of_mem hη _)
      exact (integral_map (hshift_meas Δ).aemeasurable hmeas_map).symm
    have hg0 : ∀ i, g i 0 = mixingDensity f G (y i) := fun i ↦ by
      have h0 : shift 0 = id := by funext θ; simp [shift]
      simp [g, h0, mixingDensity_apply]
    have hg_deriv : ∀ i, HasDerivAt (g i)
        (∫ θ, (K k).indicator
          (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) θ
          ∂(G : Measure (Fin q → ℝ))) 0 := by
      intro i
      let F : ℝ → (Fin q → ℝ) → ℝ := fun Δ θ ↦ f (y i) (shift Δ θ)
      let F' : ℝ → (Fin q → ℝ) → ℝ := fun Δ θ ↦
        (K k).indicator (fun θ ↦
          (T (y i) j - expFamilyMeanParam μ a T
              (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) j) *
            f (y i) (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ))) θ
      have hφ_cont : ContinuousOn
          (fun η : Fin q → ℝ ↦ (T (y i) j - expFamilyMeanParam μ a T η j) * f (y i) η) L :=
        ((continuousOn_const.sub
            (continuousOn_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub j)).mul
          (continuousOn_expFamilyPDFReal_param ha_meas ha_nn hT hΩ hΩ_sub (y i))).mono hL_sub
      obtain ⟨C, hC⟩ := hL_compact.exists_bound_of_continuousOn hφ_cont
      let B : ℝ := max C 0
      have hB_nn : 0 ≤ B := le_max_right C 0
      have hF_meas : ∀ᶠ Δ in 𝓝 (0 : ℝ),
          AEStronglyMeasurable (F Δ) (G : Measure (Fin q → ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with Δ hΔ
        have hΔle : |Δ| ≤ r := le_of_lt (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hΔ)
        exact ((hf_ind_meas i).comp (hshift_meas Δ)).aestronglyMeasurable.congr
          (hG_ae_mem.mono fun θ hθ ↦ Set.indicator_of_mem (hshift_maps_Ω Δ hΔle θ hθ) _)
      have hF_int0 : Integrable (F 0) (G : Measure (Fin q → ℝ)) := by
        have h0 : F 0 = f (y i) := by funext θ; simp [F, shift]
        rw [h0]
        exact hf_int i
      have hF'_meas : AEStronglyMeasurable (F' 0) (G : Measure (Fin q → ℝ)) := by
        have hcont0 : ContinuousOn
            (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) Ω :=
          (continuousOn_const.sub
            (continuousOn_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub j)).mul
          (continuousOn_expFamilyPDFReal_param ha_meas ha_nn hT hΩ hΩ_sub (y i))
        have hind0 : F' 0 = (K k).indicator (Ω.indicator
            (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ)) := by
          funext θ
          by_cases hθ : θ ∈ K k
          · have hθΩ : θ ∈ Ω := hK_ball_sub k θ hθ (Metric.mem_closedBall_self hr_pos.le)
            simp [F', Set.indicator_of_mem hθ, Set.indicator_of_mem hθΩ]
          · simp [F', Set.indicator_of_notMem hθ]
        rw [hind0]
        exact ((measurable_indicator_of_continuousOn_open hΩ hcont0).indicator
          (hK_meas k)).aestronglyMeasurable
      have h_bound : ∀ᵐ θ ∂(G : Measure (Fin q → ℝ)), ∀ Δ ∈ Metric.ball (0 : ℝ) r,
          ‖F' Δ θ‖ ≤ B := by
        refine ae_of_all _ fun θ Δ hΔ ↦ ?_
        have hΔle : |Δ| ≤ r := le_of_lt (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hΔ)
        by_cases hθ : θ ∈ K k
        · rw [show F' Δ θ = (T (y i) j -
              expFamilyMeanParam μ a T (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) j) *
              f (y i) (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) by
                simp [F', Set.indicator_of_mem hθ]]
          exact (hC _ (hshift_mem_L Δ hΔle θ hθ)).trans (le_max_left C 0)
        · simp [F', Set.indicator_of_notMem hθ, hB_nn]
      have h_diff : ∀ᵐ θ ∂(G : Measure (Fin q → ℝ)), ∀ Δ ∈ Metric.ball (0 : ℝ) r,
          HasDerivAt (fun t ↦ F t θ) (F' Δ θ) Δ := by
        refine ae_of_all _ fun θ Δ hΔ ↦ ?_
        have hΔle : |Δ| ≤ r := le_of_lt (by
          simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hΔ)
        by_cases hθ : θ ∈ K k
        · have hmem : θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ) ∈ Ω :=
            hL_sub (hshift_mem_L Δ hΔle θ hθ)
          have hfeq : (fun t ↦ F t θ) =
              fun t ↦ expFamilyPDFReal μ a T (θ + t • (Pi.single j (1 : ℝ) : Fin q → ℝ)) (y i) := by
            funext t; simp [F, f, shift, hθ]
          rw [hfeq, show F' Δ θ = (T (y i) j -
              expFamilyMeanParam μ a T (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) j) *
              expFamilyPDFReal μ a T (θ + Δ • (Pi.single j (1 : ℝ) : Fin q → ℝ)) (y i) by
                simp [F', f, Set.indicator_of_mem hθ]]
          exact hasDerivAt_expFamilyPDFReal_shift ha_meas ha_nn hT hΩ hΩ_sub (y i) j hmem
        · have hfeq : (fun t ↦ F t θ) = fun _ ↦ f (y i) θ := by
            funext t; simp [F, shift, hθ]
          rw [hfeq, show F' Δ θ = 0 by simp [F', Set.indicator_of_notMem hθ]]
          exact hasDerivAt_const Δ (f (y i) θ)
      have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds (0 : ℝ) hr_pos) hF_meas hF_int0 hF'_meas
        h_bound (integrable_const B) h_diff).2
      simpa [F', g] using hres
    let Lfun : ℝ → ℝ := fun Δ ↦ ∑ i, Real.log (g i Δ)
    have hLfun_deriv : HasDerivAt Lfun
        (∑ i, (∫ θ, (K k).indicator
          (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) θ
          ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i)) 0 := by
      have hsum : HasDerivAt (∑ i : ι, fun Δ : ℝ ↦ Real.log (g i Δ))
          (∑ i, (∫ θ, (K k).indicator
            (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) θ
            ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i)) 0 :=
        HasDerivAt.sum fun i _ ↦ by
          simpa [hg0 i] using (hg_deriv i).log (by rw [hg0 i]; exact (hf_pos i).ne')
      have hfeq : (∑ i : ι, fun Δ : ℝ ↦ Real.log (g i Δ)) = Lfun := by
        ext Δ; simp [Lfun]
      rwa [hfeq] at hsum
    have hnhds_pos : ∀ᶠ Δ : ℝ in 𝓝 0, ∀ i : ι, 0 < g i Δ := by
      rw [eventually_all]
      intro i
      exact (hg_deriv i).continuousAt.tendsto.eventually
        (Ioi_mem_nhds (by rw [hg0 i]; exact hf_pos i))
    have hloc : IsLocalMax Lfun 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos, hnhds_pos] with Δ hΔ hpos
      have hΔle : |Δ| ≤ r := le_of_lt (by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hΔ)
      have hpos' : ∀ i, 0 < mixingDensity f (G.map (shift Δ)) (y i) := fun i ↦ by
        rw [← hg_eq_mix Δ hΔle i]; exact hpos i
      have hLΔ : Lfun Δ = mixtureLogLikelihood f y (G.map (shift Δ)) := by
        simp [Lfun, mixtureLogLikelihood_def, hg_eq_mix Δ hΔle]
      have hL0 : Lfun 0 = mixtureLogLikelihood f y G := by
        simp [Lfun, mixtureLogLikelihood_def, hg0]
      have hmap_supp : ((G.map (shift Δ) : ProbabilityMeasure (Fin q → ℝ)) :
          Measure (Fin q → ℝ)) Ωᶜ = 0 := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (hshift_meas Δ) hΩ.measurableSet.compl]
        have hsub : shift Δ ⁻¹' Ωᶜ ⊆ Ωᶜ := fun θ hθ hΩθ ↦ hθ (hshift_maps_Ω Δ hΔle θ hΩθ)
        exact measure_mono_null hsub hG_supp
      rw [hLΔ, hL0]
      exact hG_log (G.map (shift Δ)) hmap_supp hpos'
    exact hloc.hasDerivAt_eq_zero hLfun_deriv
  have htend : Tendsto
      (fun k : ℕ ↦ ∑ i, (∫ θ, (K k).indicator
        (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) θ
        ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i))
      atTop
      (𝓝 (∑ i, (∫ θ, (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ
        ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i))) := by
    refine tendsto_finset_sum' fun i _ ↦ ?_
    have hint_i : Integrable
        (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ)
        (G : Measure (Fin q → ℝ)) := by
      have heq : (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) =
          fun θ ↦ T (y i) j * f (y i) θ - expFamilyMeanParam μ a T θ j * f (y i) θ := by
        funext θ; ring
      rw [heq]
      exact ((hf_int i).const_mul (T (y i) j)).sub (hηf_int i)
    refine (tendsto_integral_of_dominated_convergence
      (fun θ ↦ ‖(T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ‖)
      (fun k ↦ hint_i.aestronglyMeasurable.indicator (hK_meas k))
      hint_i.norm
      (fun k ↦ ae_of_all _ fun θ ↦ norm_indicator_le_norm_self _ θ)
      (hG_ae_mem.mono fun θ hθ ↦
        tendsto_const_nhds.congr' ((hK_ev θ hθ).mono fun k hk ↦
          (Set.indicator_of_mem hk _).symm))).div_const _
  have hzero : ∑ i, (∫ θ, (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ
      ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i) = 0 :=
    tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (hstep k).symm)
  have hterm : ∀ i,
      (∫ θ, (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ
        ∂(G : Measure (Fin q → ℝ))) / mixingDensity f G (y i) =
      T (y i) j - mixturePosteriorMean f G (fun θ ↦ expFamilyMeanParam μ a T θ j) (y i) := by
    intro i
    have heq : (fun θ ↦ (T (y i) j - expFamilyMeanParam μ a T θ j) * f (y i) θ) =
        fun θ ↦ T (y i) j * f (y i) θ - expFamilyMeanParam μ a T θ j * f (y i) θ := by
      funext θ; ring
    rw [heq, integral_sub ((hf_int i).const_mul _) (hηf_int i), integral_const_mul, sub_div,
      show (∫ θ, f (y i) θ ∂(G : Measure (Fin q → ℝ))) = mixingDensity f G (y i) from rfl,
      mul_div_cancel_right₀ _ (hf_pos i).ne', mixturePosteriorMean_apply]
  have hsub : (∑ i, T (y i) j) -
      ∑ i, mixturePosteriorMean f G (fun θ ↦ expFamilyMeanParam μ a T θ j) (y i) = 0 := by
    simp only [hterm, Finset.sum_sub_distrib] at hzero
    exact hzero
  linarith

/-- **Theorem 3 (General $q$-dimensional exponential family)**: For an
exponential family with canonical density `expFamilyPDFReal μ a T` on `Ω ⊆ naturalParamDomain`,
if $G$ is a GMLE over mixing distributions supported on `Ω` that is supported on `interior Ω`
and the $j$-th mean parameter $\eta_j(\theta) = E_\theta[T(Y)_j]$ satisfies the natural
integrability conditions, then
$$n E_G[\eta_j(\theta)] = \sum_{i=1}^n T(Y_i)_j.$$ -/
theorem theorem_expfam_multi {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳] {q : ℕ}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {y : ι → 𝒳} {G : ProbabilityMeasure (Fin q → ℝ)}
    (hG_supp : (G : Measure (Fin q → ℝ)) (interior Ω)ᶜ = 0)
    (hf_int : ∀ i, Integrable (fun θ ↦ expFamilyPDFReal μ a T θ (y i)) (G : Measure (Fin q → ℝ)))
    (hf_pos : ∀ i, 0 < mixingDensity (fun x θ ↦ expFamilyPDFReal μ a T θ x) G (y i))
    (hG : ∀ H : ProbabilityMeasure (Fin q → ℝ), (H : Measure (Fin q → ℝ)) Ωᶜ = 0 →
      mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y H ≤
        mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y G)
    (j : Fin q)
    (hη_int : Integrable (fun θ ↦ expFamilyMeanParam μ a T θ j) (G : Measure (Fin q → ℝ)))
    (hηf_int : ∀ i, Integrable
      (fun θ ↦ expFamilyMeanParam μ a T θ j * expFamilyPDFReal μ a T θ (y i))
      (G : Measure (Fin q → ℝ))) :
    (Fintype.card ι : ℝ) * etaFunctional (fun θ ↦ expFamilyMeanParam μ a T θ j) G =
      ∑ i, T (y i) j := by
  have hsub_int : interior Ω ⊆ naturalParamDomain μ a T := interior_subset.trans hΩ_sub
  have hG_int : ∀ H : ProbabilityMeasure (Fin q → ℝ), (H : Measure (Fin q → ℝ)) (interior Ω)ᶜ = 0 →
      mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y H ≤
        mixtureLikelihood (fun x θ ↦ expFamilyPDFReal μ a T θ x) y G := fun H hH ↦
    hG H (measure_mono_null (Set.compl_subset_compl.mpr interior_subset) hH)
  have hsum := expfam_sum_posterior_eq_sum_stat ha_meas ha_nn hT isOpen_interior hsub_int
    hG_supp hf_int hf_pos hG_int j hηf_int
  let ηind : (Fin q → ℝ) → ℝ := (interior Ω).indicator (fun θ ↦ expFamilyMeanParam μ a T θ j)
  have hηind_meas : Measurable ηind :=
    measurable_indicator_of_continuousOn_open isOpen_interior
      (continuousOn_expFamilyMeanParam ha_meas ha_nn hT isOpen_interior hsub_int j)
  have hf_ind_meas : ∀ i, Measurable ((interior Ω).indicator
      (fun θ ↦ expFamilyPDFReal μ a T θ (y i))) := fun i ↦
    measurable_indicator_of_continuousOn_open isOpen_interior
      (continuousOn_expFamilyPDFReal_param ha_meas ha_nn hT isOpen_interior hsub_int (y i))
  have hae : ∀ᵐ θ ∂(G : Measure (Fin q → ℝ)), θ ∈ interior Ω := mem_ae_iff.mpr hG_supp
  have hη_ae : ηind =ᵐ[(G : Measure (Fin q → ℝ))] fun θ ↦ expFamilyMeanParam μ a T θ j :=
    hae.mono fun θ hθ ↦ Set.indicator_of_mem hθ _
  have hηind_int : Integrable ηind (G : Measure (Fin q → ℝ)) := hη_int.congr hη_ae.symm
  have hηindf_int : ∀ i,
      Integrable (fun θ ↦ ηind θ * expFamilyPDFReal μ a T θ (y i))
        (G : Measure (Fin q → ℝ)) := fun i ↦
    (hηf_int i).congr (hη_ae.symm.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  have hagree := sum_agreement_of_integrable_on isOpen_interior.measurableSet hG_supp
    (fun i θ ↦ expFamilyPDFReal_nonneg μ T θ (ha_nn (y i))) hf_ind_meas hf_int hf_pos hG_int
    hηind_meas hηind_int hηindf_int
  have heta_eq : etaFunctional ηind G =
      etaFunctional (fun θ ↦ expFamilyMeanParam μ a T θ j) G := by
    rw [etaFunctional_apply, etaFunctional_apply, integral_congr_ae hη_ae]
  have hpost_eq : ∀ i,
      mixturePosteriorMean (fun x θ ↦ expFamilyPDFReal μ a T θ x) G ηind (y i) =
      mixturePosteriorMean (fun x θ ↦ expFamilyPDFReal μ a T θ x) G
        (fun θ ↦ expFamilyMeanParam μ a T θ j) (y i) := fun i ↦ by
    rw [mixturePosteriorMean_apply, mixturePosteriorMean_apply]
    congr 1
    exact integral_congr_ae (hη_ae.mono fun θ hθ ↦ by dsimp only at hθ ⊢; rw [hθ])
  rw [← heta_eq, hagree, hsum]
  exact Finset.sum_congr rfl fun i _ ↦ hpost_eq i

/-- **Theorem 3 (One-dimensional canonical statement)**:
Suppose the density of $Y$ with respect to a dominating measure $\mu$ on $\mathbb{R}$ is
$f_\theta(y) = \exp(\theta y - \psi(\theta))$ for $\theta \in \Omega$, where
$\psi(\theta) = \log \int \exp(\theta y)\, d\mu(y)$ and $\eta(\theta) = E_\theta[Y]$.
If $G$ is a GMLE over mixing distributions supported on $\Omega$ that is supported on the interior
of $\Omega$, then
$$n E_G[\eta(\theta)] = \sum_{i=1}^n Y_i.$$ -/
theorem theorem_expfam {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    {Ω : Set ℝ}
    (hΩ_sub : ∀ θ ∈ Ω,
      (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain μ (fun _ ↦ (1 : ℝ)) (fun (y : ℝ) (_ : Fin 1) ↦ y))
    {y : ι → ℝ} {G : ProbabilityMeasure ℝ}
    (hG_supp : (G : Measure ℝ) (interior Ω)ᶜ = 0)
    (hf_int : ∀ i, Integrable
      (fun θ : ℝ ↦ Real.exp (θ * y i -
        logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)))
      (G : Measure ℝ))
    (hf_pos : ∀ i, 0 < mixingDensity
      (fun x θ : ℝ ↦ Real.exp (θ * x -
        logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)))
      G (y i))
    (hG : ∀ H : ProbabilityMeasure ℝ, (H : Measure ℝ) Ωᶜ = 0 →
      mixtureLikelihood
        (fun x θ : ℝ ↦ Real.exp (θ * x -
          logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)))
        y H ≤
      mixtureLikelihood
        (fun x θ : ℝ ↦ Real.exp (θ * x -
          logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)))
        y G)
    (hη_int : Integrable
      (fun θ : ℝ ↦ ∫ x, x ∂expFamilyMeasure μ (fun _ ↦ (1 : ℝ))
        (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ))
      (G : Measure ℝ))
    (hηf_int : ∀ i, Integrable
      (fun θ : ℝ ↦
        (∫ x, x ∂expFamilyMeasure μ (fun _ ↦ (1 : ℝ))
          (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)) *
        Real.exp (θ * y i -
          logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)))
      (G : Measure ℝ)) :
    (Fintype.card ι : ℝ) *
      etaFunctional
        (fun θ : ℝ ↦ ∫ x, x ∂expFamilyMeasure μ (fun _ ↦ (1 : ℝ))
          (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ))
        G =
      ∑ i, y i := by
  let a : ℝ → ℝ := fun _ ↦ 1
  let T : ℝ → Fin 1 → ℝ := fun x _ ↦ x
  let f1 : ℝ → ℝ → ℝ := fun x θ ↦ Real.exp (θ * x - logPartition μ a T (fun _ ↦ θ))
  let f : ℝ → (Fin 1 → ℝ) → ℝ := fun x v ↦ expFamilyPDFReal μ a T v x
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he_apply : ∀ v : Fin 1 → ℝ, e v = v 0 := fun _ ↦ rfl
  have he_symm_apply : ∀ θ : ℝ, e.symm θ = fun _ : Fin 1 ↦ θ := fun _ ↦ rfl
  have hf_eq : ∀ x v, f x v = f1 x (e v) := fun x v ↦ by
    simp only [f, f1, expFamilyPDFReal_apply, a, T, one_mul, Fin.sum_univ_one, he_apply]
    have hv : (fun _ : Fin 1 ↦ v 0) = v := by ext j; rw [Fin.eq_zero j]
    rw [hv]
  have hη_eq : ∀ v, expFamilyMeanParam μ a T v 0 =
      ∫ x, x ∂expFamilyMeasure μ a T (fun _ : Fin 1 ↦ e v) := fun v ↦ by
    rw [expFamilyMeanParam_apply]
    have hv : (fun _ : Fin 1 ↦ e v) = v := by ext j; rw [Fin.eq_zero j]; rfl
    rw [hv]
  let Ω1 : Set (Fin 1 → ℝ) := e ⁻¹' Ω
  have hΩ1_sub : Ω1 ⊆ naturalParamDomain μ a T := fun v hv ↦ by
    have h := hΩ_sub (e v) hv
    have hv' : (fun _ : Fin 1 ↦ e v) = v := by ext j; rw [Fin.eq_zero j]; rfl
    rwa [hv'] at h
  let G1 : ProbabilityMeasure (Fin 1 → ℝ) := G.map e.symm
  have hint_eq : interior Ω1 = e ⁻¹' interior Ω :=
    ((Homeomorph.funUnique (Fin 1) ℝ).preimage_interior Ω).symm
  have hG1_supp : (G1 : Measure (Fin 1 → ℝ)) (interior Ω1)ᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply e.symm.measurable
      isOpen_interior.measurableSet.compl, hint_eq]
    exact hG_supp
  have hint_map : ∀ (φ : ℝ → ℝ), Integrable φ (G : Measure ℝ) →
      Integrable (fun v ↦ φ (e v)) (G1 : Measure (Fin 1 → ℝ)) := fun φ hφ ↦ by
    rw [ProbabilityMeasure.toMeasure_map]
    have hmeas : AEStronglyMeasurable (fun v ↦ φ (e v)) ((G : Measure ℝ).map e.symm) := by
      have hmap_id : ((G : Measure ℝ).map e.symm).map e = (G : Measure ℝ) := by
        rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
      have hφ' : AEStronglyMeasurable φ (((G : Measure ℝ).map e.symm).map e) := by
        rw [hmap_id]; exact hφ.aestronglyMeasurable
      exact hφ'.comp_measurable e.measurable
    exact (integrable_map_measure hmeas e.symm.measurable.aemeasurable).mpr hφ
  have hmix_eq : ∀ H : ProbabilityMeasure (Fin 1 → ℝ), ∀ i,
      mixingDensity f H (y i) = mixingDensity f1 (H.map e) (y i) := fun H i ↦ by
    rw [mixingDensity_apply, mixingDensity_apply, ProbabilityMeasure.toMeasure_map,
      integral_map_equiv e (f1 (y i))]
    congr 1
    funext v
    exact hf_eq (y i) v
  have hG1_map_e : G1.map e = G := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hG1_mix : ∀ i, mixingDensity f G1 (y i) = mixingDensity f1 G (y i) := fun i ↦ by
    rw [hmix_eq G1 i, hG1_map_e]
  have hG1_gmle : ∀ H : ProbabilityMeasure (Fin 1 → ℝ), (H : Measure (Fin 1 → ℝ)) Ω1ᶜ = 0 →
      mixtureLikelihood f y H ≤ mixtureLikelihood f y G1 := fun H hH_supp ↦ by
    have h1 : mixtureLikelihood f y H = mixtureLikelihood f1 y (H.map e) := by
      simp only [mixtureLikelihood_def, hmix_eq H]
    have h2 : mixtureLikelihood f y G1 = mixtureLikelihood f1 y G := by
      simp only [mixtureLikelihood_def, hG1_mix]
    have hH_map_supp : ((H.map e : ProbabilityMeasure ℝ) : Measure ℝ) Ωᶜ = 0 := by
      obtain ⟨U, hU_sub, hU_meas, hU_zero⟩ := exists_measurable_superset_of_null hH_supp
      have hpre_sub : Ωᶜ ⊆ e.symm ⁻¹' U := fun x hx ↦
        hU_sub (show e.symm x ∈ Ω1ᶜ by simpa [Ω1, e.apply_symm_apply] using hx)
      have hzero : ((H.map e : ProbabilityMeasure ℝ) : Measure ℝ) (e.symm ⁻¹' U) = 0 := by
        rw [ProbabilityMeasure.toMeasure_map,
          Measure.map_apply e.measurable (e.symm.measurable hU_meas)]
        have heq : e ⁻¹' (e.symm ⁻¹' U) = U := by ext v; simp
        rw [heq]
        exact hU_zero
      exact measure_mono_null hpre_sub hzero
    rw [h1, h2]
    exact hG (H.map e) hH_map_supp
  have hf1_int : ∀ i, Integrable (f (y i)) (G1 : Measure (Fin 1 → ℝ)) := fun i ↦ by
    have heq : f (y i) = fun v ↦ f1 (y i) (e v) := funext (hf_eq (y i))
    rw [heq]
    exact hint_map _ (hf_int i)
  have hη1_int : Integrable (fun v ↦ expFamilyMeanParam μ a T v 0) (G1 : Measure (Fin 1 → ℝ)) := by
    have heq : (fun v ↦ expFamilyMeanParam μ a T v 0) =
        fun v ↦ ∫ x, x ∂expFamilyMeasure μ a T (fun _ : Fin 1 ↦ e v) := funext hη_eq
    rw [heq]
    exact hint_map _ hη_int
  have hηf1_int : ∀ i, Integrable
      (fun v ↦ expFamilyMeanParam μ a T v 0 * f (y i) v) (G1 : Measure (Fin 1 → ℝ)) := fun i ↦ by
    have heq : (fun v ↦ expFamilyMeanParam μ a T v 0 * f (y i) v) =
        fun v ↦ (∫ x, x ∂expFamilyMeasure μ a T (fun _ : Fin 1 ↦ e v)) * f1 (y i) (e v) := by
      funext v; rw [hη_eq v, hf_eq (y i) v]
    rw [heq]
    exact hint_map _ (hηf_int i)
  have hmulti := theorem_expfam_multi (measurable_const : Measurable a)
    (fun _ ↦ zero_le_one) (Measurable.of_eval fun _ ↦ measurable_id : Measurable T)
    hΩ1_sub hG1_supp hf1_int (fun i ↦ by rw [hG1_mix i]; exact hf_pos i) hG1_gmle 0
    hη1_int hηf1_int
  have heta_eq : etaFunctional (fun v ↦ expFamilyMeanParam μ a T v 0) G1 =
      etaFunctional
        (fun θ : ℝ ↦ ∫ x, x ∂expFamilyMeasure μ a T (fun _ : Fin 1 ↦ θ)) G := by
    rw [etaFunctional_apply, etaFunctional_apply, ProbabilityMeasure.toMeasure_map,
      integral_map_equiv e.symm]
    congr 1
  rw [heta_eq] at hmulti
  simpa [a, T] using hmulti

/-- Concrete non-vacuity witness for Theorem 3 on the one-dimensional Gaussian location
exponential family $N(\theta, 1)$: for a single observation $y_0$, the Dirac distribution
$\delta_{y_0}$ is a genuine GMLE and satisfies $1 \cdot E_{\delta_{y_0}}[\eta(\theta)] = y_0$. -/
theorem theorem_expfam_gaussian_witness (y₀ : ℝ) :
    let y : Fin 1 → ℝ := fun _ ↦ y₀
    let G : ProbabilityMeasure (Fin 1 → ℝ) := diracProba (fun _ ↦ y₀)
    IsGMLE (fun x θ ↦ expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ x) y G ∧
    (Fintype.card (Fin 1) : ℝ) *
      etaFunctional
        (fun θ ↦ expFamilyMeanParam volume gaussianLocCarrier gaussianLocStat θ 0) G =
      ∑ i : Fin 1, gaussianLocStat (y i) 0 := by
  intro y G
  have ha_meas : Measurable gaussianLocCarrier :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have ha_nn : ∀ x, 0 ≤ gaussianLocCarrier x := fun x ↦ by
    rw [gaussianLocCarrier_apply]; positivity
  have hT_meas : Measurable gaussianLocStat :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hpdf_eq : ∀ θ x,
      expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ x =
        gaussianPDFReal (θ 0) 1 x := fun θ x ↦ by
    have hθ : θ ∈ naturalParamDomain volume gaussianLocCarrier gaussianLocStat := by
      rw [naturalParamDomain_gaussianLoc]; exact Set.mem_univ θ
    have hpart : partitionFn volume gaussianLocCarrier gaussianLocStat θ =
        Real.exp (θ 0 ^ 2 / 2) := by
      rw [← Real.exp_log hθ.2, ← logPartition_apply, logPartition_gaussianLoc]
    rw [expFamilyPDFReal_eq_div hθ x, gaussianLoc_expFamilyIntegrand_eq θ x, hpart,
      mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hpdf_le : ∀ θ,
      expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ y₀ ≤
        expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat (fun _ ↦ y₀) y₀ := fun θ ↦ by
    rw [hpdf_eq, hpdf_eq, gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_self, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero]
    have hle : Real.exp (-(y₀ - θ 0) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y₀ - θ 0)])
    have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    nlinarith
  have hGMLE :
      IsGMLE (fun x θ ↦ expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ x) y G := by
    rw [isGMLE_iff]
    intro H
    simp only [mixtureLikelihood_def, Fin.prod_univ_one, y]
    rw [show G = diracProba (fun _ ↦ y₀) from rfl, mixingDensity_dirac]
    have hcont : Continuous
        (fun θ : Fin 1 → ℝ ↦ expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ y₀) := by
      have heq : (fun θ : Fin 1 → ℝ ↦
            expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ y₀) =
          fun θ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y₀ - θ 0) ^ 2 / 2) := by
        funext θ
        rw [hpdf_eq, gaussianPDFReal_def]
        simp
      rw [heq]
      fun_prop
    have hint : Integrable
        (fun θ : Fin 1 → ℝ ↦ expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ y₀)
        (H : Measure (Fin 1 → ℝ)) :=
      (integrable_const _).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_of_nonneg (expFamilyPDFReal_nonneg volume _ θ (ha_nn y₀))]
          exact hpdf_le θ)
    exact mixingDensity_le_of_forall_le hpdf_le hint
  have hpos : ∀ i : Fin 1,
      0 < mixingDensity (fun x θ ↦ expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat θ x)
        G (y i) := fun i ↦ by
    rw [show G = diracProba (fun _ ↦ y₀) from rfl, mixingDensity_dirac, hpdf_eq,
      gaussianPDFReal_def]
    positivity
  have hmean := theorem_expfam_multi ha_meas ha_nn hT_meas
    (Ω := Set.univ) (by rw [naturalParamDomain_gaussianLoc])
    (by simp) (fun _ ↦ integrable_diracProba _ _) hpos (fun H _ ↦ isGMLE_iff.mp hGMLE H) 0
    (integrable_diracProba _ _) (fun _ ↦ integrable_diracProba _ _)
  exact ⟨hGMLE, hmean⟩

/-- Concrete proper-domain non-vacuity witness for Theorem 3 on the one-dimensional Exponential
family with dominating measure $\mu = \mathrm{Leb}|_{(0,\infty)}$ and proper natural parameter
space $\Omega = (-\infty, 0) \subsetneq \mathbb{R}$: for any $y_0 > 0$, the Dirac distribution
$\delta_{-1/y_0}$ is a GMLE over mixing distributions supported on $\Omega$ and satisfies
Theorem 3 directly. -/
theorem theorem_expfam_exponential_witness {y₀ : ℝ} (hy₀ : 0 < y₀) :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let Ω : Set ℝ := Set.Iio (0 : ℝ)
    let f : ℝ → ℝ → ℝ := fun x θ ↦ Real.exp (θ * x -
      logPartition μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ))
    let y : Fin 1 → ℝ := fun _ ↦ y₀
    let G : ProbabilityMeasure ℝ := diracProba (-y₀⁻¹)
    (∀ H : ProbabilityMeasure ℝ, (H : Measure ℝ) Ωᶜ = 0 →
      mixtureLikelihood f y H ≤ mixtureLikelihood f y G) ∧
    (Fintype.card (Fin 1) : ℝ) *
      etaFunctional
        (fun θ : ℝ ↦ ∫ x, x ∂expFamilyMeasure μ (fun _ ↦ (1 : ℝ))
          (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ)) G =
      ∑ i : Fin 1, y i := by
  intro μ Ω f y G
  have hpart : ∀ θ : ℝ, θ < 0 →
      partitionFn μ (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u) (fun _ : Fin 1 ↦ θ) =
        (-θ)⁻¹ := fun θ hθ ↦ by
    rw [partitionFn_apply]
    simp only [expFamilyIntegrand_apply, one_mul, Fin.sum_univ_one]
    change ∫ x in Set.Ioi (0 : ℝ), Real.exp (θ * x) = (-θ)⁻¹
    rw [integral_exp_mul_Ioi hθ 0, mul_zero, Real.exp_zero, div_eq_mul_inv, neg_one_mul,
      neg_inv]
  have hΩ_sub : ∀ θ ∈ Ω,
      (fun _ : Fin 1 ↦ θ) ∈ naturalParamDomain μ (fun _ ↦ (1 : ℝ))
        (fun (u : ℝ) (_ : Fin 1) ↦ u) := fun θ hθ ↦ by
    refine ⟨?_, ?_⟩
    · have heq : expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (fun (u : ℝ) (_ : Fin 1) ↦ u)
          (fun _ : Fin 1 ↦ θ) = fun x ↦ Real.exp (θ * x) := by
        funext x; simp [expFamilyIntegrand_apply]
      rw [heq]
      exact integrableOn_exp_mul_Ioi hθ 0
    · rw [hpart θ hθ]
      exact inv_pos.mpr (neg_pos.mpr hθ)
  have hf_eq : ∀ θ : ℝ, θ < 0 → ∀ x : ℝ, f x θ = (-θ) * Real.exp (θ * x) := fun θ hθ x ↦ by
    dsimp only [f]
    rw [logPartition_apply, hpart θ hθ, Real.log_inv, sub_neg_eq_add, Real.exp_add,
      Real.exp_log (neg_pos.mpr hθ), mul_comm]
  have hθ₀ : -y₀⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hy₀)
  have hf_le : ∀ θ : ℝ, θ < 0 → f y₀ θ ≤ f y₀ (-y₀⁻¹) := fun θ hθ ↦ by
    rw [hf_eq θ hθ y₀, hf_eq (-y₀⁻¹) hθ₀ y₀, neg_neg]
    have hmul : -y₀⁻¹ * y₀ = -1 := by field_simp [hy₀.ne']
    rw [hmul]
    set t : ℝ := (-θ) * y₀
    have ht_pos : 0 < t := mul_pos (neg_pos.mpr hθ) hy₀
    have hle_exp : t ≤ Real.exp (t - 1) := by
      have := Real.add_one_le_exp (t - 1)
      linarith
    have hstep : (-θ) * y₀ * Real.exp (θ * y₀) ≤ Real.exp (-1) := by
      have heq : Real.exp (t - 1) * Real.exp (θ * y₀) = Real.exp (-1) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [t]
        ring
      calc (-θ) * y₀ * Real.exp (θ * y₀)
          = t * Real.exp (θ * y₀) := rfl
        _ ≤ Real.exp (t - 1) * Real.exp (θ * y₀) :=
            mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le
        _ = Real.exp (-1) := heq
    have hmul' : (-θ) * Real.exp (θ * y₀) * y₀ ≤ y₀⁻¹ * Real.exp (-1) * y₀ := by
      have : y₀⁻¹ * Real.exp (-1) * y₀ = Real.exp (-1) := by field_simp [hy₀.ne']
      rw [this]
      linarith
    exact le_of_mul_le_mul_right hmul' hy₀
  have hGMLE : ∀ H : ProbabilityMeasure ℝ, (H : Measure ℝ) Ωᶜ = 0 →
      mixtureLikelihood f y H ≤ mixtureLikelihood f y G := fun H hH_supp ↦ by
    simp only [mixtureLikelihood_def, Fin.prod_univ_one, y]
    rw [show G = diracProba (-y₀⁻¹) from rfl, mixingDensity_dirac, mixingDensity_apply]
    have hae : ∀ᵐ θ ∂(H : Measure ℝ), θ < 0 := mem_ae_iff.mpr hH_supp
    have hcontOn : ContinuousOn (f y₀) Ω := by
      have hcont : Continuous (fun θ : ℝ ↦ (-θ) * Real.exp (θ * y₀)) := by fun_prop
      exact hcont.continuousOn.congr fun θ hθ ↦ hf_eq θ hθ y₀
    have hmeas : AEStronglyMeasurable (f y₀) (H : Measure ℝ) :=
      (measurable_indicator_of_continuousOn_open isOpen_Iio hcontOn).aestronglyMeasurable.congr
        (hae.mono fun θ hθ ↦ Set.indicator_of_mem hθ _)
    have hint : Integrable (f y₀) (H : Measure ℝ) :=
      (integrable_const (f y₀ (-y₀⁻¹))).mono' hmeas (hae.mono fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hf_le θ hθ)
    calc ∫ θ, f y₀ θ ∂(H : Measure ℝ)
        ≤ ∫ _, f y₀ (-y₀⁻¹) ∂(H : Measure ℝ) :=
          integral_mono_ae hint (integrable_const _) (hae.mono fun θ hθ ↦ hf_le θ hθ)
      _ = f y₀ (-y₀⁻¹) := by simp
  have hG_supp : (G : Measure ℝ) (interior Ω)ᶜ = 0 := by
    rw [isOpen_Iio.interior_eq]
    change Measure.dirac (-y₀⁻¹) Ωᶜ = 0
    rw [Measure.dirac_apply' _ isOpen_Iio.measurableSet.compl]
    have hnot : (-y₀⁻¹ : ℝ) ∉ Ωᶜ := fun h ↦ h hθ₀
    rw [Set.indicator_of_notMem hnot]
  have hpos : ∀ i : Fin 1, 0 < mixingDensity f G (y i) := fun i ↦ by
    rw [show G = diracProba (-y₀⁻¹) from rfl, mixingDensity_dirac]
    exact Real.exp_pos _
  have hmean := theorem_expfam hΩ_sub hG_supp (fun _ ↦ integrable_diracProba _ _) hpos hGMLE
    (integrable_diracProba _ _) (fun _ ↦ integrable_diracProba _ _)
  exact ⟨hGMLE, hmean⟩

end TheoremExpFam

/-! ### Section 3.2, Example 2: Bernoulli Mixture Non-Uniqueness vs Unique Mean -/

section ExampleTwo

/-- The two-point mixing distribution
$\hat{G}_1 = \frac{1}{2}\delta_{0.1} + \frac{1}{2}\delta_{0.9}$ on $[0,1]$ in Example 2. -/
noncomputable def exampleTwoG₁ : ProbabilityMeasure I :=
  (diracProba (⟨1 / 10, by norm_num, by norm_num⟩ : I)).convexComb (ENNReal.add_halves 1)
    (diracProba (⟨9 / 10, by norm_num, by norm_num⟩ : I))

private lemma exampleTwoG₁_def :
    exampleTwoG₁ =
      (diracProba (⟨1 / 10, by norm_num, by norm_num⟩ : I)).convexComb (ENNReal.add_halves 1)
        (diracProba (⟨9 / 10, by norm_num, by norm_num⟩ : I)) := by
  rfl

/-- The degenerate mixing distribution $\hat{G}_2 = \delta_{0.5}$ on $[0,1]$ in Example 2. -/
noncomputable def exampleTwoG₂ : ProbabilityMeasure I :=
  diracProba (⟨1 / 2, by norm_num, by norm_num⟩ : I)

private lemma exampleTwoG₂_def :
    exampleTwoG₂ = diracProba (⟨1 / 2, by norm_num, by norm_num⟩ : I) := by
  rfl

/-- Mean parameter $E_{\hat{G}_1}[p] = 1/2$ in Example 2. -/
theorem etaFunctional_exampleTwoG₁ :
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₁ = 1 / 2 := by
  rw [exampleTwoG₁_def,
    etaFunctional_convexComb (ENNReal.add_halves 1) (integrable_diracProba _ _)
      (integrable_diracProba _ _),
    etaFunctional_dirac, etaFunctional_dirac, ennreal_half_toReal]
  norm_num

/-- Mean parameter $E_{\hat{G}_2}[p] = 1/2$ in Example 2. -/
theorem etaFunctional_exampleTwoG₂ :
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₂ = 1 / 2 := by
  rw [exampleTwoG₂_def, etaFunctional_dirac]

/-- The two Bernoulli-mixture GMLEs $\hat{G}_1$ and $\hat{G}_2$ in Example 2 are distinct. -/
theorem exampleTwoG₁_ne_exampleTwoG₂ : exampleTwoG₁ ≠ exampleTwoG₂ := by
  intro h
  let φ : I → ℝ := fun θ ↦ ((θ : ℝ) - 1 / 2) ^ 2
  have h1 : etaFunctional φ exampleTwoG₁ = 4 / 25 := by
    rw [exampleTwoG₁_def,
      etaFunctional_convexComb (ENNReal.add_halves 1) (integrable_diracProba _ _)
        (integrable_diracProba _ _),
      etaFunctional_dirac, etaFunctional_dirac, ennreal_half_toReal]
    simp only [φ]
    norm_num
  have h2 : etaFunctional φ exampleTwoG₂ = 0 := by
    rw [exampleTwoG₂_def, etaFunctional_dirac]
    simp only [φ]
    norm_num
  rw [h] at h1
  linarith

/-- **Example 2**: For any nonempty finite binary sample `y : ι → Bool` with equal counts of
`true` and `false`, both $\hat{G}_1 = \frac{1}{2}\delta_{0.1} + \frac{1}{2}\delta_{0.9}$ and
$\hat{G}_2 = \delta_{0.5}$ are GMLEs for `bernoulliMixtureKernel`, $\hat{G}_1 \neq \hat{G}_2$,
yet their mean functionals agree: $E_{\hat{G}_1}[p] = E_{\hat{G}_2}[p] = 1/2$. -/
theorem exampleTwo_gmle_and_unique_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → Bool)
    (hbal : 2 * (Finset.univ.filter fun i ↦ y i = true).card = Fintype.card ι) :
    IsGMLE bernoulliMixtureKernel y exampleTwoG₁ ∧
    IsGMLE bernoulliMixtureKernel y exampleTwoG₂ ∧
    exampleTwoG₁ ≠ exampleTwoG₂ ∧
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₁ = 1 / 2 ∧
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₂ = 1 / 2 := by
  have hsum : (∑ i : ι, if y i then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun i ↦ y i = true).card : ℝ) := by
    simp [Finset.sum_boole]
  have hprop : (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, if y i then (1 : ℝ) else 0) = 1 / 2 := by
    rw [hsum]
    have hbalR : 2 * ((Finset.univ.filter fun i ↦ y i = true).card : ℝ) =
        (Fintype.card ι : ℝ) := by exact_mod_cast hbal
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
    linarith
  have h1 : IsGMLE bernoulliMixtureKernel y exampleTwoG₁ := by
    rw [isGMLE_bernoulliMixtureKernel_iff, hprop, ← etaFunctional_apply]
    exact etaFunctional_exampleTwoG₁
  have h2 : IsGMLE bernoulliMixtureKernel y exampleTwoG₂ := by
    rw [isGMLE_bernoulliMixtureKernel_iff, hprop, ← etaFunctional_apply]
    exact etaFunctional_exampleTwoG₂
  exact ⟨h1, h2, exampleTwoG₁_ne_exampleTwoG₂,
    etaFunctional_exampleTwoG₁, etaFunctional_exampleTwoG₂⟩

/-- Concrete `Fin 2` balanced binary sample witness $Y_1 = 0, Y_2 = 1$ for Example 2. -/
def exampleTwoSample : Fin 2 → Bool :=
  ![false, true]

/-- Concrete `Fin 2` instantiation of Example 2 confirming non-vacuity. -/
theorem exampleTwo_witness_fin2 :
    IsGMLE bernoulliMixtureKernel exampleTwoSample exampleTwoG₁ ∧
    IsGMLE bernoulliMixtureKernel exampleTwoSample exampleTwoG₂ ∧
    exampleTwoG₁ ≠ exampleTwoG₂ ∧
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₁ = 1 / 2 ∧
    etaFunctional (fun θ : I ↦ (θ : ℝ)) exampleTwoG₂ = 1 / 2 :=
  exampleTwo_gmle_and_unique_mean exampleTwoSample (by decide)

end ExampleTwo

end Papers.arxiv_2107_09296
