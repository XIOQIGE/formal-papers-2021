module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Natasa Krejic, Benedetta
   Morini, Simone Rebegoldi, "A stochastic first-order trust-region method with inexact
   restoration for finite-sum minimization", arXiv:2107.03129 (v3),
   https://arxiv.org/abs/2107.03129. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2107_03129.Assumptions

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Chebyshev Sample-Size Probability Bounds for SIRTR

Vector-valued Chebyshev tail bounds and explicit sample-size probability guarantees for both
uniform with-replacement i.i.d. sampling (`Measure.pi`) and uniform without-replacement subset
sampling (`uniformOn` on `Finset.univ.powersetCard S`) for `arXiv:2107.03129v3` (Bellavia,
Krejić, Morini, Rebegoldi, 2022).

## Main declarations

* `Papers.arxiv_2107_03129.measureReal_norm_sub_ge_le_of_integral_sq_le`,
  `Papers.arxiv_2107_03129.measureReal_norm_sub_gt_le_of_integral_sq_le`,
  `Papers.arxiv_2107_03129.ofReal_one_sub_div_sq_le_measure_norm_sub_le`:
  vector-valued Chebyshev second-moment tail bounds in a real normed space.
* `Papers.arxiv_2107_03129.uniformPiMeasure`,
  `Papers.arxiv_2107_03129.integral_uniformPiMeasure_norm_empiricalMean_sub_sq`,
  `Papers.arxiv_2107_03129.chebyshev_uniformPiMeasure_grad`,
  `Papers.arxiv_2107_03129.chebyshev_uniformPiMeasure_obj`:
  exact second moment and Chebyshev sample-size guarantees for i.i.d. uniform with-replacement
  sampling of gradients and objective values.
* `Papers.arxiv_2107_03129.uniformSubsetMeasure`,
  `Papers.arxiv_2107_03129.integral_uniformSubsetMeasure_norm_sub_sq_eq`,
  `Papers.arxiv_2107_03129.integral_uniformSubsetMeasure_norm_sub_sq_le`,
  `Papers.arxiv_2107_03129.chebyshev_uniformSubsetMeasure_grad`,
  `Papers.arxiv_2107_03129.chebyshev_uniformSubsetMeasure_obj`,
  `Papers.arxiv_2107_03129.chebyshev_uniformSubsetMeasure_accurateGradEst_pair`:
  exact finite-population variance and Chebyshev sample-size bounds for uniform
  without-replacement subset sampling on `{I ⊆ Fin N | I.card = S}`.

## Source correspondence

From `SIRTR_arxiv_v3.tex` (`arXiv:2107.03129v3`):
* Section 2, `(2.4)`–`(2.5)` (``, ``, `L248–265`):
  sample-size bounds for `f_M` and `g_k` under both with-replacement and without-replacement
  uniform sampling (`chebyshev_uniformPiMeasure_obj`, `chebyshev_uniformPiMeasure_grad`,
  `chebyshev_uniformSubsetMeasure_obj`, `chebyshev_uniformSubsetMeasure_grad`).
* `Remark 3.14` (`L1080–1095`): Chebyshev sample-size bounds on `N_{k+1,g}` and `N_{k+1}^t`
  ensuring the gradient accuracy events `accurateGradEst1` (`(3.38)`, ``) and
  `accurateGradEst2` (`(3.39)`, ``) hold with probabilities at least `π₁` and
  `π₂` (`chebyshev_uniformSubsetMeasure_grad`,
  `chebyshev_uniformSubsetMeasure_accurateGradEst_pair`).

## Formalization notes

All proofs use only standard Lean axioms. Finite-population without-replacement sampling is
modeled canonically on `Finset (Fin N)` via `ProbabilityTheory.uniformOn` restricted to
`Finset.univ.powersetCard S`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2107_03129

public section

/-! ### General Vector-Valued Chebyshev Tail Bounds -/

section ChebyshevVector

variable {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- **Vector-valued Chebyshev tail bound (`Measure.real`, closed tail)**: for a measure `μ` and a
random vector `X : Ω → E` whose squared deviation from `m` is integrable with integral at most `V`,
`μ.real {ω | t ≤ ‖X ω - m‖} ≤ V / t ^ 2` for every `t > 0`. -/
theorem measureReal_norm_sub_ge_le_of_integral_sq_le {μ : Measure Ω}
    {X : Ω → E} {m : E} {V t : ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ)
    (hV : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ ≤ V) (ht : 0 < t) :
    μ.real {ω | t ≤ ‖X ω - m‖} ≤ V / t ^ 2 := by
  have hset : {ω | t ≤ ‖X ω - m‖} = {ω | t ^ 2 ≤ ‖X ω - m‖ ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      exact pow_le_pow_left₀ ht.le h 2
    · intro h
      by_contra hlt
      have hlt' : ‖X ω - m‖ < t := not_le.mp hlt
      have hsq : ‖X ω - m‖ ^ 2 < t ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (X ω - m)]) hlt'
      linarith
  have hmarkov : t ^ 2 * μ.real {ω | t ^ 2 ≤ ‖X ω - m‖ ^ 2} ≤ ∫ ω, ‖X ω - m‖ ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hInt (t ^ 2)
  rw [hset]
  refine (le_div_iff₀ (sq_pos_of_pos ht)).mpr ?_
  calc
    μ.real {ω | t ^ 2 ≤ ‖X ω - m‖ ^ 2} * t ^ 2
        = t ^ 2 * μ.real {ω | t ^ 2 ≤ ‖X ω - m‖ ^ 2} := mul_comm _ _
    _ ≤ ∫ ω, ‖X ω - m‖ ^ 2 ∂μ := hmarkov
    _ ≤ V := hV

/-- **Vector-valued Chebyshev tail bound (`Measure.real`, strict tail)**:
`μ.real {ω | t < ‖X ω - m‖} ≤ V / t ^ 2` for every `t > 0`. -/
theorem measureReal_norm_sub_gt_le_of_integral_sq_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} {m : E} {V t : ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ)
    (hV : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ ≤ V) (ht : 0 < t) :
    μ.real {ω | t < ‖X ω - m‖} ≤ V / t ^ 2 := by
  have hsub : {ω | t < ‖X ω - m‖} ⊆ {ω | t ≤ ‖X ω - m‖} :=
    Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt
  exact (measureReal_mono hsub).trans
    (measureReal_norm_sub_ge_le_of_integral_sq_le hInt hV ht)

/-- **Vector-valued Chebyshev tail bound (`ℝ≥0∞`)**:
`μ {ω | t ≤ ‖X ω - m‖} ≤ ENNReal.ofReal (V / t ^ 2)`. -/
theorem measure_norm_sub_ge_le_of_integral_sq_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → E} {m : E} {V t : ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ)
    (hV : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ ≤ V) (ht : 0 < t) :
    μ {ω | t ≤ ‖X ω - m‖} ≤ ENNReal.ofReal (V / t ^ 2) := by
  rw [← MeasureTheory.ofReal_measureReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (measureReal_norm_sub_ge_le_of_integral_sq_le hInt hV ht)

/-- **Vector-valued Chebyshev accuracy lower bound (`ℝ≥0∞`)**: for a probability measure `μ`,
`ENNReal.ofReal (1 - V / t ^ 2) ≤ μ {ω | ‖X ω - m‖ ≤ t}`. -/
theorem ofReal_one_sub_div_sq_le_measure_norm_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {m : E} {V t : ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ)
    (hV : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ ≤ V) (ht : 0 < t) :
    ENNReal.ofReal (1 - V / t ^ 2) ≤ μ {ω | ‖X ω - m‖ ≤ t} := by
  have hV0 : 0 ≤ V :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans hV
  have hdiv0 : 0 ≤ V / t ^ 2 := div_nonneg hV0 (sq_nonneg t)
  have huniv : (Set.univ : Set Ω) ⊆ {ω | ‖X ω - m‖ ≤ t} ∪ {ω | t < ‖X ω - m‖} := by
    intro ω _
    rcases le_or_gt ‖X ω - m‖ t with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 : (1 : ℝ≥0∞) ≤ μ {ω | ‖X ω - m‖ ≤ t} + μ {ω | t < ‖X ω - m‖} := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ ({ω | ‖X ω - m‖ ≤ t} ∪ {ω | t < ‖X ω - m‖}) := measure_mono huniv
      _ ≤ μ {ω | ‖X ω - m‖ ≤ t} + μ {ω | t < ‖X ω - m‖} := measure_union_le _ _
  have hgt : μ {ω | t < ‖X ω - m‖} ≤ ENNReal.ofReal (V / t ^ 2) :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
      (measure_norm_sub_ge_le_of_integral_sq_le hInt hV ht)
  have h2 : (1 : ℝ≥0∞) ≤ μ {ω | ‖X ω - m‖ ≤ t} + ENNReal.ofReal (V / t ^ 2) :=
    h1.trans (add_le_add le_rfl hgt)
  rw [ENNReal.ofReal_sub 1 hdiv0, ENNReal.ofReal_one]
  exact tsub_le_iff_right.mpr h2

/-- **Vector-valued Chebyshev accuracy lower bound (`Measure.real`)**: for a probability measure
`μ`, `1 - V / t ^ 2 ≤ μ.real {ω | ‖X ω - m‖ ≤ t}`. -/
theorem one_sub_div_sq_le_measureReal_norm_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E} {m : E} {V t : ℝ}
    (hInt : Integrable (fun ω ↦ ‖X ω - m‖ ^ 2) μ)
    (hV : ∫ ω, ‖X ω - m‖ ^ 2 ∂μ ≤ V) (ht : 0 < t) :
    1 - V / t ^ 2 ≤ μ.real {ω | ‖X ω - m‖ ≤ t} := by
  have h := ENNReal.toReal_mono (measure_ne_top μ _)
    (ofReal_one_sub_div_sq_le_measure_norm_sub_le hInt hV ht)
  by_cases hnonneg : 0 ≤ 1 - V / t ^ 2
  · rwa [ENNReal.toReal_ofReal hnonneg] at h
  · exact (le_of_lt (not_le.mp hnonneg)).trans measureReal_nonneg

end ChebyshevVector

/-! ### Private Algebra and Counting Helpers -/

private lemma prob_le_one_sub_var_div_mul_sq {V ν δ π : ℝ} {S : ℕ}
    (hν : 0 < ν) (hδ : 0 < δ) (hπ : π < 1) (hS : 1 ≤ S)
    (hbound : V / (ν ^ 2 * (1 - π) * δ ^ 2) ≤ (S : ℝ)) :
    π ≤ 1 - (V / (S : ℝ)) / (ν * δ) ^ 2 := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : 0 < ν ^ 2 * (1 - π) * δ ^ 2 := by positivity
  have hden2 : 0 < (S : ℝ) * (ν * δ) ^ 2 := by positivity
  have hmul : V ≤ (S : ℝ) * (ν ^ 2 * (1 - π) * δ ^ 2) := (div_le_iff₀ hden1).mp hbound
  have hdiv : (V / (S : ℝ)) / (ν * δ) ^ 2 ≤ 1 - π := by
    rw [div_div, div_le_iff₀ hden2]
    linarith
  linarith

private lemma prob_le_one_sub_var_div_mul_pow_four {V εF δ pf : ℝ} {M : ℕ}
    (hε : 0 < εF) (hδ : 0 < δ) (hpf : pf < 1) (hM : 1 ≤ M)
    (hbound : V / (εF ^ 2 * (1 - pf) * δ ^ 4) ≤ (M : ℝ)) :
    pf ≤ 1 - (V / (M : ℝ)) / (εF * δ ^ 2) ^ 2 := by
  have h1p : 0 < 1 - pf := sub_pos.mpr hpf
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden1 : 0 < εF ^ 2 * (1 - pf) * δ ^ 4 := by positivity
  have hden2 : 0 < (M : ℝ) * (εF * δ ^ 2) ^ 2 := by positivity
  have hmul : V ≤ (M : ℝ) * (εF ^ 2 * (1 - pf) * δ ^ 4) := (div_le_iff₀ hden1).mp hbound
  have hdiv : (V / (M : ℝ)) / (εF * δ ^ 2) ^ 2 ≤ 1 - pf := by
    rw [div_div, div_le_iff₀ hden2]
    have heq : (M : ℝ) * (εF ^ 2 * (1 - pf) * δ ^ 4) =
        (1 - pf) * ((M : ℝ) * (εF * δ ^ 2) ^ 2) := by ring
    linarith
  linarith

private lemma sum_centered_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (v : Fin N → E) :
    ∑ i : Fin N, (v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]

private lemma norm_sum_sq_eq_sum_inner {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (u : ι → E) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]

private lemma card_powersetCard_filter_mem {N S : ℕ} (hS : 1 ≤ S) (i : Fin N) :
    (((Finset.univ : Finset (Fin N)).powersetCard S).filter fun I ↦ i ∈ I).card =
      (N - 1).choose (S - 1) := by
  have hbij :
      (((Finset.univ : Finset (Fin N)).powersetCard S).filter fun I ↦ i ∈ I).card =
        (((Finset.univ : Finset (Fin N)).erase i).powersetCard (S - 1)).card := by
    refine Finset.card_bij (fun I _ ↦ I.erase i) ?_ ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hP, hiI⟩
      rcases Finset.mem_powersetCard.mp hP with ⟨_, hcard⟩
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hiI, hcard]
    · intro I₁ hI₁ I₂ hI₂ heq
      have hi1 : i ∈ I₁ := (Finset.mem_filter.mp hI₁).2
      have hi2 : i ∈ I₂ := (Finset.mem_filter.mp hI₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro J hJ
      rcases Finset.mem_powersetCard.mp hJ with ⟨hsub, hcard⟩
      have hiJ : i ∉ J := fun hi ↦ (Finset.mem_erase.mp (hsub hi)).1 rfl
      refine ⟨insert i J, ?_, Finset.erase_insert hiJ⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i J⟩
      rw [Finset.card_insert_of_notMem hiJ, hcard]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_filter_mem_pair {N S : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin N)).powersetCard S).filter fun I ↦ i ∈ I ∧ j ∈ I).card =
      if 2 ≤ S then (N - 2).choose (S - 2) else 0 := by
  split_ifs with hS2
  · have hbij :
        (((Finset.univ : Finset (Fin N)).powersetCard S).filter fun I ↦ i ∈ I ∧ j ∈ I).card =
          ((((Finset.univ : Finset (Fin N)).erase i).erase j).powersetCard (S - 2)).card := by
      refine Finset.card_bij (fun I _ ↦ (I.erase i).erase j) ?_ ?_ ?_
      · intro I hI
        rcases Finset.mem_filter.mp hI with ⟨hP, hiI, hjI⟩
        rcases Finset.mem_powersetCard.mp hP with ⟨_, hcard⟩
        have hjI' : j ∈ I.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjI⟩
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxj, hx1⟩
          rcases Finset.mem_erase.mp hx1 with ⟨hxi, _⟩
          exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
        · rw [Finset.card_erase_of_mem hjI', Finset.card_erase_of_mem hiI, hcard]
          omega
      · intro I₁ hI₁ I₂ hI₂ heq
        rcases Finset.mem_filter.mp hI₁ with ⟨_, hi1, hj1⟩
        rcases Finset.mem_filter.mp hI₂ with ⟨_, hi2, hj2⟩
        have hj1' : j ∈ I₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj1⟩
        have hj2' : j ∈ I₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj2⟩
        have h1 : insert j ((I₁.erase i).erase j) = I₁.erase i := Finset.insert_erase hj1'
        have h2 : insert j ((I₂.erase i).erase j) = I₂.erase i := Finset.insert_erase hj2'
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, ← h1, ← h2, heq]
      · intro J hJ
        rcases Finset.mem_powersetCard.mp hJ with ⟨hsub, hcard⟩
        have hjJ : j ∉ J := fun hj ↦ (Finset.mem_erase.mp (hsub hj)).1 rfl
        have hiJ : i ∉ J := fun hi ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hi)).2).1 rfl
        have hiJ' : i ∉ insert j J := by
          simp [hij, hiJ]
        refine ⟨insert i (insert j J), ?_, ?_⟩
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
          rw [Finset.card_insert_of_notMem hiJ', Finset.card_insert_of_notMem hjJ, hcard]
          omega
        · rw [Finset.erase_insert hiJ', Finset.erase_insert hjJ]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hj_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Nat.sub_sub]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I hI hmem
    rcases hmem with ⟨hiI, hjI⟩
    have hcard : I.card = S := (Finset.mem_powersetCard.mp hI).2
    have h2 : 2 ≤ I.card := by
      have hpair : ({i, j} : Finset (Fin N)) ⊆ I := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hiI
        · rwa [Finset.mem_singleton.mp hx]
      calc 2 = ({i, j} : Finset (Fin N)).card := (Finset.card_pair hij).symm
        _ ≤ I.card := Finset.card_le_card hpair
    omega

/-! ### I.i.d. Uniform With-Replacement Sampling -/

section WithReplacement

/-- Product probability measure on `Fin S → Fin N` corresponding to `S` independent uniform draws
with replacement from `{0, ..., N - 1}`. -/
@[expose] noncomputable def uniformPiMeasure (N S : ℕ) : Measure (Fin S → Fin N) :=
  Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin N))

lemma uniformPiMeasure_def (N S : ℕ) :
    uniformPiMeasure N S = Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin N)) := rfl

lemma uniformPiMeasure_eq_uniformOn_univ (N S : ℕ) :
    uniformPiMeasure N S = uniformOn (Set.univ : Set (Fin S → Fin N)) := by
  rw [uniformPiMeasure_def, ← uniformOn_pi]
  congr 1
  ext ξ
  simp

theorem isProbabilityMeasure_uniformPiMeasure {N : ℕ} (hN : 1 ≤ N) (S : ℕ) :
    IsProbabilityMeasure (uniformPiMeasure N S) := by
  rw [uniformPiMeasure_eq_uniformOn_univ]
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Exact second moment of the centered empirical mean under `S` i.i.d. uniform draws with
replacement from `Fin N` in a real inner-product space `E`. -/
theorem integral_uniformPiMeasure_norm_empiricalMean_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N S : ℕ} (hN : 1 ≤ N) (hS : 1 ≤ S)
    (v : Fin N → E) :
    ∫ ξ, ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
        ∂(Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin N))) =
      (S : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) := by
  let vbar : E := (N : ℝ)⁻¹ • ∑ i : Fin N, v i
  let w : Fin N → E := fun i ↦ v i - vbar
  have hw0 : ∑ i : Fin N, w i = 0 := sum_centered_eq_zero hN v
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : ∀ ξ : Fin S → Fin N,
      (S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - vbar = (S : ℝ)⁻¹ • ∑ j : Fin S, w (ξ j) := by
    intro ξ
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hS0, one_smul]
  rw [← uniformPiMeasure_def, uniformPiMeasure_eq_uniformOn_univ,
    TauCeti.Probability.integral_uniformOn_univ]
  simp only [smul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hnorm : ∀ ξ : Fin S → Fin N,
      ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2 =
        (S : ℝ)⁻¹ ^ 2 * ∑ j : Fin S, ∑ l : Fin S, ⟪w (ξ j), w (ξ l)⟫_ℝ := by
    intro ξ
    change ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - vbar‖ ^ 2 = _
    rw [hdiff ξ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)),
      mul_pow, norm_sum_sq_eq_sum_inner]
  simp_rw [hnorm, ← Finset.mul_sum]
  have hswap :
      ∑ ξ : Fin S → Fin N, ∑ j : Fin S, ∑ l : Fin S, ⟪w (ξ j), w (ξ l)⟫_ℝ =
        ∑ j : Fin S, ∑ l : Fin S, ∑ ξ : Fin S → Fin N, ⟪w (ξ j), w (ξ l)⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap]
  have hpair : ∀ j l : Fin S,
      ∑ ξ : Fin S → Fin N, ⟪w (ξ j), w (ξ l)⟫_ℝ =
        if j = l then (N : ℝ) ^ (S - 1) * ∑ a : Fin N, ‖w a‖ ^ 2 else 0 := by
    intro j l
    let e := Equiv.piSplitAt j (fun _ : Fin S ↦ Fin N)
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    split_ifs with hjl
    · subst hjl
      have hcoord : ∀ (a : Fin N) (ξ' : {i : Fin S // i ≠ j} → Fin N),
          e.symm (a, ξ') j = a := fun a ξ' ↦ by simp [e, Equiv.piSplitAt_symm_apply]
      simp_rw [hcoord, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    · have hcoord1 : ∀ (a : Fin N) (ξ' : {i : Fin S // i ≠ j} → Fin N),
          e.symm (a, ξ') j = a := fun a ξ' ↦ by simp [e, Equiv.piSplitAt_symm_apply]
      have hcoord2 : ∀ (a : Fin N) (ξ' : {i : Fin S // i ≠ j} → Fin N),
          e.symm (a, ξ') l = ξ' ⟨l, Ne.symm hjl⟩ :=
        fun a ξ' ↦ by simp [e, Equiv.piSplitAt_symm_apply, Ne.symm hjl]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ξ' _ ↦ ?_
      simp_rw [hcoord1, hcoord2, ← sum_inner, hw0, inner_zero_left]
  simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (N : ℝ) ^ S = (N : ℝ) * (N : ℝ) ^ (S - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hS, pow_succ']
  rw [hpow]
  have hpow0 : (N : ℝ) ^ (S - 1) ≠ 0 := pow_ne_zero _ hN0
  dsimp only [w, vbar]
  field_simp [hS0, hN0, hpow0]

/-- General vector-valued Chebyshev sample-size guarantee for i.i.d. uniform with-replacement
sampling in a real inner-product space `E`. -/
theorem chebyshev_uniformPiMeasure_vector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N S : ℕ} {v : Fin N → E} {V ν δ π : ℝ}
    (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 ≤ V)
    (hν : 0 < ν) (hδ : 0 < δ) (hπ : π < 1)
    (hbound : V / (ν ^ 2 * (1 - π) * δ ^ 2) ≤ (S : ℝ)) :
    ENNReal.ofReal π ≤
      (Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin N)))
        {ξ | ‖(N : ℝ)⁻¹ • ∑ i : Fin N, v i - (S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j)‖ ≤ ν * δ} := by
  have : IsProbabilityMeasure (uniformPiMeasure N S) :=
    isProbabilityMeasure_uniformPiMeasure hN S
  have hInt : Integrable
      (fun ξ : Fin S → Fin N ↦
        ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2)
      (uniformPiMeasure N S) := Integrable.of_finite
  have hExp : ∫ ξ, ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
      ∂uniformPiMeasure N S ≤ V / (S : ℝ) := by
    rw [uniformPiMeasure_def, integral_uniformPiMeasure_norm_empiricalMean_sub_sq hN hS v,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hVar (inv_nonneg.mpr (Nat.cast_nonneg S))
  have hcheb := ofReal_one_sub_div_sq_le_measure_norm_sub_le
    (μ := uniformPiMeasure N S) hInt hExp (mul_pos hν hδ)
  have hπle : ENNReal.ofReal π ≤ ENNReal.ofReal (1 - (V / (S : ℝ)) / (ν * δ) ^ 2) :=
    ENNReal.ofReal_le_ofReal (prob_le_one_sub_var_div_mul_sq hν hδ hπ hS hbound)
  have hset :
      {ξ : Fin S → Fin N |
          ‖(S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ≤ ν * δ} =
        {ξ : Fin S → Fin N |
          ‖(N : ℝ)⁻¹ • ∑ i : Fin N, v i - (S : ℝ)⁻¹ • ∑ j : Fin S, v (ξ j)‖ ≤ ν * δ} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, norm_sub_rev]
  rw [← uniformPiMeasure_def, ← hset]
  exact hπle.trans hcheb

/-- **With-replacement gradient sample-size Chebyshev bound** (`L255–261`, `L1086–1092`):
under i.i.d. uniform sampling of size `S ≥ V_g / (ν² (1 - π) δ²)`, the subsampled gradient
satisfies `‖∇ f_N(x) - S⁻¹ ∑_j ∇ φ_{ξ j}(x)‖ ≤ ν δ` with probability at least `π`. -/
theorem chebyshev_uniformPiMeasure_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N S : ℕ} {φ : Fin N → E → ℝ} {x : E}
    {V_g ν δ π : ℝ}
    (hN : 1 ≤ N) (hS : 1 ≤ S)
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (φ i) x)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (φ i) x - gradient (fullObj φ) x‖ ^ 2 ≤ V_g)
    (hν : 0 < ν) (hδ : 0 < δ) (hπ : π < 1)
    (hbound : V_g / (ν ^ 2 * (1 - π) * δ ^ 2) ≤ (S : ℝ)) :
    ENNReal.ofReal π ≤
      (Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin N)))
        {ξ | ‖gradient (fullObj φ) x -
          (S : ℝ)⁻¹ • ∑ j : Fin S, gradient (φ (ξ j)) x‖ ≤ ν * δ} := by
  have hgrad := gradient_fullObj φ hd
  rw [hgrad] at hVar ⊢
  exact chebyshev_uniformPiMeasure_vector hN hS hVar hν hδ hπ hbound

/-- **With-replacement objective sample-size Chebyshev bound** (``,
`L255–258`): under i.i.d. uniform sampling of size `M ≥ V_f / (ε_F² (1 - p_f) δ⁴)`, the
subsampled objective satisfies `|f_N(x) - M⁻¹ ∑_j φ_{ξ j}(x)| ≤ ε_F δ²` with probability at least
`p_f`. -/
theorem chebyshev_uniformPiMeasure_obj {E : Type*} {N M : ℕ} {φ : Fin N → E → ℝ} {x : E}
    {V_f ε_F δ p_f : ℝ}
    (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N, (φ i x - fullObj φ x) ^ 2 ≤ V_f)
    (hε : 0 < ε_F) (hδ : 0 < δ) (hpf : p_f < 1)
    (hbound : V_f / (ε_F ^ 2 * (1 - p_f) * δ ^ 4) ≤ (M : ℝ)) :
    ENNReal.ofReal p_f ≤
      (Measure.pi fun _ : Fin M ↦ uniformOn (Set.univ : Set (Fin N)))
        {ξ | |fullObj φ x - (M : ℝ)⁻¹ * ∑ j : Fin M, φ (ξ j) x| ≤ ε_F * δ ^ 2} := by
  have : IsProbabilityMeasure (uniformPiMeasure N M) :=
    isProbabilityMeasure_uniformPiMeasure hN M
  let v : Fin N → ℝ := fun i ↦ φ i x
  have hmean : (N : ℝ)⁻¹ • ∑ i : Fin N, v i = fullObj φ x := by
    simp [v, fullObj_apply, smul_eq_mul]
  have hInt : Integrable
      (fun ξ : Fin M → Fin N ↦
        ‖(M : ℝ)⁻¹ • ∑ j : Fin M, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2)
      (uniformPiMeasure N M) := Integrable.of_finite
  have hVar' : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 ≤ V_f := by
    simpa only [hmean, Real.norm_eq_abs, sq_abs] using hVar
  have hExp : ∫ ξ, ‖(M : ℝ)⁻¹ • ∑ j : Fin M, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
      ∂uniformPiMeasure N M ≤ V_f / (M : ℝ) := by
    rw [uniformPiMeasure_def, integral_uniformPiMeasure_norm_empiricalMean_sub_sq hN hM v,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hVar' (inv_nonneg.mpr (Nat.cast_nonneg M))
  have ht : 0 < ε_F * δ ^ 2 := mul_pos hε (sq_pos_of_pos hδ)
  have hcheb := ofReal_one_sub_div_sq_le_measure_norm_sub_le
    (μ := uniformPiMeasure N M) hInt hExp ht
  have hple : ENNReal.ofReal p_f ≤ ENNReal.ofReal (1 - (V_f / (M : ℝ)) / (ε_F * δ ^ 2) ^ 2) :=
    ENNReal.ofReal_le_ofReal (prob_le_one_sub_var_div_mul_pow_four hε hδ hpf hM hbound)
  have hset :
      {ξ : Fin M → Fin N |
          ‖(M : ℝ)⁻¹ • ∑ j : Fin M, v (ξ j) - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ≤ ε_F * δ ^ 2} =
        {ξ : Fin M → Fin N |
          |fullObj φ x - (M : ℝ)⁻¹ * ∑ j : Fin M, φ (ξ j) x| ≤ ε_F * δ ^ 2} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, hmean, v, smul_eq_mul, Real.norm_eq_abs, abs_sub_comm]
  rw [← uniformPiMeasure_def, ← hset]
  exact hple.trans hcheb

end WithReplacement

/-! ### Uniform Without-Replacement Subset Sampling -/

section WithoutReplacement

/-- Uniform probability measure on all subsets `I ⊆ Fin N` of cardinality `S`
(`Finset.univ.powersetCard S`), modeling without-replacement sampling in `(2.4)`. -/
@[expose] noncomputable def uniformSubsetMeasure (N S : ℕ) : Measure (Finset (Fin N)) :=
  uniformOn ((Finset.univ : Finset (Fin N)).powersetCard S : Set (Finset (Fin N)))

lemma uniformSubsetMeasure_def (N S : ℕ) :
    uniformSubsetMeasure N S =
      uniformOn ((Finset.univ : Finset (Fin N)).powersetCard S : Set (Finset (Fin N))) := rfl

theorem isProbabilityMeasure_uniformSubsetMeasure {N S : ℕ} (hSN : S ≤ N) :
    IsProbabilityMeasure (uniformSubsetMeasure N S) := by
  rw [uniformSubsetMeasure_def]
  have hne : ((Finset.univ : Finset (Fin N)).powersetCard S).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hSN)
  exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) hne

private lemma sum_powersetCard_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N S : ℕ} (hS1 : 1 ≤ S) (hSN : S ≤ N) (v : Fin N → E) :
    ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard S,
        ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2 =
      (S : ℝ)⁻¹ ^ 2 *
        (((N - 1).choose (S - 1) : ℝ) - if 2 ≤ S then ((N - 2).choose (S - 2) : ℝ) else 0) *
        ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 := by
  let P := (Finset.univ : Finset (Fin N)).powersetCard S
  let vbar : E := (N : ℝ)⁻¹ • ∑ i : Fin N, v i
  let w : Fin N → E := fun i ↦ v i - vbar
  let c₁ : ℝ := ((N - 1).choose (S - 1) : ℝ)
  let c₂ : ℝ := if 2 ≤ S then ((N - 2).choose (S - 2) : ℝ) else 0
  have hN1 : 1 ≤ N := hS1.trans hSN
  have hw0 : ∑ i : Fin N, w i = 0 := sum_centered_eq_zero hN1 v
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ I ∈ P,
      ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - vbar‖ ^ 2 =
        (S : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          if i ∈ I ∧ j ∈ I then ⟪w i, w j⟫_ℝ else 0 := by
    intro I hI
    have hcard : I.card = S := (Finset.mem_powersetCard.mp hI).2
    have hsub : (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - vbar = (S : ℝ)⁻¹ • ∑ i ∈ I, w i := by
      rw [hcard]
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, hcard, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hS0, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)),
      mul_pow, norm_sum_sq_eq_sum_inner]
    congr 1
    have hfilt : (Finset.univ : Finset (Fin N)).filter (· ∈ I) = I := by
      ext i; simp
    calc
      ∑ i ∈ I, ∑ j ∈ I, ⟪w i, w j⟫_ℝ
          = ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (· ∈ I),
              ∑ j ∈ I, ⟪w i, w j⟫_ℝ := by rw [hfilt]
      _ = ∑ i : Fin N, if i ∈ I then ∑ j ∈ I, ⟪w i, w j⟫_ℝ else 0 := by
            rw [Finset.sum_filter]
      _ = ∑ i : Fin N, ∑ j : Fin N, if i ∈ I ∧ j ∈ I then ⟪w i, w j⟫_ℝ else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ I
            · simp only [hi, ite_true, true_and, ← Finset.sum_filter, hfilt]
            · simp only [hi, ite_false, false_and, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hswap :
      ∑ I ∈ P, ∑ i : Fin N, ∑ j : Fin N, (if i ∈ I ∧ j ∈ I then ⟪w i, w j⟫_ℝ else 0) =
        ∑ i : Fin N, ∑ j : Fin N,
          ∑ I ∈ P, if i ∈ I ∧ j ∈ I then ⟪w i, w j⟫_ℝ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hswap]
  have hcount : ∀ i j : Fin N,
      ∑ I ∈ P, (if i ∈ I ∧ j ∈ I then ⟪w i, w j⟫_ℝ else 0) =
        ((c₁ - c₂) * (if i = j then (1 : ℝ) else 0) + c₂) * ⟪w i, w j⟫_ℝ := by
    intro i j
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    by_cases hij : i = j
    · subst hij
      have hfilteq : P.filter (fun I ↦ i ∈ I ∧ i ∈ I) = P.filter (fun I ↦ i ∈ I) := by
        ext I; simp
      rw [hfilteq, card_powersetCard_filter_mem hS1 i]
      simp [c₁]
    · rw [card_powersetCard_filter_mem_pair hij]
      split_ifs with hS2
      · simp [c₂, hS2]
      · simp [c₂, hS2]
  simp_rw [hcount, add_mul, Finset.sum_add_distrib]
  have hcross : ∑ i : Fin N, ∑ j : Fin N, c₂ * ⟪w i, w j⟫_ℝ = 0 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, hw0, inner_zero_right, Finset.sum_const_zero,
      mul_zero]
  have hdiag :
      ∑ i : Fin N, ∑ j : Fin N, ((c₁ - c₂) * if i = j then (1 : ℝ) else 0) * ⟪w i, w j⟫_ℝ =
        (c₁ - c₂) * ∑ i : Fin N, ‖w i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_ite]
  rw [hcross, add_zero, hdiag, mul_assoc]

/-- Exact finite-population variance of the subset average under `uniformSubsetMeasure N S`
for `1 ≤ S ≤ N` and `2 ≤ N`, displaying the finite-population correction factor
`(N - S) / ((N - 1) * S)`. -/
theorem integral_uniformSubsetMeasure_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N S : ℕ} (hS1 : 1 ≤ S) (hSN : S ≤ N) (hN2 : 2 ≤ N)
    (v : Fin N → E) :
    ∫ I, ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
        ∂uniformSubsetMeasure N S =
      (((N : ℝ) - (S : ℝ)) / (((N : ℝ) - 1) * (S : ℝ))) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) := by
  rw [uniformSubsetMeasure_def, Finset.integral_uniformOn_finset, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_powersetCard_norm_sub_sq hS1 hSN v]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hchoose0 : (N.choose S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hSN).ne'
  have hident1 : (N : ℝ) * ((N - 1).choose (S - 1) : ℝ) = (S : ℝ) * (N.choose S : ℝ) := by
    have hnat : N * (N - 1).choose (S - 1) = S * N.choose S := by
      have h := Nat.add_one_mul_choose_eq (N - 1) (S - 1)
      have hN' : (N - 1) + 1 = N := by omega
      have hS' : (S - 1) + 1 = S := by omega
      rw [hN', hS'] at h
      linarith
    exact_mod_cast hnat
  have hcoeff :
      (N.choose S : ℝ)⁻¹ * ((S : ℝ)⁻¹ ^ 2 *
          (((N - 1).choose (S - 1) : ℝ) - if 2 ≤ S then ((N - 2).choose (S - 2) : ℝ) else 0)) =
        (((N : ℝ) - (S : ℝ)) / (((N : ℝ) - 1) * (S : ℝ))) * (N : ℝ)⁻¹ := by
    split_ifs with hS2
    · have hident2 :
          ((N : ℝ) - 1) * ((N - 2).choose (S - 2) : ℝ) =
            ((S : ℝ) - 1) * ((N - 1).choose (S - 1) : ℝ) := by
        have hnat : (N - 1) * (N - 2).choose (S - 2) = (S - 1) * (N - 1).choose (S - 1) := by
          have h := Nat.add_one_mul_choose_eq (N - 2) (S - 2)
          have hN' : (N - 2) + 1 = N - 1 := by omega
          have hS' : (S - 2) + 1 = S - 1 := by omega
          rw [hN', hS'] at h
          linarith
        have hcast : ((N - 1 : ℕ) : ℝ) * ((N - 2).choose (S - 2) : ℝ) =
            ((S - 1 : ℕ) : ℝ) * ((N - 1).choose (S - 1) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hS1, Nat.cast_one] at hcast
        exact hcast
      have hdiff_id :
          (N : ℝ) * ((N : ℝ) - 1) *
              (((N - 1).choose (S - 1) : ℝ) - ((N - 2).choose (S - 2) : ℝ)) =
            ((N : ℝ) - (S : ℝ)) * (S : ℝ) * (N.choose S : ℝ) := by
        calc
          (N : ℝ) * ((N : ℝ) - 1) *
              (((N - 1).choose (S - 1) : ℝ) - ((N - 2).choose (S - 2) : ℝ))
              = (N : ℝ) * (((N : ℝ) - 1) * ((N - 1).choose (S - 1) : ℝ) -
                  ((N : ℝ) - 1) * ((N - 2).choose (S - 2) : ℝ)) := by ring
          _ = (N : ℝ) * (((N : ℝ) - 1) * ((N - 1).choose (S - 1) : ℝ) -
                  ((S : ℝ) - 1) * ((N - 1).choose (S - 1) : ℝ)) := by rw [hident2]
          _ = ((N : ℝ) - (S : ℝ)) * ((N : ℝ) * ((N - 1).choose (S - 1) : ℝ)) := by ring
          _ = ((N : ℝ) - (S : ℝ)) * (S : ℝ) * (N.choose S : ℝ) := by rw [hident1]; ring
      field_simp [hN0, hS0, hNm1, hchoose0]
      linarith [hdiff_id]
    · have hS_eq : S = 1 := by omega
      subst hS_eq
      simp only [Nat.cast_one, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, sub_zero,
        inv_one, one_pow, mul_one]
      field_simp [hN0, hNm1]
  calc
    (N.choose S : ℝ)⁻¹ *
        ((S : ℝ)⁻¹ ^ 2 *
          (((N - 1).choose (S - 1) : ℝ) - if 2 ≤ S then ((N - 2).choose (S - 2) : ℝ) else 0) *
          ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2)
        = ((N.choose S : ℝ)⁻¹ *
            ((S : ℝ)⁻¹ ^ 2 *
              (((N - 1).choose (S - 1) : ℝ) -
                if 2 ≤ S then ((N - 2).choose (S - 2) : ℝ) else 0))) *
            ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 := by ring
    _ = (((N : ℝ) - (S : ℝ)) / (((N : ℝ) - 1) * (S : ℝ))) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) := by
        rw [hcoeff]; ring

/-- Universal finite-population variance upper bound under `uniformSubsetMeasure N S` for
`1 ≤ S ≤ N`: the mean squared error is at most the population variance divided by `S`. -/
theorem integral_uniformSubsetMeasure_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N S : ℕ} (hS1 : 1 ≤ S) (hSN : S ≤ N) (v : Fin N → E) :
    ∫ I, ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
        ∂uniformSubsetMeasure N S ≤
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) / (S : ℝ) := by
  by_cases hN2 : 2 ≤ N
  · rw [integral_uniformSubsetMeasure_norm_sub_sq_eq hS1 hSN hN2 v]
    have hvar0 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm1pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      linarith
    have hfac : ((N : ℝ) - (S : ℝ)) / (((N : ℝ) - 1) * (S : ℝ)) ≤ (S : ℝ)⁻¹ := by
      rw [div_le_iff₀ (mul_pos hNm1pos hSpos)]
      have h1S : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have hcancel : (S : ℝ)⁻¹ * (((N : ℝ) - 1) * (S : ℝ)) = (N : ℝ) - 1 := by
        field_simp [hSpos.ne']
      linarith
    calc
      (((N : ℝ) - (S : ℝ)) / (((N : ℝ) - 1) * (S : ℝ))) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2)
        ≤ (S : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hfac hvar0
      _ = ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2) / (S : ℝ) := by
          rw [div_eq_inv_mul]
  · have hN1 : N = 1 := by omega
    have hS_eq : S = 1 := by omega
    subst hN1 hS_eq
    rw [uniformSubsetMeasure_def, Finset.integral_uniformOn_finset, Nat.cast_one]
    have hsum0 : ∑ i : Fin 1, ‖v i - (1 : ℝ)⁻¹ • ∑ k : Fin 1, v k‖ ^ 2 = 0 := by
      simp
    have hI0 : ∀ I ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
        ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (1 : ℝ)⁻¹ • ∑ i : Fin 1, v i‖ ^ 2 = 0 := by
      intro I hI
      have hcard : I.card = 1 := (Finset.mem_powersetCard.mp hI).2
      have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
      subst hIuniv
      simp
    rw [Finset.sum_eq_zero hI0, smul_zero, hsum0]
    norm_num

/-- Finite-population variance bound for the subsampled gradient `∇ f_I(x)` under uniform
without-replacement sampling of size `1 ≤ S ≤ N`. -/
theorem integral_uniformSubsetMeasure_grad_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N S : ℕ} {φ : Fin N → E → ℝ} {x : E} {V_g : ℝ}
    (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (φ i) x)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖gradient (φ i) x - gradient (fullObj φ) x‖ ^ 2 ≤ V_g) :
    ∫ I, ‖gradient (subsampleObj φ I) x - gradient (fullObj φ) x‖ ^ 2
        ∂uniformSubsetMeasure N S ≤ V_g / (S : ℝ) := by
  have hfun :
      (fun I : Finset (Fin N) ↦ ‖gradient (subsampleObj φ I) x - gradient (fullObj φ) x‖ ^ 2) =
        (fun I : Finset (Fin N) ↦
          ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, gradient (φ i) x -
            (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (φ i) x‖ ^ 2) := by
    ext I
    rw [gradient_subsampleObj φ I (fun i _ ↦ hd i), gradient_fullObj φ hd]
  rw [hfun]
  have hle := integral_uniformSubsetMeasure_norm_sub_sq_le hS1 hSN (fun i ↦ gradient (φ i) x)
  rw [gradient_fullObj φ hd] at hVar
  exact hle.trans (div_le_div_of_nonneg_right hVar (Nat.cast_nonneg S))

/-- **Without-replacement gradient sample-size Chebyshev bound** (`Remark 3.14`, `L1086–1092`, and
`(2.4)`–`(2.5)`): for `1 ≤ S ≤ N` with `V_g / (ν² (1 - π) δ²) ≤ S`, a uniformly sampled subset
`I ⊆ Fin N` of size `S` satisfies `‖∇ f_N(x) - ∇ f_I(x)‖ ≤ ν δ` with probability at least `π`. -/
theorem chebyshev_uniformSubsetMeasure_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N S : ℕ} (alg : SIRTRAlgorithm E N) {x : E}
    {V_g ν δ π : ℝ}
    (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (alg.φ i) x)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖gradient (alg.φ i) x - gradient (fullObj alg.φ) x‖ ^ 2 ≤ V_g)
    (hν : 0 < ν) (hδ : 0 < δ) (hπ : π < 1)
    (hbound : V_g / (ν ^ 2 * (1 - π) * δ ^ 2) ≤ (S : ℝ)) :
    ENNReal.ofReal π ≤
      uniformSubsetMeasure N S
        {I | ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ I) x‖ ≤ ν * δ} := by
  have : IsProbabilityMeasure (uniformSubsetMeasure N S) :=
    isProbabilityMeasure_uniformSubsetMeasure hSN
  have hInt : Integrable
      (fun I : Finset (Fin N) ↦
        ‖gradient (subsampleObj alg.φ I) x - gradient (fullObj alg.φ) x‖ ^ 2)
      (uniformSubsetMeasure N S) := Integrable.of_finite
  have hExp := integral_uniformSubsetMeasure_grad_sub_sq_le hS1 hSN hd hVar
  have hcheb := ofReal_one_sub_div_sq_le_measure_norm_sub_le
    (μ := uniformSubsetMeasure N S) hInt hExp (mul_pos hν hδ)
  have hπle : ENNReal.ofReal π ≤ ENNReal.ofReal (1 - (V_g / (S : ℝ)) / (ν * δ) ^ 2) :=
    ENNReal.ofReal_le_ofReal (prob_le_one_sub_var_div_mul_sq hν hδ hπ hS1 hbound)
  have hset :
      {I : Finset (Fin N) |
          ‖gradient (subsampleObj alg.φ I) x - gradient (fullObj alg.φ) x‖ ≤ ν * δ} =
        {I : Finset (Fin N) |
          ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ I) x‖ ≤ ν * δ} := by
    ext I
    simp only [Set.mem_ofPred_eq, norm_sub_rev]
  rw [← hset]
  exact hπle.trans hcheb

/-- **Without-replacement objective sample-size Chebyshev bound** (`(2.4)`–`(2.5)`,
``, `L248–260`): for `1 ≤ M ≤ N` with
`V_f / (ε_F² (1 - p_f) δ⁴) ≤ M`, a uniformly sampled subset `I ⊆ Fin N` of size `M` satisfies
`|f_N(x) - f_I(x)| ≤ ε_F δ²` with probability at least `p_f`. -/
theorem chebyshev_uniformSubsetMeasure_obj {E : Type*} {N M : ℕ} {φ : Fin N → E → ℝ} {x : E}
    {V_f ε_F δ p_f : ℝ}
    (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N, (φ i x - fullObj φ x) ^ 2 ≤ V_f)
    (hε : 0 < ε_F) (hδ : 0 < δ) (hpf : p_f < 1)
    (hbound : V_f / (ε_F ^ 2 * (1 - p_f) * δ ^ 4) ≤ (M : ℝ)) :
    ENNReal.ofReal p_f ≤
      uniformSubsetMeasure N M
        {I | |fullObj φ x - subsampleObj φ I x| ≤ ε_F * δ ^ 2} := by
  have : IsProbabilityMeasure (uniformSubsetMeasure N M) :=
    isProbabilityMeasure_uniformSubsetMeasure hMN
  let v : Fin N → ℝ := fun i ↦ φ i x
  have hmean : (N : ℝ)⁻¹ • ∑ i : Fin N, v i = fullObj φ x := by
    simp [v, fullObj_apply, smul_eq_mul]
  have hInt : Integrable
      (fun I : Finset (Fin N) ↦
        ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2)
      (uniformSubsetMeasure N M) := Integrable.of_finite
  have hVar' : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i - (N : ℝ)⁻¹ • ∑ k : Fin N, v k‖ ^ 2 ≤ V_f := by
    simpa only [hmean, Real.norm_eq_abs, sq_abs] using hVar
  have hExp :
      ∫ I, ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ^ 2
        ∂uniformSubsetMeasure N M ≤ V_f / (M : ℝ) :=
    (integral_uniformSubsetMeasure_norm_sub_sq_le hM1 hMN v).trans
      (div_le_div_of_nonneg_right hVar' (Nat.cast_nonneg M))
  have ht : 0 < ε_F * δ ^ 2 := mul_pos hε (sq_pos_of_pos hδ)
  have hcheb := ofReal_one_sub_div_sq_le_measure_norm_sub_le
    (μ := uniformSubsetMeasure N M) hInt hExp ht
  have hple : ENNReal.ofReal p_f ≤ ENNReal.ofReal (1 - (V_f / (M : ℝ)) / (ε_F * δ ^ 2) ^ 2) :=
    ENNReal.ofReal_le_ofReal (prob_le_one_sub_var_div_mul_pow_four hε hδ hpf hM1 hbound)
  have hset :
      {I : Finset (Fin N) |
          ‖(I.card : ℝ)⁻¹ • ∑ i ∈ I, v i - (N : ℝ)⁻¹ • ∑ i : Fin N, v i‖ ≤ ε_F * δ ^ 2} =
        {I : Finset (Fin N) | |fullObj φ x - subsampleObj φ I x| ≤ ε_F * δ ^ 2} := by
    ext I
    simp only [Set.mem_ofPred_eq, hmean, v, subsampleObj_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_sub_comm]
  rw [← hset]
  exact hple.trans hcheb

/-- **`Remark 3.14` pair bound (`L1086–1092`)**: when gradient sample size `N_g` and trial sample
size `N_t` satisfy `V_g / (ν² (1 - π₁) δ²) ≤ N_g ≤ N` and `V_g / (ν² (1 - π₂) δ²) ≤ N_t ≤ N`,
uniform without-replacement sampling guarantees `accurateGradEst1` (`(3.38)`, ``)
with probability at least `π₁`, `accurateGradEst2` (`(3.39)`, ``) with
probability at least `π₂`, and under independent draws the joint event (`isTrueIter`) holds with
probability at least `π₁ * π₂`. -/
theorem chebyshev_uniformSubsetMeasure_accurateGradEst_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {N N_g N_t : ℕ} (alg : SIRTRAlgorithm E N) {x : E}
    {V_g ν δ π₁ π₂ : ℝ}
    (hNg1 : 1 ≤ N_g) (hNgN : N_g ≤ N) (hNt1 : 1 ≤ N_t) (hNtN : N_t ≤ N)
    (hd : ∀ i : Fin N, DifferentiableAt ℝ (alg.φ i) x)
    (hVar : (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖gradient (alg.φ i) x - gradient (fullObj alg.φ) x‖ ^ 2 ≤ V_g)
    (hν : 0 < ν) (hδ : 0 < δ)
    (hπ₁0 : 0 ≤ π₁) (hπ₁1 : π₁ < 1) (hπ₂0 : 0 ≤ π₂) (hπ₂1 : π₂ < 1)
    (hbound_g : V_g / (ν ^ 2 * (1 - π₁) * δ ^ 2) ≤ (N_g : ℝ))
    (hbound_t : V_g / (ν ^ 2 * (1 - π₂) * δ ^ 2) ≤ (N_t : ℝ)) :
    ENNReal.ofReal π₁ ≤
        uniformSubsetMeasure N N_g
          {I | ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ I) x‖ ≤ ν * δ} ∧
      ENNReal.ofReal π₂ ≤
        uniformSubsetMeasure N N_t
          {I | ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ I) x‖ ≤ ν * δ} ∧
      ENNReal.ofReal (π₁ * π₂) ≤
        ((uniformSubsetMeasure N N_g).prod (uniformSubsetMeasure N N_t))
          {p | ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ p.1) x‖ ≤ ν * δ ∧
            ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ p.2) x‖ ≤ ν * δ} := by
  have : IsProbabilityMeasure (uniformSubsetMeasure N N_g) :=
    isProbabilityMeasure_uniformSubsetMeasure hNgN
  have : IsProbabilityMeasure (uniformSubsetMeasure N N_t) :=
    isProbabilityMeasure_uniformSubsetMeasure hNtN
  have hg := chebyshev_uniformSubsetMeasure_grad alg hNg1 hNgN hd hVar hν hδ hπ₁1 hbound_g
  have ht := chebyshev_uniformSubsetMeasure_grad alg hNt1 hNtN hd hVar hν hδ hπ₂1 hbound_t
  refine ⟨hg, ht, ?_⟩
  let A : Set (Finset (Fin N)) :=
    {I | ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ I) x‖ ≤ ν * δ}
  have hprod :
      {p : Finset (Fin N) × Finset (Fin N) |
          ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ p.1) x‖ ≤ ν * δ ∧
          ‖gradient (fullObj alg.φ) x - gradient (subsampleObj alg.φ p.2) x‖ ≤ ν * δ} =
        A ×ˢ A := rfl
  have hmul : ENNReal.ofReal (π₁ * π₂) = ENNReal.ofReal π₁ * ENNReal.ofReal π₂ := by
    lift π₁ to NNReal using hπ₁0
    lift π₂ to NNReal using hπ₂0
    simp [ENNReal.ofReal_coe_nnreal]
  rw [hprod, Measure.prod_prod, hmul]
  exact mul_le_mul' hg ht

end WithoutReplacement

/-! ### Non-Vacuity Witness -/

section Witness

/-- Non-degenerate witness instantiating the Chebyshev sample-size bounds with `N = 2`,
`φ₀(x) = x`, `φ₁(x) = -x`, nonzero population gradient variance `V_g = 1`, `ν = 1`, `δ = 1`,
`π = 1 / 2`, and `S = 2`. -/
theorem exists_nontrivial_chebyshev_sampling_witness :
    ∃ (φ : Fin 2 → ℝ → ℝ) (x V_g ν δ π : ℝ) (S : ℕ),
      (∀ i : Fin 2, DifferentiableAt ℝ (φ i) x) ∧
      0 < V_g ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (φ i) x - gradient (fullObj φ) x‖ ^ 2 = V_g ∧
      0 < ν ∧ 0 < δ ∧ 0 < π ∧ π < 1 ∧ 1 ≤ S ∧ S ≤ 2 ∧
      V_g / (ν ^ 2 * (1 - π) * δ ^ 2) ≤ (S : ℝ) ∧
      ENNReal.ofReal π ≤
        (Measure.pi fun _ : Fin S ↦ uniformOn (Set.univ : Set (Fin 2)))
          {ξ | ‖gradient (fullObj φ) x -
            (S : ℝ)⁻¹ • ∑ j : Fin S, gradient (φ (ξ j)) x‖ ≤ ν * δ} ∧
      ENNReal.ofReal π ≤
        uniformSubsetMeasure 2 S
          {I | ‖gradient (fullObj φ) x - gradient (subsampleObj φ I) x‖ ≤ ν * δ} := by
  let φ : Fin 2 → ℝ → ℝ := ![fun y ↦ y, fun y ↦ -y]
  have hd : ∀ i : Fin 2, DifferentiableAt ℝ (φ i) (0 : ℝ) := by
    intro i
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_id.neg
  have hg0 : gradient (φ 0) (0 : ℝ) = 1 := by
    change gradient (fun y : ℝ ↦ y) (0 : ℝ) = 1
    rw [gradient_eq_deriv, (hasDerivAt_id' (0 : ℝ)).deriv]
    simp
  have hg1 : gradient (φ 1) (0 : ℝ) = -1 := by
    change gradient (fun y : ℝ ↦ -y) (0 : ℝ) = -1
    rw [gradient, fderiv_fun_neg, map_neg]
    have hg0' : gradient (fun y : ℝ ↦ y) (0 : ℝ) = 1 := hg0
    simpa only [gradient] using congrArg Neg.neg hg0'
  have hfull : gradient (fullObj φ) (0 : ℝ) = 0 := by
    rw [gradient_fullObj φ hd, Fin.sum_univ_two, hg0, hg1]
    simp
  have hvar :
      (2 : ℝ)⁻¹ * ∑ i : Fin 2,
        ‖gradient (φ i) (0 : ℝ) - gradient (fullObj φ) (0 : ℝ)‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two, hg0, hg1, hfull]
    norm_num
  let alg : SIRTRAlgorithm ℝ 2 :=
    { φ := φ
      h := stdInfeas 2
      hLow := 1 / 2
      x₀ := 0
      sample₀ := Finset.univ
      θ₀ := 1 / 2
      Δ₀ := 1
      ΔMax := 2
      γ := 2
      r := 1 / 2
      η := 1 / 2
      μ := 1
      η₂ := 1 }
  have hpi := chebyshev_uniformPiMeasure_grad (N := 2) (S := 2) (φ := φ) (x := (0 : ℝ))
    (V_g := 1) (ν := 1) (δ := 1) (π := 1 / 2)
    (by omega) (by omega) hd (le_of_eq hvar) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hsub := chebyshev_uniformSubsetMeasure_grad (N := 2) (S := 2) alg (x := (0 : ℝ))
    (V_g := 1) (ν := 1) (δ := 1) (π := 1 / 2)
    (by omega) (by omega) hd (le_of_eq hvar) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨φ, 0, 1, 1, 1, 1 / 2, 2, hd, by norm_num, hvar, by norm_num, by norm_num, by norm_num,
    by norm_num, by omega, by omega, by norm_num, hpi, hsub⟩

end Witness

end

end Papers.arxiv_2107_03129
