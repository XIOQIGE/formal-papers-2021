/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "On the power of
   standard information for tractability for $L_2$-approximation in the average case setting",
   arXiv:2101.05200v1, https://arxiv.org/abs/2101.05200, DOI:
   https://doi.org/10.1016/j.jco.2021.101618. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05200.Defs

/-!
# Algebraic and Exponential Tractability Hierarchies and Exponents

This module formalizes the multivariate problem family, the asymptotic weak-tractability filter
`ε⁻¹ + d → ∞`, all twelve algebraic and exponential tractability notions (`ALG-SPT`, `ALG-PT`,
`ALG-QPT`, `ALG-UWT`, `ALG-WT`, `ALG-(s, t)-WT`, `EXP-SPT`, `EXP-PT`, `EXP-QPT`, `EXP-UWT`,
`EXP-WT`, `EXP-(s, t)-WT`), intractability, and the four tractability exponents from Subsection 2.2
of Lu and Wang, *On the power of standard information for tractability for `L_2`-approximation in
the average case setting* (`arXiv:2101.05200`).

## Main declarations

- **Asymptotic filter and helpers**:
  `Papers.«arxiv-2101.05200».log_max_natCast_one`,
  `Papers.«arxiv-2101.05200».weakTractabilityFilter`,
  `Papers.«arxiv-2101.05200».instNeBotWeakTractabilityFilter`,
  `Papers.«arxiv-2101.05200».tendsto_weakTractabilityFilter_nhds_zero_iff`,
  `Papers.«arxiv-2101.05200».tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg`.
- **Algebraic tractability predicates and exponents**:
  `Papers.«arxiv-2101.05200».IsAlgSPT`, `Papers.«arxiv-2101.05200».algSptExponent`,
  `Papers.«arxiv-2101.05200».IsAlgPT`, `Papers.«arxiv-2101.05200».IsAlgQPT`,
  `Papers.«arxiv-2101.05200».algQptExponent`, `Papers.«arxiv-2101.05200».IsAlgUWT`,
  `Papers.«arxiv-2101.05200».IsAlgWT`, `Papers.«arxiv-2101.05200».IsAlgSTWT`,
  `Papers.«arxiv-2101.05200».IsIntractable`.
- **Exponential tractability predicates and exponents**:
  `Papers.«arxiv-2101.05200».IsExpSPT`, `Papers.«arxiv-2101.05200».expSptExponent`,
  `Papers.«arxiv-2101.05200».IsExpPT`, `Papers.«arxiv-2101.05200».IsExpQPT`,
  `Papers.«arxiv-2101.05200».expQptExponent`, `Papers.«arxiv-2101.05200».IsExpUWT`,
  `Papers.«arxiv-2101.05200».IsExpWT`, `Papers.«arxiv-2101.05200».IsExpSTWT`.

## Source correspondence

`main.tex` (Section 2, Subsection 2.2, lines 452–570):

- Subsection 2.2, `\label{2.7}`, `\label{2.8}` (lines 454–505):
  `Papers.«arxiv-2101.05200».IsAlgSPT`, `Papers.«arxiv-2101.05200».algSptExponent`,
  `Papers.«arxiv-2101.05200».IsAlgPT`, `Papers.«arxiv-2101.05200».IsAlgQPT`,
  `Papers.«arxiv-2101.05200».algQptExponent`, `Papers.«arxiv-2101.05200».IsAlgUWT`,
  `Papers.«arxiv-2101.05200».IsAlgWT`, `Papers.«arxiv-2101.05200».IsAlgSTWT`,
  `Papers.«arxiv-2101.05200».IsIntractable`,
  `Papers.«arxiv-2101.05200».isAlgSTWT_one_one_iff_isAlgWT`,
  `Papers.«arxiv-2101.05200».isAlgUWT_iff_forall_isAlgSTWT`.
- Subsection 2.2, `\label{2.9}`, `\label{2.10}` (lines 527–570):
  `Papers.«arxiv-2101.05200».IsExpSPT`, `Papers.«arxiv-2101.05200».expSptExponent`,
  `Papers.«arxiv-2101.05200».IsExpPT`, `Papers.«arxiv-2101.05200».IsExpQPT`,
  `Papers.«arxiv-2101.05200».expQptExponent`, `Papers.«arxiv-2101.05200».IsExpUWT`,
  `Papers.«arxiv-2101.05200».IsExpWT`, `Papers.«arxiv-2101.05200».IsExpSTWT`,
  `Papers.«arxiv-2101.05200».isExpSTWT_one_one_iff_isExpWT`,
  `Papers.«arxiv-2101.05200».isExpUWT_iff_forall_isExpSTWT`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Asymptotic Weak-Tractability Filter and Infimum Helpers -/

section WeakTractabilityFilterAndHelpers

/-- For every `n : ℕ`, `Real.log (max (n : ℝ) 1) = Real.log (n : ℝ)` while keeping the argument of
`Real.log` strictly positive (`≥ 1`). -/
@[scoped simp]
theorem log_max_natCast_one (n : ℕ) : Real.log (max (n : ℝ) 1) = Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    rw [max_eq_left h1]

/-- Asymptotic filter corresponding to `ε⁻¹ + d → ∞` over dimensions `d ≥ 1` and accuracies
`ε ∈ (0, 1)`. -/
noncomputable def weakTractabilityFilter : Filter ({d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1) :=
  Filter.atTop.comap (fun p ↦ (p.2 : ℝ)⁻¹ + ((p.1 : ℕ) : ℝ))

theorem weakTractabilityFilter_def :
    weakTractabilityFilter = Filter.atTop.comap (fun p ↦ (p.2 : ℝ)⁻¹ + ((p.1 : ℕ) : ℝ)) := (rfl)

/-- The weak tractability limit filter `ε⁻¹ + d → ∞` is nontrivial (`NeBot`). -/
instance instNeBotWeakTractabilityFilter : weakTractabilityFilter.NeBot := by
  rw [weakTractabilityFilter_def, Filter.comap_neBot_iff]
  intro t ht
  rw [Filter.mem_atTop_sets] at ht
  obtain ⟨M, hM⟩ := ht
  let d : ℕ := max 1 ⌈M⌉₊
  have hd : 1 ≤ d := le_max_left 1 ⌈M⌉₊
  have hε : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨(⟨d, hd⟩, ⟨2⁻¹, hε⟩), hM ((2⁻¹ : ℝ)⁻¹ + (d : ℝ)) ?_⟩
  have hceil : M ≤ (d : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast le_max_right 1 ⌈M⌉₊)
  linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ)⁻¹ by norm_num]

/-- Explicit `ε-M` characterization of `Tendsto · weakTractabilityFilter (𝓝 0)`. -/
theorem tendsto_weakTractabilityFilter_nhds_zero_iff {g : ℕ → ℝ → ℝ} :
    Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦ g p.1.1 p.2.1)
      weakTractabilityFilter (𝓝 0) ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) → |g d ε| < η := by
  rw [weakTractabilityFilter_def, Metric.tendsto_nhds]
  refine forall₂_congr fun η _ ↦ ?_
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun d hd ε hε hle ↦ ?_⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun b hb ⟨⟨d, hd⟩, ⟨ε, hε⟩⟩ heq ↦ ?_⟩⟩
  · simpa [Real.dist_eq] using hM (ε⁻¹ + (d : ℝ)) hle (⟨d, hd⟩, ⟨ε, hε⟩) rfl
  · subst heq
    simpa [Real.dist_eq] using hM d hd ε hε hb

/-- Explicit `ε-M` characterization of `Tendsto · weakTractabilityFilter (𝓝 0)` for functions
nonnegative on `d ≥ 1`, `ε ∈ (0, 1)`. -/
theorem tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg (g : ℕ → ℝ → ℝ)
    (hg : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g d ε) :
    Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦ g p.1.1 p.2.1)
      weakTractabilityFilter (𝓝 0) ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) → g d ε < η := by
  rw [tendsto_weakTractabilityFilter_nhds_zero_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    forall₂_congr fun d hd ↦ forall₂_congr fun ε hε ↦ imp_congr_right fun _ ↦ ?_
  rw [abs_of_nonneg (hg d hd ε hε)]

private theorem sInf_coe_lt_top_iff (B : ℝ → ℝ → Prop) :
    (∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), B C p) ↔
      sInf ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) '' {p : ℝ≥0 | ∃ C > (0 : ℝ), B C (p : ℝ)}) < ⊤ := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨C, hC, p, hp, hB⟩
    let q : ℝ≥0 := Real.toNNReal p
    have hq : (q : ℝ) = p := Real.coe_toNNReal p hp
    have hmem : (q : ℝ≥0∞) ∈
        (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r : ℝ≥0 | ∃ C > (0 : ℝ), B C (r : ℝ)} :=
      ⟨q, ⟨C, hC, hq.symm ▸ hB⟩, rfl⟩
    exact (sInf_le hmem).trans_lt ENNReal.coe_lt_top
  · by_contra hnot
    have hemp : {p : ℝ≥0 | ∃ C > (0 : ℝ), B C (p : ℝ)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun p ⟨C, hC, hB⟩ ↦ hnot ⟨C, hC, (p : ℝ), p.2, hB⟩
    simp [hemp] at hlt

private theorem sInf_coe_le_ofReal (Q : ℝ → Prop) {p : ℝ} (hp : 0 ≤ p) (hQ : Q p) :
    sInf ((fun q : ℝ≥0 ↦ (q : ℝ≥0∞)) '' {q : ℝ≥0 | Q (q : ℝ)}) ≤ ENNReal.ofReal p := by
  let q : ℝ≥0 := Real.toNNReal p
  have hq : Q (q : ℝ) := by rwa [Real.coe_toNNReal p hp]
  have hmem : (q : ℝ≥0∞) ∈ (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r : ℝ≥0 | Q (r : ℝ)} := ⟨q, hq, rfl⟩
  exact sInf_le hmem

private theorem le_sInf_coe_iff (Q : ℝ → Prop) {b : ℝ≥0∞} :
    b ≤ sInf ((fun q : ℝ≥0 ↦ (q : ℝ≥0∞)) '' {q : ℝ≥0 | Q (q : ℝ)}) ↔
      ∀ p ≥ (0 : ℝ), Q p → b ≤ ENNReal.ofReal p := by
  rw [le_sInf_iff, Set.forall_mem_image]
  refine ⟨fun h p hp hQ ↦ ?_, fun h q hQ ↦ ?_⟩
  · let q : ℝ≥0 := Real.toNNReal p
    have hq : Q (q : ℝ) := by rwa [Real.coe_toNNReal p hp]
    exact @h q hq
  · simpa [ENNReal.ofReal_coe_nnreal] using h (q : ℝ) q.2 hQ

end WeakTractabilityFilterAndHelpers

/-! ### 2. Multivariate Problem Family, Tractability Predicates & Exponents -/

section MultivariateTractability

variable (D : ∀ d : ℕ, Set (EuclideanSpace ℝ (Fin d))) (ρ : ∀ d : ℕ, D d → ℝ)
  {F : ℕ → Type*} [∀ d, NormedAddCommGroup (F d)] [∀ d, NormedSpace ℝ (F d)]
  [∀ d, FunLike (F d) (D d) ℝ] [∀ d, IsLinearFunctionSpace (F d) (D d)]
  [∀ d, MeasurableSpace (F d)]
  (APP : ∀ d, F d →L[ℝ] Lp ℝ 2 (weightedL2Measure (D d) (ρ d)))
  (μ : ∀ d, Measure (F d))

/-! #### Algebraic Tractability Predicates & Exponents -/

/-- **Algebraic Strong Polynomial Tractability (`ALG-SPT`)**: there exist `C > 0` and `p ≥ 0` such
that `n^⋆(ε, d; Λ) ≤ C ε^{-p}` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsAlgSPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-p)

@[grind =] theorem isAlgSPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgSPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-p) := Iff.rfl

/-- **Exponent `ALG-p^⋆(Λ)` of `ALG-SPT`** in `ℝ≥0∞`, equal to the infimum of `p ≥ 0` for which
there exists `C > 0` bounding `n^⋆(ε, d; Λ) ≤ C ε^{-p}` uniformly in `d ≥ 1` and `ε ∈ (0, 1)`
(and `⊤` when `ALG-SPT` fails). -/
noncomputable def algSptExponent (crit : ErrorCriterion) (Λ : InfoClass) : ℝ≥0∞ :=
  sInf ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) ''
    {p : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-(p : ℝ))})

theorem algSptExponent_def (crit : ErrorCriterion) (Λ : InfoClass) :
    algSptExponent D ρ APP μ crit Λ =
      sInf ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) ''
        {p : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-(p : ℝ))}) := (rfl)

/-- `ALG-SPT` holds if and only if its exponent `algSptExponent` is strictly less than `⊤`. -/
theorem isAlgSPT_iff_algSptExponent_lt_top (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgSPT D ρ APP μ crit Λ ↔ algSptExponent D ρ APP μ crit Λ < ⊤ :=
  sInf_coe_lt_top_iff _

theorem algSptExponent_le_ofReal {crit : ErrorCriterion} {Λ : InfoClass} {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-p)) :
    algSptExponent D ρ APP μ crit Λ ≤ ENNReal.ofReal p :=
  sInf_coe_le_ofReal
    (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-q)) hp h

theorem le_algSptExponent_iff {crit : ErrorCriterion} {Λ : InfoClass} {b : ℝ≥0∞} :
    b ≤ algSptExponent D ρ APP μ crit Λ ↔
      ∀ p ≥ (0 : ℝ), (∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-p)) →
        b ≤ ENNReal.ofReal p := by
  rw [algSptExponent_def]
  exact le_sInf_coe_iff (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * ε ^ (-q))

/-- **Algebraic Polynomial Tractability (`ALG-PT`)**: there exist `C > 0` and `p, q ≥ 0` such that
`n^⋆(ε, d; Λ) ≤ C d^q ε^{-p}` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsAlgPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-p)

@[grind =] theorem isAlgPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * (d : ℝ) ^ q * ε ^ (-p) := Iff.rfl

/-- `ALG-SPT` implies `ALG-PT` (taking `q = 0`). -/
theorem IsAlgSPT.isAlgPT {crit : ErrorCriterion} {Λ : InfoClass}
    (h : IsAlgSPT D ρ APP μ crit Λ) : IsAlgPT D ρ APP μ crit Λ := by
  obtain ⟨C, hC, p, hp, hbound⟩ := h
  refine ⟨C, hC, p, hp, 0, le_rfl, fun d hd ε hε ↦ ?_⟩
  simpa using hbound d hd ε hε

/-- **Algebraic Quasi-Polynomial Tractability (`ALG-QPT`)**: there exist `C > 0` and `t ≥ 0` such
that `n^⋆(ε, d; Λ) ≤ C exp(t (1 + ln d) (1 + ln ε⁻¹))` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsAlgQPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
      C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))

@[grind =] theorem isAlgQPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgQPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹)) := Iff.rfl

/-- **Exponent `ALG-t^⋆(Λ)` of `ALG-QPT`** in `ℝ≥0∞`, equal to the infimum of `t ≥ 0` for which
there exists `C > 0` bounding `n^⋆(ε, d; Λ) ≤ C exp(t (1 + ln d) (1 + ln ε⁻¹))` for all `d ≥ 1`
and `ε ∈ (0, 1)` (and `⊤` when `ALG-QPT` fails). -/
noncomputable def algQptExponent (crit : ErrorCriterion) (Λ : InfoClass) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
    {t : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp ((t : ℝ) * (1 + Real.log d) * (1 + Real.log ε⁻¹))})

theorem algQptExponent_def (crit : ErrorCriterion) (Λ : InfoClass) :
    algQptExponent D ρ APP μ crit Λ =
      sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
        {t : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
            C * Real.exp ((t : ℝ) * (1 + Real.log d) * (1 + Real.log ε⁻¹))}) := (rfl)

/-- `ALG-QPT` holds if and only if its exponent `algQptExponent` is strictly less than `⊤`. -/
theorem isAlgQPT_iff_algQptExponent_lt_top (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgQPT D ρ APP μ crit Λ ↔ algQptExponent D ρ APP μ crit Λ < ⊤ :=
  sInf_coe_lt_top_iff _

theorem algQptExponent_le_ofReal {crit : ErrorCriterion} {Λ : InfoClass} {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))) :
    algQptExponent D ρ APP μ crit Λ ≤ ENNReal.ofReal t :=
  sInf_coe_le_ofReal
    (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp (q * (1 + Real.log d) * (1 + Real.log ε⁻¹))) ht h

theorem le_algQptExponent_iff {crit : ErrorCriterion} {Λ : InfoClass} {b : ℝ≥0∞} :
    b ≤ algQptExponent D ρ APP μ crit Λ ↔
      ∀ t ≥ (0 : ℝ), (∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * Real.exp (t * (1 + Real.log d) * (1 + Real.log ε⁻¹))) →
        b ≤ ENNReal.ofReal t := by
  rw [algQptExponent_def]
  exact le_sInf_coe_iff (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
      C * Real.exp (q * (1 + Real.log d) * (1 + Real.log ε⁻¹)))

/-- **Algebraic Uniform Weak Tractability (`ALG-UWT`)**: for all `α, β > 0`,
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / (ε^{-α} + d^β) = 0`. -/
def IsAlgUWT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
    Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
      Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
        ((p.2.1 : ℝ) ^ (-α) + (p.1.1 : ℝ) ^ β))
      weakTractabilityFilter (𝓝 0)

@[grind =] theorem isAlgUWT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgUWT D ρ APP μ crit Λ ↔
      ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
        Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
          Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
            (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
            ((p.2.1 : ℝ) ^ (-α) + (p.1.1 : ℝ) ^ β))
          weakTractabilityFilter (𝓝 0) := Iff.rfl

/-- **Algebraic Weak Tractability (`ALG-WT`)**:
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / (ε⁻¹ + d) = 0`. -/
def IsAlgWT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
    Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
      ((p.2.1 : ℝ)⁻¹ + (p.1.1 : ℝ)))
    weakTractabilityFilter (𝓝 0)

@[grind =] theorem isAlgWT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgWT D ρ APP μ crit Λ ↔
      Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
        Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
          (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
          ((p.2.1 : ℝ)⁻¹ + (p.1.1 : ℝ)))
        weakTractabilityFilter (𝓝 0) := Iff.rfl

theorem isAlgWT_iff_forall_pos (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgWT D ρ APP μ crit Λ ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) →
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
            (ε⁻¹ + (d : ℝ)) < η := by
  rw [isAlgWT_iff]
  exact tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg
    (fun d ε ↦ Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
      (ε⁻¹ + (d : ℝ)))
    fun d _ ε hε ↦ div_nonneg (Real.log_nonneg (le_max_right _ _))
      (add_nonneg (inv_nonneg.2 hε.1.le) (Nat.cast_nonneg d))

/-- **Algebraic `(s, t)`-Weak Tractability (`ALG-(s, t)-WT`)**:
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / (ε^{-s} + d^t) = 0`. -/
def IsAlgSTWT (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) : Prop :=
  Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
    Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
      ((p.2.1 : ℝ) ^ (-s) + (p.1.1 : ℝ) ^ t))
    weakTractabilityFilter (𝓝 0)

@[grind =] theorem isAlgSTWT_iff (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) :
    IsAlgSTWT D ρ APP μ crit Λ s t ↔
      Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
        Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
          (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
          ((p.2.1 : ℝ) ^ (-s) + (p.1.1 : ℝ) ^ t))
        weakTractabilityFilter (𝓝 0) := Iff.rfl

theorem isAlgSTWT_iff_forall_pos (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) :
    IsAlgSTWT D ρ APP μ crit Λ s t ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) →
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
            (ε ^ (-s) + (d : ℝ) ^ t) < η := by
  rw [isAlgSTWT_iff]
  exact tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg
    (fun d ε ↦ Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
      (ε ^ (-s) + (d : ℝ) ^ t))
    fun d hd ε hε ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      exact div_nonneg (Real.log_nonneg (le_max_right _ _))
        (add_nonneg (Real.rpow_pos_of_pos hε.1 (-s)).le (Real.rpow_pos_of_pos hd_pos t).le)

/-- `ALG-(1, 1)-WT` coincides with `ALG-WT`. -/
theorem isAlgSTWT_one_one_iff_isAlgWT (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgSTWT D ρ APP μ crit Λ 1 1 ↔ IsAlgWT D ρ APP μ crit Λ := by
  rw [isAlgSTWT_iff, isAlgWT_iff]
  congr! 3 with p
  rw [Real.rpow_neg_one, Real.rpow_one]

/-- `ALG-UWT` holds if and only if `ALG-(s, t)-WT` holds for all `s, t > 0`. -/
theorem isAlgUWT_iff_forall_isAlgSTWT (crit : ErrorCriterion) (Λ : InfoClass) :
    IsAlgUWT D ρ APP μ crit Λ ↔ ∀ s > (0 : ℝ), ∀ t > (0 : ℝ), IsAlgSTWT D ρ APP μ crit Λ s t :=
  Iff.rfl

/-- **Intractability**: a multivariate problem is intractable if it is not algebraically weakly
tractable (`¬ IsAlgWT`). -/
def IsIntractable (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ¬ IsAlgWT D ρ APP μ crit Λ

@[simp, grind =] theorem isIntractable_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsIntractable D ρ APP μ crit Λ ↔ ¬ IsAlgWT D ρ APP μ crit Λ := Iff.rfl

/-! #### Exponential Tractability Predicates & Exponents -/

/-- **Exponential Strong Polynomial Tractability (`EXP-SPT`)**: there exist `C > 0` and `p ≥ 0`
such that `n^⋆(ε, d; Λ) ≤ C (ln ε⁻¹ + 1)^p` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsExpSPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ p

@[grind =] theorem isExpSPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpSPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * (Real.log ε⁻¹ + 1) ^ p := Iff.rfl

/-- **Exponent `EXP-p^⋆(Λ)` of `EXP-SPT`** in `ℝ≥0∞`, equal to the infimum of `p ≥ 0` for which
there exists `C > 0` bounding `n^⋆(ε, d; Λ) ≤ C (ln ε⁻¹ + 1)^p` uniformly in `d ≥ 1` and
`ε ∈ (0, 1)` (and `⊤` when `EXP-SPT` fails). -/
noncomputable def expSptExponent (crit : ErrorCriterion) (Λ : InfoClass) : ℝ≥0∞ :=
  sInf ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) ''
    {p : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * (Real.log ε⁻¹ + 1) ^ (p : ℝ)})

theorem expSptExponent_def (crit : ErrorCriterion) (Λ : InfoClass) :
    expSptExponent D ρ APP μ crit Λ =
      sInf ((fun p : ℝ≥0 ↦ (p : ℝ≥0∞)) ''
        {p : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
            C * (Real.log ε⁻¹ + 1) ^ (p : ℝ)}) := (rfl)

/-- `EXP-SPT` holds if and only if its exponent `expSptExponent` is strictly less than `⊤`. -/
theorem isExpSPT_iff_expSptExponent_lt_top (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpSPT D ρ APP μ crit Λ ↔ expSptExponent D ρ APP μ crit Λ < ⊤ :=
  sInf_coe_lt_top_iff _

theorem expSptExponent_le_ofReal {crit : ErrorCriterion} {Λ : InfoClass} {p : ℝ} (hp : 0 ≤ p)
    (h : ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ p) :
    expSptExponent D ρ APP μ crit Λ ≤ ENNReal.ofReal p :=
  sInf_coe_le_ofReal
    (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ q) hp h

theorem le_expSptExponent_iff {crit : ErrorCriterion} {Λ : InfoClass} {b : ℝ≥0∞} :
    b ≤ expSptExponent D ρ APP μ crit Λ ↔
      ∀ p ≥ (0 : ℝ), (∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ p) →
        b ≤ ENNReal.ofReal p := by
  rw [expSptExponent_def]
  exact le_sInf_coe_iff (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤ C * (Real.log ε⁻¹ + 1) ^ q)

/-- **Exponential Polynomial Tractability (`EXP-PT`)**: there exist `C > 0` and `p, q ≥ 0` such that
`n^⋆(ε, d; Λ) ≤ C d^q (ln ε⁻¹ + 1)^p` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsExpPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
      C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p

@[grind =] theorem isExpPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ p ≥ (0 : ℝ), ∃ q ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * (d : ℝ) ^ q * (Real.log ε⁻¹ + 1) ^ p := Iff.rfl

/-- `EXP-SPT` implies `EXP-PT` (taking `q = 0`). -/
theorem IsExpSPT.isExpPT {crit : ErrorCriterion} {Λ : InfoClass}
    (h : IsExpSPT D ρ APP μ crit Λ) : IsExpPT D ρ APP μ crit Λ := by
  obtain ⟨C, hC, p, hp, hbound⟩ := h
  refine ⟨C, hC, p, hp, 0, le_rfl, fun d hd ε hε ↦ ?_⟩
  simpa using hbound d hd ε hε

/-- **Exponential Quasi-Polynomial Tractability (`EXP-QPT`)**: there exist `C > 0` and `t ≥ 0` such
that `n^⋆(ε, d; Λ) ≤ C exp(t (1 + ln d) (1 + ln(ln ε⁻¹ + 1)))` for all `d ≥ 1` and `ε ∈ (0, 1)`. -/
def IsExpQPT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
      C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))

@[grind =] theorem isExpQPT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpQPT D ρ APP μ crit Λ ↔
      ∃ C > (0 : ℝ), ∃ t ≥ (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1))) := Iff.rfl

/-- **Exponent `EXP-t^⋆(Λ)` of `EXP-QPT`** in `ℝ≥0∞`, equal to the infimum of `t ≥ 0` for which
there exists `C > 0` bounding `n^⋆(ε, d; Λ) ≤ C exp(t (1 + ln d) (1 + ln(ln ε⁻¹ + 1)))` for all
`d ≥ 1` and `ε ∈ (0, 1)` (and `⊤` when `EXP-QPT` fails). -/
noncomputable def expQptExponent (crit : ErrorCriterion) (Λ : InfoClass) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
    {t : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp ((t : ℝ) * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))})

theorem expQptExponent_def (crit : ErrorCriterion) (Λ : InfoClass) :
    expQptExponent D ρ APP μ crit Λ =
      sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
        {t : ℝ≥0 | ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
            C * Real.exp ((t : ℝ) * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))}) :=
  (rfl)

/-- `EXP-QPT` holds if and only if its exponent `expQptExponent` is strictly less than `⊤`. -/
theorem isExpQPT_iff_expQptExponent_lt_top (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpQPT D ρ APP μ crit Λ ↔ expQptExponent D ρ APP μ crit Λ < ⊤ :=
  sInf_coe_lt_top_iff _

theorem expQptExponent_le_ofReal {crit : ErrorCriterion} {Λ : InfoClass} {t : ℝ} (ht : 0 ≤ t)
    (h : ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))) :
    expQptExponent D ρ APP μ crit Λ ≤ ENNReal.ofReal t :=
  sInf_coe_le_ofReal
    (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
        C * Real.exp (q * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))) ht h

theorem le_expQptExponent_iff {crit : ErrorCriterion} {Λ : InfoClass} {b : ℝ≥0∞} :
    b ≤ expQptExponent D ρ APP μ crit Λ ↔
      ∀ t ≥ (0 : ℝ), (∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
          C * Real.exp (t * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1)))) →
        b ≤ ENNReal.ofReal t := by
  rw [expQptExponent_def]
  exact le_sInf_coe_iff (fun q ↦ ∃ C > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
    (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) ≤
      C * Real.exp (q * (1 + Real.log d) * (1 + Real.log (Real.log ε⁻¹ + 1))))

/-- **Exponential Uniform Weak Tractability (`EXP-UWT`)**: for all `α, β > 0`,
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / ((1 + ln ε⁻¹)^α + d^β) = 0`. -/
def IsExpUWT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
    Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
      Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
        ((1 + Real.log (p.2.1 : ℝ)⁻¹) ^ α + (p.1.1 : ℝ) ^ β))
      weakTractabilityFilter (𝓝 0)

@[grind =] theorem isExpUWT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpUWT D ρ APP μ crit Λ ↔
      ∀ α > (0 : ℝ), ∀ β > (0 : ℝ),
        Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
          Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
            (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
            ((1 + Real.log (p.2.1 : ℝ)⁻¹) ^ α + (p.1.1 : ℝ) ^ β))
          weakTractabilityFilter (𝓝 0) := Iff.rfl

/-- **Exponential Weak Tractability (`EXP-WT`)**:
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / (1 + ln ε⁻¹ + d) = 0`. -/
def IsExpWT (crit : ErrorCriterion) (Λ : InfoClass) : Prop :=
  Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
    Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
      (1 + Real.log (p.2.1 : ℝ)⁻¹ + (p.1.1 : ℝ)))
    weakTractabilityFilter (𝓝 0)

@[grind =] theorem isExpWT_iff (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpWT D ρ APP μ crit Λ ↔
      Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
        Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
          (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
          (1 + Real.log (p.2.1 : ℝ)⁻¹ + (p.1.1 : ℝ)))
        weakTractabilityFilter (𝓝 0) := Iff.rfl

theorem isExpWT_iff_forall_pos (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpWT D ρ APP μ crit Λ ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) →
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
            (1 + Real.log ε⁻¹ + (d : ℝ)) < η := by
  rw [isExpWT_iff]
  exact tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg
    (fun d ε ↦ Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
      (1 + Real.log ε⁻¹ + (d : ℝ)))
    fun d _ ε hε ↦ by
      have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)
      have hden : 0 ≤ 1 + Real.log ε⁻¹ + (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      exact div_nonneg (Real.log_nonneg (le_max_right _ _)) hden

/-- **Exponential `(s, t)`-Weak Tractability (`EXP-(s, t)-WT`)**:
`lim_{ε⁻¹ + d → ∞} (ln n^⋆(ε, d; Λ)) / ((1 + ln ε⁻¹)^s + d^t) = 0`. -/
def IsExpSTWT (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) : Prop :=
  Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
    Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1) (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
      ((1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s + (p.1.1 : ℝ) ^ t))
    weakTractabilityFilter (𝓝 0)

@[grind =] theorem isExpSTWT_iff (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) :
    IsExpSTWT D ρ APP μ crit Λ s t ↔
      Tendsto (fun p : {d : ℕ // 1 ≤ d} × Set.Ioo (0 : ℝ) 1 ↦
        Real.log (max (infoComplexity (D p.1.1) (ρ p.1.1)
          (APP p.1.1) (μ p.1.1) crit Λ p.2.1 : ℝ) 1) /
          ((1 + Real.log (p.2.1 : ℝ)⁻¹) ^ s + (p.1.1 : ℝ) ^ t))
        weakTractabilityFilter (𝓝 0) := Iff.rfl

theorem isExpSTWT_iff_forall_pos (crit : ErrorCriterion) (Λ : InfoClass) (s t : ℝ) :
    IsExpSTWT D ρ APP μ crit Λ s t ↔
      ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        M ≤ ε⁻¹ + (d : ℝ) →
          Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
            ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t) < η := by
  rw [isExpSTWT_iff]
  exact tendsto_weakTractabilityFilter_nhds_zero_iff_of_nonneg
    (fun d ε ↦ Real.log (max (infoComplexity (D d) (ρ d) (APP d) (μ d) crit Λ ε : ℝ) 1) /
      ((1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t))
    fun d hd ε hε ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε.2.le)
      have h1 : 0 < 1 + Real.log ε⁻¹ := by linarith
      exact div_nonneg (Real.log_nonneg (le_max_right _ _))
        (add_nonneg (Real.rpow_pos_of_pos h1 s).le (Real.rpow_pos_of_pos hd_pos t).le)

/-- `EXP-(1, 1)-WT` coincides with `EXP-WT`. -/
theorem isExpSTWT_one_one_iff_isExpWT (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpSTWT D ρ APP μ crit Λ 1 1 ↔ IsExpWT D ρ APP μ crit Λ := by
  rw [isExpSTWT_iff, isExpWT_iff]
  congr! 3 with p
  rw [Real.rpow_one, Real.rpow_one]

/-- `EXP-UWT` holds if and only if `EXP-(s, t)-WT` holds for all `s, t > 0`. -/
theorem isExpUWT_iff_forall_isExpSTWT (crit : ErrorCriterion) (Λ : InfoClass) :
    IsExpUWT D ρ APP μ crit Λ ↔ ∀ s > (0 : ℝ), ∀ t > (0 : ℝ), IsExpSTWT D ρ APP μ crit Λ s t :=
  Iff.rfl

end MultivariateTractability

end Papers.arxiv_2101_05200
