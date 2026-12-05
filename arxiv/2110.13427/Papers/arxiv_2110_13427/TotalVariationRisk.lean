
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. G. Nogales, "Optimal Bayesian Estimation
   of a Regression Curve, a Conditional Density and a Conditional Distribution",
   arXiv:2110.13427v1, https://arxiv.org/abs/2110.13427v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13427.ConditionalDistribution

import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Total-Variation Bayes Risk Bounds for Conditional Distributions

This module complements `Papers.arxiv_2110_13427.ConditionalDistribution` by proving the global
squared total-variation Bayes optimality of $M_n^*$ on binary outcome spaces (`Bool`) and the
universal factor-4 squared total-variation quasi-optimality on arbitrary countably generated
standard Borel spaces.

## Main declarations

- `Papers.arxiv_2110_13427.l2_countable_sup_quasi_optimal`: abstract universal factor-4 $L^2(P)$
  quasi-optimality for a countable supremum of $[0, 1]$-valued targets whose conditional
  expectations match the proposed estimator.
- `Papers.arxiv_2110_13427.tvDist_bool_eq`,
  `Papers.arxiv_2110_13427.bayesCondDistrib_tv_sq_optimal_bool`: exact squared total-variation
  Bayes optimality of $M_n^*$ when $\Omega_2 = \mathrm{Bool}$.
- `Papers.arxiv_2110_13427.DenseEventIndex`, `Papers.arxiv_2110_13427.denseEvent`,
  `Papers.arxiv_2110_13427.tvDist_half_eq_iSup_denseEvent`,
  `Papers.arxiv_2110_13427.bayesCondDistrib_tv_sq_quasi_optimal`: countable algebra approximation
  of total variation on countably generated spaces and universal factor-4 squared total-variation
  quasi-optimality of $M_n^*$ (Theorem 1).

## Source correspondence

- `main.tex` (`arXiv:2110.13427v1`), Section 3 (`Bayes estimator of
  the conditional distribution`, lines 208–266), Theorem 1 (lines 240–254).

## Formalization notes

- Because interchanging the supremum over $A_2 \in \mathcal{A}_2$ with conditional expectation
  fails when $|\Omega_2| \ge 3$ (see `README.md`, `## Formalization Notes`), exact optimality with
  constant $1$ holds on binary outcome spaces (`bayesCondDistrib_tv_sq_optimal_bool`) and
  general countably generated standard Borel spaces satisfy the sharp universal factor-4 bound
  (`bayesCondDistrib_tv_sq_quasi_optimal`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2110_13427

section SupQuasiOptimal

/-- Abstract factor-4 $L^2(P)$ quasi-optimality for a countable supremum of $[0, 1]$-valued
targets whose conditional expectations under a sub-$\sigma$-algebra $m$ match `M_opt`. -/
lemma l2_countable_sup_quasi_optimal
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {ι : Type*} [Countable ι]
    (H M_est M_opt : ι → Ω → ℝ)
    (hH_meas : ∀ i, Measurable (H i))
    (hM_meas : ∀ i, Measurable (M_est i))
    (hopt_meas : ∀ i, Measurable (M_opt i))
    (hH_bdd : ∀ i ω, 0 ≤ H i ω ∧ H i ω ≤ 1)
    (hM_bdd : ∀ i ω, 0 ≤ M_est i ω ∧ M_est i ω ≤ 1)
    (hopt_bdd : ∀ i ω, 0 ≤ M_opt i ω ∧ M_opt i ω ≤ 1)
    (hce : ∀ i, P[fun ω ↦ H i ω - M_est i ω | m] =ᵐ[P] fun ω ↦ M_opt i ω - M_est i ω) :
    ∫ ω, (⨆ i : ι, |M_opt i ω - H i ω|) ^ 2 ∂P ≤
      4 * ∫ ω, (⨆ i : ι, |M_est i ω - H i ω|) ^ 2 ∂P := by
  let D : Ω → ℝ := fun ω ↦ ⨆ i : ι, |M_est i ω - H i ω|
  have hD_meas : Measurable D := by
    refine Measurable.iSup fun i ↦ ?_
    simp_rw [← Real.norm_eq_abs]
    exact ((hM_meas i).sub (hH_meas i)).norm
  have hD_nonneg : ∀ ω, 0 ≤ D ω := fun ω ↦ Real.iSup_nonneg fun i ↦ abs_nonneg _
  have hbdd_i : ∀ ω, BddAbove (Set.range fun j : ι ↦ |M_est j ω - H j ω|) := fun ω ↦
    ⟨2, by rintro _ ⟨j, rfl⟩; rw [abs_le]; constructor <;> linarith [hM_bdd j ω, hH_bdd j ω]⟩
  have hD_le_one : ∀ ω, D ω ≤ 1 := by
    intro ω
    by_cases hι : Nonempty ι
    · exact ciSup_le fun i ↦ by rw [abs_le]; constructor <;> linarith [hM_bdd i ω, hH_bdd i ω]
    · rw [not_nonempty_iff] at hι
      dsimp only [D]
      rw [Real.iSup_of_isEmpty]
      exact zero_le_one
  have hD_mem : MemLp D 2 P :=
    MemLp.of_bound hD_meas.aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hD_nonneg ω)]; exact hD_le_one ω)
  have hD_int : Integrable D P := hD_mem.integrable one_le_two
  have hall_i : ∀ᵐ ω ∂P, ∀ i : ι, |M_opt i ω - M_est i ω| ≤ P[D | m] ω := by
    rw [ae_all_iff]
    intro i
    let fi : Ω → ℝ := fun ω ↦ H i ω - M_est i ω
    have hfi_int : Integrable fi P :=
      Integrable.of_bound (((hH_meas i).sub (hM_meas i)).aestronglyMeasurable) 2
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hH_bdd i ω, hM_bdd i ω])
    have hfi_le_D : fi ≤ D := fun ω ↦
      ((le_abs_self (fi ω)).trans (abs_sub_comm _ _).le).trans (le_ciSup (hbdd_i ω) i)
    have hneg_fi_le_D : -fi ≤ D := fun ω ↦
      ((neg_le_abs (fi ω)).trans (abs_sub_comm _ _).le).trans (le_ciSup (hbdd_i ω) i)
    have hmono1 := condExp_mono hfi_int hD_int (ae_of_all P hfi_le_D) (m := m)
    have hmono2 := condExp_mono hfi_int.neg hD_int (ae_of_all P hneg_fi_le_D) (m := m)
    have hneg_ce := condExp_neg (μ := P) fi m
    filter_upwards [hmono1, hmono2, hneg_ce, hce i] with ω hm1 hm2 hn hc
    dsimp only [fi] at hm2 hn
    rw [Pi.neg_apply, hc] at hn
    rw [hc] at hm1
    rw [hn] at hm2
    exact abs_le.mpr ⟨by linarith, hm1⟩
  let L : Ω → ℝ := fun ω ↦ ⨆ i : ι, |M_opt i ω - H i ω|
  have hL_meas : Measurable L := by
    refine Measurable.iSup fun i ↦ ?_
    simp_rw [← Real.norm_eq_abs]
    exact ((hopt_meas i).sub (hH_meas i)).norm
  have hL_nonneg : ∀ ω, 0 ≤ L ω := fun ω ↦ Real.iSup_nonneg fun i ↦ abs_nonneg _
  have hL_le_one : ∀ ω, L ω ≤ 1 := by
    intro ω
    by_cases hι : Nonempty ι
    · exact ciSup_le fun i ↦ by rw [abs_le]; constructor <;> linarith [hopt_bdd i ω, hH_bdd i ω]
    · rw [not_nonempty_iff] at hι
      dsimp only [L]
      rw [Real.iSup_of_isEmpty]
      exact zero_le_one
  have hLHS_int : Integrable (fun ω ↦ L ω ^ 2) P :=
    Integrable.of_bound (hL_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hL_nonneg ω, hL_le_one ω])
  have hce_nn : 0 ≤ᵐ[P] P[D | m] := condExp_nonneg (ae_of_all P hD_nonneg)
  have hce_bound : ∀ᵐ ω ∂P, ‖P[D | m] ω ^ 2‖ ≤ 1 := by
    have hce_le1 : P[D | m] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have h1 := condExp_mono hD_int (integrable_const (1 : ℝ)) (ae_of_all P hD_le_one) (m := m)
      have h2 := condExp_const (μ := P) hm (1 : ℝ)
      filter_upwards [h1] with ω hω
      simpa [h2] using hω
    filter_upwards [hce_nn, hce_le1] with ω h0 h1
    simp only [Pi.zero_apply] at h0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hce_int : Integrable (fun ω ↦ P[D | m] ω ^ 2) P :=
    Integrable.of_bound ((stronglyMeasurable_condExp.mono hm).pow 2).aestronglyMeasurable 1
      hce_bound
  have hae_sq : ∀ᵐ ω ∂P, L ω ^ 2 ≤ 2 * P[D | m] ω ^ 2 + 2 * D ω ^ 2 := by
    filter_upwards [hall_i, hce_nn] with ω hω h0
    simp only [Pi.zero_apply] at h0
    have hL_le : L ω ≤ P[D | m] ω + D ω := by
      by_cases hι : Nonempty ι
      · refine ciSup_le fun i ↦ ?_
        have htri : |M_opt i ω - H i ω| ≤ |M_opt i ω - M_est i ω| + |M_est i ω - H i ω| := by
          simpa using abs_sub_le (M_opt i ω) (M_est i ω) (H i ω)
        linarith [hω i, le_ciSup (hbdd_i ω) i]
      · rw [not_nonempty_iff] at hι
        dsimp only [L]
        rw [Real.iSup_of_isEmpty]
        exact add_nonneg h0 (hD_nonneg ω)
    have hsq1 : L ω ^ 2 ≤ (P[D | m] ω + D ω) ^ 2 := by nlinarith [hL_nonneg ω]
    have hsq2 : (P[D | m] ω + D ω) ^ 2 ≤ 2 * P[D | m] ω ^ 2 + 2 * D ω ^ 2 := by
      nlinarith [sq_nonneg (P[D | m] ω - D ω)]
    exact hsq1.trans hsq2
  have hRHS_int : Integrable (fun ω ↦ D ω ^ 2) P :=
    Integrable.of_bound (hD_meas.pow_const 2).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [hD_nonneg ω, hD_le_one ω])
  have hce_L2 : ∫ ω, P[D | m] ω ^ 2 ∂P ≤ ∫ ω, D ω ^ 2 ∂P := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      ProbabilityTheory.integral_norm_condExp_sq_le hm hD_mem
  have hsum_int : Integrable (fun ω ↦ 2 * P[D | m] ω ^ 2 + 2 * D ω ^ 2) P :=
    (hce_int.const_mul 2).add (hRHS_int.const_mul 2)
  calc ∫ ω, L ω ^ 2 ∂P
    _ ≤ ∫ ω, (2 * P[D | m] ω ^ 2 + 2 * D ω ^ 2) ∂P :=
        integral_mono_ae hLHS_int hsum_int hae_sq
    _ = 2 * ∫ ω, P[D | m] ω ^ 2 ∂P + 2 * ∫ ω, D ω ^ 2 ∂P := by
        rw [integral_add (hce_int.const_mul 2) (hRHS_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 4 * ∫ ω, D ω ^ 2 ∂P := by linarith

end SupQuasiOptimal

section BinaryAndCountablyGenerated

variable {Θ Ω₁ Ω₂ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂] [Nonempty Ω₂]

/-- On `Bool`, total variation distance between probability measures equals
$2 |\mu(\{\mathrm{true}\}) - \nu(\{\mathrm{true}\})|$. -/
lemma tvDist_bool_eq (μ ν : Measure Bool) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν = 2 * |μ.real {true} - ν.real {true}| := by
  rw [tvDist_eq_two_mul_iSup_abs]
  congr 1
  have hbdd : BddAbove (Set.range fun A : Set Bool ↦
      ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨A, rfl⟩
    dsimp only
    have : Nonempty (MeasurableSet A) := ⟨MeasurableSpace.measurableSet_top⟩
    rw [ciSup_const, abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),
      measureReal_nonneg (μ := ν) (s := A),
      (measureReal_mono (μ := μ) (Set.subset_univ A)).trans_eq probReal_univ,
      (measureReal_mono (μ := ν) (Set.subset_univ A)).trans_eq probReal_univ]
  refine le_antisymm (ciSup_le fun A ↦ ?_) ?_
  · have : Nonempty (MeasurableSet A) := ⟨MeasurableSpace.measurableSet_top⟩
    rw [ciSup_const]
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · have huniv : A = Set.univ := by ext b; cases b <;> simp [ht, hf]
      rw [huniv, probReal_univ, probReal_univ]
      simp
    · have htrue : A = {true} := by ext b; cases b <;> simp [ht, hf]
      rw [htrue]
    · have hfalse : A = {false} := by ext b; cases b <;> simp [ht, hf]
      have hcompl : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      rw [hfalse, hcompl, measureReal_compl (measurableSet_singleton true),
        measureReal_compl (measurableSet_singleton true), probReal_univ, probReal_univ]
      have heq : (1 - μ.real {true}) - (1 - ν.real {true}) = -(μ.real {true} - ν.real {true}) :=
        by ring
      rw [heq, abs_neg]
    · have hemp : A = ∅ := by ext b; cases b <;> simp [ht, hf]
      rw [hemp]
      simp
  · have : Nonempty (MeasurableSet ({true} : Set Bool)) := ⟨measurableSet_singleton true⟩
    calc |μ.real {true} - ν.real {true}|
      _ = ⨆ (_ : MeasurableSet ({true} : Set Bool)), |μ.real {true} - ν.real {true}| :=
          ciSup_const.symm
      _ ≤ ⨆ (A : Set Bool) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
          le_ciSup hbdd {true}

/-- **Theorem 1 (exact squared total-variation Bayes optimality on binary outcome spaces
$\Omega_2 = \mathrm{Bool}$)**: When $\Omega_2 = \mathrm{Bool}$, $M_n^*$ achieves exact minimum
squared total-variation Bayes risk over all Markov kernel estimators $M$. -/
theorem bayesCondDistrib_tv_sq_optimal_bool
    (R : Kernel Θ (Ω₁ × Bool)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Bool) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × Bool) × Ω₁) Bool) [IsMarkovKernel M] :
    ∫ ω, (tvDist (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) / 2) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    ∫ ω, (tvDist (M (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) / 2) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  have h1 : ∀ ω, (tvDist (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) / 2) ^ 2 =
      ((bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω)).real {true} -
        (paramCondDistrib R Q (paramProj ω, futureFst ω)).real {true}) ^ 2 := by
    intro ω
    rw [tvDist_bool_eq, mul_div_cancel_left₀ _ two_ne_zero, sq_abs]
  have h2 : ∀ ω, (tvDist (M (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) / 2) ^ 2 =
      ((M (sampleProj ω, futureFst ω)).real {true} -
        (paramCondDistrib R Q (paramProj ω, futureFst ω)).real {true}) ^ 2 := by
    intro ω
    rw [tvDist_bool_eq, mul_div_cancel_left₀ _ two_ne_zero, sq_abs]
  simp_rw [h1, h2]
  exact bayesCondDistrib_pointwise_optimal R n Q R_post hpost M (measurableSet_singleton true)

/-- Countable index type for finite Boolean combinations of the generating sequence. -/
abbrev DenseEventIndex := Σ k : ℕ, Finset (Fin k → Bool)

/-- Finite Boolean combination of `MeasurableSpace.natGeneratingSequence Ω` indexed by
`p : DenseEventIndex`. -/
noncomputable def denseEvent (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (p : DenseEventIndex) : Set Ω :=
  let g := MeasurableSpace.natGeneratingSequence Ω
  ⋃ f ∈ p.2, ⋂ i : Fin p.1, if f i then g i else (g i)ᶜ

/-- Every set `denseEvent Ω p` is measurable. -/
lemma measurableSet_denseEvent (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (p : DenseEventIndex) :
    MeasurableSet (denseEvent Ω p) := by
  refine Finset.measurableSet_biUnion p.2 fun f _ ↦ MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact MeasurableSpace.measurableSet_natGeneratingSequence j
  · exact (MeasurableSpace.measurableSet_natGeneratingSequence j).compl

private lemma mem_denseEvent_iff (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] (p : DenseEventIndex) (x : Ω) :
    x ∈ denseEvent Ω p ↔
      ∃ f ∈ p.2, ∀ i : Fin p.1,
        x ∈ if f i = true then MeasurableSpace.natGeneratingSequence Ω i
            else (MeasurableSpace.natGeneratingSequence Ω i)ᶜ := by
  simp [denseEvent]

private lemma denseEvent_algebra (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] :
    (∀ A ∈ Set.range (denseEvent Ω), Aᶜ ∈ Set.range (denseEvent Ω)) ∧
    (∀ A ∈ Set.range (denseEvent Ω), ∀ B ∈ Set.range (denseEvent Ω),
      A ∩ B ∈ Set.range (denseEvent Ω)) ∧
    (∀ (N : ℕ) (B : ℕ → Set Ω), (∀ i < N, B i ∈ Set.range (denseEvent Ω)) →
      (⋃ i < N, B i) ∈ Set.range (denseEvent Ω)) ∧
    (Set.range (MeasurableSpace.natGeneratingSequence Ω) ⊆ Set.range (denseEvent Ω)) := by
  classical
  set g := MeasurableSpace.natGeneratingSequence Ω
  let alg : Set (Set Ω) := Set.range (denseEvent Ω)
  have halg_compl : ∀ A ∈ alg, Aᶜ ∈ alg := by
    rintro _ ⟨⟨k, S⟩, rfl⟩
    refine ⟨⟨k, Finset.univ \ S⟩, ?_⟩
    refine Set.ext fun x ↦ ?_
    rw [Set.mem_compl_iff, mem_denseEvent_iff, mem_denseEvent_iff]
    constructor
    · intro hex1 hex2
      obtain ⟨f, hfS, hxf⟩ := hex1
      obtain ⟨f', hf'S, hxf'⟩ := hex2
      have heq : f = f' := funext fun j ↦ by
        have h1j := hxf j; have h2j := hxf' j
        cases hfj : f j <;> cases hf'j : f' j <;> simp_all
      exact (Finset.mem_sdiff.mp hfS).2 (heq ▸ hf'S)
    · intro hx
      refine ⟨fun j ↦ decide (x ∈ g j), ?_, ?_⟩
      · rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hmem ↦ hx ?_⟩
        refine ⟨fun j ↦ decide (x ∈ g j), hmem, fun j ↦ ?_⟩
        by_cases hxj : x ∈ g j <;> simp [g, hxj]
      · intro j
        by_cases hxj : x ∈ g j <;> simp [g, hxj]
  have halg_inter : ∀ A ∈ alg, ∀ B ∈ alg, A ∩ B ∈ alg := by
    rintro _ ⟨⟨k₁, S₁⟩, rfl⟩ _ ⟨⟨k₂, S₂⟩, rfl⟩
    let k := max k₁ k₂
    let r₁ : (Fin k → Bool) → (Fin k₁ → Bool) :=
      fun f i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_left k₁ k₂)⟩
    let r₂ : (Fin k → Bool) → (Fin k₂ → Bool) :=
      fun f i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_right k₁ k₂)⟩
    refine ⟨⟨k, Finset.univ.filter fun f ↦ r₁ f ∈ S₁ ∧ r₂ f ∈ S₂⟩, ?_⟩
    refine Set.ext fun x ↦ ?_
    simp only [denseEvent, Set.mem_inter_iff, Set.mem_iUnion₂, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_iInter, exists_prop]
    constructor
    · intro hex
      rcases hex with ⟨f, hfS, hxf⟩
      rcases hfS with ⟨hf₁S, hf₂S⟩
      refine ⟨⟨r₁ f, hf₁S, ?_⟩, ⟨r₂ f, hf₂S, ?_⟩⟩
      · intro i; exact hxf ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_left k₁ k₂)⟩
      · intro i; exact hxf ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_right k₁ k₂)⟩
    · intro hpair
      rcases hpair with ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩
      rcases hf₁ with ⟨hf₁S, hxf₁⟩
      rcases hf₂ with ⟨hf₂S, hxf₂⟩
      let f : Fin k → Bool := fun j ↦ decide (x ∈ g j.1)
      have hr₁ : r₁ f = f₁ := funext fun i ↦ by
        have h := hxf₁ i; cases hfi : f₁ i <;> simp_all [r₁, f, g]
      have hr₂ : r₂ f = f₂ := funext fun i ↦ by
        have h := hxf₂ i; cases hfi : f₂ i <;> simp_all [r₂, f, g]
      refine ⟨f, ⟨hr₁ ▸ hf₁S, hr₂ ▸ hf₂S⟩, fun j ↦ ?_⟩
      by_cases hxj : x ∈ g j.1 <;> simp [f, g, hxj]
  have halg_union : ∀ A ∈ alg, ∀ B ∈ alg, A ∪ B ∈ alg := by
    intro A hA B hB
    rw [show A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ by rw [Set.compl_inter, compl_compl, compl_compl]]
    exact halg_compl _ (halg_inter _ (halg_compl A hA) _ (halg_compl B hB))
  have halg_biUnion : ∀ (N : ℕ) (B : ℕ → Set Ω), (∀ i < N, B i ∈ alg) →
      (⋃ i < N, B i) ∈ alg := by
    intro N
    induction N with
    | zero =>
      intro B _
      have hemp : (⋃ i < 0, B i) = ∅ := by refine Set.ext fun x ↦ ?_; simp
      rw [hemp]
      exact ⟨⟨0, ∅⟩, by simp [denseEvent]⟩
    | succ N ih =>
      intro B hB
      have hsplit : (⋃ i < N + 1, B i) = (⋃ i < N, B i) ∪ B N := by
        refine Set.ext fun x ↦ ?_
        simp only [Set.mem_iUnion₂, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact Or.inl ⟨i, hlt, hx⟩
          · exact Or.inr hx
        · rintro (⟨i, hlt, hx⟩ | hx)
          · exact ⟨i, Nat.lt_succ_of_lt hlt, hx⟩
          · exact ⟨N, Nat.lt_succ_self N, hx⟩
      rw [hsplit]
      exact halg_union _ (ih B fun i hi ↦ hB i (Nat.lt_succ_of_lt hi)) _ (hB N (Nat.lt_succ_self N))
  have hgen_range : Set.range g ⊆ alg := by
    rintro _ ⟨m, rfl⟩
    refine ⟨⟨m + 1, Finset.univ.filter fun f ↦ f ⟨m, Nat.lt_succ_self m⟩ = true⟩, ?_⟩
    refine Set.ext fun x ↦ ?_
    simp only [denseEvent, Set.mem_iUnion₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iInter, exists_prop]
    constructor
    · intro hex
      rcases hex with ⟨f, hfm, hxf⟩
      simpa [hfm] using hxf ⟨m, Nat.lt_succ_self m⟩
    · intro hxm
      refine ⟨fun j ↦ decide (x ∈ g j.1), ?_, fun j ↦ ?_⟩
      · simp [hxm]
      · by_cases hxj : x ∈ g j.1 <;> simp [g, hxj]
  exact ⟨halg_compl, halg_inter, halg_biUnion, hgen_range⟩

@[instance_reducible]
private noncomputable def approxMeasurableSpace (Ω : Type*) [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurableSpace Ω where
  MeasurableSet' A :=
    ∀ ε > 0, ∃ B ∈ Set.range (denseEvent Ω), (μ + ν) (symmDiff A B) < ENNReal.ofReal ε
  measurableSet_empty ε hε :=
    ⟨∅, ⟨⟨0, ∅⟩, by simp [denseEvent]⟩, by simp [ENNReal.ofReal_pos.mpr hε]⟩
  measurableSet_compl A hA ε hε := by
    obtain ⟨halg_compl, _, _, _⟩ := denseEvent_algebra Ω
    obtain ⟨B, hB, hlt⟩ := hA ε hε
    have hsd : symmDiff Aᶜ Bᶜ = symmDiff A B := by
      refine Set.ext fun x ↦ ?_
      simp [Set.mem_symmDiff]
    exact ⟨Bᶜ, halg_compl B hB, by rwa [hsd]⟩
  measurableSet_iUnion f hf ε hε := by
    obtain ⟨_, _, halg_biUnion, _⟩ := denseEvent_algebra Ω
    have hchoose : ∀ n : ℕ, ∃ B ∈ Set.range (denseEvent Ω),
        (μ + ν) (symmDiff (f n) B) < ENNReal.ofReal (ε / 2 ^ (n + 2)) :=
      fun n ↦ hf n _ (by positivity)
    choose B hB_alg hB_lt using hchoose
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
      rcases hB_alg n with ⟨p, hp⟩; rw [← hp]; exact measurableSet_denseEvent Ω p
    have hsd_sub : symmDiff (⋃ n, f n) (⋃ n, B n) ⊆ ⋃ n, symmDiff (f n) (B n) := by
      intro x hx
      rw [Set.mem_symmDiff, Set.mem_iUnion, Set.mem_iUnion] at hx
      rw [Set.mem_iUnion]
      rcases hx with ⟨⟨n, hn⟩, hnb⟩ | ⟨⟨n, hn⟩, hnf⟩
      · exact ⟨n, Set.mem_symmDiff.mpr (Or.inl ⟨hn, fun h ↦ hnb ⟨n, h⟩⟩)⟩
      · exact ⟨n, Set.mem_symmDiff.mpr (Or.inr ⟨hn, fun h ↦ hnf ⟨n, h⟩⟩)⟩
    have hgeom : (fun n : ℕ ↦ ε / 2 ^ (n + 2)) = fun n : ℕ ↦ (ε / 4) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [pow_add, one_div, inv_pow]; field_simp; ring
    have hsumm : Summable (fun n : ℕ ↦ ε / 2 ^ (n + 2)) := by
      rw [hgeom]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_eq : (∑' n : ℕ, ε / 2 ^ (n + 2)) = ε / 2 := by
      rw [hgeom, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hpart1 : (μ + ν) (symmDiff (⋃ n, f n) (⋃ n, B n)) ≤ ENNReal.ofReal (ε / 2) := by
      calc (μ + ν) (symmDiff (⋃ n, f n) (⋃ n, B n))
        _ ≤ (μ + ν) (⋃ n, symmDiff (f n) (B n)) := measure_mono hsd_sub
        _ ≤ ∑' n, (μ + ν) (symmDiff (f n) (B n)) := measure_iUnion_le _
        _ ≤ ∑' n, ENNReal.ofReal (ε / 2 ^ (n + 2)) :=
            tsum_le_tsum fun n ↦ (hB_lt n).le
        _ = ENNReal.ofReal (∑' n : ℕ, ε / 2 ^ (n + 2)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
        _ = ENNReal.ofReal (ε / 2) := by rw [htsum_eq]
    let V : ℕ → Set Ω := fun N ↦ ⋃ k < N, B k
    have hV_mono : Monotone V := fun _ _ hij ↦
      Set.iUnion_mono fun _ ↦ Set.iUnion_mono' fun hk ↦ ⟨lt_of_lt_of_le hk hij, Subset.rfl⟩
    have hV_union : (⋃ N, V N) = ⋃ n, B n := by
      ext x; simp only [V, Set.mem_iUnion]
      exact ⟨fun ⟨_, k, _, hx⟩ ↦ ⟨k, hx⟩, fun ⟨k, hx⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hx⟩⟩
    have hV_meas : ∀ N, MeasurableSet (V N) := fun N ↦
      MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hB_meas k
    have hfin : (μ + ν) (⋃ n, B n) ≠ ∞ := measure_ne_top (μ + ν) _
    have htend := tendsto_measure_iUnion_atTop (μ := μ + ν) hV_mono
    rw [hV_union] at htend
    have hdiff_tend : Filter.Tendsto (fun N ↦ (μ + ν) ((⋃ n, B n) \ V N))
        Filter.atTop (nhds 0) := by
      have hsub_eq : ∀ N, (μ + ν) ((⋃ n, B n) \ V N) = (μ + ν) (⋃ n, B n) - (μ + ν) (V N) :=
        fun N ↦ measure_sdiff (fun x hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩; exact Set.mem_iUnion.mpr ⟨k, hxk⟩)
          (hV_meas N).nullMeasurableSet (measure_ne_top (μ + ν) _)
      simp_rw [hsub_eq]
      simpa [tsub_self] using ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := (μ + ν) (⋃ n, B n))) htend (Or.inl hfin)
    obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_zero.mp hdiff_tend) (ENNReal.ofReal (ε / 4))
      (ENNReal.ofReal_pos.mpr (by positivity))).exists
    refine ⟨V N, halg_biUnion N B fun k _ ↦ hB_alg k, ?_⟩
    have hsd2 : symmDiff (⋃ n, B n) (V N) = (⋃ n, B n) \ V N :=
      symmDiff_of_ge fun x hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hxk⟩; exact Set.mem_iUnion.mpr ⟨k, hxk⟩
    have hsum_lt : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)
    calc (μ + ν) (symmDiff (⋃ n, f n) (V N))
      _ ≤ (μ + ν) (symmDiff (⋃ n, f n) (⋃ n, B n) ∪ symmDiff (⋃ n, B n) (V N)) :=
          measure_mono (symmDiff_triangle _ _ _)
      _ ≤ (μ + ν) (symmDiff (⋃ n, f n) (⋃ n, B n)) + (μ + ν) (symmDiff (⋃ n, B n) (V N)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := by
          rw [hsd2]; exact add_le_add hpart1 hN
      _ < ENNReal.ofReal ε := hsum_lt

/-- On any countably generated measurable space, half the total variation distance between two
probability measures equals the supremum over `denseEvent`. -/
theorem tvDist_half_eq_iSup_denseEvent {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 =
      ⨆ p : DenseEventIndex, |μ.real (denseEvent Ω p) - ν.real (denseEvent Ω p)| := by
  have hall_approx : ∀ A, MeasurableSet A → ∀ ε > 0, ∃ B ∈ Set.range (denseEvent Ω),
      (μ + ν) (symmDiff A B) < ENNReal.ofReal ε := by
    intro A hA
    obtain ⟨_, _, _, hgen_range⟩ := denseEvent_algebra Ω
    have hgen := MeasurableSpace.generateFrom_natGeneratingSequence (α := Ω)
    rw [← hgen] at hA
    exact MeasurableSpace.generateFrom_le (m := approxMeasurableSpace Ω μ ν) (fun B hB ε hε ↦
      ⟨B, hgen_range hB, by simp [ENNReal.ofReal_pos.mpr hε]⟩) A hA
  have hbdd_p : BddAbove (Set.range fun p : DenseEventIndex ↦
      |μ.real (denseEvent Ω p) - ν.real (denseEvent Ω p)|) :=
    ⟨2, by rintro _ ⟨p, rfl⟩; rw [abs_le]; constructor <;>
      linarith [measureReal_nonneg (μ := μ) (s := denseEvent Ω p),
        measureReal_nonneg (μ := ν) (s := denseEvent Ω p),
        (measureReal_mono (Set.subset_univ (denseEvent Ω p)) (μ := μ)).trans_eq probReal_univ,
        (measureReal_mono (Set.subset_univ (denseEvent Ω p)) (μ := ν)).trans_eq probReal_univ]⟩
  rw [← tvDist_half_eq_iSup_abs]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · have : Nonempty (MeasurableSet A) := ⟨hA⟩
      rw [ciSup_const]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨p, rfl⟩, hB_sd⟩ := hall_approx A hA (ε / 2) (half_pos hε)
      have hsd_bound : ∀ (ρ : Measure Ω) [IsFiniteMeasure ρ],
          ρ ≤ μ + ν → |ρ.real A - ρ.real (denseEvent Ω p)| ≤
            (μ + ν).real (symmDiff A (denseEvent Ω p)) := by
        intro ρ _ hρ
        have hsub : ∀ U V : Set Ω, ρ U ≤ ρ V + ρ (symmDiff U V) := fun U V ↦
          (measure_mono fun x hx ↦ by
            by_cases hxv : x ∈ V
            · exact Or.inl hxv
            · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxv⟩))).trans (measure_union_le _ _)
        have h1 := hsub A (denseEvent Ω p)
        have h2 := symmDiff_comm A (denseEvent Ω p) ▸ hsub (denseEvent Ω p) A
        have h1r := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
        have h2r := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1r h2r
        have hle_sum : ρ.real (symmDiff A (denseEvent Ω p)) ≤
            (μ + ν).real (symmDiff A (denseEvent Ω p)) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (hρ _)
        rw [← measureReal_def, ← measureReal_def, ← measureReal_def] at h1r h2r
        rw [abs_le]; constructor <;> linarith
      have hμ_diff := hsd_bound μ (Measure.le_iff.mpr fun s _ ↦ le_self_add)
      have hν_diff := hsd_bound ν (Measure.le_iff.mpr fun s _ ↦ le_add_self)
      have hsd_lt : (μ + ν).real (symmDiff A (denseEvent Ω p)) ≤ ε / 2 := by
        have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hB_sd
        rw [ENNReal.toReal_ofReal (half_pos hε).le] at hlt
        exact hlt.le
      have htri1 := abs_sub_le (μ.real A) (μ.real (denseEvent Ω p)) (ν.real A)
      have htri2 := abs_sub_le (μ.real (denseEvent Ω p)) (ν.real (denseEvent Ω p)) (ν.real A)
      have hswap := abs_sub_comm (ν.real (denseEvent Ω p)) (ν.real A)
      have hle_sup := le_ciSup hbdd_p p
      linarith
    · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
      rw [Real.iSup_of_isEmpty]
      exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · refine ciSup_le fun p ↦ ?_
    have hbdd_A : BddAbove (Set.range fun A : Set Ω ↦
        ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) :=
      ⟨2, by
        rintro _ ⟨A, rfl⟩
        dsimp only
        by_cases hA : MeasurableSet A
        · have : Nonempty (MeasurableSet A) := ⟨hA⟩
          rw [ciSup_const, abs_le]
          constructor <;>
            linarith [measureReal_nonneg (μ := μ) (s := A), measureReal_nonneg (μ := ν) (s := A),
              (measureReal_mono (Set.subset_univ A) (μ := μ)).trans_eq probReal_univ,
              (measureReal_mono (Set.subset_univ A) (μ := ν)).trans_eq probReal_univ]
        · have : IsEmpty (MeasurableSet A) := ⟨hA⟩
          rw [Real.iSup_of_isEmpty]
          norm_num⟩
    have : Nonempty (MeasurableSet (denseEvent Ω p)) := ⟨measurableSet_denseEvent Ω p⟩
    calc |μ.real (denseEvent Ω p) - ν.real (denseEvent Ω p)|
      _ = ⨆ (_ : MeasurableSet (denseEvent Ω p)),
            |μ.real (denseEvent Ω p) - ν.real (denseEvent Ω p)| :=
          ciSup_const.symm
      _ ≤ ⨆ (A : Set Ω) (_ : MeasurableSet A), |μ.real A - ν.real A| :=
          le_ciSup hbdd_A (denseEvent Ω p)

/-- **Theorem 1 (universal squared total-variation quasi-optimality)**:
On any countably generated standard Borel space $\Omega_2$, the posterior predictive conditional
distribution kernel $M_n^*$ achieves squared total-variation Bayes risk within the universal
factor $4$ of the infimum over all Markov kernel estimators $M$. -/
theorem bayesCondDistrib_tv_sq_quasi_optimal
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R] (n : ℕ)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (R_post : Kernel (Fin n → Ω₁ × Ω₂) Θ) [IsMarkovKernel R_post]
    (hpost : IsPosteriorKernel R n Q R_post)
    (M : Kernel ((Fin n → Ω₁ × Ω₂) × Ω₁) Ω₂) [IsMarkovKernel M] :
    ∫ ω, tvDist (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) ^ 2
      ∂(extendedJointMeasure R n Q) ≤
    4 * ∫ ω, tvDist (M (sampleProj ω, futureFst ω))
      (paramCondDistrib R Q (paramProj ω, futureFst ω)) ^ 2
      ∂(extendedJointMeasure R n Q) := by
  let P := extendedJointMeasure R n Q
  let Y : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → (Fin n → Ω₁ × Ω₂) × Ω₁ :=
    fun ω ↦ (sampleProj ω, futureFst ω)
  have hY : Measurable Y := measurable_sampleProj.prodMk measurable_futureFst
  have hsq_eq : ∀ (μ ν : Measure Ω₂) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      tvDist μ ν ^ 2 =
        4 * (⨆ p : DenseEventIndex,
          |μ.real (denseEvent Ω₂ p) - ν.real (denseEvent Ω₂ p)|) ^ 2 := by
    intro μ ν _ _
    have h := tvDist_half_eq_iSup_denseEvent μ ν
    have h2 : tvDist μ ν =
        2 * ⨆ p : DenseEventIndex,
          |μ.real (denseEvent Ω₂ p) - ν.real (denseEvent Ω₂ p)| := by linarith
    rw [h2]; ring
  simp_rw [hsq_eq, integral_const_mul]
  have hmain := l2_countable_sup_quasi_optimal P hY.comap_le
    (fun p ω ↦ (paramCondDistrib R Q (paramProj ω, futureFst ω)).real (denseEvent Ω₂ p))
    (fun p ω ↦ (M (sampleProj ω, futureFst ω)).real (denseEvent Ω₂ p))
    (fun p ω ↦ (bayesCondDistrib R n Q R_post (sampleProj ω, futureFst ω)).real (denseEvent Ω₂ p))
    (fun p ↦ (Kernel.measurable_coe _ (measurableSet_denseEvent Ω₂ p)).ennreal_toReal.comp
      ((measurable_paramProj (n := n) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (Θ := Θ)).prodMk
        measurable_futureFst))
    (fun p ↦ (Kernel.measurable_coe _ (measurableSet_denseEvent Ω₂ p)).ennreal_toReal.comp hY)
    (fun p ↦ (Kernel.measurable_coe _ (measurableSet_denseEvent Ω₂ p)).ennreal_toReal.comp hY)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun _ _ ↦ ⟨measureReal_nonneg,
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
    (fun p ↦ condExp_paramCondDistrib_real_sub_eq R n Q R_post hpost M
      (measurableSet_denseEvent Ω₂ p))
  linarith

end BinaryAndCountablyGenerated

end Papers.arxiv_2110_13427
