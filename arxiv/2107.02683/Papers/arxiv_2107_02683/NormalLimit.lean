module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, Joona Karjalainen,
   Lasse Leskelä, "Normal and stable approximation to subgraph counts in superpositions of
   Bernoulli random graphs", arXiv:2107.02683, https://arxiv.org/abs/2107.02683, DOI:
   https://doi.org/10.1017/jpr.2023.48. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02683.CliqueBounds
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Normal Approximation to Subgraph Counts in Superpositions of Bernoulli Random Graphs

Coupling-to-i.i.d. Slutsky reduction (`(𝒩_F - S_F) / m^γ → 0` in probability and
`|E[𝒩_F] - m E[N_F]| / √m → 0`), second-moment characterizations for balanced subgraphs, and
asymptotic normality of subgraph counts (`Theorem 1`) together with its sharpened clique
specialization (`Remark 2`).

All results are proved under standard Lean axioms.

## Main declarations

- `isBigO_of_tendsto_div`, `tendsto_atTop_of_tendsto_div`
- `tendstoInMeasure_div_rpow_superposition_sub_sum`,
  `tendsto_abs_integral_superposition_sub_sum_div_sqrt_zero`
- `memLp_two_singleCopyCount_iff_integrable_sq_condExpCopyCount`,
  `integrable_sq_condExpCopyCount_iff_integrable_pow`,
  `memLp_two_singleCopyCount_iff_integrable_pow`
- `isVertexConnected_two_completeGraph`, `normal_limit_of_poly`,
  `normal_limit_B`, `remark_clique_normal`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 1.2
(`Theorem \ref{normal_limit_B}`, `\eqref{2021-06-29}`, `Remark \ref{remark-1}`,
`\eqref{2021-06-23}`, `Remark \ref{remark-clique_normal}`, `\eqref{2021-06-22+11}`) and
Section 2.1 (proofs of `Theorem \ref{normal_limit_B}`, `Remark \ref{remark-1}`, and
`Remark \ref{remark-clique_normal}`).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Scaling Helpers and Measurability/Integrability of Coupled Counts -/

section ScalingAndMeasurability

/-- If `n_k → ∞` and `m_k / n_k → ν`, then `m_k = O(n_k)`. -/
theorem isBigO_of_tendsto_div {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ}
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν)) :
    (fun k ↦ (m k : ℝ)) =O[atTop] fun k ↦ (n k : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|ν| + 1, ?_⟩
  have hlt : ∀ᶠ k in atTop, (m k : ℝ) / (n k : ℝ) < |ν| + 1 :=
    hdiv.eventually (Iio_mem_nhds (lt_of_le_of_lt (le_abs_self ν) (lt_add_one |ν|)))
  filter_upwards [hn.eventually_ge_atTop 1, hlt] with k hnk hk
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact ((div_lt_iff₀ hnk_pos).mp hk).le

/-- If `n_k → ∞`, `0 < ν`, and `m_k / n_k → ν`, then `m_k → ∞`. -/
theorem tendsto_atTop_of_tendsto_div {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ}
    (hν : 0 < ν) (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν)) :
    Tendsto m atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hhalf : 0 < ν / 2 := half_pos hν
  have hgt : ∀ᶠ k in atTop, ν / 2 < (m k : ℝ) / (n k : ℝ) :=
    hdiv.eventually (Ioi_mem_nhds (half_lt_self hν))
  let N : ℕ := max 1 ⌈(B : ℝ) / (ν / 2)⌉₊
  filter_upwards [hn.eventually_ge_atTop N, hgt] with k hnk hk
  have hnk1 : 1 ≤ n k := (le_max_left 1 _).trans hnk
  have hnk_ceil : ⌈(B : ℝ) / (ν / 2)⌉₊ ≤ n k := (le_max_right 1 _).trans hnk
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk1
  have hB_le : (B : ℝ) ≤ (ν / 2) * (n k : ℝ) := by
    have h1 : (B : ℝ) / (ν / 2) ≤ (n k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hnk_ceil)
    have h2 := (div_le_iff₀ hhalf).mp h1
    linarith
  have hm_gt : (ν / 2) * (n k : ℝ) < (m k : ℝ) := (lt_div_iff₀ hnk_pos).mp hk
  exact Nat.cast_le.mp (hB_le.trans hm_gt.le)

private lemma choose_le_pow (n v : ℕ) : n.choose v ≤ n ^ v := by
  calc n.choose v ≤ n.choose v * v.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos v)
    _ = n.descFactorial v := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ v := Nat.descFactorial_le_pow n v

private lemma pow_le_pow_mul_factorial_mul_choose {x v : ℕ} (hvx : v ≤ x) :
    x ^ v ≤ v ^ v * v.factorial * x.choose v := by
  have hstep : ∀ i ∈ Finset.range v, x ≤ v * (x - i) := by
    intro i hi
    have hiv : i + 1 ≤ v := Finset.mem_range.mp hi
    have h1 : v * i ≤ v * (v - 1) := Nat.mul_le_mul_left v (by omega)
    have h2 : v * (v - 1) ≤ (v - 1) * x := by
      rw [mul_comm v (v - 1)]
      exact Nat.mul_le_mul_left (v - 1) hvx
    have h3 : x + (v - 1) * x = v * x := by
      calc x + (v - 1) * x = (1 + (v - 1)) * x := by ring
        _ = v * x := by rw [show 1 + (v - 1) = v by omega]
    have h4 : v * (x - i) + v * i = v * x := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  calc x ^ v = ∏ _i ∈ Finset.range v, x := by simp
    _ ≤ ∏ i ∈ Finset.range v, (v * (x - i)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) hstep
    _ = v ^ v * x.descFactorial v := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Nat.descFactorial_eq_prod_range]
    _ = v ^ v * v.factorial * x.choose v := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

private lemma copyCount_le_copyCount_top {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (F : SimpleGraph W) :
    G.copyCount F ≤ (⊤ : SimpleGraph V).copyCount F := by
  classical
  rw [copyCount_eq_card_top_subgraphs, copyCount_eq_card_top_subgraphs]
  exact Finset.card_le_card fun H hH ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    exact ⟨hH.1, hH.2.trans (by simp)⟩

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ S, f i a) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr (ae_of_all _ fun a ↦ by simp [Finset.sum_insert hi])

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]

private lemma measureReal_ge_le_inv_mul_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hnn : ∀ a, 0 ≤ f a) (hm : Measurable f) {c : ℝ} (hc : 0 < c) :
    μ.real {a | c ≤ f a} ≤ c⁻¹ * ∫ a, f a ∂μ := by
  have hmS : MeasurableSet {a | c ≤ f a} := hm measurableSet_Ici
  have h1 : ∫ _ in {a | c ≤ f a}, c ∂μ ≤ ∫ a in {a | c ≤ f a}, f a ∂μ :=
    setIntegral_mono_on integrableOn_const hf.integrableOn hmS fun _ ha ↦ ha
  have h2 : ∫ a in {a | c ≤ f a}, f a ∂μ ≤ ∫ a, f a ∂μ :=
    setIntegral_le_integral hf (ae_of_all _ hnn)
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  exact h1.trans h2

private lemma measurable_superpositionCopyCount_real {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n m : ℕ) :
    Measurable (fun ω : SuperpositionSpace Ω₀ n ↦
      (superpositionCopyCount F X Q n m ω : ℝ)) := by
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (superpositionCopyCount F X Q n m ω : ℝ)) =
      (fun G : SimpleGraph (Fin n) ↦ (G.copyCount F : ℝ)) ∘ superpositionGraph X Q n m := by
    ext ω; simp [superpositionCopyCount_def]
  rw [hfn]
  exact (measurable_of_countable _).comp (measurable_superpositionGraph hXQ n m)

private lemma integrable_superpositionCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (n m : ℕ) :
    Integrable (fun ω ↦ (superpositionCopyCount F X Q n m ω : ℝ))
      (superpositionMeasure P₀ n) := by
  refine Integrable.of_bound
    (measurable_superpositionCopyCount_real F hXQ n m).aestronglyMeasurable
    ((⊤ : SimpleGraph (Fin n)).copyCount F : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), superpositionCopyCount_def]
  exact Nat.cast_le.mpr (copyCount_le_copyCount_top _ F)

private lemma measurable_truncatedLayerCopyCount_real {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n i : ℕ) :
    Measurable (fun ω : SuperpositionSpace Ω₀ n ↦
      (truncatedLayerCopyCount F X Q n i ω : ℝ)) := by
  have hXQ_min : Measurable (fun ω₀ ↦ (min (X ω₀) n, Q ω₀)) :=
    ((measurable_fst.comp hXQ).min measurable_const).prodMk (measurable_snd.comp hXQ)
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (truncatedLayerCopyCount F X Q n i ω : ℝ)) =
      fun ω ↦ (singleCopyCount F (fun ω₀ ↦ min (X ω₀) n) Q (ω.1 i) : ℝ) := by
    ext ω; rw [truncatedLayerCopyCount_def, singleCopyCount_def]
  rw [hfn]
  exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_singleCopyCount F hXQ_min)).comp
    ((measurable_pi_apply i).comp measurable_fst)

private lemma integrable_sumTruncatedLayerCopyCount {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (n m : ℕ) :
    Integrable (fun ω ↦ (sumTruncatedLayerCopyCount F X Q n m ω : ℝ))
      (superpositionMeasure P₀ n) := by
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (sumTruncatedLayerCopyCount F X Q n m ω : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.range m, (truncatedLayerCopyCount F X Q n i ω : ℝ) := by
    ext ω; rw [sumTruncatedLayerCopyCount_def, Nat.cast_sum]
  rw [hfn]
  refine integrable_sum_finset _ fun i _ ↦ ?_
  refine Integrable.of_bound
    (measurable_truncatedLayerCopyCount_real F hXQ n i).aestronglyMeasurable
    ((⊤ : SimpleGraph (Fin n)).copyCount F : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), truncatedLayerCopyCount_def]
  refine Nat.cast_le.mpr ?_
  exact (copyCount_le_copyCount_top _ F).trans
    (copyCount_le_of_embedding
      { toEmbedding := Fin.castLEEmb (Nat.min_le_right _ _)
        map_rel_iff' := by simp [Fin.ext_iff] } F)

private lemma integrable_sumLayerCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hN1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀))
    (n m : ℕ) :
    Integrable (fun ω ↦ (sumLayerCopyCount F X Q m ω : ℝ)) (superpositionMeasure P₀ n) := by
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (sumLayerCopyCount F X Q m ω : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.range m, (layerCopyCount F X Q i ω : ℝ) := by
    ext ω; rw [sumLayerCopyCount_def, Nat.cast_sum]
  rw [hfn]
  refine integrable_sum_finset _ fun i _ ↦ ?_
  have hcomp : (fun ω : SuperpositionSpace Ω₀ n ↦ (layerCopyCount F X Q i ω : ℝ)) =
      (fun s : LayerSample Ω₀ ↦ (singleCopyCount F X Q s : ℝ)) ∘ (fun ω ↦ ω.1 i) := by
    ext ω; simp [layerCopyCount_def]
  rw [hcomp]
  exact (measurePreserving_layerSample P₀ n i).integrable_comp_of_integrable hN1

private lemma integral_sumLayerCopyCount_eq {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hN1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀))
    (n m : ℕ) :
    ∫ ω, (sumLayerCopyCount F X Q m ω : ℝ) ∂(superpositionMeasure P₀ n) =
      (m : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) := by
  have hint_layer (i : ℕ) : Integrable (fun ω : SuperpositionSpace Ω₀ n ↦
      (layerCopyCount F X Q i ω : ℝ)) (superpositionMeasure P₀ n) := by
    have hcomp : (fun ω : SuperpositionSpace Ω₀ n ↦ (layerCopyCount F X Q i ω : ℝ)) =
        (fun s : LayerSample Ω₀ ↦ (singleCopyCount F X Q s : ℝ)) ∘ (fun ω ↦ ω.1 i) := by
      ext ω; simp [layerCopyCount_def]
    rw [hcomp]
    exact (measurePreserving_layerSample P₀ n i).integrable_comp_of_integrable hN1
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (sumLayerCopyCount F X Q m ω : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.range m, (layerCopyCount F X Q i ω : ℝ) := by
    ext ω; rw [sumLayerCopyCount_def, Nat.cast_sum]
  rw [hfn, integral_finsetSum _ fun i _ ↦ hint_layer i]
  have heach (i : ℕ) : ∫ ω, (layerCopyCount F X Q i ω : ℝ) ∂(superpositionMeasure P₀ n) =
      ∫ s, (singleCopyCount F X Q s : ℝ) ∂(layerMeasure P₀) := by
    change ∫ ω, ((fun s : LayerSample Ω₀ ↦ (singleCopyCount F X Q s : ℝ)) (ω.1 i))
      ∂(superpositionMeasure P₀ n) = _
    exact integral_comp_measurePreserving (measurePreserving_layerSample P₀ n i)
      hN1.aestronglyMeasurable
  simp [heach, Finset.sum_const, nsmul_eq_mul]

private lemma integral_sumLayerCopyCount_sub_truncated_le {W Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hN1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀))
    (n m : ℕ) :
    |∫ ω, (sumTruncatedLayerCopyCount F X Q n m ω : ℝ) ∂(superpositionMeasure P₀ n) -
        ∫ ω, (sumLayerCopyCount F X Q m ω : ℝ) ∂(superpositionMeasure P₀ n)| ≤
      (m : ℝ) * ∫ s, ({s : LayerSample Ω₀ | n < X s.1}.indicator
        (fun s ↦ (singleCopyCount F X Q s : ℝ)) s) ∂(layerMeasure P₀) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hint_sum := integrable_sumLayerCopyCount P₀ F hN1 n m
  have hint_trunc := integrable_sumTruncatedLayerCopyCount P₀ F hXQ n m
  have htrunc_le_sum : ∀ ω : SuperpositionSpace Ω₀ n,
      (sumTruncatedLayerCopyCount F X Q n m ω : ℝ) ≤
        (sumLayerCopyCount F X Q m ω : ℝ) := fun ω ↦ by
    rw [sumTruncatedLayerCopyCount_def, sumLayerCopyCount_def]
    exact_mod_cast Finset.sum_le_sum fun i _ ↦
      truncatedLayerCopyCount_le_layerCopyCount F X Q n i ω
  rw [abs_sub_comm, ← integral_sub hint_sum hint_trunc,
    abs_of_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (htrunc_le_sum ω))]
  let indN : LayerSample Ω₀ → ℝ :=
    {s : LayerSample Ω₀ | n < X s.1}.indicator (fun s ↦ (singleCopyCount F X Q s : ℝ))
  have hint_indN : Integrable indN (layerMeasure P₀) :=
    hN1.indicator ((hX.comp measurable_fst) measurableSet_Ioi)
  have hint_ind_comp (i : ℕ) : Integrable
      (fun ω : SuperpositionSpace Ω₀ n ↦ indN (ω.1 i)) (superpositionMeasure P₀ n) :=
    (measurePreserving_layerSample P₀ n i).integrable_comp_of_integrable hint_indN
  have hpt : ∀ ω : SuperpositionSpace Ω₀ n,
      (sumLayerCopyCount F X Q m ω : ℝ) - (sumTruncatedLayerCopyCount F X Q n m ω : ℝ) ≤
        ∑ i ∈ Finset.range m, indN (ω.1 i) := fun ω ↦ by
    rw [sumLayerCopyCount_def, sumTruncatedLayerCopyCount_def, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [indN]
    rw [Set.indicator_apply]
    split_ifs with hgt
    · rw [layerCopyCount_def]
      linarith [show (0 : ℝ) ≤ (truncatedLayerCopyCount F X Q n i ω : ℝ) from Nat.cast_nonneg _]
    · have hle : X (ω.1 i).1 ≤ n := le_of_not_gt hgt
      rw [truncatedLayerCopyCount_eq_of_le F X Q hle, sub_self]
  calc ∫ ω, ((sumLayerCopyCount F X Q m ω : ℝ) -
          (sumTruncatedLayerCopyCount F X Q n m ω : ℝ)) ∂(superpositionMeasure P₀ n)
      ≤ ∫ ω, (∑ i ∈ Finset.range m, indN (ω.1 i)) ∂(superpositionMeasure P₀ n) :=
        integral_mono (hint_sum.sub hint_trunc)
          (integrable_sum_finset _ fun i _ ↦ hint_ind_comp i) hpt
    _ = ∑ i ∈ Finset.range m, ∫ ω, indN (ω.1 i) ∂(superpositionMeasure P₀ n) :=
        integral_finsetSum _ fun i _ ↦ hint_ind_comp i
    _ = (m : ℝ) * ∫ s, indN s ∂(layerMeasure P₀) := by
        have heach (i : ℕ) : ∫ ω, indN (ω.1 i) ∂(superpositionMeasure P₀ n) =
            ∫ s, indN s ∂(layerMeasure P₀) :=
          integral_comp_measurePreserving (measurePreserving_layerSample P₀ n i)
            hint_indN.aestronglyMeasurable
        simp [heach, Finset.sum_const, nsmul_eq_mul]

private lemma measurable_coloredPolyCopyCount_real {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) (n m : ℕ) :
    Measurable (fun ω : SuperpositionSpace Ω₀ n ↦
      (coloredPolyCopyCount F X Q n m ω : ℝ)) := by
  classical
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (F ≃g H.coe)
  have hfn : (fun ω : SuperpositionSpace Ω₀ n ↦ (coloredPolyCopyCount F X Q n m ω : ℝ)) =
      fun ω ↦ ∑ H ∈ T, (polyColoringCount H X Q m ω : ℝ) := by
    ext ω; rw [coloredPolyCopyCount_def]; simp [T]
  rw [hfn]
  refine Finset.measurable_sum T fun H _ ↦ ?_
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  have hpoly_eq : (fun ω : SuperpositionSpace Ω₀ n ↦ (polyColoringCount H X Q m ω : ℝ)) =
      fun ω ↦ ∑ c : H.edgeSet → Fin m,
        if (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
          ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂ then (1 : ℝ) else 0 := by
    ext ω; rw [polyColoringCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  rw [hpoly_eq]
  refine Finset.measurable_sum _ fun c _ ↦ Measurable.ite ?_
    (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ)))
  have hset : {ω : SuperpositionSpace Ω₀ n |
      (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
        ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂} =
      (⋂ e ∈ (Finset.univ : Finset H.edgeSet), {ω : SuperpositionSpace Ω₀ n |
        e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet}) ∩
        {ω : SuperpositionSpace Ω₀ n | ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂} := by
    ext ω; simp
  rw [hset]
  refine MeasurableSet.inter
    (Finset.measurableSet_biInter (Finset.univ : Finset H.edgeSet) fun e _ ↦ ?_)
    (MeasurableSet.const _)
  rcases e with ⟨e, heH⟩
  induction e using Sym2.ind with | _ u v =>
  have hedge : {ω : SuperpositionSpace Ω₀ n |
      s(u, v) ∈ (layerGraph X Q n (c ⟨s(u, v), heH⟩).val ω).edgeSet} =
      (fun ω ↦ (layerGraph X Q n (c ⟨s(u, v), heH⟩).val ω).Adj u v) ⁻¹' {True} := by
    ext; simp
  rw [hedge]
  exact (SimpleGraph.measurable_iff_adj.mp
    (measurable_layerGraph hXQ n (c ⟨s(u, v), heH⟩).val) u v)
    (measurableSet_singleton True)

private lemma integrable_coloredPolyCopyCount {W Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (n m : ℕ) :
    Integrable (fun ω ↦ (coloredPolyCopyCount F X Q n m ω : ℝ))
      (superpositionMeasure P₀ n) := by
  classical
  let T := Finset.univ.filter fun H : (⊤ : SimpleGraph (Fin n)).Subgraph ↦ Nonempty (F ≃g H.coe)
  refine Integrable.of_bound
    (measurable_coloredPolyCopyCount_real F hXQ n m).aestronglyMeasurable
    (∑ H ∈ T, ((m ^ H.edgeSet.ncard : ℕ) : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), coloredPolyCopyCount_def, ← Nat.cast_sum]
  refine Nat.cast_le.mpr (Finset.sum_le_sum fun H _ ↦ ?_)
  rw [polyColoringCount_def]
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  calc #{c : H.edgeSet → Fin m |
          (∀ e : H.edgeSet, e.1 ∈ (layerGraph X Q n (c e).val ω).edgeSet) ∧
          ∃ e₁ e₂ : H.edgeSet, c e₁ ≠ c e₂}
      ≤ Fintype.card (H.edgeSet → Fin m) := Finset.card_filter_le _ _
    _ = m ^ Fintype.card H.edgeSet := by simp
    _ = m ^ H.edgeSet.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end ScalingAndMeasurability

/-! ### 2. Coupling-to-i.i.d. Reduction in Probability and in Expectation -/

section CouplingBridge

/-- Coupling-error convergence in probability: if `F` is `2`-vertex-connected, `E[X] < ∞`,
`n_k → ∞`, `m_k / n_k → ν > 0`, `0 < γ`, and `n_k^{v_F - γ} h_F(n_k, m_k) → 0`, then
`(𝒩_F - S_F) / m_k^γ → 0` in probability under `superpositionMeasure P₀ (n k)`. -/
theorem tendstoInMeasure_div_rpow_superposition_sub_sum
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {γ : ℝ} (hγ : 0 < γ)
    (hpoly : Tendsto (fun k ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - γ) * expectedPolyColorings F X Q (n k) (m k) P₀)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (superpositionMeasure P₀ (n k)).real
      {ω | ε ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
        (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ γ|})
      atTop (𝓝 0) := by
  have hm : Tendsto m atTop atTop := tendsto_atTop_of_tendsto_div hn hν hdiv
  have htrunc := tendsto_measureReal_sumTruncatedLayerCopyCount_ne_of_div P₀ F hXQ hXint hn hdiv
  have hgt_div : ∀ᶠ k in atTop, ν / 2 < (m k : ℝ) / (n k : ℝ) :=
    hdiv.eventually (Ioi_mem_nhds (half_lt_self hν))
  let C : ℝ := (copyConst F : ℝ) / (ε * (ν / 2) ^ γ)
  have hhalf_pos : 0 < ν / 2 := half_pos hν
  have hpoly_scaled : Tendsto (fun k ↦
      (superpositionMeasure P₀ (n k)).real
        {ω | sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠
          sumLayerCopyCount F X Q (m k) ω} +
      C * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - γ) *
        expectedPolyColorings F X Q (n k) (m k) P₀)) atTop (𝓝 0) := by
    simpa using htrunc.add (by simpa using (tendsto_const_nhds (x := C)).mul hpoly)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly_scaled
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hn.eventually_ge_atTop 1, hm.eventually_ge_atTop 1, hgt_div] with k hnk hmk hkdiv
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hmγ_pos : 0 < (m k : ℝ) ^ γ := Real.rpow_pos_of_pos hmk_pos γ
  have hmk_ge : (ν / 2) * (n k : ℝ) ≤ (m k : ℝ) := ((lt_div_iff₀ hnk_pos).mp hkdiv).le
  have hmγ_ge : ((ν / 2) ^ γ) * (n k : ℝ) ^ γ ≤ (m k : ℝ) ^ γ := by
    rw [← Real.mul_rpow hhalf_pos.le hnk_pos.le]
    exact Real.rpow_le_rpow (mul_pos hhalf_pos hnk_pos).le hmk_ge hγ.le
  let B_k : Set (SuperpositionSpace Ω₀ (n k)) :=
    {ω | sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠ sumLayerCopyCount F X Q (m k) ω}
  let C_k : Set (SuperpositionSpace Ω₀ (n k)) :=
    {ω | ε * (m k : ℝ) ^ γ ≤ (coloredPolyCopyCount F X Q (n k) (m k) ω : ℝ)}
  have hsub : {ω : SuperpositionSpace Ω₀ (n k) |
      ε ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
        (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ γ|} ⊆ B_k ∪ C_k := by
    intro ω hω
    change ε ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
      (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ γ| at hω
    by_cases hne : sumTruncatedLayerCopyCount F X Q (n k) (m k) ω ≠
        sumLayerCopyCount F X Q (m k) ω
    · exact Or.inl hne
    · push Not at hne
      refine Or.inr ?_
      have habs : |(superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          (sumLayerCopyCount F X Q (m k) ω : ℝ)| ≤
          (coloredPolyCopyCount F X Q (n k) (m k) ω : ℝ) := by
        rw [← hne, abs_sub_comm]
        exact abs_sumTruncated_sub_superposition_le_coloredPoly_of_isTwoConnected
          hF X Q (n k) (m k) ω
      have hdiv_le : ε * (m k : ℝ) ^ γ ≤
          |(superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
            (sumLayerCopyCount F X Q (m k) ω : ℝ)| := by
        rw [abs_div, abs_of_pos hmγ_pos] at hω
        exact (le_div_iff₀ hmγ_pos).mp hω
      exact hdiv_le.trans habs
  have hmarkov : (superpositionMeasure P₀ (n k)).real C_k ≤
      C * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - γ) *
        expectedPolyColorings F X Q (n k) (m k) P₀) := by
    have hm1 := measureReal_ge_le_inv_mul_integral (superpositionMeasure P₀ (n k))
      (integrable_coloredPolyCopyCount P₀ F hXQ (n k) (m k))
      (fun _ ↦ Nat.cast_nonneg _)
      (measurable_coloredPolyCopyCount_real F hXQ (n k) (m k))
      (mul_pos hε hmγ_pos)
    rw [integral_coloredPolyCopyCount_eq P₀ F hXQ (n k) (m k)] at hm1
    have hpoly_nn : 0 ≤ expectedPolyColorings F X Q (n k) (m k) P₀ := by
      rw [expectedPolyColorings_def]
      split_ifs with hle
      · exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
      · exact le_rfl
    have hchoose : ((n k).choose (Fintype.card W) : ℝ) ≤ (n k : ℝ) ^ Fintype.card W := by
      exact_mod_cast choose_le_pow (n k) (Fintype.card W)
    have hinv_le : (ε * (m k : ℝ) ^ γ)⁻¹ ≤
        (ε * ((ν / 2) ^ γ * (n k : ℝ) ^ γ))⁻¹ :=
      inv_anti₀ (mul_pos hε (mul_pos (Real.rpow_pos_of_pos hhalf_pos γ)
        (Real.rpow_pos_of_pos hnk_pos γ)))
        (mul_le_mul_of_nonneg_left hmγ_ge hε.le)
    calc (superpositionMeasure P₀ (n k)).real C_k
        ≤ (ε * (m k : ℝ) ^ γ)⁻¹ *
            (((n k).choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) *
              expectedPolyColorings F X Q (n k) (m k) P₀) := hm1
      _ ≤ (ε * ((ν / 2) ^ γ * (n k : ℝ) ^ γ))⁻¹ *
            ((n k : ℝ) ^ Fintype.card W * (copyConst F : ℝ) *
              expectedPolyColorings F X Q (n k) (m k) P₀) := by
          refine mul_le_mul hinv_le ?_ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) hpoly_nn) (inv_nonneg.mpr (by positivity))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hchoose (Nat.cast_nonneg _)) hpoly_nn
      _ = C * (((n k : ℝ) ^ (Fintype.card W : ℝ) / (n k : ℝ) ^ γ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) := by
          dsimp only [C]
          rw [Real.rpow_natCast]
          field_simp [hε.ne', (Real.rpow_pos_of_pos hhalf_pos γ).ne',
            (Real.rpow_pos_of_pos hnk_pos γ).ne']
      _ = C * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - γ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) := by
          rw [← Real.rpow_sub hnk_pos]
  calc (superpositionMeasure P₀ (n k)).real
          {ω | ε ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
            (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ γ|}
      ≤ (superpositionMeasure P₀ (n k)).real (B_k ∪ C_k) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (superpositionMeasure P₀ (n k)).real B_k + (superpositionMeasure P₀ (n k)).real C_k :=
        measureReal_union_le B_k C_k
    _ ≤ (superpositionMeasure P₀ (n k)).real B_k +
          C * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - γ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) :=
        add_le_add le_rfl hmarkov

/-- Expectation centering bridge: if `F` is `2`-vertex-connected, `E[X] < ∞`, `E[N_F^2] < ∞`,
`n_k → ∞`, `m_k / n_k → ν > 0`, and `n_k^{v_F - 1/2} h_F(n_k, m_k) → 0`, then
`|E[𝒩_F] - m_k E[N_F]| / √m_k → 0`. -/
theorem tendsto_abs_integral_superposition_sub_sum_div_sqrt_zero
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    (hN2 : MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀))
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    (hpoly : Tendsto (fun k ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) * expectedPolyColorings F X Q (n k) (m k) P₀)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦
      |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k)) -
        (m k : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)| /
        Real.sqrt (m k))
      atTop (𝓝 0) := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hm : Tendsto m atTop atTop := tendsto_atTop_of_tendsto_div hn hν hdiv
  have hN1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
    hN2.integrable one_le_two
  have hNsq : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) (layerMeasure P₀) :=
    hN2.integrable_sq
  have hmeas_single : Measurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have htail_sq : Tendsto (fun k ↦
      ∫ ω, ({ω : LayerSample Ω₀ | n k < X ω.1}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) ω) ∂(layerMeasure P₀)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : LayerSample Ω₀, (0 : ℝ) ∂(layerMeasure P₀) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2)
      (fun k ↦ ((hmeas_single.pow_const 2).indicator
        ((hX.comp measurable_fst) measurableSet_Ioi)).aestronglyMeasurable)
      hNsq
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
          Set.indicator_apply]
        split_ifs <;> simp)
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hn.eventually_ge_atTop (X ω.1)] with k hk
        simp [hk.not_gt]))
  have htail_X : Tendsto (fun k ↦ ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) atTop (𝓝 0) := by
    let fX : ℕ → Ω₀ → ℝ := fun k ↦ {ω₀ | n k < X ω₀}.indicator (fun ω₀ ↦ (X ω₀ : ℝ))
    have hconv : (fun k ↦ ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) =
        fun k ↦ ∫ ω₀, fX k ω₀ ∂P₀ := by
      ext k; exact (integral_indicator (hX measurableSet_Ioi)).symm
    rw [hconv, show (0 : ℝ) = ∫ _ : Ω₀, (0 : ℝ) ∂P₀ by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω₀ ↦ (X ω₀ : ℝ))
      (fun k ↦ (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX).indicator
        (hX measurableSet_Ioi)).aestronglyMeasurable) hXint
      (fun k ↦ ae_of_all _ fun ω₀ ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _),
          Set.indicator_apply]
        split_ifs <;> simp)
      (ae_of_all _ fun ω₀ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [hn.eventually_ge_atTop (X ω₀)] with k hk
        simp [fX, hk.not_gt]))
  have hhalf_pos : 0 < ν / 2 := half_pos hν
  have hgt_div : ∀ᶠ k in atTop, ν / 2 < (m k : ℝ) / (n k : ℝ) :=
    hdiv.eventually (Ioi_mem_nhds (half_lt_self hν))
  let C₁ : ℝ := (copyConst F : ℝ) / Real.sqrt (ν / 2)
  have hrhs_tendsto : Tendsto (fun k ↦
      C₁ * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) *
        expectedPolyColorings F X Q (n k) (m k) P₀) +
      (∫ ω, ({ω : LayerSample Ω₀ | n k < X ω.1}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) ω) ∂(layerMeasure P₀) +
        ((m k : ℝ) / (n k : ℝ)) * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀))
      atTop (𝓝 0) := by
    have hp1 : Tendsto (fun k ↦ C₁ * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) *
        expectedPolyColorings F X Q (n k) (m k) P₀)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C₁)).mul hpoly
    have hp2 : Tendsto (fun k ↦ ((m k : ℝ) / (n k : ℝ)) *
        ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) atTop (𝓝 0) := by
      simpa using hdiv.mul htail_X
    simpa using hp1.add (htail_sq.add hp2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
    (Filter.Eventually.of_forall fun k ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_
  filter_upwards [hn.eventually_ge_atTop 1, hm.eventually_ge_atTop 1, hgt_div] with k hnk hmk hkdiv
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hsqrt_m_pos : 0 < Real.sqrt (m k) := Real.sqrt_pos.mpr hmk_pos
  have hmk_ge : (ν / 2) * (n k : ℝ) ≤ (m k : ℝ) := ((lt_div_iff₀ hnk_pos).mp hkdiv).le
  have hint_sup := integrable_superpositionCopyCount P₀ F hXQ (n k) (m k)
  have hint_trunc := integrable_sumTruncatedLayerCopyCount P₀ F hXQ (n k) (m k)
  have hsplit : |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k)) -
        (m k : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)| ≤
      |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k)) -
        ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k))| +
      |∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k)) -
        ∫ ω, (sumLayerCopyCount F X Q (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k))| := by
    rw [← integral_sumLayerCopyCount_eq P₀ F hN1 (n k) (m k)]
    exact abs_sub_le _ _ _
  have hpart1 : |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k)) -
        ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k))| / Real.sqrt (m k) ≤
      C₁ * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) *
        expectedPolyColorings F X Q (n k) (m k) P₀) := by
    have habs_int : |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k)) -
          ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k))| ≤
        ∫ ω, (coloredPolyCopyCount F X Q (n k) (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k)) := by
      rw [abs_sub_comm, ← integral_sub hint_trunc hint_sup]
      calc |∫ ω, ((sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ) -
              (superpositionCopyCount F X Q (n k) (m k) ω : ℝ))
              ∂(superpositionMeasure P₀ (n k))|
          ≤ ∫ ω, |(sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ) -
              (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)|
              ∂(superpositionMeasure P₀ (n k)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, (coloredPolyCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k)) :=
            integral_mono (hint_trunc.sub hint_sup).abs
              (integrable_coloredPolyCopyCount P₀ F hXQ (n k) (m k))
              (abs_sumTruncated_sub_superposition_le_coloredPoly_of_isTwoConnected
                hF X Q (n k) (m k))
    rw [integral_coloredPolyCopyCount_eq P₀ F hXQ (n k) (m k)] at habs_int
    have hpoly_nn : 0 ≤ expectedPolyColorings F X Q (n k) (m k) P₀ := by
      rw [expectedPolyColorings_def]
      split_ifs with hle
      · exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
      · exact le_rfl
    have hchoose : ((n k).choose (Fintype.card W) : ℝ) ≤ (n k : ℝ) ^ Fintype.card W := by
      exact_mod_cast choose_le_pow (n k) (Fintype.card W)
    have hsqrt_ge : Real.sqrt (ν / 2) * (n k : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (m k) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hhalf_pos.le]
      exact Real.sqrt_le_sqrt hmk_ge
    have hsqrt_lhs_pos : 0 < Real.sqrt (ν / 2) * (n k : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_pos (Real.sqrt_pos.mpr hhalf_pos) (Real.rpow_pos_of_pos hnk_pos _)
    calc |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k)) -
            ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k))| / Real.sqrt (m k)
        ≤ (((n k).choose (Fintype.card W) : ℝ) * (copyConst F : ℝ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) / Real.sqrt (m k) :=
          div_le_div_of_nonneg_right habs_int hsqrt_m_pos.le
      _ ≤ ((n k : ℝ) ^ Fintype.card W * (copyConst F : ℝ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) / Real.sqrt (m k) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hchoose (Nat.cast_nonneg _)) hpoly_nn)
            hsqrt_m_pos.le
      _ ≤ ((n k : ℝ) ^ Fintype.card W * (copyConst F : ℝ) *
            expectedPolyColorings F X Q (n k) (m k) P₀) /
            (Real.sqrt (ν / 2) * (n k : ℝ) ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (pow_nonneg hnk_pos.le _) (Nat.cast_nonneg _)) hpoly_nn)
            hsqrt_lhs_pos hsqrt_ge
      _ = C₁ * (((n k : ℝ) ^ (Fintype.card W : ℝ) / (n k : ℝ) ^ ((1 : ℝ) / 2)) *
            expectedPolyColorings F X Q (n k) (m k) P₀) := by
          dsimp only [C₁]
          rw [Real.rpow_natCast]
          field_simp [(Real.sqrt_pos.mpr hhalf_pos).ne',
            (Real.rpow_pos_of_pos hnk_pos ((1 : ℝ) / 2)).ne']
      _ = C₁ * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) *
            expectedPolyColorings F X Q (n k) (m k) P₀) := by
          rw [← Real.rpow_sub hnk_pos]
  have hpart2 : |∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
          ∂(superpositionMeasure P₀ (n k)) -
        ∫ ω, (sumLayerCopyCount F X Q (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k))| /
        Real.sqrt (m k) ≤
      ∫ ω, ({ω : LayerSample Ω₀ | n k < X ω.1}.indicator
        (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) ω) ∂(layerMeasure P₀) +
        ((m k : ℝ) / (n k : ℝ)) * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
    let indN : LayerSample Ω₀ → ℝ :=
      {s : LayerSample Ω₀ | n k < X s.1}.indicator (fun s ↦ (singleCopyCount F X Q s : ℝ))
    let indSq : LayerSample Ω₀ → ℝ :=
      {s : LayerSample Ω₀ | n k < X s.1}.indicator (fun s ↦ (singleCopyCount F X Q s : ℝ) ^ 2)
    let indOne : LayerSample Ω₀ → ℝ :=
      {s : LayerSample Ω₀ | n k < X s.1}.indicator (fun _ ↦ (1 : ℝ))
    have hmS : MeasurableSet {s : LayerSample Ω₀ | n k < X s.1} :=
      (hX.comp measurable_fst) measurableSet_Ioi
    have hint_indN : Integrable indN (layerMeasure P₀) := hN1.indicator hmS
    have hint_sq_ind : Integrable indSq (layerMeasure P₀) := hNsq.indicator hmS
    have hint_one_ind : Integrable indOne (layerMeasure P₀) := (integrable_const 1).indicator hmS
    have hsum_diff_le := integral_sumLayerCopyCount_sub_truncated_le P₀ F hXQ hN1 (n k) (m k)
    have hdiv_sqrt : ((m k : ℝ) * ∫ s, indN s ∂(layerMeasure P₀)) / Real.sqrt (m k) =
        ∫ s, Real.sqrt (m k) * indN s ∂(layerMeasure P₀) := by
      have hm_div : (m k : ℝ) / Real.sqrt (m k) = Real.sqrt (m k) := by
        rw [div_eq_iff hsqrt_m_pos.ne', Real.mul_self_sqrt hmk_pos.le]
      rw [integral_const_mul, mul_div_right_comm, hm_div]
    have hamgm : ∫ s, Real.sqrt (m k) * indN s ∂(layerMeasure P₀) ≤
        ∫ s, indSq s ∂(layerMeasure P₀) +
          (m k : ℝ) * ∫ s, indOne s ∂(layerMeasure P₀) := by
      rw [← integral_const_mul, ← integral_add hint_sq_ind (hint_one_ind.const_mul _)]
      refine integral_mono (hint_indN.const_mul _)
        (hint_sq_ind.add (hint_one_ind.const_mul _)) fun s ↦ ?_
      dsimp only [indN, indSq, indOne]
      rw [Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
      split_ifs with hgt
      · have hsq := sq_nonneg ((singleCopyCount F X Q s : ℝ) - Real.sqrt (m k) / 2)
        have hmsq : (Real.sqrt (m k)) ^ 2 = (m k : ℝ) := Real.sq_sqrt hmk_pos.le
        nlinarith
      · simp
    have hindOne_le : (m k : ℝ) * ∫ s, indOne s ∂(layerMeasure P₀) ≤
        ((m k : ℝ) / (n k : ℝ)) * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
      have hmS0 : MeasurableSet {ω₀ : Ω₀ | n k < X ω₀} := hX measurableSet_Ioi
      have heq_prob : ∫ s, indOne s ∂(layerMeasure P₀) = P₀.real {ω₀ | n k < X ω₀} := by
        dsimp only [indOne]
        rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one]
        have hpre : {s : LayerSample Ω₀ | n k < X s.1} = Prod.fst ⁻¹' {ω₀ | n k < X ω₀} := rfl
        rw [hpre, layerMeasure_def]
        exact (measurePreserving_fst (μ := P₀)
          (ν := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)).measureReal_preimage
          hmS0.nullMeasurableSet
      have hmarkov_X : P₀.real {ω₀ | n k < X ω₀} ≤
          (n k : ℝ)⁻¹ * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀ := by
        have hle_int : ∫ _ in {ω₀ | n k < X ω₀}, (n k : ℝ) ∂P₀ ≤
            ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀ :=
          setIntegral_mono_on integrableOn_const hXint.integrableOn hmS0
            fun _ hω₀ ↦ Nat.cast_le.mpr (Nat.le_of_lt hω₀)
        rw [setIntegral_const, smul_eq_mul] at hle_int
        rw [inv_mul_eq_div, le_div_iff₀ hnk_pos]
        exact hle_int
      rw [heq_prob, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmarkov_X hmk_pos.le
    calc |∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k)) -
            ∫ ω, (sumLayerCopyCount F X Q (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k))| /
            Real.sqrt (m k)
        ≤ ((m k : ℝ) * ∫ s, indN s ∂(layerMeasure P₀)) / Real.sqrt (m k) :=
          div_le_div_of_nonneg_right hsum_diff_le hsqrt_m_pos.le
      _ = ∫ s, Real.sqrt (m k) * indN s ∂(layerMeasure P₀) := hdiv_sqrt
      _ ≤ ∫ s, indSq s ∂(layerMeasure P₀) +
            (m k : ℝ) * ∫ s, indOne s ∂(layerMeasure P₀) := hamgm
      _ ≤ ∫ s, indSq s ∂(layerMeasure P₀) +
            ((m k : ℝ) / (n k : ℝ)) * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀ :=
          add_le_add le_rfl hindOne_le
  calc |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k)) -
          (m k : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)| / Real.sqrt (m k)
      ≤ (|∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k)) -
            ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k))| +
          |∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
              ∂(superpositionMeasure P₀ (n k)) -
            ∫ ω, (sumLayerCopyCount F X Q (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k))|) /
          Real.sqrt (m k) :=
        div_le_div_of_nonneg_right hsplit hsqrt_m_pos.le
    _ = |∫ ω, (superpositionCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k)) -
          ∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k))| / Real.sqrt (m k) +
        |∫ ω, (sumTruncatedLayerCopyCount F X Q (n k) (m k) ω : ℝ)
            ∂(superpositionMeasure P₀ (n k)) -
          ∫ ω, (sumLayerCopyCount F X Q (m k) ω : ℝ) ∂(superpositionMeasure P₀ (n k))| /
          Real.sqrt (m k) :=
        add_div _ _ _
    _ ≤ C₁ * ((n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) *
          expectedPolyColorings F X Q (n k) (m k) P₀) +
        (∫ ω, ({ω : LayerSample Ω₀ | n k < X ω.1}.indicator
          (fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) ω) ∂(layerMeasure P₀) +
          ((m k : ℝ) / (n k : ℝ)) * ∫ ω₀ in {ω₀ | n k < X ω₀}, (X ω₀ : ℝ) ∂P₀) :=
        add_le_add hpart1 hpart2

end CouplingBridge

/-! ### 3. Second-Moment Equivalences for Balanced Subgraphs (`Remark 1`) -/

section BalancedSecondMoment

private lemma secondMoment_binomialRandom_le_of_isDensityBalanced {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hbal : F.IsDensityBalanced) (hF : F.edgeSet.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (q : unitInterval),
      ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin x, q) ≤
        C * (1 + ((copyConst F : ℝ) * (x.choose (Fintype.card W) : ℝ) *
          (q : ℝ) ^ F.edgeSet.ncard) ^ 2) := by
  let A : ℝ := (copyConst F : ℝ)
  let V : ℝ := F.subgraphVarianceIntegralConst
  let C : ℝ := V * A ^ 2 + V + 1
  have hV_pos : 0 < V := F.subgraphVarianceIntegralConst_pos hF
  have hA_ge1 : 1 ≤ A := Nat.one_le_cast.mpr (copyConst_pos F)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hW2 : 2 ≤ Fintype.card W := by
    obtain ⟨e, he⟩ := hF
    induction e using Sym2.ind with | _ u v =>
    have _ : Nontrivial W := ⟨⟨u, v, F.ne_of_adj he⟩⟩
    exact Fintype.one_lt_card
  refine ⟨C, by positivity, fun x q ↦ ?_⟩
  let μ_F : ℝ := A * (x.choose (Fintype.card W) : ℝ) * (q : ℝ) ^ F.edgeSet.ncard
  have hμ_eq : ∫ G, (G.copyCount F : ℝ) ∂G(Fin x, q) = μ_F :=
    integral_copyCount_binomialRandom_eq x q F
  have hC_nn : 0 ≤ C := by positivity
  by_cases hxv : x < Fintype.card W
  · have hzero : ∀ G : SimpleGraph (Fin x), G.copyCount F = 0 := fun G ↦ by
      have hle := copyCount_le_copyCount_top G F
      rw [copyCount_top_eq_choose_mul_copyConst_nat, Nat.choose_eq_zero_of_lt hxv, zero_mul] at hle
      exact Nat.eq_zero_of_le_zero hle
    simp only [hzero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
    exact mul_nonneg hC_nn (by positivity)
  · have hvx : Fintype.card W ≤ x := le_of_not_gt hxv
    have htop_bound : ∀ G : SimpleGraph (Fin x),
        (G.copyCount F : ℝ) ≤ ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) := fun G ↦
      Nat.cast_le.mpr (copyCount_le_copyCount_top G F)
    have hmem2 : MemLp (fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ)) 2 G(Fin x, q) :=
      MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
        ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ)
        (ae_of_all _ fun G ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact htop_bound G)
    by_cases hq0 : (q : ℝ) = 0
    · have he_ne : F.edgeSet.ncard ≠ 0 := fun h0 ↦ hF.ne_empty ((Set.ncard_eq_zero).mp h0)
      have hμ0 : μ_F = 0 := by simp [μ_F, hq0, zero_pow he_ne]
      have hint1 : Integrable (fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ))
          G(Fin x, q) := hmem2.integrable one_le_two
      have hint2 : Integrable (fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ) ^ 2)
          G(Fin x, q) := hmem2.integrable_sq
      have hsq_le : ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin x, q) ≤ 0 := by
        calc ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin x, q)
            ≤ ∫ G, (((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) *
                (G.copyCount F : ℝ)) ∂G(Fin x, q) :=
              integral_mono hint2 (hint1.const_mul _) fun G ↦ by
                rw [sq]; exact mul_le_mul_of_nonneg_right (htop_bound G) (Nat.cast_nonneg _)
          _ = ((⊤ : SimpleGraph (Fin x)).copyCount F : ℝ) * μ_F := by
              rw [integral_const_mul, hμ_eq]
          _ = 0 := by rw [hμ0, mul_zero]
      exact hsq_le.trans (mul_nonneg hC_nn (by positivity))
    · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Ne.symm hq0)
      have hx_pos : 0 < x := lt_of_lt_of_le (by omega : 0 < Fintype.card W) hvx
      have hWV : Nat.card W ≤ Fintype.card (Fin x) := by
        rwa [Nat.card_eq_fintype_card, Fintype.card_fin]
      have hvar_id : ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin x, q) =
          Var[fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ); G(Fin x, q)] + μ_F ^ 2 := by
        rw [variance_eq_sub hmem2, ← hμ_eq]
        simp [Pi.pow_apply]
      have hvar_le : Var[fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ); G(Fin x, q)] ≤
          V * μ_F ^ 2 / F.subgraphPhi x (q : ℝ) := by
        have h := F.variance_copyCount_binomialRandom_le_integral_sq hF hWV q
        simpa [V, hμ_eq, Fintype.card_fin] using h
      let Ψ := F.subgraphPsi x (q : ℝ)
      let Φ := F.subgraphPhi x (q : ℝ)
      have hΦ_pos : 0 < Φ := F.subgraphPhi_pos hF hx_pos hq_pos
      have hmin_le : min (Ψ ^ ((2 : ℝ) / (Nat.card W : ℝ))) Ψ ≤ Φ :=
        SimpleGraph.min_rpow_le_subgraphPhi_of_isDensityBalanced hbal hF x q.2.1 q.2.2
      have hΨ_ge : μ_F / A ≤ Ψ := by
        rw [div_le_iff₀ hA_pos]
        dsimp only [μ_F, Ψ]
        rw [F.subgraphPsi_def, Nat.card_eq_fintype_card]
        have hch : (x.choose (Fintype.card W) : ℝ) ≤ (x : ℝ) ^ Fintype.card W := by
          exact_mod_cast choose_le_pow x (Fintype.card W)
        calc A * (x.choose (Fintype.card W) : ℝ) * (q : ℝ) ^ F.edgeSet.ncard
            ≤ A * (x : ℝ) ^ Fintype.card W * (q : ℝ) ^ F.edgeSet.ncard :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch hA_pos.le)
                (pow_nonneg q.2.1 _)
          _ = ((x : ℝ) ^ Fintype.card W * (q : ℝ) ^ F.edgeSet.ncard) * A := by ring
      have hμ_pos : 0 < μ_F :=
        mul_pos (mul_pos hA_pos (Nat.cast_pos.mpr (Nat.choose_pos hvx))) (pow_pos hq_pos _)
      let u : ℝ := μ_F / A
      have hu_pos : 0 < u := div_pos hμ_pos hA_pos
      let α_F : ℝ := (2 : ℝ) / (Nat.card W : ℝ)
      have hα_nn : 0 ≤ α_F := by positivity
      have hα_le1 : α_F ≤ 1 := by
        dsimp only [α_F]
        rw [Nat.card_eq_fintype_card, div_le_one (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast hW2
      have hratio_le : μ_F ^ 2 / Φ ≤ A ^ 2 + μ_F ^ 2 := by
        by_cases hu1 : u ≤ 1
        · have hu_rpow : u ≤ Ψ ^ α_F := calc
            u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
            _ ≤ u ^ α_F := Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hα_le1
            _ ≤ Ψ ^ α_F := Real.rpow_le_rpow hu_pos.le hΨ_ge hα_nn
          have hu_le_Φ : u ≤ Φ := (le_min hu_rpow hΨ_ge).trans hmin_le
          have hdiv_u : μ_F ^ 2 / Φ ≤ A ^ 2 := by
            have hμ_eq_Au : μ_F = A * u := by
              dsimp only [u]; field_simp [hA_pos.ne']
            rw [hμ_eq_Au, mul_pow, div_le_iff₀ hΦ_pos]
            have hu2 : u ^ 2 ≤ Φ := by
              calc u ^ 2 = u * u := sq u
                _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu_pos.le
                _ = u := one_mul u
                _ ≤ Φ := hu_le_Φ
            exact mul_le_mul_of_nonneg_left hu2 (sq_nonneg A)
          linarith [sq_nonneg μ_F]
        · have hu_ge1 : 1 ≤ u := le_of_not_ge hu1
          have hΨ_ge1 : 1 ≤ Ψ := hu_ge1.trans hΨ_ge
          have h1_le_Φ : 1 ≤ Φ :=
            (le_min (Real.one_le_rpow hΨ_ge1 hα_nn) hΨ_ge1).trans hmin_le
          have hdiv_1 : μ_F ^ 2 / Φ ≤ μ_F ^ 2 :=
            div_le_self (sq_nonneg μ_F) h1_le_Φ
          linarith [sq_nonneg A]
      have hnn_extra : 0 ≤ V + 1 + V * A ^ 2 * μ_F ^ 2 := by positivity
      calc ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin x, q)
          = Var[fun G : SimpleGraph (Fin x) ↦ (G.copyCount F : ℝ); G(Fin x, q)] + μ_F ^ 2 :=
            hvar_id
        _ ≤ V * (μ_F ^ 2 / Φ) + μ_F ^ 2 := by
            have hmul_div : V * μ_F ^ 2 / Φ = V * (μ_F ^ 2 / Φ) := mul_div_assoc V (μ_F ^ 2) Φ
            linarith [hvar_le]
        _ ≤ V * (A ^ 2 + μ_F ^ 2) + μ_F ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hratio_le hV_pos.le) le_rfl
        _ ≤ C * (1 + μ_F ^ 2) := by
            dsimp only [C]
            linarith

/-- For a balanced finite graph `F`, `N_F` has finite second moment (`MemLp ... 2`) under
`layerMeasure P₀` if and only if `(N_F^*)^2` is integrable under `P₀`. -/
theorem memLp_two_singleCopyCount_iff_integrable_sq_condExpCopyCount
    {W Ω₀ : Type*} [Fintype W] [mΩ₀ : MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {F : SimpleGraph W} (hbal : F.IsDensityBalanced)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) ↔
      Integrable (fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) P₀ := by
  have hm_single : Measurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hm_ce : Measurable (condExpCopyCount F X Q) := measurable_condExpCopyCount F hXQ
  constructor
  · intro hmem
    have hint1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
      hmem.integrable one_le_two
    have hint_ce : Integrable (condExpCopyCount F X Q) P₀ :=
      (integrable_singleCopyCount_iff P₀ F hXQ).mp hint1
    have hce_mem : MemLp (fun ω : LayerSample Ω₀ ↦ condExpCopyCount F X Q ω.1) 2
        (layerMeasure P₀) :=
      MemLp.ae_eq (condExp_singleCopyCount_eq P₀ F hXQ hint_ce)
        (hmem.condExp (m := mΩ₀.comap Prod.fst) one_le_two)
    have hsq_layer : Integrable
        (((fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) ∘ Prod.fst : LayerSample Ω₀ → ℝ))
        (layerMeasure P₀) := hce_mem.integrable_sq
    rw [layerMeasure_def] at hsq_layer
    exact ((measurePreserving_fst (μ := P₀)
      (ν := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)).integrable_comp
      (hm_ce.pow_const 2).aestronglyMeasurable).mp hsq_layer
  · intro hce2
    rw [memLp_two_iff_integrable_sq hm_single.aestronglyMeasurable]
    by_cases hF : F.edgeSet.Nonempty
    · obtain ⟨C, _, hbound⟩ := secondMoment_binomialRandom_le_of_isDensityBalanced hbal hF
      let μ_edge := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue
      let f : LayerSample Ω₀ → ℝ := fun ω ↦ (singleCopyCount F X Q ω : ℝ) ^ 2
      have hmf : Measurable f := hm_single.pow_const 2
      rw [layerMeasure_def, integrable_prod_iff hmf.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun ω₀ ↦ ?_, ?_⟩
      · refine Integrable.of_bound
          ((((measurable_of_countable (fun G : SimpleGraph (Fin (X ω₀)) ↦
            (G.copyCount F : ℝ))).comp
            (measurable_bernoulliGraphAt (X ω₀) (Q ω₀))).pow_const 2)).aestronglyMeasurable
          (((⊤ : SimpleGraph (Fin (X ω₀))).copyCount F : ℝ) ^ 2) (ae_of_all _ fun u ↦ ?_)
        dsimp only [f]
        rw [singleCopyCount_def, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (copyCount_le_copyCount_top _ F)) 2
      · refine Integrable.mono' (((integrable_const (1 : ℝ)).add hce2).const_mul C)
          hmf.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun ω₀ ↦ ?_)
        have hnn_int : 0 ≤ ∫ u, ‖f (ω₀, u)‖ ∂μ_edge := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hnn_int]
        have heq_f : (fun u ↦ ‖f (ω₀, u)‖) =
            fun u ↦ ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) ^ 2 := by
          ext u; dsimp only [f]; rw [singleCopyCount_def, Real.norm_of_nonneg (sq_nonneg _)]
        have hmap_int : ∫ G, (G.copyCount F : ℝ) ^ 2 ∂G(Fin (X ω₀), Q ω₀) =
            ∫ u, ((bernoulliGraphAt (X ω₀) (Q ω₀) u).copyCount F : ℝ) ^ 2 ∂μ_edge := by
          rw [← map_infinitePi_bernoulliGraphAt (X ω₀) (Q ω₀),
            integral_map (measurable_bernoulliGraphAt (X ω₀) (Q ω₀)).aemeasurable
              (((measurable_of_countable (fun G : SimpleGraph (Fin (X ω₀)) ↦
                (G.copyCount F : ℝ))).pow_const 2)).aestronglyMeasurable]
        rw [heq_f, ← hmap_int]
        dsimp only [Pi.add_apply]
        simpa [condExpCopyCount_def] using hbound (X ω₀) (Q ω₀)
    · have hempty : F.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
      have he0 : F.edgeSet.ncard = 0 := by simp [hempty]
      have hident : (fun ω : LayerSample Ω₀ ↦ (singleCopyCount F X Q ω : ℝ) ^ 2) =
          ((fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) ∘ Prod.fst) := by
        ext ω
        dsimp only [Function.comp_apply]
        congr 1
        rw [singleCopyCount_def, condExpCopyCount_def, he0, pow_zero, mul_one, mul_comm,
          ← copyCount_top_eq_choose_mul_copyConst]
        congr 1
        classical
        rw [copyCount_eq_card_top_subgraphs, copyCount_eq_card_top_subgraphs]
        congr 1; ext H
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hH ↦ ?_
        have hnc : H.edgeSet.ncard = 0 := by
          rw [subgraph_edgeSet_ncard_eq H hH, he0]
        rw [(Set.ncard_eq_zero).mp hnc]
        simp
      rw [hident, layerMeasure_def]
      exact (measurePreserving_fst (μ := P₀)
        (ν := Measure.infinitePi fun _ : Sym2 ℕ ↦ unitLebesgue)).integrable_comp_of_integrable
        hce2

/-- Equivalence between `E[(N_F^*)^2] < ∞` and `E[X^{2 v_F} Q^{2 e_F}] < ∞` for any finite
simple graph `F`. -/
theorem integrable_sq_condExpCopyCount_iff_integrable_pow
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    Integrable (fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) P₀ ↔
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (2 * Fintype.card W) * (Q ω₀ : ℝ) ^ (2 * F.edgeSet.ncard)) P₀ := by
  have hX : Measurable X := measurable_fst.comp hXQ
  have hQ : Measurable Q := measurable_snd.comp hXQ
  let v := Fintype.card W
  let e := F.edgeSet.ncard
  have hm_ce2 : Measurable (fun ω₀ ↦ (condExpCopyCount F X Q ω₀) ^ 2) :=
    (measurable_condExpCopyCount F hXQ).pow_const 2
  have hm_pow : Measurable (fun ω₀ ↦ (X ω₀ : ℝ) ^ (2 * v) * (Q ω₀ : ℝ) ^ (2 * e)) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hX).pow_const (2 * v)).mul
      ((hQ.subtype_coe).pow_const (2 * e))
  constructor
  · intro hce2
    let C : ℝ := ((v : ℝ) ^ v * (v.factorial : ℝ)) ^ 2
    refine Integrable.mono'
      ((integrable_const ((v : ℝ) ^ (2 * v))).add (hce2.const_mul C))
      hm_pow.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    have hnn : 0 ≤ (X ω₀ : ℝ) ^ (2 * v) * (Q ω₀ : ℝ) ^ (2 * e) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Q ω₀).2.1 _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hlt : X ω₀ < v
    · have h1 : (X ω₀ : ℝ) ^ (2 * v) * (Q ω₀ : ℝ) ^ (2 * e) ≤ (v : ℝ) ^ (2 * v) :=
        (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _)
          (pow_le_one₀ (Q ω₀).2.1 (Q ω₀).2.2)).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hlt.le) (2 * v))
      have h2 : 0 ≤ C * (condExpCopyCount F X Q ω₀) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      exact h1.trans (le_add_of_nonneg_right h2)
    · have hvx : v ≤ X ω₀ := le_of_not_gt hlt
      have hnat := pow_le_pow_mul_factorial_mul_choose hvx
      have ha_ge1 : 1 ≤ copyConst F := copyConst_pos F
      have hnat2 : (X ω₀) ^ v ≤
          (v ^ v * v.factorial) * (copyConst F * (X ω₀).choose v) := by
        calc (X ω₀) ^ v ≤ v ^ v * v.factorial * (X ω₀).choose v := hnat
          _ = (v ^ v * v.factorial) * (1 * (X ω₀).choose v) := by ring
          _ ≤ (v ^ v * v.factorial) * (copyConst F * (X ω₀).choose v) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha_ge1)
      have hreal : (X ω₀ : ℝ) ^ v ≤
          ((v : ℝ) ^ v * (v.factorial : ℝ)) *
            ((copyConst F : ℝ) * ((X ω₀).choose v : ℝ)) := by
        exact_mod_cast hnat2
      have hsq : (X ω₀ : ℝ) ^ (2 * v) ≤
          C * ((copyConst F : ℝ) * ((X ω₀).choose v : ℝ)) ^ 2 := by
        have hpow_eq : (X ω₀ : ℝ) ^ (2 * v) = ((X ω₀ : ℝ) ^ v) ^ 2 := by
          rw [mul_comm 2 v, pow_mul]
        rw [hpow_eq]
        exact (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) v) hreal 2).trans_eq
          (mul_pow _ _ 2)
      have hmul : (X ω₀ : ℝ) ^ (2 * v) * (Q ω₀ : ℝ) ^ (2 * e) ≤
          C * (condExpCopyCount F X Q ω₀) ^ 2 := by
        have hce_sq : (condExpCopyCount F X Q ω₀) ^ 2 =
            ((copyConst F : ℝ) * ((X ω₀).choose v : ℝ)) ^ 2 * (Q ω₀ : ℝ) ^ (2 * e) := by
          rw [condExpCopyCount_def, mul_pow, ← pow_mul, mul_comm e 2]
        rw [hce_sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (Q ω₀).2.1 _)
      exact hmul.trans (le_add_of_nonneg_left (pow_nonneg (Nat.cast_nonneg v) _))
  · intro hpow
    refine Integrable.mono' (hpow.const_mul ((copyConst F : ℝ) ^ 2))
      hm_ce2.aestronglyMeasurable (ae_of_all _ fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), condExpCopyCount_def]
    have hch : ((X ω₀).choose v : ℝ) ≤ (X ω₀ : ℝ) ^ v := by
      exact_mod_cast choose_le_pow (X ω₀) v
    have hch2 : ((X ω₀).choose v : ℝ) ^ 2 ≤ (X ω₀ : ℝ) ^ (2 * v) := by
      calc ((X ω₀).choose v : ℝ) ^ 2 ≤ ((X ω₀ : ℝ) ^ v) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2
        _ = (X ω₀ : ℝ) ^ (2 * v) := by rw [← pow_mul, mul_comm v 2]
    calc ((copyConst F : ℝ) * ((X ω₀).choose v : ℝ) * (Q ω₀ : ℝ) ^ e) ^ 2
        = (copyConst F : ℝ) ^ 2 * (((X ω₀).choose v : ℝ) ^ 2 * (Q ω₀ : ℝ) ^ (2 * e)) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm e 2, mul_assoc]
      _ ≤ (copyConst F : ℝ) ^ 2 * ((X ω₀ : ℝ) ^ (2 * v) * (Q ω₀ : ℝ) ^ (2 * e)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch2 (pow_nonneg (Q ω₀).2.1 _))
            (sq_nonneg _)

/-- For a balanced finite graph `F`, `N_F` has finite second moment (`MemLp ... 2`) under
`layerMeasure P₀` if and only if `E[X^{2 v_F} Q^{2 e_F}] < ∞`. -/
theorem memLp_two_singleCopyCount_iff_integrable_pow
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {F : SimpleGraph W} (hbal : F.IsDensityBalanced)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀)) :
    MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) ↔
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (2 * Fintype.card W) * (Q ω₀ : ℝ) ^ (2 * F.edgeSet.ncard)) P₀ :=
  (memLp_two_singleCopyCount_iff_integrable_sq_condExpCopyCount P₀ hbal hXQ).trans
    (integrable_sq_condExpCopyCount_iff_integrable_pow P₀ F hXQ)

end BalancedSecondMoment

/-! ### 4. Central Limit Theorem (`Theorem 1`) and Clique Specialization (`Remark 2`) -/

section NormalLimit

/-- The complete graph on `Fin k` is `2`-vertex-connected whenever `3 ≤ k`. -/
theorem isVertexConnected_two_completeGraph {k : ℕ} (hk : 3 ≤ k) :
    (completeGraph (Fin k)).IsVertexConnected 2 := by
  rw [completeGraph_eq_top, SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact_mod_cast hk

/-- Shared normal-approximation core given quantitative polychromatic decay
`n_k^{v_F - 1/2} h_F(n_k, m_k) → 0`: `(𝒩_F - E[𝒩_F]) / (σ_F √m_k)` converges in distribution
to the standard normal law. -/
theorem normal_limit_of_poly
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    (hvar : 0 < Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀])
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    (hpoly : Tendsto (fun k ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / 2) * expectedPolyColorings F X Q (n k) (m k) P₀)
      atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n k))) /
          (Real.sqrt Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] *
            Real.sqrt (m k)))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hm : Tendsto m atTop atTop := tendsto_atTop_of_tendsto_div hn hν hdiv
  have hm_single : Measurable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hN2 : MemLp (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) 2 (layerMeasure P₀) :=
    memLp_two_of_variance_ne_zero hm_single.aestronglyMeasurable hvar.ne'
  have hN1 : Integrable (fun ω ↦ (singleCopyCount F X Q ω : ℝ)) (layerMeasure P₀) :=
    hN2.integrable one_le_two
  let sd : ℝ := Real.sqrt Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀]
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar
  let μ_F : ℝ := ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀)
  let P_inf : Measure (ℕ → LayerSample Ω₀) := Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀
  let g : LayerSample Ω₀ → ℝ := fun s ↦ ((singleCopyCount F X Q s : ℝ) - μ_F) / sd
  have hmg : Measurable g := (hm_single.sub measurable_const).div_const sd
  let ξ : ℕ → (ℕ → LayerSample Ω₀) → ℝ := fun i x ↦ g (x i)
  have hindep : iIndepFun ξ P_inf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ layerMeasure P₀) fun _ ↦ hmg
  have hmp_eval (i : ℕ) : MeasurePreserving (fun x : ℕ → LayerSample Ω₀ ↦ x i)
      P_inf (layerMeasure P₀) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ layerMeasure P₀) i
  have hident (i : ℕ) : IdentDistrib (ξ i) (ξ 0) P_inf P_inf :=
    { aemeasurable_fst := (hmg.comp (measurable_pi_apply i)).aemeasurable
      aemeasurable_snd := (hmg.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        change P_inf.map (g ∘ fun x ↦ x i) = P_inf.map (g ∘ fun x ↦ x 0)
        rw [← Measure.map_map hmg (measurable_pi_apply i), (hmp_eval i).map_eq,
          ← Measure.map_map hmg (measurable_pi_apply 0), (hmp_eval 0).map_eq] }
  have h0 : P_inf[ξ 0] = 0 := by
    have hcomp : P_inf[ξ 0] = ∫ s, g s ∂(layerMeasure P₀) :=
      integral_comp_measurePreserving (hmp_eval 0) hmg.aestronglyMeasurable
    rw [hcomp]
    dsimp only [g, μ_F]
    rw [integral_div, integral_sub hN1 (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self, zero_div]
  have h1 : P_inf[ξ 0 ^ 2] = 1 := by
    have hcomp : P_inf[ξ 0 ^ 2] = ∫ s, (g s) ^ 2 ∂(layerMeasure P₀) :=
      integral_comp_measurePreserving (hmp_eval 0) (hmg.pow_const 2).aestronglyMeasurable
    rw [hcomp]
    have hsq_eq : (fun s : LayerSample Ω₀ ↦ (g s) ^ 2) =
        fun s ↦ ((singleCopyCount F X Q s : ℝ) - μ_F) ^ 2 / sd ^ 2 := by
      ext s; dsimp only [g]; rw [div_pow]
    rw [hsq_eq, integral_div, ← variance_eq_integral hm_single.aemeasurable,
      show sd ^ 2 = Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] from
        Real.sq_sqrt hvar.le,
      div_self hvar.ne']
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hZ h0 h1 hindep hident
  let V : ℕ → (ℕ → LayerSample Ω₀) → ℝ :=
    fun M x ↦ (Real.sqrt M)⁻¹ * ∑ i ∈ Finset.range M, ξ i x
  let U : ∀ k : ℕ, SuperpositionSpace Ω₀ (n k) → ℝ :=
    fun k ω ↦ ((sumLayerCopyCount F X Q (m k) ω : ℝ) - (m k : ℝ) * μ_F) /
      (sd * Real.sqrt (m k))
  have hUV (k : ℕ) : U k = V (m k) ∘ Prod.fst := by
    ext ω
    dsimp only [U, V, ξ, g, Function.comp_apply]
    rw [sumLayerCopyCount_def, Nat.cast_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [layerCopyCount_def]
    ring
  have hmV (M : ℕ) : Measurable (V M) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hmg.comp (measurable_pi_apply i))
  have hU_clt : TendstoInDistribution U atTop Z
      (fun k ↦ superpositionMeasure P₀ (n k)) P' :=
    { forall_aemeasurable := fun k ↦ by
        rw [hUV k]
        exact ((hmV (m k)).comp measurable_fst).aemeasurable
      aemeasurable_limit := hZ.aemeasurable
      tendsto := by
        have hmap_eq : (fun k : ℕ ↦
            (⟨(superpositionMeasure P₀ (n k)).map (U k), inferInstance⟩ :
              ProbabilityMeasure ℝ)) =
            (fun M : ℕ ↦ ⟨P_inf.map (V M), inferInstance⟩) ∘ m := by
          ext k : 1
          apply Subtype.ext
          dsimp only [Function.comp_apply, ProbabilityMeasure.coe_mk]
          rw [hUV k, ← Measure.map_map (hmV (m k)) measurable_fst, superpositionMeasure_def,
            (measurePreserving_fst (μ := P_inf)
              (ν := Measure.infinitePi fun _ : ℕ ↦
                uniformOn (Set.univ : Set (Equiv.Perm (Fin (n k)))))).map_eq]
        rw [hmap_eq]
        exact hclt.tendsto.comp hm }
  let W_rv : ∀ k : ℕ, SuperpositionSpace Ω₀ (n k) → ℝ :=
    fun k ω ↦ ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
      ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
        ∂(superpositionMeasure P₀ (n k))) / (sd * Real.sqrt (m k))
  have hW_meas (k : ℕ) : AEMeasurable (W_rv k) (superpositionMeasure P₀ (n k)) :=
    (((measurable_superpositionCopyCount_real F hXQ (n k) (m k)).sub
      measurable_const).div_const _).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt hW_meas fun ε hε ↦ ?_
  have hmean := tendsto_abs_integral_superposition_sub_sum_div_sqrt_zero
    P₀ hF hXQ hXint hN2 hn hν hdiv hpoly
  have hprob := tendstoInMeasure_div_rpow_superposition_sub_sum
    P₀ hF hXQ hXint hn hν hdiv (by norm_num : (0 : ℝ) < 1 / 2) hpoly
    (show 0 < sd * ε / 2 by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hmean_lt : ∀ᶠ k in atTop,
      |∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
          ∂(superpositionMeasure P₀ (n k)) - (m k : ℝ) * μ_F| / Real.sqrt (m k) <
        sd * ε / 2 :=
    hmean.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hm.eventually_ge_atTop 1, hmean_lt] with k hmk hmk_mean
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr hmk
  have hsqrt_pos : 0 < Real.sqrt (m k) := Real.sqrt_pos.mpr hmk_pos
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  change ε ≤ dist (W_rv k ω) (U k ω) at hω
  change sd * ε / 2 ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
    (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ ((1 : ℝ) / 2)|
  rw [Real.dist_eq] at hω
  dsimp only [W_rv, U] at hω
  have hdiff : ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
        ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
          ∂(superpositionMeasure P₀ (n k))) / (sd * Real.sqrt (m k)) -
      ((sumLayerCopyCount F X Q (m k) ω : ℝ) - (m k : ℝ) * μ_F) / (sd * Real.sqrt (m k)) =
      (((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          (sumLayerCopyCount F X Q (m k) ω : ℝ)) / Real.sqrt (m k) -
        (∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n k)) - (m k : ℝ) * μ_F) / Real.sqrt (m k)) / sd := by
    field_simp [hsd_pos.ne', hsqrt_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos hsd_pos, le_div_iff₀ hsd_pos] at hω
  have htri := abs_sub
    (((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
      (sumLayerCopyCount F X Q (m k) ω : ℝ)) / Real.sqrt (m k))
    ((∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
        ∂(superpositionMeasure P₀ (n k)) - (m k : ℝ) * μ_F) / Real.sqrt (m k))
  rw [abs_div (∫ ω', _ ∂_ - _), abs_of_pos hsqrt_pos] at htri
  rw [← Real.sqrt_eq_rpow]
  linarith

/-- Asymptotic normality of subgraph counts for `2`-vertex-connected graphs: if `n_k → ∞`,
`m_k / n_k → ν > 0`, `E[X] < ∞`, `0 < Var[N_F]`, and
`E[X^{1 + s(1 - 1/(2 e_F))} Q^s] < ∞` for `1 ≤ s ≤ v_F - 1`, then
`(𝒩_F - E[𝒩_F]) / (σ_F √m_k)` converges in distribution to `N(0, 1)`. -/
theorem normal_limit_B
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    (hvar : 0 < Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀])
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (2 * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          ∫ ω', (superpositionCopyCount F X Q (n k) (m k) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n k))) /
          (Real.sqrt Var[fun ω ↦ (singleCopyCount F X Q ω : ℝ); layerMeasure P₀] *
            Real.sqrt (m k)))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hmn := isBigO_of_tendsto_div hn hdiv
  have hpoly := tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected
    P₀ hF hXQ hn hmn two_pos hMom
  exact normal_limit_of_poly P₀ P' hF hXQ hXint hvar hn hν hdiv hpoly hZ

/-- Sharpened asymptotic normality for `k`-cliques (`3 ≤ k`) under the threshold mixed-moment
condition `E[X^{r - \hat r / (k (k - 1))} Q^{\hat r}] < ∞` for `2 ≤ r ≤ k` with
`\hat r = (r - 1).choose 2 + 1`. -/
theorem remark_clique_normal {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ Ω' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    (hvar : 0 < Var[fun ω ↦
      (singleCopyCount (completeGraph (Fin k)) X Q ω : ℝ); layerMeasure P₀])
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun j ↦ (m j : ℝ) / (n j : ℝ)) atTop (𝓝 ν))
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun j ω ↦
        ((superpositionCopyCount (completeGraph (Fin k)) X Q (n j) (m j) ω : ℝ) -
          ∫ ω', (superpositionCopyCount (completeGraph (Fin k)) X Q (n j) (m j) ω' : ℝ)
            ∂(superpositionMeasure P₀ (n j))) /
          (Real.sqrt Var[fun ω ↦
            (singleCopyCount (completeGraph (Fin k)) X Q ω : ℝ); layerMeasure P₀] *
            Real.sqrt (m j)))
      atTop Z (fun j ↦ superpositionMeasure P₀ (n j)) P' := by
  have hF := isVertexConnected_two_completeGraph hk
  have hmn := isBigO_of_tendsto_div hn hdiv
  have hpoly0 := tendsto_expectedPolyColorings_completeGraph_normal hk P₀ hXQ hn hmn hMom
  have hpoly : Tendsto (fun j ↦
      (n j : ℝ) ^ ((Fintype.card (Fin k) : ℝ) - 1 / 2) *
        expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀) atTop (𝓝 0) := by
    simpa [Fintype.card_fin] using hpoly0
  exact normal_limit_of_poly P₀ P' hF hXQ hXint hvar hn hν hdiv hpoly hZ

end NormalLimit

end Papers.arxiv_2107_02683
