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

public import PaperLib.Probability.CentralLimitTheorem.StableAttraction
public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.OneLimit
public import PaperLib.Probability.CentralLimitTheorem.StableSmallShape.SubOne
public import Papers.arxiv_2107_02683.IndependentMarginals
public import Papers.arxiv_2107_02683.NormalLimit
public import Papers.arxiv_2107_02683.PowerLawTails

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Stable Approximation to Subgraph Counts in Superpositions of Bernoulli Random Graphs

Canonical centering sequence `B_m` and spectrally positive `α`-stable limit law `G_{α, a}` across
`0 < α < 2`, generalized central limit theorem for conditional subgraph-count sums `S_F^*`, and
`α`-stable limit theorems for subgraph counts `𝒩_F` in superpositions of Bernoulli random graphs
(`Theorem 2`) together with the sharpened clique specialization (`Remark 3`) and the
independent-marginals stable specialization (`Corollary 1(ii)`).

All results are proved under standard Lean axioms.

## Main declarations

- `stableCentering`, `stableCentering_def`, `stableCentering_of_gt_one`,
  `stableCentering_of_eq_one`, `stableCentering_of_lt_one`,
  `stableCentering_eq_mul_integral_singleCopyCount`
- `stableLimitMeasure`, `stableLimitMeasure_def`, `stableLimitMeasure_one`,
  `stableLimitMeasure_of_ne_one`, `isProbabilityMeasure_stableLimitMeasure`
- `tendstoInDistribution_sumCondExpCopyCount`
- `stable_limit_of_poly`, `stable_limit_B`, `remark_clique_stable`, `corollary_stable`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.02683`), Section 1.2
(`\eqref{2021-06-23+1}`, `S_F^*` stable convergence on `main.tex:284`,
`Theorem \ref{stable_limit_B}`, `\eqref{2021-06-29_stable}`,
`Remark \ref{remark-clique_stable}`, `\eqref{2021-06-23+3}`, and
`Corollary \ref{Corollary}` part `(ii)`) and Section 2.3 (proofs of
`Theorem \ref{stable_limit_B}` and `Remark \ref{remark-clique_stable}` on `main.tex:646-653`).

## Formalization Notes

1. On `main.tex:284`, for `1 < α < 2` the text writes `B_m = m E N_F^* = E N_F`, omitting the
   factor `m` on `E N_F`; repaired in `stableCentering` and
   `stableCentering_eq_mul_integral_singleCopyCount` (`B_m = m E[N_F^*] = m E[N_F]`).
2. On `main.tex:284`, for `α = 1` the text writes `B_m = c^*_{α, a} ln m` under the general tail
   hypothesis `P(N_F^* > t) = (a + o(1)) t^{-1}`, whereas Gnedenko–Kolmogorov (§35, Theorem 2)
   requires truncated-expectation centering `m · truncatedMean(Law(N_F^*), m)` because slow
   `o(1) / t` remainders can diverge upon integration; repaired in `stableCentering` via
   `(m : ℝ) * truncatedMean (P₀.map (condExpCopyCount F X Q)) (m : ℝ)`.
-/

public section

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset NNReal Topology

namespace Papers.arxiv_2107_02683

/-! ### 1. Canonical Centering `B_m` and Stable Limit Law `G_{α, a}` -/

section CenteringAndLimitLaw

/-- Canonical centering sequence `B_m` for the `α`-stable subgraph-count limit:
`m E[N_F^*]` for `1 < α`, `m · truncatedMean(Law(N_F^*), m)` at `α = 1`, and `0` for `α < 1`. -/
noncomputable def stableCentering {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (P₀ : Measure Ω₀)
    (α : ℝ) (m : ℕ) : ℝ :=
  if 1 < α then (m : ℝ) * ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀
  else if α = 1 then (m : ℝ) * truncatedMean (P₀.map (condExpCopyCount F X Q)) (m : ℝ)
  else 0

/-- Definitional expansion of `stableCentering`. -/
theorem stableCentering_def {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (P₀ : Measure Ω₀)
    (α : ℝ) (m : ℕ) :
    stableCentering F X Q P₀ α m =
      if 1 < α then (m : ℝ) * ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀
      else if α = 1 then (m : ℝ) * truncatedMean (P₀.map (condExpCopyCount F X Q)) (m : ℝ)
      else 0 := by
  rfl

/-- For `1 < α`, `stableCentering` equals `m E[N_F^*]`. -/
theorem stableCentering_of_gt_one {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (P₀ : Measure Ω₀)
    {α : ℝ} (hα : 1 < α) (m : ℕ) :
    stableCentering F X Q P₀ α m = (m : ℝ) * ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀ := by
  rw [stableCentering_def, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- At `α = 1`, `stableCentering` equals `m · truncatedMean(Law(N_F^*), m)`. -/
@[simp]
theorem stableCentering_of_eq_one {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (P₀ : Measure Ω₀) (m : ℕ) :
    stableCentering F X Q P₀ 1 m =
      (m : ℝ) * truncatedMean (P₀.map (condExpCopyCount F X Q)) (m : ℝ) := by
  simp [stableCentering_def]

/-- For `α < 1`, `stableCentering` vanishes identically. -/
theorem stableCentering_of_lt_one {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (F : SimpleGraph W) (X : Ω₀ → ℕ) (Q : Ω₀ → unitInterval) (P₀ : Measure Ω₀)
    {α : ℝ} (hα : α < 1) (m : ℕ) :
    stableCentering F X Q P₀ α m = 0 := by
  rw [stableCentering_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.not_gt,
    ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne]

/-- For `1 < α`, `stableCentering` also equals `m E[N_F]` under `layerMeasure P₀`. -/
theorem stableCentering_eq_mul_integral_singleCopyCount
    {W Ω₀ : Type*} [Fintype W] [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (F : SimpleGraph W)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {α : ℝ} (hα : 1 < α) (m : ℕ) :
    stableCentering F X Q P₀ α m =
      (m : ℝ) * ∫ ω, (singleCopyCount F X Q ω : ℝ) ∂(layerMeasure P₀) := by
  rw [stableCentering_of_gt_one F X Q P₀ hα m,
    integral_singleCopyCount_eq_integral_condExpCopyCount P₀ F hXQ]

/-- Spectrally positive `α`-stable limit law `G_{α, a}` (`0 < α < 2`, `a > 0`):
`stableAttrOneMeasure 1 a (a * (1 - γ))` at `α = 1`, and `stableAttrMeasure α 1 a` for `α ≠ 1`. -/
noncomputable def stableLimitMeasure (α a : ℝ) : Measure ℝ :=
  if α = 1 then stableAttrOneMeasure 1 a (a * (1 - Real.eulerMascheroniConstant))
  else stableAttrMeasure α 1 a

/-- Definitional expansion of `stableLimitMeasure`. -/
theorem stableLimitMeasure_def (α a : ℝ) :
    stableLimitMeasure α a =
      if α = 1 then stableAttrOneMeasure 1 a (a * (1 - Real.eulerMascheroniConstant))
      else stableAttrMeasure α 1 a := by
  rfl

/-- At `α = 1`, `stableLimitMeasure 1 a` is `stableAttrOneMeasure 1 a (a * (1 - γ))`. -/
@[simp]
theorem stableLimitMeasure_one (a : ℝ) :
    stableLimitMeasure 1 a =
      stableAttrOneMeasure 1 a (a * (1 - Real.eulerMascheroniConstant)) := by
  simp [stableLimitMeasure_def]

/-- For `α ≠ 1`, `stableLimitMeasure α a` is `stableAttrMeasure α 1 a`. -/
theorem stableLimitMeasure_of_ne_one {α : ℝ} (hα : α ≠ 1) (a : ℝ) :
    stableLimitMeasure α a = stableAttrMeasure α 1 a := by
  rw [stableLimitMeasure_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα]

/-- For every `0 < α < 2` and `a : ℝ`, `stableLimitMeasure α a` is a probability measure. -/
theorem isProbabilityMeasure_stableLimitMeasure {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (a : ℝ) :
    IsProbabilityMeasure (stableLimitMeasure α a) := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [stableLimitMeasure_of_ne_one hlt.ne]
    exact isProbabilityMeasure_stableAttrMeasure_of_lt_one ⟨hα0, hlt⟩ (by simp) a
  · rw [stableLimitMeasure_one]
    exact isProbabilityMeasure_stableAttrOneMeasure (by simp) _ _
  · rw [stableLimitMeasure_of_ne_one hgt.ne']
    exact isProbabilityMeasure_stableAttrMeasure ⟨hgt, hα2⟩ (by simp) a

end CenteringAndLimitLaw

/-! ### 2. Generalized Central Limit Theorem for Nonnegative i.i.d. Layer Sums and `S_F^*` -/

section ConditionalSumStableLimit

private lemma tendstoInDistribution_iid_nonneg_stable
    {S Ω' : Type*} [MeasurableSpace S] [MeasurableSpace Ω']
    (P_S : Measure S) [IsProbabilityMeasure P_S] (P' : Measure Ω') [IsProbabilityMeasure P']
    {g : S → ℝ} (hg : Measurable g) (hgnn : ∀ s, 0 ≤ g s)
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P_S.real {s | t < g s}) atTop (𝓝 a))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun (M : ℕ) (x : ℕ → S) ↦
        ((∑ i ∈ Finset.range M, g (x i)) -
          (if 1 < α then (M : ℝ) * ∫ s, g s ∂P_S
           else if α = 1 then (M : ℝ) * truncatedMean (P_S.map g) (M : ℝ)
           else 0)) / (M : ℝ) ^ (1 / α))
      atTop Z (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ P_S) P' := by
  let P_inf : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ ↦ P_S
  let μ : Measure ℝ := P_S.map g
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let ξ : ℕ → (ℕ → S) → ℝ := fun i x ↦ g (x i)
  have hIndep : iIndepFun ξ P_inf :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_S) fun _ ↦ hg
  have hmp (i : ℕ) : MeasurePreserving (fun x : ℕ → S ↦ x i) P_inf P_S :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P_S) i
  have hLaw (i : ℕ) : HasLaw (ξ i) μ P_inf :=
    { aemeasurable := (hg.comp (measurable_pi_apply i)).aemeasurable
      map_eq := by
        change P_inf.map (g ∘ fun x ↦ x i) = P_S.map g
        rw [← Measure.map_map hg (measurable_pi_apply i), (hmp i).map_eq] }
  have hRight_μ : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Ici y)) atTop (𝓝 a) :=
    tendsto_rpow_mul_Ici_of_Ioi <| htail.congr fun t ↦ by
      rw [map_measureReal_apply hg measurableSet_Ioi]; rfl
  have hLeft_μ : Tendsto (fun y : ℝ ↦ y ^ α * μ.real (Set.Iic (-y))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      have hemp : g ⁻¹' Set.Iic (-y) = ∅ := by
        ext s; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        linarith [hgnn s]
      dsimp only [μ]
      rw [map_measureReal_apply hg measurableSet_Iic, hemp, measureReal_empty, mul_zero]
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hZ' : HasLaw Z (stableAttrMeasure α 1 a) P' := by
      rwa [← stableLimitMeasure_of_ne_one hlt.ne]
    have hclt := tendstoInDistribution_stable_of_right_tail_of_lt_one
      ⟨hα0, hlt⟩ ha hIndep hLaw hRight_μ hLeft_μ hZ'
    have hEq :
        (fun (M : ℕ) (x : ℕ → S) ↦
          ((∑ i ∈ Finset.range M, g (x i)) -
            (if 1 < α then (M : ℝ) * ∫ s, g s ∂P_S
             else if α = 1 then (M : ℝ) * truncatedMean (P_S.map g) (M : ℝ)
             else 0)) / (M : ℝ) ^ (1 / α)) =
        fun (M : ℕ) (x : ℕ → S) ↦ ((M : ℝ) ^ (1 / α))⁻¹ * ∑ i ∈ Finset.range M, ξ i x := by
      ext M x
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, sub_zero, div_eq_inv_mul]
    exact hEq ▸ hclt
  · have hZ' :
        HasLaw Z (stableAttrOneMeasure 1 a (a * (1 - Real.eulerMascheroniConstant))) P' := by
      rwa [← stableLimitMeasure_one]
    have hRight1 : Tendsto (fun y : ℝ ↦ y * μ.real (Set.Ici y)) atTop (𝓝 a) := by
      simpa only [Real.rpow_one] using hRight_μ
    have hLeft1 : Tendsto (fun y : ℝ ↦ y * μ.real (Set.Iic (-y))) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using hLeft_μ
    have hclt := tendstoInDistribution_stable_one_of_right_tail ha hIndep hLaw hRight1 hLeft1 hZ'
    have hEq :
        (fun (M : ℕ) (x : ℕ → S) ↦
          ((∑ i ∈ Finset.range M, g (x i)) -
            (if (1 : ℝ) < 1 then (M : ℝ) * ∫ s, g s ∂P_S
             else if (1 : ℝ) = 1 then (M : ℝ) * truncatedMean (P_S.map g) (M : ℝ)
             else 0)) / (M : ℝ) ^ (1 / (1 : ℝ))) =
        fun (M : ℕ) (x : ℕ → S) ↦
          ((M : ℝ))⁻¹ * (∑ i ∈ Finset.range M, ξ i x - (M : ℝ) * truncatedMean μ (M : ℝ)) := by
      ext M x
      rw [div_self one_ne_zero, Real.rpow_one]
      simp only [lt_irrefl, ↓reduceIte, div_eq_inv_mul, ξ, μ]
    exact hEq ▸ hclt
  · have hZ' : HasLaw Z (stableAttrMeasure α 1 a) P' := by
      rwa [← stableLimitMeasure_of_ne_one hgt.ne']
    let c : ℝ := ∫ s, g s ∂P_S
    let g' : S → ℝ := fun s ↦ g s - c
    have hg' : Measurable g' := hg.sub measurable_const
    let ν : Measure ℝ := P_S.map g'
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hg'.aemeasurable).mpr inferInstance
    let ξ' : ℕ → (ℕ → S) → ℝ := fun i x ↦ g' (x i)
    have hIndep' : iIndepFun ξ' P_inf :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_S) fun _ ↦ hg'
    have hLaw' (i : ℕ) : HasLaw (ξ' i) ν P_inf :=
      { aemeasurable := (hg'.comp (measurable_pi_apply i)).aemeasurable
        map_eq := by
          change P_inf.map (g' ∘ fun x ↦ x i) = P_S.map g'
          rw [← Measure.map_map hg' (measurable_pi_apply i), (hmp i).map_eq] }
    have hg_int : Integrable g P_S :=
      integrable_of_tendsto_rpow_mul (Filter.Eventually.of_forall hgnn) hg.aemeasurable hgt htail
    have hInt_ν : Integrable id ν :=
      (integrable_map_measure aestronglyMeasurable_id hg'.aemeasurable).mpr
        (hg_int.sub (integrable_const c))
    have hMean_ν : ∫ x, x ∂ν = 0 := by
      have hmap := integral_map (μ := P_S) hg'.aemeasurable aestronglyMeasurable_id
      dsimp only [id_eq, g', ν] at hmap ⊢
      rw [hmap, integral_sub hg_int (integrable_const c), integral_const, probReal_univ, one_smul,
        sub_self]
    have hν_eq : ν = μ.map (fun x ↦ x - c) := by
      dsimp only [ν, μ, g']
      exact (Measure.map_map (continuous_sub_right c).measurable hg).symm
    have hRight_ν : Tendsto (fun y : ℝ ↦ y ^ α * ν.real (Set.Ici y)) atTop (𝓝 a) := by
      rw [hν_eq]
      exact tendsto_rpow_mul_sub_const_Ici c hRight_μ
    have hLeft_ν : Tendsto (fun y : ℝ ↦ y ^ α * ν.real (Set.Iic (-y))) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| (eventually_gt_atTop c).mono fun y hy ↦ by
        have hemp : g' ⁻¹' Set.Iic (-y) = ∅ := by
          ext s; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, g']
          linarith [hgnn s]
        dsimp only [ν]
        rw [map_measureReal_apply hg' measurableSet_Iic, hemp, measureReal_empty, mul_zero]
    have hclt := tendstoInDistribution_stable_of_right_tail
      ⟨hgt, hα2⟩ ha hIndep' hLaw' hInt_ν hMean_ν hRight_ν hLeft_ν hZ'
    have hEq :
        (fun (M : ℕ) (x : ℕ → S) ↦
          ((∑ i ∈ Finset.range M, g (x i)) -
            (if 1 < α then (M : ℝ) * ∫ s, g s ∂P_S
             else if α = 1 then (M : ℝ) * truncatedMean (P_S.map g) (M : ℝ)
             else 0)) / (M : ℝ) ^ (1 / α)) =
        fun (M : ℕ) (x : ℕ → S) ↦ ((M : ℝ) ^ (1 / α))⁻¹ * ∑ i ∈ Finset.range M, ξ' i x := by
      ext M x
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      dsimp only [ξ', g', c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        div_eq_inv_mul]
    exact hEq ▸ hclt

private lemma tendstoInDistribution_sum_layerSample_stable
    {Ω₀ Ω' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {g : LayerSample Ω₀ → ℝ} (hg : Measurable g) (hgnn : ∀ s, 0 ≤ g s)
    (n : ℕ → ℕ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {s | t < g s}) atTop (𝓝 a))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun k (ω : SuperpositionSpace Ω₀ (n k)) ↦
        ((∑ i ∈ Finset.range (m k), g (ω.1 i)) -
          (if 1 < α then (m k : ℝ) * ∫ s, g s ∂(layerMeasure P₀)
           else if α = 1 then (m k : ℝ) * truncatedMean ((layerMeasure P₀).map g) (m k : ℝ)
           else 0)) / (m k : ℝ) ^ (1 / α))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  let P_inf : Measure (ℕ → LayerSample Ω₀) := Measure.infinitePi fun _ : ℕ ↦ layerMeasure P₀
  let B : ℕ → ℝ := fun M ↦
    if 1 < α then (M : ℝ) * ∫ s, g s ∂(layerMeasure P₀)
    else if α = 1 then (M : ℝ) * truncatedMean ((layerMeasure P₀).map g) (M : ℝ)
    else 0
  let V : ℕ → (ℕ → LayerSample Ω₀) → ℝ :=
    fun M x ↦ ((∑ i ∈ Finset.range M, g (x i)) - B M) / (M : ℝ) ^ (1 / α)
  let U : ∀ k : ℕ, SuperpositionSpace Ω₀ (n k) → ℝ :=
    fun k ω ↦ ((∑ i ∈ Finset.range (m k), g (ω.1 i)) - B (m k)) / (m k : ℝ) ^ (1 / α)
  have hmV (M : ℕ) : Measurable (V M) :=
    ((Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)).sub
      measurable_const).div_const _
  have hUV (k : ℕ) : U k = V (m k) ∘ Prod.fst := rfl
  have hclt := tendstoInDistribution_iid_nonneg_stable
    (layerMeasure P₀) P' hg hgnn ha hα0 hα2 htail hZ
  refine
    { forall_aemeasurable := fun k ↦ ((hmV (m k)).comp measurable_fst).aemeasurable
      aemeasurable_limit := hZ.aemeasurable
      tendsto := ?_ }
  have hmap_eq : (fun k : ℕ ↦
      (⟨(superpositionMeasure P₀ (n k)).map (U k), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      (fun M : ℕ ↦ ⟨P_inf.map (V M), inferInstance⟩) ∘ m := by
    ext k : 1
    apply Subtype.ext
    dsimp only [Function.comp_apply, ProbabilityMeasure.coe_mk]
    rw [hUV k, ← Measure.map_map (hmV (m k)) measurable_fst, superpositionMeasure_def,
      (measurePreserving_fst (μ := P_inf)
        (ν := Measure.infinitePi fun _ : ℕ ↦
          uniformOn (Set.univ : Set (Equiv.Perm (Fin (n k)))))).map_eq]
  change Tendsto
    (fun k : ℕ ↦ (⟨(superpositionMeasure P₀ (n k)).map (U k), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop _
  rw [hmap_eq]
  exact hclt.tendsto.comp hm

/-- Generalized central limit theorem for the sum `S_F^*` of conditional subgraph-count
expectations: if `P₀(N_F^* > t) = (a + o(1)) t^{-α}` with `a > 0` and `0 < α < 2`, then
`(S_F^* - B_{m_k}) / m_k^{1/α}` converges in distribution to `stableLimitMeasure α a`. -/
theorem tendstoInDistribution_sumCondExpCopyCount
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    (F : SimpleGraph W) {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval}
    (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    {m n : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun k ω ↦
        (sumCondExpCopyCount F X Q (m k) ω - stableCentering F X Q P₀ α (m k)) /
          (m k : ℝ) ^ (1 / α))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  let g : LayerSample Ω₀ → ℝ := fun s ↦ condExpCopyCount F X Q s.1
  have hm_ce : Measurable (condExpCopyCount F X Q) := measurable_condExpCopyCount F hXQ
  have hg : Measurable g := hm_ce.comp measurable_fst
  have hgnn : ∀ s, 0 ≤ g s := fun s ↦ by
    dsimp only [g]; rw [condExpCopyCount_def]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (Q s.1).2.1 _)
  have hmp_fst : MeasurePreserving (Prod.fst : LayerSample Ω₀ → Ω₀) (layerMeasure P₀) P₀ := by
    rw [layerMeasure_def]; exact measurePreserving_fst
  have hmap_g : (layerMeasure P₀).map g = P₀.map (condExpCopyCount F X Q) := by
    change (layerMeasure P₀).map (condExpCopyCount F X Q ∘ Prod.fst) = _
    rw [← Measure.map_map hm_ce measurable_fst, hmp_fst.map_eq]
  have hint_g : ∫ s, g s ∂(layerMeasure P₀) = ∫ ω₀, condExpCopyCount F X Q ω₀ ∂P₀ := by
    have h := integral_map (μ := layerMeasure P₀) measurable_fst.aemeasurable
      hm_ce.aestronglyMeasurable
    rw [hmp_fst.map_eq] at h
    exact h.symm
  have htail_g : Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {s | t < g s})
      atTop (𝓝 a) :=
    htail.congr fun t ↦ by
      congr 1
      exact (hmp_fst.measureReal_preimage (hm_ce measurableSet_Ioi).nullMeasurableSet).symm
  have hclt := tendstoInDistribution_sum_layerSample_stable
    P₀ P' hg hgnn n hm ha hα0 hα2 htail_g hZ
  have hEq :
      (fun k (ω : SuperpositionSpace Ω₀ (n k)) ↦
        ((∑ i ∈ Finset.range (m k), g (ω.1 i)) -
          (if 1 < α then (m k : ℝ) * ∫ s, g s ∂(layerMeasure P₀)
           else if α = 1 then (m k : ℝ) * truncatedMean ((layerMeasure P₀).map g) (m k : ℝ)
           else 0)) / (m k : ℝ) ^ (1 / α)) =
      fun k ω ↦
        (sumCondExpCopyCount F X Q (m k) ω - stableCentering F X Q P₀ α (m k)) /
          (m k : ℝ) ^ (1 / α) := by
    ext k ω
    rw [sumCondExpCopyCount_def, stableCentering_def, hint_g, hmap_g]
    rfl
  exact hEq ▸ hclt

end ConditionalSumStableLimit

/-! ### 3. Stable Approximation to Subgraph Counts and Clique Specialization -/

section StableLimit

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

/-- Shared `α`-stable approximation core given quantitative polychromatic decay
`n_k^{v_F - 1/α} h_F(n_k, m_k) → 0`: for balanced `2`-vertex-connected `F` with `E[X] < ∞` and
regularly varying conditional tail `t^α P₀(N_F^* > t) → a`, `(𝒩_F - B_{m_k}) / m_k^{1/α}`
converges in distribution to `stableLimitMeasure α a`. -/
theorem stable_limit_of_poly
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2) (hbal : F.IsDensityBalanced)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a))
    (hpoly : Tendsto (fun k ↦
      (n k : ℝ) ^ ((Fintype.card W : ℝ) - 1 / α) * expectedPolyColorings F X Q (n k) (m k) P₀)
      atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          stableCentering F X Q P₀ α (m k)) / (m k : ℝ) ^ (1 / α))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hm : Tendsto m atTop atTop := tendsto_atTop_of_tendsto_div hn hν hdiv
  have hW3 : 3 ≤ Fintype.card W := by
    have h := hF.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at h
  have hconn : F.Connected := hF.connected (by decide)
  let g : LayerSample Ω₀ → ℝ := fun s ↦ (singleCopyCount F X Q s : ℝ)
  have hg : Measurable g :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_singleCopyCount F hXQ)
  have hgnn : ∀ s, 0 ≤ g s := fun _ ↦ Nat.cast_nonneg _
  have htail_N : Tendsto (fun t : ℝ ↦ t ^ α * (layerMeasure P₀).real {s | t < g s})
      atTop (𝓝 a) :=
    tendsto_rpow_mul_singleCopyCount_gt P₀ F hW3 hbal hconn hXQ ha hα0 hα2 htail
  have hU0 := tendstoInDistribution_sum_layerSample_stable
    P₀ P' hg hgnn n hm ha hα0 hα2 htail_N hZ
  let B_N : ℕ → ℝ := fun M ↦
    if 1 < α then (M : ℝ) * ∫ s, g s ∂(layerMeasure P₀)
    else if α = 1 then (M : ℝ) * truncatedMean ((layerMeasure P₀).map g) (M : ℝ)
    else 0
  let U : ∀ k : ℕ, SuperpositionSpace Ω₀ (n k) → ℝ :=
    fun k ω ↦ ((sumLayerCopyCount F X Q (m k) ω : ℝ) - B_N (m k)) / (m k : ℝ) ^ (1 / α)
  have hU_eq :
      (fun k (ω : SuperpositionSpace Ω₀ (n k)) ↦
        ((∑ i ∈ Finset.range (m k), g (ω.1 i)) -
          (if 1 < α then (m k : ℝ) * ∫ s, g s ∂(layerMeasure P₀)
           else if α = 1 then (m k : ℝ) * truncatedMean ((layerMeasure P₀).map g) (m k : ℝ)
           else 0)) / (m k : ℝ) ^ (1 / α)) = U := by
    ext k ω
    dsimp only [U, B_N, g]
    rw [sumLayerCopyCount_def, Nat.cast_sum]
    simp only [layerCopyCount_def]
  have hU_clt : TendstoInDistribution U atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' :=
    hU_eq ▸ hU0
  let W_rv : ∀ k : ℕ, SuperpositionSpace Ω₀ (n k) → ℝ :=
    fun k ω ↦ ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
      stableCentering F X Q P₀ α (m k)) / (m k : ℝ) ^ (1 / α)
  have hW_meas (k : ℕ) : AEMeasurable (W_rv k) (superpositionMeasure P₀ (n k)) :=
    (((measurable_superpositionCopyCount_real F hXQ (n k) (m k)).sub
      measurable_const).div_const _).aemeasurable
  let δ : ℕ → ℝ := fun k ↦ (B_N (m k) - stableCentering F X Q P₀ α (m k)) / (m k : ℝ) ^ (1 / α)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      dsimp only [δ, B_N]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
        stableCentering_of_lt_one F X Q P₀ hlt (m k), sub_self, zero_div]
    · have htail1 : Tendsto (fun t : ℝ ↦ t * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
          atTop (𝓝 a) := by
        simpa only [Real.rpow_one] using htail
      have htrunc := (tendsto_truncatedMean_singleCopyCount_sub_condExpCopyCount_zero
        P₀ F hW3 hbal hconn hXQ ha htail1).comp (tendsto_natCast_atTop_atTop.comp hm)
      refine htrunc.congr' ?_
      filter_upwards [hm.eventually_ge_atTop 1] with k hmk
      have hmk_ne : (m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmk).ne'
      dsimp only [δ, B_N, Function.comp_apply, g]
      simp only [lt_irrefl, ↓reduceIte, stableCentering_of_eq_one, one_div_one, Real.rpow_one]
      rw [← mul_sub, mul_div_cancel_left₀ _ hmk_ne]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      dsimp only [δ, B_N, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
        stableCentering_eq_mul_integral_singleCopyCount P₀ F hXQ hgt (m k), sub_self, zero_div]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hU_clt hW_meas fun ε hε ↦ ?_
  have hprob := tendstoInMeasure_div_rpow_superposition_sub_sum
    P₀ hF hXQ hXint hn hν hdiv (one_div_pos.mpr hα0) hpoly (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hδ_lt : ∀ᶠ k in atTop, |δ k| < ε / 2 := by
    have h := hδ.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    filter_upwards [h] with k hk
    simpa [Real.dist_eq] using hk
  filter_upwards [hδ_lt] with k hkδ
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  change ε ≤ dist (W_rv k ω) (U k ω) at hω
  change ε / 2 ≤ |((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
    (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ (1 / α)|
  rw [Real.dist_eq] at hω
  have hsplit : W_rv k ω - U k ω =
      ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
        (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ (1 / α) + δ k := by
    dsimp only [W_rv, U, δ]
    ring
  rw [hsplit] at hω
  linarith [abs_add_le
    (((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
      (sumLayerCopyCount F X Q (m k) ω : ℝ)) / (m k : ℝ) ^ (1 / α))
    (δ k)]

/-- Stable limit theorem for subgraph counts of balanced `2`-vertex-connected graphs: if
`n_k → ∞`, `m_k / n_k → ν > 0`, `E[X] < ∞`, `t^α P₀(N_F^* > t) → a` (`a > 0`, `0 < α < 2`), and
`E[X^{1 + s(1 - 1/(α e_F))} Q^s] < ∞` for `1 ≤ s ≤ v_F - 1`, then
`(𝒩_F - B_{m_k}) / m_k^{1/α}` converges in distribution to `stableLimitMeasure α a`. -/
theorem stable_limit_B
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2) (hbal : F.IsDensityBalanced)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦ t ^ α * P₀.real {ω₀ | t < condExpCopyCount F X Q ω₀})
      atTop (𝓝 a))
    (hMom : ∀ s ∈ Finset.Icc 1 (Fintype.card W - 1),
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^ (1 + (s : ℝ) * (1 - 1 / (α * (F.edgeSet.ncard : ℝ)))) *
          (Q ω₀ : ℝ) ^ s) P₀)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          stableCentering F X Q P₀ α (m k)) / (m k : ℝ) ^ (1 / α))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hmn := isBigO_of_tendsto_div hn hdiv
  have hpoly := tendsto_expectedPolyColorings_mul_rpow_zero_of_isTwoConnected
    P₀ hF hXQ hn hmn hα0 hMom
  exact stable_limit_of_poly P₀ P' hF hbal hXQ hXint hn hν hdiv ha hα0 hα2 htail hpoly hZ

/-- Sharpened `α`-stable limit theorem for `k`-cliques (`3 ≤ k`) under the threshold mixed-moment
condition `E[X^{r - \hat r · 2 / (α k (k - 1))} Q^{\hat r}] < ∞` for `2 ≤ r ≤ k` with
`\hat r = (r - 1).choose 2 + 1`. -/
theorem remark_clique_stable {k : ℕ} (hk : 3 ≤ k)
    {Ω₀ Ω' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hXint : Integrable (fun ω₀ ↦ (X ω₀ : ℝ)) P₀)
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun j ↦ (m j : ℝ) / (n j : ℝ)) atTop (𝓝 ν))
    {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα2 : α < 2)
    (htail : Tendsto (fun t : ℝ ↦
      t ^ α * P₀.real {ω₀ | t < condExpCopyCount (completeGraph (Fin k)) X Q ω₀})
      atTop (𝓝 a))
    (hMom : ∀ r ∈ Finset.Icc 2 k,
      Integrable (fun ω₀ ↦
        (X ω₀ : ℝ) ^
            ((r : ℝ) - (((r - 1).choose 2 + 1 : ℕ) : ℝ) *
              (2 / (α * (k : ℝ) * ((k : ℝ) - 1)))) *
          (Q ω₀ : ℝ) ^ ((r - 1).choose 2 + 1)) P₀)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (stableLimitMeasure α a) P') :
    TendstoInDistribution
      (fun j ω ↦
        ((superpositionCopyCount (completeGraph (Fin k)) X Q (n j) (m j) ω : ℝ) -
          stableCentering (completeGraph (Fin k)) X Q P₀ α (m j)) /
          (m j : ℝ) ^ (1 / α))
      atTop Z (fun j ↦ superpositionMeasure P₀ (n j)) P' := by
  have hF := isVertexConnected_two_completeGraph hk
  have hbal : (completeGraph (Fin k)).IsDensityBalanced := by
    rw [completeGraph_eq_top]
    exact SimpleGraph.isDensityBalanced_top
  have hmn := isBigO_of_tendsto_div hn hdiv
  have hpoly0 := tendsto_expectedPolyColorings_completeGraph hk P₀ hXQ hn hmn hα0 hMom
  have hpoly : Tendsto (fun j ↦
      (n j : ℝ) ^ ((Fintype.card (Fin k) : ℝ) - 1 / α) *
        expectedPolyColorings (completeGraph (Fin k)) X Q (n j) (m j) P₀) atTop (𝓝 0) := by
    simpa [Fintype.card_fin] using hpoly0
  exact stable_limit_of_poly P₀ P' hF hbal hXQ hXint hn hν hdiv ha hα0 hα2 htail hpoly hZ

/-- Independent-marginals `α`-stable limit theorem: if `F` is balanced and `2`-vertex-connected,
`X` and `Q` are independent with `P₀(Q > 0) > 0`, `t^γ P₀(X > t) → b > 0` (`1 < γ < 2 v_F`), and
`1 + (v_F - 1)(1 - 1 / (α e_F)) < γ` with `α = γ / v_F`, then `(𝒩_F - B_{m_k}) / m_k^{1/α}`
converges in distribution to `stableLimitMeasure α a` where
`a = b (a_F / v_F!)^α E[Q^{α e_F}]`. -/
theorem corollary_stable
    {W Ω₀ Ω' : Type*} [Fintype W] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] (P' : Measure Ω') [IsProbabilityMeasure P']
    {F : SimpleGraph W} (hF : F.IsVertexConnected 2) (hbal : F.IsDensityBalanced)
    {X : Ω₀ → ℕ} {Q : Ω₀ → unitInterval} (hXQ : Measurable fun ω₀ ↦ (X ω₀, Q ω₀))
    (hIndep : IndepFun X Q P₀) (hQpos : 0 < P₀.real {ω₀ | (0 : ℝ) < (Q ω₀ : ℝ)})
    {m n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {ν : ℝ} (hν : 0 < ν)
    (hdiv : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 ν))
    {b γ : ℝ} (hb : 0 < b) (hγ1 : 1 < γ) (hγ2v : γ < 2 * (Fintype.card W : ℝ))
    (hXtail : Tendsto (fun t : ℝ ↦ t ^ γ * P₀.real {ω₀ | t < (X ω₀ : ℝ)}) atTop (𝓝 b))
    (hxxx : 1 + ((Fintype.card W : ℝ) - 1) *
      (1 - 1 / ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ))) < γ)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (stableLimitMeasure (γ / (Fintype.card W : ℝ))
        (b * ((copyConst F : ℝ) / ((Fintype.card W).factorial : ℝ)) ^
            (γ / (Fintype.card W : ℝ)) *
          ∫ ω₀, (Q ω₀ : ℝ) ^
            ((γ / (Fintype.card W : ℝ)) * (F.edgeSet.ncard : ℝ)) ∂P₀)) P') :
    TendstoInDistribution
      (fun k ω ↦
        ((superpositionCopyCount F X Q (n k) (m k) ω : ℝ) -
          stableCentering F X Q P₀ (γ / (Fintype.card W : ℝ)) (m k)) /
          (m k : ℝ) ^ (1 / (γ / (Fintype.card W : ℝ))))
      atTop Z (fun k ↦ superpositionMeasure P₀ (n k)) P' := by
  have hv3 : 3 ≤ Fintype.card W := by
    have := hF.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hW1 : 1 ≤ Fintype.card W := by omega
  have he1 : 1 ≤ F.edgeSet.ncard :=
    le_trans (by decide) (three_le_ncard_edgeSet_of_isTwoConnected hF)
  have hv_pos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr hW1
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hα0 : 0 < γ / (Fintype.card W : ℝ) := div_pos hγ0 hv_pos
  have hα2 : γ / (Fintype.card W : ℝ) < 2 := (div_lt_iff₀ hv_pos).mpr hγ2v
  obtain ⟨ha, htail⟩ :=
    tendsto_rpow_mul_condExpCopyCount_of_indepFun P₀ hW1 he1 hXQ hIndep hQpos hb hγ0 hXtail
  obtain ⟨hXint, hMom⟩ := integrable_stable_moments_of_tail P₀ hF hXQ hγ1 hXtail hxxx
  exact stable_limit_B P₀ P' hF hbal hXQ hXint hn hν hdiv ha hα0 hα2 htail hMom hZ

end StableLimit

end Papers.arxiv_2107_02683
