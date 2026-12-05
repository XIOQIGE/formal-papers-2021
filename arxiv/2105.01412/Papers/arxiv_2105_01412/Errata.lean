module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Papers.arxiv_2105_01412.ConditionalQuantile
public import Papers.arxiv_2105_01412.ContinuitySets
public import Papers.arxiv_2105_01412.ContinuousOperatorEstimator
public import Papers.arxiv_2105_01412.HilbertOperatorConsistency
public import Papers.arxiv_2105_01412.Model
public import Papers.arxiv_2105_01412.OperatorEstimator
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Source Discrepancy Counterexamples (`arXiv:2105.01412v1`)

Formalizes compiling counterexamples for all five verified source discrepancies in
`ConditionalDistribution.tex`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Erratum 1 (strict `<` on diagonal `t = s`)**: `erratum_strict_varDiffHatGammaC_false`,
   `erratum_strict_holder_error_false`, `erratum_strict_holder_kernel_false`.
2. **Erratum 2 (incomplete ONS in `l:tightness` and Parseval step `\eqref{e:tightnessb}`)**:
   `erratum_tightness_incomplete_ons` (sufficiency fails under Parseval tail `\eqref{e:tightnessb}`)
   and `erratum_tightness_necessity_incomplete_ons` (necessity `tight ⇒ (b)` fails for literal
   `l:tightness`).
3. **Erratum 3 (`cor:unif` without strict crossing `W a < p < W b`)**:
   `erratum_cor_unif_missing_upper_crossing`, `erratum_cor_unif_missing_lower_crossing`.
4. **Erratum 4 (`s:partialA` boundary formulas at `γ = 0` and for `B_{α,β}`)**:
   `erratum_contrastSet_zero_ne`, `erratum_contrastSetC_zero_ne`, `erratum_boundarySet_frontier_ne`.
5. **Erratum 5 (`a:errorind` literal condition vs causal independence)**:
   `erratum_errorind_literal_insufficient`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology Metric Set InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section Erratum1

/-- **Erratum 1a:** In Assumption `a:consist2C`(b), requiring strict `<` for all `t, s ∈ [0, 1]`
fails identically on the diagonal `t = s`, since `varDiffHatGammaC r n t t = 0` while
`M_V^2 * |t - t|^{2α} = 0`. -/
theorem erratum_strict_varDiffHatGammaC_false
    (r : ℕ → C(unitInterval, ℝ)) (n : ℕ) (M_V α : ℝ) (hα : 0 < α) (t : unitInterval) :
    ¬ (varDiffHatGammaC r n t t < M_V ^ 2 * |(t : ℝ) - (t : ℝ)| ^ (2 * α)) := by
  have hlhs : varDiffHatGammaC r n t t = 0 := by rw [varDiffHatGammaC_def]; ring
  have hrhs : M_V ^ 2 * |(t : ℝ) - (t : ℝ)| ^ (2 * α) = 0 := by
    simp [Real.zero_rpow (by positivity : (2 * α : ℝ) ≠ 0)]
  rw [hlhs, hrhs]; exact lt_irrefl 0

/-- **Erratum 1b:** In Assumption `a:continuoussetting`(a), requiring strict `<` for all
`t, s ∈ [0, 1]` fails identically on the diagonal `t = s`. -/
theorem erratum_strict_holder_error_false
    (ε : C(unitInterval, ℝ)) (M_k α : ℝ) (hα : 0 < α) (t : unitInterval) :
    ¬ (|ε t - ε t| < M_k * |(t : ℝ) - (t : ℝ)| ^ α) := by
  simp [Real.zero_rpow hα.ne']

/-- **Erratum 1c:** In the Integral-Kernel Remark (`a:continuoussetting`(b)), requiring strict `<`
for all `t, s ∈ [0, 1]` fails identically on the diagonal `t = s`. -/
theorem erratum_strict_holder_kernel_false
    (ρ : C(unitInterval × unitInterval, ℝ)) (a : unitInterval → ℝ) (α : ℝ)
    (hα : 0 < α) (t u : unitInterval) :
    ¬ (|ρ (t, u) - ρ (t, u)| < a u * |(t : ℝ) - (t : ℝ)| ^ α) := by
  simp [Real.zero_rpow hα.ne']

end Erratum1

section Erratum2

/-- **Erratum 2a (Parseval tail `\eqref{e:tightnessb}`, L1350–1354):** For an incomplete
orthonormal system (`v k = e_{2k+1}` on `ℓ²(ℕ, ℝ)`), the Dirac sequence `μ n = δ_{e_{2n}}`
satisfies literal projection tightness (a) (`(μ n).map Π_k` is tight for every `k`), uniform ball
boundedness (`‖x‖ ≤ 2`), and the Parseval tail condition `\eqref{e:tightnessb}` (`∑_{k ≥ L}
⟪v k, x⟫^2 = 0`), yet `{μ n}` is not tight. -/
theorem erratum_tightness_incomplete_ons :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ (v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (μ : ℕ → Measure (lp (fun _ : ℕ ↦ ℝ) 2)),
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      Orthonormal ℝ v ∧
      (∀ k : ℕ, IsTightMeasureSet
        (Set.range fun n ↦ (μ n).map (fun x ↦ ∑ i ∈ Finset.range k, ⟪v i, x⟫_ℝ • v i))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n, μ n {x | R < ‖x‖} ≤ ENNReal.ofReal ε) ∧
      (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ n,
        μ n {x | δ < ∑' k, if L ≤ k then ⟪v k, x⟫_ℝ ^ 2 else 0} ≤ ENNReal.ofReal ε) ∧
      ¬ IsTightMeasureSet (Set.range μ) := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  obtain ⟨v, μ, hv_eq, hμ, hv, hnorm, htail, hnot⟩ :=
    MeasureTheory.exists_incomplete_orthonormal_not_isTightMeasureSet_l2Nat
  refine ⟨v, μ, fun n ↦ by rw [hμ n]; infer_instance, hv, ?_, ?_, ?_, hnot⟩
  · intro k
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨{(0 : lp (fun _ : ℕ ↦ ℝ) 2)}, isCompact_singleton, ?_⟩
    rintro ν ⟨n, rfl⟩
    dsimp only
    let PiK : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
      fun x ↦ ∑ i ∈ Finset.range k, ⟪v i, x⟫_ℝ • v i
    have hcPi : Continuous PiK := by fun_prop
    have hPi0 : PiK (lp.single 2 (2 * n) (1 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hv_eq i, lp.inner_single_left, lp.single_apply]
      have hne : 2 * i + 1 ≠ 2 * n := by omega
      simp [hne]
    rw [hμ n, Measure.map_dirac' hcPi.measurable, hPi0,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl,
      Set.indicator_of_notMem (by simp)]
    exact zero_le
  · intro ε _
    refine ⟨2, by norm_num, fun n ↦ ?_⟩
    rw [hμ n]
    have hmem : lp.single 2 (2 * n) (1 : ℝ) ∉ {x : lp (fun _ : ℕ ↦ ℝ) 2 | (2 : ℝ) < ‖x‖} := by
      simp [hnorm n]
    have hm : MeasurableSet {x : lp (fun _ : ℕ ↦ ℝ) 2 | (2 : ℝ) < ‖x‖} :=
      (isOpen_Ioi.preimage continuous_norm).measurableSet
    rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem hmem]
    exact zero_le
  · intro δ hδ ε _
    refine ⟨0, fun n ↦ ?_⟩
    rw [hμ n]
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (2 * n) (1 : ℝ)
    let U : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | 0 < ‖x - e‖}
    have hsub : {x : lp (fun _ : ℕ ↦ ℝ) 2 |
        δ < ∑' k, if 0 ≤ k then ⟪v k, x⟫_ℝ ^ 2 else 0} ⊆ U := by
      intro x hx
      change 0 < ‖x - e‖
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hxe ↦ ?_)
      subst hxe
      have h0 := htail n 0
      change δ < ∑' k, if 0 ≤ k then ⟪v k, e⟫_ℝ ^ 2 else 0 at hx
      linarith
    have hU_meas : MeasurableSet U :=
      (isOpen_Ioi.preimage (continuous_norm.comp (continuous_sub_right e))).measurableSet
    have hU_zero : Measure.dirac e U = 0 := by
      rw [Measure.dirac_apply' e hU_meas, Set.indicator_of_notMem (by simp [U])]
    exact (measure_mono hsub).trans (hU_zero.le.trans zero_le)

/-- **Erratum 2b (Necessity `tight ⇒ (b)` in Lemma `l:tightness`, L1280–1293):** Without
completeness of the orthonormal system, the necessity direction of Lemma `l:tightness` fails: for
`v k = e_{k+1}` on `ℓ²(ℕ, ℝ)` and the tight constant family `μ n = δ_{e_0}`, every residual norm
`‖x - Π_k x‖` equals `1` almost surely, so `(b)` fails for `ε = 1 / 2`. -/
theorem erratum_tightness_necessity_incomplete_ons :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
    ∃ (v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (μ : ℕ → Measure (lp (fun _ : ℕ ↦ ℝ) 2)),
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      Orthonormal ℝ v ∧
      IsTightMeasureSet (Set.range μ) ∧
      ∀ k n : ℕ, μ n {x | 1 / 2 < ‖x - ∑ i ∈ Finset.range k, ⟪v i, x⟫_ℝ • v i‖} = 1 := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := borel (lp (fun _ : ℕ ↦ ℝ) 2)
  have _ : BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) := ⟨rfl⟩
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 (k + 1) (1 : ℝ)
  let μ : ℕ → Measure (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦ Measure.dirac e0
  refine ⟨v, μ, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    simp only [v, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> first | exact (h1 (by omega)).elim | exact (h2 (by omega)).elim | simp
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨{e0}, isCompact_singleton, ?_⟩
    rintro ν ⟨n, rfl⟩
    rw [show μ n {e0}ᶜ = 0 by
      rw [Measure.dirac_apply' e0 isClosed_singleton.measurableSet.compl,
        Set.indicator_of_notMem (by simp)]]
    exact zero_le
  · intro k n
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ ‖x - ∑ i ∈ Finset.range k, ⟪v i, x⟫_ℝ • v i‖
    have hf_cont : Continuous f := by fun_prop
    have hmem : e0 ∈ f ⁻¹' Set.Ioi (1 / 2) := by
      have hsum : ∑ i ∈ Finset.range k, ⟪v i, e0⟫_ℝ • v i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [v, e0, lp.inner_single_left, lp.single_apply]
      have hnorm0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      change 1 / 2 < ‖e0 - ∑ i ∈ Finset.range k, ⟪v i, e0⟫_ℝ • v i‖
      rw [hsum, sub_zero, hnorm0]; norm_num
    change Measure.dirac e0 (f ⁻¹' Set.Ioi (1 / 2)) = 1
    rw [Measure.dirac_apply' e0 (isOpen_Ioi.preimage hf_cont).measurableSet,
      Set.indicator_of_mem hmem]; rfl

end Erratum2

section Erratum3

/-- **Erratum 3a (`cor:unif`, missing upper crossing):** On `[0, 1]` with `p = 3 / 4` and
`W(ξ) = hatP_n(ξ) = ξ / 2`, `W` is continuous and strictly increasing and `hatP_n → W` uniformly,
yet `W(1) = 1 / 2 < 3 / 4 = p`, so `hatXiP = 0` and `W(hatXiP)` does not converge in probability
to `3 / 4`. -/
theorem erratum_cor_unif_missing_upper_crossing :
    let P : Measure Unit := Measure.dirac ()
    let W : ℝ → Unit → ℝ := fun ξ _ ↦ ξ / 2
    let hatP : ℕ → Unit → ℝ → ℝ := fun _ _ ξ ↦ ξ / 2
    ContinuousOn (fun ξ ↦ W ξ ()) (Set.Icc 0 1) ∧
    StrictMonoOn (fun ξ ↦ W ξ ()) (Set.Icc 0 1) ∧
    (∀ n, MonotoneOn (hatP n ()) (Set.Icc 0 1)) ∧
    (∀ n, ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt (hatP n ()) (Set.Ici ξ) ξ) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop (W ξ)) ∧
    ¬ TendstoInMeasure P (fun n ω ↦ W (hatXiP hatP 0 1 (3 / 4) n ω) ω) atTop (fun _ ↦ 3 / 4) := by
  dsimp only
  refine ⟨(continuous_id.div_const 2).continuousOn,
    fun x _ y _ hxy ↦ div_lt_div_of_pos_right hxy two_pos,
    fun _ x _ y _ hxy ↦ div_le_div_of_nonneg_right hxy two_pos.le,
    fun _ ξ _ ↦ (continuous_id.div_const 2).continuousWithinAt,
    fun ξ _ ↦ by rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge], ?_⟩
  intro htend
  have hval : ∀ n ω, hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ ξ / 2) 0 1 (3 / 4) n ω = 0 := by
    intro n ω
    rw [hatXiP_def]
    have hempty : {ξ ∈ Set.Icc (0 : ℝ) 1 | (3 / 4 : ℝ) ≤ ξ / 2} = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro hξ; linarith [hξ.2]
    rw [hempty, Real.sInf_empty]
  have hnorm := (tendstoInMeasure_iff_norm.mp htend) (1 / 2) (by norm_num)
  have heq : ∀ n : ℕ, Measure.dirac ()
      {ω : Unit | (1 / 2 : ℝ) ≤
        ‖hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ ξ / 2) 0 1 (3 / 4) n ω / 2 - 3 / 4‖} = 1 := by
    intro n
    have hset : {ω : Unit | (1 / 2 : ℝ) ≤
        ‖hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ ξ / 2) 0 1 (3 / 4) n ω / 2 - 3 / 4‖} =
        Set.univ := by
      ext ω
      simp only [hval n ω, zero_div, zero_sub, norm_neg, Real.norm_eq_abs, Set.mem_ofPred_eq,
        Set.mem_univ, iff_true]
      norm_num
    rw [hset, measure_univ]
  simp_rw [heq] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- **Erratum 3b (`cor:unif`, missing lower crossing):** On `[0, 1]` with `p = 1 / 2` and
`W(ξ) = hatP_n(ξ) = 3 / 4 + ξ / 4`, `W(0) = 3 / 4 > 1 / 2 = p`, so `hatXiP = 0` and
`W(hatXiP) = 3 / 4` does not converge in probability to `1 / 2`. -/
theorem erratum_cor_unif_missing_lower_crossing :
    let P : Measure Unit := Measure.dirac ()
    let W : ℝ → Unit → ℝ := fun ξ _ ↦ 3 / 4 + ξ / 4
    let hatP : ℕ → Unit → ℝ → ℝ := fun _ _ ξ ↦ 3 / 4 + ξ / 4
    ContinuousOn (fun ξ ↦ W ξ ()) (Set.Icc 0 1) ∧
    StrictMonoOn (fun ξ ↦ W ξ ()) (Set.Icc 0 1) ∧
    (∀ n, MonotoneOn (hatP n ()) (Set.Icc 0 1)) ∧
    (∀ n, ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt (hatP n ()) (Set.Ici ξ) ξ) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P (fun n ω ↦ hatP n ω ξ) atTop (W ξ)) ∧
    (∀ n ω, hatXiP hatP 0 1 (1 / 2) n ω = 0) ∧
    ¬ TendstoInMeasure P (fun n ω ↦ W (hatXiP hatP 0 1 (1 / 2) n ω) ω) atTop (fun _ ↦ 1 / 2) := by
  dsimp only
  have hval : ∀ n ω,
      hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ 3 / 4 + ξ / 4) 0 1 (1 / 2) n ω = 0 := by
    intro n ω
    rw [hatXiP_def]
    have hset : {ξ ∈ Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) ≤ 3 / 4 + ξ / 4} = Set.Icc 0 1 := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
      intro hξ; linarith [hξ.1]
    rw [hset, csInf_Icc zero_le_one]
  refine ⟨(continuous_const.add (continuous_id.div_const 4)).continuousOn,
    fun x _ y _ hxy ↦ by dsimp only; linarith,
    fun _ x _ y _ hxy ↦ by dsimp only; linarith,
    fun _ ξ _ ↦ (continuous_const.add (continuous_id.div_const 4)).continuousWithinAt,
    fun ξ _ ↦ by rw [tendstoInMeasure_iff_norm]; intro ε hε; simp [hε.not_ge], hval, ?_⟩
  intro htend
  have hnorm := (tendstoInMeasure_iff_norm.mp htend) (1 / 4) (by norm_num)
  have heq : ∀ n : ℕ, Measure.dirac ()
      {ω : Unit | (1 / 4 : ℝ) ≤
        ‖3 / 4 + hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ 3 / 4 + ξ / 4) 0 1 (1 / 2) n ω / 4 -
          1 / 2‖} = 1 := by
    intro n
    have hset : {ω : Unit | (1 / 4 : ℝ) ≤
        ‖3 / 4 + hatXiP (fun (_ : ℕ) (_ : Unit) (ξ : ℝ) ↦ 3 / 4 + ξ / 4) 0 1 (1 / 2) n ω / 4 -
          1 / 2‖} = Set.univ := by
      ext ω
      simp only [hval n ω, zero_div, add_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_univ,
        iff_true]
      norm_num
    rw [hset, measure_univ]
  simp_rw [heq] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end Erratum3

section Erratum4

/-- **Erratum 4a (`s:partialA`, contrast set boundary at `γ = 0`):** On any real inner product space
`H₂`, `contrastSet 0 0 = ∅` has empty frontier, whereas `{y | ⟪y, 0⟫_ℝ = 0} = Set.univ ≠ ∅`. -/
theorem erratum_contrastSet_zero_ne
    {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] :
    frontier (contrastSet (0 : H₂) 0) ≠ {y : H₂ | ⟪y, (0 : H₂)⟫_ℝ = 0} := by
  have hempty : contrastSet (0 : H₂) 0 = ∅ := by ext y; simp [mem_contrastSet_iff]
  intro heq
  rw [hempty, frontier_empty] at heq
  have hmem : (0 : H₂) ∈ ({y : H₂ | ⟪y, (0 : H₂)⟫_ℝ = 0} : Set H₂) := by simp
  rw [← heq] at hmem; exact hmem

/-- **Erratum 4b (`s:partialA`, continuous contrast set boundary at `γ = 0`):** On
`C(unitInterval, ℝ)`, `contrastSetC 0 0 = ∅` has empty frontier, whereas
`{y | ∫ t, 0 * y t = 0} = Set.univ ≠ ∅`. -/
theorem erratum_contrastSetC_zero_ne :
    frontier (contrastSetC (0 : C(unitInterval, ℝ)) 0) ≠
      {y : C(unitInterval, ℝ) | ∫ t : unitInterval, (0 : C(unitInterval, ℝ)) t * y t = 0} := by
  have hempty : contrastSetC (0 : C(unitInterval, ℝ)) 0 = ∅ := by ext y; simp [mem_contrastSetC_iff]
  intro heq
  rw [hempty, frontier_empty] at heq
  have hmem : (0 : C(unitInterval, ℝ)) ∈
      {y : C(unitInterval, ℝ) | ∫ t : unitInterval, (0 : C(unitInterval, ℝ)) t * y t = 0} := by
    simp
  rw [← heq] at hmem; exact hmem

/-- **Erratum 4c (`s:partialA`, boundary formula for `B_{α,β}`):** For `α = 0`, `β = 1`, the curve
`y(t) = 2 t` attains `y.infVal = 0` yet exits `[0, 1]` at `t = 1` (`y(1) = 2 > 1`), so
`y ∉ boundarySet 0 1 = closure (boundarySet 0 1)` and hence `y ∉ frontier (boundarySet 0 1)`. -/
theorem erratum_boundarySet_frontier_ne :
    ∃ y : C(unitInterval, ℝ),
      (y.supVal = 1 ∨ y.infVal = 0) ∧
      y ∉ frontier (boundarySet 0 1) ∧
      frontier (boundarySet 0 1) ≠ {z : C(unitInterval, ℝ) | z.supVal = 1 ∨ z.infVal = 0} := by
  let y : C(unitInterval, ℝ) := ⟨fun t ↦ 2 * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  have hinf : y.infVal = 0 :=
    le_antisymm (by simpa [y] using y.infVal_le_apply (0 : unitInterval))
      ((y.le_infVal_iff 0).mpr fun t ↦ by change 0 ≤ 2 * (t : ℝ); linarith [t.2.1])
  have hnot_mem : y ∉ frontier (boundarySet 0 1) := by
    intro hmem
    have hcl : y ∈ boundarySet 0 1 := by
      have := hmem.1; rwa [(isClosed_boundarySet 0 1).closure_eq] at this
    have h1 := ((mem_boundarySet_iff 0 1 y).mp hcl (1 : unitInterval)).2
    change 2 * (1 : ℝ) ≤ 1 at h1; linarith
  exact ⟨y, Or.inr hinf, hnot_mem, fun heq ↦ hnot_mem (heq ▸ Or.inr hinf)⟩

end Erratum4

section Erratum5

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private instance isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

private def radVal (b : Bool) : ℝ := if b then 1 else -1

private lemma radVal_sq (b : Bool) : radVal b ^ 2 = 1 := by cases b <;> norm_num [radVal]
private lemma abs_radVal (b : Bool) : |radVal b| = 1 := by cases b <;> norm_num [radVal]
private lemma radVal_not (b : Bool) : radVal (!b) = -radVal b := by cases b <;> norm_num [radVal]

private lemma map_not_fairBoolMeasure : fairBoolMeasure.map Bool.not = fairBoolMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite Bool.not) hs]
  simp only [fairBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurable_of_finite Bool.not hs), Measure.dirac_apply' _ hs]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, add_comm]

private lemma map_radVal_neg :
    (fairBoolMeasure.map radVal).map Neg.neg = fairBoolMeasure.map radVal := by
  rw [Measure.map_map measurable_neg (measurable_of_finite radVal)]
  have hcomp : Neg.neg ∘ radVal = radVal ∘ Bool.not := funext fun b ↦ (radVal_not b).symm
  rw [hcomp, ← Measure.map_map (measurable_of_finite radVal) (measurable_of_finite Bool.not),
    map_not_fairBoolMeasure]

private lemma map_radVal_mul_radVal (b : Bool) :
    (fairBoolMeasure.map radVal).map (fun r ↦ r * radVal b) = fairBoolMeasure.map radVal := by
  cases b
  · have heq : (fun r : ℝ ↦ r * radVal false) = Neg.neg := by ext r; simp [radVal]
    rw [heq]; exact map_radVal_neg
  · have heq : (fun r : ℝ ↦ r * radVal true) = id := by ext r; simp [radVal]
    rw [heq]; exact Measure.map_id

private lemma integral_radVal_fairBoolMeasure : ∫ b, radVal b ∂fairBoolMeasure = 0 := by
  have hint : Integrable radVal fairBoolMeasure :=
    Integrable.of_bound (measurable_of_finite radVal).aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by rw [Real.norm_eq_abs, abs_radVal])
  rw [fairBoolMeasure, integral_add_measure hint.left_of_add_measure hint.right_of_add_measure]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, radVal, ↓reduceIte, Bool.false_eq_true]
  ring

/-- **Erratum 5 (`a:errorind`, literal condition vs causal independence):**
On `H₁ = H₂ = ℝ` with `ρ = 0`, taking i.i.d. Rademacher `(X_k)_{k ∈ ℤ}`, an independent fair sign
`S ∈ {±1}`, and `ε_k = S * X_k` yields a valid `RegressionModel` satisfying all standing
`HilbertSetting` hypotheses (mean-zero `L^4`-`m`-approximable `X`, `ε* ∈ L^4`, mean-zero errors)
whose errors are each independent of the ENTIRE covariate sequence `(X_j)_{j ∈ ℤ}` (strictly
stronger than literal `ε_k ⟂ (X_j)_{j ≤ k}` in `a:errorind`), yet
`hatRho M.X M.Y m n ω (M.Xstar ω)` has prediction error `1` identically for every `n ≥ 1` and
`m n ≥ 1`, refuting `OutOfSampleConsistent` (`p:main1`). -/
theorem erratum_errorind_literal_insufficient :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : RegressionModel P (H₁ := ℝ) (H₂ := ℝ)),
      M.ρ = 0 ∧
      (∫ ω, M.Xstar ω ∂P = 0) ∧
      MemLp M.εstar 4 P ∧
      (∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (fX : (ℕ → ℝ) → ℝ),
        Measurable fX ∧ IsLpMApproximable fX μ 4 ∧
        P.map (fun ω k ↦ M.X k ω) =
          (Measure.infinitePi fun _ : ℤ ↦ μ).map (fun z k ↦ causalFunProcess fX k z)) ∧
      (∀ k : ℤ, Integrable (M.ε k) P ∧ ∫ ω, M.ε k ω ∂P = 0) ∧
      (∀ k : ℤ, IndepFun (M.ε k) (fun ω (j : ℤ) ↦ M.X j ω) P) ∧
      ∀ m : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 1 ≤ m n) →
        (∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
          ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖ = 1) ∧
        ¬ OutOfSampleConsistent P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.Xstar := by
  let Ω := (ℤ ⊕ Fin 3) → Bool
  let P : Measure Ω := Measure.infinitePi fun _ : ℤ ⊕ Fin 3 ↦ fairBoolMeasure
  let X : ℤ → Ω → ℝ := fun k ω ↦ radVal (ω (Sum.inl k))
  let S : Ω → ℝ := fun ω ↦ radVal (ω (Sum.inr 0))
  let Xstar : Ω → ℝ := fun ω ↦ radVal (ω (Sum.inr 1))
  let εstar : Ω → ℝ := fun ω ↦ radVal (ω (Sum.inr 2))
  let ε : ℤ → Ω → ℝ := fun k ω ↦ S ω * X k ω
  let Xall : Ω → ℤ → ℝ := fun ω j ↦ X j ω
  let εall : Ω → ℤ → ℝ := fun ω j ↦ ε j ω
  have hm_rad : Measurable radVal := measurable_of_finite radVal
  have hm_X : ∀ k : ℤ, Measurable (X k) := fun k ↦ hm_rad.comp (measurable_pi_apply (Sum.inl k))
  have hm_S : Measurable S := hm_rad.comp (measurable_pi_apply (Sum.inr 0))
  have hm_Xstar : Measurable Xstar := hm_rad.comp (measurable_pi_apply (Sum.inr 1))
  have hm_εstar : Measurable εstar := hm_rad.comp (measurable_pi_apply (Sum.inr 2))
  have hm_ε : ∀ k : ℤ, Measurable (ε k) := fun k ↦ hm_S.mul (hm_X k)
  have hm_Xall : Measurable Xall := measurable_pi_iff.mpr hm_X
  have hm_εall : Measurable εall := measurable_pi_iff.mpr hm_ε
  have hmap_S : P.map S = fairBoolMeasure.map radVal := by
    rw [show S = radVal ∘ (fun ω : Ω ↦ ω (Sum.inr 0)) from rfl,
      ← Measure.map_map hm_rad (measurable_pi_apply (Sum.inr 0)), Measure.infinitePi_map_eval]
  have hmap_Xstar : P.map Xstar = fairBoolMeasure.map radVal := by
    rw [show Xstar = radVal ∘ (fun ω : Ω ↦ ω (Sum.inr 1)) from rfl,
      ← Measure.map_map hm_rad (measurable_pi_apply (Sum.inr 1)), Measure.infinitePi_map_eval]
  have hmap_εstar : P.map εstar = fairBoolMeasure.map radVal := by
    rw [show εstar = radVal ∘ (fun ω : Ω ↦ ω (Sum.inr 2)) from rfl,
      ← Measure.map_map hm_rad (measurable_pi_apply (Sum.inr 2)), Measure.infinitePi_map_eval]
  have hmap_Xall : P.map Xall = Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal := by
    have hm1 : Measurable (fun (b : ℤ → Bool) (k : ℤ) ↦ radVal (b k)) :=
      measurable_pi_iff.mpr fun k ↦ hm_rad.comp (measurable_pi_apply k)
    have hm2 : Measurable (fun (ω : Ω) (k : ℤ) ↦ ω (Sum.inl k)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl k)
    rw [show Xall = (fun (b : ℤ → Bool) (k : ℤ) ↦ radVal (b k)) ∘
          (fun ω (k : ℤ) ↦ ω (Sum.inl k)) from rfl,
      ← Measure.map_map hm1 hm2,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ⊕ Fin 3 ↦ fairBoolMeasure)
        Sum.inl_injective,
      Measure.infinitePi_map_pi (μ := fun _ : ℤ ↦ fairBoolMeasure) fun _ ↦ hm_rad]
  have hind_S_Xall : IndepFun S Xall P := by
    have hdisj : Disjoint ({Sum.inr 0} : Set (ℤ ⊕ Fin 3)) (Set.range Sum.inl) := by
      rw [Set.disjoint_left]; rintro _ rfl ⟨k, hk⟩; cases hk
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℤ ⊕ Fin 3 ↦ fairBoolMeasure) hdisj).comp
      (hm_rad.comp (measurable_pi_apply ⟨Sum.inr 0, rfl⟩))
      (measurable_pi_iff.mpr fun k ↦ hm_rad.comp (measurable_pi_apply ⟨Sum.inl k, ⟨k, rfl⟩⟩))
  have hmap_prod_SX : P.map (fun ω ↦ (S ω, Xall ω)) = (P.map S).prod (P.map Xall) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm_S.aemeasurable hm_Xall.aemeasurable).mp hind_S_Xall
  have hmap_pair_εk_Xall : ∀ k : ℤ,
      P.map (fun ω ↦ (ε k ω, Xall ω)) = (fairBoolMeasure.map radVal).prod (P.map Xall) := by
    intro k
    let Φ : ℝ × (ℤ → ℝ) → ℝ × (ℤ → ℝ) := fun p ↦ (p.1 * p.2 k, p.2)
    have hm_Φ : Measurable Φ :=
      (show Measurable (fun p : ℝ × (ℤ → ℝ) ↦ p.1 * p.2 k) from
        measurable_fst.mul ((measurable_pi_apply k).comp measurable_snd)).prodMk measurable_snd
    rw [show (fun ω ↦ (ε k ω, Xall ω)) = Φ ∘ (fun ω ↦ (S ω, Xall ω)) from rfl,
      ← Measure.map_map hm_Φ (hm_S.prodMk hm_Xall), hmap_prod_SX, hmap_S]
    ext E hE
    rw [Measure.map_apply hm_Φ hE, Measure.prod_apply_symm (hm_Φ hE), Measure.prod_apply_symm hE]
    have hae_range : ∀ᵐ x ∂(P.map Xall), ∃ b : Bool, x k = radVal b := by
      have hm_set : MeasurableSet {x : ℤ → ℝ | ∃ b : Bool, x k = radVal b} := by
        have heq : {x : ℤ → ℝ | ∃ b : Bool, x k = radVal b} =
            (fun x : ℤ → ℝ ↦ x k) ⁻¹' ({1, -1} : Set ℝ) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨b, hb⟩; rw [hb]; cases b <;> simp [radVal]
          · rintro (h | h)
            · exact ⟨true, by simp [radVal, h]⟩
            · exact ⟨false, by simp [radVal, h]⟩
        rw [heq]
        exact ((measurableSet_singleton _).union (measurableSet_singleton _)).preimage
          (measurable_pi_apply k)
      rw [ae_iff]
      change (P.map Xall) {x : ℤ → ℝ | ∃ b : Bool, x k = radVal b}ᶜ = 0
      rw [Measure.map_apply hm_Xall hm_set.compl]
      have hempty : Xall ⁻¹' {x : ℤ → ℝ | ∃ b : Bool, x k = radVal b}ᶜ = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists,
          Set.mem_empty_iff_false, iff_false, not_forall, Classical.not_not]
        exact ⟨ω (Sum.inl k), rfl⟩
      rw [hempty, measure_empty]
    refine lintegral_congr_ae (hae_range.mono fun x ⟨b, hxb⟩ ↦ ?_)
    have hsec : MeasurableSet ((fun r : ℝ ↦ (r, x)) ⁻¹' E) := hE.preimage measurable_prodMk_right
    have hm_mul : Measurable (fun r : ℝ ↦ r * radVal b) := measurable_id.mul measurable_const
    have hpre : ((fun r : ℝ ↦ (r, x)) ⁻¹' (Φ ⁻¹' E)) =
        (fun r : ℝ ↦ r * radVal b) ⁻¹' ((fun r : ℝ ↦ (r, x)) ⁻¹' E) := by
      ext r; simp [Φ, hxb]
    change (fairBoolMeasure.map radVal) ((fun r : ℝ ↦ (r, x)) ⁻¹' (Φ ⁻¹' E)) =
      (fairBoolMeasure.map radVal) ((fun r : ℝ ↦ (r, x)) ⁻¹' E)
    rw [hpre, ← Measure.map_apply hm_mul hsec, map_radVal_mul_radVal b]
  have hmap_εk : ∀ k : ℤ, P.map (ε k) = fairBoolMeasure.map radVal := fun k ↦ by
    rw [show ε k = Prod.fst ∘ (fun ω ↦ (ε k ω, Xall ω)) from rfl,
      ← Measure.map_map measurable_fst ((hm_ε k).prodMk hm_Xall), hmap_pair_εk_Xall k,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hind_εk_Xall : ∀ k : ℤ, IndepFun (ε k) Xall P := fun k ↦ by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hm_ε k).aemeasurable hm_Xall.aemeasurable,
      hmap_pair_εk_Xall k, hmap_εk k]
  have hmap_εall : P.map εall = Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal := by
    let Ψ : ℝ × (ℤ → ℝ) → ℤ → ℝ := fun p k ↦ p.1 * p.2 k
    have hm_Ψ : Measurable Ψ :=
      measurable_pi_iff.mpr fun k ↦ measurable_fst.mul ((measurable_pi_apply k).comp measurable_snd)
    rw [show εall = Ψ ∘ (fun ω ↦ (S ω, Xall ω)) from rfl,
      ← Measure.map_map hm_Ψ (hm_S.prodMk hm_Xall), hmap_prod_SX, hmap_S, hmap_Xall]
    ext E hE
    rw [Measure.map_apply hm_Ψ hE, Measure.prod_apply (hm_Ψ hE)]
    have hscale : ∀ s : ℝ, s = 1 ∨ s = -1 →
        (Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal)
          (Prod.mk s ⁻¹' (Ψ ⁻¹' E)) =
        (Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal) E := by
      rintro s (rfl | rfl)
      · have hpre : Prod.mk (1 : ℝ) ⁻¹' (Ψ ⁻¹' E) = E := by ext x; simp [Ψ]
        rw [hpre]
      · have hm_neg : Measurable (fun (x : ℤ → ℝ) (k : ℤ) ↦ -x k) :=
          measurable_pi_iff.mpr fun k ↦ measurable_neg.comp (measurable_pi_apply k)
        have hpre : Prod.mk (-1 : ℝ) ⁻¹' (Ψ ⁻¹' E) =
            (fun (x : ℤ → ℝ) (k : ℤ) ↦ -x k) ⁻¹' E := by ext x; simp [Ψ]
        rw [hpre, ← Measure.map_apply hm_neg hE,
          Measure.infinitePi_map_pi (μ := fun _ : ℤ ↦ fairBoolMeasure.map radVal)
            (f := fun _ ↦ Neg.neg) fun _ ↦ measurable_neg]
        simp_rw [map_radVal_neg]
    have hae_s : ∀ᵐ s ∂(fairBoolMeasure.map radVal), s = 1 ∨ s = -1 := by
      have hm_set : MeasurableSet ({1, -1} : Set ℝ) :=
        (measurableSet_singleton _).union (measurableSet_singleton _)
      rw [ae_iff]
      change (fairBoolMeasure.map radVal) ({1, -1} : Set ℝ)ᶜ = 0
      rw [Measure.map_apply hm_rad hm_set.compl]
      have hempty : radVal ⁻¹' ({1, -1} : Set ℝ)ᶜ = ∅ := by ext b; cases b <;> simp [radVal]
      rw [hempty, measure_empty]
    calc ∫⁻ s, (Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal)
            (Prod.mk s ⁻¹' (Ψ ⁻¹' E)) ∂(fairBoolMeasure.map radVal)
        = ∫⁻ _s, (Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal) E
            ∂(fairBoolMeasure.map radVal) :=
          lintegral_congr_ae (hae_s.mono fun s hs ↦ hscale s hs)
      _ = (Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure.map radVal) E := by
          rw [lintegral_const, measure_univ, mul_one]
  have hiid_ε : iIndepFun ε P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have hsets_all : MeasurableSet (Set.pi (s : Set ℤ) sets) :=
      MeasurableSet.pi s.countable_toSet fun k hk ↦ hsets k hk
    have hpre : ⋂ k ∈ s, ε k ⁻¹' sets k = εall ⁻¹' Set.pi (s : Set ℤ) sets := by ext ω; simp [εall]
    rw [hpre, ← Measure.map_apply hm_εall hsets_all, hmap_εall,
      Measure.infinitePi_pi (μ := fun _ : ℤ ↦ fairBoolMeasure.map radVal) fun k hk ↦ hsets k hk]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [← hmap_εk k, Measure.map_apply (hm_ε k) (hsets k hk)]
  have hind_Xstar_εstar : IndepFun Xstar εstar P :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ⊕ Fin 3 ↦ fairBoolMeasure)).indepFun
      (by decide : (Sum.inr (1 : Fin 3) : ℤ ⊕ Fin 3) ≠ Sum.inr 2)).comp hm_rad hm_rad
  have hind_Xstar_ε : IndepFun Xstar εall P := by
    let T : Set (ℤ ⊕ Fin 3) := {Sum.inr 0} ∪ Set.range Sum.inl
    have hdisj : Disjoint ({Sum.inr 1} : Set (ℤ ⊕ Fin 3)) T := by
      rw [Set.disjoint_left]; rintro _ rfl (h0 | ⟨k, hk⟩)
      · simp at h0
      · cases hk
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℤ ⊕ Fin 3 ↦ fairBoolMeasure) hdisj).comp
      (hm_rad.comp (measurable_pi_apply ⟨Sum.inr 1, rfl⟩))
      (measurable_pi_iff.mpr fun k ↦
        (hm_rad.comp (measurable_pi_apply ⟨Sum.inr 0, Or.inl rfl⟩)).mul
          (hm_rad.comp (measurable_pi_apply ⟨Sum.inl k, Or.inr ⟨k, rfl⟩⟩)))
  let M : RegressionModel P (H₁ := ℝ) (H₂ := ℝ) :=
    { ρ := 0, X := X, ε := ε, Xstar := Xstar, εstar := εstar
      measurable_ρ := measurable_const, measurable_X := hm_X, measurable_ε := hm_ε
      measurable_Xstar := hm_Xstar, measurable_εstar := hm_εstar
      stationary_X := fun k ↦
        (Measure.identDistrib_eval_infinitePi fairBoolMeasure (Sum.inl k) (Sum.inr 1)).comp hm_rad
      iid_ε := hiid_ε
      identDistrib_ε := fun k ↦
        ⟨(hm_ε k).aemeasurable, hm_εstar.aemeasurable, by rw [hmap_εk k, hmap_εstar]⟩
      indep_Xstar_εstar := hind_Xstar_εstar, indep_Xstar_ε := hind_Xstar_ε }
  have hmean_Xstar : ∫ ω, M.Xstar ω ∂P = 0 := by
    have h1 : ∫ ω, M.Xstar ω ∂P = ∫ x, id x ∂(P.map M.Xstar) :=
      (integral_map hm_Xstar.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, show M.Xstar = Xstar from rfl, hmap_Xstar,
      integral_map hm_rad.aemeasurable aestronglyMeasurable_id]
    exact integral_radVal_fairBoolMeasure
  have hmem_εstar : MemLp M.εstar 4 P :=
    MemLp.of_bound hm_εstar.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simp [M, εstar, Real.norm_eq_abs, abs_radVal])
  let μ_rad : Measure ℝ := fairBoolMeasure.map radVal
  have _ : IsProbabilityMeasure μ_rad :=
    (Measure.isProbabilityMeasure_map_iff hm_rad.aemeasurable).mpr inferInstance
  let fX : (ℕ → ℝ) → ℝ := fun z ↦ z 0
  have hm_fX : Measurable fX := measurable_pi_apply 0
  have hm_app : IsLpMApproximable fX μ_rad 4 := by
    rw [isLpMApproximable_iff]
    have hm_rad_Lp : MemLp radVal 4 fairBoolMeasure :=
      MemLp.of_bound hm_rad.aestronglyMeasurable 1 (ae_of_all _ fun b ↦ by
        rw [Real.norm_eq_abs, abs_radVal])
    have hm_id_μ : MemLp id 4 μ_rad :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm_rad.aemeasurable).mpr hm_rad_Lp
    have hm0 : MemLp (causalFunProcess fX 0) 4 (Measure.infinitePi fun _ : ℤ ↦ μ_rad) := by
      have hm_eval : Measurable (fun z : ℤ → ℝ ↦ z 0) := measurable_pi_apply 0
      rw [show causalFunProcess fX 0 = fun z : ℤ → ℝ ↦ z 0 by
        ext z; simp [causalFunProcess_apply, fX]]
      exact (memLp_map_measure_iff aestronglyMeasurable_id hm_eval.aemeasurable).mp
        (by simpa [Measure.infinitePi_map_eval] using hm_id_μ)
    refine ⟨hm0, ?_⟩
    have hvanish : ∀ m : ℕ, m ≠ 0 →
        eLpNorm (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
          causalFunProcess fX 0 z.1 - coupledApprox fX m 0 z) 4
          ((Measure.infinitePi fun _ : ℤ ↦ μ_rad).prod
            (Measure.infinitePi fun _ : ℤ ↦ μ_rad)) = 0 := fun m hm ↦ by
      have hpos : 0 < m := Nat.pos_of_ne_zero hm
      rw [show (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
            causalFunProcess fX 0 z.1 - coupledApprox fX m 0 z) = 0 by
          ext z; simp [causalFunProcess_apply, coupledApprox_apply, fX, hpos], eLpNorm_zero]
    rw [tsum_eq_single 0 hvanish]
    have h1 := hm0.comp_measurePreserving (μ := (Measure.infinitePi fun _ : ℤ ↦ μ_rad).prod
      (Measure.infinitePi fun _ : ℤ ↦ μ_rad)) MeasureTheory.measurePreserving_fst
    have h2 := hm0.comp_measurePreserving (μ := (Measure.infinitePi fun _ : ℤ ↦ μ_rad).prod
      (Measure.infinitePi fun _ : ℤ ↦ μ_rad)) MeasureTheory.measurePreserving_snd
    rw [show (fun z : (ℤ → ℝ) × (ℤ → ℝ) ↦
          causalFunProcess fX 0 z.1 - coupledApprox fX 0 0 z) =
        causalFunProcess fX 0 ∘ Prod.fst - causalFunProcess fX 0 ∘ Prod.snd by ext z; simp]
    exact (h1.sub h2).eLpNorm_lt_top
  have hmap_X_eq : P.map (fun ω k ↦ M.X k ω) =
      (Measure.infinitePi fun _ : ℤ ↦ μ_rad).map (fun z k ↦ causalFunProcess fX k z) := by
    have hid : (fun (z : ℤ → ℝ) (k : ℤ) ↦ causalFunProcess fX k z) = id := by
      ext z k; simp [causalFunProcess_apply, fX]
    rw [hid, Measure.map_id]; exact hmap_Xall
  refine ⟨Ω, inferInstance, P, inferInstance, M, rfl, hmean_Xstar, hmem_εstar,
    ⟨μ_rad, inferInstance, fX, hm_fX, hm_app, hmap_X_eq⟩, ?_, hind_εk_Xall, ?_⟩
  · intro k
    refine ⟨Integrable.of_bound (hm_ε k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simp only [M, ε, S, X, Real.norm_eq_abs, abs_mul, abs_radVal, mul_one, le_refl]), ?_⟩
    have h1 : ∫ ω, M.ε k ω ∂P = ∫ x, id x ∂(P.map (M.ε k)) :=
      (integral_map (hm_ε k).aemeasurable aestronglyMeasurable_id).symm
    rw [h1, hmap_εk k, integral_map hm_rad.aemeasurable aestronglyMeasurable_id]
    exact integral_radVal_fairBoolMeasure
  · intro m hm_ge
    have herr_eq : ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
        ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖ = 1 := by
      intro n hn ω
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcovX : hatCovX M.X n ω = ContinuousLinearMap.id ℝ ℝ := by
        ext
        rw [hatCovX_apply]
        simp only [ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
          one_mul]
        have hterm : ∀ k : ℕ, M.X (k : ℤ) ω * M.X (k : ℤ) ω = 1 := fun k ↦ by
          simpa [sq] using radVal_sq (ω (Sum.inl (k : ℤ)))
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hn_pos.ne'
      have hcovYX : hatCovYX M.X M.Y n ω = S ω • ContinuousLinearMap.id ℝ ℝ := by
        ext
        rw [hatCovYX_apply]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
          conj_trivial, one_mul, RegressionModel.Y_apply, M, Pi.zero_apply, zero_add, ε]
        have hterm : ∀ k : ℕ, X (k : ℤ) ω * (S ω * X (k : ℤ) ω) = S ω := fun k ↦ by
          have hsq : X (k : ℤ) ω ^ 2 = 1 := radVal_sq _
          calc X (k : ℤ) ω * (S ω * X (k : ℤ) ω) = X (k : ℤ) ω ^ 2 * S ω := by ring
            _ = S ω := by rw [hsq, one_mul]
        simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      let d := hatSpecDecomp M.X n ω
      have heig0_pos : 0 < d.eigval 0 := by
        by_contra hle
        have h0 : d.eigval 0 = 0 := le_antisymm (not_lt.mp hle) (d.eigval_nonneg 0)
        have hall : ∀ k : ℕ, d.eigval k = 0 := fun k ↦
          le_antisymm ((d.antitone_eigval (Nat.zero_le k)).trans_eq h0) (d.eigval_nonneg k)
        have hzero : hatCovX M.X n ω = 0 := by
          rw [hatCovX_eq_sum_rankOne_eigvec]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hall k, zero_smul]
        have := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) (hcovX.symm.trans hzero)
        simp at this
      have hv0_norm : ‖d.eigvec 0‖ = 1 := d.eigvec_norm 0 ((d.eigval_pos_iff 0).mp heig0_pos)
      have hv0_ne : d.eigvec 0 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hv0_norm; exact zero_ne_one hv0_norm
      have heig0_eq : d.eigval 0 = 1 := by
        have h1 := d.apply_eigvec 0
        have hcov_v0 : hatCovX M.X n ω (d.eigvec 0) = d.eigvec 0 :=
          congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T (d.eigvec 0)) hcovX
        rw [hcov_v0, smul_eq_mul] at h1
        exact mul_right_cancel₀ hv0_ne (by linarith)
      have hv_ge_zero : ∀ j : ℕ, 1 ≤ j → d.eigvec j = 0 := fun j hj ↦ by
        have hortho := d.eigvec_ortho (show (0 : ℕ) ≠ j by omega)
        simp only [RCLike.inner_apply, conj_trivial] at hortho
        exact (mul_eq_zero.mp hortho).resolve_right hv0_ne
      have hT_ge : 1 ≤ truncationParam M.X m n ω := by
        refine le_truncationParam_of_le_posEigval M.X m n ω le_rfl
          (lt_of_lt_of_le zero_lt_one (hm_ge n hn)) ?_
        rw [← hatSpecDecomp_eigval_eq_posEigval, Nat.sub_self, heig0_eq]
        exact inv_le_one_of_one_le₀ (hm_ge n hn)
      have hproj : hatProj M.X n (truncationParam M.X m n ω) ω = ContinuousLinearMap.id ℝ ℝ := by
        ext
        rw [hatProj_apply, ContinuousLinearMap.id_apply]
        have hsingle : ∀ j ∈ Finset.range (truncationParam M.X m n ω), j ≠ 0 →
            ⟪d.eigvec j, (1 : ℝ)⟫_ℝ • d.eigvec j = 0 := fun j _ hj ↦ by
          rw [hv_ge_zero j (Nat.one_le_iff_ne_zero.mpr hj), inner_zero_left, zero_smul]
        rw [Finset.sum_eq_single 0 hsingle (fun h0 ↦ absurd (Finset.mem_range.mpr hT_ge) h0)]
        have hv0_sq : d.eigvec 0 ^ 2 = 1 := by
          rw [Real.norm_eq_abs] at hv0_norm; nlinarith [hv0_norm, sq_abs (d.eigvec 0)]
        simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul]
        simpa [sq] using hv0_sq
      have hinv : hatCovXInvTrunc M.X m n ω = ContinuousLinearMap.id ℝ ℝ := by
        calc hatCovXInvTrunc M.X m n ω
            = hatCovX M.X n ω ∘L hatCovXInvTrunc M.X m n ω := by rw [hcovX]; rfl
          _ = hatProj M.X n (truncationParam M.X m n ω) ω :=
              hatCovX_comp_hatCovXInvTrunc M.X m n ω
          _ = ContinuousLinearMap.id ℝ ℝ := hproj
      rw [hatRho_def, hcovYX, hinv, ContinuousLinearMap.comp_id]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, M, Pi.zero_apply,
        sub_zero, Real.norm_eq_abs, abs_mul, S, Xstar, abs_radVal, mul_one]
    refine ⟨herr_eq, fun hcons ↦ ?_⟩
    have ht := ((outOfSampleConsistent_iff P M.ρ
      (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.Xstar).mp hcons) (1 / 2) (by norm_num)
    have hev : ∀ᶠ n in atTop,
        P {ω | (1 / 2 : ℝ) ≤ ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖} = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hset : {ω | (1 / 2 : ℝ) ≤ ‖hatRho M.X M.Y m n ω (M.Xstar ω) - M.ρ (M.Xstar ω)‖} =
          Set.univ := by
        ext ω; simp only [herr_eq n hn ω, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; norm_num
      rw [hset, measure_univ]
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hev.mono fun _ h ↦ h.symm)) ht)

end Erratum5

end

end Papers.arxiv_2105_01412
