module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangang Ma, "Sequential convergence on the
   space of Borel measures", arXiv:2102.05840, https://arxiv.org/abs/2102.05840. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2102_05840.Defs

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague Sequential Convergence on Spaces of Borel Measures

Formalization of Section 3 and Theorem 2.3 (`\label{thm6}`) of Liangang Ma, *Sequential
convergence on the space of Borel measures* (`arXiv:2102.05840`), under standard Lean axioms:
Example 3.1 (`\label{exm1}`), Proposition 3.2 (`\label{pro2}`), Lemmas 3.3, 3.5, and 3.6
(`\label{lem4}`, `\label{lem3}`, `\label{lem5}`), Remark 2.5, and Theorem 2.3 (`\label{thm6}`).
See `Papers/arxiv-2102.05840/README.md` (`## Formalization Notes`) for counterexamples and
sharpened statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal CompactlySupported ZeroAtInfty

namespace Papers.arxiv_2102_05840

private lemma tendsto_integral_of_approx_indicator {X : Type*} [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    {S : Set X} (hSm : MeasurableSet S) {K_S : ℝ} (hKS : ∀ n, (ν n).real S ≤ K_S)
    {f : X → ℝ} (hf : MemBoundedMeasurable f)
    (happrox : ∀ δ > 0, ∃ g : X → ℝ, MemBoundedMeasurable g ∧
      (∀ x, |f x - g x| ≤ δ * S.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      Tendsto (fun n ↦ ∫ x, g x ∂(ν n)) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have herr : ∀ {ρ : Measure X} [IsFiniteMeasure ρ] {g : X → ℝ} (hg : MemBoundedMeasurable g)
      {δ : ℝ}, (∀ x, |f x - g x| ≤ δ * S.indicator (fun _ ↦ (1 : ℝ)) x) →
      |∫ x, f x ∂ρ - ∫ x, g x ∂ρ| ≤ δ * ρ.real S := by
    intro ρ _ g hg δ hfg
    rw [← integral_sub (hf.integrable ρ) (hg.integrable ρ), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono
      ((hf.integrable ρ).sub (hg.integrable ρ)).norm
      (((integrable_const (1 : ℝ)).indicator hSm).const_mul δ) fun x ↦ by
        simpa [Real.norm_eq_abs] using hfg x).trans_eq ?_)
    rw [integral_const_mul, integral_indicator_const 1 hSm, smul_eq_mul, mul_one]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hdenom : 0 < max K_S 0 + μ.real S + 1 :=
    by linarith [le_max_right K_S 0, measureReal_nonneg (μ := μ) (s := S)]
  let δ : ℝ := ε / (2 * (max K_S 0 + μ.real S + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hg, hfg, hgt⟩ := happrox δ hδ
  filter_upwards [(Metric.tendsto_nhds.mp hgt) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := herr (ρ := ν n) hg hfg
  have h2 := herr (ρ := μ) hg hfg
  have hδ_sum : δ * (ν n).real S + δ * μ.real S < ε / 2 := by
    calc δ * (ν n).real S + δ * μ.real S = δ * ((ν n).real S + μ.real S) := by ring
      _ < δ * (max K_S 0 + μ.real S + 1) :=
          mul_lt_mul_of_pos_left (by linarith [hKS n, le_max_left K_S 0]) hδ
      _ = ε / 2 := by dsimp [δ]; field_simp [hdenom.ne']
  have htri : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| ≤
      |∫ x, f x ∂(ν n) - ∫ x, g x ∂(ν n)| + |∫ x, g x ∂(ν n) - ∫ x, g x ∂μ| +
        |∫ x, f x ∂μ - ∫ x, g x ∂μ| :=
    (by ring_nf : |∫ x, f x ∂(ν n) - ∫ x, f x ∂μ| =
      |(∫ x, f x ∂(ν n) - ∫ x, g x ∂(ν n)) + (∫ x, g x ∂(ν n) - ∫ x, g x ∂μ) -
        (∫ x, f x ∂μ - ∫ x, g x ∂μ)|).trans_le
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
  linarith

private lemma countable_level_set_meas_ne_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {φ : X → ℝ} (hφ : Measurable φ) :
    Set.Countable {t : ℝ | μ {x : X | φ x = t} ≠ 0} := by
  change Set.Countable {t : ℝ | μ (φ ⁻¹' {t}) ≠ 0}
  simpa only [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion
    (fun t ↦ hφ (measurableSet_singleton t))
    (fun s t hst ↦ Set.disjoint_left.mpr fun x hxs hxt ↦ hst (hxs.symm.trans hxt))

private lemma exists_null_level_of_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {φ : X → ℝ} (hφ : Measurable φ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, μ {x : X | φ x = r} = 0 := by
  have hvol : 0 < volume (Set.Ioo a b \ {t : ℝ | μ {x : X | φ x = t} ≠ 0}) := by
    rw [measure_sdiff_null ((countable_level_set_meas_ne_zero μ hφ).measure_zero volume),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  obtain ⟨r, hr⟩ := nonempty_of_measure_ne_zero hvol.ne'
  exact ⟨r, hr.1, Classical.not_not.mp hr.2⟩

/-! ### 1. Example 3.1: Vague convergence vs. `C₀(X)` convergence -/
section Example31

/-- Counting measure restricted to `{n, n + 1, ...}` on `ℕ`. -/
def tailCountMeasure (n : ℕ) : Measure ℕ :=
  Measure.count.restrict (Set.Ici n)
theorem tailCountMeasure_def (n : ℕ) :
    tailCountMeasure n = Measure.count.restrict (Set.Ici n) := rfl

/-- On discrete `ℕ`, `tailCountMeasure n` converges vaguely to `0`. -/
theorem tendstoVague_tailCountMeasure : TendstoVague tailCountMeasure 0 := by
  rw [tendstoVague_def, tendstoFuncFamily_def]
  intro f hf
  change MemCompactSupportCont f at hf
  rw [memCompactSupportCont_def] at hf
  have hfin : (tsupport f).Finite := hf.2.finite_of_discrete
  let N : ℕ := hfin.toFinset.sup id + 1
  have hzero : ∀ n ≥ N, ∀ m ∈ Set.Ici n, f m = 0 := fun n hn m hm ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hle : m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
      have hge : N ≤ m := hn.trans hm
      dsimp [N] at hge; omega
  have hp_zero : ∀ g : ℕ → ℝ, (∀ n ≥ N, ∀ m ∈ Set.Ici n, g m = 0) →
      ∀ n ≥ N, ∫⁻ m, ENNReal.ofReal (g m) ∂(Measure.count.restrict (Set.Ici n)) = 0 := by
    intro g hg n hn
    rw [lintegral_eq_zero_iff' Measurable.of_discrete.aemeasurable]
    exact ae_restrict_of_forall_mem measurableSet_Ici fun m hm ↦ by simp [hg n hn m hm]
  have hp1 := hp_zero f hzero
  have hp2 := hp_zero (-f) fun n hn m hm ↦ by simp [hzero n hn m hm]
  rw [tendstoExtendedIntegral_def, extendedIntegral_zero_measure]
  refine ⟨eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩, Or.inl (by simp),
    tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  · rw [hasExtendedIntegral_def, tailCountMeasure_def]; exact Or.inl (by simp [hp1 n hn])
  · rw [extendedIntegral_def, tailCountMeasure_def, hp1 n hn]
    simpa [Pi.neg_apply] using hp2 n hn

private def invSuccFun (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) + 1)

private lemma vanishesAtInfty_invSuccFun : VanishesAtInfty invSuccFun := by
  rw [vanishesAtInfty_iff_tendsto_cocompact]
  refine ⟨continuous_of_discreteTopology, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards
    [(Finset.finite_toSet (Finset.range (Nat.ceil (1 / ε) + 1))).isCompact.compl_mem_cocompact]
    with m hm
  simp only [Finset.coe_range, mem_compl_iff, mem_Iio, not_lt] at hm
  rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp [invSuccFun]; positivity)]
  have h1 : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_add_le_left hm)
  dsimp [invSuccFun]; rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt h1 (lt_add_one (m : ℝ))); linarith

private lemma lintegral_tailCountMeasure_invSuccFun (n : ℕ) :
    ∫⁻ m, ENNReal.ofReal (invSuccFun m) ∂(tailCountMeasure n) = ⊤ := by
  refine eq_top_iff.mpr (le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat n)).atTop_add
      (tendsto_const_nhds (x := -(∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)))))) fun K ↦ ?_)
  have hsum : (∑ i ∈ Finset.range (K + n), (1 : ℝ) / ((i : ℝ) + 1)) +
      -(∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) =
      ∑ i ∈ Finset.Ico n (K + n), invSuccFun i := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left n K)]; dsimp [invSuccFun]; ring
  dsimp only [Function.comp_def]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by dsimp [invSuccFun]; positivity]
  calc ∑ i ∈ Finset.Ico n (K + n), ENNReal.ofReal (invSuccFun i)
      = ∫⁻ m in (Finset.Ico n (K + n) : Set ℕ), ENNReal.ofReal (invSuccFun m) ∂Measure.count := by
        rw [lintegral_finset]; simp
    _ ≤ ∫⁻ m, ENNReal.ofReal (invSuccFun m) ∂(tailCountMeasure n) :=
        lintegral_mono_set fun i hi ↦ (Finset.mem_Ico.mp (Finset.mem_coe.mp hi)).1

/-- On discrete `ℕ`, `tailCountMeasure n` does not converge to `0` against `C₀(ℕ)`. -/
theorem not_tendstoVagueZeroAtInfty_tailCountMeasure :
    ¬ TendstoVagueZeroAtInfty tailCountMeasure 0 := by
  intro h; rw [tendstoVagueZeroAtInfty_def, tendstoFuncFamily_def] at h
  have hg := h invSuccFun vanishesAtInfty_invSuccFun
  rw [tendstoExtendedIntegral_def, extendedIntegral_zero_measure, show (fun n ↦
    extendedIntegral (tailCountMeasure n) invSuccFun) = fun _ ↦ (⊤ : EReal) from funext fun n ↦ by
      rw [extendedIntegral_of_nonneg _ (fun m ↦ by dsimp [invSuccFun]; positivity),
        lintegral_tailCountMeasure_invSuccFun]; rfl] at hg
  exact absurd (tendsto_nhds_unique hg.2.2 tendsto_const_nhds) (by simp)

end Example31
/-! ### 2. Proposition 3.2: Equivalence of vague modes on LCH spaces -/
section Proposition32

/-- Uniform approximation of `VanishesAtInfty` functions by compactly supported continuous
functions on locally compact Hausdorff spaces. -/
theorem exists_memCompactSupportCont_dist_le {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {f : X → ℝ} (hf : VanishesAtInfty f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ fc : X → ℝ, MemCompactSupportCont fc ∧ ∀ x, |f x - fc x| ≤ ε := by
  rw [vanishesAtInfty_def] at hf
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between (hf.2 ε hε) isOpen_univ
    (subset_univ (f ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε)))
  obtain ⟨χ, hχ0, hχ1, hχ01⟩ := exists_continuous_zero_one_of_isCompact' (hf.2 ε hε)
    isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKL)
  refine ⟨fun x ↦ χ x * f x, ⟨χ.continuous.mul hf.1,
    hL.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ by_contra fun hxL ↦ by
      simp [Function.mem_support,
        hχ0 (show x ∈ (interior L)ᶜ from fun hxi ↦ hxL (interior_subset hxi))] at hx) hL.isClosed)⟩,
    fun x ↦ ?_⟩
  by_cases hxK : x ∈ f ⁻¹' (Set.Iic (-ε) ∪ Set.Ici ε)
  · simp [hχ1 hxK, hε.le]
  · simp only [mem_preimage, mem_union, mem_Iic, mem_Ici, not_or, not_le] at hxK
    obtain ⟨h0, h1⟩ := hχ01 x
    rw [show f x - χ x * f x = (1 - χ x) * f x by ring, abs_mul]
    exact (mul_le_mul (_root_.abs_le.mpr ⟨by linarith, by linarith⟩)
      (_root_.abs_le.mpr ⟨hxK.1.le, hxK.2.le⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul ε)

/-- On a locally compact Hausdorff space, vague convergence
against `C_c(X)` and against `C₀(X)` coincide for sequences of finite Borel measures with uniformly
bounded total mass. -/
theorem tendstoVague_iff_tendstoVagueZeroAtInfty {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hbound : ∃ C : ℝ≥0, ∀ n, ν n Set.univ ≤ C) :
    TendstoVague ν μ ↔ TendstoVagueZeroAtInfty ν μ := by
  refine ⟨fun hv ↦ ?_, TendstoVagueZeroAtInfty.tendstoVague⟩
  rw [tendstoVagueZeroAtInfty_iff_tendsto_integral]; rw [tendstoVague_iff_tendsto_integral] at hv
  obtain ⟨C, hC⟩ := hbound; intro f hf
  refine tendsto_integral_of_approx_indicator MeasurableSet.univ (K_S := (C : ℝ)) (fun n ↦ ?_)
    hf.memBoundedCont.memBoundedMeasurable fun δ hδ ↦ ?_
  · rw [Measure.real, ← ENNReal.coe_toReal]; exact ENNReal.toReal_mono ENNReal.coe_ne_top (hC n)
  · obtain ⟨fc, hfc_cs, hffc⟩ := exists_memCompactSupportCont_dist_le hf hδ
    exact ⟨fc, hfc_cs.vanishesAtInfty.memBoundedCont.memBoundedMeasurable,
      fun x ↦ by simpa using hffc x, hv fc hfc_cs⟩
end Proposition32
/-! ### 3. Lemmas 3.3 and 3.6: Portmanteau bounds from Lipschitz/Hölder cutoff functions -/
section CutoffBounds

/-- Continuous Lipschitz cutoff `max 0 (1 - (k + 1) * dist(x, A))`. -/
def closedApproxFun {X : Type*} [PseudoMetricSpace X] (A : Set X) (k : ℕ) (x : X) : ℝ :=
  max 0 (1 - ((k : ℝ) + 1) * Metric.infDist x A)

/-- Continuous Lipschitz cutoff `min 1 ((k + 1) * dist(x, Bᶜ))`. -/
def openApproxFun {X : Type*} [PseudoMetricSpace X] (B : Set X) (k : ℕ) (x : X) : ℝ :=
  min 1 (((k : ℝ) + 1) * Metric.infDist x Bᶜ)

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  simpa only [max_comm] using abs_max_sub_max_le_abs a b 0

private lemma abs_min_one_sub_min_one_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg, le_rfl]
  · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    exact (by linarith : 1 - b ≤ a - b).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    exact (by linarith : -(a - 1) ≤ -(a - b)).trans (neg_le_abs _)

private lemma abs_infDist_sub_infDist_le {X : Type*} [PseudoMetricSpace X] (s : Set X) (x y : X) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y :=
  _root_.abs_le.mpr
    ⟨(by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s), dist_comm y x]),
     (by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)])⟩

private lemma lipschitzWith_closedApproxFun {X : Type*} [PseudoMetricSpace X] (A : Set X) (k : ℕ) :
    LipschitzWith ⟨(k : ℝ) + 1, by positivity⟩ (closedApproxFun A k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, closedApproxFun, closedApproxFun]
  refine (abs_max_zero_sub_max_zero_le _ _).trans ((by
    rw [show (1 - ((k : ℝ) + 1) * Metric.infDist x A) - (1 - ((k : ℝ) + 1) * Metric.infDist y A) =
      -((k : ℝ) + 1) * (Metric.infDist x A - Metric.infDist y A) by ring,
      abs_mul, abs_neg, abs_of_pos (by positivity)] :
      |(1 - ((k : ℝ) + 1) * Metric.infDist x A) - (1 - ((k : ℝ) + 1) * Metric.infDist y A)| =
        ((k : ℝ) + 1) * |Metric.infDist x A - Metric.infDist y A|).trans_le ?_)
  exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le A x y) (by positivity)

private lemma lipschitzWith_openApproxFun {X : Type*} [PseudoMetricSpace X] (B : Set X) (k : ℕ) :
    LipschitzWith ⟨(k : ℝ) + 1, by positivity⟩ (openApproxFun B k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, openApproxFun, openApproxFun]
  refine (abs_min_one_sub_min_one_le _ _).trans ((by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] :
      |((k : ℝ) + 1) * Metric.infDist x Bᶜ - ((k : ℝ) + 1) * Metric.infDist y Bᶜ| =
        ((k : ℝ) + 1) * |Metric.infDist x Bᶜ - Metric.infDist y Bᶜ|).trans_le ?_)
  exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le Bᶜ x y) (by positivity)

private lemma isBounded_tsupport_closedApproxFun {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hAne : A.Nonempty) (hAb : Bornology.IsBounded A) (k : ℕ) :
    Bornology.IsBounded (tsupport (closedApproxFun A k)) := by
  refine (hAb.cthickening (δ := 1)).subset
    (closure_minimal (fun x hx ↦ Metric.thickening_subset_cthickening 1 A ?_)
      (Metric.isClosed_cthickening (δ := 1) (E := A)))
  simp only [Function.mem_support, closedApproxFun, ne_eq, max_eq_left_iff, not_le] at hx
  have hd : Metric.infDist x A < 1 := by
    have : ((k : ℝ) + 1) * Metric.infDist x A < 1 := by linarith
    nlinarith [Metric.infDist_nonneg (x := x) (s := A), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨y, hyA, hyd⟩ := (Metric.infDist_lt_iff hAne).mp hd
  rw [Metric.mem_thickening_iff_exists_edist_lt]
  exact ⟨y, hyA, by rw [edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hyd⟩

private lemma isBounded_tsupport_openApproxFun {X : Type*} [PseudoMetricSpace X] {B : Set X}
    (hBb : Bornology.IsBounded B) (k : ℕ) :
    Bornology.IsBounded (tsupport (openApproxFun B k)) :=
  hBb.closure.subset (closure_mono fun x hx ↦ by_contra fun hxB ↦ by
    simp [Function.mem_support, openApproxFun,
      Metric.infDist_zero_of_mem (show x ∈ Bᶜ from hxB)] at hx)

private lemma limsup_le_of_tendsto_real {X : Type*} [MeasurableSpace X] {ν : ℕ → Measure X}
    {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] {A : Set X}
    (hb : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real A))
    (h : Filter.limsup (fun n ↦ (ν n).real A) atTop ≤ μ.real A) :
    Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hev : ∀ᶠ n in atTop, (ν n).real A < μ.real A + (ε : ℝ) :=
    Filter.eventually_lt_of_limsup_lt
      (h.trans_lt (lt_add_of_pos_right _ (NNReal.coe_pos.mpr hε))) hb
  refine Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦ (zero_le : (0 : ℝ≥0∞) ≤ ν n A))
    (hev.mono fun n hn ↦ ?_)
  rw [← ofReal_measureReal (measure_ne_top (ν n) A), ← ofReal_measureReal (measure_ne_top μ A),
    ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal hn.le).trans ENNReal.ofReal_add_le

private lemma le_liminf_of_tendsto_real {X : Type*} [MeasurableSpace X] {ν : ℕ → Measure X}
    {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] {B : Set X}
    (h : μ.real B ≤ Filter.liminf (fun n ↦ (ν n).real B) atTop) :
    μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases hμB : μ B ≤ (ε : ℝ≥0∞)
  · exact hμB.trans (le_add_left le_rfl)
  push Not at hμB
  have hev : ∀ᶠ n in atTop, μ.real B - (ε : ℝ) < (ν n).real B :=
    Filter.eventually_lt_of_lt_liminf (sub_lt_self _ (NNReal.coe_pos.mpr hε) |>.trans_le h)
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
  calc μ B = ENNReal.ofReal (μ.real B - (ε : ℝ)) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sub _ (NNReal.coe_nonneg ε), ofReal_measureReal (measure_ne_top μ B),
          ENNReal.ofReal_coe_nnreal, tsub_add_cancel_of_le hμB.le]
    _ ≤ Filter.liminf (fun n ↦ ν n B) atTop + (ε : ℝ≥0∞) :=
        add_le_add (Filter.le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn ↦
          (ENNReal.ofReal_le_ofReal hn.le).trans_eq (ofReal_measureReal (measure_ne_top (ν n) B))))
          le_rfl

private lemma limsup_le_of_tendsto_integral_ge {X : Type*} [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)]
    {A : Set X} (hAm : MeasurableSet A) {f : X → ℝ} (hf_int : ∀ n, Integrable f (ν n))
    (hAf : ∀ x, A.indicator (fun _ ↦ (1 : ℝ)) x ≤ f x)
    (htend : Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real A) ∧
      Filter.limsup (fun n ↦ (ν n).real A) atTop ≤ ∫ x, f x ∂μ := by
  have hev_of : ∀ {c : ℝ}, ∫ x, f x ∂μ < c → ∀ᶠ n in atTop, (ν n).real A ≤ c := fun hc ↦
    (htend.eventually_lt_const hc).mono fun n hn ↦ by
      rw [← integral_indicator_one hAm]
      exact (integral_mono ((integrable_const (1 : ℝ)).indicator hAm) (hf_int n) hAf).trans hn.le
  exact ⟨⟨∫ x, f x ∂μ + 1, eventually_map.mpr (hev_of (lt_add_of_pos_right _ zero_lt_one))⟩,
    le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg)
      (hev_of (lt_add_of_pos_right _ hε))⟩

private lemma le_liminf_of_tendsto_integral_le {X : Type*} [MeasurableSpace X]
    {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)]
    {B : Set X} (hBm : MeasurableSet B)
    (hB_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real B))
    {f : X → ℝ} (hf_int : ∀ n, Integrable f (ν n))
    (hfB : ∀ x, f x ≤ B.indicator (fun _ ↦ (1 : ℝ)) x)
    (htend : Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∫ x, f x ∂μ ≤ Filter.liminf (fun n ↦ (ν n).real B) atTop := by
  obtain ⟨K_B, hKB⟩ := hB_bdd
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, ∫ x, f x ∂μ - ε ≤ (ν n).real B :=
    (htend.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).mono fun n hn ↦ by
      rw [← integral_indicator_one hBm]
      exact hn.le.trans (integral_mono (hf_int n) ((integrable_const (1 : ℝ)).indicator hBm) hfB)
  have hsub : ∫ x, f x ∂μ - ε ≤ Filter.liminf (fun n ↦ (ν n).real B) atTop :=
    Filter.le_liminf_of_le ⟨K_B, fun a ha ↦ by
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (eventually_map.mp ha)
      obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp (eventually_map.mp hKB)
      exact (show a ≤ (ν (max n₁ n₂)).real B from hn₁ _ (le_max_left _ _)).trans
        (hn₂ _ (le_max_right _ _))⟩ hev
  linarith

/-- Convergence of integrals against bounded-support Hölder
continuous functions implies `limsup ν_n(A) ≤ μ(A)` on closed bounded sets and
`μ(B) ≤ liminf ν_n(B)` on open bounded sets. -/
theorem holder_integral_tendsto_imp_measure_bounds {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (ν n)]
    [IsFiniteMeasure μ]
    (hh : ∀ f : X → ℝ, Continuous f → (∃ C r : ℝ≥0, 0 < r ∧ HolderWith C r f) →
      Bornology.IsBounded (tsupport f) →
      Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    (∀ A : Set X, IsClosed A → Bornology.IsBounded A →
      Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
    (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
      μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) := by
  have hcf_le1 : ∀ (A : Set X) (k : ℕ) (x : X), |closedApproxFun A k x| ≤ 1 := fun A k x ↦ by
    rw [abs_of_nonneg (le_max_left _ _), closedApproxFun, max_le_iff]
    exact ⟨zero_le_one, sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)⟩
  have hk_step : ∀ (A : Set X), IsClosed A → A.Nonempty → Bornology.IsBounded A → ∀ k : ℕ,
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real A) ∧
        Filter.limsup (fun n ↦ (ν n).real A) atTop ≤ ∫ x, closedApproxFun A k x ∂μ :=
    fun A hA hAne hAb k ↦ limsup_le_of_tendsto_integral_ge hA.measurableSet (fun n ↦
      (memBoundedMeasurable_iff_exists_abs_le.mpr
        ⟨(lipschitzWith_closedApproxFun A k).continuous.measurable, 1, hcf_le1 A k⟩).integrable
          (ν n))
      (fun x ↦ by by_cases hx : x ∈ A <;> simp [closedApproxFun, hx, Metric.infDist_zero_of_mem])
      (hh (closedApproxFun A k) (lipschitzWith_closedApproxFun A k).continuous
        ⟨_, 1, zero_lt_one, holderWith_one.mpr (lipschitzWith_closedApproxFun A k)⟩
        (isBounded_tsupport_closedApproxFun hAne hAb k))
  refine ⟨fun A hA hAb ↦ ?_, fun B hB hBb ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp
    have hdom : Tendsto (fun k ↦ ∫ x, closedApproxFun A k x ∂μ) atTop (𝓝 (μ.real A)) := by
      rw [← integral_indicator_one hA.measurableSet]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (lipschitzWith_closedApproxFun A k).continuous.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun x ↦ hcf_le1 A k x)
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hxA : x ∈ A
      · simp [closedApproxFun, Metric.infDist_zero_of_mem hxA, hxA]
      · obtain ⟨K, hK⟩ := eventually_atTop.mp ((Tendsto.atTop_mul_const
          ((hA.notMem_iff_infDist_pos hAne).mp hxA) (tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))).eventually_ge_atTop 1)
        exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
          simp [closedApproxFun, hxA, max_eq_left (sub_nonpos.mpr (hK k hk))]
    exact limsup_le_of_tendsto_real (hk_step A hA hAne hAb 0).1
      (ge_of_tendsto' hdom fun k ↦ (hk_step A hA hAne hAb k).2)
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    apply le_liminf_of_tendsto_real
    rcases Bᶜ.eq_empty_or_nonempty with hBc_empty | hBc
    · obtain rfl : B = Set.univ := compl_empty_iff.mp hBc_empty
      have ht := hh (fun _ : X ↦ (1 : ℝ)) continuous_const
        ⟨0, 1, zero_lt_one, holderWith_one.mpr (LipschitzWith.const 1)⟩
        (hBb.subset (subset_univ _))
      have h1_int : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
          ∫ _ : X, (1 : ℝ) ∂ρ = ρ.real Set.univ :=
        fun ρ _ ↦ by rw [integral_const, smul_eq_mul, mul_one, Measure.real]
      simp_rw [h1_int] at ht
      exact ht.liminf_eq.ge
    · obtain ⟨K_cl, hK_cl⟩ := (hk_step (closure B) isClosed_closure hBne.closure hBb.closure 0).1
      have hB_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real B) :=
        ⟨K_cl, eventually_map.mpr ((eventually_map.mp hK_cl).mono fun n hn ↦
          (measureReal_mono subset_closure (measure_ne_top (ν n) (closure B))).trans hn)⟩
      have hof_le1 : ∀ k x, |openApproxFun B k x| ≤ 1 := fun k x ↦ by
        rw [openApproxFun,
          abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
        exact min_le_left _ _
      have hdom : Tendsto (fun k ↦ ∫ x, openApproxFun B k x ∂μ) atTop (𝓝 (μ.real B)) := by
        rw [← integral_indicator_one hB.measurableSet]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (lipschitzWith_openApproxFun B k).continuous.aestronglyMeasurable)
          (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun x ↦ hof_le1 k x)
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hxB : x ∈ B
        · obtain ⟨K, hK⟩ := eventually_atTop.mp ((Tendsto.atTop_mul_const
            ((hB.isClosed_compl.notMem_iff_infDist_pos hBc).mp (not_not.mpr hxB))
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).eventually_ge_atTop 1)
          exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
            simp [openApproxFun, hxB, min_eq_left (hK k hk)]
        · simp [openApproxFun, hxB, Metric.infDist_zero_of_mem (show x ∈ Bᶜ from hxB)]
      refine le_of_tendsto' hdom fun k ↦
        le_liminf_of_tendsto_integral_le hB.measurableSet hB_bdd (fun n ↦
          (memBoundedMeasurable_iff_exists_abs_le.mpr
            ⟨(lipschitzWith_openApproxFun B k).continuous.measurable, 1, hof_le1 k⟩).integrable
              (ν n))
          (fun x ↦ by
            by_cases hxB : x ∈ B
            · simp [openApproxFun, hxB]
            · simp [openApproxFun, hxB, Metric.infDist_zero_of_mem (show x ∈ Bᶜ from hxB)])
          (hh (openApproxFun B k) (lipschitzWith_openApproxFun B k).continuous
            ⟨_, 1, zero_lt_one, holderWith_one.mpr (lipschitzWith_openApproxFun B k)⟩
            (isBounded_tsupport_openApproxFun hBb k))

/-- On a Heine-Borel metric space, vague convergence implies
`limsup ν_n(A) ≤ μ(A)` on closed bounded sets and `μ(B) ≤ liminf ν_n(B)` on open bounded sets. -/
theorem tendstoVague_imp_measure_bounds {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] (hv : TendstoVague ν μ) :
    (∀ A : Set X, IsClosed A → Bornology.IsBounded A → Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
    (∀ B : Set X, IsOpen B → Bornology.IsBounded B → μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) :=
  holder_integral_tendsto_imp_measure_bounds fun f hcont _ hsupp ↦
    (tendstoVague_iff_tendsto_integral.mp hv) f
      ⟨hcont, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) hsupp⟩

end CutoffBounds

/-! ### 4. Lemma 3.5 (Kallenberg): Bounded continuity sets vs. interior/closure bounds -/

section Lemma35

private lemma exists_null_infDist_level {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] (F : Set X) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, μ {x : X | Metric.infDist x F = r} = 0 :=
  exists_null_level_of_measurable μ (Metric.continuous_infDist_pt F).measurable hab

/-- On a metric space, the interior/closure `liminf`/
`limsup` inequalities on bounded Borel sets are equivalent to convergence `ν_n(A) → μ(A)` on
every bounded `μ`-continuity Borel set. -/
theorem tendsto_of_null_frontier_iff_liminf_interior_le_limsup_closure {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [IsFiniteMeasure μ] :
    (∀ A : Set X, MeasurableSet A → Bornology.IsBounded A →
      μ (interior A) ≤ Filter.liminf (fun n ↦ ν n A) atTop ∧
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ (closure A)) ↔
    (∀ A : Set X, MeasurableSet A → Bornology.IsBounded A → μ (frontier A) = 0 →
      Filter.Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A))) := by
  refine ⟨fun h A hAm hAb hAf ↦ tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
      interior_subset subset_closure (by rwa [frontier] at hAf)
      (by simpa only [interior_interior] using
        (h (interior A) isOpen_interior.measurableSet (hAb.subset interior_subset)).1)
      (by simpa only [closure_closure] using
        (h (closure A) isClosed_closure.measurableSet hAb.closure).2),
    fun h A hAm hAb ↦ ⟨?_, ?_⟩⟩
  · rcases (interior A)ᶜ.eq_empty_or_nonempty with hIc_empty | hIc
    · have hIuniv : interior A = Set.univ := compl_empty_iff.mp hIc_empty
      have hAuniv : A = Set.univ := eq_univ_of_forall fun _ ↦ interior_subset (by simp [hIuniv])
      rw [hIuniv, ← hAuniv]; exact (h A hAm hAb (by simp [frontier, hAuniv])).liminf_eq.ge
    · let F : Set X := (interior A)ᶜ
      rcases exists_seq_strictAnti_tendsto (0 : ℝ) with ⟨R, hR_anti, hR_pos, hR_lim⟩
      have hpick : ∀ k : ℕ, ∃ r ∈ Set.Ioo (R (k + 1)) (R k),
          μ {x : X | Metric.infDist x F = r} = 0 :=
        fun k ↦ exists_null_infDist_level μ F (hR_anti (Nat.lt_succ_self k))
      let r : ℕ → ℝ := fun k ↦ (hpick k).choose
      have hr_mem : ∀ k, r k ∈ Set.Ioo (R (k + 1)) (R k) := fun k ↦ (hpick k).choose_spec.1
      have hr_pos : ∀ k, 0 < r k := fun k ↦ (hR_pos (k + 1)).trans (hr_mem k).1
      have hr_anti : StrictAnti r :=
        strictAnti_nat_of_succ_lt fun k ↦ (hr_mem (k + 1)).2.trans (hr_mem k).1
      have hr_lim : Tendsto r atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le (hR_lim.comp (tendsto_add_atTop_nat 1)) hR_lim
          (fun k ↦ (hr_mem k).1.le) (fun k ↦ (hr_mem k).2.le)
      let I : ℕ → Set X := fun k ↦ {x : X | r k < Metric.infDist x F}
      have hI_open : ∀ k, IsOpen (I k) :=
        fun k ↦ (Metric.continuous_infDist_pt F).isOpen_preimage _ isOpen_Ioi
      have hI_sub_int : ∀ k, I k ⊆ interior A := fun k x hx ↦ by_contra fun hxint ↦ by
        have := Metric.infDist_zero_of_mem (show x ∈ F from hxint)
        linarith [hr_pos k, show r k < Metric.infDist x F from hx]
      have hI_front : ∀ k, μ (frontier (I k)) = 0 := fun k ↦
        measure_mono_null (fun x hx ↦ by
          rw [(hI_open k).frontier_eq] at hx
          refine le_antisymm (not_lt.mp hx.2) (closure_minimal
            (fun y hy ↦ show r k ≤ Metric.infDist y F from le_of_lt hy)
            (isClosed_Ici.preimage (Metric.continuous_infDist_pt F)) hx.1)) (hpick k).choose_spec.2
      have hI_lim : ∀ k, μ (I k) ≤ Filter.liminf (fun n ↦ ν n A) atTop := fun k ↦ by
        rw [← (h (I k) (hI_open k).measurableSet
          (hAb.subset ((hI_sub_int k).trans interior_subset)) (hI_front k)).liminf_eq]
        exact Filter.liminf_le_liminf
          (Eventually.of_forall fun n ↦ measure_mono ((hI_sub_int k).trans interior_subset))
      have hI_union : (⋃ k, I k) = interior A := by
        ext x; simp only [mem_iUnion, I, mem_ofPred_eq]
        refine ⟨fun ⟨k, hk⟩ ↦ hI_sub_int k hk, fun hx ↦ ?_⟩
        obtain ⟨k, hk⟩ := eventually_atTop.mp (hr_lim.eventually_lt_const
          ((isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hIc).mp fun hxf ↦ hxf hx))
        exact ⟨k, hk k le_rfl⟩
      exact le_of_tendsto' (hI_union ▸ tendsto_measure_iUnion_atTop
        fun j k hjk x hx ↦ (hr_anti.antitone hjk).trans_lt hx) hI_lim
  · obtain ⟨rs, hrs_lim, hrs_prop⟩ := exists_null_frontiers_thickening μ (closure A)
    have hU_lim : ∀ k, Filter.limsup (fun n ↦ ν n A) atTop ≤
        μ (Metric.thickening (rs k) (closure A)) := fun k ↦ by
      have ht := h _ Metric.isOpen_thickening.measurableSet hAb.closure.thickening (hrs_prop k).2
      have hsub : A ⊆ Metric.thickening (rs k) (closure A) :=
        subset_closure.trans (Metric.self_subset_thickening (hrs_prop k).1 (closure A))
      exact (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ measure_mono hsub)).trans_eq
        ht.limsup_eq
    exact ge_of_tendsto' ((tendsto_measure_cthickening_of_isClosed (μ := μ) (s := closure A)
      ⟨1, zero_lt_one, measure_ne_top μ _⟩ isClosed_closure).comp hrs_lim) fun k ↦
      (hU_lim k).trans (measure_mono (Metric.thickening_subset_cthickening (rs k) (closure A)))

end Lemma35
/-! ### 5. Theorem 2.3: Ten equivalent characterizations of vague convergence -/
section Theorem23

private lemma memCompactSupportCont_uniformContinuous {X : Type*} [MetricSpace X]
    [ProperSpace X] {f : X → ℝ} (hf : MemCompactSupportCont f) : UniformContinuous f := by
  rw [memCompactSupportCont_def] at hf
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hf.2 isOpen_univ (subset_univ _)
  have hL_uc := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hf.1.continuousOn)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hf.2.exists_thickening_subset_open isOpen_interior hKL
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hL_uc ε hε
  refine ⟨min δ₀ δ₂, lt_min hδ₀_pos hδ₂_pos, fun x y hxy ↦ ?_⟩
  have hmemL : ∀ a b : X, a ∈ tsupport f → dist a b < δ₀ → b ∈ L := fun a b ha hab ↦
    interior_subset (hδ₀_sub (Metric.mem_thickening_iff.mpr ⟨a, ha, by rwa [dist_comm]⟩))
  by_cases hx : x ∈ tsupport f
  · exact hδ₂ x (interior_subset (hKL hx)) y (hmemL x y hx (lt_of_lt_of_le hxy (min_le_left _ _)))
      (lt_of_lt_of_le hxy (min_le_right _ _))
  · by_cases hy : y ∈ tsupport f
    · rw [dist_comm]
      exact hδ₂ y (interior_subset (hKL hy)) x
        (hmemL y x hy (dist_comm x y ▸ lt_of_lt_of_le hxy (min_le_left _ _)))
        (dist_comm x y ▸ lt_of_lt_of_le hxy (min_le_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
      exact hε

private lemma tendsto_integral_of_null_frontier_condition {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hV : ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A → μ (frontier A) = 0 →
      Filter.Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)))
    {f : X → ℝ} (hf_mb : MemBoundedMeasurable f) (hf_supp : Bornology.IsBounded (tsupport f))
    (hf_ae : μ {x | ¬ ContinuousAt f x} = 0) :
    Tendsto (fun n ↦ ∫ x, f x ∂(ν n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rcases isEmpty_or_nonempty X with _ | hXne
  · simp [integral_of_isEmpty]
  let x₀ : X := hXne.some
  obtain ⟨R₀, _, hsupp_sub⟩ := hf_supp.subset_ball_lt 0 x₀
  obtain ⟨R, hR_mem, hR_null⟩ := exists_null_infDist_level μ {x₀} (show R₀ < R₀ + 1 by linarith)
  let B : Set X := Metric.ball x₀ R
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_front : μ (frontier B) = 0 := measure_mono_null (fun x hx ↦ by
    rw [frontier, Metric.isOpen_ball.interior_eq] at hx
    simp only [mem_ofPred_eq, Metric.infDist_singleton]
    exact le_antisymm (Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx.1))
      (not_lt.mp (by simpa [B, Metric.mem_ball] using hx.2))) hR_null
  have hB_tendsto : Tendsto (fun n ↦ (ν n).real B) atTop (𝓝 (μ.real B)) :=
    (tendsto_measure_iff_tendsto_measureReal B).mp (hV B hBm Metric.isBounded_ball hB_front)
  have hf_zero_out : ∀ x ∉ B, f x = 0 := fun x hxB ↦ image_eq_zero_of_notMem_tsupport fun hxs ↦
    hxB (Metric.ball_subset_ball hR_mem.1.le (hsupp_sub hxs))
  obtain ⟨_, C, hC⟩ := memBoundedMeasurable_iff_exists_abs_le.mp hf_mb
  let M : ℝ := max C 0 + 1
  have hf_lt_M : ∀ x, |f x| < M := fun x ↦ by dsimp [M]; linarith [hC x, le_max_left C 0]
  let E : ℝ → Set X := fun t ↦ B ∩ {x : X | t < f x}
  have hE_meas : ∀ t : ℝ, MeasurableSet (E t) := fun _ ↦
    hBm.inter (measurableSet_lt measurable_const hf_mb.1)
  let L : ℝ → Set X := fun t ↦ {x : X | f x = t}
  have hE_front_sub : ∀ t : ℝ, frontier (E t) ⊆ frontier B ∪ {x | ¬ ContinuousAt f x} ∪ L t := by
    intro t x hx
    rcases frontier_inter_subset (s := B) (t := {x | t < f x}) hx with ⟨hxB, _⟩ | ⟨_, hxf⟩
    · exact Or.inl (Or.inl hxB)
    · by_cases hcont : ContinuousAt f x
      · right; rw [frontier] at hxf
        have hcl : t ≤ f x := by_contra fun hlt ↦ by
          push Not at hlt
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hxf.1 _
            (hcont.preimage_mem_nhds (Iio_mem_nhds hlt))
          linarith [show f y < t from hy1, show t < f y from hy2]
        exact le_antisymm (not_lt.mp fun hgt ↦ hxf.2 (mem_interior_iff_mem_nhds.mpr
          (hcont.preimage_mem_nhds (Ioi_mem_nhds hgt)))) hcl
      · exact Or.inl (Or.inr hcont)
  have hE_tendsto : ∀ t : ℝ, μ (L t) = 0 →
      Tendsto (fun n ↦ (ν n).real (E t)) atTop (𝓝 (μ.real (E t))) := fun t hLt ↦
    (tendsto_measure_iff_tendsto_measureReal (E t)).mp (hV (E t) (hE_meas t)
      (Metric.isBounded_ball.subset inter_subset_left) (measure_mono_null (hE_front_sub t)
        (le_antisymm ((measure_union_le _ _).trans
          ((add_le_add (measure_union_le _ _) le_rfl).trans_eq (by simp [hB_front, hf_ae, hLt])))
          zero_le)))
  obtain ⟨K_B, hKB⟩ := (Metric.isBounded_range_of_tendsto _ hB_tendsto).exists_pos_norm_le
  refine tendsto_integral_of_approx_indicator hBm (K_S := K_B) (fun n ↦ ?_) hf_mb fun δ hδ ↦ ?_
  · simpa [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := ν n) (s := B))]
      using hKB.2 ((ν n).real B) ⟨n, rfl⟩
  · let N : ℕ := Nat.ceil (4 * M / δ) + 1
    have hN_pos : 0 < N := Nat.succ_pos _
    let step : ℝ := 2 * M / (N : ℝ)
    have hstep_pos : 0 < step := div_pos (by positivity) (Nat.cast_pos.mpr hN_pos)
    have hstep_lt : 2 * step < δ := by
      have h1 : 4 * M / δ < (N : ℝ) := by
        have := Nat.le_ceil (4 * M / δ); dsimp [N]; push_cast; linarith
      dsimp [step]
      rw [show 2 * (2 * M / (N : ℝ)) = 4 * M / (N : ℝ) by ring,
        div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have := (div_lt_iff₀ hδ).mp h1; linarith
    have hpick_t : ∀ j : ℕ, ∃ t ∈ Set.Ioo (-M + ((j : ℝ) - 1 / 3) * step)
        (-M + ((j : ℝ) + 1 / 3) * step), μ (L t) = 0 := fun j ↦
      exists_null_level_of_measurable μ hf_mb.1 (by linarith)
    let t : ℕ → ℝ := fun j ↦ if j = 0 then -M else if N ≤ j then M else (hpick_t j).choose
    have ht0 : t 0 = -M := by simp [t]
    have htN : t N = M := by simp [t, hN_pos.ne']
    have ht_bounds : ∀ j ≤ N, -M + ((j : ℝ) - 1 / 3) * step < t j ∧
        t j < -M + ((j : ℝ) + 1 / 3) * step := by
      intro j hj; dsimp [t]; split_ifs with h0 hN
      · subst h0; simp only [CharP.cast_eq_zero, zero_sub, zero_add]; constructor <;> nlinarith
      · obtain rfl := le_antisymm hj hN
        have hNs : (N : ℝ) * step = 2 * M := by
          dsimp [step]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
        constructor <;> linarith
      · exact (hpick_t j).choose_spec.1
    have ht_step : ∀ j < N, 0 < t (j + 1) - t j ∧ t (j + 1) - t j < 2 * step := by
      intro j hj; obtain ⟨_, _⟩ := ht_bounds j hj.le; obtain ⟨_, _⟩ := ht_bounds (j + 1) hj
      push_cast at *; constructor <;> linarith
    have ht_mono : MonotoneOn t (Set.Iic N) := by
      intro a _ b hb hab; rw [Set.mem_Iic] at hb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        exact (ih (by linarith) (Nat.le_add_right a d)).trans
          (sub_pos.mp (ht_step (a + d) (by linarith)).1).le
    have ht_null : ∀ j ∈ Finset.range N, μ (L (t (j + 1))) = 0 := by
      intro j hj
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) with heq | hlt
      · rw [← Nat.succ_eq_add_one, heq, htN,
          show L M = ∅ from Set.eq_empty_of_forall_notMem fun x hx ↦
            absurd hx (_root_.abs_lt.mp (hf_lt_M x)).2.ne, measure_empty]
      · simp only [t, Nat.succ_ne_zero j, ↓reduceIte, not_le.mpr hlt]
        exact (hpick_t _).choose_spec.2
    let g : X → ℝ := fun x ↦ (-M) * B.indicator (fun _ ↦ (1 : ℝ)) x +
      ∑ j ∈ Finset.range N, (t (j + 1) - t j) * (E (t (j + 1))).indicator (fun _ ↦ (1 : ℝ)) x
    have hfg_bound : ∀ x, |f x - g x| ≤ δ * B.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x; by_cases hxB : x ∈ B
      · rw [indicator_of_mem hxB, mul_one]
        let S_idx := (Finset.range N).filter fun j ↦ t (j + 1) < f x
        have hgx_eq : g x = -M + ∑ j ∈ S_idx, (t (j + 1) - t j) := by
          dsimp [g, S_idx]; rw [indicator_of_mem hxB, mul_one, Finset.sum_filter]
          refine congrArg (-M + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
          by_cases hlt : t (j + 1) < f x <;> simp [E, hxB, hlt]
        have hex_k : ∀ m ≤ N, f x ≤ t m → ∃ k < m, t k < f x ∧ f x ≤ t (k + 1) := by
          intro m; induction m with
          | zero => intro _ hle; linarith [ht0 ▸ (_root_.abs_lt.mp (hf_lt_M x)).1]
          | succ m ih =>
            intro hm hle; by_cases hfm : t m < f x
            · exact ⟨m, Nat.lt_succ_self m, hfm, hle⟩
            · push Not at hfm; obtain ⟨k, hk, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hfm
              exact ⟨k, hk.trans (Nat.lt_succ_self m), h1, h2⟩
        obtain ⟨k, hkN, htk1, htk2⟩ := hex_k N le_rfl (htN ▸ (_root_.abs_lt.mp (hf_lt_M x)).2.le)
        have hS_range : S_idx = Finset.range k := by
          ext j; simp only [S_idx, Finset.mem_filter, Finset.mem_range]
          refine ⟨fun ⟨hjN, hj'⟩ ↦ by_contra fun hjk ↦ not_lt.mpr (htk2.trans (ht_mono
            (Set.mem_Iic.mpr (Nat.succ_le_of_lt hkN)) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hjN))
            (Nat.succ_le_succ (not_lt.mp hjk)))) hj', fun hjk ↦ ⟨hjk.trans hkN, (ht_mono
            (Set.mem_Iic.mpr ((Nat.succ_le_of_lt hjk).trans hkN.le)) (Set.mem_Iic.mpr hkN.le)
            (Nat.succ_le_of_lt hjk)).trans_lt htk1⟩⟩
        rw [hgx_eq, hS_range, Finset.sum_range_sub, ht0, show -M + (t k - -M) = t k by ring,
          abs_of_pos (sub_pos.mpr htk1)]
        exact (sub_le_sub_right htk2 (t k)).trans ((ht_step k hkN).2.trans hstep_lt).le
      · rw [indicator_of_notMem hxB, mul_zero, hf_zero_out x hxB, zero_sub, abs_neg]
        have hgx0 : g x = 0 := by
          dsimp [g]; rw [indicator_of_notMem hxB, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [indicator_of_notMem (show x ∉ E (t (j + 1)) from fun hm ↦ hxB hm.1), mul_zero]
        simp [hgx0]
    have hg_int : ∀ ρ : Measure X, [IsFiniteMeasure ρ] →
        ∫ x, g x ∂ρ = (-M) * ρ.real B +
          ∑ j ∈ Finset.range N, (t (j + 1) - t j) * ρ.real (E (t (j + 1))) := by
      intro ρ _; dsimp [g]
      have hsum : ∀ s : Finset ℕ, Integrable (fun x ↦ ∑ j ∈ s,
          (t (j + 1) - t j) * (E (t (j + 1))).indicator (fun _ ↦ (1 : ℝ)) x) ρ ∧
          ∫ x, (∑ j ∈ s, (t (j + 1) - t j) *
            (E (t (j + 1))).indicator (fun _ ↦ (1 : ℝ)) x) ∂ρ =
          ∑ j ∈ s, (t (j + 1) - t j) * ρ.real (E (t (j + 1))) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ha' := ((integrable_const (1 : ℝ) (μ := ρ)).indicator
            (hE_meas (t (a + 1)))).const_mul (t (a + 1) - t a)
          simp only [Finset.sum_insert ha]
          refine ⟨ha'.fun_add ih.1, (integral_add ha' ih.1).trans ?_⟩
          rw [integral_const_mul, integral_indicator_const 1 (hE_meas (t (a + 1))),
            smul_eq_mul, mul_one, ih.2]
      rw [integral_add (((integrable_const (1 : ℝ)).indicator hBm).const_mul (-M))
        (hsum (Finset.range N)).1, integral_const_mul, integral_indicator_const 1 hBm,
        smul_eq_mul, mul_one, (hsum (Finset.range N)).2]
    refine ⟨g, memBoundedMeasurable_iff_exists_abs_le.mpr
      ⟨(measurable_const.mul (measurable_const.indicator hBm)).add
        (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (measurable_const.indicator (hE_meas (t (j + 1))))), M + δ,
        fun x ↦ by
          have h1 := hfg_bound x
          have h2 : δ * B.indicator (fun _ ↦ (1 : ℝ)) x ≤ δ := by
            by_cases hx : x ∈ B <;> simp [hx, hδ.le]
          have h3 : |g x| ≤ |f x| + |f x - g x| :=
            (by ring_nf : |g x| = |f x - (f x - g x)|).trans_le (abs_sub _ _)
          linarith [(hf_lt_M x).le]⟩, hfg_bound, ?_⟩
    simp_rw [hg_int]
    have hsum_tendsto : ∀ s : Finset ℕ, (∀ j ∈ s, μ (L (t (j + 1))) = 0) →
        Tendsto (fun n ↦ ∑ j ∈ s, (t (j + 1) - t j) * (ν n).real (E (t (j + 1)))) atTop
          (𝓝 (∑ j ∈ s, (t (j + 1) - t j) * μ.real (E (t (j + 1))))) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs; simp only [Finset.sum_insert ha]
        exact ((hE_tendsto (t (a + 1)) (hs a (Finset.mem_insert_self a s))).const_mul _).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    exact (hB_tendsto.const_mul (-M)).add (hsum_tendsto _ ht_null)

section MainTheorem

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [CompleteSpace X]
  [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
  [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]

include X ν μ

/-- Ten-way equivalence of sequential vague convergence `(I)`–`(X)`
for sequences of finite Borel measures on a separable complete Heine-Borel metric space. -/
theorem tendstoVague_tfae :
    [ TendstoVague ν μ,
      (∀ A : Set X, IsCompact A → Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
        (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
          μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop),
      (∀ A : Set X, IsClosed A → Bornology.IsBounded A →
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
        (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
          μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop),
      ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A →
        μ (interior A) ≤ Filter.liminf (fun n ↦ ν n A) atTop ∧
          Filter.limsup (fun n ↦ ν n A) atTop ≤ μ (closure A),
      ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A → μ (frontier A) = 0 →
        Filter.Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)),
      ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (tsupport f) →
        TendstoExtendedIntegral ν μ f,
      ∀ f : X → ℝ, MemCompactSupportCont f → (∃ C r : ℝ≥0, 0 < r ∧ HolderWith C r f) →
        TendstoExtendedIntegral ν μ f,
      ∀ f : X → ℝ, MemCompactSupportCont f → UniformContinuous f →
        TendstoExtendedIntegral ν μ f,
      ∀ f : X → ℝ, MemBoundedMeasurable f → Bornology.IsBounded (tsupport f) →
        μ {x | ¬ ContinuousAt f x} = 0 → TendstoExtendedIntegral ν μ f,
      ∀ f : X → ℝ, MemCompactSupportCont f → (∀ x, 0 ≤ f x) →
        TendstoExtendedIntegral ν μ f ].TFAE := by
  tfae_have 1 → 6 := fun hI f hf_cont hf_supp ↦
    hI f ⟨hf_cont, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) hf_supp⟩
  tfae_have 6 → 1 := fun hVI f hf ↦ hVI f hf.1 hf.2.isBounded
  tfae_have 1 → 10 := fun hI f hf _ ↦ hI f hf
  tfae_have 10 → 1 := by
    rw [tendstoVague_iff_tendsto_integral]; intro hX f hf
    let fp : X → ℝ := fun x ↦ max (f x) 0
    let fn : X → ℝ := fun x ↦ max (-f x) 0
    have hpos_cs : ∀ {g : X → ℝ}, Continuous g → (∀ x, f x = 0 → g x = 0) →
        MemCompactSupportCont fun x ↦ max (g x) 0 := fun hg hgz ↦
      ⟨hg.max continuous_const, hf.2.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ by_contra fun hxf ↦ by
          simp only [Function.mem_support, ne_eq, max_eq_right_iff, not_le] at hx
          have := hgz x (image_eq_zero_of_notMem_tsupport hxf); linarith) (isClosed_tsupport f))⟩
    have hfp_cs := hpos_cs hf.1 fun _ hx ↦ hx
    have hfn_cs := hpos_cs hf.1.neg fun _ hx ↦ by simp [hx]
    have htp :=
      hfp_cs.tendstoExtendedIntegral_iff_tendsto_integral.mp (hX fp hfp_cs fun _ ↦ le_max_right _ _)
    have htn :=
      hfn_cs.tendstoExtendedIntegral_iff_tendsto_integral.mp (hX fn hfn_cs fun _ ↦ le_max_right _ _)
    have hsub_int : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
        ∫ x, (fp x - fn x) ∂ρ = ∫ x, fp x ∂ρ - ∫ x, fn x ∂ρ :=
      fun ρ _ ↦ integral_sub (hfp_cs.integrable ρ) (hfn_cs.integrable ρ)
    rw [show f = fun x ↦ fp x - fn x by
      ext x; rcases le_total 0 (f x) with h | h <;> simp [fp, fn, h]]
    simp_rw [hsub_int]; exact htp.sub htn
  tfae_have 1 → 8 := fun hI f hf _ ↦ hI f hf
  tfae_have 8 → 7 := fun hVIII f hf ⟨_, _, hr, hH⟩ ↦ hVIII f hf (hH.uniformContinuous hr)
  tfae_have 7 → 3 := fun hVII ↦ holder_integral_tendsto_imp_measure_bounds fun f hcont hH hsupp ↦
    let hf_cs : MemCompactSupportCont f :=
      ⟨hcont, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) hsupp⟩
    hf_cs.tendstoExtendedIntegral_iff_tendsto_integral.mp (hVII f hf_cs hH)
  tfae_have 3 → 2 := fun ⟨hA, hB⟩ ↦ ⟨fun A hAc ↦ hA A hAc.isClosed hAc.isBounded, hB⟩
  tfae_have 2 → 3 :=
    fun ⟨hA, hB⟩ ↦ ⟨fun A hAcl hAb ↦ hA A (Metric.isCompact_of_isClosed_isBounded hAcl hAb), hB⟩
  tfae_have 3 → 4 := fun ⟨hA, hB⟩ A _ hAb ↦
    ⟨(hB (interior A) isOpen_interior (hAb.subset interior_subset)).trans
      (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono interior_subset)),
     (Filter.limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono subset_closure)).trans
      (hA (closure A) isClosed_closure hAb.closure)⟩
  tfae_have 4 → 5 := tendsto_of_null_frontier_iff_liminf_interior_le_limsup_closure.mp
  tfae_have 5 → 9 := fun hV f hf_mb hf_supp hf_ae ↦
    hf_mb.tendstoExtendedIntegral_iff_tendsto_integral.mpr
      (tendsto_integral_of_null_frontier_condition hV hf_mb hf_supp hf_ae)
  tfae_have 9 → 1 := fun hIX f hf ↦ hIX f
    (MemCompactSupportCont.vanishesAtInfty ⟨hf.1, hf.2⟩).memBoundedCont.memBoundedMeasurable
    hf.2.isBounded (by simp [hf.1.continuousAt])
  tfae_finish

/-- Equivalence between vague convergence and compact-`limsup` / open-`liminf` bounds. -/
theorem tendstoVague_iff_compact_limsup_and_open_liminf : TendstoVague ν μ ↔
    (∀ A : Set X, IsCompact A → Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
    (∀ B : Set X, IsOpen B → Bornology.IsBounded B → μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) :=
  tendstoVague_tfae.out 1 2
/-- Equivalence between vague convergence and bounded-closed-`limsup` / open-`liminf` bounds. -/
theorem tendstoVague_iff_closed_limsup_and_open_liminf : TendstoVague ν μ ↔
    (∀ A : Set X, IsClosed A → Bornology.IsBounded A → Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
    (∀ B : Set X, IsOpen B → Bornology.IsBounded B → μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) :=
  tendstoVague_tfae.out 1 3
/-- Equivalence between vague convergence and interior-`liminf` / closure-`limsup` bounds. -/
theorem tendstoVague_iff_liminf_interior_le_limsup_closure : TendstoVague ν μ ↔
    ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A →
      μ (interior A) ≤ Filter.liminf (fun n ↦ ν n A) atTop ∧
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ (closure A) := tendstoVague_tfae.out 1 4
/-- Equivalence between vague convergence and convergence on bounded `μ`-continuity sets. -/
theorem tendstoVague_iff_forall_null_frontier : TendstoVague ν μ ↔
    ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A → μ (frontier A) = 0 →
      Filter.Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) := tendstoVague_tfae.out 1 5
/-- Equivalence between vague convergence and convergence on bounded-support continuous
functions. -/
theorem tendstoVague_iff_boundedSupport_cont : TendstoVague ν μ ↔
    ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (tsupport f) → TendstoExtendedIntegral ν μ f :=
  tendstoVague_tfae.out 1 6
/-- Equivalence between vague convergence and convergence on compactly supported Hölder
functions. -/
theorem tendstoVague_iff_holder_compactSupportCont : TendstoVague ν μ ↔
    ∀ f : X → ℝ, MemCompactSupportCont f → (∃ C r : ℝ≥0, 0 < r ∧ HolderWith C r f) →
      TendstoExtendedIntegral ν μ f := tendstoVague_tfae.out 1 7
/-- Equivalence between vague convergence and convergence on compactly supported uniformly
continuous functions. -/
theorem tendstoVague_iff_uniformContinuous_compactSupportCont : TendstoVague ν μ ↔
    ∀ f : X → ℝ, MemCompactSupportCont f → UniformContinuous f → TendstoExtendedIntegral ν μ f :=
  tendstoVague_tfae.out 1 8
/-- Equivalence between vague convergence and convergence on bounded-support `μ`-a.e. continuous
functions. -/
theorem tendstoVague_iff_ae_continuousAt_boundedSupport : TendstoVague ν μ ↔
    ∀ f : X → ℝ, MemBoundedMeasurable f → Bornology.IsBounded (tsupport f) →
      μ {x | ¬ ContinuousAt f x} = 0 → TendstoExtendedIntegral ν μ f := tendstoVague_tfae.out 1 9
/-- Equivalence between vague convergence and convergence on nonnegative compactly supported
continuous functions. -/
theorem tendstoVague_iff_nonneg_compactSupportCont : TendstoVague ν μ ↔
    ∀ f : X → ℝ, MemCompactSupportCont f → (∀ x, 0 ≤ f x) → TendstoExtendedIntegral ν μ f :=
  tendstoVague_tfae.out 1 10
/-- Equivalence between vague convergence and convergence on nonpositive compactly supported
continuous functions. -/
theorem tendstoVague_iff_nonpos_compactSupportCont : TendstoVague ν μ ↔
    ∀ f : X → ℝ, MemCompactSupportCont f → (∀ x, f x ≤ 0) → TendstoExtendedIntegral ν μ f := by
  refine ⟨fun hv f hf _ ↦ hv f hf, fun hnonpos ↦
    tendstoVague_iff_nonneg_compactSupportCont.mpr fun f hf hf_nonneg ↦ ?_⟩
  have hneg_cs : MemCompactSupportCont (-f) := ⟨hf.1.neg, by
    simpa only [HasCompactSupport, tsupport, Function.support_neg] using hf.2⟩
  have ht := hneg_cs.tendstoExtendedIntegral_iff_tendsto_integral.mp
    (hnonpos (-f) hneg_cs fun x ↦ neg_nonpos.mpr (hf_nonneg x))
  simp_rw [Pi.neg_apply, integral_neg] at ht
  exact hf.tendstoExtendedIntegral_iff_tendsto_integral.mpr (by simpa using ht.neg)
end MainTheorem

section RemarksWithoutProper

/-- Sharpened Remark 3.4 (`\label{rem2}`, `main.tex:463-465`): on a bounded metric space `X`,
under total-mass convergence `ν n Set.univ → μ Set.univ`, the closed-set `limsup` bound and the
open-set `liminf` bound are equivalent by complementation. (Without mass convergence, both
implications fail even on compact `[0, 1]`; see
`remark34_without_mass_convergence_counterexample`.) -/
theorem tendstoVague_closed_limsup_iff_open_liminf_of_isBounded {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hX : Bornology.IsBounded (Set.univ : Set X))
    (hmass : Filter.Tendsto (fun n ↦ ν n Set.univ) atTop (𝓝 (μ Set.univ))) :
    (∀ A : Set X, IsClosed A → Bornology.IsBounded A →
      Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ↔
    (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
      μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) := by
  have hmass_real : Filter.Tendsto (fun n ↦ (ν n).real Set.univ) atTop (𝓝 (μ.real Set.univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp hmass
  have huniv_bdd : ∀ᶠ n in atTop, (ν n).real Set.univ ≤ μ.real Set.univ + 1 :=
    (hmass_real.eventually (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono
      fun _ hn ↦ hn.le
  refine ⟨fun hcl B hB _ ↦ ?_, fun hop A hA _ ↦ ?_⟩
  · have hBc := hcl Bᶜ hB.isClosed_compl (hX.subset (subset_univ Bᶜ))
    apply le_liminf_of_tendsto_real
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hlt_enn : Filter.limsup (fun n ↦ ν n Bᶜ) atTop < μ Bᶜ + ENNReal.ofReal (ε / 2) :=
      hBc.trans_lt (ENNReal.lt_add_right (measure_ne_top μ Bᶜ) (ENNReal.ofReal_pos.mpr hε2).ne')
    have hev_compl : ∀ᶠ n in atTop, (ν n).real Bᶜ ≤ μ.real Bᶜ + ε / 2 :=
      (Filter.eventually_lt_of_limsup_lt hlt_enn).mono fun n hn ↦ by
        have hle := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Bᶜ, ENNReal.ofReal_ne_top⟩) hn.le
        rw [ENNReal.toReal_add (measure_ne_top μ Bᶜ) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε2.le] at hle
        exact hle
    have hev_univ : ∀ᶠ n in atTop, μ.real Set.univ - ε / 2 ≤ (ν n).real Set.univ :=
      (hmass_real.eventually (Ioi_mem_nhds (sub_lt_self _ hε2))).mono fun _ hn ↦ hn.le
    have hsub : μ.real B - ε ≤ Filter.liminf (fun n ↦ (ν n).real B) atTop :=
      Filter.le_liminf_of_le
        ⟨μ.real Set.univ + 1, fun a ha ↦ by
          obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp (eventually_map.mp ha)
          obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp huniv_bdd
          exact (show a ≤ (ν (max n₁ n₂)).real B from hn₁ _ (le_max_left _ _)).trans
            ((measureReal_mono (subset_univ B) (measure_ne_top _ Set.univ)).trans
              (hn₂ _ (le_max_right _ _)))⟩
        ((hev_compl.and hev_univ).mono fun n ⟨hc, hu⟩ ↦ by
          have h1 := measureReal_compl (μ := ν n) hB.measurableSet
          have h2 := measureReal_compl (μ := μ) hB.measurableSet
          linarith)
    linarith
  · have hAc := hop Aᶜ hA.isOpen_compl (hX.subset (subset_univ Aᶜ))
    have hA_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real A) :=
      ⟨μ.real Set.univ + 1, eventually_map.mpr (huniv_bdd.mono fun n hn ↦
        (measureReal_mono (subset_univ A) (measure_ne_top _ Set.univ)).trans hn)⟩
    apply limsup_le_of_tendsto_real hA_bdd
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev_compl : ∀ᶠ n in atTop, μ.real Aᶜ - ε / 2 ≤ (ν n).real Aᶜ := by
      by_cases hμAc : μ.real Aᶜ ≤ ε / 2
      · exact Eventually.of_forall fun n ↦ by linarith [measureReal_nonneg (μ := ν n) (s := Aᶜ)]
      · push Not at hμAc
        have hlt_enn : ENNReal.ofReal (μ.real Aᶜ - ε / 2) < Filter.liminf (fun n ↦ ν n Aᶜ) atTop :=
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le
            (by rw [ofReal_measureReal (measure_ne_top μ Aᶜ)]) |>.trans_le hAc
        exact (Filter.eventually_lt_of_lt_liminf hlt_enn).mono fun n hn ↦ by
          have hle := ENNReal.toReal_mono (measure_ne_top (ν n) Aᶜ) hn.le
          rwa [ENNReal.toReal_ofReal (by linarith)] at hle
    have hev_univ : ∀ᶠ n in atTop, (ν n).real Set.univ ≤ μ.real Set.univ + ε / 2 :=
      (hmass_real.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε2))).mono fun _ hn ↦ hn.le
    exact Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg)
      ((hev_compl.and hev_univ).mono fun n ⟨hc, hu⟩ ↦ by
        have h1 := measureReal_compl (μ := ν n) hA.measurableSet
        have h2 := measureReal_compl (μ := μ) hA.measurableSet
        linarith)

/-- Counterexample to unguarded Remark 3.4 (`\label{rem2}`, `main.tex:463-465`) without total-mass
convergence: on the non-subsingleton compact bounded Heine-Borel metric space `[0, 1]`, both
implications between the closed-set `limsup` bound and the open-set `liminf` bound fail. -/
theorem remark34_without_mass_convergence_counterexample :
    let K := Set.Icc (0 : ℝ) 1
    Bornology.IsBounded (Set.univ : Set K) ∧
    (∃ (ν : ℕ → Measure K) (μ : Measure K),
      (∀ n, IsFiniteMeasure (ν n)) ∧ IsFiniteMeasure μ ∧
      (∀ B : Set K, IsOpen B → Bornology.IsBounded B →
        μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop) ∧
      ¬ (∀ A : Set K, IsClosed A → Bornology.IsBounded A →
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A)) ∧
    (∃ (ν : ℕ → Measure K) (μ : Measure K),
      (∀ n, IsFiniteMeasure (ν n)) ∧ IsFiniteMeasure μ ∧
      (∀ A : Set K, IsClosed A → Bornology.IsBounded A →
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
      ¬ (∀ B : Set K, IsOpen B → Bornology.IsBounded B →
        μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop)) := by
  let K := Set.Icc (0 : ℝ) 1
  let x₀ : K := ⟨0, by simp [K]⟩
  have hK_bdd : Bornology.IsBounded (Set.univ : Set K) := isCompact_univ.isBounded
  refine ⟨hK_bdd, ?_, ?_⟩
  · refine ⟨fun _ ↦ (2 : ℝ≥0∞) • Measure.dirac x₀, Measure.dirac x₀,
      fun _ ↦ ⟨by simp⟩, inferInstance, ?_, ?_⟩
    · intro B _ _
      simp only [Filter.liminf_const, smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (by norm_num)
    · intro hcl
      have h := hcl Set.univ isClosed_univ hK_bdd
      simp only [Filter.limsup_const, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (mem_univ x₀), mul_one] at h
      exact absurd h (by norm_num)
  · refine ⟨fun _ ↦ (0 : Measure K), Measure.dirac x₀,
      fun _ ↦ inferInstance, inferInstance, ?_, ?_⟩
    · intro A _ _
      simp only [FunLike.coe_zero, Pi.zero_apply, Filter.limsup_const, zero_le]
    · intro hop
      have h := hop Set.univ isOpen_univ hK_bdd
      simp only [FunLike.coe_zero, Pi.zero_apply, Filter.liminf_const,
        Measure.dirac_apply_of_mem (mem_univ x₀)] at h
      exact absurd h (by norm_num)

/-- Remark 2.5 (`main.tex:226-228`): on a general metric space without `ProperSpace`, conditions
`(III)`, `(IV)`, `(V)`, `(VI)` (for bounded continuous functions with bounded support), and `(IX)`
from Theorem 2.3 (`\label{thm6}`) remain mutually equivalent. -/
theorem tendstoVague_metric_tfae_without_proper {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ] :
    [ (∀ A : Set X, IsClosed A → Bornology.IsBounded A →
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
      (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
        μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop),
      ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A →
        μ (interior A) ≤ Filter.liminf (fun n ↦ ν n A) atTop ∧
          Filter.limsup (fun n ↦ ν n A) atTop ≤ μ (closure A),
      ∀ A : Set X, MeasurableSet A → Bornology.IsBounded A → μ (frontier A) = 0 →
        Filter.Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)),
      ∀ f : X → ℝ, MemBoundedCont f → Bornology.IsBounded (tsupport f) →
        TendstoExtendedIntegral ν μ f,
      ∀ f : X → ℝ, MemBoundedMeasurable f → Bornology.IsBounded (tsupport f) →
        μ {x | ¬ ContinuousAt f x} = 0 → TendstoExtendedIntegral ν μ f ].TFAE := by
  tfae_have 1 → 2 := fun ⟨hA, hB⟩ A _ hAb ↦
    ⟨(hB (interior A) isOpen_interior (hAb.subset interior_subset)).trans
      (Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono interior_subset)),
     (Filter.limsup_le_limsup (Eventually.of_forall fun _ ↦ measure_mono subset_closure)).trans
      (hA (closure A) isClosed_closure hAb.closure)⟩
  tfae_have 2 → 3 := tendsto_of_null_frontier_iff_liminf_interior_le_limsup_closure.mp
  tfae_have 3 → 5 := fun hV f hf_mb hf_supp hf_ae ↦
    hf_mb.tendstoExtendedIntegral_iff_tendsto_integral.mpr
      (tendsto_integral_of_null_frontier_condition hV hf_mb hf_supp hf_ae)
  tfae_have 5 → 4 := fun hIX f hf_bc hf_supp ↦
    hIX f hf_bc.memBoundedMeasurable hf_supp (by simp [hf_bc.1.continuousAt])
  tfae_have 4 → 1 := by
    intro hVI
    have hcf_le1 : ∀ (A : Set X) (k : ℕ) (x : X), |closedApproxFun A k x| ≤ 1 := fun A k x ↦ by
      rw [abs_of_nonneg (le_max_left _ _), closedApproxFun, max_le_iff]
      exact ⟨zero_le_one, sub_le_self _ (mul_nonneg (by positivity) Metric.infDist_nonneg)⟩
    have hk_step : ∀ (A : Set X), IsClosed A → A.Nonempty → Bornology.IsBounded A → ∀ k : ℕ,
        Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real A) ∧
          Filter.limsup (fun n ↦ (ν n).real A) atTop ≤ ∫ x, closedApproxFun A k x ∂μ := by
      intro A hA hAne hAb k
      have hbc : MemBoundedCont (closedApproxFun A k) :=
        memBoundedCont_iff_exists_abs_le.mpr
          ⟨(lipschitzWith_closedApproxFun A k).continuous, 1, hcf_le1 A k⟩
      exact limsup_le_of_tendsto_integral_ge hA.measurableSet
        (fun n ↦ hbc.memBoundedMeasurable.integrable (ν n))
        (fun x ↦ by by_cases hx : x ∈ A <;> simp [closedApproxFun, hx, Metric.infDist_zero_of_mem])
        (hbc.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mp
          (hVI (closedApproxFun A k) hbc (isBounded_tsupport_closedApproxFun hAne hAb k)))
    refine ⟨fun A hA hAb ↦ ?_, fun B hB hBb ↦ ?_⟩
    · rcases A.eq_empty_or_nonempty with rfl | hAne
      · simp
      have hdom : Tendsto (fun k ↦ ∫ x, closedApproxFun A k x ∂μ) atTop (𝓝 (μ.real A)) := by
        rw [← integral_indicator_one hA.measurableSet]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (lipschitzWith_closedApproxFun A k).continuous.aestronglyMeasurable)
          (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun x ↦ hcf_le1 A k x)
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hxA : x ∈ A
        · simp [closedApproxFun, Metric.infDist_zero_of_mem hxA, hxA]
        · obtain ⟨K, hK⟩ := eventually_atTop.mp ((Tendsto.atTop_mul_const
            ((hA.notMem_iff_infDist_pos hAne).mp hxA) (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ))))).eventually_ge_atTop 1)
          exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
            simp [closedApproxFun, hxA, max_eq_left (sub_nonpos.mpr (hK k hk))]
      exact limsup_le_of_tendsto_real (hk_step A hA hAne hAb 0).1
        (ge_of_tendsto' hdom fun k ↦ (hk_step A hA hAne hAb k).2)
    · rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp
      apply le_liminf_of_tendsto_real
      rcases Bᶜ.eq_empty_or_nonempty with hBc_empty | hBc
      · obtain rfl : B = Set.univ := compl_empty_iff.mp hBc_empty
        have h1_bc : MemBoundedCont (fun _ : X ↦ (1 : ℝ)) :=
          memBoundedCont_iff_exists_abs_le.mpr ⟨continuous_const, 1, fun _ ↦ by norm_num⟩
        have ht := h1_bc.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mp
          (hVI (fun _ : X ↦ (1 : ℝ)) h1_bc (hBb.subset (subset_univ _)))
        have h1_int : ∀ (ρ : Measure X) [IsFiniteMeasure ρ],
            ∫ _ : X, (1 : ℝ) ∂ρ = ρ.real Set.univ :=
          fun ρ _ ↦ by rw [integral_const, smul_eq_mul, mul_one, Measure.real]
        simp_rw [h1_int] at ht
        exact ht.liminf_eq.ge
      · obtain ⟨K_cl, hK_cl⟩ := (hk_step (closure B) isClosed_closure hBne.closure hBb.closure 0).1
        have hB_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n).real B) :=
          ⟨K_cl, eventually_map.mpr ((eventually_map.mp hK_cl).mono fun n hn ↦
            (measureReal_mono subset_closure (measure_ne_top (ν n) (closure B))).trans hn)⟩
        have hof_le1 : ∀ k x, |openApproxFun B k x| ≤ 1 := fun k x ↦ by
          rw [openApproxFun,
            abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))]
          exact min_le_left _ _
        have hdom : Tendsto (fun k ↦ ∫ x, openApproxFun B k x ∂μ) atTop (𝓝 (μ.real B)) := by
          rw [← integral_indicator_one hB.measurableSet]
          refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun k ↦ (lipschitzWith_openApproxFun B k).continuous.aestronglyMeasurable)
            (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun x ↦ hof_le1 k x)
            (Eventually.of_forall fun x ↦ ?_)
          by_cases hxB : x ∈ B
          · obtain ⟨K, hK⟩ := eventually_atTop.mp ((Tendsto.atTop_mul_const
              ((hB.isClosed_compl.notMem_iff_infDist_pos hBc).mp (not_not.mpr hxB))
              (tendsto_natCast_atTop_atTop.atTop_add
                (tendsto_const_nhds (x := (1 : ℝ))))).eventually_ge_atTop 1)
            exact tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ by
              simp [openApproxFun, hxB, min_eq_left (hK k hk)]
          · simp [openApproxFun, hxB, Metric.infDist_zero_of_mem (show x ∈ Bᶜ from hxB)]
        refine le_of_tendsto' hdom fun k ↦ ?_
        have hbc_o : MemBoundedCont (openApproxFun B k) :=
          memBoundedCont_iff_exists_abs_le.mpr
            ⟨(lipschitzWith_openApproxFun B k).continuous, 1, hof_le1 k⟩
        exact le_liminf_of_tendsto_integral_le hB.measurableSet hB_bdd
          (fun n ↦ hbc_o.memBoundedMeasurable.integrable (ν n))
          (fun x ↦ by
            by_cases hxB : x ∈ B
            · simp [openApproxFun, hxB]
            · simp [openApproxFun, hxB, Metric.infDist_zero_of_mem (show x ∈ Bᶜ from hxB)])
          (hbc_o.memBoundedMeasurable.tendstoExtendedIntegral_iff_tendsto_integral.mp
            (hVI (openApproxFun B k) hbc_o (isBounded_tsupport_openApproxFun hBb k)))
  tfae_finish

/-- Remark 2.5 (`main.tex:226-228`): on any metric space (without `ProperSpace`), the closed/open
`limsup`/`liminf` condition `(III)` implies vague convergence `TendstoVague ν μ`. -/
theorem tendstoVague_of_closed_limsup_and_open_liminf {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ν : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ]
    (hIII :
      (∀ A : Set X, IsClosed A → Bornology.IsBounded A →
        Filter.limsup (fun n ↦ ν n A) atTop ≤ μ A) ∧
      (∀ B : Set X, IsOpen B → Bornology.IsBounded B →
        μ B ≤ Filter.liminf (fun n ↦ ν n B) atTop)) :
    TendstoVague ν μ := by
  have hIX := ((tendstoVague_metric_tfae_without_proper (ν := ν) (μ := μ)).out 1 5).mp hIII
  intro f hf
  exact hIX f hf.vanishesAtInfty.memBoundedCont.memBoundedMeasurable
    hf.2.isBounded (by simp [hf.1.continuousAt])

end RemarksWithoutProper

end Theorem23
end Papers.arxiv_2102_05840
