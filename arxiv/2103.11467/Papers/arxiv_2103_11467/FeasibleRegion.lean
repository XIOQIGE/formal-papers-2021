module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Papers.arxiv_2103_11467.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Standard Interference Coupling and Compactness of the Feasible Rate Region

This module formalizes the topological characterizations of boundedness, sequential closedness,
and sequential compactness, proves that the OFDMA cell-load mapping defines a standard
interference function in the sense of Yates, establishes uniqueness and rate-monotonicity of cell
load fixed points, defines the implicit rate-to-load map on the solvable rate region, proves
boundedness and compactness of the feasible rate region and feasible cell-load set, and provides
an explicit coupled two-cell network witness with nonempty feasible rate region.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11467.isBoundedSet_iff_isBounded`,
  `Papers.arxiv_2103_11467.isSeqClosedSet_iff_isClosed`,
  `Papers.arxiv_2103_11467.isSeqCompactSet_iff_isCompact`.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.isStandardInterference_interferenceMap`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.fixedPoint_unique`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.fixedPoint_mono_of_rate_le`.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.implicitLoad`, `implicitLoad_def`,
  `implicitLoad_pos`, `implicitLoad_spec`, `implicitLoad_eq_of_fix`, `implicitLoad_mono`,
  `implicitLoad_le_one_of_mem_feasibleRateRegion`, `implicitLoad_mem_feasibleLoadSet`.
- `Papers.arxiv_2103_11467.LoadCouplingNetwork.continuousOn_loadMap`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isBoundedSet_feasibleRateRegion`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isBounded_feasibleRateRegion`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isClosed_feasibleRateRegion`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isCompact_feasibleRateRegion`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isSeqCompactSet_feasibleRateRegion`,
  `Papers.arxiv_2103_11467.LoadCouplingNetwork.isCompact_feasibleLoadSet`.
- `Papers.arxiv_2103_11467.exists_nonempty_feasibleRateRegion_fin2`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section II:
  - `\label{def:boundedness_closedness_compactness}`: `isBoundedSet_iff_isBounded`,
    `isSeqClosedSet_iff_isClosed`, `isSeqCompactSet_iff_isCompact`.
  - `\label{rem:compactness}`: Heine–Borel equivalence used in `isCompact_feasibleRateRegion`.
- Section III-A:
  - Standard interference property of `\Gamma_{\mathbf{r}}`:
    `LoadCouplingNetwork.isStandardInterference_interferenceMap`.
  - `\label{fact:fixed_point}` (Fact 3): `LoadCouplingNetwork.fixedPoint_unique`.
  - `\label{proposition:one}` (Fact 4): `LoadCouplingNetwork.fixedPoint_mono_of_rate_le`,
    `LoadCouplingNetwork.implicitLoad_mono`.
- Section IV:
  - `\label{lemma:one}` (Lemma 1): `LoadCouplingNetwork.isBoundedSet_feasibleRateRegion`,
    `LoadCouplingNetwork.isBounded_feasibleRateRegion`.
  - `\label{theorem:one}` (Theorem 1): `LoadCouplingNetwork.isClosed_feasibleRateRegion`,
    `LoadCouplingNetwork.isCompact_feasibleRateRegion`,
    `LoadCouplingNetwork.isSeqCompactSet_feasibleRateRegion`,
    `LoadCouplingNetwork.isCompact_feasibleLoadSet`.
- Section V:
  - Implicit rate-to-load map
    `\mathbf{f}^{\mathrm{imp}} : \widetilde{\mathcal{R}} \to \mathbb{R}^M`:
    `LoadCouplingNetwork.implicitLoad` and its specification lemmas.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2103_11467

/-! ### Topological Equivalences for Boundedness, Closedness, and Compactness -/

/-- Norm-boundedness `IsBoundedSet K` is equivalent to `Bornology.IsBounded K` in any normed
additive commutative group. -/
theorem isBoundedSet_iff_isBounded {S : Type*} [NormedAddCommGroup S] {K : Set S} :
    IsBoundedSet K ↔ Bornology.IsBounded K := by
  rw [isBoundedSet_def, isBounded_iff_forall_norm_le]
  exact ⟨fun ⟨L, _, hL⟩ ↦ ⟨L, hL⟩,
    fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩⟩

/-- Sequential closedness `IsSeqClosedSet K` is equivalent to topological closedness `IsClosed K`
in any first-countable topological space. -/
theorem isSeqClosedSet_iff_isClosed {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    {K : Set S} :
    IsSeqClosedSet K ↔ IsClosed K := by
  rw [isSeqClosedSet_def, ← isSeqClosed_iff_isClosed]
  exact ⟨fun h u l hu hl ↦ h u hu l hl, fun h u hu l hl ↦ h hu hl⟩

/-- Sequential compactness `IsSeqCompactSet K` is equivalent to topological compactness
`IsCompact K` in any metric space. -/
theorem isSeqCompactSet_iff_isCompact {S : Type*} [MetricSpace S] {K : Set S} :
    IsSeqCompactSet K ↔ IsCompact K := by
  rw [isSeqCompactSet_def, isCompact_iff_isSeqCompact]
  exact ⟨fun h u hu ↦ h u hu, fun h u hu ↦ h hu⟩

/-! ### Standard Interference Property and Fixed-Point Monotonicity -/

private lemma log_one_add_lt_mul_log_one_add_div {u c : ℝ} (hu : 0 < u) (hc : 1 < c) :
    Real.log (1 + u) < c * Real.log (1 + u / c) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hdiv_pos : 0 < u / c := div_pos hu hc_pos
  have h1_pos : 0 < 1 + u := by linarith
  have h2_pos : 0 < 1 + u / c := by linarith
  have hbern : 1 + c * (u / c) < (1 + u / c) ^ c :=
    one_add_mul_self_lt_rpow_one_add (by linarith) hdiv_pos.ne' hc
  rw [mul_div_cancel₀ _ hc_pos.ne'] at hbern
  have hlog := Real.log_lt_log h1_pos hbern
  rwa [Real.log_rpow h2_pos] at hlog

private lemma logb_two_one_add_lt_mul_logb_two_one_add_div {u c : ℝ} (hu : 0 < u) (hc : 1 < c) :
    Real.logb 2 (1 + u) < c * Real.logb 2 (1 + u / c) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [Real.logb]
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (log_one_add_lt_mul_log_one_add_div hu hc) hlog2

private lemma isCompact_Icc_pi {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (Set.Icc a b) := by
  have heq : Set.Icc a b = Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi (fun _ ↦ isCompact_Icc)

namespace LoadCouplingNetwork

variable {M N : ℕ} (net : LoadCouplingNetwork M N)

/-- The SINR `net.sinr rho i j` is antitone in `rho` on the nonnegative orthant. -/
theorem sinr_anti_of_nonneg {rho₁ rho₂ : Fin M → ℝ} (hrho₂ : ∀ k, 0 ≤ rho₂ k)
    (hle : rho₂ ≤ rho₁) (i : Fin M) (j : Fin N) :
    net.sinr rho₁ i j ≤ net.sinr rho₂ i j := by
  rw [sinr_def, sinr_def]
  have hsum₂ : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₂ k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho₂ k)
  have hsum_le :
      ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₂ k ≤
        ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₁ k :=
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hle k)
        (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le)
  have hden₂ : 0 < (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho₂ k) + net.noise :=
    add_pos_of_nonneg_of_pos hsum₂ net.noise_pos
  exact div_le_div_of_nonneg_left
    (mul_nonneg (net.power_pos i).le (net.gain_pos i j).le) hden₂ (by linarith)

/-- Uniform upper bound `net.sinr rho i j ≤ net.power i * net.gain i j / net.noise` on the
nonnegative orthant, attained when all other cells have zero load. -/
theorem sinr_le_of_nonneg {rho : Fin M → ℝ} (hrho : ∀ k, 0 ≤ rho k) (i : Fin M) (j : Fin N) :
    net.sinr rho i j ≤ (net.power i * net.gain i j) / net.noise := by
  rw [sinr_def]
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho k)
  exact div_le_div_of_nonneg_left
    (mul_nonneg (net.power_pos i).le (net.gain_pos i j).le) net.noise_pos (by linarith)

private lemma sinr_div_lt_smul {rho : Fin M → ℝ} (hrho : ∀ k, 0 ≤ rho k) {c : ℝ} (hc : 1 < c)
    (i : Fin M) (j : Fin N) :
    net.sinr rho i j / c < net.sinr (c • rho) i j := by
  rw [sinr_def, sinr_def, div_div]
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hnum_pos : 0 < net.power i * net.gain i j := mul_pos (net.power_pos i) (net.gain_pos i j)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho k)
  have hsum_smul :
      ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * (c • rho) k =
        c * ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum_smul]
  have hden_pos :
      0 < c * (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise := by
    nlinarith [net.noise_pos]
  have hden_lt :
      c * (∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise <
        ((∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k) + net.noise) * c := by
    nlinarith [net.noise_pos]
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

/-- For every strictly positive rate vector `r`, the cell-load interference mapping
`net.interferenceMap r` is a standard interference function in the sense of Yates. -/
theorem isStandardInterference_interferenceMap [NeZero M] {r : Fin N → ℝ}
    (hr : ∀ j, 0 < r j) :
    Optimization.IsStandardInterference (net.interferenceMap r) where
  pos rho hrho i := by
    rw [interferenceMap_apply, loadMap_def]
    have hRB : 0 < (net.numBlocks : ℝ) * net.bandwidth :=
      mul_pos (Nat.cast_pos.mpr net.numBlocks_pos) net.bandwidth_pos
    refine mul_pos (one_div_pos.mpr hRB) ?_
    refine Finset.sum_pos (fun j _ ↦ ?_) (net.usersOf_nonempty i)
    have hsinr : 0 < net.sinr rho i j := net.sinr_pos hrho i j
    have hlog : 0 < Real.logb 2 (1 + net.sinr rho i j) :=
      Real.logb_pos one_lt_two (by linarith)
    exact div_pos (hr j) hlog
  mono rho₁ rho₂ hrho₂ hle i := by
    rw [interferenceMap_apply, interferenceMap_apply, loadMap_def, loadMap_def]
    have hRB : 0 ≤ 1 / ((net.numBlocks : ℝ) * net.bandwidth) := by
      have hpos : 0 < (net.numBlocks : ℝ) * net.bandwidth :=
        mul_pos (Nat.cast_pos.mpr net.numBlocks_pos) net.bandwidth_pos
      exact one_div_nonneg.mpr hpos.le
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hRB
    have hrho₁ : ∀ k, 0 ≤ rho₁ k := fun k ↦ le_trans (hrho₂ k) (hle k)
    have hsinr₁ : 0 < net.sinr rho₁ i j := net.sinr_pos hrho₁ i j
    have hsinr_le : net.sinr rho₁ i j ≤ net.sinr rho₂ i j :=
      net.sinr_anti_of_nonneg hrho₂ hle i j
    have hlog₁ : 0 < Real.logb 2 (1 + net.sinr rho₁ i j) :=
      Real.logb_pos one_lt_two (by linarith)
    have hlog_le :
        Real.logb 2 (1 + net.sinr rho₁ i j) ≤ Real.logb 2 (1 + net.sinr rho₂ i j) := by
      simp only [Real.logb]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) (by linarith)) (Real.log_pos one_lt_two).le
    exact div_le_div_of_nonneg_left (hr j).le hlog₁ hlog_le
  scalable rho c hrho hc i := by
    rw [interferenceMap_apply, interferenceMap_apply, loadMap_def, loadMap_def]
    have hc_pos : 0 < c := zero_lt_one.trans hc
    have hcq : ∀ k, 0 ≤ (c • rho) k := fun k ↦ mul_nonneg hc_pos.le (hrho k)
    have hRB : 0 < 1 / ((net.numBlocks : ℝ) * net.bandwidth) :=
      one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr net.numBlocks_pos) net.bandwidth_pos)
    have hsum_lt :
        ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr (c • rho) i j) <
          c * ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty (net.usersOf_nonempty i) fun j _ ↦ ?_
      have hu : 0 < net.sinr rho i j := net.sinr_pos hrho i j
      have hsc : net.sinr rho i j / c < net.sinr (c • rho) i j :=
        net.sinr_div_lt_smul hrho hc i j
      have hsinr_c : 0 < net.sinr (c • rho) i j := net.sinr_pos hcq i j
      have hlog₁ : 0 < Real.logb 2 (1 + net.sinr rho i j) :=
        Real.logb_pos one_lt_two (by linarith)
      have hlog₂ : 0 < Real.logb 2 (1 + net.sinr (c • rho) i j) :=
        Real.logb_pos one_lt_two (by linarith)
      have hlog_step₁ :
          Real.logb 2 (1 + net.sinr rho i j) <
            c * Real.logb 2 (1 + net.sinr rho i j / c) :=
        logb_two_one_add_lt_mul_logb_two_one_add_div hu hc
      have hlog_step₂ :
          Real.logb 2 (1 + net.sinr rho i j / c) <
            Real.logb 2 (1 + net.sinr (c • rho) i j) := by
        simp only [Real.logb]
        exact div_lt_div_of_pos_right
          (Real.log_lt_log (by positivity) (by linarith)) (Real.log_pos one_lt_two)
      have hlog_lt :
          Real.logb 2 (1 + net.sinr rho i j) <
            c * Real.logb 2 (1 + net.sinr (c • rho) i j) :=
        hlog_step₁.trans (mul_lt_mul_of_pos_left hlog_step₂ hc_pos)
      rw [← mul_div_assoc, div_lt_div_iff₀ hlog₂ hlog₁]
      nlinarith [hr j]
    calc
      (1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
          ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr (c • rho) i j)
        < (1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
            (c * ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j)) :=
        mul_lt_mul_of_pos_left hsum_lt hRB
      _ = c * ((1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
            ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr rho i j)) := by
        ring

/-- Monotonicity of `net.interferenceMap r rho` with respect to the rate vector `r` for fixed
nonnegative load `rho`. -/
theorem interferenceMap_mono_rate {r₁ r₂ : Fin N → ℝ} (hr : r₁ ≤ r₂)
    {rho : Fin M → ℝ} (hrho : ∀ i, 0 ≤ rho i) :
    net.interferenceMap r₁ rho ≤ net.interferenceMap r₂ rho := by
  intro i
  rw [interferenceMap_apply, interferenceMap_apply, loadMap_def, loadMap_def]
  have hRB : 0 ≤ 1 / ((net.numBlocks : ℝ) * net.bandwidth) :=
    one_div_nonneg.mpr
      (mul_pos (Nat.cast_pos.mpr net.numBlocks_pos) net.bandwidth_pos).le
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hRB
  have hlog : 0 < Real.logb 2 (1 + net.sinr rho i j) :=
    Real.logb_pos one_lt_two (by linarith [net.sinr_pos hrho i j])
  exact div_le_div_of_nonneg_right (hr j) hlog.le

/-- For any strictly positive user rate vector `r`, the fixed-point equation
`net.interferenceMap r rho = rho` admits at most one nonnegative solution `rho`. -/
theorem fixedPoint_unique {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    {rho₁ rho₂ : Fin M → ℝ} (hrho₁ : ∀ i, 0 ≤ rho₁ i) (hrho₂ : ∀ i, 0 ≤ rho₂ i)
    (hfix₁ : net.interferenceMap r rho₁ = rho₁)
    (hfix₂ : net.interferenceMap r rho₂ = rho₂) :
    rho₁ = rho₂ := by
  rcases eq_or_ne M 0 with rfl | hM
  · ext i
    exact i.elim0
  · have : NeZero M := ⟨hM⟩
    exact (net.isStandardInterference_interferenceMap hr).fixedPoint_unique
      hrho₁ hrho₂ hfix₁ hfix₂

/-- Rate monotonicity of fixed points: if `0 < r₁ ≤ r₂` and `rho₁`, `rho₂` are nonnegative
fixed points of `net.interferenceMap r₁` and `net.interferenceMap r₂` respectively, then
`rho₁ ≤ rho₂`. -/
theorem fixedPoint_mono_of_rate_le {r₁ r₂ : Fin N → ℝ} (hr₁ : ∀ j, 0 < r₁ j) (hr : r₁ ≤ r₂)
    {rho₁ rho₂ : Fin M → ℝ} (hrho₁ : ∀ i, 0 ≤ rho₁ i) (hrho₂ : ∀ i, 0 ≤ rho₂ i)
    (hfix₁ : net.interferenceMap r₁ rho₁ = rho₁)
    (hfix₂ : net.interferenceMap r₂ rho₂ = rho₂) :
    rho₁ ≤ rho₂ := by
  rcases eq_or_ne M 0 with rfl | hM
  · intro i
    exact i.elim0
  · have : NeZero M := ⟨hM⟩
    have hD₁ := net.isStandardInterference_interferenceMap hr₁
    have hsub : net.interferenceMap r₁ rho₂ ≤ rho₂ := by
      calc
        net.interferenceMap r₁ rho₂ ≤ net.interferenceMap r₂ rho₂ :=
          net.interferenceMap_mono_rate hr hrho₂
        _ = rho₂ := hfix₂
    obtain ⟨qStar, hqStar_pos, hqStar_fix, hqStar_min⟩ :=
      hD₁.exists_fixedPoint_le_of_subinvariant ⟨rho₂, hrho₂, hsub⟩
    have hq_eq : qStar = rho₁ :=
      net.fixedPoint_unique hr₁ (fun i ↦ (hqStar_pos i).le) hrho₁ hqStar_fix hfix₁
    exact hq_eq ▸ hqStar_min rho₂ hrho₂ hsub

/-! ### Implicit Rate-to-Load Mapping on the Solvable Rate Region -/

private lemma mem_solvableRateRegion_iff {r : Fin N → ℝ} :
    r ∈ net.solvableRateRegion ↔
      (∀ j, 0 < r j) ∧ ∃ rho : Fin M → ℝ, (∀ i, 0 < rho i) ∧ net.interferenceMap r rho = rho := by
  rw [solvableRateRegion_def]
  rfl

/-- The implicit cell-load mapping `f^imp` assigning to each solvable rate vector
`r ∈ net.solvableRateRegion` its unique positive cell-load fixed point, and `0` outside
`net.solvableRateRegion`. -/
noncomputable def implicitLoad (r : Fin N → ℝ) : Fin M → ℝ :=
  let _ := Classical.propDecidable (r ∈ net.solvableRateRegion)
  if hr : r ∈ net.solvableRateRegion then
    (net.mem_solvableRateRegion_iff.mp hr).2.choose
  else
    0

/-- Definitional characterization of `LoadCouplingNetwork.implicitLoad` off the solvable rate
region. -/
theorem implicitLoad_eq_zero_of_notMem {r : Fin N → ℝ} (hr : r ∉ net.solvableRateRegion) :
    net.implicitLoad r = 0 := by
  dsimp only [implicitLoad]
  split_ifs
  rfl

/-- Strictly positive coordinates of `net.implicitLoad r` for every `r ∈ net.solvableRateRegion`. -/
theorem implicitLoad_pos {r : Fin N → ℝ} (hr : r ∈ net.solvableRateRegion) (i : Fin M) :
    0 < net.implicitLoad r i := by
  dsimp only [implicitLoad]
  split_ifs
  exact (net.mem_solvableRateRegion_iff.mp hr).2.choose_spec.1 i

/-- Fixed-point identity `net.interferenceMap r (net.implicitLoad r) = net.implicitLoad r` on
`net.solvableRateRegion`. -/
theorem implicitLoad_spec {r : Fin N → ℝ} (hr : r ∈ net.solvableRateRegion) :
    net.interferenceMap r (net.implicitLoad r) = net.implicitLoad r := by
  dsimp only [implicitLoad]
  split_ifs
  exact (net.mem_solvableRateRegion_iff.mp hr).2.choose_spec.2

/-- Uniqueness characterization of `net.implicitLoad r`: any nonnegative fixed point `rho` of
`net.interferenceMap r` (for positive `r`) coincides with `net.implicitLoad r`. -/
theorem implicitLoad_eq_of_fix {r : Fin N → ℝ} (hr : ∀ j, 0 < r j)
    {rho : Fin M → ℝ} (hrho : ∀ i, 0 ≤ rho i)
    (hfix : net.interferenceMap r rho = rho) :
    net.implicitLoad r = rho := by
  have hrho_pos : ∀ i, 0 < rho i := by
    intro i
    have : NeZero M := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    have hpos := (net.isStandardInterference_interferenceMap hr).pos rho hrho i
    rwa [hfix] at hpos
  have hmem : r ∈ net.solvableRateRegion :=
    net.mem_solvableRateRegion_iff.mpr ⟨hr, rho, hrho_pos, hfix⟩
  exact net.fixedPoint_unique hr
    (fun i ↦ (net.implicitLoad_pos hmem i).le) hrho (net.implicitLoad_spec hmem) hfix

/-- Definitional summary of `net.implicitLoad`: it equals the unique positive fixed point on
`net.solvableRateRegion` and `0` elsewhere. -/
theorem implicitLoad_def (r : Fin N → ℝ) :
    (r ∈ net.solvableRateRegion →
      (∀ i, 0 < net.implicitLoad r i) ∧
        net.interferenceMap r (net.implicitLoad r) = net.implicitLoad r) ∧
    (r ∉ net.solvableRateRegion → net.implicitLoad r = 0) :=
  ⟨fun hr ↦ ⟨net.implicitLoad_pos hr, net.implicitLoad_spec hr⟩,
    net.implicitLoad_eq_zero_of_notMem⟩

/-- Monotonicity of `net.implicitLoad` on `net.solvableRateRegion`. -/
theorem implicitLoad_mono {r₁ r₂ : Fin N → ℝ}
    (hr₁ : r₁ ∈ net.solvableRateRegion) (hr₂ : r₂ ∈ net.solvableRateRegion) (hle : r₁ ≤ r₂) :
    net.implicitLoad r₁ ≤ net.implicitLoad r₂ := by
  have hr₁_pos : ∀ j, 0 < r₁ j := (net.mem_solvableRateRegion_iff.mp hr₁).1
  exact net.fixedPoint_mono_of_rate_le hr₁_pos hle
    (fun i ↦ (net.implicitLoad_pos hr₁ i).le)
    (fun i ↦ (net.implicitLoad_pos hr₂ i).le)
    (net.implicitLoad_spec hr₁)
    (net.implicitLoad_spec hr₂)

/-- `net.implicitLoad` is componentwise monotone on `net.solvableRateRegion`. -/
theorem isMonotoneOnSet_solvableRateRegion_implicitLoad :
    IsMonotoneOnSet net.solvableRateRegion net.implicitLoad := by
  rw [isMonotoneOnSet_def]
  intro r₁ hr₁ r₂ hr₂ hle
  exact net.implicitLoad_mono hr₁ hr₂ hle

/-- `net.implicitLoad` is componentwise monotone on `net.feasibleRateRegion`. -/
theorem isMonotoneOnSet_feasibleRateRegion_implicitLoad :
    IsMonotoneOnSet net.feasibleRateRegion net.implicitLoad := by
  rw [isMonotoneOnSet_def]
  intro r₁ hr₁ r₂ hr₂ hle
  exact net.implicitLoad_mono
    (net.feasibleRateRegion_subset_solvableRateRegion hr₁)
    (net.feasibleRateRegion_subset_solvableRateRegion hr₂) hle

/-- Lower bound `net.rhoMin ≤ net.implicitLoad r` for every `r ∈ net.feasibleRateRegion`. -/
theorem rhoMin_le_implicitLoad_of_mem_feasibleRateRegion {r : Fin N → ℝ}
    (hr : r ∈ net.feasibleRateRegion) :
    net.rhoMin ≤ net.implicitLoad r := by
  have hr' := hr
  rw [feasibleRateRegion_def] at hr'
  rcases hr' with ⟨hr_pos, _, rho, hrho_pos, hfix, hrho_min, _⟩
  have heq := net.implicitLoad_eq_of_fix hr_pos (fun i ↦ (hrho_pos i).le) hfix
  rwa [heq]

/-- Resource capacity bound `net.implicitLoad r i ≤ 1` for every `r ∈ net.feasibleRateRegion`. -/
theorem implicitLoad_le_one_of_mem_feasibleRateRegion {r : Fin N → ℝ}
    (hr : r ∈ net.feasibleRateRegion) (i : Fin M) :
    net.implicitLoad r i ≤ 1 := by
  have hr' := hr
  rw [feasibleRateRegion_def] at hr'
  rcases hr' with ⟨hr_pos, _, rho, hrho_pos, hfix, _, hrho_le⟩
  have heq := net.implicitLoad_eq_of_fix hr_pos (fun i' ↦ (hrho_pos i').le) hfix
  rw [heq]
  exact hrho_le i

/-- For every feasible rate vector `r ∈ net.feasibleRateRegion`, its implicit cell load
`net.implicitLoad r` belongs to `net.feasibleLoadSet`. -/
theorem implicitLoad_mem_feasibleLoadSet {r : Fin N → ℝ} (hr : r ∈ net.feasibleRateRegion) :
    net.implicitLoad r ∈ net.feasibleLoadSet := by
  have hsolv : r ∈ net.solvableRateRegion := net.feasibleRateRegion_subset_solvableRateRegion hr
  rw [feasibleLoadSet_def]
  exact ⟨net.implicitLoad_pos hsolv, r, hr,
    net.rhoMin_le_implicitLoad_of_mem_feasibleRateRegion hr,
    net.implicitLoad_spec hsolv,
    net.implicitLoad_le_one_of_mem_feasibleRateRegion hr⟩

/-- The feasible cell-load set `net.feasibleLoadSet` is the exact image of
`net.feasibleRateRegion` under `net.implicitLoad`. -/
theorem feasibleLoadSet_eq_image_implicitLoad :
    net.feasibleLoadSet = net.implicitLoad '' net.feasibleRateRegion := by
  ext rho
  constructor
  · intro hrho
    rw [feasibleLoadSet_def] at hrho
    rcases hrho with ⟨hrho_pos, r, hr, _, hfix, _⟩
    have hr_pos : ∀ j, 0 < r j := by
      rw [feasibleRateRegion_def] at hr
      exact hr.1
    exact ⟨r, hr, net.implicitLoad_eq_of_fix hr_pos (fun i ↦ (hrho_pos i).le) hfix⟩
  · rintro ⟨r, hr, rfl⟩
    exact net.implicitLoad_mem_feasibleLoadSet hr

/-! ### Continuity of `loadMap`, Boundedness, and Compactness of the Feasible Region -/

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ j ∈ s, ContinuousOn (f j) t) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : ℝ)) t)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of `(rho, r) ↦ net.loadMap rho r` on the domain
`{rho | ∀ i, 0 ≤ rho i} ×ˢ {r | ∀ j, 0 < r j}`. -/
theorem continuousOn_loadMap :
    ContinuousOn (fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ net.loadMap p.1 p.2)
      ({rho | ∀ i, 0 ≤ rho i} ×ˢ {r | ∀ j, 0 < r j}) := by
  rw [continuousOn_pi]
  intro i
  simp only [loadMap_def]
  refine ContinuousOn.mul continuousOn_const ?_
  refine continuousOn_finset_sum_real (net.usersOf i) fun j _ ↦ ?_
  have hsinr_cont :
      ContinuousOn (fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ net.sinr p.1 i j)
        ({rho | ∀ i, 0 ≤ rho i} ×ˢ {r | ∀ j, 0 < r j}) := by
    simp only [sinr_def]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · refine ContinuousOn.add ?_ continuousOn_const
      refine continuousOn_finset_sum_real (Finset.univ.erase i) fun k _ ↦ ?_
      exact Continuous.continuousOn
        (continuous_const.mul ((continuous_apply k).comp continuous_fst))
    · rintro ⟨rho, r⟩ ⟨hrho, _⟩
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, net.power k * net.gain k j * rho k :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (net.power_pos k).le (net.gain_pos k j).le) (hrho k)
      linarith [net.noise_pos]
  have hlog_cont :
      ContinuousOn (fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ Real.logb 2 (1 + net.sinr p.1 i j))
        ({rho | ∀ i, 0 ≤ rho i} ×ˢ {r | ∀ j, 0 < r j}) := by
    simp only [Real.logb]
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ (Real.log_pos one_lt_two).ne')
    refine Real.continuousOn_log.comp (continuousOn_const.add hsinr_cont) ?_
    rintro ⟨rho, r⟩ ⟨hrho, _⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [net.sinr_pos hrho i j]
  refine ContinuousOn.div ((continuous_apply j).comp continuous_snd).continuousOn hlog_cont ?_
  rintro ⟨rho, r⟩ ⟨hrho, _⟩
  exact (Real.logb_pos one_lt_two (by linarith [net.sinr_pos hrho i j])).ne'

/-- Explicit per-user rate upper bound for any feasible rate vector `r ∈ net.feasibleRateRegion`
served by base station `i` (`j ∈ net.usersOf i`). -/
theorem rate_le_of_mem_feasibleRateRegion {r : Fin N → ℝ} (hr : r ∈ net.feasibleRateRegion)
    {i : Fin M} {j : Fin N} (hij : j ∈ net.usersOf i) :
    r j ≤ (net.numBlocks : ℝ) * net.bandwidth *
      Real.logb 2 (1 + (net.power i * net.gain i j) / net.noise) := by
  rw [feasibleRateRegion_def] at hr
  rcases hr with ⟨hr_pos, _, rho, hrho_pos, hfix, _, hrho_le⟩
  have hrho_nonneg : ∀ k, 0 ≤ rho k := fun k ↦ (hrho_pos k).le
  have hRB_pos : 0 < (net.numBlocks : ℝ) * net.bandwidth :=
    mul_pos (Nat.cast_pos.mpr net.numBlocks_pos) net.bandwidth_pos
  have hload_le : net.loadMap rho r i ≤ 1 := by
    have hfix_i := congr_fun hfix i
    rw [interferenceMap_apply] at hfix_i
    linarith [hrho_le i]
  rw [loadMap_def] at hload_le
  have hterm_le_sum :
      r j / Real.logb 2 (1 + net.sinr rho i j) ≤
        ∑ j' ∈ net.usersOf i, r j' / Real.logb 2 (1 + net.sinr rho i j') := by
    refine Finset.single_le_sum
      (f := fun j' ↦ r j' / Real.logb 2 (1 + net.sinr rho i j')) (fun j' _ ↦ ?_) hij
    exact div_nonneg (hr_pos j').le
      (Real.logb_pos one_lt_two (by linarith [net.sinr_pos hrho_nonneg i j'])).le
  have hsum_le :
      ∑ j' ∈ net.usersOf i, r j' / Real.logb 2 (1 + net.sinr rho i j') ≤
        (net.numBlocks : ℝ) * net.bandwidth := by
    have hmul := mul_le_mul_of_nonneg_left hload_le hRB_pos.le
    have hcancel :
        ((net.numBlocks : ℝ) * net.bandwidth) *
          ((1 / ((net.numBlocks : ℝ) * net.bandwidth)) *
            ∑ j' ∈ net.usersOf i, r j' / Real.logb 2 (1 + net.sinr rho i j')) =
          ∑ j' ∈ net.usersOf i, r j' / Real.logb 2 (1 + net.sinr rho i j') := by
      rw [← mul_assoc, mul_one_div_cancel hRB_pos.ne', one_mul]
    linarith
  have hlog_pos : 0 < Real.logb 2 (1 + net.sinr rho i j) :=
    Real.logb_pos one_lt_two (by linarith [net.sinr_pos hrho_nonneg i j])
  have hr_le_sinr :
      r j ≤ (net.numBlocks : ℝ) * net.bandwidth * Real.logb 2 (1 + net.sinr rho i j) :=
    (div_le_iff₀ hlog_pos).mp (hterm_le_sum.trans hsum_le)
  have hsinr_ub : net.sinr rho i j ≤ (net.power i * net.gain i j) / net.noise :=
    net.sinr_le_of_nonneg hrho_nonneg i j
  have hlog_ub :
      Real.logb 2 (1 + net.sinr rho i j) ≤
        Real.logb 2 (1 + (net.power i * net.gain i j) / net.noise) := by
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith [net.sinr_pos hrho_nonneg i j]) (by linarith))
      (Real.log_pos one_lt_two).le
  exact hr_le_sinr.trans (mul_le_mul_of_nonneg_left hlog_ub hRB_pos.le)

/-- Boundedness (`Bornology.IsBounded`) of the feasible rate region `net.feasibleRateRegion`. -/
theorem isBounded_feasibleRateRegion :
    Bornology.IsBounded net.feasibleRateRegion := by
  let rMax : Fin N → ℝ := fun j ↦
    let i := (net.user_served j).choose
    (net.numBlocks : ℝ) * net.bandwidth *
      Real.logb 2 (1 + (net.power i * net.gain i j) / net.noise)
  refine (isCompact_Icc_pi net.rMin rMax).isBounded.subset ?_
  intro r hr
  refine ⟨?_, fun j ↦ net.rate_le_of_mem_feasibleRateRegion hr (net.user_served j).choose_spec⟩
  rw [feasibleRateRegion_def] at hr
  exact hr.2.1

/-- Norm-boundedness (`IsBoundedSet`) of the feasible rate region `net.feasibleRateRegion`. -/
theorem isBoundedSet_feasibleRateRegion :
    IsBoundedSet net.feasibleRateRegion :=
  isBoundedSet_iff_isBounded.mpr net.isBounded_feasibleRateRegion

private lemma interferenceMap_eq_of_tendsto {rhoSeq : ℕ → Fin M → ℝ} {rSeq : ℕ → Fin N → ℝ}
    {rhoBar : Fin M → ℝ} {rBar : Fin N → ℝ}
    (hrho_seq : ∀ n i, 0 ≤ rhoSeq n i) (hr_seq : ∀ n j, 0 < rSeq n j)
    (hrho_bar : ∀ i, 0 ≤ rhoBar i) (hr_bar : ∀ j, 0 < rBar j)
    (hrho_tendsto : Tendsto rhoSeq atTop (𝓝 rhoBar))
    (hr_tendsto : Tendsto rSeq atTop (𝓝 rBar))
    (hfix : ∀ n, net.interferenceMap (rSeq n) (rhoSeq n) = rhoSeq n) :
    net.interferenceMap rBar rhoBar = rhoBar := by
  have hcont_at :
      ContinuousWithinAt (fun p : (Fin M → ℝ) × (Fin N → ℝ) ↦ net.loadMap p.1 p.2)
        ({rho | ∀ i, 0 ≤ rho i} ×ˢ {r | ∀ j, 0 < r j}) (rhoBar, rBar) :=
    net.continuousOn_loadMap (rhoBar, rBar) ⟨hrho_bar, hr_bar⟩
  have hload_tendsto :
      Tendsto (fun n ↦ net.loadMap (rhoSeq n) (rSeq n)) atTop (𝓝 (net.loadMap rhoBar rBar)) :=
    hcont_at.tendsto.comp (tendsto_inf.mpr ⟨hrho_tendsto.prodMk_nhds hr_tendsto,
      tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ ⟨hrho_seq n, hr_seq n⟩)⟩)
  have hload_eq_seq : (fun n ↦ net.loadMap (rhoSeq n) (rSeq n)) = rhoSeq := by
    ext n i
    have h := congr_fun (hfix n) i
    rwa [net.interferenceMap_apply] at h
  rw [hload_eq_seq] at hload_tendsto
  rw [net.interferenceMap_def]
  exact tendsto_nhds_unique hload_tendsto hrho_tendsto

/-- Topological closedness of the feasible rate region `net.feasibleRateRegion`. -/
theorem isClosed_feasibleRateRegion :
    IsClosed net.feasibleRateRegion := by
  rw [← isSeqClosedSet_iff_isClosed, isSeqClosedSet_def]
  intro rSeq hrSeq rBar hrTendsto
  have hrBar_ge : net.rMin ≤ rBar := fun j ↦
    ge_of_tendsto' ((tendsto_pi_nhds.mp hrTendsto) j) fun n ↦ by
      have hn := hrSeq n; rw [feasibleRateRegion_def] at hn; exact hn.2.1 j
  have hrBar_pos : ∀ j, 0 < rBar j := fun j ↦ lt_of_lt_of_le (net.rMin_pos j) (hrBar_ge j)
  have hex_rho : ∀ n, ∃ rho : Fin M → ℝ,
      (∀ i, 0 < rho i) ∧ net.interferenceMap (rSeq n) rho = rho ∧
        net.rhoMin ≤ rho ∧ ∀ i, rho i ≤ 1 := fun n ↦ by
    have hn := hrSeq n; rw [feasibleRateRegion_def] at hn; exact hn.2.2
  choose rhoSeq hrho_pos hrho_fix hrho_min hrho_le_one using hex_rho
  obtain ⟨rhoBar, ⟨hrhoBar_min, hrhoBar_le_one⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_Icc_pi net.rhoMin (1 : Fin M → ℝ)).isSeqCompact
      (fun n ↦ ⟨hrho_min n, hrho_le_one n⟩)
  have hrhoBar_pos : ∀ i, 0 < rhoBar i :=
    fun i ↦ lt_of_lt_of_le (net.rhoMin_pos i) (hrhoBar_min i)
  have hfix_bar : net.interferenceMap rBar rhoBar = rhoBar :=
    net.interferenceMap_eq_of_tendsto
      (fun n i ↦ (hrho_pos (φ n) i).le)
      (fun n ↦ by have hn := hrSeq (φ n); rw [feasibleRateRegion_def] at hn; exact hn.1)
      (fun i ↦ (hrhoBar_pos i).le) hrBar_pos hφ_tendsto
      (hrTendsto.comp hφ_mono.tendsto_atTop) (fun n ↦ hrho_fix (φ n))
  rw [feasibleRateRegion_def]
  exact ⟨hrBar_pos, hrBar_ge, rhoBar, hrhoBar_pos, hfix_bar, hrhoBar_min, hrhoBar_le_one⟩

/-- Compactness of the feasible rate region `net.feasibleRateRegion` via Heine–Borel. -/
theorem isCompact_feasibleRateRegion :
    IsCompact net.feasibleRateRegion :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨net.isClosed_feasibleRateRegion, net.isBounded_feasibleRateRegion⟩

/-- Sequential compactness `IsSeqCompactSet` of the feasible rate region
`net.feasibleRateRegion`. -/
theorem isSeqCompactSet_feasibleRateRegion :
    IsSeqCompactSet net.feasibleRateRegion :=
  isSeqCompactSet_iff_isCompact.mpr net.isCompact_feasibleRateRegion

/-- Boundedness (`Bornology.IsBounded`) of the feasible cell-load set `net.feasibleLoadSet`. -/
theorem isBounded_feasibleLoadSet :
    Bornology.IsBounded net.feasibleLoadSet := by
  refine (isCompact_Icc_pi net.rhoMin (1 : Fin M → ℝ)).isBounded.subset ?_
  intro rho hrho
  rw [feasibleLoadSet_def] at hrho
  rcases hrho with ⟨_, _, _, hmin, _, hle⟩
  exact ⟨hmin, hle⟩

/-- Topological closedness of the feasible cell-load set `net.feasibleLoadSet`. -/
theorem isClosed_feasibleLoadSet :
    IsClosed net.feasibleLoadSet := by
  rw [← isSeqClosedSet_iff_isClosed, isSeqClosedSet_def]
  intro rhoSeq hrhoSeq rhoBar hrhoTendsto
  have hex_r : ∀ n, ∃ r ∈ net.feasibleRateRegion,
      net.rhoMin ≤ rhoSeq n ∧ net.interferenceMap r (rhoSeq n) = rhoSeq n ∧
        ∀ i, rhoSeq n i ≤ 1 := fun n ↦ by
    have hn := hrhoSeq n; rw [feasibleLoadSet_def] at hn; exact hn.2
  choose rSeq hr_mem hrho_min hrho_fix hrho_le_one using hex_r
  obtain ⟨rBar, hrBar_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    net.isCompact_feasibleRateRegion.isSeqCompact hr_mem
  have hrhoBar_min : net.rhoMin ≤ rhoBar := fun i ↦
    ge_of_tendsto' ((tendsto_pi_nhds.mp hrhoTendsto) i) fun n ↦ hrho_min n i
  have hrhoBar_le_one : ∀ i, rhoBar i ≤ 1 := fun i ↦
    le_of_tendsto' ((tendsto_pi_nhds.mp hrhoTendsto) i) fun n ↦ hrho_le_one n i
  have hrhoBar_pos : ∀ i, 0 < rhoBar i :=
    fun i ↦ lt_of_lt_of_le (net.rhoMin_pos i) (hrhoBar_min i)
  have hrBar_pos : ∀ j, 0 < rBar j := by
    have hm := hrBar_mem; rw [feasibleRateRegion_def] at hm; exact hm.1
  have hfix_bar : net.interferenceMap rBar rhoBar = rhoBar :=
    net.interferenceMap_eq_of_tendsto
      (fun n i ↦ by have h := hrhoSeq (φ n); rw [feasibleLoadSet_def] at h; exact (h.1 i).le)
      (fun n ↦ by have h := hr_mem (φ n); rw [feasibleRateRegion_def] at h; exact h.1)
      (fun i ↦ (hrhoBar_pos i).le) hrBar_pos (hrhoTendsto.comp hφ_mono.tendsto_atTop)
      hφ_tendsto (fun n ↦ hrho_fix (φ n))
  rw [feasibleLoadSet_def]
  exact ⟨hrhoBar_pos, rBar, hrBar_mem, hrhoBar_min, hfix_bar, hrhoBar_le_one⟩

/-- Compactness of the feasible cell-load set `net.feasibleLoadSet`. -/
theorem isCompact_feasibleLoadSet :
    IsCompact net.feasibleLoadSet :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨net.isClosed_feasibleLoadSet, net.isBounded_feasibleLoadSet⟩

/-- Every `LoadCouplingNetwork` contains `net.rMin` in `net.feasibleRateRegion` (hence
`net.feasibleRateRegion` is always nonempty). -/
theorem rMin_mem_feasibleRateRegion :
    net.rMin ∈ net.feasibleRateRegion := by
  rw [feasibleRateRegion_def]
  exact ⟨net.rMin_pos, le_rfl, net.rhoMin, net.rhoMin_pos, net.interferenceMap_rMin_rhoMin,
    le_rfl, net.rhoMin_le_one⟩

/-- Nonemptiness of `net.feasibleRateRegion`. -/
theorem feasibleRateRegion_nonempty :
    net.feasibleRateRegion.Nonempty :=
  ⟨net.rMin, net.rMin_mem_feasibleRateRegion⟩

/-- Componentwise meet-closedness of `net.feasibleRateRegion`: if `r₁, r₂ ∈ net.feasibleRateRegion`,
then `r₁ ⊓ r₂ ∈ net.feasibleRateRegion`. -/
theorem inf_mem_feasibleRateRegion {r₁ r₂ : Fin N → ℝ}
    (hr₁ : r₁ ∈ net.feasibleRateRegion) (hr₂ : r₂ ∈ net.feasibleRateRegion) :
    r₁ ⊓ r₂ ∈ net.feasibleRateRegion := by
  rw [feasibleRateRegion_def] at hr₁ hr₂ ⊢
  rcases hr₁ with ⟨hr₁_pos, hr₁_min, rho₁, hrho₁_pos, hfix₁, _, hrho₁_le1⟩
  rcases hr₂ with ⟨hr₂_pos, hr₂_min, _, _, _, _, _⟩
  have hinf_pos : ∀ j, 0 < (r₁ ⊓ r₂) j := fun j ↦ lt_min (hr₁_pos j) (hr₂_pos j)
  have hinf_min : net.rMin ≤ r₁ ⊓ r₂ := le_inf hr₁_min hr₂_min
  have hinf_le₁ : r₁ ⊓ r₂ ≤ r₁ := inf_le_left
  by_cases hM : M = 0
  · subst hM
    refine ⟨hinf_pos, hinf_min, 0, fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
    ext i
    exact Fin.elim0 i
  · have : NeZero M := ⟨hM⟩
    have hD : Optimization.IsStandardInterference (net.interferenceMap (r₁ ⊓ r₂)) :=
      net.isStandardInterference_interferenceMap hinf_pos
    have hsub : net.interferenceMap (r₁ ⊓ r₂) rho₁ ≤ rho₁ := by
      calc
        net.interferenceMap (r₁ ⊓ r₂) rho₁
          ≤ net.interferenceMap r₁ rho₁ :=
            net.interferenceMap_mono_rate hinf_le₁ (fun i ↦ (hrho₁_pos i).le)
        _ = rho₁ := hfix₁
    obtain ⟨rhoStar, hrhoStar_pos, hfixStar, hminStar⟩ :=
      hD.exists_fixedPoint_le_of_subinvariant ⟨rho₁, fun i ↦ (hrho₁_pos i).le, hsub⟩
    have hrhoStar_le_rho₁ : rhoStar ≤ rho₁ :=
      hminStar rho₁ (fun i ↦ (hrho₁_pos i).le) hsub
    have hrhoMin_le : net.rhoMin ≤ rhoStar :=
      net.fixedPoint_mono_of_rate_le net.rMin_pos hinf_min
        (fun i ↦ (net.rhoMin_pos i).le) (fun i ↦ (hrhoStar_pos i).le)
        net.interferenceMap_rMin_rhoMin hfixStar
    exact ⟨hinf_pos, hinf_min, rhoStar, hrhoStar_pos, hfixStar, hrhoMin_le,
      fun i ↦ (hrhoStar_le_rho₁ i).trans (hrho₁_le1 i)⟩

end LoadCouplingNetwork

/-! ### Explicit Coupled Two-Cell Network Witness -/

/-- Explicit coupled two-cell, two-user `LoadCouplingNetwork 2 2` whose feasible rate region
`net.feasibleRateRegion` contains the full two-dimensional box `[2 / 3, 1]^2` (and hence has
nonempty interior), witnessing joint satisfiability of all network and feasibility hypotheses. -/
theorem exists_nonempty_feasibleRateRegion_fin2 :
    ∃ net : LoadCouplingNetwork 2 2,
      Set.Icc (fun _ : Fin 2 ↦ (2 / 3 : ℝ)) (fun _ : Fin 2 ↦ 1) ⊆ net.feasibleRateRegion ∧
      net.feasibleRateRegion.Nonempty := by
  let net : LoadCouplingNetwork 2 2 :=
    { power := fun _ ↦ 3 / 2
      power_pos := fun _ ↦ by norm_num
      gain := fun _ _ ↦ 1
      gain_pos := fun _ _ ↦ zero_lt_one
      noise := 1
      noise_pos := zero_lt_one
      numBlocks := 2
      numBlocks_pos := by norm_num
      bandwidth := 1
      bandwidth_pos := zero_lt_one
      usersOf := fun i ↦ {i}
      usersOf_nonempty := fun i ↦ Finset.singleton_nonempty i
      user_served := fun j ↦ ⟨j, Finset.mem_singleton_self j⟩
      rMin := fun _ ↦ 2 / 3
      rMin_pos := fun _ ↦ by norm_num
      rhoMin := fun _ ↦ 1 / 3
      rhoMin_pos := fun _ ↦ by norm_num
      rhoMin_le_one := fun _ ↦ by norm_num
      rMin_induces_rhoMin := by
        intro i
        fin_cases i
        · dsimp only
          simp only [Fin.zero_eta, Fin.isValue]
          have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
          rw [he0, Finset.sum_singleton, Finset.sum_singleton]
          rw [show (1 : ℝ) + 3 / 2 * 1 / (3 / 2 * 1 * (1 / 3) + 1) = 2 by norm_num,
            Real.logb_self_eq_one one_lt_two]
          norm_num
        · dsimp only
          simp only [Fin.mk_one, Fin.isValue]
          have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
          rw [he1, Finset.sum_singleton, Finset.sum_singleton]
          rw [show (1 : ℝ) + 3 / 2 * 1 / (3 / 2 * 1 * (1 / 3) + 1) = 2 by norm_num,
            Real.logb_self_eq_one one_lt_two]
          norm_num }
  refine ⟨net, ?_, net.feasibleRateRegion_nonempty⟩
  intro r hr
  rcases hr with ⟨hr_lo, hr_hi⟩
  have hr_pos : ∀ j, 0 < r j := fun j ↦ lt_of_lt_of_le (by norm_num) (hr_lo j)
  have hD : Optimization.IsStandardInterference (net.interferenceMap r) :=
    net.isStandardInterference_interferenceMap hr_pos
  have hlog_pos : 0 < Real.logb 2 (8 / 5) :=
    Real.logb_pos one_lt_two (by norm_num)
  have hlog_ge_one : (1 : ℝ) ≤ 2 * Real.logb 2 (8 / 5) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    simp only [Real.logb]
    rw [mul_div_assoc', one_le_div hlog2]
    have hpow : Real.log ((8 / 5 : ℝ) ^ (2 : ℕ)) = 2 * Real.log (8 / 5) := by
      rw [Real.log_pow]
      ring
    rw [← hpow]
    exact Real.log_le_log two_pos (by norm_num)
  have hsub_one : net.interferenceMap r (1 : Fin 2 → ℝ) ≤ (1 : Fin 2 → ℝ) := by
    intro i
    rw [LoadCouplingNetwork.interferenceMap_apply, LoadCouplingNetwork.loadMap_def]
    have herase : ∑ k ∈ (Finset.univ : Finset (Fin 2)).erase i,
        net.power k * net.gain k i * (1 : Fin 2 → ℝ) k = 3 / 2 := by
      fin_cases i
      · dsimp only
        simp only [Fin.zero_eta, Fin.isValue]
        have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
        rw [he0, Finset.sum_singleton]
        norm_num [net]
      · dsimp only
        simp only [Fin.mk_one, Fin.isValue]
        have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
        rw [he1, Finset.sum_singleton]
        norm_num [net]
    have hsinr_one : net.sinr (1 : Fin 2 → ℝ) i i = 3 / 5 := by
      rw [LoadCouplingNetwork.sinr_def, herase]
      norm_num [net]
    have hsum :
        ∑ j ∈ net.usersOf i, r j / Real.logb 2 (1 + net.sinr (1 : Fin 2 → ℝ) i j) =
          r i / Real.logb 2 (8 / 5) := by
      have hu : net.usersOf i = {i} := rfl
      rw [hu, Finset.sum_singleton, hsinr_one, show (1 : ℝ) + 3 / 5 = 8 / 5 by norm_num]
    rw [hsum]
    have hRB : (1 : ℝ) / ((net.numBlocks : ℝ) * net.bandwidth) = 1 / 2 := by
      norm_num [net]
    rw [hRB]
    calc
      (1 / 2 : ℝ) * (r i / Real.logb 2 (8 / 5))
        ≤ (1 / 2 : ℝ) * (1 / Real.logb 2 (8 / 5)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right (hr_hi i) hlog_pos.le
      _ = 1 / (2 * Real.logb 2 (8 / 5)) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hlog_ge_one
  obtain ⟨rhoStar, hrhoStar_pos, hrhoStar_fix, hrhoStar_min⟩ :=
    hD.exists_fixedPoint_le_of_subinvariant ⟨1, fun _ ↦ zero_le_one, hsub_one⟩
  have hrhoStar_le_one : ∀ i, rhoStar i ≤ 1 :=
    hrhoStar_min 1 (fun _ ↦ zero_le_one) hsub_one
  have hrhoMin_le : net.rhoMin ≤ rhoStar :=
    net.fixedPoint_mono_of_rate_le net.rMin_pos hr_lo
      (fun i ↦ (net.rhoMin_pos i).le) (fun i ↦ (hrhoStar_pos i).le)
      net.interferenceMap_rMin_rhoMin hrhoStar_fix
  rw [LoadCouplingNetwork.feasibleRateRegion_def]
  exact ⟨hr_pos, hr_lo, rhoStar, hrhoStar_pos, hrhoStar_fix, hrhoMin_le, hrhoStar_le_one⟩

end Papers.arxiv_2103_11467
