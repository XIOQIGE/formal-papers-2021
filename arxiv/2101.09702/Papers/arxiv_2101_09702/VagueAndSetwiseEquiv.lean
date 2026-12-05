module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Liangang Ma, "Topological description of the Borel probability space", arXiv:2101.09702 (2021),
https://arxiv.org/abs/2101.09702. Original paper copyright (c) 2021 Liangang Ma, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2101_09702.Basic
public import Papers.arxiv_2101_09702.Topologies
public import Papers.arxiv_2101_09702.ElementaryEvents

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Equivalence of Vague and Setwise Topologies and Setwise Convergence Criteria

Equivalence of the Type-I and Type-II vague topologies on locally compact Hausdorff spaces and on
normal spaces, unconditional equivalence of the Type-I and Type-II setwise topologies, the
Feinberg–Kasyanov–Zgurovsky equivalence between setwise convergence and convergence on open or
closed sets in metric spaces, and an explicit witness on `[0, 1]` separating setwise convergence
from total variation convergence for Liangang Ma's *Topological description of the Borel probability
space* (`arXiv:2101.09702`).

## Main declarations

- **Locally compact Urysohn lemma (locally compact Hausdorff spaces)**:
  `exists_continuousMap_one_tsupport_subset_of_isCompact_subset_isOpen`.
- **Vague topology equivalences (`MeasureTheory.ProbabilityMeasure`)**:
  `vagueII_eq_vagueI_of_locallyCompact_t2`, `vagueII_eq_vagueI_of_normalSpace`.
- **Setwise topology equivalence (`MeasureTheory.ProbabilityMeasure`)**:
  `setwiseII_eq_setwiseI`.
- **Metric-space setwise convergence criteria (`MeasureTheory.ProbabilityMeasure`)**:
  `setwiseConverges_tfae_of_metricSpace`, `setwiseConverges_iff_forall_isOpen`,
  `setwiseConverges_iff_forall_isClosed`.
- **Strictness witness on `[0, 1]` (`MeasureTheory.ProbabilityMeasure`)**:
  `exists_setwiseConverges_not_tendsto_tvTopology_Icc`, `tvTopology_lt_setwiseI_Icc`.

## Source correspondence

- `Topological_description_of_the_Borel_probability_space.tex`
  (`arXiv:2101.09702v2`), Section 2 (`\label{thm4}` at lines 213–215, `\label{thm9}` at
  lines 294–301, `\label{thm7}` at lines 305–307, and line 340 on strict coarseness relative to TV),
  and Section 3 (`\begin{Urysohn's Lemma}` at lines 370–376, proofs of `\label{thm4}`, normal-space
  corollary, and `\label{thm7}` at lines 366–493).

## Formalization notes

1. **Vague approximation bound (line 423)**: In the proof of `\label{thm4}`, outside
   `K = f⁻¹((-∞, -ε/4] ∪ [ε/4, ∞))` one only has `|f x| < ε/4` (not `ε/8`), so the sum of the
   three error terms is bounded by `5ε/8` rather than `3ε/8`; since `5ε/8 < ε`, the claimed
   neighborhood inclusion `\eqref{eq10}` and `\label{thm4}` remain valid.
2. **Normal-space corollary (lines 432–435)**: On a general normal space, Urysohn's lemma for
   disjoint closed sets does not directly guarantee compact support from `Supp(g_K) ⊆ U` alone;
   compact support of `f * g_K` holds because `U ⊆ f⁻¹((-∞, -ε/8] ∪ [ε/8, ∞))`, which is both
   closed and compact for `f ∈ C_0(X)`. (See also `Basic.lean` for the Remark at line 488.)
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2101_09702

/-- Locally compact Urysohn `[0, 1]` lemma: in a locally compact Hausdorff space, for any compact
set `K` contained in an open set `U`, there exists a continuous function `g : X → [0, 1]` with
compact support contained in `U` that equals `1` on `K`. -/
theorem exists_continuousMap_one_tsupport_subset_of_isCompact_subset_isOpen
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧ Set.EqOn g 1 K ∧
      HasCompactSupport g ∧ tsupport g ⊆ U := by
  obtain ⟨g, hg1, hgc, hgs, hg01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  exact ⟨g, g.continuous, hg01, hg1, hgc, hgs⟩

section VagueEquivalence

private lemma vagueI_le_vagueII_of_approx {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (happrox : ∀ f ∈ zeroAtInftyRealSet X, ∀ ε : ℝ, 0 < ε →
      ∃ gK : X → ℝ, Continuous gK ∧ (∀ x, gK x ∈ Set.Icc (0 : ℝ) 1) ∧
        Set.EqOn gK 1 (f ⁻¹' (Set.Iic (-(ε / 4)) ∪ Set.Ici (ε / 4))) ∧
        HasCompactSupport (fun x ↦ f x * gK x)) :
    vagueI X ≤ vagueII X := by
  rw [vagueII_def, fTopology_eq_induced, ← continuous_iff_le_induced,
    @continuous_pi_iff _ _ _ (vagueI X)]
  rintro ⟨f, hf⟩
  rw [@continuous_iff_continuousAt _ _ (vagueI X) _]
  intro ν
  change Tendsto (fun ρ : ProbabilityMeasure X ↦ ∫ x, f x ∂(ρ : Measure X))
    (@nhds _ (vagueI X) ν) (𝓝 (∫ x, f x ∂(ν : Measure X)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨gK, hgK_cont, hgK_Icc, hgK_one, hgK_supp⟩ := happrox f hf ε hε
  have hf_cont : Continuous f := ((mem_zeroAtInftyRealSet_iff f).mp hf).1
  let g : X → ℝ := fun x ↦ f x * gK x
  have hg_mem : g ∈ compactSupportRealSet X :=
    (mem_compactSupportRealSet_iff g).mpr ⟨hf_cont.mul hgK_cont, hgK_supp⟩
  have hf_bm : f ∈ boundedMeasurableRealSet X :=
    boundedContinuousRealSet_subset_boundedMeasurableRealSet X
      (zeroAtInftyRealSet_subset_boundedContinuousRealSet X hf)
  have hg_bm : g ∈ boundedMeasurableRealSet X :=
    boundedContinuousRealSet_subset_boundedMeasurableRealSet X
      (zeroAtInftyRealSet_subset_boundedContinuousRealSet X
        (compactSupportRealSet_subset_zeroAtInftyRealSet X hg_mem))
  have hfg_pt : ∀ x, |f x - g x| ≤ ε / 4 := fun x ↦ by
    by_cases hx : x ∈ f ⁻¹' (Set.Iic (-(ε / 4)) ∪ Set.Ici (ε / 4))
    · have h1 : gK x = 1 := hgK_one hx
      simp only [g, h1, mul_one, sub_self, abs_zero]
      positivity
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hx
      have h01 := hgK_Icc x
      have h1g : |1 - gK x| ≤ 1 := abs_le.mpr ⟨by linarith [h01.2], by linarith [h01.1]⟩
      have hfa : |f x| ≤ ε / 4 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      calc |f x - g x| = |f x| * |1 - gK x| := by
            rw [show f x - g x = f x * (1 - gK x) by dsimp [g]; ring, abs_mul]
        _ ≤ (ε / 4) * 1 := mul_le_mul hfa h1g (abs_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
  have hfg_int (μ : ProbabilityMeasure X) :
      |∫ x, f x ∂(μ : Measure X) - ∫ x, g x ∂(μ : Measure X)| ≤ ε / 4 := by
    have hf_int := integrable_of_mem_boundedMeasurableRealSet hf_bm (μ : Measure X)
    have hg_int := integrable_of_mem_boundedMeasurableRealSet hg_bm (μ : Measure X)
    rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
    calc ‖∫ x, f x - g x ∂(μ : Measure X)‖
        ≤ ∫ x, ‖f x - g x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 4 : ℝ) ∂(μ : Measure X) :=
        integral_mono (hf_int.sub hg_int).norm (integrable_const _) fun x ↦ by
          simpa [Real.norm_eq_abs] using hfg_pt x
      _ = ε / 4 := by simp
  filter_upwards [fNeighborhood_mem_nhds ν hg_mem (by positivity : 0 < ε / 4)] with ρ hρ
  rw [mem_fNeighborhood_iff] at hρ
  rw [Real.dist_eq]
  have hρ_fg := hfg_int ρ
  have hν_gf : |∫ x, g x ∂(ν : Measure X) - ∫ x, f x ∂(ν : Measure X)| ≤ ε / 4 := by
    rw [abs_sub_comm]; exact hfg_int ν
  have h1 := abs_sub_le (∫ x, f x ∂(ρ : Measure X))
    (∫ x, g x ∂(ρ : Measure X)) (∫ x, f x ∂(ν : Measure X))
  have h2 := abs_sub_le (∫ x, g x ∂(ρ : Measure X))
    (∫ x, g x ∂(ν : Measure X)) (∫ x, f x ∂(ν : Measure X))
  linarith

/-- Equivalence of the Type-I and Type-II vague topologies on `ProbabilityMeasure X` when `X` is a
locally compact Hausdorff space with measurable open sets. -/
theorem vagueII_eq_vagueI_of_locallyCompact_t2
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    vagueII X = vagueI X := by
  refine le_antisymm (vagueII_le_vagueI X) (vagueI_le_vagueII_of_approx fun f hf ε hε ↦ ?_)
  obtain ⟨hf_cont, hf_zero⟩ := (mem_zeroAtInftyRealSet_iff f).mp hf
  let K : Set X := f ⁻¹' (Set.Iic (-(ε / 4)) ∪ Set.Ici (ε / 4))
  let U : Set X := f ⁻¹' (Set.Iio (-(ε / 8)) ∪ Set.Ioi (ε / 8))
  have hK : IsCompact K := hf_zero (ε / 4) (by positivity)
  have hU : IsOpen U := (isOpen_Iio.union isOpen_Ioi).preimage hf_cont
  have hKU : K ⊆ U := by
    rintro x (hx | hx)
    · exact Or.inl (Set.mem_Iio.mpr (by linarith [Set.mem_Iic.mp hx]))
    · exact Or.inr (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx]))
  obtain ⟨gK, hgK_cont, hgK_Icc, hgK_one, hgK_supp, _⟩ :=
    exists_continuousMap_one_tsupport_subset_of_isCompact_subset_isOpen hK hU hKU
  exact ⟨gK, hgK_cont, hgK_Icc, hgK_one, hgK_supp.mul_left⟩

/-- Equivalence of the Type-I and Type-II vague topologies on `ProbabilityMeasure X` when `X` is a
normal topological space with measurable open sets. -/
theorem vagueII_eq_vagueI_of_normalSpace
    (X : Type*) [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    vagueII X = vagueI X := by
  refine le_antisymm (vagueII_le_vagueI X) (vagueI_le_vagueII_of_approx fun f hf ε hε ↦ ?_)
  obtain ⟨hf_cont, hf_zero⟩ := (mem_zeroAtInftyRealSet_iff f).mp hf
  let K : Set X := f ⁻¹' (Set.Iic (-(ε / 4)) ∪ Set.Ici (ε / 4))
  let F : Set X := f ⁻¹' (Set.Iic (-(ε / 8)) ∪ Set.Ici (ε / 8))
  let U : Set X := f ⁻¹' (Set.Iio (-(ε / 8)) ∪ Set.Ioi (ε / 8))
  have hK_closed : IsClosed K := (isClosed_Iic.union isClosed_Ici).preimage hf_cont
  have hU_open : IsOpen U := (isOpen_Iio.union isOpen_Ioi).preimage hf_cont
  have hKU : K ⊆ U := by
    rintro x (hx | hx)
    · exact Or.inl (Set.mem_Iio.mpr (by linarith [Set.mem_Iic.mp hx]))
    · exact Or.inr (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx]))
  obtain ⟨gK, hgK_zero, hgK_one, hgK_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hU_open.isClosed_compl hK_closed (Set.disjoint_compl_left_iff_subset.mpr hKU)
  have hF_comp : IsCompact F := hf_zero (ε / 8) (by positivity)
  have hF_closed : IsClosed F := (isClosed_Iic.union isClosed_Ici).preimage hf_cont
  have hsupp : Function.support (fun x ↦ f x * gK x) ⊆ F := by
    intro x hx
    by_contra hxF
    have hxU : x ∈ Uᶜ := by
      simp only [F, Set.mem_preimage, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le]
        at hxF
      simp only [U, Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_or, not_lt]
      exact ⟨hxF.1.le, hxF.2.le⟩
    exact hx (by simp [hgK_zero hxU])
  exact ⟨gK, gK.continuous, hgK_Icc, hgK_one,
    hF_comp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupp hF_closed)⟩

end VagueEquivalence

section SetwiseEquivalence

private lemma exists_finset_indicator_approx {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : f ∈ boundedMeasurableRealSet X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (A : ℤ → Set X),
      (∀ k, MeasurableSet (A k)) ∧
      (∀ x, |f x - ∑ k ∈ Finset.Ico (-(N : ℤ)) N,
        (A k).indicator (fun _ ↦ (k : ℝ) * δ) x| ≤ δ) := by
  obtain ⟨hm, hbdd⟩ := (mem_boundedMeasurableRealSet_iff f).mp hf
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℝ)
  have hbd : ∀ x, |f x| ≤ max M 1 := fun x ↦ by
    have hx := hM (Set.mem_range_self x)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact hx.trans (le_max_left M 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1 / δ)
  have hNδ : max M 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  let A : ℤ → Set X := fun k ↦ f ⁻¹' Set.Ico ((k : ℝ) * δ) (((k : ℝ) + 1) * δ)
  refine ⟨N, A, fun k ↦ hm measurableSet_Ico, fun x ↦ ?_⟩
  let k₀ : ℤ := ⌊f x / δ⌋
  have hk₀_mem : k₀ ∈ Finset.Ico (-(N : ℤ)) N := by
    rw [Finset.mem_Ico]
    refine ⟨?_, ?_⟩
    · rw [Int.le_floor, Int.cast_neg, Int.cast_natCast]
      have hx : -(max M 1) ≤ f x := neg_le_of_abs_le (hbd x)
      exact ((lt_div_iff₀ hδ).mpr (by linarith)).le
    · rw [Int.floor_lt, Int.cast_natCast]
      exact (div_lt_iff₀ hδ).mpr ((le_of_abs_le (hbd x)).trans_lt hNδ)
  have hxk₀ : x ∈ A k₀ :=
    ⟨(le_div_iff₀ hδ).mp (Int.floor_le (f x / δ)),
     (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (f x / δ))⟩
  have hsum : ∑ k ∈ Finset.Ico (-(N : ℤ)) N, (A k).indicator (fun _ ↦ (k : ℝ) * δ) x =
      (k₀ : ℝ) * δ := by
    rw [Finset.sum_eq_single k₀]
    · simp [hxk₀]
    · intro k _ hkne
      have hnot : x ∉ A k := by
        intro hxk
        apply hkne
        have hfl : k₀ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hδ).mpr hxk.1, (div_lt_iff₀ hδ).mpr hxk.2⟩
        exact hfl.symm
      simp [hnot]
    · intro habs; exact (habs hk₀_mem).elim
  rw [hsum, abs_le]
  exact ⟨by linarith [hxk₀.1], by linarith [hxk₀.2]⟩

/-- Unconditional equivalence of the Type-I and Type-II setwise topologies on
`ProbabilityMeasure X` for any measurable space `X`. -/
theorem setwiseII_eq_setwiseI (X : Type*) [MeasurableSpace X] :
    setwiseII X = setwiseI X := by
  refine le_antisymm (setwiseII_le_setwiseI X) ?_
  rw [setwiseII_def, fTopology_eq_induced, ← continuous_iff_le_induced,
    @continuous_pi_iff _ _ _ (setwiseI X)]
  rintro ⟨f, hf⟩
  rw [@continuous_iff_continuousAt _ _ (setwiseI X) _]
  intro ν
  change Tendsto (fun ρ : ProbabilityMeasure X ↦ ∫ x, f x ∂(ρ : Measure X))
    (@nhds _ (setwiseI X) ν) (𝓝 (∫ x, f x ∂(ν : Measure X)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, A, hAm, happrox⟩ := exists_finset_indicator_approx hf (by positivity : 0 < ε / 4)
  let S : Finset ℤ := Finset.Ico (-(N : ℤ)) N
  let g : X → ℝ := fun x ↦ ∑ k ∈ S, (A k).indicator (fun _ ↦ (k : ℝ) * (ε / 4)) x
  let Φg : ProbabilityMeasure X → ℝ :=
    fun μ ↦ ∑ k ∈ S, ((k : ℝ) * (ε / 4)) * (μ : Measure X).real (A k)
  have hg_int (μ : ProbabilityMeasure X) : Integrable g (μ : Measure X) :=
    integrable_finsetSum S fun k _ ↦ (integrable_const ((k : ℝ) * (ε / 4))).indicator (hAm k)
  have hg_eq (μ : ProbabilityMeasure X) : ∫ x, g x ∂(μ : Measure X) = Φg μ := by
    rw [integral_finsetSum S fun k _ ↦ (integrable_const _).indicator (hAm k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hAm k), smul_eq_mul, mul_comm]
  have hfg_bound (μ : ProbabilityMeasure X) :
      |∫ x, f x ∂(μ : Measure X) - Φg μ| ≤ ε / 4 := by
    rw [← hg_eq μ]
    have hf_int := integrable_of_mem_boundedMeasurableRealSet hf (μ : Measure X)
    rw [← integral_sub hf_int (hg_int μ), ← Real.norm_eq_abs]
    calc ‖∫ x, f x - g x ∂(μ : Measure X)‖
        ≤ ∫ x, ‖f x - g x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 4 : ℝ) ∂(μ : Measure X) :=
        integral_mono (hf_int.sub (hg_int μ)).norm (integrable_const _) fun x ↦ by
          simpa [Real.norm_eq_abs] using happrox x
      _ = ε / 4 := by simp
  have hΦ_tendsto : Tendsto Φg (@nhds _ (setwiseI X) ν) (𝓝 (Φg ν)) := by
    have hcoord : ∀ A : Set X, MeasurableSet A →
        Tendsto (fun μ : ProbabilityMeasure X ↦ (μ : Measure X).real A)
          (@nhds _ (setwiseI X) ν) (𝓝 ((ν : Measure X).real A)) :=
      (tendsto_setwiseI_iff (νs := id) (ν := ν)).mp tendsto_id
    exact tendsto_finsetSum S fun k _ ↦ (hcoord (A k) (hAm k)).const_mul _
  have hΦ_nhds : ∀ᶠ ρ in @nhds _ (setwiseI X) ν, |Φg ρ - Φg ν| < ε / 4 := by
    have hlim := Metric.tendsto_nhds.mp hΦ_tendsto (ε / 4) (by positivity)
    filter_upwards [hlim] with ρ hρ
    simpa [Real.dist_eq] using hρ
  filter_upwards [hΦ_nhds] with ρ hρ
  rw [Real.dist_eq]
  have hρ_fg := hfg_bound ρ
  have hν_gf : |Φg ν - ∫ x, f x ∂(ν : Measure X)| ≤ ε / 4 := by
    rw [abs_sub_comm]; exact hfg_bound ν
  have h1 := abs_sub_le (∫ x, f x ∂(ρ : Measure X)) (Φg ρ) (∫ x, f x ∂(ν : Measure X))
  have h2 := abs_sub_le (Φg ρ) (Φg ν) (∫ x, f x ∂(ν : Measure X))
  linarith

end SetwiseEquivalence

section MetricSetwiseConverges

/-- **Feinberg–Kasyanov–Zgurovsky equivalence**: for a sequence of Borel probability measures on a
metric space `X`, sequential setwise convergence, convergence on all open sets, and convergence on
all closed sets are mutually equivalent. -/
theorem setwiseConverges_tfae_of_metricSpace {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (νs : ℕ → ProbabilityMeasure X) (ν : ProbabilityMeasure X) :
    List.TFAE
      [SetwiseConverges νs ν,
       ∀ U : Set X, IsOpen U →
         Tendsto (fun n ↦ (νs n : Measure X).real U) atTop (𝓝 ((ν : Measure X).real U)),
       ∀ F : Set X, IsClosed F →
         Tendsto (fun n ↦ (νs n : Measure X).real F) atTop (𝓝 ((ν : Measure X).real F))] := by
  tfae_have 1 → 2 := by
    intro h U hU
    exact h U hU.measurableSet
  tfae_have 2 → 3 := by
    intro h F hF
    have hcompl (μ : ProbabilityMeasure X) :
        (μ : Measure X).real F = 1 - (μ : Measure X).real Fᶜ := by
      have hc := measureReal_compl hF.measurableSet (μ := (μ : Measure X))
      rw [_root_.MeasureTheory.probReal_univ] at hc
      linarith
    simp_rw [hcompl]
    exact tendsto_const_nhds.sub (h Fᶜ hF.isOpen_compl)
  tfae_have 3 → 1 := by
    intro hclosed
    have hopen : ∀ U : Set X, IsOpen U →
        Tendsto (fun n ↦ (νs n : Measure X).real U) atTop (𝓝 ((ν : Measure X).real U)) := by
      intro U hU
      have hcompl (μ : ProbabilityMeasure X) :
          (μ : Measure X).real U = 1 - (μ : Measure X).real Uᶜ := by
        have hc := measureReal_compl hU.measurableSet (μ := (μ : Measure X))
        rw [_root_.MeasureTheory.probReal_univ] at hc
        linarith
      simp_rw [hcompl]
      exact tendsto_const_nhds.sub (hclosed Uᶜ hU.isClosed_compl)
    rw [setwiseConverges_iff]
    intro A hA
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 8)
    have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨F, hFA, hFc, hAF⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top (ν : Measure X) A) hδ
    obtain ⟨U, hAU, hUo, -, hUA⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top (ν : Measure X) A) hδ
    have hUF_enn : (ν : Measure X) (U \ F) < ENNReal.ofReal (ε / 4) := by
      have hsub : U \ F ⊆ (U \ A) ∪ (A \ F) := by
        rintro x ⟨hxU, hxF⟩
        by_cases hxA : x ∈ A
        · exact Or.inr ⟨hxA, hxF⟩
        · exact Or.inl ⟨hxU, hxA⟩
      calc (ν : Measure X) (U \ F) ≤ (ν : Measure X) ((U \ A) ∪ (A \ F)) := measure_mono hsub
        _ ≤ (ν : Measure X) (U \ A) + (ν : Measure X) (A \ F) := measure_union_le _ _
        _ < δ + δ := ENNReal.add_lt_add hUA hAF
        _ = ENNReal.ofReal (ε / 4) := by
          dsimp [δ]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
    have hUF_real : (ν : Measure X).real U - (ν : Measure X).real F < ε / 4 := by
      have hFU : F ⊆ U := hFA.trans hAU
      rw [← measureReal_sdiff hFU hFc.measurableSet (measure_ne_top (ν : Measure X) U)]
      have hr := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hUF_enn
      rwa [ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at hr
    have hF_ev := Metric.tendsto_nhds.mp (hclosed F hFc) (ε / 4) (by positivity)
    have hU_ev := Metric.tendsto_nhds.mp (hopen U hUo) (ε / 4) (by positivity)
    filter_upwards [hF_ev, hU_ev] with n hnF hnU
    rw [Real.dist_eq, abs_lt] at hnF hnU
    rw [Real.dist_eq, abs_lt]
    have h1 : (νs n : Measure X).real F ≤ (νs n : Measure X).real A := measureReal_mono hFA
    have h2 : (νs n : Measure X).real A ≤ (νs n : Measure X).real U := measureReal_mono hAU
    have h3 : (ν : Measure X).real F ≤ (ν : Measure X).real A := measureReal_mono hFA
    have h4 : (ν : Measure X).real A ≤ (ν : Measure X).real U := measureReal_mono hAU
    exact ⟨by linarith, by linarith⟩
  tfae_finish

/-- On a metric space with the Borel `σ`-algebra, a sequence of probability measures converges
setwisely if and only if the measures of every open set converge. -/
theorem setwiseConverges_iff_forall_isOpen {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ ∀ U : Set X, IsOpen U →
      Tendsto (fun n ↦ (νs n : Measure X).real U) atTop (𝓝 ((ν : Measure X).real U)) :=
  (setwiseConverges_tfae_of_metricSpace νs ν).out 1 2

/-- On a metric space with the Borel `σ`-algebra, a sequence of probability measures converges
setwisely if and only if the measures of every closed set converge. -/
theorem setwiseConverges_iff_forall_isClosed {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {νs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} :
    SetwiseConverges νs ν ↔ ∀ F : Set X, IsClosed F →
      Tendsto (fun n ↦ (νs n : Measure X).real F) atTop (𝓝 ((ν : Measure X).real F)) :=
  (setwiseConverges_tfae_of_metricSpace νs ν).out 1 3

end MetricSetwiseConverges

section StrictnessOnUnitInterval

private noncomputable def cosMode (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  Real.cos (2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ))

private lemma cosMode_continuous (n : ℕ) : Continuous (cosMode n) := by
  unfold cosMode; fun_prop

private lemma cosMode_measurable (n : ℕ) : Measurable (cosMode n) :=
  (cosMode_continuous n).measurable

private lemma cosMode_abs_le_one (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : |cosMode n x| ≤ 1 :=
  Real.abs_cos_le_one _

private lemma cosMode_mul_integrable (k l : ℕ) :
    Integrable (fun x ↦ cosMode k x * cosMode l x) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
  refine Integrable.of_bound
    ((cosMode_measurable k).mul (cosMode_measurable l)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (cosMode_abs_le_one k x) (cosMode_abs_le_one l x) (abs_nonneg _)
    zero_le_one).trans_eq (mul_one 1)

private lemma integral_cos_two_pi_nat_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ y in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * y) = 0 := by
  have hc : 2 * Real.pi * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Nat.cast_ne_zero.mpr hk)
  have heq : (fun y : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * y)) =
      fun y : ℝ ↦ Real.cos ((2 * Real.pi * (k : ℝ)) * y) := rfl
  rw [heq, intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero, mul_one,
    smul_eq_mul, _root_.integral_cos, Real.sin_zero, sub_zero,
    show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, mul_zero]

private lemma integral_unitInterval_coe (f : ℝ → ℝ) :
    ∫ x : Set.Icc (0 : ℝ) 1, f (x : ℝ) ∂volume = ∫ y in (0 : ℝ)..1, f y := by
  calc ∫ x : Set.Icc (0 : ℝ) 1, f (x : ℝ) ∂volume
      = ∫ y in Set.Icc (0 : ℝ) 1, f y ∂volume :=
        unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe f
    _ = ∫ y in (0 : ℝ)..1, f y := by
        rw [integral_Icc_eq_integral_Ico, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_cosMode (n : ℕ) :
    ∫ x : Set.Icc (0 : ℝ) 1, cosMode n x ∂volume = 0 := by
  have hcast : (fun x : Set.Icc (0 : ℝ) 1 ↦ cosMode n x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x : ℝ)) := by
    ext x; unfold cosMode; push_cast; ring_nf
  rw [hcast, integral_unitInterval_coe (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))]
  exact integral_cos_two_pi_nat_mul (Nat.succ_ne_zero n)

private lemma integral_cosMode_mul_self (n : ℕ) :
    ∫ x : Set.Icc (0 : ℝ) 1, cosMode n x * cosMode n x ∂volume = 1 / 2 := by
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ cosMode n x * cosMode n x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦
        (1 + Real.cos (2 * Real.pi * ((2 * (n + 1) : ℕ) : ℝ) * (x : ℝ))) / 2 := by
    ext x
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ))
      (2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ))
    rw [sub_self, Real.cos_zero] at h2
    have harg : 2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ) + 2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ) =
        2 * Real.pi * ((2 * (n + 1) : ℕ) : ℝ) * (x : ℝ) := by push_cast; ring
    rw [harg] at h2
    unfold cosMode
    linarith
  rw [heq, integral_unitInterval_coe
    (fun y : ℝ ↦ (1 + Real.cos (2 * Real.pi * ((2 * (n + 1) : ℕ) : ℝ) * y)) / 2)]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((2 * (n + 1) : ℕ) : ℝ) * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    integral_cos_two_pi_nat_mul (by positivity)]
  norm_num

private lemma integral_cosMode_mul_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ x : Set.Icc (0 : ℝ) 1, cosMode m x * cosMode n x ∂volume = 0 := by
  wlog hlt : m < n
  · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
    simpa [mul_comm] using this hmn.symm hgt
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ cosMode m x * cosMode n x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦
        (Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * (x : ℝ)) +
          Real.cos (2 * Real.pi * ((m + n + 2 : ℕ) : ℝ) * (x : ℝ))) / 2 := by
    ext x
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ))
      (2 * Real.pi * ((m : ℝ) + 1) * (x : ℝ))
    have hsub : 2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ) - 2 * Real.pi * ((m : ℝ) + 1) * (x : ℝ) =
        2 * Real.pi * ((n - m : ℕ) : ℝ) * (x : ℝ) := by
      rw [Nat.cast_sub hlt.le]; ring
    have hadd : 2 * Real.pi * ((n : ℝ) + 1) * (x : ℝ) + 2 * Real.pi * ((m : ℝ) + 1) * (x : ℝ) =
        2 * Real.pi * ((m + n + 2 : ℕ) : ℝ) * (x : ℝ) := by
      push_cast; ring
    rw [hsub, hadd] at h2
    unfold cosMode
    linarith
  rw [heq, integral_unitInterval_coe (fun y : ℝ ↦
    (Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * y) +
      Real.cos (2 * Real.pi * ((m + n + 2 : ℕ) : ℝ) * y)) / 2)]
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ Real.cos (2 * Real.pi * ((m + n + 2 : ℕ) : ℝ) * y)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint1 hint2,
    integral_cos_two_pi_nat_mul (Nat.sub_ne_zero_of_lt hlt),
    integral_cos_two_pi_nat_mul (by omega), add_zero, zero_mul]

private lemma bessel_cosMode_tendsto_zero {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
    Tendsto (fun n ↦ ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * cosMode n x ∂volume) atTop (𝓝 0) := by
  let g : Set.Icc (0 : ℝ) 1 → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let a : ℕ → ℝ := fun k ↦ ∫ x, g x * cosMode k x ∂volume
  have hgc_int (k : ℕ) : Integrable (fun x ↦ g x * cosMode k x)
      (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound
      ((measurable_const.indicator hA).mul (cosMode_measurable k)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hg1 : |g x| ≤ 1 := by
      dsimp [g]; by_cases hx : x ∈ A <;> simp [hx]
    exact (mul_le_mul hg1 (cosMode_abs_le_one k x) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hcc_int := cosMode_mul_integrable
  have hgg_int : Integrable (fun x ↦ g x * g x) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound ((measurable_const.indicator hA).mul
      (measurable_const.indicator hA)).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    dsimp [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ^ 2 ≤ 1 / 2 := fun N ↦ by
    let S := Finset.range N
    let p : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ ∑ k ∈ S, (2 * a k) * cosMode k x
    have hterm_pp (k l : ℕ) : Integrable
        (fun x ↦ (2 * a l * cosMode l x) * (2 * a k * cosMode k x))
        (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
      convert (hcc_int l k).const_mul (2 * a l * (2 * a k)) using 1
      ext x; ring
    have hterm_gp (k : ℕ) : Integrable (fun x ↦ g x * ((2 * a k) * cosMode k x))
        (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
      convert (hgc_int k).const_mul (2 * a k) using 1
      ext x; ring
    have hp_sq : Integrable (fun x ↦ p x * p x) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
      simp only [p, Finset.sum_mul, Finset.mul_sum]
      exact integrable_finsetSum S fun k _ ↦ integrable_finsetSum S fun l _ ↦ hterm_pp k l
    have hgp : Integrable (fun x ↦ g x * p x) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
      simp only [p, Finset.mul_sum]
      exact integrable_finsetSum S fun k _ ↦ hterm_gp k
    have hnonneg : 0 ≤ ∫ x, (g x - p x) ^ 2 ∂volume := integral_nonneg fun x ↦ sq_nonneg _
    have hexpand : ∫ x, (g x - p x) ^ 2 ∂volume =
        ∫ x, g x * g x ∂volume - 2 * ∫ x, g x * p x ∂volume + ∫ x, p x * p x ∂volume := by
      calc ∫ x, (g x - p x) ^ 2 ∂volume
          = ∫ x, (g x * g x - 2 * (g x * p x)) + p x * p x ∂volume :=
            integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        _ = ∫ x, g x * g x - 2 * (g x * p x) ∂volume + ∫ x, p x * p x ∂volume :=
            integral_add (f := fun x ↦ g x * g x - 2 * (g x * p x))
              (g := fun x ↦ p x * p x) (hgg_int.sub (hgp.const_mul 2)) hp_sq
        _ = (∫ x, g x * g x ∂volume - ∫ x, 2 * (g x * p x) ∂volume) + ∫ x, p x * p x ∂volume := by
            rw [integral_sub (f := fun x ↦ g x * g x) (g := fun x ↦ 2 * (g x * p x))
              hgg_int (hgp.const_mul 2)]
        _ = ∫ x, g x * g x ∂volume - 2 * ∫ x, g x * p x ∂volume + ∫ x, p x * p x ∂volume := by
            rw [integral_const_mul]
    rw [hexpand] at hnonneg
    have hgp_val : ∫ x, g x * p x ∂volume = ∑ k ∈ S, 2 * a k ^ 2 := by
      simp only [p, Finset.mul_sum]
      rw [integral_finsetSum S fun k _ ↦ hterm_gp k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have heq : (fun x ↦ g x * ((2 * a k) * cosMode k x)) =
          fun x ↦ (2 * a k) * (g x * cosMode k x) := by ext x; ring
      rw [heq, integral_const_mul]
      change 2 * a k * a k = 2 * a k ^ 2
      ring
    have hpp_val : ∫ x, p x * p x ∂volume = ∑ k ∈ S, 2 * a k ^ 2 := by
      simp only [p, Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum S fun k _ ↦ integrable_finsetSum S fun l _ ↦ hterm_pp k l]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_finsetSum S fun l _ ↦ hterm_pp k l]
      rw [Finset.sum_eq_single k]
      · have heq : (fun x ↦ (2 * a k * cosMode k x) * (2 * a k * cosMode k x)) =
            fun x ↦ (2 * a k * (2 * a k)) * (cosMode k x * cosMode k x) := by ext x; ring
        rw [heq, integral_const_mul, integral_cosMode_mul_self]
        ring
      · intro l _ hlk
        have heq : (fun x ↦ (2 * a l * cosMode l x) * (2 * a k * cosMode k x)) =
            fun x ↦ (2 * a l * (2 * a k)) * (cosMode l x * cosMode k x) := by ext x; ring
        rw [heq, integral_const_mul, integral_cosMode_mul_ne hlk, mul_zero]
      · intro habs; exact (habs hk).elim
    have hgg_le : ∫ x, g x * g x ∂volume ≤ 1 := by
      calc ∫ x, g x * g x ∂volume ≤ ∫ _, (1 : ℝ) ∂volume :=
            integral_mono hgg_int (integrable_const _) fun x ↦ by
              dsimp [g]; by_cases hx : x ∈ A <;> simp [hx]
        _ = 1 := by simp
    rw [hgp_val, hpp_val, ← Finset.mul_sum] at hnonneg
    linarith
  have hsum : Summable (fun k ↦ a k ^ 2) :=
    summable_of_sum_range_le (fun k ↦ sq_nonneg _) hbound
  have hsq_lim : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_nhds] at hsq_lim ⊢
  intro ε hε
  filter_upwards [hsq_lim (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
  rw [Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg (a n), sq_abs (a n)]

/-- Explicit strictness witness on `[0, 1]`: there exists a sequence of Borel probability measures
on `Set.Icc (0 : ℝ) 1` (with oscillating cosine densities `1 + cos (2π (n + 1) x)`) that converges
setwisely to normalized Lebesgue measure while failing to converge in `tvTopology`. -/
theorem exists_setwiseConverges_not_tendsto_tvTopology_Icc :
    ∃ (νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
      (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
      SetwiseConverges νs ν ∧ ¬ Tendsto νs atTop (@nhds _ (tvTopology _) ν) := by
  let ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := ⟨volume, inferInstance⟩
  let dens : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n x ↦ 1 + cosMode n x
  have hdens_nonneg (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : 0 ≤ dens n x := by
    have := (abs_le.mp (cosMode_abs_le_one n x)).1
    dsimp [dens]; linarith
  have hdens_le_two (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : dens n x ≤ 2 := by
    have := (abs_le.mp (cosMode_abs_le_one n x)).2
    dsimp [dens]; linarith
  have hc_int (n : ℕ) : Integrable (cosMode n) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound (cosMode_measurable n).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using cosMode_abs_le_one n x)
  have hdens_int (n : ℕ) : Integrable (dens n) (volume : Measure (Set.Icc (0 : ℝ) 1)) := by
    refine Integrable.of_bound (measurable_const.add (cosMode_measurable n)).aestronglyMeasurable
      2 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hdens_nonneg n x)]
    exact hdens_le_two n x
  have hdens_univ (n : ℕ) : ∫ x, dens n x ∂volume = 1 := by
    dsimp [dens]
    rw [integral_add (integrable_const _) (hc_int n), integral_const, smul_eq_mul,
      _root_.MeasureTheory.probReal_univ, mul_one, integral_cosMode, add_zero]
  let νs : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := fun n ↦
    ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (dens n x)),
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal (hdens_int n) (ae_of_all _ (hdens_nonneg n)),
            hdens_univ n, ENNReal.ofReal_one]⟩⟩
  have hmeas_real (n : ℕ) {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasurableSet A) :
      (νs n : Measure (Set.Icc (0 : ℝ) 1)).real A =
        (ν : Measure (Set.Icc (0 : ℝ) 1)).real A +
          ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x * cosMode n x ∂volume := by
    change (volume.withDensity (fun x ↦ ENNReal.ofReal (dens n x))).real A = _
    rw [withDensity_real_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal (hdens_int n).integrableOn
        (ae_of_all _ (hdens_nonneg n)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hdens_nonneg n x)]
    rw [show (fun x ↦ dens n x) = fun x ↦ (1 : ℝ) + cosMode n x from rfl,
      integral_add (integrable_const _).integrableOn (hc_int n).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, ← integral_indicator hA]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  refine ⟨νs, ν, ?_, ?_⟩
  · rw [setwiseConverges_iff]
    intro A hA
    simp_rw [hmeas_real _ hA]
    simpa using tendsto_const_nhds.add (bessel_cosMode_tendsto_zero hA)
  · rw [tendsto_tvTopology_iff]
    intro hlim
    have hge : ∀ n : ℕ, (1 / 4 : ℝ) ≤ tvDist (νs n) ν := fun n ↦ by
      let E : Set (Set.Icc (0 : ℝ) 1) := {x | 0 ≤ cosMode n x}
      have hE : MeasurableSet E := measurableSet_le measurable_const (cosMode_measurable n)
      have hsplit := integral_add_compl hE (hc_int n)
      rw [integral_cosMode] at hsplit
      have hpos : ∫ x in E, |cosMode n x| ∂volume = ∫ x in E, cosMode n x ∂volume :=
        setIntegral_congr_fun hE fun x hx ↦ abs_of_nonneg hx
      have hneg : ∫ x in Eᶜ, |cosMode n x| ∂volume = -∫ x in Eᶜ, cosMode n x ∂volume := by
        rw [← integral_neg]
        refine setIntegral_congr_fun hE.compl fun x hx ↦ ?_
        exact abs_of_neg (not_le.mp hx)
      have habs_int : ∫ x, |cosMode n x| ∂volume = 2 * ∫ x in E, cosMode n x ∂volume := by
        rw [← integral_add_compl hE (hc_int n).abs, hpos, hneg]
        linarith
      have hsq_le : ∫ x, cosMode n x * cosMode n x ∂volume ≤ ∫ x, |cosMode n x| ∂volume := by
        refine integral_mono (cosMode_mul_integrable n n) (hc_int n).abs fun x ↦ ?_
        calc cosMode n x * cosMode n x = |cosMode n x| * |cosMode n x| := by
              rw [← abs_mul, abs_mul_self]
          _ ≤ |cosMode n x| * 1 :=
              mul_le_mul_of_nonneg_left (cosMode_abs_le_one n x) (abs_nonneg _)
          _ = |cosMode n x| := mul_one _
      rw [integral_cosMode_mul_self] at hsq_le
      have hdiff : (νs n : Measure (Set.Icc (0 : ℝ) 1)).real E -
          (ν : Measure (Set.Icc (0 : ℝ) 1)).real E = ∫ x in E, cosMode n x ∂volume := by
        rw [hmeas_real n hE, add_sub_cancel_left, ← integral_indicator hE]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ E <;> simp [hx]
      have hle_tv := abs_measureReal_sub_le_tvDist (ν := νs n) (ρ := ν) hE
      linarith [le_abs_self ((νs n : Measure (Set.Icc (0 : ℝ) 1)).real E -
        (ν : Measure (Set.Icc (0 : ℝ) 1)).real E)]
    have hzero := Metric.tendsto_nhds.mp hlim (1 / 4) (by norm_num)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp hzero
    have h1 := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at h1
    linarith [hge n]

/-- On `[0, 1]`, the total variation topology on `ProbabilityMeasure (Set.Icc (0 : ℝ) 1)` is
strictly finer than the Type-I setwise topology (`tvTopology < setwiseI`). -/
theorem tvTopology_lt_setwiseI_Icc :
    tvTopology (Set.Icc (0 : ℝ) 1) < setwiseI (Set.Icc (0 : ℝ) 1) := by
  refine lt_of_le_of_ne (tvTopology_le_setwiseI _) ?_
  intro heq
  obtain ⟨νs, ν, hconv, hnot⟩ := exists_setwiseConverges_not_tendsto_tvTopology_Icc
  rw [setwiseConverges_iff_tendsto_setwiseI, ← heq] at hconv
  exact hnot hconv

end StrictnessOnUnitInterval

end Papers.arxiv_2101_09702
