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

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Spectral Decomposition and Average-Case Optimal Linear Complexity

This module establishes the spectral characterization of the `n`-th minimal average-case error
for arbitrary continuous linear information (`InfoClass.all`) in multivariate `L_2`-approximation
under a zero-mean Gaussian measure:

1. **Atomlessness and infinite-dimensionality of `L_2(D, ρ(x) dx)`**: for every dimension `1 ≤ d`,
   `lebesgueSubtypeMeasure D` and `weightedL2Measure D ρ` assign measure zero to singletons, and
   `Lp ℝ 2 (weightedL2Measure D ρ)` is infinite-dimensional under `IsProbDensityOn D ρ`.
2. **Ordered orthonormal eigensequence of `covOp`**: for `1 ≤ d` and `IsAvgCaseL2Setting D ρ APP μ`,
   `covEigenvec D ρ APP μ hd` is an orthonormal sequence in `Lp ℝ 2 (weightedL2Measure D ρ)`
   realizing the decreasing eigenvalues `covEigenvalue D ρ APP μ k` and exhausting the orthogonal
   complement of `LinearMap.ker (covOp D ρ APP μ).toLinearMap`, promoting to a full `HilbertBasis`
   whenever `covOp` is injective.
3. **Optimal linear algorithm and exact minimal error over all measurable nonlinear algorithms**:
   the spectral truncation `optimalLinearAlgo D ρ APP μ hd n` achieves mean-square error
   `∑' k, covEigenvalue D ρ APP μ (n + k)`, and no measurable (possibly nonlinear) nonadaptive
   algorithm using `n` continuous linear functionals can achieve smaller mean-square error.

## Main declarations

- **Atomlessness and infinite-dimensionality**:
  `Papers.«arxiv-2101.05200».noAtoms_lebesgueSubtypeMeasure`,
  `Papers.«arxiv-2101.05200».noAtoms_weightedL2Measure`,
  `Papers.«arxiv-2101.05200».not_finiteDimensional_weightedLp`.
- **Ordered orthonormal eigensequence and Hilbert basis**:
  `Papers.«arxiv-2101.05200».exists_orthonormal_covEigenvec`,
  `Papers.«arxiv-2101.05200».covEigenvec`,
  `Papers.«arxiv-2101.05200».orthonormal_covEigenvec`,
  `Papers.«arxiv-2101.05200».covOp_covEigenvec`,
  `Papers.«arxiv-2101.05200».orthogonal_span_covEigenvec_le_ker_covOp`,
  `Papers.«arxiv-2101.05200».covEigenbasisOfKerEqBot`.
- **Optimal linear algorithm and spectral minimal-error characterization**:
  `Papers.«arxiv-2101.05200».optimalLinearAlgo`,
  `Papers.«arxiv-2101.05200».optimalLinearInfo`,
  `Papers.«arxiv-2101.05200».optimalLinearRecon`,
  `Papers.«arxiv-2101.05200».optimalLinearAlgo_eq_recon_info`,
  `Papers.«arxiv-2101.05200».inner_app_sub_optimalLinearAlgo_covEigenvec_eq_zero`,
  `Papers.«arxiv-2101.05200».integral_norm_app_sub_optimalLinearAlgo_sq`,
  `Papers.«arxiv-2101.05200».tsum_covEigenvalue_le_integral_norm_app_sub_sq`,
  `Papers.«arxiv-2101.05200».avgMinError_all_eq_sqrt_tsum_covEigenvalue`,
  `Papers.«arxiv-2101.05200».avgMinError_all_sq_eq_tsum_covEigenvalue`,
  `Papers.«arxiv-2101.05200».avgAlgoError_optimalLinear`,
  `Papers.«arxiv-2101.05200».tendsto_avgMinError_all_atTop_nhds_zero`,
  `Papers.«arxiv-2101.05200».nonempty_avgMinError_all_le_criValue`.

## Source correspondence

`main.tex` (Section 2, Subsection 2.1, lines 395–450):

- Subsection 2.1 (lines 399–405):
  `Papers.«arxiv-2101.05200».noAtoms_lebesgueSubtypeMeasure`,
  `Papers.«arxiv-2101.05200».noAtoms_weightedL2Measure`,
  `Papers.«arxiv-2101.05200».not_finiteDimensional_weightedLp`,
  `Papers.«arxiv-2101.05200».covEigenvec`, `Papers.«arxiv-2101.05200».orthonormal_covEigenvec`,
  `Papers.«arxiv-2101.05200».covOp_covEigenvec`,
  `Papers.«arxiv-2101.05200».orthogonal_span_covEigenvec_le_ker_covOp`,
  `Papers.«arxiv-2101.05200».covEigenbasisOfKerEqBot`.
- Subsection 2.1, `\label{2.2-0}` (lines 406–415):
  `Papers.«arxiv-2101.05200».optimalLinearAlgo`,
  `Papers.«arxiv-2101.05200».optimalLinearInfo`, `Papers.«arxiv-2101.05200».optimalLinearRecon`,
  `Papers.«arxiv-2101.05200».optimalLinearAlgo_eq_recon_info`,
  `Papers.«arxiv-2101.05200».integral_norm_app_sub_optimalLinearAlgo_sq`,
  `Papers.«arxiv-2101.05200».tsum_covEigenvalue_le_integral_norm_app_sub_sq`,
  `Papers.«arxiv-2101.05200».avgMinError_all_eq_sqrt_tsum_covEigenvalue`,
  `Papers.«arxiv-2101.05200».avgMinError_all_sq_eq_tsum_covEigenvalue`,
  `Papers.«arxiv-2101.05200».avgAlgoError_optimalLinear`.
- Subsection 2.1 (lines 433–445):
  `Papers.«arxiv-2101.05200».tendsto_avgMinError_all_atTop_nhds_zero`,
  `Papers.«arxiv-2101.05200».nonempty_avgMinError_all_le_criValue`.
-/

public section

namespace Papers.arxiv_2101_05200

open Filter Finset MeasureTheory InnerProductSpace ContinuousLinearMap ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

/-! ### 1. Atomlessness and Infinite-Dimensionality of `L_2(D, ρ(x) dx)` -/

section AtomlessAndInfiniteDimensional

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {ρ : D → ℝ}

/-- For `1 ≤ d` and a Borel measurable subset `D ⊆ ℝ^d`, the restricted Lebesgue measure
`lebesgueSubtypeMeasure D` assigns measure zero to every singleton. -/
theorem noAtoms_lebesgueSubtypeMeasure (hd : 1 ≤ d) (hD : MeasurableSet D) :
    NullSingletonClass (lebesgueSubtypeMeasure D) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  refine ⟨fun x ↦ ?_⟩
  rw [lebesgueSubtypeMeasure_apply_of_measurableSet hD (measurableSet_singleton x),
    Set.image_singleton, measure_singleton]

/-- For `1 ≤ d` and a probability density `ρ` on `D ⊆ ℝ^d`, the weighted measure
`weightedL2Measure D ρ` assigns measure zero to every singleton. -/
theorem noAtoms_weightedL2Measure [IsProbDensityOn D ρ] (hd : 1 ≤ d) :
    NullSingletonClass (weightedL2Measure D ρ) := by
  have : NullSingletonClass (lebesgueSubtypeMeasure D) :=
    noAtoms_lebesgueSubtypeMeasure hd (IsProbDensityOn.measurableSet_domain (D := D) (ρ := ρ))
  rw [weightedL2Measure_def]
  exact inferInstance

private lemma exists_measurableSet_split_of_measure_pos {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [NullSingletonClass ν] {s : Set X} (hs : MeasurableSet s) (hpos : 0 < ν s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < ν t ∧ 0 < ν (s \ t) := by
  let ℬ := TopologicalSpace.countableBasis X
  have hℬ_cnt : ℬ.Countable := TopologicalSpace.countable_countableBasis X
  have hℬ_bas : TopologicalSpace.IsTopologicalBasis ℬ :=
    TopologicalSpace.isBasis_countableBasis X
  let ℬ₀ : Set (Set X) := {B ∈ ℬ | ν (s ∩ B) = 0}
  have hℬ₀_cnt : ℬ₀.Countable := hℬ_cnt.mono fun _ hB ↦ hB.1
  let N : Set X := ⋃ B ∈ ℬ₀, s ∩ B
  have hN_zero : ν N = 0 := (measure_biUnion_null_iff hℬ₀_cnt).2 fun B hB ↦ hB.2
  have hnot_sub : ¬ (s \ N).Subsingleton := fun hsub ↦ by
    have h1 : ν (s \ N) = 0 := hsub.measure_zero ν
    have h2 : ν s ≤ ν (s \ N) + ν N :=
      (measure_mono (Set.subset_sdiff_union s N)).trans (measure_union_le _ _)
    simp only [h1, hN_zero, add_zero] at h2
    exact hpos.not_ge h2
  rw [Set.not_subsingleton_iff] at hnot_sub
  obtain ⟨x, hx, y, hy, hxy⟩ := hnot_sub
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
  obtain ⟨B₁, hB₁, hxB₁, hB₁U⟩ := hℬ_bas.exists_subset_of_mem_open hxU hU
  obtain ⟨B₂, hB₂, hyB₂, hB₂V⟩ := hℬ_bas.exists_subset_of_mem_open hyV hV
  have hB₁_pos : 0 < ν (s ∩ B₁) := pos_iff_ne_zero.2 fun h0 ↦
    hx.2 (Set.mem_biUnion (show B₁ ∈ ℬ₀ from ⟨hB₁, h0⟩) ⟨hx.1, hxB₁⟩)
  have hB₂_pos : 0 < ν (s ∩ B₂) := pos_iff_ne_zero.2 fun h0 ↦
    hy.2 (Set.mem_biUnion (show B₂ ∈ ℬ₀ from ⟨hB₂, h0⟩) ⟨hy.1, hyB₂⟩)
  refine ⟨s ∩ B₁, Set.inter_subset_left, hs.inter (hℬ_bas.isOpen hB₁).measurableSet, hB₁_pos,
    hB₂_pos.trans_le (measure_mono fun z hz ↦ ⟨hz.1, fun hz₁ ↦
      Set.disjoint_left.1 hdisj (hB₁U hz₁.2) (hB₂V hz.2)⟩)⟩

private lemma exists_pairwise_disjoint_measurableSet_pos {X : Type*} [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ n : ℕ, ∃ E : Fin (n + 1) → Set X,
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, 0 < ν (E i)) ∧ Pairwise (fun i j ↦ Disjoint (E i) (E j))
  | 0 => ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, fun _ ↦ by simp,
      fun i j hij ↦ (hij (Fin.ext (by omega))).elim⟩
  | n + 1 => by
    obtain ⟨E, hEm, hEp, hEd⟩ := exists_pairwise_disjoint_measurableSet_pos ν n
    obtain ⟨t, hts, htm, htp, hdp⟩ :=
      exists_measurableSet_split_of_measure_pos (hEm (Fin.last n)) (hEp (Fin.last n))
    let F : Fin (n + 2) → Set X := Fin.snoc (Fin.snoc (Fin.init E) t) (E (Fin.last n) \ t)
    have hF_cast (i : Fin n) : F i.castSucc.castSucc = E i.castSucc := by
      simp [F, Fin.snoc_castSucc, Fin.init]
    have hF_n : F (Fin.last n).castSucc = t := by simp [F, Fin.snoc_castSucc, Fin.snoc_last]
    have hF_last : F (Fin.last (n + 1)) = E (Fin.last n) \ t := by simp [F, Fin.snoc_last]
    have hF_sub (k : Fin (n + 2)) :
        (∃ i : Fin n, k = i.castSucc.castSucc) ∨
          k = (Fin.last n).castSucc ∨ k = Fin.last (n + 1) := by
      refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun j ↦ ?_) k
      refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun i ↦ Or.inl ⟨i, rfl⟩) j
    refine ⟨F, fun k ↦ ?_, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · rcases hF_sub k with ⟨i, rfl⟩ | rfl | rfl
      · rw [hF_cast]; exact hEm _
      · rw [hF_n]; exact htm
      · rw [hF_last]; exact (hEm _).diff htm
    · rcases hF_sub k with ⟨i, rfl⟩ | rfl | rfl
      · rw [hF_cast]; exact hEp _
      · rw [hF_n]; exact htp
      · rw [hF_last]; exact hdp
    · rcases hF_sub j with ⟨i₁, rfl⟩ | rfl | rfl <;> rcases hF_sub k with ⟨i₂, rfl⟩ | rfl | rfl
      · rw [hF_cast, hF_cast]; exact hEd fun h ↦ hjk (by simpa using Fin.castSucc_inj.1 h)
      · rw [hF_cast, hF_n]; exact (hEd (Fin.castSucc_lt_last i₁).ne).mono_right hts
      · rw [hF_cast, hF_last]; exact (hEd (Fin.castSucc_lt_last i₁).ne).mono_right Set.sdiff_subset
      · rw [hF_n, hF_cast]; exact ((hEd (Fin.castSucc_lt_last i₂).ne).mono_right hts).symm
      · exact (hjk rfl).elim
      · rw [hF_n, hF_last]; exact disjoint_sdiff_self_right
      · rw [hF_last, hF_cast]
        exact ((hEd (Fin.castSucc_lt_last i₂).ne).mono_right Set.sdiff_subset).symm
      · rw [hF_last, hF_n]; exact disjoint_sdiff_self_left
      · exact (hjk rfl).elim

/-- For `1 ≤ d` and `IsProbDensityOn D ρ`, the weighted Hilbert space `L_2(D, ρ(x) dx)` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_weightedLp [IsProbDensityOn D ρ] (hd : 1 ≤ d) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (weightedL2Measure D ρ)) := by
  intro hfd
  let ν := weightedL2Measure D ρ
  have : NullSingletonClass ν := noAtoms_weightedL2Measure hd
  let N := Module.finrank ℝ (Lp ℝ 2 ν)
  obtain ⟨E, hEm, hEp, hEd⟩ := exists_pairwise_disjoint_measurableSet_pos ν N
  have hpos_real (i : Fin (N + 1)) : 0 < ν.real (E i) :=
    ENNReal.toReal_pos (hEp i).ne' (measure_ne_top ν (E i))
  let v : Fin (N + 1) → Lp ℝ 2 ν := fun i ↦
    (√(ν.real (E i)))⁻¹ • indicatorConstLp 2 (hEm i) (measure_ne_top ν (E i)) (1 : ℝ)
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.2 fun i j ↦ by
    dsimp only [v]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hEm i) (hEm j)]
    by_cases hij : i = j
    · subst hij; simp only [Set.inter_self, ↓reduceIte]
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hpos_real i).le,
        inv_mul_cancel₀ (hpos_real i).ne']
    · simp only [hij, ↓reduceIte]; rw [(hEd hij).inter_eq, measureReal_empty, mul_zero, mul_zero]
  have hcard := hv_orth.linearIndependent.fintype_card_le_finrank
  simp [N] at hcard

end AtomlessAndInfiniteDimensional

/-! ### 2. Ordered Orthonormal Eigensequence of `covOp` -/

section RearrangementHelpers

variable {ι : Type*} {r : ι → ℝ}

private theorem decreasingRearrangement_eq_of_antitone_emb {g : ℕ → ℝ}
    (hg_anti : Antitone g) (hg0 : ∀ n, 0 ≤ g n) (σ : ℕ ↪ ι)
    (hσ : ∀ n, r (σ n) = g n) (hpos : ∀ i, 0 < r i → i ∈ Set.range σ) :
    TauCeti.decreasingRearrangement r = g := by
  classical
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨g 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases le_or_gt (r i) 0 with hi | hi
    · exact hi.trans (hg0 0)
    · obtain ⟨k, rfl⟩ := hpos i hi
      exact (hσ k).trans_le (hg_anti (Nat.zero_le k))
  ext n
  refine le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (hg0 n) (s := (Finset.range n).map σ) (by simp)
      fun i hi ↦ ?_)
    (TauCeti.le_decreasingRearrangement hbdd (s := (Finset.range (n + 1)).map σ) (by simp)
      fun i hi ↦ ?_)
  · rcases le_or_gt (r i) 0 with hi0 | hi0
    · exact hi0.trans (hg0 n)
    · obtain ⟨k, rfl⟩ := hpos i hi0
      have hkn : n ≤ k := not_lt.1 fun hlt ↦
        hi (Finset.mem_map.2 ⟨k, Finset.mem_range.2 hlt, rfl⟩)
      exact (hσ k).trans_le (hg_anti hkn)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    exact (hg_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans_eq (hσ k).symm

private theorem exists_max_of_pos_of_tendsto_cofinite [Nonempty ι]
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ m : ι, ∀ i : ι, r i ≤ r m := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hfin : {i : ι | r i₀ ≤ r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i₀)
  have hi₀_mem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r i₀))
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image hfin.toFinset r ⟨i₀, hi₀_mem⟩
  refine ⟨m, fun i ↦ ?_⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hm_max i hi
  · exact (not_le.1 fun hle ↦ hi (hfin.mem_toFinset.2 hle)).le.trans (hm_max i₀ hi₀_mem)

private theorem exists_equiv_nat_antitone_of_pos [Infinite ι]
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) := by
  classical
  have hmax_compl (s : Finset ι) : ∃ m : {i : ι // i ∉ s}, ∀ j : {i : ι // i ∉ s}, r j ≤ r m := by
    obtain ⟨x, hx⟩ := s.finite_toSet.infinite_compl.nonempty
    have : Nonempty {i : ι // i ∉ s} := ⟨⟨x, hx⟩⟩
    exact exists_max_of_pos_of_tendsto_cofinite (fun j ↦ hpos j.1)
      (hr.comp Subtype.val_injective.tendsto_cofinite)
  choose pick hpick using hmax_compl
  let step : ∀ n : ℕ, Fin n → ι :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (pick (Finset.univ.image prev)).1
  let f : ℕ → ι := fun n ↦ (pick (Finset.univ.image (step n))).1
  have hstep_val (n : ℕ) : ∀ k : Fin n, step n k = f k.1 := by
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k
      change Fin.snoc (α := fun _ ↦ ι) (step n) (f n) k = f k.1
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) k
      rw [Fin.snoc_castSucc, ih j]; rfl
  have hf_notMem (n : ℕ) : f n ∉ Finset.univ.image (step n) :=
    (pick (Finset.univ.image (step n))).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact (hf_notMem b (hab ▸ Finset.mem_image.2 ⟨⟨a, hlt⟩, Finset.mem_univ _,
        hstep_val b ⟨a, hlt⟩⟩)).elim
    · rfl
    · exact (hf_notMem a (hab.symm ▸ Finset.mem_image.2 ⟨⟨b, hlt⟩, Finset.mem_univ _,
        hstep_val a ⟨b, hlt⟩⟩)).elim
  have hf_max (n : ℕ) (i : ι) (hi : ∀ k < n, i ≠ f k) : r i ≤ r (f n) := by
    refine hpick (Finset.univ.image (step n)) ⟨i, fun hmem ↦ ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
    exact hi k.1 k.2 (hstep_val n k)
  have hf_anti : Antitone (r ∘ f) :=
    antitone_nat_of_succ_le fun n ↦ hf_max n (f (n + 1)) fun k hk h_eq ↦
      (Nat.ne_of_gt (Nat.lt_succ_of_lt hk)) (hf_inj h_eq)
  have hf_surj : Function.Surjective f := fun i ↦ by
    by_contra hnot
    have hfin : {j : ι | r i ≤ r j}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i)
    exact Set.infinite_range_of_injective hf_inj <|
      hfin.subset (by rintro _ ⟨n, rfl⟩; exact hf_max n i fun k _ hk ↦ hnot ⟨k, hk.symm⟩)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

private theorem exists_antitone_natEmbedding_of_infinite [Infinite ι]
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ emb : ℕ ↪ ι, (∀ n, r (emb n) = TauCeti.decreasingRearrangement r n) ∧
      ∀ i, 0 < r i → i ∈ Set.range emb := by
  classical
  set S : Set ι := {i : ι | 0 < r i}
  by_cases hfin : S.Finite
  · let _ : Fintype S := hfin.fintype
    let m := Fintype.card S
    let e0 : Fin m ≃ S := (Fintype.equivFin S).symm
    let e : Fin m ≃ S := (Tuple.sortDesc fun j : Fin m ↦ r (e0 j).1).trans e0
    have he_anti : Antitone (fun j : Fin m ↦ r (e j).1) :=
      Tuple.antitone_sortDesc fun j : Fin m ↦ r (e0 j).1
    have hSc_inf : (Sᶜ : Set ι).Infinite := hfin.infinite_compl
    let z : ℕ ↪ (Sᶜ : Set ι) := Set.Infinite.natEmbedding (Sᶜ : Set ι) hSc_inf
    let f : ℕ → ι := fun k ↦ if hk : k < m then (e ⟨k, hk⟩).1 else (z (k - m)).1
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab with ha hb hb
      · have heq : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext hab
        exact Fin.mk.inj_iff.1 (e.injective heq)
      · exact ((z (b - m)).2 (hab ▸ (e ⟨a, ha⟩).2)).elim
      · exact ((z (a - m)).2 (hab.symm ▸ (e ⟨b, hb⟩).2)).elim
      · have hz_eq : z (a - m) = z (b - m) := Subtype.ext hab
        have hsub : a - m = b - m := z.injective hz_eq
        omega
    let emb : ℕ ↪ ι := ⟨f, hf_inj⟩
    have h_zero_compl (x : (Sᶜ : Set ι)) : r x.1 = 0 :=
      le_antisymm (not_lt.1 x.2) (hr₀ x.1)
    have hf_anti : Antitone (r ∘ emb) := by
      intro a b hab
      change r (f b) ≤ r (f a)
      dsimp only [f]
      split_ifs with hb ha ha
      · exact he_anti (Fin.mk_le_mk.2 hab)
      · omega
      · rw [h_zero_compl (z (b - m))]
        exact (e ⟨a, ha⟩).2.le
      · rw [h_zero_compl (z (a - m)), h_zero_compl (z (b - m))]
    have hpos_range : ∀ i, 0 < r i → i ∈ Set.range emb := fun i hi ↦ by
      let idx : Fin m := e.symm ⟨i, hi⟩
      refine ⟨idx.1, ?_⟩
      change f idx.1 = i
      simp only [f, idx.2, dite_true, Fin.eta]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
    have heq := decreasingRearrangement_eq_of_antitone_emb hf_anti (fun n ↦ hr₀ (emb n)) emb
      (fun _ ↦ rfl) hpos_range
    exact ⟨emb, fun n ↦ (congrFun heq n).symm, hpos_range⟩
  · have hS_inf : Infinite S := not_finite_iff_infinite.1 hfin
    obtain ⟨e, he_anti⟩ := exists_equiv_nat_antitone_of_pos (ι := S) (r := fun j : S ↦ r j.1)
      (fun j ↦ j.2) (hr.comp Subtype.val_injective.tendsto_cofinite)
    let emb : ℕ ↪ ι := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hpos_range : ∀ i, 0 < r i → i ∈ Set.range emb := fun i hi ↦
      ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
    have heq := decreasingRearrangement_eq_of_antitone_emb he_anti (fun n ↦ (e n).2.le) emb
      (fun _ ↦ rfl) hpos_range
    exact ⟨emb, fun n ↦ (congrFun heq n).symm, hpos_range⟩

end RearrangementHelpers

section CovEigenvec

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- For `1 ≤ d` and `IsAvgCaseL2Setting D ρ APP μ`, there exists an orthonormal sequence
`η : ℕ → L_2(D, ρ(x) dx)` of eigenvectors of `covOp D ρ APP μ` with eigenvalues
`covEigenvalue D ρ APP μ k` whose orthogonal complement lies in `ker (covOp D ρ APP μ)`. -/
theorem exists_orthonormal_covEigenvec [h : IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    ∃ η : ℕ → Lp ℝ 2 (weightedL2Measure D ρ),
      Orthonormal ℝ η ∧
      (∀ k, covOp D ρ APP μ (η k) = covEigenvalue D ρ APP μ k • η k) ∧
      (Submodule.span ℝ (Set.range η))ᗮ ≤ LinearMap.ker (covOp D ρ APP μ).toLinearMap := by
  have := h.toIsProbDensityOn
  have hpos : (covOp D ρ APP μ).IsPositive := isPositive_covOp D ρ APP μ
  have hfin : (covOp D ρ APP μ).nuclearENorm ≠ ∞ := by
    rw [← lt_top_iff_ne_top]
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using covOp_mem_traceClass D ρ APP μ
  have hcomp : IsCompactOperator (covOp D ρ APP μ) :=
    (covOp D ρ APP μ).isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, lam, hb_coe, hev⟩ :=
    (covOp D ρ APP μ).exists_hilbertBasis_forall_hasEigenvector hcomp hpos.isSymmetric
  have hC_apply (i : s) : covOp D ρ APP μ (b i) = lam i • b i := by
    rw [congrFun hb_coe i]; exact (hev i).apply_eq_smul
  have hlam₀ (i : s) : 0 ≤ lam i := by
    have hi := hpos.re_inner_nonneg_right (b i)
    rw [RCLike.re_to_real, hC_apply i, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] at hi
    linarith
  have hnorm_apply (i : s) : ‖covOp D ρ APP μ (b i)‖ = lam i := by
    rw [hC_apply i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hlam₀ i)]
  have hlam_null : Tendsto lam cofinite (𝓝 0) := by
    simpa only [hnorm_apply] using b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hs_inf : Infinite s := by
    by_contra hs_fin
    have : Fintype s := @Fintype.ofFinite s (not_infinite_iff_finite.1 hs_fin)
    have htop : Submodule.span ℝ (Set.range b) = ⊤ := eq_top_iff.2 fun x _ ↦ by
      rw [← (b.hasSum_repr x).tsum_eq, tsum_fintype]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    exact not_finiteDimensional_weightedLp hd (Module.Finite.equiv (LinearEquiv.ofTop _ htop))
  have horth_C : Pairwise fun i j : s ↦ ⟪covOp D ρ APP μ (b i), covOp D ρ APP μ (b j)⟫_ℝ = 0 :=
    fun i j hij ↦ by
      dsimp only; rw [hC_apply i, hC_apply j, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hsing_eq (k : ℕ) : covEigenvalue D ρ APP μ k = TauCeti.decreasingRearrangement lam k := by
    rw [covEigenvalue_def, b.singularValue_eq_decreasingRearrangement horth_C k]
    simp_rw [hnorm_apply]
  obtain ⟨emb, hemb_val, hemb_pos⟩ := exists_antitone_natEmbedding_of_infinite hlam₀ hlam_null
  refine ⟨fun k ↦ b (emb k), b.orthonormal.comp emb emb.injective, fun k ↦ ?_, fun g hg ↦ ?_⟩
  · rw [hC_apply (emb k), hemb_val k, ← hsing_eq k]
  · rw [LinearMap.mem_ker]
    change covOp D ρ APP μ g = 0
    have hsum := (covOp D ρ APP μ).hasSum_smul_repr_of_apply_eq_smul b lam hC_apply g
    have hterm_zero (i : s) : lam i • b.repr g i • b i = 0 := by
      rcases eq_or_lt_of_le (hlam₀ i) with hi0 | hipos
      · rw [← hi0, zero_smul]
      · obtain ⟨k, rfl⟩ := hemb_pos i hipos
        have hinner : ⟪b (emb k), g⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hg (b (emb k)) (Submodule.subset_span ⟨k, rfl⟩)
        rw [b.repr_apply_apply, hinner, zero_smul, smul_zero]
    exact hsum.unique (by simp_rw [hterm_zero]; exact hasSum_zero)

/-- Ordered orthonormal eigensequence `η_{k, d}` of the covariance operator `covOp D ρ APP μ` in
`L_2(D, ρ(x) dx)` for `1 ≤ d`, paired with the decreasing eigenvalues `covEigenvalue D ρ APP μ k`
and spanning a subspace whose orthogonal complement lies in `LinearMap.ker (covOp D ρ APP μ)`. -/
noncomputable def covEigenvec [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    ℕ → Lp ℝ 2 (weightedL2Measure D ρ) :=
  (exists_orthonormal_covEigenvec D ρ APP μ hd).choose

theorem covEigenvec_def [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    covEigenvec D ρ APP μ hd = (exists_orthonormal_covEigenvec D ρ APP μ hd).choose := (rfl)

/-- The sequence `covEigenvec D ρ APP μ hd` is orthonormal in `L_2(D, ρ(x) dx)`. -/
theorem orthonormal_covEigenvec [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    Orthonormal ℝ (covEigenvec D ρ APP μ hd) :=
  (exists_orthonormal_covEigenvec D ρ APP μ hd).choose_spec.1

/-- Each `covEigenvec D ρ APP μ hd k` is an eigenvector of `covOp D ρ APP μ` with eigenvalue
`covEigenvalue D ρ APP μ k`. -/
@[simp, grind =]
theorem covOp_covEigenvec [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (k : ℕ) :
    covOp D ρ APP μ (covEigenvec D ρ APP μ hd k) =
      covEigenvalue D ρ APP μ k • covEigenvec D ρ APP μ hd k :=
  (exists_orthonormal_covEigenvec D ρ APP μ hd).choose_spec.2.1 k

/-- Every vector in `L_2(D, ρ(x) dx)` orthogonal to the span of `covEigenvec D ρ APP μ hd` belongs
to the kernel of `covOp D ρ APP μ`. -/
theorem orthogonal_span_covEigenvec_le_ker_covOp [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    (Submodule.span ℝ (Set.range (covEigenvec D ρ APP μ hd)))ᗮ ≤
      LinearMap.ker (covOp D ρ APP μ).toLinearMap :=
  (exists_orthonormal_covEigenvec D ρ APP μ hd).choose_spec.2.2

/-- When `covOp D ρ APP μ` has trivial kernel, `covEigenvec D ρ APP μ hd` forms a `ℕ`-indexed
Hilbert basis of `L_2(D, ρ(x) dx)`. -/
noncomputable def covEigenbasisOfKerEqBot [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (hker : LinearMap.ker (covOp D ρ APP μ).toLinearMap = ⊥) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (weightedL2Measure D ρ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_covEigenvec D ρ APP μ hd)
    (le_bot_iff.1 ((orthogonal_span_covEigenvec_le_ker_covOp D ρ APP μ hd).trans_eq hker))

theorem covEigenbasisOfKerEqBot_def [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (hker : LinearMap.ker (covOp D ρ APP μ).toLinearMap = ⊥) :
    covEigenbasisOfKerEqBot D ρ APP μ hd hker =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_covEigenvec D ρ APP μ hd)
        (le_bot_iff.1 ((orthogonal_span_covEigenvec_le_ker_covOp D ρ APP μ hd).trans_eq hker)) :=
  (rfl)

@[simp, grind =]
theorem coe_covEigenbasisOfKerEqBot [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (hker : LinearMap.ker (covOp D ρ APP μ).toLinearMap = ⊥) :
    ⇑(covEigenbasisOfKerEqBot D ρ APP μ hd hker) = covEigenvec D ρ APP μ hd :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end CovEigenvec

/-! ### 3. Optimal Linear Algorithm and Minimal Average-Case Error for `InfoClass.all` -/

section OptimalLinearAlgorithm

variable {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (ρ : D → ℝ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [FunLike F D ℝ]
  (APP : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)) (μ : Measure F)

/-- Optimal `n`-term linear approximation algorithm `A^*_{n, d}(f) = ∑_{k < n} ⟪APP f, η_k⟫ η_k`
projecting `APP f` onto the top `n` eigenvectors of `covOp D ρ APP μ`. -/
noncomputable def optimalLinearAlgo [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) (f : F) :
    Lp ℝ 2 (weightedL2Measure D ρ) :=
  ∑ k ∈ Finset.range n, ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ • covEigenvec D ρ APP μ hd k

theorem optimalLinearAlgo_def [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) (f : F) :
    optimalLinearAlgo D ρ APP μ hd n f =
      ∑ k ∈ Finset.range n,
        ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ • covEigenvec D ρ APP μ hd k := (rfl)

@[simp] theorem optimalLinearAlgo_zero [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (f : F) :
    optimalLinearAlgo D ρ APP μ hd 0 f = 0 := by simp [optimalLinearAlgo_def]

/-- Continuous linear information functionals `i ↦ (f ↦ ⟪η_i, APP f⟫)` used by `optimalLinearAlgo`.
-/
noncomputable def optimalLinearInfo [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    Fin n → StrongDual ℝ F :=
  fun i ↦ (innerSL ℝ (covEigenvec D ρ APP μ hd i.1)).comp APP

theorem optimalLinearInfo_def [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    optimalLinearInfo D ρ APP μ hd n =
      fun i ↦ (innerSL ℝ (covEigenvec D ρ APP μ hd i.1)).comp APP := (rfl)

@[simp, grind =] theorem optimalLinearInfo_apply [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (n : ℕ) (i : Fin n) (f : F) :
    optimalLinearInfo D ρ APP μ hd n i f = ⟪covEigenvec D ρ APP μ hd i.1, APP f⟫_ℝ := (rfl)

/-- Linear reconstruction map `y ↦ ∑_{i : Fin n} y_i η_i` paired with `optimalLinearInfo`. -/
noncomputable def optimalLinearRecon [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ) :=
  fun y ↦ ∑ i : Fin n, y i • covEigenvec D ρ APP μ hd i.1

theorem optimalLinearRecon_def [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    optimalLinearRecon D ρ APP μ hd n =
      fun y ↦ ∑ i : Fin n, y i • covEigenvec D ρ APP μ hd i.1 := (rfl)

@[simp, grind =] theorem optimalLinearRecon_apply [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (n : ℕ) (y : Fin n → ℝ) :
    optimalLinearRecon D ρ APP μ hd n y = ∑ i : Fin n, y i • covEigenvec D ρ APP μ hd i.1 := (rfl)

/-- `optimalLinearAlgo` factors as `optimalLinearRecon` composed with `optimalLinearInfo`. -/
theorem optimalLinearAlgo_eq_recon_info [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ)
    (f : F) :
    optimalLinearAlgo D ρ APP μ hd n f =
      optimalLinearRecon D ρ APP μ hd n (fun i ↦ optimalLinearInfo D ρ APP μ hd n i f) := by
  rw [optimalLinearAlgo_def, optimalLinearRecon_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [optimalLinearInfo_apply, real_inner_comm]

/-- The linear reconstruction map `optimalLinearRecon` is strongly measurable. -/
theorem stronglyMeasurable_optimalLinearRecon [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (n : ℕ) : StronglyMeasurable (optimalLinearRecon D ρ APP μ hd n) := by
  rw [optimalLinearRecon_def]
  exact (by fun_prop : Continuous fun y : Fin n → ℝ ↦
    ∑ i : Fin n, y i • covEigenvec D ρ APP μ hd i.1).stronglyMeasurable

/-- The optimal linear approximation `optimalLinearAlgo D ρ APP μ hd n` is square-integrable with
respect to `μ`. -/
theorem memLp_optimalLinearAlgo [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    MemLp (optimalLinearAlgo D ρ APP μ hd n) 2 μ := by
  let S : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ) :=
    ∑ k ∈ Finset.range n,
      ((innerSL ℝ (covEigenvec D ρ APP μ hd k)).comp APP).smulRight (covEigenvec D ρ APP μ hd k)
  have hS_eq : optimalLinearAlgo D ρ APP μ hd n = ⇑S := funext fun f ↦ by
    simp only [optimalLinearAlgo_def, S, sum_apply, smulRight_apply, comp_apply,
      innerSL_apply_apply, real_inner_comm (APP f)]
  rw [hS_eq]
  exact S.comp_memLp' (IsAvgCaseL2Setting.memLp_id_two D ρ APP μ)

/-- For every `k < n` and `f : F`, the residual `APP f - optimalLinearAlgo D ρ APP μ hd n f` is
orthogonal to `covEigenvec D ρ APP μ hd k` in `L_2(D, ρ(x) dx)`. -/
theorem inner_app_sub_optimalLinearAlgo_covEigenvec_eq_zero [IsAvgCaseL2Setting D ρ APP μ]
    (hd : 1 ≤ d) {n k : ℕ} (hk : k < n) (f : F) :
    ⟪APP f - optimalLinearAlgo D ρ APP μ hd n f, covEigenvec D ρ APP μ hd k⟫_ℝ = 0 := by
  have hη := orthonormal_covEigenvec D ρ APP μ hd
  rw [inner_sub_left, optimalLinearAlgo_def, sum_inner]
  simp_rw [inner_smul_left, RCLike.conj_to_real]
  rw [Finset.sum_eq_single k
    (fun j _ hjk ↦ by rw [hη.2 hjk, mul_zero])
    (fun hk' ↦ (hk' (Finset.mem_range.2 hk)).elim),
    real_inner_self_eq_norm_sq, hη.1 k, one_pow, mul_one, sub_self]

/-- Exact mean-square error of `optimalLinearAlgo`: for all `1 ≤ d` and `n : ℕ`,
`∫ f, ‖APP f - optimalLinearAlgo D ρ APP μ hd n f‖ ^ 2 ∂μ = ∑' k, covEigenvalue D ρ APP μ (n + k)`.
-/
theorem integral_norm_app_sub_optimalLinearAlgo_sq [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (n : ℕ) :
    ∫ f, ‖APP f - optimalLinearAlgo D ρ APP μ hd n f‖ ^ 2 ∂μ =
      ∑' k, covEigenvalue D ρ APP μ (n + k) := by
  have hη : Orthonormal ℝ (covEigenvec D ρ APP μ hd) := orthonormal_covEigenvec D ρ APP μ hd
  have hpyth (f : F) :
      ‖APP f - optimalLinearAlgo D ρ APP μ hd n f‖ ^ 2 =
        ‖APP f‖ ^ 2 - ∑ k ∈ Finset.range n, ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ ^ 2 := by
    have horth :
        ⟪optimalLinearAlgo D ρ APP μ hd n f, APP f - optimalLinearAlgo D ρ APP μ hd n f⟫_ℝ = 0 := by
      nth_rw 1 [optimalLinearAlgo_def]; rw [sum_inner]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real,
        ← real_inner_comm (covEigenvec D ρ APP μ hd k) (APP f - optimalLinearAlgo D ρ APP μ hd n f),
        inner_app_sub_optimalLinearAlgo_covEigenvec_eq_zero D ρ APP μ hd (Finset.mem_range.1 hk) f,
        mul_zero]
    have hP_sq :
        ‖optimalLinearAlgo D ρ APP μ hd n f‖ ^ 2 =
          ∑ k ∈ Finset.range n, ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ ^ 2 := by
      rw [optimalLinearAlgo_def,
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ) fun i _ j _ hij ↦ by
          dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            hη.2 hij, mul_zero, mul_zero]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_smul, hη.1 k, mul_one, Real.norm_eq_abs, sq_abs]
    have hadd := @norm_add_sq_real _ _ _
      (optimalLinearAlgo D ρ APP μ hd n f) (APP f - optimalLinearAlgo D ρ APP μ hd n f)
    rw [add_sub_cancel, horth, hP_sq] at hadd; linarith
  simp_rw [hpyth]
  have happ_lp := IsAvgCaseL2Setting.memLp_app_two D ρ APP μ
  have hint_app : Integrable (fun f ↦ ‖APP f‖ ^ 2) μ := happ_lp.integrable_norm_pow (by norm_num)
  have hint_k (k : ℕ) : Integrable (fun f ↦ ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (happ_lp.inner_const (𝕜 := ℝ) (covEigenvec D ρ APP μ hd k)).integrable_norm_pow
        (p := 2) (by norm_num)
  rw [integral_sub hint_app (integrable_finsetSum _ fun k _ ↦ hint_k k),
    integral_finsetSum _ fun k _ ↦ hint_k k]
  have hterm (k : ℕ) :
      ∫ f, ⟪APP f, covEigenvec D ρ APP μ hd k⟫_ℝ ^ 2 ∂μ = covEigenvalue D ρ APP μ k := by
    have hcov := inner_covOp D ρ APP μ (covEigenvec D ρ APP μ hd k) (covEigenvec D ρ APP μ hd k)
    rw [covOp_covEigenvec D ρ APP μ hd k, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hη.1 k, one_pow, mul_one] at hcov
    simpa only [sq] using hcov.symm
  simp_rw [hterm]
  have hsum := summable_covEigenvalue D ρ APP μ
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hshift : (∑' k, covEigenvalue D ρ APP μ (k + n)) = ∑' k, covEigenvalue D ρ APP μ (n + k) :=
    tsum_congr fun k ↦ congrArg (covEigenvalue D ρ APP μ) (Nat.add_comm k n)
  rw [← initialErrorSq_def, ← tsum_covEigenvalue D ρ APP μ, ← hsplit, hshift]
  ring

private lemma exists_orthonormal_dual_lift [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    (L : Fin n → StrongDual ℝ F) :
    ∃ (r : ℕ) (_ : r ≤ n) (ℓ : Fin r → StrongDual ℝ F) (M : (Fin r → ℝ) → (Fin n → ℝ)),
      (∀ j k : Fin r, ∫ f, ℓ j f * ℓ k f ∂μ = if j = k then 1 else 0) ∧
      Measurable M ∧
      ∀ᵐ f ∂μ, (fun i ↦ L i f) = M (fun j ↦ ℓ j f) := by
  have hid_lp : MemLp (id : F → F) 2 μ := IsAvgCaseL2Setting.memLp_id_two D ρ APP μ
  have hφ_lp (φd : StrongDual ℝ F) : MemLp (⇑φd) 2 μ := φd.comp_memLp' hid_lp
  let toL2 : StrongDual ℝ F →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun φd ↦ (hφ_lp φd).toLp ⇑φd
      map_add' := fun φ₁ φ₂ ↦
        (MemLp.toLp_congr (hφ_lp (φ₁ + φ₂)) ((hφ_lp φ₁).add (hφ_lp φ₂))
          (ae_of_all _ fun _ ↦ rfl)).trans (MemLp.toLp_add (hφ_lp φ₁) (hφ_lp φ₂))
      map_smul' := fun c φd ↦ by
        rw [RingHom.id_apply]
        exact (MemLp.toLp_congr (hφ_lp (c • φd)) ((hφ_lp φd).const_smul c)
          (ae_of_all _ fun _ ↦ rfl)).trans (MemLp.toLp_const_smul c (hφ_lp φd)) }
  let W_dual : Submodule ℝ (StrongDual ℝ F) := Submodule.span ℝ (Set.range L)
  have : FiniteDimensional ℝ W_dual := FiniteDimensional.span_of_finite ℝ (Set.finite_range L)
  have hW_dual_le : Module.finrank ℝ W_dual ≤ n := (finrank_range_le_card L).trans (by simp)
  let W : Submodule ℝ (Lp ℝ 2 μ) := W_dual.map toL2
  have : FiniteDimensional ℝ W := Module.Finite.map W_dual toL2
  let r := Module.finrank ℝ W
  have hr_le_n : r ≤ n := (Submodule.finrank_map_le toL2 W_dual).trans hW_dual_le
  let bW : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
  have hlift (j : Fin r) : ∃ φd : StrongDual ℝ F, toL2 φd = (bW j : Lp ℝ 2 μ) := by
    obtain ⟨φd, _, hφd⟩ := Submodule.mem_map.1 (bW j).2
    exact ⟨φd, hφd⟩
  choose ℓ hℓ using hlift
  have hℓ_orth (j k : Fin r) : ∫ f, ℓ j f * ℓ k f ∂μ = if j = k then 1 else 0 := by
    have hin : ⟪toL2 (ℓ j), toL2 (ℓ k)⟫_ℝ = if j = k then 1 else 0 := by
      rw [hℓ j, hℓ k]
      exact orthonormal_iff_ite.1 (bW.orthonormal.comp_linearIsometry W.subtypeₗᵢ) j k
    rw [← hin, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hφ_lp (ℓ j)).coeFn_toLp, (hφ_lp (ℓ k)).coeFn_toLp] with f hj hk
    have hj' : (toL2 (ℓ j)) f = ℓ j f := hj
    have hk' : (toL2 (ℓ k)) f = ℓ k f := hk
    rw [hj', hk', RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  let c : Fin n → Fin r → ℝ := fun i j ↦
    bW.repr ⟨toL2 (L i), Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)⟩ j
  let M : (Fin r → ℝ) → (Fin n → ℝ) := fun y i ↦ ∑ j : Fin r, c i j * y j
  have hM_meas : Measurable M := (by fun_prop : Continuous M).measurable
  refine ⟨r, hr_le_n, ℓ, M, hℓ_orth, hM_meas, ?_⟩
  have hi_ae (i : Fin n) : ∀ᵐ f ∂μ, L i f = ∑ j : Fin r, c i j * ℓ j f := by
    let w : W := ⟨toL2 (L i), Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hrepr : toL2 (L i) = toL2 (∑ j : Fin r, c i j • ℓ j) := by
      have hw := congrArg W.subtype (bW.sum_repr w)
      rw [map_sum] at hw
      simp only [Submodule.coe_subtype, SetLike.val_smul] at hw
      rw [show (w : Lp ℝ 2 μ) = toL2 (L i) from rfl] at hw
      rw [← hw, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, hℓ j]
    let ψd : StrongDual ℝ F := L i - ∑ j : Fin r, c i j • ℓ j
    have hzero : (hφ_lp ψd).toLp ⇑ψd = 0 := by
      change toL2 ψd = 0; rw [map_sub, hrepr, sub_self]
    have hae0 : (⇑ψd : F → ℝ) =ᵐ[μ] 0 :=
      (hφ_lp ψd).coeFn_toLp.symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℝ 2 μ)
    filter_upwards [hae0] with f hf
    exact sub_eq_zero.1 (by simpa [ψd, sub_apply, sum_apply, smul_apply] using hf)
  filter_upwards [ae_all_iff.2 hi_ae] with f hf
  ext i; exact hf i

private lemma integral_norm_residual_sq_le_of_orthonormal_dual [h : IsAvgCaseL2Setting D ρ APP μ]
    {n r : ℕ} {L : Fin n → StrongDual ℝ F} {ℓ : Fin r → StrongDual ℝ F}
    {M : (Fin r → ℝ) → (Fin n → ℝ)}
    (hℓ_orth : ∀ j k : Fin r, ∫ f, ℓ j f * ℓ k f ∂μ = if j = k then 1 else 0)
    (hM_meas : Measurable M) (hL_ae : ∀ᵐ f ∂μ, (fun i ↦ L i f) = M (fun j ↦ ℓ j f))
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)} (hφ : StronglyMeasurable φ)
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    ∃ (u : Fin r → Lp ℝ 2 (weightedL2Measure D ρ))
      (T : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ)),
      (∀ f, T f ∈ Submodule.span ℝ (Set.range u)) ∧
      ∫ f, ‖APP f - T f‖ ^ 2 ∂μ ≤ ∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ := by
  have := h.toIsProbDensityOn
  have := h.toIsGaussian
  let G := Lp ℝ 2 (weightedL2Measure D ρ)
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hid_lp : MemLp (id : F → F) 2 μ := IsAvgCaseL2Setting.memLp_id_two D ρ APP μ
  have hid_int : Integrable (id : F → F) μ := IsAvgCaseL2Setting.integrable_id D ρ APP μ
  have happ_lp : MemLp APP 2 μ := IsAvgCaseL2Setting.memLp_app_two D ρ APP μ
  have hℓ_lp (j : Fin r) : MemLp (fun f ↦ ℓ j f) 2 μ := (ℓ j).comp_memLp' hid_lp
  have h_smul_int (j : Fin r) : Integrable (fun h ↦ (ℓ j h) • APP h) μ :=
    memLp_one_iff_integrable.1 ((hℓ_lp j).smul happ_lp)
  let u : Fin r → G := fun j ↦ ∫ h, (ℓ j h) • APP h ∂μ
  let T : F →L[ℝ] G := ∑ j : Fin r, (ℓ j).smulRight (u j)
  let R : F →L[ℝ] G := APP - T
  have hT_mem (f : F) : T f ∈ Submodule.span ℝ (Set.range u) := by
    simp only [T, sum_apply, smulRight_apply]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h_inner_u (g : G) (j : Fin r) : ⟪g, u j⟫_ℝ = ∫ h, ℓ j h * ⟪g, APP h⟫_ℝ ∂μ := by
    change (innerSL ℝ g) (∫ h, (ℓ j h) • APP h ∂μ) = _
    rw [← (innerSL ℝ g).integral_comp_comm (h_smul_int j)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [innerSL_apply_apply, inner_smul_right])
  have h_cov_zero (g : G) (k : Fin r) :
      cov[fun f ↦ ⟪g, R f⟫_ℝ, fun f ↦ ℓ k f; μ] = 0 := by
    have hX_lp : MemLp (fun f ↦ ⟪g, R f⟫_ℝ) 2 μ := ((innerSL ℝ g).comp R).comp_memLp' hid_lp
    rw [covariance_eq_sub hX_lp (hℓ_lp k)]
    have hY_mean : ∫ f, ℓ k f ∂μ = 0 := by
      rw [(ℓ k).integral_comp_comm (φ := fun f ↦ f) hid_int,
        IsAvgCaseL2Setting.mean_zero (D := D) (ρ := ρ) (APP := APP), map_zero]
    rw [hY_mean, mul_zero, sub_zero]
    have hexp (f : F) :
        ⟪g, R f⟫_ℝ * ℓ k f =
          ℓ k f * ⟪g, APP f⟫_ℝ - ∑ j : Fin r, (ℓ j f * ℓ k f) * ⟪g, u j⟫_ℝ := by
      simp only [R, T, sub_apply, sum_apply, smulRight_apply, inner_sub_right, inner_sum,
        inner_smul_right, sub_mul, Finset.sum_mul]
      rw [mul_comm ⟪g, APP f⟫_ℝ]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Pi.mul_apply, hexp]
    have hint1 : Integrable (fun f ↦ ℓ k f * ⟪g, APP f⟫_ℝ) μ :=
      ((hℓ_lp k).integrable_mul (((innerSL ℝ g).comp APP).comp_memLp' hid_lp)).congr
        (ae_of_all _ fun _ ↦ rfl)
    have hint2 (j : Fin r) : Integrable (fun f ↦ (ℓ j f * ℓ k f) * ⟪g, u j⟫_ℝ) μ :=
      (((hℓ_lp j).integrable_mul (hℓ_lp k)).mul_const ⟪g, u j⟫_ℝ).congr
        (ae_of_all _ fun _ ↦ rfl)
    rw [integral_sub hint1 (integrable_finsetSum _ fun j _ ↦ hint2 j),
      ← h_inner_u g k, integral_finsetSum _ fun j _ ↦ hint2 j]
    have hsum_eq : ∑ j : Fin r, ∫ f, (ℓ j f * ℓ k f) * ⟪g, u j⟫_ℝ ∂μ = ⟪g, u k⟫_ℝ := by
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [integral_mul_const, hℓ_orth j k]; simp [hjk])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim),
        integral_mul_const, hℓ_orth k k]
      simp
    rw [hsum_eq, sub_self]
  let Λr : F →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r ↦ ℝ)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi ℓ
  have hgauss_pair : HasGaussianLaw (fun f ↦ (R f, Λr f)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (R.prod Λr)
  have hind_Λr : IndepFun R Λr μ :=
    hgauss_pair.indepFun_of_covariance_inner fun g y ↦ by
      have hgR_lp : MemLp (fun f ↦ ⟪g, R f⟫_ℝ) 2 μ := ((innerSL ℝ g).comp R).comp_memLp' hid_lp
      have hy_lp (k : Fin r) : MemLp (fun f ↦ y k * ℓ k f) 2 μ := (hℓ_lp k).const_mul (y k)
      have hy_eq : (fun f ↦ ⟪y, Λr f⟫_ℝ) = fun f ↦ ∑ k : Fin r, y k * ℓ k f := by
        ext f; rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Λr, RCLike.inner_apply, mul_comm]
      rw [hy_eq, covariance_fun_sum_right hy_lp hgR_lp]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [covariance_const_mul_right, h_cov_zero g k, mul_zero]
  have hind_eval : IndepFun R (fun f j ↦ ℓ j f) μ := by
    have heq : (fun f j ↦ ℓ j f) = WithLp.ofLp ∘ Λr := by ext f j; rfl
    rw [heq]
    exact hind_Λr.comp measurable_id (PiLp.continuous_ofLp 2 _).measurable
  let ψ : (Fin r → ℝ) → G := fun y ↦ (∑ j : Fin r, y j • u j) - φ (M y)
  have hψ_meas : Measurable ψ :=
    (by fun_prop : Continuous fun y : Fin r → ℝ ↦ ∑ j : Fin r, y j • u j).measurable.sub
      (hφ.comp_measurable hM_meas).measurable
  let Δ : F → G := fun f ↦ ψ (fun j ↦ ℓ j f)
  have hRΔ_indep : IndepFun R Δ μ := hind_eval.comp measurable_id hψ_meas
  have hφM_ae : (fun f ↦ φ (fun i ↦ L i f)) =ᵐ[μ] fun f ↦ φ (M (fun j ↦ ℓ j f)) :=
    hL_ae.mono fun f hf ↦ congrArg φ hf
  have hΔ_lp : MemLp Δ 2 μ :=
    ((T.comp_memLp' hid_lp).sub (hm.ae_eq hφM_ae)).ae_eq
      (ae_of_all _ fun f ↦ by simp [Δ, ψ, T, sum_apply, smulRight_apply])
  have hR_lp : MemLp R 2 μ := R.comp_memLp' hid_lp
  have hR_mean : μ[R] = 0 := by
    rw [R.integral_comp_comm (φ := fun f ↦ f) hid_int,
      IsAvgCaseL2Setting.mean_zero (D := D) (ρ := ρ) (APP := APP), map_zero]
  let B_inner : G →L[ℝ] G →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (fun x y : G ↦ ⟪x, y⟫_ℝ)
        (fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y)
        (fun c x y ↦ by simp [inner_smul_left])
        (fun x y₁ y₂ ↦ inner_add_right x y₁ y₂)
        (fun c x y ↦ by simp [inner_smul_right]))
      1 (fun x y ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_real_inner_le_norm x y)
  have hB_apply (x y : G) : B_inner x y = ⟪x, y⟫_ℝ := rfl
  have hcross_zero : ∫ f, ⟪R f, Δ f⟫_ℝ ∂μ = 0 := by
    simp_rw [← hB_apply]
    rw [hRΔ_indep.integral_bilin (hR_lp.integrable one_le_two) (hΔ_lp.integrable one_le_two)
      B_inner, hR_mean, map_zero, zero_apply]
  refine ⟨u, T, hT_mem, ?_⟩
  have hae_sum :
      (fun f ↦ ‖APP f - φ (fun i ↦ L i f)‖ ^ 2) =ᵐ[μ] fun f ↦ ‖R f + Δ f‖ ^ 2 :=
    hφM_ae.mono fun f hf ↦ by
      dsimp only at hf ⊢; rw [hf]
      exact congrArg (fun z : G ↦ ‖z‖ ^ 2) (by simp [R, T, Δ, ψ, sum_apply, smulRight_apply])
  rw [integral_congr_ae hae_sum]
  simp_rw [norm_add_sq_real]
  have hint_R : Integrable (fun f ↦ ‖R f‖ ^ 2) μ := hR_lp.integrable_norm_pow (by norm_num)
  have hint_Δ : Integrable (fun f ↦ ‖Δ f‖ ^ 2) μ := hΔ_lp.integrable_norm_pow (by norm_num)
  have hint_cross : Integrable (fun f ↦ 2 * ⟪R f, Δ f⟫_ℝ) μ := by
    simp_rw [← hB_apply]
    exact (hRΔ_indep.integrable_bilin (hR_lp.integrable one_le_two) (hΔ_lp.integrable one_le_two)
      B_inner).const_mul 2
  rw [integral_add (hint_R.fun_add hint_cross) hint_Δ, integral_add hint_R hint_cross,
    integral_const_mul, hcross_zero, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun a ↦ sq_nonneg ‖Δ a‖)

private lemma tsum_covEigenvalue_le_integral_norm_sub_span_sq [h : IsAvgCaseL2Setting D ρ APP μ]
    {n r : ℕ} (hr_le_n : r ≤ n) (u : Fin r → Lp ℝ 2 (weightedL2Measure D ρ))
    (T : F →L[ℝ] Lp ℝ 2 (weightedL2Measure D ρ))
    (hT_mem : ∀ f, T f ∈ Submodule.span ℝ (Set.range u)) :
    ∑' k, covEigenvalue D ρ APP μ (n + k) ≤ ∫ f, ‖APP f - T f‖ ^ 2 ∂μ := by
  have := h.toIsProbDensityOn
  let G := Lp ℝ 2 (weightedL2Measure D ρ)
  let U : Submodule ℝ G := Submodule.span ℝ (Set.range u)
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let m := Module.finrank ℝ U
  have hm_le_n : m ≤ n := (finrank_range_le_card u).trans (by simpa using hr_le_n)
  let bU : OrthonormalBasis (Fin m) ℝ U := stdOrthonormalBasis ℝ U
  let v : Fin m → G := fun p ↦ (bU p : G)
  have hv : Orthonormal ℝ v := bU.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  have hpt_le (f : F) : ‖APP f‖ ^ 2 - ∑ p : Fin m, ⟪APP f, v p⟫_ℝ ^ 2 ≤ ‖APP f - T f‖ ^ 2 := by
    let P_U : G := ∑ p : Fin m, ⟪APP f, v p⟫_ℝ • v p
    have hTf_eq : T f = ∑ p : Fin m, ⟪T f, v p⟫_ℝ • v p := by
      have hw := congrArg U.subtype (bU.sum_repr ⟨T f, hT_mem f⟩)
      rw [map_sum] at hw
      simp only [Submodule.coe_subtype, SetLike.val_smul, bU.repr_apply_apply] at hw
      nth_rw 1 [← hw]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [v]
      rw [Submodule.coe_inner, real_inner_comm]
    have horth_res (p : Fin m) : ⟪APP f - P_U, v p⟫_ℝ = 0 := by
      simp only [P_U, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
      rw [Finset.sum_eq_single p (fun q _ hqp ↦ by rw [hv.2 hqp, mul_zero])
        (fun hp ↦ (hp (Finset.mem_univ p)).elim),
        real_inner_self_eq_norm_sq, hv.1 p, one_pow, mul_one, sub_self]
    have horth_diff : ⟪APP f - P_U, P_U - T f⟫_ℝ = 0 := by
      have hdiff : P_U - T f = ∑ p : Fin m, (⟪APP f, v p⟫_ℝ - ⟪T f, v p⟫_ℝ) • v p := by
        nth_rw 1 [hTf_eq]; dsimp only [P_U]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ (sub_smul _ _ _).symm
      rw [hdiff, inner_sum]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [inner_smul_right, horth_res p, mul_zero]
    have hpyth1 := @norm_add_sq_real G _ _ (APP f - P_U) (P_U - T f)
    rw [show (APP f - P_U) + (P_U - T f) = APP f - T f by abel, horth_diff] at hpyth1
    have horth_P : ⟪P_U, APP f - P_U⟫_ℝ = 0 := by
      nth_rw 1 [show P_U = ∑ p : Fin m, ⟪APP f, v p⟫_ℝ • v p from rfl]; rw [sum_inner]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, ← real_inner_comm (v p) (APP f - P_U),
        horth_res p, mul_zero]
    have hPU_sq : ‖P_U‖ ^ 2 = ∑ p : Fin m, ⟪APP f, v p⟫_ℝ ^ 2 := by
      rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ) fun p _ q _ hpq ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          hv.2 hpq, mul_zero, mul_zero]]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [norm_smul, hv.1 p, mul_one, Real.norm_eq_abs, sq_abs]
    have hpyth2 := @norm_add_sq_real G _ _ P_U (APP f - P_U)
    rw [add_sub_cancel, horth_P, hPU_sq] at hpyth2; nlinarith [sq_nonneg ‖P_U - T f‖]
  have happ_lp := IsAvgCaseL2Setting.memLp_app_two D ρ APP μ
  have hR_lp : MemLp (fun f ↦ APP f - T f) 2 μ :=
    (APP - T).comp_memLp' (IsAvgCaseL2Setting.memLp_id_two D ρ APP μ)
  have hint_app : Integrable (fun f ↦ ‖APP f‖ ^ 2) μ := happ_lp.integrable_norm_pow (by norm_num)
  have hint_vp (p : Fin m) : Integrable (fun f ↦ ⟪APP f, v p⟫_ℝ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (happ_lp.inner_const (𝕜 := ℝ) (v p)).integrable_norm_pow (p := 2) (by norm_num)
  have hint_R_le :
      initialErrorSq D ρ APP μ - ∑ p : Fin m, ⟪covOp D ρ APP μ (v p), v p⟫_ℝ ≤
        ∫ f, ‖APP f - T f‖ ^ 2 ∂μ := by
    have hmono := integral_mono (f := fun f ↦ ‖APP f‖ ^ 2 - ∑ p : Fin m, ⟪APP f, v p⟫_ℝ ^ 2)
      (hint_app.sub (integrable_finsetSum _ fun p _ ↦ hint_vp p))
      (hR_lp.integrable_norm_pow (by norm_num)) hpt_le
    rw [integral_sub hint_app (integrable_finsetSum _ fun p _ ↦ hint_vp p),
      integral_finsetSum _ fun p _ ↦ hint_vp p, ← initialErrorSq_def] at hmono
    refine (le_of_eq ?_).trans hmono
    congr 1
    exact Finset.sum_congr rfl fun p _ ↦ by simpa only [sq] using inner_covOp D ρ APP μ (v p) (v p)
  have hkyfan :
      ∑ p : Fin m, ⟪covOp D ρ APP μ (v p), v p⟫_ℝ ≤ ((covOp D ρ APP μ).kyFanGauge n : ℝ) := by
    simpa only [RCLike.re_to_real, real_inner_comm (v _)] using
      ((isPositive_covOp D ρ APP μ).kyFanGauge_le_iff.1 le_rfl) m hm_le_n v hv
  have hkf_eq :
      ((covOp D ρ APP μ).kyFanGauge n : ℝ) = ∑ k ∈ Finset.range n, covEigenvalue D ρ APP μ k := by
    rw [ContinuousLinearMap.kyFanGauge_def, NNReal.coe_sum]; simp_rw [← covEigenvalue_def]
  have htail :
      ∑' k, covEigenvalue D ρ APP μ (n + k) =
        initialErrorSq D ρ APP μ - ∑ k ∈ Finset.range n, covEigenvalue D ρ APP μ k := by
    have hsplit := (summable_covEigenvalue D ρ APP μ).sum_add_tsum_nat_add n
    have hshift :
        (∑' k, covEigenvalue D ρ APP μ (k + n)) = ∑' k, covEigenvalue D ρ APP μ (n + k) :=
      tsum_congr fun k ↦ congrArg (covEigenvalue D ρ APP μ) (Nat.add_comm k n)
    rw [← tsum_covEigenvalue D ρ APP μ, ← hsplit, hshift]; ring
  linarith

/-- **Nonlinear average-case lower bound**: for every `n : ℕ`, every `n`-tuple of continuous linear
functionals `L : Fin n → StrongDual ℝ F`, and every strongly measurable reconstruction map
`φ : (Fin n → ℝ) → L_2(D, ρ(x) dx)` with `MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ`, the mean-square
error is at least `∑' k, covEigenvalue D ρ APP μ (n + k)`. -/
theorem tsum_covEigenvalue_le_integral_norm_app_sub_sq [IsAvgCaseL2Setting D ρ APP μ] {n : ℕ}
    (L : Fin n → StrongDual ℝ F)
    {φ : (Fin n → ℝ) → Lp ℝ 2 (weightedL2Measure D ρ)} (hφ : StronglyMeasurable φ)
    (hm : MemLp (fun f ↦ φ (fun i ↦ L i f)) 2 μ) :
    ∑' k, covEigenvalue D ρ APP μ (n + k) ≤ ∫ f, ‖APP f - φ (fun i ↦ L i f)‖ ^ 2 ∂μ := by
  obtain ⟨r, hr_le_n, ℓ, M, hℓ_orth, hM_meas, hL_ae⟩ := exists_orthonormal_dual_lift D ρ APP μ L
  obtain ⟨u, T, hT_mem, hle⟩ :=
    integral_norm_residual_sq_le_of_orthonormal_dual D ρ APP μ hℓ_orth hM_meas hL_ae hφ hm
  exact (tsum_covEigenvalue_le_integral_norm_sub_span_sq D ρ APP μ hr_le_n u T hT_mem).trans hle

/-- For `1 ≤ d` and `n : ℕ`, the `n`-th minimal average-case error for `InfoClass.all` equals
`√(∑' k, covEigenvalue D ρ APP μ (n + k))`. -/
theorem avgMinError_all_eq_sqrt_tsum_covEigenvalue [h : IsAvgCaseL2Setting D ρ APP μ]
    (hd : 1 ≤ d) (n : ℕ) :
    avgMinError D ρ APP μ .all n = √(∑' k, covEigenvalue D ρ APP μ (n + k)) := by
  have := h.toIsLinearFunctionSpace
  refine le_antisymm ?_ ?_
  · have hm :
        MemLp (fun f ↦ optimalLinearRecon D ρ APP μ hd n
          (fun i ↦ optimalLinearInfo D ρ APP μ hd n i f)) 2 μ := by
      simpa only [← optimalLinearAlgo_eq_recon_info] using memLp_optimalLinearAlgo D ρ APP μ hd n
    have hle := avgMinError_le_of_memLp D ρ APP μ (Λ := .all)
      (fun i ↦ mem_infoSubspace_all D F _)
      (stronglyMeasurable_optimalLinearRecon D ρ APP μ hd n) hm
    simpa only [← optimalLinearAlgo_eq_recon_info,
      integral_norm_app_sub_optimalLinearAlgo_sq D ρ APP μ hd n] using hle
  · refine (le_avgMinError_iff D ρ APP μ (Real.sqrt_nonneg _)).2 fun L _ φ hφ hm ↦ ?_
    rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ covEigenvalue_nonneg D ρ APP μ _)]
    exact tsum_covEigenvalue_le_integral_norm_app_sub_sq D ρ APP μ L hφ hm

/-- For `1 ≤ d` and `n : ℕ`, the squared `n`-th minimal average-case error for `InfoClass.all`
equals the eigenvalue tail sum `∑' k, covEigenvalue D ρ APP μ (n + k)`. -/
theorem avgMinError_all_sq_eq_tsum_covEigenvalue [IsAvgCaseL2Setting D ρ APP μ]
    (hd : 1 ≤ d) (n : ℕ) :
    (avgMinError D ρ APP μ .all n) ^ 2 = ∑' k, covEigenvalue D ρ APP μ (n + k) := by
  rw [avgMinError_all_eq_sqrt_tsum_covEigenvalue D ρ APP μ hd n,
    Real.sq_sqrt (tsum_nonneg fun _ ↦ covEigenvalue_nonneg D ρ APP μ _)]

/-- The optimal linear algorithm `(optimalLinearInfo, optimalLinearRecon)` attains the `n`-th
minimal average-case error `avgMinError D ρ APP μ .all n`. -/
theorem avgAlgoError_optimalLinear [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) (n : ℕ) :
    avgAlgoError D ρ APP μ (optimalLinearInfo D ρ APP μ hd n)
      (optimalLinearRecon D ρ APP μ hd n) = avgMinError D ρ APP μ .all n := by
  have hm :
      MemLp (fun f ↦ optimalLinearRecon D ρ APP μ hd n
        (fun i ↦ optimalLinearInfo D ρ APP μ hd n i f)) 2 μ := by
    simpa only [← optimalLinearAlgo_eq_recon_info] using memLp_optimalLinearAlgo D ρ APP μ hd n
  rw [avgAlgoError_eq_sqrt_integral D ρ APP μ hm]
  simp only [← optimalLinearAlgo_eq_recon_info,
    integral_norm_app_sub_optimalLinearAlgo_sq D ρ APP μ hd n,
    avgMinError_all_eq_sqrt_tsum_covEigenvalue D ρ APP μ hd n]

/-- As `n → ∞`, the `n`-th minimal average-case error `avgMinError D ρ APP μ .all n` converges to
`0`. -/
theorem tendsto_avgMinError_all_atTop_nhds_zero [IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d) :
    Tendsto (avgMinError D ρ APP μ .all) atTop (𝓝 0) := by
  have htail_lim : Tendsto (fun n : ℕ ↦ ∑' k, covEigenvalue D ρ APP μ (n + k)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ ∑' k, covEigenvalue D ρ APP μ (n + k)) =
      fun n : ℕ ↦ ∑' k, covEigenvalue D ρ APP μ (k + n) from
      funext fun n ↦ tsum_congr fun k ↦ congrArg (covEigenvalue D ρ APP μ) (Nat.add_comm n k)]
    exact tendsto_sum_nat_add (covEigenvalue D ρ APP μ)
  rw [show avgMinError D ρ APP μ .all = fun n ↦ √(∑' k, covEigenvalue D ρ APP μ (n + k)) from
    funext (avgMinError_all_eq_sqrt_tsum_covEigenvalue D ρ APP μ hd)]
  exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp htail_lim

/-- For every `1 ≤ d`, error criterion `crit`, and accuracy `0 < ε`, there exists `n : ℕ` with
`avgMinError D ρ APP μ .all n ≤ ε * criValue D ρ APP μ crit`. -/
theorem nonempty_avgMinError_all_le_criValue [h : IsAvgCaseL2Setting D ρ APP μ] (hd : 1 ≤ d)
    (crit : ErrorCriterion) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | avgMinError D ρ APP μ .all n ≤ ε * criValue D ρ APP μ crit}.Nonempty := by
  have := h.toIsLinearFunctionSpace
  rcases eq_or_lt_of_le (criValue_nonneg D ρ APP μ crit) with h0 | hpos
  · cases crit with
    | abs => exfalso; rw [criValue_abs] at h0; norm_num at h0
    | nor =>
      refine ⟨0, ?_⟩
      rw [Set.mem_ofPred_eq, avgMinError_all_zero, ← criValue_nor, ← h0, mul_zero]
  · obtain ⟨n, hn⟩ := ((tendsto_avgMinError_all_atTop_nhds_zero D ρ APP μ hd).eventually
      (gt_mem_nhds (mul_pos hε hpos))).exists
    exact ⟨n, hn.le⟩

end OptimalLinearAlgorithm

end Papers.arxiv_2101_05200
