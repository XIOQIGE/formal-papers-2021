module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Completeness in topological vector spaces and filters on N", arXiv:2106.15192,
   https://arxiv.org/abs/2106.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WeakSeries.OrliczPettis
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2106_15192.FilterCompleteness

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.WeakDualCompleteness
import PaperLib.Analysis.Noncompactness.Separability
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Countable Completeness and Asymptotically Countable Spaces

This module formalizes Section 4.1 (*Countable completeness*) of Vladimir Kadets and Dmytro
Seliutin, *"Completeness in topological vector spaces and filters on $\mathbb{N}$"*
(`arXiv:2106.15192v1`), under standard Lean axioms.

It introduces countable completeness (`IsCountablyComplete`) as completeness over all filters on
`ℕ` and proves its equivalence with completeness over all free filters on `ℕ` as well as with the
convergence of every Cauchy filter possessing a countable member. It then introduces asymptotically
countable spaces (`IsAsymptoticallyCountable`), establishes that separable spaces, complete spaces,
and spaces with a countable zero-neighborhood basis are asymptotically countable (together with a
concrete non-separable witness on `ℓ^∞(ℕ, ℝ)`), and proves that completeness and countable
completeness coincide in every asymptotically countable topological additive group. Finally, it
separates sequential completeness from countable completeness via `(X^*, σ(X^*, X))` for any
separable infinite-dimensional Banach space `X` and via `(ℓ₂, σ(ℓ₂, ℓ₂^*))`, and separates
countable completeness from completeness via the continuum-cardinality subspace of `[0, 1] → ℝ`
consisting of functions with countable support.

## Main declarations

* `Papers.arxiv_2106_15192.IsCountablyComplete`,
  `Papers.arxiv_2106_15192.isCountablyComplete_iff_forall_isFree`: countable completeness of a
  topological additive group and equivalence between quantifying over all filters and over all free
  filters on `ℕ`.
* `Papers.arxiv_2106_15192.isCountablyComplete_tfae`,
  `Papers.arxiv_2106_15192.isCountablyComplete_iff_forall_countable_mem`: equivalence between
  countable completeness and convergence of Cauchy filters possessing a countable member.
* `Papers.arxiv_2106_15192.IsAsymptoticallyCountable`,
  `Papers.arxiv_2106_15192.IsAsymptoticallyCountable.of_separableSpace`,
  `Papers.arxiv_2106_15192.IsTVSComplete.isAsymptoticallyCountable`,
  `Papers.arxiv_2106_15192.IsAsymptoticallyCountable.of_nhds_zero_isCountablyGenerated`,
  `Papers.arxiv_2106_15192.IsAsymptoticallyCountable.of_firstCountableTopology`,
  `Papers.arxiv_2106_15192.isAsymptoticallyCountable_and_not_separableSpace_lp_infty`:
  asymptotic countability, sufficient conditions, and a concrete non-separable witness.
* `Papers.arxiv_2106_15192.isTVSComplete_iff_isCountablyComplete_of_isAsymptoticallyCountable`,
  `Papers.arxiv_2106_15192.isTVSComplete_iff_isCountablyComplete_of_separableSpace`: equivalence
  of completeness and countable completeness for asymptotically countable and separable spaces.
* `Papers.arxiv_2106_15192.isSeqCompleteTVS_weakDual`,
  `Papers.arxiv_2106_15192.separableSpace_weakDual`,
  `Papers.arxiv_2106_15192.not_isTVSComplete_weakDual_of_infiniteDimensional`,
  `Papers.arxiv_2106_15192.not_isCountablyComplete_weakDual_of_infiniteDimensional`,
  `Papers.arxiv_2106_15192.weakSpace_lp_two_isSeqCompleteTVS_not_isCountablyComplete`,
  `Papers.arxiv_2106_15192.exists_tvs_isSeqCompleteTVS_not_isCountablyComplete`: weak-star dual
  and weak-Hilbert witnesses showing sequential completeness does not imply countable completeness.
* `Papers.arxiv_2106_15192.countableSupportUnitIntervalSubmodule`,
  `Papers.arxiv_2106_15192.cardinal_countableSupportUnitIntervalSubmodule`,
  `Papers.arxiv_2106_15192.isCountablyComplete_countableSupportUnitIntervalSubmodule`,
  `Papers.arxiv_2106_15192.not_isTVSComplete_countableSupportUnitIntervalSubmodule`,
  `Papers.arxiv_2106_15192.exists_tvs_continuum_isCountablyComplete_not_isTVSComplete`:
  the countable-support subspace of `ℝ^{[0, 1]}`, its continuum cardinality, countable
  completeness, incompleteness, and the resulting separation theorem.

## Source correspondence

Corresponds to Section 4.1 (`\subsection{Countable completeness}`, lines 258–334) of
`main.tex` (`arXiv:2106.15192v1`):
* Definition 4.1 (lines 263–265): `IsCountablyComplete`, `isCountablyComplete_iff_forall_isFree`.
* Lemma 4.2 (`\label{lem-count-compl-1}`, lines 269–283): `isCountablyComplete_tfae`,
  `isCountablyComplete_iff_forall_countable_mem`.
* Definition 4.3 and remarks (lines 285–290): `IsAsymptoticallyCountable`,
  `IsAsymptoticallyCountable.of_separableSpace`, `IsTVSComplete.isAsymptoticallyCountable`,
  `IsAsymptoticallyCountable.of_nhds_zero_isCountablyGenerated`,
  `IsAsymptoticallyCountable.of_firstCountableTopology`,
  `isAsymptoticallyCountable_and_not_separableSpace_lp_infty`.
* Theorem 4.4 (`\label{thm-count-comp-sep}`, lines 291–313):
  `isTVSComplete_iff_isCountablyComplete_of_isAsymptoticallyCountable`,
  `isTVSComplete_iff_isCountablyComplete_of_separableSpace`.
* Corollary 4.5 (`\label{cor-example-seq-noncount}`, lines 315–321):
  `isSeqCompleteTVS_weakDual`, `separableSpace_weakDual`,
  `not_isCountablyComplete_weakDual_of_infiniteDimensional`,
  `weakSpace_lp_two_isSeqCompleteTVS_not_isCountablyComplete`,
  `exists_tvs_isSeqCompleteTVS_not_isCountablyComplete`.
* Theorem 4.6 (`\label{thm-example-non-comp-countcomp}`, lines 325–333):
  `countableSupportUnitIntervalSubmodule`,
  `cardinal_countableSupportUnitIntervalSubmodule`,
  `isCountablyComplete_countableSupportUnitIntervalSubmodule`,
  `not_isTVSComplete_countableSupportUnitIntervalSubmodule`,
  `exists_tvs_continuum_isCountablyComplete_not_isTVSComplete`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Cardinal ENNReal NNReal Pointwise Topology Uniformity

namespace Papers.arxiv_2106_15192

/-! ### Countable completeness and characterization via countable filter members -/

/-- A topological additive group `X` is countably complete (`IsCountablyComplete X`) if `X` is
complete over every filter `F` on `ℕ`. -/
def IsCountablyComplete (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ F : Filter ℕ, IsCompleteOver F X

/-- Definitional unfolding of `IsCountablyComplete`. -/
lemma isCountablyComplete_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsCountablyComplete X = (∀ F : Filter ℕ, IsCompleteOver F X) := rfl

/-- Logical equivalence unfolding `IsCountablyComplete`. -/
@[simp, grind =]
lemma isCountablyComplete_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsCountablyComplete X ↔ ∀ F : Filter ℕ, IsCompleteOver F X := Iff.rfl

/-- Every complete topological additive group is countably complete. -/
theorem IsTVSComplete.isCountablyComplete {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (hX : IsTVSComplete X) : IsCountablyComplete X :=
  fun F ↦ hX.isCompleteOver F

/-- Every countably complete topological additive group is sequentially complete. -/
theorem IsCountablyComplete.isSeqCompleteTVS {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (hX : IsCountablyComplete X) : IsSeqCompleteTVS X :=
  hX Filter.atTop

/-- In any topological additive group, completeness over all filters on `ℕ` is equivalent to
completeness over all free filters on `ℕ`: any proper filter on `ℕ` that is not free has a
singleton stationary set `{n₀}`, yielding `x n₀` as a cluster point (and hence limit) of every
Cauchy sequence over that filter. -/
theorem isCountablyComplete_iff_forall_isFree {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] :
    IsCountablyComplete X ↔ ∀ F : Filter ℕ, F.IsFree → IsCompleteOver F X := by
  refine ⟨fun h F _ ↦ h F, fun h F x hx ↦ ?_⟩
  have hne : F.NeBot := hx.neBot
  by_cases hstat : ∃ n : ℕ, IsStationary F {n}
  · obtain ⟨n, hn⟩ := hstat
    have hpure : pure n ≤ F := by
      intro B hB
      obtain ⟨m, hm1, hm2⟩ := hn B hB
      exact Set.mem_singleton_iff.mp hm1 ▸ hm2
    have hcl : ClusterPt (x n) (Filter.map x F) :=
      ClusterPt.of_le_nhds (tendsto_pure_nhds x n) |>.mono (Filter.map_mono hpure)
    exact ⟨x n, tendsto_of_isTVSCauchy_of_clusterPt hx hcl⟩
  · push Not at hstat
    have hcof : F ≤ Filter.cofinite := by
      intro s hs
      rw [Filter.mem_cofinite] at hs
      have hmem : (⋂ n ∈ hs.toFinset, ({n} : Set ℕ)ᶜ) ∈ F :=
        (Filter.biInter_finset_mem hs.toFinset).mpr fun n _ ↦
          not_not.mp (isStationary_iff_compl_notMem.not.mp (hstat n))
      refine Filter.mem_of_superset hmem fun m hm ↦ ?_
      by_contra hms
      have hm_fin : m ∈ hs.toFinset := hs.mem_toFinset.mpr hms
      exact (Set.mem_iInter₂.mp hm m hm_fin) (Set.mem_singleton m)
    exact h F ⟨hne, hcof⟩ x hx

/-- If a topological additive group is complete over every ultrafilter on `ℕ`, then it is countably
complete. -/
theorem isCountablyComplete_of_forall_ultrafilter {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X]
    (h : ∀ U : Ultrafilter ℕ, IsCompleteOver (↑U) X) :
    IsCountablyComplete X := by
  rw [isCountablyComplete_iff_forall_isFree]
  intro F hF
  have : F.NeBot := hF.neBot
  let U : Ultrafilter ℕ := Ultrafilter.of F
  exact (h U).of_le (Ultrafilter.of_le F)

/-- Equivalent formulations of countable completeness:
1. `X` is countably complete (`IsCountablyComplete X`);
2. Every Cauchy filter `F` on `X` possessing a countable member `A ∈ F` has a limit in `X`. -/
theorem isCountablyComplete_tfae (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    List.TFAE
      [IsCountablyComplete X,
       ∀ F : Filter X, IsTVSCauchy F → (∃ A ∈ F, A.Countable) → ∃ z : X, F ≤ 𝓝 z] := by
  tfae_have 1 → 2 := by
    intro hX F hF ⟨A, hAF, hA_count⟩
    have hF_ne : F.NeBot := hF.neBot
    have hA_ne : A.Nonempty := Filter.nonempty_of_mem hAF
    obtain ⟨x, hx_range⟩ := hA_count.exists_eq_range hA_ne
    let G : Filter ℕ := Filter.comap x F
    have hmap : Filter.map x G = F := by
      rw [Filter.map_comap, ← hx_range, inf_eq_left.mpr (Filter.le_principal_iff.mpr hAF)]
    have hx_cauchy : IsFilterCauchySeq G x := by
      rw [isFilterCauchySeq_iff, hmap]
      exact hF
    obtain ⟨z, hz⟩ := hX G x hx_cauchy
    exact ⟨z, hmap ▸ hz⟩
  tfae_have 2 → 1 := by
    intro h F x hx
    exact h (Filter.map x F) hx ⟨Set.range x, Filter.range_mem_map, Set.countable_range x⟩
  tfae_finish

/-- A topological additive group is countably complete if and only if every Cauchy filter on `X`
containing a countable set converges to a limit in `X`. -/
theorem isCountablyComplete_iff_forall_countable_mem {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] :
    IsCountablyComplete X ↔
      ∀ F : Filter X, IsTVSCauchy F → (∃ A ∈ F, A.Countable) → ∃ z : X, F ≤ 𝓝 z :=
  (isCountablyComplete_tfae X).out 1 2

/-! ### Asymptotically countable spaces -/

/-- A topological additive group `X` is asymptotically countable (`IsAsymptoticallyCountable X`)
if for every Cauchy filter `F` on `X` there exists a countable subset `A ⊆ X` such that
`A ∩ (B + V)` is nonempty for every zero neighborhood `V ∈ 𝓝 0` and every `B ∈ F`. -/
def IsAsymptoticallyCountable (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Prop :=
  ∀ F : Filter X, IsTVSCauchy F →
    ∃ A : Set X, A.Countable ∧ ∀ V ∈ 𝓝 (0 : X), ∀ B ∈ F, (A ∩ (B + V)).Nonempty

/-- Definitional unfolding of `IsAsymptoticallyCountable`. -/
lemma isAsymptoticallyCountable_def (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsAsymptoticallyCountable X =
      (∀ F : Filter X, IsTVSCauchy F →
        ∃ A : Set X, A.Countable ∧ ∀ V ∈ 𝓝 (0 : X), ∀ B ∈ F, (A ∩ (B + V)).Nonempty) := rfl

/-- Logical equivalence unfolding `IsAsymptoticallyCountable`. -/
@[grind =]
lemma isAsymptoticallyCountable_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    IsAsymptoticallyCountable X ↔
      ∀ F : Filter X, IsTVSCauchy F →
        ∃ A : Set X, A.Countable ∧ ∀ V ∈ 𝓝 (0 : X), ∀ B ∈ F, (A ∩ (B + V)).Nonempty := Iff.rfl

/-- Every separable topological additive group is asymptotically countable. -/
theorem IsAsymptoticallyCountable.of_separableSpace (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace.SeparableSpace X] :
    IsAsymptoticallyCountable X := by
  obtain ⟨A, hA_count, hA_dense⟩ := TopologicalSpace.exists_countable_dense X
  intro F hF
  refine ⟨A, hA_count, fun V hV B hB ↦ ?_⟩
  have hF_ne : F.NeBot := hF.neBot
  obtain ⟨b, hb⟩ := Filter.nonempty_of_mem hB
  have hsub_cont : ContinuousAt (fun x : X ↦ x - b) b :=
    continuous_id.continuousAt.sub continuous_const.continuousAt
  have hnhds : ({b} : Set X) + V ∈ 𝓝 b := by
    have h0 : V ∈ 𝓝 (b - b) := by simpa only [sub_self] using hV
    have h1 : (fun x : X ↦ x - b) ⁻¹' V ∈ 𝓝 b := hsub_cont.preimage_mem_nhds h0
    refine Filter.mem_of_superset h1 fun x hx ↦ ?_
    exact ⟨b, Set.mem_singleton b, x - b, hx, add_sub_cancel b x⟩
  have hBV : B + V ∈ 𝓝 b :=
    Filter.mem_of_superset hnhds
      (Set.add_subset_add (Set.singleton_subset_iff.mpr hb) Set.Subset.rfl)
  obtain ⟨a, ha_mem, haA⟩ := (mem_closure_iff_nhds.mp (hA_dense b)) (B + V) hBV
  exact ⟨a, haA, ha_mem⟩

/-- Every complete topological additive group is asymptotically countable: for any Cauchy filter
`F` converging to `z`, the singleton `{z}` intersects `B + V` for all `V ∈ 𝓝 0` and `B ∈ F`. -/
theorem IsTVSComplete.isAsymptoticallyCountable {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] (hX : IsTVSComplete X) :
    IsAsymptoticallyCountable X := by
  intro F hF
  obtain ⟨z, hz⟩ := hX F hF
  have hF_ne : F.NeBot := hF.neBot
  refine ⟨{z}, Set.countable_singleton z, fun V hV B hB ↦ ?_⟩
  have hneg : -V ∈ 𝓝 (z - z) := by simpa only [sub_self] using neg_mem_nhds_zero X hV
  have hsub_cont : ContinuousAt (fun x : X ↦ x - z) z :=
    continuous_id.continuousAt.sub continuous_const.continuousAt
  have hU : (fun x : X ↦ x - z) ⁻¹' (-V) ∈ 𝓝 z := hsub_cont.preimage_mem_nhds hneg
  obtain ⟨b, hbB, hbU⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB (hz hU))
  rw [Set.mem_preimage, Set.mem_neg, neg_sub] at hbU
  exact ⟨z, Set.mem_singleton z, b, hbB, z - b, hbU, add_sub_cancel b z⟩

/-- Every additive group with a topology possessing a countable neighborhood basis at `0` is
asymptotically countable. -/
theorem IsAsymptoticallyCountable.of_nhds_zero_isCountablyGenerated (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [(𝓝 (0 : X)).IsCountablyGenerated] :
    IsAsymptoticallyCountable X := by
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (0 : X))
  intro F hF
  have hF_ne : F.NeBot := hF.neBot
  choose C hCF hCU using fun n : ℕ ↦ hF.2 (U n) (hU.mem n)
  choose x hx using fun n : ℕ ↦ Filter.nonempty_of_mem (hCF n)
  refine ⟨Set.range x, Set.countable_range x, fun V hV B hB ↦ ?_⟩
  obtain ⟨n, hnV⟩ := hU.mem_iff.mp hV
  obtain ⟨b, hbB, hbC⟩ := Filter.nonempty_of_mem (Filter.inter_mem hB (hCF n))
  have hdiff : x n - b ∈ V := hnV (hCU n (Set.sub_mem_sub (hx n) hbC))
  exact ⟨x n, Set.mem_range_self n, b, hbB, x n - b, hdiff, add_sub_cancel b (x n)⟩

/-- Every first-countable (in particular, every metrizable) additive group with a topology is
asymptotically countable. -/
theorem IsAsymptoticallyCountable.of_firstCountableTopology (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [FirstCountableTopology X] :
    IsAsymptoticallyCountable X :=
  IsAsymptoticallyCountable.of_nhds_zero_isCountablyGenerated X

/-- Concrete non-separable witness: the Banach space `ℓ^∞(ℕ, ℝ)` is asymptotically countable (both
because it is complete and because it is first-countable), yet not separable. -/
theorem isAsymptoticallyCountable_and_not_separableSpace_lp_infty :
    IsAsymptoticallyCountable (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  ⟨IsAsymptoticallyCountable.of_firstCountableTopology _, lp.not_separableSpace_infty_nat⟩

/-! ### Completeness of asymptotically countable countably complete spaces -/

/-- For an asymptotically countable topological additive group `X`, completeness (`IsTVSComplete X`)
is equivalent to countable completeness (`IsCountablyComplete X`). -/
theorem isTVSComplete_iff_isCountablyComplete_of_isAsymptoticallyCountable {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (hX : IsAsymptoticallyCountable X) :
    IsTVSComplete X ↔ IsCountablyComplete X := by
  refine ⟨IsTVSComplete.isCountablyComplete, fun hcount F hF ↦ ?_⟩
  have hF_ne : F.NeBot := hF.neBot
  obtain ⟨A, hA_count, hA_inter⟩ := hX F hF
  have hsymm_basis : (𝓝 (0 : X)).HasBasis (fun V : Set X ↦ V ∈ 𝓝 (0 : X) ∧ -V = V) id := by
    refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, ⟨hV, _⟩, hVU⟩ ↦ Filter.mem_of_superset hV hVU⟩⟩
    refine ⟨U ∩ -U, ⟨Filter.inter_mem hU (neg_mem_nhds_zero X hU), ?_⟩, Set.inter_subset_left⟩
    ext x
    simp only [Set.mem_neg, Set.mem_inter_iff, neg_neg, and_comm]
  let idx := {p : Set X × Set X // p.1 ∈ 𝓝 (0 : X) ∧ p.2 ∈ F}
  have : Nonempty idx := ⟨⟨(Set.univ, Set.univ), Filter.univ_mem, Filter.univ_mem⟩⟩
  let G : Filter X := ⨅ p : idx, Filter.principal (A ∩ (p.1.2 + p.1.1))
  have hdir : Directed (· ≥ ·) (fun p : idx ↦ Filter.principal (A ∩ (p.1.2 + p.1.1))) := by
    intro p q
    refine ⟨⟨(p.1.1 ∩ q.1.1, p.1.2 ∩ q.1.2),
      Filter.inter_mem p.2.1 q.2.1, Filter.inter_mem p.2.2 q.2.2⟩, ?_, ?_⟩
    · exact Filter.principal_mono.mpr (Set.inter_subset_inter_right A
        (Set.add_subset_add Set.inter_subset_left Set.inter_subset_left))
    · exact Filter.principal_mono.mpr (Set.inter_subset_inter_right A
        (Set.add_subset_add Set.inter_subset_right Set.inter_subset_right))
  have hG_mem : ∀ S : Set X, S ∈ G ↔ ∃ V ∈ 𝓝 (0 : X), ∃ B ∈ F, A ∩ (B + V) ⊆ S := by
    intro S
    rw [Filter.mem_iInf_of_directed hdir]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.1.1, p.2.1, p.1.2, p.2.2, Filter.mem_principal.mp hp⟩,
      fun ⟨V, hV, B, hB, hsub⟩ ↦ ⟨⟨(V, B), hV, hB⟩, Filter.mem_principal.mpr hsub⟩⟩
  have hG_ne : G.NeBot :=
    Filter.forall_mem_nonempty_iff_neBot.mp fun S hS ↦ by
      obtain ⟨V, hV, B, hB, hsub⟩ := (hG_mem S).mp hS
      exact (hA_inter V hV B hB).mono hsub
  have hAG : A ∈ G :=
    (hG_mem A).mpr ⟨Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, Set.inter_subset_left⟩
  have hG_cauchy : IsTVSCauchy G := by
    refine ⟨hG_ne, fun U hU ↦ ?_⟩
    obtain ⟨W, hW, hWWU⟩ := exists_nhds_zero_half hU
    obtain ⟨V₀, hV₀, hV₀W⟩ := exists_nhds_zero_half hW
    obtain ⟨V, ⟨hV, hV_symm⟩, hVV₀⟩ := hsymm_basis.mem_iff.mp (Filter.inter_mem hV₀ hW)
    have hVVV : ∀ v₁ ∈ V, ∀ v₂ ∈ V, ∀ v₃ ∈ V, v₁ + v₂ + v₃ ∈ U := fun v₁ hv₁ v₂ hv₂ v₃ hv₃ ↦
      hWWU _ (hV₀W _ (hVV₀ hv₁).1 _ (hVV₀ hv₂).1) _ (hVV₀ hv₃).2
    obtain ⟨B, hBF, hBV⟩ := hF.2 V hV
    refine ⟨A ∩ (B + V), (hG_mem _).mpr ⟨V, hV, B, hBF, Set.Subset.rfl⟩, ?_⟩
    rintro _ ⟨x₁, ⟨-, b₁, hb₁, v₁, hv₁, rfl⟩, x₂, ⟨-, b₂, hb₂, v₂, hv₂, rfl⟩, rfl⟩
    change (b₁ + v₁) - (b₂ + v₂) ∈ U
    have heq : (b₁ + v₁) - (b₂ + v₂) = v₁ + (-v₂) + (b₁ - b₂) := by abel
    rw [heq]
    have hv₂' : -v₂ ∈ V := hV_symm ▸ Set.neg_mem_neg.mpr hv₂
    exact hVVV v₁ hv₁ (-v₂) hv₂' (b₁ - b₂) (hBV (Set.sub_mem_sub hb₁ hb₂))
  obtain ⟨y, hy⟩ :=
    (isCountablyComplete_iff_forall_countable_mem.mp hcount) G hG_cauchy ⟨A, hAG, hA_count⟩
  have hy_cl : ClusterPt y F := by
    rw [clusterPt_iff_nonempty]
    intro U hU D hD
    have hUy : (fun x : X ↦ x + y) ⁻¹' U ∈ 𝓝 (0 : X) := by
      have h0 : U ∈ 𝓝 ((0 : X) + y) := by simpa only [zero_add] using hU
      have hcont : ContinuousAt (fun x : X ↦ x + y) 0 :=
        continuous_id.continuousAt.add continuous_const.continuousAt
      exact hcont.preimage_mem_nhds h0
    obtain ⟨V₀, hV₀, hV₀U⟩ := exists_nhds_zero_half hUy
    obtain ⟨V, ⟨hV, hV_symm⟩, hVV₀⟩ := hsymm_basis.mem_iff.mp hV₀
    have hVy : V + {y} ∈ 𝓝 y := by
      have h0 : V ∈ 𝓝 (y - y) := by simpa only [sub_self] using hV
      have hcont : ContinuousAt (fun x : X ↦ x - y) y :=
        continuous_id.continuousAt.sub continuous_const.continuousAt
      have hpre : (fun x : X ↦ x - y) ⁻¹' V ∈ 𝓝 y := hcont.preimage_mem_nhds h0
      refine Filter.mem_of_superset hpre fun x hx ↦ ?_
      exact ⟨x - y, hx, y, Set.mem_singleton y, sub_add_cancel x y⟩
    obtain ⟨W, hW, B, hB, hsub⟩ := (hG_mem (V + {y})).mp (hy hVy)
    obtain ⟨a, haA, haBD⟩ := hA_inter (W ∩ V) (Filter.inter_mem hW hV) (B ∩ D)
      (Filter.inter_mem hB hD)
    obtain ⟨d, ⟨hdB, hdD⟩, v, ⟨hvW, hvV⟩, rfl⟩ := haBD
    have hd_in_Vy : d + v ∈ V + {y} :=
      hsub ⟨haA, Set.add_mem_add hdB hvW⟩
    obtain ⟨v', hv', y', hy', hv_eq⟩ := hd_in_Vy
    have hy_eq : y' = y := Set.mem_singleton_iff.mp hy'
    have hv_eq' : v' + y = d + v := hy_eq ▸ hv_eq
    have hd_eq : d = (v' + (-v)) + y := by
      have h1 : d = (d + v) - v := (add_sub_cancel_right d v).symm
      rw [h1, ← hv_eq']
      abel
    have hv_neg : -v ∈ V := hV_symm ▸ Set.neg_mem_neg.mpr hvV
    have hmem_pre : v' + (-v) ∈ (fun x : X ↦ x + y) ⁻¹' U :=
      hV₀U v' (hVV₀ hv') (-v) (hVV₀ hv_neg)
    have hdU : d ∈ U := hd_eq ▸ hmem_pre
    exact ⟨d, hdU, hdD⟩
  exact ⟨y, tendsto_of_isTVSCauchy_of_clusterPt hF hy_cl⟩

/-- For a separable topological additive group `X`, completeness (`IsTVSComplete X`) is equivalent
to countable completeness (`IsCountablyComplete X`). -/
theorem isTVSComplete_iff_isCountablyComplete_of_separableSpace {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace.SeparableSpace X] :
    IsTVSComplete X ↔ IsCountablyComplete X :=
  isTVSComplete_iff_isCountablyComplete_of_isAsymptoticallyCountable
    (IsAsymptoticallyCountable.of_separableSpace X)

/-! ### Sequential completeness does not imply countable completeness -/

/-- For every Banach space `X` over `ℝ` or `ℂ`, the weak-star dual `WeakDual 𝕜 X` is sequentially
complete (`IsSeqCompleteTVS (WeakDual 𝕜 X)`). -/
theorem isSeqCompleteTVS_weakDual {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] :
    IsSeqCompleteTVS (WeakDual 𝕜 X) := by
  intro φ hφ
  have hpt_cauchy : ∀ x : X, CauchySeq (fun n ↦ φ n x) := by
    intro x
    rw [← isFilterCauchySeq_atTop_iff_cauchySeq_of_isUniformAddGroup]
    have hcont : Continuous (fun ψ : WeakDual 𝕜 X ↦ ψ x) := WeakDual.eval_continuous x
    have hzero : (0 : WeakDual 𝕜 X) x = 0 := rfl
    refine ⟨Filter.map_neBot, fun U hU ↦ ?_⟩
    have hpre : (fun ψ : WeakDual 𝕜 X ↦ ψ x) ⁻¹' U ∈ 𝓝 (0 : WeakDual 𝕜 X) :=
      hcont.continuousAt.preimage_mem_nhds (hzero.symm ▸ hU)
    obtain ⟨B, hB, hBU⟩ := (isFilterCauchySeq_iff_image_sub.mp hφ) _ hpre
    refine ⟨(fun n ↦ φ n x) '' B, Filter.image_mem_map hB, ?_⟩
    rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    change φ n x - φ m x ∈ U
    have hmem : (φ n - φ m) x ∈ U :=
      hBU (Set.sub_mem_sub (Set.mem_image_of_mem φ hn) (Set.mem_image_of_mem φ hm))
    exact hmem
  have hlim_exists : ∀ x : X, ∃ l : 𝕜, Filter.Tendsto (fun n ↦ φ n x) Filter.atTop (𝓝 l) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  choose f hf using hlim_exists
  have hpt_bdd : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖(φ n).toStrongDual x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun n ↦ φ n x) (hf x))
    exact ⟨C, fun n ↦ hC _ (Set.mem_range_self n)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun n : ℕ ↦ (φ n).toStrongDual) hpt_bdd
  have hf_add : ∀ x y : X, f (x + y) = f x + f y := fun x y ↦
    tendsto_nhds_unique (hf (x + y))
      (by simpa only [map_add] using (hf x).add (hf y))
  have hf_smul : ∀ (c : 𝕜) (x : X), f (c • x) = c * f x := fun c x ↦
    tendsto_nhds_unique (hf (c • x))
      (by simpa only [map_smul, smul_eq_mul] using (hf x).const_mul c)
  have hf_bound : ∀ x : X, ‖f x‖ ≤ max C 0 * ‖x‖ := fun x ↦ by
    refine le_of_tendsto (hf x).norm (Filter.Eventually.of_forall fun n ↦ ?_)
    exact ((φ n).toStrongDual.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg x))
  let L_lin : X →ₗ[𝕜] 𝕜 :=
    { toFun := f
      map_add' := hf_add
      map_smul' := fun c x ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hf_smul c x }
  let L : StrongDual 𝕜 X := L_lin.mkContinuous (max C 0) hf_bound
  refine ⟨L.toWeakDual, tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun x ↦ ?_⟩
  exact hf x

/-- When `X` is a separable seminormed space over `ℝ` or `ℂ`, its weak-star dual `WeakDual 𝕜 X` is
separable: each dual closed ball of integer radius is compact and metrizable, hence
second-countable and separable, and their countable union exhausts `WeakDual 𝕜 X`. -/
theorem separableSpace_weakDual {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (WeakDual 𝕜 X) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have hunion :
      (⋃ m : ℕ, WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) (m : ℝ)) =
        (Set.univ : Set (WeakDual 𝕜 X)) := by
    ext ψ
    simpa only [Set.mem_iUnion, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      Set.mem_univ, iff_true] using exists_nat_ge ‖WeakDual.toStrongDual ψ‖
  rw [← hunion]
  refine TopologicalSpace.IsSeparable.iUnion fun m ↦ ?_
  let K : Set (WeakDual 𝕜 X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) (m : ℝ)
  have hK_cpt : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 m)
  have hK_met : TopologicalSpace.MetrizableSpace K :=
    WeakDual.metrizable_of_isCompact 𝕜 X K (WeakDual.isCompact_closedBall 0 m)
  exact TopologicalSpace.IsSeparable.of_subtype K

/-- For any infinite-dimensional normed space `X` over `ℝ` or `ℂ`, the weak-star dual
`WeakDual 𝕜 X` is not complete (`¬ IsTVSComplete (WeakDual 𝕜 X)`). -/
theorem not_isTVSComplete_weakDual_of_infiniteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hinf : ¬ Module.Finite 𝕜 X) :
    ¬ IsTVSComplete (WeakDual 𝕜 X) := by
  rw [isTVSComplete_iff_completeSpace]
  exact WeakDual.not_completeSpace_of_infiniteDimensional hinf

/-- For every separable infinite-dimensional Banach space `X` over `ℝ` or `ℂ`, the weak-star dual
`WeakDual 𝕜 X` is sequentially complete and separable, yet not countably complete. -/
theorem not_isCountablyComplete_weakDual_of_infiniteDimensional {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ Module.Finite 𝕜 X) :
    IsSeqCompleteTVS (WeakDual 𝕜 X) ∧
      TopologicalSpace.SeparableSpace (WeakDual 𝕜 X) ∧
      ¬ IsTVSComplete (WeakDual 𝕜 X) ∧
      ¬ IsCountablyComplete (WeakDual 𝕜 X) := by
  have _ : TopologicalSpace.SeparableSpace (WeakDual 𝕜 X) := separableSpace_weakDual
  have hnot_compl : ¬ IsTVSComplete (WeakDual 𝕜 X) :=
    not_isTVSComplete_weakDual_of_infiniteDimensional hinf
  refine ⟨isSeqCompleteTVS_weakDual, inferInstance, hnot_compl, fun hcount ↦ hnot_compl ?_⟩
  exact isTVSComplete_iff_isCountablyComplete_of_separableSpace.mpr hcount

/-- Continuous linear maps preserve filter-Cauchy sequences. -/
private lemma isFilterCauchySeq_map_clm {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
    (L : E →L[𝕜] F) {G : Filter ℕ} {x : ℕ → E} (hx : IsFilterCauchySeq G x) :
    IsFilterCauchySeq G (fun n ↦ L (x n)) := by
  have hne : G.NeBot := hx.neBot
  rw [isFilterCauchySeq_iff_image_sub] at hx ⊢
  intro U hU
  have h0 : U ∈ 𝓝 (L 0) := by simpa only [map_zero] using hU
  have hpre : L ⁻¹' U ∈ 𝓝 (0 : E) := L.continuous.continuousAt.preimage_mem_nhds h0
  obtain ⟨B, hB, hBU⟩ := hx (L ⁻¹' U) hpre
  refine ⟨B, hB, ?_⟩
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  have hmem := hBU (Set.sub_mem_sub (Set.mem_image_of_mem x hn) (Set.mem_image_of_mem x hm))
  simpa only [Set.mem_preimage, map_sub] using hmem

/-- Transfer of `IsCompleteOver` across a continuous linear equivalence. -/
private lemma isCompleteOver_congr_equiv {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]
    (e : E ≃L[𝕜] F) {G : Filter ℕ} :
    IsCompleteOver G E ↔ IsCompleteOver G F := by
  refine ⟨fun hE y hy ↦ ?_, fun hF x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hE (fun n ↦ e.symm (y n))
      (isFilterCauchySeq_map_clm e.symm.toContinuousLinearMap hy)
    refine ⟨e z, ?_⟩
    simpa only [Function.comp_def, e.apply_symm_apply] using (e.continuous.tendsto z).comp hz
  · obtain ⟨w, hw⟩ := hF (fun n ↦ e (x n))
      (isFilterCauchySeq_map_clm e.toContinuousLinearMap hx)
    refine ⟨e.symm w, ?_⟩
    simpa only [Function.comp_def, e.symm_apply_apply] using (e.symm.continuous.tendsto w).comp hw

/-- Continuous linear equivalence between `WeakSpace 𝕜 E` and `WeakDual 𝕜 (StrongDual 𝕜 E)` when
`E` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)`). -/
private noncomputable def weakSpaceEquivWeakDualStrongDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    WeakSpace 𝕜 E ≃L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 E) := by
  let j : E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    LinearEquiv.ofBijective (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap
      ⟨(NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := E)).injective, hrefl⟩
  let fwd : WeakSpace 𝕜 E → WeakDual 𝕜 (StrongDual 𝕜 E) :=
    fun w ↦ StrongDual.toWeakDual (j ((toWeakSpace 𝕜 E).symm w))
  let bwd : WeakDual 𝕜 (StrongDual 𝕜 E) → WeakSpace 𝕜 E :=
    fun ψ ↦ toWeakSpace 𝕜 E (j.symm ψ.toStrongDual)
  have hcont_fwd : Continuous fwd :=
    WeakDual.continuous_of_continuous_eval fun f ↦ by
      have heq : (fun w : WeakSpace 𝕜 E ↦ fwd w f) =
          fun w : WeakSpace 𝕜 E ↦ (topDualPairing 𝕜 E).flip w f := by
        ext w
        rfl
      rw [heq]
      exact WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip f
  have hcont_bwd : Continuous bwd :=
    WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 E).flip fun f ↦ by
      have heq : (fun ψ : WeakDual 𝕜 (StrongDual 𝕜 E) ↦
          (topDualPairing 𝕜 E).flip (bwd ψ) f) = fun ψ ↦ ψ f := by
        ext ψ
        change f (j.symm ψ.toStrongDual) = ψ f
        exact DFunLike.congr_fun (j.apply_symm_apply ψ.toStrongDual) f
      rw [heq]
      exact WeakDual.eval_continuous f
  exact
    { toLinearEquiv := (toWeakSpace 𝕜 E).symm.trans (j.trans StrongDual.toWeakDual)
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

/-- A seminormed space `E` over `ℝ` or `ℂ` is weakly sequentially complete
(`NormedSpace.IsWeaklySeqComplete 𝕜 E`) if and only if `WeakSpace 𝕜 E` is sequentially complete as
a topological vector space (`IsSeqCompleteTVS (WeakSpace 𝕜 E)`). -/
theorem isSeqCompleteTVS_weakSpace_iff_isWeaklySeqComplete {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsSeqCompleteTVS (WeakSpace 𝕜 E) ↔ NormedSpace.IsWeaklySeqComplete 𝕜 E := by
  have hcauchy_iff : ∀ u : ℕ → E,
      IsFilterCauchySeq Filter.atTop (fun n ↦ toWeakSpace 𝕜 E (u n)) ↔
        NormedSpace.IsWeaklyCauchySeq 𝕜 u := by
    intro u
    rw [NormedSpace.isWeaklyCauchySeq_iff_cauchySeq]
    refine ⟨fun hu f ↦ ?_, fun hu ↦ ?_⟩
    · rw [← isFilterCauchySeq_atTop_iff_cauchySeq_of_isUniformAddGroup]
      let eval_f : WeakSpace 𝕜 E → 𝕜 := WeakBilin.eval (topDualPairing 𝕜 E).flip f
      have hcont : Continuous eval_f :=
        WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip f
      have hzero : eval_f (0 : WeakSpace 𝕜 E) = 0 := map_zero f
      refine ⟨Filter.map_neBot, fun U hU ↦ ?_⟩
      have hpre : eval_f ⁻¹' U ∈ 𝓝 (0 : WeakSpace 𝕜 E) :=
        hcont.continuousAt.preimage_mem_nhds (hzero.symm ▸ hU)
      obtain ⟨B, hB, hBU⟩ := (isFilterCauchySeq_iff_image_sub.mp hu) _ hpre
      refine ⟨(fun n ↦ f (u n)) '' B, Filter.image_mem_map hB, ?_⟩
      rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
      have hmem : eval_f (toWeakSpace 𝕜 E (u n) - toWeakSpace 𝕜 E (u m)) ∈ U :=
        hBU (Set.sub_mem_sub
          (Set.mem_image_of_mem (fun k ↦ toWeakSpace 𝕜 E (u k)) hn)
          (Set.mem_image_of_mem (fun k ↦ toWeakSpace 𝕜 E (u k)) hm))
      change f (u n) - f (u m) ∈ U
      have hsub_eq : eval_f (toWeakSpace 𝕜 E (u n) - toWeakSpace 𝕜 E (u m)) = f (u n) - f (u m) :=
        map_sub f (u n) (u m)
      exact hsub_eq ▸ hmem
    · rw [isFilterCauchySeq_atTop_iff]
      intro U hU
      let q : StrongDual 𝕜 E → Seminorm 𝕜 (WeakSpace 𝕜 E) :=
        LinearMap.toSeminormFamily (topDualPairing 𝕜 E).flip
      have hw : WithSeminorms q :=
        LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E).flip
      obtain ⟨s, r, hr, hsub⟩ := (hw.mem_nhds_iff 0 U).mp hU
      have hfin : ∀ f ∈ s, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ‖f (u n) - f (u m)‖ < r := by
        intro f _
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hu f) r hr
        exact ⟨N, fun n hn m hm ↦ by simpa only [dist_eq_norm] using hN n hn m hm⟩
      choose N hN using hfin
      classical
      refine ⟨s.sup (fun f ↦ if hf : f ∈ s then N f hf else 0), fun n hn m hm ↦ hsub ?_⟩
      rw [Seminorm.mem_ball_zero]
      refine Seminorm.finset_sup_apply_lt hr fun f hf ↦ ?_
      have hle : N f hf ≤ s.sup (fun g ↦ if hg : g ∈ s then N g hg else 0) := by
        simpa only [dite_eq_left hf] using
          Finset.le_sup (f := fun g ↦ if hg : g ∈ s then N g hg else 0) hf
      have hval : q f (toWeakSpace 𝕜 E (u n) - toWeakSpace 𝕜 E (u m)) = ‖f (u n) - f (u m)‖ := by
        change ‖f (u n - u m)‖ = ‖f (u n) - f (u m)‖
        rw [map_sub]
      rw [hval]
      exact hN f hf n (hle.trans hn) m (hle.trans hm)
  rw [NormedSpace.isWeaklySeqComplete_def, isSeqCompleteTVS_iff, isCompleteOver_iff]
  refine ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (fun n ↦ toWeakSpace 𝕜 E (u n)) ((hcauchy_iff u).mpr hu)
    exact ⟨(toWeakSpace 𝕜 E).symm y, by simpa using hy⟩
  · obtain ⟨x, hx⟩ := h (fun n ↦ (toWeakSpace 𝕜 E).symm (w n))
      ((hcauchy_iff _).mp (by simpa using hw))
    exact ⟨toWeakSpace 𝕜 E x, by simpa using hx⟩

/-- Concrete classical witness on the Hilbert space `ℓ₂(ℕ, 𝕜)` (`𝕜 = ℝ` or `ℂ`) equipped with its
weak topology `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)`: it is nontrivial, Hausdorff, locally convex,
separable, and sequentially complete, yet neither complete nor countably complete. -/
theorem weakSpace_lp_two_isSeqCompleteTVS_not_isCountablyComplete (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      T2Space (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      LocallyConvexSpace ℝ (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      TopologicalSpace.SeparableSpace (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      IsSeqCompleteTVS (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ IsTVSComplete (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ IsCountablyComplete (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  have hnontriv : Nontrivial (WeakSpace 𝕜 H) := by
    refine ⟨toWeakSpace 𝕜 H 0, toWeakSpace 𝕜 H (lp.single 2 0 (1 : 𝕜)), fun h ↦ ?_⟩
    have h0 := congr_fun (congr_arg Subtype.val ((toWeakSpace 𝕜 H).injective h)) 0
    simp at h0
  have hlc : LocallyConvexSpace ℝ (WeakSpace 𝕜 H) :=
    (LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 H).flip).toLocallyConvexSpace
  have _ : TopologicalSpace.SeparableSpace H := lp.separableSpace (by norm_num)
  have hsep : TopologicalSpace.SeparableSpace (WeakSpace 𝕜 H) :=
    (toWeakSpace 𝕜 H).surjective.denseRange.separableSpace (toWeakSpaceCLM 𝕜 H).continuous
  have hseq : IsSeqCompleteTVS (WeakSpace 𝕜 H) :=
    isSeqCompleteTVS_weakSpace_iff_isWeaklySeqComplete.mpr
      (NormedSpace.isWeaklySeqComplete_lp (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num))
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) :=
    lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  let e : WeakSpace 𝕜 H ≃L[𝕜] WeakDual 𝕜 (StrongDual 𝕜 H) :=
    weakSpaceEquivWeakDualStrongDual hrefl
  have hinf_dual : ¬ Module.Finite 𝕜 (StrongDual 𝕜 H) := by
    intro hfin
    let d := (lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num)).toLinearEquiv
    have hfin_H : Module.Finite 𝕜 H := Module.Finite.equiv d.symm
    exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := 𝕜)).finite
  have _ : TopologicalSpace.SeparableSpace (StrongDual 𝕜 H) := by
    let d := (lp.dualEquiv 𝕜 ℕ 2 2 (by norm_num)).toContinuousLinearEquiv
    exact d.surjective.denseRange.separableSpace d.continuous
  have hnot_count_dual : ¬ IsCountablyComplete (WeakDual 𝕜 (StrongDual 𝕜 H)) :=
    (not_isCountablyComplete_weakDual_of_infiniteDimensional hinf_dual).2.2.2
  have hnot_count : ¬ IsCountablyComplete (WeakSpace 𝕜 H) := fun hc ↦
    hnot_count_dual fun G ↦ (isCompleteOver_congr_equiv e (G := G)).mp (hc G)
  have hnot_compl : ¬ IsTVSComplete (WeakSpace 𝕜 H) :=
    fun h ↦ hnot_count h.isCountablyComplete
  exact ⟨hnontriv, inferInstance, hlc, hsep, hseq, hnot_compl, hnot_count⟩

/-- Sequential completeness does not imply countable completeness: there exists a nontrivial
Hausdorff locally convex real topological vector space (namely `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`)
that is sequentially complete (`IsSeqCompleteTVS`) yet not countably complete
(`¬ IsCountablyComplete`). -/
theorem exists_tvs_isSeqCompleteTVS_not_isCountablyComplete :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X),
      Nontrivial X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧ ContinuousSMul ℝ X ∧
      LocallyConvexSpace ℝ X ∧ IsSeqCompleteTVS X ∧ ¬ IsCountablyComplete X := by
  obtain ⟨hnontriv, ht2, hlc, -, hseq, -, hnot_count⟩ :=
    weakSpace_lp_two_isSeqCompleteTVS_not_isCountablyComplete ℝ
  exact ⟨WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2), inferInstance, inferInstance, inferInstance,
    hnontriv, ht2, inferInstance, inferInstance, hlc, hseq, hnot_count⟩

/-! ### A countably complete incomplete TVS of continuum cardinality -/

/-- The linear subspace of `Set.Icc (0 : ℝ) 1 → ℝ` consisting of functions `f : [0, 1] → ℝ` whose
support `Function.support f = {t | f t ≠ 0}` is countable, endowed with the subspace topology of
pointwise convergence. -/
def countableSupportUnitIntervalSubmodule : Submodule ℝ (Set.Icc (0 : ℝ) 1 → ℝ) where
  carrier := {f : Set.Icc (0 : ℝ) 1 → ℝ | (Function.support f).Countable}
  zero_mem' := by simp [Function.support_zero]
  add_mem' {f g} hf hg := (hf.union hg).mono (Function.support_add f g)
  smul_mem' c f hf := hf.mono fun t ht ↦ by
    rw [Function.mem_support, Pi.smul_apply, smul_eq_mul] at ht
    exact Function.mem_support.mpr (right_ne_zero_of_mul ht)

/-- Membership in `countableSupportUnitIntervalSubmodule` is countability of the support. -/
@[simp, grind =]
lemma mem_countableSupportUnitIntervalSubmodule_iff {f : Set.Icc (0 : ℝ) 1 → ℝ} :
    f ∈ countableSupportUnitIntervalSubmodule ↔ (Function.support f).Countable := by
  rfl

/-- The countable-support subspace of `ℝ^{[0, 1]}` has continuum cardinality (`𝔠`). -/
theorem cardinal_countableSupportUnitIntervalSubmodule :
    #(countableSupportUnitIntervalSubmodule) = 𝔠 := by
  classical
  refine le_antisymm ?_ ?_
  · let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    have hsurj : ∀ f : countableSupportUnitIntervalSubmodule, f.1 ≠ 0 →
        ∃ g : ℕ → Function.support f.1, Function.Surjective g := by
      intro f hf
      have hne : (Function.support f.1).Nonempty := Function.support_nonempty_iff.mpr hf
      have hc : (Function.support f.1).Countable :=
        mem_countableSupportUnitIntervalSubmodule_iff.mp f.2
      exact hc.exists_surjective hne
    let encode : countableSupportUnitIntervalSubmodule → (ℕ → Set.Icc (0 : ℝ) 1 × ℝ) := fun f ↦
      if hf : f.1 = 0 then fun _ ↦ (t₀, 0)
      else
        let g := (hsurj f hf).choose
        fun n ↦ ((g n).1, f.1 (g n).1)
    have hencode_inj : Function.Injective encode := by
      intro f₁ f₂ heq
      by_cases hf₁ : f₁.1 = 0
      · by_cases hf₂ : f₂.1 = 0
        · exact Subtype.ext (hf₁.trans hf₂.symm)
        · have h0 := congr_fun heq 0
          simp only [encode, dite_eq_left hf₁, dite_eq_right hf₂, Prod.mk.injEq] at h0
          exact False.elim (((hsurj f₂ hf₂).choose 0).2 h0.2.symm)
      · by_cases hf₂ : f₂.1 = 0
        · have h0 := congr_fun heq 0
          simp only [encode, dite_eq_right hf₁, dite_eq_left hf₂, Prod.mk.injEq] at h0
          exact False.elim (((hsurj f₁ hf₁).choose 0).2 h0.2)
        · simp only [encode, dite_eq_right hf₁, dite_eq_right hf₂] at heq
          apply Subtype.ext
          funext t
          by_cases ht₁ : t ∈ Function.support f₁.1
          · obtain ⟨n, hn⟩ := (hsurj f₁ hf₁).choose_spec ⟨t, ht₁⟩
            have hn_eq := congr_fun heq n
            rw [hn] at hn_eq
            have hfst : ((hsurj f₂ hf₂).choose n).1 = t := (Prod.mk.inj hn_eq).1.symm
            have hsnd : f₁.1 t = f₂.1 ((hsurj f₂ hf₂).choose n).1 := (Prod.mk.inj hn_eq).2
            rwa [hfst] at hsnd
          · by_cases ht₂ : t ∈ Function.support f₂.1
            · obtain ⟨n, hn⟩ := (hsurj f₂ hf₂).choose_spec ⟨t, ht₂⟩
              have hn_eq := congr_fun heq n
              rw [hn] at hn_eq
              have hfst : ((hsurj f₁ hf₁).choose n).1 = t := (Prod.mk.inj hn_eq).1
              rw [← hfst] at ht₁
              exact False.elim (ht₁ ((hsurj f₁ hf₁).choose n).2)
            · have hz₁ : f₁.1 t = 0 := not_not.mp (Function.mem_support.not.mp ht₁)
              have hz₂ : f₂.1 t = 0 := not_not.mp (Function.mem_support.not.mp ht₂)
              rw [hz₁, hz₂]
    calc #(countableSupportUnitIntervalSubmodule)
        ≤ #(ℕ → Set.Icc (0 : ℝ) 1 × ℝ) := Cardinal.mk_le_of_injective hencode_inj
      _ = (𝔠 * 𝔠) ^ ℵ₀ := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod,
            Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_Icc_real zero_lt_one,
            Cardinal.mk_real, Cardinal.mk_nat]
      _ = 𝔠 := by rw [Cardinal.continuum_mul_self, Cardinal.continuum_power_aleph0]
  · let embed : Set.Icc (0 : ℝ) 1 → countableSupportUnitIntervalSubmodule := fun t ↦
      ⟨Pi.single t (1 : ℝ), (Set.countable_singleton t).mono fun s hs ↦ by
        rw [Function.mem_support] at hs
        by_contra hst
        exact hs (Pi.single_eq_of_ne (M := fun _ : Set.Icc (0 : ℝ) 1 ↦ ℝ) hst 1)⟩
    have hembed_inj : Function.Injective embed := by
      intro t₁ t₂ h
      by_contra hne
      have hval := congr_fun (congr_arg Subtype.val h) t₁
      simp [embed, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    calc 𝔠 = #(Set.Icc (0 : ℝ) 1) := (Cardinal.mk_Icc_real zero_lt_one).symm
      _ ≤ #(countableSupportUnitIntervalSubmodule) := Cardinal.mk_le_of_injective hembed_inj

/-- The countable-support subspace `countableSupportUnitIntervalSubmodule` of `ℝ^{[0, 1]}` is
countably complete. -/
theorem isCountablyComplete_countableSupportUnitIntervalSubmodule :
    IsCountablyComplete countableSupportUnitIntervalSubmodule := by
  intro F x hx
  have hF_ne : F.NeBot := hx.neBot
  let y : ℕ → (Set.Icc (0 : ℝ) 1 → ℝ) := fun n ↦ (x n).1
  have hy_cauchy : IsFilterCauchySeq F y := by
    rw [isFilterCauchySeq_iff_image_sub] at hx ⊢
    intro U hU
    have hpre : Subtype.val ⁻¹' U ∈ 𝓝 (0 : countableSupportUnitIntervalSubmodule) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨B, hB, hBU⟩ := hx _ hpre
    refine ⟨B, hB, ?_⟩
    rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
    exact hBU (Set.sub_mem_sub (Set.mem_image_of_mem x hn) (Set.mem_image_of_mem x hm))
  have hPi_compl : IsTVSComplete (Set.Icc (0 : ℝ) 1 → ℝ) :=
    isTVSComplete_iff_completeSpace_of_isUniformAddGroup.mpr inferInstance
  obtain ⟨f, hf⟩ := hPi_compl.isCompleteOver F y hy_cauchy
  have hf_supp : Function.support f ⊆ ⋃ n : ℕ, Function.support (x n).1 := by
    intro t ht
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
    have hev : Filter.Tendsto (fun n ↦ (x n).1 t) F (𝓝 (f t)) :=
      (continuous_apply t).tendsto f |>.comp hf
    have hzero : (fun n : ℕ ↦ (x n).1 t) = fun _ ↦ 0 := funext hnot
    rw [hzero] at hev
    exact ht (tendsto_nhds_unique hev tendsto_const_nhds)
  have hf_mem : f ∈ countableSupportUnitIntervalSubmodule :=
    mem_countableSupportUnitIntervalSubmodule_iff.mpr
      ((Set.countable_iUnion fun n ↦
        mem_countableSupportUnitIntervalSubmodule_iff.mp (x n).2).mono hf_supp)
  refine ⟨⟨f, hf_mem⟩, ?_⟩
  exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hf

/-- The countable-support subspace `countableSupportUnitIntervalSubmodule` is dense in the product
space `Set.Icc (0 : ℝ) 1 → ℝ`. -/
theorem dense_countableSupportUnitIntervalSubmodule :
    Dense (countableSupportUnitIntervalSubmodule : Set (Set.Icc (0 : ℝ) 1 → ℝ)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨g, hgU⟩
  classical
  obtain ⟨I, V, hIV_mem, hIV_sub⟩ := isOpen_pi_iff.mp hU g hgU
  let h : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ if t ∈ I then g t else 0
  have hh_supp : Function.support h ⊆ (I : Set (Set.Icc (0 : ℝ) 1)) := by
    intro t ht
    rw [Finset.mem_coe]
    by_contra htI
    exact ht (ite_eq_right htI)
  have hh_mem : h ∈ countableSupportUnitIntervalSubmodule :=
    mem_countableSupportUnitIntervalSubmodule_iff.mpr (I.countable_toSet.mono hh_supp)
  have hh_U : h ∈ U := hIV_sub fun t htI ↦ by
    have htI' : t ∈ I := Finset.mem_coe.mp htI
    change (if t ∈ I then g t else 0) ∈ V t
    rw [ite_eq_left htI']
    exact (hIV_mem t htI').2
  exact ⟨h, hh_U, hh_mem⟩

/-- The countable-support subspace `countableSupportUnitIntervalSubmodule` of `ℝ^{[0, 1]}` is not
complete (`¬ IsTVSComplete countableSupportUnitIntervalSubmodule`), since it is a dense proper
subspace of the Hausdorff topological vector space `ℝ^{[0, 1]}`. -/
theorem not_isTVSComplete_countableSupportUnitIntervalSubmodule :
    ¬ IsTVSComplete countableSupportUnitIntervalSubmodule := by
  have : IsUniformAddGroup countableSupportUnitIntervalSubmodule :=
    countableSupportUnitIntervalSubmodule.toAddSubgroup.isUniformAddGroup
  rw [isTVSComplete_iff_completeSpace_of_isUniformAddGroup]
  intro hcompl
  have hclosed :
      IsClosed (countableSupportUnitIntervalSubmodule : Set (Set.Icc (0 : ℝ) 1 → ℝ)) := by
    have hrange : Set.range (Subtype.val : countableSupportUnitIntervalSubmodule →
        Set.Icc (0 : ℝ) 1 → ℝ) = countableSupportUnitIntervalSubmodule := Subtype.range_coe
    rw [← hrange]
    exact ((completeSpace_iff_isComplete_range
      isUniformEmbedding_subtype_val.isUniformInducing).mp hcompl).isClosed
  have huniv : (countableSupportUnitIntervalSubmodule : Set (Set.Icc (0 : ℝ) 1 → ℝ)) = Set.univ :=
    hclosed.closure_eq ▸ dense_countableSupportUnitIntervalSubmodule.closure_eq
  have hone_mem_set : (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) ∈
      (countableSupportUnitIntervalSubmodule : Set (Set.Icc (0 : ℝ) 1 → ℝ)) := by
    rw [huniv]
    exact Set.mem_univ _
  have hone_mem : (Function.support (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ))).Countable :=
    mem_countableSupportUnitIntervalSubmodule_iff.mp hone_mem_set
  have hsupp_one : Function.support (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) = Set.univ := by
    ext t; simp
  have hcount_univ : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Countable :=
    hsupp_one ▸ hone_mem
  have hcount_type : Countable (Set.Icc (0 : ℝ) 1) :=
    Set.countable_univ_iff.mp hcount_univ
  have hIcc_count : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp hcount_type
  have h10 : (1 : ℝ) ≤ 0 := (Cardinal.Real.Icc_countable_iff (x := 0) (y := 1)).mp hIcc_count
  linarith

/-- Consequently, `countableSupportUnitIntervalSubmodule` is not asymptotically countable. -/
theorem not_isAsymptoticallyCountable_countableSupportUnitIntervalSubmodule :
    ¬ IsAsymptoticallyCountable countableSupportUnitIntervalSubmodule :=
  fun hasymp ↦ not_isTVSComplete_countableSupportUnitIntervalSubmodule
    ((isTVSComplete_iff_isCountablyComplete_of_isAsymptoticallyCountable hasymp).mpr
      isCountablyComplete_countableSupportUnitIntervalSubmodule)

/-- There exists a Hausdorff locally convex topological vector space `X` over `ℝ` of continuum
cardinality (`#X = 𝔠`) that is countably complete (`IsCountablyComplete X`) yet not complete
(`¬ IsTVSComplete X`). -/
theorem exists_tvs_continuum_isCountablyComplete_not_isTVSComplete :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : TopologicalSpace X),
      #X = 𝔠 ∧ T2Space X ∧ IsTopologicalAddGroup X ∧ ContinuousSMul ℝ X ∧
      LocallyConvexSpace ℝ X ∧ IsCountablyComplete X ∧ ¬ IsTVSComplete X :=
  ⟨countableSupportUnitIntervalSubmodule, inferInstance, inferInstance, inferInstance,
    cardinal_countableSupportUnitIntervalSubmodule, inferInstance, inferInstance, inferInstance,
    inferInstance, isCountablyComplete_countableSupportUnitIntervalSubmodule,
    not_isTVSComplete_countableSupportUnitIntervalSubmodule⟩

end Papers.arxiv_2106_15192
