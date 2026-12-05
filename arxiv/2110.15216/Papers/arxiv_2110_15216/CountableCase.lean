module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2110_15216.Transversal

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Countable Case: Partition-Transversal Sequences and Ultrafilter Topologies

This module formalizes Case 1 (the countably infinite abelian group case) of the main theorem of
Igor Protasov's paper *On a question of Clark and Ledet* (`arXiv:2110.15216v1`), proved under
standard Lean axioms.

Given a $T$-sequence `a : ℕ → G` on a countably infinite abelian group `G` with `seqTopology a ≠ ⊥`,
we construct an injective $T$-sequence `b : ℕ → G` with `seqTopology b` transversal to
`seqTopology a` and pairwise transversal `subseqTopology b W₁`, `subseqTopology b W₂` across
disjoint infinite `W₁, W₂ ⊆ ℕ`. For each free ultrafilter `φ` on `ℕ`, the topology
`seqTopology a ⊔ ultrafilterSeqTopology b φ` ($\tau \wedge \tau_\varphi$) is Hausdorff and makes `a`
converge to `0`, and distinct free ultrafilters yield distinct meets. Together with the existence of
a non-discrete $T$-sequence on `G` (covering `seqTopology a = ⊥`), this gives `2 ^ (2 ^ #G)`
Hausdorff group topologies in which `a` converges to `0`.

## Main declarations

* `AddGroupTopology.exists_isTSequence_seqTopology_ne_bot` and
  `AddGroupTopology.exists_t2Space_ne_bot_of_countable_infinite`: every countably infinite abelian
  group admits a non-trivial $T$-sequence and a non-discrete Hausdorff additive group topology.
* `AddGroupTopology.exists_injective_transversal_partition_seq` and
  `AddGroupTopology.exists_isTransversal_of_isTSequence`: simultaneous diagonal construction of an
  injective $T$-sequence `b` with `seqTopology b` transversal to `seqTopology a` and pairwise
  transversal subsequence topologies across disjoint infinite subsets of `ℕ`.
* `AddGroupTopology.ultrafilterSeqTopology`: the ultrafilter subsequence topology
  `⨅ F ∈ (φ : Filter ℕ), subseqTopology b F` ($\tau_\varphi$), together with
  `AddGroupTopology.ultrafilterSeqTopology_le_seqTopology`,
  `AddGroupTopology.t2Space_ultrafilterSeqTopology`,
  `AddGroupTopology.ultrafilterSeqTopology_ne_bot`,
  `AddGroupTopology.isTransversal_ultrafilterSeqTopology_of_ne`, and
  `AddGroupTopology.sup_ultrafilterSeqTopology_injective`.
* `AddGroupTopology.card_free_ultrafilter_nat`: there are `2 ^ (2 ^ ℵ₀)` free ultrafilters on `ℕ`.
* `AddGroupTopology.card_convergentHausdorffSet_of_countable` and
  `AddGroupTopology.card_hausdorff_of_countable`: every $T$-sequence on a countably infinite
  abelian group `G` converges to `0` in `2 ^ (2 ^ #G)` Hausdorff group topologies, and `G` carries
  `2 ^ (2 ^ #G)` Hausdorff group topologies in total.

## Source correspondence

* Lines 121–123 of `main.tex`: discrete reduction to the total count of Hausdorff group topologies
  on a countably infinite abelian group (`AddGroupTopology.exists_isTSequence_seqTopology_ne_bot`,
  `AddGroupTopology.card_hausdorff_of_countable`).
* Lines 127–130 of `main.tex`: existence of a transversal group topology $\tau'$ and an injective
  partition-transversal sequence $(b_n)_{n \in \omega}$
  (`AddGroupTopology.exists_isTransversal_of_isTSequence`,
  `AddGroupTopology.exists_injective_transversal_partition_seq`).
* Lines 131–139 of `main.tex`: ultrafilter topologies $\tau_\varphi$, pairwise transversality of
  $\tau_\varphi$ and $\tau_\psi$ for distinct free ultrafilters, injectivity of
  $\varphi \mapsto \tau \wedge \tau_\varphi$, free ultrafilter cardinality $2^{\mathfrak{c}}$, and
  conclusion of Case 1 (`AddGroupTopology.ultrafilterSeqTopology`,
  `AddGroupTopology.isTransversal_ultrafilterSeqTopology_of_ne`,
  `AddGroupTopology.sup_ultrafilterSeqTopology_injective`,
  `AddGroupTopology.card_free_ultrafilter_nat`,
  `AddGroupTopology.card_convergentHausdorffSet_of_countable`).

## Formalization notes

None. On line 133 of `main.tex`, "distinct ultrafilters" refers back to the free ultrafilters on
$\omega$ for which $\tau_\varphi$ was defined on line 131; accordingly,
`AddGroupTopology.isTransversal_ultrafilterSeqTopology_of_ne` carries explicit free-ultrafilter
hypotheses `(φ : Filter ℕ) ≤ Filter.cofinite` and `(ψ : Filter ℕ) ≤ Filter.cofinite`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Cardinal Pointwise Topology

universe u

namespace Papers.arxiv_2110_15216

namespace AddGroupTopology

/-! ### Non-discrete Hausdorff group topologies on countably infinite abelian groups -/

section NonDiscreteExistence

private def ratCastAddHom : ℚ →+ ℝ := AddMonoidHom.mk' (Rat.cast : ℚ → ℝ) Rat.cast_add

private noncomputable def ratToRealAddCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    ratCastAddHom fun _ hq ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨k, rfl⟩
      exact AddSubgroup.mem_comap.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [ratCastAddHom]⟩)

private lemma ratToRealAddCircle_injective : Function.Injective ratToRealAddCircle := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | H q =>
    change QuotientAddGroup.mk (ratCastAddHom q) = (0 : AddCircle (1 : ℝ)) at hx
    rcases AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hx) with ⟨k, hk⟩
    have hq : k • (1 : ℚ) = q := Rat.cast_injective (α := ℝ) (by simpa [ratCastAddHom] using hk)
    exact (QuotientAddGroup.eq_zero_iff q).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hq⟩)

variable {G : Type u} [AddCommGroup G] [Countable G] [Infinite G]

/-- Every countably infinite abelian group `G` admits a $T$-sequence `a : ℕ → G` whose sequence
topology `seqTopology a` is non-discrete (`≠ ⊥`). -/
theorem exists_isTSequence_seqTopology_ne_bot :
    ∃ a : ℕ → G, IsTSequence a ∧ seqTopology a ≠ ⊥ := by
  have hchar : ∀ x : {g : G // g ≠ 0}, ∃ χ : G →+ AddCircle (1 : ℝ), χ x.1 ≠ 0 := fun x ↦ by
    by_contra! hall
    refine x.2 (CharacterModule.eq_zero_of_character_apply fun c ↦ ?_)
    exact (map_eq_zero_iff ratToRealAddCircle ratToRealAddCircle_injective).mp
      (hall (ratToRealAddCircle.comp c))
  choose χ hχ using hchar
  let P := {g : G // g ≠ 0} → AddCircle (1 : ℝ)
  let Φ : G →+ P := AddMonoidHom.pi χ
  have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun g hg ↦ by
    by_contra hg0
    exact hχ ⟨g, hg0⟩ (congr_fun hg ⟨g, hg0⟩)
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let τ₀ : AddGroupTopology G :=
    ⟨TopologicalSpace.induced Φ inferInstance, isTopologicalAddGroup_induced Φ⟩
  let _ : TopologicalSpace G := τ₀.toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := τ₀.toIsTopologicalAddGroup
  have hΦ_ind : Topology.IsInducing Φ := ⟨rfl⟩
  have hΦ_emb : Topology.IsEmbedding Φ := ⟨hΦ_ind, hΦ_inj⟩
  have ht2 : T2Space G := hΦ_emb.t2Space
  have hfirst : FirstCountableTopology G := hΦ_ind.firstCountableTopology
  have hτ₀_ne_bot : τ₀ ≠ ⊥ := fun hbot ↦ by
    have hind_bot : TopologicalSpace.induced Φ inferInstance = (⊥ : TopologicalSpace G) :=
      congrArg _root_.AddGroupTopology.toTopologicalSpace hbot
    have hdiscR : DiscreteTopology Φ.range := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨_, g, rfl⟩
      have hg_open : @IsOpen G (TopologicalSpace.induced Φ inferInstance) {g} := by
        rw [hind_bot]
        exact @isOpen_discrete G ⊥ (discreteTopology_bot G) {g}
      rcases isOpen_induced_iff.mp hg_open with ⟨U, hU_open, hU_pre⟩
      have hsub_eq : ((↑) : Φ.range → P) ⁻¹' U = {⟨Φ g, g, rfl⟩} := by
        ext ⟨_, g', rfl⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
        change Φ g' ∈ U ↔ Φ g' = Φ g
        rw [← Set.mem_preimage, hU_pre, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h ▸ rfl, fun h ↦ hΦ_inj h⟩
      exact hsub_eq ▸ hU_open.preimage continuous_subtype_val
    have : CompactSpace Φ.range :=
      isCompact_iff_compactSpace.mp Φ.range.isClosed_of_discreteTopology.isCompact
    have : Finite Φ.range := finite_of_compact_of_discrete
    have : Finite G := Finite.of_injective (fun g ↦ (⟨Φ g, ⟨g, rfl⟩⟩ : Φ.range))
      (fun _ _ h ↦ hΦ_inj (Subtype.ext_iff.mp h))
    exact not_finite G
  have h0_not_mem : ({0} : Set G) ∉ 𝓝 (0 : G) := by
    rwa [← nhdsZero_def, ← eq_bot_iff_singleton_zero_mem_nhdsZero]
  rcases (𝓝 (0 : G)).exists_antitone_basis with ⟨V, hV_basis⟩
  have hex : ∀ n : ℕ, ∃ x : G, x ∈ V n ∧ x ≠ 0 := fun n ↦ by
    by_contra! hsub
    exact h0_not_mem (Filter.mem_of_superset (hV_basis.toHasBasis.mem_of_mem trivial (i := n))
      fun x hx ↦ Set.mem_singleton_iff.mpr (hsub x hx))
  choose a haV ha_ne using hex
  have htend : Filter.Tendsto a Filter.atTop (nhdsZero τ₀) := by
    rw [nhdsZero_def, hV_basis.toHasBasis.tendsto_right_iff]
    exact fun n _ ↦ Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hV_basis.antitone hm (haV m)⟩
  refine ⟨a, ⟨τ₀, ht2, htend⟩, fun hbot ↦ ?_⟩
  rcases Filter.eventually_atTop.mp (seqTopology_eq_bot_iff.mp hbot) with ⟨N, hN⟩
  exact ha_ne N (hN N le_rfl)

/-- Every countably infinite abelian group `G` admits a non-discrete Hausdorff additive group
topology. -/
theorem exists_t2Space_ne_bot_of_countable_infinite :
    ∃ τ : AddGroupTopology G, @T2Space G τ.toTopologicalSpace ∧ τ ≠ ⊥ := by
  rcases exists_isTSequence_seqTopology_ne_bot (G := G) with ⟨a, ha, hne⟩
  exact ⟨seqTopology a, isTSequence_iff_t2Space_seqTopology.mp ha, hne⟩

end NonDiscreteExistence

/-! ### Diagonal construction of a partition-transversal $T$-sequence -/

section DiagonalConstruction

private lemma isClosed_and_interior_empty_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsClosed A ∧ interior A = ∅) (hB : IsClosed B ∧ interior B = ∅) :
    IsClosed (A ∪ B) ∧ interior (A ∪ B) = ∅ := by
  refine ⟨hA.1.union hB.1, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have hO_sub : interior (A ∪ B) \ A ⊆ B := fun _ ⟨hy, hyA⟩ ↦ (interior_subset hy).resolve_left hyA
  have hO_empty : interior (A ∪ B) \ A = ∅ := Set.subset_empty_iff.mp
    (hB.2 ▸ interior_maximal hO_sub (isOpen_interior.sdiff hA.1))
  have h_in_A : interior (A ∪ B) ⊆ A := fun y hy ↦
    by_contradiction fun hyA ↦ Set.eq_empty_iff_forall_notMem.mp hO_empty y ⟨hy, hyA⟩
  exact Set.eq_empty_iff_forall_notMem.mp hA.2 x (interior_maximal h_in_A isOpen_interior hx)

private lemma isClosed_and_interior_empty_biUnion {X ι : Type*} [TopologicalSpace X] {s : Set ι}
    (hs : s.Finite) {B : ι → Set X} (hB : ∀ i ∈ s, IsClosed (B i) ∧ interior (B i) = ∅) :
    IsClosed (⋃ i ∈ s, B i) ∧ interior (⋃ i ∈ s, B i) = ∅ := by
  revert hB
  refine Set.Finite.induction_on s hs (by simp) fun {a s} _ _ ih hB ↦ ?_
  rw [Set.biUnion_insert]
  exact isClosed_and_interior_empty_union (hB a (Set.mem_insert a s))
    (ih fun i hi ↦ hB i (Set.mem_insert_of_mem a hi))

/-- Cantor's nested-compactness lemma for countable topological abelian groups: if multiplication
by `c : ℤ` has infinite image on every `0`-neighborhood and `K` is compact, then
`{x : G | c • x ∈ K}` is closed with empty interior. -/
private lemma isClosed_and_interior_empty_zsmul_preimage {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [Countable G] {c : ℤ}
    (hc : ∀ U ∈ 𝓝 (0 : G), ((fun x : G ↦ c • x) '' U).Infinite) {K : Set G}
    (hK : IsCompact K) :
    IsClosed {x : G | c • x ∈ K} ∧ interior {x : G | c • x ∈ K} = ∅ := by
  let F : Set G := {x : G | c • x ∈ K}
  refine ⟨hK.isClosed.preimage (continuous_zsmul c),
    Set.eq_empty_iff_forall_notMem.mpr fun x₀ hx₀ ↦ ?_⟩
  have hF_nhds : F ∈ 𝓝 x₀ := mem_nhds_iff.mpr ⟨interior F, interior_subset, isOpen_interior, hx₀⟩
  let W₀ : Set G := (fun u : G ↦ x₀ + u) ⁻¹' F
  have hcont_x₀ : Continuous (fun u : G ↦ x₀ + u) := continuous_const.add continuous_id
  have hW₀ : W₀ ∈ 𝓝 (0 : G) :=
    hcont_x₀.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hF_nhds)
  let K' : Set G := (fun y : G ↦ y - c • x₀) '' K
  have hK'_comp : IsCompact K' := hK.image (continuous_sub_right (c • x₀))
  have hW₀_sub : (fun x : G ↦ (0 : G) + c • x) '' W₀ ⊆ K' := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨c • (x₀ + u), hu, by dsimp only; rw [zsmul_add, add_sub_cancel_left, zero_add]⟩
  have hK'_ne : K'.Nonempty := ⟨0, by simpa using hW₀_sub ⟨0, mem_of_mem_nhds hW₀, by simp⟩⟩
  have : Nonempty K' := hK'_ne.to_subtype
  rcases exists_surjective_nat K' with ⟨κ, hκ⟩
  let State := {p : G × {U : Set G // U ∈ 𝓝 (0 : G)} //
    (fun x : G ↦ p.1 + c • x) '' p.2.1 ⊆ K'}
  have hstep : ∀ (m : ℕ) (S : State), ∃ S' : State,
      (fun x : G ↦ S'.1.1 + c • x) '' S'.1.2.1 ⊆ (fun x : G ↦ S.1.1 + c • x) '' S.1.2.1 ∧
      (κ m).1 ∉ closure ((fun x : G ↦ S'.1.1 + c • x) '' S'.1.2.1) := by
    intro m ⟨⟨y, ⟨U, hU⟩⟩, hyU⟩
    have hadd_nhds : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
      continuous_add.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hU)
    rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hadd_nhds
    rcases hadd_nhds with ⟨U', hU', hU'U⟩
    have hex_u : ∃ u ∈ U', y + c • u ≠ (κ m).1 := by
      by_contra! hall
      refine hc U' hU' ((Set.finite_singleton ((κ m).1 - y)).subset ?_)
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.mem_singleton_iff, ← hall u hu, add_sub_cancel_left]
    rcases hex_u with ⟨u, huU', hy'_ne⟩
    let y' : G := y + c • u
    rcases t2_separation hy'_ne with ⟨O, O', hO, hO', hy'O, hκO', hdisj⟩
    have hκ_not_cl : (κ m).1 ∉ closure O := fun hmem ↦
      closure_minimal (Disjoint.subset_compl_right hdisj) hO'.isClosed_compl hmem hκO'
    have hcont : Continuous (fun x : G ↦ y' + c • x) :=
      continuous_const.add (continuous_zsmul c)
    let U_next : Set G := U' ∩ (fun x : G ↦ y' + c • x) ⁻¹' O
    have hU_next : U_next ∈ 𝓝 (0 : G) :=
      Filter.inter_mem hU' (hcont.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hy'O))
    have hinc : (fun x : G ↦ y' + c • x) '' U_next ⊆ (fun x : G ↦ y + c • x) '' U := by
      rintro _ ⟨x, ⟨hxU', _⟩, rfl⟩
      exact ⟨u + x, hU'U (Set.mk_mem_prod huU' hxU'), by simp only [y', zsmul_add, add_assoc]⟩
    have hincO : (fun x : G ↦ y' + c • x) '' U_next ⊆ O := by rintro _ ⟨_, ⟨_, hxO⟩, rfl⟩; exact hxO
    exact ⟨⟨(y', ⟨U_next, hU_next⟩), hinc.trans hyU⟩, hinc,
      fun hcl ↦ hκ_not_cl (closure_mono hincO hcl)⟩
  let seq : ℕ → State :=
    Nat.rec ⟨(0, ⟨W₀, hW₀⟩), hW₀_sub⟩ fun m S ↦ Classical.choose (hstep m S)
  have hseq_spec := fun m ↦ Classical.choose_spec (hstep m (seq m))
  let C : ℕ → Set G := fun m ↦ closure ((fun x : G ↦ (seq m).1.1 + c • x) '' (seq m).1.2.1)
  have hC0_sub : C 0 ⊆ K' := closure_minimal (seq 0).2 hK'_comp.isClosed
  rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun m ↦ closure_mono (hseq_spec m).1)
      (fun m ↦ ⟨(seq m).1.1, subset_closure ⟨0, mem_of_mem_nhds (seq m).1.2.2, by simp⟩⟩)
      (hK'_comp.of_isClosed_subset isClosed_closure hC0_sub)
      (fun _ ↦ isClosed_closure) with ⟨z, hz⟩
  rcases hκ ⟨z, hC0_sub (Set.mem_iInter.mp hz 0)⟩ with ⟨m, hm⟩
  have hzm1 : (κ m).1 ∈ C (m + 1) := by
    rw [hm]
    exact Set.mem_iInter.mp hz (m + 1)
  exact (hseq_spec m).2 hzm1

private lemma isCompact_subseqStepSet_univ {G : Type u} [AddCommGroup G] (a : ℕ → G) (k : ℕ) :
    @IsCompact G (seqTopology a).toTopologicalSpace (subseqStepSet a Set.univ k) := by
  let _ : TopologicalSpace G := (seqTopology a).toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := (seqTopology a).toIsTopologicalAddGroup
  have htend0 : Filter.Tendsto a Filter.atTop (𝓝 (0 : G)) :=
    nhdsZero_def (seqTopology a) ▸ tendsto_seqTopology a
  have htend_pos : Filter.Tendsto (fun m : ℕ ↦ a (k + m)) Filter.atTop (𝓝 (0 : G)) :=
    htend0.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hm ↦ by omega⟩)
  have htend_neg : Filter.Tendsto (fun m : ℕ ↦ -a (k + m)) Filter.atTop (𝓝 (0 : G)) := by
    simpa only [neg_zero] using htend_pos.neg
  have heq : subseqStepSet a Set.univ k =
      insert (0 : G) (Set.range (fun m : ℕ ↦ a (k + m))) ∪
        insert (0 : G) (Set.range (fun m : ℕ ↦ -a (k + m))) := by
    ext x; rw [mem_subseqStepSet_iff]; refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨n, -, hkn, rfl | rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨n - k, by dsimp only; rw [Nat.add_sub_of_le hkn]⟩)
      · exact Or.inr (Or.inr ⟨n - k, by dsimp only; rw [Nat.add_sub_of_le hkn]⟩)
    · rintro ((rfl | ⟨m, rfl⟩) | (rfl | ⟨m, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr ⟨k + m, Set.mem_univ _, Nat.le_add_right k m, Or.inl rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨k + m, Set.mem_univ _, Nat.le_add_right k m, Or.inr rfl⟩
  exact heq ▸ htend_pos.isCompact_insert_range.union htend_neg.isCompact_insert_range

private def finPartialSum {G : Type u} [AddGroup G] (a : ℕ → G) :
    {n : ℕ} → (Fin n → ℕ) → Set G
  | 0, _ => {0}
  | n + 1, f =>
    finPartialSum a (fun k : Fin n ↦ f k.castSucc) + subseqStepSet a Set.univ (f (Fin.last n))

private lemma finPartialSum_snoc {G : Type u} [AddGroup G] (a : ℕ → G) {n : ℕ}
    (f : Fin n → ℕ) (k₀ : ℕ) :
    finPartialSum a (Fin.snoc f k₀) = finPartialSum a f + subseqStepSet a Set.univ k₀ := by
  simp only [finPartialSum, Fin.snoc_castSucc, Fin.snoc_last]

private lemma finPartialSum_eq_subseqPartialSum {G : Type u} [AddGroup G] (a : ℕ → G)
    (f : ℕ → ℕ) :
    ∀ n : ℕ, finPartialSum a (fun k : Fin n ↦ f k.1) = subseqPartialSum a Set.univ f n
  | 0 => by simp [finPartialSum]
  | n + 1 => by
    simp only [finPartialSum, Fin.val_castSucc, Fin.val_last, subseqPartialSum_succ,
      finPartialSum_eq_subseqPartialSum a f n]

private lemma isCompact_finPartialSum {G : Type u} [AddCommGroup G] (a : ℕ → G) :
    ∀ {n : ℕ} (f : Fin n → ℕ),
      @IsCompact G (seqTopology a).toTopologicalSpace (finPartialSum a f)
  | 0, _ => by
    let _ : TopologicalSpace G := (seqTopology a).toTopologicalSpace
    exact isCompact_singleton
  | n + 1, f => by
    let _ : TopologicalSpace G := (seqTopology a).toTopologicalSpace
    have hgrp : IsTopologicalAddGroup G := (seqTopology a).toIsTopologicalAddGroup
    exact (isCompact_finPartialSum a (fun k : Fin n ↦ f k.castSucc)).add
      (isCompact_subseqStepSet_univ a (f (Fin.last n)))

private lemma subseqPartialSum_mono {G : Type u} [AddGroup G] (a : ℕ → G) (W : Set ℕ)
    (f : ℕ → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    subseqPartialSum a W f m₁ ⊆ subseqPartialSum a W f m₂ := by
  induction hm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    exact fun x hx ↦ ⟨x, ih hx, 0, mem_subseqStepSet_iff.mpr (Or.inl rfl), add_zero x⟩

private def coeffBox (n : ℕ) (M : ℕ → ℤ) : Set (Fin n → ℤ) :=
  {c : Fin n → ℤ | ∀ k : Fin n, |c k| ≤ M k.1}

private lemma coeffBox_finite (n : ℕ) (M : ℕ → ℤ) : (coeffBox n M).Finite := by
  have heq : coeffBox n M = Set.pi Set.univ (fun k : Fin n ↦ Set.Icc (-(M k.1)) (M k.1)) := by
    ext c
    simp only [coeffBox, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, abs_le]
  exact heq ▸ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _

private def linCombSet {G : Type u} [AddCommGroup G] {n : ℕ} (b : Fin n → G) (M : ℕ → ℤ)
    (r : ℕ) : Set G :=
  (fun c : Fin n → ℤ ↦ ∑ k : Fin n, c k • b k) ''
    {c ∈ coeffBox n M | ∀ k : Fin n, k.1 < r → c k = 0}

private lemma linCombSet_finite {G : Type u} [AddCommGroup G] {n : ℕ} (b : Fin n → G)
    (M : ℕ → ℤ) (r : ℕ) : (linCombSet b M r).Finite :=
  ((coeffBox_finite n M).subset (by intro _ hc; exact hc.1)).image _

private lemma sum_range_ite_lt {G : Type u} [AddCommGroup G] (b : ℕ → G) (c : ℕ → ℤ)
    {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.range M, (if n < N then c n else 0) • b n =
      ∑ n ∈ Finset.range N, c n • b n := by
  rw [← Finset.sum_subset (Finset.range_mono hNM)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_range.mp hn, ↓reduceIte]
  · intro n _ hnN
    simp only [Finset.mem_range.not.mp hnN, ↓reduceIte, zero_zsmul]

private structure DiagStage {G : Type u} [AddCommGroup G] (a : ℕ → G)
    (gEnum : ℕ → {g : G // g ≠ 0}) (n : ℕ) where
  f : Fin n → ℕ
  b : Fin n → G
  indep : ∀ c : Fin n → ℤ, (∀ k : Fin n, |c k| ≤ 2 * ((k.1 : ℤ) + 1)) →
    ∑ k : Fin n, c k • b k = 0 → ∀ k : Fin n, c k • b k = 0
  b_ne_zero : ∀ k : Fin n, b k ≠ 0
  disj_partial : ∀ q ∈ linCombSet b (fun k ↦ (k : ℤ) + 1) 0,
    q ∈ finPartialSum a f → q = 0
  avoid_enum : ∀ r < n, (gEnum r).1 ∉ linCombSet b (fun k ↦ (k : ℤ) + 1) (r + 1)

private lemma diagStage_choose_fn {G : Type u} [AddCommGroup G] {a : ℕ → G}
    (ha : IsTSequence a) {gEnum : ℕ → {g : G // g ≠ 0}} {n : ℕ}
    (st : DiagStage a gEnum n) :
    ∃ fn : ℕ, ∀ q ∈ linCombSet st.b (fun k ↦ (k : ℤ) + 1) 0,
      q ∈ finPartialSum a (Fin.snoc st.f fn) → q = 0 := by
  let _ : TopologicalSpace G := (seqTopology a).toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := (seqTopology a).toIsTopologicalAddGroup
  have ht2 : T2Space G := isTSequence_iff_t2Space_seqTopology.mp ha
  have htend_a : Filter.Tendsto a Filter.atTop (𝓝 (0 : G)) :=
    nhdsZero_def (seqTopology a) ▸ tendsto_seqTopology a
  let Pn : Set G := finPartialSum a st.f
  have hPn_comp : IsCompact Pn := isCompact_finPartialSum a st.f
  let SQ1 : Set G := linCombSet st.b (fun k ↦ (k : ℤ) + 1) 0 \ {0}
  have hSQ1_fin : SQ1.Finite :=
    (linCombSet_finite st.b (fun k ↦ (k : ℤ) + 1) 0).subset Set.sdiff_subset
  let WA : Set G := ⋂ q ∈ SQ1, ((fun p : G ↦ q - p) '' Pn)ᶜ
  have hWA_mem : WA ∈ 𝓝 (0 : G) := by
    rw [Filter.biInter_mem hSQ1_fin]
    rintro q ⟨hqQ1, hq0⟩
    refine (hPn_comp.image (continuous_const.sub continuous_id)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨p, hp, hpq⟩
    have hqp : q = p := sub_eq_zero.mp hpq
    exact hq0 (st.disj_partial q hqQ1 (hqp ▸ hp))
  have hWAsym : WA ∩ ((fun x : G ↦ -x) ⁻¹' WA) ∈ 𝓝 (0 : G) :=
    Filter.inter_mem hWA_mem
      (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hWA_mem))
  rcases Filter.eventually_atTop.mp (htend_a hWAsym) with ⟨fn, hfn⟩
  refine ⟨fn, fun q hq hp ↦ ?_⟩
  by_contra hq0
  rw [finPartialSum_snoc] at hp
  rcases Set.mem_add.mp hp with ⟨p, hpPn, s, hs, rfl⟩
  have hsWA : s ∈ WA := by
    rw [mem_subseqStepSet_iff] at hs
    rcases hs with rfl | ⟨m, -, hfm, rfl | rfl⟩
    · exact mem_of_mem_nhds hWA_mem
    · exact (hfn m hfm).1
    · exact (hfn m hfm).2
  exact Set.mem_iInter₂.mp hsWA (p + s) ⟨hq, hq0⟩ ⟨p, hpPn, add_sub_cancel_left p s⟩

private lemma diagStage_step {G : Type u} [AddCommGroup G] [Countable G] {a : ℕ → G}
    (ha : IsTSequence a) (hne : seqTopology a ≠ ⊥) (gEnum : ℕ → {g : G // g ≠ 0}) (n : ℕ)
    (st : DiagStage a gEnum n) :
    ∃ st' : DiagStage a gEnum (n + 1),
      (∀ k : Fin n, st'.f k.castSucc = st.f k) ∧ (∀ k : Fin n, st'.b k.castSucc = st.b k) := by
  let _ : TopologicalSpace G := (seqTopology a).toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := (seqTopology a).toIsTopologicalAddGroup
  have ht2 : T2Space G := isTSequence_iff_t2Space_seqTopology.mp ha
  have h0_not_mem : ({0} : Set G) ∉ 𝓝 (0 : G) := by
    rwa [← nhdsZero_def, ← eq_bot_iff_singleton_zero_mem_nhdsZero]
  let M1 : ℕ → ℤ := fun k ↦ (k : ℤ) + 1
  let M2 : ℕ → ℤ := fun k ↦ 2 * ((k : ℤ) + 1)
  let IsTypeB : ℤ → Prop := fun c ↦ ∀ U ∈ 𝓝 (0 : G), ((fun x : G ↦ c • x) '' U).Infinite
  have hTypeA : ∀ c : ℤ, ¬ IsTypeB c → ∃ W ∈ 𝓝 (0 : G), ∀ x ∈ W, c • x = 0 := fun c hc ↦ by
    simp only [IsTypeB, not_forall, Set.not_infinite] at hc
    rcases hc with ⟨U, hU, hfin⟩
    let S : Set G := ((fun x : G ↦ c • x) '' U) \ {0}
    have hSc : Sᶜ ∈ 𝓝 (0 : G) :=
      (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    have hpre : (fun x : G ↦ c • x) ⁻¹' Sᶜ ∈ 𝓝 (0 : G) :=
      (continuous_zsmul c).continuousAt.preimage_mem_nhds (by simpa using hSc)
    exact ⟨U ∩ (fun x : G ↦ c • x) ⁻¹' Sᶜ, Filter.inter_mem hU hpre,
      fun x ⟨hxU, hxS⟩ ↦ by_contradiction fun hcx ↦ hxS ⟨⟨x, hxU, rfl⟩, hcx⟩⟩
  have hTypeB_one : IsTypeB 1 := by
    by_contra hnot
    rcases hTypeA 1 hnot with ⟨W, hW, hW0⟩
    exact h0_not_mem (Filter.mem_of_superset hW fun x hx ↦ by simpa using hW0 x hx)
  rcases diagStage_choose_fn ha st with ⟨fn, hPn1_disj⟩
  let f' : Fin (n + 1) → ℕ := Fin.snoc st.f fn
  let Pn1 : Set G := finPartialSum a f'
  have hPn1_comp : IsCompact Pn1 := isCompact_finPartialSum a f'
  let I2 : Set ℤ := Set.Icc (-(M2 n)) (M2 n)
  let I1 : Set ℤ := Set.Icc (-(M1 n)) (M1 n)
  let I2A : Set ℤ := {c ∈ I2 | ¬ IsTypeB c}
  have hI2A_fin : I2A.Finite := (Set.finite_Icc (-(M2 n)) (M2 n)).subset fun _ h ↦ h.1
  choose Wc hWc_nhds hWc_zero using fun c : I2A ↦ hTypeA c.1 c.2.2
  let W : Set G := ⋂ c : I2A, Wc c
  have hW_nhds : W ∈ 𝓝 (0 : G) := by
    have : Finite I2A := hI2A_fin.to_subtype
    exact Filter.iInter_mem.mpr hWc_nhds
  let I2B : Set ℤ := {c ∈ I2 | IsTypeB c}
  let I1B : Set ℤ := {c ∈ I1 | IsTypeB c}
  have hI2B_fin : I2B.Finite := (Set.finite_Icc (-(M2 n)) (M2 n)).subset fun _ h ↦ h.1
  have hI1B_fin : I1B.Finite := (Set.finite_Icc (-(M1 n)) (M1 n)).subset fun _ h ↦ h.1
  let Bad0 : Set G := {x : G | (1 : ℤ) • x ∈ ({0} : Set G)}
  let Bad1 : Set G := ⋃ c ∈ I2B, ⋃ q ∈ (linCombSet st.b M2 0 \ {0}),
    {x : G | c • x ∈ ({-q} : Set G)}
  let Bad2 : Set G := ⋃ c ∈ I1B, ⋃ q ∈ linCombSet st.b M1 0,
    {x : G | c • x ∈ (fun p : G ↦ p - q) '' Pn1}
  let Bad3 : Set G := ⋃ c ∈ I1B, ⋃ r ∈ Set.Iic n,
    ⋃ q ∈ linCombSet st.b M1 (r + 1), {x : G | c • x ∈ ({(gEnum r).1 - q} : Set G)}
  let Bad : Set G := (Bad0 ∪ Bad1) ∪ (Bad2 ∪ Bad3)
  have hBad : IsClosed Bad ∧ interior Bad = ∅ := by
    refine isClosed_and_interior_empty_union (isClosed_and_interior_empty_union ?_ ?_)
      (isClosed_and_interior_empty_union ?_ ?_)
    · exact isClosed_and_interior_empty_zsmul_preimage hTypeB_one isCompact_singleton
    · exact isClosed_and_interior_empty_biUnion hI2B_fin fun c hc ↦
        isClosed_and_interior_empty_biUnion ((linCombSet_finite st.b M2 0).subset Set.sdiff_subset)
          fun _ _ ↦ isClosed_and_interior_empty_zsmul_preimage hc.2 isCompact_singleton
    · exact isClosed_and_interior_empty_biUnion hI1B_fin fun c hc ↦
        isClosed_and_interior_empty_biUnion (linCombSet_finite st.b M1 0) fun q _ ↦
          isClosed_and_interior_empty_zsmul_preimage hc.2
            (hPn1_comp.image (continuous_sub_right q))
    · exact isClosed_and_interior_empty_biUnion hI1B_fin fun c hc ↦
        isClosed_and_interior_empty_biUnion (Set.finite_Iic n) fun r _ ↦
          isClosed_and_interior_empty_biUnion (linCombSet_finite st.b M1 (r + 1)) fun _ _ ↦
            isClosed_and_interior_empty_zsmul_preimage hc.2 isCompact_singleton
  have hgood_ne : (interior W \ Bad).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    exact Set.eq_empty_iff_forall_notMem.mp hBad.2 0
      (interior_maximal h_empty isOpen_interior (mem_interior_iff_mem_nhds.mpr hW_nhds))
  rcases hgood_ne with ⟨bn, hbn_intW, hbn_notBad⟩
  have hbn_typeA : ∀ c ∈ I2, ¬ IsTypeB c → c • bn = 0 := fun c hcI2 hcA ↦
    hWc_zero ⟨c, hcI2, hcA⟩ bn (Set.mem_iInter.mp (interior_subset hbn_intW) ⟨c, hcI2, hcA⟩)
  have hI1_sub_I2 : I1 ⊆ I2 := fun c hc ↦ by
    rw [Set.mem_Icc] at hc ⊢; dsimp only [M1, M2] at hc ⊢; omega
  let b' : Fin (n + 1) → G := Fin.snoc st.b bn
  refine ⟨{ f := f', b := b', indep := ?_, b_ne_zero := ?_, disj_partial := ?_,
            avoid_enum := ?_ },
    fun k ↦ by simp only [f', Fin.snoc_castSucc],
    fun k ↦ by simp only [b', Fin.snoc_castSucc]⟩
  · intro c hc_bd hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at hsum
    let c0 : Fin n → ℤ := fun k ↦ c k.castSucc
    let q : G := ∑ k : Fin n, c0 k • st.b k
    let cn : ℤ := c (Fin.last n)
    change q + cn • bn = 0 at hsum
    have hq_mem : q ∈ linCombSet st.b M2 0 :=
      ⟨c0, ⟨fun k ↦ hc_bd k.castSucc, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩, rfl⟩
    have hcn_I2 : cn ∈ I2 := by
      rw [Set.mem_Icc, ← abs_le]
      simpa [cn, M2] using hc_bd (Fin.last n)
    have hq_zero : q = 0 := by
      by_contra hq0
      by_cases hB : IsTypeB cn
      · refine hbn_notBad (Or.inl (Or.inr (Set.mem_biUnion (x := cn) ⟨hcn_I2, hB⟩
          (Set.mem_biUnion (x := q) ⟨hq_mem, hq0⟩ ?_))))
        change cn • bn ∈ ({-q} : Set G)
        rw [Set.mem_singleton_iff, eq_neg_iff_add_eq_zero, add_comm]
        exact hsum
      · exact hq0 (by simpa only [hbn_typeA cn hcn_I2 hB, add_zero] using hsum)
    have hcn_zero : cn • bn = 0 := by simpa only [hq_zero, zero_add] using hsum
    have hc0_zero := st.indep c0 (fun k ↦ hc_bd k.castSucc) hq_zero
    exact fun k ↦ Fin.lastCases (by simpa [b', cn] using hcn_zero)
      (fun j ↦ by simpa [b', c0] using hc0_zero j) k
  · refine fun k ↦ Fin.lastCases ?_ (fun j ↦ by simpa [b'] using st.b_ne_zero j) k
    simpa [b'] using fun h0 : bn = 0 ↦ hbn_notBad (Or.inl (Or.inl (by simp [Bad0, h0])))
  · rintro _ ⟨c, ⟨hc_bd, -⟩, rfl⟩ hp
    dsimp only at hp ⊢
    rw [Fin.sum_univ_castSucc] at hp ⊢
    simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at hp ⊢
    let c0 : Fin n → ℤ := fun k ↦ c k.castSucc
    let q : G := ∑ k : Fin n, c0 k • st.b k
    let cn : ℤ := c (Fin.last n)
    change q + cn • bn ∈ Pn1 at hp
    change q + cn • bn = 0
    have hq_mem : q ∈ linCombSet st.b M1 0 :=
      ⟨c0, ⟨fun k ↦ hc_bd k.castSucc, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩, rfl⟩
    have hcn_I1 : cn ∈ I1 := by
      rw [Set.mem_Icc, ← abs_le]
      simpa [cn, M1] using hc_bd (Fin.last n)
    by_cases hB : IsTypeB cn
    · exfalso
      exact hbn_notBad (Or.inr (Or.inl (Set.mem_biUnion (x := cn) ⟨hcn_I1, hB⟩
        (Set.mem_biUnion (x := q) hq_mem ⟨q + cn • bn, hp, add_sub_cancel_left q _⟩))))
    · have hcn0 : cn • bn = 0 := hbn_typeA cn (hI1_sub_I2 hcn_I1) hB
      have hq0 : q = 0 := hPn1_disj q hq_mem (by simpa only [hcn0, add_zero] using hp)
      simp only [hq0, hcn0, add_zero]
  · rintro r hr ⟨c, ⟨hc_bd, hc_supp⟩, hsum⟩
    dsimp only at hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [b', Fin.snoc_castSucc, Fin.snoc_last] at hsum
    let c0 : Fin n → ℤ := fun k ↦ c k.castSucc
    let q : G := ∑ k : Fin n, c0 k • st.b k
    let cn : ℤ := c (Fin.last n)
    change q + cn • bn = (gEnum r).1 at hsum
    have hq_mem : q ∈ linCombSet st.b M1 (r + 1) :=
      ⟨c0, ⟨fun k ↦ hc_bd k.castSucc, fun k hk ↦ hc_supp k.castSucc hk⟩, rfl⟩
    have hcn_I1 : cn ∈ I1 := by
      rw [Set.mem_Icc, ← abs_le]
      simpa [cn, M1] using hc_bd (Fin.last n)
    by_cases hB : IsTypeB cn
    · refine hbn_notBad (Or.inr (Or.inr (Set.mem_biUnion (x := cn) ⟨hcn_I1, hB⟩
        (Set.mem_biUnion (x := r) (Nat.lt_succ_iff.mp hr) (Set.mem_biUnion (x := q) hq_mem ?_)))))
      change cn • bn ∈ ({(gEnum r).1 - q} : Set G)
      rw [Set.mem_singleton_iff, ← hsum, add_sub_cancel_left]
    · have hcn0 : cn • bn = 0 := hbn_typeA cn (hI1_sub_I2 hcn_I1) hB
      have hq_eq : q = (gEnum r).1 := by simpa only [hcn0, add_zero] using hsum
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
      · exact st.avoid_enum r hr_lt (hq_eq ▸ hq_mem)
      · have hq0 : q = 0 := Finset.sum_eq_zero fun k _ ↦ by
          have hk0 : c0 k = 0 := hc_supp k.castSucc (Nat.lt_succ_of_lt k.2)
          simp [hk0]
        exact (gEnum r).2 (hq_eq.symm.trans hq0)

private lemma exists_coherent_diag_seqs {G : Type u} [AddCommGroup G] [Countable G] {a : ℕ → G}
    (ha : IsTSequence a) (hne : seqTopology a ≠ ⊥) (gEnum : ℕ → {g : G // g ≠ 0}) :
    ∃ (f_seq : ℕ → ℕ) (b_seq : ℕ → G),
      (∀ (N : ℕ) (c : ℕ → ℤ), (∀ n < N, |c n| ≤ 2 * ((n : ℤ) + 1)) →
        ∑ n ∈ Finset.range N, c n • b_seq n = 0 → ∀ n < N, c n • b_seq n = 0) ∧
      (∀ n : ℕ, b_seq n ≠ 0) ∧
      (∀ (N : ℕ) (c : ℕ → ℤ), (∀ n < N, |c n| ≤ (n : ℤ) + 1) →
        ∑ n ∈ Finset.range N, c n • b_seq n ∈ subseqPartialSum a Set.univ f_seq N →
        ∑ n ∈ Finset.range N, c n • b_seq n = 0) ∧
      (∀ (r N : ℕ) (c : ℕ → ℤ), r < N →
        (∀ n < N, (n < r + 1 → c n = 0) ∧ |c n| ≤ (n : ℤ) + 1) →
        ∑ n ∈ Finset.range N, c n • b_seq n ≠ (gEnum r).1) := by
  let stage0 : DiagStage a gEnum 0 :=
    { f := Fin.elim0, b := Fin.elim0, indep := fun _ _ _ k ↦ Fin.elim0 k,
      b_ne_zero := fun k ↦ Fin.elim0 k, disj_partial := by rintro _ ⟨_, -, rfl⟩ _; simp,
      avoid_enum := fun _ hr ↦ (Nat.not_lt_zero _ hr).elim }
  let stage : (n : ℕ) → DiagStage a gEnum n :=
    Nat.rec stage0 fun n st ↦ Classical.choose (diagStage_step ha hne gEnum n st)
  have hcoh := fun n ↦ Classical.choose_spec (diagStage_step ha hne gEnum n (stage n))
  let f_seq : ℕ → ℕ := fun k ↦ (stage (k + 1)).f (Fin.last k)
  let b_seq : ℕ → G := fun k ↦ (stage (k + 1)).b (Fin.last k)
  have hf_eq : ∀ (n : ℕ) (k : Fin n), (stage n).f k = f_seq k.1 := fun n ↦ by
    induction n with
    | zero => exact fun k ↦ Fin.elim0 k
    | succ n ih =>
      exact fun k ↦ Fin.lastCases rfl (fun j ↦ by rw [(hcoh n).1 j, ih j, Fin.val_castSucc]) k
  have hb_eq : ∀ (n : ℕ) (k : Fin n), (stage n).b k = b_seq k.1 := fun n ↦ by
    induction n with
    | zero => exact fun k ↦ Fin.elim0 k
    | succ n ih =>
      exact fun k ↦ Fin.lastCases rfl (fun j ↦ by rw [(hcoh n).2 j, ih j, Fin.val_castSucc]) k
  have hf_fun : ∀ n : ℕ, (stage n).f = fun k : Fin n ↦ f_seq k.1 := fun n ↦ funext (hf_eq n)
  have hb_fun : ∀ n : ℕ, (stage n).b = fun k : Fin n ↦ b_seq k.1 := fun n ↦ funext (hb_eq n)
  refine ⟨f_seq, b_seq, ?_, fun n ↦ (stage (n + 1)).b_ne_zero (Fin.last n), ?_, ?_⟩
  · intro N c hc_bd hsum n hn
    have hsum' : ∑ k : Fin N, c k.1 • (stage N).b k = 0 := by
      rwa [hb_fun N, Fin.sum_univ_eq_sum_range (fun m ↦ c m • b_seq m) N]
    have hk := (stage N).indep (fun k ↦ c k.1) (fun k ↦ hc_bd k.1 k.2) hsum' ⟨n, hn⟩
    rwa [hb_eq N ⟨n, hn⟩] at hk
  · intro N c hc_bd hp
    have hmem : ∑ n ∈ Finset.range N, c n • b_seq n ∈
        linCombSet (stage N).b (fun k ↦ (k : ℤ) + 1) 0 := by
      refine ⟨fun k ↦ c k.1, ⟨fun k ↦ hc_bd k.1 k.2, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩, ?_⟩
      dsimp only
      rw [hb_fun N, Fin.sum_univ_eq_sum_range (fun m ↦ c m • b_seq m) N]
    have hp' : ∑ n ∈ Finset.range N, c n • b_seq n ∈ finPartialSum a (stage N).f := by
      rwa [hf_fun N, finPartialSum_eq_subseqPartialSum]
    exact (stage N).disj_partial _ hmem hp'
  · intro r N c hrN hc hsum
    refine (stage N).avoid_enum r hrN ⟨fun k ↦ c k.1,
      ⟨fun k ↦ (hc k.1 k.2).2, fun k hk ↦ (hc k.1 k.2).1 hk⟩, ?_⟩
    dsimp only
    rw [hb_fun N, Fin.sum_univ_eq_sum_range (fun m ↦ c m • b_seq m) N, hsum]

/-- On a countably infinite abelian group `G`, for every $T$-sequence `a : ℕ → G` whose sequence
topology `seqTopology a` is non-discrete (`≠ ⊥`), there exists an injective $T$-sequence
`b : ℕ → G` such that `seqTopology a` and `seqTopology b` are transversal and
`subseqTopology b W₁` and `subseqTopology b W₂` are transversal for every pair of disjoint infinite
subsets `W₁, W₂ ⊆ ℕ`. -/
theorem exists_injective_transversal_partition_seq {G : Type u} [AddCommGroup G] [Countable G]
    [Infinite G] {a : ℕ → G} (ha : IsTSequence a) (hne : seqTopology a ≠ ⊥) :
    ∃ b : ℕ → G, Function.Injective b ∧ IsTSequence b ∧
      IsTransversal (seqTopology a) (seqTopology b) ∧
      ∀ W₁ W₂ : Set ℕ, Disjoint W₁ W₂ → W₁.Infinite → W₂.Infinite →
        IsTransversal (subseqTopology b W₁) (subseqTopology b W₂) := by
  have : Nonempty {g : G // g ≠ 0} := let ⟨g, hg⟩ := exists_ne (0 : G); ⟨⟨g, hg⟩⟩
  rcases exists_surjective_nat {g : G // g ≠ 0} with ⟨gEnum, hgEnum⟩
  rcases exists_coherent_diag_seqs ha hne gEnum with
    ⟨f_seq, b_seq, hindep, hb_ne, hdisj_part, havoid⟩
  have hb_inj : Function.Injective b_seq := by
    have hlt : ∀ {i j : ℕ}, i < j → b_seq i ≠ b_seq j := fun {i j} hij heq ↦ by
      let c : ℕ → ℤ := fun m ↦ if m = i then 1 else if m = j then -1 else 0
      have hc_bd : ∀ n < j + 1, |c n| ≤ 2 * ((n : ℤ) + 1) := fun n _ ↦ by
        dsimp only [c]; split_ifs <;> simp only [abs_one, abs_neg, abs_zero] <;> omega
      have hsplit : ∀ m : ℕ, c m • b_seq m =
          (if m = i then b_seq i else 0) + (if m = j then -b_seq j else 0) := fun m ↦ by
        dsimp only [c]
        by_cases hmi : m = i
        · subst hmi; simp [hij.ne]
        · by_cases hmj : m = j
          · subst hmj; simp [hmi]
          · simp [hmi, hmj]
      have hsum : ∑ n ∈ Finset.range (j + 1), c n • b_seq n = 0 := by
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_range, hij.trans (Nat.lt_succ_self j), Nat.lt_succ_self j,
          ↓reduceIte, heq, add_neg_cancel]
      have hi0 := hindep (j + 1) c hc_bd hsum i (hij.trans (Nat.lt_succ_self j))
      exact hb_ne i (by simpa [c] using hi0)
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlt hij heq).elim
    · rfl
    · exact (hlt hji heq.symm).elim
  have hb_tseq : IsTSequence b_seq := by
    rw [isTSequence_iff_t2Space_seqTopology, t2Space_iff_nhdsZero]
    intro x hx
    by_contra hx0
    rcases hgEnum ⟨x, hx0⟩ with ⟨r, hr⟩
    have hmem : x ∈ subseqBasicNhds b_seq Set.univ (fun i ↦ (r + 1) + i) :=
      hx _ (subseqTopology_univ b_seq ▸ subseqBasicNhds_mem_nhdsZero b_seq Set.univ _)
    rcases exists_finset_sum_of_mem_subseqBasicNhds_add hmem with ⟨N, c, hx_eq, hc⟩
    let N' : ℕ := max N (r + 1)
    let c' : ℕ → ℤ := fun n ↦ if n < N then c n else 0
    refine havoid r N' c' (lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right N (r + 1)))
      (fun n _ ↦ ⟨fun hnr ↦ ?_, ?_⟩) ?_
    · dsimp only [c']
      split_ifs with hnN
      · by_contra hcn; have := ((hc n hnN).1 hcn).2; omega
      · rfl
    · dsimp only [c']
      split_ifs with hnN
      · exact (hc n hnN).2
      · simp only [abs_zero]; omega
    · have hgx : (gEnum r).1 = x := congrArg Subtype.val hr
      rw [sum_range_ite_lt b_seq c (le_max_left N (r + 1)), ← hx_eq, hgx]
  have htrans_ab : IsTransversal (seqTopology a) (seqTopology b_seq) := by
    have hb_ne_bot : seqTopology b_seq ≠ ⊥ :=
      subseqTopology_univ b_seq ▸ subseqTopology_ne_bot_of_infinite Set.infinite_univ hb_inj.injOn
    rw [isTransversal_iff_exists_nhdsZero_inter_eq_singleton hne hb_ne_bot]
    refine ⟨subseqBasicNhds a Set.univ f_seq,
      subseqTopology_univ a ▸ subseqBasicNhds_mem_nhdsZero a Set.univ f_seq,
      subseqBasicNhds b_seq Set.univ (fun i ↦ 0 + i),
      subseqTopology_univ b_seq ▸ subseqBasicNhds_mem_nhdsZero b_seq Set.univ _, ?_⟩
    ext x
    rw [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxa, hxb⟩ ↦ ?_, fun hx0 ↦ hx0 ▸ ⟨mem_subseqBasicNhds_iff.mpr ⟨0, by simp⟩,
      mem_subseqBasicNhds_iff.mpr ⟨0, by simp⟩⟩⟩
    rcases mem_subseqBasicNhds_iff.mp hxa with ⟨m, hxm⟩
    rcases exists_finset_sum_of_mem_subseqBasicNhds_add hxb with ⟨N, c, hxsum, hc⟩
    let K : ℕ := max m N
    let c' : ℕ → ℤ := fun n ↦ if n < N then c n else 0
    have hsumK : ∑ n ∈ Finset.range K, c' n • b_seq n = x := by
      rw [sum_range_ite_lt b_seq c (le_max_right m N), ← hxsum]
    have hc'_bd : ∀ n < K, |c' n| ≤ (n : ℤ) + 1 := fun n _ ↦ by
      dsimp only [c']
      split_ifs with hnN
      · exact (hc n hnN).2
      · simp only [abs_zero]
        omega
    have hxK : ∑ n ∈ Finset.range K, c' n • b_seq n ∈ subseqPartialSum a Set.univ f_seq K := by
      rw [hsumK]; exact subseqPartialSum_mono a Set.univ f_seq (le_max_left m N) hxm
    exact hsumK ▸ hdisj_part K c' hc'_bd hxK
  refine ⟨b_seq, hb_inj, hb_tseq, htrans_ab, fun W₁ W₂ hdisj hW₁ hW₂ ↦ ?_⟩
  rw [isTransversal_iff_exists_nhdsZero_inter_eq_singleton
    (subseqTopology_ne_bot_of_infinite hW₁ hb_inj.injOn)
    (subseqTopology_ne_bot_of_infinite hW₂ hb_inj.injOn)]
  refine ⟨subseqBasicNhds b_seq W₁ (fun i ↦ 0 + i), subseqBasicNhds_mem_nhdsZero b_seq W₁ _,
    subseqBasicNhds b_seq W₂ (fun i ↦ 0 + i), subseqBasicNhds_mem_nhdsZero b_seq W₂ _, ?_⟩
  ext x
  rw [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx₁, hx₂⟩ ↦ ?_, fun hx0 ↦ hx0 ▸ ⟨mem_subseqBasicNhds_iff.mpr ⟨0, by simp⟩,
    mem_subseqBasicNhds_iff.mpr ⟨0, by simp⟩⟩⟩
  rcases exists_finset_sum_of_mem_subseqBasicNhds_add hx₁ with ⟨N₁, c₁, hx₁_eq, hc₁⟩
  rcases exists_finset_sum_of_mem_subseqBasicNhds_add hx₂ with ⟨N₂, c₂, hx₂_eq, hc₂⟩
  let N : ℕ := max N₁ N₂
  let d₁ : ℕ → ℤ := fun n ↦ if n < N₁ then c₁ n else 0
  let d₂ : ℕ → ℤ := fun n ↦ if n < N₂ then c₂ n else 0
  have hd₁_sum : ∑ n ∈ Finset.range N, d₁ n • b_seq n = x :=
    hx₁_eq ▸ sum_range_ite_lt b_seq c₁ (le_max_left N₁ N₂)
  have hd₂_sum : ∑ n ∈ Finset.range N, d₂ n • b_seq n = x :=
    hx₂_eq ▸ sum_range_ite_lt b_seq c₂ (le_max_right N₁ N₂)
  have hbd : ∀ n < N, |d₁ n - d₂ n| ≤ 2 * ((n : ℤ) + 1) := fun n _ ↦ by
    have h₁ : |d₁ n| ≤ (n : ℤ) + 1 := by
      dsimp only [d₁]
      split_ifs with h
      · exact (hc₁ n h).2
      · simp only [abs_zero]
        omega
    have h₂ : |d₂ n| ≤ (n : ℤ) + 1 := by
      dsimp only [d₂]
      split_ifs with h
      · exact (hc₂ n h).2
      · simp only [abs_zero]
        omega
    have := abs_sub (d₁ n) (d₂ n); omega
  have hsum0 : ∑ n ∈ Finset.range N, (d₁ n - d₂ n) • b_seq n = 0 := by
    have hsub_term : ∀ n : ℕ, (d₁ n - d₂ n) • b_seq n = d₁ n • b_seq n - d₂ n • b_seq n :=
      fun n ↦ by rw [sub_eq_add_neg, add_zsmul, neg_zsmul, ← sub_eq_add_neg]
    simp_rw [hsub_term]; rw [Finset.sum_sub_distrib, hd₁_sum, hd₂_sum, sub_self]
  have hterm0 := hindep N (fun n ↦ d₁ n - d₂ n) hbd hsum0
  rw [← hd₁_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  by_cases hd₁0 : d₁ n = 0
  · simp [hd₁0]
  · have hnN₁ : n < N₁ := by by_contra hnot; exact hd₁0 (by simp [d₁, hnot])
    have hnW₂ : n ∉ W₂ :=
      Disjoint.notMem_of_mem_left hdisj (((hc₁ n hnN₁).1 (by simpa [d₁, hnN₁] using hd₁0)).1)
    have hd₂0 : d₂ n = 0 := by
      dsimp only [d₂]
      split_ifs with hnN₂
      · by_contra hc₂_ne; exact hnW₂ ((hc₂ n hnN₂).1 hc₂_ne).1
      · rfl
    simpa [hd₂0] using hterm0 n (Finset.mem_range.mp hn)

/-- On a countably infinite abelian group `G`, for every $T$-sequence `a : ℕ → G` whose sequence
topology `seqTopology a` is non-discrete, there exists a Hausdorff additive group topology `τ'` on
`G` transversal to `seqTopology a`. -/
theorem exists_isTransversal_of_isTSequence {G : Type u} [AddCommGroup G] [Countable G]
    [Infinite G] {a : ℕ → G} (ha : IsTSequence a) (hne : seqTopology a ≠ ⊥) :
    ∃ τ' : AddGroupTopology G,
      @T2Space G τ'.toTopologicalSpace ∧ IsTransversal (seqTopology a) τ' := by
  rcases exists_injective_transversal_partition_seq ha hne with ⟨b, -, hb_tseq, htrans, -⟩
  exact ⟨seqTopology b, isTSequence_iff_t2Space_seqTopology.mp hb_tseq, htrans⟩

end DiagonalConstruction

/-! ### Ultrafilter subsequence topologies -/

section UltrafilterTopology

variable {G : Type u} [AddGroup G]

/-- The additive group topology `⨅ F ∈ (φ : Filter ℕ), subseqTopology b F` ($\tau_\varphi$, the
open-set join of the subsequence topologies along members of `φ`) determined by `b : ℕ → G` and an
ultrafilter `φ` on `ℕ`. -/
def ultrafilterSeqTopology (b : ℕ → G) (φ : Ultrafilter ℕ) : AddGroupTopology G :=
  ⨅ F ∈ (φ : Filter ℕ), subseqTopology b F

/-- Definitional unfolding of `AddGroupTopology.ultrafilterSeqTopology`. -/
theorem ultrafilterSeqTopology_def (b : ℕ → G) (φ : Ultrafilter ℕ) :
    ultrafilterSeqTopology b φ = ⨅ F ∈ (φ : Filter ℕ), subseqTopology b F := rfl

/-- For every `F ∈ φ`, `ultrafilterSeqTopology b φ` is finer than `subseqTopology b F`. -/
theorem ultrafilterSeqTopology_le_subseqTopology {b : ℕ → G} {φ : Ultrafilter ℕ} {F : Set ℕ}
    (hF : F ∈ φ) :
    ultrafilterSeqTopology b φ ≤ subseqTopology b F :=
  biInf_le (fun S ↦ subseqTopology b S) hF

/-- For every `b : ℕ → G` and `φ : Ultrafilter ℕ`, `ultrafilterSeqTopology b φ` is finer than
`seqTopology b` ($\tau' \subseteq \tau_\varphi$ in open-set inclusion). -/
theorem ultrafilterSeqTopology_le_seqTopology (b : ℕ → G) (φ : Ultrafilter ℕ) :
    ultrafilterSeqTopology b φ ≤ seqTopology b :=
  subseqTopology_univ b ▸ ultrafilterSeqTopology_le_subseqTopology Filter.univ_mem

/-- If `b : ℕ → G` is a $T$-sequence, then `ultrafilterSeqTopology b φ` is Hausdorff for every
ultrafilter `φ` on `ℕ`. -/
theorem t2Space_ultrafilterSeqTopology {b : ℕ → G} (hb : IsTSequence b) (φ : Ultrafilter ℕ) :
    @T2Space G (ultrafilterSeqTopology b φ).toTopologicalSpace :=
  t2Space_mono (ultrafilterSeqTopology_le_seqTopology b φ)
    (isTSequence_iff_t2Space_seqTopology.mp hb)

/-- If `b : ℕ → G` is injective and `φ` is a free ultrafilter on `ℕ` (`(φ : Filter ℕ) ≤ cofinite`),
then `ultrafilterSeqTopology b φ` is non-discrete (`≠ ⊥`). -/
theorem ultrafilterSeqTopology_ne_bot {b : ℕ → G} (hb_inj : Function.Injective b)
    {φ : Ultrafilter ℕ} (hφ : (φ : Filter ℕ) ≤ Filter.cofinite) :
    ultrafilterSeqTopology b φ ≠ ⊥ := by
  intro hbot
  rw [eq_bot_iff_singleton_zero_mem_nhdsZero, ultrafilterSeqTopology_def] at hbot
  simp only [nhdsZero_iInf] at hbot
  have hdir : DirectedOn ((fun F : Set ℕ ↦ nhdsZero (subseqTopology b F)) ⁻¹'o (· ≥ ·))
      {F : Set ℕ | F ∈ (φ : Filter ℕ)} := fun F₁ hF₁ F₂ hF₂ ↦
    ⟨F₁ ∩ F₂, Filter.inter_mem hF₁ hF₂,
      nhdsZero_le_nhdsZero_iff.mpr (subseqTopology_anti Set.inter_subset_left),
      nhdsZero_le_nhdsZero_iff.mpr (subseqTopology_anti Set.inter_subset_right)⟩
  rcases (Filter.mem_biInf_of_directed hdir ⟨Set.univ, Filter.univ_mem⟩).mp hbot with
    ⟨F, hFφ, hF0⟩
  have hF_inf : F.Infinite := fun hF_fin ↦ by
    have hFc : Fᶜ ∈ (φ : Filter ℕ) := hφ (Filter.mem_cofinite.mpr (by simpa using hF_fin))
    exact Filter.empty_notMem (φ : Filter ℕ) (by simpa using Filter.inter_mem hFφ hFc)
  exact subseqTopology_ne_bot_of_infinite hF_inf hb_inj.injOn
    (eq_bot_iff_singleton_zero_mem_nhdsZero.mpr hF0)

/-- If `b : ℕ → G` is injective and maps disjoint infinite subsets of `ℕ` to transversal
subsequence topologies, then distinct free ultrafilters `φ ≠ ψ` on `ℕ` induce transversal group
topologies `ultrafilterSeqTopology b φ` and `ultrafilterSeqTopology b ψ`. -/
theorem isTransversal_ultrafilterSeqTopology_of_ne {b : ℕ → G} (hb_inj : Function.Injective b)
    (hpart : ∀ W₁ W₂ : Set ℕ, Disjoint W₁ W₂ → W₁.Infinite → W₂.Infinite →
      IsTransversal (subseqTopology b W₁) (subseqTopology b W₂))
    {φ ψ : Ultrafilter ℕ} (hφ : (φ : Filter ℕ) ≤ Filter.cofinite)
    (hψ : (ψ : Filter ℕ) ≤ Filter.cofinite) (hne : φ ≠ ψ) :
    IsTransversal (ultrafilterSeqTopology b φ) (ultrafilterSeqTopology b ψ) := by
  have hex : ∃ W ∈ φ, W ∉ ψ := by
    by_contra! hall
    refine hne (Ultrafilter.ext fun W ↦ ⟨hall W, fun hWψ ↦ by_contradiction fun hWφ ↦ ?_⟩)
    exact (Ultrafilter.compl_mem_iff_notMem.mp
      (hall Wᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hWφ))) hWψ
  rcases hex with ⟨W, hWφ, hWψ_not⟩
  have hWcψ : Wᶜ ∈ ψ := Ultrafilter.compl_mem_iff_notMem.mpr hWψ_not
  have hinf : ∀ {υ : Ultrafilter ℕ}, (υ : Filter ℕ) ≤ Filter.cofinite →
      ∀ {S : Set ℕ}, S ∈ υ → S.Infinite := fun {υ} hυ {S} hS hS_fin ↦ by
    have hSc : Sᶜ ∈ (υ : Filter ℕ) := hυ (Filter.mem_cofinite.mpr (by simpa using hS_fin))
    exact Filter.empty_notMem (υ : Filter ℕ)
      (by simpa using Filter.inter_mem (show S ∈ (υ : Filter ℕ) from hS) hSc)
  exact ((hpart W Wᶜ disjoint_compl_right (hinf hφ hWφ) (hinf hψ hWcψ)).mono_left
      (ultrafilterSeqTopology_le_subseqTopology hWφ)
      (ultrafilterSeqTopology_ne_bot hb_inj hφ)).mono_right
    (ultrafilterSeqTopology_le_subseqTopology hWcψ) (ultrafilterSeqTopology_ne_bot hb_inj hψ)

end UltrafilterTopology

section UltrafilterSupInjective

variable {G : Type u} [AddCommGroup G]

/-- Under Protasov's observation $(\ast)$, taking the group-topology meet
`seqTopology a ⊔ ultrafilterSeqTopology b φ.1` ($\tau \wedge \tau_\varphi$) is injective on free
ultrafilters `φ` on `ℕ`. -/
theorem sup_ultrafilterSeqTopology_injective {a b : ℕ → G} (hb_inj : Function.Injective b)
    (htrans : IsTransversal (seqTopology a) (seqTopology b))
    (hpart : ∀ W₁ W₂ : Set ℕ, Disjoint W₁ W₂ → W₁.Infinite → W₂.Infinite →
      IsTransversal (subseqTopology b W₁) (subseqTopology b W₂)) :
    Function.Injective
      (fun φ : {φ : Ultrafilter ℕ // (φ : Filter ℕ) ≤ Filter.cofinite} ↦
        seqTopology a ⊔ ultrafilterSeqTopology b φ.1) := by
  intro φ ψ hsup
  have heq : ultrafilterSeqTopology b φ.1 = ultrafilterSeqTopology b ψ.1 :=
    htrans.eq_of_sup_eq_sup (ultrafilterSeqTopology_le_seqTopology b φ.1)
      (ultrafilterSeqTopology_le_seqTopology b ψ.1) hsup
  by_contra hne
  have htr : IsTransversal (ultrafilterSeqTopology b φ.1) (ultrafilterSeqTopology b ψ.1) :=
    isTransversal_ultrafilterSeqTopology_of_ne hb_inj hpart φ.2 ψ.2 (fun h ↦ hne (Subtype.ext h))
  exact not_isTransversal_self _ (heq ▸ htr)

end UltrafilterSupInjective

/-! ### Cardinality of free ultrafilters and Case 1 main theorems -/

/-- The set of free ultrafilters on `ℕ` (`(φ : Filter ℕ) ≤ Filter.cofinite`) has cardinality
`2 ^ (2 ^ ℵ₀)`. -/
theorem card_free_ultrafilter_nat :
    #{φ : Ultrafilter ℕ // (φ : Filter ℕ) ≤ Filter.cofinite} =
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  have h_all : #(Ultrafilter ℕ) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
    rw [Cardinal.mk_ultrafilter_of_infinite, Cardinal.mk_nat]
  apply le_antisymm
  · exact h_all ▸ Cardinal.mk_subtype_le _
  · let Free := {φ : Ultrafilter ℕ // (φ : Filter ℕ) ≤ Filter.cofinite}
    let Princ := {φ : Ultrafilter ℕ // ¬ (φ : Filter ℕ) ≤ Filter.cofinite}
    let c : Cardinal.{0} := (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0)
    have hsum : #Free + #Princ = c := by
      classical
      have heq := Cardinal.mk_congr
        (Equiv.sumCompl (fun φ : Ultrafilter ℕ ↦ (φ : Filter ℕ) ≤ Filter.cofinite))
      simpa only [Cardinal.mk_sum, Cardinal.lift_id, h_all] using heq
    have hPrinc_pure : ∀ ψ : Princ, ∃ n : ℕ, ψ.1 = pure n := fun ⟨ψ, hψ⟩ ↦ by
      rw [Filter.le_def] at hψ
      push Not at hψ
      rcases hψ with ⟨s, hs_cof, hs_not⟩
      rcases Ultrafilter.eq_pure_of_finite_mem (Filter.mem_cofinite.mp hs_cof)
          (Ultrafilter.compl_mem_iff_notMem.mpr hs_not) with ⟨n, -, hn⟩
      exact ⟨n, hn⟩
    choose idx hidx using hPrinc_pure
    have hidx_inj : Function.Injective idx := fun ψ₁ ψ₂ h ↦
      Subtype.ext (by rw [hidx ψ₁, hidx ψ₂, h])
    have hPrinc_le : #Princ ≤ Cardinal.aleph0 :=
      Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective hidx_inj
    have hc_lt : Cardinal.aleph0 < c :=
      (Cardinal.cantor Cardinal.aleph0).trans
        (Cardinal.cantor ((2 : Cardinal.{0}) ^ Cardinal.aleph0))
    by_contra! hFree_lt
    exact (Cardinal.add_lt_of_lt hc_lt.le hFree_lt (lt_of_le_of_lt hPrinc_le hc_lt)).ne hsum

section CountableMain

private lemma card_convergentHausdorffSet_of_seqTopology_ne_bot {G : Type u} [AddCommGroup G]
    [Countable G] [Infinite G] {a : ℕ → G} (ha : IsTSequence a) (hne : seqTopology a ≠ ⊥) :
    #(convergentHausdorffSet a) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_le _).trans (card_addGroupTopology_le G)
  · rcases exists_injective_transversal_partition_seq ha hne with
      ⟨b, hb_inj, hb_tseq, htrans, hpart⟩
    let Free := {φ : Ultrafilter ℕ // (φ : Filter ℕ) ≤ Filter.cofinite}
    have hmem : ∀ φ : Free,
        seqTopology a ⊔ ultrafilterSeqTopology b φ.1 ∈ convergentHausdorffSet a := fun φ ↦ by
      rw [mem_convergentHausdorffSet_iff]
      have htrφ := htrans.mono_right (ultrafilterSeqTopology_le_seqTopology b φ.1)
        (ultrafilterSeqTopology_ne_bot hb_inj φ.2)
      exact ⟨htrφ.t2Space_sup (isTSequence_iff_t2Space_seqTopology.mp ha)
          (t2Space_ultrafilterSeqTopology hb_tseq φ.1),
        seqTopology_le_iff.mp le_sup_left⟩
    let F : ULift.{u} Free → convergentHausdorffSet a :=
      fun x ↦ ⟨seqTopology a ⊔ ultrafilterSeqTopology b x.down.1, hmem x.down⟩
    have hF_inj : Function.Injective F := fun _ _ h ↦
      ULift.ext (sup_ultrafilterSeqTopology_injective hb_inj htrans hpart (Subtype.ext_iff.mp h))
    have hcard_ulift : #(ULift.{u} Free) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
      rw [Cardinal.mk_uLift, card_free_ultrafilter_nat, Cardinal.mk_eq_aleph0 G]
      simp only [Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
    exact hcard_ulift ▸ Cardinal.mk_le_of_injective hF_inj

/-- Every $T$-sequence `a : ℕ → G` on a countably infinite abelian group `G` converges to `0` in
exactly `2 ^ (2 ^ #G)` Hausdorff additive group topologies on `G`. -/
theorem card_convergentHausdorffSet_of_countable {G : Type u} [AddCommGroup G] [Countable G]
    [Infinite G] {a : ℕ → G} (ha : IsTSequence a) :
    #(convergentHausdorffSet a) = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
  by_cases hne : seqTopology a ≠ ⊥
  · exact card_convergentHausdorffSet_of_seqTopology_ne_bot ha hne
  · push Not at hne
    apply le_antisymm
    · exact (Cardinal.mk_subtype_le _).trans (card_addGroupTopology_le G)
    · rcases exists_isTSequence_seqTopology_ne_bot (G := G) with ⟨a', ha', hne'⟩
      rw [← card_convergentHausdorffSet_of_seqTopology_ne_bot ha' hne']
      refine Cardinal.mk_le_mk_of_subset fun τ hτ ↦ ?_
      rw [mem_convergentHausdorffSet_iff] at hτ ⊢
      exact ⟨hτ.1, seqTopology_le_iff.mp (hne.symm ▸ bot_le)⟩

/-- Every countably infinite abelian group `G` admits exactly `2 ^ (2 ^ #G)` Hausdorff additive
group topologies. -/
theorem card_hausdorff_of_countable (G : Type u) [AddCommGroup G] [Countable G] [Infinite G] :
    #{τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} =
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
  have heq : {τ : AddGroupTopology G | @T2Space G τ.toTopologicalSpace} =
      convergentHausdorffSet (fun _ : ℕ ↦ (0 : G)) := by
    ext τ; rw [Set.mem_ofPred_eq, mem_convergentHausdorffSet_iff]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    let _ : TopologicalSpace G := τ.toTopologicalSpace
    exact nhdsZero_def τ ▸ tendsto_const_nhds
  exact heq ▸ card_convergentHausdorffSet_of_countable isTSequence_zero

end CountableMain

/-! ### Benchmark sanity checks on `ℤ` -/

section SanityChecks

/-- On `ℤ`, every $T$-sequence converges to `0` in `2 ^ (2 ^ ℵ₀)` Hausdorff additive group
topologies. -/
theorem card_convergentHausdorffSet_int {a : ℕ → ℤ} (ha : IsTSequence a) :
    #(convergentHausdorffSet a) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
  simpa only [Cardinal.mk_eq_aleph0 ℤ] using card_convergentHausdorffSet_of_countable ha

end SanityChecks

end AddGroupTopology

end Papers.arxiv_2110_15216
