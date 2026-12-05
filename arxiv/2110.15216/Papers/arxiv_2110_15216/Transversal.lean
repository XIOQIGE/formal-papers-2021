module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Algebra.Group.GroupTopology

import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Transversal Group Topologies, $T$-Sequences, and Subsequence Topologies

This module formalizes the foundational lattice, separation, and neighborhood-basis theory of
group topologies, $T$-sequences, $T_\Omega$-sequences, transversal group topologies, and
sequence/subsequence group topologies used in Igor Protasov's paper *On a question of Clark and
Ledet* (`arXiv:2110.15216v1`).

## Order convention on `AddGroupTopology G`

Mathlib orders topologies by reverse open-set inclusion: for `τ₁ τ₂ : AddGroupTopology G`,
`τ₁ ≤ τ₂` means that `τ₁` is **finer** than `τ₂` (`τ₂.IsOpen ≤ τ₁.IsOpen`). Accordingly:
* `⊥ : AddGroupTopology G` is the **discrete** topology (the finest group topology);
* `⊤ : AddGroupTopology G` is the **indiscrete** topology (the coarsest group topology);
* `τ₁ ⊓ τ₂` corresponds to the open-set join $\tau_1 \vee \tau_2$;
* `τ₁ ⊔ τ₂` corresponds to the group-topology meet $\tau_1 \wedge \tau_2$ (the finest group
  topology coarser than both `τ₁` and `τ₂`).

## Main declarations

* `AddGroupTopology.nhdsZero`: the neighborhood filter of `0` in an additive group topology `τ`,
  together with `AddGroupTopology.nhdsZero_le_nhdsZero_iff`, `AddGroupTopology.nhdsZero_bot`,
  `AddGroupTopology.nhdsZero_inf`, `AddGroupTopology.nhdsZero_sInf`,
  `AddGroupTopology.nhdsZero_iInf`, `AddGroupTopology.eq_bot_iff_singleton_zero_mem_nhdsZero`,
  `AddGroupTopology.t2Space_iff_nhdsZero`, `AddGroupTopology.t2Space_mono`, and
  `AddGroupTopology.card_addGroupTopology_le`.
* `AddGroupTopology.convergentHausdorffSet`, `AddGroupTopology.IsTSequence`, and
  `AddGroupTopology.IsTOmegaSequence`: the set of Hausdorff group topologies in which a sequence
  converges to `0`, $T$-sequences, and $T_\Omega$-sequences.
* `AddGroupTopology.IsTransversal`: transversal (complemented) non-discrete group topologies
  (`τ₁ ≠ ⊥ ∧ τ₂ ≠ ⊥ ∧ τ₁ ⊓ τ₂ = ⊥`), their $0$-neighborhood characterization
  `AddGroupTopology.isTransversal_iff_exists_nhdsZero_inter_eq_singleton`, the `0`-neighborhood
  basis `AddGroupTopology.hasBasis_nhdsZero_sup` of `τ₁ ⊔ τ₂` on abelian groups, and Hausdorffness
  `AddGroupTopology.t2Space_sup_of_inf_eq_bot` / `AddGroupTopology.IsTransversal.t2Space_sup`.
* `AddGroupTopology.le_of_sup_le_sup_of_inf_eq_bot`,
  `AddGroupTopology.IsTransversal.le_of_sup_le_sup`, and
  `AddGroupTopology.IsTransversal.eq_of_sup_eq_sup`: Protasov's cancellation observation $(\ast)$
  for meets with a transversal group topology.
* `AddGroupTopology.subseqTopology` and `AddGroupTopology.seqTopology`: the finest group topology
  making a subsequence `(a_n)_{n ∈ W}` (respectively the whole sequence `(a_n)`) converge to `0`,
  together with `AddGroupTopology.closure_range_mem_nhdsZero_seqTopology`, the explicit
  Protasov–Zelenyuk `0`-neighborhood basis (`AddGroupTopology.subseqStepSet`,
  `AddGroupTopology.subseqPartialSum`, `AddGroupTopology.subseqBasicNhds`,
  `AddGroupTopology.hasBasis_nhdsZero_subseqTopology`), and the bounded-coefficient expansion
  `AddGroupTopology.exists_finset_sum_of_mem_subseqBasicNhds_add`.

## Source correspondence

* Lines 65–68 of `main.tex`: definitions of $T$-sequence (`AddGroupTopology.IsTSequence`) and
  $T_\Omega$-sequence (`AddGroupTopology.IsTOmegaSequence`).
* Lines 72–81 of `main.tex`: zero-neighborhood filter (`AddGroupTopology.nhdsZero`), transversal
  group topologies (`AddGroupTopology.IsTransversal`), neighborhood-intersection criterion
  (`AddGroupTopology.isTransversal_iff_exists_nhdsZero_inter_eq_singleton`), neighborhood base of
  $\tau_1 \wedge \tau_2$ (`AddGroupTopology.hasBasis_nhdsZero_sup`), and Hausdorffness of
  $\tau_1 \wedge \tau_2$ (`AddGroupTopology.IsTransversal.t2Space_sup`).
* Lines 88–115 of `main.tex`: observation $(\ast)$
  (`AddGroupTopology.IsTransversal.le_of_sup_le_sup` and
  `AddGroupTopology.IsTransversal.eq_of_sup_eq_sup`).
* Lines 121–132 and 143–148 of `main.tex`: strongest group topologies determined by sequences and
  subsequences (`AddGroupTopology.seqTopology`, `AddGroupTopology.subseqTopology`,
  `AddGroupTopology.seqTopology_eq_bot_iff`,
  `AddGroupTopology.closure_range_mem_nhdsZero_seqTopology`,
  `AddGroupTopology.hasBasis_nhdsZero_subseqTopology`).

## Formalization notes

None. Under the standing assumption on line 63 of `main.tex` that all considered topologies are
Hausdorff, Hausdorffness of $\tau_1 \wedge \tau_2$ on line 80 takes explicit `T2Space` hypotheses on
both factors (`AddGroupTopology.t2Space_sup_of_inf_eq_bot` and
`AddGroupTopology.IsTransversal.t2Space_sup`), whereas observation $(\ast)$ holds without any
separation hypothesis (`AddGroupTopology.IsTransversal.le_of_sup_le_sup`).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Cardinal Pointwise Topology

universe u

namespace Papers.arxiv_2110_15216

namespace AddGroupTopology

/-! ### Zero-neighborhood filter and lattice/separation properties -/

/-- The cardinality of the set of all additive group topologies on `G` is at most `2 ^ (2 ^ #G)`. -/
theorem card_addGroupTopology_le (G : Type u) [AddGroup G] :
    #(AddGroupTopology G) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #G) := by
  have hinj : Function.Injective (fun τ : AddGroupTopology G ↦ {s : Set G | τ.IsOpen s}) := by
    intro τ₁ τ₂ h
    ext s
    exact Set.ext_iff.mp h s
  simpa only [Cardinal.mk_set] using Cardinal.mk_le_of_injective hinj

section AddGroup

variable {G : Type u} [AddGroup G]

/-- The neighborhood filter of `0` in an additive group topology `τ` on `G`. -/
def nhdsZero (τ : AddGroupTopology G) : Filter G :=
  @nhds G τ.toTopologicalSpace 0

/-- Definitional unfolding of `AddGroupTopology.nhdsZero`. -/
theorem nhdsZero_def (τ : AddGroupTopology G) :
    nhdsZero τ = @nhds G τ.toTopologicalSpace 0 :=
  rfl

@[simp]
theorem nhdsZero_le_nhdsZero_iff {τ₁ τ₂ : AddGroupTopology G} :
    nhdsZero τ₁ ≤ nhdsZero τ₂ ↔ τ₁ ≤ τ₂ := by
  rw [← _root_.AddGroupTopology.toTopologicalSpace_le, le_iff_nhds]
  refine ⟨fun h x ↦ ?_, fun h ↦ h 0⟩
  rw [← @nhds_translation_add_neg G τ₁.toTopologicalSpace _ τ₁.toIsTopologicalAddGroup x,
    ← @nhds_translation_add_neg G τ₂.toTopologicalSpace _ τ₂.toIsTopologicalAddGroup x]
  exact Filter.comap_mono h

/-- Two additive group topologies on `G` with the same `0`-neighborhood filter coincide. -/
theorem nhdsZero_injective :
    Function.Injective (nhdsZero : AddGroupTopology G → Filter G) :=
  fun _ _ h ↦ le_antisymm (nhdsZero_le_nhdsZero_iff.mp h.le) (nhdsZero_le_nhdsZero_iff.mp h.ge)

@[simp]
theorem nhdsZero_bot : nhdsZero (⊥ : AddGroupTopology G) = pure 0 := by
  let _ : TopologicalSpace G := ⊥
  have hdisc : DiscreteTopology G := discreteTopology_bot G
  rw [nhdsZero_def, _root_.AddGroupTopology.toTopologicalSpace_bot, nhds_discrete G]

@[simp]
theorem nhdsZero_top : nhdsZero (⊤ : AddGroupTopology G) = ⊤ := by
  rw [nhdsZero_def, _root_.AddGroupTopology.toTopologicalSpace_top, nhds_top]

@[simp]
theorem nhdsZero_inf (τ₁ τ₂ : AddGroupTopology G) :
    nhdsZero (τ₁ ⊓ τ₂) = nhdsZero τ₁ ⊓ nhdsZero τ₂ := by
  rw [nhdsZero_def, _root_.AddGroupTopology.toTopologicalSpace_inf, nhds_inf, ← nhdsZero_def,
    ← nhdsZero_def]

/-- The `0`-neighborhood filter of `sInf S` is the infimum of the `0`-neighborhood filters of
members of `S`. -/
theorem nhdsZero_sInf (S : Set (AddGroupTopology G)) :
    nhdsZero (sInf S) = ⨅ τ ∈ S, nhdsZero τ := by
  rw [nhdsZero_def, _root_.AddGroupTopology.toTopologicalSpace_sInf, nhds_sInf, iInf_image]
  rfl

/-- The `0`-neighborhood filter of an indexed infimum `⨅ i, f i` is `⨅ i, nhdsZero (f i)`. -/
theorem nhdsZero_iInf {ι : Sort*} (f : ι → AddGroupTopology G) :
    nhdsZero (⨅ i, f i) = ⨅ i, nhdsZero (f i) := by
  rw [nhdsZero_def, _root_.AddGroupTopology.toTopologicalSpace_iInf, nhds_iInf]
  rfl

/-- An additive group topology `τ` is discrete (`τ = ⊥`) if and only if `{0}` is a `τ`-neighborhood
of `0`. -/
theorem eq_bot_iff_singleton_zero_mem_nhdsZero {τ : AddGroupTopology G} :
    τ = ⊥ ↔ ({0} : Set G) ∈ nhdsZero τ := by
  rw [← le_bot_iff, ← nhdsZero_le_nhdsZero_iff, nhdsZero_bot, Filter.le_pure_iff]

/-- An additive group topology `τ` is Hausdorff if and only if the intersection of all
`τ`-neighborhoods of `0` is trivial. -/
theorem t2Space_iff_nhdsZero {τ : AddGroupTopology G} :
    @T2Space G τ.toTopologicalSpace ↔ ∀ x : G, (∀ U ∈ nhdsZero τ, x ∈ U) → x = 0 := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed, ← closure_subset_iff_isClosed,
    R0Space.closure_singleton, Set.subset_singleton_iff]
  simp only [Filter.mem_ker, nhdsZero_def]

/-- Any additive group topology finer than a Hausdorff additive group topology is Hausdorff. -/
theorem t2Space_mono {τ₁ τ₂ : AddGroupTopology G} (hle : τ₁ ≤ τ₂)
    (h₂ : @T2Space G τ₂.toTopologicalSpace) : @T2Space G τ₁.toTopologicalSpace := by
  rw [t2Space_iff_nhdsZero] at h₂ ⊢
  exact fun x hx ↦ h₂ x fun U hU ↦ hx U (nhdsZero_le_nhdsZero_iff.mpr hle hU)

private lemma exists_nhdsZero_add_subset (τ : AddGroupTopology G) {U : Set G}
    (hU : U ∈ nhdsZero τ) : ∃ V ∈ nhdsZero τ, V + V ⊆ U := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup
  have hU' : U ∈ 𝓝 (0 : G) := by rwa [← nhdsZero_def]
  have hmem : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
    continuous_add.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hU')
  rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hmem
  rcases hmem with ⟨V, hV, hVV⟩
  refine ⟨V, by rwa [nhdsZero_def], fun z hz ↦ ?_⟩
  rcases Set.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact hVV (Set.mk_mem_prod ha hb)

private lemma neg_preimage_mem_nhdsZero (τ : AddGroupTopology G) {U : Set G}
    (hU : U ∈ nhdsZero τ) : (fun x : G ↦ -x) ⁻¹' U ∈ nhdsZero τ := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup
  have hU' : U ∈ 𝓝 (0 : G) := by rwa [← nhdsZero_def]
  rw [nhdsZero_def]
  exact continuous_neg.continuousAt.preimage_mem_nhds (by simpa only [neg_zero] using hU')

private lemma exists_nhdsZero_sub_subset (τ : AddGroupTopology G) {U : Set G}
    (hU : U ∈ nhdsZero τ) : ∃ V ∈ nhdsZero τ, ∀ a ∈ V, ∀ b ∈ V, a - b ∈ U := by
  let _ : TopologicalSpace G := τ.toTopologicalSpace
  have hgrp : IsTopologicalAddGroup G := τ.toIsTopologicalAddGroup
  have hU' : U ∈ 𝓝 (0 : G) := by rwa [← nhdsZero_def]
  have hmem : (fun p : G × G ↦ p.1 - p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
    continuous_sub.continuousAt.preimage_mem_nhds (by simpa only [sub_self] using hU')
  rw [nhds_prod_eq, Filter.mem_prod_same_iff] at hmem
  rcases hmem with ⟨V, hV, hVV⟩
  exact ⟨V, by rwa [nhdsZero_def], fun a ha b hb ↦ hVV (Set.mk_mem_prod ha hb)⟩

private lemma zero_mem_of_mem_nhdsZero {τ : AddGroupTopology G} {U : Set G}
    (hU : U ∈ nhdsZero τ) : (0 : G) ∈ U :=
  @mem_of_mem_nhds G τ.toTopologicalSpace 0 U hU

/-! ### $T$-sequences and $T_\Omega$-sequences -/

/-- The set of all Hausdorff additive group topologies on `G` in which `a : ℕ → G` converges to
`0`. -/
def convergentHausdorffSet (a : ℕ → G) : Set (AddGroupTopology G) :=
  {τ : AddGroupTopology G |
    @T2Space G τ.toTopologicalSpace ∧ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ)}

/-- Definitional unfolding of `AddGroupTopology.convergentHausdorffSet`. -/
theorem convergentHausdorffSet_def (a : ℕ → G) :
    convergentHausdorffSet a =
      {τ : AddGroupTopology G |
        @T2Space G τ.toTopologicalSpace ∧ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ)} := rfl

@[simp, grind =]
theorem mem_convergentHausdorffSet_iff {a : ℕ → G} {τ : AddGroupTopology G} :
    τ ∈ convergentHausdorffSet a ↔
      @T2Space G τ.toTopologicalSpace ∧ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ) := Iff.rfl

/-- A sequence `a : ℕ → G` is a *$T$-sequence* if there exists a Hausdorff additive group topology
on `G` in which `a` converges to `0`. -/
def IsTSequence (a : ℕ → G) : Prop :=
  ∃ τ : AddGroupTopology G,
    @T2Space G τ.toTopologicalSpace ∧ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ)

/-- Definitional unfolding of `AddGroupTopology.IsTSequence`. -/
theorem isTSequence_def (a : ℕ → G) :
    IsTSequence a =
      ∃ τ : AddGroupTopology G,
        @T2Space G τ.toTopologicalSpace ∧ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ) := rfl

@[simp, grind =]
theorem isTSequence_iff_nonempty_convergentHausdorffSet {a : ℕ → G} :
    IsTSequence a ↔ (convergentHausdorffSet a).Nonempty := Iff.rfl

/-- A sequence `a : ℕ → G` is a *$T_\Omega$-sequence* if the set of Hausdorff additive group
topologies on `G` in which `a` converges to `0` is uncountable. -/
def IsTOmegaSequence (a : ℕ → G) : Prop := ¬ (convergentHausdorffSet a).Countable

/-- Definitional unfolding of `AddGroupTopology.IsTOmegaSequence`. -/
theorem isTOmegaSequence_def (a : ℕ → G) :
    IsTOmegaSequence a = ¬ (convergentHausdorffSet a).Countable := rfl

/-- A sequence `a` is a $T_\Omega$-sequence if and only if strictly more than `ℵ₀` Hausdorff group
topologies make `a` converge to `0`. -/
theorem isTOmegaSequence_iff_aleph0_lt_card {a : ℕ → G} :
    IsTOmegaSequence a ↔ Cardinal.aleph0 < #(convergentHausdorffSet a) := by
  rw [isTOmegaSequence_def, ← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, not_le]

/-! ### Transversal group topologies -/

/-- Two additive group topologies `τ₁` and `τ₂` on `G` are *transversal* (or complemented) if both
are non-discrete (`≠ ⊥`) and their open-set join `τ₁ ⊓ τ₂` is the discrete topology `⊥`. -/
def IsTransversal (τ₁ τ₂ : AddGroupTopology G) : Prop := τ₁ ≠ ⊥ ∧ τ₂ ≠ ⊥ ∧ τ₁ ⊓ τ₂ = ⊥

/-- Definitional unfolding of `AddGroupTopology.IsTransversal`. -/
theorem isTransversal_def (τ₁ τ₂ : AddGroupTopology G) :
    IsTransversal τ₁ τ₂ = (τ₁ ≠ ⊥ ∧ τ₂ ≠ ⊥ ∧ τ₁ ⊓ τ₂ = ⊥) := rfl

/-- Logical characterization of `AddGroupTopology.IsTransversal`. -/
theorem isTransversal_iff {τ₁ τ₂ : AddGroupTopology G} :
    IsTransversal τ₁ τ₂ ↔ τ₁ ≠ ⊥ ∧ τ₂ ≠ ⊥ ∧ τ₁ ⊓ τ₂ = ⊥ := Iff.rfl

/-- Symmetry of `AddGroupTopology.IsTransversal`. -/
theorem IsTransversal.symm {τ₁ τ₂ : AddGroupTopology G} (h : IsTransversal τ₁ τ₂) :
    IsTransversal τ₂ τ₁ := ⟨h.2.1, h.1, inf_comm τ₂ τ₁ ▸ h.2.2⟩

/-- Commutativity of `AddGroupTopology.IsTransversal`. -/
theorem isTransversal_comm {τ₁ τ₂ : AddGroupTopology G} :
    IsTransversal τ₁ τ₂ ↔ IsTransversal τ₂ τ₁ := ⟨IsTransversal.symm, IsTransversal.symm⟩

@[simp]
theorem not_isTransversal_bot_left (τ : AddGroupTopology G) : ¬ IsTransversal ⊥ τ :=
  fun h ↦ h.1 rfl

@[simp]
theorem not_isTransversal_bot_right (τ : AddGroupTopology G) : ¬ IsTransversal τ ⊥ :=
  fun h ↦ h.2.1 rfl

@[simp]
theorem not_isTransversal_self (τ : AddGroupTopology G) : ¬ IsTransversal τ τ := by
  rintro ⟨h₁, -, hinf⟩
  exact h₁ (inf_idem τ ▸ hinf)

/-- Two group topologies `τ₁` and `τ₂` satisfy `τ₁ ⊓ τ₂ = ⊥` if and only if there exist `0`-
neighborhoods `U₁ ∈ τ₁.nhdsZero` and `U₂ ∈ τ₂.nhdsZero` with `U₁ ∩ U₂ = {0}`. -/
theorem inf_eq_bot_iff_exists_nhdsZero_inter_eq_singleton {τ₁ τ₂ : AddGroupTopology G} :
    τ₁ ⊓ τ₂ = ⊥ ↔ ∃ U₁ ∈ nhdsZero τ₁, ∃ U₂ ∈ nhdsZero τ₂, U₁ ∩ U₂ = {0} := by
  rw [eq_bot_iff_singleton_zero_mem_nhdsZero, nhdsZero_inf, Filter.mem_inf_iff]
  simp only [eq_comm (a := ({0} : Set G))]

/-- Two non-discrete group topologies `τ₁` and `τ₂` are transversal if and only if they admit
`0`-neighborhoods whose intersection is `{0}`. -/
theorem isTransversal_iff_exists_nhdsZero_inter_eq_singleton {τ₁ τ₂ : AddGroupTopology G}
    (h₁ : τ₁ ≠ ⊥) (h₂ : τ₂ ≠ ⊥) :
    IsTransversal τ₁ τ₂ ↔ ∃ U₁ ∈ nhdsZero τ₁, ∃ U₂ ∈ nhdsZero τ₂, U₁ ∩ U₂ = {0} := by
  rw [isTransversal_iff, and_iff_right h₁, and_iff_right h₂,
    inf_eq_bot_iff_exists_nhdsZero_inter_eq_singleton]

/-- Replacing the left factor of a transversal pair by a finer non-discrete group topology
preserves transversality. -/
theorem IsTransversal.mono_left {τ₁ τ₁' τ₂ : AddGroupTopology G} (h : IsTransversal τ₁ τ₂)
    (hle : τ₁' ≤ τ₁) (h₁' : τ₁' ≠ ⊥) : IsTransversal τ₁' τ₂ :=
  ⟨h₁', h.2.1, le_bot_iff.mp (h.2.2 ▸ inf_le_inf_right τ₂ hle)⟩

/-- Replacing the right factor of a transversal pair by a finer non-discrete group topology
preserves transversality. -/
theorem IsTransversal.mono_right {τ₁ τ₂ τ₂' : AddGroupTopology G} (h : IsTransversal τ₁ τ₂)
    (hle : τ₂' ≤ τ₂) (h₂' : τ₂' ≠ ⊥) : IsTransversal τ₁ τ₂' :=
  ⟨h.1, h₂', le_bot_iff.mp (h.2.2 ▸ inf_le_inf_left τ₁ hle)⟩

end AddGroup

/-! ### Neighborhood basis of `τ₁ ⊔ τ₂`, Hausdorffness, and observation `(*)` -/

section AddCommGroupSup

variable {G : Type u} [AddCommGroup G]

@[instance_reducible]
private def supFilterBasis (τ₁ τ₂ : AddGroupTopology G) : AddGroupFilterBasis G :=
  addGroupFilterBasisOfComm
    {W : Set G | ∃ U ∈ nhdsZero τ₁, ∃ V ∈ nhdsZero τ₂, W = U + V}
    ⟨Set.univ + Set.univ, Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, rfl⟩
    (by
      rintro _ _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ ⟨U₂, hU₂, V₂, hV₂, rfl⟩
      refine ⟨(U₁ ∩ U₂) + (V₁ ∩ V₂),
        ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, rfl⟩, ?_⟩
      intro z hz
      rcases Set.mem_add.mp hz with ⟨u, ⟨hu₁, hu₂⟩, v, ⟨hv₁, hv₂⟩, rfl⟩
      exact ⟨Set.add_mem_add hu₁ hv₁, Set.add_mem_add hu₂ hv₂⟩)
    (by
      rintro _ ⟨U, hU, V, hV, rfl⟩
      simpa only [add_zero] using Set.add_mem_add (zero_mem_of_mem_nhdsZero hU)
        (zero_mem_of_mem_nhdsZero hV))
    (by
      rintro _ ⟨U, hU, V, hV, rfl⟩
      rcases exists_nhdsZero_add_subset τ₁ hU with ⟨U', hU', hU'U⟩
      rcases exists_nhdsZero_add_subset τ₂ hV with ⟨V', hV', hV'V⟩
      refine ⟨U' + V', ⟨U', hU', V', hV', rfl⟩, fun z hz ↦ ?_⟩
      rcases Set.mem_add.mp hz with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases Set.mem_add.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
      rcases Set.mem_add.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
      rw [add_add_add_comm]
      exact Set.add_mem_add (hU'U (Set.add_mem_add hu₁ hu₂)) (hV'V (Set.add_mem_add hv₁ hv₂)))
    (by
      rintro _ ⟨U, hU, V, hV, rfl⟩
      refine ⟨((fun x ↦ -x) ⁻¹' U) + ((fun x ↦ -x) ⁻¹' V),
        ⟨_, neg_preimage_mem_nhdsZero τ₁ hU, _, neg_preimage_mem_nhdsZero τ₂ hV, rfl⟩,
        fun z hz ↦ ?_⟩
      rcases Set.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
      change -(u + v) ∈ U + V
      rw [neg_add]
      exact Set.add_mem_add hu hv)

private def supOfBasis (τ₁ τ₂ : AddGroupTopology G) : AddGroupTopology G :=
  ⟨(supFilterBasis τ₁ τ₂).topology, (supFilterBasis τ₁ τ₂).isTopologicalAddGroup⟩

private lemma supOfBasis_eq_sup (τ₁ τ₂ : AddGroupTopology G) :
    supOfBasis τ₁ τ₂ = τ₁ ⊔ τ₂ := by
  have hbasis : (nhdsZero (supOfBasis τ₁ τ₂)).HasBasis
      (fun W : Set G ↦ W ∈ supFilterBasis τ₁ τ₂) id :=
    (supFilterBasis τ₁ τ₂).nhds_zero_hasBasis
  apply le_antisymm
  · rw [← nhdsZero_le_nhdsZero_iff]
    intro W hW
    rcases exists_nhdsZero_add_subset (τ₁ ⊔ τ₂) hW with ⟨W', hW', hW'W⟩
    have h₁ : W' ∈ nhdsZero τ₁ := nhdsZero_le_nhdsZero_iff.mpr le_sup_left hW'
    have h₂ : W' ∈ nhdsZero τ₂ := nhdsZero_le_nhdsZero_iff.mpr le_sup_right hW'
    exact hbasis.mem_iff.mpr ⟨W' + W', ⟨W', h₁, W', h₂, rfl⟩, hW'W⟩
  · refine sup_le ?_ ?_
    · rw [← nhdsZero_le_nhdsZero_iff]
      intro W hW
      rcases hbasis.mem_iff.mp hW with ⟨_, ⟨U, hU, V, hV, rfl⟩, hUV⟩
      refine Filter.mem_of_superset hU fun u hu ↦ hUV ?_
      simpa only [add_zero, id_eq] using Set.add_mem_add hu (zero_mem_of_mem_nhdsZero hV)
    · rw [← nhdsZero_le_nhdsZero_iff]
      intro W hW
      rcases hbasis.mem_iff.mp hW with ⟨_, ⟨U, hU, V, hV, rfl⟩, hUV⟩
      refine Filter.mem_of_superset hV fun v hv ↦ hUV ?_
      simpa only [zero_add, id_eq] using Set.add_mem_add (zero_mem_of_mem_nhdsZero hU) hv

/-- On an abelian group `G`, the `0`-neighborhood filter of `τ₁ ⊔ τ₂` (the group-topology meet
$\tau_1 \wedge \tau_2$) has basis `{U + V | U ∈ nhdsZero τ₁ ∧ V ∈ nhdsZero τ₂}`. -/
theorem hasBasis_nhdsZero_sup (τ₁ τ₂ : AddGroupTopology G) :
    (nhdsZero (τ₁ ⊔ τ₂)).HasBasis
      (fun p : Set G × Set G ↦ p.1 ∈ nhdsZero τ₁ ∧ p.2 ∈ nhdsZero τ₂)
      (fun p ↦ p.1 + p.2) := by
  rw [← supOfBasis_eq_sup]
  refine (supFilterBasis τ₁ τ₂).nhds_zero_hasBasis.to_hasBasis ?_ ?_
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact ⟨(U, V), ⟨hU, hV⟩, Subset.rfl⟩
  · rintro ⟨U, V⟩ ⟨hU, hV⟩
    exact ⟨U + V, ⟨U, hU, V, hV, rfl⟩, Subset.rfl⟩

/-- Characterization of `0`-neighborhoods in `τ₁ ⊔ τ₂` on an abelian group `G`. -/
theorem mem_nhdsZero_sup_iff {τ₁ τ₂ : AddGroupTopology G} {W : Set G} :
    W ∈ nhdsZero (τ₁ ⊔ τ₂) ↔ ∃ U ∈ nhdsZero τ₁, ∃ V ∈ nhdsZero τ₂, U + V ⊆ W := by
  rw [(hasBasis_nhdsZero_sup τ₁ τ₂).mem_iff]
  exact ⟨fun ⟨⟨U, V⟩, ⟨hU, hV⟩, hsub⟩ ↦ ⟨U, hU, V, hV, hsub⟩,
    fun ⟨U, hU, V, hV, hsub⟩ ↦ ⟨(U, V), ⟨hU, hV⟩, hsub⟩⟩

/-- If `τ₁` and `τ₂` are Hausdorff additive group topologies on an abelian group `G` with
`τ₁ ⊓ τ₂ = ⊥`, then `τ₁ ⊔ τ₂` is Hausdorff. -/
theorem t2Space_sup_of_inf_eq_bot {τ₁ τ₂ : AddGroupTopology G}
    (h₁ : @T2Space G τ₁.toTopologicalSpace) (h₂ : @T2Space G τ₂.toTopologicalSpace)
    (hinf : τ₁ ⊓ τ₂ = ⊥) : @T2Space G (τ₁ ⊔ τ₂).toTopologicalSpace := by
  rw [t2Space_iff_nhdsZero]
  intro x hx
  rcases inf_eq_bot_iff_exists_nhdsZero_inter_eq_singleton.mp hinf with ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩
  rcases exists_nhdsZero_sub_subset τ₁ hU₀ with ⟨U₁, hU₁, hsubU⟩
  rcases exists_nhdsZero_sub_subset τ₂ hV₀ with ⟨V₁, hV₁, hsubV⟩
  have hx₁ : x ∈ U₁ + V₁ := hx (U₁ + V₁) (mem_nhdsZero_sup_iff.mpr ⟨U₁, hU₁, V₁, hV₁, Subset.rfl⟩)
  rcases Set.mem_add.mp hx₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  have hu₁_eq : u₁ = 0 := by
    refine (t2Space_iff_nhdsZero.mp h₁) u₁ fun U hU ↦ ?_
    have hmem : u₁ + v₁ ∈ (U ∩ U₁) + V₁ :=
      hx _ (mem_nhdsZero_sup_iff.mpr ⟨U ∩ U₁, Filter.inter_mem hU hU₁, V₁, hV₁, Subset.rfl⟩)
    rcases Set.mem_add.mp hmem with ⟨u, ⟨huU, huU₁⟩, v, hvV₁, huv⟩
    have hdiff : u₁ - u = v - v₁ := by
      calc
        u₁ - u = (u₁ + v₁) - u - v₁ := by abel
        _ = (u + v) - u - v₁ := by rw [← huv]
        _ = v - v₁ := by abel
    have hzero : u₁ - u ∈ ({0} : Set G) := by
      rw [← hUV₀]
      exact ⟨hsubU u₁ hu₁ u huU₁, hdiff ▸ hsubV v hvV₁ v₁ hv₁⟩
    rw [sub_eq_zero.mp (Set.mem_singleton_iff.mp hzero)]
    exact huU
  have hv₁_eq : v₁ = 0 := by
    refine (t2Space_iff_nhdsZero.mp h₂) v₁ fun V hV ↦ ?_
    have hmem : u₁ + v₁ ∈ U₁ + (V ∩ V₁) :=
      hx _ (mem_nhdsZero_sup_iff.mpr ⟨U₁, hU₁, V ∩ V₁, Filter.inter_mem hV hV₁, Subset.rfl⟩)
    rcases Set.mem_add.mp hmem with ⟨u, huU₁, v, ⟨hvV, hvV₁⟩, huv⟩
    have hdiff : u₁ - u = v - v₁ := by
      calc
        u₁ - u = (u₁ + v₁) - u - v₁ := by abel
        _ = (u + v) - u - v₁ := by rw [← huv]
        _ = v - v₁ := by abel
    have hzero : v - v₁ ∈ ({0} : Set G) := by
      rw [← hUV₀]
      exact ⟨hdiff ▸ hsubU u₁ hu₁ u huU₁, hsubV v hvV₁ v₁ hv₁⟩
    rw [← sub_eq_zero.mp (Set.mem_singleton_iff.mp hzero)]
    exact hvV
  rw [hu₁_eq, hv₁_eq, add_zero]

/-- If `τ₁` and `τ₂` are transversal Hausdorff additive group topologies on an abelian group `G`,
then their group-topology meet `τ₁ ⊔ τ₂` ($\tau_1 \wedge \tau_2$) is Hausdorff. -/
theorem IsTransversal.t2Space_sup {τ₁ τ₂ : AddGroupTopology G} (ht : IsTransversal τ₁ τ₂)
    (h₁ : @T2Space G τ₁.toTopologicalSpace) (h₂ : @T2Space G τ₂.toTopologicalSpace) :
    @T2Space G (τ₁ ⊔ τ₂).toTopologicalSpace :=
  t2Space_sup_of_inf_eq_bot h₁ h₂ ht.2.2

/-- Generalized form of Protasov's observation $(\ast)$: if `τ ⊓ τ' = ⊥` and `τ₁, τ₂ ≤ τ'` (that
is, $\tau' \subseteq \tau_1, \tau_2$ in open-set inclusion), then `τ ⊔ τ₂ ≤ τ ⊔ τ₁`
($\tau \wedge \tau_1 \subseteq \tau \wedge \tau_2$) implies `τ₂ ≤ τ₁`
($\tau_1 \subseteq \tau_2$). -/
theorem le_of_sup_le_sup_of_inf_eq_bot {τ τ' τ₁ τ₂ : AddGroupTopology G} (hinf : τ ⊓ τ' = ⊥)
    (h₁ : τ₁ ≤ τ') (h₂ : τ₂ ≤ τ') (hsup : τ ⊔ τ₂ ≤ τ ⊔ τ₁) : τ₂ ≤ τ₁ := by
  rw [← nhdsZero_le_nhdsZero_iff]
  intro W₁ hW₁
  rcases inf_eq_bot_iff_exists_nhdsZero_inter_eq_singleton.mp hinf with ⟨U, hU, V, hV, hUV⟩
  rcases exists_nhdsZero_sub_subset τ' hV with ⟨V₀, hV₀, hsubV⟩
  have hV₀_1 : V₀ ∈ nhdsZero τ₁ := nhdsZero_le_nhdsZero_iff.mpr h₁ hV₀
  have hV₀_2 : V₀ ∈ nhdsZero τ₂ := nhdsZero_le_nhdsZero_iff.mpr h₂ hV₀
  let V₁ : Set G := W₁ ∩ V₀
  have hV₁ : V₁ ∈ nhdsZero τ₁ := Filter.inter_mem hW₁ hV₀_1
  have hUV₁_sup₁ : U + V₁ ∈ nhdsZero (τ ⊔ τ₁) :=
    mem_nhdsZero_sup_iff.mpr ⟨U, hU, V₁, hV₁, Subset.rfl⟩
  have hUV₁_sup₂ : U + V₁ ∈ nhdsZero (τ ⊔ τ₂) :=
    nhdsZero_le_nhdsZero_iff.mpr hsup hUV₁_sup₁
  have hUV₁_2 : U + V₁ ∈ nhdsZero τ₂ :=
    nhdsZero_le_nhdsZero_iff.mpr le_sup_right hUV₁_sup₂
  refine Filter.mem_of_superset (Filter.inter_mem hUV₁_2 hV₀_2) fun v₂ hv₂ ↦ ?_
  rcases hv₂ with ⟨hv₂UV₁, hv₂V₀⟩
  rcases Set.mem_add.mp hv₂UV₁ with ⟨u, huU, v₁, ⟨hv₁W₁, hv₁V₀⟩, rfl⟩
  have huV : u ∈ V := by
    have heq : u = (u + v₁) - v₁ := by abel
    rw [heq]
    exact hsubV (u + v₁) hv₂V₀ v₁ hv₁V₀
  have hu0 : u = 0 := Set.mem_singleton_iff.mp (hUV ▸ ⟨huU, huV⟩)
  simpa only [hu0, zero_add] using hv₁W₁

/-- Protasov's observation $(\ast)$: if `τ` and `τ'` are transversal group topologies on an abelian
group `G` and `τ₁, τ₂ ≤ τ'`, then `τ ⊔ τ₂ ≤ τ ⊔ τ₁` implies `τ₂ ≤ τ₁`. -/
theorem IsTransversal.le_of_sup_le_sup {τ τ' τ₁ τ₂ : AddGroupTopology G}
    (ht : IsTransversal τ τ') (h₁ : τ₁ ≤ τ') (h₂ : τ₂ ≤ τ') (hsup : τ ⊔ τ₂ ≤ τ ⊔ τ₁) :
    τ₂ ≤ τ₁ :=
  le_of_sup_le_sup_of_inf_eq_bot ht.2.2 h₁ h₂ hsup

/-- Equality corollary of Protasov's observation $(\ast)$: if `τ` and `τ'` are transversal group
topologies on an abelian group `G` and `τ₁, τ₂ ≤ τ'`, then `τ ⊔ τ₁ = τ ⊔ τ₂` implies `τ₁ = τ₂`. -/
theorem IsTransversal.eq_of_sup_eq_sup {τ τ' τ₁ τ₂ : AddGroupTopology G}
    (ht : IsTransversal τ τ') (h₁ : τ₁ ≤ τ') (h₂ : τ₂ ≤ τ') (hsup : τ ⊔ τ₁ = τ ⊔ τ₂) :
    τ₁ = τ₂ :=
  le_antisymm (ht.le_of_sup_le_sup h₂ h₁ hsup.le) (ht.le_of_sup_le_sup h₁ h₂ hsup.symm.le)

end AddCommGroupSup

/-! ### Sequence and subsequence group topologies -/

section SubseqAddGroup

variable {G : Type u} [AddGroup G]

/-- The finest additive group topology on `G` in which `a : ℕ → G` converges to `0` along `W`. -/
def subseqTopology (a : ℕ → G) (W : Set ℕ) : AddGroupTopology G :=
  sInf {τ : AddGroupTopology G |
    @Filter.Tendsto ℕ G a (Filter.atTop ⊓ Filter.principal W) (nhdsZero τ)}

/-- Definitional unfolding of `AddGroupTopology.subseqTopology`. -/
theorem subseqTopology_def (a : ℕ → G) (W : Set ℕ) :
    subseqTopology a W =
      sInf {τ : AddGroupTopology G |
        @Filter.Tendsto ℕ G a (Filter.atTop ⊓ Filter.principal W) (nhdsZero τ)} := rfl

/-- The finest additive group topology on `G` in which the sequence `a : ℕ → G` converges to `0`. -/
def seqTopology (a : ℕ → G) : AddGroupTopology G := subseqTopology a Set.univ

/-- Definitional unfolding of `AddGroupTopology.seqTopology`. -/
theorem seqTopology_def (a : ℕ → G) : seqTopology a = subseqTopology a Set.univ := rfl

@[simp]
theorem subseqTopology_univ (a : ℕ → G) : subseqTopology a Set.univ = seqTopology a := rfl

/-- `a` converges to `0` along `W` in `subseqTopology a W`. -/
theorem tendsto_subseqTopology (a : ℕ → G) (W : Set ℕ) :
    @Filter.Tendsto ℕ G a (Filter.atTop ⊓ Filter.principal W) (nhdsZero (subseqTopology a W)) := by
  rw [subseqTopology_def, nhdsZero_sInf, tendsto_iInf]
  intro τ
  rw [tendsto_iInf]
  exact id

/-- `a` converges to `0` in `seqTopology a`. -/
theorem tendsto_seqTopology (a : ℕ → G) :
    @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero (seqTopology a)) := by
  simpa only [seqTopology_def, Filter.principal_univ, inf_top_eq] using
    tendsto_subseqTopology a Set.univ

@[simp, grind =]
theorem subseqTopology_le_iff {a : ℕ → G} {W : Set ℕ} {τ : AddGroupTopology G} :
    subseqTopology a W ≤ τ ↔
      @Filter.Tendsto ℕ G a (Filter.atTop ⊓ Filter.principal W) (nhdsZero τ) :=
  ⟨fun h ↦ (tendsto_subseqTopology a W).mono_right (nhdsZero_le_nhdsZero_iff.mpr h),
    fun h ↦ sInf_le h⟩

@[simp, grind =]
theorem seqTopology_le_iff {a : ℕ → G} {τ : AddGroupTopology G} :
    seqTopology a ≤ τ ↔ @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τ) := by
  rw [seqTopology_def, subseqTopology_le_iff, Filter.principal_univ, inf_top_eq]

/-- If `W₁ ⊆ W₂`, then `subseqTopology a W₁` is finer than `subseqTopology a W₂`
(`subseqTopology a W₁ ≤ subseqTopology a W₂`, i.e., `(subseqTopology a W₂).IsOpen ≤
(subseqTopology a W₁).IsOpen`). -/
theorem subseqTopology_anti {a : ℕ → G} {W₁ W₂ : Set ℕ} (h : W₁ ⊆ W₂) :
    subseqTopology a W₁ ≤ subseqTopology a W₂ := by
  rw [subseqTopology_le_iff]
  exact (tendsto_subseqTopology a W₂).mono_left
    (inf_le_inf_left Filter.atTop (Filter.principal_mono.mpr h))

/-- For every `W : Set ℕ`, `subseqTopology a W` is finer than `seqTopology a`
(`(seqTopology a).IsOpen ≤ (subseqTopology a W).IsOpen`). -/
theorem seqTopology_le_subseqTopology (a : ℕ → G) (W : Set ℕ) :
    subseqTopology a W ≤ seqTopology a :=
  subseqTopology_anti (Set.subset_univ W)

/-- A sequence `a : ℕ → G` is a $T$-sequence if and only if `seqTopology a` is Hausdorff. -/
theorem isTSequence_iff_t2Space_seqTopology {a : ℕ → G} :
    IsTSequence a ↔ @T2Space G (seqTopology a).toTopologicalSpace :=
  ⟨fun ⟨_, hT2, htend⟩ ↦ t2Space_mono (seqTopology_le_iff.mpr htend) hT2,
    fun hT2 ↦ ⟨seqTopology a, hT2, tendsto_seqTopology a⟩⟩

/-- `seqTopology a` is discrete (`= ⊥`) if and only if `a n = 0` for all sufficiently large `n`. -/
theorem seqTopology_eq_bot_iff {a : ℕ → G} :
    seqTopology a = ⊥ ↔ ∀ᶠ n in Filter.atTop, a n = 0 := by
  rw [← le_bot_iff, seqTopology_le_iff, nhdsZero_bot, tendsto_pure]

/-- If `W ⊆ ℕ` is infinite and `a` is injective on `W`, then `subseqTopology a W` is non-discrete
(`≠ ⊥`). -/
theorem subseqTopology_ne_bot_of_infinite {a : ℕ → G} {W : Set ℕ} (hW : W.Infinite)
    (hinj : Set.InjOn a W) : subseqTopology a W ≠ ⊥ := by
  intro hbot
  have htend : @Filter.Tendsto ℕ G a (Filter.atTop ⊓ Filter.principal W) (pure 0) := by
    rw [← nhdsZero_bot, ← subseqTopology_le_iff]
    exact hbot.le
  rw [tendsto_pure, Filter.eventually_inf_principal, Filter.eventually_atTop] at htend
  rcases htend with ⟨N, hN⟩
  rcases hW.exists_gt N with ⟨n₁, hn₁W, hn₁⟩
  rcases hW.exists_gt n₁ with ⟨n₂, hn₂W, hn₂⟩
  have h₁ : a n₁ = 0 := hN n₁ hn₁.le hn₁W
  have h₂ : a n₂ = 0 := hN n₂ (hn₁.trans hn₂).le hn₂W
  exact hn₂.ne (hinj hn₁W hn₂W (h₁.trans h₂.symm))

/-- Single-step symmetric tail set `{0} ∪ {± a n | n ∈ W, k ≤ n}` in the Protasov–Zelenyuk
construction of `subseqTopology a W`. -/
def subseqStepSet (a : ℕ → G) (W : Set ℕ) (k : ℕ) : Set G :=
  {0} ∪ {x : G | ∃ n ∈ W, k ≤ n ∧ (x = a n ∨ x = -a n)}

/-- Definitional unfolding of `AddGroupTopology.subseqStepSet`. -/
theorem subseqStepSet_def (a : ℕ → G) (W : Set ℕ) (k : ℕ) :
    subseqStepSet a W k = {0} ∪ {x : G | ∃ n ∈ W, k ≤ n ∧ (x = a n ∨ x = -a n)} := rfl

@[simp, grind =]
theorem mem_subseqStepSet_iff {a : ℕ → G} {W : Set ℕ} {k : ℕ} {x : G} :
    x ∈ subseqStepSet a W k ↔ x = 0 ∨ ∃ n ∈ W, k ≤ n ∧ (x = a n ∨ x = -a n) := by
  simp only [subseqStepSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]

/-- Iterated `m`-fold sumset `subseqStepSet a W (f 0) + ⋯ + subseqStepSet a W (f (m - 1))`
(starting at `{0}` for `m = 0`). -/
def subseqPartialSum (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) : ℕ → Set G
  | 0 => {0}
  | m + 1 => subseqPartialSum a W f m + subseqStepSet a W (f m)

@[simp, grind =]
theorem subseqPartialSum_zero (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    subseqPartialSum a W f 0 = {0} := rfl

@[simp, grind =]
theorem subseqPartialSum_succ (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) (m : ℕ) :
    subseqPartialSum a W f (m + 1) = subseqPartialSum a W f m + subseqStepSet a W (f m) := rfl

/-- The Protasov–Zelenyuk basic `0`-neighborhood `⋃ m, subseqPartialSum a W f m` parameterized by
a growth function `f : ℕ → ℕ`. -/
def subseqBasicNhds (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) : Set G :=
  ⋃ m : ℕ, subseqPartialSum a W f m

/-- Definitional unfolding of `AddGroupTopology.subseqBasicNhds`. -/
theorem subseqBasicNhds_def (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    subseqBasicNhds a W f = ⋃ m : ℕ, subseqPartialSum a W f m := rfl

@[simp, grind =]
theorem mem_subseqBasicNhds_iff {a : ℕ → G} {W : Set ℕ} {f : ℕ → ℕ} {x : G} :
    x ∈ subseqBasicNhds a W f ↔ ∃ m : ℕ, x ∈ subseqPartialSum a W f m := Set.mem_iUnion

private lemma zero_mem_subseqStepSet (a : ℕ → G) (W : Set ℕ) (k : ℕ) :
    (0 : G) ∈ subseqStepSet a W k :=
  mem_subseqStepSet_iff.mpr (Or.inl rfl)

private lemma neg_mem_subseqStepSet {a : ℕ → G} {W : Set ℕ} {k : ℕ} {x : G}
    (hx : x ∈ subseqStepSet a W k) : -x ∈ subseqStepSet a W k := by
  rw [mem_subseqStepSet_iff] at hx ⊢
  rcases hx with rfl | ⟨n, hnW, hkn, rfl | rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨n, hnW, hkn, Or.inr rfl⟩
  · exact Or.inr ⟨n, hnW, hkn, Or.inl (neg_neg (a n))⟩

private lemma subseqStepSet_anti {a : ℕ → G} {W : Set ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    subseqStepSet a W k₂ ⊆ subseqStepSet a W k₁ := by
  intro x hx
  rw [mem_subseqStepSet_iff] at hx ⊢
  rcases hx with rfl | ⟨n, hnW, hkn, hxn⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n, hnW, hk.trans hkn, hxn⟩

private lemma zero_mem_subseqPartialSum (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    ∀ m : ℕ, (0 : G) ∈ subseqPartialSum a W f m
  | 0 => Set.mem_singleton 0
  | m + 1 => ⟨0, zero_mem_subseqPartialSum a W f m, 0, zero_mem_subseqStepSet a W (f m), add_zero 0⟩

private lemma subseqPartialSum_mono_nat (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    subseqPartialSum a W f m₁ ⊆ subseqPartialSum a W f m₂ := by
  induction hm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro x hx
    exact ⟨x, ih hx, 0, zero_mem_subseqStepSet a W (f m), add_zero x⟩

private lemma subseqPartialSum_anti_fn (a : ℕ → G) (W : Set ℕ) {f₁ f₂ : ℕ → ℕ}
    (hf : ∀ i, f₁ i ≤ f₂ i) :
    ∀ m : ℕ, subseqPartialSum a W f₂ m ⊆ subseqPartialSum a W f₁ m
  | 0 => Subset.rfl
  | m + 1 => Set.add_subset_add (subseqPartialSum_anti_fn a W hf m) (subseqStepSet_anti (hf m))

private lemma subseqBasicNhds_anti (a : ℕ → G) (W : Set ℕ) {f₁ f₂ : ℕ → ℕ}
    (hf : ∀ i, f₁ i ≤ f₂ i) :
    subseqBasicNhds a W f₂ ⊆ subseqBasicNhds a W f₁ :=
  Set.iUnion_mono fun m ↦ subseqPartialSum_anti_fn a W hf m

end SubseqAddGroup

/-! ### Subgroup open neighborhoods, Protasov–Zelenyuk basis, and bounded linear combinations -/

section SubseqAddCommGroup

variable {G : Type u} [AddCommGroup G]

/-- The additive subgroup generated by the range of `a : ℕ → G` is a `0`-neighborhood in
`seqTopology a`. -/
theorem closure_range_mem_nhdsZero_seqTopology (a : ℕ → G) :
    (↑(AddSubgroup.closure (Set.range a)) : Set G) ∈ nhdsZero (seqTopology a) := by
  let H : AddSubgroup G := AddSubgroup.closure (Set.range a)
  let B : AddGroupFilterBasis G :=
    addGroupFilterBasisOfComm {(H : Set G)} (Set.singleton_nonempty _)
      (by
        rintro _ _ rfl rfl
        exact ⟨(H : Set G), Set.mem_singleton _, Set.subset_inter Subset.rfl Subset.rfl⟩)
      (by
        rintro _ rfl
        exact H.zero_mem)
      (by
        rintro _ rfl
        refine ⟨(H : Set G), Set.mem_singleton _, fun z hz ↦ ?_⟩
        rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
        exact H.add_mem hx hy)
      (by
        rintro _ rfl
        refine ⟨(H : Set G), Set.mem_singleton _, ?_⟩
        intro x hx
        exact H.neg_mem hx)
  let τH : AddGroupTopology G := ⟨B.topology, B.isTopologicalAddGroup⟩
  have hmem : (H : Set G) ∈ nhdsZero τH := B.mem_nhds_zero (Set.mem_singleton _)
  have htend : @Filter.Tendsto ℕ G a Filter.atTop (nhdsZero τH) := by
    rw [nhdsZero_def, B.nhds_zero_hasBasis.tendsto_right_iff]
    rintro _ rfl
    exact Filter.Eventually.of_forall fun n ↦ AddSubgroup.subset_closure (Set.mem_range_self n)
  exact nhdsZero_le_nhdsZero_iff.mpr (seqTopology_le_iff.mpr htend) hmem

private lemma neg_mem_subseqPartialSum (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    ∀ {m : ℕ} {x : G}, x ∈ subseqPartialSum a W f m → -x ∈ subseqPartialSum a W f m
  | 0, _, hx => by
    rw [subseqPartialSum_zero, Set.mem_singleton_iff] at hx ⊢
    rw [hx, neg_zero]
  | m + 1, _, hx => by
    rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
    rw [neg_add]
    exact Set.add_mem_add (neg_mem_subseqPartialSum a W f hy) (neg_mem_subseqStepSet hz)

private lemma add_subseqPartialSum_subset_double (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    ∀ m : ℕ,
      subseqPartialSum a W (fun i ↦ max (f (2 * i)) (f (2 * i + 1))) m +
        subseqPartialSum a W (fun i ↦ max (f (2 * i)) (f (2 * i + 1))) m ⊆
      subseqPartialSum a W f (2 * m)
  | 0 => by
    intro z hz
    rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [subseqPartialSum_zero, Set.mem_singleton_iff] at hx hy
    simp only [hx, hy, add_zero, mul_zero, subseqPartialSum_zero, Set.mem_singleton_iff]
  | m + 1 => by
    intro z hz
    rcases Set.mem_add.mp hz with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Set.mem_add.mp hw₁ with ⟨x, hx, s, hs, rfl⟩
    rcases Set.mem_add.mp hw₂ with ⟨y, hy, t, ht, rfl⟩
    have hxy : x + y ∈ subseqPartialSum a W f (2 * m) :=
      add_subseqPartialSum_subset_double a W f m (Set.add_mem_add hx hy)
    have hs' : s ∈ subseqStepSet a W (f (2 * m)) :=
      subseqStepSet_anti (le_max_left _ _) hs
    have ht' : t ∈ subseqStepSet a W (f (2 * m + 1)) :=
      subseqStepSet_anti (le_max_right _ _) ht
    have hstep1 : (x + y) + s ∈ subseqPartialSum a W f (2 * m + 1) :=
      Set.add_mem_add hxy hs'
    have hstep2 : ((x + y) + s) + t ∈ subseqPartialSum a W f (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      exact Set.add_mem_add hstep1 ht'
    have heq : (x + s) + (y + t) = ((x + y) + s) + t := by abel
    rwa [heq]

@[instance_reducible]
private def subseqFilterBasis (a : ℕ → G) (W : Set ℕ) : AddGroupFilterBasis G :=
  addGroupFilterBasisOfComm
    (Set.range (subseqBasicNhds a W))
    ⟨subseqBasicNhds a W (fun _ ↦ 0), 0, rfl⟩
    (by
      rintro _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
      refine ⟨subseqBasicNhds a W (fun i ↦ max (f₁ i) (f₂ i)),
        ⟨fun i ↦ max (f₁ i) (f₂ i), rfl⟩, Set.subset_inter ?_ ?_⟩
      · exact subseqBasicNhds_anti a W (fun i ↦ le_max_left _ _)
      · exact subseqBasicNhds_anti a W (fun i ↦ le_max_right _ _))
    (by
      rintro _ ⟨f, rfl⟩
      exact mem_subseqBasicNhds_iff.mpr ⟨0, zero_mem_subseqPartialSum a W f 0⟩)
    (by
      rintro _ ⟨f, rfl⟩
      let g : ℕ → ℕ := fun i ↦ max (f (2 * i)) (f (2 * i + 1))
      refine ⟨subseqBasicNhds a W g, ⟨g, rfl⟩, fun z hz ↦ ?_⟩
      rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      rcases mem_subseqBasicNhds_iff.mp hx with ⟨m₁, hx₁⟩
      rcases mem_subseqBasicNhds_iff.mp hy with ⟨m₂, hy₂⟩
      let m : ℕ := max m₁ m₂
      have hxm : x ∈ subseqPartialSum a W g m :=
        subseqPartialSum_mono_nat a W g (le_max_left m₁ m₂) hx₁
      have hym : y ∈ subseqPartialSum a W g m :=
        subseqPartialSum_mono_nat a W g (le_max_right m₁ m₂) hy₂
      exact mem_subseqBasicNhds_iff.mpr
        ⟨2 * m, add_subseqPartialSum_subset_double a W f m (Set.add_mem_add hxm hym)⟩)
    (by
      rintro _ ⟨f, rfl⟩
      refine ⟨subseqBasicNhds a W f, ⟨f, rfl⟩, ?_⟩
      intro x hx
      rcases mem_subseqBasicNhds_iff.mp hx with ⟨m, hxm⟩
      exact mem_subseqBasicNhds_iff.mpr ⟨m, neg_mem_subseqPartialSum a W f hxm⟩)

/-- Protasov–Zelenyuk description of `(subseqTopology a W).nhdsZero`: the sets
`subseqBasicNhds a W f` (`f : ℕ → ℕ`) form a `0`-neighborhood basis of `subseqTopology a W`. -/
theorem hasBasis_nhdsZero_subseqTopology (a : ℕ → G) (W : Set ℕ) :
    (nhdsZero (subseqTopology a W)).HasBasis (fun _ : ℕ → ℕ ↦ True) (subseqBasicNhds a W) := by
  let B : AddGroupFilterBasis G := subseqFilterBasis a W
  let τB : AddGroupTopology G := ⟨B.topology, B.isTopologicalAddGroup⟩
  have hBbasis : (nhdsZero τB).HasBasis (fun _ : ℕ → ℕ ↦ True) (subseqBasicNhds a W) := by
    refine B.nhds_zero_hasBasis.to_hasBasis ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact ⟨f, trivial, Subset.rfl⟩
    · intro f _
      exact ⟨subseqBasicNhds a W f, ⟨f, rfl⟩, Subset.rfl⟩
  suffices hτeq : subseqTopology a W = τB by
    rwa [hτeq]
  apply le_antisymm
  · rw [subseqTopology_le_iff, hBbasis.tendsto_right_iff]
    intro f _
    rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
    refine ⟨f 0, fun n hfn hnW ↦ mem_subseqBasicNhds_iff.mpr ⟨1, ?_⟩⟩
    rw [subseqPartialSum_succ, subseqPartialSum_zero]
    simpa only [zero_add] using Set.add_mem_add (Set.mem_singleton (0 : G))
      (mem_subseqStepSet_iff.mpr (Or.inr ⟨n, hnW, hfn, Or.inl rfl⟩))
  · refine le_sInf fun τ hτ ↦ ?_
    rw [← nhdsZero_le_nhdsZero_iff]
    intro U hU
    have hchoose : ∀ S : {S : Set G // S ∈ nhdsZero τ},
        ∃ T : {T : Set G // T ∈ nhdsZero τ}, T.1 + T.1 ⊆ S.1 := by
      rintro ⟨S, hS⟩
      rcases exists_nhdsZero_add_subset τ hS with ⟨T, hT, hTS⟩
      exact ⟨⟨T, hT⟩, hTS⟩
    let V : ℕ → {S : Set G // S ∈ nhdsZero τ} :=
      Nat.rec ⟨U, hU⟩ fun _ S ↦ Classical.choose (hchoose S)
    have hV_step : ∀ m : ℕ, (V (m + 1)).1 + (V (m + 1)).1 ⊆ (V m).1 :=
      fun m ↦ Classical.choose_spec (hchoose (V m))
    have hf_ex : ∀ m : ℕ, ∃ N : ℕ, subseqStepSet a W N ⊆ (V (m + 1)).1 := by
      intro m
      have hsym : (V (m + 1)).1 ∩ ((fun x : G ↦ -x) ⁻¹' (V (m + 1)).1) ∈ nhdsZero τ :=
        Filter.inter_mem (V (m + 1)).2 (neg_preimage_mem_nhdsZero τ (V (m + 1)).2)
      have hev := hτ hsym
      rw [Filter.mem_map, Filter.mem_inf_principal, Filter.mem_atTop_sets] at hev
      rcases hev with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro x hx
      rw [mem_subseqStepSet_iff] at hx
      rcases hx with rfl | ⟨n, hnW, hNn, rfl | rfl⟩
      · exact zero_mem_of_mem_nhdsZero (V (m + 1)).2
      · exact (hN n hNn hnW).1
      · exact (hN n hNn hnW).2
    let f : ℕ → ℕ := fun m ↦ Classical.choose (hf_ex m)
    have hf_spec : ∀ m : ℕ, subseqStepSet a W (f m) ⊆ (V (m + 1)).1 :=
      fun m ↦ Classical.choose_spec (hf_ex m)
    have hinv : ∀ m : ℕ, subseqPartialSum a W f m + (V m).1 ⊆ U := by
      intro m
      induction m with
      | zero =>
        intro w hw
        rcases Set.mem_add.mp hw with ⟨z, hz, v, hv, rfl⟩
        rw [subseqPartialSum_zero, Set.mem_singleton_iff] at hz
        rw [hz, zero_add]
        exact hv
      | succ m ih =>
        intro z hz
        rw [subseqPartialSum_succ, add_assoc] at hz
        refine ih ?_
        rcases Set.mem_add.mp hz with ⟨p, hp, q, hq, rfl⟩
        rcases Set.mem_add.mp hq with ⟨s, hs, v, hv, rfl⟩
        exact Set.add_mem_add hp (hV_step m (Set.add_mem_add (hf_spec m hs) hv))
    refine hBbasis.mem_iff.mpr ⟨f, trivial, ?_⟩
    intro x hx
    rcases mem_subseqBasicNhds_iff.mp hx with ⟨m, hxm⟩
    refine hinv m ?_
    simpa only [add_zero] using Set.add_mem_add hxm (zero_mem_of_mem_nhdsZero (V m).2)

/-- Every `subseqBasicNhds a W f` is a `0`-neighborhood in `subseqTopology a W`. -/
theorem subseqBasicNhds_mem_nhdsZero (a : ℕ → G) (W : Set ℕ) (f : ℕ → ℕ) :
    subseqBasicNhds a W f ∈ nhdsZero (subseqTopology a W) :=
  (hasBasis_nhdsZero_subseqTopology a W).mem_of_mem trivial

private lemma exists_finset_sum_of_mem_subseqPartialSum_add (b : ℕ → G) (W : Set ℕ) (r : ℕ) :
    ∀ {m : ℕ} {x : G}, x ∈ subseqPartialSum b W (fun i ↦ r + i) m →
      ∃ (N : ℕ) (c : ℕ → ℤ),
        x = ∑ n ∈ Finset.range N, c n • b n ∧
        (∀ n, N ≤ n → c n = 0) ∧
        (∀ n, c n ≠ 0 → n ∈ W ∧ r ≤ n) ∧
        (∀ n, |c n| ≤ (m : ℤ) ∧ |c n| ≤ (n : ℤ) + 1)
  | 0, _, hx => by
    rw [subseqPartialSum_zero, Set.mem_singleton_iff] at hx
    refine ⟨0, fun _ ↦ 0, by simp [hx], fun _ _ ↦ rfl, fun _ h ↦ (h rfl).elim, fun n ↦ ?_⟩
    simp only [abs_zero, Nat.cast_zero, le_refl, true_and]
    omega
  | m + 1, _, hx => by
    rcases Set.mem_add.mp hx with ⟨y, hy, s, hs, rfl⟩
    rcases exists_finset_sum_of_mem_subseqPartialSum_add b W r hy with
      ⟨N, c, rfl, hN, hsupp, hbound⟩
    rw [mem_subseqStepSet_iff] at hs
    rcases hs with rfl | ⟨n₀, hn₀W, hrn₀, hs_eq⟩
    · refine ⟨N, c, add_zero _, hN, hsupp, fun n ↦ ⟨?_, (hbound n).2⟩⟩
      exact (hbound n).1.trans (by omega)
    · dsimp only at hrn₀
      obtain ⟨δ, hδ_abs, rfl⟩ : ∃ δ : ℤ, |δ| = 1 ∧ s = δ • b n₀ := by
        rcases hs_eq with rfl | rfl
        · exact ⟨1, abs_one, (one_zsmul (b n₀)).symm⟩
        · exact ⟨-1, by norm_num, (neg_one_zsmul (b n₀)).symm⟩
      let N' : ℕ := max N (n₀ + 1)
      let c' : ℕ → ℤ := fun n ↦ if n = n₀ then c n + δ else c n
      refine ⟨N', c', ?_, ?_, ?_, ?_⟩
      · have hsum_ext : ∑ n ∈ Finset.range N, c n • b n = ∑ n ∈ Finset.range N', c n • b n := by
          refine Finset.sum_subset (Finset.range_mono (le_max_left N (n₀ + 1))) fun n _ hn ↦ ?_
          rw [Finset.mem_range, not_lt] at hn
          rw [hN n hn, zero_zsmul]
        have hn₀_mem : n₀ ∈ Finset.range N' :=
          Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right N (n₀ + 1)))
        calc
          (∑ n ∈ Finset.range N, c n • b n) + δ • b n₀
              = (∑ n ∈ Finset.range N', c n • b n) +
                  ∑ n ∈ Finset.range N', (if n = n₀ then δ • b n₀ else 0) := by
                rw [hsum_ext, Finset.sum_ite_eq' (Finset.range N') n₀ (fun _ ↦ δ • b n₀)]
                simp only [hn₀_mem, ↓reduceIte]
          _ = ∑ n ∈ Finset.range N', (c n • b n + if n = n₀ then δ • b n₀ else 0) :=
                Finset.sum_add_distrib.symm
          _ = ∑ n ∈ Finset.range N', c' n • b n := by
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                dsimp only [c']
                split_ifs with h
                · subst h
                  rw [add_zsmul]
                · rw [add_zero]
      · intro n hn
        have hnN : N ≤ n := (le_max_left N (n₀ + 1)).trans hn
        have hnn₀ : n ≠ n₀ := by
          have hlt : n₀ + 1 ≤ n := (le_max_right N (n₀ + 1)).trans hn
          omega
        simp only [c', hnn₀, ↓reduceIte, hN n hnN]
      · intro n hc'
        dsimp only [c'] at hc'
        split_ifs at hc' with h
        · subst h
          exact ⟨hn₀W, by omega⟩
        · exact hsupp n hc'
      · intro n
        dsimp only [c']
        split_ifs with h
        · subst h
          have htri : |c n + δ| ≤ |c n| + |δ| := abs_add_le (c n) δ
          have hm1 : |c n| ≤ (m : ℤ) := (hbound n).1
          rw [hδ_abs] at htri
          omega
        · exact ⟨(hbound n).1.trans (by omega), (hbound n).2⟩

/-- Every element of the Protasov–Zelenyuk neighborhood `subseqBasicNhds b W (fun i ↦ r + i)` is a
finite `ℤ`-linear combination `∑ n ∈ Finset.range N, c n • b n` supported on `{n ∈ W | r ≤ n}` with
coefficients satisfying `|c n| ≤ n + 1`. -/
theorem exists_finset_sum_of_mem_subseqBasicNhds_add {b : ℕ → G} {W : Set ℕ} {r : ℕ} {x : G}
    (hx : x ∈ subseqBasicNhds b W (fun i ↦ r + i)) :
    ∃ (N : ℕ) (c : ℕ → ℤ),
      x = ∑ n ∈ Finset.range N, c n • b n ∧
      ∀ n < N, (c n ≠ 0 → n ∈ W ∧ r ≤ n) ∧ |c n| ≤ (n : ℤ) + 1 := by
  rcases mem_subseqBasicNhds_iff.mp hx with ⟨m, hxm⟩
  rcases exists_finset_sum_of_mem_subseqPartialSum_add b W r hxm with
    ⟨N, c, hsum, -, hsupp, hbound⟩
  exact ⟨N, c, hsum, fun n _ ↦ ⟨hsupp n, (hbound n).2⟩⟩

end SubseqAddCommGroup

/-! ### Benchmark sanity checks -/

section SanityChecks

variable {G : Type u} [AddGroup G]

/-- The constant zero sequence is a $T$-sequence on every additive group `G`. -/
theorem isTSequence_zero : IsTSequence (fun _ : ℕ ↦ (0 : G)) := by
  let _ : TopologicalSpace G := ⊥
  have hdisc : DiscreteTopology G := discreteTopology_bot G
  exact ⟨⊥, inferInstance, by simp [nhdsZero_bot]⟩

/-- Any non-zero constant sequence fails to be a $T$-sequence. -/
theorem not_isTSequence_const_of_ne_zero {g : G} (hg : g ≠ 0) :
    ¬ IsTSequence (fun _ : ℕ ↦ g) := by
  rintro ⟨τ, hT2, htend⟩
  refine hg ((t2Space_iff_nhdsZero.mp hT2) g fun U hU ↦ ?_)
  rcases Filter.eventually_atTop.mp (htend hU) with ⟨N, hN⟩
  exact hN N le_rfl

end SanityChecks

end AddGroupTopology

end Papers.arxiv_2110_15216
