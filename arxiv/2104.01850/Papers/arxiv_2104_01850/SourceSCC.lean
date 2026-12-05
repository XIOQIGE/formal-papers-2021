module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2104_01850.BipartiteMatching

/-!
# Source Strongly Connected Components and Accessibility

This module formalizes source strongly connected components (SCCs with no incoming condensation
arcs, denoted $\mathcal{T}^1, \dots, \mathcal{T}^{n_{\mathcal{T}}}$ in `arXiv:2104.01850`) and
their characterization of graphical accessibility under standard Lean axioms:

1. **Source strongly connected components (`IsSourceSCC`)**:
   definition via `D.condensation.IsSource`, incoming-arc and reachability closure of component
   carriers (`isSourceSCC_iff_forall_adj`, `IsSourceSCC.mem_carrier_of_reflTransGen`),
   order-theoretic minimality (`isSourceSCC_iff_minimal`, `isSourceSCC_iff_isMin`), converse
   duality (`isSourceSCC_reverse_iff`), and construction from incoming-closed subsets
   (`isSourceSCC_of_closed_adj`).
2. **Finite source-SCC enumeration and reachability**:
   `sourceSCCs`, `sourceSCCCount` ($n_{\mathcal{T}}$), `exists_sourceSCC_le`,
   `exists_sourceSCC_le_toSCC`, `exists_sourceSCC_in_wcc`, cardinality bounds, and uniqueness
   $n_{\mathcal{T}} = 1$ on nonempty strongly connected digraphs.
3. **Accessibility characterizations**:
   `isAccessible_iff_forall_sourceSCC` (all nodes in $V$ are accessible from $S$ if and only if
   $S$ intersects every source SCC $\mathcal{T}^i$) and `isAccessible_of_isStronglyConnected`
   (any nonempty actuator set $S$ satisfies accessibility when $D$ is strongly connected).

## Main declarations

* `IsSourceSCC`, `isSourceSCC_def`, `isSourceSCC_iff`, `isSourceSCC_iff_forall_adj`,
  `IsSourceSCC.mem_carrier_of_adj`, `isSourceSCC_iff_forall_reflTransGen`,
  `IsSourceSCC.mem_carrier_of_reflTransGen`, `isSourceSCC_iff_minimal`, `isSourceSCC_iff_isMin`,
  `IsSourceSCC.eq_of_le`, `isSourceSCC_reverse_iff`, `isSourceSCC_of_closed_adj`,
  `isSourceSCC_of_isStronglyConnected`.
* `sourceSCCs`, `sourceSCCs_def`, `mem_sourceSCCs`, `sourceSCCs_eq_filter`, `sourceSCCCount`,
  `sourceSCCCount_def`, `exists_sourceSCC_le`, `exists_sourceSCC_le_toSCC`,
  `exists_sourceSCC_in_wcc`, `sourceSCCs_nonempty`, `sourceSCCCount_pos`, `sourceSCCCount_le_card`,
  `sourceSCCCount_eq_one_of_isStronglyConnected`.
* `isAccessible_iff_forall_sourceSCC_carrier`, `isAccessible_iff_forall_sourceSCC`,
  `isAccessible_iff_forall_mem_sourceSCCs`, `isAccessible_of_isStronglyConnected`,
  `isAccessible_iff_nonempty_of_isStronglyConnected`, `isAccessible_of_digraphStronglyConnected`.

## Source correspondence

* `root.tex`:
  * Section II-C (``): `isAccessible_of_isStronglyConnected`.
  * Section III-A (``): `IsSourceSCC`, `sourceSCCs`, `sourceSCCCount`
    ($n_{\mathcal{T}}$), `exists_sourceSCC_le_toSCC`, `isAccessible_iff_forall_sourceSCC`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2104_01850

/-! ### Source strongly connected components -/

section SourceSCCPredicates
variable {V : Type*}

/-- A strongly connected component `C : D.SCC` is a *source SCC* if it has no incoming arcs from
any distinct SCC in the condensation digraph `D.condensation`. -/
abbrev IsSourceSCC (D : Digraph V) (C : D.SCC) : Prop :=
  D.condensation.IsSource C

/-- Definitional unfolding of `IsSourceSCC`. -/
lemma isSourceSCC_def (D : Digraph V) (C : D.SCC) :
    IsSourceSCC D C = ∀ C' : D.SCC, ¬ D.condensation.Adj C' C := rfl

/-- Characterization of `IsSourceSCC` via absence of incoming condensation arcs. -/
@[grind =]
theorem isSourceSCC_iff {D : Digraph V} {C : D.SCC} :
    IsSourceSCC D C ↔ ∀ C' : D.SCC, ¬ D.condensation.Adj C' C := .rfl

/-- No condensation arc enters a source SCC `C`. -/
theorem IsSourceSCC.not_condensation_adj {D : Digraph V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) (C' : D.SCC) : ¬ D.condensation.Adj C' C :=
  hsrc C'

/-- A strongly connected component `C` is a source SCC if and only if its vertex carrier is
closed under incoming arcs `D.Adj`. -/
theorem isSourceSCC_iff_forall_adj {D : Digraph V} {C : D.SCC} :
    IsSourceSCC D C ↔ ∀ u : V, ∀ v ∈ C.carrier, D.Adj u v → u ∈ C.carrier := by
  constructor
  · intro h u v hv huv
    by_contra hu
    exact h (D.toSCC u) ⟨hu, u, v, rfl, hv, huv⟩
  · rintro h C' ⟨hne, u, v, hu, hv, huv⟩
    exact hne (hu.symm.trans (h u v hv huv))

/-- In a source SCC `C`, the tail of any arc entering `C` belongs to `C`. -/
theorem IsSourceSCC.mem_carrier_of_adj {D : Digraph V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) {u v : V} (hv : v ∈ C.carrier) (huv : D.Adj u v) :
    u ∈ C.carrier :=
  isSourceSCC_iff_forall_adj.mp hsrc u v hv huv

/-- A strongly connected component `C` is a source SCC if and only if its vertex carrier is
backward-closed under directed reachability `ReflTransGen D.Adj`. -/
theorem isSourceSCC_iff_forall_reflTransGen {D : Digraph V} {C : D.SCC} :
    IsSourceSCC D C ↔ ∀ u v : V, v ∈ C.carrier → ReflTransGen D.Adj u v → u ∈ C.carrier := by
  rw [isSourceSCC_iff_forall_adj]
  refine ⟨fun h u v hv huv ↦ ?_, fun h u v hv huv ↦ h u v hv (.single huv)⟩
  induction huv using ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hxy _ ih => exact h _ _ ih hxy

/-- In a source SCC `C`, any vertex reaching a vertex of `C` must already belong to `C`. -/
theorem IsSourceSCC.mem_carrier_of_reflTransGen {D : Digraph V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) {u v : V} (hv : v ∈ C.carrier) (huv : ReflTransGen D.Adj u v) :
    u ∈ C.carrier :=
  isSourceSCC_iff_forall_reflTransGen.mp hsrc u v hv huv

/-- A strongly connected component `C` is a source SCC if and only if it is minimal in the
condensation reachability order. -/
theorem isSourceSCC_iff_minimal {D : Digraph V} {C : D.SCC} :
    IsSourceSCC D C ↔ ∀ C' : D.SCC, C' ≤ C → C' = C :=
  ⟨fun h _ hle ↦ h.eq_of_reflTransGen (Digraph.reflTransGen_condensation_iff_le.mpr hle),
   fun h C' hadj ↦ hadj.1 (h C' (Digraph.reflTransGen_condensation_iff_le.mp (.single hadj)))⟩

/-- A strongly connected component `C` is a source SCC if and only if `IsMin C`. -/
theorem isSourceSCC_iff_isMin {D : Digraph V} {C : D.SCC} :
    IsSourceSCC D C ↔ IsMin C := by
  rw [isSourceSCC_iff_minimal]
  exact ⟨fun h C' hle ↦ (h C' hle).ge, fun h C' hle ↦ le_antisymm hle (h hle)⟩

/-- No strictly smaller SCC lies below a source SCC in the reachability order. -/
theorem IsSourceSCC.eq_of_le {D : Digraph V} {C C' : D.SCC}
    (hsrc : IsSourceSCC D C) (hle : C' ≤ C) : C' = C :=
  isSourceSCC_iff_minimal.mp hsrc C' hle

/-- Source SCCs of `D` correspond under `D.sccReverseEquiv` to sink SCCs of `D.reverse`. -/
theorem isSourceSCC_reverse_iff {D : Digraph V} {C : D.reverse.SCC} :
    IsSourceSCC D (D.sccReverseEquiv C) ↔ C.IsSink := by
  rw [isSourceSCC_iff_minimal, Digraph.SCC.isSink_iff_maximal]
  refine ⟨fun h C' hle ↦ D.sccReverseEquiv.injective (h _ (Digraph.sccReverseEquiv_le_iff.mpr hle)),
    fun h C' hle ↦ ?_⟩
  obtain ⟨C'', rfl⟩ := D.sccReverseEquiv.surjective C'
  exact congrArg D.sccReverseEquiv (h C'' (Digraph.sccReverseEquiv_le_iff.mp hle))

/-- If `S` is mutually reachable in `D` and closed under incoming arcs `D.Adj`, then for every
`v ∈ S`, `(D.toSCC v).carrier = S` and `IsSourceSCC D (D.toSCC v)`. -/
theorem isSourceSCC_of_closed_adj {D : Digraph V} {S : Set V}
    (hstrong : ∀ u ∈ S, ∀ w ∈ S, ReflTransGen D.Adj u w)
    (hclosed : ∀ u : V, ∀ w ∈ S, D.Adj u w → u ∈ S) {v : V} (hv : v ∈ S) :
    (D.toSCC v).carrier = S ∧ IsSourceSCC D (D.toSCC v) := by
  have hrt : ∀ u : V, ∀ w ∈ S, ReflTransGen D.Adj u w → u ∈ S := by
    intro u w hw huw
    induction huw using ReflTransGen.head_induction_on with
    | refl => exact hw
    | head hxy _ ih => exact hclosed _ _ ih hxy
  have hcar : (D.toSCC v).carrier = S := by
    ext u
    simp only [Digraph.SCC.mem_carrier, D.toSCC_eq_iff]
    exact ⟨fun ⟨huv, _⟩ ↦ hrt u v hv huv, fun hu ↦ ⟨hstrong u hu v hv, hstrong v hv u hu⟩⟩
  refine ⟨hcar, isSourceSCC_iff_forall_adj.mpr fun u w hw huw ↦ ?_⟩
  rw [hcar] at hw ⊢
  exact hclosed u w hw huw

/-- In a strongly connected digraph, every strongly connected component is a source SCC. -/
theorem isSourceSCC_of_isStronglyConnected {D : Digraph V}
    (hsc : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) (C : D.SCC) :
    IsSourceSCC D C := by
  intro C' hadj
  obtain ⟨u, rfl⟩ := D.toSCC_surjective C'
  obtain ⟨v, rfl⟩ := D.toSCC_surjective C
  exact hadj.1 (Quotient.sound ⟨hsc u v, hsc v u⟩)

end SourceSCCPredicates

/-! ### Finite source-SCC enumeration and reachability -/

section FiniteSourceSCCs
variable {V : Type*}

/-- In a finite digraph, the tail of any arc entering a source SCC `C` belongs to `C.finset`. -/
theorem IsSourceSCC.mem_finset_of_adj [Fintype V] {D : Digraph V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) {u v : V} (hv : v ∈ C.finset) (huv : D.Adj u v) :
    u ∈ C.finset :=
  Digraph.SCC.mem_finset.mpr (hsrc.mem_carrier_of_adj (Digraph.SCC.mem_finset.mp hv) huv)

/-- In a finite digraph, any vertex reaching a vertex of a source SCC `C` belongs to `C.finset`. -/
theorem IsSourceSCC.mem_finset_of_reflTransGen [Fintype V] {D : Digraph V} {C : D.SCC}
    (hsrc : IsSourceSCC D C) {u v : V} (hv : v ∈ C.finset) (huv : ReflTransGen D.Adj u v) :
    u ∈ C.finset :=
  Digraph.SCC.mem_finset.mpr (hsrc.mem_carrier_of_reflTransGen (Digraph.SCC.mem_finset.mp hv) huv)

/-- Finite set of all source SCCs of `D` when `V` is finite. -/
noncomputable def sourceSCCs [Fintype V] (D : Digraph V) : Finset D.SCC :=
  @Finset.filter D.SCC (IsSourceSCC D) (Classical.decPred _)
    (@Finset.univ D.SCC (Fintype.ofFinite D.SCC))

/-- Definitional unfolding of `sourceSCCs`. -/
lemma sourceSCCs_def [Fintype V] (D : Digraph V) :
    sourceSCCs D =
      @Finset.filter D.SCC (IsSourceSCC D) (Classical.decPred _)
        (@Finset.univ D.SCC (Fintype.ofFinite D.SCC)) := by
  unfold sourceSCCs; rfl

/-- Membership in `sourceSCCs D`. -/
@[simp, grind =]
theorem mem_sourceSCCs [Fintype V] {D : Digraph V} {C : D.SCC} :
    C ∈ sourceSCCs D ↔ IsSourceSCC D C := by
  rw [sourceSCCs_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `sourceSCCs D` agrees with `Finset.univ.filter (IsSourceSCC D)` for any `Fintype` and
`DecidablePred` instances on `D.SCC`. -/
theorem sourceSCCs_eq_filter [Fintype V] (D : Digraph V)
    [Fintype D.SCC] [DecidablePred (IsSourceSCC D)] :
    sourceSCCs D = Finset.univ.filter (IsSourceSCC D) := by
  ext C
  simp

/-- Number $n_{\mathcal{T}}$ of source strongly connected components of `D`. -/
noncomputable def sourceSCCCount [Fintype V] (D : Digraph V) : ℕ :=
  (sourceSCCs D).card

/-- Definitional unfolding of `sourceSCCCount`. -/
lemma sourceSCCCount_def [Fintype V] (D : Digraph V) :
    sourceSCCCount D = (sourceSCCs D).card := by
  unfold sourceSCCCount; rfl

/-- Every strongly connected component `C₀ : D.SCC` in a finite digraph is reachable from at
least one source SCC `C ≤ C₀`. -/
theorem exists_sourceSCC_le [Finite V] (D : Digraph V) (C₀ : D.SCC) :
    ∃ C : D.SCC, IsSourceSCC D C ∧ C ≤ C₀ := by
  classical
  have := Fintype.ofFinite D.SCC
  let below : Finset D.SCC := Finset.univ.filter fun C ↦ C ≤ C₀
  have hne : below.Nonempty := ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := below.exists_minimal hne
  have hCle : C ≤ C₀ := (Finset.mem_filter.mp hCmem).2
  refine ⟨C, fun C' hadj ↦ ?_, hCle⟩
  have hlt : C' < C := Digraph.transGen_condensation_iff_lt.mp (.single hadj)
  have hC'mem : C' ∈ below :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ C', hlt.le.trans hCle⟩
  exact not_le_of_gt hlt (hCmin hC'mem hlt.le)

/-- Every vertex `v : V` in a finite digraph is reachable from at least one source SCC. -/
theorem exists_sourceSCC_le_toSCC [Finite V] (D : Digraph V) (v : V) :
    ∃ C : D.SCC, IsSourceSCC D C ∧ C ≤ D.toSCC v :=
  exists_sourceSCC_le D (D.toSCC v)

/-- Every weakly connected component `W : D.WCC` of a finite digraph contains at least one
source SCC. -/
theorem exists_sourceSCC_in_wcc [Finite V] (D : Digraph V) (W : D.WCC) :
    ∃ C : D.SCC, IsSourceSCC D C ∧ C.toWCC = W := by
  obtain ⟨v, hv⟩ := W.carrier_nonempty
  obtain ⟨C, hsrc, hCle⟩ := exists_sourceSCC_le_toSCC D v
  refine ⟨C, hsrc, ?_⟩
  rw [Digraph.SCC.toWCC_eq_of_le hCle, Digraph.SCC.toWCC_toSCC]
  exact hv

/-- A finite nonempty digraph has at least one source SCC. -/
theorem sourceSCCs_nonempty [Fintype V] [Nonempty V] (D : Digraph V) :
    (sourceSCCs D).Nonempty := by
  obtain ⟨C, hsrc, _⟩ := exists_sourceSCC_le_toSCC D (Classical.arbitrary V)
  exact ⟨C, mem_sourceSCCs.mpr hsrc⟩

/-- On a finite nonempty vertex type, `0 < sourceSCCCount D`. -/
theorem sourceSCCCount_pos [Fintype V] [Nonempty V] (D : Digraph V) :
    0 < sourceSCCCount D := by
  rw [sourceSCCCount_def]
  exact (sourceSCCs_nonempty D).card_pos

/-- The number of source SCCs of a finite digraph never exceeds `Fintype.card V`. -/
theorem sourceSCCCount_le_card [Fintype V] (D : Digraph V) :
    sourceSCCCount D ≤ Fintype.card V := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  rw [sourceSCCCount_def]
  exact (Finset.card_le_univ (sourceSCCs D)).trans
    (Fintype.card_le_of_surjective D.toSCC D.toSCC_surjective)

/-- On a nonempty strongly connected digraph, there is a unique source SCC (`sourceSCCCount D = 1`).
-/
theorem sourceSCCCount_eq_one_of_isStronglyConnected [Fintype V] [Nonempty V] {D : Digraph V}
    (hsc : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) :
    sourceSCCCount D = 1 := by
  let C₀ : D.SCC := D.toSCC (Classical.arbitrary V)
  have hsub : sourceSCCs D = {C₀} := by
    ext C
    rw [mem_sourceSCCs, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ isSourceSCC_of_isStronglyConnected hsc C₀⟩
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C
    exact Quotient.sound ⟨hsc v _, hsc _ v⟩
  rw [sourceSCCCount_def, hsub, Finset.card_singleton]

end FiniteSourceSCCs

/-! ### Accessibility characterizations -/

section AccessibilityCharacterizations
variable {V : Type*}

/-- **Source-SCC accessibility characterization (carrier form)**: all nodes in `V` are accessible
from `S` if and only if `S` intersects the vertex carrier of every source SCC of `D`. -/
theorem isAccessible_iff_forall_sourceSCC_carrier [Finite V] (D : Digraph V) (S : Finset V) :
    IsAccessible D S ↔ ∀ C : D.SCC, IsSourceSCC D C → ∃ s ∈ S, s ∈ C.carrier := by
  constructor
  · intro hacc C hsrc
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    obtain ⟨s, hsS, hsv⟩ := hacc v
    exact ⟨s, hsS, hsrc.mem_carrier_of_reflTransGen hv hsv⟩
  · intro hinter v
    obtain ⟨C, hsrc, hCle⟩ := exists_sourceSCC_le_toSCC D v
    obtain ⟨s, hsS, hsC⟩ := hinter C hsrc
    have hto : D.toSCC s = C := Digraph.SCC.mem_carrier.mp hsC
    exact ⟨s, hsS, D.toSCC_le_iff.mp (hto ▸ hCle)⟩

/-- **Source-SCC accessibility characterization**: all nodes in `V` are accessible from `S` if
and only if `S` intersects every source SCC $\mathcal{T}^i$ of `D` (`arXiv:2104.01850`,
Section III-A). -/
theorem isAccessible_iff_forall_sourceSCC [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) :
    IsAccessible D S ↔ ∀ C : D.SCC, IsSourceSCC D C → (S ∩ C.finset).Nonempty := by
  rw [isAccessible_iff_forall_sourceSCC_carrier]
  refine forall₂_congr fun C _ ↦ ?_
  simp only [Finset.Nonempty, Finset.mem_inter, Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier]

/-- **Source-SCC accessibility characterization (`sourceSCCs` form)**: all nodes in `V` are
accessible from `S` if and only if `S` intersects every `C ∈ sourceSCCs D`. -/
theorem isAccessible_iff_forall_mem_sourceSCCs [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) :
    IsAccessible D S ↔ ∀ C ∈ sourceSCCs D, (S ∩ C.finset).Nonempty := by
  rw [isAccessible_iff_forall_sourceSCC]
  simp only [mem_sourceSCCs]

/-- On a strongly connected digraph (`Quiver.IsStronglyConnected`), any nonempty actuator set `S`
satisfies accessibility (`arXiv:2104.01850`, Section II-C). -/
theorem isAccessible_of_isStronglyConnected {D : Digraph V}
    (hsc : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) {S : Finset V} (hne : S.Nonempty) :
    IsAccessible D S := by
  intro v
  obtain ⟨s, hsS⟩ := hne
  have hto : D.toSCC s = D.toSCC v := Quotient.sound ⟨hsc s v, hsc v s⟩
  exact ⟨s, hsS, D.toSCC_le_iff.mp (le_of_eq hto)⟩

/-- On a nonempty strongly connected digraph (`Quiver.IsStronglyConnected`), accessibility from
`S` is equivalent to `S.Nonempty`. -/
theorem isAccessible_iff_nonempty_of_isStronglyConnected [Nonempty V] {D : Digraph V}
    (hsc : @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩) (S : Finset V) :
    IsAccessible D S ↔ S.Nonempty := by
  refine ⟨fun h ↦ ?_, isAccessible_of_isStronglyConnected hsc⟩
  obtain ⟨s, hs, _⟩ := h (Classical.arbitrary V)
  exact ⟨s, hs⟩

/-- On a strongly connected digraph (`Digraph.IsStronglyConnected`), any nonempty actuator set `S`
satisfies accessibility. -/
theorem isAccessible_of_digraphStronglyConnected {D : Digraph V}
    (hsc : D.IsStronglyConnected) {S : Finset V} (hne : S.Nonempty) :
    IsAccessible D S :=
  isAccessible_of_isStronglyConnected (Digraph.isStronglyConnected_iff_quiver.mp hsc) hne

end AccessibilityCharacterizations

end Papers.arxiv_2104_01850
