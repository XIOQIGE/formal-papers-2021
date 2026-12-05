module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghazaleh Parvini, David Fernández-Baca,
   "Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness", arXiv:2104.02103,
   https://arxiv.org/abs/2104.02103. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for No-Rainbow Hypergraph Coloring

This module formalizes the foundational definitions of Sections 2 and 3 of Parvini and
Fernández-Baca, *"Exact Algorithms for No-Rainbow Coloring and Phylogenetic Decisiveness"*
(`arXiv:2104.02103`), built on the canonical `TauCeti.UniformHypergraph` carrier and Mathlib's
`hammingDist` and `Asymptotics.IsBigO`.

## Main definitions

- `IsNeighbor`, `AgreeOn`: vertex adjacency in a uniform hypergraph and agreement of colorings on a
  frozen subset.
- `IsRainbowEdge`, `InducesRainbowEdge`, `InducesRainbowEdgeIn`: rainbow hyperedges with respect to
  an `r`-coloring `c : V → Fin r`.
- `IsNoRainbowColoring`, `HasNoRainbowColoring`: surjective `r`-colorings inducing no rainbow edge.
- `IsCandidatePair`, `IsInitialCandidatePair`, `ConstOutside`: candidate pairs `(c, F)`, initial
  candidate pairs, and the invariant that `c` is constant outside `F`.
- `initialCandidatePairs`, `canonInitialCandidatePairs`: finite sets of all initial candidate pairs
  and color-symmetry-reduced canonical initial candidate pairs.
- `IsWithinNoRainbowLiteral`, `IsWithinNoRainbow`: the literal (`main.tex:258`) and sharp repaired
  "within `g` of a no-rainbow coloring" predicates.
- `IsValidEdgeSelector`, `defaultEdgeSelector`: specification and canonical inhabitant for choosing
  a rainbow hyperedge meeting `F` in `r - 1` vertices.
- `IsOStar`: the polynomial-factor-ignoring `O*` asymptotic bound (`main.tex:108`).

## Main results

- `isRainbowEdge_iff_card_image`, `isRainbowEdge_iff_injOn`, `isRainbowEdge_iff_image_eq_univ`:
  characterizations of rainbow edges in an `r`-uniform hypergraph.
- `IsCandidatePair.surjective`, `IsCandidatePair.card_ge`, `IsCandidatePair.update_insert`:
  basic invariants of candidate pairs under single-vertex recoloring and freezing.
- `card_initialCandidatePairs_of_lt`, `card_initialCandidatePairs_of_eq`,
  `card_initialCandidatePairs_le`, `card_canonInitialCandidatePairs_le`: exact and upper-bound
  counts for initial candidate pairs.
- `not_isRainbowEdge_of_constOutside_of_card_inter_le`: when `c` is constant outside `F`, no
  rainbow edge can meet `F` in `≤ r - 2` vertices.
-/

public section

open Finset Filter
open scoped Asymptotics

namespace Papers.arxiv_2104_02103

section BasicDefs

variable {r : ℕ} {V : Type*}

/-- Two vertices `u, v : V` are *neighbors* in an `r`-uniform hypergraph `H` (`main.tex:154`) if
there exists a hyperedge `e ∈ H.edges` containing both `u` and `v`. -/
def IsNeighbor (H : TauCeti.UniformHypergraph r V) (u v : V) : Prop :=
  ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e

/-- Two `r`-colorings `c` and `c'` *agree on* a vertex subset `F` (`main.tex:166`) if
`c v = c' v` for all `v ∈ F`. -/
def AgreeOn (c c' : V → Fin r) (F : Finset V) : Prop :=
  ∀ v ∈ F, c v = c' v

/-- Characterization of `AgreeOn`. -/
theorem agreeOn_iff {c c' : V → Fin r} {F : Finset V} :
    AgreeOn c c' F ↔ ∀ v ∈ F, c v = c' v := by
  rfl

/-- Apply `AgreeOn` to a vertex `v ∈ F`. -/
theorem AgreeOn.apply {c c' : V → Fin r} {F : Finset V} (h : AgreeOn c c' F) {v : V}
    (hv : v ∈ F) : c v = c' v :=
  h v hv

/-- Reflexivity of `AgreeOn`. -/
@[simp]
theorem agreeOn_refl (c : V → Fin r) (F : Finset V) : AgreeOn c c F :=
  fun _ _ ↦ rfl

/-- Symmetry of `AgreeOn`. -/
theorem AgreeOn.symm {c c' : V → Fin r} {F : Finset V} (h : AgreeOn c c' F) :
    AgreeOn c' c F :=
  fun v hv ↦ (h v hv).symm

/-- Transitivity of `AgreeOn`. -/
theorem AgreeOn.trans {c₁ c₂ c₃ : V → Fin r} {F : Finset V}
    (h₁ : AgreeOn c₁ c₂ F) (h₂ : AgreeOn c₂ c₃ F) : AgreeOn c₁ c₃ F :=
  fun v hv ↦ (h₁ v hv).trans (h₂ v hv)

/-- Antitonicity of `AgreeOn` in the subset `F`. -/
theorem AgreeOn.mono {c c' : V → Fin r} {F₁ F₂ : Finset V}
    (h : AgreeOn c c' F₂) (hsub : F₁ ⊆ F₂) : AgreeOn c c' F₁ :=
  fun v hv ↦ h v (hsub hv)

/-- Updating `c` at a vertex `v ∉ F` preserves agreement on `F`. -/
theorem agreeOn_update_of_notMem [DecidableEq V] {c : V → Fin r} {F : Finset V}
    {v : V} (hv : v ∉ F) (j : Fin r) : AgreeOn c (Function.update c v j) F := by
  intro u hu
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  simp [Function.update_of_ne huv]

/-- A subset `e : Finset V` is a *rainbow edge* with respect to an `r`-coloring `c : V → Fin r`
(`main.tex:168`) if every color `i : Fin r` appears on some vertex `v ∈ e`. -/
def IsRainbowEdge (c : V → Fin r) (e : Finset V) : Prop :=
  ∀ i : Fin r, ∃ v ∈ e, c v = i

/-- Characterization of `IsRainbowEdge`. -/
theorem isRainbowEdge_iff {c : V → Fin r} {e : Finset V} :
    IsRainbowEdge c e ↔ ∀ i : Fin r, ∃ v ∈ e, c v = i := by
  rfl

instance instDecidableIsRainbowEdge (c : V → Fin r) (e : Finset V) :
    Decidable (IsRainbowEdge c e) :=
  decidable_of_iff (∀ i : Fin r, ∃ v ∈ e, c v = i) (by rfl)

/-- A finset `e` is rainbow under `c` iff its color image is `Finset.univ`. -/
theorem isRainbowEdge_iff_image_eq_univ (c : V → Fin r) (e : Finset V) :
    IsRainbowEdge c e ↔ e.image c = Finset.univ := by
  constructor
  · intro h
    ext i
    simp only [mem_image, mem_univ, iff_true]
    exact h i
  · intro h i
    have hi : i ∈ e.image c := h ▸ mem_univ i
    exact mem_image.mp hi

/-- A finset `e` is rainbow under `c` iff its color image has cardinality `r`. -/
theorem isRainbowEdge_iff_card_image (c : V → Fin r) (e : Finset V) :
    IsRainbowEdge c e ↔ (e.image c).card = r := by
  rw [isRainbowEdge_iff_image_eq_univ]
  constructor
  · intro h
    rw [h, card_univ, Fintype.card_fin]
  · intro h
    exact eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)

/-- An `r`-element finset `e` is rainbow under `c` iff `c` is injective on `e`. -/
theorem isRainbowEdge_iff_injOn {c : V → Fin r} {e : Finset V} (he : e.card = r) :
    IsRainbowEdge c e ↔ Set.InjOn c e := by
  rw [isRainbowEdge_iff_card_image, ← card_image_iff, he]

/-- If two vertices in an `r`-element edge `e` share the same color, `e` is not rainbow. -/
theorem not_isRainbowEdge_of_eq_color {c : V → Fin r} {e : Finset V} (he : e.card = r)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) (hcol : c u = c v) :
    ¬ IsRainbowEdge c e := by
  rw [isRainbowEdge_iff_injOn he]
  intro hinj
  exact huv (hinj hu hv hcol)

/-- Rainbow status depends only on the values of `c` on `e`. -/
theorem isRainbowEdge_congr {c c' : V → Fin r} {e : Finset V} (h : AgreeOn c c' e) :
    IsRainbowEdge c e ↔ IsRainbowEdge c' e := by
  constructor <;> intro hr i
  · obtain ⟨v, hv, hcv⟩ := hr i
    exact ⟨v, hv, (h v hv).symm.trans hcv⟩
  · obtain ⟨v, hv, hcv⟩ := hr i
    exact ⟨v, hv, (h v hv).trans hcv⟩

/-- Permuting the `r` colors preserves rainbow edges. -/
theorem isRainbowEdge_comp_perm (σ : Equiv.Perm (Fin r)) (c : V → Fin r) (e : Finset V) :
    IsRainbowEdge (σ ∘ c) e ↔ IsRainbowEdge c e := by
  constructor
  · intro h i
    obtain ⟨v, hv, hcv⟩ := h (σ i)
    exact ⟨v, hv, σ.injective hcv⟩
  · intro h i
    obtain ⟨v, hv, hcv⟩ := h (σ.symm i)
    exact ⟨v, hv, by simp [Function.comp, hcv]⟩

/-- Coloring `c` *induces a rainbow edge* in `H` (`main.tex:168`) if some hyperedge `e ∈ H.edges`
is a rainbow edge with respect to `c`. -/
def InducesRainbowEdge (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) : Prop :=
  ∃ e ∈ H.edges, IsRainbowEdge c e

/-- Characterization of `InducesRainbowEdge`. -/
theorem inducesRainbowEdge_iff {H : TauCeti.UniformHypergraph r V} {c : V → Fin r} :
    InducesRainbowEdge H c ↔ ∃ e ∈ H.edges, IsRainbowEdge c e := by
  rfl

instance instDecidableInducesRainbowEdge (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) :
    Decidable (InducesRainbowEdge H c) :=
  decidable_of_iff (∃ e ∈ H.edges, IsRainbowEdge c e) (by rfl)

/-- Coloring `c` induces a rainbow edge contained in `F` (`main.tex:207, 317`). -/
def InducesRainbowEdgeIn (H : TauCeti.UniformHypergraph r V) (c : V → Fin r)
    (F : Finset V) : Prop :=
  ∃ e ∈ H.edges, IsRainbowEdge c e ∧ e ⊆ F

/-- Characterization of `InducesRainbowEdgeIn`. -/
theorem inducesRainbowEdgeIn_iff {H : TauCeti.UniformHypergraph r V} {c : V → Fin r}
    {F : Finset V} :
    InducesRainbowEdgeIn H c F ↔ ∃ e ∈ H.edges, IsRainbowEdge c e ∧ e ⊆ F := by
  rfl

instance instDecidableInducesRainbowEdgeIn [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) (F : Finset V) :
    Decidable (InducesRainbowEdgeIn H c F) :=
  decidable_of_iff (∃ e ∈ H.edges, IsRainbowEdge c e ∧ e ⊆ F) (by rfl)

/-- Inducing a rainbow edge in `F` implies inducing a rainbow edge in `H`. -/
theorem InducesRainbowEdgeIn.inducesRainbowEdge {H : TauCeti.UniformHypergraph r V}
    {c : V → Fin r} {F : Finset V} (h : InducesRainbowEdgeIn H c F) :
    InducesRainbowEdge H c := by
  obtain ⟨e, he, hrb, -⟩ := h
  exact ⟨e, he, hrb⟩

/-- If `c` and `c'` agree on `F`, they induce the same rainbow edges inside `F`. -/
theorem inducesRainbowEdgeIn_congr {H : TauCeti.UniformHypergraph r V}
    {c c' : V → Fin r} {F : Finset V} (h : AgreeOn c c' F) :
    InducesRainbowEdgeIn H c F ↔ InducesRainbowEdgeIn H c' F := by
  constructor <;> rintro ⟨e, he, hrb, hsub⟩
  · exact ⟨e, he, (isRainbowEdge_congr (h.mono hsub)).mp hrb, hsub⟩
  · exact ⟨e, he, (isRainbowEdge_congr (h.mono hsub)).mpr hrb, hsub⟩

/-- A *no-rainbow `r`-coloring* of `H` (`main.tex:170`) is a surjective `r`-coloring `c : V → Fin r`
that induces no rainbow edge in `H`. -/
def IsNoRainbowColoring (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) : Prop :=
  Function.Surjective c ∧ ¬ InducesRainbowEdge H c

/-- Characterization of `IsNoRainbowColoring`. -/
theorem isNoRainbowColoring_iff {H : TauCeti.UniformHypergraph r V} {c : V → Fin r} :
    IsNoRainbowColoring H c ↔ Function.Surjective c ∧ ¬ InducesRainbowEdge H c := by
  rfl

/-- Every no-rainbow `r`-coloring is surjective. -/
theorem IsNoRainbowColoring.surjective {H : TauCeti.UniformHypergraph r V} {c : V → Fin r}
    (h : IsNoRainbowColoring H c) : Function.Surjective c :=
  h.1

/-- Every no-rainbow `r`-coloring induces no rainbow edge. -/
theorem IsNoRainbowColoring.not_inducesRainbowEdge {H : TauCeti.UniformHypergraph r V}
    {c : V → Fin r} (h : IsNoRainbowColoring H c) : ¬ InducesRainbowEdge H c :=
  h.2

instance instDecidableIsNoRainbowColoring [Fintype V]
    (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) :
    Decidable (IsNoRainbowColoring H c) :=
  decidable_of_iff (Function.Surjective c ∧ ¬ InducesRainbowEdge H c) (by rfl)

/-- Permuting the colors of a no-rainbow `r`-coloring yields a no-rainbow `r`-coloring. -/
theorem isNoRainbowColoring_comp_perm {H : TauCeti.UniformHypergraph r V}
    (σ : Equiv.Perm (Fin r)) (c : V → Fin r) :
    IsNoRainbowColoring H (σ ∘ c) ↔ IsNoRainbowColoring H c := by
  constructor <;> rintro ⟨hsurj, hno⟩
  · refine ⟨fun i ↦ ?_, fun ⟨e, he, hrb⟩ ↦ hno ⟨e, he, (isRainbowEdge_comp_perm σ c e).mpr hrb⟩⟩
    obtain ⟨v, hv⟩ := hsurj (σ i)
    exact ⟨v, σ.injective hv⟩
  · refine ⟨σ.surjective.comp hsurj, fun ⟨e, he, hrb⟩ ↦
      hno ⟨e, he, (isRainbowEdge_comp_perm σ c e).mp hrb⟩⟩

/-- A hypergraph `H` *admits a no-rainbow `r`-coloring* (`main.tex:171`) if there exists a
no-rainbow `r`-coloring `c` of `H`. -/
def HasNoRainbowColoring (H : TauCeti.UniformHypergraph r V) : Prop :=
  ∃ c : V → Fin r, IsNoRainbowColoring H c

/-- Characterization of `HasNoRainbowColoring`. -/
theorem hasNoRainbowColoring_iff {H : TauCeti.UniformHypergraph r V} :
    HasNoRainbowColoring H ↔ ∃ c : V → Fin r, IsNoRainbowColoring H c := by
  rfl

/-- A *candidate pair* `(c, F)` (`main.tex:227`) consists of an `r`-coloring `c : V → Fin r` and a
frozen subset `F : Finset V` such that every color in `Fin r` appears on at least one vertex of
`F`. -/
def IsCandidatePair (c : V → Fin r) (F : Finset V) : Prop :=
  ∀ i : Fin r, ∃ v ∈ F, c v = i

/-- Characterization of `IsCandidatePair`. -/
theorem isCandidatePair_iff {c : V → Fin r} {F : Finset V} :
    IsCandidatePair c F ↔ ∀ i : Fin r, ∃ v ∈ F, c v = i := by
  rfl

instance instDecidableIsCandidatePair (c : V → Fin r) (F : Finset V) :
    Decidable (IsCandidatePair c F) :=
  decidable_of_iff (∀ i : Fin r, ∃ v ∈ F, c v = i) (by rfl)

/-- Every candidate pair `(c, F)` has surjective coloring `c`. -/
theorem IsCandidatePair.surjective {c : V → Fin r} {F : Finset V}
    (h : IsCandidatePair c F) : Function.Surjective c :=
  fun i ↦ let ⟨v, _, hv⟩ := h i; ⟨v, hv⟩

/-- Every candidate pair `(c, F)` satisfies `r ≤ F.card`. -/
theorem IsCandidatePair.card_ge {c : V → Fin r} {F : Finset V}
    (h : IsCandidatePair c F) : r ≤ F.card := by
  have himg : F.image c = Finset.univ := by
    ext i
    simp only [mem_image, mem_univ, iff_true]
    exact h i
  calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ = (Finset.univ : Finset (Fin r)).card := rfl
    _ = (F.image c).card := by rw [himg]
    _ ≤ F.card := card_image_le

/-- Extending `F` preserves the candidate-pair property. -/
theorem IsCandidatePair.mono {c : V → Fin r} {F F' : Finset V}
    (h : IsCandidatePair c F) (hsub : F ⊆ F') : IsCandidatePair c F' :=
  fun i ↦ let ⟨v, hv, hcv⟩ := h i; ⟨v, hsub hv, hcv⟩

/-- Replacing `c` by a coloring agreeing with `c` on `F` preserves the candidate-pair property. -/
theorem IsCandidatePair.of_agreeOn {c c' : V → Fin r} {F : Finset V}
    (h : IsCandidatePair c F) (hagree : AgreeOn c c' F) : IsCandidatePair c' F :=
  fun i ↦ let ⟨v, hv, hcv⟩ := h i; ⟨v, hv, (hagree v hv).symm.trans hcv⟩

/-- Recoloring an unfrozen vertex `v ∉ F` and freezing it preserves `IsCandidatePair`. -/
theorem IsCandidatePair.update_insert [DecidableEq V] {c : V → Fin r} {F : Finset V}
    (h : IsCandidatePair c F) {v : V} (hv : v ∉ F) (j : Fin r) :
    IsCandidatePair (Function.update c v j) (insert v F) :=
  (h.of_agreeOn (agreeOn_update_of_notMem hv j)).mono (subset_insert v F)

/-- For a candidate pair `(c, F)`, `c` is a no-rainbow coloring iff it induces no rainbow edge. -/
theorem IsCandidatePair.isNoRainbowColoring_iff {H : TauCeti.UniformHypergraph r V}
    {c : V → Fin r} {F : Finset V} (h : IsCandidatePair c F) :
    IsNoRainbowColoring H c ↔ ¬ InducesRainbowEdge H c :=
  ⟨fun hnr ↦ hnr.2, fun hno ↦ ⟨h.surjective, hno⟩⟩

/-- Permuting the colors preserves the candidate-pair property. -/
theorem isCandidatePair_comp_perm (σ : Equiv.Perm (Fin r)) (c : V → Fin r) (F : Finset V) :
    IsCandidatePair (σ ∘ c) F ↔ IsCandidatePair c F :=
  isRainbowEdge_comp_perm σ c F

/-- A candidate pair `(c, F)` is *constant outside `F`* if all unfrozen vertices `v ∉ F` receive
the same color. This invariant holds for every initial candidate pair and is preserved by every
recursive call of `DetLocalSearch`. -/
def ConstOutside (c : V → Fin r) (F : Finset V) : Prop :=
  ∃ i : Fin r, ∀ v : V, v ∉ F → c v = i

/-- Characterization of `ConstOutside`. -/
theorem constOutside_iff {c : V → Fin r} {F : Finset V} :
    ConstOutside c F ↔ ∃ i : Fin r, ∀ v : V, v ∉ F → c v = i := by
  rfl

/-- Recoloring an unfrozen vertex `v ∉ F` and adding it to `F` preserves `ConstOutside`. -/
theorem ConstOutside.update_insert [DecidableEq V] {c : V → Fin r} {F : Finset V}
    (h : ConstOutside c F) (v : V) (j : Fin r) :
    ConstOutside (Function.update c v j) (insert v F) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun u hu ↦ ?_⟩
  rw [mem_insert, not_or] at hu
  rw [Function.update_of_ne hu.1]
  exact hi u hu.2

/-- If `c` is constant outside `F` and `2 ≤ r`, then no `r`-element edge `e` meeting `F` in at
most `r - 2` vertices can be a rainbow edge under `c`. -/
theorem not_isRainbowEdge_of_constOutside_of_card_inter_le [DecidableEq V]
    {c : V → Fin r} {F e : Finset V} (hr : 2 ≤ r) (hconst : ConstOutside c F)
    (he : e.card = r) (hinter : (e ∩ F).card ≤ r - 2) : ¬ IsRainbowEdge c e := by
  obtain ⟨i, hi⟩ := hconst
  have hsdiff : 2 ≤ (e \ F).card := by
    have hadd : (e \ F).card + (e ∩ F).card = e.card := card_sdiff_add_card_inter e F
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (e \ F).card)
  rw [Finset.mem_sdiff] at hu hv
  exact not_isRainbowEdge_of_eq_color he hu.1 hv.1 huv
    ((hi u hu.2).trans (hi v hv.2).symm)

/-- Under `ConstOutside c F`, if `c` induces a rainbow edge in `H` and no rainbow edge is contained
in `F`, then there exists a rainbow edge `e ∈ H.edges` with `(e ∩ F).card = r - 1`. -/
theorem exists_rainbow_card_inter_eq_sub_one_of_constOutside [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {c : V → Fin r} {F : Finset V}
    (hconst : ConstOutside c F)
    (hrb : InducesRainbowEdge H c) (hnoF : ¬ InducesRainbowEdgeIn H c F) :
    ∃ e ∈ H.edges, IsRainbowEdge c e ∧ (e ∩ F).card = r - 1 := by
  obtain ⟨e, he, hreb⟩ := hrb
  have hecard : e.card = r := H.edge_card e he
  have hle : (e ∩ F).card ≤ r := by
    calc (e ∩ F).card ≤ e.card := card_le_card inter_subset_left
      _ = r := hecard
  have hne_r : (e ∩ F).card ≠ r := by
    intro hEq
    have hsub : e ⊆ F := by
      have h1 : e ∩ F = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact h1 ▸ inter_subset_right
    exact hnoF ⟨e, he, hreb, hsub⟩
  by_cases hr : 2 ≤ r
  · have hnot_le : ¬ (e ∩ F).card ≤ r - 2 := fun h2 ↦
      not_isRainbowEdge_of_constOutside_of_card_inter_le hr hconst hecard h2 hreb
    exact ⟨e, he, hreb, by omega⟩
  · exact ⟨e, he, hreb, by omega⟩

/-- An *initial candidate pair* (`main.tex:234`) is a candidate pair `(c, F)` with `F.card = r`
such that all nodes in `X \ F` share the same color. -/
def IsInitialCandidatePair (c : V → Fin r) (F : Finset V) : Prop :=
  IsCandidatePair c F ∧ F.card = r ∧ ConstOutside c F

/-- Characterization of `IsInitialCandidatePair`. -/
theorem isInitialCandidatePair_iff {c : V → Fin r} {F : Finset V} :
    IsInitialCandidatePair c F ↔ IsCandidatePair c F ∧ F.card = r ∧ ConstOutside c F := by
  rfl

/-- An initial candidate pair is a candidate pair. -/
theorem IsInitialCandidatePair.isCandidatePair {c : V → Fin r} {F : Finset V}
    (h : IsInitialCandidatePair c F) : IsCandidatePair c F :=
  h.1

/-- An initial candidate pair has `F.card = r`. -/
theorem IsInitialCandidatePair.card_eq {c : V → Fin r} {F : Finset V}
    (h : IsInitialCandidatePair c F) : F.card = r :=
  h.2.1

/-- An initial candidate pair is constant outside `F`. -/
theorem IsInitialCandidatePair.constOutside {c : V → Fin r} {F : Finset V}
    (h : IsInitialCandidatePair c F) : ConstOutside c F :=
  h.2.2

/-- The `r` vertices of an initial candidate pair carry distinct colors. -/
theorem IsInitialCandidatePair.injOn {c : V → Fin r} {F : Finset V}
    (h : IsInitialCandidatePair c F) : Set.InjOn c F :=
  (isRainbowEdge_iff_injOn h.2.1).mp h.1

/-- The literal definition of "`(c, F)` is within `g` of a no-rainbow coloring" from
`main.tex:258` (reading the obvious typo `d(c, c*)` as `d(c, c')`), kept explicitly so that its
missing "no rainbow edge `e ⊆ F'`" condition can be formally witnessed in `Deterministic.lean`. -/
def IsWithinNoRainbowLiteral [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) (F : Finset V) (g : ℕ) : Prop :=
  ∃ c' F', IsCandidatePair c' F' ∧ F ⊆ F' ∧ AgreeOn c c' F ∧ hammingDist c c' ≤ g ∧
    (IsNoRainbowColoring H c' ∨ ∀ e ∈ H.edges, (e ∩ F').card ≠ r - 1)

/-- Characterization of `IsWithinNoRainbowLiteral`. -/
theorem isWithinNoRainbowLiteral_iff [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {c : V → Fin r} {F : Finset V} {g : ℕ} :
    IsWithinNoRainbowLiteral H c F g ↔
      ∃ c' F', IsCandidatePair c' F' ∧ F ⊆ F' ∧ AgreeOn c c' F ∧ hammingDist c c' ≤ g ∧
        (IsNoRainbowColoring H c' ∨ ∀ e ∈ H.edges, (e ∩ F').card ≠ r - 1) := by
  rfl

/-- The sharp predicate that `(c, F)` lies within Hamming distance `g` of an actual no-rainbow
`r`-coloring agreeing with `c` on `F`. Under `ConstOutside c F`, this characterizes exactly when
`DetLocalSearch` returns `true`. -/
def IsWithinNoRainbow [Fintype V]
    (H : TauCeti.UniformHypergraph r V) (c : V → Fin r) (F : Finset V) (g : ℕ) : Prop :=
  ∃ c' : V → Fin r, IsNoRainbowColoring H c' ∧ AgreeOn c c' F ∧ hammingDist c c' ≤ g

/-- Characterization of `IsWithinNoRainbow`. -/
theorem isWithinNoRainbow_iff [Fintype V]
    {H : TauCeti.UniformHypergraph r V} {c : V → Fin r} {F : Finset V} {g : ℕ} :
    IsWithinNoRainbow H c F g ↔
      ∃ c' : V → Fin r, IsNoRainbowColoring H c' ∧ AgreeOn c c' F ∧ hammingDist c c' ≤ g := by
  rfl

/-- Specification of an arbitrary edge-selection oracle (`main.tex:215, 325`): whenever a rainbow
hyperedge `e ∈ H.edges` with `(e ∩ F).card = r - 1` exists, `sel c F` returns `some e` for some
such edge; otherwise it returns `none`. -/
def IsValidEdgeSelector [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V)
    (sel : (V → Fin r) → Finset V → Option (Finset V)) : Prop :=
  ∀ c F,
    (∀ e, sel c F = some e → e ∈ H.edges ∧ IsRainbowEdge c e ∧ (e ∩ F).card = r - 1) ∧
    (sel c F = none → ∀ e ∈ H.edges, IsRainbowEdge c e → (e ∩ F).card ≠ r - 1)

/-- If a valid edge selector returns `some e`, then `e` is a rainbow edge meeting `F` in `r - 1`
vertices. -/
theorem IsValidEdgeSelector.some_spec [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {sel : (V → Fin r) → Finset V → Option (Finset V)}
    (hsel : IsValidEdgeSelector H sel) {c : V → Fin r} {F e : Finset V}
    (h : sel c F = some e) :
    e ∈ H.edges ∧ IsRainbowEdge c e ∧ (e ∩ F).card = r - 1 :=
  (hsel c F).1 e h

/-- If a valid edge selector returns `none`, then no rainbow edge of `H` meets `F` in `r - 1`
vertices. -/
theorem IsValidEdgeSelector.none_spec [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {sel : (V → Fin r) → Finset V → Option (Finset V)}
    (hsel : IsValidEdgeSelector H sel) {c : V → Fin r} {F : Finset V}
    (h : sel c F = none) {e : Finset V} (he : e ∈ H.edges) (hrb : IsRainbowEdge c e) :
    (e ∩ F).card ≠ r - 1 :=
  (hsel c F).2 h e he hrb

/-- Canonical (noncomputable) valid edge selector for any `r`-uniform hypergraph `H`. -/
noncomputable def defaultEdgeSelector [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    (V → Fin r) → Finset V → Option (Finset V) :=
  fun c F ↦
    let s := H.edges.filter (fun e ↦ IsRainbowEdge c e ∧ (e ∩ F).card = r - 1)
    if hs : s.Nonempty then some hs.choose else none

/-- `defaultEdgeSelector H` satisfies `IsValidEdgeSelector H`. -/
theorem isValidEdgeSelector_defaultEdgeSelector [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) :
    IsValidEdgeSelector H (defaultEdgeSelector H) := by
  intro c F
  unfold defaultEdgeSelector
  dsimp only
  set s := H.edges.filter (fun e ↦ IsRainbowEdge c e ∧ (e ∩ F).card = r - 1)
  constructor
  · intro e he
    split_ifs at he with hs
    have hmem : e ∈ s := by
      have hEq : hs.choose = e := Option.some.inj he
      exact hEq ▸ hs.choose_spec
    simpa [s, mem_filter] using hmem
  · intro hnone e he hrb hinter
    split_ifs at hnone with hs
    exact hs ⟨e, mem_filter.mpr ⟨he, hrb, hinter⟩⟩

/-- If `e` is an `r`-element edge with `(e ∩ F).card = r - 1`, then `e \ F` has cardinality `1`. -/
theorem card_sdiff_eq_one_of_card_inter_eq_sub_one [DecidableEq V]
    {e F : Finset V} (hr : 1 ≤ r) (he : e.card = r) (hinter : (e ∩ F).card = r - 1) :
    (e \ F).card = 1 := by
  have hadd : (e \ F).card + (e ∩ F).card = e.card := card_sdiff_add_card_inter e F
  omega

/-- The unique vertex of `e \ F` when `(e \ F).card = 1`. -/
def uniqueUnfrozen [DecidableEq V] (e F : Finset V) (h1 : (e \ F).card = 1) : V :=
  Finset.choose (· ∈ e \ F) (e \ F) (by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    refine ⟨v, ⟨by rw [hv]; exact mem_singleton_self v, by rw [hv]; exact mem_singleton_self v⟩, ?_⟩
    intro u hu
    rw [hv, mem_singleton] at hu
    exact hu.1)

/-- `uniqueUnfrozen e F h1` belongs to `e \ F`. -/
theorem uniqueUnfrozen_mem_sdiff [DecidableEq V] (e F : Finset V) (h1 : (e \ F).card = 1) :
    uniqueUnfrozen e F h1 ∈ e \ F :=
  Finset.choose_mem (· ∈ e \ F) (e \ F) _

/-- `uniqueUnfrozen e F h1` belongs to `e`. -/
theorem uniqueUnfrozen_mem_edge [DecidableEq V] (e F : Finset V) (h1 : (e \ F).card = 1) :
    uniqueUnfrozen e F h1 ∈ e :=
  (mem_sdiff.mp (uniqueUnfrozen_mem_sdiff e F h1)).1

/-- `uniqueUnfrozen e F h1` does not belong to `F`. -/
theorem uniqueUnfrozen_notMem [DecidableEq V] (e F : Finset V) (h1 : (e \ F).card = 1) :
    uniqueUnfrozen e F h1 ∉ F :=
  (mem_sdiff.mp (uniqueUnfrozen_mem_sdiff e F h1)).2

/-- Every vertex of `e` other than `uniqueUnfrozen e F h1` lies in `F`. -/
theorem mem_of_mem_edge_of_ne_uniqueUnfrozen [DecidableEq V] {e F : Finset V}
    (h1 : (e \ F).card = 1) {u : V} (hu : u ∈ e) (hne : u ≠ uniqueUnfrozen e F h1) : u ∈ F := by
  by_contra huF
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
  have huw : u = w := mem_singleton.mp (hw ▸ mem_sdiff.mpr ⟨hu, huF⟩)
  have hvw : uniqueUnfrozen e F h1 = w :=
    mem_singleton.mp (hw ▸ uniqueUnfrozen_mem_sdiff e F h1)
  exact hne (huw.trans hvw.symm)

/-- The polynomial-factor-ignoring `O*` asymptotic relation (`main.tex:108`, Fomin–Kratsch 2010):
`f = O*(g)` holds if there exists `d : ℕ` with `f n = O(n^d * g n)` as `n → ∞`. -/
def IsOStar (f g : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, f =O[atTop] fun n ↦ (n : ℝ) ^ d * g n

/-- Characterization of `IsOStar`. -/
theorem isOStar_iff {f g : ℕ → ℝ} :
    IsOStar f g ↔ ∃ d : ℕ, f =O[atTop] fun n ↦ (n : ℝ) ^ d * g n := by
  rfl

end BasicDefs

section ExtendByConst

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Construct an `r`-coloring from a subset `F`, a map `f : F → Fin r`, and a default color `i` on
`V \ F`. -/
def extendByConst (F : Finset V) (f : F → Fin r) (i : Fin r) : V → Fin r :=
  fun v ↦ if hv : v ∈ F then f ⟨v, hv⟩ else i

/-- `extendByConst` agrees with `f` on `F`. -/
@[simp]
theorem extendByConst_of_mem {F : Finset V} {f : F → Fin r} {i : Fin r} {v : V} (hv : v ∈ F) :
    extendByConst F f i v = f ⟨v, hv⟩ := by
  simp [extendByConst, hv]

/-- `extendByConst` equals `i` outside `F`. -/
@[simp]
theorem extendByConst_of_notMem {F : Finset V} {f : F → Fin r} {i : Fin r} {v : V} (hv : v ∉ F) :
    extendByConst F f i v = i := by
  simp [extendByConst, hv]

end ExtendByConst

section InitialCandidatePairs

/-- The finite set of all initial candidate pairs `(c, F)` on vertex set `V` with `r` colors. -/
noncomputable def initialCandidatePairs (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    Finset ((V → Fin r) × Finset V) :=
  @Finset.filter ((V → Fin r) × Finset V)
    (fun p ↦ IsInitialCandidatePair p.1 p.2) (Classical.decPred _) Finset.univ

section InitialCandidatePairLemmas

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership characterization for `initialCandidatePairs`. -/
theorem mem_initialCandidatePairs {c : V → Fin r} {F : Finset V} :
    (c, F) ∈ initialCandidatePairs V r ↔ IsInitialCandidatePair c F := by
  classical
  simp [initialCandidatePairs]

/-- Exact cardinality of initial candidate pairs for a fixed `r`-element subset `F` when `r < |V|`:
there are `r! * r` colorings (bijections `F ≃ Fin r` paired with a uniform color outside `F`). -/
private theorem card_initialColorings_fixed_of_lt {F : Finset V} (hF : F.card = r)
    (hlt : r < Fintype.card V) :
    (@Finset.filter (V → Fin r) (fun c ↦ IsInitialCandidatePair c F)
      (Classical.decPred _) Finset.univ).card = r.factorial * r := by
  classical
  have hne : (Finset.univ \ F).Nonempty := by
    rw [← card_pos, card_sdiff, inter_univ, card_univ]
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  have hv₀F : v₀ ∉ F := (Finset.mem_sdiff.mp hv₀).2
  have eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
  let Φ : (F ≃ Fin r) × Fin r → V → Fin r :=
    fun p ↦ extendByConst F p.1 p.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ heq
    have hi : i₁ = i₂ := by
      have h := congrFun heq v₀
      dsimp only [Φ] at h
      simpa only [extendByConst_of_notMem hv₀F] using h
    have he : e₁ = e₂ := by
      apply Equiv.ext
      rintro ⟨v, hv⟩
      have h := congrFun heq v
      dsimp only [Φ] at h
      simpa only [extendByConst_of_mem hv] using h
    exact Prod.ext he hi
  have hΦ_img : Finset.univ.image Φ =
      Finset.filter (fun c ↦ IsInitialCandidatePair c F) Finset.univ := by
    ext c
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨e, i⟩, rfl⟩
      refine ⟨fun j ↦ ⟨(e.symm j).1, (e.symm j).2, ?_⟩, hF,
        ⟨i, fun v hv ↦ extendByConst_of_notMem hv⟩⟩
      dsimp only [Φ]
      rw [extendByConst_of_mem (e.symm j).2]
      exact e.apply_symm_apply j
    · rintro ⟨hcand, -, ⟨i, hi⟩⟩
      have hinj : Function.Injective (fun x : F ↦ c x.1) := by
        intro x y hxy
        exact Subtype.ext ((isRainbowEdge_iff_injOn hF).mp hcand x.2 y.2 hxy)
      have hsurj : Function.Surjective (fun x : F ↦ c x.1) := by
        intro j
        obtain ⟨v, hv, hcv⟩ := hcand j
        exact ⟨⟨v, hv⟩, hcv⟩
      let e : F ≃ Fin r := Equiv.ofBijective (fun x : F ↦ c x.1) ⟨hinj, hsurj⟩
      refine ⟨⟨e, i⟩, ?_⟩
      ext v
      dsimp only [Φ]
      by_cases hv : v ∈ F
      · rw [extendByConst_of_mem hv]
        rfl
      · rw [extendByConst_of_notMem hv, hi v hv]
  rw [← hΦ_img, card_image_of_injective _ hΦ_inj, card_univ, Fintype.card_prod,
    Fintype.card_equiv eF, Fintype.card_coe, hF, Fintype.card_fin]

/-- Exact cardinality of initial candidate pairs for a fixed `r`-element subset `F` when
`Fintype.card V = r`: every vertex lies in `F`, so there are `r!` bijective colorings. -/
private theorem card_initialColorings_fixed_of_eq {F : Finset V} (hF : F.card = r)
    (heq : Fintype.card V = r) (hr : 1 ≤ r) :
    (@Finset.filter (V → Fin r) (fun c ↦ IsInitialCandidatePair c F)
      (Classical.decPred _) Finset.univ).card = r.factorial := by
  classical
  have hFuniv : F = Finset.univ := eq_univ_of_card F (by omega)
  have eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
  let i₀ : Fin r := ⟨0, by omega⟩
  let Φ : (F ≃ Fin r) → V → Fin r := fun e ↦ extendByConst F e i₀
  have hΦ_inj : Function.Injective Φ := by
    intro e₁ e₂ h
    apply Equiv.ext
    rintro ⟨v, hv⟩
    have hv' := congrFun h v
    dsimp only [Φ] at hv'
    simpa only [extendByConst_of_mem hv] using hv'
  have hΦ_img : Finset.univ.image Φ =
      Finset.filter (fun c ↦ IsInitialCandidatePair c F) Finset.univ := by
    ext c
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨e, rfl⟩
      refine ⟨fun j ↦ ⟨(e.symm j).1, (e.symm j).2, ?_⟩, hF,
        ⟨i₀, fun v hv ↦ extendByConst_of_notMem hv⟩⟩
      dsimp only [Φ]
      rw [extendByConst_of_mem (e.symm j).2]
      exact e.apply_symm_apply j
    · rintro ⟨hcand, -, -⟩
      have hinj : Function.Injective (fun x : F ↦ c x.1) := by
        intro x y hxy
        exact Subtype.ext ((isRainbowEdge_iff_injOn hF).mp hcand x.2 y.2 hxy)
      have hsurj : Function.Surjective (fun x : F ↦ c x.1) := by
        intro j
        obtain ⟨v, hv, hcv⟩ := hcand j
        exact ⟨⟨v, hv⟩, hcv⟩
      let e : F ≃ Fin r := Equiv.ofBijective (fun x : F ↦ c x.1) ⟨hinj, hsurj⟩
      refine ⟨e, ?_⟩
      ext v
      have hv : v ∈ F := hFuniv ▸ mem_univ v
      dsimp only [Φ]
      rw [extendByConst_of_mem hv]
      rfl
  rw [← hΦ_img, card_image_of_injective _ hΦ_inj, card_univ,
    Fintype.card_equiv eF, Fintype.card_coe, hF]

/-- Exact cardinality of `initialCandidatePairs V r` when `r < Fintype.card V`:
`#(initialCandidatePairs V r) = (Fintype.card V).choose r * r! * r`. -/
theorem card_initialCandidatePairs_of_lt (hlt : r < Fintype.card V) :
    (initialCandidatePairs V r).card = (Fintype.card V).choose r * (r.factorial * r) := by
  classical
  have hpart : (initialCandidatePairs V r).card =
      ∑ F ∈ (Finset.univ : Finset V).powersetCard r,
        (Finset.filter (fun c : V → Fin r ↦ IsInitialCandidatePair c F) Finset.univ).card := by
    rw [initialCandidatePairs, card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.snd) (t := (Finset.univ : Finset V).powersetCard r)]
    · refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [← card_eq_sum_ones]
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        exact ⟨(c, F), by simp [hc], rfl⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact mem_powersetCard.mpr ⟨subset_univ _, hp.2.1⟩
  rw [hpart]
  calc ∑ F ∈ (Finset.univ : Finset V).powersetCard r,
          (Finset.filter (fun c : V → Fin r ↦ IsInitialCandidatePair c F) Finset.univ).card
      = ∑ _F ∈ (Finset.univ : Finset V).powersetCard r, (r.factorial * r) := by
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        exact card_initialColorings_fixed_of_lt (mem_powersetCard.mp hF).2 hlt
    _ = (Fintype.card V).choose r * (r.factorial * r) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

/-- Exact cardinality of `initialCandidatePairs V r` when `Fintype.card V = r` and `1 ≤ r`:
`#(initialCandidatePairs V r) = r!`. -/
theorem card_initialCandidatePairs_of_eq (heq : Fintype.card V = r) (hr : 1 ≤ r) :
    (initialCandidatePairs V r).card = r.factorial := by
  classical
  have hFuniv : (Finset.univ : Finset V).powersetCard r = {Finset.univ} := by
    ext F
    simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ eq_univ_of_card F (by omega), fun h ↦ h ▸ by simp [heq]⟩
  have hpart : (initialCandidatePairs V r).card =
      ∑ F ∈ (Finset.univ : Finset V).powersetCard r,
        (Finset.filter (fun c : V → Fin r ↦ IsInitialCandidatePair c F) Finset.univ).card := by
    rw [initialCandidatePairs, card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := Prod.snd) (t := (Finset.univ : Finset V).powersetCard r)]
    · refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [← card_eq_sum_ones]
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        exact ⟨(c, F), by simp [hc], rfl⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact mem_powersetCard.mpr ⟨subset_univ _, hp.2.1⟩
  rw [hpart, hFuniv, Finset.sum_singleton]
  exact card_initialColorings_fixed_of_eq (by simp [heq]) heq hr

/-- Uniform upper bound on the number of initial candidate pairs:
`#(initialCandidatePairs V r) ≤ (Fintype.card V).choose r * (r! * r)`. -/
theorem card_initialCandidatePairs_le (hr : 1 ≤ r) :
    (initialCandidatePairs V r).card ≤ (Fintype.card V).choose r * (r.factorial * r) := by
  rcases lt_trichotomy r (Fintype.card V) with hlt | heq | hgt
  · exact (card_initialCandidatePairs_of_lt hlt).le
  · rw [card_initialCandidatePairs_of_eq heq.symm hr, heq.symm, Nat.choose_self, one_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have hempty : initialCandidatePairs V r = ∅ := by
      ext ⟨c, F⟩
      simp only [mem_initialCandidatePairs, notMem_empty, iff_false]
      intro h
      have hle : F.card ≤ Fintype.card V := card_le_univ F
      have hcard : F.card = r := h.2.1
      omega
    rw [hempty, card_empty]
    exact Nat.zero_le _

end InitialCandidatePairLemmas

/-- Symmetry-reduced canonical initial candidate pairs: fixing one canonical bijection
`F ≃ Fin r` per `r`-subset `F` yields at most `(Fintype.card V).choose r * r` initial candidate
pairs (matching the symmetry-reduced count `C(n, r) * r` mentioned in `main.tex:234`). -/
noncomputable def canonInitialCandidatePairs (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :
    Finset ((V → Fin r) × Finset V) :=
  ((Finset.univ : Finset V).powersetCard r).biUnion fun F ↦
    if hF : F.card = r then
      let eF : F ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF])
      Finset.univ.image fun i : Fin r ↦ (extendByConst F eF i, F)
    else ∅

section CanonInitialCandidatePairLemmas

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership criterion for `canonInitialCandidatePairs`: any `r`-element subset `F` with its
canonical bijection `F ≃ Fin r` extended by a constant color `i` belongs to
`canonInitialCandidatePairs V r`. -/
theorem mem_canonInitialCandidatePairs_of_extend {F : Finset V} (hF : F.card = r) (i : Fin r) :
    (extendByConst F (Fintype.equivFinOfCardEq (by simp [hF])) i, F) ∈
      canonInitialCandidatePairs V r := by
  rw [canonInitialCandidatePairs, mem_biUnion]
  refine ⟨F, mem_powersetCard.mpr ⟨subset_univ _, hF⟩, ?_⟩
  simp only [hF, ↓reduceDIte]
  exact mem_image_of_mem _ (mem_univ i)

/-- Every pair in `canonInitialCandidatePairs V r` is an initial candidate pair. -/
theorem isInitialCandidatePair_of_mem_canon {c : V → Fin r} {F : Finset V}
    (h : (c, F) ∈ canonInitialCandidatePairs V r) : IsInitialCandidatePair c F := by
  rw [canonInitialCandidatePairs, mem_biUnion] at h
  obtain ⟨F', -, hmem⟩ := h
  split_ifs at hmem with hF'
  · rw [mem_image] at hmem
    obtain ⟨i, -, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    let eF : F' ≃ Fin r := Fintype.equivFinOfCardEq (by simp [hF'])
    refine ⟨fun j ↦ ⟨(eF.symm j).1, (eF.symm j).2, ?_⟩, hF',
      ⟨i, fun v hv ↦ extendByConst_of_notMem hv⟩⟩
    rw [extendByConst_of_mem (eF.symm j).2]
    exact eF.apply_symm_apply j
  · simp at hmem

/-- Cardinality upper bound for `canonInitialCandidatePairs`: at most `C(n, r) * r`. -/
theorem card_canonInitialCandidatePairs_le :
    (canonInitialCandidatePairs V r).card ≤ (Fintype.card V).choose r * r := by
  classical
  calc (canonInitialCandidatePairs V r).card
      ≤ ∑ F ∈ (Finset.univ : Finset V).powersetCard r,
          (if hF : F.card = r then
            (Finset.univ.image fun i : Fin r ↦
              (extendByConst F (Fintype.equivFinOfCardEq (by simp [hF])) i, F)).card
          else 0) := by
        refine (card_biUnion_le).trans (Finset.sum_le_sum fun F _ ↦ ?_)
        split_ifs <;> simp
    _ ≤ ∑ _F ∈ (Finset.univ : Finset V).powersetCard r, r := by
        refine Finset.sum_le_sum fun F _ ↦ ?_
        split_ifs
        · exact card_image_le.trans (by simp)
        · exact Nat.zero_le r
    _ = (Fintype.card V).choose r * r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

end CanonInitialCandidatePairLemmas

end InitialCandidatePairs

end Papers.arxiv_2104_02103
