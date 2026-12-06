module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and General Properties for Sum Graph Labelings

Formalization of Section 2 (Preliminaries) and basic definitions/relations of Section 7 of
Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `inducedSumGraph`, `IsPositiveLabels`, `labelRange`, `addIsolated`
- `IsSumGraph`, `IsIntegralSumGraph`, `IsSumLabelingWith`, `IsIntegralSumLabelingWith`,
  `IsSumLabeling`, `IsIntegralSumLabeling`
- `sumNumber` ($\sigma$), `integralSumNumber` ($\zeta$), `spum`, `ispum`,
  `sumDiameter` ($\mathrm{sd}$), `integralSumDiameter` ($\mathrm{isd}$)
- `sumNumber_le_card_edgeFinset` (Harary's finiteness bound $\sigma(G) \le |E(G)|$)
- `integralSumNumber_le_sumNumber`, `sumDiameter_le_spum`, `integralSumDiameter_le_ispum`,
  `integralSumDiameter_le_sumDiameter` (Proposition 7.2)
- `vertexLabels`, `filter_ge_min_vertexLabel`, `min_label_eq_min_vertexLabel` (Remarks 2.4, 7.6)
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Induced Sum Graphs, Label Ranges, and Graph Invariants -/

/-- The induced sum graph of a finite set of integers `L : Finset ℤ`: distinct vertices `u ≠ v`
in `L` are adjacent iff `(u : ℤ) + v ∈ L`. -/
def inducedSumGraph (L : Finset ℤ) : SimpleGraph L where
  Adj u v := (u : ℤ) ≠ v ∧ (u : ℤ) + v ∈ L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `inducedSumGraph`. -/
lemma inducedSumGraph_def (L : Finset ℤ) :
    (inducedSumGraph L).Adj = fun (u v : L) ↦ (u : ℤ) ≠ v ∧ (u : ℤ) + v ∈ L := rfl

@[simp]
lemma inducedSumGraph_adj {L : Finset ℤ} {u v : L} :
    (inducedSumGraph L).Adj u v ↔ (u : ℤ) ≠ v ∧ (u : ℤ) + v ∈ L := Iff.rfl

/-- Decidability of adjacency in `inducedSumGraph L`. -/
instance instDecidableRelInducedSumGraphAdj (L : Finset ℤ) :
    DecidableRel (inducedSumGraph L).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u : ℤ) ≠ v ∧ (u : ℤ) + v ∈ L))

/-- Positivity predicate for sum graph labelings: all labels lie in `ℤ_+`. -/
def IsPositiveLabels (L : Finset ℤ) : Prop := ∀ x ∈ L, 0 < x

/-- Definitional unfolding of `IsPositiveLabels`. -/
lemma isPositiveLabels_def (L : Finset ℤ) :
    IsPositiveLabels L = ∀ x ∈ L, 0 < x := rfl

@[simp]
lemma isPositiveLabels_empty : IsPositiveLabels ∅ := fun _ h ↦ (Finset.notMem_empty _ h).elim

/-- The span `range(L) = max L - min L` of a finite integer set `L` (defined as `0` if empty). -/
def labelRange (L : Finset ℤ) : ℕ :=
  if h : L.Nonempty then (L.max' h - L.min' h).toNat else 0

/-- Definitional unfolding of `labelRange`. -/
lemma labelRange_def (L : Finset ℤ) :
    labelRange L = if h : L.Nonempty then (L.max' h - L.min' h).toNat else 0 := rfl

@[simp]
lemma labelRange_empty : labelRange ∅ = 0 := by simp [labelRange_def]

lemma labelRange_of_nonempty {L : Finset ℤ} (hL : L.Nonempty) :
    labelRange L = (L.max' hL - L.min' hL).toNat := by
  simp [labelRange_def, hL]

lemma intCast_labelRange {L : Finset ℤ} (hL : L.Nonempty) :
    (labelRange L : ℤ) = L.max' hL - L.min' hL := by
  rw [labelRange_of_nonempty hL, Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (L.min'_le _ (L.max'_mem hL))

lemma labelRange_eq_of_bounds {L : Finset ℤ} (hL : L.Nonempty) {a b : ℤ}
    (ha : a ∈ L) (hal : ∀ x ∈ L, a ≤ x) (hb : b ∈ L) (hbu : ∀ x ∈ L, x ≤ b) :
    (labelRange L : ℤ) = b - a := by
  rw [intCast_labelRange hL]
  have hmin : L.min' hL = a := le_antisymm (L.min'_le a ha) (Finset.le_min' L hL a hal)
  have hmax : L.max' hL = b := le_antisymm (Finset.max'_le L hL b hbu) (L.le_max' b hb)
  rw [hmin, hmax]

lemma labelRange_le_of_subset_Icc {L : Finset ℤ} (hL : L.Nonempty) {a b : ℤ}
    (hsub : ∀ x ∈ L, a ≤ x ∧ x ≤ b) : (labelRange L : ℤ) ≤ b - a := by
  rw [intCast_labelRange hL]
  have h1 : a ≤ L.min' hL := Finset.le_min' L hL a fun x hx ↦ (hsub x hx).1
  have h2 : L.max' hL ≤ b := Finset.max'_le L hL b fun x hx ↦ (hsub x hx).2
  linarith

lemma card_le_labelRange_add_one (L : Finset ℤ) (hL : L.Nonempty) :
    L.card ≤ labelRange L + 1 := by
  have hsub : L ⊆ Finset.Icc (L.min' hL) (L.max' hL) :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨L.min'_le x hx, L.le_max' x hx⟩
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have hmin_le : L.min' hL ≤ L.max' hL := L.min'_le _ (L.max'_mem hL)
  have hcast : ((L.max' hL + 1 - L.min' hL).toNat : ℤ) = L.max' hL + 1 - L.min' hL :=
    Int.toNat_of_nonneg (by omega)
  have hr : (labelRange L : ℤ) = L.max' hL - L.min' hL := intCast_labelRange hL
  omega

lemma labelRange_mono {L₁ L₂ : Finset ℤ} (h₁ : L₁.Nonempty) (hsub : L₁ ⊆ L₂) :
    labelRange L₁ ≤ labelRange L₂ := by
  have h₂ : L₂.Nonempty := h₁.mono hsub
  zify
  rw [intCast_labelRange h₁, intCast_labelRange h₂]
  have hmin : L₂.min' h₂ ≤ L₁.min' h₁ := Finset.min'_le L₂ _ (hsub (L₁.min'_mem h₁))
  have hmax : L₁.max' h₁ ≤ L₂.max' h₂ := Finset.le_max' L₂ _ (hsub (L₁.max'_mem h₁))
  linarith

lemma labelRange_translate (L : Finset ℤ) (c : ℤ) :
    labelRange (L.image (· + c)) = labelRange L := by
  by_cases hL : L.Nonempty
  · have hLc : (L.image (· + c)).Nonempty := hL.image _
    zify
    rw [intCast_labelRange hL, intCast_labelRange hLc]
    have hmin : (L.image (· + c)).min' hLc = L.min' hL + c := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (L.min'_mem hL))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := L.min'_le x hx
        linarith
    have hmax : (L.image (· + c)).max' hLc = L.max' hL + c := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := L.le_max' x hx
        linarith
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (· + c) (L.max'_mem hL))
    rw [hmin, hmax]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

lemma labelRange_neg (L : Finset ℤ) :
    labelRange (L.image (-·)) = labelRange L := by
  by_cases hL : L.Nonempty
  · have hLn : (L.image (-·)).Nonempty := hL.image _
    zify
    rw [intCast_labelRange hL, intCast_labelRange hLn]
    have hmin : (L.image (-·)).min' hLn = -(L.max' hL) := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (L.max'_mem hL))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact neg_le_neg (L.le_max' x hx)
    have hmax : (L.image (-·)).max' hLn = -(L.min' hL) := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact neg_le_neg (L.min'_le x hx)
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (-·) (L.min'_mem hL))
    rw [hmin, hmax]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

lemma labelRange_mul {L : Finset ℤ} {c : ℤ} (hc : 0 < c) :
    labelRange (L.image (c * ·)) = c.toNat * labelRange L := by
  by_cases hL : L.Nonempty
  · have hLm : (L.image (c * ·)).Nonempty := hL.image _
    zify
    rw [intCast_labelRange hLm, intCast_labelRange hL, Int.toNat_of_nonneg hc.le]
    have hmin : (L.image (c * ·)).min' hLm = c * L.min' hL := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (L.min'_mem hL))
      · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact mul_le_mul_of_nonneg_left (L.min'_le x hx) hc.le
    have hmax : (L.image (c * ·)).max' hLm = c * L.max' hL := by
      refine le_antisymm ?_ ?_
      · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact mul_le_mul_of_nonneg_left (L.le_max' x hx) hc.le
      · exact Finset.le_max' _ _ (Finset.mem_image_of_mem (c * ·) (L.max'_mem hL))
    rw [hmin, hmax]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hL; subst hL; simp

/-- The graph obtained from `G` by adding `k` isolated vertices: `G ⊕g (⊥ : SimpleGraph (Fin k))`.
-/
abbrev addIsolated {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) :=
  G ⊕g (⊥ : SimpleGraph (Fin k))

lemma addIsolated_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    addIsolated G k = G ⊕g (⊥ : SimpleGraph (Fin k)) := rfl

lemma addIsolated_adj_inl_inl {V : Type*} {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (addIsolated G k).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v :=
  SimpleGraph.sum_adj_inl

lemma addIsolated_adj_inl_inr {V : Type*} {G : SimpleGraph V} {k : ℕ} {u : V} {i : Fin k} :
    ¬ (addIsolated G k).Adj (Sum.inl u) (Sum.inr i) :=
  SimpleGraph.not_adj_sum_inl_inr u i

lemma addIsolated_adj_inr_inl {V : Type*} {G : SimpleGraph V} {k : ℕ} {i : Fin k} {v : V} :
    ¬ (addIsolated G k).Adj (Sum.inr i) (Sum.inl v) := by
  simp [addIsolated_def, SimpleGraph.sum_adj]

lemma addIsolated_adj_inr_inr {V : Type*} {G : SimpleGraph V} {k : ℕ} {i j : Fin k} :
    ¬ (addIsolated G k).Adj (Sum.inr i) (Sum.inr j) := by
  simp [addIsolated_def]

/-- `G` is an integral sum graph if it is isomorphic to `inducedSumGraph L` for some
`L : Finset ℤ`. -/
def IsIntegralSumGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : Finset ℤ, Nonempty (G ≃g inducedSumGraph L)

/-- `G` is a sum graph if it is isomorphic to `inducedSumGraph L` for some positive
`L : Finset ℤ`. -/
def IsSumGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : Finset ℤ, IsPositiveLabels L ∧ Nonempty (G ≃g inducedSumGraph L)

/-- `L` is a positive sum labeling of `G` with `k` additional isolated vertices. -/
def IsSumLabelingWith {V : Type*} (G : SimpleGraph V) (k : ℕ) (L : Finset ℤ) : Prop :=
  IsPositiveLabels L ∧ Nonempty (addIsolated G k ≃g inducedSumGraph L)

/-- `L` is an integral sum labeling of `G` with `k` additional isolated vertices. -/
def IsIntegralSumLabelingWith {V : Type*} (G : SimpleGraph V) (k : ℕ) (L : Finset ℤ) : Prop :=
  Nonempty (addIsolated G k ≃g inducedSumGraph L)

/-- `L` is a positive sum labeling of `G` with some number of additional isolated vertices. -/
def IsSumLabeling {V : Type*} (G : SimpleGraph V) (L : Finset ℤ) : Prop :=
  IsPositiveLabels L ∧ ∃ k : ℕ, Nonempty (addIsolated G k ≃g inducedSumGraph L)

/-- `L` is an integral sum labeling of `G` with some number of additional isolated vertices. -/
def IsIntegralSumLabeling {V : Type*} (G : SimpleGraph V) (L : Finset ℤ) : Prop :=
  ∃ k : ℕ, Nonempty (addIsolated G k ≃g inducedSumGraph L)

/-- The sum number $\sigma(G)$: minimum number of isolated vertices needed for a sum graph. -/
noncomputable def sumNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L}

/-- The integral sum number $\zeta(G)$: minimum isolated vertices for an integral sum graph. -/
noncomputable def integralSumNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabelingWith G k L}

/-- The spum of `G`: minimum `labelRange L` among positive sum labelings adding `sumNumber G`
isolated vertices. -/
noncomputable def spum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G (sumNumber G) L ∧ labelRange L = r}

/-- The integral spum of `G`: minimum `labelRange L` among integral sum labelings adding
`integralSumNumber G` isolated vertices. -/
noncomputable def ispum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ,
    IsIntegralSumLabelingWith G (integralSumNumber G) L ∧ labelRange L = r}

/-- The sum-diameter $\mathrm{sd}(G)$: minimum `labelRange L` among positive sum labelings adding
any number of isolated vertices. -/
noncomputable def sumDiameter {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ, IsSumLabeling G L ∧ labelRange L = r}

/-- The integral sum-diameter $\mathrm{isd}(G)$: minimum `labelRange L` among integral sum
labelings adding any number of isolated vertices. -/
noncomputable def integralSumDiameter {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabeling G L ∧ labelRange L = r}

/-! ### 2. Scaling, Negation, Max-Label Isolation, and Isomorphism Invariance -/

lemma inducedSumGraph_image_mul_iso {L : Finset ℤ} {c : ℤ} (hc : c ≠ 0) :
    Nonempty (inducedSumGraph L ≃g inducedSumGraph (L.image (c * ·))) := by
  refine ⟨⟨{
    toFun := fun x ↦ ⟨c * x.1, Finset.mem_image_of_mem _ x.2⟩
    invFun := fun y ↦ ⟨y.1 / c, by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
      rwa [← hxy, Int.mul_ediv_cancel_left x hc]⟩
    left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Int.mul_ediv_cancel_left x hc)
    right_inv := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp hy
      exact Subtype.ext (by dsimp; rw [← hxy, Int.mul_ediv_cancel_left x hc])
  }, ?_⟩⟩
  intro ⟨u, _⟩ ⟨v, _⟩
  simp only [inducedSumGraph_adj, Equiv.coe_fn_mk, ne_eq, mul_eq_mul_left_iff, hc, or_false]
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    obtain ⟨w, hw, hwEq⟩ := Finset.mem_image.mp hmem
    have : c * (u + v) = c * w := by linarith
    exact (mul_left_cancel₀ hc this) ▸ hw
  · rintro ⟨hne, hmem⟩
    refine ⟨hne, ?_⟩
    rw [← mul_add]
    exact Finset.mem_image_of_mem _ hmem

lemma isPositiveLabels_image_mul {L : Finset ℤ} (hp : IsPositiveLabels L) {c : ℤ} (hc : 0 < c) :
    IsPositiveLabels (L.image (c * ·)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mul_pos hc (hp x hx)

lemma inducedSumGraph_image_neg_iso (L : Finset ℤ) :
    Nonempty (inducedSumGraph L ≃g inducedSumGraph (L.image (-·))) := by
  have heq : L.image (-·) = L.image ((-1 : ℤ) * ·) := by ext x; simp
  rw [heq]
  exact inducedSumGraph_image_mul_iso (by omega)

lemma isSumLabelingWith_mul {V : Type*} {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (h : IsSumLabelingWith G k L) {c : ℤ} (hc : 0 < c) :
    IsSumLabelingWith G k (L.image (c * ·)) := by
  refine ⟨isPositiveLabels_image_mul h.1 hc, ?_⟩
  obtain ⟨e₁⟩ := h.2
  obtain ⟨e₂⟩ := inducedSumGraph_image_mul_iso (L := L) hc.ne'
  exact ⟨e₁.trans e₂⟩

lemma isIntegralSumLabelingWith_neg {V : Type*} {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (h : IsIntegralSumLabelingWith G k L) :
    IsIntegralSumLabelingWith G k (L.image (-·)) := by
  obtain ⟨e₁⟩ := h
  obtain ⟨e₂⟩ := inducedSumGraph_image_neg_iso L
  exact ⟨e₁.trans e₂⟩

lemma isIsolated_max_inducedSumGraph {L : Finset ℤ} (hL : L.Nonempty)
    (hp : IsPositiveLabels L) :
    (inducedSumGraph L).IsIsolated ⟨L.max' hL, Finset.max'_mem L hL⟩ := by
  intro ⟨y, hy⟩ hadj
  have hsum : L.max' hL + y ∈ L := hadj.2
  have hle : L.max' hL + y ≤ L.max' hL := Finset.le_max' L _ hsum
  have hy_pos : 0 < y := hp y hy
  linarith

lemma not_isIsolated_zero_of_exists_ne {L : Finset ℤ} (hz : (0 : ℤ) ∈ L)
    (hne : ∃ y ∈ L, y ≠ 0) :
    ¬ ∃ x : L, (inducedSumGraph L).IsIsolated x := by
  rintro ⟨⟨x, hx⟩, hx_isol⟩
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨y, hy, hy0⟩ := hne
    exact hx_isol ⟨y, hy⟩ ⟨Ne.symm hy0, by simpa using hy⟩
  · exact hx_isol ⟨0, hz⟩ ⟨hx0, by simpa using hx⟩

/-- Graph isomorphism on `addIsolated` induced by a graph isomorphism `G ≃g H`. -/
def addIsolatedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : addIsolated G k ≃g addIsolated H k where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin k))
  map_rel_iff' := by
    rintro (u | i) (v | j) <;> simp [addIsolated, e.map_adj_iff]

lemma sumNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    sumNumber G = sumNumber H := by
  have h : {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L} =
      {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith H k L} := by
    ext k; constructor <;> rintro ⟨L, hp, ⟨f⟩⟩ <;> refine ⟨L, hp, ⟨?_⟩⟩
    · exact (addIsolatedIso e.symm k).trans f
    · exact (addIsolatedIso e k).trans f
  simp only [sumNumber, h]

lemma integralSumNumber_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : integralSumNumber G = integralSumNumber H := by
  have h : {k : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabelingWith G k L} =
      {k : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabelingWith H k L} := by
    ext k; constructor <;> rintro ⟨L, ⟨f⟩⟩ <;> refine ⟨L, ⟨?_⟩⟩
    · exact (addIsolatedIso e.symm k).trans f
    · exact (addIsolatedIso e k).trans f
  simp only [integralSumNumber, h]

lemma spum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    spum G = spum H := by
  have h : {r : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G (sumNumber G) L ∧ labelRange L = r} =
      {r : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith H (sumNumber H) L ∧ labelRange L = r} := by
    ext r; rw [sumNumber_eq_of_iso e]
    constructor <;> rintro ⟨L, ⟨hp, ⟨f⟩⟩, hr⟩ <;> refine ⟨L, ⟨hp, ⟨?_⟩⟩, hr⟩
    · exact (addIsolatedIso e.symm (sumNumber H)).trans f
    · exact (addIsolatedIso e (sumNumber H)).trans f
  simp only [spum, h]

lemma ispum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ispum G = ispum H := by
  have h : {r : ℕ | ∃ L : Finset ℤ,
      IsIntegralSumLabelingWith G (integralSumNumber G) L ∧ labelRange L = r} =
      {r : ℕ | ∃ L : Finset ℤ,
        IsIntegralSumLabelingWith H (integralSumNumber H) L ∧ labelRange L = r} := by
    ext r; rw [integralSumNumber_eq_of_iso e]
    constructor <;> rintro ⟨L, ⟨f⟩, hr⟩ <;> refine ⟨L, ⟨?_⟩, hr⟩
    · exact (addIsolatedIso e.symm (integralSumNumber H)).trans f
    · exact (addIsolatedIso e (integralSumNumber H)).trans f
  simp only [ispum, h]

lemma sumDiameter_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    sumDiameter G = sumDiameter H := by
  have h : {r : ℕ | ∃ L : Finset ℤ, IsSumLabeling G L ∧ labelRange L = r} =
      {r : ℕ | ∃ L : Finset ℤ, IsSumLabeling H L ∧ labelRange L = r} := by
    ext r
    constructor <;> rintro ⟨L, ⟨hp, k, ⟨f⟩⟩, hr⟩ <;> refine ⟨L, ⟨hp, k, ⟨?_⟩⟩, hr⟩
    · exact (addIsolatedIso e.symm k).trans f
    · exact (addIsolatedIso e k).trans f
  simp only [sumDiameter, h]

lemma integralSumDiameter_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : integralSumDiameter G = integralSumDiameter H := by
  have h : {r : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabeling G L ∧ labelRange L = r} =
      {r : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabeling H L ∧ labelRange L = r} := by
    ext r
    constructor <;> rintro ⟨L, ⟨k, ⟨f⟩⟩, hr⟩ <;> refine ⟨L, ⟨k, ⟨?_⟩⟩, hr⟩
    · exact (addIsolatedIso e.symm k).trans f
    · exact (addIsolatedIso e k).trans f
  simp only [integralSumDiameter, h]

/-! ### 3. Harary's Finiteness Bound and Basic Invariant Inequalities -/

private lemma four_pow_add_four_pow_inj {i j u v : ℕ} (hij : i < j) (huv : u < v)
    (heq : (4 : ℤ) ^ i + 4 ^ j = 4 ^ u + 4 ^ v) : i = u ∧ j = v := by
  wlog hiu : i ≤ u generalizing i j u v
  · exact (this huv hij heq.symm (le_of_not_ge hiu)).elim fun a b ↦ ⟨a.symm, b.symm⟩
  rcases eq_or_lt_of_le hiu with rfl | hlt
  · refine ⟨rfl, ?_⟩
    have hjv : (4 : ℤ) ^ j = 4 ^ v := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (4 : ℤ) ^ j < 4 ^ v := pow_lt_pow_right₀ (by decide) h
      omega
    · have : (4 : ℤ) ^ v < 4 ^ j := pow_lt_pow_right₀ (by decide) h
      omega
  · exfalso
    have h4i_pos : (0 : ℤ) < 4 ^ i := by positivity
    have h_dvd : (4 : ℤ) ^ (i + 1) ∣ 4 ^ u + 4 ^ v :=
      Int.dvd_add (pow_dvd_pow (4 : ℤ) hlt) (pow_dvd_pow (4 : ℤ) (Nat.lt_trans hlt huv))
    rw [← heq] at h_dvd
    have h4j_dvd : (4 : ℤ) ^ (i + 1) ∣ 4 ^ j := pow_dvd_pow (4 : ℤ) hij
    have h4i_dvd : (4 : ℤ) ^ (i + 1) ∣ 4 ^ i := (Int.dvd_add_left h4j_dvd).mp h_dvd
    have hle : (4 : ℤ) ^ (i + 1) ≤ 4 ^ i := Int.le_of_dvd h4i_pos h4i_dvd
    have hlt4 : (4 : ℤ) ^ i < 4 ^ (i + 1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self i)
    omega

private lemma base4_pair_sum_inj {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : (4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) = 4 ^ (c + 1) + 4 ^ (d + 1)) :
    s(a, b) = s(c, d) := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hcd with h2 | h2
  · obtain ⟨ha, hb⟩ := four_pow_add_four_pow_inj (Nat.add_lt_add_right h1 1)
      (Nat.add_lt_add_right h2 1) heq
    have hac : a = c := by omega
    have hbd : b = d := by omega
    rw [hac, hbd]
  · rw [add_comm ((4 : ℤ) ^ (c + 1))] at heq
    obtain ⟨ha, hb⟩ := four_pow_add_four_pow_inj (Nat.add_lt_add_right h1 1)
      (Nat.add_lt_add_right h2 1) heq
    have had : a = d := by omega
    have hbc : b = c := by omega
    rw [had, hbc, Sym2.eq_swap]
  · rw [add_comm ((4 : ℤ) ^ (a + 1))] at heq
    obtain ⟨hb, ha⟩ := four_pow_add_four_pow_inj (Nat.add_lt_add_right h1 1)
      (Nat.add_lt_add_right h2 1) heq
    have hbc : b = c := by omega
    have had : a = d := by omega
    rw [hbc, had, Sym2.eq_swap]
  · rw [add_comm ((4 : ℤ) ^ (a + 1)), add_comm ((4 : ℤ) ^ (c + 1))] at heq
    obtain ⟨hb, ha⟩ := four_pow_add_four_pow_inj (Nat.add_lt_add_right h1 1)
      (Nat.add_lt_add_right h2 1) heq
    have hbd : b = d := by omega
    have hac : a = c := by omega
    rw [hbd, hac]

private lemma four_pow_succ_mod4 (k : ℕ) : ((4 : ℤ) ^ (k + 1) + 1) % 4 = 1 := by
  rw [pow_succ']
  omega

private lemma four_pow_pair_mod4 (a b : ℕ) :
    ((4 : ℤ) ^ (a + 1) + 4 ^ (b + 1) + 2) % 4 = 2 := by
  rw [pow_succ', pow_succ']
  omega

/-- **Harary's finiteness bound**: every finite simple graph `G` admits a positive sum labeling with
at most `#G.edgeFinset` isolated vertices, so `sumNumber G ≤ G.edgeFinset.card`. -/
theorem exists_isSumLabelingWith_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ L : Finset ℤ, IsSumLabelingWith G G.edgeFinset.card L := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n := Fintype.card V
  let G' : SimpleGraph (Fin n) := G.map eV
  have hGG' : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        constructor
        · rintro ⟨_, a, b, hab, ha, hb⟩
          have hau : a = u := eV.injective ha
          have hbv : b = v := eV.injective hb
          subst hau; subst hbv; exact hab
        · intro h
          exact ⟨fun he ↦ G.ne_of_adj h (eV.injective he), u, v, h, rfl, rfl⟩ }
  let edgeList := G'.edgeFinset.equivFin
  let vLbl : Fin n → ℤ := fun i ↦ (4 : ℤ) ^ ((i : ℕ) + 1) + 1
  let eLblRaw : Sym2 (Fin n) → ℤ :=
    Sym2.lift ⟨fun i j ↦ (4 : ℤ) ^ ((i : ℕ) + 1) + 4 ^ ((j : ℕ) + 1) + 2,
      fun i j ↦ by ring⟩
  let eLbl : Fin G'.edgeFinset.card → ℤ := fun k ↦ eLblRaw (edgeList.symm k).1
  let L : Finset ℤ :=
    (Finset.univ.image vLbl) ∪ (Finset.univ.image eLbl)
  have hvLbl_inj : Function.Injective vLbl := by
    intro i j hij
    have hpow : (4 : ℤ) ^ ((i : ℕ) + 1) = 4 ^ ((j : ℕ) + 1) := by dsimp [vLbl] at hij; omega
    have hinj : (i : ℕ) + 1 = (j : ℕ) + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (4 : ℤ) ^ ((i : ℕ) + 1) < 4 ^ ((j : ℕ) + 1) := pow_lt_pow_right₀ (by decide) h
        omega
      · have : (4 : ℤ) ^ ((j : ℕ) + 1) < 4 ^ ((i : ℕ) + 1) := pow_lt_pow_right₀ (by decide) h
        omega
    exact Fin.ext (by omega)
  have heLblRaw_inj : ∀ e₁ e₂ : G'.edgeFinset,
      eLblRaw e₁.1 = eLblRaw e₂.1 → e₁ = e₂ := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    induction e₁ using Sym2.ind with
    | _ i j =>
      induction e₂ using Sym2.ind with
      | _ u v =>
        have hne1 : i ≠ j := G'.ne_of_adj (G'.mem_edgeFinset.mp he₁)
        have hne2 : u ≠ v := G'.ne_of_adj (G'.mem_edgeFinset.mp he₂)
        dsimp [eLblRaw] at hEq
        have hpow : (4 : ℤ) ^ ((i : ℕ) + 1) + 4 ^ ((j : ℕ) + 1) =
            4 ^ ((u : ℕ) + 1) + 4 ^ ((v : ℕ) + 1) := by omega
        have hs := base4_pair_sum_inj (Fin.val_ne_of_ne hne1) (Fin.val_ne_of_ne hne2) hpow
        have hs' : s(i, j) = s(u, v) := by
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Fin.ext h1, Fin.ext h2]
          · rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
        exact Subtype.ext hs'
  have heLbl_inj : Function.Injective eLbl := fun _ _ hEq ↦
    edgeList.symm.injective (heLblRaw_inj _ _ hEq)
  have heLbl_mod : ∀ k : Fin G'.edgeFinset.card, eLbl k % 4 = 2 := by
    intro k
    rcases hk : edgeList.symm k with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ u v =>
      dsimp [eLbl]
      rw [hk]
      exact four_pow_pair_mod4 u v
  have hvLbl_mod : ∀ i : Fin n, vLbl i % 4 = 1 := fun i ↦ four_pow_succ_mod4 i
  have hv_e_disj : ∀ i k, vLbl i ≠ eLbl k := by
    intro i k hEq
    have h1 := hvLbl_mod i
    have h2 := heLbl_mod k
    omega
  have hp : IsPositiveLabels L := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact add_pos (pow_pos (by decide : (0 : ℤ) < 4) ((i : ℕ) + 1)) (by decide)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      rcases hk : edgeList.symm k with ⟨e, _⟩
      induction e using Sym2.ind with
      | _ u v =>
        dsimp [eLbl]
        rw [hk]
        exact add_pos
          (add_pos (pow_pos (by decide : (0 : ℤ) < 4) ((u : ℕ) + 1))
            (pow_pos (by decide : (0 : ℤ) < 4) ((v : ℕ) + 1)))
          (by decide : (0 : ℤ) < 2)
  have hGcard : G.edgeFinset.card = G'.edgeFinset.card :=
    SimpleGraph.Iso.card_edgeFinset_eq hGG'
  let fFun : Fin n ⊕ Fin G'.edgeFinset.card → L := Sum.elim
    (fun i ↦ ⟨vLbl i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    (fun k ↦ ⟨eLbl k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩)
  have hf_inj : Function.Injective fFun := by
    rintro (i₁ | k₁) (i₂ | k₂) hEq
    · exact congrArg Sum.inl (hvLbl_inj (congrArg Subtype.val hEq))
    · exact (hv_e_disj i₁ k₂ (congrArg Subtype.val hEq)).elim
    · exact (hv_e_disj i₂ k₁ (congrArg Subtype.val hEq).symm).elim
    · exact congrArg Sum.inr (heLbl_inj (congrArg Subtype.val hEq))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Sum.inl i, rfl⟩
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Sum.inr k, rfl⟩
  let eqv := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  have heqv_inl : ∀ i, (eqv (Sum.inl i)).1 = vLbl i := fun _ ↦ rfl
  have heqv_inr : ∀ k, (eqv (Sum.inr k)).1 = eLbl k := fun _ ↦ rfl
  have hadj : ∀ x y : Fin n ⊕ Fin G'.edgeFinset.card,
      (inducedSumGraph L).Adj (eqv x) (eqv y) ↔ (addIsolated G' G'.edgeFinset.card).Adj x y := by
    rintro (i | k) (j | l)
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inl, SimpleGraph.sum_adj_inl]
      constructor
      · rintro ⟨hne, hmem⟩
        have hij : i ≠ j := fun h ↦ hne (congrArg vLbl h)
        rcases Finset.mem_union.mp hmem with hm | hm
        · obtain ⟨m, _, hmEq⟩ := Finset.mem_image.mp hm
          have hmod := congrArg (· % 4) hmEq
          rw [hvLbl_mod m, Int.add_emod, hvLbl_mod i, hvLbl_mod j] at hmod
          omega
        · obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp hm
          rcases hk : edgeList.symm k with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            have hne_uv : u ≠ v := G'.ne_of_adj (G'.mem_edgeFinset.mp he)
            have hkEq' : eLblRaw (edgeList.symm k).1 = vLbl i + vLbl j := hkEq
            rw [hk] at hkEq'
            have hpow : (4 : ℤ) ^ ((u : ℕ) + 1) + 4 ^ ((v : ℕ) + 1) =
                4 ^ ((i : ℕ) + 1) + 4 ^ ((j : ℕ) + 1) := by
              dsimp [eLblRaw, vLbl] at hkEq'; omega
            have hs := base4_pair_sum_inj (Fin.val_ne_of_ne hne_uv) (Fin.val_ne_of_ne hij) hpow
            have hs' : s(u, v) = s(i, j) := by
              rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Fin.ext h1, Fin.ext h2]
              · rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
            rw [← G'.mem_edgeSet, ← G'.mem_edgeFinset, ← hs']
            exact he
      · intro hadj'
        have hij : i ≠ j := G'.ne_of_adj hadj'
        refine ⟨fun h ↦ hij (hvLbl_inj h), Finset.mem_union_right _ (Finset.mem_image.mpr ?_)⟩
        refine ⟨edgeList ⟨s(i, j), G'.mem_edgeFinset.mpr hadj'⟩, Finset.mem_univ _, ?_⟩
        change eLblRaw (edgeList.symm (edgeList ⟨s(i, j), _⟩)).1 = vLbl i + vLbl j
        rw [edgeList.symm_apply_apply]
        dsimp [eLblRaw, vLbl]; ring
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inr]
      simp only [SimpleGraph.not_adj_sum_inl_inr, iff_false, not_and]
      intro _ hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨m, _, hmEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hmEq
        rw [hvLbl_mod m, Int.add_emod, hvLbl_mod i, heLbl_mod l] at hmod; omega
      · obtain ⟨p, _, hpEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hpEq
        rw [heLbl_mod p, Int.add_emod, hvLbl_mod i, heLbl_mod l] at hmod; omega
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inl]
      simp only [SimpleGraph.sum_adj, iff_false, not_and]
      intro _ hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨m, _, hmEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hmEq
        rw [hvLbl_mod m, Int.add_emod, heLbl_mod k, hvLbl_mod j] at hmod; omega
      · obtain ⟨p, _, hpEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hpEq
        rw [heLbl_mod p, Int.add_emod, heLbl_mod k, hvLbl_mod j] at hmod; omega
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inr, SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj]
      simp only [iff_false, not_and]
      intro _ hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨m, _, hmEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hmEq
        rw [hvLbl_mod m, Int.add_emod, heLbl_mod k, heLbl_mod l] at hmod; omega
      · obtain ⟨p, _, hpEq⟩ := Finset.mem_image.mp hm
        have hmod := congrArg (· % 4) hpEq
        rw [heLbl_mod p, Int.add_emod, heLbl_mod k, heLbl_mod l] at hmod; omega
  have isoG' : addIsolated G' G'.edgeFinset.card ≃g inducedSumGraph L :=
    ⟨eqv, fun {x y} ↦ hadj x y⟩
  have isoFin : addIsolated G G.edgeFinset.card ≃g addIsolated G' G'.edgeFinset.card :=
    { toEquiv := Equiv.sumCongr hGG'.toEquiv (Fin.castOrderIso hGcard).toEquiv
      map_rel_iff' := by
        rintro (u | i) (v | j) <;> simp [addIsolated, hGG'.map_adj_iff] }
  exact ⟨L, hp, ⟨isoFin.trans isoG'⟩⟩

lemma sumNumber_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sumNumber G ≤ G.edgeFinset.card := by
  obtain ⟨L, hL⟩ := exists_isSumLabelingWith_card_edgeFinset G
  exact Nat.sInf_le ⟨L, hL⟩

lemma exists_spum_labeling {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ L : Finset ℤ, IsSumLabelingWith G (sumNumber G) L ∧ labelRange L = spum G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  have hσ_mem : sumNumber G ∈ {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L} :=
    Nat.sInf_mem (s := {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L})
      ⟨G.edgeFinset.card, L₀, hL₀⟩
  obtain ⟨L₁, hL₁⟩ := hσ_mem
  exact Nat.sInf_mem (s := {r : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G (sumNumber G) L ∧
    labelRange L = r}) ⟨labelRange L₁, ⟨L₁, hL₁, rfl⟩⟩

lemma exists_ispum_labeling {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ L : Finset ℤ, IsIntegralSumLabelingWith G (integralSumNumber G) L ∧
      labelRange L = ispum G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, _, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  have hζ_mem : integralSumNumber G ∈
      {k : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabelingWith G k L} :=
    Nat.sInf_mem (s := {k : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabelingWith G k L})
      ⟨G.edgeFinset.card, L₀, hL₀⟩
  obtain ⟨L₁, hL₁⟩ := hζ_mem
  exact Nat.sInf_mem (s := {r : ℕ | ∃ L : Finset ℤ,
    IsIntegralSumLabelingWith G (integralSumNumber G) L ∧ labelRange L = r})
    ⟨labelRange L₁, ⟨L₁, hL₁, rfl⟩⟩

lemma exists_sumDiameter_labeling {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ L : Finset ℤ, IsSumLabeling G L ∧ labelRange L = sumDiameter G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, hp₀, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  exact Nat.sInf_mem (s := {r : ℕ | ∃ L : Finset ℤ, IsSumLabeling G L ∧ labelRange L = r})
    ⟨labelRange L₀, ⟨L₀, ⟨hp₀, G.edgeFinset.card, hL₀⟩, rfl⟩⟩

lemma exists_integralSumDiameter_labeling {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ L : Finset ℤ, IsIntegralSumLabeling G L ∧ labelRange L = integralSumDiameter G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, _, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  exact Nat.sInf_mem (s := {r : ℕ | ∃ L : Finset ℤ, IsIntegralSumLabeling G L ∧ labelRange L = r})
    ⟨labelRange L₀, ⟨L₀, ⟨G.edgeFinset.card, hL₀⟩, rfl⟩⟩

lemma integralSumNumber_le_sumNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    integralSumNumber G ≤ sumNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  obtain ⟨L, _, hiso⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L})
    ⟨G.edgeFinset.card, L₀, hL₀⟩
  exact Nat.sInf_le ⟨L, hiso⟩

lemma sumDiameter_le_spum {V : Type*} [Finite V] (G : SimpleGraph V) :
    sumDiameter G ≤ spum G := by
  obtain ⟨L, ⟨hp, hiso⟩, hr⟩ := exists_spum_labeling G
  rw [← hr]
  exact Nat.sInf_le ⟨L, ⟨hp, sumNumber G, hiso⟩, rfl⟩

lemma integralSumDiameter_le_ispum {V : Type*} [Finite V] (G : SimpleGraph V) :
    integralSumDiameter G ≤ ispum G := by
  obtain ⟨L, hiso, hr⟩ := exists_ispum_labeling G
  rw [← hr]
  exact Nat.sInf_le ⟨L, ⟨integralSumNumber G, hiso⟩, rfl⟩

/-- **Proposition 7.2**: for every finite graph `G`, `integralSumDiameter G ≤ sumDiameter G`. -/
lemma integralSumDiameter_le_sumDiameter {V : Type*} [Finite V] (G : SimpleGraph V) :
    integralSumDiameter G ≤ sumDiameter G := by
  obtain ⟨L, ⟨_, k, hiso⟩, hr⟩ := exists_sumDiameter_labeling G
  rw [← hr]
  exact Nat.sInf_le ⟨L, ⟨k, hiso⟩, rfl⟩

lemma sumNumber_le_of_isSumLabelingWith {V : Type*} {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (h : IsSumLabelingWith G k L) : sumNumber G ≤ k :=
  Nat.sInf_le ⟨L, h⟩

lemma integralSumNumber_le_of_isIntegralSumLabelingWith {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L : Finset ℤ} (h : IsIntegralSumLabelingWith G k L) : integralSumNumber G ≤ k :=
  Nat.sInf_le ⟨L, h⟩

lemma spum_le_of_labeling {V : Type*} {G : SimpleGraph V} {L : Finset ℤ}
    (h : IsSumLabelingWith G (sumNumber G) L) : spum G ≤ labelRange L :=
  Nat.sInf_le ⟨L, h, rfl⟩

lemma ispum_le_of_labeling {V : Type*} {G : SimpleGraph V} {L : Finset ℤ}
    (h : IsIntegralSumLabelingWith G (integralSumNumber G) L) : ispum G ≤ labelRange L :=
  Nat.sInf_le ⟨L, h, rfl⟩

lemma sumDiameter_le_of_labeling {V : Type*} {G : SimpleGraph V} {L : Finset ℤ}
    (h : IsSumLabeling G L) : sumDiameter G ≤ labelRange L :=
  Nat.sInf_le ⟨L, h, rfl⟩

lemma integralSumDiameter_le_of_labeling {V : Type*} {G : SimpleGraph V} {L : Finset ℤ}
    (h : IsIntegralSumLabeling G L) : integralSumDiameter G ≤ labelRange L :=
  Nat.sInf_le ⟨L, h, rfl⟩

lemma le_sumDiameter_of_forall {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : ∀ L : Finset ℤ, IsSumLabeling G L → m ≤ labelRange L) : m ≤ sumDiameter G := by
  obtain ⟨L, hL, hr⟩ := exists_sumDiameter_labeling G
  rw [← hr]
  exact h L hL

lemma le_integralSumDiameter_of_forall {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (h : ∀ L : Finset ℤ, IsIntegralSumLabeling G L → m ≤ labelRange L) :
    m ≤ integralSumDiameter G := by
  obtain ⟨L, hL, hr⟩ := exists_integralSumDiameter_labeling G
  rw [← hr]
  exact h L hL

lemma sumNumber_pos_of_no_isolated {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hno : ∀ v : V, ¬ G.IsIsolated v) : 1 ≤ sumNumber G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L₀, hL₀⟩ := exists_isSumLabelingWith_card_edgeFinset G
  obtain ⟨L, hp, he⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ L : Finset ℤ, IsSumLabelingWith G k L}) ⟨G.edgeFinset.card, L₀, hL₀⟩
  rcases he with ⟨e⟩
  by_contra hlt
  have hk0 : sumNumber G = 0 := by omega
  have he0 : addIsolated G 0 ≃g inducedSumGraph L := hk0 ▸ e
  have hLne : L.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨(he0 (Sum.inl v)).1, (he0 (Sum.inl v)).2⟩
  obtain ⟨u, hu⟩ := he0.toEquiv.surjective ⟨L.max' hLne, Finset.max'_mem L hLne⟩
  rcases u with v | i
  · have hiso := isIsolated_max_inducedSumGraph hLne hp
    rw [← hu] at hiso
    refine hno v fun w hadj ↦ ?_
    have hadj' : (addIsolated G 0).Adj (Sum.inl v) (Sum.inl w) :=
      SimpleGraph.sum_adj_inl.mpr hadj
    exact hiso (he0 (Sum.inl w)) (he0.map_adj_iff.mpr hadj')
  · exact Fin.elim0 i

/-! ### 4. Vertex Label Extraction and Remarks 2.4 / 7.6 -/

/-- The subset `S ⊆ L` of labels assigned to the vertices of `G` under `e`. -/
def vertexLabels {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) : Finset ℤ :=
  Finset.univ.image fun v : V ↦ (e (Sum.inl v)).1

lemma vertexLabels_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) :
    vertexLabels e = Finset.univ.image fun v : V ↦ (e (Sum.inl v)).1 := rfl

@[simp]
lemma mem_vertexLabels_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {L : Finset ℤ} (e : addIsolated G k ≃g inducedSumGraph L) (x : ℤ) :
    x ∈ vertexLabels e ↔ ∃ v : V, (e (Sum.inl v)).1 = x := by
  simp [vertexLabels_def]

lemma vertexLabels_subset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) : vertexLabels e ⊆ L := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  exact (e (Sum.inl v)).2

lemma card_vertexLabels {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) :
    (vertexLabels e).card = Fintype.card V := by
  rw [vertexLabels, Finset.card_image_of_injective _]
  · simp
  · intro u v huv
    have : e (Sum.inl u) = e (Sum.inl v) := Subtype.ext huv
    exact Sum.inl.inj (e.injective this)

lemma card_eq_add_isolated {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {L : Finset ℤ}
    (e : addIsolated G k ≃g inducedSumGraph L) :
    L.card = Fintype.card V + k := by
  have := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at this
  omega

lemma degree_in_inducedSumGraph_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {L : Finset ℤ} [DecidableRel G.Adj] (e : addIsolated G k ≃g inducedSumGraph L) (v : V) :
    (inducedSumGraph L).degree (e (Sum.inl v)) = G.degree v := by
  have hsub : (inducedSumGraph L).neighborFinset (e (Sum.inl v)) =
      (G.neighborFinset v).image (fun w ↦ e (Sum.inl w)) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      have hadj' : (addIsolated G k).Adj (Sum.inl v) (e.symm x) := by
        rw [← e.map_adj_iff]
        simpa using hadj
      rcases hx : e.symm x with w | i
      · rw [hx, SimpleGraph.sum_adj_inl] at hadj'
        refine ⟨w, (G.mem_neighborFinset v w).mpr hadj', ?_⟩
        calc e (Sum.inl w) = e (e.symm x) := congrArg (fun z ↦ e z) hx.symm
          _ = x := e.apply_symm_apply x
      · rw [hx] at hadj'
        simp [addIsolated] at hadj'
    · rintro ⟨w, hw, rfl⟩
      rw [e.map_adj_iff, SimpleGraph.sum_adj_inl]
      exact (G.mem_neighborFinset v w).mp hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub,
    Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (e.injective h)),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- Restricting a positive sum labeling `L` to `L ∩ [min S, ∞)` preserves the induced graph `G`
while adding at most `k` isolated vertices (used for Remarks 2.4 and 7.6). -/
lemma filter_ge_min_vertexLabel {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L) :
    let S := vertexLabels e
    have hS : S.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    let L' := L.filter (S.min' hS ≤ ·)
    IsPositiveLabels L' ∧ ∃ k' ≤ k,
      ∃ e' : addIsolated G k' ≃g inducedSumGraph L',
        ∀ v : V, (e' (Sum.inl v)).1 = (e (Sum.inl v)).1 := by
  classical
  intro S hS L'
  refine ⟨fun x hx ↦ hp x (Finset.mem_filter.mp hx).1, ?_⟩
  have hSL' : S ⊆ L' := fun x hx ↦
    Finset.mem_filter.mpr ⟨vertexLabels_subset e hx, Finset.min'_le S x hx⟩
  let isoFin : Fin k → L := fun i ↦ e (Sum.inr i)
  let remFin := (Finset.univ : Finset (Fin k)).filter (fun i ↦ S.min' hS ≤ (isoFin i).1)
  let k' := remFin.card
  have hk' : k' ≤ k := by
    calc remFin.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Finset.card_fin k
  refine ⟨k', hk', ?_⟩
  let eqRem := remFin.equivFin
  let fFun : V ⊕ Fin k' → L' := Sum.elim
    (fun v ↦ ⟨(e (Sum.inl v)).1,
      hSL' (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩)
    (fun j ↦ ⟨(isoFin (eqRem.symm j).1).1,
      Finset.mem_filter.mpr ⟨(isoFin _).2, (Finset.mem_filter.mp (eqRem.symm j).2).2⟩⟩)
  have hf_inj : Function.Injective fFun := by
    rintro (u | j₁) (v | j₂) hEq
    · have hval : (fFun (Sum.inl u)).1 = (fFun (Sum.inl v)).1 := congrArg Subtype.val hEq
      have : e (Sum.inl u) = e (Sum.inl v) := Subtype.ext hval
      exact congrArg Sum.inl (Sum.inl.inj (e.injective this))
    · have hval : (fFun (Sum.inl u)).1 = (fFun (Sum.inr j₂)).1 := congrArg Subtype.val hEq
      have : e (Sum.inl u) = e (Sum.inr (eqRem.symm j₂).1) := Subtype.ext hval
      exact absurd (e.injective this) Sum.inl_ne_inr
    · have hval : (fFun (Sum.inr j₁)).1 = (fFun (Sum.inl v)).1 := congrArg Subtype.val hEq
      have : e (Sum.inr (eqRem.symm j₁).1) = e (Sum.inl v) := Subtype.ext hval
      exact absurd (e.injective this) Sum.inr_ne_inl
    · have hval : (fFun (Sum.inr j₁)).1 = (fFun (Sum.inr j₂)).1 := congrArg Subtype.val hEq
      have : e (Sum.inr (eqRem.symm j₁).1) = e (Sum.inr (eqRem.symm j₂).1) := Subtype.ext hval
      have := Sum.inr.inj (e.injective this)
      exact congrArg Sum.inr (eqRem.symm.injective (Subtype.ext this))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨x, hx⟩
    obtain ⟨hxL, hxmin⟩ := Finset.mem_filter.mp hx
    obtain ⟨w, hw⟩ := e.toEquiv.surjective ⟨x, hxL⟩
    rcases w with v | i
    · refine ⟨Sum.inl v, Subtype.ext ?_⟩
      dsimp [fFun]; exact congrArg Subtype.val hw
    · have hval : (e (Sum.inr i)).1 = x := congrArg Subtype.val hw
      have hi : i ∈ remFin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        dsimp [isoFin]; rw [hval]; exact hxmin⟩
      refine ⟨Sum.inr (eqRem ⟨i, hi⟩), Subtype.ext ?_⟩
      dsimp [fFun, isoFin]; rw [eqRem.symm_apply_apply]; exact hval
  let eqv := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  have heqv_inl : ∀ v : V, (eqv (Sum.inl v)).1 = (e (Sum.inl v)).1 := fun _ ↦ rfl
  have heqv_inr : ∀ j : Fin k', (eqv (Sum.inr j)).1 = (e (Sum.inr (eqRem.symm j).1)).1 :=
    fun _ ↦ rfl
  have hadj : ∀ a b : V ⊕ Fin k',
      (inducedSumGraph L').Adj (eqv a) (eqv b) ↔ (addIsolated G k').Adj a b := by
    rintro (u | j₁) (v | j₂)
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inl, SimpleGraph.sum_adj_inl]
      have he_adj : (inducedSumGraph L).Adj (e (Sum.inl u)) (e (Sum.inl v)) ↔ G.Adj u v := by
        simpa [addIsolated] using e.map_adj_iff (v := Sum.inl u) (w := Sum.inl v)
      rw [← he_adj, inducedSumGraph_adj]
      constructor
      · rintro ⟨hne, hmem⟩; exact ⟨hne, (Finset.mem_filter.mp hmem).1⟩
      · rintro ⟨hne, hmem⟩
        refine ⟨hne, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
        have hu : S.min' hS ≤ (e (Sum.inl u)).1 :=
          Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
        have hv : 0 < (e (Sum.inl v)).1 := hp _ (e (Sum.inl v)).2
        linarith
    · rw [inducedSumGraph_adj, heqv_inl, heqv_inr]
      simp only [SimpleGraph.not_adj_sum_inl_inr, iff_false, not_and]
      intro hne hmem
      have hadj' : (inducedSumGraph L).Adj (e (Sum.inl u)) (e (Sum.inr (eqRem.symm j₂).1)) :=
        ⟨hne, (Finset.mem_filter.mp hmem).1⟩
      have hadj'' := e.map_adj_iff.mp hadj'
      simp [addIsolated] at hadj''
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inl]
      simp only [SimpleGraph.sum_adj, iff_false, not_and]
      intro hne hmem
      have hadj' : (inducedSumGraph L).Adj (e (Sum.inr (eqRem.symm j₁).1)) (e (Sum.inl v)) :=
        ⟨hne, (Finset.mem_filter.mp hmem).1⟩
      have hadj'' := e.map_adj_iff.mp hadj'
      simp [addIsolated] at hadj''
    · rw [inducedSumGraph_adj, heqv_inr, heqv_inr, SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj]
      simp only [iff_false, not_and]
      intro hne hmem
      have hadj' : (inducedSumGraph L).Adj (e (Sum.inr (eqRem.symm j₁).1))
          (e (Sum.inr (eqRem.symm j₂).1)) := ⟨hne, (Finset.mem_filter.mp hmem).1⟩
      have hadj'' := e.map_adj_iff.mp hadj'
      simp [addIsolated] at hadj''
  refine ⟨⟨eqv, fun {a b} ↦ hadj a b⟩, fun v ↦ rfl⟩

/-- **Remarks 2.4 and 7.6**: For any graph `G` without isolated vertices and any positive
labeling `L` achieving `sumDiameter G` (or `spum G`), `min L = min S`. -/
lemma min_label_eq_min_vertexLabel {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} {L : Finset ℤ} (hp : IsPositiveLabels L)
    (e : addIsolated G k ≃g inducedSumGraph L)
    (hopt : ∀ L' : Finset ℤ, IsSumLabeling G L' → labelRange L ≤ labelRange L') :
    have hL : L.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨_, (e (Sum.inl v)).2⟩
    have hS : (vertexLabels e).Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    L.min' hL = (vertexLabels e).min' hS := by
  classical
  intro hL hS
  obtain ⟨hp', k', _, e', _⟩ := filter_ge_min_vertexLabel hp e
  set L' := L.filter ((vertexLabels e).min' hS ≤ ·)
  have hle : labelRange L ≤ labelRange L' := hopt L' ⟨hp', k', ⟨e'⟩⟩
  have hsub : L' ⊆ L := Finset.filter_subset _ _
  have hL' : L'.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨_, Finset.mem_filter.mpr ⟨(e (Sum.inl v)).2,
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩⟩
  have hle' : labelRange L' ≤ labelRange L := labelRange_mono hL' hsub
  have heq : labelRange L = labelRange L' := le_antisymm hle hle'
  have hmin_le : L.min' hL ≤ (vertexLabels e).min' hS :=
    Finset.min'_le L _ (vertexLabels_subset e ((vertexLabels e).min'_mem hS))
  by_contra hne
  have hlt : L.min' hL < (vertexLabels e).min' hS := lt_of_le_of_ne hmin_le hne
  have hmax_le : L'.max' hL' ≤ L.max' hL :=
    Finset.max'_le L' hL' _ fun x hx ↦ L.le_max' x (hsub hx)
  have hminL' : (vertexLabels e).min' hS ≤ L'.min' hL' :=
    Finset.le_min' L' hL' _ fun x hx ↦ (Finset.mem_filter.mp hx).2
  zify at heq
  rw [intCast_labelRange hL, intCast_labelRange hL'] at heq
  linarith

lemma minDegree_pos_of_no_isolated {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hno : ∀ v : V, ¬ G.IsIsolated v) :
    1 ≤ G.minDegree := by
  by_contra hlt
  have h0 : G.minDegree = 0 := by omega
  rw [SimpleGraph.minDegree_eq_zero_iff] at h0
  obtain ⟨w, hw⟩ := h0
  exact hno w hw

end Papers.arxiv_2107_09025
