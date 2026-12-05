module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2101_02995.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Blow-Up of a Directed Cycle and Exact Permutation Enumeration

Constructs the blow-up $D_{k,\ell}$ (`cycleBlowup k ℓ`) of a directed $\ell$-cycle in which each
part has $k$ vertices, represents arc-set subgraphs via `ofArcFinset` (backed by
`Digraph.ofArcSet`), decomposes permutations by their per-part fixed-point count `fixedPerPart`,
and proves the exact formulas for the number of derangements, permutations, and
derangement-to-permutation ratio of $D_{k,\ell}$ from Section 2.1 of
`01_05_21.tex` (`arXiv:2101.02995v1`).

## Main declarations

- `Papers.«arxiv-2101.02995».cycleBlowup`,
  `Papers.«arxiv-2101.02995».isLoopless_cycleBlowup`,
  `Papers.«arxiv-2101.02995».ofArcFinset`, `Papers.«arxiv-2101.02995».permArcs`,
  `Papers.«arxiv-2101.02995».cycleBlowupArcs`, `Papers.«arxiv-2101.02995».partArcs`.
- `Papers.«arxiv-2101.02995».fixedInPart`, `Papers.«arxiv-2101.02995».fixedPerPart`,
  `Papers.«arxiv-2101.02995».card_fixedInPart_eq`, `Papers.«arxiv-2101.02995».card_partArcs_eq`,
  `Papers.«arxiv-2101.02995».card_permArcs_cycleBlowup`,
  `Papers.«arxiv-2101.02995».card_permFinset_fixedPerPart`,
  `Papers.«arxiv-2101.02995».derangementCount_cycleBlowup`,
  `Papers.«arxiv-2101.02995».permCount_cycleBlowup`,
  `Papers.«arxiv-2101.02995».derangementPermRatio_cycleBlowup`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`), Section 2.1
  (lines 294–295): `cycleBlowup`, `derangementCount_cycleBlowup`, `permCount_cycleBlowup`,
  `derangementPermRatio_cycleBlowup`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section CycleBlowupArcs

variable {V : Type*}

/-- The blow-up `D_{k, ℓ}` of a directed `ℓ`-cycle on `Fin k × Fin ℓ`. -/
def cycleBlowup (k ℓ : ℕ) : Digraph (Fin k × Fin ℓ) where
  Adj u v := v.2.val = (u.2.val + 1) % ℓ

/-- Definitional unfolding of `cycleBlowup`. -/
lemma cycleBlowup_def (k ℓ : ℕ) :
    cycleBlowup k ℓ = ⟨fun u v ↦ v.2.val = (u.2.val + 1) % ℓ⟩ := rfl

/-- Adjacency in `cycleBlowup k ℓ`. -/
@[simp, grind =]
theorem cycleBlowup_adj (k ℓ : ℕ) (u v : Fin k × Fin ℓ) :
    (cycleBlowup k ℓ).Adj u v ↔ v.2.val = (u.2.val + 1) % ℓ := Iff.rfl

/-- Adjacency in `cycleBlowup k ℓ` in terms of `nextPart`. -/
theorem cycleBlowup_adj_iff_nextPart (k ℓ : ℕ) (u v : Fin k × Fin ℓ) :
    (cycleBlowup k ℓ).Adj u v ↔ v.2 = nextPart ℓ u.2 := by
  rw [cycleBlowup_adj, Fin.ext_iff, nextPart_val]

/-- For `2 ≤ ℓ`, `cycleBlowup k ℓ` is loopless. -/
theorem isLoopless_cycleBlowup {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (cycleBlowup k ℓ).IsLoopless := by
  intro u hadj
  rw [cycleBlowup_adj_iff_nextPart] at hadj
  exact nextPart_ne_self hℓ u.2 hadj.symm

/-- For `2 ≤ ℓ`, `cycleBlowup k ℓ` has no self-loop at any vertex. -/
theorem cycleBlowup_irrefl {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u : Fin k × Fin ℓ) :
    ¬ (cycleBlowup k ℓ).Adj u u :=
  isLoopless_cycleBlowup hℓ u

/-- Decidable adjacency on `cycleBlowup k ℓ`. -/
instance instDecidableRelCycleBlowupAdj (k ℓ : ℕ) : DecidableRel (cycleBlowup k ℓ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.2.val = (u.2.val + 1) % ℓ))

/-- The digraph on `V` whose arcs are precisely the elements of `E`. -/
def ofArcFinset (E : Finset (V × V)) : Digraph V :=
  Digraph.ofArcSet (E : Set (V × V))

/-- Definitional unfolding of `ofArcFinset`. -/
lemma ofArcFinset_def (E : Finset (V × V)) :
    ofArcFinset E = Digraph.ofArcSet (E : Set (V × V)) := rfl

/-- Adjacency in `ofArcFinset E` is membership `(u, v) ∈ E`. -/
@[simp, grind =]
theorem ofArcFinset_adj (E : Finset (V × V)) (u v : V) :
    (ofArcFinset E).Adj u v ↔ (u, v) ∈ E := Iff.rfl

/-- `ofArcFinset` is monotone with respect to subset inclusion. -/
theorem ofArcFinset_mono {E₁ E₂ : Finset (V × V)} (h : E₁ ⊆ E₂) :
    ofArcFinset E₁ ≤ ofArcFinset E₂ := fun _ _ hadj ↦ h hadj

/-- The non-loop arcs `(v, f v)` traversed by a permutation `f : Equiv.Perm V`. -/
def permArcs [Fintype V] [DecidableEq V] (f : Equiv.Perm V) : Finset (V × V) :=
  (Finset.univ.filter fun v ↦ f v ≠ v).image fun v ↦ (v, f v)

/-- Definitional unfolding of `permArcs`. -/
lemma permArcs_def [Fintype V] [DecidableEq V] (f : Equiv.Perm V) :
    permArcs f = (Finset.univ.filter fun v ↦ f v ≠ v).image fun v ↦ (v, f v) := rfl

/-- Membership characterization for `permArcs f`. -/
theorem mem_permArcs_iff [Fintype V] [DecidableEq V] {f : Equiv.Perm V} {e : V × V} :
    e ∈ permArcs f ↔ f e.1 ≠ e.1 ∧ e.2 = f e.1 := by
  simp only [permArcs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv, hve⟩ ↦ hve ▸ ⟨hv, rfl⟩,
    fun ⟨hne, heq⟩ ↦ ⟨e.1, hne, by ext <;> simp [heq]⟩⟩

/-- The number of arcs in `permArcs f` equals the number of non-fixed points of `f`. -/
theorem card_permArcs [Fintype V] [DecidableEq V] (f : Equiv.Perm V) :
    (permArcs f).card = (Finset.univ.filter fun v ↦ f v ≠ v).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h

/-- A permutation `f` is a permutation in `ofArcFinset E` iff `permArcs f ⊆ E`. -/
theorem isPerm_ofArcFinset_iff [Fintype V] [DecidableEq V] {E : Finset (V × V)}
    {f : Equiv.Perm V} : IsPerm (ofArcFinset E) f ↔ permArcs f ⊆ E := by
  constructor
  · intro hf e he
    rw [mem_permArcs_iff] at he
    have hfv := (hf e.1).resolve_left he.1
    rw [ofArcFinset_adj] at hfv
    rwa [← Prod.eta e, he.2]
  · intro hsub v
    by_cases hfv : f v = v
    · exact Or.inl hfv
    · exact Or.inr (hsub (mem_permArcs_iff.mpr ⟨hfv, rfl⟩))

/-- A permutation `f` is a derangement in `ofArcFinset E` iff `permArcs f ⊆ E` and `f` has no
fixed points. -/
theorem isDerangement_ofArcFinset_iff [Fintype V] [DecidableEq V] {E : Finset (V × V)}
    {f : Equiv.Perm V} :
    IsDerangement (ofArcFinset E) f ↔ permArcs f ⊆ E ∧ ∀ v, f v ≠ v := by
  rw [isDerangement_def, isPerm_ofArcFinset_iff]

/-- The finite set of all arcs of `cycleBlowup k ℓ`. -/
def cycleBlowupArcs (k ℓ : ℕ) : Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) :=
  Finset.univ.filter fun e ↦ (cycleBlowup k ℓ).Adj e.1 e.2

/-- Definitional unfolding of `cycleBlowupArcs`. -/
lemma cycleBlowupArcs_def (k ℓ : ℕ) :
    cycleBlowupArcs k ℓ = Finset.univ.filter fun e ↦ (cycleBlowup k ℓ).Adj e.1 e.2 := rfl

/-- Membership in `cycleBlowupArcs k ℓ`. -/
@[simp]
theorem mem_cycleBlowupArcs_iff {k ℓ : ℕ} {e : (Fin k × Fin ℓ) × (Fin k × Fin ℓ)} :
    e ∈ cycleBlowupArcs k ℓ ↔ (cycleBlowup k ℓ).Adj e.1 e.2 := by simp [cycleBlowupArcs]

/-- The blow-up `D_{k, ℓ}` has `k^2 * ℓ` arcs. -/
theorem card_cycleBlowupArcs (k ℓ : ℕ) : (cycleBlowupArcs k ℓ).card = k ^ 2 * ℓ := by
  have heq : Nat.card (cycleBlowupArcs k ℓ) = Nat.card (Fin k × Fin ℓ × Fin k) := by
    refine Nat.card_congr
      { toFun := fun ⟨e, _⟩ ↦ (e.1.1, e.1.2, e.2.1)
        invFun := fun (i, c, j) ↦ ⟨((i, c), (j, nextPart ℓ c)),
          mem_cycleBlowupArcs_iff.mpr ((cycleBlowup_adj_iff_nextPart k ℓ _ _).mpr rfl)⟩
        left_inv := fun ⟨⟨⟨i, c⟩, ⟨j, d⟩⟩, he⟩ ↦ by
          rw [mem_cycleBlowupArcs_iff, cycleBlowup_adj_iff_nextPart] at he
          have hd : nextPart ℓ c = d := he.symm
          ext <;> simp [hd]
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← Nat.card_eq_finsetCard, heq, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- `ofArcFinset (cycleBlowupArcs k ℓ)` recovers `cycleBlowup k ℓ`. -/
theorem ofArcFinset_cycleBlowupArcs (k ℓ : ℕ) :
    ofArcFinset (cycleBlowupArcs k ℓ) = cycleBlowup k ℓ := by
  ext u v; simp [ofArcFinset_adj, mem_cycleBlowupArcs_iff]

/-- A permutation `f` lies in `cycleBlowup k ℓ` iff `permArcs f ⊆ cycleBlowupArcs k ℓ`. -/
theorem isPerm_cycleBlowup_iff_permArcs_subset {k ℓ : ℕ} {f : Equiv.Perm (Fin k × Fin ℓ)} :
    IsPerm (cycleBlowup k ℓ) f ↔ permArcs f ⊆ cycleBlowupArcs k ℓ := by
  rw [← ofArcFinset_cycleBlowupArcs k ℓ, isPerm_ofArcFinset_iff]

/-- The arcs of `permArcs f` whose tail lies in part `c : Fin ℓ`. -/
def partArcs (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) :
    Finset ((Fin k × Fin ℓ) × (Fin k × Fin ℓ)) :=
  (permArcs f).filter fun e ↦ e.1.2 = c

/-- Definitional unfolding of `partArcs`. -/
lemma partArcs_def (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) :
    partArcs k ℓ f c = (permArcs f).filter fun e ↦ e.1.2 = c := rfl

/-- Membership in `partArcs k ℓ f c`. -/
@[simp]
theorem mem_partArcs_iff {k ℓ : ℕ} {f : Equiv.Perm (Fin k × Fin ℓ)} {c : Fin ℓ}
    {e : (Fin k × Fin ℓ) × (Fin k × Fin ℓ)} :
    e ∈ partArcs k ℓ f c ↔ e ∈ permArcs f ∧ e.1.2 = c := by simp [partArcs]

/-- `permArcs f` is the disjoint union of `partArcs k ℓ f c` over `c : Fin ℓ`. -/
theorem permArcs_eq_biUnion_partArcs (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) :
    permArcs f = Finset.univ.biUnion (partArcs k ℓ f) := by ext e; simp

/-- The part arc sets `partArcs k ℓ f c` are pairwise disjoint across `c : Fin ℓ`. -/
theorem pairwiseDisjoint_partArcs (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) :
    ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint (partArcs k ℓ f) := by
  intro c _ d _ hcd
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro e hce hde
  exact hcd ((mem_partArcs_iff.mp hce).2.symm.trans (mem_partArcs_iff.mp hde).2)

/-- The cardinality of `permArcs f` is the sum of `(partArcs k ℓ f c).card`. -/
theorem card_permArcs_eq_sum_partArcs (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) :
    (permArcs f).card = ∑ c : Fin ℓ, (partArcs k ℓ f c).card := by
  conv_lhs => rw [permArcs_eq_biUnion_partArcs]
  exact Finset.card_biUnion (pairwiseDisjoint_partArcs k ℓ f)

end CycleBlowupArcs

section CycleBlowupEnumeration

/-- The fixed points of `f` inside part `c : Fin ℓ`. -/
def fixedInPart (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ f (i, c) = (i, c)

/-- Definitional unfolding of `fixedInPart`. -/
lemma fixedInPart_def (k ℓ : ℕ) (f : Equiv.Perm (Fin k × Fin ℓ)) (c : Fin ℓ) :
    fixedInPart k ℓ f c = Finset.univ.filter fun i ↦ f (i, c) = (i, c) := rfl

/-- Membership in `fixedInPart k ℓ f c`. -/
@[simp]
theorem mem_fixedInPart_iff {k ℓ : ℕ} {f : Equiv.Perm (Fin k × Fin ℓ)} {c : Fin ℓ} {i : Fin k} :
    i ∈ fixedInPart k ℓ f c ↔ f (i, c) = (i, c) := by simp [fixedInPart]

/-- The number of fixed points of `f` in part `0`. -/
def fixedPerPart (k ℓ : ℕ) (hℓ : 0 < ℓ) (f : Equiv.Perm (Fin k × Fin ℓ)) : ℕ :=
  (fixedInPart k ℓ f ⟨0, hℓ⟩).card

/-- Definitional unfolding of `fixedPerPart`. -/
lemma fixedPerPart_def (k ℓ : ℕ) (hℓ : 0 < ℓ) (f : Equiv.Perm (Fin k × Fin ℓ)) :
    fixedPerPart k ℓ hℓ f = (fixedInPart k ℓ f ⟨0, hℓ⟩).card := rfl

/-- `fixedPerPart` is at most `k`. -/
theorem fixedPerPart_le {k ℓ : ℕ} (hℓ : 0 < ℓ) (f : Equiv.Perm (Fin k × Fin ℓ)) :
    fixedPerPart k ℓ hℓ f ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)

private theorem preimage_nextPart_eq {k ℓ : ℕ} {f : Equiv.Perm (Fin k × Fin ℓ)}
    (hf : IsPerm (cycleBlowup k ℓ) f) (c : Fin ℓ) (j : Fin k)
    (hj : j ∉ fixedInPart k ℓ f (nextPart ℓ c)) :
    (f.symm (j, nextPart ℓ c)).2 = c := by
  have hne : f (j, nextPart ℓ c) ≠ (j, nextPart ℓ c) := fun h ↦ hj (mem_fixedInPart_iff.mpr h)
  have hpre_ne : f (f.symm (j, nextPart ℓ c)) ≠ f.symm (j, nextPart ℓ c) := by
    rw [f.apply_symm_apply]
    intro heq
    exact hne ((congrArg f heq).trans (f.apply_symm_apply _))
  have hadj := (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp
    ((hf (f.symm (j, nextPart ℓ c))).resolve_left hpre_ne)
  rw [f.apply_symm_apply] at hadj
  exact nextPart_injective ℓ hadj.symm

private def movedEquivNext {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : Equiv.Perm (Fin k × Fin ℓ)}
    (hf : IsPerm (cycleBlowup k ℓ) f) (c : Fin ℓ) :
    {i : Fin k // i ∉ fixedInPart k ℓ f c} ≃
      {j : Fin k // j ∉ fixedInPart k ℓ f (nextPart ℓ c)} where
  toFun i := ⟨(f (i.1, c)).1, by
    rw [mem_fixedInPart_iff]
    intro hfix
    have hne : f (i.1, c) ≠ (i.1, c) := fun h ↦ i.2 (mem_fixedInPart_iff.mpr h)
    have hadj : (f (i.1, c)).2 = nextPart ℓ c :=
      (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp ((hf (i.1, c)).resolve_left hne)
    have hpair : f (i.1, c) = ((f (i.1, c)).1, nextPart ℓ c) := Prod.ext rfl hadj
    have heq := f.injective (hfix.trans hpair.symm)
    exact nextPart_ne_self hℓ c (congrArg Prod.snd heq)⟩
  invFun j := ⟨(f.symm (j.1, nextPart ℓ c)).1, by
    rw [mem_fixedInPart_iff]
    have hc := preimage_nextPart_eq hf c j.1 j.2
    have hpair : f.symm (j.1, nextPart ℓ c) = ((f.symm (j.1, nextPart ℓ c)).1, c) :=
      Prod.ext rfl hc
    intro hfix
    rw [← hpair, f.apply_symm_apply, hpair] at hfix
    exact nextPart_ne_self hℓ c (congrArg Prod.snd hfix)⟩
  left_inv i := by
    refine Subtype.ext ?_
    dsimp
    have hne : f (i.1, c) ≠ (i.1, c) := fun h ↦ i.2 (mem_fixedInPart_iff.mpr h)
    have hadj : (f (i.1, c)).2 = nextPart ℓ c :=
      (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp ((hf (i.1, c)).resolve_left hne)
    have hpair : ((f (i.1, c)).1, nextPart ℓ c) = f (i.1, c) := Prod.ext rfl hadj.symm
    rw [hpair, f.symm_apply_apply]
  right_inv j := by
    refine Subtype.ext ?_
    dsimp
    have hc := preimage_nextPart_eq hf c j.1 j.2
    have hpair : ((f.symm (j.1, nextPart ℓ c)).1, c) = f.symm (j.1, nextPart ℓ c) :=
      Prod.ext rfl hc.symm
    rw [hpair, f.apply_symm_apply]

private theorem card_fixedInPart_nextPart {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {f : Equiv.Perm (Fin k × Fin ℓ)} (hf : IsPerm (cycleBlowup k ℓ) f) (c : Fin ℓ) :
    (fixedInPart k ℓ f c).card = (fixedInPart k ℓ f (nextPart ℓ c)).card := by
  have hcomp : (Finset.univ \ fixedInPart k ℓ f c).card =
      (Finset.univ \ fixedInPart k ℓ f (nextPart ℓ c)).card := by
    rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans
      ((movedEquivNext hℓ hf c).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin] at hcomp
  have hc1 : (fixedInPart k ℓ f c).card ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
  have hc2 : (fixedInPart k ℓ f (nextPart ℓ c)).card ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k)
  omega

/-- For any permutation `f` in `cycleBlowup k ℓ` (`2 ≤ ℓ`), every part has `fixedPerPart` fixed
points. -/
theorem card_fixedInPart_eq {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : Equiv.Perm (Fin k × Fin ℓ)}
    (hf : IsPerm (cycleBlowup k ℓ) f) (c : Fin ℓ) :
    (fixedInPart k ℓ f c).card = fixedPerPart k ℓ (by omega) f := by
  have hiter : ∀ n : ℕ,
      (fixedInPart k ℓ f ((nextPart ℓ)^[n] ⟨0, by omega⟩)).card =
        fixedPerPart k ℓ (by omega) f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← card_fixedInPart_nextPart hℓ hf, ih]
  simpa [iterate_nextPart_zero c] using hiter c.val

/-- Every part `c` contributes `k - fixedPerPart` arcs to `permArcs f`. -/
theorem card_partArcs_eq {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : Equiv.Perm (Fin k × Fin ℓ)}
    (hf : IsPerm (cycleBlowup k ℓ) f) (c : Fin ℓ) :
    (partArcs k ℓ f c).card = k - fixedPerPart k ℓ (by omega) f := by
  have himg : partArcs k ℓ f c =
      (Finset.univ \ fixedInPart k ℓ f c).image fun i ↦ ((i, c), f (i, c)) := by
    ext ⟨⟨i, c'⟩, v⟩
    simp only [mem_partArcs_iff, mem_permArcs_iff, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_univ, mem_fixedInPart_iff, true_and]
    constructor
    · rintro ⟨⟨hne, rfl⟩, rfl⟩; exact ⟨i, hne, rfl⟩
    · rintro ⟨j, hj, hpair⟩
      have hj' : j = i := congrArg (fun p ↦ p.1.1) hpair
      have hc' : c = c' := congrArg (fun p ↦ p.1.2) hpair
      subst hj'; subst hc'
      exact ⟨⟨hj, (congrArg Prod.snd hpair).symm⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg (fun p ↦ p.1.1) h),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    card_fixedInPart_eq hℓ hf c]

/-- A permutation `f` in `cycleBlowup k ℓ` uses `(k - fixedPerPart) * ℓ` non-loop arcs. -/
theorem card_permArcs_cycleBlowup {k ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : Equiv.Perm (Fin k × Fin ℓ)}
    (hf : IsPerm (cycleBlowup k ℓ) f) :
    (permArcs f).card = (k - fixedPerPart k ℓ (by omega) f) * ℓ := by
  rw [card_permArcs_eq_sum_partArcs]
  have hconst : ∀ c : Fin ℓ, (partArcs k ℓ f c).card = k - fixedPerPart k ℓ (by omega) f :=
    fun c ↦ card_partArcs_eq hℓ hf c
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- A permutation `f` in `cycleBlowup k ℓ` is a derangement iff `fixedPerPart` is `0`. -/
theorem isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero {k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {f : Equiv.Perm (Fin k × Fin ℓ)} :
    IsDerangement (cycleBlowup k ℓ) f ↔
      IsPerm (cycleBlowup k ℓ) f ∧ fixedPerPart k ℓ (by omega) f = 0 := by
  constructor
  · intro hf
    refine ⟨hf.isPerm, ?_⟩
    rw [fixedPerPart_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact hf.2 (i, ⟨0, by omega⟩) (mem_fixedInPart_iff.mp hi)
  · rintro ⟨hf, hzero⟩
    refine ⟨hf, fun ⟨i, c⟩ hfix ↦ ?_⟩
    have hempty : fixedInPart k ℓ f c = ∅ :=
      Finset.card_eq_zero.mp ((card_fixedInPart_eq hℓ hf c).trans hzero)
    have hi : i ∈ fixedInPart k ℓ f c := mem_fixedInPart_iff.mpr hfix
    rw [hempty] at hi
    exact Finset.notMem_empty i hi

private theorem sigma_symm_nextPart {k ℓ i : ℕ}
    (F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i)
    (σ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1})
    {c c₀ : Fin ℓ} (hc₀ : c₀ = c) (x : Fin k) (hx : x ∉ (F c).1)
    (hy : (σ c ⟨x, hx⟩).1 ∉ (F (nextPart ℓ c₀)).1) :
    ((σ c₀).symm ⟨(σ c ⟨x, hx⟩).1, hy⟩).1 = x := by
  rcases hc₀ with rfl
  exact congrArg Subtype.val ((σ c₀).symm_apply_apply ⟨x, hx⟩)

private noncomputable def assembleBlowupPerm {k ℓ i : ℕ}
    (F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i)
    (σ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1}) :
    Equiv.Perm (Fin k × Fin ℓ) where
  toFun p :=
    if hx : p.1 ∈ (F p.2).1 then p else ((σ p.2 ⟨p.1, hx⟩).1, nextPart ℓ p.2)
  invFun p :=
    if hy : p.1 ∈ (F p.2).1 then p
    else
      let c₀ := (nextPartEquiv ℓ).symm p.2
      (((σ c₀).symm ⟨p.1, (nextPart_symm_apply ℓ p.2).symm ▸ hy⟩).1, c₀)
  left_inv := by
    rintro ⟨x, c⟩
    by_cases hx : x ∈ (F c).1
    · simp [hx]
    · dsimp only
      generalize hp :
          (if hx' : x ∈ (F c).1 then (x, c) else ((σ c ⟨x, hx'⟩).1, nextPart ℓ c)) = p
      have hp' : p = ((σ c ⟨x, hx⟩).1, nextPart ℓ c) := hp.symm.trans (by simp [hx])
      subst hp'
      have hny : (σ c ⟨x, hx⟩).1 ∉ (F (nextPart ℓ c)).1 := (σ c ⟨x, hx⟩).2
      simp only [hny, ↓reduceDIte]
      have hc₀ : (nextPartEquiv ℓ).symm (nextPart ℓ c) = c :=
        (nextPartEquiv ℓ).symm_apply_apply c
      exact Prod.ext (sigma_symm_nextPart F σ hc₀ x hx _) hc₀
  right_inv := by
    rintro ⟨y, c⟩
    by_cases hy : y ∈ (F c).1
    · simp [hy]
    · dsimp only
      generalize hq :
          (if hy' : y ∈ (F c).1 then (y, c)
          else (((σ ((nextPartEquiv ℓ).symm c)).symm
            ⟨y, (nextPart_symm_apply ℓ c).symm ▸ hy'⟩).1, (nextPartEquiv ℓ).symm c)) = q
      have hq' : q = (((σ ((nextPartEquiv ℓ).symm c)).symm
          ⟨y, (nextPart_symm_apply ℓ c).symm ▸ hy⟩).1, (nextPartEquiv ℓ).symm c) :=
        hq.symm.trans (by simp [hy])
      subst hq'
      have hnx : ((σ ((nextPartEquiv ℓ).symm c)).symm
          ⟨y, (nextPart_symm_apply ℓ c).symm ▸ hy⟩).1 ∉
          (F ((nextPartEquiv ℓ).symm c)).1 :=
        ((σ ((nextPartEquiv ℓ).symm c)).symm _).2
      simp only [hnx, ↓reduceDIte]
      refine Prod.ext ?_ (nextPart_symm_apply ℓ c)
      exact congrArg Subtype.val ((σ ((nextPartEquiv ℓ).symm c)).apply_symm_apply _)

private theorem isPerm_assembleBlowupPerm {k ℓ i : ℕ}
    (F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i)
    (σ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1}) :
    IsPerm (cycleBlowup k ℓ) (assembleBlowupPerm F σ) := by
  rintro ⟨x, c⟩
  by_cases hx : x ∈ (F c).1
  · left; simp [assembleBlowupPerm, hx]
  · right; simp [assembleBlowupPerm, hx]

private theorem fixedInPart_assembleBlowupPerm {k ℓ i : ℕ} (hℓ : 2 ≤ ℓ)
    (F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i)
    (σ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1})
    (c : Fin ℓ) :
    fixedInPart k ℓ (assembleBlowupPerm F σ) c = (F c).1 := by
  ext x
  rw [mem_fixedInPart_iff]
  dsimp [assembleBlowupPerm]
  split_ifs with hx
  · exact iff_of_true rfl hx
  · exact ⟨fun heq ↦ False.elim (nextPart_ne_self hℓ c (congrArg Prod.snd heq)),
      fun hmem ↦ False.elim (hx hmem)⟩

private theorem sigma_perm_ext {k ℓ i : ℕ}
    (F₁ F₂ : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i)
    (σ₁ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F₁ c).1} ≃ {y : Fin k // y ∉ (F₁ (nextPart ℓ c)).1})
    (σ₂ : ∀ c : Fin ℓ, {x : Fin k // x ∉ (F₂ c).1} ≃ {y : Fin k // y ∉ (F₂ (nextPart ℓ c)).1})
    (hF : ∀ c : Fin ℓ, (F₁ c).1 = (F₂ c).1)
    (hσ : ∀ (c : Fin ℓ) (x : Fin k) (hx₁ : x ∉ (F₁ c).1) (hx₂ : x ∉ (F₂ c).1),
      (σ₁ c ⟨x, hx₁⟩).1 = (σ₂ c ⟨x, hx₂⟩).1) :
    (⟨F₁, σ₁⟩ :
      Σ F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i,
        ∀ c : Fin ℓ,
          {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1}) =
      ⟨F₂, σ₂⟩ := by
  have hFeq : F₁ = F₂ := funext fun c ↦ Subtype.ext (hF c)
  subst hFeq
  congr 1
  funext c
  exact Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (hσ c x hx hx)

private noncomputable def permFixedPerPartEquiv (k ℓ i : ℕ) (hℓ : 2 ≤ ℓ) :
    {f : Equiv.Perm (Fin k × Fin ℓ) //
        IsPerm (cycleBlowup k ℓ) f ∧ fixedPerPart k ℓ (by omega) f = i} ≃
      Σ F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i,
        ∀ c : Fin ℓ,
          {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1} where
  toFun f :=
    let F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i := fun c ↦
      ⟨fixedInPart k ℓ f.1 c, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (card_fixedInPart_eq hℓ f.2.1 c).trans f.2.2⟩⟩
    ⟨F, fun c ↦ movedEquivNext hℓ f.2.1 c⟩
  invFun p :=
    ⟨assembleBlowupPerm p.1 p.2, isPerm_assembleBlowupPerm p.1 p.2, by
      rw [fixedPerPart_def, fixedInPart_assembleBlowupPerm hℓ]
      exact (Finset.mem_powersetCard.mp (p.1 ⟨0, by omega⟩).2).2⟩
  left_inv f := by
    refine Subtype.ext (Equiv.ext fun ⟨x, c⟩ ↦ ?_)
    dsimp [assembleBlowupPerm]
    split_ifs with hx
    · exact (mem_fixedInPart_iff.mp hx).symm
    · have hne : f.1 (x, c) ≠ (x, c) := fun h ↦ hx (mem_fixedInPart_iff.mpr h)
      have hadj : (f.1 (x, c)).2 = nextPart ℓ c :=
        (cycleBlowup_adj_iff_nextPart k ℓ _ _).mp ((f.2.1 (x, c)).resolve_left hne)
      exact Prod.ext rfl hadj.symm
  right_inv p := by
    rcases p with ⟨F, σ⟩
    refine sigma_perm_ext _ F _ σ (fixedInPart_assembleBlowupPerm hℓ F σ) ?_
    intro c x _ hx₂
    change (assembleBlowupPerm F σ (x, c)).1 = (σ c ⟨x, hx₂⟩).1
    simp [assembleBlowupPerm, hx₂]

/-- Number of permutations in `cycleBlowup k ℓ` with `i` fixed points per part. -/
theorem card_permFinset_fixedPerPart (k ℓ i : ℕ) (hℓ : 2 ≤ ℓ) :
    ((permFinset (cycleBlowup k ℓ)).filter
        (fun f ↦ fixedPerPart k ℓ (by omega) f = i)).card =
      (k.choose i * (k - i).factorial) ^ ℓ := by
  have hsub :
      ((permFinset (cycleBlowup k ℓ)).filter
          (fun f ↦ fixedPerPart k ℓ (by omega) f = i)).card =
        Nat.card {f : Equiv.Perm (Fin k × Fin ℓ) //
          IsPerm (cycleBlowup k ℓ) f ∧ fixedPerPart k ℓ (by omega) f = i} :=
    (Nat.subtype_card _ fun _ ↦ by simp [mem_permFinset_iff]).symm
  rw [hsub, Nat.card_congr (permFixedPerPartEquiv k ℓ i hℓ), Nat.card_eq_fintype_card]
  classical
  rw [Fintype.card_sigma]
  have hfiber : ∀ F : Fin ℓ → (Finset.univ : Finset (Fin k)).powersetCard i,
      Fintype.card (∀ c : Fin ℓ,
        {x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1}) =
        ((k - i).factorial) ^ ℓ := by
    intro F
    rw [Fintype.card_pi]
    have hcard_c : ∀ c : Fin ℓ, Fintype.card {x : Fin k // x ∉ (F c).1} = k - i := by
      intro c
      have hsub_c : {x : Fin k // x ∉ (F c).1} ≃ ↑(Finset.univ \ (F c).1) :=
        Equiv.subtypeEquivRight fun _ ↦
          (Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ _))).symm
      rw [Fintype.card_congr hsub_c, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
        (Finset.mem_powersetCard.mp (F c).2).2]
    have hterm : ∀ c : Fin ℓ,
        Fintype.card ({x : Fin k // x ∉ (F c).1} ≃ {y : Fin k // y ∉ (F (nextPart ℓ c)).1}) =
          (k - i).factorial := by
      intro c
      have heq : Fintype.card {x : Fin k // x ∉ (F c).1} =
          Fintype.card {y : Fin k // y ∉ (F (nextPart ℓ c)).1} := by
        rw [hcard_c c, hcard_c (nextPart ℓ c)]
      rw [Fintype.card_equiv (Fintype.equivOfCardEq heq), hcard_c c]
    simp [hterm]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, ← mul_pow]

/-- The number of derangements in `cycleBlowup k ℓ` (`2 ≤ ℓ`) is `(k!) ^ ℓ`. -/
theorem derangementCount_cycleBlowup (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    derangementCount (cycleBlowup k ℓ) = (k.factorial) ^ ℓ := by
  rw [derangementCount_eq_card_derangementFinset]
  have hfilt : derangementFinset (cycleBlowup k ℓ) =
      (permFinset (cycleBlowup k ℓ)).filter
        (fun f ↦ fixedPerPart k ℓ (by omega) f = 0) := by
    ext f
    simp [mem_derangementFinset_iff, mem_permFinset_iff,
      isDerangement_cycleBlowup_iff_fixedPerPart_eq_zero hℓ]
  rw [hfilt, card_permFinset_fixedPerPart k ℓ 0 hℓ, Nat.choose_zero_right, one_mul, Nat.sub_zero]

/-- The number of permutations in `cycleBlowup k ℓ` (`2 ≤ ℓ`) is
`∑ i ∈ Finset.range (k + 1), (k.choose i * (k - i)!) ^ ℓ`. -/
theorem permCount_cycleBlowup (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    permCount (cycleBlowup k ℓ) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i * (k - i).factorial) ^ ℓ := by
  rw [permCount_eq_card_permFinset]
  have hmaps :
      (permFinset (cycleBlowup k ℓ) : Set (Equiv.Perm (Fin k × Fin ℓ))).MapsTo
        (fun f ↦ fixedPerPart k ℓ (by omega) f) (Finset.range (k + 1)) := fun f _ ↦ by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact fixedPerPart_le (by omega) f
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun i _ ↦ card_permFinset_fixedPerPart k ℓ i hℓ

/-- The derangement-to-permutation ratio of `cycleBlowup k ℓ` (`2 ≤ ℓ`) equals
`(∑ i ∈ Finset.range (k + 1), (1 / (i! : ℝ)) ^ ℓ)⁻¹`. -/
theorem derangementPermRatio_cycleBlowup (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    derangementPermRatio (cycleBlowup k ℓ) =
      (∑ i ∈ Finset.range (k + 1), (1 / (i.factorial : ℝ)) ^ ℓ)⁻¹ := by
  rw [derangementPermRatio_def, derangementCount_cycleBlowup k ℓ hℓ, permCount_cycleBlowup k ℓ hℓ]
  push_cast
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ((k.choose i : ℝ) * ((k - i).factorial : ℝ)) ^ ℓ =
        (k.factorial : ℝ) ^ ℓ * (1 / (i.factorial : ℝ)) ^ ℓ := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfac : (k.choose i : ℝ) * ((k - i).factorial : ℝ) * (i.factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast (by
        calc
          k.choose i * (k - i).factorial * i.factorial =
              k.choose i * i.factorial * (k - i).factorial := by ring
          _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hik)
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hcoeff : (k.choose i : ℝ) * ((k - i).factorial : ℝ) =
        (k.factorial : ℝ) * (1 / (i.factorial : ℝ)) := by
      rw [mul_one_div, eq_div_iff hi_ne]
      exact hfac
    rw [hcoeff, mul_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hk_ne : (k.factorial : ℝ) ^ ℓ ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [div_mul_eq_div_div, div_self hk_ne, one_div]

end CycleBlowupEnumeration

end Papers.arxiv_2101_02995
