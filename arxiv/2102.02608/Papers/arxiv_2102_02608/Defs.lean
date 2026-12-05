module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Coloring
public import PaperLib.InformationTheory.Coding.NonlinearMDSConjecture
public import Mathlib.Basic.Real.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand

/-!
# Foundational Definitions: Prime-Power Ceiling, Colorings, and Erasure Coding Parameters

This module formalizes the prime-power ceiling $[x]_{\mathrm{pp}}$, hypergraph operations
($\kappa_{V,k}$, $\kappa_{n,k}$, $\bar{G}$, $G^{\mathrm{era}}$), strong and $k$-colorings
($\chi(G)$ and $\chi_k(G)$), erasure channel words, and the minimum erasure alphabet parameters
$q_k(G)$ and $q_{k,\mathrm{lin}}(G)$ from Gonen, Langberg, and Sprintson, *Minimizing the
alphabet size in codes with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».nextPrimePow`, `Papers.«arxiv-2102.02608».enextPrimePowSubOne`:
  existence and `sInf` definition of $[x]_{\mathrm{pp}}$ on `ℤ` and $[\chi - 1]_{\mathrm{pp}}$ on
  `ℕ∞`.
* `Papers.«arxiv-2102.02608».completeUniform`, `Papers.«arxiv-2102.02608».completeUniformFin`,
  `Papers.«arxiv-2102.02608».edgeComplement`, `Papers.«arxiv-2102.02608».errorToErasure`:
  $\kappa_{V,k}$, $\kappa_{n,k}$, $\bar{G}$, and $G^{\mathrm{era}}$.
* `Papers.«arxiv-2102.02608».IsStrongColoring`, `Papers.«arxiv-2102.02608».strongChromaticNumber`,
  `Papers.«arxiv-2102.02608».estrongChromaticNumber`, `Papers.«arxiv-2102.02608».IsKColoring`,
  `Papers.«arxiv-2102.02608».kChromaticNumber`: strong and $k$-colorings and their chromatic
  numbers.
* `Papers.«arxiv-2102.02608».erasureWord`, `Papers.«arxiv-2102.02608».overwriteWord`,
  `Papers.«arxiv-2102.02608».IsErasureCodeScheme`,
  `Papers.«arxiv-2102.02608».IsGoodErasureEncoder`,
  `Papers.«arxiv-2102.02608».erasureMinAlphabet`,
  `Papers.«arxiv-2102.02608».linearErasureMinAlphabet`: channel words and minimum erasure alphabet
  parameters $q_k(G)$ and $q_{k,\mathrm{lin}}(G)$.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{def:q_parameter}` (`IsErasureCodeScheme`, `erasureMinAlphabet`,
  `linearErasureMinAlphabet`),
  `\label{def:k_col}` (`IsStrongColoring`, `strongChromaticNumber`, `estrongChromaticNumber`),
  `\label{def:k_col1}` (`IsKColoring`, `kChromaticNumber`),
  `\label{the:reduction_new}` (`nextPrimePow`, `enextPrimePowSubOne`).

## Formalization Notes

* In `\label{def:q_parameter}`, nontriviality of the alphabet (`2 ≤ q`) is imposed explicitly so
  singleton alphabets cannot vacuously decode empty edges.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph

section PrimePowerCeiling

/-- For every integer `x`, there exists a prime power `q : ℕ` with `x ≤ (q : ℤ)`. -/
theorem exists_isPrimePow_ge (x : ℤ) : ∃ q : ℕ, IsPrimePow q ∧ x ≤ (q : ℤ) := by
  obtain ⟨p, hp, _, -⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 x.toNat) (by positivity)
  exact ⟨p, hp.isPrimePow, by omega⟩

/-- The set of natural prime powers greater than or equal to `x : ℤ` is nonempty. -/
theorem nonempty_setOf_isPrimePow_ge (x : ℤ) : {q : ℕ | IsPrimePow q ∧ x ≤ (q : ℤ)}.Nonempty :=
  exists_isPrimePow_ge x

private lemma bddBelow_setOf_isPrimePow_ge (x : ℤ) :
    BddBelow {q : ℕ | IsPrimePow q ∧ x ≤ (q : ℤ)} := OrderBot.bddBelow _

/-- The **prime-power ceiling** `[x]_{pp}`: the smallest prime power `q : ℕ` with `x ≤ (q : ℤ)`. -/
def nextPrimePow (x : ℤ) : ℕ := sInf {q : ℕ | IsPrimePow q ∧ x ≤ (q : ℤ)}
theorem nextPrimePow_def (x : ℤ) : nextPrimePow x = sInf {q : ℕ | IsPrimePow q ∧ x ≤ (q : ℤ)} := rfl

private lemma nextPrimePow_mem (x : ℤ) : IsPrimePow (nextPrimePow x) ∧ x ≤ (nextPrimePow x : ℤ) :=
  csInf_mem (nonempty_setOf_isPrimePow_ge x)

@[simp] theorem isPrimePow_nextPrimePow (x : ℤ) : IsPrimePow (nextPrimePow x) :=
  (nextPrimePow_mem x).1

/-- For every integer `x`, `x ≤ (nextPrimePow x : ℤ)`. -/
theorem le_nextPrimePow (x : ℤ) : x ≤ (nextPrimePow x : ℤ) := (nextPrimePow_mem x).2

/-- `nextPrimePow x` is at most any prime power `q` satisfying `x ≤ (q : ℤ)`. -/
theorem nextPrimePow_le {x : ℤ} {q : ℕ} (hq : IsPrimePow q) (hx : x ≤ (q : ℤ)) :
    nextPrimePow x ≤ q := csInf_le (bddBelow_setOf_isPrimePow_ge x) ⟨hq, hx⟩

/-- For every integer `x`, `2 ≤ nextPrimePow x`. -/
theorem two_le_nextPrimePow (x : ℤ) : 2 ≤ nextPrimePow x := (isPrimePow_nextPrimePow x).two_le

/-- `nextPrimePow` is monotone on `ℤ`. -/
theorem nextPrimePow_mono : Monotone nextPrimePow :=
  fun _ y hxy ↦ nextPrimePow_le (isPrimePow_nextPrimePow y) (hxy.trans (le_nextPrimePow y))

@[simp] theorem nextPrimePow_eq_self {q : ℕ} (hq : IsPrimePow q) : nextPrimePow q = q :=
  le_antisymm (nextPrimePow_le hq le_rfl) (Int.ofNat_le.mp (le_nextPrimePow q))

/-- By Bertrand's postulate, `nextPrimePow n ≤ 2 * n` for every `1 ≤ n`. -/
theorem nextPrimePow_le_two_mul {n : ℕ} (hn : 1 ≤ n) : nextPrimePow n ≤ 2 * n := by
  obtain ⟨p, hp, _, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact (nextPrimePow_le hp.isPrimePow (by omega)).trans hle

@[simp] theorem nextPrimePow_of_le_two {x : ℤ} (hx : x ≤ 2) : nextPrimePow x = 2 :=
  le_antisymm (nextPrimePow_le Nat.prime_two.isPrimePow hx) (two_le_nextPrimePow x)
@[simp] theorem nextPrimePow_three : nextPrimePow 3 = 3 :=
  nextPrimePow_eq_self (q := 3) (by decide : Nat.Prime 3).isPrimePow
@[simp] theorem nextPrimePow_four : nextPrimePow 4 = 4 :=
  nextPrimePow_eq_self (q := 4) ⟨2, 2, Nat.prime_two.prime, by decide, by norm_num⟩
@[simp] theorem nextPrimePow_five : nextPrimePow 5 = 5 :=
  nextPrimePow_eq_self (q := 5) (by decide : Nat.Prime 5).isPrimePow

@[simp] theorem nextPrimePow_six : nextPrimePow 6 = 7 := by
  have hle : nextPrimePow 6 ≤ 7 :=
    nextPrimePow_le (q := 7) (by decide : Nat.Prime 7).isPrimePow (by omega)
  have hge : (6 : ℤ) ≤ (nextPrimePow 6 : ℤ) := le_nextPrimePow 6
  have hne6 : nextPrimePow 6 ≠ 6 := fun h6 ↦ absurd (h6 ▸ isPrimePow_nextPrimePow 6) (by decide)
  omega

/-- Extended prime-power ceiling `[\chi - 1]_{pp}` on `ℕ∞`. -/
def enextPrimePowSubOne : ℕ∞ → ℕ∞ :=
  ENat.recTopCoe ⊤ (fun m : ℕ ↦ (nextPrimePow ((m : ℤ) - 1) : ℕ∞))
theorem enextPrimePowSubOne_def (x : ℕ∞) :
    enextPrimePowSubOne x = ENat.recTopCoe ⊤ (fun m : ℕ ↦ (nextPrimePow ((m : ℤ) - 1) : ℕ∞)) x :=
  rfl
@[simp] theorem enextPrimePowSubOne_top : enextPrimePowSubOne ⊤ = ⊤ := rfl
@[simp] theorem enextPrimePowSubOne_natCast (m : ℕ) :
    enextPrimePowSubOne m = (nextPrimePow ((m : ℤ) - 1) : ℕ∞) := rfl

/-- `enextPrimePowSubOne` is monotone on `ℕ∞`. -/
theorem enextPrimePowSubOne_mono : Monotone enextPrimePowSubOne := by
  intro x y hxy
  rcases y with ⟨⟩ | b
  · exact le_top
  · rcases x with ⟨⟩ | a
    · exact absurd hxy (not_le_of_gt (ENat.natCast_lt_top b))
    · have hab : a ≤ b := Nat.cast_le.mp hxy
      exact Nat.cast_le.mpr (nextPrimePow_mono (by omega))

end PrimePowerCeiling

section ENatInfHelpers

theorem natCast_sInf_eq {S : Set ℕ} (hS : S.Nonempty) :
    ((sInf S : ℕ) : ℕ∞) = sInf ((Nat.cast : ℕ → ℕ∞) '' S) := by
  refine le_antisymm (le_sInf ?_) (sInf_le (Set.mem_image_of_mem Nat.cast (Nat.sInf_mem hS)))
  rintro _ ⟨m, hm, rfl⟩; exact Nat.cast_le.mpr (Nat.sInf_le hm)

theorem sInf_image_natCast_le_natCast_iff {S : Set ℕ} {m : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ (m : ℕ∞) ↔ ∃ q ≤ m, q ∈ S := by
  refine ⟨fun h ↦ ?_, fun ⟨q, hqm, hqS⟩ ↦
    (sInf_le (Set.mem_image_of_mem Nat.cast hqS)).trans (Nat.cast_le.mpr hqm)⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at h
  · rw [← natCast_sInf_eq hne, Nat.cast_le] at h; exact ⟨sInf S, h, Nat.sInf_mem hne⟩

theorem sInf_image_natCast_le_iff_of_upward (S : Set ℕ)
    (hup : ∀ ⦃a b : ℕ⦄, a ≤ b → a ∈ S → b ∈ S) {m : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) ≤ (m : ℕ∞) ↔ m ∈ S := by
  rw [sInf_image_natCast_le_natCast_iff]
  exact ⟨fun ⟨q, hqm, hqS⟩ ↦ hup hqm hqS, fun hm ↦ ⟨m, le_rfl, hm⟩⟩

theorem sInf_image_natCast_lt_top_iff {S : Set ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' S) < ⊤ ↔ S.Nonempty := by
  refine ⟨fun h ↦ ?_, fun hne ↦ by rw [← natCast_sInf_eq hne]; exact ENat.natCast_lt_top _⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at h
  · exact hne

theorem le_sInf_image_natCast_iff {S : Set ℕ} {a : ℕ} :
    (a : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' S) ↔ ∀ q ∈ S, a ≤ q := by
  rw [le_sInf_iff]
  exact ⟨fun h q hq ↦ Nat.cast_le.mp (h (q : ℕ∞) (Set.mem_image_of_mem Nat.cast hq)),
    fun h _ hx ↦ by obtain ⟨q, hq, rfl⟩ := hx; exact Nat.cast_le.mpr (h q hq)⟩

end ENatInfHelpers

section Operations

variable {V : Type*}

/-- The **complete `k`-uniform hypergraph** on a finite vertex type `V`. -/
def completeUniform (k : ℕ) (V : Type*) [Fintype V] : Hypergraph V :=
  (TauCeti.UniformHypergraph.complete k V).toHypergraph
theorem completeUniform_def (k : ℕ) (V : Type*) [Fintype V] :
    completeUniform k V = (TauCeti.UniformHypergraph.complete k V).toHypergraph := rfl
@[simp] theorem completeUniform_vertexSet (k : ℕ) (V : Type*) [Fintype V] :
    V(completeUniform k V) = Set.univ := TauCeti.UniformHypergraph.toHypergraph_vertexSet _

/-- Canonical vertex equivalence `V(completeUniform k V) ≃ V`. -/
def completeUniformVertexEquiv (k : ℕ) (V : Type*) [Fintype V] :
    V(completeUniform k V) ≃ V where
  toFun := Subtype.val
  invFun v := ⟨v, by simp [completeUniform_vertexSet]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

@[simp] theorem completeUniformVertexEquiv_apply (k : ℕ) (V : Type*) [Fintype V]
    (v : V(completeUniform k V)) :
    completeUniformVertexEquiv k V v = v.1 := rfl

@[simp] theorem completeUniformVertexEquiv_symm_apply (k : ℕ) (V : Type*) [Fintype V] (v : V) :
    ((completeUniformVertexEquiv k V).symm v : V) = v := rfl

@[simp, grind =] theorem mem_completeUniform_edgeSet {k : ℕ} {V : Type*} [Fintype V] {e : Set V} :
    e ∈ E(completeUniform k V) ↔ e.ncard = k := by
  have hef : e.Finite := Set.toFinite e
  rw [completeUniform_def, ← Set.Finite.coe_toFinset hef,
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet,
    TauCeti.UniformHypergraph.mem_edges_complete, Set.ncard_coe_finset]

@[simp] theorem completeUniform_isUniform (k : ℕ) (V : Type*) [Fintype V] :
    (completeUniform k V).IsUniform k := TauCeti.UniformHypergraph.isUniform_toHypergraph _
@[simp] theorem completeUniform_size (k : ℕ) (V : Type*) [Fintype V] :
    (completeUniform k V).size = (Fintype.card V).choose k := by
  rw [completeUniform_def, TauCeti.UniformHypergraph.toHypergraph_size,
    TauCeti.UniformHypergraph.card_edges_complete]

/-- The **complete `k`-uniform hypergraph** $\kappa_{n,k}$ on `Fin n`. -/
def completeUniformFin (n k : ℕ) : Hypergraph (Fin n) := completeUniform k (Fin n)
theorem completeUniformFin_def (n k : ℕ) : completeUniformFin n k = completeUniform k (Fin n) := rfl
@[simp] theorem completeUniformFin_vertexSet (n k : ℕ) : V(completeUniformFin n k) = Set.univ :=
  completeUniform_vertexSet k (Fin n)
@[simp, grind =] theorem mem_completeUniformFin_edgeSet {n k : ℕ} {e : Set (Fin n)} :
    e ∈ E(completeUniformFin n k) ↔ e.ncard = k := mem_completeUniform_edgeSet
@[simp] theorem completeUniformFin_isUniform (n k : ℕ) : (completeUniformFin n k).IsUniform k :=
  completeUniform_isUniform k (Fin n)
@[simp] theorem completeUniformFin_size (n k : ℕ) : (completeUniformFin n k).size = n.choose k := by
  rw [completeUniformFin_def, completeUniform_size, Fintype.card_fin]

/-- The **edge-complement hypergraph** $\bar{G} = (V(G), \{V(G) \setminus e \mid e \in E(G)\})$. -/
def edgeComplement (G : Hypergraph V) : Hypergraph V where
  vertexSet := V(G)
  edgeSet := (fun e ↦ V(G) \ e) '' E(G)
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, h⟩ ↦ h ▸ Set.sdiff_subset
theorem edgeComplement_def (G : Hypergraph V) : edgeComplement G =
    { vertexSet := V(G), edgeSet := (fun e ↦ V(G) \ e) '' E(G),
      subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, h⟩ ↦ h ▸ Set.sdiff_subset } := rfl
@[simp] theorem edgeComplement_vertexSet (G : Hypergraph V) : V(edgeComplement G) = V(G) := rfl
/-- The edge set of `edgeComplement G` consists of all complements `V(G) \ e` (`e ∈ E(G)`). -/
theorem edgeComplement_edgeSet (G : Hypergraph V) :
    E(edgeComplement G) = (fun e ↦ V(G) \ e) '' E(G) := rfl
@[simp, grind =] theorem mem_edgeComplement_edgeSet {G : Hypergraph V} {f : Set V} :
    f ∈ E(edgeComplement G) ↔ ∃ e ∈ E(G), V(G) \ e = f := Iff.rfl

@[simp] theorem edgeComplement_edgeComplement (G : Hypergraph V) :
    edgeComplement (edgeComplement G) = G := by
  ext x
  · rfl
  · simp only [mem_edgeComplement_edgeSet, edgeComplement_vertexSet]
    refine ⟨?_, fun hx ↦ ⟨V(G) \ x, ⟨x, hx, rfl⟩,
      Set.sdiff_sdiff_cancel_left (G.subset_vertexSet_of_mem_edgeSet hx)⟩⟩
    rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    rwa [Set.sdiff_sdiff_cancel_left (G.subset_vertexSet_of_mem_edgeSet he)]

/-- The **error-to-erasure hypergraph**
$G^{\mathrm{era}} = (V(G), \{V(G) \setminus (e_1 \cup e_2) \mid e_1 \in E(G), e_2 \in E(G)\})$. -/
def errorToErasure (G : Hypergraph V) : Hypergraph V where
  vertexSet := V(G)
  edgeSet := {f : Set V | ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), V(G) \ (e₁ ∪ e₂) = f}
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ Set.sdiff_subset
theorem errorToErasure_def (G : Hypergraph V) : errorToErasure G =
    { vertexSet := V(G), edgeSet := {f : Set V | ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), V(G) \ (e₁ ∪ e₂) = f},
      subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ Set.sdiff_subset } := rfl
@[simp] theorem errorToErasure_vertexSet (G : Hypergraph V) : V(errorToErasure G) = V(G) := rfl
/-- The edge set of `errorToErasure G` consists of all `V(G) \ (e₁ ∪ e₂)` (`e₁, e₂ ∈ E(G)`). -/
theorem errorToErasure_edgeSet (G : Hypergraph V) :
    E(errorToErasure G) = {f : Set V | ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), V(G) \ (e₁ ∪ e₂) = f} := rfl
@[simp, grind =] theorem mem_errorToErasure_edgeSet {G : Hypergraph V} {f : Set V} :
    f ∈ E(errorToErasure G) ↔ ∃ e₁ ∈ E(G), ∃ e₂ ∈ E(G), V(G) \ (e₁ ∪ e₂) = f := Iff.rfl

end Operations

section Colorings

variable {V : Type*}

private lemma image_val_vertexSubtype_eq {G : Hypergraph V} {e : Set V} (he : e ∈ E(G)) :
    Subtype.val '' {v : V(G) | (v : V) ∈ e} = e := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨_, _, hxe, hax⟩ ↦ hax ▸ hxe,
    fun hx ↦ ⟨x, G.mem_vertexSet_of_mem_edgeSet he hx, hx, rfl⟩⟩

private lemma finite_vertexSubtype_iff {G : Hypergraph V} {e : Set V} (he : e ∈ E(G)) :
    {v : V(G) | (v : V) ∈ e}.Finite ↔ e.Finite := by
  conv_rhs => rw [← image_val_vertexSubtype_eq he]
  exact (Set.finite_image_iff Subtype.val_injective.injOn).symm

private lemma ncard_vertexSubtype_eq {G : Hypergraph V} {e : Set V} (he : e ∈ E(G)) :
    {v : V(G) | (v : V) ∈ e}.ncard = e.ncard := by
  conv_rhs => rw [← image_val_vertexSubtype_eq he]
  exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm

/-- A **strong coloring** of `G` assigns pairwise distinct colors to every edge `e ∈ E(G)`. -/
def IsStrongColoring (G : Hypergraph V) {C : Type*} (g : V(G) → C) : Prop :=
  ∀ e ∈ E(G), Set.InjOn g {v : V(G) | (v : V) ∈ e}
theorem isStrongColoring_def (G : Hypergraph V) {C : Type*} (g : V(G) → C) :
    IsStrongColoring G g ↔ ∀ e ∈ E(G), Set.InjOn g {v : V(G) | (v : V) ∈ e} := Iff.rfl
@[simp, grind =] theorem isStrongColoring_iff {G : Hypergraph V} {C : Type*} {g : V(G) → C} :
    IsStrongColoring G g ↔ ∀ e ∈ E(G), Set.InjOn g {v : V(G) | (v : V) ∈ e} := Iff.rfl

/-- Post-composing a strong coloring with an injective map preserves `IsStrongColoring`. -/
theorem IsStrongColoring.comp_injective {G : Hypergraph V} {C C' : Type*} {g : V(G) → C}
    {f : C → C'} (hg : IsStrongColoring G g) (hf : Function.Injective f) :
    IsStrongColoring G (f ∘ g) :=
  fun e he ↦ hf.injOn.comp (hg e he) (Set.mapsTo_univ _ _)

/-- Every injective coloring on `V(G)` is a strong coloring of `G`. -/
theorem isStrongColoring_of_injective {G : Hypergraph V} {C : Type*} {g : V(G) → C}
    (hg : Function.Injective g) : IsStrongColoring G g := fun _ _ ↦ hg.injOn

/-- The **extended strong chromatic number** $\chi(G) \in \mathbb{N}_\infty$. -/
def estrongChromaticNumber (G : Hypergraph V) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsStrongColoring G g})
theorem estrongChromaticNumber_def (G : Hypergraph V) : estrongChromaticNumber G =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsStrongColoring G g}) := rfl
theorem estrongChromaticNumber_le_natCast_iff {G : Hypergraph V} {m : ℕ} :
    estrongChromaticNumber G ≤ m ↔ ∃ g : V(G) → Fin m, IsStrongColoring G g :=
  sInf_image_natCast_le_iff_of_upward {n : ℕ | ∃ g : V(G) → Fin n, IsStrongColoring G g}
    fun _ _ hab ⟨g, hg⟩ ↦ ⟨Fin.castLE hab ∘ g, hg.comp_injective (Fin.castLE_injective hab)⟩

/-- The **strong chromatic number** $\chi(G) \in \mathbb{N}$ of `G`. -/
def strongChromaticNumber (G : Hypergraph V) : ℕ :=
  sInf {m : ℕ | ∃ g : V(G) → Fin m, IsStrongColoring G g}
theorem strongChromaticNumber_def (G : Hypergraph V) :
    strongChromaticNumber G = sInf {m : ℕ | ∃ g : V(G) → Fin m, IsStrongColoring G g} := rfl

/-- When `V(G)` is finite, `G` admits a finite strong coloring. -/
theorem nonempty_strongColorable (G : Hypergraph V) [Finite V(G)] :
    {m : ℕ | ∃ g : V(G) → Fin m, IsStrongColoring G g}.Nonempty := by
  let _ := Fintype.ofFinite V(G)
  exact ⟨Fintype.card V(G), Fintype.equivFin V(G),
    isStrongColoring_of_injective (Fintype.equivFin V(G)).injective⟩

@[simp] theorem natCast_strongChromaticNumber (G : Hypergraph V) [Finite V(G)] :
    (strongChromaticNumber G : ℕ∞) = estrongChromaticNumber G :=
  natCast_sInf_eq (nonempty_strongColorable G)

/-- When `V(G)` is finite, there exists a strong coloring `V(G) → Fin (strongChromaticNumber G)`. -/
theorem exists_isStrongColoring_strongChromaticNumber (G : Hypergraph V) [Finite V(G)] :
    ∃ g : V(G) → Fin (strongChromaticNumber G), IsStrongColoring G g :=
  Nat.sInf_mem (nonempty_strongColorable G)

/-- When `V(G)` is finite, `strongChromaticNumber G ≤ m` iff `G` has an `m`-color strong
coloring. -/
theorem strongChromaticNumber_le_iff (G : Hypergraph V) [Finite V(G)] {m : ℕ} :
    strongChromaticNumber G ≤ m ↔ ∃ g : V(G) → Fin m, IsStrongColoring G g := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_strongChromaticNumber G,
    estrongChromaticNumber_le_natCast_iff]

/-- A **`k`-coloring** of `G` assigns at least `k` distinct colors to every edge `e ∈ E(G)`. -/
def IsKColoring (G : Hypergraph V) {C : Type*} (k : ℕ) (g : V(G) → C) : Prop :=
  ∀ e ∈ E(G),
    (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧ k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard
theorem isKColoring_def (G : Hypergraph V) {C : Type*} (k : ℕ) (g : V(G) → C) :
    IsKColoring G k g ↔ ∀ e ∈ E(G),
      (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧ k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard := Iff.rfl
@[simp, grind =] theorem isKColoring_iff {G : Hypergraph V} {C : Type*} {k : ℕ} {g : V(G) → C} :
    IsKColoring G k g ↔ ∀ e ∈ E(G),
      (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧ k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard := Iff.rfl

/-- Post-composing a `k`-coloring with an injective map preserves `IsKColoring`. -/
theorem IsKColoring.comp_injective {G : Hypergraph V} {C C' : Type*} {k : ℕ} {g : V(G) → C}
    {f : C → C'} (hg : IsKColoring G k g) (hf : Function.Injective f) :
    IsKColoring G k (f ∘ g) := fun e he ↦ by
  obtain ⟨hfin, hk⟩ := hg e he
  rw [Set.image_comp, Set.ncard_image_of_injective _ hf]; exact ⟨hfin.image f, hk⟩

/-- Bridge between `IsKColoring` on `c ∘ Subtype.val` and `IsConstrainedColoring k G.order c`. -/
theorem isKColoring_comp_subtypeVal_iff_isConstrainedColoring {G : Hypergraph V} [Finite V(G)]
    {C : Type*} {k : ℕ} {c : V → C} :
    IsKColoring G k (c ∘ Subtype.val) ↔ G.IsConstrainedColoring k G.order c := by
  rw [isKColoring_def, isConstrainedColoring_iff]
  refine forall₂_congr fun e he ↦ ?_
  rw [Set.image_comp, image_val_vertexSubtype_eq he]
  refine ⟨fun ⟨hfin, hk⟩ ↦ ⟨hfin, hk, ?_⟩, fun ⟨hfin, hk, _⟩ ↦ ⟨hfin, hk⟩⟩
  have hV : V(G).Finite := Set.toFinite V(G)
  rw [order_def]
  exact (Set.ncard_image_le (G.finite_of_mem_edgeSet hV he)).trans
    (Set.ncard_le_ncard (G.subset_vertexSet_of_mem_edgeSet he) hV)

/-- The **`k`-chromatic number** $\chi_k(G) \in \mathbb{N}_\infty$. -/
def kChromaticNumber (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsKColoring G k g})
theorem kChromaticNumber_def (G : Hypergraph V) (k : ℕ) : kChromaticNumber G k =
    sInf ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | ∃ g : V(G) → Fin m, IsKColoring G k g}) := rfl
theorem kChromaticNumber_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    kChromaticNumber G k ≤ m ↔ ∃ g : V(G) → Fin m, IsKColoring G k g :=
  sInf_image_natCast_le_iff_of_upward {n : ℕ | ∃ g : V(G) → Fin n, IsKColoring G k g}
    fun _ _ hab ⟨g, hg⟩ ↦ ⟨Fin.castLE hab ∘ g, hg.comp_injective (Fin.castLE_injective hab)⟩

/-- When `V(G)` is finite, `kChromaticNumber G k < ⊤` iff every `e ∈ E(G)` has size `≥ k`. -/
theorem kChromaticNumber_lt_top_iff {G : Hypergraph V} [Finite V(G)] {k : ℕ} :
    kChromaticNumber G k < ⊤ ↔ ∀ e ∈ E(G), k ≤ e.ncard := by
  rw [kChromaticNumber_def, sInf_image_natCast_lt_top_iff]
  refine ⟨fun ⟨_, g, hg⟩ e he ↦ ((hg e he).2.trans (Set.ncard_image_le (Set.toFinite _))).trans_eq
    (ncard_vertexSubtype_eq he), fun h ↦ ?_⟩
  let _ := Fintype.ofFinite V(G)
  refine ⟨Fintype.card V(G), Fintype.equivFin V(G), fun e he ↦ ⟨Set.toFinite _, ?_⟩⟩
  rw [Set.ncard_image_of_injective _ (Fintype.equivFin V(G)).injective, ncard_vertexSubtype_eq he]
  exact h e he

/-- When `V(G)` is finite, `kChromaticNumber G k = ⊤` iff `G` has an edge of size `< k`. -/
theorem kChromaticNumber_eq_top_iff {G : Hypergraph V} [Finite V(G)] {k : ℕ} :
    kChromaticNumber G k = ⊤ ↔ ∃ e ∈ E(G), e.ncard < k := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, kChromaticNumber_lt_top_iff]; push Not; rfl

/-- On a `k`-uniform hypergraph, `k`-colorings coincide with strong colorings. -/
theorem isKColoring_iff_isStrongColoring_of_isUniform {G : Hypergraph V} {k : ℕ}
    (hu : G.IsUniform k) {C : Type*} {g : V(G) → C} :
    IsKColoring G k g ↔ IsStrongColoring G g := by
  rw [isKColoring_def, isStrongColoring_def]
  refine forall₂_congr fun e he ↦ ?_
  have hsfin := (finite_vertexSubtype_iff he).mpr (hu.finite_of_mem he)
  have hscard := (ncard_vertexSubtype_eq he).trans (hu.ncard_eq he)
  exact ⟨fun ⟨_, hk⟩ ↦
      (Set.ncard_image_iff hsfin).mp (le_antisymm (Set.ncard_image_le hsfin) (hscard ▸ hk)),
    fun hinj ↦ ⟨hsfin.image g, by rw [hinj.ncard_image, hscard]⟩⟩

/-- When `V(G)` is finite and every edge has size `≥ k`,
`kChromaticNumber G k ≤ estrongChromaticNumber G`. -/
theorem kChromaticNumber_le_estrongChromaticNumber {G : Hypergraph V} [Finite V(G)] {k : ℕ}
    (h : ∀ e ∈ E(G), k ≤ e.ncard) : kChromaticNumber G k ≤ estrongChromaticNumber G := by
  rw [estrongChromaticNumber_def, le_sInf_iff]; rintro _ ⟨_, ⟨g, hg⟩, rfl⟩
  exact kChromaticNumber_le_natCast_iff.mpr ⟨g, fun e he ↦ ⟨Set.toFinite _, by
    rw [(hg e he).ncard_image, ncard_vertexSubtype_eq he]; exact h e he⟩⟩

/-- On a `k`-uniform hypergraph, `kChromaticNumber G k = estrongChromaticNumber G`. -/
theorem kChromaticNumber_eq_estrongChromaticNumber_of_isUniform {G : Hypergraph V} {k : ℕ}
    (hu : G.IsUniform k) : kChromaticNumber G k = estrongChromaticNumber G := by
  simp_rw [kChromaticNumber_def, estrongChromaticNumber_def,
    isKColoring_iff_isStrongColoring_of_isUniform hu]

/-- For `2 ≤ k ≤ Fintype.card V`, `strongChromaticNumber (completeUniform k V) = Fintype.card V`. -/
theorem strongChromaticNumber_completeUniform {k : ℕ} {V : Type*} [Fintype V]
    (hk2 : 2 ≤ k) (hkV : k ≤ Fintype.card V) :
    strongChromaticNumber (completeUniform k V) = Fintype.card V := by
  classical
  refine le_antisymm ((strongChromaticNumber_le_iff _).mpr ⟨fun v ↦ Fintype.equivFin V v.1,
    isStrongColoring_of_injective ((Fintype.equivFin V).injective.comp Subtype.val_injective)⟩) ?_
  obtain ⟨g, hg⟩ := exists_isStrongColoring_strongChromaticNumber (completeUniform k V)
  have hinj : Function.Injective g := fun u v huv ↦ by
    by_contra hne
    have hpair : ({u.1, v.1} : Set V).ncard = 2 := Set.ncard_pair fun h ↦ hne (Subtype.ext h)
    obtain ⟨r, hr_sub, hr_card⟩ := Set.exists_subset_card_eq
      (show k - 2 ≤ ((Set.univ : Set V) \ {u.1, v.1}).ncard by
        rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
          Nat.card_eq_fintype_card, hpair]; omega)
    have hdisj : Disjoint ({u.1, v.1} : Set V) r :=
      Set.disjoint_left.mpr fun _ hx hxr ↦ (hr_sub hxr).2 hx
    have he_card : ({u.1, v.1} ∪ r).ncard = k := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hpair, hr_card]; omega
    exact hne (hg _ (mem_completeUniform_edgeSet.mpr he_card)
      (Set.mem_union_left r (Set.mem_insert u.1 _))
      (Set.mem_union_left r (Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1))) huv)
  let _ := Fintype.ofFinite V(completeUniform k V)
  have hcard := Fintype.card_le_of_injective g hinj
  rwa [Fintype.card_congr (completeUniformVertexEquiv k V), Fintype.card_fin] at hcard

@[simp] theorem kChromaticNumber_completeUniformFin {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    kChromaticNumber (completeUniformFin n k) k = n := by
  rw [kChromaticNumber_eq_estrongChromaticNumber_of_isUniform (completeUniformFin_isUniform n k),
    ← natCast_strongChromaticNumber, completeUniformFin_def,
    strongChromaticNumber_completeUniform hk2 (by rwa [Fintype.card_fin]), Fintype.card_fin]

end Colorings

section ChannelWords

variable {V : Type*}

/-- **Erasure word** $C_e(m)$: retains `some (c v)` on `e` and outputs `none` ($\perp$) outside
`e`. -/
def erasureWord (G : Hypergraph V) (e : Set V) {F : Type*} (c : V(G) → F) : V(G) → Option F :=
  fun v : V(G) ↦ @ite _ ((v : V) ∈ e) (Classical.propDecidable _) (some (c v)) none
theorem erasureWord_def (G : Hypergraph V) (e : Set V) {F : Type*} (c : V(G) → F) :
    erasureWord G e c =
      fun v : V(G) ↦ @ite _ ((v : V) ∈ e) (Classical.propDecidable _) (some (c v)) none := rfl
@[simp, grind =] theorem erasureWord_of_mem {G : Hypergraph V} {e : Set V} {F : Type*}
    (c : V(G) → F) {v : V(G)} (hv : (v : V) ∈ e) : erasureWord G e c v = some (c v) := by
  simp [erasureWord_def, hv]
@[simp, grind =] theorem erasureWord_of_notMem {G : Hypergraph V} {e : Set V} {F : Type*}
    (c : V(G) → F) {v : V(G)} (hv : (v : V) ∉ e) : erasureWord G e c v = none := by
  simp [erasureWord_def, hv]

/-- Equality of erasure words `erasureWord G e c₁ = erasureWord G e c₂` iff `c₁` and `c₂` agree on
`e`. -/
theorem erasureWord_eq_iff {G : Hypergraph V} {e : Set V} {F : Type*} {c₁ c₂ : V(G) → F} :
    erasureWord G e c₁ = erasureWord G e c₂ ↔ ∀ v : V(G), (v : V) ∈ e → c₁ v = c₂ v := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun v ↦ by by_cases hv : (v : V) ∈ e <;> simp [hv, h v]⟩
  have hv' := congrFun h v; rw [erasureWord_of_mem c₁ hv, erasureWord_of_mem c₂ hv] at hv'
  exact Option.some.inj hv'

/-- **Overwritten word** $c \diamond_e v$: replaces `c` with `v` on `e` and retains `c` outside
`e`. -/
def overwriteWord (G : Hypergraph V) (e : Set V) {F : Type*} (c v : V(G) → F) : V(G) → F :=
  fun i : V(G) ↦ @ite _ ((i : V) ∈ e) (Classical.propDecidable _) (v i) (c i)
theorem overwriteWord_def (G : Hypergraph V) (e : Set V) {F : Type*} (c v : V(G) → F) :
    overwriteWord G e c v =
      fun i : V(G) ↦ @ite _ ((i : V) ∈ e) (Classical.propDecidable _) (v i) (c i) := rfl
@[simp, grind =] theorem overwriteWord_of_mem {G : Hypergraph V} {e : Set V} {F : Type*}
    (c v : V(G) → F) {i : V(G)} (hi : (i : V) ∈ e) : overwriteWord G e c v i = v i := by
  simp [overwriteWord_def, hi]
@[simp, grind =] theorem overwriteWord_of_notMem {G : Hypergraph V} {e : Set V} {F : Type*}
    (c v : V(G) → F) {i : V(G)} (hi : (i : V) ∉ e) : overwriteWord G e c v i = c i := by
  simp [overwriteWord_def, hi]
@[simp] theorem overwriteWord_self (G : Hypergraph V) (e : Set V) {F : Type*} (c : V(G) → F) :
    overwriteWord G e c c = c := by ext i; by_cases hi : (i : V) ∈ e <;> simp [hi]

end ChannelWords

section ErasureCoding

variable {V : Type*}

/-- An **erasure coding scheme** `(C, D)` for `G` decodes every `m : Fin k → F` from
`erasureWord G e (C m)` for every `e ∈ E(G)`. -/
def IsErasureCodeScheme (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → Option F) → (Fin k → F)) : Prop :=
  ∀ e ∈ E(G), ∀ m : Fin k → F, D (erasureWord G e (C m)) = m
theorem isErasureCodeScheme_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) (D : (V(G) → Option F) → (Fin k → F)) :
    IsErasureCodeScheme G k C D ↔ ∀ e ∈ E(G), ∀ m : Fin k → F, D (erasureWord G e (C m)) = m :=
  Iff.rfl

/-- An encoder `C` is a **good erasure encoder** for `G` if `∃ D, IsErasureCodeScheme G k C D`. -/
def IsGoodErasureEncoder (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) : Prop := ∃ D, IsErasureCodeScheme G k C D
theorem isGoodErasureEncoder_def (G : Hypergraph V) {F : Type*} (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) :
    IsGoodErasureEncoder G k C ↔ ∃ D, IsErasureCodeScheme G k C D := Iff.rfl

/-- **Injectivity characterization of good erasure encoders** over `[Nonempty F]`. -/
theorem isGoodErasureEncoder_iff_injective (G : Hypergraph V) {F : Type*} [Nonempty F] (k : ℕ)
    (C : (Fin k → F) → (V(G) → F)) :
    IsGoodErasureEncoder G k C ↔
      ∀ e ∈ E(G),
        Function.Injective (fun (m : Fin k → F) (v : {x : V(G) // (x : V) ∈ e}) ↦ C m v.1) := by
  refine ⟨fun ⟨D, hD⟩ e he m₁ m₂ hm ↦ ?_, fun hinj ↦ ?_⟩
  · have hw := erasureWord_eq_iff.mpr fun v hv ↦ congrFun hm ⟨v, hv⟩
    rw [← hD e he m₁, hw, hD e he m₂]
  · refine ⟨fun y ↦ Classical.epsilon
      (fun m : Fin k → F ↦ ∀ x : V(G), y x ≠ none → y x = some (C m x)), fun e he m₀ ↦ ?_⟩
    set y := erasureWord G e (C m₀)
    have hspec := Classical.epsilon_spec (p := fun m : Fin k → F ↦
      ∀ x : V(G), y x ≠ none → y x = some (C m x)) ⟨m₀, fun x hx ↦ by
        by_cases hxe : (x : V) ∈ e
        · exact erasureWord_of_mem (C m₀) hxe
        · exact absurd (erasureWord_of_notMem (C m₀) hxe) hx⟩
    refine hinj e he (funext fun v ↦ ?_)
    have hv_some : y v.1 = some (C m₀ v.1) := erasureWord_of_mem (C m₀) v.2
    exact Option.some.inj ((hspec v.1 (by simp [hv_some])).symm.trans hv_some)

/-- For an `F`-linear encoder `C` over a field `F`, `IsGoodErasureEncoder G k C` holds iff every
`e ∈ E(G)` admits an `F`-linear left-inverse decoder `D_e`. -/
theorem isGoodErasureEncoder_linear_iff_exists_linear_leftInverse (G : Hypergraph V)
    {F : Type*} [Field F] (k : ℕ) (C : (Fin k → F) →ₗ[F] (V(G) → F)) :
    IsGoodErasureEncoder G k C ↔
      ∀ e ∈ E(G), ∃ D_e : ({x : V(G) // (x : V) ∈ e} → F) →ₗ[F] (Fin k → F),
        ∀ m : Fin k → F, D_e (fun v ↦ C m v.1) = m := by
  rw [isGoodErasureEncoder_iff_injective]; refine forall₂_congr fun e _ ↦ ?_
  let res : (Fin k → F) →ₗ[F] ({x : V(G) // (x : V) ∈ e} → F) :=
    (LinearMap.funLeft F F (Subtype.val : {x : V(G) // (x : V) ∈ e} → V(G))).comp C
  change Function.Injective res ↔ ∃ D_e : _ →ₗ[F] _, ∀ m, D_e (res m) = m
  exact ⟨fun hinj ↦ let ⟨D_e, hcomp⟩ :=
      res.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    ⟨D_e, fun m ↦ DFunLike.congr_fun hcomp m⟩,
    fun ⟨D_e, hleft⟩ m₁ m₂ hm ↦ by rw [← hleft m₁, hm, hleft m₂]⟩

/-- Transport of `IsGoodErasureEncoder` along an alphabet bijection `σ : F ≃ F'`. -/
theorem IsGoodErasureEncoder.map_equiv {G : Hypergraph V} {F F' : Type*} {k : ℕ}
    {C : (Fin k → F) → (V(G) → F)} (hC : IsGoodErasureEncoder G k C) (σ : F ≃ F') :
    IsGoodErasureEncoder G k (fun m v ↦ σ (C (σ.symm ∘ m) v)) := by
  obtain ⟨D, hD⟩ := hC
  refine ⟨fun y ↦ σ ∘ D (fun v ↦ (y v).map σ.symm), fun e he m ↦ ?_⟩
  dsimp only
  have hmap : (fun v ↦ (erasureWord G e (fun u ↦ σ (C (σ.symm ∘ m) u)) v).map σ.symm) =
      erasureWord G e (C (σ.symm ∘ m)) := by ext v; by_cases hv : (v : V) ∈ e <;> simp [hv]
  rw [hmap, hD e he (σ.symm ∘ m)]; ext i; simp

/-- Transport of a linear encoder along a ring isomorphism `σ : R ≃+* S`. -/
def transportLinearEncoder {R S ι : Type*} [Semiring R] [Semiring S] (σ : R ≃+* S)
    {k : ℕ} (C : (Fin k → R) →ₗ[R] (ι → R)) : (Fin k → S) →ₗ[S] (ι → S) where
  toFun m v := σ (C (fun i ↦ σ.symm (m i)) v)
  map_add' m₁ m₂ := by
    ext v; have h : (fun i ↦ σ.symm ((m₁ + m₂) i)) =
      (fun i ↦ σ.symm (m₁ i)) + (fun i ↦ σ.symm (m₂ i)) := by ext i; simp
    rw [h, map_add, Pi.add_apply, map_add]; rfl
  map_smul' a m := by
    ext v; have h : (fun i ↦ σ.symm ((a • m) i)) = σ.symm a • (fun i ↦ σ.symm (m i)) := by
      ext i; simp
    rw [h, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]; rfl

/-- Any finite field `F` is ring-isomorphic to a canonical `Type 0` finite field `K`. -/
theorem exists_small_field_ringEquiv (F : Type*) [Field F] [Fintype F] :
    ∃ (K : Type) (_ : Field K) (hFinK : Fintype K) (_ : F ≃+* K),
      @Fintype.card K hFinK = Fintype.card F := by
  obtain ⟨p, _, m, hp, hcardF⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let σ : F ≃+* GaloisField p m.1 :=
    (GaloisField.algEquivGaloisFieldOfFintype p m.1 hcardF).toRingEquiv
  let hFinK : Fintype (GaloisField p m.1) := Fintype.ofFinite (GaloisField p m.1)
  exact ⟨GaloisField p m.1, inferInstance, hFinK, σ, Fintype.card_congr σ.toEquiv.symm⟩

/-- The **minimum erasure alphabet size** $q_k(G) \in \mathbb{N}_\infty$. -/
def erasureMinAlphabet (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) ''
    {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErasureEncoder G k C})
theorem erasureMinAlphabet_def (G : Hypergraph V) (k : ℕ) :
    erasureMinAlphabet G k = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {q : ℕ | 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErasureEncoder G k C}) := rfl

/-- The **minimum linear erasure alphabet size** $q_{k,\mathrm{lin}}(G) \in \mathbb{N}_\infty$. -/
def linearErasureMinAlphabet (G : Hypergraph V) (k : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F),
    Fintype.card F = q ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErasureEncoder G k C})
theorem linearErasureMinAlphabet_def (G : Hypergraph V) (k : ℕ) :
    linearErasureMinAlphabet G k = sInf ((Nat.cast : ℕ → ℕ∞) ''
      {q : ℕ | ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Fintype.card F = q ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErasureEncoder G k C}) := rfl

theorem erasureMinAlphabet_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    erasureMinAlphabet G k ≤ m ↔
      ∃ q ≤ m, 2 ≤ q ∧ ∃ C : (Fin k → Fin q) → (V(G) → Fin q), IsGoodErasureEncoder G k C :=
  sInf_image_natCast_le_natCast_iff

/-- Universe-polymorphic upper bound on `erasureMinAlphabet G k`. -/
theorem erasureMinAlphabet_le_card_of_isGoodErasureEncoder {G : Hypergraph V} {F : Type*}
    [Fintype F] [Nontrivial F] {k : ℕ} {C : (Fin k → F) → (V(G) → F)}
    (hC : IsGoodErasureEncoder G k C) : erasureMinAlphabet G k ≤ Fintype.card F :=
  erasureMinAlphabet_le_natCast_iff.mpr
    ⟨Fintype.card F, le_rfl, Fintype.one_lt_card, _, hC.map_equiv (Fintype.equivFin F)⟩

theorem linearErasureMinAlphabet_le_natCast_iff {G : Hypergraph V} {k m : ℕ} :
    linearErasureMinAlphabet G k ≤ m ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F),
        Fintype.card F ≤ m ∧ ∃ C : (Fin k → F) →ₗ[F] (V(G) → F), IsGoodErasureEncoder G k C := by
  rw [linearErasureMinAlphabet_def, sInf_image_natCast_le_natCast_iff]
  exact ⟨fun ⟨_, hqm, F, hF, hFin, hq, C, hC⟩ ↦ ⟨F, hF, hFin, hq.trans_le hqm, C, hC⟩,
    fun ⟨F, hF, hFin, hcard, C, hC⟩ ↦ ⟨@Fintype.card F hFin, hcard, F, hF, hFin, rfl, C, hC⟩⟩

/-- Universe-polymorphic upper bound on `linearErasureMinAlphabet G k`. -/
theorem linearErasureMinAlphabet_le_card_of_isGoodErasureEncoder {G : Hypergraph V} {F : Type*}
    [Field F] [Fintype F] {k : ℕ} {C : (Fin k → F) →ₗ[F] (V(G) → F)}
    (hC : IsGoodErasureEncoder G k C) : linearErasureMinAlphabet G k ≤ Fintype.card F := by
  obtain ⟨K, hFK, hFinK, σ, hcard⟩ := exists_small_field_ringEquiv F
  exact linearErasureMinAlphabet_le_natCast_iff.mpr
    ⟨K, hFK, hFinK, hcard.le, transportLinearEncoder σ C, hC.map_equiv σ.toEquiv⟩

/-- The minimum erasure alphabet size `erasureMinAlphabet G k` is at least `2`. -/
theorem two_le_erasureMinAlphabet (G : Hypergraph V) (k : ℕ) : 2 ≤ erasureMinAlphabet G k :=
  (le_sInf_image_natCast_iff (a := 2)).mpr fun _ hq ↦ hq.1

/-- `erasureMinAlphabet G k` never exceeds `linearErasureMinAlphabet G k`. -/
theorem erasureMinAlphabet_le_linearErasureMinAlphabet (G : Hypergraph V) (k : ℕ) :
    erasureMinAlphabet G k ≤ linearErasureMinAlphabet G k := by
  rw [linearErasureMinAlphabet_def, le_sInf_iff]
  rintro _ ⟨_, ⟨F, hF, hFin, rfl, C, hC⟩, rfl⟩
  exact @erasureMinAlphabet_le_card_of_isGoodErasureEncoder _ G F hFin hF.toNontrivial k C hC

end ErasureCoding

end Papers.arxiv_2102_02608
