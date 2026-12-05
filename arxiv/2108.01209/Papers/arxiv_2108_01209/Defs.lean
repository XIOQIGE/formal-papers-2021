module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Vázquez-Ávila, "On ($1,C_4$)
   one-factorization and two orthogonal ($2,C_4$) one-factorization of complete graphs",
   arXiv:2108.01209, https://arxiv.org/abs/2108.01209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Sym2

/-!
# Factorizations, Group Starters, Strong Starters, and Orthogonality

This module provides the graph-factorization and additive-group starter foundations for
`arXiv:2108.01209` (*On $(1,C_4)$ one-factorization and two orthogonal $(2,C_4)$ one-factorization
of complete graphs* by Adrián Vázquez-Ávila):

1. Orthogonal $1$-factorizations, $(l, C_k)$ $1$-factorizations, $C_k$-free $1$-factorizations,
   orthogonal $(l, C_k)$ $1$-factorizations, and uniform $1$-factorizations of finite graphs,
   together with graph-isomorphism and index-equivalence transport.
2. Starters, strong starters, starter negation, and orthogonal starters in finite additive abelian
   groups of odd order, induced $1$-factorizations of $K_{\Gamma \cup \{\infty\}}$, and Horton's
   theorem that a strong starter $S$ is orthogonal to $-S$.

## Main declarations

* `Papers.arxiv_2108_01209.AreOrthogonalOneFactorizations`,
  `Papers.arxiv_2108_01209.IsLCkOneFactorization`,
  `Papers.arxiv_2108_01209.IsCkFreeOneFactorization`,
  `Papers.arxiv_2108_01209.AreOrthogonalLCkOneFactorizations`,
  `Papers.arxiv_2108_01209.IsUniformOneFactorization`,
  `Papers.arxiv_2108_01209.iso_copyCount_eq`,
  `Papers.arxiv_2108_01209.IsUniformOneFactorization.isLCkOneFactorization_of_pair`.
* `Papers.arxiv_2108_01209.IsGroupStarter`, `Papers.arxiv_2108_01209.pairSum`,
  `Papers.arxiv_2108_01209.IsStrongStarter`, `Papers.arxiv_2108_01209.negStarter`,
  `Papers.arxiv_2108_01209.AreOrthogonalStarters`,
  `Papers.arxiv_2108_01209.IsGroupStarter.factor`,
  `Papers.arxiv_2108_01209.IsGroupStarter.isKFactorization_factor`,
  `Papers.arxiv_2108_01209.AreOrthogonalStarters.areOrthogonalOneFactorizations`,
  `Papers.arxiv_2108_01209.IsStrongStarter.areOrthogonalStarters_negStarter`.

## Source correspondence

* Section 1 (`main.tex` lines 82–102): factorizations, starters, strong starters, and Horton's
  orthogonal negation theorem (`IsStrongStarter.areOrthogonalStarters_negStarter`).
* Section 2 (`main.tex` lines 137–145): uniform $1$-factorizations (`IsUniformOneFactorization`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_01209

open SimpleGraph

/-! ### 1. Orthogonal, `(l, C_k)`, and Uniform 1-Factorizations -/

section GraphFactorizations

variable {V W ι κ ι' κ' : Type*}

/-- Two `1`-factorizations `F` and `H` of `G` are **orthogonal** if every pair of factors
`F i` and `H j` shares at most one edge. -/
def AreOrthogonalOneFactorizations (G : SimpleGraph V) (F : ι → SimpleGraph V)
    (H : κ → SimpleGraph V) : Prop :=
  G.IsKFactorization 1 F ∧ G.IsKFactorization 1 H ∧ ∀ i j, ((F i ⊓ H j).edgeSet).Subsingleton

/-- Definitional expansion of `AreOrthogonalOneFactorizations`. -/
theorem areOrthogonalOneFactorizations_def (G : SimpleGraph V) (F : ι → SimpleGraph V)
    (H : κ → SimpleGraph V) :
    AreOrthogonalOneFactorizations G F H =
      (G.IsKFactorization 1 F ∧ G.IsKFactorization 1 H ∧
        ∀ i j, ((F i ⊓ H j).edgeSet).Subsingleton) :=
  rfl

/-- Logical characterization of `AreOrthogonalOneFactorizations`. -/
@[simp, grind =]
theorem areOrthogonalOneFactorizations_iff {G : SimpleGraph V} {F : ι → SimpleGraph V}
    {H : κ → SimpleGraph V} :
    AreOrthogonalOneFactorizations G F H ↔
      G.IsKFactorization 1 F ∧ G.IsKFactorization 1 H ∧
        ∀ i j, ((F i ⊓ H j).edgeSet).Subsingleton :=
  Iff.rfl

/-- Orthogonality of `1`-factorizations is symmetric in the two factorizations. -/
theorem AreOrthogonalOneFactorizations.symm {G : SimpleGraph V} {F : ι → SimpleGraph V}
    {H : κ → SimpleGraph V} (h : AreOrthogonalOneFactorizations G F H) :
    AreOrthogonalOneFactorizations G H F :=
  ⟨h.2.1, h.1, fun j i ↦ by simpa [inf_comm] using h.2.2 i j⟩

/-- Reindexing orthogonal `1`-factorizations along index equivalences. -/
theorem AreOrthogonalOneFactorizations.comp_equiv {G : SimpleGraph V} {F : ι → SimpleGraph V}
    {H : κ → SimpleGraph V} (h : AreOrthogonalOneFactorizations G F H)
    (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    AreOrthogonalOneFactorizations G (F ∘ e₁) (H ∘ e₂) :=
  ⟨h.1.comp_equiv e₁, h.2.1.comp_equiv e₂, fun i j ↦ h.2.2 (e₁ i) (e₂ j)⟩

/-- Transporting orthogonal `1`-factorizations along a graph isomorphism `e : G ≃g G'`. -/
theorem AreOrthogonalOneFactorizations.congr {G : SimpleGraph V} {G' : SimpleGraph W}
    {F : ι → SimpleGraph V} {H : κ → SimpleGraph V}
    (h : AreOrthogonalOneFactorizations G F H) (e : G ≃g G') :
    AreOrthogonalOneFactorizations G'
      (fun i ↦ (F i).map e.toEquiv.toEmbedding)
      (fun j ↦ (H j).map e.toEquiv.toEmbedding) := by
  refine ⟨h.1.congr e, h.2.1.congr e, fun i j ↦ ?_⟩
  have hmap : ((F i).map e.toEquiv.toEmbedding ⊓ (H j).map e.toEquiv.toEmbedding) =
      (F i ⊓ H j).map e.toEquiv.toEmbedding := by
    ext x y
    simp only [inf_adj, map_adj]
    constructor
    · rintro ⟨⟨a₁, b₁, h₁, ha₁, hb₁⟩, ⟨a₂, b₂, h₂, ha₂, hb₂⟩⟩
      obtain rfl := e.injective (ha₁.trans ha₂.symm)
      obtain rfl := e.injective (hb₁.trans hb₂.symm)
      exact ⟨a₁, b₁, ⟨h₁, h₂⟩, ha₁, hb₁⟩
    · rintro ⟨a, b, ⟨h₁, h₂⟩, ha, hb⟩
      exact ⟨⟨a, b, h₁, ha, hb⟩, ⟨a, b, h₂, ha, hb⟩⟩
  rw [hmap, edgeSet_map]
  exact (h.2.2 i j).image _

/-- Finite-graph characterization of `AreOrthogonalOneFactorizations` via `edgeFinset.card ≤ 1`. -/
theorem areOrthogonalOneFactorizations_iff_card_edgeFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : ι → SimpleGraph V} {H : κ → SimpleGraph V}
    [∀ i, DecidableRel (F i).Adj] [∀ j, DecidableRel (H j).Adj] :
    AreOrthogonalOneFactorizations G F H ↔
      G.IsKFactorization 1 F ∧ G.IsKFactorization 1 H ∧
        ∀ i j, (F i ⊓ H j).edgeFinset.card ≤ 1 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  rw [Finset.card_le_one]
  exact ⟨fun h e₁ he₁ e₂ he₂ ↦ h (mem_edgeFinset.mp he₁) (mem_edgeFinset.mp he₂),
    fun h e₁ he₁ e₂ he₂ ↦ h e₁ (mem_edgeFinset.mpr he₁) e₂ (mem_edgeFinset.mpr he₂)⟩

/-- Characterization of `AreOrthogonalOneFactorizations` via `Sym2 V` edge uniqueness. -/
theorem areOrthogonalOneFactorizations_iff_unique {G : SimpleGraph V}
    {F : ι → SimpleGraph V} {H : κ → SimpleGraph V} :
    AreOrthogonalOneFactorizations G F H ↔
      G.IsKFactorization 1 F ∧ G.IsKFactorization 1 H ∧
        ∀ i j, ∀ e₁ ∈ (F i ⊓ H j).edgeSet, ∀ e₂ ∈ (F i ⊓ H j).edgeSet, e₁ = e₂ :=
  Iff.rfl

/-- A `1`-factorization `F` of a finite graph `G` is **`(l, C_k)`** if `k ≥ 4`, `l * k ≤ |V|`,
and the union `F i ⊔ F j` of any two distinct factors contains exactly `l` copies of the
`k`-cycle `cycleGraph k`. -/
def IsLCkOneFactorization [Fintype V] (G : SimpleGraph V) (l k : ℕ) (F : ι → SimpleGraph V) :
    Prop :=
  4 ≤ k ∧ l * k ≤ Fintype.card V ∧ G.IsKFactorization 1 F ∧
    ∀ ⦃i j : ι⦄, i ≠ j → (F i ⊔ F j).copyCount (cycleGraph k) = l

/-- Definitional expansion of `IsLCkOneFactorization`. -/
theorem isLCkOneFactorization_def [Fintype V] (G : SimpleGraph V) (l k : ℕ)
    (F : ι → SimpleGraph V) :
    IsLCkOneFactorization G l k F =
      (4 ≤ k ∧ l * k ≤ Fintype.card V ∧ G.IsKFactorization 1 F ∧
        ∀ ⦃i j : ι⦄, i ≠ j → (F i ⊔ F j).copyCount (cycleGraph k) = l) :=
  rfl

/-- Logical characterization of `IsLCkOneFactorization`. -/
@[simp, grind =]
theorem isLCkOneFactorization_iff [Fintype V] {G : SimpleGraph V} {l k : ℕ}
    {F : ι → SimpleGraph V} :
    IsLCkOneFactorization G l k F ↔
      4 ≤ k ∧ l * k ≤ Fintype.card V ∧ G.IsKFactorization 1 F ∧
        ∀ ⦃i j : ι⦄, i ≠ j → (F i ⊔ F j).copyCount (cycleGraph k) = l :=
  Iff.rfl

/-- A `1`-factorization `F` of a finite graph `G` is **`C_k`-free** if `k ≥ 4` and no union of
two distinct factors contains a `k`-cycle. -/
def IsCkFreeOneFactorization [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (F : ι → SimpleGraph V) : Prop :=
  IsLCkOneFactorization G 0 k F

/-- Definitional expansion of `IsCkFreeOneFactorization`. -/
theorem isCkFreeOneFactorization_def [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (F : ι → SimpleGraph V) :
    IsCkFreeOneFactorization G k F = IsLCkOneFactorization G 0 k F :=
  rfl

/-- Characterization of `C_k`-free `1`-factorizations using `SimpleGraph.Free`. -/
@[simp, grind =]
theorem isCkFreeOneFactorization_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {F : ι → SimpleGraph V} :
    IsCkFreeOneFactorization G k F ↔
      4 ≤ k ∧ G.IsKFactorization 1 F ∧ ∀ ⦃i j : ι⦄, i ≠ j → (cycleGraph k).Free (F i ⊔ F j) := by
  simp [IsCkFreeOneFactorization, isLCkOneFactorization_iff, copyCount_eq_zero]

/-- Reindexing an `(l, C_k)` `1`-factorization along an index equivalence. -/
theorem IsLCkOneFactorization.comp_equiv [Fintype V] {G : SimpleGraph V} {l k : ℕ}
    {F : ι → SimpleGraph V} (h : IsLCkOneFactorization G l k F) (e : ι' ≃ ι) :
    IsLCkOneFactorization G l k (F ∘ e) :=
  ⟨h.1, h.2.1, h.2.2.1.comp_equiv e, fun _ _ hij ↦ h.2.2.2 (e.injective.ne hij)⟩

/-- Transporting an `(l, C_k)` `1`-factorization along a graph isomorphism `e : G ≃g G'`. -/
theorem IsLCkOneFactorization.congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} {l k : ℕ} {F : ι → SimpleGraph V}
    (h : IsLCkOneFactorization G l k F) (e : G ≃g G') :
    IsLCkOneFactorization G' l k (fun i ↦ (F i).map e.toEquiv.toEmbedding) := by
  refine ⟨h.1, ?_, h.2.2.1.congr e, fun i j hij ↦ ?_⟩
  · rw [← Fintype.card_congr e.toEquiv]; exact h.2.1
  · let φ : (F i ⊔ F j) ≃g
        ((F i).map e.toEquiv.toEmbedding ⊔ (F j).map e.toEquiv.toEmbedding) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b; simp only [sup_adj, map_adj]; constructor
          · rintro (⟨u, v, huv, hua, hvb⟩ | ⟨u, v, huv, hua, hvb⟩)
            · exact Or.inl ((e.injective hua) ▸ (e.injective hvb) ▸ huv)
            · exact Or.inr ((e.injective hua) ▸ (e.injective hvb) ▸ huv)
          · rintro (hab | hab)
            · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
            · exact Or.inr ⟨a, b, hab, rfl, rfl⟩ }
    rw [← copyCount_iso_congr φ .refl]; exact h.2.2.2 hij

/-- A pair `(F, H)` of orthogonal `1`-factorizations of `G` is **`(l, C_k)`** if `k ≥ 4`,
`l * k ≤ |V|`, and every mixed union `F i ⊔ H j` contains exactly `l` copies of `cycleGraph k`. -/
def AreOrthogonalLCkOneFactorizations [Fintype V] (G : SimpleGraph V) (l k : ℕ)
    (F : ι → SimpleGraph V) (H : κ → SimpleGraph V) : Prop :=
  4 ≤ k ∧ l * k ≤ Fintype.card V ∧ AreOrthogonalOneFactorizations G F H ∧
    ∀ (i : ι) (j : κ), (F i ⊔ H j).copyCount (cycleGraph k) = l

/-- Definitional expansion of `AreOrthogonalLCkOneFactorizations`. -/
theorem areOrthogonalLCkOneFactorizations_def [Fintype V] (G : SimpleGraph V) (l k : ℕ)
    (F : ι → SimpleGraph V) (H : κ → SimpleGraph V) :
    AreOrthogonalLCkOneFactorizations G l k F H =
      (4 ≤ k ∧ l * k ≤ Fintype.card V ∧ AreOrthogonalOneFactorizations G F H ∧
        ∀ (i : ι) (j : κ), (F i ⊔ H j).copyCount (cycleGraph k) = l) :=
  rfl

/-- Logical characterization of `AreOrthogonalLCkOneFactorizations`. -/
@[simp, grind =]
theorem areOrthogonalLCkOneFactorizations_iff [Fintype V] {G : SimpleGraph V} {l k : ℕ}
    {F : ι → SimpleGraph V} {H : κ → SimpleGraph V} :
    AreOrthogonalLCkOneFactorizations G l k F H ↔
      4 ≤ k ∧ l * k ≤ Fintype.card V ∧ AreOrthogonalOneFactorizations G F H ∧
        ∀ (i : ι) (j : κ), (F i ⊔ H j).copyCount (cycleGraph k) = l :=
  Iff.rfl

/-- Reindexing orthogonal `(l, C_k)` `1`-factorizations along index equivalences. -/
theorem AreOrthogonalLCkOneFactorizations.comp_equiv [Fintype V] {G : SimpleGraph V} {l k : ℕ}
    {F : ι → SimpleGraph V} {H : κ → SimpleGraph V}
    (h : AreOrthogonalLCkOneFactorizations G l k F H) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    AreOrthogonalLCkOneFactorizations G l k (F ∘ e₁) (H ∘ e₂) :=
  ⟨h.1, h.2.1, h.2.2.1.comp_equiv e₁ e₂, fun i j ↦ h.2.2.2 (e₁ i) (e₂ j)⟩

/-- Transporting orthogonal `(l, C_k)` `1`-factorizations along a graph iso `e : G ≃g G'`. -/
theorem AreOrthogonalLCkOneFactorizations.congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} {l k : ℕ} {F : ι → SimpleGraph V} {H : κ → SimpleGraph V}
    (h : AreOrthogonalLCkOneFactorizations G l k F H) (e : G ≃g G') :
    AreOrthogonalLCkOneFactorizations G' l k
      (fun i ↦ (F i).map e.toEquiv.toEmbedding)
      (fun j ↦ (H j).map e.toEquiv.toEmbedding) := by
  refine ⟨h.1, ?_, h.2.2.1.congr e, fun i j ↦ ?_⟩
  · rw [← Fintype.card_congr e.toEquiv]; exact h.2.1
  · let φ : (F i ⊔ H j) ≃g
        ((F i).map e.toEquiv.toEmbedding ⊔ (H j).map e.toEquiv.toEmbedding) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b; simp only [sup_adj, map_adj]; constructor
          · rintro (⟨u, v, huv, hua, hvb⟩ | ⟨u, v, huv, hua, hvb⟩)
            · exact Or.inl ((e.injective hua) ▸ (e.injective hvb) ▸ huv)
            · exact Or.inr ((e.injective hua) ▸ (e.injective hvb) ▸ huv)
          · rintro (hab | hab)
            · exact Or.inl ⟨a, b, hab, rfl, rfl⟩
            · exact Or.inr ⟨a, b, hab, rfl, rfl⟩ }
    rw [← copyCount_iso_congr φ .refl]; exact h.2.2.2 i j

/-- A `1`-factorization `F` of `G` is **uniform** (semi-regular) if the unions `F i ⊔ F j` of all
pairs of distinct factors are pairwise isomorphic. -/
def IsUniformOneFactorization (G : SimpleGraph V) (F : ι → SimpleGraph V) : Prop :=
  G.IsKFactorization 1 F ∧ ∀ ⦃i j k m : ι⦄, i ≠ j → k ≠ m → Nonempty ((F i ⊔ F j) ≃g (F k ⊔ F m))

/-- Definitional expansion of `IsUniformOneFactorization`. -/
theorem isUniformOneFactorization_def (G : SimpleGraph V) (F : ι → SimpleGraph V) :
    IsUniformOneFactorization G F =
      (G.IsKFactorization 1 F ∧
        ∀ ⦃i j k m : ι⦄, i ≠ j → k ≠ m → Nonempty ((F i ⊔ F j) ≃g (F k ⊔ F m))) :=
  rfl

/-- Logical characterization of `IsUniformOneFactorization`. -/
@[simp, grind =]
theorem isUniformOneFactorization_iff {G : SimpleGraph V} {F : ι → SimpleGraph V} :
    IsUniformOneFactorization G F ↔
      G.IsKFactorization 1 F ∧
        ∀ ⦃i j k m : ι⦄, i ≠ j → k ≠ m → Nonempty ((F i ⊔ F j) ≃g (F k ⊔ F m)) :=
  Iff.rfl

/-- Graph isomorphisms preserve the number of unlabelled copies of a fixed pattern graph `K`. -/
theorem iso_copyCount_eq [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {U : Type*} (e : G₁ ≃g G₂) (K : SimpleGraph U) :
    G₁.copyCount K = G₂.copyCount K :=
  copyCount_iso_congr e .refl

/-- A uniform `1`-factorization is `(l, C_k)` as soon as one pair of distinct factors has union
containing `l` copies of `C_k` (with `k ≥ 4` and `l * k ≤ |V|`). -/
theorem IsUniformOneFactorization.isLCkOneFactorization_of_pair [Fintype V] {G : SimpleGraph V}
    {F : ι → SimpleGraph V} (hF : IsUniformOneFactorization G F) {l k : ℕ}
    (hk : 4 ≤ k) (hlk : l * k ≤ Fintype.card V) {i₀ j₀ : ι} (h0 : i₀ ≠ j₀)
    (hcnt : (F i₀ ⊔ F j₀).copyCount (cycleGraph k) = l) :
    IsLCkOneFactorization G l k F := by
  refine ⟨hk, hlk, hF.1, fun i j hij ↦ ?_⟩
  obtain ⟨φ⟩ := hF.2 hij h0
  rw [iso_copyCount_eq φ (cycleGraph k)]; exact hcnt

end GraphFactorizations

/-! ### 2. Group Starters, Strong Starters, Negation, and Orthogonality -/

section GroupStarters

variable {Γ : Type*} [AddCommGroup Γ]

/-- The element sum `x + y` of an unordered pair `s(x, y) : Sym2 Γ`. -/
def pairSum (e : Sym2 Γ) : Γ :=
  Sym2.lift ⟨fun x y ↦ x + y, fun x y ↦ add_comm x y⟩ e

@[simp, grind =]
theorem pairSum_mk (x y : Γ) : pairSum s(x, y) = x + y :=
  rfl

/-- A set `S : Set (Sym2 Γ)` is a **starter** for a finite additive abelian group `Γ` (which
necessarily forces `|Γ|` to be odd) if its elements are non-diagonal pairs disjoint from `0`,
pairwise vertex-disjoint covering `Γ \ {0}`, and realizing every nonzero element uniquely as an
ordered difference `x - y`. -/
def IsGroupStarter (S : Set (Sym2 Γ)) : Prop :=
  (∀ e ∈ S, ¬ e.IsDiag ∧ (0 : Γ) ∉ e) ∧
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂) ∧
  (∀ x : Γ, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
  (∀ d : Γ, d ≠ 0 → ∃! e : Sym2 Γ, e ∈ S ∧ ∃ x y : Γ, e = s(x, y) ∧ x - y = d)

/-- Definitional expansion of `IsGroupStarter`. -/
theorem isGroupStarter_def (S : Set (Sym2 Γ)) :
    IsGroupStarter S =
      ((∀ e ∈ S, ¬ e.IsDiag ∧ (0 : Γ) ∉ e) ∧
       (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂) ∧
       (∀ x : Γ, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
       (∀ d : Γ, d ≠ 0 → ∃! e : Sym2 Γ, e ∈ S ∧ ∃ x y : Γ, e = s(x, y) ∧ x - y = d)) :=
  rfl

/-- Logical characterization of `IsGroupStarter`. -/
@[simp, grind =]
theorem isGroupStarter_iff {S : Set (Sym2 Γ)} :
    IsGroupStarter S ↔
      (∀ e ∈ S, ¬ e.IsDiag ∧ (0 : Γ) ∉ e) ∧
      (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂) ∧
      (∀ x : Γ, x ≠ 0 → ∃ e ∈ S, x ∈ e) ∧
      (∀ d : Γ, d ≠ 0 → ∃! e : Sym2 Γ, e ∈ S ∧ ∃ x y : Γ, e = s(x, y) ∧ x - y = d) :=
  Iff.rfl

private theorem IsGroupStarter.two_mul_ncard_add_one [Fintype Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) : 2 * S.ncard + 1 = Fintype.card Γ := by
  classical
  let sFin : Finset (Sym2 Γ) := S.toFinset
  have hsFin : ∀ e : Sym2 Γ, e ∈ sFin ↔ e ∈ S := fun e ↦ Set.mem_toFinset
  have hpart : (Finset.univ.erase (0 : Γ)) = sFin.biUnion (fun e ↦ e.toFinset) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, hsFin,
      Sym2.mem_toFinset]
    constructor
    · intro hx; exact hS.2.2.1 x hx
    · rintro ⟨e, heS, hxe⟩ hx0
      exact (hS.1 e heS).2 (hx0 ▸ hxe)
  have hdisj : (sFin : Set (Sym2 Γ)).PairwiseDisjoint (fun e ↦ e.toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁.toFinset e₂.toFinset
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Sym2.mem_toFinset] at hx₁ hx₂
    exact hS.2.1 e₁ ((hsFin e₁).mp (Finset.mem_coe.mp he₁))
      e₂ ((hsFin e₂).mp (Finset.mem_coe.mp he₂)) hne x hx₁ hx₂
  have hcard_each : ∀ e ∈ sFin, e.toFinset.card = 2 := by
    intro e he
    have heS : e ∈ S := (hsFin e).mp he
    have hdiag : ¬ e.IsDiag := (hS.1 e heS).1
    induction e using Sym2.inductionOn with | hf a b
    rw [Sym2.mk_isDiag_iff] at hdiag
    have hset : (s(a, b) : Sym2 Γ).toFinset = {a, b} := by
      ext z; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    rw [hset, Finset.card_pair hdiag]
  have hcard_union : (Finset.univ.erase (0 : Γ)).card = sFin.card * 2 := by
    rw [hpart, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl fun e he ↦ hcard_each e he, Finset.sum_const, smul_eq_mul]
  have hcard_erase : (Finset.univ.erase (0 : Γ)).card = Fintype.card Γ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hcard_s : S.ncard = sFin.card := Set.ncard_eq_toFinset_card' S
  have hpos : 1 ≤ Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨0⟩
  omega

/-- Every finite additive abelian group admitting a starter has odd cardinality. -/
theorem IsGroupStarter.odd_card [Fintype Γ] {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) :
    Odd (Fintype.card Γ) :=
  ⟨S.ncard, by have := hS.two_mul_ncard_add_one; omega⟩

/-- The cardinality of any starter `S` for `Γ` satisfies `2 * S.ncard + 1 = Fintype.card Γ`. -/
theorem IsGroupStarter.ncard_eq [Fintype Γ] {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) :
    2 * S.ncard + 1 = Fintype.card Γ :=
  hS.two_mul_ncard_add_one

/-- In a finite additive abelian group admitting a starter, `x + x = 0` forces `x = 0`. -/
private theorem IsGroupStarter.eq_zero_of_add_self [Finite Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) {x : Γ} (hx : x + x = 0) : x = 0 := by
  have _ : Fintype Γ := Fintype.ofFinite Γ
  by_contra hne
  have htwo : 2 • x = 0 := by simpa [two_nsmul] using hx
  have hdvd : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr htwo
  have hord_ne1 : addOrderOf x ≠ 1 := fun h1 ↦ hne (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  have hord2 : addOrderOf x = 2 := by
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hpos := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
    omega
  exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (hord2 ▸ addOrderOf_dvd_card))) hS.odd_card

/-- Uniqueness of the pair containing a nonzero element `x` in a starter `S`. -/
theorem IsGroupStarter.unique_mem {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    {x : Γ} {e₁ e₂ : Sym2 Γ} (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hx₁ : x ∈ e₁) (hx₂ : x ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne; exact hS.2.1 e₁ he₁ e₂ he₂ hne x hx₁ hx₂

/-- For any nonzero element `x : Γ`, the unique partner `y : Γ` such that `s(x, y) ∈ S`. -/
noncomputable def IsGroupStarter.partner {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (x : Γ) : Γ :=
  by classical exact if hx : x = 0 then 0 else Sym2.Mem.other (hS.2.2.1 x hx).choose_spec.2

theorem IsGroupStarter.mem_partner {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    {x : Γ} (hx : x ≠ 0) : s(x, hS.partner x) ∈ S := by
  classical
  have hspec := (hS.2.2.1 x hx).choose_spec
  have hmk : s(x, hS.partner x) = (hS.2.2.1 x hx).choose := by
    simp only [partner, hx, ↓reduceDIte]; exact Sym2.other_spec hspec.2
  rw [hmk]; exact hspec.1

theorem IsGroupStarter.mk_mem_iff_partner {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    {x y : Γ} : s(x, y) ∈ S ↔ x ≠ 0 ∧ hS.partner x = y := by
  constructor
  · intro hmem
    have hx : x ≠ 0 := fun hx0 ↦ (hS.1 _ hmem).2 (hx0 ▸ Sym2.mem_mk_left _ _)
    refine ⟨hx, ?_⟩
    have huniq := hS.unique_mem (hS.mem_partner hx) hmem
      (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp huniq with ⟨_, hy⟩ | ⟨hx1, _⟩
    · exact hy
    · exact False.elim ((hS.1 _ hmem).1 (Sym2.mk_isDiag_iff.mpr hx1))
  · rintro ⟨hx, rfl⟩; exact hS.mem_partner hx

theorem IsGroupStarter.partner_involutive {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (x : Γ) :
    hS.partner (hS.partner x) = x := by
  by_cases hx : x = 0
  · subst hx; simp [partner]
  · have hmem : s(hS.partner x, x) ∈ S := by rw [Sym2.eq_swap]; exact hS.mem_partner hx
    exact (hS.mk_mem_iff_partner.mp hmem).2

theorem IsGroupStarter.partner_ne {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) {x : Γ} (hx : x ≠ 0) :
    hS.partner x ≠ x := by
  intro heq
  have hmem : s(x, x) ∈ S := by have h0 := hS.mem_partner hx; rwa [heq] at h0
  exact (hS.1 _ hmem).1 (Sym2.mk_isDiag_iff.mpr rfl)

/-- Unique oriented representation of a nonzero difference `d : Γ` in a starter `S` over a
finite group `Γ` (of odd order). -/
theorem IsGroupStarter.existsUnique_diff [Finite Γ] {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    {d : Γ} (hd : d ≠ 0) :
    ∃! p : Γ × Γ, s(p.1, p.2) ∈ S ∧ p.1 - p.2 = d := by
  obtain ⟨e, ⟨heS, x, y, rfl, hxy⟩, huniq⟩ := hS.2.2.2 d hd
  refine ⟨(x, y), ⟨heS, hxy⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx'y', hd'⟩
  have heq : s(x', y') = s(x, y) := huniq s(x', y') ⟨hx'y', x', y', rfl, hd'⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exfalso
    exact hd (hS.eq_zero_of_add_self (by calc d + d = (y' - x') + (x' - y') := by rw [hd', hxy]
      _ = 0 := by abel))

/-- For a starter `S` on `Γ` and shift `γ : Γ`, the induced `1`-factor involution on `Option Γ`
matching `none ↔ some γ` and `some x ↔ some (hS.partner (x - γ) + γ)` for `x ≠ γ`. -/
noncomputable def IsGroupStarter.factorPartner {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    (γ : Γ) : Option Γ → Option Γ
  | none => some γ
  | some x => by classical exact if x = γ then none else some (hS.partner (x - γ) + γ)

@[simp, grind =]
theorem IsGroupStarter.factorPartner_none {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (γ : Γ) :
    hS.factorPartner γ none = some γ := rfl

@[simp, grind =]
theorem IsGroupStarter.factorPartner_some_self {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    (γ : Γ) : hS.factorPartner γ (some γ) = none := by classical simp [factorPartner]

@[simp, grind =]
theorem IsGroupStarter.factorPartner_some_of_ne {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    {γ x : Γ} (hx : x ≠ γ) :
    hS.factorPartner γ (some x) = some (hS.partner (x - γ) + γ) := by
  classical simp [factorPartner, hx]

/-- Each shift `γ : Γ` defines a `1`-factor of `⊤ : SimpleGraph (Option Γ)`. -/
theorem IsGroupStarter.isOneFactor_factorPartner {S : Set (Sym2 Γ)} (hS : IsGroupStarter S)
    (γ : Γ) : (⊤ : SimpleGraph (Option Γ)).IsOneFactor (hS.factorPartner γ) := by
  constructor
  · rintro (_ | x)
    · simp
    · by_cases hx : x = γ
      · subst hx; simp
      · have hpne0 : hS.partner (x - γ) ≠ 0 := fun h0 ↦
          (hS.1 _ (hS.mem_partner (sub_ne_zero.mpr hx))).2 (h0 ▸ Sym2.mem_mk_right _ _)
        have hne : hS.partner (x - γ) + γ ≠ γ := by simpa using hpne0
        rw [hS.factorPartner_some_of_ne hx, hS.factorPartner_some_of_ne hne, add_sub_cancel_right,
          hS.partner_involutive, sub_add_cancel]
  · rintro (_ | x)
    · simp
    · by_cases hx : x = γ
      · subst hx; simp
      · rw [hS.factorPartner_some_of_ne hx]; simp only [top_adj, ne_eq, Option.some.injEq]
        intro heq; exact hS.partner_ne (sub_ne_zero.mpr hx) (eq_sub_of_add_eq heq.symm)

/-- The `1`-factor subgraph `F_γ` on `Option Γ` induced by a starter `S` and shift `γ : Γ`. -/
noncomputable def IsGroupStarter.factor {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (γ : Γ) :
    SimpleGraph (Option Γ) :=
  (hS.isOneFactor_factorPartner γ).toSimpleGraph

@[simp, grind =]
theorem IsGroupStarter.factor_adj {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (γ : Γ)
    (u v : Option Γ) :
    (hS.factor γ).Adj u v ↔ hS.factorPartner γ u = v := Iff.rfl

/-- Translation equivalence `Option.map (· + γ)` on `Option Γ`. -/
def optionAddEquiv (γ : Γ) : Option Γ ≃ Option Γ where
  toFun := Option.map (· + γ)
  invFun := Option.map (· - γ)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp, grind =]
theorem optionAddEquiv_none (γ : Γ) : optionAddEquiv γ none = none := rfl

@[simp, grind =]
theorem optionAddEquiv_some (γ x : Γ) : optionAddEquiv γ (some x) = some (x + γ) := rfl

/-- Translation symmetry `F_γ = F_0 + γ` along `optionAddEquiv γ`. -/
theorem IsGroupStarter.factor_eq_map_zero {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (γ : Γ) :
    hS.factor γ = (hS.factor 0).map (optionAddEquiv γ).toEmbedding := by
  ext u v; rw [map_adj]; constructor
  · intro huv
    rcases u with _ | x <;> rcases v with _ | y
    · exact absurd huv ((hS.factor γ).loopless.irrefl _)
    · rw [factor_adj, factorPartner_none, Option.some.injEq] at huv; subst huv
      exact ⟨none, some 0, by simp, rfl, by simp⟩
    · rw [factor_adj] at huv
      by_cases hx : x = γ
      · subst hx; exact ⟨some 0, none, by simp, by simp, rfl⟩
      · simp [hx] at huv
    · rw [factor_adj] at huv
      by_cases hx : x = γ
      · simp [hx] at huv
      · rw [factorPartner_some_of_ne _ hx, Option.some.injEq] at huv
        refine ⟨some (x - γ), some (y - γ), ?_, by simp, by simp⟩
        rw [factor_adj, factorPartner_some_of_ne _ (sub_ne_zero.mpr hx), Option.some.injEq,
          sub_zero, ← huv]; abel
  · rintro ⟨a, b, hab, rfl, rfl⟩
    rcases a with _ | x <;> rcases b with _ | y
    · exact absurd hab ((hS.factor 0).loopless.irrefl _)
    · rw [factor_adj, factorPartner_none, Option.some.injEq] at hab; subst hab; simp
    · rw [factor_adj] at hab
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx] at hab
    · rw [factor_adj] at hab
      by_cases hx : x = 0
      · simp [hx] at hab
      · rw [factorPartner_some_of_ne _ hx, Option.some.injEq] at hab
        have hxg : x + γ ≠ γ := by simpa using hx
        change hS.factorPartner γ (some (x + γ)) = some (y + γ)
        rw [factorPartner_some_of_ne _ hxg, Option.some.injEq]
        simpa [sub_zero, add_sub_cancel_right] using hab

/-- A starter `S` on a finite group `Γ` induces a `1`-factorization of
`⊤ : SimpleGraph (Option Γ)`. -/
theorem IsGroupStarter.isKFactorization_factor [Finite Γ] {S : Set (Sym2 Γ)}
    (hS : IsGroupStarter S) :
    (⊤ : SimpleGraph (Option Γ)).IsKFactorization 1 hS.factor := by
  refine ⟨fun γ ↦ (hS.isOneFactor_factorPartner γ).isKFactor_toSimpleGraph, ?_, ?_⟩
  · intro γ₁ γ₂ hne; rw [disjoint_left]; intro u v h₁ h₂
    rw [factor_adj] at h₁ h₂
    have heq := h₁.trans h₂.symm
    rcases u with _ | x
    · exact hne (Option.some.inj heq)
    · by_cases hx₁ : x = γ₁ <;> by_cases hx₂ : x = γ₂
      · exact hne (hx₁.symm.trans hx₂)
      · rw [hx₁, factorPartner_some_self, factorPartner_some_of_ne _ (hx₁ ▸ hx₂)] at heq
        cases heq
      · rw [factorPartner_some_of_ne _ hx₁, hx₂, factorPartner_some_self] at heq; cases heq
      · rw [factorPartner_some_of_ne _ hx₁, factorPartner_some_of_ne _ hx₂,
          Option.some.injEq] at heq
        have hd : x - γ₁ - hS.partner (x - γ₁) ≠ 0 :=
          sub_ne_zero.mpr (hS.partner_ne (sub_ne_zero.mpr hx₁)).symm
        have hd2 : x - γ₂ - hS.partner (x - γ₂) = x - γ₁ - hS.partner (x - γ₁) := by
          calc x - γ₂ - hS.partner (x - γ₂) = x - (hS.partner (x - γ₂) + γ₂) := by abel
            _ = x - (hS.partner (x - γ₁) + γ₁) := by rw [heq]
            _ = x - γ₁ - hS.partner (x - γ₁) := by abel
        obtain ⟨_, _, huniq⟩ := hS.existsUnique_diff hd
        have hp1 := huniq (x - γ₁, hS.partner (x - γ₁)) ⟨hS.mem_partner (sub_ne_zero.mpr hx₁), rfl⟩
        have hp2 := huniq (x - γ₂, hS.partner (x - γ₂)) ⟨hS.mem_partner (sub_ne_zero.mpr hx₂), hd2⟩
        exact hne (sub_right_inj.mp ((congrArg Prod.fst hp1).trans (congrArg Prod.fst hp2).symm))
  · refine le_antisymm (iSup_le fun _ ↦ le_top) fun u v huv ↦ ?_
    rw [iSup_adj]
    rcases u with _ | x <;> rcases v with _ | y
    · exact absurd rfl huv
    · exact ⟨y, by simp⟩
    · exact ⟨x, by simp⟩
    · have hd : x - y ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (congrArg some h))
      obtain ⟨⟨a, b⟩, ⟨hab, hdiff⟩, -⟩ := hS.existsUnique_diff hd
      refine ⟨x - a, ?_⟩
      have hxa : x ≠ x - a := fun h ↦
        (hS.1 _ hab).2 (by
          have ha0 : a = 0 := by have := congrArg (x - ·) h; simpa using this.symm
          rw [ha0]; exact Sym2.mem_mk_left _ _)
      rw [factor_adj, factorPartner_some_of_ne _ hxa, Option.some.injEq,
        show x - (x - a) = a by abel, (hS.mk_mem_iff_partner.mp hab).2]
      calc b + (x - a) = x - (a - b) := by abel
        _ = x - (x - y) := by rw [hdiff]
        _ = y := by abel

/-- A starter `S` is a **strong starter** if every pair sum `x + y` (`s(x, y) ∈ S`) is nonzero and
distinct pairs in `S` have distinct sums. -/
def IsStrongStarter (S : Set (Sym2 Γ)) : Prop :=
  IsGroupStarter S ∧ (∀ e ∈ S, pairSum e ≠ 0) ∧ Set.InjOn pairSum S

/-- Definitional expansion of `IsStrongStarter`. -/
theorem isStrongStarter_def (S : Set (Sym2 Γ)) :
    IsStrongStarter S =
      (IsGroupStarter S ∧ (∀ e ∈ S, pairSum e ≠ 0) ∧ Set.InjOn pairSum S) := rfl

/-- Logical characterization of `IsStrongStarter`. -/
@[simp, grind =]
theorem isStrongStarter_iff {S : Set (Sym2 Γ)} :
    IsStrongStarter S ↔ IsGroupStarter S ∧ (∀ e ∈ S, pairSum e ≠ 0) ∧ Set.InjOn pairSum S :=
  Iff.rfl

/-- Cardinality characterization of strong starters on finite groups: `pairSum '' S ⊆ {0}ᶜ` and
`(pairSum '' S).ncard = S.ncard`. -/
theorem isStrongStarter_iff_ncard [Finite Γ] {S : Set (Sym2 Γ)} :
    IsStrongStarter S ↔
      IsGroupStarter S ∧ (pairSum '' S ⊆ {0}ᶜ) ∧ (pairSum '' S).ncard = S.ncard := by
  refine and_congr_right fun _ ↦ and_congr ?_ (Set.ncard_image_iff (Set.toFinite S)).symm
  simp [Set.subset_def]

/-- The negated starter `-S = {{-x, -y} : {x, y} ∈ S}`. -/
def negStarter (S : Set (Sym2 Γ)) : Set (Sym2 Γ) :=
  Sym2.map Neg.neg '' S

theorem mem_negStarter_iff {S : Set (Sym2 Γ)} {e : Sym2 Γ} :
    e ∈ negStarter S ↔ Sym2.map Neg.neg e ∈ S := by
  constructor
  · rintro ⟨e', he', rfl⟩; simpa [Sym2.map_map] using he'
  · intro he; exact ⟨Sym2.map Neg.neg e, he, by simp [Sym2.map_map]⟩

@[simp, grind =]
theorem mk_mem_negStarter_iff {S : Set (Sym2 Γ)} {x y : Γ} :
    s(x, y) ∈ negStarter S ↔ s(-x, -y) ∈ S := mem_negStarter_iff

/-- Negation of a starter is again a starter. -/
theorem IsGroupStarter.negStarter {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) :
    IsGroupStarter (negStarter S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he; rw [mem_negStarter_iff] at he; have h0 := hS.1 _ he
    refine ⟨fun hd ↦ h0.1 ?_, fun hmem ↦ h0.2 ?_⟩
    · induction e using Sym2.inductionOn with | hf x y
      rw [Sym2.mk_isDiag_iff] at hd; rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact congrArg Neg.neg hd
    · rw [Sym2.mem_map]; exact ⟨0, hmem, neg_zero⟩
  · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    rw [mem_negStarter_iff] at he₁ he₂
    exact hS.2.1 _ he₁ _ he₂ (fun h ↦ hne ((Sym2.map.injective neg_injective) h)) (-x)
      (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
  · intro x hx
    obtain ⟨e, heS, hxe⟩ := hS.2.2.1 (-x) (neg_ne_zero.mpr hx)
    exact ⟨Sym2.map Neg.neg e, ⟨e, heS, rfl⟩, Sym2.mem_map.mpr ⟨-x, hxe, neg_neg x⟩⟩
  · intro d hd
    obtain ⟨_, ⟨heS, x, y, rfl, hdiff⟩, huniq⟩ := hS.2.2.2 (-d) (neg_ne_zero.mpr hd)
    refine ⟨s(-x, -y), ⟨mem_negStarter_iff.mpr (by simpa using heS), -x, -y, rfl,
      by calc -x - -y = -(x - y) := by abel
        _ = -(-d) := by rw [hdiff]
        _ = d := neg_neg d⟩, ?_⟩
    rintro e' ⟨he'S, a, b, rfl, hab⟩
    rw [mem_negStarter_iff, Sym2.map_mk] at he'S
    have hneg := huniq s(-a, -b) ⟨he'S, -a, -b, rfl,
      by calc -a - -b = -(a - b) := by abel
        _ = -d := by rw [hab]⟩
    simpa using congrArg (Sym2.map Neg.neg) hneg

/-- Negation of a strong starter is again a strong starter. -/
theorem IsStrongStarter.negStarter {S : Set (Sym2 Γ)} (hS : IsStrongStarter S) :
    IsStrongStarter (negStarter S) := by
  refine ⟨hS.1.negStarter, ?_, ?_⟩
  · rintro e ⟨e', he', rfl⟩
    induction e' using Sym2.inductionOn with | hf x y
    rw [Sym2.map_mk, pairSum_mk, show -x + -y = -(x + y) by abel, neg_ne_zero]
    exact hS.2.1 s(x, y) he'
  · rintro e₁ ⟨e₁', he₁', rfl⟩ e₂ ⟨e₂', he₂', rfl⟩ hsum
    induction e₁' using Sym2.inductionOn with | hf x₁ y₁
    induction e₂' using Sym2.inductionOn with | hf x₂ y₂
    have hsum' : pairSum s(x₁, y₁) = pairSum s(x₂, y₂) := by
      rw [Sym2.map_mk, Sym2.map_mk, pairSum_mk, pairSum_mk] at hsum
      exact neg_injective (by calc -(x₁ + y₁) = -x₁ + -y₁ := by abel
        _ = -x₂ + -y₂ := hsum
        _ = -(x₂ + y₂) := by abel)
    rw [hS.2.2 he₁' he₂' hsum']

/-- Partner involution for `-S` satisfies `partner(-S, x) = -partner(S, -x)`. -/
theorem IsGroupStarter.partner_negStarter {S : Set (Sym2 Γ)} (hS : IsGroupStarter S) (x : Γ) :
    (IsGroupStarter.negStarter hS).partner x = -hS.partner (-x) := by
  by_cases hx : x = 0
  · subst hx; simp [partner]
  · have hmem : s(x, -hS.partner (-x)) ∈ Papers.arxiv_2108_01209.negStarter S := by
      rw [mk_mem_negStarter_iff, neg_neg]; exact hS.mem_partner (neg_ne_zero.mpr hx)
    have hmk := (IsGroupStarter.negStarter hS).mk_mem_iff_partner.mp hmem
    exact hmk.2

/-- Two starters `S` and `T` on `Γ` are **orthogonal** if, whenever `s(x, y) ∈ S` and
`s(u, v) ∈ T` share a common nonzero oriented difference `x - y = u - v`, we have `u ≠ x`,
and the shift `u - x` determines the pair `s(x, y)` (equivalently the `{±d}` pair) injectively. -/
def AreOrthogonalStarters (S T : Set (Sym2 Γ)) : Prop :=
  IsGroupStarter S ∧ IsGroupStarter T ∧
    (∀ ⦃x y u v : Γ⦄, s(x, y) ∈ S → s(u, v) ∈ T → x - y = u - v → u ≠ x) ∧
    (∀ ⦃x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ : Γ⦄,
      s(x₁, y₁) ∈ S → s(u₁, v₁) ∈ T → x₁ - y₁ = u₁ - v₁ →
      s(x₂, y₂) ∈ S → s(u₂, v₂) ∈ T → x₂ - y₂ = u₂ - v₂ →
      u₁ - x₁ = u₂ - x₂ → s(x₁, y₁) = s(x₂, y₂))

/-- Definitional expansion of `AreOrthogonalStarters`. -/
theorem areOrthogonalStarters_def (S T : Set (Sym2 Γ)) :
    AreOrthogonalStarters S T =
      (IsGroupStarter S ∧ IsGroupStarter T ∧
        (∀ ⦃x y u v : Γ⦄, s(x, y) ∈ S → s(u, v) ∈ T → x - y = u - v → u ≠ x) ∧
        (∀ ⦃x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ : Γ⦄,
          s(x₁, y₁) ∈ S → s(u₁, v₁) ∈ T → x₁ - y₁ = u₁ - v₁ →
          s(x₂, y₂) ∈ S → s(u₂, v₂) ∈ T → x₂ - y₂ = u₂ - v₂ →
          u₁ - x₁ = u₂ - x₂ → s(x₁, y₁) = s(x₂, y₂))) := rfl

/-- Logical characterization of `AreOrthogonalStarters`. -/
@[simp, grind =]
theorem areOrthogonalStarters_iff {S T : Set (Sym2 Γ)} :
    AreOrthogonalStarters S T ↔
      IsGroupStarter S ∧ IsGroupStarter T ∧
        (∀ ⦃x y u v : Γ⦄, s(x, y) ∈ S → s(u, v) ∈ T → x - y = u - v → u ≠ x) ∧
        (∀ ⦃x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ : Γ⦄,
          s(x₁, y₁) ∈ S → s(u₁, v₁) ∈ T → x₁ - y₁ = u₁ - v₁ →
          s(x₂, y₂) ∈ S → s(u₂, v₂) ∈ T → x₂ - y₂ = u₂ - v₂ →
          u₁ - x₁ = u₂ - x₂ → s(x₁, y₁) = s(x₂, y₂)) := Iff.rfl

/-- Symmetry of starter orthogonality. -/
theorem AreOrthogonalStarters.symm {S T : Set (Sym2 Γ)} (hST : AreOrthogonalStarters S T) :
    AreOrthogonalStarters T S := by
  refine ⟨hST.2.1, hST.1, fun x y u v hT hS hdiff ↦ (hST.2.2.1 hS hT hdiff.symm).symm, ?_⟩
  intro u₁ v₁ x₁ y₁ u₂ v₂ x₂ y₂ hT₁ hS₁ hd₁ hT₂ hS₂ hd₂ hshift
  have hneg_sh : u₁ - x₁ = u₂ - x₂ := by
    calc u₁ - x₁ = -(x₁ - u₁) := by abel
      _ = -(x₂ - u₂) := by rw [hshift]
      _ = u₂ - x₂ := by abel
  have hs := hST.2.2.2 hS₁ hT₁ hd₁.symm hS₂ hT₂ hd₂.symm hneg_sh
  have hd1 : u₁ - v₁ ≠ 0 := fun h0 ↦
    (hST.2.1.1 _ hT₁).1 (Sym2.mk_isDiag_iff.mpr (sub_eq_zero.mp h0))
  obtain ⟨_, _, huniq⟩ := hST.2.1.2.2.2 (u₁ - v₁) hd1
  have h1 := huniq s(u₁, v₁) ⟨hT₁, u₁, v₁, rfl, rfl⟩
  rcases Sym2.eq_iff.mp hs with ⟨hx12, hy12⟩ | ⟨hx12, hy12⟩
  · have h2 := huniq s(u₂, v₂) ⟨hT₂, u₂, v₂, rfl,
      by calc u₂ - v₂ = x₂ - y₂ := hd₂
        _ = x₁ - y₁ := by rw [hx12, hy12]
        _ = u₁ - v₁ := hd₁.symm⟩
    exact h1.trans h2.symm
  · have h2 := huniq s(v₂, u₂) ⟨by rwa [Sym2.eq_swap], v₂, u₂, rfl,
      by calc v₂ - u₂ = -(u₂ - v₂) := by abel
        _ = -(x₂ - y₂) := by rw [hd₂]
        _ = y₂ - x₂ := by abel
        _ = x₁ - y₁ := by rw [hx12, hy12]
        _ = u₁ - v₁ := hd₁.symm⟩
    rw [Sym2.eq_swap] at h2; exact h1.trans h2.symm

/-- Orthogonal starters on a finite additive abelian group induce orthogonal `1`-factorizations
of `⊤ : SimpleGraph (Option Γ)`. -/
theorem AreOrthogonalStarters.areOrthogonalOneFactorizations [Finite Γ] {S T : Set (Sym2 Γ)}
    (hST : AreOrthogonalStarters S T) :
    AreOrthogonalOneFactorizations (⊤ : SimpleGraph (Option Γ)) hST.1.factor hST.2.1.factor := by
  refine ⟨hST.1.isKFactorization_factor, hST.2.1.isKFactorization_factor, ?_⟩
  intro γ δ e₁ he₁ e₂ he₂
  have adj_to_pair : ∀ e, e ∈ (hST.1.factor γ ⊓ hST.2.1.factor δ).edgeSet →
      (e = s(none, some γ) ∧ γ = δ) ∨
      ∃ x y : Γ, e = s(some (x + γ), some (y + γ)) ∧ s(x, y) ∈ S ∧
        s(x + γ - δ, y + γ - δ) ∈ T ∧ γ - δ = (x + γ - δ) - x := by
    intro e he
    rcases Quot.exists_rep e with ⟨⟨a, b⟩, rfl⟩
    change s(a, b) ∈ (hST.1.factor γ ⊓ hST.2.1.factor δ).edgeSet at he
    rw [mem_edgeSet, inf_adj] at he
    rcases he with ⟨h1, h2⟩
    rw [IsGroupStarter.factor_adj] at h1 h2
    cases a with
    | none =>
      cases b with
      | none => simp at h1
      | some y =>
        rw [IsGroupStarter.factorPartner_none, Option.some.injEq] at h1 h2
        subst h1; exact Or.inl ⟨rfl, h2.symm⟩
    | some x =>
      cases b with
      | none =>
        rw [Sym2.eq_swap]
        by_cases hx : x = γ
        · subst hx
          by_cases hxd : x = δ
          · exact Or.inl ⟨rfl, hxd⟩
          · rw [IsGroupStarter.factorPartner_some_of_ne _ hxd] at h2; cases h2
        · rw [IsGroupStarter.factorPartner_some_of_ne _ hx] at h1; cases h1
      | some y =>
        by_cases hxγ : x = γ
        · subst hxγ; simp at h1
        · by_cases hxδ : x = δ
          · subst hxδ; simp at h2
          · rw [IsGroupStarter.factorPartner_some_of_ne _ hxγ, Option.some.injEq] at h1
            rw [IsGroupStarter.factorPartner_some_of_ne _ hxδ, Option.some.injEq] at h2
            have hmemS : s(x - γ, y - γ) ∈ S := by
              rw [← h1, add_sub_cancel_right]; exact hST.1.mem_partner (sub_ne_zero.mpr hxγ)
            have hmemT : s(x - δ, y - δ) ∈ T := by
              rw [← h2, add_sub_cancel_right]; exact hST.2.1.mem_partner (sub_ne_zero.mpr hxδ)
            refine Or.inr ⟨x - γ, y - γ, ?_, hmemS, ?_, by abel⟩
            · congr 1; abel_nf
            · simpa [sub_add_cancel] using hmemT
  rcases adj_to_pair e₁ he₁ with ⟨rfl, hgd⟩ | ⟨x₁, y₁, rfl, hS₁, hT₁, _⟩
  · rcases adj_to_pair e₂ he₂ with ⟨rfl, _⟩ | ⟨x₂, y₂, rfl, hS₂, hT₂, _⟩
    · rfl
    · exfalso; subst hgd
      exact hST.2.2.1 hS₂ hT₂ (by abel) (by abel)
  · rcases adj_to_pair e₂ he₂ with ⟨rfl, hgd'⟩ | ⟨x₂, y₂, rfl, hS₂, hT₂, _⟩
    · exfalso; subst hgd'
      exact hST.2.2.1 hS₁ hT₁ (by abel) (by abel)
    · have hd₁ : x₁ - y₁ = (x₁ + γ - δ) - (y₁ + γ - δ) := by abel
      have hd₂ : x₂ - y₂ = (x₂ + γ - δ) - (y₂ + γ - δ) := by abel
      have hshift : (x₁ + γ - δ) - x₁ = (x₂ + γ - δ) - x₂ := by
        calc (x₁ + γ - δ) - x₁ = γ - δ := by abel
          _ = (x₂ + γ - δ) - x₂ := by abel
      rcases Sym2.eq_iff.mp (hST.2.2.2 hS₁ hT₁ hd₁ hS₂ hT₂ hd₂ hshift) with
        ⟨hx12, hy12⟩ | ⟨hx12, hy12⟩
      · rw [hx12, hy12]
      · rw [hx12, hy12, Sym2.eq_swap]

/-- **Horton's Negation Theorem**: If `S` is a strong starter in a finite additive abelian group
`Γ` (hence of odd order), then `S` and `-S` are orthogonal starters. -/
theorem IsStrongStarter.areOrthogonalStarters_negStarter [Finite Γ] {S : Set (Sym2 Γ)}
    (hS : IsStrongStarter S) :
    AreOrthogonalStarters S (Papers.arxiv_2108_01209.negStarter S) := by
  refine ⟨hS.1, hS.1.negStarter, ?_, ?_⟩
  · intro x y u v hxy huv hdiff heq
    rw [mk_mem_negStarter_iff] at huv; subst heq
    have hyv : y = v := by simpa using congrArg (u - ·) hdiff
    subst hyv
    have hd : u - y ≠ 0 := fun h0 ↦ (hS.1.1 _ hxy).1 (Sym2.mk_isDiag_iff.mpr (sub_eq_zero.mp h0))
    obtain ⟨_, _, huniq⟩ := hS.1.2.2.2 (u - y) hd
    have heq2 : s(-u, -y) = s(u, y) :=
      (huniq s(-u, -y) ⟨huv, -y, -u, Sym2.eq_swap, by abel⟩).trans
        (huniq s(u, y) ⟨hxy, u, y, rfl, rfl⟩).symm
    rcases Sym2.eq_iff.mp heq2 with ⟨hmu, hmy⟩ | ⟨hmu, _⟩
    · have hu2 : u + u = 0 := by
        have h1 : u = -u := hmu.symm
        calc u + u = -u + u := by rw [← h1]
          _ = 0 := by abel
      have hy2 : y + y = 0 := by
        have h1 : y = -y := hmy.symm
        calc y + y = -y + y := by rw [← h1]
          _ = 0 := by abel
      have hsum0 : pairSum s(u, y) = 0 := by
        rw [pairSum_mk]
        exact hS.1.eq_zero_of_add_self (by
          calc (u + y) + (u + y) = (u + u) + (y + y) := by abel
            _ = 0 := by rw [hu2, hy2, add_zero])
      exact hS.2.1 s(u, y) hxy hsum0
    · exact hS.2.1 s(u, y) hxy (by rw [pairSum_mk, ← hmu]; abel)
  · have hpair : ∀ ⦃x y u v : Γ⦄, s(x, y) ∈ S →
        s(u, v) ∈ Papers.arxiv_2108_01209.negStarter S → x - y = u - v →
        u - x = -pairSum s(x, y) := by
      intro x y u v hxy huv hdiff
      rw [mk_mem_negStarter_iff] at huv
      have hsub : x - y ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ (hS.1.1 _ hxy).1 (Sym2.mk_isDiag_iff.mpr h))
      obtain ⟨_, _, huniq⟩ := hS.1.existsUnique_diff hsub
      have h1 := huniq (x, y) ⟨hxy, rfl⟩
      have h2 := huniq (-v, -u) ⟨by rw [Sym2.eq_swap]; exact huv,
        by calc -v - -u = u - v := by abel
          _ = x - y := hdiff.symm⟩
      have hyu : y = -u := by
        simpa [neg_eq_iff_eq_neg] using (congrArg Prod.snd (h2.trans h1.symm)).symm
      rw [pairSum_mk, hyu]; abel
    intro x₁ y₁ u₁ v₁ x₂ y₂ u₂ v₂ hS₁ hT₁ hd₁ hS₂ hT₂ hd₂ hsh
    rw [hpair hS₁ hT₁ hd₁, hpair hS₂ hT₂ hd₂] at hsh
    exact hS.2.2 hS₁ hS₂ (neg_injective hsh)

end GroupStarters

end Papers.arxiv_2108_01209
