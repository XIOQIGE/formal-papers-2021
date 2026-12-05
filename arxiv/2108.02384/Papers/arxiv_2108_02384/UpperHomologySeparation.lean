module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_02384.EmbeddedHomology

/-!
# Associated-Complex Homology Separation Example on Six Vertices

This module formalizes Example `\label{ex81}` (Figure 1, Section 2.4) of
`main.tex` (`arXiv:2108.02384v1`): two hypergraphs `ex81H` and
`ex81H'` on `Fin 6` sharing the same lower-associated simplicial complex $\delta\mathcal{H}$ and
having isomorphic embedded homology groups $H_n(\mathcal{H}; \mathbb{Z}) \simeq
H_n(\mathcal{H}'; \mathbb{Z})$ in every dimension `n`, while having distinct associated simplicial
complexes $\Delta\mathcal{H} \neq \Delta\mathcal{H}'$ separated by
$H_1(\Delta\mathcal{H}; \mathbb{Z}) \simeq \mathbb{Z}$ versus
$H_1(\Delta\mathcal{H}'; \mathbb{Z}) = 0$.

## Main declarations

- **Hypergraphs and lower complex**: `FinHypergraph.ex81H`, `FinHypergraph.ex81H'`,
  `FinHypergraph.ex81_lowerComplex_eq`.
- **Embedded homology isomorphism**: `FinHypergraph.ex81_embeddedHomology_pos_subsingleton`,
  `FinHypergraph.ex81_embeddedHomology_zero_equiv`, `FinHypergraph.ex81_embeddedHomology_equiv`.
- **Associated simplicial homology separation**: `FinHypergraph.ex81H_upperHomology_one_equiv`,
  `FinHypergraph.ex81H'_upperHomology_one_subsingleton`, `FinHypergraph.ex81_upperComplex_ne`.

## Source correspondence

Coverage of Example `\label{ex81}` (`lines 778–906`, Figure 1) of
`main.tex` (`arXiv:2108.02384v1`).

-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2108_02384

namespace FinHypergraph

open PreAbstractSimplicialComplex (OrderedCell OrderedChain SimplicialMap)

section CellHelpers

private theorem subsingleton_subchainHomology_of_cycles_le_boundaries
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R]
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} {n : ℕ}
    (h : K.SubchainCycles C n ≤ K.SubchainBoundaries C n) :
    Subsingleton (K.SubchainHomology C n) :=
  Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ ↦ h z.2)
private theorem subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
    {V : Type*} [LinearOrder V] {H : FinHypergraph V} {R : Type*} [Ring R] {n : ℕ}
    (h : H.upperChainSubmodule R n = ⊥) : Subsingleton (H.EmbeddedHomology R n) := by
  refine subsingleton_subchainHomology_of_cycles_le_boundaries (R := R) fun z hz ↦ ?_
  have hzD := (H.upperComplex.infChainSubmodule_le (H.upperChainSubmodule R) n) hz.1
  rw [h, Submodule.mem_bot] at hzD
  exact hzD ▸ zero_mem (H.upperComplex.SubchainBoundaries (H.infChain R) n)
private theorem no_hyperedges_of_card_upperChainSubmodule_eq_bot
    {V : Type*} {H : FinHypergraph V} (R : Type*) [Ring R] {n : ℕ}
    (hno : ∀ s : Finset V, s ∈ H → s.card ≠ n + 1) : H.upperChainSubmodule R n = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext c; by_contra hne
  exact hno c.1.1 ((mem_upperChainSubmodule_iff.mp hx) c (Finsupp.mem_support_iff.mpr hne)) c.2
private theorem all_cells_mem_upperChainSubmodule_eq_top
    {V : Type*} {H : FinHypergraph V} (R : Type*) [Ring R] {n : ℕ}
    (hall : ∀ s : Finset V, s ∈ H.upperComplex → s.card = n + 1 → s ∈ H) :
    H.upperChainSubmodule R n = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_upperChainSubmodule_iff.mpr fun c _ ↦ hall c.1.1 c.1.2 c.2
private def subchainHomologyEquivCyclesOfBoundariesEqBot
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (R : Type*) [Ring R]
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} {n : ℕ}
    (h : K.SubchainBoundaries C n = ⊥) : K.SubchainHomology C n ≃ₗ[R] K.SubchainCycles C n :=
  Submodule.quotEquivOfEqBot ((K.SubchainBoundaries C n).comap (K.SubchainCycles C n).subtype)
    (by rw [h, Submodule.comap_bot]; exact LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
private theorem subsingleton_simplicialHomology_of_ker_le_range
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R] {n : ℕ}
    (h : LinearMap.ker (OrderedChain.outBoundary K R n) ≤
      LinearMap.range (OrderedChain.boundary K R n)) : Subsingleton (K.SimplicialHomology R n) :=
  Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ ↦ h z.2)
private theorem orderedChain_eq_sum_of_bijective
    {V : Type*} {K : PreAbstractSimplicialComplex V} {R : Type*} [Semiring R] {m n : ℕ}
    (cells : Fin m → K.OrderedCell n) (hinj : Function.Injective cells)
    (hsurj : Function.Surjective cells) (x : K.OrderedChain R n) :
    x = ∑ i : Fin m, Finsupp.single (cells i) (x (cells i)) := by
  ext c; obtain ⟨i₀, rfl⟩ := hsurj c
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i₀, Finsupp.single_eq_same]
  · exact fun i _ hi ↦ Finsupp.single_eq_of_ne (fun hEq ↦ hi (hinj hEq.symm))
  · exact fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim
private theorem injective_cells_of_sets
    {V : Type*} {K : PreAbstractSimplicialComplex V} {m n : ℕ}
    (cells : Fin m → K.OrderedCell n) (sets : Fin m → Finset V) (hsets : Function.Injective sets)
    (hval : ∀ i, (cells i).1.1 = sets i) : Function.Injective cells :=
  fun i j hij ↦ hsets ((hval i).symm.trans ((congrArg (fun c ↦ c.1.1) hij).trans (hval j)))
private theorem edgeCell_boundary
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R]
    {a b : V} (hab : a < b) (va vb : K.OrderedCell 0) (hva : va.1.1 = {a}) (hvb : vb.1.1 = {b})
    (e : K.OrderedCell 1) (he : e.1.1 = {a, b}) (r : R) :
    OrderedChain.boundary K R 0 (Finsupp.single e r) =
      Finsupp.single vb r - Finsupp.single va r := by
  have hmono : StrictMono ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hve : ⇑e.toTopCell.vertexEmbedding = ![a, b] := by
    have h1 := Finset.orderEmbOfFin_unique e.toTopCell.2
      (fun i ↦ e.toTopCell.vertexEmbedding_mem i) e.toTopCell.strictMono_vertexEmbedding
    have h2 := Finset.orderEmbOfFin_unique e.toTopCell.2
      (fun i ↦ by rw [OrderedCell.toTopCell_val, he]; fin_cases i <;> simp) hmono
    ext i; exact (congrFun h1 i).trans (congrFun h2 i).symm
  have hf0 : e.face 0 = vb := OrderedCell.ext (by
    rw [OrderedCell.face_val, hve, he, hvb]; change ({a, b} : Finset V).erase a = {b}
    rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne)])
  have hf1 : e.face 1 = va := OrderedCell.ext (by
    rw [OrderedCell.face_val, hve, he, hva]; change ({a, b} : Finset V).erase b = {a}
    rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne')])
  rw [OrderedChain.boundary_single, Fin.sum_univ_two, hf0, hf1]; simp [sub_eq_add_neg]
private theorem triangleCell_boundary
    {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {R : Type*} [Ring R]
    {a b d : V} (hab : a < b) (hbd : b < d) (ebd ead eab : K.OrderedCell 1)
    (hebd : ebd.1.1 = {b, d}) (head : ead.1.1 = {a, d}) (heab : eab.1.1 = {a, b})
    (t : K.OrderedCell 2) (ht : t.1.1 = {a, b, d}) (r : R) :
    OrderedChain.boundary K R 1 (Finsupp.single t r) =
      Finsupp.single ebd r - Finsupp.single ead r + Finsupp.single eab r := by
  have had : a < d := hab.trans hbd
  have hmono : StrictMono ![a, b, d] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hve : ⇑t.toTopCell.vertexEmbedding = ![a, b, d] := by
    have h1 := Finset.orderEmbOfFin_unique t.toTopCell.2
      (fun i ↦ t.toTopCell.vertexEmbedding_mem i) t.toTopCell.strictMono_vertexEmbedding
    have h2 := Finset.orderEmbOfFin_unique t.toTopCell.2
      (fun i ↦ by rw [OrderedCell.toTopCell_val, ht]; fin_cases i <;> simp) hmono
    ext i; exact (congrFun h1 i).trans (congrFun h2 i).symm
  have hf0 : t.face 0 = ebd := OrderedCell.ext (by
    rw [OrderedCell.face_val, hve, ht, hebd]; change ({a, b, d} : Finset V).erase a = {b, d}
    rw [Finset.erase_insert (by simp [hab.ne, had.ne])])
  have hf1 : t.face 1 = ead := OrderedCell.ext (by
    rw [OrderedCell.face_val, hve, ht, head]; change ({a, b, d} : Finset V).erase b = {a, d}
    rw [Finset.insert_comm a b {d}, Finset.erase_insert (by simp [hab.ne', hbd.ne])])
  have hf2 : t.face 2 = eab := OrderedCell.ext (by
    rw [OrderedCell.face_val, hve, ht, heab]; ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxd, hm⟩ ↦ hm.elim Or.inl fun h ↦ h.elim Or.inr (fun hd ↦ (hxd hd).elim),
      fun hm ↦ hm.elim (fun ha ↦ ⟨ha ▸ had.ne, Or.inl ha⟩)
        (fun hb ↦ ⟨hb ▸ hbd.ne, Or.inr (Or.inl hb)⟩)⟩)
  rw [OrderedChain.boundary_single, Fin.sum_univ_three, hf0, hf1, hf2]
  simp [sub_eq_add_neg, add_assoc]
private theorem sub_boundary_eval_eq_zero {α : Type*} (z : α →₀ ℤ) (c : α)
    (w : α →₀ ℤ) (hw : w c = z c) : (z - w) c = 0 := by rw [Finsupp.sub_apply, hw, sub_self]
private theorem singleton_lowerComplex_eq {n : ℕ} (H : FinHypergraph (Fin n))
    (hsing : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ H)
    (hno2 : ∀ τ : Finset (Fin n), τ ∈ H → τ.card ≠ 2)
    (hex2 : ∀ σ : Finset (Fin n), σ ∈ H →
      (∀ i : Fin n, σ ≠ {i}) → ∃ τ : Finset (Fin n), τ.Nonempty ∧ τ ⊆ σ ∧ τ.card = 2) :
    (H.lowerComplex : Set (Finset (Fin n))) = {s | ∃ i : Fin n, s = {i}} := by
  ext σ; rw [SetLike.mem_coe, mem_lowerComplex_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hσ, hsub⟩ ↦ ?_, fun ⟨i, hEq⟩ ↦ ?_⟩
  · by_contra hnot; obtain ⟨τ, hne, hτσ, hcard⟩ := hex2 σ hσ (fun i h ↦ hnot ⟨i, h⟩)
    exact hno2 τ (hsub (mem_simplexComplex_iff.mpr ⟨hne, hτσ⟩)) hcard
  · subst hEq; refine ⟨hsing i, fun τ hτ ↦ ?_⟩
    obtain ⟨hne, hsub⟩ := mem_simplexComplex_iff.mp hτ
    rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hne, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩]
    exact hsing i
end CellHelpers

/-- Hypergraph $\mathcal{H} = \{\{0\}, \{1\}, \{2\}, \{3\}, \{4\}, \{5\}, \{0, 1, 3\}, \{1, 2, 4\},
\{3, 4, 5\}\}$ on `Fin 6`. -/
def ex81H : FinHypergraph (Fin 6) :=
  ofFinset {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 3}, {1, 2, 4}, {3, 4, 5}} (by decide)
theorem ex81H_def : ex81H =
    ofFinset {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 3}, {1, 2, 4}, {3, 4, 5}} (by decide) := rfl
private theorem mem_ex81H_iff {s : Finset (Fin 6)} :
    s ∈ ex81H ↔ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {5} ∨
      s = {0, 1, 3} ∨ s = {1, 2, 4} ∨ s = {3, 4, 5} := by
  rw [ex81H_def, mem_ofFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Hypergraph $\mathcal{H}' = \{\{0\}, \{1\}, \{2\}, \{3\}, \{4\}, \{5\}, \{0, 1, 3\},
\{1, 2, 4\}, \{1, 3, 4\}, \{3, 4, 5\}\}$ on `Fin 6`. -/
def ex81H' : FinHypergraph (Fin 6) :=
  ofFinset {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {3, 4, 5}} (by decide)
theorem ex81H'_def : ex81H' =
    ofFinset {{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {3, 4, 5}}
      (by decide) := rfl
private theorem mem_ex81H'_iff {s : Finset (Fin 6)} :
    s ∈ ex81H' ↔ s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {4} ∨ s = {5} ∨
      s = {0, 1, 3} ∨ s = {1, 2, 4} ∨ s = {1, 3, 4} ∨ s = {3, 4, 5} := by
  rw [ex81H'_def, mem_ofFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Both `ex81H` and `ex81H'` have lower-associated simplicial complex consisting of the six
singletons `{{0}, {1}, {2}, {3}, {4}, {5}}`. -/
theorem ex81_lowerComplex_eq :
    ex81H.lowerComplex = ex81H'.lowerComplex ∧
      (ex81H.lowerComplex : Set (Finset (Fin 6))) = {{0}, {1}, {2}, {3}, {4}, {5}} := by
  have hS : ({s : Finset (Fin 6) | ∃ i : Fin 6, s = {i}} : Set (Finset (Fin 6))) =
      {{0}, {1}, {2}, {3}, {4}, {5}} := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [hi],
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl; exacts
        [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]⟩
  have hH := (singleton_lowerComplex_eq ex81H
    (fun i ↦ by rw [mem_ex81H_iff]; fin_cases i <;> decide)
    (fun τ hτ hc ↦ by
      rw [mem_ex81H_iff] at hτ
      rcases hτ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide)
    (fun σ hσ hnot ↦ by
      rw [mem_ex81H_iff] at hσ
      rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact absurd rfl (hnot 0)
      · exact absurd rfl (hnot 1)
      · exact absurd rfl (hnot 2)
      · exact absurd rfl (hnot 3)
      · exact absurd rfl (hnot 4)
      · exact absurd rfl (hnot 5)
      · exact ⟨{0, 1}, by decide, by decide, by decide⟩
      · exact ⟨{1, 2}, by decide, by decide, by decide⟩
      · exact ⟨{3, 4}, by decide, by decide, by decide⟩)).trans hS
  have hH' := (singleton_lowerComplex_eq ex81H'
    (fun i ↦ by rw [mem_ex81H'_iff]; fin_cases i <;> decide)
    (fun τ hτ hc ↦ by
      rw [mem_ex81H'_iff] at hτ
      rcases hτ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide)
    (fun σ hσ hnot ↦ by
      rw [mem_ex81H'_iff] at hσ
      rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact absurd rfl (hnot 0)
      · exact absurd rfl (hnot 1)
      · exact absurd rfl (hnot 2)
      · exact absurd rfl (hnot 3)
      · exact absurd rfl (hnot 4)
      · exact absurd rfl (hnot 5)
      · exact ⟨{0, 1}, by decide, by decide, by decide⟩
      · exact ⟨{1, 2}, by decide, by decide, by decide⟩
      · exact ⟨{1, 3}, by decide, by decide, by decide⟩
      · exact ⟨{3, 4}, by decide, by decide, by decide⟩)).trans hS
  exact ⟨SetLike.coe_injective (hH.trans hH'.symm), hH⟩
private theorem ex81H_upperChainSubmodule_one_eq_bot : ex81H.upperChainSubmodule ℤ 1 = ⊥ :=
  no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
    rw [mem_ex81H_iff] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide
private theorem ex81H'_upperChainSubmodule_one_eq_bot : ex81H'.upperChainSubmodule ℤ 1 = ⊥ :=
  no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
    rw [mem_ex81H'_iff] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide
private theorem ex81_mem_upperComplex_iff (s : Finset (Fin 6)) :
    (s ∈ ex81H.upperComplex ↔ s.Nonempty ∧ (s ⊆ {0, 1, 3} ∨ s ⊆ {1, 2, 4} ∨ s ⊆ {3, 4, 5})) ∧
    (s ∈ ex81H'.upperComplex ↔ s.Nonempty ∧
      (s ⊆ {0, 1, 3} ∨ s ⊆ {1, 2, 4} ∨ s ⊆ {1, 3, 4} ∨ s ⊆ {3, 4, 5})) := by
  constructor <;> rw [mem_upperComplex_iff]
  · refine ⟨fun ⟨σ, hσ, hs⟩ ↦ ?_, fun ⟨hne, hsub⟩ ↦ ?_⟩
    · obtain ⟨hne, hsσ⟩ := mem_simplexComplex_iff.mp hs
      rw [mem_ex81H_iff] at hσ; refine ⟨hne, ?_⟩
      rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact (by clear * - hsσ; decide +revert)
    · rcases hsub with h | h | h
      · exact ⟨{0, 1, 3}, mem_ex81H_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
      · exact ⟨{1, 2, 4}, mem_ex81H_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
      · exact ⟨{3, 4, 5}, mem_ex81H_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
  · refine ⟨fun ⟨σ, hσ, hs⟩ ↦ ?_, fun ⟨hne, hsub⟩ ↦ ?_⟩
    · obtain ⟨hne, hsσ⟩ := mem_simplexComplex_iff.mp hs
      rw [mem_ex81H'_iff] at hσ; refine ⟨hne, ?_⟩
      rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact (by clear * - hsσ; decide +revert)
    · rcases hsub with h | h | h | h
      · exact ⟨{0, 1, 3}, mem_ex81H'_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
      · exact ⟨{1, 2, 4}, mem_ex81H'_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
      · exact ⟨{1, 3, 4}, mem_ex81H'_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
      · exact ⟨{3, 4, 5}, mem_ex81H'_iff.mpr (by decide), mem_simplexComplex_iff.mpr ⟨hne, h⟩⟩
private noncomputable def ex81Edge {K : PreAbstractSimplicialComplex (Fin 6)}
    (hmemE : ∀ s ∈ ([{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] :
      List (Finset (Fin 6))), s ∈ K) (i : Fin 9) : K.OrderedCell 1 :=
  match i with
  | 0 => ⟨⟨{0, 1}, hmemE _ (by decide)⟩, (by decide : ({0, 1} : Finset (Fin 6)).card = 2)⟩
  | 1 => ⟨⟨{0, 3}, hmemE _ (by decide)⟩, (by decide : ({0, 3} : Finset (Fin 6)).card = 2)⟩
  | 2 => ⟨⟨{1, 3}, hmemE _ (by decide)⟩, (by decide : ({1, 3} : Finset (Fin 6)).card = 2)⟩
  | 3 => ⟨⟨{1, 2}, hmemE _ (by decide)⟩, (by decide : ({1, 2} : Finset (Fin 6)).card = 2)⟩
  | 4 => ⟨⟨{1, 4}, hmemE _ (by decide)⟩, (by decide : ({1, 4} : Finset (Fin 6)).card = 2)⟩
  | 5 => ⟨⟨{2, 4}, hmemE _ (by decide)⟩, (by decide : ({2, 4} : Finset (Fin 6)).card = 2)⟩
  | 6 => ⟨⟨{3, 4}, hmemE _ (by decide)⟩, (by decide : ({3, 4} : Finset (Fin 6)).card = 2)⟩
  | 7 => ⟨⟨{3, 5}, hmemE _ (by decide)⟩, (by decide : ({3, 5} : Finset (Fin 6)).card = 2)⟩
  | 8 => ⟨⟨{4, 5}, hmemE _ (by decide)⟩, (by decide : ({4, 5} : Finset (Fin 6)).card = 2)⟩
private theorem ex81Edge_injective {K : PreAbstractSimplicialComplex (Fin 6)}
    (hmemE : ∀ s ∈ ([{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] :
      List (Finset (Fin 6))), s ∈ K) : Function.Injective (ex81Edge hmemE) :=
  injective_cells_of_sets (ex81Edge hmemE)
    ![{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] (by decide)
    fun i ↦ by fin_cases i <;> rfl
private theorem ex81_forest_one_cycle_eq_zero {K : PreAbstractSimplicialComplex (Fin 6)}
    (hsing : ∀ i : Fin 6, ({i} : Finset (Fin 6)) ∈ K)
    (hmemE : ∀ s ∈ ([{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] :
      List (Finset (Fin 6))), s ∈ K)
    (hsurjE : ∀ s : Finset (Fin 6), s ∈ K → s.card = 2 →
      s = {0, 1} ∨ s = {0, 3} ∨ s = {1, 3} ∨ s = {1, 2} ∨ s = {1, 4} ∨ s = {2, 4} ∨
        s = {3, 4} ∨ s = {3, 5} ∨ s = {4, 5})
    (u : K.OrderedChain ℤ 1) (hu_bdy : OrderedChain.boundary K ℤ 0 u = 0)
    (hu01 : u (ex81Edge hmemE 0) = 0) (hu13 : u (ex81Edge hmemE 2) = 0)
    (hu12 : u (ex81Edge hmemE 3) = 0) (hu45 : u (ex81Edge hmemE 8) = 0) : u = 0 := by
  let mk0 (i : Fin 6) : K.OrderedCell 0 := ⟨⟨{i}, hsing i⟩, Finset.card_singleton i⟩
  let E := ex81Edge hmemE
  have hinj1 := ex81Edge_injective hmemE
  have hsurj1 : Function.Surjective E := fun c ↦ by
    rcases hsurjE c.1.1 c.1.2 c.2 with h | h | h | h | h | h | h | h | h <;> first
      | exact ⟨0, OrderedCell.ext h.symm⟩ | exact ⟨1, OrderedCell.ext h.symm⟩
      | exact ⟨2, OrderedCell.ext h.symm⟩ | exact ⟨3, OrderedCell.ext h.symm⟩
      | exact ⟨4, OrderedCell.ext h.symm⟩ | exact ⟨5, OrderedCell.ext h.symm⟩
      | exact ⟨6, OrderedCell.ext h.symm⟩ | exact ⟨7, OrderedCell.ext h.symm⟩
      | exact ⟨8, OrderedCell.ext h.symm⟩
  have hu_sum := orderedChain_eq_sum_of_bijective E hinj1 hsurj1 u
  have hsum9 : ∑ i : Fin 9, Finsupp.single (E i) (u (E i)) =
      Finsupp.single (E 0) (u (E 0)) + Finsupp.single (E 1) (u (E 1)) +
      Finsupp.single (E 2) (u (E 2)) + Finsupp.single (E 3) (u (E 3)) +
      Finsupp.single (E 4) (u (E 4)) + Finsupp.single (E 5) (u (E 5)) +
      Finsupp.single (E 6) (u (E 6)) + Finsupp.single (E 7) (u (E 7)) +
      Finsupp.single (E 8) (u (E 8)) := by simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum9, hu01, hu13, hu12, hu45] at hu_sum
  simp only [Finsupp.single_zero, zero_add, add_zero] at hu_sum
  rw [hu_sum, map_add, map_add, map_add, map_add,
    edgeCell_boundary (by decide) (mk0 0) (mk0 3) rfl rfl (E 1) rfl,
    edgeCell_boundary (by decide) (mk0 1) (mk0 4) rfl rfl (E 4) rfl,
    edgeCell_boundary (by decide) (mk0 2) (mk0 4) rfl rfl (E 5) rfl,
    edgeCell_boundary (by decide) (mk0 3) (mk0 4) rfl rfl (E 6) rfl,
    edgeCell_boundary (by decide) (mk0 3) (mk0 5) rfl rfl (E 7) rfl] at hu_bdy
  have hmk_ne : ∀ i j : Fin 6, i ≠ j → mk0 i ≠ mk0 j := fun i j hij h ↦
    hij (Finset.singleton_injective (congrArg (fun c ↦ c.1.1) h))
  have hue03 : u (E 1) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 0)) hu_bdy
    simp [hmk_ne 3 0 (by decide), hmk_ne 4 0 (by decide), hmk_ne 1 0 (by decide),
      hmk_ne 2 0 (by decide), hmk_ne 5 0 (by decide)] at h; omega
  have hue14 : u (E 4) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 1)) hu_bdy
    simp [hmk_ne 3 1 (by decide), hmk_ne 0 1 (by decide), hmk_ne 4 1 (by decide),
      hmk_ne 2 1 (by decide), hmk_ne 5 1 (by decide)] at h; omega
  have hue24 : u (E 5) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 2)) hu_bdy
    simp [hmk_ne 3 2 (by decide), hmk_ne 0 2 (by decide), hmk_ne 4 2 (by decide),
      hmk_ne 1 2 (by decide), hmk_ne 5 2 (by decide)] at h; omega
  have hue35 : u (E 7) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 5)) hu_bdy
    simp [hmk_ne 3 5 (by decide), hmk_ne 0 5 (by decide), hmk_ne 4 5 (by decide),
      hmk_ne 1 5 (by decide), hmk_ne 2 5 (by decide)] at h; omega
  have hue34 : u (E 6) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 3)) hu_bdy
    simp [hue03, hue14, hue24, hue35, hmk_ne 4 3 (by decide)] at h; omega
  rw [hu_sum, hue03, hue14, hue24, hue34, hue35]; simp
private theorem ex81H_memE :
    ∀ s ∈ ([{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] :
      List (Finset (Fin 6))), s ∈ ex81H.upperComplex := fun s hs ↦
  (ex81_mem_upperComplex_iff s).1.mpr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩)
private theorem ex81H'_memE :
    ∀ s ∈ ([{0, 1}, {0, 3}, {1, 3}, {1, 2}, {1, 4}, {2, 4}, {3, 4}, {3, 5}, {4, 5}] :
      List (Finset (Fin 6))), s ∈ ex81H'.upperComplex := fun s hs ↦
  (ex81_mem_upperComplex_iff s).2.mpr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩)
private theorem ex81_surjE_of_mem {s : Finset (Fin 6)} (hc : s.card = 2)
    (hsub : s ⊆ {0, 1, 3} ∨ s ⊆ {1, 2, 4} ∨ s ⊆ {1, 3, 4} ∨ s ⊆ {3, 4, 5}) :
    s = {0, 1} ∨ s = {0, 3} ∨ s = {1, 3} ∨ s = {1, 2} ∨ s = {1, 4} ∨ s = {2, 4} ∨
      s = {3, 4} ∨ s = {3, 5} ∨ s = {4, 5} := by revert s hc hsub; decide
private theorem ex81H_surjE : ∀ s : Finset (Fin 6), s ∈ ex81H.upperComplex → s.card = 2 →
    s = {0, 1} ∨ s = {0, 3} ∨ s = {1, 3} ∨ s = {1, 2} ∨ s = {1, 4} ∨ s = {2, 4} ∨
      s = {3, 4} ∨ s = {3, 5} ∨ s = {4, 5} := fun s hs hc ↦
  ex81_surjE_of_mem hc (by
    rcases ((ex81_mem_upperComplex_iff s).1.mp hs).2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h)))
private theorem ex81H'_surjE : ∀ s : Finset (Fin 6), s ∈ ex81H'.upperComplex → s.card = 2 →
    s = {0, 1} ∨ s = {0, 3} ∨ s = {1, 3} ∨ s = {1, 2} ∨ s = {1, 4} ∨ s = {2, 4} ∨
      s = {3, 4} ∨ s = {3, 5} ∨ s = {4, 5} := fun s hs hc ↦
  ex81_surjE_of_mem hc ((ex81_mem_upperComplex_iff s).2.mp hs).2
/-- For every `n ≥ 1`, both `ex81H` and `ex81H'` have vanishing `n`-th embedded homology over `ℤ`.
-/
theorem ex81_embeddedHomology_pos_subsingleton :
    ∀ n ≥ 1, Subsingleton (ex81H.EmbeddedHomology ℤ n) ∧
      Subsingleton (ex81H'.EmbeddedHomology ℤ n) := by
  intro n hn; rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
  cases k with
  | zero =>
    exact ⟨subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
        ex81H_upperChainSubmodule_one_eq_bot,
      subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
        ex81H'_upperChainSubmodule_one_eq_bot⟩
  | succ m =>
    cases m with
    | succ r =>
      refine ⟨subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
          (no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ ?_),
        subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
          (no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ ?_)⟩
      · rw [mem_ex81H_iff] at hs
        have hle : s.card ≤ 3 := by
          rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        omega
      · rw [mem_ex81H'_iff] at hs
        have hle : s.card ≤ 3 := by
          rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        omega
    | zero =>
      have hsubH' : Subsingleton (ex81H'.EmbeddedHomology ℤ 2) := by
        refine subsingleton_subchainHomology_of_cycles_le_boundaries (R := ℤ) fun z hz ↦ ?_
        have hz_bdy : OrderedChain.boundary ex81H'.upperComplex ℤ 1 z = 0 :=
          (mem_subchainCycles_infChain_succ_iff.mp hz).2
        let E := ex81Edge ex81H'_memE
        have hne1 : ∀ i j : Fin 9, i ≠ j → E i ≠ E j := fun i j hij h ↦
          hij (ex81Edge_injective ex81H'_memE h)
        let mk2 (s : Finset (Fin 6)) (hs : s ∈ ex81H'.upperComplex) (hc : s.card = 3) :
            ex81H'.upperComplex.OrderedCell 2 := ⟨⟨s, hs⟩, hc⟩
        let t0 := mk2 {0, 1, 3} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
        let t1 := mk2 {1, 2, 4} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
        let t2 := mk2 {1, 3, 4} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
        let t3 := mk2 {3, 4, 5} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
        let cells2 : Fin 4 → ex81H'.upperComplex.OrderedCell 2 := ![t0, t1, t2, t3]
        have hinj2 : Function.Injective cells2 :=
          injective_cells_of_sets cells2 ![{0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {3, 4, 5}] (by decide)
            fun i ↦ by fin_cases i <;> rfl
        have hsurj2 : Function.Surjective cells2 := fun c ↦ by
          have hc := (ex81_mem_upperComplex_iff c.1.1).2.mp c.1.2
          have hcard : c.1.1.card = 3 := c.2
          have hor : c.1.1 = {0, 1, 3} ∨ c.1.1 = {1, 2, 4} ∨ c.1.1 = {1, 3, 4} ∨
              c.1.1 = {3, 4, 5} := by
            generalize c.1.1 = s at hc hcard; revert s hc hcard; decide
          rcases hor with h | h | h | h <;> first
            | exact ⟨0, OrderedCell.ext h.symm⟩ | exact ⟨1, OrderedCell.ext h.symm⟩
            | exact ⟨2, OrderedCell.ext h.symm⟩ | exact ⟨3, OrderedCell.ext h.symm⟩
        have hz_sum := orderedChain_eq_sum_of_bijective cells2 hinj2 hsurj2 z
        rw [Fin.sum_univ_four] at hz_sum
        simp only [cells2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_sum
        rw [hz_sum, map_add, map_add, map_add,
          triangleCell_boundary (by decide) (by decide) (E 2) (E 1) (E 0) rfl rfl rfl t0 rfl,
          triangleCell_boundary (by decide) (by decide) (E 5) (E 4) (E 3) rfl rfl rfl t1 rfl,
          triangleCell_boundary (by decide) (by decide) (E 6) (E 4) (E 2) rfl rfl rfl t2 rfl,
          triangleCell_boundary (by decide) (by decide) (E 8) (E 7) (E 6) rfl rfl rfl t3 rfl]
          at hz_bdy
        have hzt0 : z t0 = 0 := by
          simpa [hne1 2 0 (by decide), hne1 1 0 (by decide), hne1 5 0 (by decide),
            hne1 4 0 (by decide), hne1 3 0 (by decide), hne1 6 0 (by decide),
            hne1 8 0 (by decide), hne1 7 0 (by decide)] using congrArg (fun g ↦ g (E 0)) hz_bdy
        have hzt1 : z t1 = 0 := by
          simpa [hne1 2 3 (by decide), hne1 1 3 (by decide), hne1 0 3 (by decide),
            hne1 5 3 (by decide), hne1 4 3 (by decide), hne1 6 3 (by decide),
            hne1 8 3 (by decide), hne1 7 3 (by decide)] using congrArg (fun g ↦ g (E 3)) hz_bdy
        have hzt3 : z t3 = 0 := by
          simpa [hne1 2 8 (by decide), hne1 1 8 (by decide), hne1 0 8 (by decide),
            hne1 5 8 (by decide), hne1 4 8 (by decide), hne1 3 8 (by decide),
            hne1 6 8 (by decide), hne1 7 8 (by decide)] using congrArg (fun g ↦ g (E 8)) hz_bdy
        have hzt2 : z t2 = 0 := by
          simpa [hzt0, hne1 5 2 (by decide), hne1 4 2 (by decide), hne1 3 2 (by decide),
            hne1 6 2 (by decide), hne1 8 2 (by decide), hne1 7 2 (by decide)] using
            congrArg (fun g ↦ g (E 2)) hz_bdy
        have hz0 : z = 0 := by rw [hz_sum, hzt0, hzt1, hzt2, hzt3]; simp
        exact hz0 ▸ zero_mem (ex81H'.upperComplex.SubchainBoundaries (ex81H'.infChain ℤ) 2)
      have hsubH : Subsingleton (ex81H.EmbeddedHomology ℤ 2) := by
        have hle : ex81H ≤ ex81H' := fun σ hσ ↦ by
          have hσ' := mem_ex81H_iff.mp hσ; rw [mem_ex81H'_iff]
          rcases hσ' with h|h|h|h|h|h|h|h|h <;> simp [h]
        let ιU := SimplicialMap.inclusion (upperComplex_mono hle)
        refine subsingleton_subchainHomology_of_cycles_le_boundaries (R := ℤ) fun z hz ↦ ?_
        have hmap_cyc : OrderedChain.map ℤ ιU 2 z ∈
            ex81H'.upperComplex.SubchainCycles (ex81H'.infChain ℤ) 2 := by
          rw [mem_subchainCycles_infChain_succ_iff]
          have hEqMap : ιU = (Hom.inclusion hle).upperSimplicialMap := DFunLike.ext _ _ fun _ ↦ by
            simp [ιU]
          refine ⟨hEqMap ▸ (Hom.inclusion hle).map_upperChainSubmodule_le ℤ 2
            (Submodule.mem_map_of_mem (mem_subchainCycles_infChain_succ_iff.mp hz).1), ?_⟩
          rw [OrderedChain.boundary_map_apply, (mem_subchainCycles_infChain_succ_iff.mp hz).2,
            map_zero]
        have hq0 : (Submodule.Quotient.mk ⟨OrderedChain.map ℤ ιU 2 z, hmap_cyc⟩ :
            ex81H'.EmbeddedHomology ℤ 2) = 0 := Subsingleton.elim _ 0
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          PreAbstractSimplicialComplex.mem_subchainBoundaries_iff] at hq0
        obtain ⟨w, hw, hw_eq⟩ := hq0
        have hwD : w ∈ ex81H'.upperChainSubmodule ℤ 3 :=
          (ex81H'.upperComplex.infChainSubmodule_le _ 3) hw
        have hbot3 : ex81H'.upperChainSubmodule ℤ 3 = ⊥ :=
          no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
            rw [mem_ex81H'_iff] at hs
            rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide
        rw [hbot3, Submodule.mem_bot] at hwD; rw [hwD, map_zero] at hw_eq
        have hz0 : z = 0 := OrderedChain.map_inclusion_injective ℤ (upperComplex_mono hle) 2
          (hw_eq.symm.trans (map_zero _).symm)
        exact hz0 ▸ zero_mem (ex81H.upperComplex.SubchainBoundaries (ex81H.infChain ℤ) 2)
      exact ⟨hsubH, hsubH'⟩
/-- Both `ex81H` and `ex81H'` have `0`-th embedded homology isomorphic to $\mathbb{Z}^6$. -/
theorem ex81_embeddedHomology_zero_equiv :
    Nonempty (ex81H.EmbeddedHomology ℤ 0 ≃ₗ[ℤ] (Fin 6 → ℤ)) ∧
      Nonempty (ex81H'.EmbeddedHomology ℤ 0 ≃ₗ[ℤ] (Fin 6 → ℤ)) := by
  have buildEqv : ∀ (G : FinHypergraph (Fin 6)),
      (∀ i : Fin 6, ({i} : Finset (Fin 6)) ∈ G) → G.upperChainSubmodule ℤ 1 = ⊥ →
      Nonempty (G.EmbeddedHomology ℤ 0 ≃ₗ[ℤ] (Fin 6 → ℤ)) := by
    intro G hsing hD1
    have hB0 : G.upperComplex.SubchainBoundaries (G.infChain ℤ) 0 = ⊥ := by
      rw [PreAbstractSimplicialComplex.subchainBoundaries_def, infChain_succ, hD1, bot_inf_eq,
        Submodule.map_bot]
    have hD0 : G.upperChainSubmodule ℤ 0 = ⊤ :=
      all_cells_mem_upperChainSubmodule_eq_top ℤ fun s _ hc ↦ by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc; rw [hi]; exact hsing i
    let vCell (i : Fin 6) : G.upperComplex.OrderedCell 0 :=
      ⟨⟨{i}, G.self_le_upperComplex (hsing i)⟩, Finset.card_singleton i⟩
    have hCellEquiv : Fin 6 ≃ G.upperComplex.OrderedCell 0 :=
      { toFun := vCell, invFun := fun c ↦ (c.1.1.orderEmbOfFin c.2) 0
        left_inv := fun i ↦ by simp [vCell]
        right_inv := fun c ↦ OrderedCell.ext (by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp c.2; simp [vCell, ha]) }
    let cycEquiv : G.upperComplex.SubchainCycles (G.infChain ℤ) 0 ≃ₗ[ℤ]
        G.upperComplex.OrderedChain ℤ 0 :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, (G.infChain_zero ℤ).symm ▸ (hD0.symm ▸ Submodule.mem_top), rfl⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ⟨(subchainHomologyEquivCyclesOfBoundariesEqBot ℤ hB0).trans
      (cycEquiv.trans ((Finsupp.domLCongr hCellEquiv.symm).trans
        (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 6))))⟩
  refine ⟨buildEqv ex81H (fun i ↦ mem_ex81H_iff.mpr (by fin_cases i <;> decide))
      ex81H_upperChainSubmodule_one_eq_bot,
    buildEqv ex81H' (fun i ↦ mem_ex81H'_iff.mpr (by fin_cases i <;> decide))
      ex81H'_upperChainSubmodule_one_eq_bot⟩
/-- `ex81H` and `ex81H'` have isomorphic embedded homology over `ℤ` in every dimension `n`. -/
theorem ex81_embeddedHomology_equiv :
    ∀ n : ℕ, Nonempty (ex81H.EmbeddedHomology ℤ n ≃ₗ[ℤ] ex81H'.EmbeddedHomology ℤ n)
  | 0 => by obtain ⟨⟨e⟩, ⟨e'⟩⟩ := ex81_embeddedHomology_zero_equiv; exact ⟨e.trans e'.symm⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := ex81_embeddedHomology_pos_subsingleton (m + 1) (Nat.succ_pos m)
    exact ⟨{ toFun := 0, invFun := 0, left_inv := fun x ↦ Subsingleton.elim _ x
             right_inv := fun y ↦ Subsingleton.elim _ y
             map_add' := fun _ _ ↦ Subsingleton.elim _ _
             map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }⟩
/-- The associated simplicial complex $\Delta\mathcal{H}$ of `ex81H` has first homology isomorphic
to `ℤ`. -/
theorem ex81H_upperHomology_one_equiv :
    Nonempty (ex81H.upperComplex.SimplicialHomology ℤ 1 ≃ₗ[ℤ] ℤ) := by
  have hsing : ∀ i : Fin 6, ({i} : Finset (Fin 6)) ∈ ex81H.upperComplex := fun i ↦
    ex81H.self_le_upperComplex (mem_ex81H_iff.mpr (by fin_cases i <;> decide))
  let mk0 (i : Fin 6) : ex81H.upperComplex.OrderedCell 0 :=
    ⟨⟨{i}, hsing i⟩, Finset.card_singleton i⟩
  let E := ex81Edge ex81H_memE
  have hne1 : ∀ i j : Fin 9, i ≠ j → E i ≠ E j := fun i j hij h ↦
    hij (ex81Edge_injective ex81H_memE h)
  let mk2 (s : Finset (Fin 6)) (hs : s ∈ ex81H.upperComplex) (hc : s.card = 3) :
      ex81H.upperComplex.OrderedCell 2 := ⟨⟨s, hs⟩, hc⟩
  let t0 := mk2 {0, 1, 3} ((ex81_mem_upperComplex_iff _).1.mpr (by decide)) (by decide)
  let t1 := mk2 {1, 2, 4} ((ex81_mem_upperComplex_iff _).1.mpr (by decide)) (by decide)
  let t2 := mk2 {3, 4, 5} ((ex81_mem_upperComplex_iff _).1.mpr (by decide)) (by decide)
  let cells2 : Fin 3 → ex81H.upperComplex.OrderedCell 2 := ![t0, t1, t2]
  have hinj2 : Function.Injective cells2 :=
    injective_cells_of_sets cells2 ![{0, 1, 3}, {1, 2, 4}, {3, 4, 5}] (by decide)
      fun i ↦ by fin_cases i <;> rfl
  have hsurj2 : Function.Surjective cells2 := fun c ↦ by
    have hc := (ex81_mem_upperComplex_iff c.1.1).1.mp c.1.2
    have hcard : c.1.1.card = 3 := c.2
    have hor : c.1.1 = {0, 1, 3} ∨ c.1.1 = {1, 2, 4} ∨ c.1.1 = {3, 4, 5} := by
      generalize c.1.1 = s at hc hcard; revert s hc hcard; decide
    rcases hor with h | h | h <;> first
      | exact ⟨0, OrderedCell.ext h.symm⟩ | exact ⟨1, OrderedCell.ext h.symm⟩
      | exact ⟨2, OrderedCell.ext h.symm⟩
  let φ : LinearMap.ker (OrderedChain.outBoundary ex81H.upperComplex ℤ 1) →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ z.1 (E 0) - z.1 (E 2)
      map_add' := fun x y ↦ by
        change (x.1 (E 0) + y.1 (E 0)) - (x.1 (E 2) + y.1 (E 2)) = _; omega
      map_smul' := fun r x ↦ by
        change r * x.1 (E 0) - r * x.1 (E 2) = r * (x.1 (E 0) - x.1 (E 2)); ring }
  have hφ_bdy : ∀ w : ex81H.upperComplex.OrderedChain ℤ 2,
      OrderedChain.boundary ex81H.upperComplex ℤ 1 w (E 0) -
        OrderedChain.boundary ex81H.upperComplex ℤ 1 w (E 2) = 0 := fun w ↦ by
    have hw_sum := orderedChain_eq_sum_of_bijective cells2 hinj2 hsurj2 w
    have hw_sum' : w = Finsupp.single t0 (w t0) + Finsupp.single t1 (w t1) +
        Finsupp.single t2 (w t2) := by
      conv_lhs => rw [hw_sum, Fin.sum_univ_three]
      rfl
    rw [hw_sum', map_add, map_add,
      triangleCell_boundary (by decide) (by decide) (E 2) (E 1) (E 0) rfl rfl rfl t0 rfl,
      triangleCell_boundary (by decide) (by decide) (E 5) (E 4) (E 3) rfl rfl rfl t1 rfl,
      triangleCell_boundary (by decide) (by decide) (E 8) (E 7) (E 6) rfl rfl rfl t2 rfl]
    have h1 : ∀ j k : Fin 9, j ≠ k → ∀ r : ℤ, (Finsupp.single (E j) r) (E k) = 0 :=
      fun j k hjk r ↦ Finsupp.single_eq_of_ne (hne1 j k hjk).symm
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      h1 2 0 (by decide), h1 1 0 (by decide), h1 1 2 (by decide), h1 0 2 (by decide),
      h1 5 0 (by decide), h1 5 2 (by decide), h1 4 0 (by decide), h1 4 2 (by decide),
      h1 3 0 (by decide), h1 3 2 (by decide), h1 8 0 (by decide), h1 8 2 (by decide),
      h1 7 0 (by decide), h1 7 2 (by decide), h1 6 0 (by decide), h1 6 2 (by decide)]
    ring
  let γ := Finsupp.single (E 2) (1 : ℤ) + Finsupp.single (E 6) 1 - Finsupp.single (E 4) 1
  have hγ_ker : γ ∈ LinearMap.ker (OrderedChain.outBoundary ex81H.upperComplex ℤ 1) := by
    change OrderedChain.boundary ex81H.upperComplex ℤ 0 γ = 0; dsimp only [γ]
    rw [map_sub, map_add,
      edgeCell_boundary (by decide) (mk0 1) (mk0 3) rfl rfl (E 2) rfl,
      edgeCell_boundary (by decide) (mk0 3) (mk0 4) rfl rfl (E 6) rfl,
      edgeCell_boundary (by decide) (mk0 1) (mk0 4) rfl rfl (E 4) rfl]; abel
  have hφ_surj : Function.Surjective φ := fun a ↦ ⟨(-a) • ⟨γ, hγ_ker⟩, by
    change ((-a) • γ) (E 0) - ((-a) • γ) (E 2) = a
    simp [γ, hne1 2 0 (by decide), hne1 6 0 (by decide), hne1 6 2 (by decide),
      hne1 4 0 (by decide), hne1 4 2 (by decide)]⟩
  have hker_eq : (LinearMap.range (OrderedChain.boundary ex81H.upperComplex ℤ 1)).comap
      (LinearMap.ker (OrderedChain.outBoundary ex81H.upperComplex ℤ 1)).subtype =
        LinearMap.ker φ := by
    ext ⟨z, hz⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hφz ↦ ?_⟩
    · have hw' : OrderedChain.boundary ex81H.upperComplex ℤ 1 w = z := hw
      change z (E 0) - z (E 2) = 0; rw [← hw']; exact hφ_bdy w
    change z (E 0) - z (E 2) = 0 at hφz
    let w2 := Finsupp.single t0 (z (E 0)) + Finsupp.single t1 (z (E 3)) +
      Finsupp.single t2 (z (E 8))
    refine ⟨w2, ?_⟩
    let u := z - OrderedChain.boundary ex81H.upperComplex ℤ 1 w2
    have hu_bdy : OrderedChain.boundary ex81H.upperComplex ℤ 0 u = 0 := by
      have hz_bdy : OrderedChain.boundary ex81H.upperComplex ℤ 0 z = 0 := hz
      rw [map_sub, hz_bdy, OrderedChain.boundary_boundary_apply, sub_zero]
    have hb_w2 : OrderedChain.boundary ex81H.upperComplex ℤ 1 w2 =
        (Finsupp.single (E 2) (z (E 0)) - Finsupp.single (E 1) (z (E 0)) +
          Finsupp.single (E 0) (z (E 0))) +
        (Finsupp.single (E 5) (z (E 3)) - Finsupp.single (E 4) (z (E 3)) +
          Finsupp.single (E 3) (z (E 3))) +
        (Finsupp.single (E 8) (z (E 8)) - Finsupp.single (E 7) (z (E 8)) +
          Finsupp.single (E 6) (z (E 8))) := by
      dsimp only [w2]
      rw [map_add, map_add,
        triangleCell_boundary (by decide) (by decide) (E 2) (E 1) (E 0) rfl rfl rfl t0 rfl,
        triangleCell_boundary (by decide) (by decide) (E 5) (E 4) (E 3) rfl rfl rfl t1 rfl,
        triangleCell_boundary (by decide) (by decide) (E 8) (E 7) (E 6) rfl rfl rfl t2 rfl]
    have hu01 : u (E 0) = 0 := by
      refine sub_boundary_eval_eq_zero z (E 0) _ ?_; rw [hb_w2]
      simp [hne1 2 0 (by decide), hne1 1 0 (by decide), hne1 5 0 (by decide), hne1 4 0 (by decide),
        hne1 3 0 (by decide), hne1 8 0 (by decide), hne1 7 0 (by decide), hne1 6 0 (by decide)]
    have hu13 : u (E 2) = 0 := by
      refine sub_boundary_eval_eq_zero z (E 2) _ ?_; rw [hb_w2]
      have h1 : ∀ j k : Fin 9, j ≠ k → ∀ r : ℤ, (Finsupp.single (E j) r) (E k) = 0 :=
        fun j k hjk r ↦ Finsupp.single_eq_of_ne (hne1 j k hjk).symm
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        h1 1 2 (by decide), h1 0 2 (by decide), h1 5 2 (by decide), h1 4 2 (by decide),
        h1 3 2 (by decide), h1 8 2 (by decide), h1 7 2 (by decide), h1 6 2 (by decide)]
      omega
    have hu12 : u (E 3) = 0 := by
      refine sub_boundary_eval_eq_zero z (E 3) _ ?_; rw [hb_w2]
      simp [hne1 2 3 (by decide), hne1 1 3 (by decide), hne1 0 3 (by decide), hne1 5 3 (by decide),
        hne1 4 3 (by decide), hne1 8 3 (by decide), hne1 7 3 (by decide), hne1 6 3 (by decide)]
    have hu45 : u (E 8) = 0 := by
      refine sub_boundary_eval_eq_zero z (E 8) _ ?_; rw [hb_w2]
      simp [hne1 2 8 (by decide), hne1 1 8 (by decide), hne1 0 8 (by decide), hne1 5 8 (by decide),
        hne1 4 8 (by decide), hne1 3 8 (by decide), hne1 7 8 (by decide), hne1 6 8 (by decide)]
    have hu0 := ex81_forest_one_cycle_eq_zero hsing ex81H_memE ex81H_surjE u hu_bdy hu01 hu13 hu12
      hu45
    exact (sub_eq_zero.mp hu0).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker_eq).trans (φ.quotKerEquivOfSurjective hφ_surj)⟩
/-- The associated simplicial complex $\Delta\mathcal{H}'$ of `ex81H'` has vanishing first homology
over `ℤ`. -/
theorem ex81H'_upperHomology_one_subsingleton :
    Subsingleton (ex81H'.upperComplex.SimplicialHomology ℤ 1) := by
  have hsing : ∀ i : Fin 6, ({i} : Finset (Fin 6)) ∈ ex81H'.upperComplex := fun i ↦
    ex81H'.self_le_upperComplex (mem_ex81H'_iff.mpr (by fin_cases i <;> decide))
  let E := ex81Edge ex81H'_memE
  have hne1 : ∀ i j : Fin 9, i ≠ j → E i ≠ E j := fun i j hij h ↦
    hij (ex81Edge_injective ex81H'_memE h)
  let mk2 (s : Finset (Fin 6)) (hs : s ∈ ex81H'.upperComplex) (hc : s.card = 3) :
      ex81H'.upperComplex.OrderedCell 2 := ⟨⟨s, hs⟩, hc⟩
  let t0 := mk2 {0, 1, 3} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
  let t1 := mk2 {1, 2, 4} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
  let t2 := mk2 {1, 3, 4} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
  let t3 := mk2 {3, 4, 5} ((ex81_mem_upperComplex_iff _).2.mpr (by decide)) (by decide)
  refine subsingleton_simplicialHomology_of_ker_le_range fun z hz ↦ ?_
  let w2 := Finsupp.single t0 (z (E 0)) + Finsupp.single t1 (z (E 3)) +
    Finsupp.single t2 (z (E 2) - z (E 0)) + Finsupp.single t3 (z (E 8))
  refine ⟨w2, ?_⟩
  let u := z - OrderedChain.boundary ex81H'.upperComplex ℤ 1 w2
  have hu_bdy : OrderedChain.boundary ex81H'.upperComplex ℤ 0 u = 0 := by
    have hz_bdy : OrderedChain.boundary ex81H'.upperComplex ℤ 0 z = 0 := hz
    rw [map_sub, hz_bdy, OrderedChain.boundary_boundary_apply, sub_zero]
  have hb_w2 : OrderedChain.boundary ex81H'.upperComplex ℤ 1 w2 =
      (Finsupp.single (E 2) (z (E 0)) - Finsupp.single (E 1) (z (E 0)) +
        Finsupp.single (E 0) (z (E 0))) +
      (Finsupp.single (E 5) (z (E 3)) - Finsupp.single (E 4) (z (E 3)) +
        Finsupp.single (E 3) (z (E 3))) +
      (Finsupp.single (E 6) (z (E 2) - z (E 0)) - Finsupp.single (E 4) (z (E 2) - z (E 0)) +
        Finsupp.single (E 2) (z (E 2) - z (E 0))) +
      (Finsupp.single (E 8) (z (E 8)) - Finsupp.single (E 7) (z (E 8)) +
        Finsupp.single (E 6) (z (E 8))) := by
    dsimp only [w2]
    rw [map_add, map_add, map_add,
      triangleCell_boundary (by decide) (by decide) (E 2) (E 1) (E 0) rfl rfl rfl t0 rfl,
      triangleCell_boundary (by decide) (by decide) (E 5) (E 4) (E 3) rfl rfl rfl t1 rfl,
      triangleCell_boundary (by decide) (by decide) (E 6) (E 4) (E 2) rfl rfl rfl t2 rfl,
      triangleCell_boundary (by decide) (by decide) (E 8) (E 7) (E 6) rfl rfl rfl t3 rfl]
  have hu01 : u (E 0) = 0 := by
    refine sub_boundary_eval_eq_zero z (E 0) _ ?_; rw [hb_w2]
    simp [hne1 2 0 (by decide), hne1 1 0 (by decide), hne1 5 0 (by decide), hne1 4 0 (by decide),
      hne1 3 0 (by decide), hne1 6 0 (by decide), hne1 8 0 (by decide), hne1 7 0 (by decide)]
  have hu13 : u (E 2) = 0 := by
    refine sub_boundary_eval_eq_zero z (E 2) _ ?_; rw [hb_w2]
    simp [hne1 1 2 (by decide), hne1 0 2 (by decide), hne1 5 2 (by decide), hne1 4 2 (by decide),
      hne1 3 2 (by decide), hne1 6 2 (by decide), hne1 8 2 (by decide), hne1 7 2 (by decide)]
  have hu12 : u (E 3) = 0 := by
    refine sub_boundary_eval_eq_zero z (E 3) _ ?_; rw [hb_w2]
    simp [hne1 2 3 (by decide), hne1 1 3 (by decide), hne1 0 3 (by decide), hne1 5 3 (by decide),
      hne1 4 3 (by decide), hne1 6 3 (by decide), hne1 8 3 (by decide), hne1 7 3 (by decide)]
  have hu45 : u (E 8) = 0 := by
    refine sub_boundary_eval_eq_zero z (E 8) _ ?_; rw [hb_w2]
    simp [hne1 2 8 (by decide), hne1 1 8 (by decide), hne1 0 8 (by decide), hne1 5 8 (by decide),
      hne1 4 8 (by decide), hne1 3 8 (by decide), hne1 6 8 (by decide), hne1 7 8 (by decide)]
  have hu0 := ex81_forest_one_cycle_eq_zero hsing ex81H'_memE ex81H'_surjE u hu_bdy hu01 hu13 hu12
    hu45
  exact (sub_eq_zero.mp hu0).symm
/-- `ex81H` and `ex81H'` have distinct associated simplicial complexes, even though both their
lower-associated simplicial complexes and their embedded homology groups agree. -/
theorem ex81_upperComplex_ne : ex81H.upperComplex ≠ ex81H'.upperComplex := fun hEq ↦ by
  have hmem : ({1, 3, 4} : Finset (Fin 6)) ∈ ex81H'.upperComplex :=
    ex81H'.self_le_upperComplex (mem_ex81H'_iff.mpr (by decide))
  rw [← hEq] at hmem
  exact absurd ((ex81_mem_upperComplex_iff {1, 3, 4}).1.mp hmem) (by decide)

end FinHypergraph

end Papers.arxiv_2108_02384
