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

public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2108_02384.EmbeddedHomology
public import Papers.arxiv_2108_02384.GeometricRealization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.BoundarySphere
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball

/-!
# Separation Examples for Embedded Homology and Induced Morphisms

This module formalizes two finite separation examples from Section 2.4 of
`main.tex` (`arXiv:2108.02384v1`):

1. `Fin 4` (`\label{ex82}`): hypergraphs `ex82H` and `ex82H'` sharing both $\delta\mathcal{H}$ and
   $\Delta\mathcal{H}$ while $H_1(\mathcal{H}; \mathbb{Z}) = 0$ and
   $H_1(\mathcal{H}'; \mathbb{Z}) \simeq \mathbb{Z}^3$.
2. `Fin 3` (`\label{ex1}`): inclusion `ex1Incl : ex1H.Hom ex1H'` separating the three induced maps
   $\varphi_*$, $(\delta\varphi)_*$, and $(\Delta\varphi)_*$ in degrees `0` and `1`.

## Main declarations

- **First separation example (`Fin 4`)**: `FinHypergraph.ex82H`, `FinHypergraph.ex82H'`,
  `FinHypergraph.ex82_lowerComplex_eq`, `FinHypergraph.ex82_upperComplex_eq_top`,
  `FinHypergraph.ex82H_embeddedHomology_one_subsingleton`,
  `FinHypergraph.ex82H'_embeddedHomology_one_equiv`,
  `FinHypergraph.not_nonempty_ex82_embeddedHomology_one_equiv`.
- **Third separation example (`Fin 3`)**: `FinHypergraph.ex1H`, `FinHypergraph.ex1H'`,
  `FinHypergraph.ex1Incl`, `FinHypergraph.ex1_embeddedHomology_zero_subsingleton`,
  `FinHypergraph.ex1_upperComplex_eq`, `FinHypergraph.ex1H_embeddedHomology_one_equiv`,
  `FinHypergraph.ex1H'_embeddedHomology_one_subsingleton`,
  `FinHypergraph.ex1Incl_embeddedHomologyMap_zero_and_one`,
  `FinHypergraph.ex1_lowerComplex_and_homology`,
  `FinHypergraph.ex1_upperHomology_zero_and_bijective`, `FinHypergraph.ex1_upperHomology_one`,
  `FinHypergraph.ex1_upperComplex_realization_sphere_and_contractible`.

## Source correspondence

Coverage of Examples `\label{ex82}` (`lines 749–776`) and `\label{ex1}` (`lines 910–952`) of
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
end CellHelpers

/-! ### 1. First separation example (`Fin 4`) -/

/-- Hypergraph $\mathcal{H} = \{\{0, 1, 2, 3\}, \{0\}\}$ on `Fin 4`. -/
def ex82H : FinHypergraph (Fin 4) := ofFinset {{0, 1, 2, 3}, {0}} (by decide)
theorem ex82H_def : ex82H = ofFinset {{0, 1, 2, 3}, {0}} (by decide) := rfl
private theorem mem_ex82H_iff {s : Finset (Fin 4)} :
    s ∈ ex82H ↔ s = {0, 1, 2, 3} ∨ s = {0} := by
  rw [ex82H_def, mem_ofFinset_iff, Finset.mem_insert, Finset.mem_singleton]
/-- Hypergraph $\mathcal{H}' = \{\{0, 1, 2, 3\}, \{0, 1\}, \{0, 2\}, \{0, 3\}, \{1, 2\}, \{1, 3\},
\{2, 3\}, \{0\}\}$ on `Fin 4`. -/
def ex82H' : FinHypergraph (Fin 4) :=
  ofFinset {{0, 1, 2, 3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0}} (by decide)
theorem ex82H'_def : ex82H' =
    ofFinset {{0, 1, 2, 3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0}} (by decide) := rfl
private theorem mem_ex82H'_iff {s : Finset (Fin 4)} :
    s ∈ ex82H' ↔ s = {0, 1, 2, 3} ∨ s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} ∨
      s = {1, 2} ∨ s = {1, 3} ∨ s = {2, 3} ∨ s = {0} := by
  rw [ex82H'_def, mem_ofFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Both `ex82H` and `ex82H'` have lower-associated simplicial complex `{{0}}`. -/
theorem ex82_lowerComplex_eq :
    ex82H.lowerComplex = ex82H'.lowerComplex ∧
      (ex82H.lowerComplex : Set (Finset (Fin 4))) = {{0}} := by
  have hH : (ex82H.lowerComplex : Set (Finset (Fin 4))) = {{0}} := by
    ext σ; rw [SetLike.mem_coe, mem_lowerComplex_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hσ, hsub⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne
      rw [mem_ex82H_iff] at hσ
      have h1 : (1 : Fin 4) ∈ σ := by rcases hσ with rfl | rfl <;> simp_all
      have hm1 := mem_ex82H_iff.mp
        (hsub (mem_simplexComplex_iff.mpr ⟨by decide, Finset.singleton_subset_iff.mpr h1⟩))
      revert hm1; decide
    · subst hEq; refine ⟨mem_ex82H_iff.mpr (Or.inr rfl), fun τ hτ ↦ ?_⟩
      obtain ⟨hne, hsub⟩ := mem_simplexComplex_iff.mp hτ
      rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩, mem_ex82H_iff]; exact Or.inr rfl
  have hH' : (ex82H'.lowerComplex : Set (Finset (Fin 4))) = {{0}} := by
    ext σ; rw [SetLike.mem_coe, mem_lowerComplex_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hσ, hsub⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne
      rw [mem_ex82H'_iff] at hσ
      have hex : ∃ v : Fin 4, v ≠ 0 ∧ v ∈ σ := by
        rcases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨3, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact absurd rfl hne
      obtain ⟨v, hv0, hvσ⟩ := hex
      have hmemv := mem_ex82H'_iff.mp
        (hsub (mem_simplexComplex_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr hvσ⟩))
      have hne0 : ({v} : Finset (Fin 4)) ≠ {0} := fun h ↦ hv0 (Finset.singleton_injective h)
      rcases hmemv with h|h|h|h|h|h|h|h <;> exact absurd h (by clear * - hne0; decide +revert)
    · subst hEq; refine ⟨mem_ex82H'_iff.mpr (by simp), fun τ hτ ↦ ?_⟩
      obtain ⟨hne, hsub⟩ := mem_simplexComplex_iff.mp hτ
      rw [Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun x hx ↦ Finset.mem_singleton.mp (hsub hx)⟩, mem_ex82H'_iff]; simp
  exact ⟨SetLike.coe_injective (hH.trans hH'.symm), hH⟩
/-- Both `ex82H` and `ex82H'` have the full tetrahedron `⊤` as their associated simplicial complex.
-/
theorem ex82_upperComplex_eq_top : ex82H.upperComplex = ⊤ ∧ ex82H'.upperComplex = ⊤ := by
  have hH : ex82H.upperComplex = ⊤ := SetLike.ext fun σ ↦
    ⟨fun hσ ↦ (ex82H.upperComplex.isRelLowerSet_faces hσ).1, fun hσ ↦
      mem_upperComplex_iff.mpr ⟨{0, 1, 2, 3}, mem_ex82H_iff.mpr (Or.inl rfl),
        mem_simplexComplex_iff.mpr ⟨((⊤ : PreAbstractSimplicialComplex (Fin 4)).isRelLowerSet_faces
          hσ).1, fun v _ ↦ by fin_cases v <;> decide⟩⟩⟩
  have hle : ex82H ≤ ex82H' := fun σ hσ ↦ by
    rw [mem_ex82H_iff] at hσ; rw [mem_ex82H'_iff]
    rcases hσ with rfl | rfl <;> simp
  exact ⟨hH, top_unique (hH ▸ upperComplex_mono hle)⟩
/-- The first embedded homology group $H_1(\mathcal{H}; \mathbb{Z})$ of `ex82H` vanishes. -/
theorem ex82H_embeddedHomology_one_subsingleton : Subsingleton (ex82H.EmbeddedHomology ℤ 1) :=
  subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
    (no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
      rw [mem_ex82H_iff] at hs; rcases hs with rfl | rfl <;> revert hc <;> decide)
/-- The first embedded homology group $H_1(\mathcal{H}'; \mathbb{Z})$ of `ex82H'` is isomorphic to
$\mathbb{Z}^3$. -/
theorem ex82H'_embeddedHomology_one_equiv :
    Nonempty (ex82H'.EmbeddedHomology ℤ 1 ≃ₗ[ℤ] (Fin 3 → ℤ)) := by
  have hmemK : ∀ (s : Finset (Fin 4)), s.Nonempty → s ∈ ex82H'.upperComplex := fun s hs ↦ by
    rw [ex82_upperComplex_eq_top.2]; exact hs
  have hD2 : ex82H'.upperChainSubmodule ℤ 2 = ⊥ :=
    no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
      rw [mem_ex82H'_iff] at hs
      rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert hc <;> decide
  have hB1 : ex82H'.upperComplex.SubchainBoundaries (ex82H'.infChain ℤ) 1 = ⊥ := by
    rw [PreAbstractSimplicialComplex.subchainBoundaries_def, infChain_succ, hD2, bot_inf_eq,
      Submodule.map_bot]
  have hD1 : ex82H'.upperChainSubmodule ℤ 1 = ⊤ :=
    all_cells_mem_upperChainSubmodule_eq_top ℤ fun s _ hc ↦ by
      rw [mem_ex82H'_iff]; clear * - hc; decide +revert
  let mk0 (i : Fin 4) : ex82H'.upperComplex.OrderedCell 0 :=
    ⟨⟨{i}, hmemK {i} (by simp)⟩, Finset.card_singleton i⟩
  let mk1 (s : Finset (Fin 4)) (hne : s.Nonempty) (hc : s.card = 2) :
      ex82H'.upperComplex.OrderedCell 1 := ⟨⟨s, hmemK s hne⟩, hc⟩
  let f0 := mk1 {0, 1} (by decide) (by decide); let f1 := mk1 {0, 2} (by decide) (by decide)
  let f2 := mk1 {0, 3} (by decide) (by decide); let e0 := mk1 {1, 2} (by decide) (by decide)
  let e1 := mk1 {1, 3} (by decide) (by decide); let e2 := mk1 {2, 3} (by decide) (by decide)
  let t0 : ex82H'.upperComplex.OrderedCell 2 :=
    ⟨⟨{0, 1, 2}, hmemK _ (by decide)⟩, (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3)⟩
  let t1 : ex82H'.upperComplex.OrderedCell 2 :=
    ⟨⟨{0, 1, 3}, hmemK _ (by decide)⟩, (by decide : ({0, 1, 3} : Finset (Fin 4)).card = 3)⟩
  let t2 : ex82H'.upperComplex.OrderedCell 2 :=
    ⟨⟨{0, 2, 3}, hmemK _ (by decide)⟩, (by decide : ({0, 2, 3} : Finset (Fin 4)).card = 3)⟩
  let cells1 : Fin 6 → ex82H'.upperComplex.OrderedCell 1 := ![f0, f1, f2, e0, e1, e2]
  have hinj1 : Function.Injective cells1 :=
    injective_cells_of_sets cells1 ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] (by decide)
      fun i ↦ by fin_cases i <;> rfl
  have hsurj1 : Function.Surjective cells1 := fun c ↦ by
    have hcard : c.1.1.card = 2 := c.2
    have hor : c.1.1 = {0, 1} ∨ c.1.1 = {0, 2} ∨ c.1.1 = {0, 3} ∨
        c.1.1 = {1, 2} ∨ c.1.1 = {1, 3} ∨ c.1.1 = {2, 3} := by
      generalize c.1.1 = s at hcard; revert s hcard; decide
    rcases hor with h | h | h | h | h | h <;> first
      | exact ⟨0, OrderedCell.ext h.symm⟩ | exact ⟨1, OrderedCell.ext h.symm⟩
      | exact ⟨2, OrderedCell.ext h.symm⟩ | exact ⟨3, OrderedCell.ext h.symm⟩
      | exact ⟨4, OrderedCell.ext h.symm⟩ | exact ⟨5, OrderedCell.ext h.symm⟩
  let b0 := OrderedChain.boundary ex82H'.upperComplex ℤ 1 (Finsupp.single t0 1)
  let b1 := OrderedChain.boundary ex82H'.upperComplex ℤ 1 (Finsupp.single t1 1)
  let b2 := OrderedChain.boundary ex82H'.upperComplex ℤ 1 (Finsupp.single t2 1)
  have hb0_eq : b0 = Finsupp.single e0 1 - Finsupp.single f1 1 + Finsupp.single f0 1 :=
    triangleCell_boundary (by decide) (by decide) e0 f1 f0 rfl rfl rfl t0 rfl 1
  have hb1_eq : b1 = Finsupp.single e1 1 - Finsupp.single f2 1 + Finsupp.single f0 1 :=
    triangleCell_boundary (by decide) (by decide) e1 f2 f0 rfl rfl rfl t1 rfl 1
  have hb2_eq : b2 = Finsupp.single e2 1 - Finsupp.single f2 1 + Finsupp.single f1 1 :=
    triangleCell_boundary (by decide) (by decide) e2 f2 f1 rfl rfl rfl t2 rfl 1
  have hb_cyc : ∀ (a0 a1 a2 : ℤ), a0 • b0 + a1 • b1 + a2 • b2 ∈
      ex82H'.upperComplex.SubchainCycles (ex82H'.infChain ℤ) 1 := fun a0 a1 a2 ↦ by
    rw [mem_subchainCycles_infChain_succ_iff, hD1]; refine ⟨Submodule.mem_top, ?_⟩
    dsimp only [b0, b1, b2]
    rw [map_add, map_add, map_smul, map_smul, map_smul, OrderedChain.boundary_boundary_apply,
      OrderedChain.boundary_boundary_apply, OrderedChain.boundary_boundary_apply, smul_zero,
      smul_zero, smul_zero, add_zero, add_zero]
  have hne1 : ∀ i j : Fin 6, i ≠ j → cells1 i ≠ cells1 j := fun i j hij h ↦ hij (hinj1 h)
  let toCoord : ex82H'.upperComplex.SubchainCycles (ex82H'.infChain ℤ) 1 →ₗ[ℤ] (Fin 3 → ℤ) :=
    { toFun := fun z i ↦ match i with | 0 => z.1 e0 | 1 => z.1 e1 | 2 => z.1 e2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let fromCoord : (Fin 3 → ℤ) →ₗ[ℤ] ex82H'.upperComplex.SubchainCycles (ex82H'.infChain ℤ) 1 :=
    { toFun := fun a ↦ ⟨a 0 • b0 + a 1 • b1 + a 2 • b2, hb_cyc (a 0) (a 1) (a 2)⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change (a 0 + b 0) • b0 + (a 1 + b 1) • b1 + (a 2 + b 2) • b2 =
          (a 0 • b0 + a 1 • b1 + a 2 • b2) + (b 0 • b0 + b 1 • b1 + b 2 • b2)
        simp only [add_smul]; abel)
      map_smul' := fun r a ↦ Subtype.ext (by
        change (r * a 0) • b0 + (r * a 1) • b1 + (r * a 2) • b2 =
          r • (a 0 • b0 + a 1 • b1 + a 2 • b2); simp only [mul_smul, smul_add]) }
  have hsng : ∀ i j : Fin 6, i ≠ j → (Finsupp.single (cells1 i) (1 : ℤ)) (cells1 j) = 0 :=
    fun i j hij ↦ Finsupp.single_eq_of_ne (hne1 i j hij).symm
  have hb0_e : b0 e0 = 1 ∧ b0 e1 = 0 ∧ b0 e2 = 0 := by
    rw [hb0_eq]; exact ⟨by
      change (Finsupp.single (cells1 3) (1 : ℤ) - Finsupp.single (cells1 1) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 3) = 1
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        hsng 1 3 (by decide), hsng 0 3 (by decide)]; rfl, by
      change (Finsupp.single (cells1 3) (1 : ℤ) - Finsupp.single (cells1 1) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 4) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 3 4 (by decide),
        hsng 1 4 (by decide), hsng 0 4 (by decide)]; rfl, by
      change (Finsupp.single (cells1 3) (1 : ℤ) - Finsupp.single (cells1 1) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 5) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 3 5 (by decide),
        hsng 1 5 (by decide), hsng 0 5 (by decide)]; rfl⟩
  have hb1_e : b1 e0 = 0 ∧ b1 e1 = 1 ∧ b1 e2 = 0 := by
    rw [hb1_eq]; exact ⟨by
      change (Finsupp.single (cells1 4) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 3) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 4 3 (by decide),
        hsng 2 3 (by decide), hsng 0 3 (by decide)]; rfl, by
      change (Finsupp.single (cells1 4) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 4) = 1
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        hsng 2 4 (by decide), hsng 0 4 (by decide)]; rfl, by
      change (Finsupp.single (cells1 4) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 0) (1 : ℤ)) (cells1 5) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 4 5 (by decide),
        hsng 2 5 (by decide), hsng 0 5 (by decide)]; rfl⟩
  have hb2_e : b2 e0 = 0 ∧ b2 e1 = 0 ∧ b2 e2 = 1 := by
    rw [hb2_eq]; exact ⟨by
      change (Finsupp.single (cells1 5) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 1) (1 : ℤ)) (cells1 3) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 5 3 (by decide),
        hsng 2 3 (by decide), hsng 1 3 (by decide)]; rfl, by
      change (Finsupp.single (cells1 5) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 1) (1 : ℤ)) (cells1 4) = 0
      rw [Finsupp.add_apply, Finsupp.sub_apply, hsng 5 4 (by decide),
        hsng 2 4 (by decide), hsng 1 4 (by decide)]; rfl, by
      change (Finsupp.single (cells1 5) (1 : ℤ) - Finsupp.single (cells1 2) (1 : ℤ) +
        Finsupp.single (cells1 1) (1 : ℤ)) (cells1 5) = 1
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        hsng 2 5 (by decide), hsng 1 5 (by decide)]; rfl⟩
  have hright : toCoord.comp fromCoord = LinearMap.id := by
    refine LinearMap.ext fun a ↦ funext fun i ↦ ?_
    fin_cases i
    · change (a 0 • b0 + a 1 • b1 + a 2 • b2) e0 = a 0
      simp [hb0_e.1, hb1_e.1, hb2_e.1]
    · change (a 0 • b0 + a 1 • b1 + a 2 • b2) e1 = a 1
      simp [hb0_e.2.1, hb1_e.2.1, hb2_e.2.1]
    · change (a 0 • b0 + a 1 • b1 + a 2 • b2) e2 = a 2
      simp [hb0_e.2.2, hb1_e.2.2, hb2_e.2.2]
  have hleft : fromCoord.comp toCoord = LinearMap.id := by
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    let w := z.1 - (fromCoord (toCoord z)).1
    have hw_bdy : OrderedChain.boundary ex82H'.upperComplex ℤ 0 w = 0 := by
      rw [map_sub, (mem_subchainCycles_infChain_succ_iff.mp z.2).2,
        (mem_subchainCycles_infChain_succ_iff.mp (fromCoord (toCoord z)).2).2, sub_zero]
    have hcoord_eq := DFunLike.congr_fun hright (toCoord z)
    have hwe0 : w e0 = 0 := sub_eq_zero.mpr (congrFun hcoord_eq 0).symm
    have hwe1 : w e1 = 0 := sub_eq_zero.mpr (congrFun hcoord_eq 1).symm
    have hwe2 : w e2 = 0 := sub_eq_zero.mpr (congrFun hcoord_eq 2).symm
    have hw_sum := orderedChain_eq_sum_of_bijective cells1 hinj1 hsurj1 w
    rw [Fin.sum_univ_six] at hw_sum
    simp only [cells1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hwe0, hwe1,
      hwe2, Finsupp.single_zero, add_zero] at hw_sum
    rw [hw_sum, map_add, map_add,
      edgeCell_boundary (by decide) (mk0 0) (mk0 1) rfl rfl f0 rfl,
      edgeCell_boundary (by decide) (mk0 0) (mk0 2) rfl rfl f1 rfl,
      edgeCell_boundary (by decide) (mk0 0) (mk0 3) rfl rfl f2 rfl] at hw_bdy
    have hmk_ne : ∀ i j : Fin 4, i ≠ j → mk0 i ≠ mk0 j := fun i j hij h ↦
      hij (Finset.singleton_injective (congrArg (fun c ↦ c.1.1) h))
    have hwf0 : w f0 = 0 := by
      simpa [hmk_ne 0 1 (by decide), hmk_ne 2 1 (by decide), hmk_ne 3 1 (by decide)] using
        congrArg (fun g ↦ g (mk0 1)) hw_bdy
    have hwf1 : w f1 = 0 := by
      simpa [hmk_ne 0 2 (by decide), hmk_ne 1 2 (by decide), hmk_ne 3 2 (by decide)] using
        congrArg (fun g ↦ g (mk0 2)) hw_bdy
    have hwf2 : w f2 = 0 := by
      simpa [hmk_ne 0 3 (by decide), hmk_ne 1 3 (by decide), hmk_ne 2 3 (by decide)] using
        congrArg (fun g ↦ g (mk0 3)) hw_bdy
    have hw0 : w = 0 := by rw [hw_sum, hwf0, hwf1, hwf2]; simp
    exact (sub_eq_zero.mp hw0).symm
  exact ⟨(subchainHomologyEquivCyclesOfBoundariesEqBot ℤ hB1).trans
    { toFun := toCoord, invFun := fromCoord
      left_inv := fun z ↦ LinearMap.congr_fun hleft z
      right_inv := fun a ↦ LinearMap.congr_fun hright a
      map_add' := toCoord.map_add, map_smul' := toCoord.map_smul }⟩
/-- `ex82H` and `ex82H'` do not have isomorphic first embedded homology groups over `ℤ`, even
though both their lower-associated and associated simplicial complexes agree. -/
theorem not_nonempty_ex82_embeddedHomology_one_equiv :
    ¬ Nonempty (ex82H.EmbeddedHomology ℤ 1 ≃ₗ[ℤ] ex82H'.EmbeddedHomology ℤ 1) := by
  have hsubH : Subsingleton (ex82H.EmbeddedHomology ℤ 1) := ex82H_embeddedHomology_one_subsingleton
  rintro ⟨e⟩; obtain ⟨e'⟩ := ex82H'_embeddedHomology_one_equiv
  have hsub : Subsingleton (Fin 3 → ℤ) := (e.trans e').symm.injective.subsingleton
  exact one_ne_zero (congrFun (Subsingleton.elim (fun _ : Fin 3 ↦ (1 : ℤ)) 0) 0)

/-! ### 2. Third separation example (`Fin 3`) -/

/-- Hollow-triangle hypergraph $\mathcal{H} = \{\{0, 1\}, \{1, 2\}, \{0, 2\}\}$ on `Fin 3`. -/
def ex1H : FinHypergraph (Fin 3) := ofFinset {{0, 1}, {1, 2}, {0, 2}} (by decide)
theorem ex1H_def : ex1H = ofFinset {{0, 1}, {1, 2}, {0, 2}} (by decide) := rfl
private theorem mem_ex1H_iff {s : Finset (Fin 3)} :
    s ∈ ex1H ↔ s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by
  rw [ex1H_def, mem_ofFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Filled-triangle-without-vertices hypergraph
$\mathcal{H}' = \{\{0, 1\}, \{1, 2\}, \{0, 2\}, \{0, 1, 2\}\}$ on `Fin 3`. -/
def ex1H' : FinHypergraph (Fin 3) := ofFinset {{0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} (by decide)
theorem ex1H'_def : ex1H' = ofFinset {{0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} (by decide) := rfl
private theorem mem_ex1H'_iff {s : Finset (Fin 3)} :
    s ∈ ex1H' ↔ s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} ∨ s = {0, 1, 2} := by
  rw [ex1H'_def, mem_ofFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
/-- Hypergraph order inclusion `ex1H ≤ ex1H'`. -/
theorem ex1H_le_ex1H' : ex1H ≤ ex1H' := fun σ hσ ↦ by
  rw [mem_ex1H_iff] at hσ; rw [mem_ex1H'_iff]; rcases hσ with h|h|h <;> simp [h]
/-- Canonical inclusion hypergraph morphism `ex1H.Hom ex1H'`. -/
def ex1Incl : ex1H.Hom ex1H' := Hom.inclusion ex1H_le_ex1H'
theorem ex1Incl_def : ex1Incl = Hom.inclusion ex1H_le_ex1H' := rfl
/-- Both `ex1H` and `ex1H'` have vanishing `0`-th embedded homology over `ℤ`. -/
theorem ex1_embeddedHomology_zero_subsingleton :
    Subsingleton (ex1H.EmbeddedHomology ℤ 0) ∧ Subsingleton (ex1H'.EmbeddedHomology ℤ 0) :=
  ⟨subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
      (no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
        rw [mem_ex1H_iff] at hs; rcases hs with rfl|rfl|rfl <;> revert hc <;> decide),
    subsingleton_embeddedHomology_of_upperChainSubmodule_eq_bot
      (no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
        rw [mem_ex1H'_iff] at hs; rcases hs with rfl|rfl|rfl|rfl <;> revert hc <;> decide)⟩
/-- The associated simplicial complexes of `ex1H` and `ex1H'` are `simplexBoundary univ` ($S^1$)
and `⊤` ($*$), respectively. -/
theorem ex1_upperComplex_eq :
    ex1H.upperComplex = PreAbstractSimplicialComplex.simplexBoundary Finset.univ ∧
      ex1H'.upperComplex = ⊤ := by
  constructor
  · refine SetLike.ext fun σ ↦ ?_
    rw [mem_upperComplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary]
    refine ⟨fun ⟨τ, hτ, hσ⟩ ↦ ?_, fun ⟨hne, hssub⟩ ↦ ?_⟩
    · obtain ⟨hne, hστ⟩ := mem_simplexComplex_iff.mp hσ
      rw [mem_ex1H_iff] at hτ; refine ⟨hne, ?_⟩
      rcases hτ with rfl|rfl|rfl <;> exact (by clear * - hστ; decide +revert)
    · have hex : ∃ τ : Finset (Fin 3),
          (τ = {0, 1} ∨ τ = {1, 2} ∨ τ = {0, 2}) ∧ σ ⊆ τ := by revert σ hne hssub; decide
      obtain ⟨τ, hτ, hστ⟩ := hex
      exact ⟨τ, mem_ex1H_iff.mpr hτ, mem_simplexComplex_iff.mpr ⟨hne, hστ⟩⟩
  · exact SetLike.ext fun σ ↦
      ⟨fun hσ ↦ (ex1H'.upperComplex.isRelLowerSet_faces hσ).1, fun hσ ↦
        mem_upperComplex_iff.mpr ⟨{0, 1, 2}, mem_ex1H'_iff.mpr (by simp),
          mem_simplexComplex_iff.mpr
            ⟨((⊤ : PreAbstractSimplicialComplex (Fin 3)).isRelLowerSet_faces hσ).1,
              fun v _ ↦ by fin_cases v <;> decide⟩⟩⟩
private noncomputable def ex1Edge {K : PreAbstractSimplicialComplex (Fin 3)}
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ K) (h12 : ({1, 2} : Finset (Fin 3)) ∈ K)
    (h02 : ({0, 2} : Finset (Fin 3)) ∈ K) (i : Fin 3) : K.OrderedCell 1 :=
  match i with
  | 0 => ⟨⟨{0, 1}, h01⟩, (by decide : ({0, 1} : Finset (Fin 3)).card = 2)⟩
  | 1 => ⟨⟨{1, 2}, h12⟩, (by decide : ({1, 2} : Finset (Fin 3)).card = 2)⟩
  | 2 => ⟨⟨{0, 2}, h02⟩, (by decide : ({0, 2} : Finset (Fin 3)).card = 2)⟩
private theorem ex1_edge_cycle_eq_zero {K : PreAbstractSimplicialComplex (Fin 3)}
    (hsing : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ∈ K)
    (h01 : ({0, 1} : Finset (Fin 3)) ∈ K) (h12 : ({1, 2} : Finset (Fin 3)) ∈ K)
    (h02 : ({0, 2} : Finset (Fin 3)) ∈ K)
    (w : K.OrderedChain ℤ 1) (hw_bdy : OrderedChain.boundary K ℤ 0 w = 0)
    (hwe01 : w (ex1Edge h01 h12 h02 0) = 0) : w = 0 := by
  let mk0 (i : Fin 3) : K.OrderedCell 0 := ⟨⟨{i}, hsing i⟩, Finset.card_singleton i⟩
  let E := ex1Edge h01 h12 h02
  have hinj1 : Function.Injective E :=
    injective_cells_of_sets E ![{0, 1}, {1, 2}, {0, 2}] (by decide) fun i ↦ by fin_cases i <;> rfl
  have hsurj1 : Function.Surjective E := fun c ↦ by
    have hcard : c.1.1.card = 2 := c.2
    have hor : c.1.1 = {0, 1} ∨ c.1.1 = {1, 2} ∨ c.1.1 = {0, 2} := by
      generalize c.1.1 = s at hcard; revert s hcard; decide
    rcases hor with h | h | h
    · exact ⟨0, OrderedCell.ext h.symm⟩
    · exact ⟨1, OrderedCell.ext h.symm⟩
    · exact ⟨2, OrderedCell.ext h.symm⟩
  have hw_sum := orderedChain_eq_sum_of_bijective E hinj1 hsurj1 w
  have hw_sum' : w = Finsupp.single (E 1) (w (E 1)) + Finsupp.single (E 2) (w (E 2)) := by
    conv_lhs => rw [hw_sum, Fin.sum_univ_three]
    change Finsupp.single (E 0) (w (E 0)) + Finsupp.single (E 1) (w (E 1)) +
        Finsupp.single (E 2) (w (E 2)) =
      Finsupp.single (E 1) (w (E 1)) + Finsupp.single (E 2) (w (E 2))
    rw [show w (E 0) = 0 from hwe01, Finsupp.single_zero, zero_add]
  rw [hw_sum', map_add,
    edgeCell_boundary (by decide) (mk0 1) (mk0 2) rfl rfl (E 1) rfl,
    edgeCell_boundary (by decide) (mk0 0) (mk0 2) rfl rfl (E 2) rfl] at hw_bdy
  have hmk_ne : ∀ i j : Fin 3, i ≠ j → mk0 i ≠ mk0 j := fun i j hij h ↦
    hij (Finset.singleton_injective (congrArg (fun c ↦ c.1.1) h))
  have hwe12 : w (E 1) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 1)) hw_bdy
    simp [hmk_ne 2 1 (by decide), hmk_ne 0 1 (by decide)] at h; omega
  have hwe02 : w (E 2) = 0 := by
    have h := congrArg (fun g ↦ g (mk0 0)) hw_bdy
    simp [hmk_ne 2 0 (by decide), hmk_ne 1 0 (by decide)] at h; omega
  rw [hw_sum', hwe12, hwe02]; simp
/-- `ex1H` has first embedded homology isomorphic to `ℤ`. -/
theorem ex1H_embeddedHomology_one_equiv : Nonempty (ex1H.EmbeddedHomology ℤ 1 ≃ₗ[ℤ] ℤ) := by
  have hmem : ∀ (s : Finset (Fin 3)), s.Nonempty ∧ s ⊂ Finset.univ → s ∈ ex1H.upperComplex :=
    fun s hs ↦ by
      rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary]; exact hs
  have hsing : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ∈ ex1H.upperComplex := fun i ↦
    hmem _ (by fin_cases i <;> decide)
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ ex1H.upperComplex := hmem _ (by decide)
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ ex1H.upperComplex := hmem _ (by decide)
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ ex1H.upperComplex := hmem _ (by decide)
  let mk0 (i : Fin 3) : ex1H.upperComplex.OrderedCell 0 :=
    ⟨⟨{i}, hsing i⟩, Finset.card_singleton i⟩
  let E := ex1Edge h01 h12 h02
  have hinj1 : Function.Injective E :=
    injective_cells_of_sets E ![{0, 1}, {1, 2}, {0, 2}] (by decide) fun i ↦ by fin_cases i <;> rfl
  have hne1 : ∀ i j : Fin 3, i ≠ j → E i ≠ E j := fun i j hij h ↦ hij (hinj1 h)
  have hD2 : ex1H.upperChainSubmodule ℤ 2 = ⊥ :=
    no_hyperedges_of_card_upperChainSubmodule_eq_bot ℤ fun s hs hc ↦ by
      rw [mem_ex1H_iff] at hs; rcases hs with rfl|rfl|rfl <;> revert hc <;> decide
  have hB1 : ex1H.upperComplex.SubchainBoundaries (ex1H.infChain ℤ) 1 = ⊥ := by
    rw [PreAbstractSimplicialComplex.subchainBoundaries_def, infChain_succ, hD2, bot_inf_eq,
      Submodule.map_bot]
  have hD1 : ex1H.upperChainSubmodule ℤ 1 = ⊤ :=
    all_cells_mem_upperChainSubmodule_eq_top ℤ fun s hs hc ↦ by
      rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary] at hs
      rw [mem_ex1H_iff]; revert s hs hc; decide
  let γ := Finsupp.single (E 0) (1 : ℤ) + Finsupp.single (E 1) 1 - Finsupp.single (E 2) 1
  have hγ_bdy : OrderedChain.boundary ex1H.upperComplex ℤ 0 γ = 0 := by
    dsimp only [γ]
    rw [map_sub, map_add,
      edgeCell_boundary (by decide) (mk0 0) (mk0 1) rfl rfl (E 0) rfl,
      edgeCell_boundary (by decide) (mk0 1) (mk0 2) rfl rfl (E 1) rfl,
      edgeCell_boundary (by decide) (mk0 0) (mk0 2) rfl rfl (E 2) rfl]; abel
  have hγ_cyc : ∀ a : ℤ, a • γ ∈ ex1H.upperComplex.SubchainCycles (ex1H.infChain ℤ) 1 := fun a ↦ by
    rw [mem_subchainCycles_infChain_succ_iff, hD1]
    exact ⟨Submodule.mem_top, by rw [map_smul, hγ_bdy, smul_zero]⟩
  let toZ : ex1H.upperComplex.SubchainCycles (ex1H.infChain ℤ) 1 →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ z.1 (E 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fromZ : ℤ →ₗ[ℤ] ex1H.upperComplex.SubchainCycles (ex1H.infChain ℤ) 1 :=
    { toFun := fun a ↦ ⟨a • γ, hγ_cyc a⟩
      map_add' := fun a b ↦ Subtype.ext (add_smul a b γ)
      map_smul' := fun r a ↦ Subtype.ext (mul_smul r a γ) }
  have hγ_e01 : γ (E 0) = 1 := by
    dsimp only [γ]
    rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (hne1 0 1 (by decide)),
      Finsupp.single_eq_of_ne (hne1 0 2 (by decide))]; rfl
  have hright : toZ.comp fromZ = LinearMap.id :=
    LinearMap.ext fun a ↦ by change (a • γ) (E 0) = a; rw [Finsupp.smul_apply, hγ_e01]; simp
  have hleft : fromZ.comp toZ = LinearMap.id := by
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    let w := z.1 - (z.1 (E 0)) • γ
    have hw_bdy : OrderedChain.boundary ex1H.upperComplex ℤ 0 w = 0 := by
      rw [map_sub, (mem_subchainCycles_infChain_succ_iff.mp z.2).2, map_smul, hγ_bdy,
        smul_zero, sub_zero]
    have hwe01 : w (E 0) = 0 := by
      dsimp only [w]; rw [Finsupp.sub_apply, Finsupp.smul_apply, hγ_e01, smul_eq_mul, mul_one,
        sub_self]
    exact (sub_eq_zero.mp (ex1_edge_cycle_eq_zero hsing h01 h12 h02 w hw_bdy hwe01)).symm
  exact ⟨(subchainHomologyEquivCyclesOfBoundariesEqBot ℤ hB1).trans
    { toFun := toZ, invFun := fromZ
      left_inv := fun z ↦ LinearMap.congr_fun hleft z
      right_inv := fun a ↦ LinearMap.congr_fun hright a
      map_add' := toZ.map_add, map_smul' := toZ.map_smul }⟩
/-- `ex1H'` has vanishing first embedded homology over `ℤ`. -/
theorem ex1H'_embeddedHomology_one_subsingleton : Subsingleton (ex1H'.EmbeddedHomology ℤ 1) := by
  have hmem : ∀ (s : Finset (Fin 3)), s.Nonempty → s ∈ ex1H'.upperComplex := fun s hs ↦ by
    rw [ex1_upperComplex_eq.2]; exact hs
  have hsing : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ∈ ex1H'.upperComplex := fun i ↦ hmem _ (by simp)
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ ex1H'.upperComplex := hmem _ (by decide)
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ ex1H'.upperComplex := hmem _ (by decide)
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ ex1H'.upperComplex := hmem _ (by decide)
  let E := ex1Edge h01 h12 h02
  have hinj1 : Function.Injective E :=
    injective_cells_of_sets E ![{0, 1}, {1, 2}, {0, 2}] (by decide) fun i ↦ by fin_cases i <;> rfl
  have hne1 : ∀ i j : Fin 3, i ≠ j → E i ≠ E j := fun i j hij h ↦ hij (hinj1 h)
  let t012 : ex1H'.upperComplex.OrderedCell 2 :=
    ⟨⟨{0, 1, 2}, hmem _ (by decide)⟩, (by decide : ({0, 1, 2} : Finset (Fin 3)).card = 3)⟩
  have hD1 : ex1H'.upperChainSubmodule ℤ 1 = ⊤ :=
    all_cells_mem_upperChainSubmodule_eq_top ℤ fun s _ hc ↦ by
      rw [mem_ex1H'_iff]; clear * - hc; decide +revert
  refine subsingleton_subchainHomology_of_cycles_le_boundaries (R := ℤ) fun z hz ↦ ?_
  have ht_inf : Finsupp.single t012 (z (E 0)) ∈ ex1H'.infChain ℤ 2 := by
    rw [infChain_succ, hD1, Submodule.comap_top, inf_top_eq]
    exact single_mem_upperChainSubmodule (mem_ex1H'_iff.mpr (by simp [t012])) (z (E 0))
  refine ⟨Finsupp.single t012 (z (E 0)), ht_inf, ?_⟩
  let u := z - OrderedChain.boundary ex1H'.upperComplex ℤ 1 (Finsupp.single t012 (z (E 0)))
  have hu_bdy : OrderedChain.boundary ex1H'.upperComplex ℤ 0 u = 0 := by
    rw [map_sub, (mem_subchainCycles_infChain_succ_iff.mp hz).2,
      OrderedChain.boundary_boundary_apply, sub_zero]
  have hb_t : OrderedChain.boundary ex1H'.upperComplex ℤ 1 (Finsupp.single t012 (z (E 0))) =
      Finsupp.single (E 1) (z (E 0)) - Finsupp.single (E 2) (z (E 0)) +
        Finsupp.single (E 0) (z (E 0)) :=
    triangleCell_boundary (by decide) (by decide) (E 1) (E 2) (E 0) rfl rfl rfl t012 rfl _
  have hue01 : u (E 0) = 0 := by
    refine sub_boundary_eval_eq_zero z (E 0) _ ?_
    rw [hb_t, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne (hne1 0 1 (by decide)),
      Finsupp.single_eq_of_ne (hne1 0 2 (by decide)), Finsupp.single_eq_same]; simp
  exact (sub_eq_zero.mp (ex1_edge_cycle_eq_zero hsing h01 h12 h02 u hu_bdy hue01)).symm
/-- On embedded homology, `ex1Incl` induces the zero map in degrees `0` and `1`. -/
theorem ex1Incl_embeddedHomologyMap_zero_and_one :
    ex1Incl.embeddedHomologyMap ℤ 0 = 0 ∧ ex1Incl.embeddedHomologyMap ℤ 1 = 0 := by
  have h0 : Subsingleton (ex1H'.EmbeddedHomology ℤ 0) := ex1_embeddedHomology_zero_subsingleton.2
  have h1 : Subsingleton (ex1H'.EmbeddedHomology ℤ 1) := ex1H'_embeddedHomology_one_subsingleton
  exact ⟨LinearMap.ext fun _ ↦ Subsingleton.elim _ _, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
/-- Both `ex1H` and `ex1H'` have empty lower-associated simplicial complex `⊥`, vanishing lower
simplicial homology in every dimension, and zero induced map `ex1Incl.lowerHomologyMap ℤ n`. -/
theorem ex1_lowerComplex_and_homology :
    ex1H.lowerComplex = ⊥ ∧ ex1H'.lowerComplex = ⊥ ∧
    (∀ n : ℕ, Subsingleton (ex1H.lowerComplex.SimplicialHomology ℤ n) ∧
      Subsingleton (ex1H'.lowerComplex.SimplicialHomology ℤ n)) ∧
    (∀ n : ℕ, ex1Incl.lowerHomologyMap ℤ n = 0) := by
  have hbotH : ex1H.lowerComplex = ⊥ := by
    rw [eq_bot_iff]; intro σ hσ
    obtain ⟨hσH, hsub⟩ := mem_lowerComplex_iff.mp hσ
    obtain ⟨v, hv⟩ := ex1H.nonempty_of_mem hσH
    have hmemv := mem_ex1H_iff.mp
      (hsub (mem_simplexComplex_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr hv⟩))
    rcases hmemv with h|h|h <;> exact absurd h (by clear * -; decide +revert)
  have hbotH' : ex1H'.lowerComplex = ⊥ := by
    rw [eq_bot_iff]; intro σ hσ
    obtain ⟨hσH, hsub⟩ := mem_lowerComplex_iff.mp hσ
    obtain ⟨v, hv⟩ := ex1H'.nonempty_of_mem hσH
    have hmemv := mem_ex1H'_iff.mp
      (hsub (mem_simplexComplex_iff.mpr ⟨by simp, Finset.singleton_subset_iff.mpr hv⟩))
    rcases hmemv with h|h|h|h <;> exact absurd h (by clear * -; decide +revert)
  have hsub : ∀ n : ℕ, Subsingleton (ex1H.lowerComplex.SimplicialHomology ℤ n) ∧
      Subsingleton (ex1H'.lowerComplex.SimplicialHomology ℤ n) := fun n ↦
    ⟨by rw [hbotH]; exact PreAbstractSimplicialComplex.subsingleton_simplicialHomology_bot ℤ n,
      by rw [hbotH']; exact PreAbstractSimplicialComplex.subsingleton_simplicialHomology_bot ℤ n⟩
  refine ⟨hbotH, hbotH', hsub, fun n ↦ ?_⟩
  have hsub' := (hsub n).2
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _
/-- Both `ex1H.upperComplex` and `ex1H'.upperComplex` have `0`-th simplicial homology isomorphic to
`ℤ`, and `ex1Incl.upperHomologyMap ℤ 0` is bijective. -/
theorem ex1_upperHomology_zero_and_bijective :
    Nonempty (ex1H.upperComplex.SimplicialHomology ℤ 0 ≃ₗ[ℤ] ℤ) ∧
    Nonempty (ex1H'.upperComplex.SimplicialHomology ℤ 0 ≃ₗ[ℤ] ℤ) ∧
    Function.Bijective (ex1Incl.upperHomologyMap ℤ 0) := by
  have augEqv : ∀ (K : PreAbstractSimplicialComplex (Fin 3)),
      (∀ i : Fin 3, ({i} : Finset (Fin 3)) ∈ K) →
      ({0, 1} : Finset (Fin 3)) ∈ K → ({0, 2} : Finset (Fin 3)) ∈ K →
      {e : K.SimplicialHomology ℤ 0 ≃ₗ[ℤ] ℤ //
        ∀ z : LinearMap.ker (OrderedChain.outBoundary K ℤ 0),
          e (Submodule.Quotient.mk z) = ∑ c ∈ z.1.support, z.1 c} := by
    intro K hsing h01 h02
    let mk0 (i : Fin 3) : K.OrderedCell 0 := ⟨⟨{i}, hsing i⟩, Finset.card_singleton i⟩
    let e01 : K.OrderedCell 1 :=
      ⟨⟨{0, 1}, h01⟩, (by decide : ({0, 1} : Finset (Fin 3)).card = 2)⟩
    let e02 : K.OrderedCell 1 :=
      ⟨⟨{0, 2}, h02⟩, (by decide : ({0, 2} : Finset (Fin 3)).card = 2)⟩
    have hinj0 : Function.Injective mk0 := fun i j hij ↦
      Finset.singleton_injective (congrArg (fun c ↦ c.1.1) hij)
    have hsurj0 : Function.Surjective mk0 := fun c ↦ by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp c.2; exact ⟨i, OrderedCell.ext hi.symm⟩
    let aug : K.OrderedChain ℤ 0 →ₗ[ℤ] ℤ :=
      Finsupp.linearCombination ℤ (fun _ : K.OrderedCell 0 ↦ (1 : ℤ))
    have haug_single : ∀ (c : K.OrderedCell 0) (r : ℤ), aug (Finsupp.single c r) = r :=
      fun c r ↦ by simp [aug]
    have haug_bdy : ∀ w : K.OrderedChain ℤ 1, aug (OrderedChain.boundary K ℤ 0 w) = 0 := fun w ↦ by
      refine Finsupp.induction_linear w (map_zero aug)
        (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero]) fun c r ↦ ?_
      rw [OrderedChain.boundary_single, Fin.sum_univ_two]; simp [haug_single]
    let φ : LinearMap.ker (OrderedChain.outBoundary K ℤ 0) →ₗ[ℤ] ℤ :=
      aug.comp (LinearMap.ker (OrderedChain.outBoundary K ℤ 0)).subtype
    have hφ_surj : Function.Surjective φ := fun a ↦
      ⟨⟨Finsupp.single (mk0 0) a, rfl⟩, haug_single (mk0 0) a⟩
    have hker_eq : (LinearMap.range (OrderedChain.boundary K ℤ 0)).comap
        (LinearMap.ker (OrderedChain.outBoundary K ℤ 0)).subtype = LinearMap.ker φ := by
      ext ⟨z, hz⟩
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hφz ↦ ?_⟩
      · have hw' : OrderedChain.boundary K ℤ 0 w = z := hw
        change aug z = 0; rw [← hw']; exact haug_bdy w
      change aug z = 0 at hφz
      have hz_sum := orderedChain_eq_sum_of_bijective mk0 hinj0 hsurj0 z
      rw [Fin.sum_univ_three] at hz_sum
      have hz0 : z (mk0 0) + z (mk0 1) + z (mk0 2) = 0 := by
        have h := congrArg aug hz_sum
        rw [hφz, map_add, map_add, haug_single, haug_single, haug_single] at h; omega
      refine ⟨Finsupp.single e01 (z (mk0 1)) + Finsupp.single e02 (z (mk0 2)), ?_⟩
      rw [map_add,
        edgeCell_boundary (by decide) (mk0 0) (mk0 1) rfl rfl e01 rfl,
        edgeCell_boundary (by decide) (mk0 0) (mk0 2) rfl rfl e02 rfl]
      conv_rhs => rw [hz_sum]
      have hz0' : z (mk0 0) = -z (mk0 1) - z (mk0 2) := by omega
      rw [hz0', sub_eq_add_neg (-z (mk0 1)), Finsupp.single_add, Finsupp.single_neg,
        Finsupp.single_neg]
      simp only [sub_eq_add_neg, add_assoc]
      abel_nf
    refine ⟨(Submodule.quotEquivOfEq _ _ hker_eq).trans (φ.quotKerEquivOfSurjective hφ_surj),
      fun z ↦ ?_⟩
    change aug z.1 = ∑ c ∈ z.1.support, z.1 c
    simp [aug, Finsupp.linearCombination_apply, Finsupp.sum]
  obtain ⟨eH, heH⟩ := augEqv ex1H.upperComplex
    (fun i ↦ by
      rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary]
      fin_cases i <;> decide)
    (by rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary]; decide)
    (by rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary]; decide)
  obtain ⟨eH', heH'⟩ := augEqv ex1H'.upperComplex
    (fun i ↦ by rw [ex1_upperComplex_eq.2]; exact Finset.singleton_nonempty i)
    (by rw [ex1_upperComplex_eq.2]; exact (by decide : ({0, 1} : Finset (Fin 3)).Nonempty))
    (by rw [ex1_upperComplex_eq.2]; exact (by decide : ({0, 2} : Finset (Fin 3)).Nonempty))
  refine ⟨⟨eH⟩, ⟨eH'⟩, ?_⟩
  have hcomp : eH'.toLinearMap.comp (ex1Incl.upperHomologyMap ℤ 0) = eH.toLinearMap := by
    refine LinearMap.ext fun q ↦ Quotient.inductionOn' q fun z ↦ ?_
    change eH' (Submodule.Quotient.mk ⟨OrderedChain.map ℤ ex1Incl.upperSimplicialMap 0 z.1, _⟩) =
      eH (Submodule.Quotient.mk z)
    rw [heH', heH]
    let sumL (L : PreAbstractSimplicialComplex (Fin 3)) : L.OrderedChain ℤ 0 →ₗ[ℤ] ℤ :=
      Finsupp.linearCombination ℤ (fun _ : L.OrderedCell 0 ↦ (1 : ℤ))
    have hsum_eq : ∀ (L : PreAbstractSimplicialComplex (Fin 3)) (x : L.OrderedChain ℤ 0),
        (∑ c ∈ x.support, x c) = sumL L x := fun L x ↦ by
      simp [sumL, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum_eq, hsum_eq]
    have hlin : (sumL ex1H'.upperComplex).comp
        (OrderedChain.map ℤ ex1Incl.upperSimplicialMap 0) = sumL ex1H.upperComplex := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp c.2
      let d : ex1H'.upperComplex.OrderedCell 0 :=
        ⟨⟨{v}, by rw [ex1_upperComplex_eq.2]; exact Finset.singleton_nonempty v⟩,
          Finset.card_singleton v⟩
      have hmap_single : OrderedChain.map ℤ ex1Incl.upperSimplicialMap 0 (Finsupp.single c 1) =
          Finsupp.single d 1 := by
        apply OrderedChain.toTopChain_injective
        rw [OrderedChain.toTopChain_map, OrderedChain.toTopChain_single,
          OrderedChain.toTopChain_single]
        have htop : ex1Incl.upperSimplicialMap.toTop =
            SimplicialMap.id
              (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex :=
          DFunLike.ext _ _ fun x ↦ by simp [ex1Incl_def]
        rw [htop, TauCeti.OrderedSimplicialChain.map_id, LinearMap.id_apply]
        congr 1; exact AbstractSimplicialComplex.RealizationCell.ext hv
      rw [hmap_single]; simp [sumL]
    exact DFunLike.congr_fun hlin z.1
  have hbij : Function.Bijective (eH'.toLinearMap.comp (ex1Incl.upperHomologyMap ℤ 0)) := by
    rw [hcomp]; exact eH.bijective
  refine ⟨fun x y hxy ↦ hbij.1 (by rw [LinearMap.comp_apply, LinearMap.comp_apply, hxy]),
    fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij.2 (eH' y)
  exact ⟨x, eH'.injective hx⟩
/-- In degree `1`, `ex1H.upperComplex` has simplicial homology isomorphic to `ℤ`,
`ex1H'.upperComplex` has vanishing simplicial homology, and `ex1Incl.upperHomologyMap ℤ 1 = 0`. -/
theorem ex1_upperHomology_one :
    Nonempty (ex1H.upperComplex.SimplicialHomology ℤ 1 ≃ₗ[ℤ] ℤ) ∧
    Subsingleton (ex1H'.upperComplex.SimplicialHomology ℤ 1) ∧
    ex1Incl.upperHomologyMap ℤ 1 = 0 := by
  have h1 : Nonempty (ex1H.upperComplex.SimplicialHomology ℤ 1 ≃ₗ[ℤ] ℤ) := by
    obtain ⟨e⟩ := ex1H_embeddedHomology_one_equiv
    have hD1_ex1 : ex1H.upperChainSubmodule ℤ 1 = ⊤ :=
      all_cells_mem_upperChainSubmodule_eq_top ℤ fun s hs hc ↦ by
        rw [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary] at hs
        rw [mem_ex1H_iff]; revert s hs hc; decide
    have hK_no2 : IsEmpty (ex1H.upperComplex.OrderedCell 2) := ⟨fun c ↦ by
      have hc : c.1.1 ∈ ex1H.upperComplex := c.1.2
      have hc' : c.1.1.Nonempty ∧ c.1.1 ⊂ Finset.univ := by
        simpa [ex1_upperComplex_eq.1, PreAbstractSimplicialComplex.mem_simplexBoundary] using hc
      have hlt := Finset.card_lt_card hc'.2
      have hcard : c.1.1.card = 3 := c.2; simp [hcard] at hlt⟩
    let inv : ex1H.upperComplex.SimplicialHomology ℤ 1 →ₗ[ℤ] ex1H.EmbeddedHomology ℤ 1 :=
      Submodule.mapQ _ _
        ((LinearMap.ker (OrderedChain.outBoundary ex1H.upperComplex ℤ 1)).subtype.codRestrict
          (ex1H.upperComplex.SubchainCycles (ex1H.infChain ℤ) 1) fun z ↦ by
            rw [mem_subchainCycles_infChain_succ_iff, hD1_ex1]; exact ⟨Submodule.mem_top, z.2⟩)
        (by
          rintro ⟨z, hz⟩ ⟨w, hw⟩
          have hw0 : w = 0 := Subsingleton.elim w 0
          have hw' : OrderedChain.boundary ex1H.upperComplex ℤ 1 w = z := hw
          rw [hw0, map_zero] at hw'
          exact ⟨0, zero_mem _, by rw [map_zero]; exact hw'⟩)
    have hbij : Function.Bijective (ex1H.embeddedToUpperHomology ℤ 1) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨inv, fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl,
          fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).symm.trans e⟩
  have h2 : Subsingleton (ex1H'.upperComplex.SimplicialHomology ℤ 1) := by
    have hsubE : Subsingleton (ex1H'.EmbeddedHomology ℤ 1) :=
      ex1H'_embeddedHomology_one_subsingleton
    have hD1_ex1' : ex1H'.upperChainSubmodule ℤ 1 = ⊤ :=
      all_cells_mem_upperChainSubmodule_eq_top ℤ fun s _ hc ↦ by
        rw [mem_ex1H'_iff]; clear * - hc; decide +revert
    have hsurj : Function.Surjective (ex1H'.embeddedToUpperHomology ℤ 1) := fun q ↦ by
      rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
      refine ⟨Submodule.Quotient.mk ⟨z.1, ?_⟩, rfl⟩
      have hz_mem : z.1 ∈ ex1H'.upperComplex.SubchainCycles (ex1H'.infChain ℤ) 1 := by
        rw [mem_subchainCycles_infChain_succ_iff, hD1_ex1']; exact ⟨Submodule.mem_top, z.2⟩
      exact hz_mem
    exact hsurj.subsingleton
  exact ⟨h1, h2, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The geometric realizations of `ex1H.upperComplex` and `ex1H'.upperComplex` in `Realization ⊤`
are homeomorphic to $S^1$ and contractible, respectively (`\label{ex1}`(c)), matching the
canonical realizations of `standardSuccSimplexBoundary 1` and `⊤`. -/
theorem ex1_upperComplex_realization_sphere_and_contractible :
    ex1H.upperComplex =
        (AbstractSimplicialComplex.standardSuccSimplexBoundary
          1).toPreAbstractSimplicialComplex ∧
      ex1H'.upperComplex =
        (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex ∧
      Nonempty
        ((ex1H.upperComplex : FinHypergraph (Fin 3)).geometricRealization
            (⊤ : AbstractSimplicialComplex (Fin 3)) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ContractibleSpace
        ((ex1H'.upperComplex : FinHypergraph (Fin 3)).geometricRealization
          (⊤ : AbstractSimplicialComplex (Fin 3))) ∧
      Nonempty
        (AbstractSimplicialComplex.Realization
            (AbstractSimplicialComplex.standardSuccSimplexBoundary 1) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ContractibleSpace
        (AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3))) := by
  have hbnd : ex1H.upperComplex =
      (AbstractSimplicialComplex.standardSuccSimplexBoundary
        1).toPreAbstractSimplicialComplex := by
    rw [ex1_upperComplex_eq.1,
      AbstractSimplicialComplex.standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  have htop : ex1H'.upperComplex =
      (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex := by
    rw [ex1_upperComplex_eq.2]; exact SetLike.ext fun _ ↦ Iff.rfl
  have hsetH : (ex1H.upperComplex : FinHypergraph (Fin 3)).geometricRealization
        (⊤ : AbstractSimplicialComplex (Fin 3)) =
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3)) |
        x.1.support ∈ PreAbstractSimplicialComplex.simplexBoundary
          (Finset.univ : Finset (Fin 3))} := by
    ext x; simp [ex1_upperComplex_eq.1]
  have hsphere : Nonempty
      ((ex1H.upperComplex : FinHypergraph (Fin 3)).geometricRealization
          (⊤ : AbstractSimplicialComplex (Fin 3)) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    obtain ⟨e⟩ := PreAbstractSimplicialComplex.nonempty_homeomorph_simplexBoundary_sphere
      (A := (⊤ : AbstractSimplicialComplex (Fin 3))) (V := Finset.univ) (n := 1)
      (by decide) fun _ hσ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).1
    exact ⟨(Homeomorph.setCongr hsetH).trans e⟩
  have hball : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  have htopC : ContractibleSpace
      (AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex (Fin 3))) :=
    (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall 2).contractibleSpace
  have hsetH' : (ex1H'.upperComplex : FinHypergraph (Fin 3)).geometricRealization
        (⊤ : AbstractSimplicialComplex (Fin 3)) = Set.univ := by
    rw [htop, geometricRealization_ofPreComplex_self]
  have hH'C : ContractibleSpace
      ((ex1H'.upperComplex : FinHypergraph (Fin 3)).geometricRealization
        (⊤ : AbstractSimplicialComplex (Fin 3))) :=
    ((Homeomorph.setCongr hsetH').trans (Homeomorph.Set.univ _)).contractibleSpace
  exact ⟨hbnd, htop, hsphere, hH'C,
    ⟨AbstractSimplicialComplex.realizationStandardSuccSimplexBoundaryHomeomorphSphere 1⟩, htopC⟩

end FinHypergraph

end Papers.arxiv_2108_02384
