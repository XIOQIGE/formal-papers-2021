module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2112_00276.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Sporadic `(k, t)`-Regular Graphs: Icosahedral Uniqueness, Clebsch Complement, and Schläfli Graph

This module formalizes the icosahedral, Clebsch-complement, and Schläfli constructions and
classifications of sporadic `(k, t)`-regular graphs for small `(k, t)` from Conder, Schillewaert,
and Verret, *Parameters for certain locally-regular graphs* (`arXiv:2112.00276v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_00276.isKTRegular_icosahedronGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_five_two`,
  `Papers.arxiv_2112_00276.nonempty_localGraph_iso_cycleGraph_five`,
  `Papers.arxiv_2112_00276.nonempty_iso_icosahedronGraph_of_connected_isKTRegular`:
  `(5, 2)`-regularity of the 12-vertex icosahedral graph, classification of local graphs of
  `(5, 2)`-regular graphs as `5`-cycles, and global uniqueness of the icosahedral graph among
  connected `(5, 2)`-regular graphs on arbitrary (a priori possibly infinite) vertex sets.
- `Papers.arxiv_2112_00276.clebschGenSet`, `Papers.arxiv_2112_00276.clebschGraph`,
  `Papers.arxiv_2112_00276.isSRGWith_clebschGraph`,
  `Papers.arxiv_2112_00276.isSRGWith_compl_clebschGraph`,
  `Papers.arxiv_2112_00276.connected_compl_clebschGraph`,
  `Papers.arxiv_2112_00276.isKTRegular_compl_clebschGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_ten_six`: the 5-valent Clebsch graph of order `16` as
  an additive Cayley graph on `Fin 4 → ZMod 2`, its `(16, 5, 0, 2)` strong regularity, and the
  `(16, 10, 6, 6)` strong regularity, connectedness, and `(10, 6)`-regularity of its complement.
- `Papers.arxiv_2112_00276.CubicSurfaceLine`, `Papers.arxiv_2112_00276.cubicLineMeets`,
  `Papers.arxiv_2112_00276.schlafliGraph`, `Papers.arxiv_2112_00276.card_cubicSurfaceLine`,
  `Papers.arxiv_2112_00276.isSRGWith_schlafliGraph`,
  `Papers.arxiv_2112_00276.connected_schlafliGraph`,
  `Papers.arxiv_2112_00276.isKTRegular_schlafliGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_sixteen_ten`: canonical double-six combinatorial model
  of the `27` lines on a smooth cubic surface, the `16`-valent Schläfli graph, its
  `(27, 16, 10, 8)` strong regularity, connectedness, and `(16, 10)`-regularity.

## Source correspondence

`main.tex` (lines 358--413):
-  (lines 370--372): `isKTRegular_icosahedronGraph`, `existsKTRegular_five_two`,
  `nonempty_localGraph_iso_cycleGraph_five`,
  `nonempty_iso_icosahedronGraph_of_connected_isKTRegular`,
  `connected_and_isKTRegular_five_two_iff_nonempty_iso_icosahedronGraph`.
-  (lines 374--376): `clebschGenSet`, `clebschGraph`, `card_clebschVert`,
  `isRegularOfDegree_clebschGraph`, `isSRGWith_clebschGraph`, `isSRGWith_compl_clebschGraph`,
  `connected_compl_clebschGraph`, `isKTRegular_compl_clebschGraph`, `existsKTRegular_ten_six`.
-  (lines 409--412): `CubicSurfaceLine`, `cubicLineMeets`, `schlafliGraph`,
  `card_cubicSurfaceLine`, `isRegularOfDegree_schlafliGraph`, `isSRGWith_schlafliGraph`,
  `connected_schlafliGraph`, `isKTRegular_schlafliGraph`, `existsKTRegular_sixteen_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open SimpleGraph

/-! ### 1. Automorphism and Strongly-Regular Graph Helpers -/

section SharedHelpers

/-- Any graph isomorphism preserves finite common-neighbor cardinalities. -/
private lemma card_commonNeighbors_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u v : V) :
    Fintype.card (G.commonNeighbors u v) = Fintype.card (H.commonNeighbors (φ u) (φ v)) := by
  refine Fintype.card_congr
    { toFun := fun z ↦ ⟨φ z.1, φ.map_rel_iff.mpr z.2.1, φ.map_rel_iff.mpr z.2.2⟩
      invFun := fun z ↦ ⟨φ.symm z.1, ?_, ?_⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1) }
  · have h1 := φ.symm.map_rel_iff.mpr z.2.1
    rwa [φ.symm_apply_apply] at h1
  · have h2 := φ.symm.map_rel_iff.mpr z.2.2
    rwa [φ.symm_apply_apply] at h2

/-- Any graph isomorphism preserves finite vertex degrees. -/
private lemma degree_map_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (u : V) : G.degree u = H.degree (φ u) := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree,
    ← Fintype.card_coe (G.neighborFinset u), ← Fintype.card_coe (H.neighborFinset (φ u))]
  refine Fintype.card_congr
    { toFun := fun z ↦ ⟨φ z.1, ?_⟩
      invFun := fun z ↦ ⟨φ.symm z.1, ?_⟩
      left_inv := fun z ↦ Subtype.ext (φ.symm_apply_apply z.1)
      right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1) }
  · rw [mem_neighborFinset]
    exact φ.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp z.2)
  · rw [mem_neighborFinset]
    have hz := φ.symm.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp z.2)
    rwa [φ.symm_apply_apply] at hz

/-- Computable `Finset`-intersection formula for `Fintype.card (G.commonNeighbors u v)`. -/
private lemma card_commonNeighbors_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) = (G.neighborFinset u ∩ G.neighborFinset v).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun z ↦ ⟨z.1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr z.2.1, (G.mem_neighborFinset _ _).mpr z.2.2⟩⟩
      invFun := fun z ↦ ⟨z.1, (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp z.2).1,
        (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp z.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every strongly regular graph on a nonempty vertex type with `0 < μ` has diameter at most `2`
and is therefore connected. -/
private lemma connected_of_isSRGWith {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) : G.Connected := by
  classical
  refine ⟨fun u v ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · have hpos : 0 < Fintype.card (G.commonNeighbors u v) := by
        rw [h.of_not_adj hne hadj]
        exact hμ
      obtain ⟨⟨w, huw, hvw⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact huw.reachable.trans hvw.symm.reachable

end SharedHelpers

/-! ### 2. Icosahedral Graph and Global Uniqueness for `(k, t) = (5, 2)` -/

section Icosahedron

/-- The 12-vertex icosahedral graph `SimpleGraph.icosahedronGraph` is `(5, 2)`-regular. -/
theorem isKTRegular_icosahedronGraph : IsKTRegular SimpleGraph.icosahedronGraph 5 2 := by
  rw [isKTRegular_iff_isRegularOfDegree_and_card_commonNeighbors]
  refine ⟨SimpleGraph.isRegularOfDegree_icosahedronGraph, fun u v huv ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := SimpleGraph.isEdgeTransitive_icosahedronGraph huv
    (by decide : SimpleGraph.icosahedronGraph.Adj 10 0)
  have h10 : Fintype.card (SimpleGraph.icosahedronGraph.commonNeighbors 10 0) = 2 := by
    rw [card_commonNeighbors_eq_card_inter]
    decide
  rw [card_commonNeighbors_map_iso φ u v]
  rcases Sym2.eq_iff.mp hφ with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rwa [hu, hv]
  · rw [hu, hv, card_commonNeighbors_eq_card_inter, Finset.inter_comm,
      ← card_commonNeighbors_eq_card_inter]
    exact h10

/-- Existence of a `(5, 2)`-regular simple graph, witnessed by `SimpleGraph.icosahedronGraph`. -/
theorem existsKTRegular_five_two : ExistsKTRegular 5 2 :=
  .of_isKTRegular isKTRegular_icosahedronGraph

private lemma neighborFinset_eq_pair_of_degree_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {u p q : W} (hdeg : H.degree u = 2)
    (hpq : p ≠ q) (hup : H.Adj u p) (huq : H.Adj u q) :
    H.neighborFinset u = {p, q} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (H.mem_neighborFinset _ _).mpr hup
    · rw [Finset.mem_singleton.mp hz']
      exact (H.mem_neighborFinset _ _).mpr huq
  · rw [H.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hpq]

private lemma eq_univ_of_closed_of_isRegularOfDegree_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hcard : Fintype.card W = 5)
    (hreg : H.IsRegularOfDegree 2) {T : Finset W} (hne : T.Nonempty)
    (hclosed : ∀ x ∈ T, H.neighborFinset x ⊆ T) : T = Finset.univ := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hx_sub : H.neighborFinset x ⊆ T.erase x := fun z hz ↦
    Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset _ _).mp hz)).symm, hclosed x hx hz⟩
  have hT_ge : 3 ≤ T.card := by
    have hle := Finset.card_le_card hx_sub
    rw [H.card_neighborFinset_eq_degree, hreg x, Finset.card_erase_of_mem hx] at hle
    omega
  by_contra hne_univ
  have hdiff_ne : (Finset.univ \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]
    exact fun h ↦ hne_univ (Finset.eq_univ_iff_forall.mpr fun z ↦ h (Finset.mem_univ z))
  obtain ⟨y, hy⟩ := hdiff_ne
  have hy_not : y ∉ T := (Finset.mem_sdiff.mp hy).2
  have hy_sub : H.neighborFinset y ⊆ (Finset.univ \ T).erase y := by
    intro z hz
    have hyz : H.Adj y z := (H.mem_neighborFinset _ _).mp hz
    refine Finset.mem_erase.mpr ⟨hyz.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
    intro hzT
    exact hy_not (hclosed z hzT ((H.mem_neighborFinset _ _).mpr hyz.symm))
  have hle2 := Finset.card_le_card hy_sub
  have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  rw [Finset.card_univ, hcard] at hsdiff
  rw [H.card_neighborFinset_eq_degree, hreg y, Finset.card_erase_of_mem hy] at hle2
  omega

/-- Every `2`-regular simple graph on `5` vertices is isomorphic to `SimpleGraph.cycleGraph 5`. -/
private lemma nonempty_iso_cycleGraph_five_of_card_eq_five {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hcard : Fintype.card W = 5)
    (hreg : H.IsRegularOfDegree 2) :
    Nonempty (H ≃g SimpleGraph.cycleGraph 5) := by
  classical
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hneW
  obtain ⟨x₁, x₄, h14, hN0⟩ :=
    Finset.card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hreg x₀])
  have hadj01 : H.Adj x₀ x₁ := (H.mem_neighborFinset _ _).mp (by simp [hN0])
  have hadj04 : H.Adj x₀ x₄ := (H.mem_neighborFinset _ _).mp (by simp [hN0])
  have h01 : x₀ ≠ x₁ := hadj01.ne
  have h04 : x₀ ≠ x₄ := hadj04.ne
  have hnot14 : ¬ H.Adj x₁ x₄ := by
    intro hadj14
    have hN1 : H.neighborFinset x₁ = {x₀, x₄} :=
      neighborFinset_eq_pair_of_degree_two (hreg x₁) h04 hadj01.symm hadj14
    have hN4 : H.neighborFinset x₄ = {x₀, x₁} :=
      neighborFinset_eq_pair_of_degree_two (hreg x₄) h01 hadj04.symm hadj14.symm
    let T : Finset W := {x₀, x₁, x₄}
    have hTeq : T = Finset.univ := by
      refine eq_univ_of_closed_of_isRegularOfDegree_two hcard hreg ⟨x₀, by simp [T]⟩ ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hN0]; intro u hu; simp [T] at hu ⊢; tauto
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hN1]; intro u hu; simp [T] at hu ⊢; tauto
      · rw [Finset.mem_singleton.mp hz, hN4]; intro u hu; simp [T] at hu ⊢; tauto
    have hTle : T.card ≤ 3 := by
      calc T.card ≤ ({x₁, x₄} : Finset W).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₄} : Finset W).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    have hT5 : T.card = 5 := by rw [hTeq, Finset.card_univ, hcard]
    omega
  obtain ⟨a₁, b₁, hab₁, hN1_raw⟩ :=
    Finset.card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hreg x₁])
  have hx0_mem1 : x₀ ∈ ({a₁, b₁} : Finset W) := by
    rw [← hN1_raw]; exact (H.mem_neighborFinset _ _).mpr hadj01.symm
  obtain ⟨x₂, hx20, hN1⟩ : ∃ x₂ : W, x₂ ≠ x₀ ∧ H.neighborFinset x₁ = {x₀, x₂} := by
    rcases Finset.mem_insert.mp hx0_mem1 with rfl | hb
    · exact ⟨b₁, hab₁.symm, hN1_raw⟩
    · obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨a₁, hab₁, by rw [hN1_raw, Finset.pair_comm]⟩
  have hadj12 : H.Adj x₁ x₂ := (H.mem_neighborFinset _ _).mp (by simp [hN1])
  have h12 : x₁ ≠ x₂ := hadj12.ne
  have h24 : x₂ ≠ x₄ := fun h ↦ hnot14 (h ▸ hadj12)
  obtain ⟨a₄, b₄, hab₄, hN4_raw⟩ :=
    Finset.card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hreg x₄])
  have hx0_mem4 : x₀ ∈ ({a₄, b₄} : Finset W) := by
    rw [← hN4_raw]; exact (H.mem_neighborFinset _ _).mpr hadj04.symm
  obtain ⟨x₃, hx30, hN4⟩ : ∃ x₃ : W, x₃ ≠ x₀ ∧ H.neighborFinset x₄ = {x₀, x₃} := by
    rcases Finset.mem_insert.mp hx0_mem4 with rfl | hb
    · exact ⟨b₄, hab₄.symm, hN4_raw⟩
    · obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨a₄, hab₄, by rw [hN4_raw, Finset.pair_comm]⟩
  have hadj43 : H.Adj x₄ x₃ := (H.mem_neighborFinset _ _).mp (by simp [hN4])
  have h43 : x₄ ≠ x₃ := hadj43.ne
  have h31 : x₃ ≠ x₁ := fun h ↦ hnot14 (h ▸ hadj43).symm
  have h23 : x₂ ≠ x₃ := by
    intro heq
    subst heq
    have hN2 : H.neighborFinset x₂ = {x₁, x₄} :=
      neighborFinset_eq_pair_of_degree_two (hreg x₂) h14 hadj12.symm hadj43.symm
    let T : Finset W := {x₀, x₁, x₂, x₄}
    have hTeq : T = Finset.univ := by
      refine eq_univ_of_closed_of_isRegularOfDegree_two hcard hreg ⟨x₀, by simp [T]⟩ ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hN0]; intro u hu; simp [T] at hu ⊢; tauto
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hN1]; intro u hu; simp [T] at hu ⊢; tauto
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hN2]; intro u hu; simp [T] at hu ⊢; tauto
      · rw [Finset.mem_singleton.mp hz, hN4]; intro u hu; simp [T] at hu ⊢; tauto
    have hTle : T.card ≤ 4 := by
      calc T.card ≤ ({x₁, x₂, x₄} : Finset W).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({x₂, x₄} : Finset W).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({x₄} : Finset W).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hT5 : T.card = 5 := by rw [hTeq, Finset.card_univ, hcard]
    omega
  let f : Fin 5 → W
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃
    | 4 => x₄
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases eq_or_ne i j with rfl | hne
    · rfl
    · exfalso
      fin_cases i <;> fin_cases j <;> dsimp [f] at hij hne
      all_goals first
        | exact hne rfl
        | exact h01 hij | exact h01 hij.symm | exact hx20 hij | exact hx20 hij.symm
        | exact hx30 hij | exact hx30 hij.symm | exact h04 hij | exact h04 hij.symm
        | exact h12 hij | exact h12 hij.symm | exact h31 hij | exact h31 hij.symm
        | exact h14 hij | exact h14 hij.symm | exact h23 hij | exact h23 hij.symm
        | exact h24 hij | exact h24 hij.symm | exact h43 hij | exact h43 hij.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩
  obtain ⟨p₂, q₂, hpq₂, hN2_raw⟩ :=
    Finset.card_eq_two.mp (by rw [H.card_neighborFinset_eq_degree, hreg x₂])
  have hx1_mem2 : x₁ ∈ ({p₂, q₂} : Finset W) := by
    rw [← hN2_raw]; exact (H.mem_neighborFinset _ _).mpr hadj12.symm
  obtain ⟨z₂, hz21, hN2'⟩ : ∃ z₂ : W, z₂ ≠ x₁ ∧ H.neighborFinset x₂ = {x₁, z₂} := by
    rcases Finset.mem_insert.mp hx1_mem2 with rfl | hb
    · exact ⟨q₂, hpq₂.symm, hN2_raw⟩
    · obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨p₂, hpq₂, by rw [hN2_raw, Finset.pair_comm]⟩
  have hadj2z : H.Adj x₂ z₂ := (H.mem_neighborFinset _ _).mp (by simp [hN2'])
  obtain ⟨k, hk⟩ := hf_bij.2 z₂
  have hz2_eq : z₂ = x₃ := by
    fin_cases k <;> dsimp [f] at hk
    · subst hk
      have : x₂ ∈ ({x₁, x₄} : Finset W) := by
        rw [← hN0]; exact (H.mem_neighborFinset _ _).mpr hadj2z.symm
      simp [h12.symm, h24] at this
    · exact absurd hk.symm hz21
    · exact absurd (hk ▸ hadj2z) (H.loopless.irrefl x₂)
    · exact hk.symm
    · subst hk
      have : x₂ ∈ ({x₀, x₃} : Finset W) := by
        rw [← hN4]; exact (H.mem_neighborFinset _ _).mpr hadj2z.symm
      simp [hx20, h23] at this
  rw [hz2_eq] at hN2' hadj2z
  have hN3 : H.neighborFinset x₃ = {x₂, x₄} :=
    neighborFinset_eq_pair_of_degree_two (hreg x₃) h24 hadj2z.symm hadj43.symm
  have hNf : ∀ i : Fin 5, H.neighborFinset (f i) = {f (i - 1), f (i + 1)} := by
    intro i
    fin_cases i
    · change H.neighborFinset x₀ = {x₄, x₁}
      rw [hN0, Finset.pair_comm]
    · exact hN1
    · exact hN2'
    · exact hN3
    · change H.neighborFinset x₄ = {x₃, x₀}
      rw [hN4, Finset.pair_comm]
  let e : Fin 5 ≃ W := Equiv.ofBijective f hf_bij
  have hadj_iff : ∀ i j : Fin 5, H.Adj (e i) (e j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    intro i j
    rw [← mem_neighborFinset]
    change f j ∈ H.neighborFinset (f i) ↔ (SimpleGraph.cycleGraph 5).Adj i j
    rw [hNf i, Finset.mem_insert, Finset.mem_singleton, hf_inj.eq_iff, hf_inj.eq_iff]
    exact (by decide : ∀ a b : Fin 5, (b = a - 1 ∨ b = a + 1) ↔ (SimpleGraph.cycleGraph 5).Adj a b)
      i j
  exact ⟨({ toEquiv := e, map_rel_iff' := fun {i j} ↦ hadj_iff i j } :
    SimpleGraph.cycleGraph 5 ≃g H).symm⟩

/-- In any `(5, 2)`-regular simple graph `G` (on an arbitrary, possibly infinite vertex set), every
local graph `localGraph G v` is isomorphic to the `5`-cycle `SimpleGraph.cycleGraph 5`. -/
theorem nonempty_localGraph_iso_cycleGraph_five {V : Type*} {G : SimpleGraph V}
    (hG : IsKTRegular G 5 2) (v : V) :
    Nonempty (localGraph G v ≃g SimpleGraph.cycleGraph 5) := by
  classical
  let _ : Fintype (G.neighborSet v) := (hG.finite_neighborSet v).fintype
  have hcard : Fintype.card (G.neighborSet v) = 5 :=
    (Set.fintypeCard_eq_ncard _).trans (hG.ncard_neighborSet v)
  have hreg : (localGraph G v).IsRegularOfDegree 2 :=
    isValencyRegular_iff_isRegularOfDegree.mp (hG.isValencyRegular_localGraph v)
  exact nonempty_iso_cycleGraph_five_of_card_eq_five hcard hreg

private lemma exists_other_of_ncard_eq_two {V : Type*} {S : Set V}
    (hfin : S.Finite) (hcard : S.ncard = 2) {z₀ : V} (hz₀ : z₀ ∈ S) :
    ∃ z₁ : V, z₁ ≠ z₀ ∧ S = {z₀, z₁} := by
  have h1 : (S \ {z₀}).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_add_one hz₀ hfin
    omega
  obtain ⟨z₁, hz₁⟩ := Set.ncard_eq_one.mp h1
  have hz₁_mem : z₁ ∈ S \ {z₀} := by rw [hz₁]; exact Set.mem_singleton z₁
  refine ⟨z₁, hz₁_mem.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxz : x = z₀
    · exact Or.inl hxz
    · have : x ∈ S \ {z₀} := ⟨hx, hxz⟩
      rw [hz₁] at this
      exact Or.inr this
  · rintro (rfl | rfl)
    · exact hz₀
    · exact hz₁_mem.1

private lemma eq_pair_of_ncard_eq_two {V : Type*} {S : Set V}
    (hfin : S.Finite) (hcard : S.ncard = 2) {x y : V} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    S = {x, y} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_ hfin).symm
  · rintro z (rfl | rfl) <;> assumption
  · rw [hcard, Set.ncard_pair hxy]

private lemma absurd_closed_subset_neighborSet {V : Type*} {G : SimpleGraph V}
    (hG : IsKTRegular G 5 2) {v : V} {T : Set V}
    (hsub : T ⊆ G.neighborSet v) (hne : T.Nonempty) (hle : T.ncard ≤ 4)
    (hclosed : ∀ x ∈ T, G.commonNeighbors v x ⊆ T) : False := by
  have hfinN : (G.neighborSet v).Finite := hG.finite_neighborSet v
  have hfinT : T.Finite := hfinN.subset hsub
  obtain ⟨x₀, hx₀⟩ := hne
  have hT_ge : 3 ≤ T.ncard := by
    have hsub0 : G.commonNeighbors v x₀ ⊆ T \ {x₀} := fun y hy ↦
      ⟨hclosed x₀ hx₀ hy, fun hyx : y = x₀ ↦ G.loopless.irrefl x₀ (hyx ▸ hy.2)⟩
    have hle0 := Set.ncard_le_ncard hsub0 hfinT.sdiff
    have hsdiff0 := Set.ncard_sdiff_singleton_add_one hx₀ hfinT
    rw [hG.ncard_commonNeighbors (hsub hx₀)] at hle0
    omega
  let U : Set V := G.neighborSet v \ T
  have hfinU : U.Finite := hfinN.sdiff
  have hU_card : U.ncard + T.ncard = 5 := by
    rw [Set.ncard_sdiff_add_ncard_of_subset hsub hfinN, hG.ncard_neighborSet v]
  have hU_pos : 0 < U.ncard := by omega
  obtain ⟨z, hz⟩ := (Set.ncard_pos hfinU).mp hU_pos
  have hz_sub : G.commonNeighbors v z ⊆ U \ {z} := by
    intro y hy
    refine ⟨⟨hy.1, ?_⟩, fun hyz : y = z ↦ G.loopless.irrefl z (hyz ▸ hy.2)⟩
    intro hyT
    exact hz.2 (hclosed y hyT ⟨hz.1, hy.2.symm⟩)
  have hle_z := Set.ncard_le_ncard hz_sub hfinU.sdiff
  have hsdiff_z := Set.ncard_sdiff_singleton_add_one hz hfinU
  rw [hG.ncard_commonNeighbors hz.1] at hle_z
  omega

private lemma ncard_four_elem_le {α : Type*} (x₁ x₂ x₃ x₄ : α) :
    ({x₁, x₂, x₃, x₄} : Set α).ncard ≤ 4 := by
  calc ({x₁, x₂, x₃, x₄} : Set α).ncard
      ≤ ({x₂, x₃, x₄} : Set α).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ ({x₃, x₄} : Set α).ncard + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
    _ ≤ ({x₄} : Set α).ncard + 1 + 1 + 1 := by gcongr; exact Set.ncard_insert_le _ _
    _ = 4 := by simp

/-- Decomposition of `Fin 12` into the upper 5-cycle `0..4`, lower 5-cycle `5..9` (shifted by `-1`),
north pole `10` (`false`), and south pole `11` (`true`). -/
private def icoTagEquiv : Fin 12 ≃ Fin 5 ⊕ Fin 5 ⊕ Bool where
  toFun k :=
    if hk5 : k.val < 5 then Sum.inl ⟨k.val, hk5⟩
    else if hk10 : k.val < 10 then Sum.inr (Sum.inl ((⟨k.val - 5, by omega⟩ : Fin 5) - 1))
    else Sum.inr (Sum.inr (decide (k.val = 11)))
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨5 + (i + 1).val, by omega⟩
    | Sum.inr (Sum.inr false) => 10
    | Sum.inr (Sum.inr true) => 11
  left_inv := by decide
  right_inv := by decide

/-- Combinatorial adjacency on `Fin 5 ⊕ Fin 5 ⊕ Bool` matching the reconstructed icosahedron. -/
private def icoTagAdj : (Fin 5 ⊕ Fin 5 ⊕ Bool) → (Fin 5 ⊕ Fin 5 ⊕ Bool) → Prop
  | Sum.inl i, Sum.inl j => (SimpleGraph.cycleGraph 5).Adj i j
  | Sum.inl i, Sum.inr (Sum.inl j) => j = i - 1 ∨ j = i
  | Sum.inl _, Sum.inr (Sum.inr b) => b = false
  | Sum.inr (Sum.inl i), Sum.inl j => i = j - 1 ∨ i = j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => (SimpleGraph.cycleGraph 5).Adj i j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr b) => b = true
  | Sum.inr (Sum.inr false), Sum.inl _ => True
  | Sum.inr (Sum.inr false), Sum.inr _ => False
  | Sum.inr (Sum.inr true), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr true), _ => False

private instance instDecidableIcoTagAdj : DecidableRel icoTagAdj := fun u v ↦ by
  rcases u with i | i | (_ | _) <;> rcases v with j | j | (_ | _) <;>
    unfold icoTagAdj <;> infer_instance

private lemma icoTagAdj_iff_icosahedronGraph_adj :
    ∀ x y : Fin 12, icoTagAdj (icoTagEquiv x) (icoTagEquiv y) ↔
      SimpleGraph.icosahedronGraph.Adj x y := by
  decide

/-- **Uniqueness of the icosahedral graph** (Brouwer--Cohen--Neumaier): every connected
`(5, 2)`-regular simple graph on an arbitrary (a priori possibly infinite) vertex set `V` is
isomorphic to the `12`-vertex icosahedral graph `SimpleGraph.icosahedronGraph`. -/
theorem nonempty_iso_icosahedronGraph_of_connected_isKTRegular {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsKTRegular G 5 2) :
    Nonempty (G ≃g SimpleGraph.icosahedronGraph) := by
  classical
  -- Step 1: Root `u₀` and 5-cycle `a 0 .. a 4` of `G.neighborSet u₀`.
  obtain ⟨u₀⟩ := hconn.nonempty
  obtain ⟨e₀⟩ := nonempty_localGraph_iso_cycleGraph_five hG u₀
  let a : Fin 5 → V := fun i ↦ (e₀.symm i).1
  have ha_adj_u₀ : ∀ i : Fin 5, G.Adj u₀ (a i) := fun i ↦ (e₀.symm i).2
  have ha_ne_u₀ : ∀ i : Fin 5, a i ≠ u₀ := fun i ↦ (G.ne_of_adj (ha_adj_u₀ i)).symm
  have ha_inj : Function.Injective a := Subtype.val_injective.comp e₀.symm.injective
  have ha_nbhd_u₀ : G.neighborSet u₀ = Set.range a := by
    ext x
    refine ⟨fun hx ↦ ⟨e₀ ⟨x, hx⟩, ?_⟩, ?_⟩
    · change (e₀.symm (e₀ ⟨x, hx⟩)).1 = x
      rw [e₀.symm_apply_apply]
    · rintro ⟨i, rfl⟩
      exact ha_adj_u₀ i
  have ha_adj_iff : ∀ i j : Fin 5, G.Adj (a i) (a j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    intro i j
    rw [← localGraph_adj (G := G) (v := u₀) (x := e₀.symm i) (y := e₀.symm j)]
    exact e₀.symm.map_rel_iff
  have ha_adj_succ : ∀ i : Fin 5, G.Adj (a i) (a (i + 1)) := fun i ↦
    (ha_adj_iff i (i + 1)).mpr
      ((by decide : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj k (k + 1)) i)
  have ha_adj_pred : ∀ i : Fin 5, G.Adj (a i) (a (i - 1)) := fun i ↦
    (ha_adj_iff i (i - 1)).mpr
      ((by decide : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj k (k - 1)) i)
  -- Step 2: Second common neighbor `b i ≠ u₀` of `a i` and `a (i + 1)`.
  have hex_b : ∀ i : Fin 5,
      ∃ z : V, z ≠ u₀ ∧ G.commonNeighbors (a i) (a (i + 1)) = {u₀, z} := fun i ↦
    exists_other_of_ncard_eq_two (hG.finite_commonNeighbors (a i) (a (i + 1)))
      (hG.ncard_commonNeighbors (ha_adj_succ i)) ⟨(ha_adj_u₀ i).symm, (ha_adj_u₀ (i + 1)).symm⟩
  let b : Fin 5 → V := fun i ↦ Classical.choose (hex_b i)
  have hb_ne_u₀ : ∀ i : Fin 5, b i ≠ u₀ := fun i ↦ (Classical.choose_spec (hex_b i)).1
  have hcn_a_succ : ∀ i : Fin 5, G.commonNeighbors (a i) (a (i + 1)) = {u₀, b i} :=
    fun i ↦ (Classical.choose_spec (hex_b i)).2
  have hb_mem_cn : ∀ i : Fin 5, b i ∈ G.commonNeighbors (a i) (a (i + 1)) := fun i ↦ by
    rw [hcn_a_succ i]; exact Or.inr rfl
  have ha_adj_b_self : ∀ i : Fin 5, G.Adj (a i) (b i) := fun i ↦ (hb_mem_cn i).1
  have ha_succ_adj_b : ∀ i : Fin 5, G.Adj (a (i + 1)) (b i) := fun i ↦ (hb_mem_cn i).2
  have ha_adj_b_pred : ∀ i : Fin 5, G.Adj (a i) (b (i - 1)) := fun i ↦ by
    have h := ha_succ_adj_b (i - 1)
    rwa [sub_add_cancel] at h
  -- Step 3: `b i` is not adjacent to `u₀` and is disjoint from `Set.range a`.
  have hcy5_no_tri : ∀ i k : Fin 5,
      ¬ ((SimpleGraph.cycleGraph 5).Adj i k ∧ (SimpleGraph.cycleGraph 5).Adj (i + 1) k) := by
    decide
  have hb_not_adj_u₀ : ∀ i : Fin 5, ¬ G.Adj u₀ (b i) := by
    intro i hadj
    have hmem : b i ∈ Set.range a := ha_nbhd_u₀ ▸ hadj
    obtain ⟨k, hk⟩ := hmem
    have h1 : (SimpleGraph.cycleGraph 5).Adj i k := (ha_adj_iff i k).mp (hk ▸ ha_adj_b_self i)
    have h2 : (SimpleGraph.cycleGraph 5).Adj (i + 1) k :=
      (ha_adj_iff (i + 1) k).mp (hk ▸ ha_succ_adj_b i)
    exact hcy5_no_tri i k ⟨h1, h2⟩
  have hb_ne_a : ∀ i j : Fin 5, b i ≠ a j := fun i j h ↦
    hb_not_adj_u₀ i (h ▸ ha_adj_u₀ j)
  -- Step 4: Structure of `G.neighborSet (a i)` and adjacency `G.Adj (b (i - 1)) (b i)`.
  have hfin5_pred_ne_succ : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
  have hcn_a_u₀ : ∀ i : Fin 5, G.commonNeighbors (a i) u₀ = {a (i - 1), a (i + 1)} := by
    intro i
    have hne : a (i - 1) ≠ a (i + 1) := fun h ↦ hfin5_pred_ne_succ i (ha_inj h)
    exact eq_pair_of_ncard_eq_two (hG.finite_commonNeighbors (a i) u₀)
      (hG.ncard_commonNeighbors (ha_adj_u₀ i).symm) hne
      ⟨ha_adj_pred i, ha_adj_u₀ (i - 1)⟩ ⟨ha_adj_succ i, ha_adj_u₀ (i + 1)⟩
  have hcn_a_pred : ∀ i : Fin 5, G.commonNeighbors (a i) (a (i - 1)) = {u₀, b (i - 1)} := by
    intro i
    rw [SimpleGraph.commonNeighbors_symm]
    have h := hcn_a_succ (i - 1)
    rwa [sub_add_cancel] at h
  have hb_pred_ne : ∀ i : Fin 5, b (i - 1) ≠ b i := by
    intro i heq
    let T : Set V := {u₀, a (i - 1), a (i + 1), b i}
    have hsub : T ⊆ G.neighborSet (a i) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact (ha_adj_u₀ i).symm
      · exact ha_adj_pred i
      · exact ha_adj_succ i
      · exact ha_adj_b_self i
    have hcn_bi : G.commonNeighbors (a i) (b i) = {a (i - 1), a (i + 1)} := by
      have hne : a (i - 1) ≠ a (i + 1) := fun h ↦ hfin5_pred_ne_succ i (ha_inj h)
      refine eq_pair_of_ncard_eq_two (hG.finite_commonNeighbors (a i) (b i))
        (hG.ncard_commonNeighbors (ha_adj_b_self i)) hne
        ⟨ha_adj_pred i, ?_⟩ ⟨ha_adj_succ i, (ha_succ_adj_b i).symm⟩
      rw [← heq]
      exact (ha_adj_b_self (i - 1)).symm
    refine absurd_closed_subset_neighborSet hG hsub ⟨u₀, by simp [T]⟩
      (ncard_four_elem_le _ _ _ _) ?_
    rintro x (rfl | rfl | rfl | rfl)
    · rw [hcn_a_u₀ i]; intro z hz; simp [T] at hz ⊢; tauto
    · rw [hcn_a_pred i, heq]; intro z hz; simp [T] at hz ⊢; tauto
    · rw [hcn_a_succ i]; intro z hz; simp [T] at hz ⊢; tauto
    · rw [hcn_bi]; intro z hz; simp [T] at hz ⊢; tauto
  have hnbhd_a : ∀ i : Fin 5,
      G.neighborSet (a i) = {u₀, a (i - 1), a (i + 1), b (i - 1), b i} := by
    intro i
    let S : Set V := {u₀, a (i - 1), a (i + 1), b (i - 1), b i}
    have hsub : S ⊆ G.neighborSet (a i) := by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact (ha_adj_u₀ i).symm
      · exact ha_adj_pred i
      · exact ha_adj_succ i
      · exact ha_adj_b_pred i
      · exact ha_adj_b_self i
    have hne_a : a (i - 1) ≠ a (i + 1) := fun h ↦ hfin5_pred_ne_succ i (ha_inj h)
    have hcardS : S.ncard = 5 := by
      have h1 : u₀ ∉ ({a (i - 1), a (i + 1), b (i - 1), b i} : Set V) := by
        simp [(ha_ne_u₀ _).symm, (hb_ne_u₀ _).symm]
      have h2 : a (i - 1) ∉ ({a (i + 1), b (i - 1), b i} : Set V) := by
        simp [hne_a, (hb_ne_a _ _).symm]
      have h3 : a (i + 1) ∉ ({b (i - 1), b i} : Set V) := by
        simp [(hb_ne_a _ _).symm]
      change Set.ncard
        (insert u₀ (insert (a (i - 1)) (insert (a (i + 1)) ({b (i - 1), b i} : Set V)))) = 5
      rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
        Set.ncard_insert_of_notMem h3, Set.ncard_pair (hb_pred_ne i)]
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcardS, hG.ncard_neighborSet (a i)]) (hG.finite_neighborSet (a i))).symm
  have hcn_a_b : ∀ i : Fin 5, G.commonNeighbors (a i) (b i) = {a (i + 1), b (i - 1)} := by
    intro i
    obtain ⟨z, hz_ne, hz_eq⟩ := exists_other_of_ncard_eq_two
      (hG.finite_commonNeighbors (a i) (b i)) (hG.ncard_commonNeighbors (ha_adj_b_self i))
      (z₀ := a (i + 1)) ⟨ha_adj_succ i, (ha_succ_adj_b i).symm⟩
    have hz_mem : z ∈ G.commonNeighbors (a i) (b i) := by rw [hz_eq]; exact Or.inr rfl
    have hz_nbhd : z ∈ G.neighborSet (a i) := hz_mem.1
    rw [hnbhd_a i] at hz_nbhd
    rcases hz_nbhd with rfl | rfl | rfl | rfl | rfl
    · exact absurd hz_mem.2.symm (hb_not_adj_u₀ i)
    · have hb_in : b i ∈ G.commonNeighbors (a i) (a (i - 1)) := ⟨ha_adj_b_self i, hz_mem.2.symm⟩
      rw [hcn_a_pred i] at hb_in
      rcases hb_in with h | h
      · exact absurd h (hb_ne_u₀ i)
      · exact absurd h.symm (hb_pred_ne i)
    · exact absurd rfl hz_ne
    · exact hz_eq
    · exact absurd hz_mem.2 (G.loopless.irrefl (b i))
  have hb_adj_pred : ∀ i : Fin 5, G.Adj (b (i - 1)) (b i) := fun i ↦ by
    have hmem : b (i - 1) ∈ G.commonNeighbors (a i) (b i) := by
      rw [hcn_a_b i]; exact Or.inr rfl
    exact hmem.2.symm
  have hb_adj_succ : ∀ i : Fin 5, G.Adj (b i) (b (i + 1)) := fun i ↦ by
    have h := hb_adj_pred (i + 1)
    rwa [add_sub_cancel_right] at h
  have hcn_asucc_b : ∀ i : Fin 5, G.commonNeighbors (a (i + 1)) (b i) = {a i, b (i + 1)} := by
    intro i
    exact eq_pair_of_ncard_eq_two (hG.finite_commonNeighbors (a (i + 1)) (b i))
      (hG.ncard_commonNeighbors (ha_succ_adj_b i)) (hb_ne_a (i + 1) i).symm
      ⟨(ha_adj_succ i).symm, (ha_adj_b_self i).symm⟩
      ⟨ha_adj_b_self (i + 1), hb_adj_succ i⟩
  -- Step 5: `b 0 .. b 4` are pairwise distinct (`Function.Injective b`).
  have hfin5_add11 : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide
  have hb_ne_add_two : ∀ i : Fin 5, b i ≠ b (i + 2) := by
    intro i heq
    have hadj_a2 : G.Adj (a (i + 2)) (b i) := heq ▸ ha_adj_b_self (i + 2)
    have h12 : G.Adj (a (i + 1)) (a (i + 2)) := by
      have h := ha_adj_succ (i + 1)
      rwa [hfin5_add11 i] at h
    have hmem : a (i + 2) ∈ G.commonNeighbors (a (i + 1)) (b i) := ⟨h12, hadj_a2.symm⟩
    rw [hcn_asucc_b i] at hmem
    rcases hmem with h | h
    · exact (by decide : ∀ k : Fin 5, k + 2 ≠ k) i (ha_inj h)
    · exact absurd h.symm (hb_ne_a (i + 1) (i + 2))
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hcases : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 :=
      (by decide : ∀ x y : Fin 5, x ≠ y → y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2) i j hne
    rcases hcases with rfl | rfl | rfl | rfl
    · have h := hb_pred_ne (i + 1)
      rw [add_sub_cancel_right] at h
      exact h hij
    · have h := hb_pred_ne (j + 1)
      rw [add_sub_cancel_right] at h
      exact h hij.symm
    · exact hb_ne_add_two i hij
    · exact hb_ne_add_two j hij.symm
  have hadj_a_b_iff : ∀ j i : Fin 5, G.Adj (a j) (b i) ↔ i = j - 1 ∨ i = j := by
    intro j i
    change b i ∈ G.neighborSet (a j) ↔ i = j - 1 ∨ i = j
    rw [hnbhd_a j]
    simp [hb_ne_u₀ i, hb_ne_a i, hb_inj.eq_iff]
  -- Step 6: `b` induces a 5-cycle (`¬ G.Adj (b (i - 1)) (b (i + 1))`).
  have hb_not_adj_pred_succ : ∀ i : Fin 5, ¬ G.Adj (b (i - 1)) (b (i + 1)) := by
    intro i hadj
    let T : Set V := {b (i - 1), a i, a (i + 1), b (i + 1)}
    have hsub : T ⊆ G.neighborSet (b i) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact (hb_adj_pred i).symm
      · exact (ha_adj_b_self i).symm
      · exact (ha_succ_adj_b i).symm
      · exact hb_adj_succ i
    have hcn_pred : G.commonNeighbors (b i) (b (i - 1)) = {a i, b (i + 1)} :=
      eq_pair_of_ncard_eq_two (hG.finite_commonNeighbors (b i) (b (i - 1)))
        (hG.ncard_commonNeighbors (hb_adj_pred i).symm) (hb_ne_a (i + 1) i).symm
        ⟨(ha_adj_b_self i).symm, (ha_adj_b_pred i).symm⟩ ⟨hb_adj_succ i, hadj⟩
    have hcn_succ : G.commonNeighbors (b i) (b (i + 1)) = {a (i + 1), b (i - 1)} :=
      eq_pair_of_ncard_eq_two (hG.finite_commonNeighbors (b i) (b (i + 1)))
        (hG.ncard_commonNeighbors (hb_adj_succ i)) (hb_ne_a (i - 1) (i + 1)).symm
        ⟨(ha_succ_adj_b i).symm, (ha_adj_b_self (i + 1)).symm⟩
        ⟨(hb_adj_pred i).symm, hadj.symm⟩
    refine absurd_closed_subset_neighborSet hG hsub ⟨a i, by simp [T]⟩
      (ncard_four_elem_le _ _ _ _) ?_
    rintro x (rfl | rfl | rfl | rfl)
    · rw [hcn_pred]; intro z hz; simp [T] at hz ⊢; tauto
    · rw [SimpleGraph.commonNeighbors_symm, hcn_a_b i]
      intro z hz; simp [T] at hz ⊢; tauto
    · rw [SimpleGraph.commonNeighbors_symm, hcn_asucc_b i]
      intro z hz; simp [T] at hz ⊢; tauto
    · rw [hcn_succ]; intro z hz; simp [T] at hz ⊢; tauto
  have hb_adj_iff : ∀ i j : Fin 5, G.Adj (b i) (b j) ↔ (SimpleGraph.cycleGraph 5).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hne : i ≠ j := fun h ↦ G.loopless.irrefl (b i) (h ▸ hadj)
      have hcases : j = i + 1 ∨ i = j + 1 ∨ (i = (i + 1) - 1 ∧ j = (i + 1) + 1) ∨
          (j = (j + 1) - 1 ∧ i = (j + 1) + 1) :=
        (by decide : ∀ x y : Fin 5, x ≠ y →
          y = x + 1 ∨ x = y + 1 ∨ (x = (x + 1) - 1 ∧ y = (x + 1) + 1) ∨
            (y = (y + 1) - 1 ∧ x = (y + 1) + 1)) i j hne
      rcases hcases with rfl | rfl | ⟨hi, hj⟩ | ⟨hj, hi⟩
      · exact (by decide : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj k (k + 1)) i
      · exact (by decide : ∀ k : Fin 5, (SimpleGraph.cycleGraph 5).Adj (k + 1) k) j
      · rw [hi, hj] at hadj
        exact absurd hadj (hb_not_adj_pred_succ (i + 1))
      · rw [hj, hi] at hadj
        exact absurd hadj.symm (hb_not_adj_pred_succ (j + 1))
    · intro hcy
      have hcases : j = i + 1 ∨ j = i - 1 :=
        (by decide : ∀ x y : Fin 5, (SimpleGraph.cycleGraph 5).Adj x y → y = x + 1 ∨ y = x - 1)
          i j hcy
      rcases hcases with rfl | rfl
      · exact hb_adj_succ i
      · exact (hb_adj_pred i).symm
  -- Step 7: Common antipodal neighbor `u_inf` of all `b 0 .. b 4`.
  have hex_w : ∀ i : Fin 5,
      ∃ z : V, z ≠ a (i + 1) ∧ G.commonNeighbors (b i) (b (i + 1)) = {a (i + 1), z} := fun i ↦
    exists_other_of_ncard_eq_two (hG.finite_commonNeighbors (b i) (b (i + 1)))
      (hG.ncard_commonNeighbors (hb_adj_succ i))
      ⟨(ha_succ_adj_b i).symm, (ha_adj_b_self (i + 1)).symm⟩
  let w : Fin 5 → V := fun i ↦ Classical.choose (hex_w i)
  have hw_ne_asucc : ∀ i : Fin 5, w i ≠ a (i + 1) := fun i ↦ (Classical.choose_spec (hex_w i)).1
  have hw_mem : ∀ i : Fin 5, w i ∈ G.commonNeighbors (b i) (b (i + 1)) := fun i ↦ by
    rw [(Classical.choose_spec (hex_w i)).2]; exact Or.inr rfl
  have hw_ne_u₀ : ∀ i : Fin 5, w i ≠ u₀ := fun i h ↦
    hb_not_adj_u₀ i (h ▸ (hw_mem i).1).symm
  have hw_ne_a : ∀ i k : Fin 5, w i ≠ a k := by
    intro i k h
    have h1 : i = k - 1 ∨ i = k := (hadj_a_b_iff k i).mp (h ▸ (hw_mem i).1).symm
    have h2 : i + 1 = k - 1 ∨ i + 1 = k := (hadj_a_b_iff k (i + 1)).mp (h ▸ (hw_mem i).2).symm
    have hk : k = i + 1 :=
      (by decide : ∀ x y : Fin 5, (x = y - 1 ∨ x = y) → (x + 1 = y - 1 ∨ x + 1 = y) → y = x + 1)
        i k h1 h2
    exact hw_ne_asucc i (hk ▸ h)
  have hw_ne_b : ∀ i k : Fin 5, w i ≠ b k := by
    intro i k h
    have h1 : (SimpleGraph.cycleGraph 5).Adj i k := (hb_adj_iff i k).mp (h ▸ (hw_mem i).1)
    have h2 : (SimpleGraph.cycleGraph 5).Adj (i + 1) k :=
      (hb_adj_iff (i + 1) k).mp (h ▸ (hw_mem i).2)
    exact hcy5_no_tri i k ⟨h1, h2⟩
  have hnbhd_bsucc : ∀ i : Fin 5,
      G.neighborSet (b (i + 1)) = {b i, a (i + 1), a (i + 2), b (i + 2), w i} := by
    intro i
    let S : Set V := {b i, a (i + 1), a (i + 2), b (i + 2), w i}
    have hsub : S ⊆ G.neighborSet (b (i + 1)) := by
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact (hb_adj_succ i).symm
      · exact (ha_adj_b_self (i + 1)).symm
      · have h := ha_succ_adj_b (i + 1)
        rw [hfin5_add11 i] at h
        exact h.symm
      · have h := hb_adj_succ (i + 1)
        rwa [hfin5_add11 i] at h
      · exact (hw_mem i).2
    have hcardS : S.ncard = 5 := by
      have hbi2 : b i ≠ b (i + 2) := hb_ne_add_two i
      have hai12 : a (i + 1) ≠ a (i + 2) := fun h ↦
        (by decide : ∀ k : Fin 5, k + 1 ≠ k + 2) i (ha_inj h)
      have h1 : b i ∉ ({a (i + 1), a (i + 2), b (i + 2), w i} : Set V) := by
        simp [hb_ne_a, hbi2, (hw_ne_b _ _).symm]
      have h2 : a (i + 1) ∉ ({a (i + 2), b (i + 2), w i} : Set V) := by
        simp [hai12, (hb_ne_a _ _).symm, (hw_ne_a _ _).symm]
      have h3 : a (i + 2) ∉ ({b (i + 2), w i} : Set V) := by
        simp [(hb_ne_a _ _).symm, (hw_ne_a _ _).symm]
      change Set.ncard
        (insert (b i) (insert (a (i + 1)) (insert (a (i + 2)) ({b (i + 2), w i} : Set V)))) = 5
      rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
        Set.ncard_insert_of_notMem h3, Set.ncard_pair (hw_ne_b i (i + 2)).symm]
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcardS, hG.ncard_neighborSet (b (i + 1))])
      (hG.finite_neighborSet (b (i + 1)))).symm
  have hw_step : ∀ i : Fin 5, w (i + 1) = w i := by
    intro i
    have hmem : w (i + 1) ∈ G.neighborSet (b (i + 1)) := (hw_mem (i + 1)).1
    rw [hnbhd_bsucc i] at hmem
    rcases hmem with h | h | h | h | h
    · exact absurd h (hw_ne_b (i + 1) i)
    · exact absurd h (hw_ne_a (i + 1) (i + 1))
    · exact absurd h (hw_ne_a (i + 1) (i + 2))
    · exact absurd h (hw_ne_b (i + 1) (i + 2))
    · exact h
  let u_inf : V := w 0
  have hw_eq : ∀ i : Fin 5, w i = u_inf := by
    have h1 : w 1 = w 0 := hw_step 0
    have h2 : w 2 = w 1 := hw_step 1
    have h3 : w 3 = w 2 := hw_step 2
    have h4 : w 4 = w 3 := hw_step 3
    intro i
    fin_cases i <;> simp [u_inf, h1, h2, h3, h4]
  -- Step 8: Neighborhoods of `b i` and `u_inf`.
  have hu_inf_ne_u₀ : u_inf ≠ u₀ := hw_ne_u₀ 0
  have hu_inf_ne_a : ∀ k : Fin 5, u_inf ≠ a k := hw_ne_a 0
  have hu_inf_ne_b : ∀ k : Fin 5, u_inf ≠ b k := hw_ne_b 0
  have hb_adj_u_inf : ∀ i : Fin 5, G.Adj (b i) u_inf := fun i ↦ hw_eq i ▸ (hw_mem i).1
  have hnbhd_b : ∀ i : Fin 5,
      G.neighborSet (b i) = {b (i - 1), a i, a (i + 1), b (i + 1), u_inf} := by
    intro i
    have h := hnbhd_bsucc (i - 1)
    rw [sub_add_cancel, hw_eq (i - 1), (by decide : ∀ k : Fin 5, k - 1 + 2 = k + 1) i] at h
    exact h
  have hnbhd_u_inf : G.neighborSet u_inf = Set.range b := by
    have hsub : Set.range b ⊆ G.neighborSet u_inf := by
      rintro _ ⟨i, rfl⟩
      exact (hb_adj_u_inf i).symm
    have hcard_b : (Set.range b).ncard = 5 := by
      rw [Set.ncard_range_of_injective hb_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact (Set.eq_of_subset_of_ncard_le hsub
      (by rw [hcard_b, hG.ncard_neighborSet u_inf]) (hG.finite_neighborSet u_inf)).symm
  -- Step 9: Assemble `ψ : Fin 5 ⊕ Fin 5 ⊕ Bool → V` and transport along `icoTagEquiv`.
  let ψ : Fin 5 ⊕ Fin 5 ⊕ Bool → V
    | Sum.inl i => a i
    | Sum.inr (Sum.inl i) => b i
    | Sum.inr (Sum.inr false) => u₀
    | Sum.inr (Sum.inr true) => u_inf
  have hψ_inj : Function.Injective ψ := by
    rintro (i | i | (_ | _)) (j | j | (_ | _)) h <;> dsimp [ψ] at h
    · exact congrArg Sum.inl (ha_inj h)
    · exact absurd h.symm (hb_ne_a j i)
    · exact absurd h (ha_ne_u₀ i)
    · exact absurd h.symm (hu_inf_ne_a i)
    · exact absurd h (hb_ne_a i j)
    · exact congrArg (Sum.inr ∘ Sum.inl) (hb_inj h)
    · exact absurd h (hb_ne_u₀ i)
    · exact absurd h.symm (hu_inf_ne_b i)
    · exact absurd h.symm (ha_ne_u₀ j)
    · exact absurd h.symm (hb_ne_u₀ j)
    · rfl
    · exact absurd h.symm hu_inf_ne_u₀
    · exact absurd h (hu_inf_ne_a j)
    · exact absurd h (hu_inf_ne_b j)
    · exact absurd h hu_inf_ne_u₀
    · rfl
  have hrange_closed : ∀ x ∈ Set.range ψ, G.neighborSet x ⊆ Set.range ψ := by
    have hu₀_in : u₀ ∈ Set.range ψ := ⟨Sum.inr (Sum.inr false), rfl⟩
    have hu_inf_in : u_inf ∈ Set.range ψ := ⟨Sum.inr (Sum.inr true), rfl⟩
    have ha_in : ∀ i : Fin 5, a i ∈ Set.range ψ := fun i ↦ ⟨Sum.inl i, rfl⟩
    have hb_in : ∀ i : Fin 5, b i ∈ Set.range ψ := fun i ↦ ⟨Sum.inr (Sum.inl i), rfl⟩
    rintro _ ⟨i | i | (_ | _), rfl⟩ <;> dsimp [ψ]
    · rw [hnbhd_a]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hu₀_in | exact ha_in _ | exact hb_in _
    · rw [hnbhd_b]
      rintro z (rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hu_inf_in | exact ha_in _ | exact hb_in _
    · rw [ha_nbhd_u₀]
      rintro _ ⟨i, rfl⟩; exact ha_in i
    · rw [hnbhd_u_inf]
      rintro _ ⟨i, rfl⟩; exact hb_in i
  have hψ_surj : Function.Surjective ψ := by
    intro v
    obtain ⟨p⟩ := hconn.preconnected u₀ v
    have hwalk : ∀ {x y : V} (q : G.Walk x y), x ∈ Set.range ψ → y ∈ Set.range ψ := by
      intro x y q
      induction q with
      | nil => exact id
      | cons hadj r ih => exact fun hx ↦ ih (hrange_closed _ hx hadj)
    exact hwalk p ⟨Sum.inr (Sum.inr false), rfl⟩
  have hψ_adj : ∀ p q : Fin 5 ⊕ Fin 5 ⊕ Bool, G.Adj (ψ p) (ψ q) ↔ icoTagAdj p q := by
    have ha_not_u_inf : ∀ i : Fin 5, ¬ G.Adj (a i) u_inf := fun i h ↦ by
      have hmem : a i ∈ G.neighborSet u_inf := h.symm
      rw [hnbhd_u_inf] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact hb_ne_a k i hk
    have hu₀_not_u_inf : ¬ G.Adj u₀ u_inf := fun h ↦ by
      have hmem : u_inf ∈ G.neighborSet u₀ := h
      rw [ha_nbhd_u₀] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact hu_inf_ne_a k hk.symm
    rintro (i | i | (_ | _)) (j | j | (_ | _)) <;> dsimp [ψ, icoTagAdj]
    · exact ha_adj_iff i j
    · exact hadj_a_b_iff i j
    · exact iff_of_true (ha_adj_u₀ i).symm rfl
    · exact iff_of_false (ha_not_u_inf i) Bool.noConfusion
    · rw [SimpleGraph.adj_comm]; exact hadj_a_b_iff j i
    · exact hb_adj_iff i j
    · exact iff_of_false (fun h ↦ hb_not_adj_u₀ i h.symm) Bool.noConfusion
    · exact iff_of_true (hb_adj_u_inf i) rfl
    · exact iff_of_true (ha_adj_u₀ j) trivial
    · exact iff_of_false (hb_not_adj_u₀ j) not_false
    · exact iff_of_false (G.loopless.irrefl u₀) not_false
    · exact iff_of_false hu₀_not_u_inf not_false
    · exact iff_of_false (fun h ↦ ha_not_u_inf j h.symm) not_false
    · exact iff_of_true (hb_adj_u_inf j).symm trivial
    · exact iff_of_false (fun h ↦ hu₀_not_u_inf h.symm) not_false
    · exact iff_of_false (G.loopless.irrefl u_inf) not_false
  let e : Fin 12 ≃ V := icoTagEquiv.trans (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  refine ⟨({ toEquiv := e, map_rel_iff' := ?_ } : SimpleGraph.icosahedronGraph ≃g G).symm⟩
  intro x y
  exact (hψ_adj (icoTagEquiv x) (icoTagEquiv y)).trans (icoTagAdj_iff_icosahedronGraph_adj x y)

/-- Complete characterization of connected `(5, 2)`-regular simple graphs: a graph `G` is connected
and `(5, 2)`-regular if and only if `G` is isomorphic to `SimpleGraph.icosahedronGraph`. -/
theorem connected_and_isKTRegular_five_two_iff_nonempty_iso_icosahedronGraph
    {V : Type*} {G : SimpleGraph V} :
    G.Connected ∧ IsKTRegular G 5 2 ↔ Nonempty (G ≃g SimpleGraph.icosahedronGraph) := by
  refine ⟨fun ⟨hconn, hG⟩ ↦ nonempty_iso_icosahedronGraph_of_connected_isKTRegular hconn hG, ?_⟩
  rintro ⟨e⟩
  have hne : Nonempty V := Nonempty.map e.symm SimpleGraph.connected_icosahedronGraph.nonempty
  refine ⟨⟨SimpleGraph.connected_icosahedronGraph.preconnected.map e.symm.toHom e.symm.surjective⟩,
    (Iso.isKTRegular_iff e).mpr isKTRegular_icosahedronGraph⟩

end Icosahedron

/-! ### 3. The 5-Valent Clebsch Graph and Its `(10, 6)`-Regular Complement -/

section Clebsch

/-- Generating set of the `5`-valent Clebsch (folded `5`-cube) graph on `Fin 4 → ZMod 2`,
consisting of the four standard basis vectors `Pi.single i 1` (`i : Fin 4`) together with the
all-ones vector `fun _ ↦ 1`. -/
def clebschGenSet : Set (Fin 4 → ZMod 2) :=
  (Set.range fun i : Fin 4 ↦ Pi.single i (1 : ZMod 2)) ∪ {fun _ ↦ 1}

/-- Definitional unfolding of `clebschGenSet`. -/
theorem clebschGenSet_def :
    clebschGenSet = (Set.range fun i : Fin 4 ↦ Pi.single i (1 : ZMod 2)) ∪ {fun _ ↦ 1} :=
  rfl

/-- Membership criterion for `clebschGenSet`. -/
@[simp, grind =]
theorem mem_clebschGenSet {v : Fin 4 → ZMod 2} :
    v ∈ clebschGenSet ↔ (∃ i : Fin 4, Pi.single i (1 : ZMod 2) = v) ∨ v = fun _ ↦ 1 := by
  simp only [clebschGenSet_def, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]

/-- Computable decidability of membership in `clebschGenSet`. -/
instance instDecidablePredMemClebschGenSet : DecidablePred (· ∈ clebschGenSet) := fun v ↦
  decidable_of_iff ((∃ i : Fin 4, Pi.single i (1 : ZMod 2) = v) ∨ v = fun _ ↦ 1)
    mem_clebschGenSet.symm

/-- The `5`-valent **Clebsch graph** (folded `5`-cube) of order `16`, realized as the additive
Cayley graph on `Fin 4 → ZMod 2` with generating set `clebschGenSet`. -/
def clebschGraph : SimpleGraph (Fin 4 → ZMod 2) :=
  SimpleGraph.addCayley clebschGenSet

/-- Definitional unfolding of `clebschGraph`. -/
theorem clebschGraph_def : clebschGraph = SimpleGraph.addCayley clebschGenSet :=
  rfl

/-- Computable decidable adjacency on `clebschGraph`. -/
instance instDecidableRelClebschGraphAdj : DecidableRel clebschGraph.Adj := by
  unfold clebschGraph
  infer_instance

private lemma zero_notMem_clebschGenSet : (0 : Fin 4 → ZMod 2) ∉ clebschGenSet := by
  decide

private lemma neg_eq_self_zmod2_vec (u : Fin 4 → ZMod 2) : -u = u := by
  ext i
  have h : ∀ x : ZMod 2, -x = x := by decide
  exact h (u i)

/-- Two vectors `u, v : Fin 4 → ZMod 2` are adjacent in `clebschGraph` if and only if their sum
`u + v` lies in `clebschGenSet`. -/
@[simp, grind =]
theorem clebschGraph_adj (u v : Fin 4 → ZMod 2) :
    clebschGraph.Adj u v ↔ u + v ∈ clebschGenSet := by
  rw [clebschGraph_def, SimpleGraph.addCayley_adj, neg_eq_self_zmod2_vec, neg_eq_self_zmod2_vec,
    add_comm v u, or_self]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  have huu : u + u = 0 := by
    ext i
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    exact h2 (u i)
  exact zero_notMem_clebschGenSet (huu ▸ h)

/-- The vertex type `Fin 4 → ZMod 2` of `clebschGraph` has cardinality `16`. -/
theorem card_clebschVert : Fintype.card (Fin 4 → ZMod 2) = 16 := by
  simp [ZMod.card]

/-- Translation automorphism `x ↦ a + x` of `clebschGraph` on `Fin 4 → ZMod 2`. -/
private def clebschTranslateIso (a : Fin 4 → ZMod 2) : clebschGraph ≃g clebschGraph where
  toFun x := a + x
  invFun x := a + x
  left_inv x := by
    ext i
    have h : ∀ c d : ZMod 2, c + (c + d) = d := by decide
    exact h (a i) (x i)
  right_inv x := by
    ext i
    have h : ∀ c d : ZMod 2, c + (c + d) = d := by decide
    exact h (a i) (x i)
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, clebschGraph_adj]
    have hsum : (a + u) + (a + v) = u + v := by
      ext i
      have h : ∀ c d e : ZMod 2, (c + d) + (c + e) = d + e := by decide
      exact h (a i) (u i) (v i)
    rw [hsum]

/-- The `5`-valent Clebsch graph is regular of degree `5`. -/
theorem isRegularOfDegree_clebschGraph : clebschGraph.IsRegularOfDegree 5 := by
  intro u
  have h0 : clebschGraph.degree 0 = 5 := by decide
  have hiso := degree_map_iso (clebschTranslateIso u) 0
  change clebschGraph.degree 0 = clebschGraph.degree (u + 0) at hiso
  rwa [add_zero, h0, eq_comm] at hiso

/-- The `5`-valent Clebsch graph is strongly regular with parameters `(16, 5, 0, 2)`. -/
theorem isSRGWith_clebschGraph : clebschGraph.IsSRGWith 16 5 0 2 where
  card := card_clebschVert
  regular := isRegularOfDegree_clebschGraph
  of_adj u v huv := by
    have hadj0 : ∀ w : Fin 4 → ZMod 2, clebschGraph.Adj 0 w →
        (clebschGraph.neighborFinset 0 ∩ clebschGraph.neighborFinset w).card = 0 := by decide
    have self_u : u + u = 0 := by
      ext i; exact (by decide : ∀ x : ZMod 2, x + x = 0) (u i)
    have hmap := card_commonNeighbors_map_iso (clebschTranslateIso u) u v
    change Fintype.card (clebschGraph.commonNeighbors u v) =
      Fintype.card (clebschGraph.commonNeighbors (u + u) (u + v)) at hmap
    rw [hmap, self_u, card_commonNeighbors_eq_card_inter]
    have hadj' : clebschGraph.Adj (clebschTranslateIso u u) (clebschTranslateIso u v) :=
      (clebschTranslateIso u).map_rel_iff.mpr huv
    change clebschGraph.Adj (u + u) (u + v) at hadj'
    rw [self_u] at hadj'
    exact hadj0 (u + v) hadj'
  of_not_adj u v hne hnot := by
    have hnot0 : ∀ w : Fin 4 → ZMod 2, 0 ≠ w → ¬ clebschGraph.Adj 0 w →
        (clebschGraph.neighborFinset 0 ∩ clebschGraph.neighborFinset w).card = 2 := by decide
    have self_u : u + u = 0 := by
      ext i; exact (by decide : ∀ x : ZMod 2, x + x = 0) (u i)
    have hmap := card_commonNeighbors_map_iso (clebschTranslateIso u) u v
    change Fintype.card (clebschGraph.commonNeighbors u v) =
      Fintype.card (clebschGraph.commonNeighbors (u + u) (u + v)) at hmap
    rw [hmap, self_u, card_commonNeighbors_eq_card_inter]
    refine hnot0 (u + v) ?_ ?_
    · rw [← self_u]
      exact (clebschTranslateIso u).injective.ne hne
    · intro hadj
      have hadj' : clebschGraph.Adj (clebschTranslateIso u u) (clebschTranslateIso u v) := by
        change clebschGraph.Adj (u + u) (u + v)
        rwa [self_u]
      exact hnot ((clebschTranslateIso u).map_rel_iff.mp hadj')

/-- The `5`-valent Clebsch graph is connected. -/
theorem connected_clebschGraph : clebschGraph.Connected :=
  connected_of_isSRGWith isSRGWith_clebschGraph (by omega)

/-- The `5`-valent Clebsch graph is `(5, 0)`-regular. -/
theorem isKTRegular_clebschGraph : IsKTRegular clebschGraph 5 0 :=
  IsKTRegular.of_isSRGWith isSRGWith_clebschGraph

/-- The complement `clebschGraphᶜ` of the `5`-valent Clebsch graph is strongly regular with
parameters `(16, 10, 6, 6)`. -/
theorem isSRGWith_compl_clebschGraph : clebschGraphᶜ.IsSRGWith 16 10 6 6 := by
  simpa using isSRGWith_clebschGraph.compl

/-- The complement `clebschGraphᶜ` of the `5`-valent Clebsch graph is regular of degree `10`. -/
theorem isRegularOfDegree_compl_clebschGraph : clebschGraphᶜ.IsRegularOfDegree 10 :=
  isSRGWith_compl_clebschGraph.regular

/-- The complement `clebschGraphᶜ` of the `5`-valent Clebsch graph is connected. -/
theorem connected_compl_clebschGraph : clebschGraphᶜ.Connected :=
  connected_of_isSRGWith isSRGWith_compl_clebschGraph (by omega)

/-- The complement `clebschGraphᶜ` of the `5`-valent Clebsch graph is `(10, 6)`-regular. -/
theorem isKTRegular_compl_clebschGraph : IsKTRegular clebschGraphᶜ 10 6 :=
  IsKTRegular.of_isSRGWith isSRGWith_compl_clebschGraph

/-- Existence of a `(10, 6)`-regular simple graph, witnessed by `clebschGraphᶜ`. -/
theorem existsKTRegular_ten_six : ExistsKTRegular 10 6 :=
  .of_isKTRegular isKTRegular_compl_clebschGraph

end Clebsch

/-! ### 4. The 16-Valent Schläfli Graph of Order 27 -/

section Schlafli

/-- Canonical combinatorial type indexing the `27` lines on a smooth cubic surface in Schläfli's
double-six labelling: six lines `Sum.inl i` (`a_i`), six complementary lines
`Sum.inr (Sum.inl i)` (`b_i`) for `i : Fin 6`, and fifteen residual lines
`Sum.inr (Sum.inr s)` (`c_s`) indexed by `2`-element subsets `s : Finset (Fin 6)` with
`s.card = 2`. -/
abbrev CubicSurfaceLine : Type :=
  Fin 6 ⊕ Fin 6 ⊕ {s : Finset (Fin 6) // s.card = 2}

/-- Symmetric incidence relation on distinct lines of a smooth cubic surface in Schläfli's
double-six configuration: `a_i` meets `b_j` (`i ≠ j`) and `c_s` (`i ∈ s`); `b_i` meets `a_j`
(`i ≠ j`) and `c_s` (`i ∈ s`); and `c_s` meets `c_t` when `Disjoint s.1 t.1`. -/
def cubicLineMeets : CubicSurfaceLine → CubicSurfaceLine → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl i, Sum.inr (Sum.inl j) => i ≠ j
  | Sum.inl i, Sum.inr (Sum.inr s) => i ∈ s.1
  | Sum.inr (Sum.inl i), Sum.inl j => i ≠ j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) => i ∈ s.1
  | Sum.inr (Sum.inr s), Sum.inl j => j ∈ s.1
  | Sum.inr (Sum.inr s), Sum.inr (Sum.inl j) => j ∈ s.1
  | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) => Disjoint s.1 t.1

/-- Definitional unfolding of `cubicLineMeets`. -/
theorem cubicLineMeets_def (u v : CubicSurfaceLine) :
    cubicLineMeets u v = match u, v with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl i, Sum.inr (Sum.inl j) => i ≠ j
      | Sum.inl i, Sum.inr (Sum.inr s) => i ∈ s.1
      | Sum.inr (Sum.inl i), Sum.inl j => i ≠ j
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) => i ∈ s.1
      | Sum.inr (Sum.inr s), Sum.inl j => j ∈ s.1
      | Sum.inr (Sum.inr s), Sum.inr (Sum.inl j) => j ∈ s.1
      | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) => Disjoint s.1 t.1 :=
  rfl

/-- Computable decidability of `cubicLineMeets`. -/
instance instDecidableRelCubicLineMeets : DecidableRel cubicLineMeets := fun u v ↦ by
  rcases u with i | i | s <;> rcases v with j | j | t <;> unfold cubicLineMeets <;> infer_instance

/-- Symmetry of the cubic-surface incidence relation `cubicLineMeets`. -/
theorem cubicLineMeets_symm {u v : CubicSurfaceLine} (h : cubicLineMeets u v) :
    cubicLineMeets v u := by
  rcases u with i | i | s <;> rcases v with j | j | t <;>
    simp only [cubicLineMeets] at h ⊢
  · exact h.symm
  · exact h
  · exact h.symm
  · exact h
  · exact h
  · exact h
  · exact h.symm

/-- The `16`-valent **Schläfli graph** on `CubicSurfaceLine` (`27` vertices), in which two distinct
lines on a smooth cubic surface are adjacent if and only if they are skew (`¬ cubicLineMeets u v`).
-/
def schlafliGraph : SimpleGraph CubicSurfaceLine where
  Adj u v := u ≠ v ∧ ¬ cubicLineMeets u v
  symm := ⟨fun _ _ ⟨hne, hnm⟩ ↦ ⟨hne.symm, fun hm ↦ hnm (cubicLineMeets_symm hm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `schlafliGraph`. -/
theorem schlafliGraph_def (u v : CubicSurfaceLine) :
    schlafliGraph.Adj u v = (u ≠ v ∧ ¬ cubicLineMeets u v) :=
  rfl

/-- Two lines in `CubicSurfaceLine` are adjacent in `schlafliGraph` if and only if they are
distinct and skew (`¬ cubicLineMeets u v`). -/
@[simp, grind =]
theorem schlafliGraph_adj (u v : CubicSurfaceLine) :
    schlafliGraph.Adj u v ↔ u ≠ v ∧ ¬ cubicLineMeets u v :=
  Iff.rfl

/-- Computable decidability of adjacency in `schlafliGraph`. -/
instance instDecidableRelSchlafliGraphAdj : DecidableRel schlafliGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ cubicLineMeets u v))

private lemma min'_lt_max'_of_card_eq_two {s : Finset (Fin 6)} (hs : s.card = 2)
    (hne : s.Nonempty) : s.min' hne < s.max' hne := by
  refine lt_of_le_of_ne (s.min'_le _ (s.max'_mem hne)) fun heq ↦ ?_
  have hsub : s ⊆ {s.min' hne} := fun x hx ↦ by
    rw [Finset.mem_singleton]
    refine le_antisymm ?_ (s.min'_le x hx)
    rw [heq]
    exact s.le_max' x hx
  have hle := Finset.card_le_card hsub
  rw [hs, Finset.card_singleton] at hle
  omega

/-- Bijection between strictly ordered pairs `i < j` in `Fin 6` and `2`-element subsets of
`Fin 6`. -/
private def orderedPairEquivTwoSet :
    {p : Fin 6 × Fin 6 // p.1 < p.2} ≃ {s : Finset (Fin 6) // s.card = 2} where
  toFun p := ⟨{p.1.1, p.1.2}, Finset.card_pair p.2.ne⟩
  invFun s :=
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    ⟨(s.1.min' hne, s.1.max' hne), min'_lt_max'_of_card_eq_two s.2 hne⟩
  left_inv p := by
    have hne : ({p.1.1, p.1.2} : Finset (Fin 6)).Nonempty := ⟨p.1.1, Finset.mem_insert_self _ _⟩
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) ?_
      rcases Finset.mem_insert.mp (Finset.min'_mem {p.1.1, p.1.2} hne) with h | h
      · exact h.ge
      · rw [Finset.mem_singleton.mp h]; exact p.2.le
    · dsimp only
      refine le_antisymm ?_
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases Finset.mem_insert.mp (Finset.max'_mem {p.1.1, p.1.2} hne) with h | h
      · rw [h]; exact p.2.le
      · exact (Finset.mem_singleton.mp h).le
  right_inv s := by
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    apply Subtype.ext
    dsimp only
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact s.1.min'_mem hne
      · rw [Finset.mem_singleton.mp hx']
        exact s.1.max'_mem hne
    · rw [Finset.card_pair (min'_lt_max'_of_card_eq_two s.2 hne).ne]
      exact s.2.le

/-- The vertex type `CubicSurfaceLine` has exact cardinality `27` (`6 + 6 + 15`). -/
theorem card_cubicSurfaceLine : Fintype.card CubicSurfaceLine = 27 := by
  have h15 : Fintype.card {s : Finset (Fin 6) // s.card = 2} = 15 := by
    rw [← Fintype.card_congr orderedPairEquivTwoSet]
    decide
  simp [CubicSurfaceLine, Fintype.card_sum, h15]

private abbrev SchlafliFastVert : Type :=
  Fin 6 ⊕ Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2}

private instance instFintypeSchlafliFastVert : Fintype SchlafliFastVert :=
  inferInstanceAs (Fintype (Fin 6 ⊕ Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2}))

private instance instDecidableEqSchlafliFastVert : DecidableEq SchlafliFastVert :=
  inferInstanceAs (DecidableEq (Fin 6 ⊕ Fin 6 ⊕ {p : Fin 6 × Fin 6 // p.1 < p.2}))

private def fastMeets : SchlafliFastVert → SchlafliFastVert → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl i, Sum.inr (Sum.inl j) => i ≠ j
  | Sum.inl i, Sum.inr (Sum.inr p) => i = p.1.1 ∨ i = p.1.2
  | Sum.inr (Sum.inl i), Sum.inl j => i ≠ j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr p) => i = p.1.1 ∨ i = p.1.2
  | Sum.inr (Sum.inr p), Sum.inl j => j = p.1.1 ∨ j = p.1.2
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inl j) => j = p.1.1 ∨ j = p.1.2
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inr q) =>
      p.1.1 ≠ q.1.1 ∧ p.1.1 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1 ∧ p.1.2 ≠ q.1.2

private instance instDecidableRelFastMeets : DecidableRel fastMeets := fun u v ↦ by
  rcases u with i | i | p <;> rcases v with j | j | q <;> unfold fastMeets <;> infer_instance

private def schlafliFastGraph : SimpleGraph SchlafliFastVert where
  Adj u v := u ≠ v ∧ ¬ fastMeets u v
  symm := ⟨fun u v ⟨hne, hnm⟩ ↦ ⟨hne.symm, fun hm ↦ hnm (by
    rcases u with i | i | p <;> rcases v with j | j | q <;>
      simp only [fastMeets] at hm ⊢ <;> tauto)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecidableRelSchlafliFastGraphAdj : DecidableRel schlafliFastGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ fastMeets u v))

private def schlafliFastEquiv : SchlafliFastVert ≃ CubicSurfaceLine :=
  (Equiv.refl (Fin 6)).sumCongr ((Equiv.refl (Fin 6)).sumCongr orderedPairEquivTwoSet)

private def schlafliFastIso : schlafliFastGraph ≃g schlafliGraph where
  toEquiv := schlafliFastEquiv
  map_rel_iff' := by
    intro u v
    rw [schlafliGraph_adj, schlafliFastEquiv.injective.ne_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    rcases u with i | i | p <;> rcases v with j | j | q <;>
      simp [schlafliFastEquiv, cubicLineMeets, fastMeets, orderedPairEquivTwoSet,
        Finset.disjoint_left]; tauto

/-- Action of `Equiv.Perm (Fin 6)` as automorphisms of `schlafliGraph`. -/
private def schlafliPermFun (σ : Equiv.Perm (Fin 6)) : CubicSurfaceLine → CubicSurfaceLine
  | Sum.inl i => Sum.inl (σ i)
  | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (σ i))
  | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr ⟨s.1.map σ.toEmbedding, by simp [s.2]⟩)

private lemma schlafliPermFun_comp (σ τ : Equiv.Perm (Fin 6)) (u : CubicSurfaceLine) :
    schlafliPermFun τ (schlafliPermFun σ u) = schlafliPermFun (σ.trans τ) u := by
  rcases u with i | i | s <;> simp [schlafliPermFun, Finset.map_map]

private lemma schlafliPermFun_leftInverse (σ : Equiv.Perm (Fin 6)) :
    Function.LeftInverse (schlafliPermFun σ.symm) (schlafliPermFun σ) := fun u ↦ by
  rw [schlafliPermFun_comp, Equiv.self_trans_symm]
  rcases u with i | i | s <;> simp [schlafliPermFun]

private def schlafliPermIso (σ : Equiv.Perm (Fin 6)) : schlafliGraph ≃g schlafliGraph where
  toFun := schlafliPermFun σ
  invFun := schlafliPermFun σ.symm
  left_inv := schlafliPermFun_leftInverse σ
  right_inv u := by
    simpa using schlafliPermFun_leftInverse σ.symm u
  map_rel_iff' := by
    intro u v
    have hinj : Function.Injective (schlafliPermFun σ) :=
      (schlafliPermFun_leftInverse σ).injective
    change schlafliGraph.Adj (schlafliPermFun σ u) (schlafliPermFun σ v) ↔ schlafliGraph.Adj u v
    rw [schlafliGraph_adj, schlafliGraph_adj, hinj.ne_iff]
    refine and_congr_right fun _ ↦ not_congr ?_
    rcases u with i | i | s <;> rcases v with j | j | t <;>
      simp only [schlafliPermFun, cubicLineMeets, ne_eq, σ.injective.eq_iff, Finset.mem_map_equiv]
    all_goals first
      | simp only [Equiv.symm_apply_apply]
      | exact Finset.disjoint_map σ.toEmbedding

/-- Double-six swap `a_i ↔ b_i` as an involutive automorphism of `schlafliGraph`. -/
private def schlafliSwapIso : schlafliGraph ≃g schlafliGraph where
  toFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr s)
  left_inv u := by rcases u with _ | _ | _ <;> rfl
  right_inv u := by rcases u with _ | _ | _ <;> rfl
  map_rel_iff' := by
    intro u v
    rcases u with i | i | s <;> rcases v with j | j | t <;>
      simp [schlafliGraph_adj, cubicLineMeets]

/-- Canonical `2`-element subset `{0, 1}` of `Fin 6`. -/
private def pair01 : {s : Finset (Fin 6) // s.card = 2} :=
  orderedPairEquivTwoSet ⟨(0, 1), by decide⟩

/-- Every vertex of `CubicSurfaceLine` lies in the `Aut(schlafliGraph)`-orbit of either
`Sum.inl 0` (`a_0`) or `Sum.inr (Sum.inr pair01)` (`c_{0, 1}`). -/
private lemma exists_aut_eq_inl_zero_or_pair01 (u : CubicSurfaceLine) :
    ∃ φ : schlafliGraph ≃g schlafliGraph,
      φ u = Sum.inl 0 ∨ φ u = Sum.inr (Sum.inr pair01) := by
  rcases u with i | i | s
  · exact ⟨schlafliPermIso (Equiv.swap i 0), Or.inl (by simp [schlafliPermIso, schlafliPermFun])⟩
  · refine ⟨schlafliSwapIso.trans (schlafliPermIso (Equiv.swap i 0)), Or.inl ?_⟩
    simp [schlafliSwapIso, schlafliPermIso, schlafliPermFun]
  · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp s.2
    let τ₁ : Equiv.Perm (Fin 6) := Equiv.swap i 0
    have hj0 : τ₁ j ≠ 0 := by
      intro h
      apply hij.symm
      exact τ₁.injective (h.trans (Equiv.swap_apply_left i 0).symm)
    let τ₂ : Equiv.Perm (Fin 6) := Equiv.swap (τ₁ j) 1
    have h0 : τ₂ (τ₁ i) = 0 := by
      have hi0 : τ₁ i = 0 := Equiv.swap_apply_left i 0
      rw [hi0, Equiv.swap_apply_of_ne_of_ne hj0.symm (by decide)]
    have h1 : τ₂ (τ₁ j) = 1 := Equiv.swap_apply_left (τ₁ j) 1
    refine ⟨schlafliPermIso (τ₁.trans τ₂), Or.inr ?_⟩
    change schlafliPermFun (τ₁.trans τ₂) (Sum.inr (Sum.inr s)) = Sum.inr (Sum.inr pair01)
    simp only [schlafliPermFun, Sum.inr.injEq]
    apply Subtype.ext
    dsimp only
    rw [hs]
    ext x
    simp only [pair01, orderedPairEquivTwoSet, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_insert,
      Finset.mem_singleton, Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨i, Or.inl rfl, h0⟩
      · exact ⟨j, Or.inr rfl, h1⟩

private def fastU0 : SchlafliFastVert := Sum.inl 0

private def fastC01 : SchlafliFastVert := Sum.inr (Sum.inr ⟨(0, 1), by decide⟩)

private lemma schlafliFast_base_checks :
    schlafliFastGraph.degree fastU0 = 16 ∧
      schlafliFastGraph.degree fastC01 = 16 ∧
      (∀ v : SchlafliFastVert, schlafliFastGraph.Adj fastU0 v →
        (schlafliFastGraph.neighborFinset fastU0 ∩ schlafliFastGraph.neighborFinset v).card = 10) ∧
      (∀ v : SchlafliFastVert, schlafliFastGraph.Adj fastC01 v →
        (schlafliFastGraph.neighborFinset fastC01 ∩ schlafliFastGraph.neighborFinset v).card = 10) ∧
      (∀ v : SchlafliFastVert, fastU0 ≠ v → ¬ schlafliFastGraph.Adj fastU0 v →
        (schlafliFastGraph.neighborFinset fastU0 ∩ schlafliFastGraph.neighborFinset v).card = 8) ∧
      (∀ v : SchlafliFastVert, fastC01 ≠ v → ¬ schlafliFastGraph.Adj fastC01 v →
        (schlafliFastGraph.neighborFinset fastC01 ∩ schlafliFastGraph.neighborFinset v).card = 8) :=
  by decide

private lemma card_commonNeighbors_schlafli_of_fast (u₀ : SchlafliFastVert)
    (w : CubicSurfaceLine) :
    Fintype.card (schlafliGraph.commonNeighbors (schlafliFastIso u₀) w) =
      (schlafliFastGraph.neighborFinset u₀ ∩
        schlafliFastGraph.neighborFinset (schlafliFastIso.symm w)).card := by
  have hcn := card_commonNeighbors_map_iso schlafliFastIso u₀ (schlafliFastIso.symm w)
  rw [schlafliFastIso.apply_symm_apply] at hcn
  rw [← hcn, card_commonNeighbors_eq_card_inter]

/-- The Schläfli graph on `CubicSurfaceLine` is regular of degree `16`. -/
theorem isRegularOfDegree_schlafliGraph : schlafliGraph.IsRegularOfDegree 16 := by
  intro u
  obtain ⟨φ, hφ | hφ⟩ := exists_aut_eq_inl_zero_or_pair01 u
  · rw [degree_map_iso φ u, hφ]
    have hdeg := degree_map_iso schlafliFastIso fastU0
    have hu0 : schlafliFastIso fastU0 = Sum.inl 0 := rfl
    rw [hu0, schlafliFast_base_checks.1] at hdeg
    exact hdeg.symm
  · rw [degree_map_iso φ u, hφ]
    have hdeg := degree_map_iso schlafliFastIso fastC01
    have hc01 : schlafliFastIso fastC01 = Sum.inr (Sum.inr pair01) := rfl
    rw [hc01, schlafliFast_base_checks.2.1] at hdeg
    exact hdeg.symm

/-- The `16`-valent Schläfli graph of order `27` is strongly regular with parameters
`(27, 16, 10, 8)`. -/
theorem isSRGWith_schlafliGraph : schlafliGraph.IsSRGWith 27 16 10 8 where
  card := card_cubicSurfaceLine
  regular := isRegularOfDegree_schlafliGraph
  of_adj u v huv := by
    obtain ⟨φ, hφ | hφ⟩ := exists_aut_eq_inl_zero_or_pair01 u
    · have hu₀ : schlafliFastIso fastU0 = Sum.inl 0 := rfl
      rw [card_commonNeighbors_map_iso φ u v, hφ, ← hu₀, card_commonNeighbors_schlafli_of_fast]
      refine schlafliFast_base_checks.2.2.1 _ (schlafliFastIso.map_rel_iff.mp ?_)
      rw [schlafliFastIso.apply_symm_apply, hu₀, ← hφ]
      exact φ.map_rel_iff.mpr huv
    · have hc₀₁ : schlafliFastIso fastC01 = Sum.inr (Sum.inr pair01) := rfl
      rw [card_commonNeighbors_map_iso φ u v, hφ, ← hc₀₁, card_commonNeighbors_schlafli_of_fast]
      refine schlafliFast_base_checks.2.2.2.1 _ (schlafliFastIso.map_rel_iff.mp ?_)
      rw [schlafliFastIso.apply_symm_apply, hc₀₁, ← hφ]
      exact φ.map_rel_iff.mpr huv
  of_not_adj u v hne hnot := by
    obtain ⟨φ, hφ | hφ⟩ := exists_aut_eq_inl_zero_or_pair01 u
    · have hu₀ : schlafliFastIso fastU0 = Sum.inl 0 := rfl
      rw [card_commonNeighbors_map_iso φ u v, hφ, ← hu₀, card_commonNeighbors_schlafli_of_fast]
      refine schlafliFast_base_checks.2.2.2.2.1 _ ?_ ?_
      · intro heq
        exact hne (φ.injective (hφ.trans (hu₀.symm.trans
          ((congrArg schlafliFastIso heq).trans (schlafliFastIso.apply_symm_apply _)))))
      · intro hadj'
        have hadj'' := schlafliFastIso.map_rel_iff.mpr hadj'
        rw [schlafliFastIso.apply_symm_apply, hu₀, ← hφ] at hadj''
        exact hnot (φ.map_rel_iff.mp hadj'')
    · have hc₀₁ : schlafliFastIso fastC01 = Sum.inr (Sum.inr pair01) := rfl
      rw [card_commonNeighbors_map_iso φ u v, hφ, ← hc₀₁, card_commonNeighbors_schlafli_of_fast]
      refine schlafliFast_base_checks.2.2.2.2.2 _ ?_ ?_
      · intro heq
        exact hne (φ.injective (hφ.trans (hc₀₁.symm.trans
          ((congrArg schlafliFastIso heq).trans (schlafliFastIso.apply_symm_apply _)))))
      · intro hadj'
        have hadj'' := schlafliFastIso.map_rel_iff.mpr hadj'
        rw [schlafliFastIso.apply_symm_apply, hc₀₁, ← hφ] at hadj''
        exact hnot (φ.map_rel_iff.mp hadj'')

/-- The `16`-valent Schläfli graph is connected. -/
theorem connected_schlafliGraph : schlafliGraph.Connected :=
  connected_of_isSRGWith isSRGWith_schlafliGraph (by omega)

/-- The `16`-valent Schläfli graph of order `27` is `(16, 10)`-regular. -/
theorem isKTRegular_schlafliGraph : IsKTRegular schlafliGraph 16 10 :=
  IsKTRegular.of_isSRGWith isSRGWith_schlafliGraph

/-- Existence of a `(16, 10)`-regular simple graph, witnessed by `schlafliGraph`. -/
theorem existsKTRegular_sixteen_ten : ExistsKTRegular 16 10 :=
  .of_isKTRegular isKTRegular_schlafliGraph

/-- The `10`-valent cubic-surface line-incidence graph `schlafliGraphᶜ` is strongly regular with
parameters `(27, 10, 1, 5)`. -/
theorem isSRGWith_compl_schlafliGraph : schlafliGraphᶜ.IsSRGWith 27 10 1 5 := by
  simpa using isSRGWith_schlafliGraph.compl

end Schlafli

end Papers.arxiv_2112_00276

end
