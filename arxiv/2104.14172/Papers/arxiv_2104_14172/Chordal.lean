module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Hadrien Mélot, Sébastien
   Bonte, Gauvain Devillez, "Lower Bounds and properties for the average number of colors in the
   non-equivalent colorings of a graph", arXiv:2104.14172 (v1),
   https://arxiv.org/abs/2104.14172, DOI: https://doi.org/10.1016/j.dam.2022.08.011. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Papers.arxiv_2104_14172.Conjectures

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Resolution of the Lower Bound Conjectures for Chordal and Triangulated Graphs

Formalization of the Section 5.1 resolution of the chromatic, maximum-degree, and empty-graph
lower-bound conjectures (`ConjChiFor`, `ConjDeltaFor`, `ConjEmptyFor`) for chordal and triangulated
graphs, together with extremal and strict-inequality witnesses on `diamondGraph` and $4$-vertex
graphs, from Alain Hertz, Hadrien Mélot, Sébastien Bonte, and Gauvain Devillez, *Lower Bounds and
properties for the average number of colors in the non-equivalent colorings of a graph*
(`arXiv:2104.14172v1`), proved under standard Lean axioms.

## Source correspondence (`avcolLB.tex`, `arXiv:2104.14172v1`)

- Section 5.1 (lines 732–749): `IsChordal.conjChiFor`, `IsChordal.conjDeltaFor`,
  `IsChordal.conjEmptyFor`, `IsTriangulated.conjChiFor`, `IsTriangulated.conjDeltaFor`,
  `IsTriangulated.conjEmptyFor`, and extremal / strict-chain witnesses (`diamondGraph_strict_chain`,
  `diamondGraph_conjWitness`, `bot_fin4_extremalWitness`, `cliqueSumBot_fin4_extremalWitness`,
  `starSumBot_fin4_extremalWitness`).

## Formalization notes

None (the non-clique parenthetical in the chordal $\Delta(G)$ proof is avoided by inducting on
simplicial vertices outside $\{v_0\} \cup N_1(v_0)$).
-/

public section

namespace Papers.arxiv_2104_14172

open SimpleGraph
open scoped Finset Nat

section ChordalAndTriangulated

private lemma card_edgeFinset_deleteEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {v w : V} (hvw : H.Adj v w) :
    #(H.deleteEdges {s(v, w)}).edgeFinset < #H.edgeFinset := by
  have hsub : (H.deleteEdges {s(v, w)}).edgeFinset = H.edgeFinset.erase s(v, w) := by
    ext e; simp only [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_erase, and_comm]
  exact hsub ▸ Finset.card_erase_lt_of_mem ((H.mem_edgeFinset).mpr hvw)

private lemma one_le_toNat_chromaticNumber {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ G.chromaticNumber.toNat ∧ G.chromaticNumber.toNat ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have hcol := G.colorable_of_fintype
  have hle : G.chromaticNumber ≤ Fintype.card V := hcol.chromaticNumber_le
  have hcoe : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber :=
    ENat.natCast_toNat (lt_of_le_of_lt hle (ENat.natCast_lt_top _)).ne
  exact ⟨by have h := hcol.chromaticNumber_pos; rwa [← hcoe, Nat.cast_pos] at h,
    by rwa [← hcoe, Nat.cast_le, ← Nat.card_eq_fintype_card] at hle⟩

private lemma isIso_top_sum_bot_of_clique_support {V : Type*} [Fintype V]
    (H : SimpleGraph V) {K : Finset V} (hK : H.IsClique (K : Set V))
    (hsupp : H.support ⊆ (K : Set V)) {χ : ℕ} (hKcard : #K = χ) :
    Nonempty (H ≃g ((⊤ : SimpleGraph (Fin χ)) ⊕g
      (⊥ : SimpleGraph (Fin (Fintype.card V - χ))))) := by
  classical
  let Kc : Finset V := Finset.univ \ K
  have hKc_card : #Kc = Fintype.card V - χ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, hKcard]
  let eK : (K : Set V) ≃ Fin χ := K.equivFin.trans (Equiv.cast (congrArg Fin hKcard))
  let eKc : (Kc : Set V) ≃ Fin (Fintype.card V - χ) :=
    Kc.equivFin.trans (Equiv.cast (congrArg Fin hKc_card))
  let hsplit : V ≃ (K : Set V) ⊕ (Kc : Set V) :=
    { toFun := fun v ↦
        if hv : v ∈ K then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : v ∈ K <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · have hv' : v ∈ K := Finset.mem_coe.mp hv; simp [hv']
        · have hnv : v ∉ K := (Finset.mem_sdiff.mp hv).2; simp [hnv] }
  let e : V ≃ Fin χ ⊕ Fin (Fintype.card V - χ) := hsplit.trans (Equiv.sumCongr eK eKc)
  have hnotK : ∀ {x y : V}, x ∉ K → ¬ H.Adj x y := fun {x y} hx hadj ↦ hx (hsupp ⟨y, hadj⟩)
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  by_cases hu : u ∈ K <;> by_cases hv : v ∈ K <;>
    simp only [e, hsplit, Equiv.trans_apply, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, sum_adj, top_adj, bot_adj]
  · exact ⟨fun hne ↦ hK hu hv (fun h ↦ hne (congrArg eK (Subtype.ext h))),
      fun hadj heq ↦ hadj.ne (congrArg Subtype.val (eK.injective heq))⟩
  · exact iff_of_false False.elim fun hadj ↦ hnotK hv hadj.symm
  · exact iff_of_false False.elim (hnotK hu)
  · exact iff_of_false False.elim (hnotK hu)

private lemma isChordal_conjChi_aux {V : Type*} [Fintype V]
    (K : Finset V) (χ : ℕ) (_hχ : 2 ≤ χ) :
    ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → H.IsChordal → H.IsNClique χ K → H.cliqueNum = χ →
        lowerBoundClique (Fintype.card V) χ ≤ H.avgColorCount ∧
          (H.avgColorCount = lowerBoundClique (Fintype.card V) χ ↔
            Nonempty (H ≃g ((⊤ : SimpleGraph (Fin χ)) ⊕g
              (⊥ : SimpleGraph (Fin (Fintype.card V - χ)))))) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H _ hm hH hK hω
    let U : Set V := {v : V | v ∈ K ∨ ∃ w : V, H.Adj v w}
    have hKU : (K : Set V) ⊆ U := fun v hv ↦ Or.inl hv
    have hsuppU : H.support ⊆ U := fun v hv ↦ Or.inr hv
    have hU_chordal : (H.induce U).IsChordal := hH.induce U
    by_cases htop : H.induce U = ⊤
    · let Ufin : Finset V := U.toFinset
      have hU_card : #Ufin ≤ #K := by
        have hle := IsClique.card_le_cliqueNum (t := Ufin)
          (by simpa [Ufin] using induce_eq_top.mp htop)
        have hKcard := hK.card_eq; omega
      have hUeqK : Ufin = K :=
        (Finset.eq_of_subset_of_card_le (fun v hv ↦ Set.mem_toFinset.mpr (hKU hv)) hU_card).symm
      have hsuppK : H.support ⊆ (K : Set V) := fun v hv ↦ by
        have hvU : v ∈ Ufin := Set.mem_toFinset.mpr (hsuppU hv); rwa [hUeqK] at hvU
      obtain ⟨e⟩ := isIso_top_sum_bot_of_clique_support H hK.isClique hsuppK hK.card_eq
      have heq : H.avgColorCount = lowerBoundClique (Fintype.card V) χ := by
        rw [lowerBoundClique_def]; exact e.avgColorCount_eq
      exact ⟨le_of_eq heq.symm, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ heq⟩⟩
    · obtain ⟨s₁, s₂, hs_ne, hs_nadj, hs₁_simp, hs₂_simp⟩ :=
        hU_chordal.exists_two_not_adj_isSimplicial_of_ne_top htop
      have hnot_both : ¬ (s₁.1 ∈ K ∧ s₂.1 ∈ K) := fun ⟨h1, h2⟩ ↦
        hs_nadj (hK.isClique h1 h2 (Subtype.coe_ne_coe.mpr hs_ne))
      obtain ⟨v, hvK, hv_simp_U⟩ : ∃ v : U, v.1 ∉ K ∧ (H.induce U).IsSimplicial v := by
        by_cases h1 : s₁.1 ∈ K
        · exact ⟨s₂, fun h2 ↦ hnot_both ⟨h1, h2⟩, hs₂_simp⟩
        · exact ⟨s₁, h1, hs₁_simp⟩
      obtain ⟨w, hvw⟩ : v.1 ∈ H.support := v.2.resolve_left hvK
      have hv_simp : H.IsSimplicial v.1 := by
        rw [isSimplicial_iff]; intro x hx y hy hxy
        exact hv_simp_U (x := ⟨x, hsuppU ⟨v.1, hx.symm⟩⟩) hx
          (y := ⟨y, hsuppU ⟨v.1, hy.symm⟩⟩) hy (Subtype.coe_ne_coe.mp hxy)
      let H' : SimpleGraph V := H.deleteEdges {s(v.1, w)}
      have hK' : H'.IsNClique χ K := by
        refine ⟨fun x hx y hy hxy ↦ ?_, hK.card_eq⟩
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hK.isClique hx hy hxy, fun hpair ↦ ?_⟩
        rcases Sym2.eq_iff.1 hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact hvK (by assumption)
      have hω' : H'.cliqueNum = χ := by
        apply le_antisymm
        · obtain ⟨t, ht⟩ := H'.exists_isNClique_cliqueNum
          have hle := (ht.isClique.mono (H.deleteEdges_le {s(v.1, w)})).card_le_cliqueNum
          have htcard := ht.card_eq; omega
        · rw [← hK'.card_eq]; exact hK'.isClique.card_le_cliqueNum
      obtain ⟨hle', _⟩ := ih #H'.edgeFinset (hm ▸ card_edgeFinset_deleteEdges_singleton H hvw)
        H' rfl (hH.deleteEdges_singleton_of_isSimplicial hv_simp) hK' hω'
      have hlt : lowerBoundClique (Fintype.card V) χ < H.avgColorCount :=
        hle'.trans_lt (avgColorCount_deleteEdges_lt_of_isSimplicial H v.1 hv_simp hvw)
      refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨e⟩ ↦ ?_⟩⟩
      exact absurd (by rw [lowerBoundClique_def]; exact e.avgColorCount_eq) hlt.ne'

/-- The chromatic-number lower bound conjecture holds for every finite chordal graph. -/
theorem IsChordal.conjChiFor {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ConjChiFor G := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  rw [conjChiFor_def]
  have hchi_eq_omega : G.chromaticNumber.toNat = G.cliqueNum := by
    rw [hG.chromaticNumber_eq_cliqueNum, ENat.toNat_natCast]
  by_cases hle1 : G.chromaticNumber.toNat ≤ 1
  · rcases isEmpty_or_nonempty V with hempty | hne
    · have h0 : G.chromaticNumber.toNat = 0 := by rw [hchi_eq_omega, G.cliqueNum_of_isEmpty]
      rw [Nat.card_of_isEmpty, h0, show (0 - 0 : ℕ) = 0 from rfl, lowerBoundClique_def]
      have hG0 : G.avgColorCount = 0 := avgColorCount_of_isEmpty
      have hH0 : ((⊤ : SimpleGraph (Fin 0)) ⊕g (⊥ : SimpleGraph (Fin 0))).avgColorCount = 0 :=
        avgColorCount_of_isEmpty
      rw [hG0, hH0]
      exact ⟨le_rfl, ⟨fun _ ↦ ⟨⟨Equiv.equivOfIsEmpty V _, fun {u} ↦ IsEmpty.elim hempty u⟩⟩,
        fun _ ↦ rfl⟩⟩
    · have hchi1 : G.chromaticNumber.toNat = 1 := by
        obtain ⟨h1, _⟩ := one_le_toNat_chromaticNumber G; omega
      have hne_top : G.chromaticNumber ≠ ⊤ :=
        (lt_of_le_of_lt G.colorable_of_fintype.chromaticNumber_le (ENat.natCast_lt_top _)).ne
      have hcol1 : G.Colorable 1 := by
        rw [← chromaticNumber_le_iff_colorable, ← ENat.natCast_toNat hne_top, hchi1]
      have hbot : G = ⊥ := colorable_one_iff.mp hcol1
      have htop1 : (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
        ext x y; simp only [top_adj, bot_adj, iff_false]; exact fun h ↦ h (Subsingleton.elim x y)
      have hiso : Nonempty (G ≃g ((⊤ : SimpleGraph (Fin 1)) ⊕g
          (⊥ : SimpleGraph (Fin (Nat.card V - 1))))) := by
        have hcard : Fintype.card V = Fintype.card (Fin 1 ⊕ Fin (Nat.card V - 1)) := by
          have hpos : 1 ≤ Nat.card V := Nat.card_pos
          simp only [Fintype.card_sum, Fintype.card_fin]; rw [← Nat.card_eq_fintype_card]; omega
        refine ⟨⟨Fintype.equivOfCardEq hcard, fun {u v} ↦ ?_⟩⟩
        rw [hbot, htop1, TauCeti.SimpleGraph.sum_bot_bot]; simp
      obtain ⟨e⟩ := hiso; rw [hchi1, lowerBoundClique_def]
      exact ⟨le_of_eq e.avgColorCount_eq.symm, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.avgColorCount_eq⟩⟩
  · have hχ2 : 2 ≤ G.chromaticNumber.toNat := by omega
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have hK' : G.IsNClique G.chromaticNumber.toNat K := hchi_eq_omega ▸ hK
    have hres := isChordal_conjChi_aux K G.chromaticNumber.toNat hχ2
      #G.edgeFinset G rfl hG hK' hchi_eq_omega.symm
    rw [Nat.card_eq_fintype_card]; exact hres

private lemma isIso_star_sum_bot_of_partition {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) {Δ : ℕ} (hv₀ : H.degree v₀ = Δ)
    (hN2 : ({x : V | H.Adj v₀ x ∧ H.degree x ≠ 1} : Set V) = ∅)
    (hM2 : ({x : V | x ≠ v₀ ∧ ¬ H.Adj v₀ x ∧ H.degree x ≠ 0} : Set V) = ∅) :
    Nonempty (H ≃g (completeBipartiteGraph Unit (Fin Δ) ⊕g
      (⊥ : SimpleGraph (Fin (Fintype.card V - (Δ + 1)))))) := by
  classical
  let S₁ : Finset V := H.neighborFinset v₀
  let S₀ : Finset V := insert v₀ S₁
  let M : Finset V := Finset.univ \ S₀
  have hS₁_card : #S₁ = Δ := by rw [← hv₀]; exact H.card_neighborFinset_eq_degree v₀
  have hv₀_not : v₀ ∉ S₁ := H.notMem_neighborFinset_self v₀
  have hS₀_card : #S₀ = Δ + 1 := by rw [Finset.card_insert_of_notMem hv₀_not, hS₁_card]
  have hM_card : #M = Fintype.card V - (Δ + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, hS₀_card]
  let eS₁ : (S₁ : Set V) ≃ Fin Δ := S₁.equivFin.trans (Equiv.cast (congrArg Fin hS₁_card))
  let eM : (M : Set V) ≃ Fin (Fintype.card V - (Δ + 1)) :=
    M.equivFin.trans (Equiv.cast (congrArg Fin hM_card))
  let eSplit : V ≃ (Unit ⊕ Fin Δ) ⊕ Fin (Fintype.card V - (Δ + 1)) :=
    { toFun := fun v ↦
        if hv : v = v₀ then Sum.inl (Sum.inl ())
        else if hadj : v ∈ S₁ then Sum.inl (Sum.inr (eS₁ ⟨v, hadj⟩))
        else Sum.inr (eM ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [S₀, hv, hadj]⟩⟩)
      invFun := fun
        | Sum.inl (Sum.inl ()) => v₀
        | Sum.inl (Sum.inr j) => (eS₁.symm j).1
        | Sum.inr j => (eM.symm j).1
      left_inv := fun v ↦ by by_cases hv : v = v₀ <;> [simp [hv]; by_cases hadj : v ∈ S₁ <;>
        simp [hv, hadj]]
      right_inv := by
        rintro ((⟨⟩ | j) | j)
        · simp
        · have hmem : (eS₁.symm j).1 ∈ S₁ := (eS₁.symm j).2
          have hne : (eS₁.symm j).1 ≠ v₀ := fun h ↦ hv₀_not (h ▸ hmem)
          simp [hne, hmem]
        · have hnotS₀ : (eM.symm j).1 ∉ S₀ := (Finset.mem_sdiff.mp (eM.symm j).2).2
          have hne : (eM.symm j).1 ≠ v₀ := fun h ↦ hnotS₀ (h ▸ Finset.mem_insert_self v₀ S₁)
          have hnotS₁ : (eM.symm j).1 ∉ S₁ := fun h ↦ hnotS₀ (Finset.mem_insert_of_mem h)
          simp [hne, hnotS₁] }
  have hS₁_nadj : ∀ {i j : Fin Δ}, ¬ H.Adj (eS₁.symm i).1 (eS₁.symm j).1 := fun {i j} hadj ↦ by
    have hdeg1 : H.degree (eS₁.symm i).1 = 1 := by
      by_contra hne
      have hmem : (eS₁.symm i).1 ∈ ({x : V | H.Adj v₀ x ∧ H.degree x ≠ 1} : Set V) :=
        ⟨(H.mem_neighborFinset v₀ _).mp (eS₁.symm i).2, hne⟩
      rw [hN2] at hmem; exact hmem
    have hv₀_adj : H.Adj (eS₁.symm i).1 v₀ := ((H.mem_neighborFinset v₀ _).mp (eS₁.symm i).2).symm
    obtain ⟨u, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
    exact hv₀_not (((huniq _ hadj).trans (huniq v₀ hv₀_adj).symm) ▸ (eS₁.symm j).2)
  have hM_nadj : ∀ {x : V}, x ∈ M → ∀ {y : V}, ¬ H.Adj x y := fun {x} hx {y} hadj ↦ by
    have hnotS₀ := (Finset.mem_sdiff.mp hx).2
    have hmem : x ∈ ({x : V | x ≠ v₀ ∧ ¬ H.Adj v₀ x ∧ H.degree x ≠ 0} : Set V) :=
      ⟨fun h ↦ hnotS₀ (h ▸ Finset.mem_insert_self v₀ S₁),
        fun h ↦ hnotS₀ (Finset.mem_insert_of_mem ((H.mem_neighborFinset v₀ x).mpr h)),
        hadj.degree_pos_left.ne'⟩
    rw [hM2] at hmem; exact hmem
  refine ⟨Iso.symm ⟨eSplit.symm, fun {x y} ↦ ?_⟩⟩
  rcases x with (⟨⟩ | i) | i <;> rcases y with (⟨⟩ | j) | j <;>
    simp only [eSplit, Equiv.coe_fn_symm_mk, sum_adj, completeBipartiteGraph_adj, bot_adj,
      Sum.isLeft_inl, Sum.isRight_inr, Sum.isRight_inl, Sum.isLeft_inr, Bool.false_eq_true,
      false_and, true_and, and_self, or_self, or_false, false_or]
  · exact iff_of_false H.irrefl False.elim
  · exact iff_true_intro ((H.mem_neighborFinset v₀ _).mp (eS₁.symm j).2)
  · exact iff_of_false (fun hadj ↦ hM_nadj (eM.symm j).2 hadj.symm) False.elim
  · exact iff_true_intro ((H.mem_neighborFinset v₀ _).mp (eS₁.symm i).2).symm
  · exact iff_of_false hS₁_nadj False.elim
  · exact iff_of_false (fun hadj ↦ hM_nadj (eM.symm j).2 hadj.symm) False.elim
  · exact iff_of_false (hM_nadj (eM.symm i).2) False.elim
  · exact iff_of_false (hM_nadj (eM.symm i).2) False.elim
  · exact iff_of_false (hM_nadj (eM.symm i).2) False.elim

private lemma isChordal_conjDelta_aux {V : Type*} [Fintype V]
    (v₀ : V) (Δ : ℕ) :
    ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      #H.edgeFinset = m → H.IsChordal → H.degree v₀ = Δ → H.maxDegree = Δ →
        lowerBoundStar (Fintype.card V) (Δ + 1) ≤ H.avgColorCount ∧
          (H.avgColorCount = lowerBoundStar (Fintype.card V) (Δ + 1) ↔
            Nonempty (H ≃g (completeBipartiteGraph Unit (Fin Δ) ⊕g
              (⊥ : SimpleGraph (Fin (Fintype.card V - (Δ + 1))))))) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H _ hm hH hv₀ hΔ
    let N₂ : Set V := {x : V | H.Adj v₀ x ∧ H.degree x ≠ 1}
    let M₂ : Set V := {x : V | x ≠ v₀ ∧ ¬ H.Adj v₀ x ∧ H.degree x ≠ 0}
    by_cases hdone : N₂ = ∅ ∧ M₂ = ∅
    · obtain ⟨e⟩ := isIso_star_sum_bot_of_partition H v₀ hv₀ hdone.1 hdone.2
      have heq : H.avgColorCount = lowerBoundStar (Fintype.card V) (Δ + 1) := by
        rw [lowerBoundStar_def, show Δ + 1 - 1 = Δ by omega]; exact e.avgColorCount_eq
      exact ⟨le_of_eq heq.symm, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ heq⟩⟩
    · have hex_z : ∃ z : V, z ∈ N₂ ∨ z ∈ M₂ := by
        simp only [not_and_or, ← Ne.eq_def, ← Set.nonempty_iff_ne_empty] at hdone
        exact hdone.elim (fun ⟨z, hz⟩ ↦ ⟨z, Or.inl hz⟩) (fun ⟨z, hz⟩ ↦ ⟨z, Or.inr hz⟩)
      obtain ⟨z₀, hz₀⟩ := hex_z
      let S : Set V := insert v₀ (N₂ ∪ M₂)
      have hS_chordal : (H.induce S).IsChordal := hH.induce S
      have hz₀_ne : z₀ ≠ v₀ := hz₀.elim (fun hz ↦ (H.ne_of_adj hz.1).symm) (fun hz ↦ hz.1)
      obtain ⟨w, hw_ne, hw_simp_S⟩ : ∃ w : S, w.1 ≠ v₀ ∧ (H.induce S).IsSimplicial w := by
        by_cases htop : H.induce S = ⊤
        · refine ⟨⟨z₀, Set.mem_insert_of_mem v₀ hz₀⟩, hz₀_ne, ?_⟩
          rw [htop]; exact isSimplicial_top _
        · obtain ⟨s₁, s₂, hs_ne, _, hs₁, hs₂⟩ :=
            hS_chordal.exists_two_not_adj_isSimplicial_of_ne_top htop
          by_cases h1 : s₁.1 = v₀
          · exact ⟨s₂, fun h2 ↦ hs_ne (Subtype.ext (h1.trans h2.symm)), hs₂⟩
          · exact ⟨s₁, h1, hs₁⟩
      have hw_N : H.neighborSet w.1 ⊆ S := fun y hy ↦ by
        by_cases hyv₀ : y = v₀
        · exact hyv₀ ▸ Set.mem_insert v₀ _
        · by_cases hy_adj : H.Adj v₀ y
          · by_cases hy_deg1 : H.degree y = 1
            · obtain ⟨u, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hy_deg1
              exact False.elim (hw_ne ((huniq w.1 hy.symm).trans (huniq v₀ hy_adj.symm).symm))
            · exact Set.mem_insert_of_mem v₀ (Or.inl ⟨hy_adj, hy_deg1⟩)
          · exact Set.mem_insert_of_mem v₀ (Or.inr ⟨hyv₀, hy_adj, hy.degree_pos_right.ne'⟩)
      have hw_simp : H.IsSimplicial w.1 := by
        rw [isSimplicial_iff]; intro x hx y hy hxy
        exact hw_simp_S (x := ⟨x, hw_N hx⟩) hx (y := ⟨y, hw_N hy⟩) hy (Subtype.coe_ne_coe.mp hxy)
      have hw_mem : w.1 ∈ N₂ ∨ w.1 ∈ M₂ :=
        w.2.elim (fun h ↦ False.elim (hw_ne h)) id
      obtain ⟨u, hwu, hu_ne⟩ : ∃ u : V, H.Adj w.1 u ∧ u ≠ v₀ := by
        rcases hw_mem with hwN₂ | hwM₂
        · have hadj_wv : H.Adj w.1 v₀ := hwN₂.1.symm
          have hpos : 0 < H.degree w.1 := hadj_wv.degree_pos_left
          have hne1 : H.degree w.1 ≠ 1 := hwN₂.2
          have herase : 0 < #((H.neighborFinset w.1).erase v₀) := by
            rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w.1 v₀).mpr hadj_wv),
              H.card_neighborFinset_eq_degree]; omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp herase
          rw [Finset.mem_erase, H.mem_neighborFinset] at hu; exact ⟨u, hu.2, hu.1⟩
        · obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj w.1).mp (Nat.pos_of_ne_zero hwM₂.2.2)
          exact ⟨u, hu, fun huv ↦ hwM₂.2.1 (huv ▸ hu.symm)⟩
      let H' : SimpleGraph V := H.deleteEdges {s(w.1, u)}
      have hv₀' : H'.degree v₀ = Δ := by
        have hN_eq : H'.neighborFinset v₀ = H.neighborFinset v₀ := by
          ext x; simp only [H', mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff,
            and_iff_left_iff_imp]
          rintro _ hpair; rcases Sym2.eq_iff.1 hpair with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hw_ne h1.symm
          · exact hu_ne h2.symm
        rw [← H'.card_neighborFinset_eq_degree, hN_eq, H.card_neighborFinset_eq_degree, hv₀]
      have hΔ' : H'.maxDegree = Δ := le_antisymm
        (H'.maxDegree_le_of_forall_degree_le Δ fun x ↦
          (degree_le_of_le (H.deleteEdges_le {s(w.1, u)})).trans (hΔ ▸ H.degree_le_maxDegree x))
        (hv₀' ▸ H'.degree_le_maxDegree v₀)
      obtain ⟨hle', _⟩ := ih #H'.edgeFinset (hm ▸ card_edgeFinset_deleteEdges_singleton H hwu)
        H' rfl (hH.deleteEdges_singleton_of_isSimplicial hw_simp) hv₀' hΔ'
      have hlt := hle'.trans_lt (avgColorCount_deleteEdges_lt_of_isSimplicial H w.1 hw_simp hwu)
      refine ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨e⟩ ↦ ?_⟩⟩
      have heq : H.avgColorCount = lowerBoundStar (Fintype.card V) (Δ + 1) := by
        rw [lowerBoundStar_def, show Δ + 1 - 1 = Δ by omega]; exact e.avgColorCount_eq
      exact absurd heq hlt.ne'

/-- The maximum-degree lower bound conjecture holds for every nonempty finite chordal graph. -/
theorem IsChordal.conjDeltaFor {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsChordal) : ConjDeltaFor G := by
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  rw [conjDeltaFor_def]
  exact isChordal_conjDelta_aux v₀ G.maxDegree #G.edgeFinset G rfl hG hv₀.symm rfl

/-- The empty-graph lower bound conjecture holds for every finite chordal graph. -/
theorem IsChordal.conjEmptyFor {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    ConjEmptyFor G :=
  conjEmptyFor_of_conjChiFor (IsChordal.conjChiFor hG)

/-- The chromatic-number lower bound conjecture holds for every finite triangulated graph. -/
theorem IsTriangulated.conjChiFor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsTriangulated G) : ConjChiFor G :=
  IsChordal.conjChiFor (isTriangulated_iff_isChordal.mp hG)

/-- The maximum-degree lower bound conjecture holds for every nonempty finite triangulated
graph. -/
theorem IsTriangulated.conjDeltaFor {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTriangulated G) : ConjDeltaFor G :=
  IsChordal.conjDeltaFor (isTriangulated_iff_isChordal.mp hG)

/-- The empty-graph lower bound conjecture holds for every finite triangulated graph. -/
theorem IsTriangulated.conjEmptyFor {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsTriangulated G) : ConjEmptyFor G :=
  IsChordal.conjEmptyFor (isTriangulated_iff_isChordal.mp hG)

end ChordalAndTriangulated

section Witnesses

private lemma bell_three_eq : Nat.bell 3 = 5 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]; simp

private lemma bell_four_eq : Nat.bell 4 = 15 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simp [bell_three_eq]

private lemma bell_five_eq : Nat.bell 5 = 52 := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hch : Nat.choose 4 2 = 6 := by decide
  simp [bell_three_eq, bell_four_eq, hch]

/-- Maximum degree of `diamondGraph` is `3`. -/
theorem diamondGraph_maxDegree : diamondGraph.maxDegree = 3 :=
  le_antisymm (diamondGraph.maxDegree_le_of_forall_degree_le 3 (by decide))
    ((by decide : diamondGraph.degree 1 = 3) ▸ diamondGraph.degree_le_maxDegree 1)

private lemma diamondGraph_sup_edge_eq_top :
    diamondGraph ⊔ SimpleGraph.edge (0 : Fin 4) 3 = ⊤ := by
  ext u v; fin_cases u <;> fin_cases v <;> simp [diamondGraph_adj, edge_adj]

private lemma diamondGraph_mergeVertices_iso_top :
    Nonempty (diamondGraph.mergeVertices (0 : Fin 4) 3 ≃g (⊤ : SimpleGraph (Fin 3))) := by
  let f : Fin 3 → {x : Fin 4 // x ≠ 3} := fun i ↦ ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩
  have hbij : Function.Bijective f :=
    ⟨fun i j h ↦ Fin.ext (by simpa [f] using congrArg Fin.val (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ ↦ by fin_cases x <;> first
        | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact absurd rfl hx⟩
  refine ⟨Iso.symm ⟨Equiv.ofBijective f hbij, fun {i j} ↦ ?_⟩⟩
  fin_cases i <;> fin_cases j <;> simp [f, mergeVertices_adj, diamondGraph_adj]

/-- The graphical Bell number of `diamondGraph` is `2`. -/
theorem diamondGraph_graphicalBell : diamondGraph.graphicalBell = 2 := by
  have hrec := graphicalBell_eq_sup_edge_add_mergeVertices diamondGraph
    (u := (0 : Fin 4)) (v := 3) (by decide) (by simp [diamondGraph_adj])
  obtain ⟨e⟩ := diamondGraph_mergeVertices_iso_top
  rw [diamondGraph_sup_edge_eq_top, graphicalBell_top, e.graphicalBell_eq,
    graphicalBell_top] at hrec; exact hrec

/-- The graphical $2$-Bell number of `diamondGraph` is `7`. -/
theorem diamondGraph_graphicalTwoBell : diamondGraph.graphicalTwoBell = 7 := by
  have hrec := graphicalTwoBell_eq_sup_edge_add_mergeVertices diamondGraph
    (u := (0 : Fin 4)) (v := 3) (by decide) (by simp [diamondGraph_adj])
  obtain ⟨e⟩ := diamondGraph_mergeVertices_iso_top
  rw [diamondGraph_sup_edge_eq_top, graphicalTwoBell_top, e.graphicalTwoBell_eq,
    graphicalTwoBell_top] at hrec
  simpa [Nat.card_fin] using hrec

/-- The average color count of `diamondGraph` is `7 / 2`. -/
theorem diamondGraph_avgColorCount : diamondGraph.avgColorCount = 7 / 2 := by
  rw [avgColorCount_def, diamondGraph_graphicalBell, diamondGraph_graphicalTwoBell]; norm_num

/-- Concrete evaluation $L_1(4) = 37 / 15$. -/
theorem lowerBoundEmpty_four : lowerBoundEmpty 4 = 37 / 15 := by
  rw [lowerBoundEmpty_eq, bell_four_eq, bell_five_eq]; norm_num

/-- Concrete evaluation $L_2(4, 3) = 13 / 4$. -/
theorem lowerBoundClique_four_three : lowerBoundClique 4 3 = 13 / 4 := by
  rw [lowerBoundClique_eq (by omega)]
  have hIcc : Finset.Icc 3 4 = {3, 4} := by ext k; simp; omega
  rw [hIcc]
  simp [Finset.sum_range_succ, Nat.stirlingSecond_self, Nat.stirlingSecond_eq_zero_of_lt]

/-- Concrete evaluation $L_3(4, 4) = 3$. -/
theorem lowerBoundStar_four_four : lowerBoundStar 4 4 = 3 := by
  rw [lowerBoundStar_eq (by omega)]
  simp [bell_three_eq, bell_four_eq]; norm_num

/-- On `diamondGraph`, every inequality in the chain
$L_1(4) < L_3(4, \Delta + 1) < L_2(4, \chi) < \mathcal{A}(\mathrm{diamondGraph})$ is strict. -/
theorem diamondGraph_strict_chain :
    lowerBoundEmpty 4 < lowerBoundStar 4 (diamondGraph.maxDegree + 1) ∧
      lowerBoundStar 4 (diamondGraph.maxDegree + 1) <
        lowerBoundClique 4 diamondGraph.chromaticNumber.toNat ∧
      lowerBoundClique 4 diamondGraph.chromaticNumber.toNat < diamondGraph.avgColorCount := by
  rw [diamondGraph_maxDegree, chromaticNumber_diamondGraph]
  change lowerBoundEmpty 4 < lowerBoundStar 4 4 ∧
    lowerBoundStar 4 4 < lowerBoundClique 4 3 ∧ lowerBoundClique 4 3 < diamondGraph.avgColorCount
  rw [lowerBoundEmpty_four, lowerBoundStar_four_four, lowerBoundClique_four_three,
    diamondGraph_avgColorCount]
  norm_num

/-- Joint non-vacuity witness on `diamondGraph`: it is a cyclic, non-complete chordal graph on
`Fin 4` satisfying `ConjChiFor`, `ConjDeltaFor`, and `ConjEmptyFor`. -/
theorem diamondGraph_conjWitness :
    diamondGraph.IsChordal ∧ ¬ diamondGraph.IsAcyclic ∧ diamondGraph ≠ ⊤ ∧
      ConjChiFor diamondGraph ∧ ConjDeltaFor diamondGraph ∧ ConjEmptyFor diamondGraph :=
  ⟨isChordal_diamondGraph, not_isAcyclic_diamondGraph, diamondGraph_ne_top,
    IsChordal.conjChiFor isChordal_diamondGraph, IsChordal.conjDeltaFor isChordal_diamondGraph,
    IsChordal.conjEmptyFor isChordal_diamondGraph⟩

/-- Extremal equality witness on `Fin 4`: the edgeless graph $\overline{K_4}$ is chordal and
achieves equality in all three conjectures simultaneously. -/
theorem bot_fin4_extremalWitness :
    (⊥ : SimpleGraph (Fin 4)).IsChordal ∧
      ConjEmptyFor (⊥ : SimpleGraph (Fin 4)) ∧ ConjChiFor (⊥ : SimpleGraph (Fin 4)) ∧
      ConjDeltaFor (⊥ : SimpleGraph (Fin 4)) ∧
      (⊥ : SimpleGraph (Fin 4)).avgColorCount = lowerBoundEmpty 4 :=
  ⟨isChordal_bot, IsChordal.conjEmptyFor isChordal_bot, IsChordal.conjChiFor isChordal_bot,
    IsChordal.conjDeltaFor isChordal_bot, (lowerBoundEmpty_def 4).symm⟩

/-- Extremal equality witness for `ConjChiFor`: $K_3 \oplus_g K_1$ is chordal with $\chi = 3$,
satisfies all three conjectures, and achieves equality in `ConjChiFor` with
$\mathcal{A}(K_3 \oplus_g K_1) = 13 / 4$. -/
theorem cliqueSumBot_fin4_extremalWitness :
    let H := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
    H.IsChordal ∧ H.chromaticNumber = 3 ∧
      ConjChiFor H ∧ ConjDeltaFor H ∧ ConjEmptyFor H ∧
      H.avgColorCount = lowerBoundClique 4 3 ∧ H.avgColorCount = 13 / 4 := by
  intro H
  have hH : H.IsChordal := isChordal_top.sum isChordal_bot
  have hchi : H.chromaticNumber = 3 := by
    change ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))).chromaticNumber = 3
    rw [chromaticNumber_sum, chromaticNumber_top, chromaticNumber_bot]; norm_num
  have havg : H.avgColorCount = lowerBoundClique 4 3 := (lowerBoundClique_def 4 3).symm
  refine ⟨hH, hchi, IsChordal.conjChiFor hH, IsChordal.conjDeltaFor hH,
    IsChordal.conjEmptyFor hH, havg, ?_⟩
  rw [havg, lowerBoundClique_four_three]

/-- Extremal equality witness for `ConjDeltaFor` and incomparability of $L_2$ and $L_3$:
$K_{1, 2} \oplus_g K_1$ is chordal with $\Delta = 2$ and $\chi = 2$, achieves equality in
`ConjDeltaFor` with $\mathcal{A}(K_{1, 2} \oplus_g K_1) = 20 / 7$, and satisfies
$L_2(4, 2) = 27 / 10 < 20 / 7 = L_3(4, 3)$. -/
theorem starSumBot_fin4_extremalWitness :
    let H := completeBipartiteGraph Unit (Fin 2) ⊕g (⊥ : SimpleGraph (Fin 1))
    ∃ inst : DecidableRel H.Adj,
      H.IsChordal ∧ @SimpleGraph.maxDegree _ H _ inst = 2 ∧ H.chromaticNumber = 2 ∧
        ConjChiFor H ∧ @ConjDeltaFor _ _ _ H inst ∧ ConjEmptyFor H ∧
        H.avgColorCount = lowerBoundStar 4 3 ∧
        lowerBoundClique 4 2 = 27 / 10 ∧ lowerBoundStar 4 3 = 20 / 7 ∧
        lowerBoundClique 4 2 < lowerBoundStar 4 3 := by
  intro H
  let : DecidableRel H.Adj := Classical.decRel H.Adj
  have hH : H.IsChordal :=
    (isTree_completeBipartiteGraph_unique (Fin 2)).isAcyclic.isChordal.sum isChordal_bot
  have hdeg_center : H.degree (Sum.inl (Sum.inl ())) = 2 := by
    rw [← card_neighborFinset_eq_degree, show H.neighborFinset (Sum.inl (Sum.inl ())) =
        {Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)} from by
      ext x; rcases x with (⟨⟩ | j) | k <;> [simp [H]; (fin_cases j <;> simp [H]); simp [H]],
      Finset.card_pair (by decide)]
  have hdeg_le : ∀ v : (Unit ⊕ Fin 2) ⊕ Fin 1, H.degree v ≤ 2 := by
    rintro ((⟨⟩ | j) | k)
    · exact hdeg_center.le
    · rw [← card_neighborFinset_eq_degree, show H.neighborFinset (Sum.inl (Sum.inr j)) =
          {Sum.inl (Sum.inl ())} from by ext x; rcases x with (⟨⟩ | j') | k' <;> simp [H],
        Finset.card_singleton]; omega
    · rw [← card_neighborFinset_eq_degree, show H.neighborFinset (Sum.inr k) = ∅ from by
          ext x; rcases x with (⟨⟩ | j') | k' <;> simp [H], Finset.card_empty]; omega
  have hΔ : H.maxDegree = 2 := by
    have hle := H.degree_le_maxDegree (Sum.inl (Sum.inl ()))
    have hge := H.maxDegree_le_of_forall_degree_le 2 hdeg_le; omega
  have hchi : H.chromaticNumber = 2 := le_antisymm
    ((Coloring.sum (CompleteBipartiteGraph.bicoloring Unit (Fin 2))
      (Coloring.mk (fun _ ↦ false) (fun h ↦ False.elim h))).colorable).chromaticNumber_le
    (two_le_chromaticNumber_of_adj
      (by simp [H] : H.Adj (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr 0))))
  have havg : H.avgColorCount = lowerBoundStar 4 3 := (lowerBoundStar_def 4 3).symm
  have hL2 : lowerBoundClique 4 2 = 27 / 10 := by
    rw [lowerBoundClique_eq (by omega)]
    have hIcc : Finset.Icc 2 4 = {2, 3, 4} := by ext k; simp; omega
    have hS0 : Nat.stirlingSecond 2 0 = 0 := rfl
    have hS1 : Nat.stirlingSecond 2 1 = 1 := rfl
    have hS2 : Nat.stirlingSecond 2 2 = 1 := rfl
    have hS3 : Nat.stirlingSecond 2 3 = 0 := rfl
    have hS4 : Nat.stirlingSecond 2 4 = 0 := rfl
    rw [hIcc]; simp [Finset.sum_range_succ, hS0, hS1, hS2, hS3, hS4]
  have hL3 : lowerBoundStar 4 3 = 20 / 7 := by
    rw [lowerBoundStar_eq (by omega)]
    simp [Finset.sum_range_succ, bell_three_eq, bell_four_eq]
  refine ⟨inferInstance, hH, hΔ, hchi, IsChordal.conjChiFor hH, IsChordal.conjDeltaFor hH,
    IsChordal.conjEmptyFor hH, havg, hL2, hL3, ?_⟩
  rw [hL2, hL3]; norm_num

end Witnesses

end Papers.arxiv_2104_14172
