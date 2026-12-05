module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11720.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2112_11720.BaseCases

/-!
# Minimal Counterexample Properties, Key Lemma, and Weight-Change Bounds

Formalizes the minimal-counterexample setup, structural reduction to connected subcubic
$C_4$-free graphs on at least five vertices containing a vertex of degree `3`, the Key Lemma
($14 |S| > w_G(N[S]) - c_G(N[S])$ for every independent set $S$), and boundary weight-change
upper bounds from Section 2 of Cho, Choi, Kwon, and Park (`arXiv:2112.11720`).

## Main declarations

- **Boundary weight-change algebra**: `Papers.arxiv_2112_11720.cutNeighborCount`,
  `Papers.arxiv_2112_11720.induce_compl_degree_add_cutNeighborCount`,
  `Papers.arxiv_2112_11720.weightChange_eq_sum_vertexWeightOfDegree`,
  `Papers.arxiv_2112_11720.vertexWeightOfDegree_sub_le_five_mul`,
  `Papers.arxiv_2112_11720.vertexWeightOfDegree_sub_le_three_mul_of_lt`,
  `Papers.arxiv_2112_11720.vertexWeightOfDegree_sub_le_of_eq_three`,
  `Papers.arxiv_2112_11720.sum_cutNeighborCount_eq`,
  `Papers.arxiv_2112_11720.weightChange_le_five_mul_sum_cutNeighborCount`.
- **Minimal counterexample**: `Papers.arxiv_2112_11720.IsMinimalCounterexample`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.connected`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.five_le_card`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.one_le_degree`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.exists_degree_eq_three`.
- **Key Lemma**: `Papers.arxiv_2112_11720.IsMinimalCounterexample.keyLemma`,
  `Papers.arxiv_2112_11720.IsMinimalCounterexample.keyLemma_singleton`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, lines 267–299: minimal counterexample connectivity, $|V| \ge 5$,
  existence of a $3$-vertex, and `\begin{keylemma}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Boundary Cut Counts and Local Weight-Gain Bounds -/

section BoundaryBounds

variable {V : Type*}

/-- Number of neighbors of `v` inside a vertex finset `U`. -/
noncomputable def cutNeighborCount (G : SimpleGraph V) [G.LocallyFinite]
    (U : Finset V) (v : V) : ℕ := by
  classical exact (G.neighborFinset v ∩ U).card

lemma cutNeighborCount_def [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (U : Finset V) (v : V) [Fintype (G.neighborSet v)] :
    cutNeighborCount G U v = (G.neighborFinset v ∩ U).card := by
  classical
  simp only [cutNeighborCount]
  congr!

/-- In `G - U`, the degree of a vertex `v ∉ U` plus its cut-neighbor count in `U` equals its
degree in `G`. -/
theorem induce_compl_degree_add_cutNeighborCount (G : SimpleGraph V) [G.LocallyFinite]
    (U : Finset V) [(G.induce (U : Set V)ᶜ).LocallyFinite]
    (v : ↑(U : Set V)ᶜ) :
    (G.induce (U : Set V)ᶜ).degree v + cutNeighborCount G U v.1 = G.degree v.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, cutNeighborCount]
  have hpart : G.neighborFinset v.1 =
      (G.neighborFinset v.1).filter (fun u ↦ u ∉ U) ∪ (G.neighborFinset v.1 ∩ U) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hdisj : Disjoint ((G.neighborFinset v.1).filter (fun u ↦ u ∉ U))
      (G.neighborFinset v.1 ∩ U) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_filter.mp hu1).2 (Finset.mem_inter.mp hu2).2
  have hcard1 : ((G.induce (U : Set V)ᶜ).neighborFinset v).card =
      ((G.neighborFinset v.1).filter (fun u ↦ u ∉ U)).card := by
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · rw [mem_neighborFinset] at hx
      exact Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hx, x.2⟩
    · intro u hu
      obtain ⟨hadj, huU⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, huU⟩, (mem_neighborFinset (G.induce (U : Set V)ᶜ) v ⟨u, huU⟩).mpr
        ((mem_neighborFinset G v.1 u).mp hadj), rfl⟩
  rw [hcard1, ← Finset.card_union_of_disjoint hdisj, ← hpart]

/-- Exact formula for `weightChange G U` in terms of `G.degree` and `cutNeighborCount`. -/
theorem weightChange_eq_sum_vertexWeightOfDegree [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (hsub : IsSubcubic G) (U : Finset V) [Fintype ↑(U : Set V)ᶜ]
    [(G.induce (U : Set V)ᶜ).LocallyFinite] :
    weightChange G U =
      ∑ v : ↑(U : Set V)ᶜ,
        (vertexWeightOfDegree (G.degree v.1 - cutNeighborCount G U v.1) -
          vertexWeightOfDegree (G.degree v.1)) := by
  rw [weightChange_eq_sum_induce_compl G U]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hdeg := induce_compl_degree_add_cutNeighborCount G U v
  have hsubv := (isSubcubic_def G).mp hsub v.1
  have hdeg' : (G.induce (U : Set V)ᶜ).degree v = G.degree v.1 - cutNeighborCount G U v.1 := by
    omega
  simp [vertexWeight_def, hdeg']

/-- Local weight-gain table for a subcubic vertex of degree `d ≤ 3` losing `k ≤ d` edges:
always `≤ 5 * k`. -/
lemma vertexWeightOfDegree_sub_le_five_mul {d k : ℕ} (hd : d ≤ 3) (hk : k ≤ d) :
    vertexWeightOfDegree (d - k) - vertexWeightOfDegree d ≤ 5 * k := by
  interval_cases d <;> interval_cases k <;> simp

/-- If a subcubic vertex of degree `d ≤ 3` remains non-isolated (`k < d`), its weight gain is
at most `3 * k`. -/
lemma vertexWeightOfDegree_sub_le_three_mul_of_lt {d k : ℕ} (hd : d ≤ 3) (hk : k < d) :
    vertexWeightOfDegree (d - k) - vertexWeightOfDegree d ≤ 3 * k := by
  interval_cases d <;> interval_cases k <;> simp

/-- A $3$-vertex losing at most `1` edge gains at most `k` (`0` or `1`) in weight. -/
lemma vertexWeightOfDegree_sub_le_of_eq_three {k : ℕ} (hk : k ≤ 1) :
    vertexWeightOfDegree (3 - k) - vertexWeightOfDegree 3 ≤ k := by
  interval_cases k <;> simp

/-- Double-counting cut edges between `U` and `Uᶜ`. -/
theorem sum_cutNeighborCount_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (U : Finset V) [Fintype ↑(U : Set V)ᶜ] :
    ∑ v : ↑(U : Set V)ᶜ, cutNeighborCount G U v.1 =
      ∑ u ∈ U, cutNeighborCount G Uᶜ u := by
  classical
  have h1 : ∀ v : ↑(U : Set V)ᶜ,
      cutNeighborCount G U v.1 = ∑ u ∈ U, if G.Adj v.1 u then 1 else 0 := by
    intro v
    rw [cutNeighborCount_def, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext u
    simp [and_comm]
  have h2 : ∀ u ∈ U,
      cutNeighborCount G Uᶜ u = ∑ v : ↑(U : Set V)ᶜ, if G.Adj v.1 u then 1 else 0 := by
    intro u _
    rw [cutNeighborCount_def, Finset.sum_boole, Nat.cast_id]
    refine (Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_).symm
    · have hadj : G.Adj v.1 u := (Finset.mem_filter.mp hv).2
      exact Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj.symm,
        Finset.mem_compl.mpr v.2⟩
    · intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl] at hw
      exact ⟨⟨w, hw.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.1.symm⟩, rfl⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu ↦ (h2 u hu).symm

/-- Crude universal bound `weightChange G U ≤ 5 * ∑ v ∉ U, cutNeighborCount G U v`. -/
theorem weightChange_le_five_mul_sum_cutNeighborCount [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (hsub : IsSubcubic G) (U : Finset V) [Fintype ↑(U : Set V)ᶜ]
    [(G.induce (U : Set V)ᶜ).LocallyFinite] :
    weightChange G U ≤ 5 * ∑ v : ↑(U : Set V)ᶜ, cutNeighborCount G U v.1 := by
  rw [weightChange_eq_sum_vertexWeightOfDegree G hsub U, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hdeg := induce_compl_degree_add_cutNeighborCount G U v
  exact vertexWeightOfDegree_sub_le_five_mul ((isSubcubic_def G).mp hsub v.1) (by omega)

end BoundaryBounds

/-! ### 2. Minimal Counterexample and the Key Lemma -/

section MinimalCounterexample

/-- A finite simple graph `G` is a **minimal counterexample** to Theorem 1.6 if `G` is subcubic and
$C_4$-free with $w(G) < 14 i(G)$, while every subcubic $C_4$-free graph `H` on `Type` with
strictly smaller $|V(H)| + |E(H)|$ satisfies $14 i(H) \le w(H)$. -/
def IsMinimalCounterexample {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    Prop :=
  IsSubcubic G ∧ IsC4Free G ∧ graphWeight G < 14 * G.indepDominationNumber ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [H.LocallyFinite],
      IsSubcubic H → IsC4Free H →
      Fintype.card W + H.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard →
      14 * H.indepDominationNumber ≤ graphWeight H

lemma isMinimalCounterexample_def {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    IsMinimalCounterexample G ↔
      IsSubcubic G ∧ IsC4Free G ∧ graphWeight G < 14 * G.indepDominationNumber ∧
        ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [H.LocallyFinite],
          IsSubcubic H → IsC4Free H →
          Fintype.card W + H.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard →
          14 * H.indepDominationNumber ≤ graphWeight H := Iff.rfl

namespace IsMinimalCounterexample

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

lemma isSubcubic (hG : IsMinimalCounterexample G) : IsSubcubic G := hG.1
lemma isC4Free (hG : IsMinimalCounterexample G) : IsC4Free G := hG.2.1
lemma lt_fourteen_mul_indepDominationNumber (hG : IsMinimalCounterexample G) :
    graphWeight G < 14 * G.indepDominationNumber := hG.2.2.1

/-- Apply the minimal-counterexample inductive hypothesis to any universe-polymorphic finite
subcubic $C_4$-free graph `H` with strictly smaller $|V(H)| + |E(H)|$. -/
theorem ih (hG : IsMinimalCounterexample G) {W : Type*} [Fintype W]
    (H : SimpleGraph W) [H.LocallyFinite] (hsub : IsSubcubic H) (hfree : IsC4Free H)
    (hlt : Fintype.card W + H.edgeSet.ncard < Fintype.card V + G.edgeSet.ncard) :
    14 * H.indepDominationNumber ≤ graphWeight H := by
  classical
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.overFin rfl
  let iso : H ≃g H' := H.overFinIso rfl
  have hsub' : IsSubcubic H' := (isSubcubic_iff_of_iso iso).mp hsub
  have hfree' : IsC4Free H' := (isC4Free_iff_of_iso iso).mp hfree
  have hedge : H'.edgeSet.ncard = H.edgeSet.ncard := by
    have himg : Sym2.map iso '' H.edgeSet = H'.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        constructor
        · rintro ⟨e', he', heq⟩
          rw [← heq]
          induction e' using Sym2.ind with
          | _ x y =>
            simpa using iso.map_adj_iff.mpr he'
        · intro hab
          refine ⟨s(iso.symm a, iso.symm b), ?_, by simp⟩
          rw [mem_edgeSet] at hab ⊢
          exact iso.symm.map_adj_iff.mpr hab
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective iso.injective)]
  have hbound := hG.2.2.2 H' hsub' hfree' (by simpa [hedge] using hlt)
  rwa [iso.indepDominationNumber_eq, graphWeight_eq_of_iso iso]

/-- A minimal counterexample has a nonempty vertex set. -/
theorem nonempty (hG : IsMinimalCounterexample G) : Nonempty V := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  simp [indepDominationNumber_of_isEmpty] at hlt

/-- A minimal counterexample is connected. -/
theorem connected (hG : IsMinimalCounterexample G) : G.Connected := by
  classical
  have : Nonempty V := hG.nonempty
  by_contra hnotconn
  obtain ⟨v₀⟩ := hG.nonempty
  let C : Finset V := Finset.univ.filter fun v ↦ G.Reachable v₀ v
  have hv₀ : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl v₀⟩
  have hC_ne : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hCc_ne : 0 < (Finset.univ.filter fun v ↦ v ∉ C).card := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    refine hnotconn ⟨fun u v ↦ ?_⟩
    have hu : G.Reachable v₀ u :=
      (Finset.mem_filter.mp (by by_contra h; exact h0 (Finset.mem_univ u) h)).2
    have hv : G.Reachable v₀ v :=
      (Finset.mem_filter.mp (by by_contra h; exact h0 (Finset.mem_univ v) h)).2
    exact hu.symm.trans hv
  have hcut : ∀ u ∈ C, ∀ v ∉ C, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hu' : G.Reachable v₀ u := (Finset.mem_filter.mp hu).2
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.trans hadj.reachable⟩)
  have hC_lt : Fintype.card ↑(C : Set V) < Fintype.card V := by
    have hcardC : Fintype.card ↑(C : Set V) = C.card := by simp
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ C)
    have hCeq : (Finset.univ.filter fun v ↦ v ∈ C) = C := by ext; simp
    rw [hCeq, Finset.card_univ] at hsplit
    omega
  have hCc_lt : Fintype.card ↑(C : Set V)ᶜ < Fintype.card V := by
    have hcard_eq : Fintype.card ↑(C : Set V)ᶜ = (Finset.univ.filter fun v ↦ v ∉ C).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ C)
    have hCeq : (Finset.univ.filter fun v ↦ v ∈ C) = C := by ext; simp
    rw [hCeq, Finset.card_univ] at hsplit
    omega
  have hedges_le : ∀ S : Set V, (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
    intro S
    have hsub : Sym2.map Subtype.val '' (G.induce S).edgeSet ⊆ G.edgeSet := by
      rintro e ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    calc (G.induce S).edgeSet.ncard
        = (Sym2.map Subtype.val '' (G.induce S).edgeSet).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h1 := hG.ih (G.induce (C : Set V)) (hG.isSubcubic.induce _) (hG.isC4Free.induce _)
    (Nat.add_lt_add_of_lt_of_le hC_lt (hedges_le _))
  have h2 := hG.ih (G.induce (C : Set V)ᶜ) (hG.isSubcubic.induce _) (hG.isC4Free.induce _)
    (Nat.add_lt_add_of_lt_of_le hCc_lt (hedges_le _))
  have hi_split := G.indepDominationNumber_eq_induce_add_induce_compl (C : Set V) hcut
  have hw_split := graphWeight_eq_induce_add_induce_compl G C hcut
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-- A minimal counterexample has at least `5` vertices. -/
theorem five_le_card (hG : IsMinimalCounterexample G) : 5 ≤ Fintype.card V := by
  by_contra hle4
  have hbound := fourteen_mul_indepDominationNumber_le_of_card_le_four G hG.isSubcubic hG.isC4Free
    (by omega)
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-- Every vertex of a minimal counterexample has degree at least `1`. -/
theorem one_le_degree (hG : IsMinimalCounterexample G) (v : V) : 1 ≤ G.degree v := by
  have h5 := hG.five_le_card
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦
      (hall a).trans (hall b).symm
    omega
  obtain ⟨w, hwv⟩ := hex
  obtain ⟨p⟩ := hG.connected v w
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hadj _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hadj⟩

/-- A minimal counterexample has at least one vertex of degree `3`. -/
theorem exists_degree_eq_three (hG : IsMinimalCounterexample G) : ∃ v : V, G.degree v = 3 := by
  by_contra hno3
  push Not at hno3
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    have := (isSubcubic_def G).mp hG.isSubcubic v
    have := hno3 v
    omega
  have hbound := fourteen_mul_indepDominationNumber_le_of_connected_degree_le_two G hG.connected
    hdeg2 hG.five_le_card
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-- **Key Lemma** (`\begin{keylemma}`): If `S` is a nonempty independent finset in a
minimal counterexample `G`, then $w_G(N[S]) < 14 |S| + c_G(N[S])$, i.e.,
$14 |S| > w_G(N[S]) - c_G(N[S])$. -/
theorem keyLemma (hG : IsMinimalCounterexample G) [DecidableEq V] {S : Finset V} (hSne : S.Nonempty)
    (hS : G.IsIndepSet (S : Set V)) :
    setWeight G (G.finsetClosedNeighborFinset S) <
      14 * S.card + weightChange G (G.finsetClosedNeighborFinset S) := by
  classical
  set U : Finset V := G.finsetClosedNeighborFinset S
  have hU_coe : (U : Set V) = G.setClosedNeighborSet (S : Set V) :=
    G.coe_finsetClosedNeighborFinset S
  obtain ⟨s₀, hs₀⟩ := hSne
  have hs₀U : s₀ ∈ U :=
    (G.mem_finsetClosedNeighborFinset S s₀).mpr (Or.inl hs₀)
  have hUc_lt : Fintype.card ↑(U : Set V)ᶜ < Fintype.card V := by
    have hcard_eq : Fintype.card ↑(U : Set V)ᶜ = (Finset.univ.filter fun v ↦ v ∉ U).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ v ∈ U)
    have hUeq : (Finset.univ.filter fun v ↦ v ∈ U) = U := by ext; simp
    have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨s₀, hs₀U⟩
    rw [hUeq, Finset.card_univ] at hsplit
    omega
  have hedges_le : (G.induce (U : Set V)ᶜ).edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hsub : Sym2.map Subtype.val '' (G.induce (U : Set V)ᶜ).edgeSet ⊆ G.edgeSet := by
      rintro e ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    calc (G.induce (U : Set V)ᶜ).edgeSet.ncard
        = (Sym2.map Subtype.val '' (G.induce (U : Set V)ᶜ).edgeSet).ncard :=
          (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
      _ ≤ G.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hih := hG.ih (G.induce (U : Set V)ᶜ) (hG.isSubcubic.induce _) (hG.isC4Free.induce _)
    (Nat.add_lt_add_of_lt_of_le hUc_lt hedges_le)
  have hids_le : G.indepDominationNumber ≤
      S.card + (G.induce (U : Set V)ᶜ).indepDominationNumber := by
    have h1 := G.indepDominationNumber_le_add_induce_compl_setClosedNeighborSet hS
    have h2 : (G.induce (U : Set V)ᶜ).indepDominationNumber =
        (G.induce (G.setClosedNeighborSet (S : Set V))ᶜ).indepDominationNumber := by
      refine Iso.indepDominationNumber_eq ?_
      refine
        { toEquiv := Equiv.subtypeEquivRight fun v ↦ by simp [hU_coe]
          map_rel_iff' := Iff.rfl }
    omega
  have hcons := graphWeight_induce_compl_add_setWeight G hG.isSubcubic U
  have hlt := hG.lt_fourteen_mul_indepDominationNumber
  omega

/-- Singleton specialization of the Key Lemma: for any vertex `v`,
$w_G(N[v]) < 14 + c_G(N[v])$. -/
theorem keyLemma_singleton (hG : IsMinimalCounterexample G) [DecidableEq V] (v : V) :
    setWeight G (G.closedNeighborFinset v) < 14 + weightChange G (G.closedNeighborFinset v) := by
  have h := hG.keyLemma (S := {v}) (Finset.singleton_nonempty v) (by simp [IsIndepSet])
  simpa [G.finsetClosedNeighborFinset_singleton v] using h

end IsMinimalCounterexample

end MinimalCounterexample

end Papers.arxiv_2112_11720
