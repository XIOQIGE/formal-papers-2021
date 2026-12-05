module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2111_13342.MultipartiteInequality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Papers.arxiv_2111_13342.Smoothing

/-!
# General $k$-Coloring Lower Bound for Monochromatic Components

Formalization under standard Lean axioms of Theorem `thm:colorlb` from Sammy Luo,
*On connected components with many edges* (`main.tex`, lines 124–127
and 259–338), together with a reusable partial-coloring smoothing reduction supporting both
`thm:colorlb` (`d = 0`) and `thm:trailsweak` (`d ≤ k * (n - 1)` deleted edges).

## Main declarations

- `exists_max_component_edgeSet_ncard`, `partialColoring_smoothing_reduction`,
  `partialColoring_smoothing_reduction_edgeFinset`: reusable smoothing reduction for `K`-families of
  pairwise disjoint simple graphs covering at least `choose n 2 - d` edges of `K_n`.
- `smoothingQuad_le_of_le_sqrt`, `inv_quad_lt_of_smoothing_bound`: antitonicity of `Q(x)` and the
  `δ`-substitution inequality `1 / (k ^ 2 - k + 5 / 4) < z`.
- `exists_monochromatic_component_ncard_ge_inv_quad`,
  `exists_monochromatic_component_ge_inv_quad`, `inv_quad_le_maxMonoCompEdges`: general `k ≥ 2`
  lower bound `M(n, k) ≥ choose n 2 / (k ^ 2 - k + 5 / 4)`.
- `generalColoringLowerBound_nonvacuous_witness`: explicit finite witness on `K_4` (`k = 2`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`, Section 1 lines
124–127 and Section 3.1 lines 256–338):
- `` (lines 124–127, 259–338):
  `exists_monochromatic_component_ncard_ge_inv_quad`,
  `exists_monochromatic_component_ge_inv_quad`,
  `inv_quad_le_maxMonoCompEdges`.
- Partial-coloring smoothing reduction (``, ``, lines
  260–317): `partialColoring_smoothing_reduction`, `partialColoring_smoothing_reduction_edgeFinset`,
  `smoothingQuad_le_of_le_sqrt`, `inv_quad_lt_of_smoothing_bound`.

## Formalization Notes

None (within the contradiction branch `z < 1 / (k ^ 2 - k + 5 / 4)` of ``, all
three parameter bounds `z ≤ x`, `x ≤ √z`, and `x / z ≤ m` required by the repaired smoothing lemma
hold automatically, so `` holds with zero extra hypotheses).
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph
open scoped Papers.arxiv_2111_13342

section Helpers

private lemma two_mul_choose_two_cast (a : ℕ) :
    2 * (Nat.choose a 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | a
  · simp
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose (a + 1) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one,
      Nat.sub_zero, Nat.factorial_two, Nat.add_sub_cancel] at hdesc
    have hreal : (2 * Nat.choose (a + 1) 2 : ℝ) = (a * (a + 1) : ℝ) := by exact_mod_cast hdesc.symm
    push_cast at hreal ⊢; linarith

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_component_le_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : c.toSimpleGraph.edgeSet.ncard ≤ G.edgeSet.ncard := by
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← G.sum_connectedComponent_ncard_edgeSet]
  exact Finset.single_le_sum (f := fun c' : G.ConnectedComponent ↦ c'.toSimpleGraph.edgeSet.ncard)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)

private lemma card_edgeFinset_le_ncard_of_map {V W : Type*} [Finite W] {F : Finset (Sym2 V)}
    {G' : SimpleGraph W} {ι : W → V} (hι : Function.Injective ι)
    (hsub : (F : Set (Sym2 V)) ⊆ Sym2.map ι '' G'.edgeSet) : #F ≤ G'.edgeSet.ncard := by
  calc #F = (F : Set (Sym2 V)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (Sym2.map ι '' G'.edgeSet).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = G'.edgeSet.ncard := Set.ncard_image_of_injective _ (Sym2.map.injective hι)

private lemma ncard_connectedComponent_le_map_of_injective {V₁ V₂ : Type*} [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ →g G₂) (hφ : Function.Injective φ)
    (c₁ : G₁.ConnectedComponent) :
    c₁.toSimpleGraph.edgeSet.ncard ≤ (c₁.map φ).toSimpleGraph.edgeSet.ncard := by
  let f : c₁.toSimpleGraph →g (c₁.map φ).toSimpleGraph :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨φ w, by
        change φ w ∈ (c₁.map φ).supp
        rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff c₁ w).mp hw,
          ConnectedComponent.map_mk]⟩
      map_rel' := fun hadj ↦ φ.map_adj hadj }
  have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (hφ (congrArg (fun p : (c₁.map φ) ↦ (p : V₂)) h))
  have himg : Sym2.map f '' c₁.toSimpleGraph.edgeSet ⊆ (c₁.map φ).toSimpleGraph.edgeSet := by
    rintro e ⟨e', he', rfl⟩; induction e' using Sym2.ind with | _ a b => exact f.map_adj he'
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]
  exact Set.ncard_le_ncard himg (Set.toFinite _)

private lemma sum_ncard_supp_eq {V : Type*} [Fintype V] {H₀ : SimpleGraph V} {m : ℕ}
    (R : Fin m ≃ H₀.ConnectedComponent) : ∑ i : Fin m, (R i).supp.ncard = Fintype.card V := by
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  rw [Equiv.sum_comp R (fun c : H₀.ConnectedComponent ↦ c.supp.ncard),
    H₀.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]

private lemma sum_ncard_supp_div_eq_one {V : Type*} [Fintype V] [Nonempty V]
    {H₀ : SimpleGraph V} {m : ℕ} (R : Fin m ≃ H₀.ConnectedComponent) :
    ∑ i : Fin m, ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ) = 1 := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal : ∑ i : Fin m, ((R i).supp.ncard : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast sum_ncard_supp_eq R
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hreal]; exact mul_inv_cancel₀ hn_pos.ne'

/-- Every finite family `H : K → SimpleGraph V` (on nonempty finite `V` and `K`) attains its
maximum connected-component edge count `M`. -/
theorem exists_max_component_edgeSet_ncard {V K : Type*} [Finite V] [Nonempty V]
    [Finite K] [Nonempty K] (H : K → SimpleGraph V) :
    ∃ M : ℕ,
      (∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M) ∧
      ∃ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard = M := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : ∀ a : K, Fintype (H a).ConnectedComponent := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (Σ a : K, (H a).ConnectedComponent) := Sigma.instFintype
  have hne : (Finset.univ : Finset (Σ a : K, (H a).ConnectedComponent)).Nonempty :=
    ⟨⟨Classical.arbitrary K, (H (Classical.arbitrary K)).connectedComponentMk
      (Classical.arbitrary V)⟩, Finset.mem_univ _⟩
  obtain ⟨⟨a₀, c₀⟩, _, hmax⟩ := Finset.univ.exists_max_image
    (fun p : Σ a : K, (H a).ConnectedComponent ↦ p.2.toSimpleGraph.edgeSet.ncard) hne
  exact ⟨c₀.toSimpleGraph.edgeSet.ncard, fun a c ↦ hmax ⟨a, c⟩ (Finset.mem_univ _), a₀, c₀, rfl⟩

private noncomputable def compComplementGraph {V : Type*} (H₀ : SimpleGraph V) :
    SimpleGraph V where
  Adj u v := H₀.connectedComponentMk u ≠ H₀.connectedComponentMk v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private lemma compComplementGraph_isCompleteMultipartite {V : Type*} (H₀ : SimpleGraph V) :
    (compComplementGraph H₀).IsCompleteMultipartite :=
  ⟨fun _ _ _ huv hvw ↦ by
    simp only [compComplementGraph, not_not] at huv hvw ⊢; exact huv.trans hvw⟩

private lemma compComplementGraph_edge_sum {V : Type*} [Fintype V] (H₀ : SimpleGraph V)
    [Fintype H₀.ConnectedComponent] :
    (compComplementGraph H₀).edgeSet.ncard +
        ∑ c : H₀.ConnectedComponent, Nat.choose c.supp.ncard 2 =
      Nat.choose (Fintype.card V) 2 := by
  classical
  let G := compComplementGraph H₀
  let E_c : H₀.ConnectedComponent → Finset (Sym2 V) := fun c ↦
    (⊤ : SimpleGraph c).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hE_card : ∀ c : H₀.ConnectedComponent, #(E_c c) = Nat.choose c.supp.ncard 2 := fun c ↦ by
    rw [Finset.card_map, card_edgeFinset_top_eq_card_choose_two, c.ncard_supp,
      Nat.card_eq_fintype_card]
  have mem_Ec : ∀ {c : H₀.ConnectedComponent} {u w : V},
      s(u, w) ∈ E_c c ↔ u ≠ w ∧ u ∈ c.supp ∧ w ∈ c.supp := fun {c u w} ↦ by
    simp only [E_c, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset]
    refine ⟨?_, fun ⟨hne, hu, hw⟩ ↦ ⟨s(⟨u, hu⟩, ⟨w, hw⟩), ?_, rfl⟩⟩
    · rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, top_adj] at he'; simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h ↦ he' (Subtype.ext h), a.2, b.2⟩
      · exact ⟨fun h ↦ he' (Subtype.ext h.symm), b.2, a.2⟩
    · rw [mem_edgeSet, top_adj]; exact fun h ↦ hne (congrArg Subtype.val h)
  have hpair : Set.PairwiseDisjoint (Finset.univ : Finset H₀.ConnectedComponent) E_c := by
    intro c₁ _ c₂ _ hne; change Disjoint (E_c c₁) (E_c c₂); rw [Finset.disjoint_left]
    intro e he₁ he₂; induction e using Sym2.ind with | _ u w =>
    rw [mem_Ec] at he₁ he₂
    exact hne (((ConnectedComponent.mem_supp_iff _ _).mp he₁.2.1).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp he₂.2.1))
  have hdisj_G : Disjoint G.edgeFinset (Finset.univ.biUnion E_c) := by
    rw [Finset.disjoint_left]; intro e heG heU; induction e using Sym2.ind with | _ u w =>
    rw [mem_edgeFinset, mem_edgeSet] at heG; simp only [Finset.mem_biUnion, Finset.mem_univ,
      true_and, mem_Ec, ConnectedComponent.mem_supp_iff] at heU
    rcases heU with ⟨c, _, hc1, hc2⟩; exact heG (hc1.trans hc2.symm)
  have hunion : G.edgeFinset ∪ Finset.univ.biUnion E_c = (⊤ : SimpleGraph V).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u w =>
    simp only [mem_union, mem_edgeFinset, mem_edgeSet, top_adj, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_Ec, ConnectedComponent.mem_supp_iff]
    refine ⟨fun h ↦ h.elim (fun hne heq ↦ hne (congrArg H₀.connectedComponentMk heq))
      fun ⟨_, hne, _⟩ ↦ hne, fun hne ↦ ?_⟩
    by_cases hcomp : H₀.connectedComponentMk u = H₀.connectedComponentMk w
    · exact Or.inr ⟨H₀.connectedComponentMk u, hne, rfl, hcomp.symm⟩
    · exact Or.inl hcomp
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj_G, Finset.card_biUnion hpair,
    ← ncard_edgeSet_eq_card_edgeFinset G, card_edgeFinset_top_eq_card_choose_two] at hcard
  simpa only [hE_card] using hcard

private lemma ncard_edgeSet_le_induce_add_prefix {V : Type*} [Finite V]
    {H₀ : SimpleGraph V} {m j : ℕ} (R : Fin m ≃ H₀.ConnectedComponent)
    (M : ℕ) (hM : ∀ c : H₀.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard ≤ M) :
    let S_j : Set V := {v : V | j ≤ (R.symm (H₀.connectedComponentMk v)).1}
    H₀.edgeSet.ncard ≤ (H₀.induce S_j).edgeSet.ncard + j * M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro S_j
  let E_tail : Finset (Sym2 V) := H₀.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S_j
  let E_pref : Fin m → Finset (Sym2 V) := fun i ↦
    H₀.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (R i).supp
  have hcover : H₀.edgeFinset ⊆
      E_tail ∪ (Finset.univ.filter fun i : Fin m ↦ i.1 < j).biUnion E_pref := by
    intro e he; induction e using Sym2.ind with | _ u w =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    have huw := ConnectedComponent.connectedComponentMk_eq_of_adj he
    let i := R.symm (H₀.connectedComponentMk u)
    have hRi_u : H₀.connectedComponentMk u = R i := (R.apply_symm_apply _).symm
    have hRi_w : H₀.connectedComponentMk w = R i := huw.symm.trans hRi_u
    by_cases hij : i.1 < j
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, by simp [hij], ?_⟩)
      simp only [E_pref, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
        ConnectedComponent.mem_supp_iff]
      exact ⟨he, fun v hv ↦ hv.elim (fun h ↦ h ▸ hRi_u) (fun h ↦ h ▸ hRi_w)⟩
    · refine Finset.mem_union_left _ ?_
      simp only [E_tail, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, S_j,
        Set.mem_ofPred_eq]
      refine ⟨he, fun v hv ↦ ?_⟩
      rcases hv with rfl | rfl
      · change j ≤ i.1; omega
      · rw [← huw]; change j ≤ i.1; omega
  have hE_tail_le : #E_tail ≤ (H₀.induce S_j).edgeSet.ncard := by
    refine card_edgeFinset_le_ncard_of_map Subtype.val_injective fun e he ↦ ?_
    induction e using Sym2.ind with | _ u w =>
    simp only [E_tail, mem_coe, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he
    exact ⟨s(⟨u, he.2 u (Or.inl rfl)⟩, ⟨w, he.2 w (Or.inr rfl)⟩), he.1, rfl⟩
  have hE_pref_le : ∀ i : Fin m, #(E_pref i) ≤ M := fun i ↦ by
    refine (card_edgeFinset_le_ncard_of_map Subtype.val_injective fun e he ↦ ?_).trans (hM (R i))
    induction e using Sym2.ind with | _ u w =>
    simp only [E_pref, mem_coe, mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at he
    exact ⟨s(⟨u, he.2 u (Or.inl rfl)⟩, ⟨w, he.2 w (Or.inr rfl)⟩), he.1, rfl⟩
  have hcard_idx : #{i : Fin m | i.1 < j} ≤ j := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ.filter fun i : Fin m ↦ i.1 < j)
      (t := Finset.range j) Fin.val
      (fun i hi ↦ by simp only [mem_coe, mem_filter, mem_univ, true_and] at hi; simp [hi])
      (fun _ _ _ _ h ↦ Fin.ext h)
  calc H₀.edgeSet.ncard = #H₀.edgeFinset := ncard_edgeSet_eq_card_edgeFinset H₀
    _ ≤ #E_tail + #((Finset.univ.filter fun i : Fin m ↦ i.1 < j).biUnion E_pref) :=
        (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    _ ≤ (H₀.induce S_j).edgeSet.ncard + #{i : Fin m | i.1 < j} * M :=
        Nat.add_le_add hE_tail_le (Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun i _ ↦ hE_pref_le i).trans (by simp [Finset.sum_const])))
    _ ≤ (H₀.induce S_j).edgeSet.ncard + j * M :=
        Nat.add_le_add_left (Nat.mul_le_mul_right M hcard_idx) _

private lemma card_tail_components_eq {V : Type*} [Fintype V]
    {H₀ : SimpleGraph V} {m : ℕ} (R : Fin m ≃ H₀.ConnectedComponent) (j : ℕ) :
    let S_j : Set V := {v : V | j ≤ (R.symm (H₀.connectedComponentMk v)).1}
    S_j.ncard + ∑ i : Fin m with i.1 < j, (R i).supp.ncard = Fintype.card V := by
  classical
  intro S_j
  let _ : Fintype S_j := Fintype.ofFinite _
  let φ : S_j ≃ Σ i : {i : Fin m // j ≤ i.1}, (R i.1).supp :=
    { toFun := fun ⟨v, hv⟩ ↦
        ⟨⟨R.symm (H₀.connectedComponentMk v), hv⟩, ⟨v, by simp [ConnectedComponent.mem_supp_iff]⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨v, hv⟩⟩ ↦ ⟨v, by
        simp only [S_j, Set.mem_ofPred_eq]
        rwa [(ConnectedComponent.mem_supp_iff _ _).mp hv, R.symm_apply_apply]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨i, _⟩, ⟨v, hv⟩⟩ ↦ by
        have hcomp : R.symm (H₀.connectedComponentMk v) = i := by
          rw [(ConnectedComponent.mem_supp_iff _ _).mp hv, R.symm_apply_apply]
        cases hcomp; rfl }
  have hS_sum : S_j.ncard = ∑ i : Fin m with j ≤ i.1, (R i).supp.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr φ, Fintype.card_sigma,
      ← Finset.sum_subtype (Finset.univ.filter fun i : Fin m ↦ j ≤ i.1) (by simp)
        (fun i ↦ Fintype.card (R i).supp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases nonempty_fintype (R i).supp; rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  have hpart : (∑ i : Fin m with j ≤ i.1, (R i).supp.ncard) +
      (∑ i : Fin m with i.1 < j, (R i).supp.ncard) = ∑ i : Fin m, (R i).supp.ncard := by
    rw [add_comm, show (Finset.univ.filter fun i : Fin m ↦ j ≤ i.1) =
        Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < j by ext i; simp [not_lt]]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.1 < j) _
  rw [hS_sum, hpart, sum_ncard_supp_eq R]

private lemma exists_diff_color_subgraph_bound {V K : Type*} [Fintype V] [Fintype K]
    (hk : 2 ≤ Fintype.card K) (H : K → SimpleGraph V)
    (hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b)) (k₀ : K) (d : ℕ)
    (hd : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, (H a).edgeSet.ncard) :
    let G := compComplementGraph (H k₀)
    ∃ a₁ : K, a₁ ≠ k₀ ∧
      (G.edgeSet.ncard : ℝ) - (d : ℝ) ≤
        ((Fintype.card K : ℝ) - 1) * ((H a₁ ⊓ G).edgeSet.ncard : ℝ) := by
  classical
  intro G
  let U : Finset (Sym2 V) := Finset.univ.biUnion fun a : K ↦ (H a).edgeFinset
  have hU_sub : U ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he ↦ by
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset] at he ⊢
    rcases he with ⟨a, ha⟩; exact edgeSet_mono (le_top : H a ≤ ⊤) ha
  have hsdiff_card : #((⊤ : SimpleGraph V).edgeFinset \ U) ≤ d := by
    have hU_card : #U = ∑ a : K, (H a).edgeSet.ncard := by
      rw [Finset.card_biUnion fun a _ b _ hab ↦ disjoint_edgeFinset.mpr (hdisj hab)]
      exact Finset.sum_congr rfl fun a _ ↦ (ncard_edgeSet_eq_card_edgeFinset (H a)).symm
    rw [Finset.card_sdiff_of_subset hU_sub, card_edgeFinset_top_eq_card_choose_two, hU_card]; omega
  have hcover : G.edgeFinset ⊆
      ((Finset.univ.erase k₀).biUnion fun a ↦ (H a ⊓ G).edgeFinset) ∪
        ((⊤ : SimpleGraph V).edgeFinset \ U) := by
    intro e heG; induction e using Sym2.ind with | _ u w =>
    by_cases heU : s(u, w) ∈ U
    · simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset] at heU
      rcases heU with ⟨a, ha⟩
      have hne : a ≠ k₀ := by
        rintro rfl; rw [mem_edgeFinset, mem_edgeSet] at heG
        exact heG (ConnectedComponent.connectedComponentMk_eq_of_adj ha)
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨hne,
        Finset.mem_univ _⟩, ?_⟩)
      rw [mem_edgeFinset, mem_edgeSet] at heG ⊢; exact ⟨ha, heG⟩
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, heU⟩)
      rw [mem_edgeFinset, mem_edgeSet] at heG ⊢; exact heG.ne
  have hne_erase : (Finset.univ.erase k₀).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]; omega
  obtain ⟨a₁, ha₁_mem, ha₁_max⟩ := Finset.exists_max_image (Finset.univ.erase k₀)
    (fun a ↦ (H a ⊓ G).edgeSet.ncard) hne_erase
  have hG_nat : G.edgeSet.ncard ≤ (Fintype.card K - 1) * (H a₁ ⊓ G).edgeSet.ncard + d := by
    calc G.edgeSet.ncard = #G.edgeFinset := ncard_edgeSet_eq_card_edgeFinset G
      _ ≤ #((Finset.univ.erase k₀).biUnion fun a ↦ (H a ⊓ G).edgeFinset) +
            #((⊤ : SimpleGraph V).edgeFinset \ U) :=
          (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      _ ≤ (∑ a ∈ Finset.univ.erase k₀, (H a ⊓ G).edgeSet.ncard) + d := by
          rw [← Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ.erase k₀) ↦
            show #(H a ⊓ G).edgeFinset = (H a ⊓ G).edgeSet.ncard by
              rw [edgeFinset_card, Set.fintypeCard_eq_ncard]]
          exact Nat.add_le_add Finset.card_biUnion_le hsdiff_card
      _ ≤ (Fintype.card K - 1) * (H a₁ ⊓ G).edgeSet.ncard + d := by
          refine Nat.add_le_add_right ((Finset.sum_le_sum fun a ha ↦ ha₁_max a ha).trans ?_) d
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
            smul_eq_mul]
  have hG_real : (G.edgeSet.ncard : ℝ) ≤
      ((Fintype.card K : ℝ) - 1) * ((H a₁ ⊓ G).edgeSet.ncard : ℝ) + (d : ℝ) := by
    rw [← show ((Fintype.card K - 1 : ℕ) : ℝ) = (Fintype.card K : ℝ) - 1 by
      rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast hG_nat
  exact ⟨a₁, (Finset.mem_erase.mp ha₁_mem).1, by linarith⟩

private lemma prefix_sum_bound_of_component {V : Type*} [Fintype V]
    {H₀ : SimpleGraph V} {m : ℕ} (R : Fin m ≃ H₀.ConnectedComponent)
    {M : ℕ} (hM_pos : 0 < M) (hM : ∀ c : H₀.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard ≤ M)
    (hx_sq : ((H₀.edgeSet.ncard : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ)) ^ 2 ≤
      (M : ℝ) / (Nat.choose (Fintype.card V) 2 : ℝ))
    (hn : 2 ≤ Fintype.card V) {j : ℕ} (hjm : j < m) :
    let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
    let x : ℝ := (H₀.edgeSet.ncard : ℝ) / N
    let z : ℝ := (M : ℝ) / N
    (∑ i : Fin m with i.1 < j, ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)) ≤
      1 - x / Real.sqrt z + (j : ℝ) * Real.sqrt z := by
  classical
  intro N x z
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_pos : 0 < z := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hsqrt_z_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
  have hx_le_sqrt : x ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hx_sq
  have hjz : (j : ℝ) * Real.sqrt z = ((j : ℝ) * z) / Real.sqrt z := by
    calc (j : ℝ) * Real.sqrt z = (j : ℝ) * (Real.sqrt z * Real.sqrt z) / Real.sqrt z := by
          field_simp [hsqrt_z_pos.ne']
      _ = ((j : ℝ) * z) / Real.sqrt z := by rw [Real.mul_self_sqrt hz_pos.le]
  by_cases hxj : x - (j : ℝ) * z ≤ 0
  · have hsum_le_one :
        (∑ i : Fin m with i.1 < j, ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)) ≤ 1 := by
      rw [← sum_ncard_supp_div_eq_one R]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity
    have : (x - (j : ℝ) * z) / Real.sqrt z ≤ 0 := div_nonpos_of_nonpos_of_nonneg hxj hsqrt_z_pos.le
    rw [hjz]; linarith [show x / Real.sqrt z - ((j : ℝ) * z) / Real.sqrt z =
      (x - (j : ℝ) * z) / Real.sqrt z by ring]
  · have hxj_pos : 0 < x - (j : ℝ) * z := lt_of_not_ge hxj
    let S_j : Set V := {w : V | j ≤ (R.symm (H₀.connectedComponentMk w)).1}
    have hSj_ne : S_j.Nonempty := by
      obtain ⟨w, hw⟩ := (R ⟨j, hjm⟩).nonempty_supp
      refine ⟨w, ?_⟩; simp only [S_j, Set.mem_ofPred_eq]
      rw [(ConnectedComponent.mem_supp_iff _ _).mp hw, R.symm_apply_apply]
    let _ : Nonempty S_j := hSj_ne.to_subtype
    let _ : Fintype S_j := Fintype.ofFinite _
    have hSj_sum := card_tail_components_eq R j; dsimp only at hSj_sum
    have hSj_card_eq : Fintype.card S_j = S_j.ncard := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    let H_j : SimpleGraph S_j := H₀.induce S_j
    obtain ⟨c', hc'⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
      (IsCompleteMultipartite.top (α := S_j)) (le_top : H_j ≤ ⊤)
    rw [← ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_toSimpleGraph_eq_ncard,
      card_edgeFinset_top_eq_card_choose_two] at hc'
    have hc'_le_M : c'.toSimpleGraph.edgeSet.ncard ≤ M :=
      (ncard_connectedComponent_le_map_of_injective
        ((Embedding.induce S_j).toHom : H_j →g H₀) Subtype.val_injective c').trans (hM _)
    have hHj_lb_real : (H₀.edgeSet.ncard : ℝ) - (j : ℝ) * (M : ℝ) ≤ (H_j.edgeSet.ncard : ℝ) := by
      have hcast : (H₀.edgeSet.ncard : ℝ) ≤ (H_j.edgeSet.ncard : ℝ) + (j : ℝ) * (M : ℝ) := by
        exact_mod_cast ncard_edgeSet_le_induce_add_prefix R M hM
      linarith
    let u : ℝ := (x - (j : ℝ) * z) / Real.sqrt z
    have hu_pos : 0 < u := div_pos hxj_pos hsqrt_z_pos
    have hu_le_one : u ≤ 1 :=
      (div_le_div_of_nonneg_right (by nlinarith [hz_pos]) hsqrt_z_pos.le).trans
        ((div_le_one hsqrt_z_pos).mpr hx_le_sqrt)
    have hsq_step : (u * Real.sqrt z * N) ^ 2 ≤
        (M : ℝ) * (Nat.choose (Fintype.card S_j) 2 : ℝ) := by
      have h1 : u * Real.sqrt z * N = (H₀.edgeSet.ncard : ℝ) - (j : ℝ) * (M : ℝ) := by
        dsimp only [u, x, z]; field_simp [hsqrt_z_pos.ne', hN_pos.ne']
      have hpos_lhs : 0 < (H₀.edgeSet.ncard : ℝ) - (j : ℝ) * (M : ℝ) := by
        rw [← h1]; exact mul_pos (mul_pos hu_pos hsqrt_z_pos) hN_pos
      have h3 : (H_j.edgeSet.ncard : ℝ) ^ 2 ≤ (M : ℝ) * (Nat.choose (Fintype.card S_j) 2 : ℝ) := by
        exact_mod_cast hc'.trans (Nat.mul_le_mul_right _ hc'_le_M)
      rw [h1]; exact (pow_le_pow_left₀ hpos_lhs.le hHj_lb_real 2).trans h3
    have hmul_two : (M : ℝ) * (u ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
        (M : ℝ) * ((Fintype.card S_j : ℝ) * ((Fintype.card S_j : ℝ) - 1)) := by
      have hLHS : 2 * (u * Real.sqrt z * N) ^ 2 =
          (M : ℝ) * (u ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
        calc 2 * (u * Real.sqrt z * N) ^ 2 = u ^ 2 * (Real.sqrt z) ^ 2 * N * (2 * N) := by ring
          _ = u ^ 2 * (z * N) * (2 * N) := by rw [Real.sq_sqrt hz_pos.le]; ring
          _ = (M : ℝ) * (u ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
              rw [div_mul_cancel₀ (M : ℝ) hN_pos.ne', two_mul_choose_two_cast]; ring
      rw [← hLHS, ← two_mul_choose_two_cast]; linarith
    have hquad := le_of_mul_le_mul_left hmul_two (Nat.cast_pos.mpr hM_pos)
    have hu_quad : (u * (Fintype.card V : ℝ)) * (u * (Fintype.card V : ℝ) - 1) ≤
        u ^ 2 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      nlinarith [hn_pos]
    have hSJ_ge1 : (1 : ℝ) ≤ (Fintype.card S_j : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 1 ≤ Fintype.card S_j)
    have hu_le_Sj : u * (Fintype.card V : ℝ) ≤ (Fintype.card S_j : ℝ) := by
      by_contra! hlt
      have hlt' : (Fintype.card S_j : ℝ) * ((Fintype.card S_j : ℝ) - 1) <
          (u * (Fintype.card V : ℝ)) * (u * (Fintype.card V : ℝ) - 1) := by nlinarith
      linarith
    have hpref_sum :
        (∑ i : Fin m with i.1 < j, ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)) =
          1 - (Fintype.card S_j : ℝ) / (Fintype.card V : ℝ) := by
      have hreal_sum : (Fintype.card S_j : ℝ) +
          ∑ i : Fin m with i.1 < j, ((R i).supp.ncard : ℝ) = (Fintype.card V : ℝ) := by
        rw [hSj_card_eq]; exact_mod_cast hSj_sum
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; field_simp [hn_pos.ne']; linarith
    have hu_div : u ≤ (Fintype.card S_j : ℝ) / (Fintype.card V : ℝ) :=
      (le_div_iff₀ hn_pos).mpr hu_le_Sj
    rw [hjz]
    linarith [show u = x / Real.sqrt z - ((j : ℝ) * z) / Real.sqrt z by dsimp only [u]; ring]

private lemma smoothing_bound_of_sum_sq_le {V K : Type*} [Fintype V] [Fintype K]
    (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ Fintype.card K)
    (H : K → SimpleGraph V) (hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b))
    (k₀ : K) (d M : ℕ)
    (hd : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, (H a).edgeSet.ncard)
    (hM_pos : 0 < M)
    (hM_le : ∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    {m : ℕ} (R : Fin m ≃ (H k₀).ConnectedComponent)
    {Q : ℝ} (hQ_sum : ∑ i : Fin m, (((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)) ^ 2 ≤ Q) :
    let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
    1 - ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) / N) ≤ Q + 2 * (d : ℝ) / N := by
  classical
  intro N
  let H₀ := H k₀
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hQ : 1 ≤ Q
  · have : 0 ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) / N) := by positivity
    have : 0 ≤ 2 * (d : ℝ) / N := by positivity
    linarith
  · have hQ_lt : Q < 1 := lt_of_not_ge hQ
    let G : SimpleGraph V := compComplementGraph H₀
    let v : Fin m → ℝ := fun i ↦ ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)
    have hG_sum : G.edgeSet.ncard + ∑ i : Fin m, Nat.choose (R i).supp.ncard 2 =
        Nat.choose (Fintype.card V) 2 := by
      have hcomp := compComplementGraph_edge_sum H₀
      rwa [← Equiv.sum_comp R (fun c : H₀.ConnectedComponent ↦ Nat.choose c.supp.ncard 2)] at hcomp
    have h2N : 2 * N = (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) := by
      dsimp only [N]; rw [two_mul_choose_two_cast]; ring
    have hG_real_eq : 2 * (G.edgeSet.ncard : ℝ) =
        (Fintype.card V : ℝ) ^ 2 * (1 - ∑ i : Fin m, v i ^ 2) := by
      have hcast : 2 * (G.edgeSet.ncard : ℝ) +
          ∑ i : Fin m, 2 * (Nat.choose (R i).supp.ncard 2 : ℝ) = 2 * N := by
        dsimp only [N]
        exact_mod_cast show 2 * G.edgeSet.ncard + ∑ i : Fin m, 2 * Nat.choose (R i).supp.ncard 2 =
          2 * Nat.choose (Fintype.card V) 2 by rw [← Finset.mul_sum, ← mul_add, hG_sum]
      have hsum_choose : ∑ i : Fin m, 2 * (Nat.choose (R i).supp.ncard 2 : ℝ) =
          (Fintype.card V : ℝ) ^ 2 * (∑ i : Fin m, v i ^ 2) - (Fintype.card V : ℝ) := by
        simp_rw [two_mul_choose_two_cast, mul_sub_one, Finset.sum_sub_distrib]
        have hsum_n : ∑ i : Fin m, ((R i).supp.ncard : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast sum_ncard_supp_eq R
        have hsum_sq : ∑ i : Fin m, ((R i).supp.ncard : ℝ) ^ 2 =
            (Fintype.card V : ℝ) ^ 2 * ∑ i : Fin m, v i ^ 2 := by
          dsimp only [v]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hn_pos.ne']
        simp_rw [← sq]; rw [hsum_sq, hsum_n]
      linarith
    have hG_lb : N * (1 - Q) ≤ (G.edgeSet.ncard : ℝ) := by
      have h1Q : 0 < 1 - Q := sub_pos.mpr hQ_lt
      have h2G : 2 * N * (1 - Q) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
        calc 2 * N * (1 - Q) = ((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ)) * (1 - Q) := by
              rw [h2N]
          _ ≤ (Fintype.card V : ℝ) ^ 2 * (1 - Q) := by nlinarith [hn_pos, h1Q]
          _ ≤ (Fintype.card V : ℝ) ^ 2 * (1 - ∑ i : Fin m, v i ^ 2) := by
              nlinarith [sq_nonneg (Fintype.card V : ℝ), hQ_sum]
          _ = 2 * (G.edgeSet.ncard : ℝ) := hG_real_eq.symm
      linarith
    have hG_pos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
      lt_of_lt_of_le (mul_pos hN_pos (sub_pos.mpr hQ_lt)) hG_lb
    obtain ⟨a₁, _, ha₁⟩ := exists_diff_color_subgraph_bound hk H hdisj k₀ d hd
    change (G.edgeSet.ncard : ℝ) - (d : ℝ) ≤
      ((Fintype.card K : ℝ) - 1) * ((H a₁ ⊓ G).edgeSet.ncard : ℝ) at ha₁
    have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨c', hc'⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
      (compComplementGraph_isCompleteMultipartite H₀) (inf_le_right : H a₁ ⊓ G ≤ G)
    rw [← ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_toSimpleGraph_eq_ncard,
      ← ncard_edgeSet_eq_card_edgeFinset] at hc'
    have hc'_le_M : c'.toSimpleGraph.edgeSet.ncard ≤ M :=
      (ncard_connectedComponent_le_map_of_injective
        (Hom.ofLE (inf_le_left : H a₁ ⊓ G ≤ H a₁)) Function.injective_id c').trans (hM_le a₁ _)
    have hHa₁_sq : ((H a₁ ⊓ G).edgeSet.ncard : ℝ) ^ 2 ≤ (M : ℝ) * (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast hc'.trans (Nat.mul_le_mul_right _ hc'_le_M)
    have h1Q : 1 - Q ≤ (G.edgeSet.ncard : ℝ) / N := (le_div_iff₀ hN_pos).mpr (by linarith)
    by_cases hGd : (G.edgeSet.ncard : ℝ) ≤ 2 * (d : ℝ)
    · have h0 : (G.edgeSet.ncard : ℝ) / N - 2 * (d : ℝ) / N ≤ 0 := by
        rw [div_sub_div_same]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN_pos.le
      have hkz_nn : 0 ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) / N) := by positivity
      linarith
    · have hG_sub_nn : 0 ≤ (G.edgeSet.ncard : ℝ) - (d : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) d]
      have hG_mul : (G.edgeSet.ncard : ℝ) * ((G.edgeSet.ncard : ℝ) - 2 * (d : ℝ)) ≤
          (G.edgeSet.ncard : ℝ) * (((Fintype.card K : ℝ) - 1) ^ 2 * (M : ℝ)) := by
        calc (G.edgeSet.ncard : ℝ) * ((G.edgeSet.ncard : ℝ) - 2 * (d : ℝ)) ≤
              ((G.edgeSet.ncard : ℝ) - (d : ℝ)) ^ 2 := by nlinarith [sq_nonneg (d : ℝ)]
          _ ≤ (((Fintype.card K : ℝ) - 1) * ((H a₁ ⊓ G).edgeSet.ncard : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hG_sub_nn ha₁ 2
          _ = ((Fintype.card K : ℝ) - 1) ^ 2 * ((H a₁ ⊓ G).edgeSet.ncard : ℝ) ^ 2 := by ring
          _ ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) * (G.edgeSet.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left hHa₁_sq (sq_nonneg _)
          _ = (G.edgeSet.ncard : ℝ) * (((Fintype.card K : ℝ) - 1) ^ 2 * (M : ℝ)) := by ring
      have hcancel := le_of_mul_le_mul_left hG_mul hG_pos
      have hdivN : (G.edgeSet.ncard : ℝ) / N - 2 * (d : ℝ) / N ≤
          ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) / N) := by
        rw [div_sub_div_same, div_le_iff₀ hN_pos]
        calc (G.edgeSet.ncard : ℝ) - 2 * (d : ℝ) ≤ ((Fintype.card K : ℝ) - 1) ^ 2 * (M : ℝ) :=
              hcancel
          _ = ((Fintype.card K : ℝ) - 1) ^ 2 * ((M : ℝ) / N) * N := by field_simp [hN_pos.ne']
      linarith

end Helpers

section SmoothingReduction

/-- **Reusable partial-coloring smoothing reduction (`ncard` form)**:
for any family `H : K → SimpleGraph V` of pairwise disjoint simple graphs on `n = |V| ≥ 2`
vertices and `k = |K| ≥ 2` colors covering at least `choose n 2 - d` edges, if `M > 0` is the
maximum edge count of a connected component across all `H a`, then the densest subgraph `H k₀`
has edge density `x` satisfying `(choose n 2 - d) / (k * N) ≤ x`, `1 / k - d / (k * N) ≤ x`,
`x ^ 2 ≤ z`, `z ≤ x`, and `1 - (k - 1) ^ 2 * z ≤ Q(x) + 2 * d / N`, where `N = choose n 2` and
`z = M / N`. -/
theorem partialColoring_smoothing_reduction
    {V K : Type*} [Fintype V] [Fintype K]
    (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ Fintype.card K)
    (H : K → SimpleGraph V) (hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b))
    (d M : ℕ)
    (hd : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, (H a).edgeSet.ncard)
    (hM_pos : 0 < M)
    (hM_le : ∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M)
    (hM_eq : ∃ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard = M) :
    ∃ k₀ : K,
      let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
      let k : ℝ := (Fintype.card K : ℝ)
      let x : ℝ := ((H k₀).edgeSet.ncard : ℝ) / N
      let z : ℝ := (M : ℝ) / N
      ((Nat.choose (Fintype.card V) 2 : ℝ) - d) / (k * N) ≤ x ∧
        1 / k - (d : ℝ) / (k * N) ≤ x ∧
        x ^ 2 ≤ z ∧ z ≤ x ∧
        1 - (k - 1) ^ 2 * z ≤
          (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z + 2 * (d : ℝ) / N := by
  classical
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
  let k : ℝ := (Fintype.card K : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.univ.exists_max_image
    (fun a : K ↦ (H a).edgeSet.ncard) Finset.univ_nonempty
  refine ⟨k₀, ?_⟩
  let x : ℝ := ((H k₀).edgeSet.ncard : ℝ) / N
  let z : ℝ := (M : ℝ) / N
  have hz_pos : 0 < z := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
  have hx_lb : ((Nat.choose (Fintype.card V) 2 : ℝ) - d) / (k * N) ≤ x := by
    have hsum_le : ∑ a : K, (H a).edgeSet.ncard ≤ Fintype.card K * (H k₀).edgeSet.ncard :=
      (Finset.sum_le_sum fun a _ ↦ hk₀_max a (Finset.mem_univ a)).trans (by simp)
    have hnat : Nat.choose (Fintype.card V) 2 ≤ d + Fintype.card K * (H k₀).edgeSet.ncard := by
      omega
    have hcast : (Nat.choose (Fintype.card V) 2 : ℝ) ≤
        (d : ℝ) + (Fintype.card K : ℝ) * ((H k₀).edgeSet.ncard : ℝ) := by exact_mod_cast hnat
    rw [div_le_iff₀ (mul_pos hk_pos hN_pos)]
    dsimp only [x, k]; field_simp [hN_pos.ne']; linarith
  have hx_lb' : 1 / k - (d : ℝ) / (k * N) ≤ x := by
    have heq : 1 / k - (d : ℝ) / (k * N) = (N - (d : ℝ)) / (k * N) := by
      field_simp [hk_pos.ne', hN_pos.ne']
    exact heq ▸ hx_lb
  have hx_sq : x ^ 2 ≤ z := by
    obtain ⟨c, hc⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
      (IsCompleteMultipartite.top (α := V)) (le_top : H k₀ ≤ ⊤)
    rw [← ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_toSimpleGraph_eq_ncard,
      card_edgeFinset_top_eq_card_choose_two] at hc
    have hmul_real : ((H k₀).edgeSet.ncard : ℝ) ^ 2 ≤ (M : ℝ) * N := by
      dsimp only [N]; exact_mod_cast hc.trans (Nat.mul_le_mul_right _ (hM_le k₀ c))
    dsimp only [x, z]; rw [div_pow, div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]; nlinarith [hN_pos]
  have hx_le_sqrt : x ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hx_sq
  have hz_le_x : z ≤ x := by
    obtain ⟨a_max, c_max, hc_max⟩ := hM_eq
    have hc_le_Ha := ncard_component_le_edgeSet (H a_max) c_max
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hc_max ▸ hc_le_Ha.trans (hk₀_max a_max (Finset.mem_univ a_max)))) hN_pos.le
  refine ⟨hx_lb, hx_lb', hx_sq, hz_le_x, ?_⟩
  let H₀ := H k₀
  let _ : Fintype H₀.ConnectedComponent := Fintype.ofFinite _
  let m : ℕ := Fintype.card H₀.ConnectedComponent
  let e₀ : Fin m ≃ H₀.ConnectedComponent := (Fintype.equivFin H₀.ConnectedComponent).symm
  let R : Fin m ≃ H₀.ConnectedComponent :=
    (Tuple.sortDesc fun i : Fin m ↦ (e₀ i).supp.ncard).trans e₀
  let v : Fin m → ℝ := fun i ↦ ((R i).supp.ncard : ℝ) / (Fintype.card V : ℝ)
  have hv_anti : Antitone v := fun i j hij ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Tuple.antitone_sortDesc (fun p : Fin m ↦ (e₀ p).supp.ncard) hij))
    hn_pos.le
  have hv_nonneg : ∀ i : Fin m, 0 ≤ v i := fun _ ↦ by positivity
  have hv_sum : ∑ i : Fin m, v i = 1 := sum_ncard_supp_div_eq_one R
  have hxm : x / z ≤ (m : ℝ) := by
    have hnat : H₀.edgeSet.ncard ≤ m * M := by
      rw [← H₀.sum_connectedComponent_ncard_edgeSet]
      exact (Finset.sum_le_sum fun c _ ↦ hM_le k₀ c).trans
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    have hreal : (H₀.edgeSet.ncard : ℝ) ≤ (m : ℝ) * (M : ℝ) := by exact_mod_cast hnat
    have hxz : x / z = (H₀.edgeSet.ncard : ℝ) / (M : ℝ) := by
      dsimp only [x, z, H₀]; field_simp [hN_pos.ne', (Nat.cast_pos.mpr hM_pos).ne']
    rw [hxz, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]; exact hreal
  have hv_prefix : ∀ j : ℕ, 1 ≤ j → j < m →
      (∑ i : Fin m with i.1 < j, v i) ≤ 1 - x / Real.sqrt z + (j : ℝ) * Real.sqrt z :=
    fun j _ hjm ↦ prefix_sum_bound_of_component R hM_pos (hM_le k₀) hx_sq hn hjm
  exact smoothing_bound_of_sum_sq_le hn hk H hdisj k₀ d M hd hM_pos hM_le R
    (smoothing_sum_sq_le hz_pos hz_le_x hx_le_sqrt hxm hv_anti hv_nonneg hv_sum hv_prefix)

/-- `edgeFinset` variant of `partialColoring_smoothing_reduction` for `DecidableRel` graph
families `H : K → SimpleGraph V`. -/
theorem partialColoring_smoothing_reduction_edgeFinset
    {V K : Type*} [Fintype V] [Fintype K]
    (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ Fintype.card K)
    (H : K → SimpleGraph V) [∀ a, DecidableRel (H a).Adj]
    (hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b))
    (d M : ℕ)
    (hd : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, #(H a).edgeFinset)
    (hM_pos : 0 < M)
    (hM_le : ∀ (a : K) (c : (H a).ConnectedComponent), #c.toSimpleGraph.edgeFinset ≤ M)
    (hM_eq : ∃ (a : K) (c : (H a).ConnectedComponent), #c.toSimpleGraph.edgeFinset = M) :
    ∃ k₀ : K,
      let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
      let k : ℝ := (Fintype.card K : ℝ)
      let x : ℝ := (#(H k₀).edgeFinset : ℝ) / N
      let z : ℝ := (M : ℝ) / N
      ((Nat.choose (Fintype.card V) 2 : ℝ) - d) / (k * N) ≤ x ∧
        1 / k - (d : ℝ) / (k * N) ≤ x ∧
        x ^ 2 ≤ z ∧ z ≤ x ∧
        1 - (k - 1) ^ 2 * z ≤
          (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z + 2 * (d : ℝ) / N := by
  have hd' : Nat.choose (Fintype.card V) 2 - d ≤ ∑ a : K, (H a).edgeSet.ncard := by
    simpa only [ncard_edgeSet_eq_card_edgeFinset] using hd
  have hM_le' : ∀ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ M :=
    fun a c ↦ by simpa only [card_edgeFinset_toSimpleGraph_eq_ncard] using hM_le a c
  have hM_eq' : ∃ (a : K) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard = M := by
    rcases hM_eq with ⟨a, c, hc⟩
    exact ⟨a, c, by rwa [← card_edgeFinset_toSimpleGraph_eq_ncard]⟩
  obtain ⟨k₀, hres⟩ :=
    partialColoring_smoothing_reduction hn hk H hdisj d M hd' hM_pos hM_le' hM_eq'
  exact ⟨k₀, by simpa only [ncard_edgeSet_eq_card_edgeFinset] using hres⟩

end SmoothingReduction

section ColorLBAlgebra

/-- Monotonicity of the smoothing quadratic `Q(x) = (1 - x / √z + √z) ^ 2 + (x / z - 1) * z` for
`y ≤ x ≤ √z` when `0 < z`. -/
theorem smoothingQuad_le_of_le_sqrt {x y z : ℝ}
    (hz : 0 < z) (hyx : y ≤ x) (hx : x ≤ Real.sqrt z) :
    (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z ≤
      (1 - y / Real.sqrt z + Real.sqrt z) ^ 2 + (y / z - 1) * z := by
  let s : ℝ := Real.sqrt z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hz
  have hs_sq : s ^ 2 = z := Real.sq_sqrt hz.le
  have hident : ∀ t : ℝ,
      z * ((1 - t / s + s) ^ 2 + (t / z - 1) * z) =
        t ^ 2 - (z + 2 * s) * t + z + 2 * z * s := fun t ↦ by
    have h1 : z * ((1 - t / s + s) ^ 2 + (t / z - 1) * z) =
        (s - t + s ^ 2) ^ 2 + (t - s ^ 2) * s ^ 2 := by
      rw [← hs_sq]; field_simp [hs_pos.ne']
    rw [h1, ← hs_sq]; ring
  have hdiff :
      z * ((1 - y / s + s) ^ 2 + (y / z - 1) * z) -
        z * ((1 - x / s + s) ^ 2 + (x / z - 1) * z) =
        (x - y) * (z + 2 * s - (x + y)) := by rw [hident y, hident x]; ring
  have hprod : 0 ≤ (x - y) * (z + 2 * s - (x + y)) :=
    mul_nonneg (sub_nonneg.mpr hyx) (by linarith)
  exact le_of_mul_le_mul_left (by linarith) hz

/-- Algebraic deduction of `1 / (k ^ 2 - k + 5 / 4) < z` from the `1 / k` smoothing inequality
`1 - (k - 1) ^ 2 * z ≤ Q(1 / k)` when `2 ≤ k`, `0 < z`, and `1 / k ≤ √z`. -/
theorem inv_quad_lt_of_smoothing_bound {k z : ℝ}
    (hk : 2 ≤ k) (hz : 0 < z) (hkz : 1 / k ≤ Real.sqrt z)
    (hineq : 1 - (k - 1) ^ 2 * z ≤
      (1 - (1 / k) / Real.sqrt z + Real.sqrt z) ^ 2 + ((1 / k) / z - 1) * z) :
    1 / (k ^ 2 - k + 5 / 4) < z := by
  let s : ℝ := Real.sqrt z
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hz
  have hk_pos : 0 < k := by linarith
  let δ : ℝ := k - 1 / s
  have hδ_nn : 0 ≤ δ := by
    have h1 : 1 / s ≤ k := (div_le_iff₀ hs_pos).mpr <| by
      have := mul_le_mul_of_nonneg_left hkz hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at this
    dsimp only [δ]; linarith
  have hkd_pos : 0 < k - δ := by
    rw [show k - δ = 1 / s by simp [δ]]; exact one_div_pos.mpr hs_pos
  have hs_eq : s = 1 / (k - δ) := by
    rw [show k - δ = 1 / s by simp [δ], one_div_one_div]
  have hz_s : z = s ^ 2 := (Real.sq_sqrt hz.le).symm
  have hz_eq : z = 1 / (k - δ) ^ 2 := by rw [hz_s, hs_eq, one_div_pow]
  have hcleared : 0 ≤ (k - δ ^ 2) ^ 2 - k * (k ^ 2 - δ ^ 2) * (1 - 2 * δ) := by
    have hge : 0 ≤ ((1 - (1 / k) / s + s) ^ 2 + ((1 / k) / s ^ 2 - 1) * s ^ 2 -
        (1 - (k - 1) ^ 2 * s ^ 2)) * (k ^ 2 * (k - δ) ^ 2) :=
      mul_nonneg (by rw [← hz_s]; linarith) (by positivity)
    have hid : ((1 - (1 / k) / s + s) ^ 2 + ((1 / k) / s ^ 2 - 1) * s ^ 2 -
        (1 - (k - 1) ^ 2 * s ^ 2)) * (k ^ 2 * (k - δ) ^ 2) =
        (k - δ ^ 2) ^ 2 - k * (k ^ 2 - δ ^ 2) * (1 - 2 * δ) := by
      rw [hs_eq]; field_simp [hk_pos.ne', hkd_pos.ne']; ring
    exact hid ▸ hge
  have hδ_gt : (k - 1) / (2 * k) < δ := by
    by_contra! hδ_le
    have hδ_lt_half : δ < 1 / 2 :=
      hδ_le.trans_lt ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
    have hk_one_sub : 1 ≤ k * (1 - 2 * δ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mp hδ_le; linarith
    have hkd2_pos : 0 < k ^ 2 - δ ^ 2 := by nlinarith
    have hstep : k ^ 2 - δ ^ 2 ≤ (k - δ ^ 2) ^ 2 := by nlinarith [hk_one_sub, hkd2_pos]
    rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
    · rw [← hδ0] at hcleared; nlinarith
    · have hgap : 0 < δ ^ 2 * (2 * k - 1 - δ ^ 2) := mul_pos (sq_pos_of_pos hδ_pos) (by nlinarith)
      linarith
  have hkd_lt : k - δ < k - 1 / 2 + 1 / (2 * k) := by
    have : (k - 1) / (2 * k) = 1 / 2 - 1 / (2 * k) := by field_simp [hk_pos.ne']
    linarith
  have hkd_sq_lt : (k - δ) ^ 2 < k ^ 2 - k + 5 / 4 := by
    have hsq1 := pow_lt_pow_left₀ hkd_lt hkd_pos.le (by norm_num : 2 ≠ 0)
    have hsq2 : (k - 1 / 2 + 1 / (2 * k)) ^ 2 =
        k ^ 2 - k + 5 / 4 - (2 * k - 1) / (4 * k ^ 2) := by field_simp [hk_pos.ne']; ring
    have hrem_pos : 0 < (2 * k - 1) / (4 * k ^ 2) := div_pos (by linarith) (by positivity)
    linarith
  rw [hz_eq, one_div_lt_one_div (by nlinarith) (sq_pos_of_pos hkd_pos)]
  exact hkd_sq_lt

end ColorLBAlgebra

section ColorLBTheorem

/-- For any finite nonempty vertex set `V` and finite color set `K` with `2 ≤ |K|`, every
edge-coloring `C : TopEdgeLabeling V K` contains a monochromatic connected component `c` with at
least `choose |V| 2 / (|K| ^ 2 - |K| + 5 / 4)` edges (`Set.ncard` form). -/
theorem exists_monochromatic_component_ncard_ge_inv_quad
    {V K : Type*} [Fintype V] [Nonempty V] [Fintype K]
    (hk : 2 ≤ Fintype.card K) (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      (Nat.choose (Fintype.card V) 2 : ℝ) /
        ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) ≤
        c.toSimpleGraph.edgeSet.ncard := by
  classical
  have hK_ne : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  by_cases hn : Fintype.card V < 2
  · obtain ⟨v₀⟩ := ‹Nonempty V›; obtain ⟨k₀⟩ := hK_ne
    refine ⟨k₀, (C.labelGraph k₀).connectedComponentMk v₀, ?_⟩
    simp only [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  · have hn2 : 2 ≤ Fintype.card V := le_of_not_gt hn
    let H : K → SimpleGraph V := C.labelGraph
    have hdisj : Pairwise fun a b ↦ Disjoint (H a) (H b) := fun a b hab ↦
      C.pairwise_disjoint_labelGraph hab
    have hsum : ∑ a : K, (H a).edgeSet.ncard = Nat.choose (Fintype.card V) 2 := by
      have hbi : (Finset.univ.biUnion fun a : K ↦ (H a).edgeFinset) =
          (⊤ : SimpleGraph V).edgeFinset := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_edgeFinset]
        refine ⟨fun ⟨a, ha⟩ ↦ edgeSet_mono (C.labelGraph_le (k := a)) ha, fun he ↦ ?_⟩
        refine ⟨C ⟨e, he⟩, ?_⟩
        induction e using Sym2.ind with | _ u w =>
        rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]; exact ⟨he, rfl⟩
      simp_rw [ncard_edgeSet_eq_card_edgeFinset]
      rw [← Finset.card_biUnion fun a _ b _ hab ↦ disjoint_edgeFinset.mpr (hdisj hab),
        hbi, card_edgeFinset_top_eq_card_choose_two]
    obtain ⟨M, hM_le, a_max, c_max, hc_max⟩ := exists_max_component_edgeSet_ncard H
    have hM_pos : 0 < M := by
      by_contra! hM0
      have hzero : ∑ a : K, (H a).edgeSet.ncard = 0 := Finset.sum_eq_zero fun a _ ↦ by
        let _ : Fintype (H a).ConnectedComponent := Fintype.ofFinite _
        rw [← (H a).sum_connectedComponent_ncard_edgeSet]
        exact Finset.sum_eq_zero fun c _ ↦ by have := hM_le a c; omega
      have hpos_ch : 0 < Nat.choose (Fintype.card V) 2 := Nat.choose_pos hn2
      omega
    have hd : Nat.choose (Fintype.card V) 2 - 0 ≤ ∑ a : K, (H a).edgeSet.ncard := by
      rw [Nat.sub_zero, hsum]
    obtain ⟨k₀, _, hx_lb, hx_sq, _, hineq⟩ :=
      partialColoring_smoothing_reduction hn2 hk H hdisj 0 M hd hM_pos hM_le ⟨a_max, c_max, hc_max⟩
    let N : ℝ := (Nat.choose (Fintype.card V) 2 : ℝ)
    let k : ℝ := (Fintype.card K : ℝ)
    let x : ℝ := ((H k₀).edgeSet.ncard : ℝ) / N
    let z : ℝ := (M : ℝ) / N
    have hN_pos : 0 < N := Nat.cast_pos.mpr (Nat.choose_pos hn2)
    have hz_pos : 0 < z := div_pos (Nat.cast_pos.mpr hM_pos) hN_pos
    have hx_le_sqrt : x ≤ Real.sqrt z := Real.le_sqrt_of_sq_le hx_sq
    have hx_lb_zero : 1 / k ≤ x := by simpa [k, x, N] using hx_lb
    have hQ_le := smoothingQuad_le_of_le_sqrt hz_pos hx_lb_zero hx_le_sqrt
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at hineq
    have hk_real : 2 ≤ k := by dsimp only [k]; exact_mod_cast hk
    have hz_gt := inv_quad_lt_of_smoothing_bound hk_real hz_pos
      (hx_lb_zero.trans hx_le_sqrt) (hineq.trans hQ_le)
    have hM_gt : N / (k ^ 2 - k + 5 / 4) < (M : ℝ) := by
      have := mul_lt_mul_of_pos_right hz_gt hN_pos
      dsimp only [z] at this; rwa [div_mul_cancel₀ _ hN_pos.ne', one_div_mul_eq_div] at this
    refine ⟨a_max, c_max, ?_⟩; rw [hc_max]; exact hM_gt.le

/-- For any finite nonempty vertex set `V` and finite color set `K` with `2 ≤ |K|`, every
edge-coloring `C : TopEdgeLabeling V K` contains a monochromatic connected component `c` with at
least `choose |V| 2 / (|K| ^ 2 - |K| + 5 / 4)` edges (`Finset.card` form). -/
theorem exists_monochromatic_component_ge_inv_quad
    {V : Type*} [Fintype V] [Nonempty V] {K : Type*} [Fintype K]
    (hk : 2 ≤ Fintype.card K) (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      (Nat.choose (Fintype.card V) 2 : ℝ) /
        ((Fintype.card K : ℝ) ^ 2 - Fintype.card K + 5 / 4) ≤
        #c.toSimpleGraph.edgeFinset := by
  obtain ⟨k, c, hc⟩ := exists_monochromatic_component_ncard_ge_inv_quad hk C
  exact ⟨k, c, by rwa [card_edgeFinset_toSimpleGraph_eq_ncard]⟩

/-- Extremal `maxMonoCompEdges` lower bound for general `k ≥ 2`: for every `n : ℕ` and `k ≥ 2`,
`choose n 2 / (k ^ 2 - k + 5 / 4) ≤ maxMonoCompEdges n k`. -/
theorem inv_quad_le_maxMonoCompEdges {n k : ℕ} (hk : 2 ≤ k) :
    (Nat.choose n 2 : ℝ) / ((k : ℝ) ^ 2 - k + 5 / 4) ≤ maxMonoCompEdges n k := by
  by_cases hn : n < 2
  · simp only [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, zero_div]; exact Nat.cast_nonneg _
  · have hk1 : 1 ≤ k := by omega
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
    obtain ⟨C, hC⟩ :=
      (maxMonoCompEdges_le_iff (n := n) (m := maxMonoCompEdges n k) hk1).mp le_rfl
    obtain ⟨c₀, comp, hcomp⟩ := exists_monochromatic_component_ge_inv_quad (by simpa using hk) C
    rw [Fintype.card_fin, Fintype.card_fin] at hcomp
    have hcomp_le := card_connectedComponent_edgeFinset_le_maxCompEdges C c₀ comp
    exact hcomp.trans (by exact_mod_cast hcomp_le.trans hC)

end ColorLBTheorem

section NonVacuity

private lemma ncard_edgeSet_fin4_eq (G : SimpleGraph (Fin 4))
    (S : Finset (Fin 4 × Fin 4)) (hS : ∀ p : Fin 4 × Fin 4, G.Adj p.1 p.2 ↔ p ∈ S)
    (m : ℕ) (hm : #S = 2 * m) : G.edgeSet.ncard = m := by
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  have h2 := G.two_mul_card_edgeFinset
  rw [show (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ G.Adj p.1 p.2) = S from by
    ext p; simp [hS], hm] at h2
  omega

/-- Concrete non-vacuity witness on `K_4` with `k = 2` colors: verifies
`24 / 13 ≤ maxMonoCompEdges 4 2 ≤ 3` via `P_4` and its complement, and jointly witnesses
`partialColoring_smoothing_reduction` with `d = 1` and `M = 3`. -/
theorem generalColoringLowerBound_nonvacuous_witness :
    let P4 : SimpleGraph (Fin 4) := pathGraph 4
    let C₀ : TopEdgeLabeling (Fin 4) (Fin 2) := fun e ↦ if e.1 ∈ P4.edgeSet then 0 else 1
    let H : Fin 2 → SimpleGraph (Fin 4) := fun
      | 0 => P4
      | 1 => SimpleGraph.edge (0 : Fin 4) 2 ⊔ SimpleGraph.edge 0 3
    (24 / 13 : ℝ) ≤ maxMonoCompEdges 4 2 ∧ maxCompEdges C₀ = 3 ∧
      (maxMonoCompEdges 4 2 : ℝ) ≤ 3 ∧
      Pairwise (fun a b ↦ Disjoint (H a) (H b)) ∧
      Nat.choose (Fintype.card (Fin 4)) 2 - 1 ≤ ∑ a : Fin 2, (H a).edgeSet.ncard ∧
      (∀ (a : Fin 2) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ 3) ∧
      (∃ (a : Fin 2) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard = 3) ∧
      ∃ k₀ : Fin 2,
        let N : ℝ := (Nat.choose (Fintype.card (Fin 4)) 2 : ℝ)
        let k : ℝ := (Fintype.card (Fin 2) : ℝ)
        let x : ℝ := ((H k₀).edgeSet.ncard : ℝ) / N
        let z : ℝ := ((3 : ℕ) : ℝ) / N
        ((Nat.choose (Fintype.card (Fin 4)) 2 : ℝ) - (1 : ℕ)) / (k * N) ≤ x ∧
          1 / k - ((1 : ℕ) : ℝ) / (k * N) ≤ x ∧
          x ^ 2 ≤ z ∧ z ≤ x ∧
          1 - (k - 1) ^ 2 * z ≤
            (1 - x / Real.sqrt z + Real.sqrt z) ^ 2 + (x / z - 1) * z +
              2 * ((1 : ℕ) : ℝ) / N := by
  classical
  let P4 : SimpleGraph (Fin 4) := pathGraph 4
  let C₀ : TopEdgeLabeling (Fin 4) (Fin 2) := fun e ↦ if e.1 ∈ P4.edgeSet then 0 else 1
  let H : Fin 2 → SimpleGraph (Fin 4) := fun
    | 0 => P4
    | 1 => SimpleGraph.edge (0 : Fin 4) 2 ⊔ SimpleGraph.edge 0 3
  have hlb : (24 / 13 : ℝ) ≤ maxMonoCompEdges 4 2 := by
    have h := inv_quad_le_maxMonoCompEdges (n := 4) (k := 2) (by decide)
    norm_num [Nat.choose] at h; exact h
  have hC₀_0 : C₀.labelGraph 0 = P4 := by
    ext u w; rw [EdgeLabeling.labelGraph_adj]; simp only [top_adj, C₀, mem_edgeSet]
    exact ⟨fun ⟨_, h⟩ ↦ by by_cases hp : P4.Adj u w <;> simp_all,
      fun h ↦ ⟨h.ne, ite_eq_left_iff.mpr fun hn ↦ (hn h).elim⟩⟩
  have hC₀_1 : C₀.labelGraph 1 = P4ᶜ := by
    ext u w; rw [EdgeLabeling.labelGraph_adj]; simp only [top_adj, C₀, mem_edgeSet, compl_adj]
    exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun hp ↦ by simp [hp] at h⟩,
      fun ⟨hne, hnot⟩ ↦ ⟨hne, ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim⟩⟩
  have hP4_edges : P4.edgeSet.ncard = 3 := ncard_edgeSet_fin4_eq P4
    {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)}
    (fun ⟨u, w⟩ ↦ by fin_cases u <;> fin_cases w <;> simp [P4, pathGraph_adj]) 3 (by decide)
  have hcompl_edges : (P4ᶜ : SimpleGraph (Fin 4)).edgeSet.ncard = 3 := ncard_edgeSet_fin4_eq P4ᶜ
    {(0, 2), (2, 0), (0, 3), (3, 0), (1, 3), (3, 1)}
    (fun ⟨u, w⟩ ↦ by fin_cases u <;> fin_cases w <;> simp [P4, compl_adj, pathGraph_adj])
    3 (by decide)
  have hH1_edges : (H 1).edgeSet.ncard = 2 := ncard_edgeSet_fin4_eq (H 1)
    {(0, 2), (2, 0), (0, 3), (3, 0)}
    (fun ⟨u, w⟩ ↦ by fin_cases u <;> fin_cases w <;> simp [H, SimpleGraph.edge_adj]) 2 (by decide)
  have hP4_att : (P4.connectedComponentMk 0).toSimpleGraph.edgeSet.ncard = 3 := by
    have hconn : P4.Connected := connected_pathGraph.mpr (by decide)
    have hsing : (Finset.univ : Finset P4.ConnectedComponent) = {P4.connectedComponentMk 0} := by
      ext c; refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
      obtain ⟨v, rfl⟩ := c.exists_rep
      exact Finset.mem_singleton.mpr (ConnectedComponent.sound (hconn.preconnected v 0))
    have hsum := P4.sum_connectedComponent_ncard_edgeSet
    rwa [hsing, Finset.sum_singleton, hP4_edges] at hsum
  have hmaxC₀ : maxCompEdges C₀ = 3 := by
    refine le_antisymm (maxCompEdges_le_iff.mpr (Fin.forall_fin_two.mpr ⟨fun c ↦
      (ncard_component_le_edgeSet _ c).trans (by rw [hC₀_0, hP4_edges]), fun c ↦
      (ncard_component_le_edgeSet _ c).trans (by rw [hC₀_1, hcompl_edges])⟩)) ?_
    exact le_maxCompEdges_iff.mpr ⟨0, (C₀.labelGraph 0).connectedComponentMk 0,
      by rw [hC₀_0, hP4_att]⟩
  have hM42_le : (maxMonoCompEdges 4 2 : ℝ) ≤ 3 := by
    have h1 := maxMonoCompEdges_le_maxCompEdges 4 2 C₀
    rw [hmaxC₀] at h1; exact_mod_cast h1
  have hdisj01 : Disjoint (H 0) (H 1) := by
    rw [disjoint_iff]; ext u w
    fin_cases u <;> fin_cases w <;> simp [H, P4, pathGraph_adj, SimpleGraph.edge_adj]
  have hdisjH : Pairwise fun a b ↦ Disjoint (H a) (H b) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact (hab rfl).elim | exact hdisj01 | exact hdisj01.symm
  have hdH : Nat.choose (Fintype.card (Fin 4)) 2 - 1 ≤ ∑ a : Fin 2, (H a).edgeSet.ncard := by
    rw [Fintype.card_fin, Fin.sum_univ_two]
    change Nat.choose 4 2 - 1 ≤ P4.edgeSet.ncard + (H 1).edgeSet.ncard
    rw [hP4_edges, hH1_edges]; decide
  have hM_leH : ∀ (a : Fin 2) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard ≤ 3 :=
    Fin.forall_fin_two.mpr ⟨fun c ↦ (ncard_component_le_edgeSet (H 0) c).trans (by
      change P4.edgeSet.ncard ≤ 3; rw [hP4_edges]),
      fun c ↦ (ncard_component_le_edgeSet (H 1) c).trans (by rw [hH1_edges]; omega)⟩
  have hM_eqH : ∃ (a : Fin 2) (c : (H a).ConnectedComponent), c.toSimpleGraph.edgeSet.ncard = 3 :=
    ⟨0, P4.connectedComponentMk 0, hP4_att⟩
  obtain ⟨k₀, hred⟩ := partialColoring_smoothing_reduction (V := Fin 4) (K := Fin 2)
    (by decide) (by decide) H hdisjH 1 3 hdH (by decide) hM_leH hM_eqH
  exact ⟨hlb, hmaxC₀, hM42_le, hdisjH, hdH, hM_leH, hM_eqH, k₀, hred⟩

end NonVacuity

end Papers.arxiv_2111_13342
