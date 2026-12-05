module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08432.CompleteBipartite
public import Papers.arxiv_2102_08432.CompleteMultipartite
public import Papers.arxiv_2102_08432.DirectedPaths

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Witnesses for Properly Ordered Colorings

Compiling genuine-carrier counterexamples for four literal discrepancies in Fujita–Kitaev–Sato–Tong
(`arXiv:2102.08432`), proved under standard Lean axioms:

1. **Algorithm F' under equal weights** (`main.tex`, lines 329–350): on equal-weight $K_2$,
   literal Algorithm F' assigns color `1` to both adjacent vertices (`algFPrime_counterexample`).
2. **Proposition `\ref{p2}` under `|V(S)|`-maximality** (`main.tex`, lines 224, 263–280): on
   surjective $K_{1,6}$ with `t = 7`, a `|V(S)|`-maximum 3-component path system gives `4 > 3`
   (`prop_p2_surjective_maxVerts_counterexample`).
3. **Proposition `\ref{p2}` without weight compression** (`main.tex`, lines 263–280): on $K_{1,3}$
   with `t = 5` and non-surjective weights `{0, 0, 2, 4}`, every path subgraph is empty, giving
   `4 > 3` (`prop_p2_unsurjective_counterexample`).
4. **Worked `(K_{1,3,5}, w)` coloring typo** (`main.tex`, lines 260–261): literal `c(z₅) = 2`
   collides with `c(y₁) = 2` on edge `y₁z₅` (`not_isPOC_k135PaperColoring`).

## Source correspondence

- `main.tex` (lines 224, 260–280, 329–350).
-/

public section

namespace Papers.arxiv_2102_08432

open Finset Function SimpleGraph

private def completeMultipartiteFin2Iso (P : Fin 2 → Type*) :
    completeMultipartiteGraph P ≃g completeBipartiteGraph (P 0) (P 1) where
  toFun | ⟨0, x⟩ => .inl x | ⟨1, y⟩ => .inr y
  invFun | .inl x => ⟨0, x⟩ | .inr y => ⟨1, y⟩
  left_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by rintro (x | y) <;> rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> simp [completeBipartiteGraph_adj, comap_adj]

private lemma chiPOCBound_completeMultipartite_fin2 (P : Fin 2 → Type*)
    {m n t : ℕ} (e0 : P 0 ≃ Fin m) (e1 : P 1 ≃ Fin n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 2 * m + 1 ≤ t) :
    chiPOCBound (completeMultipartiteGraph P) t = min (m + n) (2 * m + 1) := by
  rw [chiPOCBound_iso
    ((completeMultipartiteFin2Iso P).trans (SimpleGraph.completeBipartiteGraphCongr e0 e1)) t]
  simpa using chiPOCBound_completeBipartiteGraph (A := Fin m) (B := Fin n)
    (by simpa using hm) (by simpa using hmn) (by simpa using ht)

private lemma fin2_part0_subsingleton (n : ℕ) (x y : Fin (![1, n] 0)) : x = y :=
  Fin.ext (by have := x.isLt; have := y.isLt; dsimp at *; omega)

private lemma eq_of_fst_eq_of_inj_part1 {n t : ℕ} {w : (Σ r : Fin 2, Fin (![1, n] r)) → Fin t}
    (hw1 : Injective fun j : Fin (![1, n] 1) ↦ w ⟨1, j⟩)
    {x y : Σ r : Fin 2, Fin (![1, n] r)} (hfst : x.1 = y.1) (hw : w x = w y) : x = y := by
  rcases x with ⟨rx, jx⟩; rcases y with ⟨ry, jy⟩
  dsimp at hfst; subst hfst
  obtain rfl | rfl : rx = 0 ∨ rx = 1 := by fin_cases rx <;> simp
  · exact congrArg (Sigma.mk 0) (fin2_part0_subsingleton n jx jy)
  · exact congrArg (Sigma.mk 1) (hw1 hw)

private lemma isMOC_filter_of_inj_part1 {n t : ℕ} (w : (Σ r : Fin 2, Fin (![1, n] r)) → Fin t)
    (hw1 : Injective fun j : Fin (![1, n] 1) ↦ w ⟨1, j⟩) :
    IsMOC (fun r : Fin 2 ↦ Fin (![1, n] r)) w (fun i ↦ Finset.univ.filter fun v ↦ w v = i) := by
  rw [isMOC_iff]
  refine ⟨isOrderedCliqueFamily_iff.mpr fun i ↦ ⟨fun x hx y hy hne hfst ↦ ?_, fun x hx ↦ ?_⟩,
    fun H' hH' ↦ Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun x hx ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hne (eq_of_fst_eq_of_inj_part1 hw1 hfst (hx.trans hy.symm))
  · exact (Finset.mem_filter.mp hx).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (isOrderedCliqueFamily_iff.mp hH' i).2 x hx⟩

private lemma not_mem_mocPathSubgraph_part0 {n t : ℕ}
    {w : (Σ r : Fin 2, Fin (![1, n] r)) → Fin t}
    {H : Fin t → Finset (Σ r : Fin 2, Fin (![1, n] r))}
    {Ps : List (List (Σ r : Fin 2, Fin (![1, n] r)))}
    (hPs : IsMOCPathSystem (fun r : Fin 2 ↦ Fin (![1, n] r)) w H Ps)
    (x0 : Fin (![1, n] 0)) :
    (⟨0, x0⟩ : Σ r : Fin 2, Fin (![1, n] r)) ∉
      (mocPathSubgraph (fun r : Fin 2 ↦ Fin (![1, n] r)) Ps).verts := by
  rw [mocPathSubgraph_verts]; rintro ⟨L, hL, hx0L⟩
  obtain ⟨h2, hnd, ⟨r, hr⟩, -, -, -⟩ := isMOCPath_iff.mp ((isMOCPathSystem_iff.mp hPs).1 L hL)
  have hr0 : r = 0 := (hr ⟨0, x0⟩ hx0L).symm
  have hl0 : L[0].1 = 0 := hr0 ▸ hr _ (List.getElem_mem (by omega))
  have hl1 : L[1].1 = 0 := hr0 ▸ hr _ (List.getElem_mem (by omega))
  rcases hL0 : L[0] with ⟨r0, j0⟩; rcases hL1 : L[1] with ⟨r1, j1⟩
  rw [hL0] at hl0; rw [hL1] at hl1; dsimp at hl0 hl1; subst hl0; subst hl1
  have hj : j0 = j1 := fin2_part0_subsingleton n j0 j1; subst hj
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp (hL0.trans hL1.symm); omega

/-- Counterexample showing that literal Algorithm F' fails under equal weights: on `K_2` with
constant weight `1`, good acyclic orientation `0 → 1`, and weight-nondecreasing ordering `σ = id`,
literal Algorithm F' assigns color `1` to both adjacent vertices and therefore does not produce a
POC. -/
theorem algFPrime_counterexample :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let σ : Fin 2 ≃ Fin 2 := Equiv.refl (Fin 2)
    IsGoodAcyclicOrientation (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ 1) D ∧
      Monotone ((fun _ : Fin 2 ↦ 1) ∘ σ) ∧
      (algFPrimeColorVal D σ 0 = 1 ∧ algFPrimeColorVal D σ 1 = 1) ∧
      ¬ IsPOC (⊤ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ 1)
        (fun v ↦ algFPrimeColorVal D σ (σ.symm v)) := by
  intro D σ
  have horient : D.IsOrientationOf (⊤ : SimpleGraph (Fin 2)) := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩ <;> ext u v <;> fin_cases u <;> fin_cases v <;> simp [D]
  have hacyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]; intro v hv
    have hlt : ∀ {x y : Fin 2}, Relation.TransGen D.Adj x y → x < y := by
      intro x y hxy; induction hxy with
      | single h => rcases h with ⟨rfl, rfl⟩; decide
      | tail _ h ih => rcases h with ⟨rfl, rfl⟩; exact ih.trans (by decide)
    exact lt_irrefl v (hlt hv)
  have hc0 : algFPrimeColorVal D σ 0 = 1 := algFPrimeColorVal_eq_one_of_val_eq_zero D σ rfl
  have hc1 : algFPrimeColorVal D σ 1 = 1 := by
    refine algFPrimeColorVal_eq_one_of_forall_not_adj fun j hj hadj ↦ ?_
    obtain rfl : j = 0 := Fin.ext (by have : j.val < 1 := hj; dsimp at *; omega)
    exact absurd hadj.1 (by decide)
  refine ⟨isGoodAcyclicOrientation_iff.mpr ⟨horient, hacyc, fun _ _ _ ↦ le_rfl⟩,
    fun _ _ _ ↦ le_rfl, ⟨hc0, hc1⟩, fun hpoc ↦ ?_⟩
  exact (hpoc.ne_of_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)) (hc0.trans hc1.symm)

/-- Bijective (hence surjective) weighting `w : V(K_{1,6}) → Fin 7` sending the unique left vertex
`⟨0, 0⟩` to `0` and each right vertex `⟨1, j⟩` to `j + 1`. -/
def k16Weight (v : Σ i : Fin 2, Fin (![1, 6] i)) : Fin 7 :=
  ⟨if v.1 = 0 then 0 else v.2.val + 1, by
    rcases v with ⟨r, j⟩; have hj := j.isLt; fin_cases r <;> dsimp at * <;> omega⟩

/-- Definitional unfolding of `k16Weight`. -/
lemma k16Weight_def (v : Σ i : Fin 2, Fin (![1, 6] i)) :
    k16Weight v = ⟨if v.1 = 0 then 0 else v.2.val + 1, by
      rcases v with ⟨r, j⟩; have hj := j.isLt; fin_cases r <;> dsimp at * <;> omega⟩ := by rfl

/-- Evaluation of `k16Weight` on the left part of `K_{1,6}`. -/
@[simp]
theorem k16Weight_zero (x : Fin (![1, 6] 0)) : k16Weight ⟨0, x⟩ = 0 :=
  Fin.ext (by simp [k16Weight_def])

/-- Evaluation of `k16Weight` on the right part of `K_{1,6}`. -/
@[simp]
theorem k16Weight_one (j : Fin (![1, 6] 1)) :
    k16Weight ⟨1, j⟩ = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := Fin.ext (by simp [k16Weight_def])

/-- Unique maximum ordered clique family on `(K_{1,6}, k16Weight)` formed by weight fibers. -/
def k16MOC (i : Fin 7) : Finset (Σ r : Fin 2, Fin (![1, 6] r)) :=
  Finset.univ.filter fun v ↦ k16Weight v = i

/-- Definitional unfolding of `k16MOC`. -/
lemma k16MOC_def (i : Fin 7) : k16MOC i = Finset.univ.filter fun v ↦ k16Weight v = i := by rfl

/-- Membership characterization for `k16MOC`. -/
@[simp]
theorem mem_k16MOC_iff (x : Σ r : Fin 2, Fin (![1, 6] r)) (i : Fin 7) :
    x ∈ k16MOC i ↔ k16Weight x = i := by simp [k16MOC_def]

/-- Three-component `(H₀, ..., H₆)`-path system `[[y₀, y₁], [y₂, y₃], [y₄, y₅]]` on
`(K_{1,6}, k16Weight)`. -/
def k16Paths : List (List (Σ r : Fin 2, Fin (![1, 6] r))) :=
  [ [⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩],
    [⟨1, ⟨2, by decide⟩⟩, ⟨1, ⟨3, by decide⟩⟩],
    [⟨1, ⟨4, by decide⟩⟩, ⟨1, ⟨5, by decide⟩⟩] ]

/-- Definitional unfolding of `k16Paths`. -/
lemma k16Paths_def : k16Paths = [ [⟨1, ⟨0, by decide⟩⟩, ⟨1, ⟨1, by decide⟩⟩],
    [⟨1, ⟨2, by decide⟩⟩, ⟨1, ⟨3, by decide⟩⟩],
    [⟨1, ⟨4, by decide⟩⟩, ⟨1, ⟨5, by decide⟩⟩] ] := by rfl

private lemma k16Weight_inj : Injective k16Weight := by
  rintro ⟨rx, jx⟩ ⟨ry, jy⟩ hw
  obtain rfl | rfl : rx = 0 ∨ rx = 1 := by fin_cases rx <;> simp
  · obtain rfl | rfl : ry = 0 ∨ ry = 1 := by fin_cases ry <;> simp
    · exact congrArg (Sigma.mk 0) (fin2_part0_subsingleton 6 jx jy)
    · rw [k16Weight_zero, k16Weight_one, Fin.ext_iff] at hw; dsimp at hw; omega
  · obtain rfl | rfl : ry = 0 ∨ ry = 1 := by fin_cases ry <;> simp
    · rw [k16Weight_one, k16Weight_zero, Fin.ext_iff] at hw; dsimp at hw; omega
    · rw [k16Weight_one] at hw; rw [k16Weight_one, Fin.ext_iff] at hw
      exact congrArg (Sigma.mk 1) (Fin.ext (by dsimp at hw; omega))

private lemma k16Paths_disjoint : k16Paths.Pairwise List.Disjoint := by
  rw [k16Paths_def, List.pairwise_cons, List.pairwise_cons]
  refine ⟨fun L hL x hx hy ↦ ?_, fun L hL x hx hy ↦ ?_, by simp⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL hx
    rcases hL with rfl | rfl <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy <;>
      rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> cases hy
  · obtain rfl := List.mem_singleton.mp hL
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> cases hy

/-- Counterexample on `K_{1,6}` with `t = 7` and the bijective weighting `k16Weight`: the
`|V(S)|`-maximum `(H₀, ..., H₆)`-path subgraph generated by `k16Paths` has `3` components and
gives `∑ i, #(k16MOC i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent = 4 > 3`. -/
theorem prop_p2_surjective_maxVerts_counterexample :
    let P : Fin 2 → Type := fun i ↦ Fin (![1, 6] i)
    let S := mocPathSubgraph P k16Paths
    Surjective k16Weight ∧
      IsMOC P k16Weight k16MOC ∧
      (∀ H', IsMOC P k16Weight H' → H' = k16MOC) ∧
      IsMOCPathSystem P k16Weight k16MOC k16Paths ∧
      IsMaxMOCPathSubgraph P k16Weight k16MOC S ∧
      S.verts.ncard = 6 ∧
      Nat.card S.coe.ConnectedComponent = 3 ∧
      ∑ i, #(k16MOC i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent = 4 ∧
      chiPOCBound (completeMultipartiteGraph P) 7 = 3 ∧
      chiPOCBound (completeMultipartiteGraph P) 7 <
        ∑ i, #(k16MOC i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent := by
  intro P S
  have hsurj : Surjective k16Weight := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact ⟨⟨0, ⟨0, by decide⟩⟩, k16Weight_zero _⟩
    · refine ⟨⟨1, ⟨i.val - 1, by have := i.isLt; change i.val - 1 < 6; omega⟩⟩, ?_⟩
      rw [k16Weight_one]
      exact Fin.ext (by have := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0); dsimp; omega)
  have hmoc : IsMOC P k16Weight k16MOC := by
    rw [show k16MOC = fun i ↦ Finset.univ.filter fun v ↦ k16Weight v = i from funext k16MOC_def]
    exact isMOC_filter_of_inj_part1 k16Weight fun _ _ h ↦ by cases k16Weight_inj h; rfl
  have huniq : ∀ H', IsMOC P k16Weight H' → H' = k16MOC := fun H' hH' ↦ by
    funext i; have hH'_moc := isMOC_iff.mp hH'
    refine Finset.Subset.antisymm
      (fun x hx ↦ (mem_k16MOC_iff x i).mpr ((isOrderedCliqueFamily_iff.mp hH'_moc.1 i).2 x hx)) ?_
    intro x hx
    obtain ⟨y, hy⟩ := (hH'.part_mem_iff x.1 i).1.mp ⟨x.2, (mem_k16MOC_iff x i).mp hx⟩
    exact k16Weight_inj (((isOrderedCliqueFamily_iff.mp hH'_moc.1 i).2 _ hy).trans
      ((mem_k16MOC_iff x i).mp hx).symm) ▸ hy
  have hcard1 : ∀ i : Fin 7, #(k16MOC i) = 1 := fun i ↦ by
    obtain ⟨v, rfl⟩ := hsurj i
    rw [show k16MOC (k16Weight v) = {v} by ext x; simp [k16Weight_inj.eq_iff], card_singleton]
  have hps : IsMOCPathSystem P k16Weight k16MOC k16Paths := by
    rw [isMOCPathSystem_iff]
    refine ⟨fun L hL ↦ ?_, k16Paths_disjoint, ?_, fun i ↦ ?_⟩
    · rw [k16Paths_def] at hL; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hL
      rcases hL with rfl | rfl | rfl <;>
        (rw [isMOCPath_iff]
         refine ⟨by decide, by decide, ⟨1, by simp⟩, ?_, fun j hj ↦ ?_, fun h2 ↦ by simp at h2⟩
         · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
           rcases hx with rfl | rfl <;> exact (mem_k16MOC_iff _ _).mpr rfl
         · change j + 1 < 2 at hj; obtain rfl : j = 0 := by omega
           simp [k16Weight_def])
    · refine k16Paths_disjoint.imp fun {L₁ L₂} hdisj ↦ ?_
      have hempty : {i : Fin 7 | (∃ x ∈ L₁, x ∈ k16MOC i) ∧ (∃ y ∈ L₂, y ∈ k16MOC i)} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨x, hxL, hxM⟩, ⟨y, hyL, hyM⟩⟩
        rw [mem_k16MOC_iff] at hxM hyM
        exact hdisj hxL (k16Weight_inj (hxM.trans hyM.symm) ▸ hyL)
      rw [hempty, Set.ncard_empty]; exact Nat.zero_le 1
    · have hsub : {x : Σ r : Fin 2, P r | x ∈ k16MOC i ∧ ∃ L ∈ k16Paths, x ∈ L} ⊆
          (k16MOC i : Set (Σ r : Fin 2, P r)) := fun _ hx ↦ hx.1
      exact ((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        (by rw [Set.ncard_coe_finset, hcard1 i])).trans (by omega)
  have hncard : S.verts.ncard = 6 := by
    rw [show S = mocPathSubgraph P k16Paths from rfl, mocPathSubgraph_verts_ncard hps,
      k16Paths_def]; simp
  have hmax : IsMaxMOCPathSubgraph P k16Weight k16MOC S := by
    rw [isMaxMOCPathSubgraph_iff]
    refine ⟨isMOCPathSubgraph_iff.mpr ⟨k16Paths, hps, rfl⟩, fun S' hS' ↦ ?_⟩
    rw [hncard]; obtain ⟨Ps', hPs', rfl⟩ := isMOCPathSubgraph_iff.mp hS'
    let x0 : Σ r : Fin 2, P r := ⟨0, ⟨0, by decide⟩⟩
    have hx0_not := not_mem_mocPathSubgraph_part0 hPs' ⟨0, by decide⟩
    have hsub : (mocPathSubgraph P Ps').verts ⊆
        ((Finset.univ.erase x0 : Finset (Σ r : Fin 2, P r)) : Set _) := by
      intro v hv; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl; exact hx0_not hv
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
      (by rw [Set.ncard_coe_finset, show #(Finset.univ.erase x0) = 6 by decide])
  have hcomp : Nat.card S.coe.ConnectedComponent = 3 := by
    rw [show S = mocPathSubgraph P k16Paths from rfl, mocPathSubgraph_comp_card hps,
      k16Paths_def]; simp
  have hval : ∑ i, #(k16MOC i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent = 4 := by
    simp [hcard1, hncard, hcomp]
  have hbound : chiPOCBound (completeMultipartiteGraph P) 7 = 3 := by
    simpa [P] using chiPOCBound_completeMultipartite_fin2 P (m := 1) (n := 6) (t := 7)
      (finCongr rfl) (finCongr rfl) (by decide) (by decide) (by decide)
  exact ⟨hsurj, hmoc, huniq, hps, hmax, hncard, hcomp, hval, hbound, by omega⟩

/-- Non-surjective weighting `w : V(K_{1,3}) → Fin 5` assigning weight `0` to the left vertex
and weights `0, 2, 4` to the three right vertices. -/
def k13Weight (v : Σ i : Fin 2, Fin (![1, 3] i)) : Fin 5 :=
  ⟨if v.1 = 0 then 0 else 2 * v.2.val, by
    rcases v with ⟨r, j⟩; have hj := j.isLt; fin_cases r <;> dsimp at * <;> omega⟩

/-- Definitional unfolding of `k13Weight`. -/
lemma k13Weight_def (v : Σ i : Fin 2, Fin (![1, 3] i)) :
    k13Weight v = ⟨if v.1 = 0 then 0 else 2 * v.2.val, by
      rcases v with ⟨r, j⟩; have hj := j.isLt; fin_cases r <;> dsimp at * <;> omega⟩ := by rfl

/-- Evaluation of `k13Weight` on the left part of `K_{1,3}`. -/
@[simp]
theorem k13Weight_zero (x : Fin (![1, 3] 0)) : k13Weight ⟨0, x⟩ = 0 :=
  Fin.ext (by simp [k13Weight_def])

/-- Evaluation of `k13Weight` on the right part of `K_{1,3}`. -/
@[simp]
theorem k13Weight_one (j : Fin (![1, 3] 1)) :
    k13Weight ⟨1, j⟩ = ⟨2 * j.val, by have : j.val < 3 := j.isLt; omega⟩ :=
  Fin.ext (by simp [k13Weight_def])

/-- Unique maximum ordered clique family on `(K_{1,3}, k13Weight)`, formed by the weight fibers
`{x₀, y₀}`, `∅`, `{y₁}`, `∅`, `{y₂}`. -/
def k13MOC (i : Fin 5) : Finset (Σ r : Fin 2, Fin (![1, 3] r)) :=
  Finset.univ.filter fun v ↦ k13Weight v = i

/-- Definitional unfolding of `k13MOC`. -/
lemma k13MOC_def (i : Fin 5) : k13MOC i = Finset.univ.filter fun v ↦ k13Weight v = i := by rfl

/-- Membership characterization for `k13MOC`. -/
@[simp]
theorem mem_k13MOC_iff (x : Σ r : Fin 2, Fin (![1, 3] r)) (i : Fin 5) :
    x ∈ k13MOC i ↔ k13Weight x = i := by simp [k13MOC_def]

/-- Counterexample on `K_{1,3}` with `t = 5` (`≥ 2 * 1 + 1`) and the non-surjective weighting
`k13Weight` taking values `{0, 0, 2, 4}`: any MOC `H` satisfies `∑ i, #(H i) = 4`, every
`(H₀, ..., H₄)`-path subgraph is empty (`⊥`), and
`∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent = 4 > 3`. -/
theorem prop_p2_unsurjective_counterexample :
    let P : Fin 2 → Type := fun i ↦ Fin (![1, 3] i)
    ¬ Surjective k13Weight ∧
      IsMOC P k13Weight k13MOC ∧
      (∀ H : Fin 5 → Finset (Σ r : Fin 2, P r), IsMOC P k13Weight H →
        ∑ i, #(H i) = 4 ∧
          ∀ S : (completeMultipartiteGraph P)ᶜ.Subgraph, IsMOCPathSubgraph P k13Weight H S →
            S = ⊥ ∧ S.verts.ncard = 0 ∧ Nat.card S.coe.ConnectedComponent = 0 ∧
              ∑ i, #(H i) - S.verts.ncard + Nat.card S.coe.ConnectedComponent = 4) ∧
      chiPOCBound (completeMultipartiteGraph P) 5 = 3 := by
  intro P
  have hnsurj : ¬ Surjective k13Weight := fun hsurj ↦ by
    obtain ⟨⟨r, j⟩, hj⟩ := hsurj 1
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rw [k13Weight_zero] at hj; exact absurd hj (by decide)
    · rw [k13Weight_one, Fin.ext_iff] at hj; dsimp at hj; omega
  have hinj1 : Injective fun j : Fin (![1, 3] 1) ↦ k13Weight ⟨1, j⟩ := fun j₁ j₂ h ↦ by
    dsimp at h; rw [k13Weight_one] at h; rw [k13Weight_one, Fin.ext_iff] at h
    exact Fin.ext (by dsimp at h; omega)
  have hmoc : IsMOC P k13Weight k13MOC := by
    rw [show k13MOC = fun i ↦ Finset.univ.filter fun v ↦ k13Weight v = i from funext k13MOC_def]
    exact isMOC_filter_of_inj_part1 k13Weight hinj1
  have hsum_k13 : ∑ i : Fin 5, #(k13MOC i) = 4 := by decide
  have hbound : chiPOCBound (completeMultipartiteGraph P) 5 = 3 := by
    simpa [P] using chiPOCBound_completeMultipartite_fin2 P (m := 1) (n := 3) (t := 5)
      (finCongr rfl) (finCongr rfl) (by decide) (by decide) (by decide)
  refine ⟨hnsurj, hmoc, fun H hH ↦ ?_, hbound⟩
  have hH_moc := isMOC_iff.mp hH
  have hsub : ∀ i : Fin 5, H i ⊆ k13MOC i :=
    fun i x hx ↦ (mem_k13MOC_iff x i).mpr ((isOrderedCliqueFamily_iff.mp hH_moc.1 i).2 x hx)
  have heq_card : ∑ i : Fin 5, #(H i) = 4 := by
    have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.card_le_card (hsub i)
    have hge := hH_moc.2 k13MOC (isMOC_iff.mp hmoc).1; omega
  refine ⟨heq_card, fun S hS ↦ ?_⟩
  obtain ⟨Ps, hPs, rfl⟩ := isMOCPathSubgraph_iff.mp hS
  have hnil : Ps = [] := by
    by_contra hne; obtain ⟨L, hL⟩ := List.exists_mem_of_ne_nil Ps hne
    obtain ⟨h2, hnd, ⟨r, hr⟩, -, hstep, -⟩ :=
      isMOCPath_iff.mp ((isMOCPathSystem_iff.mp hPs).1 L hL)
    have hw := hstep 0 (by omega)
    have hl0 : L[0].1 = r := hr _ (List.getElem_mem (by omega))
    have hl1 : L[1].1 = r := hr _ (List.getElem_mem (by omega))
    obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    · rcases hL0 : L[0] with ⟨r0, j0⟩
      rw [hL0] at hl0; dsimp at hl0; subst hl0
      exact not_mem_mocPathSubgraph_part0 hPs j0
        ((mocPathSubgraph_verts P Ps).symm ▸ ⟨L, hL, hL0 ▸ List.getElem_mem (by omega)⟩)
    · rcases hL0 : L[0] with ⟨r0, j0⟩; rcases hL1 : L[1] with ⟨r1, j1⟩
      rw [hL0] at hl0; rw [hL1] at hl1; dsimp at hl0 hl1; subst hl0; subst hl1
      rw [hL0, hL1, k13Weight_one, k13Weight_one] at hw; dsimp at hw; omega
  subst hnil
  have hnc : (mocPathSubgraph P []).verts.ncard = 0 := by
    rw [mocPathSubgraph_nil, SimpleGraph.Subgraph.verts_bot, Set.ncard_empty]
  have hcc : Nat.card (mocPathSubgraph P []).coe.ConnectedComponent = 0 := by
    rw [mocPathSubgraph_comp_card hPs, List.length_nil]
  exact ⟨mocPathSubgraph_nil P, hnc, hcc, by rw [heq_card, hnc, hcc]⟩

/-- Literal 0-indexed vertex coloring from the `(K_{1,3,5}, w)` worked example assigning
`c(x₁)=0`, `c(y₁)=1`, `c(z₁)=c(z₂)=c(z₃)=2`, `c(y₂)=c(y₃)=3`, `c(z₄)=4`, and `c(z₅)=1` (`2` in
1-indexed notation). -/
def k135PaperColoring (v : Σ r : Fin 3, Fin (k135Parts r)) : Fin 5 :=
  match v.1.val, v.2.val with
  | 0, _ => 0 | 1, 0 => 1 | 1, _ => 3 | 2, 3 => 4 | 2, 4 => 1 | _, _ => 2

/-- Definitional unfolding of `k135PaperColoring`. -/
lemma k135PaperColoring_def : k135PaperColoring = fun v : Σ r : Fin 3, Fin (k135Parts r) ↦
    match v.1.val, v.2.val with
    | 0, _ => 0 | 1, 0 => 1 | 1, _ => 3 | 2, 3 => 4 | 2, 4 => 1 | _, _ => 2 := by rfl

/-- Evaluation of `k135PaperColoring` at any vertex via its part and within-part indices. -/
@[simp]
theorem k135PaperColoring_apply (v : Σ r : Fin 3, Fin (k135Parts r)) : k135PaperColoring v =
    match v.1.val, v.2.val with
    | 0, _ => 0 | 1, 0 => 1 | 1, _ => 3 | 2, 3 => 4 | 2, 4 => 1 | _, _ => 2 := by rfl

/-- The literal coloring `k135PaperColoring` assigns the same color `1` (`2` in 1-indexed notation)
to the adjacent vertices `y₁` and `z₅`, violating the POC condition on `(K_{1,3,5}, k135Weight)`. -/
theorem not_isPOC_k135PaperColoring :
    ¬ IsPOC (completeMultipartiteGraph (fun r : Fin 3 ↦ Fin (k135Parts r)))
      k135Weight k135PaperColoring := fun hc ↦ by
  let y1 : Σ r : Fin 3, Fin (k135Parts r) := ⟨1, Fin.cast k135Parts_one.symm 0⟩
  let z5 : Σ r : Fin 3, Fin (k135Parts r) := ⟨2, Fin.cast k135Parts_two.symm 4⟩
  have hadj : (completeMultipartiteGraph (fun r : Fin 3 ↦ Fin (k135Parts r))).Adj y1 z5 := by
    simp only [comap_adj, top_adj, ne_eq, y1, z5]; decide
  exact hc.ne_of_adj hadj ((by simp [y1] : k135PaperColoring y1 = 1).trans
    (by simp [z5] : k135PaperColoring z5 = 1).symm)

end Papers.arxiv_2102_08432
