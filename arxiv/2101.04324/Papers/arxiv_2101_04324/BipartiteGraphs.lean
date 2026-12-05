/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Zhang, Huiqiu Lin, "Perfect matching
   and distance spectral radius in graphs and bipartite graphs", arXiv:2101.04324,
   https://arxiv.org/abs/2101.04324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04324.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hall

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Spectral Radius and Perfect Matchings in Balanced Bipartite Graphs (`arXiv:2101.04324v1`)

This module formalizes Hall's marriage lemma (Lemma 2.2), the spectral comparison claims for the
bipartite Hall-defect family $B_{s,p}$, and the complete proof of Theorem 1.2 for connected
balanced bipartite graphs of order $2n$ ($n \ge 3$) in Zhang and Lin (`arXiv:2101.04324v1`):

1. **Absence of a perfect matching in $B_{n-1,n-2}$ and Lemma 2.2 (Hall's theorem)**:
   - `not_hasPerfectMatching_bipartiteExtremalGraph`,
   - `lemma_hall` (`main.tex`, Lemma 2.2, lines 416–420).
2. **Claim 1 of the proof of Theorem 1.2** (`main.tex`, lines 499–510):
   - `claim_bppm_one`: for $1 \le p < s \le n - 1$ and $n \ge 3$,
     $\lambda_1(D(B_{s,s-1})) \le \lambda_1(D(B_{s,p}))$, with equality if and only if
     $B_{s,p} \cong B_{s,s-1}$.
3. **Equitable quotient polynomial of $B_{s,s-1}$ and Claim 2** (`main.tex`, lines 513–559):
   - `bipartiteSubExtremalPoly`, `isGreatest_isRoot_bipartiteSubExtremalPoly`,
   - `bipartiteExtremalPoly`, `bipartiteSubExtremalPoly_sub_one_eq`,
     `isGreatest_isRoot_bipartiteExtremalPoly`,
     `two_mul_wienerIndex_bipartiteExtremalGraph`,
     `two_mul_wienerIndex_div_bipartiteExtremalGraph`,
     `counterexample_wienerIndex_bipartiteExtremalGraph_three`,
     `two_mul_lt_distanceSpecRadius_bipartiteExtremalGraph`,
   - `claim_bppm_two`: for $2 \le s \le n - 1$ and $n \ge 3$,
     $\lambda_1(D(B_{n-1,n-2})) \le \lambda_1(D(B_{s,s-1}))$, with equality if and only if
     $B_{s,s-1} \cong B_{n-1,n-2}$.
4. **Theorem 1.2** (`main.tex`, lines 212–215, 496–560):
   - `theorem_bppm_of_isBipartiteWith`, `theorem_bppm`, and `theorem_bppm_iff`, proved under
     standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_04324.not_hasPerfectMatching_bipartiteExtremalGraph`
- `Papers.arxiv_2101_04324.lemma_hall`
- `Papers.arxiv_2101_04324.claim_bppm_one`
- `Papers.arxiv_2101_04324.bipartiteSubExtremalPoly`
- `Papers.arxiv_2101_04324.isGreatest_isRoot_bipartiteSubExtremalPoly`
- `Papers.arxiv_2101_04324.bipartiteExtremalPoly`
- `Papers.arxiv_2101_04324.isGreatest_isRoot_bipartiteExtremalPoly`
- `Papers.arxiv_2101_04324.two_mul_wienerIndex_bipartiteExtremalGraph`
- `Papers.arxiv_2101_04324.two_mul_wienerIndex_div_bipartiteExtremalGraph`
- `Papers.arxiv_2101_04324.counterexample_wienerIndex_bipartiteExtremalGraph_three`
- `Papers.arxiv_2101_04324.two_mul_lt_distanceSpecRadius_bipartiteExtremalGraph`
- `Papers.arxiv_2101_04324.claim_bppm_two`
- `Papers.arxiv_2101_04324.theorem_bppm_of_isBipartiteWith`
- `Papers.arxiv_2101_04324.theorem_bppm`
- `Papers.arxiv_2101_04324.theorem_bppm_iff`
- `Papers.arxiv_2101_04324.joint_nonvacuity_bipartite_graphs`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04324v1`):
- Theorem 1.2 (lines 212–215) and its proof (lines 496–560): `theorem_bppm`, `theorem_bppm_iff`,
  `theorem_bppm_of_isBipartiteWith`, `claim_bppm_one`, `claim_bppm_two`.
- Lemma 2.2 (lines 416–420): `lemma_hall`.

## Formalization notes

In `main.tex` line 539 (`arXiv:2101.04324v1`), $\frac{2W(B_{n-1,n-2})}{2n}$ is written as
$2n + 5 - \frac{6}{n}$; the exact value is $3n + 2 - \frac{4}{n}$ (disproved at $n = 3$ in
`counterexample_wienerIndex_bipartiteExtremalGraph_three`). See
`Papers/arxiv_2101_04324/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix Polynomial
open SimpleGraph

namespace Papers.arxiv_2101_04324

/-! ### 1. Non-Existence of Perfect Matching in $B_{n-1,n-2}$ and Hall's Theorem -/

/-- For every $n \ge 3$, the extremal bipartite graph $B_{n-1,n-2}$ has no perfect matching. -/
theorem not_hasPerfectMatching_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ M : (bipartiteExtremalGraph n).Subgraph, M.IsPerfectMatching := by
  classical
  rintro ⟨M, hM⟩
  rw [Subgraph.isPerfectMatching_iff] at hM
  choose mate hmate_adj hmate_uniq using hM
  have hin_p : ∀ i : Fin (n - 1), ∃ c : Fin (n - 2), mate (.inl (.inl i)) = .inr (.inl c) := by
    intro i
    have hadj := M.adj_sub (hmate_adj (.inl (.inl i)))
    rcases h : mate (.inl (.inl i)) with (a | b) | (c | d)
    · rw [h] at hadj; simp at hadj
    · rw [h] at hadj; simp at hadj
    · exact ⟨c, rfl⟩
    · rw [h] at hadj; simp at hadj
  choose f hf using hin_p
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hm : mate (.inl (.inl i)) = mate (.inl (.inl j)) := by rw [hf i, hf j, hij]
    have hi : M.Adj (mate (.inl (.inl i))) (.inl (.inl i)) := (hmate_adj (.inl (.inl i))).symm
    have hj : M.Adj (mate (.inl (.inl i))) (.inl (.inl j)) := by
      rw [hm]
      exact (hmate_adj (.inl (.inl j))).symm
    have heq : (.inl (.inl i) : (Fin (n - 1) ⊕ Fin (n - (n - 1))) ⊕
        (Fin (n - 2) ⊕ Fin (n - (n - 2)))) = .inl (.inl j) :=
      (hmate_uniq (mate (.inl (.inl i))) _ hi).trans
        (hmate_uniq (mate (.inl (.inl i))) _ hj).symm
    exact Sum.inl.inj (Sum.inl.inj heq)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Lemma 2.2 (Hall's theorem)** (`main.tex`, lines 416–420): a finite bipartite graph
$G = G[X, Y]$ has a matching covering every vertex in $X$ if and only if $|N(S)| \ge |S|$ for
every $S \subseteq X$. -/
theorem lemma_hall {V : Type*} [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hBip : G.IsBipartiteWith X Y) :
    (∃ M : G.Subgraph, X ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ S ⊆ X, S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨fun ⟨M, hXM, hM⟩ S hSX ↦ ?_,
    fun h ↦ SimpleGraph.exists_isMatching_of_forall_ncard_le hBip h⟩
  choose mate hmate using fun x : S ↦ (hM (hXM (hSX x.2))).exists
  have hmate_inj : Function.Injective mate := by
    intro a b hab
    have ha : M.Adj a.1 (mate a) := hmate a
    have hb : M.Adj b.1 (mate a) := hab ▸ hmate b
    exact Subtype.ext (hM.eq_of_adj_right ha hb)
  have hsub : Set.range mate ⊆ ⋃ x ∈ S, G.neighborSet x := by
    rintro y ⟨a, rfl⟩
    exact Set.mem_biUnion a.2 (M.adj_sub (hmate a))
  have hcard_eq : (Set.range mate).ncard = S.ncard := by
    rw [Set.ncard_range_of_injective hmate_inj, Nat.card_coe_set_eq]
  rw [← hcard_eq]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-! ### 2. Distance Formula on $B_{s,p}$ and Claim 1 (`claim_bppm_one`) -/

/-- **Claim 1 of the proof of Theorem 1.2** (`main.tex`, lines 499–510): for $3 \le n$,
$1 \le p < s$, and $s \le n - 1$, $\lambda_1(D(B_{s,s-1})) \le \lambda_1(D(B_{s,p}))$, with
equality if and only if $B_{s,p} \cong B_{s,s-1}$. -/
theorem claim_bppm_one {n s p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hps : p < s) (hsn : s ≤ n - 1) :
    (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius ≤
        (bipartiteDefectGraph n s p).distanceSpecRadius ∧
      ((bipartiteDefectGraph n s p).distanceSpecRadius =
          (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius ↔
        Nonempty (bipartiteDefectGraph n s p ≃g bipartiteDefectGraph n s (s - 1))) := by
  by_cases hp_eq : p = s - 1
  · have e : bipartiteDefectGraph n s p ≃g bipartiteDefectGraph n s (s - 1) :=
      bipartiteDefectGraphIsoOfEq rfl hp_eq
    exact ⟨e.distanceSpecRadius_eq.symm.le,
      ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.distanceSpecRadius_eq⟩⟩
  · have hp_lt : p < s - 1 := by omega
    let e₁ : Fin (s - 1 - p) ⊕ Fin (n - (s - 1)) ≃ Fin (n - p) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let e₂ : Fin p ⊕ Fin (s - 1 - p) ≃ Fin (s - 1) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let eY : Fin p ⊕ Fin (n - p) ≃ Fin (s - 1) ⊕ Fin (n - (s - 1)) :=
      (Equiv.sumCongr (Equiv.refl _) e₁.symm).trans
        ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr e₂ (Equiv.refl _)))
    let φ : ((Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) ≃
        ((Fin s ⊕ Fin (n - s)) ⊕ (Fin (s - 1) ⊕ Fin (n - (s - 1)))) :=
      Equiv.sumCongr (Equiv.refl _) eY
    let H : SimpleGraph ((Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) :=
      (bipartiteDefectGraph n s (s - 1)).comap φ
    let isoH : H ≃g bipartiteDefectGraph n s (s - 1) :=
      { toEquiv := φ, map_rel_iff' := Iff.rfl }
    have hle : bipartiteDefectGraph n s p ≤ H := by
      intro u v hadj
      rcases u with (a | a) | (a | a) <;> rcases v with (b | b) | (b | b) <;>
        simp [H, φ, eY] at hadj ⊢
    have hne : bipartiteDefectGraph n s p ≠ H := by
      intro heq
      let u₀ : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) :=
        .inl (.inl ⟨0, by omega⟩)
      let v₀ : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) :=
        .inr (.inr (e₁ (.inl ⟨0, by omega⟩)))
      have hnadj : ¬ (bipartiteDefectGraph n s p).Adj u₀ v₀ := by simp [u₀, v₀]
      have hadjH : H.Adj u₀ v₀ := by simp [H, φ, eY, u₀, v₀]
      exact hnadj (heq ▸ hadjH)
    have hconn : (bipartiteDefectGraph n s p).Connected :=
      connected_bipartiteDefectGraph hp (by omega)
    have hlt : (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius <
        (bipartiteDefectGraph n s p).distanceSpecRadius := by
      rw [← isoH.distanceSpecRadius_eq]
      exact hconn.distanceSpecRadius_lt_of_lt hle hne
    refine ⟨hlt.le, ⟨fun heq ↦ absurd heq.symm hlt.ne, fun ⟨e⟩ ↦ ?_⟩⟩
    exact absurd e.distanceSpecRadius_eq.symm hlt.ne

/-! ### 3. 4-Part Equitable Partition of $B_{s,s-1}$ and Claim 2 (`claim_bppm_two`) -/

private lemma dist_eq_two_of_ne_not_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (m : V) (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h1 : G.Adj u m) (h2 : G.Adj m v) :
    G.dist u v = 2 := by
  have hgt1 := hG.one_lt_dist_of_ne_of_not_adj hne hnadj
  have hle2 : G.dist u v ≤ 2 := by
    simpa using SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  omega

private lemma bipartiteDefectGraph_dist_inl_inl_inr_inr {n s p : ℕ}
    (hp : 1 ≤ p) (hsn : s < n) (a : Fin s) (b : Fin (n - p)) :
    (bipartiteDefectGraph n s p).dist (.inl (.inl a)) (.inr (.inr b)) = 3 := by
  have hconn := connected_bipartiteDefectGraph (n := n) (s := s) (p := p) hp hsn
  let p₀ : Fin p := ⟨0, by omega⟩
  let x₀ : Fin (n - s) := ⟨0, by omega⟩
  have hle3 : (bipartiteDefectGraph n s p).dist (.inl (.inl a)) (.inr (.inr b)) ≤ 3 := by
    let hw : (bipartiteDefectGraph n s p).Walk (.inl (.inl a)) (.inr (.inr b)) :=
      Walk.cons (by simp : (bipartiteDefectGraph n s p).Adj (.inl (.inl a)) (.inr (.inl p₀)))
        (Walk.cons (by simp : (bipartiteDefectGraph n s p).Adj (.inr (.inl p₀)) (.inl (.inr x₀)))
          (Walk.cons (by simp) Walk.nil))
    simpa [hw] using SimpleGraph.dist_le hw
  obtain ⟨w, hw_len⟩ := hconn.exists_walk_length_eq_dist (.inl (.inl a)) (.inr (.inr b))
  cases w with
  | @cons _ z₁ _ h1 w1 =>
    rcases z₁ with (c | c) | (c | c)
    · simp at h1
    · simp at h1
    · cases w1 with
      | @cons _ z₂ _ h2 w2 =>
        rcases z₂ with (d | d) | (d | d)
        · cases w2 with
          | cons _ _ => simp only [Walk.length_cons] at hw_len; omega
        · cases w2 with
          | cons _ _ => simp only [Walk.length_cons] at hw_len; omega
        · simp at h2
        · simp at h2
    · simp at h1

private lemma bipartiteDefectGraph_dist_eq {n s p : ℕ} (hp : 1 ≤ p) (hsn : s < n)
    (u v : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p))) :
    (bipartiteDefectGraph n s p).dist u v =
      match u, v with
      | .inl (.inl a), .inl (.inl b) => if a = b then 0 else 2
      | .inl (.inl _), .inl (.inr _) => 2
      | .inl (.inl _), .inr (.inl _) => 1
      | .inl (.inl _), .inr (.inr _) => 3
      | .inl (.inr _), .inl (.inl _) => 2
      | .inl (.inr a), .inl (.inr b) => if a = b then 0 else 2
      | .inl (.inr _), .inr _ => 1
      | .inr (.inl _), .inl _ => 1
      | .inr (.inl a), .inr (.inl b) => if a = b then 0 else 2
      | .inr (.inl _), .inr (.inr _) => 2
      | .inr (.inr _), .inl (.inl _) => 3
      | .inr (.inr _), .inl (.inr _) => 1
      | .inr (.inr _), .inr (.inl _) => 2
      | .inr (.inr a), .inr (.inr b) => if a = b then 0 else 2 := by
  have hconn := connected_bipartiteDefectGraph (n := n) (s := s) (p := p) hp hsn
  let p₀ : Fin p := ⟨0, by omega⟩
  let x₀ : Fin (n - s) := ⟨0, by omega⟩
  rcases u with (a | a) | (a | a) <;> rcases v with (b | b) | (b | b)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact dist_eq_two_of_ne_not_adj hconn (.inr (.inl p₀)) (by simp [hab]) (by simp)
        (by simp) (by simp)
  · exact dist_eq_two_of_ne_not_adj hconn (.inr (.inl p₀)) (by simp) (by simp) (by simp) (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact bipartiteDefectGraph_dist_inl_inl_inr_inr hp hsn a b
  · exact dist_eq_two_of_ne_not_adj hconn (.inr (.inl p₀)) (by simp) (by simp) (by simp) (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact dist_eq_two_of_ne_not_adj hconn (.inr (.inl p₀)) (by simp [hab]) (by simp)
        (by simp) (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact dist_eq_two_of_ne_not_adj hconn (.inl (.inr x₀)) (by simp [hab]) (by simp)
        (by simp) (by simp)
  · exact dist_eq_two_of_ne_not_adj hconn (.inl (.inr x₀)) (by simp) (by simp) (by simp) (by simp)
  · rw [dist_comm]
    exact bipartiteDefectGraph_dist_inl_inl_inr_inr hp hsn b a
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_two_of_ne_not_adj hconn (.inl (.inr x₀)) (by simp) (by simp) (by simp) (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact dist_eq_two_of_ne_not_adj hconn (.inl (.inr x₀)) (by simp [hab]) (by simp)
        (by simp) (by simp)

private lemma sum_fin_ite_eq {m : ℕ} (hm : 1 ≤ m) (x₀ : Fin m) (c : ℝ) :
    (∑ x : Fin m, if x₀ = x then (0 : ℝ) else c) = c * ((m : ℝ) - 1) := by
  have hswap : ∀ x : Fin m, (if x₀ = x then (0 : ℝ) else c) = if x = x₀ then 0 else c := fun x ↦ by
    by_cases h : x = x₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hswap]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul]
  have hcnt : (Finset.univ.filter fun x : Fin m ↦ ¬ x = x₀).card = m - 1 := by
    have hsub : (Finset.univ.filter fun x : Fin m ↦ ¬ x = x₀) = Finset.univ.erase x₀ := by
      ext x; simp
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
  rw [hcnt, Nat.cast_sub hm, Nat.cast_one]
  ring

private def bipartiteSubExtremalPart (n s : ℕ)
    (u : (Fin s ⊕ Fin (n - s)) ⊕ (Fin (s - 1) ⊕ Fin (n - (s - 1)))) : Fin 4 :=
  match u with
  | .inl (.inl _) => 0
  | .inr (.inl _) => 1
  | .inl (.inr _) => 2
  | .inr (.inr _) => 3

private noncomputable def bipartiteSubExtremalQuotient (n s : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![2 * (s : ℝ) - 2, (s : ℝ) - 1, 2 * (n : ℝ) - 2 * (s : ℝ), 3 * (n : ℝ) - 3 * (s : ℝ) + 3],
    ![(s : ℝ), 2 * (s : ℝ) - 4, (n : ℝ) - (s : ℝ), 2 * (n : ℝ) - 2 * (s : ℝ) + 2],
    ![2 * (s : ℝ), (s : ℝ) - 1, 2 * (n : ℝ) - 2 * (s : ℝ) - 2, (n : ℝ) - (s : ℝ) + 1],
    ![3 * (s : ℝ), 2 * (s : ℝ) - 2, (n : ℝ) - (s : ℝ), 2 * (n : ℝ) - 2 * (s : ℝ)]]

private lemma isEquitablePartition_bipartiteSubExtremal {n s : ℕ} (hn : 3 ≤ n) (hs2 : 2 ≤ s)
    (hsn : s ≤ n - 1) :
    Matrix.IsEquitablePartition (bipartiteSubExtremalPart n s) (bipartiteSubExtremalQuotient n s)
      ((bipartiteDefectGraph n s (s - 1)).distanceMatrix ℝ) := by
  rw [Matrix.isEquitablePartition_iff]
  intro u b
  have hp : 1 ≤ s - 1 := by omega
  have hslt : s < n := by omega
  have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hns : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := by rw [Nat.cast_sub (by omega)]
  have hns1 : ((n - (s - 1) : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) + 1 := by
    have heq : n - (s - 1) = n - s + 1 := by omega
    rw [heq, Nat.cast_add, hns, Nat.cast_one]
  let G := bipartiteDefectGraph n s (s - 1)
  have hLHS : ∑ j ∈ Finset.univ.filter (fun j ↦ bipartiteSubExtremalPart n s j = b),
      G.distanceMatrix ℝ u j =
    ((∑ x : Fin s, if bipartiteSubExtremalPart n s (.inl (.inl x)) = b then
        (G.dist u (.inl (.inl x)) : ℝ) else 0) +
      (∑ x : Fin (n - s), if bipartiteSubExtremalPart n s (.inl (.inr x)) = b then
        (G.dist u (.inl (.inr x)) : ℝ) else 0)) +
    ((∑ x : Fin (s - 1), if bipartiteSubExtremalPart n s (.inr (.inl x)) = b then
        (G.dist u (.inr (.inl x)) : ℝ) else 0) +
      (∑ x : Fin (n - (s - 1)), if bipartiteSubExtremalPart n s (.inr (.inr x)) = b then
        (G.dist u (.inr (.inr x)) : ℝ) else 0)) := by
    simp only [distanceMatrix_apply]
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [hLHS]
  let hd := bipartiteDefectGraph_dist_eq hp hslt
  rcases u with (a | a) | (a | a) <;> fin_cases b
  · simp [G, bipartiteSubExtremalPart, hd, Nat.cast_ite, sum_fin_ite_eq (by omega : 1 ≤ s) a 2,
      bipartiteSubExtremalQuotient]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hs1]
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns1]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hs1]
  · simp [G, bipartiteSubExtremalPart, hd, Nat.cast_ite,
      sum_fin_ite_eq (by omega : 1 ≤ n - s) a 2, hns, bipartiteSubExtremalQuotient]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns1]
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient]
  · simp [G, bipartiteSubExtremalPart, hd, Nat.cast_ite, sum_fin_ite_eq hp a 2, hs1,
      bipartiteSubExtremalQuotient]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns]
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns1]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hs1]; ring
  · simp [G, bipartiteSubExtremalPart, hd, bipartiteSubExtremalQuotient, hns]
  · simp [G, bipartiteSubExtremalPart, hd, Nat.cast_ite,
      sum_fin_ite_eq (by omega : 1 ≤ n - (s - 1)) a 2, hns1, bipartiteSubExtremalQuotient]; ring

/-- Monic quartic characteristic polynomial $f(\lambda)$ of the 4-part equitable quotient matrix of
$B_{s,s-1}$ (`main.tex`, lines 529–530). -/
noncomputable def bipartiteSubExtremalPoly (n s : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 4 + Polynomial.C (-4 * (n : ℝ) + 8) * Polynomial.X ^ 3 +
    Polynomial.C (3 * (n : ℝ) ^ 2 - 8 * (n : ℝ) * (s : ℝ) + 8 * (s : ℝ) ^ 2 - 24 * (n : ℝ) -
        8 * (s : ℝ) + 24) * Polynomial.X ^ 2 +
    Polynomial.C (8 * (n : ℝ) ^ 2 * (s : ℝ) - 8 * (n : ℝ) * (s : ℝ) ^ 2 + 12 * (n : ℝ) ^ 2 -
        32 * (n : ℝ) * (s : ℝ) + 40 * (s : ℝ) ^ 2 - 48 * (n : ℝ) - 40 * (s : ℝ) + 32) *
      Polynomial.X +
    Polynomial.C (-12 * (n : ℝ) ^ 2 * (s : ℝ) ^ 2 + 24 * (s : ℝ) ^ 3 * (n : ℝ) -
        12 * (s : ℝ) ^ 4 + 28 * (n : ℝ) ^ 2 * (s : ℝ) - 52 * (n : ℝ) * (s : ℝ) ^ 2 +
        24 * (s : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 - 20 * (s : ℝ) * (n : ℝ) + 36 * (s : ℝ) ^ 2 -
        32 * (n : ℝ) - 48 * (s : ℝ) + 16)

/-- Definitional expansion of `bipartiteSubExtremalPoly`. -/
theorem bipartiteSubExtremalPoly_def (n s : ℕ) :
    bipartiteSubExtremalPoly n s =
      Polynomial.X ^ 4 + Polynomial.C (-4 * (n : ℝ) + 8) * Polynomial.X ^ 3 +
        Polynomial.C (3 * (n : ℝ) ^ 2 - 8 * (n : ℝ) * (s : ℝ) + 8 * (s : ℝ) ^ 2 - 24 * (n : ℝ) -
            8 * (s : ℝ) + 24) * Polynomial.X ^ 2 +
        Polynomial.C (8 * (n : ℝ) ^ 2 * (s : ℝ) - 8 * (n : ℝ) * (s : ℝ) ^ 2 + 12 * (n : ℝ) ^ 2 -
            32 * (n : ℝ) * (s : ℝ) + 40 * (s : ℝ) ^ 2 - 48 * (n : ℝ) - 40 * (s : ℝ) + 32) *
          Polynomial.X +
        Polynomial.C (-12 * (n : ℝ) ^ 2 * (s : ℝ) ^ 2 + 24 * (s : ℝ) ^ 3 * (n : ℝ) -
            12 * (s : ℝ) ^ 4 + 28 * (n : ℝ) ^ 2 * (s : ℝ) - 52 * (n : ℝ) * (s : ℝ) ^ 2 +
            24 * (s : ℝ) ^ 3 + 12 * (n : ℝ) ^ 2 - 20 * (s : ℝ) * (n : ℝ) + 36 * (s : ℝ) ^ 2 -
            32 * (n : ℝ) - 48 * (s : ℝ) + 16) := by rfl

/-- For $3 \le n$ and $2 \le s \le n - 1$, $\lambda_1(D(B_{s,s-1}))$ is the greatest real root of
`bipartiteSubExtremalPoly n s` (`main.tex`, line 531). -/
theorem isGreatest_isRoot_bipartiteSubExtremalPoly {n s : ℕ} (hn : 3 ≤ n) (hs2 : 2 ≤ s)
    (hsn : s ≤ n - 1) :
    IsGreatest {μ : ℝ | (bipartiteSubExtremalPoly n s).IsRoot μ}
      (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius := by
  have : Nonempty ((Fin s ⊕ Fin (n - s)) ⊕ (Fin (s - 1) ⊕ Fin (n - (s - 1)))) :=
    ⟨.inl (.inl ⟨0, by omega⟩)⟩
  have hsurj : Function.Surjective (bipartiteSubExtremalPart n s) := fun b ↦ by
    fin_cases b
    · exact ⟨.inl (.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨.inr (.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨0, by omega⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨0, by omega⟩), rfl⟩
  have hgreat :=
    (bipartiteDefectGraph n s (s - 1)).isGreatest_isRoot_charpoly_distanceSpecRadius
      hsurj (isEquitablePartition_bipartiteSubExtremal hn hs2 hsn)
  have hchar : (bipartiteSubExtremalQuotient n s).charpoly = bipartiteSubExtremalPoly n s := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_four]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    simp [bipartiteSubExtremalQuotient, bipartiteSubExtremalPoly, map_ofNat]
    ring
  rwa [hchar] at hgreat

/-- Monic quartic quotient polynomial $q(\lambda)$ of the extremal bipartite graph $B_{n-1,n-2}$
(`main.tex`, line 532). -/
noncomputable def bipartiteExtremalPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 4 + Polynomial.C (-4 * (n : ℝ) + 8) * Polynomial.X ^ 3 +
    Polynomial.C (3 * (n : ℝ) ^ 2 - 40 * (n : ℝ) + 40) * Polynomial.X ^ 2 +
    Polynomial.C (28 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 112) * Polynomial.X +
    Polynomial.C (20 * (n : ℝ) ^ 2 - 88 * (n : ℝ) + 64)

/-- Definitional expansion of `bipartiteExtremalPoly`. -/
theorem bipartiteExtremalPoly_def (n : ℕ) :
    bipartiteExtremalPoly n =
      Polynomial.X ^ 4 + Polynomial.C (-4 * (n : ℝ) + 8) * Polynomial.X ^ 3 +
        Polynomial.C (3 * (n : ℝ) ^ 2 - 40 * (n : ℝ) + 40) * Polynomial.X ^ 2 +
        Polynomial.C (28 * (n : ℝ) ^ 2 - 144 * (n : ℝ) + 112) * Polynomial.X +
        Polynomial.C (20 * (n : ℝ) ^ 2 - 88 * (n : ℝ) + 64) := by rfl

/-- Specializing `bipartiteSubExtremalPoly n s` at $s = n - 1$ ($n \ge 1$) yields
`bipartiteExtremalPoly n`. -/
theorem bipartiteSubExtremalPoly_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    bipartiteSubExtremalPoly n (n - 1) = bipartiteExtremalPoly n := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [bipartiteSubExtremalPoly_def, bipartiteExtremalPoly_def, hn1]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]
  ring

/-- For every $n \ge 3$, $\lambda_1(D(B_{n-1,n-2}))$ is the greatest real root of
`bipartiteExtremalPoly n` (`main.tex`, line 532). -/
theorem isGreatest_isRoot_bipartiteExtremalPoly {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {μ : ℝ | (bipartiteExtremalPoly n).IsRoot μ}
      (bipartiteExtremalGraph n).distanceSpecRadius := by
  have hgreat := isGreatest_isRoot_bipartiteSubExtremalPoly hn (s := n - 1) (by omega) (by omega)
  rw [bipartiteSubExtremalPoly_sub_one_eq (by omega)] at hgreat
  rw [bipartiteExtremalGraph_def]
  have e : bipartiteDefectGraph n (n - 1) (n - 1 - 1) ≃g
      bipartiteDefectGraph n (n - 1) (n - 2) :=
    bipartiteDefectGraphIsoOfEq rfl (by omega)
  rwa [e.distanceSpecRadius_eq] at hgreat

/-- Twice the Wiener index of $B_{n-1,n-2}$ equals $6n^2 + 4n - 8$ for every $n \ge 3$
(exact formula underlying `main.tex`, line 539). -/
theorem two_mul_wienerIndex_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * (wienerIndex (bipartiteExtremalGraph n) : ℝ) =
      6 * (n : ℝ) ^ 2 + 4 * (n : ℝ) - 8 := by
  have hcast := congrArg (Nat.cast (R := ℝ))
    (two_mul_wienerIndex_eq_sum_dist (bipartiteExtremalGraph n))
  push_cast at hcast
  rw [hcast, bipartiteExtremalGraph_def, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hp : 1 ≤ n - 2 := by omega
  have hslt : n - 1 < n := by omega
  let hd := bipartiteDefectGraph_dist_eq hp hslt
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hnn1 : ((n - (n - 1) : ℕ) : ℝ) = 1 := by
    rw [show n - (n - 1) = 1 by omega, Nat.cast_one]
  have hnn2 : ((n - (n - 2) : ℕ) : ℝ) = 2 := by
    rw [show n - (n - 2) = 2 by omega, Nat.cast_ofNat]
  have hrow : ∀ u, (∑ v : (Fin (n - 1) ⊕ Fin (n - (n - 1))) ⊕
        (Fin (n - 2) ⊕ Fin (n - (n - 2))),
      ((bipartiteDefectGraph n (n - 1) (n - 2)).dist u v : ℝ)) =
      match u with
      | .inl (.inl _) => 3 * (n : ℝ) + 2
      | .inl (.inr _) => 3 * (n : ℝ) - 2
      | .inr (.inl _) => 3 * (n : ℝ) - 2
      | .inr (.inr _) => 5 * (n : ℝ) - 4 := fun u ↦ by
    rcases u with (a | a) | (a | a) <;>
      simp only [Fintype.sum_sum_type, hd, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, sum_fin_ite_eq (by omega : 1 ≤ n - 1),
        sum_fin_ite_eq (by omega : 1 ≤ n - (n - 1)),
        sum_fin_ite_eq (by omega : 1 ≤ n - 2),
        sum_fin_ite_eq (by omega : 1 ≤ n - (n - 2)),
        Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Nat.cast_add, nsmul_eq_mul, hn1, hn2, hnn1, hnn2] <;> ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hn1, hn2, hnn1, hnn2]
  ring

/-- Exact average distance of $B_{n-1,n-2}$ for every $n \ge 3$ (repairing the formula on
`main.tex`, line 539): $\frac{2W(B_{n-1,n-2})}{2n} = 3n + 2 - \frac{4}{n}$. -/
theorem two_mul_wienerIndex_div_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * (wienerIndex (bipartiteExtremalGraph n) : ℝ) / (2 * (n : ℝ)) =
      3 * (n : ℝ) + 2 - 4 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [two_mul_wienerIndex_bipartiteExtremalGraph hn]
  field_simp [hn0]
  ring

/-- Counterexample at $n = 3$ to the formula $\frac{2W(B_{n-1,n-2})}{2n} = 2n + 5 - \frac{6}{n}$
stated on `main.tex`, line 539: $B_{2,1}$ is a connected balanced bipartite graph of order
$2 \cdot 3$ with $2W(B_{2,1}) = 58$, so $\frac{2W(B_{2,1})}{6} = \frac{29}{3} \ne 9$. -/
theorem counterexample_wienerIndex_bipartiteExtremalGraph_three :
    (bipartiteExtremalGraph 3).Connected ∧
    IsBalancedBipartite (bipartiteExtremalGraph 3) ∧
    Fintype.card ((Fin (3 - 1) ⊕ Fin (3 - (3 - 1))) ⊕
      (Fin (3 - 2) ⊕ Fin (3 - (3 - 2)))) = 2 * 3 ∧
    2 * (wienerIndex (bipartiteExtremalGraph 3) : ℝ) = 58 ∧
    2 * (wienerIndex (bipartiteExtremalGraph 3) : ℝ) / (2 * (3 : ℝ)) ≠
      2 * (3 : ℝ) + 5 - 6 / (3 : ℝ) := by
  refine ⟨connected_bipartiteExtremalGraph (by decide),
    isBalancedBipartite_bipartiteExtremalGraph 3, by simp, ?_, ?_⟩
  · have h := two_mul_wienerIndex_bipartiteExtremalGraph (n := 3) (by decide)
    norm_num at h
    exact h
  · have h := two_mul_wienerIndex_div_bipartiteExtremalGraph (n := 3) (by decide)
    norm_num at h ⊢
    linarith

/-- For every $n \ge 3$, $2n < \lambda_1(D(B_{n-1,n-2}))$ (`main.tex`, line 539). -/
theorem two_mul_lt_distanceSpecRadius_bipartiteExtremalGraph {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ) < (bipartiteExtremalGraph n).distanceSpecRadius := by
  have hgreat := isGreatest_isRoot_bipartiteExtremalPoly hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have heval_lt : (bipartiteExtremalPoly n).eval (2 * (n : ℝ)) < 0 := by
    simp only [bipartiteExtremalPoly_def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]
  have hex_root :
      ∃ r ∈ Set.Icc (2 * (n : ℝ)) (4 * (n : ℝ)),
        (bipartiteExtremalPoly n).eval r = 0 := by
    refine intermediate_value_Icc (by linarith)
      (bipartiteExtremalPoly n).continuous.continuousOn ⟨heval_lt.le, ?_⟩
    simp only [bipartiteExtremalPoly_def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]
  obtain ⟨r, ⟨hr_ge, _⟩, hr_zero⟩ := hex_root
  have hr_ne : r ≠ 2 * (n : ℝ) := fun h ↦ heval_lt.ne (h ▸ hr_zero)
  exact (lt_of_le_of_ne hr_ge hr_ne.symm).trans_le (hgreat.2 (Polynomial.IsRoot.def.mpr hr_zero))

private lemma bipartiteSubExtremalPoly_eval_sub_bipartiteExtremalPoly_eval
    (n s : ℕ) (ρ : ℝ) :
    (bipartiteSubExtremalPoly n s).eval ρ - (bipartiteExtremalPoly n).eval ρ =
      ((s : ℝ) - 2) * ((s : ℝ) - ((n : ℝ) - 1)) *
        (8 * ρ ^ 2 - 8 * ((n : ℝ) - 5) * ρ - 12 * (s : ℝ) ^ 2 +
          (12 * (n : ℝ) + 12) * (s : ℝ) - 4 * (n : ℝ) + 24) := by
  simp only [bipartiteSubExtremalPoly_def, bipartiteExtremalPoly_def, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- **Claim 2 of the proof of Theorem 1.2** (`main.tex`, lines 513–559): for $3 \le n$ and
$2 \le s \le n - 1$, $\lambda_1(D(B_{n-1,n-2})) \le \lambda_1(D(B_{s,s-1}))$, with equality if
and only if $B_{s,s-1} \cong B_{n-1,n-2}$. -/
theorem claim_bppm_two {n s : ℕ} (hn : 3 ≤ n) (hs2 : 2 ≤ s) (hsn : s ≤ n - 1) :
    (bipartiteExtremalGraph n).distanceSpecRadius ≤
        (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius ∧
      ((bipartiteDefectGraph n s (s - 1)).distanceSpecRadius =
          (bipartiteExtremalGraph n).distanceSpecRadius ↔
        Nonempty (bipartiteDefectGraph n s (s - 1) ≃g bipartiteExtremalGraph n)) := by
  by_cases hs_eq2 : s = 2
  · subst hs_eq2
    obtain ⟨e⟩ := bipartiteDefectGraph_two_one_iso_bipartiteExtremalGraph hn
    exact ⟨e.distanceSpecRadius_eq.symm.le,
      ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.distanceSpecRadius_eq⟩⟩
  · by_cases hs_eqn1 : s = n - 1
    · have e : bipartiteDefectGraph n s (s - 1) ≃g bipartiteExtremalGraph n := by
        rw [bipartiteExtremalGraph_def]
        exact bipartiteDefectGraphIsoOfEq hs_eqn1 (by omega)
      exact ⟨e.distanceSpecRadius_eq.symm.le,
        ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.distanceSpecRadius_eq⟩⟩
    · have hs3 : 3 ≤ s := by omega
      have hsn2 : s ≤ n - 2 := by omega
      let ρ := (bipartiteExtremalGraph n).distanceSpecRadius
      have hρ_root : (bipartiteExtremalPoly n).eval ρ = 0 :=
        Polynomial.IsRoot.def.mp (isGreatest_isRoot_bipartiteExtremalPoly hn).1
      have hρ_gt : 2 * (n : ℝ) < ρ := two_mul_lt_distanceSpecRadius_bipartiteExtremalGraph hn
      let δ : ℝ := ρ - 2 * (n : ℝ)
      let m : ℝ := (s : ℝ) - 3
      let k : ℝ := (n : ℝ) - 2 - (s : ℝ)
      have hδ : 0 < δ := sub_pos.mpr hρ_gt
      have hm : 0 ≤ m := by
        have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
        linarith
      have hk : 0 ≤ k := by
        have : (s + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s + 2 ≤ n)
        linarith
      have hs_val : (s : ℝ) = m + 3 := by dsimp [m]; ring
      have hn_val : (n : ℝ) = m + k + 5 := by dsimp [m, k]; ring
      have hρ_val : ρ = 2 * (m + k + 5) + δ := by dsimp [δ]; rw [hn_val]; ring
      have heval_lt : (bipartiteSubExtremalPoly n s).eval ρ < 0 := by
        have hdiff := bipartiteSubExtremalPoly_eval_sub_bipartiteExtremalPoly_eval n s ρ
        rw [hρ_root, sub_zero] at hdiff
        have hfac1 : 0 < (s : ℝ) - 2 := by rw [hs_val]; linarith
        have hfac2 : (s : ℝ) - ((n : ℝ) - 1) < 0 := by rw [hs_val, hn_val]; linarith
        have hfac3 : 0 < 8 * ρ ^ 2 - 8 * ((n : ℝ) - 5) * ρ - 12 * (s : ℝ) ^ 2 +
            (12 * (n : ℝ) + 12) * (s : ℝ) - 4 * (n : ℝ) + 24 := by
          have hid : 8 * ρ ^ 2 - 8 * ((n : ℝ) - 5) * ρ - 12 * (s : ℝ) ^ 2 +
              (12 * (n : ℝ) + 12) * (s : ℝ) - 4 * (n : ℝ) + 24 =
              8 * δ ^ 2 + (24 * m + 24 * k + 160) * δ +
                16 * m ^ 2 + 16 * k ^ 2 + 44 * m * k + 272 * m + 272 * k + 912 := by
            rw [hs_val, hn_val, hρ_val]; ring
          rw [hid]; positivity
        rw [hdiff]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac1 hfac2) hfac3
      have heval_pos : 0 < (bipartiteSubExtremalPoly n s).eval (ρ + 2 * (n : ℝ)) := by
        have hid : (bipartiteSubExtremalPoly n s).eval (ρ + 2 * (n : ℝ)) =
            28652 + 19536 * k + 5796 * k ^ 2 + 848 * k ^ 3 + 48 * k ^ 4 + 19536 * m +
              8268 * m * k + 1380 * m * k ^ 2 + 96 * m * k ^ 3 + 5796 * m ^ 2 +
              1380 * m ^ 2 * k + 84 * m ^ 2 * k ^ 2 + 848 * m ^ 3 + 96 * m ^ 3 * k +
              48 * m ^ 4 + 13972 * δ + 7320 * δ * k + 1356 * δ * k ^ 2 + 88 * δ * k ^ 3 +
              7320 * δ * m + 2392 * δ * m * k + 208 * δ * m * k ^ 2 + 1356 * δ * m ^ 2 +
              208 * δ * m ^ 2 * k + 88 * δ * m ^ 3 + 1587 * δ ^ 2 + 558 * δ ^ 2 * k +
              51 * δ ^ 2 * k ^ 2 + 558 * δ ^ 2 * m + 94 * δ ^ 2 * m * k + 51 * δ ^ 2 * m ^ 2 +
              68 * δ ^ 3 + 12 * δ ^ 3 * k + 12 * δ ^ 3 * m + δ ^ 4 := by
          simp only [bipartiteSubExtremalPoly_def, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
          rw [hs_val, hn_val, hρ_val]
          ring
        rw [hid]; positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨r, ⟨hr_ge, _⟩, hr_zero⟩ := intermediate_value_Icc (by linarith)
        (bipartiteSubExtremalPoly n s).continuous.continuousOn ⟨heval_lt.le, heval_pos.le⟩
      have hr_ne : r ≠ ρ := fun h ↦ heval_lt.ne (h ▸ hr_zero)
      have hgreat := isGreatest_isRoot_bipartiteSubExtremalPoly hn hs2 hsn
      have hlt : ρ < (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius :=
        (lt_of_le_of_ne hr_ge hr_ne.symm).trans_le (hgreat.2 (Polynomial.IsRoot.def.mpr hr_zero))
      refine ⟨hlt.le, ⟨fun heq ↦ absurd heq.symm hlt.ne, fun ⟨e⟩ ↦ ?_⟩⟩
      exact absurd e.distanceSpecRadius_eq.symm hlt.ne

/-! ### 4. Proof of Theorem 1.2 (`theorem_bppm`) -/

private lemma card_coe_eq_ncard {V : Type*} (A : Set V) [Fintype A] :
    Fintype.card A = A.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **Theorem 1.2 for an explicit balanced bipartition** (`main.tex`, lines 212–215, 496–560):
if $G$ is a connected bipartite graph with parts $X, Y$ of cardinality $n \ge 3$ and
$\lambda_1(D(G)) \le \lambda_1(D(B_{n-1,n-2}))$, then either $G$ has a perfect matching or
$G \cong B_{n-1,n-2}$. -/
theorem theorem_bppm_of_isBipartiteWith {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X Y : Set V} {n : ℕ} (hconn : G.Connected) (hBip : G.IsBipartiteWith X Y)
    (hX : X.ncard = n) (hY : Y.ncard = n) (hn : 3 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (bipartiteExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨ Nonempty (G ≃g bipartiteExtremalGraph n) := by
  classical
  have hcard_ge : n ≤ Fintype.card V := by
    have hle := Set.ncard_le_ncard (Set.subset_univ X) (Set.toFinite _)
    simpa [hX] using hle
  have hunion : X ∪ Y = Set.univ :=
    isBipartiteWith_union_eq_univ_of_connected hconn (by omega) hBip
  have hcardV : Fintype.card V = 2 * n := by
    have hu : (Set.univ : Set V).ncard = Fintype.card V := by simp
    rw [← hu, ← hunion, Set.ncard_union_eq hBip.disjoint (Set.toFinite X) (Set.toFinite Y),
      hX, hY]
    omega
  by_cases hPM : ∃ M : G.Subgraph, M.IsPerfectMatching
  · exact Or.inl hPM
  · refine Or.inr ?_
    have hnoX : ¬ ∃ M : G.Subgraph, X ⊆ M.verts ∧ M.IsMatching := by
      rintro ⟨M, hXM, hM⟩
      apply hPM
      choose mate hmate using fun x : X ↦ (hM (hXM x.2)).exists
      let f : X → Y := fun x ↦
        ⟨mate x, hBip.mem_of_mem_adj x.2 (M.adj_sub (hmate x))⟩
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ hfx
        have hm : mate x₁ = mate x₂ := congrArg Subtype.val hfx
        exact Subtype.ext (hM.eq_of_adj_right (hmate x₁) (hm ▸ hmate x₂))
      have hf_card : Fintype.card X = Fintype.card Y := by
        rw [card_coe_eq_ncard, card_coe_eq_ncard, hX, hY]
      have hf_surj : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩ |>.2
      have hYM : Y ⊆ M.verts := by
        intro y hy
        obtain ⟨x, hx⟩ := hf_surj ⟨y, hy⟩
        have hmate_y : mate x = y := congrArg Subtype.val hx
        have hadj : M.Adj x.1 y := hmate_y ▸ hmate x
        exact M.edge_vert hadj.symm
      refine ⟨M, hM, fun v ↦ ?_⟩
      rcases Set.eq_univ_iff_forall.mp hunion v with hvX | hvY
      · exact hXM hvX
      · exact hYM hvY
    have hnotHall : ¬ ∀ S ⊆ X, S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard :=
      fun hall ↦ hnoX ((lemma_hall hBip).mpr hall)
    push Not at hnotHall
    obtain ⟨S, hSX, hlt_sp⟩ := hnotHall
    let NS : Set V := ⋃ x ∈ S, G.neighborSet x
    let s : ℕ := S.ncard
    let p : ℕ := NS.ncard
    have hps : p < s := hlt_sp
    have hNSY : NS ⊆ Y := by
      rintro z ⟨_, ⟨x, rfl⟩, _, ⟨hxS, rfl⟩, hadj⟩
      exact hBip.mem_of_mem_adj (hSX hxS) hadj
    have hex_adj : ∀ u : V, ∃ w : V, G.Adj u w := by
      intro u
      obtain ⟨w₀, hw₀⟩ := Fintype.exists_ne_of_one_lt_card (α := V) (by omega) u
      obtain ⟨pw⟩ := hconn u w₀
      cases pw with
      | nil => exact absurd rfl hw₀.symm
      | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
    have hp : 1 ≤ p := by
      by_contra hp0
      have hS_ne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨x₀, hx₀⟩ := hS_ne
      obtain ⟨z, hadj⟩ := hex_adj x₀
      have hzNS : z ∈ NS := Set.mem_biUnion hx₀ hadj
      have hp_pos : 0 < NS.ncard := Set.ncard_pos (Set.toFinite NS) |>.mpr ⟨z, hzNS⟩
      omega
    have hs_le_n : s ≤ n := by
      rw [← hX]
      exact Set.ncard_le_ncard hSX (Set.toFinite X)
    have hsn : s ≤ n - 1 := by
      by_contra hsn'
      have hs_eq_n : s = n := by omega
      have hS_eq_X : S = X := Set.eq_of_subset_of_ncard_le hSX (by rw [hX]; omega) (Set.toFinite X)
      have hnot_Y_sub : ¬ Y ⊆ NS := by
        intro hsub
        have := Set.ncard_le_ncard hsub (Set.toFinite NS)
        omega
      obtain ⟨y₀, hy₀Y, hy₀NS⟩ := Set.not_subset.mp hnot_Y_sub
      obtain ⟨x₀, hadj⟩ := hex_adj y₀
      have hx₀S : x₀ ∈ S := hS_eq_X ▸ hBip.mem_of_mem_adj' hy₀Y hadj.symm
      exact hy₀NS (Set.mem_biUnion hx₀S hadj.symm)
    have hXS_card : Fintype.card ↑(X \ S) = n - s := by
      rw [card_coe_eq_ncard, Set.ncard_sdiff hSX, hX]
    have hYNS_card : Fintype.card ↑(Y \ NS) = n - p := by
      rw [card_coe_eq_ncard, Set.ncard_sdiff hNSY, hY]
    let eS : S ≃ Fin s := Fintype.equivOfCardEq (by rw [card_coe_eq_ncard, Fintype.card_fin])
    let eXS : ↑(X \ S) ≃ Fin (n - s) :=
      Fintype.equivOfCardEq (by rw [hXS_card, Fintype.card_fin])
    let eNS : NS ≃ Fin p := Fintype.equivOfCardEq (by rw [card_coe_eq_ncard, Fintype.card_fin])
    let eYNS : ↑(Y \ NS) ≃ Fin (n - p) :=
      Fintype.equivOfCardEq (by rw [hYNS_card, Fintype.card_fin])
    have memY_of_not_memX : ∀ v : V, v ∉ X → v ∈ Y := fun v hvX ↦ by
      rcases Set.eq_univ_iff_forall.mp hunion v with h | h
      · exact absurd h hvX
      · exact h
    let toBip : V → (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) := fun v ↦
      if hvX : v ∈ X then
        if hvS : v ∈ S then .inl (.inl (eS ⟨v, hvS⟩))
        else .inl (.inr (eXS ⟨v, ⟨hvX, hvS⟩⟩))
      else
        if hvN : v ∈ NS then .inr (.inl (eNS ⟨v, hvN⟩))
        else .inr (.inr (eYNS ⟨v, ⟨memY_of_not_memX v hvX, hvN⟩⟩))
    let fromBip : (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) → V := fun w ↦ match w with
      | .inl (.inl a) => (eS.symm a).1
      | .inl (.inr b) => (eXS.symm b).1
      | .inr (.inl c) => (eNS.symm c).1
      | .inr (.inr d) => (eYNS.symm d).1
    let φ : V ≃ (Fin s ⊕ Fin (n - s)) ⊕ (Fin p ⊕ Fin (n - p)) := {
      toFun := toBip
      invFun := fromBip
      left_inv := fun v ↦ by
        by_cases hvX : v ∈ X
        · by_cases hvS : v ∈ S <;> simp [toBip, fromBip, hvX, hvS]
        · by_cases hvN : v ∈ NS <;> simp [toBip, fromBip, hvX, hvN]
      right_inv := fun w ↦ by
        rcases w with (a | b) | (c | d)
        · have h1 : (eS.symm a).1 ∈ S := (eS.symm a).2
          have h2 : (eS.symm a).1 ∈ X := hSX h1
          simp [toBip, fromBip, h1, h2]
        · have h1 : (eXS.symm b).1 ∈ X := (eXS.symm b).2.1
          have h2 : (eXS.symm b).1 ∉ S := (eXS.symm b).2.2
          simp only [toBip, fromBip, h1, h2, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq]
          exact eXS.apply_symm_apply b
        · have h1 : (eNS.symm c).1 ∈ NS := (eNS.symm c).2
          have h2 : (eNS.symm c).1 ∉ X := Set.disjoint_right.mp hBip.disjoint (hNSY h1)
          simp [toBip, fromBip, h1, h2]
        · have h1 : (eYNS.symm d).1 ∉ NS := (eYNS.symm d).2.2
          have h2 : (eYNS.symm d).1 ∉ X := Set.disjoint_right.mp hBip.disjoint (eYNS.symm d).2.1
          simp only [toBip, fromBip, h1, h2, ↓reduceDIte, Sum.inr.injEq]
          exact eYNS.apply_symm_apply d
    }
    let H : SimpleGraph V := (bipartiteDefectGraph n s p).comap φ
    let isoH : H ≃g bipartiteDefectGraph n s p := { toEquiv := φ, map_rel_iff' := Iff.rfl }
    have hle_GH : G ≤ H := by
      have aux : ∀ {u v : V}, G.Adj u v → u ∈ X → v ∈ Y → H.Adj u v := by
        intro u v hadj huX hvY
        have hvnotX : v ∉ X := Set.disjoint_right.mp hBip.disjoint hvY
        by_cases huS : u ∈ S
        · have hvN : v ∈ NS := Set.mem_biUnion huS hadj
          simp [H, φ, toBip, huX, huS, hvnotX, hvN]
        · by_cases hvN : v ∈ NS <;> simp [H, φ, toBip, huX, huS, hvnotX, hvN]
      intro u v hadj
      rcases hBip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact aux hadj huX hvY
      · exact (aux hadj.symm hvX huY).symm
    have hH_le_G : H.distanceSpecRadius ≤ G.distanceSpecRadius := by
      by_cases hGH : G = H
      · rw [hGH]
      · exact (hconn.distanceSpecRadius_lt_of_lt hle_GH hGH).le
    have hH_eq_Bsp := isoH.distanceSpecRadius_eq
    have hc1 := claim_bppm_one hn hp hps hsn
    have hc2 := claim_bppm_two hn (by omega : 2 ≤ s) hsn
    have heq_GH : H.distanceSpecRadius = G.distanceSpecRadius := by
      linarith [hc1.1, hc2.1]
    have heq_c1 : (bipartiteDefectGraph n s p).distanceSpecRadius =
        (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius := by linarith [hc1.1, hc2.1]
    have heq_c2 : (bipartiteDefectGraph n s (s - 1)).distanceSpecRadius =
        (bipartiteExtremalGraph n).distanceSpecRadius := by linarith [hc1.1, hc2.1]
    have hG_eq_H : G = H := (hconn.distanceSpecRadius_eq_iff_eq_of_le hle_GH).mp heq_GH
    obtain ⟨iso1⟩ := hc1.2.mp heq_c1
    obtain ⟨iso2⟩ := hc2.2.mp heq_c2
    rw [hG_eq_H]
    exact ⟨isoH.trans (iso1.trans iso2)⟩

/-- **Theorem 1.2** (`main.tex`, lines 212–215, 496–560): let $G$ be a connected balanced
bipartite graph of order $2n$ with $n \ge 3$. If
$\lambda_1(D(G)) \le \lambda_1(D(B_{n-1,n-2}))$, then $G$ has a perfect matching unless
$G \cong B_{n-1,n-2}$. -/
theorem theorem_bppm {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hbal : IsBalancedBipartite G) (hcard : Fintype.card V = 2 * n)
    (hn : 3 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (bipartiteExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ∨ Nonempty (G ≃g bipartiteExtremalGraph n) := by
  obtain ⟨X, Y, hBip, hunion, hXY⟩ := (isBalancedBipartite_iff G).mp hbal
  have hsum : X.ncard + Y.ncard = 2 * n := by
    have hu : (Set.univ : Set V).ncard = Fintype.card V := by simp
    rw [← hcard, ← hu, ← hunion,
      Set.ncard_union_eq hBip.disjoint (Set.toFinite X) (Set.toFinite Y)]
  exact theorem_bppm_of_isBipartiteWith hconn hBip (by omega) (by omega) hn hspec

/-- **Theorem 1.2 (iff characterization)** (`main.tex`, lines 212–215): under the hypotheses of
Theorem 1.2, $G$ has a perfect matching if and only if $G \not\cong B_{n-1,n-2}$. -/
theorem theorem_bppm_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hconn : G.Connected) (hbal : IsBalancedBipartite G) (hcard : Fintype.card V = 2 * n)
    (hn : 3 ≤ n)
    (hspec : G.distanceSpecRadius ≤ (bipartiteExtremalGraph n).distanceSpecRadius) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔ ¬ Nonempty (G ≃g bipartiteExtremalGraph n) := by
  refine ⟨fun ⟨M, hM⟩ ⟨e⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · apply not_hasPerfectMatching_bipartiteExtremalGraph hn
    rw [Subgraph.isPerfectMatching_iff] at hM
    choose mate hmate_adj hmate_uniq using hM
    refine ⟨M.map e.toHom, ?_⟩
    rw [Subgraph.isPerfectMatching_iff]
    intro w
    refine ⟨e (mate (e.symm w)), ?_, ?_⟩
    · exact ⟨e.symm w, mate (e.symm w), hmate_adj (e.symm w), e.apply_symm_apply w, rfl⟩
    · rintro z ⟨a, b, hab, ha, hb⟩
      have ha' : a = e.symm w := (e.symm_apply_eq.mpr ha.symm).symm
      subst ha'; subst hb
      exact congrArg e (hmate_uniq (e.symm w) b hab)
  · exact (theorem_bppm hconn hbal hcard hn hspec).resolve_right hnot

/-- Joint non-vacuity witness for `theorem_bppm` and `theorem_bppm_iff` at $n = 3$: both
$B_{2,1}$ (without a perfect matching) and $K_{3,3}$ (with a perfect matching) satisfy all
standing and spectral hypotheses simultaneously. -/
theorem joint_nonvacuity_bipartite_graphs :
    ((bipartiteExtremalGraph 3).Connected ∧
      IsBalancedBipartite (bipartiteExtremalGraph 3) ∧
      Fintype.card ((Fin (3 - 1) ⊕ Fin (3 - (3 - 1))) ⊕
        (Fin (3 - 2) ⊕ Fin (3 - (3 - 2)))) = 2 * 3 ∧
      (bipartiteExtremalGraph 3).distanceSpecRadius ≤
        (bipartiteExtremalGraph 3).distanceSpecRadius ∧
      ¬ ∃ M : (bipartiteExtremalGraph 3).Subgraph, M.IsPerfectMatching) ∧
    ((completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      IsBalancedBipartite (completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Fintype.card (Fin 3 ⊕ Fin 3) = 2 * 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).distanceSpecRadius ≤
        (bipartiteExtremalGraph 3).distanceSpecRadius ∧
      ∃ M : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph, M.IsPerfectMatching) := by
  have hK33_conn : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
    have : Nonempty (Fin 3 ⊕ Fin 3) := ⟨.inl 0⟩
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 3 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable (.inl 0) w := fun w ↦ by
      rcases w with i | j
      · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0)
          (.inr 0))).trans (Adj.reachable (by simp))
      · exact Adj.reachable (by simp)
    exact (h0 u).symm.trans (h0 v)
  have hK33_bal : IsBalancedBipartite (completeBipartiteGraph (Fin 3) (Fin 3)) := by
    rw [isBalancedBipartite_iff]
    refine ⟨Set.range Sum.inl, Set.range Sum.inr, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; exact Sum.inl_ne_inr hb.symm
    · intro u v huv
      rcases u with i | i <;> rcases v with j | j <;> simp at huv
      · exact Or.inl ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      · exact Or.inr ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    · ext u; rcases u with i | j <;> simp
    · rw [Set.ncard_range_of_injective Sum.inl_injective,
        Set.ncard_range_of_injective Sum.inr_injective]
  have hK33_spec : (completeBipartiteGraph (Fin 3) (Fin 3)).distanceSpecRadius ≤
      (bipartiteExtremalGraph 3).distanceSpecRadius := by
    let eL : Fin (3 - 1) ⊕ Fin (3 - (3 - 1)) ≃ Fin 3 :=
      finSumFinEquiv.trans (finCongr (by decide))
    let eR : Fin (3 - 2) ⊕ Fin (3 - (3 - 2)) ≃ Fin 3 :=
      finSumFinEquiv.trans (finCongr (by decide))
    let φ : ((Fin (3 - 1) ⊕ Fin (3 - (3 - 1))) ⊕
        (Fin (3 - 2) ⊕ Fin (3 - (3 - 2)))) ≃ (Fin 3 ⊕ Fin 3) :=
      Equiv.sumCongr eL eR
    let H := (completeBipartiteGraph (Fin 3) (Fin 3)).comap φ
    let isoH : H ≃g completeBipartiteGraph (Fin 3) (Fin 3) :=
      { toEquiv := φ, map_rel_iff' := Iff.rfl }
    have hle : bipartiteExtremalGraph 3 ≤ H := by
      intro u v huv
      rcases u with (a | a) | (a | a) <;> rcases v with (b | b) | (b | b) <;>
        simp [H, φ] at huv ⊢
    have hne : bipartiteExtremalGraph 3 ≠ H := by
      intro heq
      have h0 : ¬ (bipartiteExtremalGraph 3).Adj (.inl (.inl 0)) (.inr (.inr 0)) := by simp
      have h1 : H.Adj (.inl (.inl 0)) (.inr (.inr 0)) := by simp [H, φ]
      exact h0 (heq ▸ h1)
    rw [← isoH.distanceSpecRadius_eq]
    exact ((connected_bipartiteExtremalGraph (by decide : 3 ≤ 3)).distanceSpecRadius_lt_of_lt
      hle hne).le
  have hK33_pm :
      ∃ M : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph, M.IsPerfectMatching := by
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ match u, v with
        | .inl i, .inr j => i = j
        | .inr i, .inl j => i = j
        | _, _ => False
      adj_sub := by
        intro u v huv
        rcases u with i | i <;> rcases v with j | j <;> simp at huv ⊢
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v h ↦ by rcases u with i | i <;> rcases v with j | j <;> simp_all⟩
    }, ?_, fun _ ↦ Set.mem_univ _⟩
    intro v _
    rcases v with i | i
    · refine ⟨.inr i, rfl, fun w hw ↦ ?_⟩
      rcases w with j | j <;> simp_all
    · refine ⟨.inl i, rfl, fun w hw ↦ ?_⟩
      rcases w with j | j <;> simp_all
  refine ⟨⟨connected_bipartiteExtremalGraph (by decide),
      isBalancedBipartite_bipartiteExtremalGraph 3, by simp, le_rfl,
      not_hasPerfectMatching_bipartiteExtremalGraph (by decide)⟩,
    ⟨hK33_conn, hK33_bal, by simp, hK33_spec, hK33_pm⟩⟩

end Papers.arxiv_2101_04324
