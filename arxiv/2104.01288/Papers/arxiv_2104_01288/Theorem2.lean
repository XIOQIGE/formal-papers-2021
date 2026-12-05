module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01288.Preliminaries
public import Papers.arxiv_2104_01288.Polynomials

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Bipartite Spectral Threshold for Perfect Matchings

This module formalizes the balanced bipartite spectral sufficient condition for perfect matchings
from `arXiv:2104.01288`, under standard Lean axioms, using the true `4 × 4` equitable quotient
matrix of the extremal bipartite family `Γ_{s,s-1}` and its amended spectral threshold `κ(n)`.

## Main declarations

* `Papers.arxiv_2104_01288.gammaGraph`: the balanced bipartite graph `Γ_{s,k}` on
  `Fin n ⊕ Fin n` obtained from `K_{n,n}` by deleting all edges between `{inl i | i < s}` and
  `{inr j | k ≤ j}`.
* `Papers.arxiv_2104_01288.gammaPart`, `Papers.arxiv_2104_01288.gammaQuotient`: the `4`-block
  equitable partition of `Γ_{s,s-1}` and its true `4 × 4` quotient matrix of `Q_D(Γ_{s,s-1})`.
* `Papers.arxiv_2104_01288.isEquitablePartition_gammaGraph`,
  `Papers.arxiv_2104_01288.charpoly_gammaQuotient`: proof that `gammaPart n s` is equitable with
  quotient `gammaQuotient n s`, whose characteristic polynomial equals `hGammaPoly n s`.
* `Papers.arxiv_2104_01288.hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa`,
  `Papers.arxiv_2104_01288.bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt`:
  repaired bipartite spectral perfect-matching theorem for connected balanced bipartite graphs
  with `n ≥ 3` vertices per part and `η₁(G) < κ(n)`.
* `Papers.arxiv_2104_01288.nonvacuity_theorem2_completeBipartite_three`,
  `Papers.arxiv_2104_01288.sharpness_theorem2`,
  `Papers.arxiv_2104_01288.counterexample_paper_theorem2`: non-vacuity witness on `K_{3,3}`,
  sharpness on `Γ_{n-1,n-2}`, and a finite counterexample `Γ_{2,1}` to the unamended threshold
  `kappaPaper 3`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (``): `hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa`,
  `bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt`.
* Section 4: `gammaGraph`, `gammaPart`, `gammaQuotient`, `isEquitablePartition_gammaGraph`,
  `charpoly_gammaQuotient`, `distSignlessLapSpectralRadius_gammaGraph_le`,
  `distSignlessLapSpectralRadius_gammaGraph_lt`,
  `kappa_le_distSignlessLapSpectralRadius_gammaGraph`,
  `distSignlessLapSpectralRadius_gammaGraph_extremal`.

## Formalization Notes

In Section 4 of `main.tex`, the `4 × 4` quotient matrix given for
`Q_D(Γ_{s,s-1})` lists `(1, 1)`-entry `7n - 2s - 2` in place of the true value `5n - 2` and
`(3, 4)`-entry `2n - 2s + 3` in place of `2n - 2s + 2` (and similarly at `s = n - 1` lists
`(1, 1)`-entry `5n` instead of `5n - 2` and `(3, 4)`-entry `5` instead of `4`). This alters the
characteristic polynomials `h(x)` and `h̃(x)` and yields the unamended threshold `kappaPaper n` in
Section 1 (``). Using the true quotient matrix `gammaQuotient n s`, the quotient
characteristic polynomial is `hGammaPoly n s` and the sharp threshold is `kappa n` for `n ≥ 3`.
At `n = 3`, the connected balanced bipartite graph `Γ_{2,1}` (`gammaGraph 3 2 1`) has no perfect
matching while satisfying `η₁(Γ_{2,1}) = kappa 3 < 21 < kappaPaper 3`, as formalized in
`counterexample_paper_theorem2`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2104_01288

open SimpleGraph

/-! ### 1. The Bipartite Graph Family `Γ_{s,k}` -/

section GammaGraph

/-- The balanced bipartite graph `Γ_{s,k}` on `Fin n ⊕ Fin n`, obtained from `K_{n,n}` by
deleting edges between `{inl i | i < s}` and `{inr j | k ≤ j}`. -/
def gammaGraph (n s k : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | .inl i, .inr j => ¬ (i.val < s ∧ k ≤ j.val)
    | .inr j, .inl i => ¬ (i.val < s ∧ k ≤ j.val)
    | _, _ => False
  symm := ⟨by
    rintro (i | j) (i' | j') h
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Definitional unfolding of the adjacency relation of `gammaGraph`. -/
theorem gammaGraph_def (n s k : ℕ) (u v : Fin n ⊕ Fin n) :
    (gammaGraph n s k).Adj u v =
      match u, v with
      | .inl i, .inr j => ¬ (i.val < s ∧ k ≤ j.val)
      | .inr j, .inl i => ¬ (i.val < s ∧ k ≤ j.val)
      | _, _ => False :=
  rfl

/-- Adjacency characterization for `gammaGraph`. -/
@[simp, grind =]
theorem gammaGraph_adj (n s k : ℕ) (u v : Fin n ⊕ Fin n) :
    (gammaGraph n s k).Adj u v ↔
      match u, v with
      | .inl i, .inr j => ¬ (i.val < s ∧ k ≤ j.val)
      | .inr j, .inl i => ¬ (i.val < s ∧ k ≤ j.val)
      | _, _ => False :=
  Iff.rfl

/-- Decidability of adjacency in `gammaGraph`. -/
instance instDecidableRelGammaGraphAdj (n s k : ℕ) :
    DecidableRel (gammaGraph n s k).Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (¬ (i.val < s ∧ k ≤ j.val)))
  | .inr j, .inl i => inferInstanceAs (Decidable (¬ (i.val < s ∧ k ≤ j.val)))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- `gammaGraph n s k` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_gammaGraph (n s k : ℕ) :
    (gammaGraph n s k).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    cases h
  mem_of_adj := by
    rintro (i | j) (i' | j') h
    · cases h
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · cases h

/-- `gammaGraph n s k` is a spanning subgraph of `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem gammaGraph_le_completeBipartiteGraph (n s k : ℕ) :
    gammaGraph n s k ≤ completeBipartiteGraph (Fin n) (Fin n) := by
  rintro (i | j) (i' | j') h
  · cases h
  · simp
  · simp
  · cases h

/-- `gammaGraph n s k` is connected whenever `1 ≤ k` and `s < n`. -/
theorem connected_gammaGraph {n s k : ℕ} (hk : 1 ≤ k) (hsn : s < n) :
    (gammaGraph n s k).Connected := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hsn
  let r₀ : Fin n ⊕ Fin n := .inr ⟨0, hn⟩
  let l₀ : Fin n ⊕ Fin n := .inl ⟨s, hsn⟩
  have hreach_r₀ : ∀ u : Fin n ⊕ Fin n, (gammaGraph n s k).Reachable u r₀ := by
    rintro (i | j)
    · have hadj : (gammaGraph n s k).Adj (.inl i) r₀ := by
        simp only [gammaGraph_adj, r₀]
        omega
      exact hadj.reachable
    · have hadj₁ : (gammaGraph n s k).Adj (.inr j) l₀ := by
        simp only [gammaGraph_adj, l₀]
        omega
      have hadj₂ : (gammaGraph n s k).Adj l₀ r₀ := by
        simp only [gammaGraph_adj, l₀, r₀]
        omega
      exact hadj₁.reachable.trans hadj₂.reachable
  have : Nonempty (Fin n ⊕ Fin n) := ⟨r₀⟩
  exact ⟨fun u v => (hreach_r₀ u).trans (hreach_r₀ v).symm⟩

/-- Monotonicity of `gammaGraph n s k` in `k`: increasing `k` only adds edges. -/
theorem gammaGraph_le_of_le {n s k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gammaGraph n s k₁ ≤ gammaGraph n s k₂ := by
  rintro (i | j) (i' | j') h
  · exact h
  · simp only [gammaGraph_adj] at h ⊢
    exact fun ⟨hi, hj⟩ => h ⟨hi, hk.trans hj⟩
  · simp only [gammaGraph_adj] at h ⊢
    exact fun ⟨hi, hj⟩ => h ⟨hi, hk.trans hj⟩
  · exact h

/-- Strict inclusion `gammaGraph n s k₁ < gammaGraph n s k₂` when `1 ≤ s`, `k₁ < k₂`, and
`k₂ ≤ n`. -/
theorem gammaGraph_lt_of_lt {n s k₁ k₂ : ℕ} (hs : 1 ≤ s) (hk₁₂ : k₁ < k₂) (hk₂n : k₂ ≤ n) :
    gammaGraph n s k₁ < gammaGraph n s k₂ := by
  refine lt_of_le_not_ge (gammaGraph_le_of_le hk₁₂.le) fun hle => ?_
  have h0 : 0 < n := by omega
  have hk₁n : k₁ < n := lt_of_lt_of_le hk₁₂ hk₂n
  have hadj₂ : (gammaGraph n s k₂).Adj (.inl ⟨0, h0⟩) (.inr ⟨k₁, hk₁n⟩) := by
    simp only [gammaGraph_adj]
    omega
  have hadj₁ := hle hadj₂
  simp only [gammaGraph_adj] at hadj₁
  omega

/-- Spectral monotonicity along the `k`-parameter: for `1 ≤ k < s < n`,
`η₁(Γ_{s,s-1}) ≤ η₁(Γ_{s,k})`. -/
theorem distSignlessLapSpectralRadius_gammaGraph_le {n s k : ℕ}
    (hk : 1 ≤ k) (hks : k < s) (hsn : s < n) :
    (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius ≤
      (gammaGraph n s k).distSignlessLapSpectralRadius :=
  distSignlessLapSpectralRadius_anti (connected_gammaGraph hk hsn) (gammaGraph_le_of_le (by omega))

/-- Strict spectral monotonicity for `1 ≤ k < s - 1` and `s < n`:
`η₁(Γ_{s,s-1}) < η₁(Γ_{s,k})`. -/
theorem distSignlessLapSpectralRadius_gammaGraph_lt {n s k : ℕ}
    (hk : 1 ≤ k) (hks : k < s - 1) (hsn : s < n) :
    (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius <
      (gammaGraph n s k).distSignlessLapSpectralRadius :=
  distSignlessLapSpectralRadius_strictAnti (connected_gammaGraph hk hsn)
    (gammaGraph_lt_of_lt (by omega) hks (by omega))

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n => j.val < m).card = m := by
  conv_rhs => rw [← Fintype.card_fin m]
  refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    ?_
  intro x _
  exact ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩

private lemma card_filter_le_val {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun j : Fin n => m ≤ j.val).card = n - m := by
  have hnot : (Finset.univ.filter fun j : Fin n => m ≤ j.val) =
      Finset.univ.filter (fun j : Fin n => ¬ j.val < m) := by
    ext j
    simp [not_lt]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j => j.val < m)
  rw [← hnot, card_filter_val_lt hm, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Whenever `k < s ≤ n`, `gammaGraph n s k` has no perfect matching. -/
theorem not_exists_isPerfectMatching_gammaGraph {n s k : ℕ} (hks : k < s) (hsn : s ≤ n) :
    ¬ ∃ M : (gammaGraph n s k).Subgraph, M.IsPerfectMatching := by
  classical
  let X : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let Y : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hX_eq : (X : Set (Fin n ⊕ Fin n)) = Set.range Sum.inl := by
    ext (i | j) <;> simp [X]
  have hY_eq : (Y : Set (Fin n ⊕ Fin n)) = Set.range Sum.inr := by
    ext (i | j) <;> simp [Y]
  have hbip : (gammaGraph n s k).IsBipartiteWith (X : Set (Fin n ⊕ Fin n))
      (Y : Set (Fin n ⊕ Fin n)) := by
    rw [hX_eq, hY_eq]
    exact isBipartiteWith_gammaGraph n s k
  have hXY : (X : Set (Fin n ⊕ Fin n)) ∪ (Y : Set (Fin n ⊕ Fin n)) = Set.univ := by
    ext (i | j) <;> simp [X, Y]
  have hbal : X.card = Y.card := by simp [X, Y]
  rw [hall_perfectMatching_of_balanced hbip hXY hbal]
  push Not
  let S : Finset (Fin n ⊕ Fin n) :=
    (Finset.univ.filter fun i : Fin n => i.val < s).map ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨S, ?_, ?_⟩
  · intro u hu
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hu
    rcases hu with ⟨i, _, rfl⟩
    simp [X]
  · let K : Finset (Fin n ⊕ Fin n) :=
      (Finset.univ.filter fun j : Fin n => j.val < k).map ⟨Sum.inr, Sum.inr_injective⟩
    have hNK : (gammaGraph n s k).neighborsIn Y S ⊆ K := by
      intro y hy
      rw [SimpleGraph.mem_neighborsIn] at hy
      rcases hy with ⟨hyY, x, hxS, hxy⟩
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hxS
      simp only [Y, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hyY
      rcases hxS with ⟨i, hi, rfl⟩
      rcases hyY with ⟨j, rfl⟩
      simp only [gammaGraph_adj] at hxy
      have hj : j.val < k := by omega
      simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨j, hj, rfl⟩
    have hScard : S.card = s := by
      rw [Finset.card_map, card_filter_val_lt hsn]
    have hKcard : K.card ≤ k := by
      rw [Finset.card_map]
      by_cases hkn : k ≤ n
      · exact (card_filter_val_lt hkn).le
      · have hnk : n ≤ k := by omega
        exact (Finset.card_filter_le _ _).trans (by simp [hnk])
    exact lt_of_le_of_lt ((Finset.card_le_card hNK).trans hKcard) (hScard ▸ hks)

end GammaGraph

/-! ### 2. Distances, Transmissions, Quotient Matrix, and Characteristic Polynomial -/

section GammaQuotient

private lemma sum_ite_val_lt {n m : ℕ} (hm : m ≤ n) (a b : ℝ) :
    (∑ j : Fin n, if j.val < m then a else b) = (m : ℝ) * a + ((n - m : ℕ) : ℝ) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hnot : (Finset.univ.filter fun j : Fin n => ¬ j.val < m) =
      Finset.univ.filter fun j : Fin n => m ≤ j.val := by
    ext j
    simp [not_lt]
  rw [hnot, card_filter_val_lt hm, card_filter_le_val hm]

private lemma sum_ite_val_lt_nat {n m : ℕ} (hm : m ≤ n) (a b : ℕ) :
    (∑ j : Fin n, if j.val < m then a else b) = m * a + (n - m) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hnot : (Finset.univ.filter fun j : Fin n => ¬ j.val < m) =
      Finset.univ.filter fun j : Fin n => m ≤ j.val := by
    ext j
    simp [not_lt]
  rw [hnot, card_filter_val_lt hm, card_filter_le_val hm]

/-- Exact distances between left-part vertices in `gammaGraph n s k` (`1 ≤ k`, `s < n`). -/
theorem gammaGraph_dist_inl_inl {n s k : ℕ} (hk : 1 ≤ k) (hsn : s < n) (i i' : Fin n) :
    (gammaGraph n s k).dist (.inl i) (.inl i') = if i = i' then 0 else 2 := by
  split_ifs with hii
  · subst hii
    simp
  · have hn : 0 < n := by omega
    have hadj₁ : (gammaGraph n s k).Adj (.inl i) (.inr ⟨0, hn⟩) := by
      simp only [gammaGraph_adj]
      omega
    have hadj₂ : (gammaGraph n s k).Adj (.inr ⟨0, hn⟩) (.inl i') := by
      simp only [gammaGraph_adj]
      omega
    let p : (gammaGraph n s k).Walk (.inl i) (.inl i') :=
      Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    have hle : (gammaGraph n s k).dist (.inl i) (.inl i') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (gammaGraph n s k).dist (.inl i) (.inl i') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hii]) (by simp)
    omega

/-- Exact distances between right-part vertices in `gammaGraph n s k` (`s < n`). -/
theorem gammaGraph_dist_inr_inr {n s k : ℕ} (hsn : s < n) (j j' : Fin n) :
    (gammaGraph n s k).dist (.inr j) (.inr j') = if j = j' then 0 else 2 := by
  split_ifs with hjj
  · subst hjj
    simp
  · have hadj₁ : (gammaGraph n s k).Adj (.inr j) (.inl ⟨s, hsn⟩) := by
      simp only [gammaGraph_adj]
      omega
    have hadj₂ : (gammaGraph n s k).Adj (.inl ⟨s, hsn⟩) (.inr j') := by
      simp only [gammaGraph_adj]
      omega
    let p : (gammaGraph n s k).Walk (.inr j) (.inr j') :=
      Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil)
    have hle : (gammaGraph n s k).dist (.inr j) (.inr j') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (gammaGraph n s k).dist (.inr j) (.inr j') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hjj]) (by simp)
    omega

/-- Exact distances from left-part to right-part vertices in `gammaGraph n s k`
(`1 ≤ k`, `s < n`). -/
theorem gammaGraph_dist_inl_inr {n s k : ℕ} (hk : 1 ≤ k) (hsn : s < n) (i j : Fin n) :
    (gammaGraph n s k).dist (.inl i) (.inr j) = if i.val < s ∧ k ≤ j.val then 3 else 1 := by
  split_ifs with h
  · have hn : 0 < n := by omega
    have hadj₁ : (gammaGraph n s k).Adj (.inl i) (.inr ⟨0, hn⟩) := by
      simp only [gammaGraph_adj]
      omega
    have hadj₂ : (gammaGraph n s k).Adj (.inr ⟨0, hn⟩) (.inl ⟨s, hsn⟩) := by
      simp only [gammaGraph_adj]
      omega
    have hadj₃ : (gammaGraph n s k).Adj (.inl ⟨s, hsn⟩) (.inr j) := by
      simp only [gammaGraph_adj]
      omega
    let p : (gammaGraph n s k).Walk (.inl i) (.inr j) :=
      Walk.cons hadj₁ (Walk.cons hadj₂ (Walk.cons hadj₃ Walk.nil))
    have hle : (gammaGraph n s k).dist (.inl i) (.inr j) ≤ 3 := by
      simpa [p] using SimpleGraph.dist_le p
    have hge : 3 ≤ (gammaGraph n s k).dist (.inl i) (.inr j) := by
      by_contra hlt
      obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
      have hq_lt : q.length < 3 := by omega
      cases q with
      | @cons _ m _ h₁ q₁ =>
          cases q₁ with
          | nil =>
              simp only [gammaGraph_adj] at h₁
              exact h₁ h
          | @cons _ m₂ _ h₂ q₂ =>
              cases q₂ with
              | nil =>
                  rcases m with i' | j'
                  · simp at h₁
                  · simp at h₂
              | cons _ q₃ =>
                  simp only [Walk.length_cons] at hq_lt
                  omega
    omega
  · rw [SimpleGraph.dist_eq_one_iff_adj]
    simpa [gammaGraph_adj] using h

/-- Exact distances from right-part to left-part vertices in `gammaGraph n s k`
(`1 ≤ k`, `s < n`). -/
theorem gammaGraph_dist_inr_inl {n s k : ℕ} (hk : 1 ≤ k) (hsn : s < n) (j i : Fin n) :
    (gammaGraph n s k).dist (.inr j) (.inl i) = if i.val < s ∧ k ≤ j.val then 3 else 1 := by
  rw [SimpleGraph.dist_comm, gammaGraph_dist_inl_inr hk hsn]

/-- Exact vertex transmissions on the left part of `Γ_{s,s-1}` (`2 ≤ s`, `s < n`). -/
theorem gammaGraph_transmission_inl {n s : ℕ} (hs : 2 ≤ s) (hsn : s < n) (i : Fin n) :
    (gammaGraph n s (s - 1)).transmission (.inl i) =
      if i.val < s then 5 * n - 2 * s else 3 * n - 2 := by
  have hk : 1 ≤ s - 1 := by omega
  have hsn1 : s - 1 ≤ n := by omega
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hleft :
      ∑ i' : Fin n, (gammaGraph n s (s - 1)).dist (.inl i) (.inl i') = (n - 1) * 2 := by
    have hcongr :
        (∑ i' : Fin n, (gammaGraph n s (s - 1)).dist (.inl i) (.inl i')) =
          ∑ i' : Fin n, if i = i' then 0 else 2 :=
      Finset.sum_congr rfl fun i' _ => gammaGraph_dist_inl_inl hk hsn i i'
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have herase :
        ∑ i' ∈ Finset.univ.erase i, (if i = i' then (0 : ℕ) else 2) =
          ∑ _i' ∈ Finset.univ.erase i, 2 :=
      Finset.sum_congr rfl fun i' hi' => by simp [(Finset.mem_erase.mp hi').1.symm]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    simp
  have hright :
      ∑ j : Fin n, (gammaGraph n s (s - 1)).dist (.inl i) (.inr j) =
        if i.val < s then (s - 1) + (n - (s - 1)) * 3 else n := by
    have hcongr :
        (∑ j : Fin n, (gammaGraph n s (s - 1)).dist (.inl i) (.inr j)) =
          ∑ j : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1 :=
      Finset.sum_congr rfl fun j _ => gammaGraph_dist_inl_inr hk hsn i j
    rw [hcongr]
    split_ifs with hi
    · have hswap :
          (∑ j : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1) =
            ∑ j : Fin n, if j.val < s - 1 then 1 else 3 :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : j.val < s - 1
          · simp [hi, show ¬ (s - 1 ≤ j.val) by omega]
          · simp [hi, show s - 1 ≤ j.val by omega, hj]
      rw [hswap, sum_ite_val_lt_nat hsn1]
      ring
    · have hzero :
          (∑ j : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1) = ∑ _j : Fin n, 1 :=
        Finset.sum_congr rfl fun j _ => by simp [hi]
      rw [hzero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
  rw [hleft, hright]
  split_ifs <;> omega

/-- Exact vertex transmissions on the right part of `Γ_{s,s-1}` (`2 ≤ s`, `s < n`). -/
theorem gammaGraph_transmission_inr {n s : ℕ} (hs : 2 ≤ s) (hsn : s < n) (j : Fin n) :
    (gammaGraph n s (s - 1)).transmission (.inr j) =
      if j.val < s - 1 then 3 * n - 2 else 3 * n + 2 * s - 2 := by
  have hk : 1 ≤ s - 1 := by omega
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  have hright :
      ∑ j' : Fin n, (gammaGraph n s (s - 1)).dist (.inr j) (.inr j') = (n - 1) * 2 := by
    have hcongr :
        (∑ j' : Fin n, (gammaGraph n s (s - 1)).dist (.inr j) (.inr j')) =
          ∑ j' : Fin n, if j = j' then 0 else 2 :=
      Finset.sum_congr rfl fun j' _ => gammaGraph_dist_inr_inr hsn j j'
    rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase :
        ∑ j' ∈ Finset.univ.erase j, (if j = j' then (0 : ℕ) else 2) =
          ∑ _j' ∈ Finset.univ.erase j, 2 :=
      Finset.sum_congr rfl fun j' hj' => by simp [(Finset.mem_erase.mp hj').1.symm]
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]
    simp
  have hleft :
      ∑ i : Fin n, (gammaGraph n s (s - 1)).dist (.inr j) (.inl i) =
        if j.val < s - 1 then n else s * 3 + (n - s) * 1 := by
    have hcongr :
        (∑ i : Fin n, (gammaGraph n s (s - 1)).dist (.inr j) (.inl i)) =
          ∑ i : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1 :=
      Finset.sum_congr rfl fun i _ => gammaGraph_dist_inr_inl hk hsn j i
    rw [hcongr]
    split_ifs with hj
    · have hone :
          (∑ i : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1) = ∑ _i : Fin n, 1 :=
        Finset.sum_congr rfl fun i _ => by simp [Nat.not_le_of_lt hj]
      rw [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    · have hjle : s - 1 ≤ j.val := not_lt.mp hj
      have hswap :
          (∑ i : Fin n, if i.val < s ∧ s - 1 ≤ j.val then 3 else 1) =
            ∑ i : Fin n, if i.val < s then 3 else 1 :=
        Finset.sum_congr rfl fun i _ => by simp [hjle]
      rw [hswap, sum_ite_val_lt_nat hsn.le]
  rw [hleft, hright]
  split_ifs <;> omega

/-- The canonical 4-block partition of `Fin n ⊕ Fin n` into `S`, `X \ S`, `N(S)`, and `Y \ N(S)`
for `Γ_{s,s-1}`. -/
def gammaPart (n s : ℕ) : Fin n ⊕ Fin n → Fin 4
  | .inl i => if i.val < s then 0 else 1
  | .inr j => if j.val < s - 1 then 2 else 3

/-- Definitional unfolding of `gammaPart`. -/
theorem gammaPart_def (n s : ℕ) (u : Fin n ⊕ Fin n) :
    gammaPart n s u =
      match u with
      | .inl i => if i.val < s then 0 else 1
      | .inr j => if j.val < s - 1 then 2 else 3 :=
  rfl

/-- Coordinate characterization of `gammaPart`. -/
@[simp, grind =]
theorem gammaPart_apply (n s : ℕ) (u : Fin n ⊕ Fin n) :
    gammaPart n s u =
      match u with
      | .inl i => if i.val < s then 0 else 1
      | .inr j => if j.val < s - 1 then 2 else 3 :=
  rfl

/-- `gammaPart n s` is surjective whenever `2 ≤ s` and `s < n`. -/
theorem gammaPart_surjective {n s : ℕ} (hs : 2 ≤ s) (hsn : s < n) :
    Function.Surjective (gammaPart n s) := by
  intro b
  have hn : 0 < n := by omega
  fin_cases b
  · exact ⟨.inl ⟨0, hn⟩, by simp [gammaPart, show 0 < s by omega]⟩
  · exact ⟨.inl ⟨s, hsn⟩, by simp [gammaPart]⟩
  · exact ⟨.inr ⟨0, hn⟩, by simp [gammaPart, show 0 < s - 1 by omega]⟩
  · exact ⟨.inr ⟨s - 1, by omega⟩, by simp [gammaPart]⟩

/-- The true `4 × 4` equitable quotient matrix of `Q_D(Γ_{s,s-1})` with respect to `gammaPart`. -/
noncomputable def gammaQuotient (n s : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 5 * (n : ℝ) - 2
    | 0, 1 => 2 * (n : ℝ) - 2 * s
    | 0, 2 => (s : ℝ) - 1
    | 0, 3 => 3 * (n : ℝ) - 3 * s + 3
    | 1, 0 => 2 * (s : ℝ)
    | 1, 1 => 5 * (n : ℝ) - 2 * s - 4
    | 1, 2 => (s : ℝ) - 1
    | 1, 3 => (n : ℝ) - s + 1
    | 2, 0 => (s : ℝ)
    | 2, 1 => (n : ℝ) - s
    | 2, 2 => 3 * (n : ℝ) + 2 * s - 6
    | 2, 3 => 2 * (n : ℝ) - 2 * s + 2
    | 3, 0 => 3 * (s : ℝ)
    | 3, 1 => (n : ℝ) - s
    | 3, 2 => 2 * (s : ℝ) - 2
    | 3, 3 => 5 * (n : ℝ) - 2

/-- Definitional unfolding of `gammaQuotient`. -/
theorem gammaQuotient_def (n s : ℕ) :
    gammaQuotient n s =
      Matrix.of fun i j =>
        match i, j with
        | 0, 0 => 5 * (n : ℝ) - 2
        | 0, 1 => 2 * (n : ℝ) - 2 * s
        | 0, 2 => (s : ℝ) - 1
        | 0, 3 => 3 * (n : ℝ) - 3 * s + 3
        | 1, 0 => 2 * (s : ℝ)
        | 1, 1 => 5 * (n : ℝ) - 2 * s - 4
        | 1, 2 => (s : ℝ) - 1
        | 1, 3 => (n : ℝ) - s + 1
        | 2, 0 => (s : ℝ)
        | 2, 1 => (n : ℝ) - s
        | 2, 2 => 3 * (n : ℝ) + 2 * s - 6
        | 2, 3 => 2 * (n : ℝ) - 2 * s + 2
        | 3, 0 => 3 * (s : ℝ)
        | 3, 1 => (n : ℝ) - s
        | 3, 2 => 2 * (s : ℝ) - 2
        | 3, 3 => 5 * (n : ℝ) - 2 :=
  rfl

/-- Entrywise evaluation formula for `gammaQuotient`. -/
@[simp, grind =]
theorem gammaQuotient_apply (n s : ℕ) (i j : Fin 4) :
    gammaQuotient n s i j =
      match i, j with
      | 0, 0 => 5 * (n : ℝ) - 2
      | 0, 1 => 2 * (n : ℝ) - 2 * s
      | 0, 2 => (s : ℝ) - 1
      | 0, 3 => 3 * (n : ℝ) - 3 * s + 3
      | 1, 0 => 2 * (s : ℝ)
      | 1, 1 => 5 * (n : ℝ) - 2 * s - 4
      | 1, 2 => (s : ℝ) - 1
      | 1, 3 => (n : ℝ) - s + 1
      | 2, 0 => (s : ℝ)
      | 2, 1 => (n : ℝ) - s
      | 2, 2 => 3 * (n : ℝ) + 2 * s - 6
      | 2, 3 => 2 * (n : ℝ) - 2 * s + 2
      | 3, 0 => 3 * (s : ℝ)
      | 3, 1 => (n : ℝ) - s
      | 3, 2 => 2 * (s : ℝ) - 2
      | 3, 3 => 5 * (n : ℝ) - 2 :=
  rfl

private lemma sum_filter_gammaPart_inl_eq {n s : ℕ} (b : Fin 4) (f : Fin n → ℝ) :
    (∑ i : Fin n, if gammaPart n s (.inl i) = b then f i else 0) =
      match b with
      | 0 => ∑ i : Fin n, if i.val < s then f i else 0
      | 1 => ∑ i : Fin n, if s ≤ i.val then f i else 0
      | 2 => 0
      | 3 => 0 := by
  fin_cases b
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < s <;> simp [gammaPart, hi]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < s
    · simp [gammaPart, hi, show ¬ (s ≤ i.val) by omega]
    · simp [gammaPart, hi, show s ≤ i.val by omega]
  · exact Finset.sum_eq_zero fun i _ => by by_cases hi : i.val < s <;> simp [gammaPart, hi]
  · exact Finset.sum_eq_zero fun i _ => by by_cases hi : i.val < s <;> simp [gammaPart, hi]

private lemma sum_filter_gammaPart_inr_eq {n s : ℕ} (b : Fin 4) (f : Fin n → ℝ) :
    (∑ j : Fin n, if gammaPart n s (.inr j) = b then f j else 0) =
      match b with
      | 0 => 0
      | 1 => 0
      | 2 => ∑ j : Fin n, if j.val < s - 1 then f j else 0
      | 3 => ∑ j : Fin n, if s - 1 ≤ j.val then f j else 0 := by
  fin_cases b
  · exact Finset.sum_eq_zero fun j _ => by by_cases hj : j.val < s - 1 <;> simp [gammaPart, hj]
  · exact Finset.sum_eq_zero fun j _ => by by_cases hj : j.val < s - 1 <;> simp [gammaPart, hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < s - 1 <;> simp [gammaPart, hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < s - 1
    · simp [gammaPart, hj, show ¬ (s - 1 ≤ j.val) by omega]
    · simp [gammaPart, hj, show s - 1 ≤ j.val by omega]

/-- `gammaPart n s` is an equitable partition of `(gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ`
with quotient matrix `gammaQuotient n s` whenever `2 ≤ s` and `s < n`. -/
theorem isEquitablePartition_gammaGraph {n s : ℕ} (hs : 2 ≤ s) (hsn : s < n) :
    Matrix.IsEquitablePartition (gammaPart n s) (gammaQuotient n s)
      ((gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ) := by
  intro u b
  have hk : 1 ≤ s - 1 := by omega
  have hsn1 : s - 1 ≤ n := by omega
  have hs_le_n : s ≤ n := hsn.le
  have hs1R : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnsR : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by
    rw [Nat.cast_sub hs_le_n]
  have hns1R : ((n - (s - 1) : ℕ) : ℝ) = (n : ℝ) - s + 1 := by
    rw [Nat.cast_sub hsn1, hs1R]
    ring
  rw [Finset.sum_filter, Fintype.sum_sum_type, sum_filter_gammaPart_inl_eq,
    sum_filter_gammaPart_inr_eq]
  rcases u with i₀ | j₀
  · by_cases hi₀ : i₀.val < s
    · have htr : ((gammaGraph n s (s - 1)).transmission (.inl i₀) : ℝ) =
          5 * (n : ℝ) - 2 * s := by
        rw [gammaGraph_transmission_inl hs hsn i₀]
        simp only [hi₀, ↓reduceIte]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hpart : gammaPart n s (.inl i₀) = 0 := by simp [gammaPart, hi₀]
      rw [hpart]
      fin_cases b
      · rw [add_zero]
        have hdiag :
            (∑ i : Fin n, if i.val < s then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inl i) else 0) =
              ∑ i : Fin n,
                ((if i.val < s then (2 : ℝ) else 0) +
                  if i = i₀ then 5 * (n : ℝ) - 2 * s - 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hii : i = i₀
          · subst hii
            simp [hi₀, htr]
          · have hne : (Sum.inl i₀ : Fin n ⊕ Fin n) ≠ Sum.inl i := by simp [Ne.symm hii]
            simp only [hii, ↓reduceIte, add_zero]
            by_cases his : i.val < s
            · simp [his, hne, gammaGraph_dist_inl_inl hk hsn, Ne.symm hii]
            · simp [his]
        rw [hdiag, Finset.sum_add_distrib, sum_ite_val_lt hs_le_n, Finset.sum_ite_eq']
        simp [gammaQuotient_apply]
        ring
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if s ≤ i.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 0 else 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : s ≤ i.val
          · have hne : (Sum.inl i₀ : Fin n ⊕ Fin n) ≠ Sum.inl i := by simp; omega
            simp [his, Nat.not_lt_of_ge his, hne, gammaGraph_dist_inl_inl hk hsn,
              show i₀ ≠ i by omega]
          · have hilt : i.val < s := Nat.lt_of_not_le his
            simp [his, hilt]
        rw [hcongr, sum_ite_val_lt hs_le_n, hnsR]
        simp [gammaQuotient_apply]
        ring
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if j.val < s - 1 then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < s - 1
          · simp [hj, gammaGraph_dist_inl_inr hk hsn, Nat.not_le_of_lt hj]
          · simp [hj]
        rw [hcongr, sum_ite_val_lt hsn1, hs1R]
        simp [gammaQuotient_apply]
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if s - 1 ≤ j.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 0 else 3 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : s - 1 ≤ j.val
          · simp [hj, Nat.not_lt_of_ge hj, gammaGraph_dist_inl_inr hk hsn, hi₀]
          · simp [hj, Nat.lt_of_not_le hj]
        rw [hcongr, sum_ite_val_lt hsn1, hns1R]
        simp [gammaQuotient_apply]
        ring
    · have hi₀_le : s ≤ i₀.val := Nat.lt_or_ge i₀.val s |>.resolve_left hi₀
      have htr : ((gammaGraph n s (s - 1)).transmission (.inl i₀) : ℝ) = 3 * (n : ℝ) - 2 := by
        rw [gammaGraph_transmission_inl hs hsn i₀]
        simp only [hi₀, ↓reduceIte]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hpart : gammaPart n s (.inl i₀) = 1 := by simp [gammaPart, hi₀]
      rw [hpart]
      fin_cases b
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if i.val < s then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : i.val < s
          · have hne : (Sum.inl i₀ : Fin n ⊕ Fin n) ≠ Sum.inl i := by simp; omega
            simp [his, hne, gammaGraph_dist_inl_inl hk hsn, show i₀ ≠ i by omega]
          · simp [his]
        rw [hcongr, sum_ite_val_lt hs_le_n]
        simp [gammaQuotient_apply]
        ring
      · rw [add_zero]
        have hdiag :
            (∑ i : Fin n, if s ≤ i.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inl i) else 0) =
              ∑ i : Fin n,
                ((if i.val < s then (0 : ℝ) else 2) +
                  if i = i₀ then 3 * (n : ℝ) - 2 - 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hii : i = i₀
          · subst hii
            simp [hi₀, hi₀_le, htr]
          · have hne : (Sum.inl i₀ : Fin n ⊕ Fin n) ≠ Sum.inl i := by simp [Ne.symm hii]
            simp only [hii, ↓reduceIte, add_zero]
            by_cases his : s ≤ i.val
            · simp [his, Nat.not_lt_of_ge his, hne, gammaGraph_dist_inl_inl hk hsn, Ne.symm hii]
            · simp [his, Nat.lt_of_not_le his]
        rw [hdiag, Finset.sum_add_distrib, sum_ite_val_lt hs_le_n, hnsR, Finset.sum_ite_eq']
        simp [gammaQuotient_apply]
        ring
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if j.val < s - 1 then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < s - 1
          · simp [hj, gammaGraph_dist_inl_inr hk hsn, hi₀]
          · simp [hj]
        rw [hcongr, sum_ite_val_lt hsn1, hs1R]
        simp [gammaQuotient_apply]
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if s - 1 ≤ j.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inl i₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 0 else 1 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : s - 1 ≤ j.val
          · simp [hj, Nat.not_lt_of_ge hj, gammaGraph_dist_inl_inr hk hsn, hi₀]
          · simp [hj, Nat.lt_of_not_le hj]
        rw [hcongr, sum_ite_val_lt hsn1, hns1R]
        simp [gammaQuotient_apply]
  · by_cases hj₀ : j₀.val < s - 1
    · have htr : ((gammaGraph n s (s - 1)).transmission (.inr j₀) : ℝ) = 3 * (n : ℝ) - 2 := by
        rw [gammaGraph_transmission_inr hs hsn j₀]
        simp only [hj₀, ↓reduceIte]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hpart : gammaPart n s (.inr j₀) = 2 := by simp [gammaPart, hj₀]
      rw [hpart]
      fin_cases b
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if i.val < s then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : i.val < s
          · simp [his, gammaGraph_dist_inr_inl hk hsn, Nat.not_le_of_lt hj₀]
          · simp [his]
        rw [hcongr, sum_ite_val_lt hs_le_n]
        simp [gammaQuotient_apply]
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if s ≤ i.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 0 else 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : s ≤ i.val
          · simp [his, Nat.not_lt_of_ge his, gammaGraph_dist_inr_inl hk hsn,
              Nat.not_le_of_lt hj₀]
          · simp [his, Nat.lt_of_not_le his]
        rw [hcongr, sum_ite_val_lt hs_le_n, hnsR]
        simp [gammaQuotient_apply]
      · rw [zero_add]
        have hdiag :
            (∑ j : Fin n, if j.val < s - 1 then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inr j) else 0) =
              ∑ j : Fin n,
                ((if j.val < s - 1 then (2 : ℝ) else 0) +
                  if j = j₀ then 3 * (n : ℝ) - 2 - 2 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjj : j = j₀
          · subst hjj
            simp [hj₀, htr]
          · have hne : (Sum.inr j₀ : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp [Ne.symm hjj]
            simp only [hjj, ↓reduceIte, add_zero]
            by_cases hjs : j.val < s - 1
            · simp [hjs, hne, gammaGraph_dist_inr_inr hsn, Ne.symm hjj]
            · simp [hjs]
        rw [hdiag, Finset.sum_add_distrib, sum_ite_val_lt hsn1, hs1R, Finset.sum_ite_eq']
        simp [gammaQuotient_apply]
        ring
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if s - 1 ≤ j.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 0 else 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjs : s - 1 ≤ j.val
          · have hne : (Sum.inr j₀ : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp; omega
            simp [hjs, Nat.not_lt_of_ge hjs, hne, gammaGraph_dist_inr_inr hsn,
              show j₀ ≠ j by omega]
          · simp [hjs, Nat.lt_of_not_le hjs]
        rw [hcongr, sum_ite_val_lt hsn1, hns1R]
        simp [gammaQuotient_apply]
        ring
    · have hj₀_le : s - 1 ≤ j₀.val := Nat.lt_or_ge j₀.val (s - 1) |>.resolve_left hj₀
      have htr : ((gammaGraph n s (s - 1)).transmission (.inr j₀) : ℝ) =
          3 * (n : ℝ) + 2 * s - 2 := by
        rw [gammaGraph_transmission_inr hs hsn j₀]
        simp only [hj₀, ↓reduceIte]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hpart : gammaPart n s (.inr j₀) = 3 := by simp [gammaPart, hj₀]
      rw [hpart]
      fin_cases b
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if i.val < s then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 3 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : i.val < s
          · simp [his, gammaGraph_dist_inr_inl hk hsn, hj₀_le]
          · simp [his]
        rw [hcongr, sum_ite_val_lt hs_le_n]
        simp [gammaQuotient_apply]
        ring
      · rw [add_zero]
        have hcongr :
            (∑ i : Fin n, if s ≤ i.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inl i) else 0) =
              ∑ i : Fin n, if i.val < s then 0 else 1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases his : s ≤ i.val
          · simp [his, Nat.not_lt_of_ge his, gammaGraph_dist_inr_inl hk hsn, hj₀_le]
          · simp [his, Nat.lt_of_not_le his]
        rw [hcongr, sum_ite_val_lt hs_le_n, hnsR]
        simp [gammaQuotient_apply]
      · rw [zero_add]
        have hcongr :
            (∑ j : Fin n, if j.val < s - 1 then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inr j) else 0) =
              ∑ j : Fin n, if j.val < s - 1 then 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjs : j.val < s - 1
          · have hne : (Sum.inr j₀ : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp; omega
            simp [hjs, hne, gammaGraph_dist_inr_inr hsn, show j₀ ≠ j by omega]
          · simp [hjs]
        rw [hcongr, sum_ite_val_lt hsn1, hs1R]
        simp [gammaQuotient_apply]
        ring
      · rw [zero_add]
        have hdiag :
            (∑ j : Fin n, if s - 1 ≤ j.val then
                (gammaGraph n s (s - 1)).distSignlessLapMatrix ℝ (.inr j₀) (.inr j) else 0) =
              ∑ j : Fin n,
                ((if j.val < s - 1 then (0 : ℝ) else 2) +
                  if j = j₀ then 3 * (n : ℝ) + 2 * s - 2 - 2 else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hjj : j = j₀
          · subst hjj
            simp [hj₀, hj₀_le, htr]
          · have hne : (Sum.inr j₀ : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp [Ne.symm hjj]
            simp only [hjj, ↓reduceIte, add_zero]
            by_cases hjs : s - 1 ≤ j.val
            · simp [hjs, Nat.not_lt_of_ge hjs, hne, gammaGraph_dist_inr_inr hsn, Ne.symm hjj]
            · simp [hjs, Nat.lt_of_not_le hjs]
        rw [hdiag, Finset.sum_add_distrib, sum_ite_val_lt hsn1, hns1R, Finset.sum_ite_eq']
        simp [gammaQuotient_apply]
        ring

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
        - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
        + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1)
      - A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
        - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0)
      + A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
        - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
        + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0)
      - A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
        - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
        + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

/-- The characteristic polynomial of the true `4 × 4` quotient matrix `gammaQuotient n s` equals
`hGammaPoly n s`. -/
theorem charpoly_gammaQuotient (n s : ℕ) :
    (gammaQuotient n s).charpoly = hGammaPoly n s := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, eval_hGammaPoly, det_fin_four]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
    gammaQuotient_apply]
  norm_num [Fin.isValue]
  ring

/-- For `3 ≤ n` and `2 ≤ s ≤ n - 1`, `kappa n ≤ η₁(Γ_{s,s-1})`. -/
theorem kappa_le_distSignlessLapSpectralRadius_gammaGraph {n s : ℕ}
    (hn : 3 ≤ n) (hs : 2 ≤ s) (hsn : s ≤ n - 1) :
    kappa n ≤ (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius := by
  have hsn_lt : s < n := by omega
  have hgreat :
      IsGreatest {x : ℝ | (gammaQuotient n s).charpoly.IsRoot x}
        ((11 * (n : ℝ) - 6 +
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s))) / 2) := by
    rw [charpoly_gammaQuotient]
    exact isGreatest_hGammaPoly hn (by omega) hsn_lt.le
  have heq :
      (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius =
        (11 * (n : ℝ) - 6 +
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s))) / 2 :=
    distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot
      (connected_gammaGraph (by omega) hsn_lt) (gammaPart_surjective hs hsn_lt)
      (isEquitablePartition_gammaGraph hs hsn_lt) hgreat
  have hsup :
      sSup {x : ℝ | (hGammaPoly n s).IsRoot x} =
        (11 * (n : ℝ) - 6 +
          Real.sqrt (((n : ℝ) - 2) ^ 2 + 48 * s * ((n : ℝ) + 1 - s))) / 2 :=
    (isGreatest_hGammaPoly hn (by omega) hsn_lt.le).csSup_eq
  rw [heq, ← hsup]
  exact kappa_le_root_hGammaPoly hn hs hsn

/-- Exact spectral radius of the extremal bipartite graph `Γ_{n-1,n-2}` for `n ≥ 3`:
`η₁(Γ_{n-1,n-2}) = κ(n)`. -/
theorem distSignlessLapSpectralRadius_gammaGraph_extremal {n : ℕ} (hn : 3 ≤ n) :
    (gammaGraph n (n - 1) (n - 2)).distSignlessLapSpectralRadius = kappa n := by
  have hs : 2 ≤ n - 1 := by omega
  have hsn : n - 1 < n := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  have hgreat : IsGreatest {x : ℝ | (gammaQuotient n (n - 1)).charpoly.IsRoot x} (kappa n) := by
    rw [charpoly_gammaQuotient, ← kappaPoly_def]
    exact isGreatest_kappa hn
  rw [← hsub]
  exact distSignlessLapSpectralRadius_eq_of_isGreatest_charpoly_isRoot
    (connected_gammaGraph (by omega) hsn) (gammaPart_surjective hs hsn)
    (isEquitablePartition_gammaGraph hs hsn) hgreat

end GammaQuotient

/-! ### 3. Repaired Theorem 2 for Balanced Bipartite Graphs -/

section Theorem2

private lemma exists_equiv_fin_of_subset {V : Type*} {A B : Finset V} (hAB : A ⊆ B) :
    ∃ e : B ≃ Fin B.card, ∀ x : B, (e x).val < A.card ↔ x.1 ∈ A := by
  classical
  let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eBA : ↥(B \ A) ≃ Fin (B.card - A.card) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_sdiff_of_subset hAB])
  let splitB : B ≃ (A ⊕ ↥(B \ A)) :=
    { toFun := fun x =>
        if h : x.1 ∈ A then .inl ⟨x.1, h⟩ else .inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩
      invFun := Sum.elim (fun a => ⟨a.1, hAB a.2⟩) (fun b => ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩)
      left_inv := fun x => by
        by_cases hx : x.1 ∈ A <;> simp [hx]
      right_inv := by
        rintro (a | b)
        · simp [a.2]
        · simp [(Finset.mem_sdiff.mp b.2).2] }
  let eFin : Fin A.card ⊕ Fin (B.card - A.card) ≃ Fin B.card :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Finset.card_le_card hAB)))
  let e : B ≃ Fin B.card := (splitB.trans (Equiv.sumCongr eA eBA)).trans eFin
  refine ⟨e, fun x => ?_⟩
  by_cases hx : x.1 ∈ A
  · simp [e, splitB, eFin, hx, (eA ⟨x.1, hx⟩).isLt]
  · simp only [e, Equiv.trans_apply, splitB, Equiv.coe_fn_mk, Equiv.sumCongr_apply,
      Sum.map_inr, eFin, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      hx, ↓reduceDIte, iff_false]
    omega

/-- **Balanced bipartite spectral perfect-matching threshold**: let `G` be a connected balanced
bipartite graph with bipartition `(X, Y)` covering `V` such that `|X| = |Y| = n ≥ 3`. If
`η₁(G) < κ(n)`, then `G` admits a perfect matching. -/
theorem hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    {X Y : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hXY : (X : Set V) ∪ (Y : Set V) = Set.univ) (hbal : X.card = Y.card)
    (hn : 3 ≤ X.card) (hspec : G.distSignlessLapSpectralRadius < kappa X.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨S, hSX, hk_pos, hk_lt_s, hs_le⟩ :=
    exists_hall_violator_of_connected_balanced hconn hG hXY hbal hno
  let n : ℕ := X.card
  let N : Finset V := G.neighborsIn Y S
  let s : ℕ := S.card
  let k : ℕ := N.card
  have hNY : N ⊆ Y := fun y hy => (SimpleGraph.mem_neighborsIn.mp hy).1
  obtain ⟨eX, heX⟩ := exists_equiv_fin_of_subset hSX
  obtain ⟨eN0, heN0⟩ := exists_equiv_fin_of_subset hNY
  let eY : Y ≃ Fin n := eN0.trans (finCongr hbal.symm)
  have heY : ∀ y : Y, (eY y).val < k ↔ y.1 ∈ N := fun y => by
    simpa [eY, k] using heN0 y
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hG.disjoint
  let splitV : V ≃ X ⊕ Y :=
    { toFun := fun v =>
        if hv : v ∈ X then .inl ⟨v, hv⟩
        else .inr ⟨v, by
          have hv_mem : v ∈ (X : Set V) ∪ (Y : Set V) := hXY.symm ▸ Set.mem_univ v
          exact (Set.mem_union _ _ _).mp hv_mem |>.resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v => by
        by_cases hv : v ∈ X <;> simp [hv]
      right_inv := by
        rintro (x | y)
        · simp [x.2]
        · have hyX : y.1 ∉ X := Finset.disjoint_right.mp hdisj y.2
          simp [hyX] }
  let e : V ≃ Fin n ⊕ Fin n := splitV.trans (Equiv.sumCongr eX eY)
  have he_inl_mem : ∀ i : Fin n, e.symm (.inl i) ∈ X := fun i => by
    simp [e, splitV]
  have he_inr_mem : ∀ j : Fin n, e.symm (.inr j) ∈ Y := fun j => by
    simp [e, splitV]
  have he_inl_lt : ∀ i : Fin n, i.val < s ↔ e.symm (.inl i) ∈ S := fun i => by
    have h := heX (eX.symm i)
    simpa [e, splitV, s] using h
  have he_inr_lt : ∀ j : Fin n, j.val < k ↔ e.symm (.inr j) ∈ N := fun j => by
    have h := heY (eY.symm j)
    simpa [e, splitV, k] using h
  let G' : SimpleGraph (Fin n ⊕ Fin n) :=
    { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
      symm := ⟨fun _ _ h => G.adj_symm h⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp [G'] }
  have hG'_conn : G'.Connected := iso.symm.connected_iff.mpr hconn
  have hG'_le : G' ≤ gammaGraph n s k := by
    rintro (i | j) (i' | j') hadj
    · change G.Adj (e.symm (.inl i)) (e.symm (.inl i')) at hadj
      exact False.elim <| (Set.disjoint_left.mp hG.disjoint) (he_inl_mem i')
        (hG.mem_of_mem_adj (he_inl_mem i) hadj)
    · change G.Adj (e.symm (.inl i)) (e.symm (.inr j')) at hadj
      simp only [gammaGraph_adj]
      rintro ⟨hi, hj⟩
      have hiS : e.symm (.inl i) ∈ S := (he_inl_lt i).mp hi
      have hjN : e.symm (.inr j') ∈ N :=
        SimpleGraph.mem_neighborsIn.mpr ⟨he_inr_mem j', e.symm (.inl i), hiS, hadj⟩
      have hj_lt : j'.val < k := (he_inr_lt j').mpr hjN
      omega
    · change G.Adj (e.symm (.inr j)) (e.symm (.inl i')) at hadj
      simp only [gammaGraph_adj]
      rintro ⟨hi, hj⟩
      have hiS : e.symm (.inl i') ∈ S := (he_inl_lt i').mp hi
      have hjN : e.symm (.inr j) ∈ N :=
        SimpleGraph.mem_neighborsIn.mpr ⟨he_inr_mem j, e.symm (.inl i'), hiS, hadj.symm⟩
      have hj_lt : j.val < k := (he_inr_lt j).mpr hjN
      omega
    · change G.Adj (e.symm (.inr j)) (e.symm (.inr j')) at hadj
      exact False.elim <| (Set.disjoint_left.mp hG.disjoint)
        (hG.mem_of_mem_adj' (he_inr_mem j') hadj) (he_inr_mem j)
  have h1 : (gammaGraph n s k).distSignlessLapSpectralRadius ≤ G.distSignlessLapSpectralRadius := by
    rw [iso.distSignlessLapSpectralRadius_eq]
    exact distSignlessLapSpectralRadius_anti hG'_conn hG'_le
  have hs2 : 2 ≤ s := by omega
  have hsn : s < n := by omega
  have h2 : (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius ≤
      (gammaGraph n s k).distSignlessLapSpectralRadius :=
    distSignlessLapSpectralRadius_gammaGraph_le hk_pos hk_lt_s hsn
  have h3 : kappa n ≤ (gammaGraph n s (s - 1)).distSignlessLapSpectralRadius :=
    kappa_le_distSignlessLapSpectralRadius_gammaGraph hn hs2 hs_le
  have hle : kappa n ≤ G.distSignlessLapSpectralRadius := h3.trans (h2.trans h1)
  linarith

/-- **Balanced bipartite spectral perfect-matching threshold** in terms of the half-order
parameter `n` (`|V| = 2n`, `n ≥ 3`): any connected balanced bipartite graph of order `2n` with
`η₁(G) < κ(n)` has a perfect matching. -/
theorem bipartite_perfectMatching_of_distSignlessLapSpectralRadius_lt
    {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (hcard : Fintype.card V = 2 * n) (hconn : G.Connected)
    {X Y : Finset V} (hG : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hXY : (X : Set V) ∪ (Y : Set V) = Set.univ) (hbal : X.card = Y.card)
    (hspec : G.distSignlessLapSpectralRadius < kappa n) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hG.disjoint
  have huniv : X ∪ Y = Finset.univ := Finset.coe_injective (by simpa using hXY)
  have hsum : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hXn : X.card = n := by omega
  rw [← hXn] at hn hspec
  exact hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa hconn hG hXY hbal hn hspec

end Theorem2

/-! ### 4. Non-Vacuity, Sharpness, and Counterexample to the Unamended Threshold -/

section Witnesses

/-- `completeBipartiteGraph (Fin n) (Fin n)` is connected for every `1 ≤ n`. -/
theorem connected_completeBipartiteGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).Connected := by
  let r₀ : Fin n ⊕ Fin n := .inr ⟨0, hn⟩
  let l₀ : Fin n ⊕ Fin n := .inl ⟨0, hn⟩
  have hreach : ∀ u : Fin n ⊕ Fin n, (completeBipartiteGraph (Fin n) (Fin n)).Reachable u r₀ := by
    rintro (i | j)
    · exact (show (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl i) r₀ by simp [r₀]).reachable
    · have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inr j) l₀ := by simp [l₀]
      have h2 : (completeBipartiteGraph (Fin n) (Fin n)).Adj l₀ r₀ := by simp [l₀, r₀]
      exact h1.reachable.trans h2.reachable
  have : Nonempty (Fin n ⊕ Fin n) := ⟨r₀⟩
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

private lemma completeBipartiteGraph_dist_inl_inl {n : ℕ} (hn : 1 ≤ n) (i i' : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inl i') = if i = i' then 0 else 2 := by
  split_ifs with hii
  · subst hii
    simp
  · have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl i) (.inr ⟨0, hn⟩) := by simp
    have h2 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inr ⟨0, hn⟩) (.inl i') := by simp
    let p : (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inl i) (.inl i') :=
      Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hle : (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inl i') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inl i') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hii]) (by simp)
    omega

private lemma completeBipartiteGraph_dist_inr_inr {n : ℕ} (hn : 1 ≤ n) (j j' : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inr j') = if j = j' then 0 else 2 := by
  split_ifs with hjj
  · subst hjj
    simp
  · have h1 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inr j) (.inl ⟨0, hn⟩) := by simp
    have h2 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl ⟨0, hn⟩) (.inr j') := by simp
    let p : (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inr j) (.inr j') :=
      Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hle : (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inr j') ≤ 2 := by
      simpa [p] using SimpleGraph.dist_le p
    have hgt : 1 < (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inr j') :=
      p.reachable.one_lt_dist_of_ne_of_not_adj (by simp [hjj]) (by simp)
    omega

private lemma completeBipartiteGraph_transmission {n : ℕ} (hn : 1 ≤ n) (u : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).transmission u = 3 * n - 2 := by
  rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
  rcases u with i | j
  · have hleft :
        ∑ i' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inl i') =
          (n - 1) * 2 := by
      have hcongr :
          (∑ i' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inl i')) =
            ∑ i' : Fin n, if i = i' then 0 else 2 :=
        Finset.sum_congr rfl fun i' _ => completeBipartiteGraph_dist_inl_inl hn i i'
      rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have herase :
          ∑ i' ∈ Finset.univ.erase i, (if i = i' then (0 : ℕ) else 2) =
            ∑ _i' ∈ Finset.univ.erase i, 2 :=
        Finset.sum_congr rfl fun i' hi' => by simp [(Finset.mem_erase.mp hi').1.symm]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      simp
    have hright :
        ∑ j' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inr j') = n := by
      have hcongr :
          (∑ j' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inl i) (.inr j')) =
            ∑ _j' : Fin n, 1 :=
        Finset.sum_congr rfl fun j' _ => SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [hleft, hright]
    omega
  · have hleft :
        ∑ i' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inl i') = n := by
      have hcongr :
          (∑ i' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inl i')) =
            ∑ _i' : Fin n, 1 :=
        Finset.sum_congr rfl fun i' _ => SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hright :
        ∑ j' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inr j') =
          (n - 1) * 2 := by
      have hcongr :
          (∑ j' : Fin n, (completeBipartiteGraph (Fin n) (Fin n)).dist (.inr j) (.inr j')) =
            ∑ j' : Fin n, if j = j' then 0 else 2 :=
        Finset.sum_congr rfl fun j' _ => completeBipartiteGraph_dist_inr_inr hn j j'
      rw [hcongr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have herase :
          ∑ j' ∈ Finset.univ.erase j, (if j = j' then (0 : ℕ) else 2) =
            ∑ _j' ∈ Finset.univ.erase j, 2 :=
        Finset.sum_congr rfl fun j' hj' => by simp [(Finset.mem_erase.mp hj').1.symm]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      simp
    rw [hleft, hright]
    omega

/-- Exact distance signless Laplacian spectral radius of `K_{n,n}` for `1 ≤ n`:
`η₁(K_{n,n}) = 6n - 4`. -/
theorem distSignlessLapSpectralRadius_completeBipartiteGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).distSignlessLapSpectralRadius = 6 * (n : ℝ) - 4 := by
  classical
  have : Nonempty (Fin n ⊕ Fin n) := ⟨.inl ⟨0, hn⟩⟩
  rw [SimpleGraph.distSignlessLapSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (completeBipartiteGraph (Fin n) (Fin n)).distSignlessLapMatrix_nonneg (v := 1)
    (fun _ => zero_lt_one) ?_
  ext u
  simp only [SimpleGraph.distSignlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    Pi.one_apply, mul_one]
  have hsum :
      ∑ v : Fin n ⊕ Fin n, ((completeBipartiteGraph (Fin n) (Fin n)).dist v u : ℝ) * (1 + 1) =
        2 * (((completeBipartiteGraph (Fin n) (Fin n)).transmission u : ℕ) : ℝ) := by
    rw [SimpleGraph.transmission_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [SimpleGraph.dist_comm]
    ring
  rw [hsum, completeBipartiteGraph_transmission hn u, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Non-vacuity witness on the intended domain**: `completeBipartiteGraph (Fin 3) (Fin 3)` is a
connected balanced bipartite graph of order `2 * 3` satisfying `η₁(K_{3,3}) = 14 < κ(3)` and
admitting a perfect matching. -/
theorem nonvacuity_theorem2_completeBipartite_three :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    let X : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    G.Connected ∧
      G.IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 3)) (Y : Set (Fin 3 ⊕ Fin 3)) ∧
      (X : Set (Fin 3 ⊕ Fin 3)) ∪ (Y : Set (Fin 3 ⊕ Fin 3)) = Set.univ ∧
      X.card = 3 ∧ Y.card = 3 ∧
      G.distSignlessLapSpectralRadius = 14 ∧
      G.distSignlessLapSpectralRadius < kappa 3 ∧
      (∃ M : G.Subgraph, M.IsPerfectMatching) := by
  dsimp only
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let X : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let Y : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hconn : G.Connected := connected_completeBipartiteGraph_fin (by decide)
  have hX_eq : (X : Set (Fin 3 ⊕ Fin 3)) = Set.range Sum.inl := by
    ext (i | j) <;> simp [X]
  have hY_eq : (Y : Set (Fin 3 ⊕ Fin 3)) = Set.range Sum.inr := by
    ext (i | j) <;> simp [Y]
  have hbip : G.IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 3)) (Y : Set (Fin 3 ⊕ Fin 3)) := by
    rw [hX_eq, hY_eq]
    exact SimpleGraph.IsBipartiteWith.completeBipartiteGraph (Fin 3) (Fin 3)
  have hXY : (X : Set (Fin 3 ⊕ Fin 3)) ∪ (Y : Set (Fin 3 ⊕ Fin 3)) = Set.univ := by
    ext (i | j) <;> simp [X, Y]
  have hXcard : X.card = 3 := by simp [X]
  have hYcard : Y.card = 3 := by simp [Y]
  have hspec_eq : G.distSignlessLapSpectralRadius = 14 := by
    rw [distSignlessLapSpectralRadius_completeBipartiteGraph_fin (by decide)]
    norm_num
  have hsqrt : (13 : ℝ) < Real.sqrt 193 := by
    calc
      (13 : ℝ) = Real.sqrt (13 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 193 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hspec_lt : G.distSignlessLapSpectralRadius < kappa 3 := by
    rw [hspec_eq, kappa_eq_closed_form (by decide)]
    norm_num
    linarith
  have hmatch : ∃ M : G.Subgraph, M.IsPerfectMatching :=
    hasPerfectMatching_of_distSignlessLapSpectralRadius_lt_kappa hconn hbip hXY
      (by rw [hXcard, hYcard]) (by omega) (by simpa [hXcard] using hspec_lt)
  exact ⟨hconn, hbip, hXY, hXcard, hYcard, hspec_eq, hspec_lt, hmatch⟩

/-- **Sharpness of `< kappa n`**: for every `n ≥ 3`, `Γ_{n-1,n-2}` (`gammaGraph n (n - 1) (n - 2)`)
is a connected balanced bipartite graph of order `2n` with `η₁(Γ_{n-1,n-2}) = κ(n)` and no perfect
matching. -/
theorem sharpness_theorem2 {n : ℕ} (hn : 3 ≤ n) :
    let G := gammaGraph n (n - 1) (n - 2)
    let X : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    G.Connected ∧
      G.IsBipartiteWith (X : Set (Fin n ⊕ Fin n)) (Y : Set (Fin n ⊕ Fin n)) ∧
      (X : Set (Fin n ⊕ Fin n)) ∪ (Y : Set (Fin n ⊕ Fin n)) = Set.univ ∧
      X.card = n ∧ Y.card = n ∧
      G.distSignlessLapSpectralRadius = kappa n ∧
      ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  dsimp only
  let G := gammaGraph n (n - 1) (n - 2)
  let X : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let Y : Finset (Fin n ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hconn : G.Connected := connected_gammaGraph (by omega) (by omega)
  have hX_eq : (X : Set (Fin n ⊕ Fin n)) = Set.range Sum.inl := by
    ext (i | j) <;> simp [X]
  have hY_eq : (Y : Set (Fin n ⊕ Fin n)) = Set.range Sum.inr := by
    ext (i | j) <;> simp [Y]
  have hbip : G.IsBipartiteWith (X : Set (Fin n ⊕ Fin n)) (Y : Set (Fin n ⊕ Fin n)) := by
    rw [hX_eq, hY_eq]
    exact isBipartiteWith_gammaGraph n (n - 1) (n - 2)
  have hXY : (X : Set (Fin n ⊕ Fin n)) ∪ (Y : Set (Fin n ⊕ Fin n)) = Set.univ := by
    ext (i | j) <;> simp [X, Y]
  have hXcard : X.card = n := by simp [X]
  have hYcard : Y.card = n := by simp [Y]
  have hspec : G.distSignlessLapSpectralRadius = kappa n :=
    distSignlessLapSpectralRadius_gammaGraph_extremal hn
  have hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching :=
    not_exists_isPerfectMatching_gammaGraph (by omega) (by omega)
  exact ⟨hconn, hbip, hXY, hXcard, hYcard, hspec, hno⟩

/-- **Counterexample to the unamended threshold `kappaPaper 3`**: `Γ_{2,1}` (`gammaGraph 3 2 1`) is
a connected balanced bipartite graph of order `2 * 3 = 6` with no perfect matching whose distance
signless Laplacian spectral radius strictly satisfies `η₁(Γ_{2,1}) < kappaPaper 3`. -/
theorem counterexample_paper_theorem2 :
    let G := gammaGraph 3 2 1
    let X : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    G.Connected ∧
      G.IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 3)) (Y : Set (Fin 3 ⊕ Fin 3)) ∧
      (X : Set (Fin 3 ⊕ Fin 3)) ∪ (Y : Set (Fin 3 ⊕ Fin 3)) = Set.univ ∧
      X.card = 3 ∧ Y.card = 3 ∧
      G.distSignlessLapSpectralRadius < kappaPaper 3 ∧
      ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨hconn, hbip, hXY, hXcard, hYcard, hspec, hno⟩ := sharpness_theorem2 (n := 3) (by decide)
  have hlt : (gammaGraph 3 2 1).distSignlessLapSpectralRadius < kappaPaper 3 := by
    have hEq : (gammaGraph 3 2 1).distSignlessLapSpectralRadius = kappa 3 := by
      simpa using hspec
    rw [hEq]
    exact lt_trans kappa_three_lt_twentyOne twentyOne_lt_kappaPaper_three
  exact ⟨hconn, hbip, hXY, hXcard, hYcard, hlt, hno⟩

end Witnesses

end Papers.arxiv_2104_01288
