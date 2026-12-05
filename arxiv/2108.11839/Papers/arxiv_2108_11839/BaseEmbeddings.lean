module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel S. Joslin, Paul C. Kainen, Shannon
   Overbay, "On dispersability of some products of cycles", arXiv:2108.11839,
   https://arxiv.org/abs/2108.11839. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Base Matching Book Embeddings for $C_3 \square C_3$, $C_5 \square C_5$, and Figure 3

This module formalizes Section 2 (Lemmas 1 and 2, Figures 1 and 2) and the Section 3 Figure 3
non-seed witness (`3colored_not_seed`) of Joslin–Kainen–Overbay (*On dispersability of some
products of cycles*, `arXiv:2108.11839`).

## Main declarations

- `Papers.arxiv_2108_11839.prod3Equiv`, `Papers.arxiv_2108_11839.prod5Equiv`: bijections
  identifying `Fin 3 × Fin 3 ≃ Fin 9` and `Fin 5 × Fin 5 ≃ Fin 25` via `(i, j) ↦ i + m * j`,
  corresponding to the paper's `1 + i + m * j` vertex numbering.
- `Papers.arxiv_2108_11839.isRegularOfDegree_cycleGraph_boxProd`,
  `Papers.arxiv_2108_11839.not_isBipartite_cycleGraph_boxProd_left`,
  `Papers.arxiv_2108_11839.five_le_matchingBookThickness_cycleGraph_boxProd`: `4`-regularity,
  non-bipartiteness, and Overbay's lower bound `5 ≤ mbt(C_m □ C_n)` for `3 ≤ m, n` with `m` odd.
- `Papers.arxiv_2108_11839.lemma1Order`, `Papers.arxiv_2108_11839.lemma1Coloring`,
  `Papers.arxiv_2108_11839.lemma1_isMatchingBookEmbedding`, `Papers.arxiv_2108_11839.lemma_1`,
  `Papers.arxiv_2108_11839.matchingBookThickness_cycleGraph_three_boxProd_three`: explicit
  `5`-page matching book embedding of `C_3 □ C_3` (Lemma 1), proving `mbt(C_3 □ C_3) = 5` and
  near dispersability, plus block-interval and seed-color API lemmas.
- `Papers.arxiv_2108_11839.lemma2Order`, `Papers.arxiv_2108_11839.lemma2Coloring`,
  `Papers.arxiv_2108_11839.lemma2_isMatchingBookEmbedding`, `Papers.arxiv_2108_11839.lemma_2`,
  `Papers.arxiv_2108_11839.matchingBookThickness_cycleGraph_five_boxProd_five`: explicit
  `5`-page matching book embedding of `C_5 □ C_5` (Lemma 2), proving `mbt(C_5 □ C_5) = 5` and
  near dispersability, plus block-interval and seed-color API lemmas.
- `Papers.arxiv_2108_11839.fig3Order`, `Papers.arxiv_2108_11839.fig3Coloring`,
  `Papers.arxiv_2108_11839.fig3_isMatchingBookEmbedding`,
  `Papers.arxiv_2108_11839.fig3_block1_satisfies_cond_a`,
  `Papers.arxiv_2108_11839.fig3_block1_fails_cond_b`: genuine `5`-page matching book embedding
  of `C_5 □ P_3` realizing Figure 3, where block `1` satisfies condition `(a)` (only 3 colors
  `{r, b, g}` internally) while its before-matching violates condition `(b)` (using both `{p, k}`).
-/

public section

namespace Papers.arxiv_2108_11839

open SimpleGraph

/-! ### Product coordinate equivalences and general lower bounds -/

/-- Canonical product index bijection `Fin 3 × Fin 3 ≃ Fin 9` sending `(i, j)` to `i + 3 * j`,
matching the paper's `1 + i + 3 * j` labeling on `C_3 □ C_3`. -/
def prod3Equiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨p.1.val + 3 * p.2.val, by omega⟩
  invFun k := (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 3, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

/-- Coordinate value of `prod3Equiv`. -/
@[simp]
theorem prod3Equiv_apply (p : Fin 3 × Fin 3) : (prod3Equiv p).val = p.1.val + 3 * p.2.val := by
  rfl

/-- First coordinate of `prod3Equiv.symm`. -/
@[simp]
theorem prod3Equiv_symm_fst (k : Fin 9) : (prod3Equiv.symm k).1.val = k.val % 3 := by
  rfl

/-- Second coordinate of `prod3Equiv.symm`. -/
@[simp]
theorem prod3Equiv_symm_snd (k : Fin 9) : (prod3Equiv.symm k).2.val = k.val / 3 := by
  rfl

/-- Canonical product index bijection `Fin 5 × Fin 5 ≃ Fin 25` sending `(i, j)` to `i + 5 * j`,
matching the paper's `1 + i + 5 * j` labeling on `C_5 □ C_5`. -/
def prod5Equiv : Fin 5 × Fin 5 ≃ Fin 25 where
  toFun p := ⟨p.1.val + 5 * p.2.val, by omega⟩
  invFun k := (⟨k.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 5, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

/-- Coordinate value of `prod5Equiv`. -/
@[simp]
theorem prod5Equiv_apply (p : Fin 5 × Fin 5) : (prod5Equiv p).val = p.1.val + 5 * p.2.val := by
  rfl

/-- First coordinate of `prod5Equiv.symm`. -/
@[simp]
theorem prod5Equiv_symm_fst (k : Fin 25) : (prod5Equiv.symm k).1.val = k.val % 5 := by
  rfl

/-- Second coordinate of `prod5Equiv.symm`. -/
@[simp]
theorem prod5Equiv_symm_snd (k : Fin 25) : (prod5Equiv.symm k).2.val = k.val / 5 := by
  rfl

/-- Canonical product index bijection `Fin 5 × Fin 3 ≃ Fin 15` sending `(i, j)` to `i + 5 * j`. -/
def prod53Equiv : Fin 5 × Fin 3 ≃ Fin 15 where
  toFun p := ⟨p.1.val + 5 * p.2.val, by omega⟩
  invFun k := (⟨k.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 5, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

/-- Coordinate value of `prod53Equiv`. -/
@[simp]
theorem prod53Equiv_apply (p : Fin 5 × Fin 3) : (prod53Equiv p).val = p.1.val + 5 * p.2.val := by
  rfl

/-- First coordinate of `prod53Equiv.symm`. -/
@[simp]
theorem prod53Equiv_symm_fst (k : Fin 15) : (prod53Equiv.symm k).1.val = k.val % 5 := by
  rfl

/-- Second coordinate of `prod53Equiv.symm`. -/
@[simp]
theorem prod53Equiv_symm_snd (k : Fin 15) : (prod53Equiv.symm k).2.val = k.val / 5 := by
  rfl

private lemma degree_cycleGraph_boxProd_eq_four {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (v : Fin m × Fin n) {inst : Fintype ((cycleGraph m □ cycleGraph n).neighborSet v)} :
    @SimpleGraph.degree _ (cycleGraph m □ cycleGraph n) v inst = 4 := by
  let inst' := SimpleGraph.boxProdFintypeNeighborSet (G := cycleGraph m) (H := cycleGraph n) v
  have h : @SimpleGraph.degree _ (cycleGraph m □ cycleGraph n) v inst' = 4 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
    rw [degree_boxProd, cycleGraph_degree_three_le, cycleGraph_degree_three_le]
  rwa [Subsingleton.elim inst inst']

/-- Every Cartesian product `C_m □ C_n` with `m, n ≥ 3` is `4`-regular. -/
theorem isRegularOfDegree_cycleGraph_boxProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    [(cycleGraph m □ cycleGraph n).LocallyFinite] :
    (cycleGraph m □ cycleGraph n).IsRegularOfDegree 4 :=
  fun v ↦ degree_cycleGraph_boxProd_eq_four hm hn v

/-- Every Cartesian product `C_m □ C_n` with `m, n ≥ 3` has maximum degree `4`. -/
theorem maxDegree_cycleGraph_boxProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    [DecidableRel (cycleGraph m □ cycleGraph n).Adj] :
    (cycleGraph m □ cycleGraph n).maxDegree = 4 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  exact IsRegularOfDegree.maxDegree_eq (cycleGraph m □ cycleGraph n)
    (fun v ↦ degree_cycleGraph_boxProd_eq_four hm hn v)

/-- If `m ≥ 3` is odd and `n ≥ 1`, then `C_m □ C_n` is not bipartite. -/
theorem not_isBipartite_cycleGraph_boxProd_left {m n : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    (hn : 1 ≤ n) : ¬ (cycleGraph m □ cycleGraph n).IsBipartite := by
  intro hbip
  have hcol : (cycleGraph m).IsBipartite :=
    hbip.of_hom ((cycleGraph m).boxProdLeft (cycleGraph n) ⟨0, by omega⟩).toHom
  have hle : (cycleGraph m).chromaticNumber ≤ 2 := chromaticNumber_le_two_iff_isBipartite.mpr hcol
  have h3 : (cycleGraph m).chromaticNumber = 3 := chromaticNumber_cycleGraph_of_odd m (by omega) ho
  rw [h3] at hle
  exact absurd hle (by decide)

/-- Overbay's lower bound: if `m, n ≥ 3` and `m` is odd, then `5 ≤ mbt(C_m □ C_n)`. -/
theorem five_le_matchingBookThickness_cycleGraph_boxProd {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (ho : Odd m) : 5 ≤ (cycleGraph m □ cycleGraph n).matchingBookThickness := by
  have hlb := IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness
    (fun v ↦ degree_cycleGraph_boxProd_eq_four hm hn v)
    (not_isBipartite_cycleGraph_boxProd_left hm ho (by omega))
  rwa [maxDegree_cycleGraph_boxProd hm hn] at hlb

/-! ### Fast decidable edge-list checker for matching book embeddings -/

private def pairCol {N K : ℕ} (f : Fin N → Fin N → Fin K) (u v : Fin N) : Fin K :=
  if u ≤ v then f u v else f v u

private lemma pairCol_symm {N K : ℕ} (f : Fin N → Fin N → Fin K) (u v : Fin N) :
    pairCol f v u = pairCol f u v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · simp [pairCol, huv.le, not_le.mpr huv]
  · rfl
  · simp [pairCol, hvu.le, not_le.mpr hvu]

private def permOfFns {N : ℕ} (f g : Fin N → Fin N)
    (hfg : (List.finRange N).all (fun i ↦ g (f i) == i) = true)
    (hgf : (List.finRange N).all (fun i ↦ f (g i) == i) = true) : Equiv.Perm (Fin N) where
  toFun := f
  invFun := g
  left_inv i := by
    rw [List.all_eq_true] at hfg
    exact beq_iff_eq.mp (hfg i (List.mem_finRange i))
  right_inv i := by
    rw [List.all_eq_true] at hgf
    exact beq_iff_eq.mp (hgf i (List.mem_finRange i))

private def pairCrossingBool {N : ℕ} (pos : Fin N → Fin N)
    (e₁ e₂ : Fin N × Fin N) : Bool :=
  let lo₁ := min (pos e₁.1) (pos e₁.2)
  let hi₁ := max (pos e₁.1) (pos e₁.2)
  let lo₂ := min (pos e₂.1) (pos e₂.2)
  let hi₂ := max (pos e₂.1) (pos e₂.2)
  decide (lo₁ < lo₂ ∧ lo₂ < hi₁ ∧ hi₁ < hi₂) ||
    decide (lo₂ < lo₁ ∧ lo₁ < hi₂ ∧ hi₂ < hi₁)

private def validEdgePairsBool {N K : ℕ} (pos : Fin N → Fin N) (colFn : Fin N → Fin N → Fin K)
    (edges : List (Fin N × Fin N)) : Bool :=
  edges.all fun e₁ ↦ edges.all fun e₂ ↦
    if e₁ != e₂ && pairCol colFn e₁.1 e₁.2 == pairCol colFn e₂.1 e₂.2 then
      decide (e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) &&
        !(pairCrossingBool pos e₁ e₂)
    else true

private lemma isMatchingBookEmbedding_of_edgeList
    {V : Type*} [Fintype V] {G : SimpleGraph V} {N K : ℕ}
    (eqv : V ≃ Fin N) (hcard : N = Fintype.card V)
    (posPerm : Equiv.Perm (Fin N))
    (colFn : Fin N → Fin N → Fin K)
    (adjBool : Fin N → Fin N → Bool)
    (hadj : ∀ u v : Fin N, G.Adj (eqv.symm u) (eqv.symm v) ↔ adjBool u v = true)
    (edges : List (Fin N × Fin N))
    (hedges_lt : edges.all (fun e ↦ decide (e.1 < e.2) && adjBool e.1 e.2) = true)
    (hcover : (List.finRange N).all (fun u ↦ (List.finRange N).all (fun v ↦
      if decide (u < v) && adjBool u v then (u, v) ∈ edges else true)) = true)
    (hvalid : validEdgePairsBool posPerm colFn edges = true)
    (hsurj : (List.finRange K).all (fun k ↦
      edges.any (fun e ↦ pairCol colFn e.1 e.2 == k)) = true) :
    G.IsMatchingBookEmbedding K
      ((eqv.trans posPerm).trans (finCongr hcard))
      (EdgeLabeling.mk (fun x y _ ↦ pairCol colFn (eqv x) (eqv y))
        (fun x y _ ↦ pairCol_symm colFn (eqv x) (eqv y))) := by
  let ω : V ≃ Fin (Fintype.card V) := (eqv.trans posPerm).trans (finCongr hcard)
  let c : G.EdgeLabeling (Fin K) :=
    EdgeLabeling.mk (fun x y _ ↦ pairCol colFn (eqv x) (eqv y))
      (fun x y _ ↦ pairCol_symm colFn (eqv x) (eqv y))
  have hrep : ∀ e : G.edgeSet, ∃ p ∈ edges,
      p.1 < p.2 ∧ e.1 = s(eqv.symm p.1, eqv.symm p.2) ∧
        c e = pairCol colFn p.1 p.2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := G.ne_of_adj he
    have hne : eqv x ≠ eqv y := eqv.injective.ne hxy
    have hcover' := List.all_eq_true.mp hcover
    rcases lt_trichotomy (eqv x) (eqv y) with hlt | heq | hgt
    · have hadjb : adjBool (eqv x) (eqv y) = true :=
        (hadj (eqv x) (eqv y)).mp (by simpa using he)
      have hmem := hcover' (eqv x) (List.mem_finRange _)
      rw [List.all_eq_true] at hmem
      have hmem' := hmem (eqv y) (List.mem_finRange _)
      simp only [decide_eq_true hlt, hadjb, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hmem'
      refine ⟨(eqv x, eqv y), hmem', hlt, by simp, ?_⟩
      change pairCol colFn (eqv x) (eqv y) = _
      rfl
    · exact absurd heq hne
    · have hadjb : adjBool (eqv y) (eqv x) = true :=
        (hadj (eqv y) (eqv x)).mp (by simpa using he.symm)
      have hmem := hcover' (eqv y) (List.mem_finRange _)
      rw [List.all_eq_true] at hmem
      have hmem' := hmem (eqv x) (List.mem_finRange _)
      simp only [decide_eq_true hgt, hadjb, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hmem'
      refine ⟨(eqv y, eqv x), hmem', hgt, by simp [Sym2.eq_swap], ?_⟩
      change pairCol colFn (eqv x) (eqv y) = _
      exact (pairCol_symm colFn (eqv x) (eqv y)).symm
  have hvalid' := List.all_eq_true.mp hvalid
  have hpair : ∀ {p₁ p₂ : Fin N × Fin N}, p₁ ∈ edges → p₂ ∈ edges → p₁ ≠ p₂ →
      pairCol colFn p₁.1 p₁.2 = pairCol colFn p₂.1 p₂.2 →
      (p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) ∧
        pairCrossingBool posPerm p₁ p₂ = false := by
    intro p₁ p₂ hp₁ hp₂ hne hcol
    have hp := List.all_eq_true.mp (hvalid' p₁ hp₁) p₂ hp₂
    have h1 : (p₁ != p₂) = true := bne_iff_ne.mpr hne
    have h2 : (pairCol colFn p₁.1 p₁.2 == pairCol colFn p₂.1 p₂.2) = true := beq_iff_eq.mpr hcol
    rw [h1, h2] at hp
    simp only [Bool.and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hp
    exact hp
  rw [isMatchingBookEmbedding_iff, isNoncrossingEdgeColoring_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isProperEdgeColoring_iff]
    intro e₁ e₂ hadjE hcol
    obtain ⟨p₁, hp₁, _, he₁, hc₁⟩ := hrep e₁
    obtain ⟨p₂, hp₂, _, he₂, hc₂⟩ := hrep e₂
    rw [lineGraph_adj_iff_exists] at hadjE
    obtain ⟨hneE, w, hw₁, hw₂⟩ := hadjE
    have hneP : p₁ ≠ p₂ := by
      rintro rfl
      apply hneE
      exact Subtype.ext (he₁.trans he₂.symm)
    have hdisj := (hpair hp₁ hp₂ hneP (hc₁.symm.trans (hcol.trans hc₂))).1
    rw [he₁, Sym2.mem_iff] at hw₁
    rw [he₂, Sym2.mem_iff] at hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with hw | hw
    · exact hdisj.1 (eqv.symm.injective hw)
    · exact hdisj.2.1 (eqv.symm.injective hw)
    · exact hdisj.2.2.1 (eqv.symm.injective hw)
    · exact hdisj.2.2.2 (eqv.symm.injective hw)
  · intro e₁ e₂ hcross hcol
    obtain ⟨p₁, hp₁, _, he₁, hc₁⟩ := hrep e₁
    obtain ⟨p₂, hp₂, _, he₂, hc₂⟩ := hrep e₂
    have hneE : e₁.1 ≠ e₂.1 := ne_of_isChordCrossing hcross
    have hneP : p₁ ≠ p₂ := by
      rintro rfl
      exact hneE (he₁.trans he₂.symm)
    have hnc := (hpair hp₁ hp₂ hneP (hc₁.symm.trans (hcol.trans hc₂))).2
    rw [he₁, he₂] at hcross
    rw [isChordCrossing_iff] at hcross
    have hlo_eq : ∀ a b : Fin N, (chordLo ω s(eqv.symm a, eqv.symm b)).val =
        (min (posPerm a) (posPerm b)).val := fun a b ↦ by
      simp only [chordLo_mk, ω, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
      rcases le_total (posPerm a) (posPerm b) with hab | hba
      · have hab' : Fin.cast hcard (posPerm a) ≤ Fin.cast hcard (posPerm b) := hab
        rw [min_eq_left hab', min_eq_left hab]
        rfl
      · have hba' : Fin.cast hcard (posPerm b) ≤ Fin.cast hcard (posPerm a) := hba
        rw [min_eq_right hba', min_eq_right hba]
        rfl
    have hhi_eq : ∀ a b : Fin N, (chordHi ω s(eqv.symm a, eqv.symm b)).val =
        (max (posPerm a) (posPerm b)).val := fun a b ↦ by
      simp only [chordHi_mk, ω, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
      rcases le_total (posPerm a) (posPerm b) with hab | hba
      · have hab' : Fin.cast hcard (posPerm a) ≤ Fin.cast hcard (posPerm b) := hab
        rw [max_eq_right hab', max_eq_right hab]
        rfl
      · have hba' : Fin.cast hcard (posPerm b) ≤ Fin.cast hcard (posPerm a) := hba
        rw [max_eq_left hba', max_eq_left hba]
        rfl
    have hcb : pairCrossingBool posPerm p₁ p₂ = true := by
      simp only [pairCrossingBool, Bool.or_eq_true, decide_eq_true_eq]
      rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl
          ⟨by rw [Fin.lt_def, ← hlo_eq, ← hlo_eq]; exact Fin.lt_def.mp h1,
           by rw [Fin.lt_def, ← hlo_eq, ← hhi_eq]; exact Fin.lt_def.mp h2,
           by rw [Fin.lt_def, ← hhi_eq, ← hhi_eq]; exact Fin.lt_def.mp h3⟩
      · exact Or.inr
          ⟨by rw [Fin.lt_def, ← hlo_eq, ← hlo_eq]; exact Fin.lt_def.mp h1,
           by rw [Fin.lt_def, ← hlo_eq, ← hhi_eq]; exact Fin.lt_def.mp h2,
           by rw [Fin.lt_def, ← hhi_eq, ← hhi_eq]; exact Fin.lt_def.mp h3⟩
    rw [hcb] at hnc
    exact Bool.noConfusion hnc
  · intro k
    have hsurj' := List.all_eq_true.mp hsurj k (List.mem_finRange k)
    rw [List.any_eq_true] at hsurj'
    obtain ⟨p, hp, hcol⟩ := hsurj'
    have hedges_lt' := List.all_eq_true.mp hedges_lt p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hedges_lt'
    have hadjP : G.Adj (eqv.symm p.1) (eqv.symm p.2) := (hadj p.1 p.2).mpr hedges_lt'.2
    refine ⟨⟨s(eqv.symm p.1, eqv.symm p.2), hadjP⟩, ?_⟩
    change pairCol colFn (eqv (eqv.symm p.1)) (eqv (eqv.symm p.2)) = k
    simpa using beq_iff_eq.mp hcol

private lemma cycleGraph_adj_iff_nat {m : ℕ} (a b : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj a b ↔
      (a.val + 1) % (m + 2) = b.val ∨ (b.val + 1) % (m + 2) = a.val := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_comm (a := a), eq_comm (a := b)]
  have h1 : (1 : Fin (m + 2)).val = 1 % (m + 2) := rfl
  simp only [Fin.ext_iff, Fin.val_add, h1, Nat.add_mod_mod, or_comm]

/-! ### Lemma 1: Nearly dispersable embedding of $C_3 \square C_3$ -/

private def lemma1Pos (k : Fin 9) : Fin 9 :=
  ⟨3 * (k.val / 3) + if k.val / 3 = 1 then 2 - k.val % 3 else k.val % 3,
    by split_ifs <;> omega⟩

private def lemma1ColFn (u v : Fin 9) : Fin 5 :=
  match u.val, v.val with
  | 0, 1 | 2, 8 | 4, 5 | 6, 7 => 0
  | 0, 2 | 3, 6 | 4, 7 | 5, 8 => 1
  | 0, 6 | 1, 2 | 3, 5 | 7, 8 => 2
  | 1, 7 | 3, 4 => 3
  | 0, 3 | 1, 4 | 2, 5 | 6, 8 => 4
  | _, _ => 0

private def lemma1Edges : List (Fin 9 × Fin 9) :=
  [(0, 1), (0, 2), (0, 3), (0, 6), (1, 2), (1, 4), (1, 7), (2, 5), (2, 8),
   (3, 4), (3, 5), (3, 6), (4, 5), (4, 7), (5, 8), (6, 7), (6, 8), (7, 8)]

private def boxCycleAdjBool3 (u v : Fin 9) : Bool :=
  let x₁ := u.val % 3; let y₁ := u.val / 3
  let x₂ := v.val % 3; let y₂ := v.val / 3
  (((x₁ + 1) % 3 == x₂ || (x₂ + 1) % 3 == x₁) && y₁ == y₂) ||
    (x₁ == x₂ && ((y₁ + 1) % 3 == y₂ || (y₂ + 1) % 3 == y₁))

private lemma boxCycle3_adj_iff (u v : Fin 9) :
    (cycleGraph 3 □ cycleGraph 3).Adj (prod3Equiv.symm u) (prod3Equiv.symm v) ↔
      boxCycleAdjBool3 u v = true := by
  rw [boxProd_adj, cycleGraph_adj_iff_nat, cycleGraph_adj_iff_nat]
  simp only [boxCycleAdjBool3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    prod3Equiv_symm_fst, prod3Equiv_symm_snd, Fin.ext_iff]
  exact or_congr_right and_comm

/-- Explicit vertex ordering `ω = (1, 2, 3, 6, 5, 4, 7, 8, 9)` of `C_3 □ C_3` (Lemma 1). -/
def lemma1Order : (Fin 3 × Fin 3) ≃ Fin (Fintype.card (Fin 3 × Fin 3)) :=
  (prod3Equiv.trans (permOfFns lemma1Pos lemma1Pos (by decide) (by decide))).trans
    (finCongr (by decide : 9 = Fintype.card (Fin 3 × Fin 3)))

/-- Explicit `5`-page edge coloring of `C_3 □ C_3` (Lemma 1: `0=Red, 1=Black, 2=Green, 3=Blue,
4=Purple`). -/
def lemma1Coloring : (cycleGraph 3 □ cycleGraph 3).EdgeLabeling (Fin 5) :=
  EdgeLabeling.mk (fun x y _ ↦ pairCol lemma1ColFn (prod3Equiv x) (prod3Equiv y))
    (fun x y _ ↦ pairCol_symm lemma1ColFn (prod3Equiv x) (prod3Equiv y))

/-- Explicit spine position of `(i, j)` under `lemma1Order`. -/
@[simp]
theorem lemma1Order_apply_val (i j : Fin 3) :
    (lemma1Order (i, j)).val = 3 * j.val + if j = 1 then 2 - i.val else i.val := by
  fin_cases i <;> fin_cases j <;> decide

/-- Each block `j : Fin 3` occupies the contiguous spine interval `[3 * j, 3 * (j + 1))`. -/
theorem lemma1Order_block_interval (i j : Fin 3) :
    3 * j.val ≤ (lemma1Order (i, j)).val ∧ (lemma1Order (i, j)).val < 3 * (j.val + 1) := by
  rw [lemma1Order_apply_val]
  fin_cases i <;> fin_cases j <;> decide

/-- Block index recovery by integer division in `lemma1Order`. -/
theorem lemma1Order_div (i j : Fin 3) : (lemma1Order (i, j)).val / 3 = j.val := by
  have h := lemma1Order_block_interval i j
  omega

/-- Blocks appear in strictly increasing counterclockwise order under `lemma1Order`. -/
theorem lemma1Order_lt_of_snd_lt {i₁ i₂ j₁ j₂ : Fin 3} (hj : j₁ < j₂) :
    lemma1Order (i₁, j₁) < lemma1Order (i₂, j₂) := by
  have h₁ := lemma1Order_block_interval i₁ j₁
  have h₂ := lemma1Order_block_interval i₂ j₂
  have hj' : j₁.val + 1 ≤ j₂.val := hj
  change (lemma1Order (i₁, j₁)).val < (lemma1Order (i₂, j₂)).val
  omega

/-- Any vertex placed between two vertices of the same block lies in that same block. -/
theorem lemma1Order_snd_eq_of_between {v₁ v₂ w : Fin 3 × Fin 3} (hsnd : v₁.2 = v₂.2)
    (h₁ : lemma1Order v₁ ≤ lemma1Order w) (h₂ : lemma1Order w ≤ lemma1Order v₂) :
    w.2 = v₁.2 := by
  rcases lt_trichotomy w.2 v₁.2 with hlt | heq | hgt
  · exact False.elim (not_lt_of_ge h₁ (lemma1Order_lt_of_snd_lt hlt))
  · exact heq
  · rw [hsnd] at hgt
    exact False.elim (not_lt_of_ge h₂ (lemma1Order_lt_of_snd_lt hgt))

/-- Every spine position in `[3 * j, 3 * (j + 1))` corresponds to a vertex in block `j`. -/
theorem lemma1Order_symm_snd_of_mem_block {j : Fin 3}
    {p : Fin (Fintype.card (Fin 3 × Fin 3))} (hlo : 3 * j.val ≤ p.val)
    (hhi : p.val < 3 * (j.val + 1)) : (lemma1Order.symm p).2 = j := by
  have hp : lemma1Order (lemma1Order.symm p) = p := lemma1Order.apply_symm_apply p
  have hdiv : (lemma1Order ((lemma1Order.symm p).1, (lemma1Order.symm p).2)).val / 3 =
      (lemma1Order.symm p).2.val :=
    lemma1Order_div _ _
  rw [Prod.mk.eta, hp] at hdiv
  ext
  omega

/-- Lemma 1 configuration is a valid `5`-page matching book embedding of `C_3 □ C_3`. -/
theorem lemma1_isMatchingBookEmbedding :
    (cycleGraph 3 □ cycleGraph 3).IsMatchingBookEmbedding 5 lemma1Order lemma1Coloring :=
  isMatchingBookEmbedding_of_edgeList prod3Equiv
    (by decide : 9 = Fintype.card (Fin 3 × Fin 3))
    (permOfFns lemma1Pos lemma1Pos (by decide) (by decide))
    lemma1ColFn boxCycleAdjBool3 boxCycle3_adj_iff lemma1Edges
    (by decide) (by decide) (by decide) (by decide)

/-- Block `0` of `lemma1Coloring` uses only `{0, 1, 2}`, avoiding colors `3` (Blue) and `4`
(Purple). -/
theorem lemma1Coloring_block0_avoids (i₁ i₂ : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i₁, 0) (i₂, 0)) :
    lemma1Coloring ⟨s((i₁, 0), (i₂, 0)), h⟩ ≠ 3 ∧
      lemma1Coloring ⟨s((i₁, 0), (i₂, 0)), h⟩ ≠ 4 := by
  have hadj : (cycleGraph 3).Adj i₁ i₂ := boxProd_adj_left.mp h
  change pairCol lemma1ColFn (prod3Equiv (i₁, 0)) (prod3Equiv (i₂, 0)) ≠ 3 ∧
    pairCol lemma1ColFn (prod3Equiv (i₁, 0)) (prod3Equiv (i₂, 0)) ≠ 4
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | exact absurd hadj (by decide) | decide

/-- The before-matching of block `0` in `lemma1Coloring` avoids color `4` (Purple). -/
theorem lemma1Coloring_before_block0_ne (i : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 2) (i, 0)) :
    lemma1Coloring ⟨s((i, 2), (i, 0)), h⟩ ≠ 4 := by
  change pairCol lemma1ColFn (prod3Equiv (i, 2)) (prod3Equiv (i, 0)) ≠ 4
  fin_cases i <;> decide

/-- The after-matching of block `0` in `lemma1Coloring` is monochromatic in color `4` (Purple). -/
theorem lemma1Coloring_after_block0_eq (i : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 0) (i, 1)) :
    lemma1Coloring ⟨s((i, 0), (i, 1)), h⟩ = 4 := by
  change pairCol lemma1ColFn (prod3Equiv (i, 0)) (prod3Equiv (i, 1)) = 4
  fin_cases i <;> decide

/-- Block `1` of `lemma1Coloring` uses only `{0, 2, 3}`, avoiding `1` (Black) and `4` (Purple). -/
theorem lemma1Coloring_block1_avoids (i₁ i₂ : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i₁, 1) (i₂, 1)) :
    lemma1Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 1 ∧
      lemma1Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 4 := by
  have hadj : (cycleGraph 3).Adj i₁ i₂ := boxProd_adj_left.mp h
  change pairCol lemma1ColFn (prod3Equiv (i₁, 1)) (prod3Equiv (i₂, 1)) ≠ 1 ∧
    pairCol lemma1ColFn (prod3Equiv (i₁, 1)) (prod3Equiv (i₂, 1)) ≠ 4
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | exact absurd hadj (by decide) | decide

/-- The before-matching of block `1` in `lemma1Coloring` is monochromatic in color `4` (Purple). -/
theorem lemma1Coloring_before_block1_eq (i : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 0) (i, 1)) :
    lemma1Coloring ⟨s((i, 0), (i, 1)), h⟩ = 4 :=
  lemma1Coloring_after_block0_eq i h

/-- The after-matching of block `1` in `lemma1Coloring` is monochromatic in color `1` (Black). -/
theorem lemma1Coloring_after_block1_eq (i : Fin 3)
    (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, 1) (i, 2)) :
    lemma1Coloring ⟨s((i, 1), (i, 2)), h⟩ = 1 := by
  change pairCol lemma1ColFn (prod3Equiv (i, 1)) (prod3Equiv (i, 2)) = 1
  fin_cases i <;> decide

/-- Every block `j : Fin 3` in `lemma1Coloring` is a seed satisfying `(a)` and `(b)`. -/
theorem lemma1Coloring_block_seed (j : Fin 3) :
    ∃ c₁ c₂ : Fin 5, c₁ ≠ c₂ ∧
      (∀ i₁ i₂ (h : (cycleGraph 3 □ cycleGraph 3).Adj (i₁, j) (i₂, j)),
        lemma1Coloring ⟨s((i₁, j), (i₂, j)), h⟩ ≠ c₁ ∧
          lemma1Coloring ⟨s((i₁, j), (i₂, j)), h⟩ ≠ c₂) ∧
      (∃ u ∈ ({c₁, c₂} : Set (Fin 5)),
        ∀ i (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, j - 1) (i, j)),
          lemma1Coloring ⟨s((i, j - 1), (i, j)), h⟩ ≠ u) ∧
      (∃ v ∈ ({c₁, c₂} : Set (Fin 5)),
        ∀ i (h : (cycleGraph 3 □ cycleGraph 3).Adj (i, j) (i, j + 1)),
          lemma1Coloring ⟨s((i, j), (i, j + 1)), h⟩ ≠ v) := by
  fin_cases j
  · refine ⟨3, 4, by decide, lemma1Coloring_block0_avoids,
      ⟨4, by simp, fun i _ ↦ ?_⟩, ⟨3, by simp, fun i _ ↦ ?_⟩⟩
    · change pairCol lemma1ColFn (prod3Equiv (i, 2)) (prod3Equiv (i, 0)) ≠ 4
      fin_cases i <;> decide
    · change pairCol lemma1ColFn (prod3Equiv (i, 0)) (prod3Equiv (i, 1)) ≠ 3
      fin_cases i <;> decide
  · refine ⟨1, 4, by decide, lemma1Coloring_block1_avoids,
      ⟨1, by simp, fun i _ ↦ ?_⟩, ⟨4, by simp, fun i _ ↦ ?_⟩⟩
    · change pairCol lemma1ColFn (prod3Equiv (i, 0)) (prod3Equiv (i, 1)) ≠ 1
      fin_cases i <;> decide
    · change pairCol lemma1ColFn (prod3Equiv (i, 1)) (prod3Equiv (i, 2)) ≠ 4
      fin_cases i <;> decide
  · refine ⟨1, 3, by decide, fun i₁ i₂ h ↦ ?_, ⟨3, by simp, fun i _ ↦ ?_⟩,
      ⟨1, by simp, fun i _ ↦ ?_⟩⟩
    · have hadj : (cycleGraph 3).Adj i₁ i₂ := boxProd_adj_left.mp h
      change pairCol lemma1ColFn (prod3Equiv (i₁, 2)) (prod3Equiv (i₂, 2)) ≠ 1 ∧
        pairCol lemma1ColFn (prod3Equiv (i₁, 2)) (prod3Equiv (i₂, 2)) ≠ 3
      fin_cases i₁ <;> fin_cases i₂
      all_goals first | exact absurd hadj (by decide) | decide
    · change pairCol lemma1ColFn (prod3Equiv (i, 1)) (prod3Equiv (i, 2)) ≠ 3
      fin_cases i <;> decide
    · change pairCol lemma1ColFn (prod3Equiv (i, 2)) (prod3Equiv (i, 0)) ≠ 1
      fin_cases i <;> decide

/-- The matching book thickness of `C_3 □ C_3` is `5`. -/
theorem matchingBookThickness_cycleGraph_three_boxProd_three :
    (cycleGraph 3 □ cycleGraph 3).matchingBookThickness = 5 :=
  le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding lemma1_isMatchingBookEmbedding)
    (five_le_matchingBookThickness_cycleGraph_boxProd (le_refl 3) (le_refl 3) ⟨1, rfl⟩)

/-- **Lemma 1 (`lm:C3`)**: `C_3 □ C_3` is nearly dispersable. -/
theorem lemma_1 : (cycleGraph 3 □ cycleGraph 3).IsNearlyDispersable := by
  rw [isNearlyDispersable_iff, matchingBookThickness_cycleGraph_three_boxProd_three,
    maxDegree_cycleGraph_boxProd (le_refl 3) (le_refl 3)]

/-! ### Lemma 2: Nearly dispersable embedding of $C_5 \square C_5$ -/

private def lemma2Pos (k : Fin 25) : Fin 25 :=
  let i := k.val % 5
  let j := k.val / 5
  let off :=
    if j = 0 then i
    else if j = 1 then 4 - i
    else if j = 2 then (if i < 3 then i else 7 - i)
    else if j = 3 then (i + 2) % 5
    else (if i < 3 then 2 - i else 7 - i)
  ⟨5 * j + off, by dsimp [off]; split_ifs <;> omega⟩

private def lemma2PosInv (k : Fin 25) : Fin 25 :=
  let i := k.val % 5
  let j := k.val / 5
  let off :=
    if j = 0 then i
    else if j = 1 then 4 - i
    else if j = 2 then (if i < 3 then i else 7 - i)
    else if j = 3 then (i + 3) % 5
    else (if i < 3 then 2 - i else 7 - i)
  ⟨5 * j + off, by dsimp [off]; split_ifs <;> omega⟩

private def lemma2ColFn (u v : Fin 25) : Fin 5 :=
  match u.val, v.val with
  | 0, 1 | 2, 3 | 6, 7 | 8, 13 | 10, 14 | 11, 12
  | 15, 20 | 16, 21 | 17, 22 | 18, 23 | 19, 24 => 0
  | 0, 4 | 1, 2 | 5, 6 | 8, 9 | 10, 11 | 12, 17
  | 13, 18 | 14, 19 | 15, 16 | 20, 21 | 22, 23 => 1
  | 0, 5 | 1, 6 | 2, 7 | 3, 8 | 4, 9 | 11, 16
  | 12, 13 | 20, 24 | 21, 22 => 2
  | 0, 20 | 1, 21 | 2, 22 | 3, 4 | 5, 10 | 6, 11
  | 7, 12 | 9, 14 | 15, 19 | 17, 18 | 23, 24 => 3
  | 3, 23 | 4, 24 | 5, 9 | 7, 8 | 10, 15 | 13, 14
  | 16, 17 | 18, 19 => 4
  | _, _ => 0

private def lemma2Edges : List (Fin 25 × Fin 25) :=
  [(0, 1), (0, 4), (0, 5), (0, 20), (1, 2), (1, 6), (1, 21), (2, 3), (2, 7), (2, 22),
   (3, 4), (3, 8), (3, 23), (4, 9), (4, 24), (5, 6), (5, 9), (5, 10), (6, 7), (6, 11),
   (7, 8), (7, 12), (8, 9), (8, 13), (9, 14), (10, 11), (10, 14), (10, 15), (11, 12), (11, 16),
   (12, 13), (12, 17), (13, 14), (13, 18), (14, 19), (15, 16), (15, 19), (15, 20), (16, 17),
   (16, 21), (17, 18), (17, 22), (18, 19), (18, 23), (19, 24), (20, 21), (20, 24), (21, 22),
   (22, 23), (23, 24)]

private def boxCycleAdjBool5 (u v : Fin 25) : Bool :=
  let x₁ := u.val % 5; let y₁ := u.val / 5
  let x₂ := v.val % 5; let y₂ := v.val / 5
  (((x₁ + 1) % 5 == x₂ || (x₂ + 1) % 5 == x₁) && y₁ == y₂) ||
    (x₁ == x₂ && ((y₁ + 1) % 5 == y₂ || (y₂ + 1) % 5 == y₁))

private lemma boxCycle5_adj_iff (u v : Fin 25) :
    (cycleGraph 5 □ cycleGraph 5).Adj (prod5Equiv.symm u) (prod5Equiv.symm v) ↔
      boxCycleAdjBool5 u v = true := by
  rw [boxProd_adj, cycleGraph_adj_iff_nat, cycleGraph_adj_iff_nat]
  simp only [boxCycleAdjBool5, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    prod5Equiv_symm_fst, prod5Equiv_symm_snd, Fin.ext_iff]
  exact or_congr_right and_comm

/-- Explicit vertex ordering `ω = (1..5, 10..6, 11,12,13,15,14, 19,20,16,17,18, 23,22,21,25,24)`
of `C_5 □ C_5` (Lemma 2). -/
def lemma2Order : (Fin 5 × Fin 5) ≃ Fin (Fintype.card (Fin 5 × Fin 5)) :=
  (prod5Equiv.trans (permOfFns lemma2Pos lemma2PosInv (by decide) (by decide))).trans
    (finCongr (by decide : 25 = Fintype.card (Fin 5 × Fin 5)))

/-- Explicit `5`-page edge coloring of `C_5 □ C_5` (Lemma 2: `0=Purple, 1=Blue, 2=Red, 3=Green,
4=Black`). -/
def lemma2Coloring : (cycleGraph 5 □ cycleGraph 5).EdgeLabeling (Fin 5) :=
  EdgeLabeling.mk (fun x y _ ↦ pairCol lemma2ColFn (prod5Equiv x) (prod5Equiv y))
    (fun x y _ ↦ pairCol_symm lemma2ColFn (prod5Equiv x) (prod5Equiv y))

/-- Explicit spine position of `(i, j)` under `lemma2Order`. -/
@[simp]
theorem lemma2Order_apply_val (i j : Fin 5) :
    (lemma2Order (i, j)).val = 5 * j.val +
      (if j = 0 then i.val
      else if j = 1 then 4 - i.val
      else if j = 2 then (if i.val < 3 then i.val else 7 - i.val)
      else if j = 3 then (i.val + 2) % 5
      else (if i.val < 3 then 2 - i.val else 7 - i.val)) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Each block `j : Fin 5` occupies the contiguous spine interval `[5 * j, 5 * (j + 1))`. -/
theorem lemma2Order_block_interval (i j : Fin 5) :
    5 * j.val ≤ (lemma2Order (i, j)).val ∧ (lemma2Order (i, j)).val < 5 * (j.val + 1) := by
  rw [lemma2Order_apply_val]
  fin_cases i <;> fin_cases j <;> decide

/-- Block index recovery by integer division in `lemma2Order`. -/
theorem lemma2Order_div (i j : Fin 5) : (lemma2Order (i, j)).val / 5 = j.val := by
  have h := lemma2Order_block_interval i j
  omega

/-- Blocks appear in strictly increasing counterclockwise order under `lemma2Order`. -/
theorem lemma2Order_lt_of_snd_lt {i₁ i₂ j₁ j₂ : Fin 5} (hj : j₁ < j₂) :
    lemma2Order (i₁, j₁) < lemma2Order (i₂, j₂) := by
  have h₁ := lemma2Order_block_interval i₁ j₁
  have h₂ := lemma2Order_block_interval i₂ j₂
  have hj' : j₁.val + 1 ≤ j₂.val := hj
  change (lemma2Order (i₁, j₁)).val < (lemma2Order (i₂, j₂)).val
  omega

/-- Any vertex placed between two vertices of the same block lies in that same block. -/
theorem lemma2Order_snd_eq_of_between {v₁ v₂ w : Fin 5 × Fin 5} (hsnd : v₁.2 = v₂.2)
    (h₁ : lemma2Order v₁ ≤ lemma2Order w) (h₂ : lemma2Order w ≤ lemma2Order v₂) :
    w.2 = v₁.2 := by
  rcases lt_trichotomy w.2 v₁.2 with hlt | heq | hgt
  · exact False.elim (not_lt_of_ge h₁ (lemma2Order_lt_of_snd_lt hlt))
  · exact heq
  · rw [hsnd] at hgt
    exact False.elim (not_lt_of_ge h₂ (lemma2Order_lt_of_snd_lt hgt))

/-- Every spine position in `[5 * j, 5 * (j + 1))` corresponds to a vertex in block `j`. -/
theorem lemma2Order_symm_snd_of_mem_block {j : Fin 5}
    {p : Fin (Fintype.card (Fin 5 × Fin 5))} (hlo : 5 * j.val ≤ p.val)
    (hhi : p.val < 5 * (j.val + 1)) : (lemma2Order.symm p).2 = j := by
  have hp : lemma2Order (lemma2Order.symm p) = p := lemma2Order.apply_symm_apply p
  have hdiv : (lemma2Order ((lemma2Order.symm p).1, (lemma2Order.symm p).2)).val / 5 =
      (lemma2Order.symm p).2.val :=
    lemma2Order_div _ _
  rw [Prod.mk.eta, hp] at hdiv
  ext
  omega

/-- Lemma 2 configuration is a valid `5`-page matching book embedding of `C_5 □ C_5`. -/
theorem lemma2_isMatchingBookEmbedding :
    (cycleGraph 5 □ cycleGraph 5).IsMatchingBookEmbedding 5 lemma2Order lemma2Coloring :=
  isMatchingBookEmbedding_of_edgeList prod5Equiv
    (by decide : 25 = Fintype.card (Fin 5 × Fin 5))
    (permOfFns lemma2Pos lemma2PosInv (by decide) (by decide))
    lemma2ColFn boxCycleAdjBool5 boxCycle5_adj_iff lemma2Edges
    (by decide) (by decide) (by decide) (by decide)

/-- Block `0` of `lemma2Coloring` uses only `{0, 1, 3}`, avoiding `2` (Red) and `4` (Black). -/
theorem lemma2Coloring_block0_avoids (i₁ i₂ : Fin 5)
    (h : (cycleGraph 5 □ cycleGraph 5).Adj (i₁, 0) (i₂, 0)) :
    lemma2Coloring ⟨s((i₁, 0), (i₂, 0)), h⟩ ≠ 2 ∧
      lemma2Coloring ⟨s((i₁, 0), (i₂, 0)), h⟩ ≠ 4 := by
  have hadj : (cycleGraph 5).Adj i₁ i₂ := boxProd_adj_left.mp h
  change pairCol lemma2ColFn (prod5Equiv (i₁, 0)) (prod5Equiv (i₂, 0)) ≠ 2 ∧
    pairCol lemma2ColFn (prod5Equiv (i₁, 0)) (prod5Equiv (i₂, 0)) ≠ 4
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | exact absurd hadj (by decide) | decide

/-- The before-matching of block `0` in `lemma2Coloring` avoids color `2` (Red). -/
theorem lemma2Coloring_before_block0_ne (i : Fin 5)
    (h : (cycleGraph 5 □ cycleGraph 5).Adj (i, 4) (i, 0)) :
    lemma2Coloring ⟨s((i, 4), (i, 0)), h⟩ ≠ 2 := by
  change pairCol lemma2ColFn (prod5Equiv (i, 4)) (prod5Equiv (i, 0)) ≠ 2
  fin_cases i <;> decide

/-- The after-matching of block `0` in `lemma2Coloring` is monochromatic in color `2` (Red). -/
theorem lemma2Coloring_after_block0_eq (i : Fin 5)
    (h : (cycleGraph 5 □ cycleGraph 5).Adj (i, 0) (i, 1)) :
    lemma2Coloring ⟨s((i, 0), (i, 1)), h⟩ = 2 := by
  change pairCol lemma2ColFn (prod5Equiv (i, 0)) (prod5Equiv (i, 1)) = 2
  fin_cases i <;> decide

/-- Blocks `0, 1, 3, 4` of `lemma2Coloring` are seeds satisfying `(a)` and `(b)`. -/
theorem lemma2Coloring_block_seed (j : Fin 5) (hj : j ≠ 2) :
    ∃ c₁ c₂ : Fin 5, c₁ ≠ c₂ ∧
      (∀ i₁ i₂ (h : (cycleGraph 5 □ cycleGraph 5).Adj (i₁, j) (i₂, j)),
        lemma2Coloring ⟨s((i₁, j), (i₂, j)), h⟩ ≠ c₁ ∧
          lemma2Coloring ⟨s((i₁, j), (i₂, j)), h⟩ ≠ c₂) ∧
      (∃ u ∈ ({c₁, c₂} : Set (Fin 5)),
        ∀ i (h : (cycleGraph 5 □ cycleGraph 5).Adj (i, j - 1) (i, j)),
          lemma2Coloring ⟨s((i, j - 1), (i, j)), h⟩ ≠ u) ∧
      (∃ v ∈ ({c₁, c₂} : Set (Fin 5)),
        ∀ i (h : (cycleGraph 5 □ cycleGraph 5).Adj (i, j) (i, j + 1)),
          lemma2Coloring ⟨s((i, j), (i, j + 1)), h⟩ ≠ v) := by
  fin_cases j
  · refine ⟨2, 4, by decide, lemma2Coloring_block0_avoids,
      ⟨2, by simp, fun i _ ↦ ?_⟩, ⟨4, by simp, fun i _ ↦ ?_⟩⟩
    · change pairCol lemma2ColFn (prod5Equiv (i, 4)) (prod5Equiv (i, 0)) ≠ 2
      fin_cases i <;> decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 0)) (prod5Equiv (i, 1)) ≠ 4
      fin_cases i <;> decide
  · refine ⟨2, 3, by decide, fun i₁ i₂ h ↦ ?_, ⟨3, by simp, fun i _ ↦ ?_⟩,
      ⟨2, by simp, fun i _ ↦ ?_⟩⟩
    · have hadj : (cycleGraph 5).Adj i₁ i₂ := boxProd_adj_left.mp h
      change pairCol lemma2ColFn (prod5Equiv (i₁, 1)) (prod5Equiv (i₂, 1)) ≠ 2 ∧
        pairCol lemma2ColFn (prod5Equiv (i₁, 1)) (prod5Equiv (i₂, 1)) ≠ 3
      fin_cases i₁ <;> fin_cases i₂
      all_goals first | exact absurd hadj (by decide) | decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 0)) (prod5Equiv (i, 1)) ≠ 3
      fin_cases i <;> decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 1)) (prod5Equiv (i, 2)) ≠ 2
      fin_cases i <;> decide
  · exact absurd rfl hj
  · refine ⟨0, 2, by decide, fun i₁ i₂ h ↦ ?_, ⟨0, by simp, fun i _ ↦ ?_⟩,
      ⟨2, by simp, fun i _ ↦ ?_⟩⟩
    · have hadj : (cycleGraph 5).Adj i₁ i₂ := boxProd_adj_left.mp h
      change pairCol lemma2ColFn (prod5Equiv (i₁, 3)) (prod5Equiv (i₂, 3)) ≠ 0 ∧
        pairCol lemma2ColFn (prod5Equiv (i₁, 3)) (prod5Equiv (i₂, 3)) ≠ 2
      fin_cases i₁ <;> fin_cases i₂
      all_goals first | exact absurd hadj (by decide) | decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 2)) (prod5Equiv (i, 3)) ≠ 0
      fin_cases i <;> decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 3)) (prod5Equiv (i, 4)) ≠ 2
      fin_cases i <;> decide
  · refine ⟨0, 4, by decide, fun i₁ i₂ h ↦ ?_, ⟨4, by simp, fun i _ ↦ ?_⟩,
      ⟨0, by simp, fun i _ ↦ ?_⟩⟩
    · have hadj : (cycleGraph 5).Adj i₁ i₂ := boxProd_adj_left.mp h
      change pairCol lemma2ColFn (prod5Equiv (i₁, 4)) (prod5Equiv (i₂, 4)) ≠ 0 ∧
        pairCol lemma2ColFn (prod5Equiv (i₁, 4)) (prod5Equiv (i₂, 4)) ≠ 4
      fin_cases i₁ <;> fin_cases i₂
      all_goals first | exact absurd hadj (by decide) | decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 3)) (prod5Equiv (i, 4)) ≠ 4
      fin_cases i <;> decide
    · change pairCol lemma2ColFn (prod5Equiv (i, 4)) (prod5Equiv (i, 0)) ≠ 0
      fin_cases i <;> decide

/-- Block `2` of `lemma2Coloring` uses four distinct colors `{0, 1, 2, 4}`, so `(a)` fails at
block `2`. -/
theorem lemma2Coloring_block2_uses_four_colors :
    ∀ c ∈ ({0, 1, 2, 4} : Set (Fin 5)), ∃ i₁ i₂ : Fin 5,
      ∃ h : (cycleGraph 5 □ cycleGraph 5).Adj (i₁, 2) (i₂, 2),
        lemma2Coloring ⟨s((i₁, 2), (i₂, 2)), h⟩ = c := by
  intro c hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨0, 4, boxProd_adj_left.mpr (by decide), by decide⟩
  · exact ⟨0, 1, boxProd_adj_left.mpr (by decide), by decide⟩
  · exact ⟨2, 3, boxProd_adj_left.mpr (by decide), by decide⟩
  · exact ⟨3, 4, boxProd_adj_left.mpr (by decide), by decide⟩

/-- The matching book thickness of `C_5 □ C_5` is `5`. -/
theorem matchingBookThickness_cycleGraph_five_boxProd_five :
    (cycleGraph 5 □ cycleGraph 5).matchingBookThickness = 5 :=
  le_antisymm
    (matchingBookThickness_le_of_isMatchingBookEmbedding lemma2_isMatchingBookEmbedding)
    (five_le_matchingBookThickness_cycleGraph_boxProd (by decide) (by decide) ⟨2, rfl⟩)

/-- **Lemma 2 (`lm:C5`)**: `C_5 □ C_5` is nearly dispersable. -/
theorem lemma_2 : (cycleGraph 5 □ cycleGraph 5).IsNearlyDispersable := by
  rw [isNearlyDispersable_iff, matchingBookThickness_cycleGraph_five_boxProd_five,
    maxDegree_cycleGraph_boxProd (by decide) (by decide)]

/-! ### Section 3, Figure 3 (`3colored_not_seed`): condition `(a)` without `(b)` -/

private def fig3Pos (k : Fin 15) : Fin 15 :=
  let i := k.val % 5
  let j := k.val / 5
  ⟨5 * j + if j = 1 then i else 4 - i, by split_ifs <;> omega⟩

private def fig3ColFn (u v : Fin 15) : Fin 5 :=
  match u.val, v.val with
  | 0, 5 | 6, 11 | 7, 12 | 8, 13 | 9, 14 => 0
  | 1, 2 | 3, 4 | 5, 9 | 6, 7 | 11, 12 | 13, 14 => 1
  | 0, 1 | 2, 3 | 5, 6 | 7, 8 | 10, 11 | 12, 13 => 2
  | 0, 4 | 5, 10 | 8, 9 => 3
  | 1, 6 | 2, 7 | 3, 8 | 4, 9 | 10, 14 => 4
  | _, _ => 0

private def fig3Edges : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9),
   (5, 6), (5, 9), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (8, 13), (9, 14),
   (10, 11), (10, 14), (11, 12), (12, 13), (13, 14)]

private def boxPathAdjBool53 (u v : Fin 15) : Bool :=
  let x₁ := u.val % 5; let y₁ := u.val / 5
  let x₂ := v.val % 5; let y₂ := v.val / 5
  (((x₁ + 1) % 5 == x₂ || (x₂ + 1) % 5 == x₁) && y₁ == y₂) ||
    (x₁ == x₂ && (y₁ + 1 == y₂ || y₂ + 1 == y₁))

private lemma boxPath53_adj_iff (u v : Fin 15) :
    (cycleGraph 5 □ pathGraph 3).Adj (prod53Equiv.symm u) (prod53Equiv.symm v) ↔
      boxPathAdjBool53 u v = true := by
  rw [boxProd_adj, cycleGraph_adj_iff_nat, pathGraph_adj]
  simp only [boxPathAdjBool53, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    prod53Equiv_symm_fst, prod53Equiv_symm_snd, Fin.ext_iff]
  exact or_congr_right and_comm

/-- Explicit en-bloc spine ordering of `C_5 □ P_3` realizing Figure 3 (`3colored_not_seed`),
with block `1` ordered `[0, 1, 2, 3, 4]` and blocks `0, 2` reversed `[4, 3, 2, 1, 0]`. -/
def fig3Order : (Fin 5 × Fin 3) ≃ Fin (Fintype.card (Fin 5 × Fin 3)) :=
  (prod53Equiv.trans (permOfFns fig3Pos fig3Pos (by decide) (by decide))).trans
    (finCongr (by decide : 15 = Fintype.card (Fin 5 × Fin 3)))

/-- Explicit `5`-page edge coloring of `C_5 □ P_3` realizing Figure 3 (`0=Purple, 1=Blue, 2=Red,
3=Green, 4=Black`): block `1` uses `r, b, r, g` around the perimeter and inner `b`, its
before-matching is `p, k, k, k, k`, and its after-matching is `g, p, p, p, p`. -/
def fig3Coloring : (cycleGraph 5 □ pathGraph 3).EdgeLabeling (Fin 5) :=
  EdgeLabeling.mk (fun x y _ ↦ pairCol fig3ColFn (prod53Equiv x) (prod53Equiv y))
    (fun x y _ ↦ pairCol_symm fig3ColFn (prod53Equiv x) (prod53Equiv y))

/-- Explicit spine position of `(i, j)` under `fig3Order`. -/
@[simp]
theorem fig3Order_apply_val (i : Fin 5) (j : Fin 3) :
    (fig3Order (i, j)).val = 5 * j.val + if j = 1 then i.val else 4 - i.val := by
  fin_cases i <;> fin_cases j <;> decide

/-- Blocks `0, 1, 2` occupy contiguous intervals `[5 * j, 5 * (j + 1))` in `fig3Order`. -/
theorem fig3Order_lt_of_snd_lt {i₁ i₂ : Fin 5} {j₁ j₂ : Fin 3} (hj : j₁ < j₂) :
    fig3Order (i₁, j₁) < fig3Order (i₂, j₂) := by
  have h₁ : 5 * j₁.val ≤ (fig3Order (i₁, j₁)).val ∧
      (fig3Order (i₁, j₁)).val < 5 * (j₁.val + 1) := by
    rw [fig3Order_apply_val]; fin_cases i₁ <;> fin_cases j₁ <;> decide
  have h₂ : 5 * j₂.val ≤ (fig3Order (i₂, j₂)).val ∧
      (fig3Order (i₂, j₂)).val < 5 * (j₂.val + 1) := by
    rw [fig3Order_apply_val]; fin_cases i₂ <;> fin_cases j₂ <;> decide
  have hj' : j₁.val + 1 ≤ j₂.val := hj
  change (fig3Order (i₁, j₁)).val < (fig3Order (i₂, j₂)).val
  omega

/-- Figure 3 realizes a valid `5`-page matching book embedding on `C_5 □ P_3`. -/
theorem fig3_isMatchingBookEmbedding :
    (cycleGraph 5 □ pathGraph 3).IsMatchingBookEmbedding 5 fig3Order fig3Coloring :=
  isMatchingBookEmbedding_of_edgeList prod53Equiv
    (by decide : 15 = Fintype.card (Fin 5 × Fin 3))
    (permOfFns fig3Pos fig3Pos (by decide) (by decide))
    fig3ColFn boxPathAdjBool53 boxPath53_adj_iff fig3Edges
    (by decide) (by decide) (by decide) (by decide)

/-- Figure 3 realizes a valid noncrossing `5`-edge coloring on `C_5 □ P_3`. -/
theorem fig3_isNoncrossingEdgeColoring :
    (cycleGraph 5 □ pathGraph 3).IsNoncrossingEdgeColoring fig3Order fig3Coloring :=
  fig3_isMatchingBookEmbedding.isNoncrossing

/-- Block `1` of Figure 3 satisfies condition `(a)`: its internal edges use only `{1, 2, 3}`
(`{Blue, Red, Green}`), avoiding both `0` (Purple) and `4` (Black). -/
theorem fig3_block1_satisfies_cond_a (i₁ i₂ : Fin 5)
    (h : (cycleGraph 5 □ pathGraph 3).Adj (i₁, 1) (i₂, 1)) :
    fig3Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 0 ∧
      fig3Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ 4 := by
  have hadj : (cycleGraph 5).Adj i₁ i₂ := boxProd_adj_left.mp h
  change pairCol fig3ColFn (prod53Equiv (i₁, 1)) (prod53Equiv (i₂, 1)) ≠ 0 ∧
    pairCol fig3ColFn (prod53Equiv (i₁, 1)) (prod53Equiv (i₂, 1)) ≠ 4
  fin_cases i₁ <;> fin_cases i₂
  all_goals first | exact absurd hadj (by decide) | decide

/-- Block `1` of Figure 3 fails condition `(b)` in its before-matching: for every pair of distinct
colors `{c₁, c₂}` avoided inside block `1` (necessarily `{0, 4}`, i.e. Purple and Black), the
before-matching between blocks `0` and `1` contains edges of both `c₁` and `c₂`. -/
theorem fig3_block1_fails_cond_b (c₁ c₂ : Fin 5) (hne : c₁ ≠ c₂)
    (hav : ∀ i₁ i₂ (h : (cycleGraph 5 □ pathGraph 3).Adj (i₁, 1) (i₂, 1)),
      fig3Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ c₁ ∧
        fig3Coloring ⟨s((i₁, 1), (i₂, 1)), h⟩ ≠ c₂) :
    (∃ i : Fin 5, ∃ h : (cycleGraph 5 □ pathGraph 3).Adj (i, 0) (i, 1),
      fig3Coloring ⟨s((i, 0), (i, 1)), h⟩ = c₁) ∧
    (∃ i : Fin 5, ∃ h : (cycleGraph 5 □ pathGraph 3).Adj (i, 0) (i, 1),
      fig3Coloring ⟨s((i, 0), (i, 1)), h⟩ = c₂) := by
  have h12 : (cycleGraph 5 □ pathGraph 3).Adj (1, 1) (2, 1) := boxProd_adj_left.mpr (by decide)
  have h01 : (cycleGraph 5 □ pathGraph 3).Adj (0, 1) (1, 1) := boxProd_adj_left.mpr (by decide)
  have h34 : (cycleGraph 5 □ pathGraph 3).Adj (3, 1) (4, 1) := boxProd_adj_left.mpr (by decide)
  have h1 := hav 1 2 h12
  have h2 := hav 0 1 h01
  have h3 := hav 3 4 h34
  have hc12 : fig3Coloring ⟨s((1, 1), (2, 1)), h12⟩ = 1 := by
    change pairCol fig3ColFn (prod53Equiv (1, 1)) (prod53Equiv (2, 1)) = 1
    decide
  have hc01 : fig3Coloring ⟨s((0, 1), (1, 1)), h01⟩ = 2 := by
    change pairCol fig3ColFn (prod53Equiv (0, 1)) (prod53Equiv (1, 1)) = 2
    decide
  have hc34 : fig3Coloring ⟨s((3, 1), (4, 1)), h34⟩ = 3 := by
    change pairCol fig3ColFn (prod53Equiv (3, 1)) (prod53Equiv (4, 1)) = 3
    decide
  rw [hc12] at h1
  rw [hc01] at h2
  rw [hc34] at h3
  have h001 : (cycleGraph 5 □ pathGraph 3).Adj (0, 0) (0, 1) := boxProd_adj_right.mpr (by decide)
  have h101 : (cycleGraph 5 □ pathGraph 3).Adj (1, 0) (1, 1) := boxProd_adj_right.mpr (by decide)
  have hc001 : fig3Coloring ⟨s((0, 0), (0, 1)), h001⟩ = 0 := by
    change pairCol fig3ColFn (prod53Equiv (0, 0)) (prod53Equiv (0, 1)) = 0
    decide
  have hc101 : fig3Coloring ⟨s((1, 0), (1, 1)), h101⟩ = 4 := by
    change pairCol fig3ColFn (prod53Equiv (1, 0)) (prod53Equiv (1, 1)) = 4
    decide
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all only [ne_eq, not_true_eq_false] <;>
    try contradiction
  · exact ⟨⟨0, h001, hc001⟩, ⟨1, h101, hc101⟩⟩
  · exact ⟨⟨1, h101, hc101⟩, ⟨0, h001, hc001⟩⟩

end Papers.arxiv_2108_11839
