module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Paths
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Graphs with Truncated Metric Dimension $n - 1$ and Diameter Bounds

This module formalizes Lemma 4.1, Corollary 4.1, and the diameter $\ge 3$ and
non-resolving-triple infrastructure for Lemma 4.2 of Richard C. Tillquist, Rafael M. Frongillo,
and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Lemma 4.1 (``)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one` — for any connected
   non-complete graph $G$ on $n > 2$ vertices, $\beta_1(G) < n - 1$.
2. **Corollary 4.1 (``)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_top`,
   `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top`, and
   `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top` — for
   $n \ge 2$ and $k > 0$, $\beta_k(G) = n - 1$ if and only if $G \cong K_n$.
3. **Diameter $\ge 3$ upper bound and triple obstruction**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_lt_card_sub_two_of_three_le_diam` ($\beta_k(G) <
   n - 2$ when $\mathrm{diam}(G) \ge 3$ and $G \not\cong P_4$) and
   `Papers.arxiv_2106_14314.no_resolving_triple_compl` (every triple of vertices in a
   $\beta_1(G) = n - 2$ graph contains two vertices with identical neighborhoods outside the
   triple).

## Main declarations

* `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_top`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top`.
* `Papers.arxiv_2106_14314.truncatedMetricDim_lt_card_sub_two_of_three_le_diam`,
  `Papers.arxiv_2106_14314.no_resolving_triple_compl`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Lemma 4.1 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_one_lt_card_sub_one`.
  * Corollary 4.1 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_top`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_eq_top`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top`.
  * Lemma 4.2 (``, diameter $\ge 3$ and triple step):
    `Papers.arxiv_2106_14314.truncatedMetricDim_lt_card_sub_two_of_three_le_diam`,
    `Papers.arxiv_2106_14314.no_resolving_triple_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

variable {V : Type*}

/-! ### Graphs with $\beta_k(G) = n - 1$ (Lemma 4.1 and Corollary 4.1) -/

/-- **Lemma 4.1 (``)**: if $G$ is a finite connected non-complete graph on
$n > 2$ vertices, then $\beta_1(G) < n - 1$. -/
theorem truncatedMetricDim_one_lt_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne_top : G ≠ ⊤) (hn : 2 < Fintype.card V) :
    truncatedMetricDim G 1 < Fintype.card V - 1 := by
  classical
  have hex_nonadj : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h; push Not at h; apply hne_top; ext x y
    exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ h x y hne⟩
  obtain ⟨u, v, huv, hnotadj⟩ := hex_nonadj
  obtain ⟨w, hvw⟩ : ∃ w : V, G.Adj v w := by
    obtain ⟨p, -⟩ := (hconn v u).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl huv.symm
    | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
  have hwu : w ≠ u := fun h ↦ hnotadj (h ▸ hvw.symm)
  have hwv : w ≠ v := hvw.ne.symm
  let R : Finset V := Finset.univ \ {u, w}
  have hcard : R.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hwu.symm]
  have hvR : v ∈ R := by
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or]
    exact ⟨huv.symm, hwv.symm⟩
  have hR : IsTruncatedResolving G 1 (R : Set V) := by
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨⟨v, Finset.mem_coe.mpr hvR⟩, fun x y heq ↦ ?_⟩
    by_cases hx : x ∈ R
    · have hEq := heq x (Finset.mem_coe.mpr hx)
      rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq
      exact hEq.symm
    · by_cases hy : y ∈ R
      · have hEq := heq y (Finset.mem_coe.mpr hy)
        rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq
        exact hEq
      · have hx' : x = u ∨ x = w := or_iff_not_imp_left.mpr fun h ↦ by simpa [R, h] using hx
        have hy' : y = u ∨ y = w := or_iff_not_imp_left.mpr fun h ↦ by simpa [R, h] using hy
        have hEqv := heq v (Finset.mem_coe.mpr hvR)
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn] at hEqv
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · rfl
        · simp [huv, hnotadj, hwv, hvw.symm] at hEqv
        · simp [huv, hnotadj, hwv, hvw.symm] at hEqv
        · rfl
  have hle : truncatedMetricDim G 1 ≤ Fintype.card V - 2 :=
    (truncatedMetricDim_le_of_isTruncatedResolving hR).trans_eq hcard
  omega

/-- On a complete graph `⊤` with `n ≥ 2` vertices,
`truncatedMetricDim (⊤ : SimpleGraph V) k = n - 1` for every `k : ℕ`. -/
theorem truncatedMetricDim_top [Fintype V] [Nontrivial V] (k : ℕ) :
    truncatedMetricDim (⊤ : SimpleGraph V) k = Fintype.card V - 1 := by
  classical
  have hle : truncatedMetricDim (⊤ : SimpleGraph V) k ≤ Fintype.card V - 1 :=
    truncatedMetricDim_le_card_sub_one (⊤ : SimpleGraph V) k
  have hge : Fintype.card V - 1 ≤ truncatedMetricDim (⊤ : SimpleGraph V) k := by
    refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
    rw [isTruncatedResolving_def] at hR
    by_contra hlt
    have hcard : 2 ≤ (Finset.univ \ R).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ R).card)
    have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    have heq : u = v := hR.2 fun r hr ↦ by
      have hur : u ≠ r := fun h ↦ huR (h ▸ Finset.mem_coe.mp hr)
      have hvr : v ≠ r := fun h ↦ hvR (h ▸ Finset.mem_coe.mp hr)
      simp [truncatedEDist_def, edist_top_of_ne hur, edist_top_of_ne hvr]
    exact huv heq
  exact le_antisymm hle hge

/-- **Corollary 4.1 (``)**: for $n = |V| \ge 2$, $k > 0$, and a finite
connected graph $G$, $\beta_k(G) = n - 1$ if and only if $G = \top$. -/
theorem truncatedMetricDim_eq_card_sub_one_iff_eq_top [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k) :
    truncatedMetricDim G k = Fintype.card V - 1 ↔ G = ⊤ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  classical
  constructor
  · intro hdim
    by_cases hn2 : Fintype.card V = 2
    · ext u v
      refine ⟨Adj.ne, fun huv ↦ ?_⟩
      obtain ⟨p, -⟩ := (hconn u v).exists_walk_length_eq_dist
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj _ =>
        have hwu : w ≠ u := hadj.ne.symm
        have hwv : w = v := by
          by_contra hne
          have hsub : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
          have h3 : ({u, v, w} : Finset V).card = 3 := by
            have hu_not : u ∉ ({v, w} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨huv, hwu.symm⟩
            rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair (Ne.symm hne)]
          omega
        exact hwv ▸ hadj
    · by_contra hne_top
      have hlt := truncatedMetricDim_one_lt_card_sub_one hconn hne_top (by omega)
      have hle : truncatedMetricDim G k ≤ truncatedMetricDim G 1 :=
        truncatedMetricDim_antitone G hk
      omega
  · rintro rfl
    exact truncatedMetricDim_top k

/-- Isomorphism-form statement of Corollary 4.1: for $n = |V| \ge 2$, $k > 0$, and $G$ connected,
$\beta_k(G) = n - 1 \iff G \cong K_n$. -/
theorem truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k) :
    truncatedMetricDim G k = Fintype.card V - 1 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [truncatedMetricDim_eq_card_sub_one_iff_eq_top hconn hn hk]
  constructor
  · rintro rfl; exact ⟨⟨Fintype.equivFin V, by intro u v; simp⟩⟩
  · rintro ⟨f⟩; ext u v; simpa using f.map_adj_iff.symm

/-! ### Diameter $\ge 3$ Upper Bound and Non-Resolving Triples -/

/-- For any finite connected graph of diameter `≥ 3` not isomorphic to `P_4`,
`truncatedMetricDim G k < |V| - 2` for every `k ≥ 1`. -/
theorem truncatedMetricDim_lt_card_sub_two_of_three_le_diam [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : 3 ≤ G.diam) (hnotP4 : IsEmpty (G ≃g pathGraph 4))
    {k : ℕ} (hk : 1 ≤ k) : truncatedMetricDim G k < Fintype.card V - 2 := by
  classical
  have hex3 : ∃ v₁ v₄ : V, G.dist v₁ v₄ = 3 := by
    have : Nonempty V := hconn.nonempty
    obtain ⟨u, w, huw⟩ := @exists_edist_eq_ediam_of_finite V G _ _
    have hduw : 3 ≤ G.dist u w := by
      have hcast : (G.dist u w : ℕ∞) = G.ediam := by rw [(hconn u w).coe_dist_eq_edist, huw]
      have hdiam_eq : G.diam = G.dist u w := by rw [diam, ← hcast, ENat.toNat_natCast]
      omega
    suffices hdesc : ∀ d : ℕ, 3 ≤ d → (∃ x : V, G.dist u x = d) → ∃ y : V, G.dist u y = 3 by
      obtain ⟨y, hy⟩ := hdesc (G.dist u w) hduw ⟨w, rfl⟩
      exact ⟨u, y, hy⟩
    intro d hd hex
    induction d, hd using Nat.le_induction with
    | base => exact hex
    | succ m hm ih =>
      obtain ⟨x, hx⟩ := hex
      obtain ⟨z, -, hz⟩ := exists_adj_dist_pred hconn hx
      exact ih ⟨z, hz⟩
  obtain ⟨v₁, v₄, hv14⟩ := hex3
  obtain ⟨v₃, hv34, hv13⟩ := exists_adj_dist_pred hconn hv14
  obtain ⟨v₂, hv23, hv12⟩ := exists_adj_dist_pred hconn hv13
  have hv12_adj : G.Adj v₁ v₂ := dist_eq_one_iff_adj.mp hv12
  have hd24 : G.dist v₂ v₄ = 2 := by
    have hle : G.dist v₂ v₄ ≤ 2 := dist_le (Walk.cons hv23 (Walk.cons hv34 .nil))
    have htri : G.dist v₁ v₄ ≤ G.dist v₁ v₂ + G.dist v₂ v₄ := hconn.dist_triangle
    omega
  have h12 : v₁ ≠ v₂ := hv12_adj.ne
  have h13 : v₁ ≠ v₃ := fun h ↦ by subst h; simp at hv13
  have h14 : v₁ ≠ v₄ := fun h ↦ by subst h; simp at hv14
  have h23 : v₂ ≠ v₃ := hv23.ne
  have h24 : v₂ ≠ v₄ := fun h ↦ by subst h; simp at hd24
  have h34 : v₃ ≠ v₄ := hv34.ne
  have hnot13 : ¬ G.Adj v₁ v₃ := fun h ↦ by have := dist_eq_one_iff_adj.mpr h; omega
  have hnot14 : ¬ G.Adj v₁ v₄ := fun h ↦ by have := dist_eq_one_iff_adj.mpr h; omega
  have hnot24 : ¬ G.Adj v₂ v₄ := fun h ↦ by have := dist_eq_one_iff_adj.mpr h; omega
  let P : Finset V := {v₁, v₂, v₃, v₄}
  have hPcard : P.card = 4 := by simp [P, h12, h13, h14, h23, h24, h34]
  have hex_off : ∃ v : V, v ∉ P := by
    by_contra hall; push Not at hall
    have hcard4 : Fintype.card V = 4 := by
      have : P = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [← Finset.card_univ, ← this, hPcard]
    let f : Fin 4 → V
      | 0 => v₁
      | 1 => v₂
      | 2 => v₃
      | 3 => v₄
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, h12, h13, h14, h23, h24, h34, h12.symm, h13.symm,
        h14.symm, h23.symm, h24.symm, h34.symm] at hij ⊢
    let e : Fin 4 ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard4]⟩)
    have hnot13' : ¬ G.Adj v₃ v₁ := fun h ↦ hnot13 h.symm
    have hnot14' : ¬ G.Adj v₄ v₁ := fun h ↦ hnot14 h.symm
    have hnot24' : ¬ G.Adj v₄ v₂ := fun h ↦ hnot24 h.symm
    have hiso : pathGraph 4 ≃g G := ⟨e, fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [e, f, pathGraph_adj, hv12_adj, hv23, hv34, hv12_adj.symm, hv23.symm, hv34.symm,
          hnot13, hnot14, hnot24, hnot13', hnot14', hnot24']⟩
    exact hnotP4.elim hiso.symm
  obtain ⟨v₀, hv₀⟩ := hex_off
  obtain ⟨v, hvP, hvp_adj⟩ :
      ∃ v : V, v ∉ P ∧ (G.Adj v v₁ ∨ G.Adj v v₂ ∨ G.Adj v v₃ ∨ G.Adj v v₄) := by
    obtain ⟨p, -⟩ := (hconn v₁ v₀).exists_walk_length_eq_dist
    obtain ⟨d, -, hd1, hd2⟩ :=
      p.exists_boundary_dart (P : Set V) (by simp [P]) (by simpa using hv₀)
    refine ⟨d.snd, by simpa using hd2, ?_⟩
    have hd1' : d.fst = v₁ ∨ d.fst = v₂ ∨ d.fst = v₃ ∨ d.fst = v₄ := by simpa [P] using hd1
    rcases hd1' with h | h | h | h
    · exact Or.inl (h ▸ d.adj.symm)
    · exact Or.inr (Or.inl (h ▸ d.adj.symm))
    · exact Or.inr (Or.inr (Or.inl (h ▸ d.adj.symm)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ d.adj.symm)))
  have hnot_both : ¬ (G.Adj v v₁ ∧ G.Adj v v₄) := by
    rintro ⟨ha1, ha4⟩
    have hle : G.dist v₁ v₄ ≤ 2 := dist_le (Walk.cons ha1.symm (Walk.cons ha4 .nil))
    omega
  have hgoal_from_R : ∀ (a b c : V), a ≠ b → a ≠ c → b ≠ c →
      IsTruncatedResolving G 1 ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V) →
      truncatedMetricDim G k < Fintype.card V - 2 := by
    intro a b c hab hac hbc hR
    have : Nonempty V := ⟨a⟩
    have hcard_abc : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
    have hcard_R : (Finset.univ \ ({a, b, c} : Finset V)).card = Fintype.card V - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_abc]
    have hle1 : truncatedMetricDim G 1 ≤ Fintype.card V - 3 :=
      (truncatedMetricDim_le_of_isTruncatedResolving hR).trans_eq hcard_R
    have hlek : truncatedMetricDim G k ≤ truncatedMetricDim G 1 :=
      truncatedMetricDim_antitone G hk
    have hcard5 : 5 ≤ Fintype.card V := by
      have : (insert v P).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hvP, hPcard] at this; exact this
    omega
  have hres_check : ∀ (a b c r₁ r₂ : V),
      r₁ ∉ ({a, b, c} : Finset V) → r₂ ∉ ({a, b, c} : Finset V) →
      (∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V),
        truncatedDist G 1 x r₁ = truncatedDist G 1 y r₁ →
        truncatedDist G 1 x r₂ = truncatedDist G 1 y r₂ → x = y) →
      IsTruncatedResolving G 1 ((Finset.univ \ ({a, b, c} : Finset V) : Finset V) : Set V) := by
    intro a b c r₁ r₂ hr₁ hr₂ hsep
    let R := Finset.univ \ ({a, b, c} : Finset V)
    have hr₁R : r₁ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₁⟩
    have hr₂R : r₂ ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₂⟩
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨⟨r₁, Finset.mem_coe.mpr hr₁R⟩, fun x y heq ↦ ?_⟩
    by_cases hx : x ∈ R
    · have hEq := heq x (Finset.mem_coe.mpr hx)
      rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq.symm
    · by_cases hy : y ∈ R
      · have hEq := heq y (Finset.mem_coe.mpr hy)
        rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq
      · have hx' : x ∈ ({a, b, c} : Finset V) := by simpa only [R, Finset.mem_sdiff,
          Finset.mem_univ, true_and, not_not] using hx
        have hy' : y ∈ ({a, b, c} : Finset V) := by simpa only [R, Finset.mem_sdiff,
          Finset.mem_univ, true_and, not_not] using hy
        exact hsep x hx' y hy'
          (heq r₁ (Finset.mem_coe.mpr hr₁R)) (heq r₂ (Finset.mem_coe.mpr hr₂R))
  have hv1 : v ≠ v₁ := fun h ↦ hvP (by simp [P, h])
  have hv2 : v ≠ v₂ := fun h ↦ hvP (by simp [P, h])
  have hv3 : v ≠ v₃ := fun h ↦ hvP (by simp [P, h])
  have hv4 : v ≠ v₄ := fun h ↦ hvP (by simp [P, h])
  by_cases ha1 : G.Adj v v₁
  · have ha4 : ¬ G.Adj v v₄ := fun h ↦ hnot_both ⟨ha1, h⟩
    by_cases ha3 : G.Adj v v₃
    · refine hgoal_from_R v₂ v₃ v₄ h23 h24 h34 (hres_check v₂ v₃ v₄ v v₁
        (by simp [hv2, hv3, hv4]) (by simp [h12, h13, h14]) fun x hx y hy hEq1 hEq2 ↦ ?_)
      have h23_sep : truncatedDist G 1 v₂ v₁ ≠ truncatedDist G 1 v₃ v₁ := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₃ v₁ := fun h ↦ hnot13 h.symm
        simp only [h12.symm, h13.symm, hv12_adj.symm, hn, ↓reduceIte]; decide
      have h24_sep : truncatedDist G 1 v₂ v₁ ≠ truncatedDist G 1 v₄ v₁ := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₄ v₁ := fun h ↦ hnot14 h.symm
        simp only [h12.symm, h14.symm, hv12_adj.symm, hn, ↓reduceIte]; decide
      have h34_sep : truncatedDist G 1 v₃ v ≠ truncatedDist G 1 v₄ v := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₄ v := fun h ↦ ha4 h.symm
        simp only [hv3.symm, hv4.symm, ha3.symm, hn, ↓reduceIte]; decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rfl
      · exact absurd hEq2 h23_sep
      · exact absurd hEq2 h24_sep
      · exact absurd hEq2.symm h23_sep
      · rfl
      · exact absurd hEq1 h34_sep
      · exact absurd hEq2.symm h24_sep
      · exact absurd hEq1.symm h34_sep
      · rfl
    · refine hgoal_from_R v₁ v₃ v₄ h13 h14 h34 (hres_check v₁ v₃ v₄ v v₂
        (by simp [hv1, hv3, hv4]) (by simp [h12.symm, h23, h24]) fun x hx y hy hEq1 hEq2 ↦ ?_)
      have h13_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₃ v := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₃ v := fun h ↦ ha3 h.symm
        simp only [hv1.symm, hv3.symm, ha1.symm, hn, ↓reduceIte]; decide
      have h14_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₄ v := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₄ v := fun h ↦ ha4 h.symm
        simp only [hv1.symm, hv4.symm, ha1.symm, hn, ↓reduceIte]; decide
      have h34_sep : truncatedDist G 1 v₃ v₂ ≠ truncatedDist G 1 v₄ v₂ := by
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
        have hn : ¬ G.Adj v₄ v₂ := fun h ↦ hnot24 h.symm
        simp only [h23.symm, h24.symm, hv23.symm, hn, ↓reduceIte]; decide
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rfl
      · exact absurd hEq1 h13_sep
      · exact absurd hEq1 h14_sep
      · exact absurd hEq1.symm h13_sep
      · rfl
      · exact absurd hEq2 h34_sep
      · exact absurd hEq1.symm h14_sep
      · exact absurd hEq2.symm h34_sep
      · rfl
  · by_cases ha4 : G.Adj v v₄
    · by_cases ha2 : G.Adj v v₂
      · refine hgoal_from_R v₁ v₂ v₃ h12 h13 h23 (hres_check v₁ v₂ v₃ v v₄
          (by simp [hv1, hv2, hv3]) (by simp [h14.symm, h24.symm, h34.symm])
          fun x hx y hy hEq1 hEq2 ↦ ?_)
        have h12_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₂ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₁ v := fun h ↦ ha1 h.symm
          simp only [hv1.symm, hv2.symm, hn, ha2.symm, ↓reduceIte]; decide
        have h13_sep : truncatedDist G 1 v₁ v₄ ≠ truncatedDist G 1 v₃ v₄ := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          simp only [h14, h34, hnot14, hv34, ↓reduceIte]; decide
        have h23_sep : truncatedDist G 1 v₂ v₄ ≠ truncatedDist G 1 v₃ v₄ := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          simp only [h24, h34, hnot24, hv34, ↓reduceIte]; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hEq1 h12_sep
        · exact absurd hEq2 h13_sep
        · exact absurd hEq1.symm h12_sep
        · rfl
        · exact absurd hEq2 h23_sep
        · exact absurd hEq2.symm h13_sep
        · exact absurd hEq2.symm h23_sep
        · rfl
      · refine hgoal_from_R v₁ v₂ v₄ h12 h14 h24 (hres_check v₁ v₂ v₄ v v₃
          (by simp [hv1, hv2, hv4]) (by simp [h13.symm, h23.symm, h34])
          fun x hx y hy hEq1 hEq2 ↦ ?_)
        have h12_sep : truncatedDist G 1 v₁ v₃ ≠ truncatedDist G 1 v₂ v₃ := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          simp only [h13, h23, hnot13, hv23, ↓reduceIte]; decide
        have h14_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₄ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₁ v := fun h ↦ ha1 h.symm
          simp only [hv1.symm, hv4.symm, hn, ha4.symm, ↓reduceIte]; decide
        have h24_sep : truncatedDist G 1 v₂ v ≠ truncatedDist G 1 v₄ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₂ v := fun h ↦ ha2 h.symm
          simp only [hv2.symm, hv4.symm, hn, ha4.symm, ↓reduceIte]; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hEq2 h12_sep
        · exact absurd hEq1 h14_sep
        · exact absurd hEq2.symm h12_sep
        · rfl
        · exact absurd hEq1 h24_sep
        · exact absurd hEq1.symm h14_sep
        · exact absurd hEq1.symm h24_sep
        · rfl
    · have ha23 : G.Adj v v₂ ∨ G.Adj v v₃ := by tauto
      rcases ha23 with ha2 | ha3
      · refine hgoal_from_R v₁ v₂ v₄ h12 h14 h24 (hres_check v₁ v₂ v₄ v v₃
          (by simp [hv1, hv2, hv4]) (by simp [h13.symm, h23.symm, h34])
          fun x hx y hy hEq1 hEq2 ↦ ?_)
        have h12_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₂ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₁ v := fun h ↦ ha1 h.symm
          simp only [hv1.symm, hv2.symm, hn, ha2.symm, ↓reduceIte]; decide
        have h14_sep : truncatedDist G 1 v₁ v₃ ≠ truncatedDist G 1 v₄ v₃ := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          simp only [h13, h34.symm, hnot13, hv34.symm, ↓reduceIte]; decide
        have h24_sep : truncatedDist G 1 v₂ v ≠ truncatedDist G 1 v₄ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₄ v := fun h ↦ ha4 h.symm
          simp only [hv2.symm, hv4.symm, ha2.symm, hn, ↓reduceIte]; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hEq1 h12_sep
        · exact absurd hEq2 h14_sep
        · exact absurd hEq1.symm h12_sep
        · rfl
        · exact absurd hEq1 h24_sep
        · exact absurd hEq2.symm h14_sep
        · exact absurd hEq1.symm h24_sep
        · rfl
      · refine hgoal_from_R v₁ v₃ v₄ h13 h14 h34 (hres_check v₁ v₃ v₄ v v₂
          (by simp [hv1, hv3, hv4]) (by simp [h12.symm, h23, h24])
          fun x hx y hy hEq1 hEq2 ↦ ?_)
        have h13_sep : truncatedDist G 1 v₁ v ≠ truncatedDist G 1 v₃ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₁ v := fun h ↦ ha1 h.symm
          simp only [hv1.symm, hv3.symm, hn, ha3.symm, ↓reduceIte]; decide
        have h14_sep : truncatedDist G 1 v₁ v₂ ≠ truncatedDist G 1 v₄ v₂ := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₄ v₂ := fun h ↦ hnot24 h.symm
          simp only [h12, h24.symm, hv12_adj, hn, ↓reduceIte]; decide
        have h34_sep : truncatedDist G 1 v₃ v ≠ truncatedDist G 1 v₄ v := by
          rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn]
          have hn : ¬ G.Adj v₄ v := fun h ↦ ha4 h.symm
          simp only [hv3.symm, hv4.symm, ha3.symm, hn, ↓reduceIte]; decide
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hEq1 h13_sep
        · exact absurd hEq2 h14_sep
        · exact absurd hEq1.symm h13_sep
        · rfl
        · exact absurd hEq1 h34_sep
        · exact absurd hEq2.symm h14_sep
        · exact absurd hEq1.symm h34_sep
        · rfl

/-- If `truncatedMetricDim G 1 = |V| - 2` on a finite connected graph with `|V| ≥ 4`, then
for any three distinct vertices `a, b, c`, some two of them agree in adjacency on all vertices
outside `{a, b, c}`. -/
theorem no_resolving_triple_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hdim : truncatedMetricDim G 1 = Fintype.card V - 2)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x ∈ ({a, b, c} : Finset V), ∃ y ∈ ({a, b, c} : Finset V), x ≠ y ∧
      ∀ r : V, r ∉ ({a, b, c} : Finset V) → (G.Adj x r ↔ G.Adj y r) := by
  classical
  by_contra h; push Not at h
  let R : Finset V := Finset.univ \ ({a, b, c} : Finset V)
  have hcard_abc : Finset.card (insert a {b, c}) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]; simp [hab, hac]
  have hcard_R : R.card = Fintype.card V - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_abc]
  have hR : IsTruncatedResolving G 1 (R : Set V) := by
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega)), fun x y heq ↦ ?_⟩
    by_cases hx : x ∈ R
    · have hEq := heq x (Finset.mem_coe.mpr hx)
      rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq.symm
    · by_cases hy : y ∈ R
      · have hEq := heq y (Finset.mem_coe.mpr hy)
        rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq; exact hEq
      · by_contra hxy
        have hx' : x ∈ ({a, b, c} : Finset V) := by
          simpa only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hx
        have hy' : y ∈ ({a, b, c} : Finset V) := by
          simpa only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hy
        obtain ⟨r, hr, hdiff⟩ := h x hx' y hy' hxy
        have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
        have hEq := heq r (Finset.mem_coe.mpr hrR)
        rw [truncatedDist_one_eq_adj hconn, truncatedDist_one_eq_adj hconn] at hEq
        have hxr : x ≠ r := fun he ↦ hr (he ▸ hx')
        have hyr : y ≠ r := fun he ↦ hr (he ▸ hy')
        simp only [hxr, hyr, ↓reduceIte] at hEq
        have hiff : G.Adj x r ↔ G.Adj y r := by
          split_ifs at hEq with h1 h2 h2
          · exact iff_of_true h1 h2
          · omega
          · omega
          · exact iff_of_false h1 h2
        rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hiff.mp h1)
        · exact h1 (hiff.mpr h2)
  have hle := (truncatedMetricDim_le_of_isTruncatedResolving hR).trans_eq hcard_R
  omega

end Papers.arxiv_2106_14314
