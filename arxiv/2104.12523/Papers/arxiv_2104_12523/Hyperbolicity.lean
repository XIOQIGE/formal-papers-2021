module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Coudert, André Nusser, Laurent
   Viennot, "Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity
   Computation", arXiv:2104.12523, https://arxiv.org/abs/2104.12523. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12523.Iterator

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Hyperbolicity Lemmas, Pruning Criteria, and Algorithm 1 (`arXiv:2104.12523`, §4.2)

Formalization of the structural hyperbolicity lemmas, skippable/acceptable/valuable vertex
pruning criteria, and exactness of Algorithm 1 (`alg:hyp`) from Coudert, Nusser, and Viennot
(`arXiv:2104.12523`, Section 4.2, `main.tex:304-383`):

* **Lemma 2** (`lem:certificate`, `main.tex:308-310`): there exist two far-apart pairs `(u, v)`
  and `(x, y)` attaining `deltaFour G u v x y = hyperbolicity G` (with `S₁` maximal).
* **Lemma 3** (`lem:shape`, `main.tex:312-316`): `deltaFour G u v x y` is bounded above by all
  six pairwise distances among `(u, v, x, y)`, and by `(1 / 2) * min (d(u, v)) (d(x, y))` when
  `S₁ = d(u, v) + d(x, y)` is largest.
* **Lemma 4** (`lem:skippable`, `main.tex:363-371`): exactness of all four `(x, y, δ_L)`-skippable
  pruning conditions.
* **Lemma 5** (`lem:valuable`, `main.tex:375-378`): for any fixed node `c`, every improving
  four-tuple `(x, y, v, w)` with `S₁` largest has both `v, w` acceptable and at least one
  `c`-valuable.
* **Algorithm 1** (`alg:hyp`, `main.tex:331-355`): faithful implementation `borassiHyperbolicity`
  and full proof of exactness `borassiHyperbolicity G F c = hyperbolicity G`.
-/

public section

namespace Papers.arxiv_2104_12523

open SimpleGraph

/-! ### Lemma 2 (`lem:certificate`): Far-Apart Certifying Four-Tuple -/

section CertificateAndShape

variable {V : Type*}

/-- Helper step for Lemma 2: if `(u, v, x, y)` achieves positive `twiceHyperbolicity G` with
`S₁` largest and maximizes `S₁` among all such four-tuples, then `u` is `v`-far. -/
private lemma isFar_first_of_max_sum₁ [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hpos : 0 < twiceHyperbolicity G) {u v x y : V}
    (heq : twiceDeltaFour G u v x y = twiceHyperbolicity G)
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y)
    (hmax : ∀ a b c d : V,
      twiceDeltaFour G a b c d = twiceHyperbolicity G →
      fourPointSum₂ G a b c d ≤ fourPointSum₁ G a b c d →
      fourPointSum₃ G a b c d ≤ fourPointSum₁ G a b c d →
      fourPointSum₁ G a b c d ≤ fourPointSum₁ G u v x y) :
    IsFar G v u := by
  rw [isFar_iff]
  intro w hadj
  by_contra hlt
  push Not at hlt
  have hstep_vw : G.dist v w ≤ G.dist v u + 1 := by
    have := hconn.dist_triangle (u := v) (v := u) (w := w)
    rwa [dist_eq_one_iff_adj.mpr hadj] at this
  have hdist_vw : G.dist v w = G.dist v u + 1 := by omega
  have hstep_wx : G.dist w x ≤ G.dist u x + 1 := by
    have := hconn.dist_triangle (u := w) (v := u) (w := x)
    rwa [dist_eq_one_iff_adj.mpr hadj.symm, Nat.add_comm] at this
  have hstep_wy : G.dist w y ≤ G.dist u y + 1 := by
    have := hconn.dist_triangle (u := w) (v := u) (w := y)
    rwa [dist_eq_one_iff_adj.mpr hadj.symm, Nat.add_comm] at this
  have hs1' : fourPointSum₁ G w v x y = fourPointSum₁ G u v x y + 1 := by
    rw [fourPointSum₁_eq, fourPointSum₁_eq, SimpleGraph.dist_comm (u := w) (v := v),
      SimpleGraph.dist_comm (u := u) (v := v)]
    omega
  have hs2' : fourPointSum₂ G w v x y ≤ fourPointSum₂ G u v x y + 1 := by
    rw [fourPointSum₂_eq, fourPointSum₂_eq]
    omega
  have hs3' : fourPointSum₃ G w v x y ≤ fourPointSum₃ G u v x y + 1 := by
    rw [fourPointSum₃_eq, fourPointSum₃_eq]
    omega
  have hgap := twiceDeltaFour_eq_of_sum₁_max h12 h13
  rw [heq] at hgap
  have h12' : fourPointSum₂ G w v x y ≤ fourPointSum₁ G w v x y := by omega
  have h13' : fourPointSum₃ G w v x y ≤ fourPointSum₁ G w v x y := by omega
  have htd' : twiceDeltaFour G w v x y = twiceHyperbolicity G := by
    apply le_antisymm (twiceDeltaFour_le_twiceHyperbolicity G w v x y)
    rw [twiceDeltaFour_eq_of_sum₁_max h12' h13']
    omega
  have hle_max := hmax w v x y htd' h12' h13'
  omega

/-- Strengthened **Lemma 2** (`lem:certificate`, `main.tex:308-310`): in any finite connected
graph `G`, there exist two far-apart pairs `(u, v)` and `(x, y)` attaining
`deltaFour G u v x y = hyperbolicity G` such that `S₁ = d(u, v) + d(x, y)` is a largest sum. -/
theorem exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ u v x y : V,
      IsFarApart G u v ∧ IsFarApart G x y ∧
      deltaFour G u v x y = hyperbolicity G ∧
      fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y ∧
      fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y := by
  classical
  have : Nonempty V := hconn.nonempty
  by_cases hzero : twiceHyperbolicity G = 0
  · obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
    have hfa : IsFarApart G u v := isFarApart_of_dist_eq_diam hconn huv
    refine ⟨u, v, u, v, hfa, hfa, ?_, ?_, ?_⟩
    · rw [deltaFour_eq_twiceDeltaFour_div_two, hyperbolicity_eq_twiceHyperbolicity_div_two,
        twiceDeltaFour_pair_self hconn u v, hzero]
    · rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_self, SimpleGraph.dist_self]
      omega
    · rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := v) (v := u)]
  · have hpos : 0 < twiceHyperbolicity G := Nat.pos_of_ne_zero hzero
    let opt : Finset (V × V × V × V) := Finset.univ.filter fun t ↦
      twiceDeltaFour G t.1 t.2.1 t.2.2.1 t.2.2.2 = twiceHyperbolicity G ∧
      fourPointSum₂ G t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ fourPointSum₁ G t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
      fourPointSum₃ G t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ fourPointSum₁ G t.1 t.2.1 t.2.2.1 t.2.2.2
    have hne : opt.Nonempty := by
      obtain ⟨a, b, c, d, hab⟩ := exists_twiceDeltaFour_eq_twiceHyperbolicity G
      obtain ⟨a', b', c', d', heq, h12, h13⟩ := exists_perm_sum₁_max G a b c d
      exact ⟨(a', b', c', d'), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, heq.trans hab, h12, h13⟩⟩
    obtain ⟨⟨u, v, x, y⟩, hmem, hmax_s1⟩ :=
      Finset.exists_max_image opt (fun t ↦ fourPointSum₁ G t.1 t.2.1 t.2.2.1 t.2.2.2) hne
    obtain ⟨-, heq, h12, h13⟩ := Finset.mem_filter.mp hmem
    dsimp only at heq h12 h13 hmax_s1
    have hmax : ∀ a b c d : V,
        twiceDeltaFour G a b c d = twiceHyperbolicity G →
        fourPointSum₂ G a b c d ≤ fourPointSum₁ G a b c d →
        fourPointSum₃ G a b c d ≤ fourPointSum₁ G a b c d →
        fourPointSum₁ G a b c d ≤ fourPointSum₁ G u v x y := fun a b c d h1 h2 h3 ↦
      hmax_s1 (a, b, c, d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
    have hf_vu : IsFar G v u := isFar_first_of_max_sum₁ hconn hpos heq h12 h13 hmax
    have hf_uv : IsFar G u v := by
      refine isFar_first_of_max_sum₁ hconn hpos (u := v) (v := u) (x := x) (y := y) ?_ ?_ ?_ ?_
      · rw [twiceDeltaFour_swap_left]; exact heq
      · rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_comm (u := v) (v := u),
          Nat.add_comm (G.dist v x) (G.dist u y)]
        rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
        exact h13
      · rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := v) (v := u),
          Nat.add_comm (G.dist v y) (G.dist u x)]
        rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
        exact h12
      · intro a b c d h1 h2 h3
        have hs1 : fourPointSum₁ G v u x y = fourPointSum₁ G u v x y := by
          rw [fourPointSum₁_eq, fourPointSum₁_eq, SimpleGraph.dist_comm]
        rw [hs1]
        exact hmax a b c d h1 h2 h3
    have hf_yx : IsFar G y x := by
      refine isFar_first_of_max_sum₁ hconn hpos (u := x) (v := y) (x := u) (y := v) ?_ ?_ ?_ ?_
      · rw [twiceDeltaFour_swap_pairs]; exact heq
      · rw [fourPointSum₁_eq, fourPointSum₂_eq, Nat.add_comm (G.dist x y) (G.dist u v),
          SimpleGraph.dist_comm (u := x) (v := u), SimpleGraph.dist_comm (u := y) (v := v)]
        rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
        exact h12
      · rw [fourPointSum₁_eq, fourPointSum₃_eq, Nat.add_comm (G.dist x y) (G.dist u v),
          SimpleGraph.dist_comm (u := x) (v := v), SimpleGraph.dist_comm (u := y) (v := u),
          Nat.add_comm (G.dist v x) (G.dist u y)]
        rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
        exact h13
      · intro a b c d h1 h2 h3
        have hs1 : fourPointSum₁ G x y u v = fourPointSum₁ G u v x y := by
          rw [fourPointSum₁_eq, fourPointSum₁_eq]; exact Nat.add_comm _ _
        rw [hs1]
        exact hmax a b c d h1 h2 h3
    have hf_xy : IsFar G x y := by
      refine isFar_first_of_max_sum₁ hconn hpos (u := y) (v := x) (x := u) (y := v) ?_ ?_ ?_ ?_
      · rw [twiceDeltaFour_swap_left, twiceDeltaFour_swap_pairs]; exact heq
      · rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_comm (u := y) (v := x),
          Nat.add_comm (G.dist x y) (G.dist u v),
          SimpleGraph.dist_comm (u := y) (v := u), SimpleGraph.dist_comm (u := x) (v := v)]
        rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
        exact h13
      · rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := y) (v := x),
          Nat.add_comm (G.dist x y) (G.dist u v),
          SimpleGraph.dist_comm (u := y) (v := v), SimpleGraph.dist_comm (u := x) (v := u),
          Nat.add_comm (G.dist v y) (G.dist u x)]
        rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
        exact h12
      · intro a b c d h1 h2 h3
        have hs1 : fourPointSum₁ G y x u v = fourPointSum₁ G u v x y := by
          rw [fourPointSum₁_eq, fourPointSum₁_eq, SimpleGraph.dist_comm, Nat.add_comm]
        rw [hs1]
        exact hmax a b c d h1 h2 h3
    refine ⟨u, v, x, y, isFarApart_iff.mpr ⟨hf_vu, hf_uv⟩, isFarApart_iff.mpr ⟨hf_yx, hf_xy⟩,
      ?_, h12, h13⟩
    rw [deltaFour_eq_twiceDeltaFour_div_two, hyperbolicity_eq_twiceHyperbolicity_div_two, heq]

/-- **Lemma 2** (`lem:certificate`, `main.tex:308-310`): for any finite connected graph `G`, there
exist two far-apart pairs `(u, v)` and `(x, y)` satisfying
`deltaFour G u v x y = hyperbolicity G`. -/
theorem exists_farApart_deltaFour_eq_hyperbolicity [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ u v x y : V,
      IsFarApart G u v ∧ IsFarApart G x y ∧ deltaFour G u v x y = hyperbolicity G := by
  obtain ⟨u, v, x, y, h1, h2, h3, -, -⟩ := exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max hconn
  exact ⟨u, v, x, y, h1, h2, h3⟩

/-! ### Lemma 3 (`lem:shape`): Distance Upper Bounds on `deltaFour` -/

/-- **Lemma 3, Part 2** (`lem:shape`, `main.tex:312-316`): if `S₁ = d(u, v) + d(x, y)` is the
largest of the three sums, then `2 * δ(u, v, x, y) ≤ min (d(u, v)) (d(x, y))`. -/
theorem twiceDeltaFour_le_min_of_sum₁_max {G : SimpleGraph V} (hconn : G.Connected) {u v x y : V}
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y) :
    twiceDeltaFour G u v x y ≤ min (G.dist u v) (G.dist x y) := by
  rw [twiceDeltaFour_eq_of_sum₁_max h12 h13, fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
  rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
  rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
  have ht1 : G.dist u v ≤ G.dist u x + G.dist v x := by
    rw [SimpleGraph.dist_comm (u := v) (v := x)]
    exact hconn.dist_triangle
  have ht2 : G.dist u v ≤ G.dist u y + G.dist v y := by
    rw [SimpleGraph.dist_comm (u := v) (v := y)]
    exact hconn.dist_triangle
  have ht3 : G.dist x y ≤ G.dist u x + G.dist u y := by
    rw [SimpleGraph.dist_comm (u := u) (v := x)]
    exact hconn.dist_triangle
  have ht4 : G.dist x y ≤ G.dist v x + G.dist v y := by
    rw [SimpleGraph.dist_comm (u := v) (v := x)]
    exact hconn.dist_triangle
  omega

/-- Real-valued form of **Lemma 3, Part 2** (`lem:shape`, `main.tex:313`): if `S₁` is largest,
then `deltaFour G u v x y ≤ (1 / 2) * min (G.dist u v) (G.dist x y)`. -/
theorem deltaFour_le_half_min_of_sum₁_max {G : SimpleGraph V} (hconn : G.Connected) {u v x y : V}
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y) :
    deltaFour G u v x y ≤ (min (G.dist u v : ℝ) (G.dist x y : ℝ)) / 2 := by
  rw [deltaFour_eq_twiceDeltaFour_div_two]
  have h := twiceDeltaFour_le_min_of_sum₁_max hconn h12 h13
  have hr : (twiceDeltaFour G u v x y : ℝ) ≤ min (G.dist u v : ℝ) (G.dist x y : ℝ) := by
    rw [← Nat.cast_min]
    exact Nat.cast_le.mpr h
  linarith

/-- Helper: `twiceDeltaFour G u v x y ≤ 2 * G.dist u x` when `S₁` is largest. -/
private lemma twiceDeltaFour_le_two_mul_dist_ux_of_sum₁_max {G : SimpleGraph V}
    (hconn : G.Connected) {u v x y : V}
    (h12 : fourPointSum₂ G u v x y ≤ fourPointSum₁ G u v x y)
    (h13 : fourPointSum₃ G u v x y ≤ fourPointSum₁ G u v x y) :
    twiceDeltaFour G u v x y ≤ 2 * G.dist u x := by
  rw [twiceDeltaFour_eq_of_sum₁_max h12 h13, fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq]
  rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
  rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
  have ht1 : G.dist u v ≤ G.dist u x + G.dist v x := by
    rw [SimpleGraph.dist_comm (u := v) (v := x)]
    exact hconn.dist_triangle
  have ht2 : G.dist x y ≤ G.dist u x + G.dist u y := by
    rw [SimpleGraph.dist_comm (u := u) (v := x)]
    exact hconn.dist_triangle
  omega

/-- Unconditional upper bound `twiceDeltaFour G u v x y ≤ 2 * G.dist u x`. -/
theorem twiceDeltaFour_le_two_mul_dist_ux {G : SimpleGraph V} (hconn : G.Connected)
    (u v x y : V) : twiceDeltaFour G u v x y ≤ 2 * G.dist u x := by
  set s₁ := fourPointSum₁ G u v x y
  set s₂ := fourPointSum₂ G u v x y
  set s₃ := fourPointSum₃ G u v x y
  by_cases h12 : s₂ ≤ s₁
  · by_cases h13 : s₃ ≤ s₁
    · exact twiceDeltaFour_le_two_mul_dist_ux_of_sum₁_max hconn h12 h13
    · have hlt : s₁ ≤ s₃ := le_of_not_ge h13
      have h23 : s₂ ≤ s₃ := h12.trans hlt
      rw [← twiceDeltaFour_swap_two_four]
      have h12' : fourPointSum₂ G u y x v ≤ fourPointSum₁ G u y x v := by
        rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_comm (u := y) (v := v),
          SimpleGraph.dist_comm (u := x) (v := v)]
        rw [show s₂ = G.dist u x + G.dist v y from fourPointSum₂_eq ..,
          show s₃ = G.dist u y + G.dist v x from fourPointSum₃_eq ..] at h23
        exact h23
      have h13' : fourPointSum₃ G u y x v ≤ fourPointSum₁ G u y x v := by
        rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := y) (v := x),
          SimpleGraph.dist_comm (u := x) (v := v)]
        rw [show s₁ = G.dist u v + G.dist x y from fourPointSum₁_eq ..,
          show s₃ = G.dist u y + G.dist v x from fourPointSum₃_eq ..] at hlt
        exact hlt
      exact twiceDeltaFour_le_two_mul_dist_ux_of_sum₁_max hconn h12' h13'
  · by_cases h23 : s₃ ≤ s₂
    · rw [← twiceDeltaFour_swap_mid]
      have h12' : fourPointSum₂ G u x v y ≤ fourPointSum₁ G u x v y := by
        rw [fourPointSum₁_eq, fourPointSum₂_eq]
        have hlt := le_of_not_ge h12
        rw [show s₁ = G.dist u v + G.dist x y from fourPointSum₁_eq ..,
          show s₂ = G.dist u x + G.dist v y from fourPointSum₂_eq ..] at hlt
        exact hlt
      have h13' : fourPointSum₃ G u x v y ≤ fourPointSum₁ G u x v y := by
        rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := x) (v := v)]
        rw [show s₂ = G.dist u x + G.dist v y from fourPointSum₂_eq ..,
          show s₃ = G.dist u y + G.dist v x from fourPointSum₃_eq ..] at h23
        exact h23
      have hmin := twiceDeltaFour_le_min_of_sum₁_max hconn h12' h13'
      omega
    · have h13' : fourPointSum₃ G u y x v ≤ fourPointSum₁ G u y x v := by
        rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := y) (v := x),
          SimpleGraph.dist_comm (u := x) (v := v)]
        have hlt := (le_of_not_ge h12).trans (le_of_not_ge h23)
        rw [show s₁ = G.dist u v + G.dist x y from fourPointSum₁_eq ..,
          show s₃ = G.dist u y + G.dist v x from fourPointSum₃_eq ..] at hlt
        exact hlt
      have h12' : fourPointSum₂ G u y x v ≤ fourPointSum₁ G u y x v := by
        rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_comm (u := y) (v := v),
          SimpleGraph.dist_comm (u := x) (v := v)]
        have hlt := le_of_not_ge h23
        rw [show s₂ = G.dist u x + G.dist v y from fourPointSum₂_eq ..,
          show s₃ = G.dist u y + G.dist v x from fourPointSum₃_eq ..] at hlt
        exact hlt
      rw [← twiceDeltaFour_swap_two_four]
      exact twiceDeltaFour_le_two_mul_dist_ux_of_sum₁_max hconn h12' h13'

/-- **Lemma 3, Part 1** (`lem:shape`, `main.tex:312-313`): for every four-tuple `u, v, x, y` in a
connected graph `G`, `deltaFour G u v x y` is bounded above by all six pairwise distances among
`(u, v, x, y)`. -/
theorem deltaFour_le_all_pairwise_dists {G : SimpleGraph V} (hconn : G.Connected) (u v x y : V) :
    deltaFour G u v x y ≤ (G.dist u v : ℝ) ∧
    deltaFour G u v x y ≤ (G.dist x y : ℝ) ∧
    deltaFour G u v x y ≤ (G.dist u x : ℝ) ∧
    deltaFour G u v x y ≤ (G.dist v y : ℝ) ∧
    deltaFour G u v x y ≤ (G.dist u y : ℝ) ∧
    deltaFour G u v x y ≤ (G.dist v x : ℝ) := by
  have hbound : ∀ a b c d : V, deltaFour G a b c d ≤ (G.dist a c : ℝ) := fun a b c d ↦ by
    rw [deltaFour_eq_twiceDeltaFour_div_two]
    have h : (twiceDeltaFour G a b c d : ℝ) ≤ 2 * (G.dist a c : ℝ) := by
      exact_mod_cast twiceDeltaFour_le_two_mul_dist_ux hconn a b c d
    linarith
  refine ⟨?_, ?_, hbound u v x y, ?_, ?_, ?_⟩
  · rw [← deltaFour_swap_mid]; exact hbound u x v y
  · rw [← deltaFour_swap_pairs, ← deltaFour_swap_mid]; exact hbound x u y v
  · rw [← deltaFour_swap_left, ← deltaFour_swap_right]; exact hbound v u y x
  · rw [← deltaFour_swap_right]; exact hbound u v y x
  · rw [← deltaFour_swap_left]; exact hbound v u x y

/-- Indexed form of **Lemma 3, Part 1** (`lem:shape`, `main.tex:313`): for any four-tuple
`t : Fin 4 → V` and distinct indices `i ≠ j`, `deltaFour G (t 0) (t 1) (t 2) (t 3) ≤ d(t i, t j)`.
-/
theorem deltaFour_le_dist_of_ne_idx {G : SimpleGraph V} (hconn : G.Connected)
    (t : Fin 4 → V) {i j : Fin 4} (hij : i ≠ j) :
    deltaFour G (t 0) (t 1) (t 2) (t 3) ≤ (G.dist (t i) (t j) : ℝ) := by
  obtain ⟨h01, h23, h02, h13, h03, h12⟩ :=
    deltaFour_le_all_pairwise_dists hconn (t 0) (t 1) (t 2) (t 3)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption |
    rwa [SimpleGraph.dist_comm]

end CertificateAndShape

/-! ### Lemmas 4 & 5 (`lem:skippable`, `lem:valuable`) and Algorithm 1 (`alg:hyp`) -/

section SkippableValuableAndAlg1

variable {V : Type*}

/-- Classical unordered-pair insertion into `Finset (Sym2 V)` (avoiding unnecessary `[DecidableEq]`
binders on public signatures). -/
noncomputable def insertPair (seen : Finset (Sym2 V)) (x y : V) : Finset (Sym2 V) := by
  classical
  exact insert s(x, y) seen

/-- Membership characterization of `insertPair`. -/
@[simp]
theorem mem_insertPair {seen : Finset (Sym2 V)} {x y : V} {e : Sym2 V} :
    e ∈ insertPair seen x y ↔ e = s(x, y) ∨ e ∈ seen := by
  classical
  simp [insertPair]

/-- Predicate stating that vertex `v` belongs to at least one unordered pair in `seen`
(i.e., `mates[v]` is nonempty). -/
def HasSeenMate (seen : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ w : V, s(v, w) ∈ seen

/-- **Lemma 4** (`lem:skippable`, `main.tex:363-371`): a vertex `v` is `(x, y, δ_L)`-skippable
(relative to the set `seen` of far-apart pairs considered before `(x, y)`) if it satisfies any of
Conditions 1–4 of Lemma 4. -/
def IsSkippable (G : SimpleGraph V) (seen : Finset (Sym2 V)) (x y : V) (δ_L : ℝ) (v : V) : Prop :=
  (¬ HasSeenMate seen v) ∨
  (min (G.dist x v : ℝ) (G.dist y v : ℝ) ≤ δ_L) ∨
  (2 * (ecc G v : ℝ) - (G.dist x v : ℝ) - (G.dist y v : ℝ) <
    4 * δ_L + 2 - (G.dist x y : ℝ)) ∨
  ((ecc G v : ℝ) + (G.dist x y : ℝ) - 3 * δ_L - 3 / 2 <
    max (G.dist x v : ℝ) (G.dist y v : ℝ))

/-- Logical characterization of `IsSkippable`. -/
theorem isSkippable_iff {G : SimpleGraph V} {seen : Finset (Sym2 V)} {x y : V} {δ_L : ℝ} {v : V} :
    IsSkippable G seen x y δ_L v ↔
      (¬ HasSeenMate seen v) ∨
      (min (G.dist x v : ℝ) (G.dist y v : ℝ) ≤ δ_L) ∨
      (2 * (ecc G v : ℝ) - (G.dist x v : ℝ) - (G.dist y v : ℝ) <
        4 * δ_L + 2 - (G.dist x y : ℝ)) ∨
      ((ecc G v : ℝ) + (G.dist x y : ℝ) - 3 * δ_L - 3 / 2 <
        max (G.dist x v : ℝ) (G.dist y v : ℝ)) :=
  Iff.rfl

/-- A node that does not satisfy any condition of Lemma 4 is `(x, y, δ_L)`-acceptable
(`main.tex:373`). -/
def IsAcceptable (G : SimpleGraph V) (seen : Finset (Sym2 V)) (x y : V) (δ_L : ℝ) (v : V) : Prop :=
  ¬ IsSkippable G seen x y δ_L v

/-- Logical characterization of `IsAcceptable`. -/
theorem isAcceptable_iff {G : SimpleGraph V} {seen : Finset (Sym2 V)} {x y : V} {δ_L : ℝ} {v : V} :
    IsAcceptable G seen x y δ_L v ↔ ¬ IsSkippable G seen x y δ_L v :=
  Iff.rfl

/-- **Lemma 5** (`lem:valuable`, `main.tex:375-378`): relative to a fixed node `c`, an
`(x, y, δ_L)`-acceptable node `v` is `c`-valuable if
`2 * d(c, v) - 2 * δ_L > d(x, v) + d(y, v) - d(x, y)`. -/
def IsValuable (G : SimpleGraph V) (seen : Finset (Sym2 V)) (c x y : V) (δ_L : ℝ) (v : V) : Prop :=
  IsAcceptable G seen x y δ_L v ∧
    (G.dist x v : ℝ) + (G.dist y v : ℝ) - (G.dist x y : ℝ) < 2 * (G.dist c v : ℝ) - 2 * δ_L

/-- Logical characterization of `IsValuable`. -/
theorem isValuable_iff {G : SimpleGraph V} {seen : Finset (Sym2 V)} {c x y : V} {δ_L : ℝ} {v : V} :
    IsValuable G seen c x y δ_L v ↔
      IsAcceptable G seen x y δ_L v ∧
        (G.dist x v : ℝ) + (G.dist y v : ℝ) - (G.dist x y : ℝ) < 2 * (G.dist c v : ℝ) - 2 * δ_L :=
  Iff.rfl

/-- **Soundness of Lemma 4** (`lem:skippable`, `main.tex:363-371`): if `δ_L = k / 2` is a
half-integer lower bound, `s(v, w) ∈ seen`, `S₁ = d(x, y) + d(v, w)` is the largest sum for
`(x, y, v, w)`, and `v` is `(x, y, δ_L)`-skippable, then `deltaFour G x y v w ≤ δ_L`. -/
theorem deltaFour_le_of_isSkippable [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {x y v w : V} {k : ℕ}
    (hseen : s(v, w) ∈ seen)
    (h12 : fourPointSum₂ G x y v w ≤ fourPointSum₁ G x y v w)
    (h13 : fourPointSum₃ G x y v w ≤ fourPointSum₁ G x y v w)
    (hskip : IsSkippable G seen x y ((k : ℝ) / 2) v) :
    deltaFour G x y v w ≤ (k : ℝ) / 2 := by
  by_contra hgt
  push Not at hgt
  have htd_gt : k < twiceDeltaFour G x y v w := by
    rw [deltaFour_eq_twiceDeltaFour_div_two] at hgt
    have : (k : ℝ) < (twiceDeltaFour G x y v w : ℝ) := by linarith
    exact Nat.cast_lt.mp this
  have htd_ge : k + 1 ≤ twiceDeltaFour G x y v w := htd_gt
  have htd_eq := twiceDeltaFour_eq_of_sum₁_max h12 h13
  have hs12 : (fourPointSum₂ G x y v w : ℝ) + (k : ℝ) + 1 ≤ (fourPointSum₁ G x y v w : ℝ) := by
    have : fourPointSum₂ G x y v w + k + 1 ≤ fourPointSum₁ G x y v w := by omega
    exact_mod_cast this
  have hs13 : (fourPointSum₃ G x y v w : ℝ) + (k : ℝ) + 1 ≤ (fourPointSum₁ G x y v w : ℝ) := by
    have : fourPointSum₃ G x y v w + k + 1 ≤ fourPointSum₁ G x y v w := by omega
    exact_mod_cast this
  have hd_ge : (k : ℝ) / 2 + 1 / 2 ≤ deltaFour G x y v w := by
    rw [deltaFour_eq_twiceDeltaFour_div_two]
    have : (k : ℝ) + 1 ≤ (twiceDeltaFour G x y v w : ℝ) := by exact_mod_cast htd_ge
    linarith
  have hecc_vw : (G.dist v w : ℝ) ≤ (ecc G v : ℝ) := by
    exact_mod_cast dist_le_ecc hconn v w
  obtain ⟨_, _, hdxv, hdyw, hdxw, hdyv⟩ := deltaFour_le_all_pairwise_dists hconn x y v w
  rcases isSkippable_iff.mp hskip with h1 | h2 | h3 | h4
  · exact h1 ⟨w, hseen⟩
  · rw [min_le_iff] at h2
    rcases h2 with hxv | hyv
    · linarith
    · linarith
  · have htri : (G.dist x y : ℝ) ≤ (G.dist x w : ℝ) + (G.dist y w : ℝ) := by
      have := hconn.dist_triangle (u := x) (v := w) (w := y)
      rw [SimpleGraph.dist_comm (u := w) (v := y)] at this
      exact_mod_cast this
    rw [fourPointSum₁_eq, fourPointSum₂_eq] at hs12
    rw [fourPointSum₁_eq, fourPointSum₃_eq] at hs13
    push_cast at hs12 hs13
    linarith
  · rw [lt_max_iff] at h4
    rw [fourPointSum₁_eq, fourPointSum₂_eq] at hs12
    rw [fourPointSum₁_eq, fourPointSum₃_eq] at hs13
    push_cast at hs12 hs13
    rcases h4 with hxv | hyv <;> linarith

/-- Contrapositive of Lemma 4: any improving four-tuple `(x, y, v, w)` with `s(v, w) ∈ seen` and
`S₁` largest has both `v` and `w` `(x, y, δ_L)`-acceptable. -/
theorem isAcceptable_both_of_deltaFour_gt [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} {x y v w : V} {k : ℕ}
    (hseen : s(v, w) ∈ seen)
    (h12 : fourPointSum₂ G x y v w ≤ fourPointSum₁ G x y v w)
    (h13 : fourPointSum₃ G x y v w ≤ fourPointSum₁ G x y v w)
    (hgt : (k : ℝ) / 2 < deltaFour G x y v w) :
    IsAcceptable G seen x y ((k : ℝ) / 2) v ∧ IsAcceptable G seen x y ((k : ℝ) / 2) w := by
  refine ⟨fun hskip ↦ not_le_of_gt hgt (deltaFour_le_of_isSkippable hconn hseen h12 h13 hskip),
    fun hskip ↦ not_le_of_gt ?_ (deltaFour_le_of_isSkippable hconn (Sym2.eq_swap ▸ hseen) ?_ ?_
      hskip)⟩
  · rwa [deltaFour_swap_right]
  · rw [fourPointSum₁_eq, fourPointSum₂_eq, SimpleGraph.dist_comm (u := w) (v := v)]
    rw [fourPointSum₁_eq, fourPointSum₃_eq] at h13
    exact h13
  · rw [fourPointSum₁_eq, fourPointSum₃_eq, SimpleGraph.dist_comm (u := w) (v := v)]
    rw [fourPointSum₁_eq, fourPointSum₂_eq] at h12
    exact h12

/-- **Soundness of Lemma 5** (`lem:valuable`, `main.tex:375-378`): for any fixed node `c : V`,
if `s(v, w) ∈ seen`, `S₁ = d(x, y) + d(v, w)` is largest, and `δ(x, y, v, w) > k / 2`, then
both `v` and `w` are acceptable and at least one of `v` or `w` is `c`-valuable. -/
theorem exists_isValuable_of_deltaFour_gt [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {seen : Finset (Sym2 V)} (c : V) {x y v w : V} {k : ℕ}
    (hseen : s(v, w) ∈ seen)
    (h12 : fourPointSum₂ G x y v w ≤ fourPointSum₁ G x y v w)
    (h13 : fourPointSum₃ G x y v w ≤ fourPointSum₁ G x y v w)
    (hgt : (k : ℝ) / 2 < deltaFour G x y v w) :
    IsValuable G seen c x y ((k : ℝ) / 2) v ∨ IsValuable G seen c x y ((k : ℝ) / 2) w := by
  obtain ⟨hacc_v, hacc_w⟩ := isAcceptable_both_of_deltaFour_gt hconn hseen h12 h13 hgt
  by_contra hneither
  rw [not_or, isValuable_iff, isValuable_iff] at hneither
  have hnv : 2 * (G.dist c v : ℝ) - 2 * ((k : ℝ) / 2) ≤
      (G.dist x v : ℝ) + (G.dist y v : ℝ) - (G.dist x y : ℝ) :=
    le_of_not_gt fun h ↦ hneither.1 ⟨hacc_v, h⟩
  have hnw : 2 * (G.dist c w : ℝ) - 2 * ((k : ℝ) / 2) ≤
      (G.dist x w : ℝ) + (G.dist y w : ℝ) - (G.dist x y : ℝ) :=
    le_of_not_gt fun h ↦ hneither.2 ⟨hacc_w, h⟩
  have htri : (G.dist v w : ℝ) ≤ (G.dist c v : ℝ) + (G.dist c w : ℝ) := by
    have := hconn.dist_triangle (u := v) (v := c) (w := w)
    rw [SimpleGraph.dist_comm (u := v) (v := c)] at this
    exact_mod_cast this
  have h2d := two_mul_deltaFour_eq_of_sum₁_max h12 h13
  rw [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h2d
  push_cast at h2d
  have hmax_le1 : (G.dist x v : ℝ) + (G.dist y w : ℝ) ≤
      max ((G.dist x v : ℝ) + (G.dist y w : ℝ)) ((G.dist x w : ℝ) + (G.dist y v : ℝ)) :=
    le_max_left _ _
  have hmax_le2 : (G.dist x w : ℝ) + (G.dist y v : ℝ) ≤
      max ((G.dist x v : ℝ) + (G.dist y w : ℝ)) ((G.dist x w : ℝ) + (G.dist y v : ℝ)) :=
    le_max_right _ _
  linarith

/-- One iteration body of **Algorithm 1** (`alg:hyp`, lines 341–348): scan all `c`-valuable
vertices `v` and all `(x, y, δ_L)`-acceptable mates `w` of `v` in `seen`, taking the maximum of
`twiceDeltaFour G x y v w` with `k`. -/
noncomputable def borassiPairUpdate [Fintype V] (G : SimpleGraph V) (seen : Finset (Sym2 V))
    (c x y : V) (k : ℕ) : ℕ := by
  classical
  let valuable : Finset V := Finset.univ.filter (IsValuable G seen c x y ((k : ℝ) / 2))
  let acceptable : Finset V := Finset.univ.filter (IsAcceptable G seen x y ((k : ℝ) / 2))
  let best := valuable.sup fun v ↦
    (acceptable.filter fun w ↦ s(v, w) ∈ seen).sup fun w ↦ twiceDeltaFour G x y v w
  exact max k best

/-- Main loop of **Algorithm 1** (`alg:hyp`, `main.tex:331-355`): iterate over the far-apart pair
list `F`, stopping early as soon as `G.dist x y ≤ k` (i.e., `d(x, y) ≤ 2 δ_L`), otherwise
updating `k := borassiPairUpdate G seen c x y k` and inserting `s(x, y)` into `seen`
(`mates[x]`, `mates[y]`). -/
noncomputable def borassiLoop [Fintype V] (G : SimpleGraph V) (c : V) :
    List (V × V) → Finset (Sym2 V) → ℕ → ℕ
  | [], _, k => k
  | (x, y) :: rest, seen, k =>
    if G.dist x y ≤ k then
      k
    else
      let k' := borassiPairUpdate G seen c x y k
      borassiLoop G c rest (insertPair seen x y) k'

/-- **Algorithm 1** (`alg:hyp`, `main.tex:331-355`): Borassi et al.'s hyperbolicity algorithm
initialized with `δ_L = 0` and `mates = ∅`, returning the computed hyperbolicity in `ℝ`. -/
noncomputable def borassiHyperbolicity [Fintype V] (G : SimpleGraph V) (F : List (V × V))
    (c : V) : ℝ :=
  (borassiLoop G c F ∅ 0 : ℝ) / 2

/-- Exact characterization of `borassiPairUpdate` by its upper bounds. -/
theorem borassiPairUpdate_le_iff [Fintype V] {G : SimpleGraph V} {seen : Finset (Sym2 V)}
    {c x y : V} {k m : ℕ} :
    borassiPairUpdate G seen c x y k ≤ m ↔
      k ≤ m ∧ ∀ v w : V, IsValuable G seen c x y ((k : ℝ) / 2) v →
        IsAcceptable G seen x y ((k : ℝ) / 2) w → s(v, w) ∈ seen →
        twiceDeltaFour G x y v w ≤ m := by
  classical
  unfold borassiPairUpdate
  simp only [max_le_iff, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun v w hv hw hvw ↦ h v hv w ⟨hw, hvw⟩⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, fun v hv w ⟨hw, hvw⟩ ↦ h v w hv hw hvw⟩

/-- Base case of `borassiLoop`. -/
theorem borassiLoop_nil [Fintype V] (G : SimpleGraph V) (c : V) (seen : Finset (Sym2 V))
    (k : ℕ) : borassiLoop G c [] seen k = k := by
  unfold borassiLoop; rfl

/-- Step case of `borassiLoop`. -/
theorem borassiLoop_cons [Fintype V] (G : SimpleGraph V) (c : V) (x y : V) (rest : List (V × V))
    (seen : Finset (Sym2 V)) (k : ℕ) :
    borassiLoop G c ((x, y) :: rest) seen k =
      if G.dist x y ≤ k then k
      else borassiLoop G c rest (insertPair seen x y) (borassiPairUpdate G seen c x y k) := by
  conv_lhs => unfold borassiLoop

/-- `borassiPairUpdate` never exceeds `twiceHyperbolicity G` when `k` does not. -/
theorem borassiPairUpdate_le [Fintype V] {G : SimpleGraph V} {seen : Finset (Sym2 V)}
    {c x y : V} {k : ℕ} (hk : k ≤ twiceHyperbolicity G) :
    borassiPairUpdate G seen c x y k ≤ twiceHyperbolicity G := by
  rw [borassiPairUpdate_le_iff]
  exact ⟨hk, fun v w _ _ _ ↦ twiceDeltaFour_le_twiceHyperbolicity G x y v w⟩

/-- `borassiPairUpdate` is monotone in `k`. -/
theorem le_borassiPairUpdate [Fintype V] (G : SimpleGraph V) (seen : Finset (Sym2 V))
    (c x y : V) (k : ℕ) : k ≤ borassiPairUpdate G seen c x y k :=
  (borassiPairUpdate_le_iff.mp le_rfl).1

/-- `borassiLoop` never exceeds `twiceHyperbolicity G` when initialized with
`k ≤ twiceHyperbolicity G`. -/
theorem borassiLoop_le_twiceHyperbolicity [Fintype V] {G : SimpleGraph V} {c : V} :
    ∀ (F : List (V × V)) (seen : Finset (Sym2 V)) (k : ℕ),
      k ≤ twiceHyperbolicity G → borassiLoop G c F seen k ≤ twiceHyperbolicity G
  | [], _, _, hk => by rw [borassiLoop_nil]; exact hk
  | (x, y) :: rest, seen, k, hk => by
    rw [borassiLoop_cons]
    split_ifs
    · exact hk
    · exact borassiLoop_le_twiceHyperbolicity rest _ _ (borassiPairUpdate_le hk)

/-- Helper: if `l` is a decreasing-distance chain and `(x, y)` is head, then every element of `l`
has distance at most `G.dist x y`. -/
theorem dist_le_head_of_isChain {G : SimpleGraph V} {x y : V} {rest : List (V × V)}
    (hchain : ((x, y) :: rest).IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2)) :
    ∀ p ∈ rest, G.dist p.1 p.2 ≤ G.dist x y := by
  induction rest generalizing x y with
  | nil => simp
  | cons q qs ih =>
    intro p hp
    rw [List.isChain_cons_cons] at hchain
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hchain.1
    · exact (ih hchain.2 p hp).trans hchain.1

/-- Inductive lower-bound invariant for `borassiLoop`. -/
theorem twiceHyperbolicity_le_borassiLoop [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {c : V} :
    ∀ (F : List (V × V)) (seen : Finset (Sym2 V)) (k : ℕ),
      F.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) →
      (∀ u₁ u₂ v₁ v₂ : V,
        twiceDeltaFour G u₁ u₂ v₁ v₂ = twiceHyperbolicity G →
        fourPointSum₂ G u₁ u₂ v₁ v₂ ≤ fourPointSum₁ G u₁ u₂ v₁ v₂ →
        fourPointSum₃ G u₁ u₂ v₁ v₂ ≤ fourPointSum₁ G u₁ u₂ v₁ v₂ →
        s(u₁, u₂) ≠ s(v₁, v₂) →
        (s(u₁, u₂) ∈ seen ∨ ∃ p ∈ F, s(p.1, p.2) = s(u₁, u₂)) →
        (s(v₁, v₂) ∈ seen ∨ ∃ p ∈ F, s(p.1, p.2) = s(v₁, v₂)) →
        (s(u₁, u₂) ∈ seen ∧ s(v₁, v₂) ∈ seen → twiceHyperbolicity G ≤ k) →
        twiceHyperbolicity G ≤ borassiLoop G c F seen k) := by
  intro F
  induction F with
  | nil =>
    intro seen k _ u₁ u₂ v₁ v₂ _ _ _ _ hu hv hboth
    have hu' : s(u₁, u₂) ∈ seen := hu.resolve_right (by simp)
    have hv' : s(v₁, v₂) ∈ seen := hv.resolve_right (by simp)
    exact hboth ⟨hu', hv'⟩
  | cons p rest ih =>
    intro seen k hchain u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs hu hv hboth
    rcases p with ⟨x, y⟩
    unfold borassiLoop
    by_cases hstop : G.dist x y ≤ k
    · simp only [hstop, ↓reduceIte]
      by_cases hseen_both : s(u₁, u₂) ∈ seen ∧ s(v₁, v₂) ∈ seen
      · exact hboth hseen_both
      · have hnot_both : ¬ (s(u₁, u₂) ∈ seen ∧ s(v₁, v₂) ∈ seen) := hseen_both
        have hex_dist : G.dist u₁ u₂ ≤ G.dist x y ∨ G.dist v₁ v₂ ≤ G.dist x y := by
          by_cases hu_s : s(u₁, u₂) ∈ seen
          · right
            have hv_f : ∃ q ∈ (x, y) :: rest, s(q.1, q.2) = s(v₁, v₂) :=
              hv.resolve_left fun h ↦ hnot_both ⟨hu_s, h⟩
            obtain ⟨q, hq, hqeq⟩ := hv_f
            have hdq : G.dist v₁ v₂ = G.dist q.1 q.2 := by
              rw [Sym2.eq_iff] at hqeq
              rcases hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact SimpleGraph.dist_comm
            rw [List.mem_cons] at hq
            rcases hq with rfl | hq
            · dsimp only at hdq; omega
            · exact hdq ▸ dist_le_head_of_isChain hchain q hq
          · left
            have hu_f : ∃ q ∈ (x, y) :: rest, s(q.1, q.2) = s(u₁, u₂) := hu.resolve_left hu_s
            obtain ⟨q, hq, hqeq⟩ := hu_f
            have hdq : G.dist u₁ u₂ = G.dist q.1 q.2 := by
              rw [Sym2.eq_iff] at hqeq
              rcases hqeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact SimpleGraph.dist_comm
            rw [List.mem_cons] at hq
            rcases hq with rfl | hq
            · dsimp only at hdq; omega
            · exact hdq ▸ dist_le_head_of_isChain hchain q hq
        have hshape := twiceDeltaFour_le_min_of_sum₁_max hconn h12 h13
        rw [htd] at hshape
        omega
    · simp only [hstop, ↓reduceIte]
      set k' := borassiPairUpdate G seen c x y k
      have hchain_rest : rest.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2) := by
        cases rest with
        | nil => exact List.isChain_nil
        | cons q qs => exact (List.isChain_cons_cons.mp hchain).2
      have hu' : s(u₁, u₂) ∈ insertPair seen x y ∨ ∃ q ∈ rest, s(q.1, q.2) = s(u₁, u₂) := by
        rcases hu with h | ⟨q, hq, hqeq⟩
        · exact Or.inl (mem_insertPair.mpr (Or.inr h))
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (mem_insertPair.mpr (Or.inl hqeq.symm))
          · exact Or.inr ⟨q, hq, hqeq⟩
      have hv' : s(v₁, v₂) ∈ insertPair seen x y ∨ ∃ q ∈ rest, s(q.1, q.2) = s(v₁, v₂) := by
        rcases hv with h | ⟨q, hq, hqeq⟩
        · exact Or.inl (mem_insertPair.mpr (Or.inr h))
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (mem_insertPair.mpr (Or.inl hqeq.symm))
          · exact Or.inr ⟨q, hq, hqeq⟩
      apply ih (insertPair seen x y) k' hchain_rest u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs hu' hv'
      rintro ⟨hu_ins, hv_ins⟩
      rw [mem_insertPair] at hu_ins hv_ins
      have hcapture : ∀ a b : V,
          twiceDeltaFour G x y a b = twiceHyperbolicity G →
          fourPointSum₂ G x y a b ≤ fourPointSum₁ G x y a b →
          fourPointSum₃ G x y a b ≤ fourPointSum₁ G x y a b →
          s(a, b) ∈ seen → twiceHyperbolicity G ≤ k' := by
        intro a b hab h12ab h13ab hab_seen
        by_cases hge : twiceHyperbolicity G ≤ k
        · exact hge.trans (le_borassiPairUpdate G seen c x y k)
        · push Not at hge
          have hgt_real : (k : ℝ) / 2 < deltaFour G x y a b := by
            rw [deltaFour_eq_twiceDeltaFour_div_two]
            have : (k : ℝ) < (twiceDeltaFour G x y a b : ℝ) := by
              rw [hab]; exact_mod_cast hge
            linarith
          obtain ⟨hacc_a, hacc_b⟩ :=
            isAcceptable_both_of_deltaFour_gt hconn hab_seen h12ab h13ab hgt_real
          have hval := exists_isValuable_of_deltaFour_gt hconn c hab_seen h12ab h13ab hgt_real
          classical
          have hle_upd : ∀ p q : V,
              IsValuable G seen c x y ((k : ℝ) / 2) p →
              IsAcceptable G seen x y ((k : ℝ) / 2) q →
              s(p, q) ∈ seen →
              twiceDeltaFour G x y p q ≤ k' := fun p q hvp haq hpq ↦ by
            dsimp only [k', borassiPairUpdate]
            refine le_trans ?_ (le_max_right k _)
            refine le_trans ?_ (Finset.le_sup (f := fun v ↦
              ((Finset.univ.filter (IsAcceptable G seen x y ((k : ℝ) / 2))).filter
                fun w ↦ s(v, w) ∈ seen).sup fun w ↦ twiceDeltaFour G x y v w)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hvp⟩))
            exact Finset.le_sup (f := fun w ↦ twiceDeltaFour G x y p w)
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, haq⟩, hpq⟩)
          rcases hval with hva | hvb
          · exact hab ▸ hle_upd a b hva hacc_b hab_seen
          · have hswap := twiceDeltaFour_swap_right G x y b a
            rw [← hab, hswap]
            exact hle_upd b a hvb hacc_a (Sym2.eq_swap ▸ hab_seen)
      rcases hu_ins with hueq | hu_s
      · rcases hv_ins with hveq | hv_s
        · exact absurd (hueq.trans hveq.symm) hne_pairs
        · rw [Sym2.eq_iff] at hueq
          rcases hueq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcapture v₁ v₂ htd h12 h13 hv_s
          · refine hcapture v₁ v₂ ?_ ?_ ?_ hv_s
            · rw [twiceDeltaFour_swap_left]; exact htd
            · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h13 ⊢
              have := G.dist_comm (u := u₁) (v := u₂); omega
            · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h12 ⊢
              have := G.dist_comm (u := u₁) (v := u₂); omega
      · rcases hv_ins with hveq | hv_s
        · rw [Sym2.eq_iff] at hveq
          rcases hveq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine hcapture u₁ u₂ ?_ ?_ ?_ hu_s
            · rw [twiceDeltaFour_swap_pairs]; exact htd
            · simp only [fourPointSum₁_eq, fourPointSum₂_eq] at h12 ⊢
              have := G.dist_comm (u := v₁) (v := u₁)
              have := G.dist_comm (u := v₂) (v := u₂); omega
            · simp only [fourPointSum₁_eq, fourPointSum₃_eq] at h13 ⊢
              have := G.dist_comm (u := v₁) (v := u₂)
              have := G.dist_comm (u := v₂) (v := u₁); omega
          · refine hcapture u₁ u₂ ?_ ?_ ?_ hu_s
            · rw [twiceDeltaFour_swap_left, twiceDeltaFour_swap_pairs]; exact htd
            · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h13 ⊢
              have := G.dist_comm (u := v₁) (v := v₂)
              have := G.dist_comm (u := v₂) (v := u₁)
              have := G.dist_comm (u := v₁) (v := u₂); omega
            · simp only [fourPointSum₁_eq, fourPointSum₂_eq, fourPointSum₃_eq] at h12 ⊢
              have := G.dist_comm (u := v₁) (v := v₂)
              have := G.dist_comm (u := v₂) (v := u₂)
              have := G.dist_comm (u := v₁) (v := u₁); omega
        · exact (hboth ⟨hu_s, hv_s⟩).trans (le_borassiPairUpdate G seen c x y k)

/-- **Correctness of Algorithm 1** (`alg:hyp`, `main.tex:331-355`): given any finite connected
graph `G`, any list `F` of far-apart pairs sorted in non-increasing order of distance covering all
unordered far-apart pairs of distinct vertices, and any pivot `c : V`, Algorithm 1 returns the
exact hyperbolicity `hyperbolicity G`. -/
theorem borassiHyperbolicity_eq_hyperbolicity [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {F : List (V × V)} (c : V)
    (hchain : F.IsChain (fun p q ↦ G.dist q.1 q.2 ≤ G.dist p.1 p.2))
    (hcov : ∀ u v : V, u ≠ v → IsFarApart G u v → ∃ p ∈ F, s(p.1, p.2) = s(u, v)) :
    borassiHyperbolicity G F c = hyperbolicity G := by
  rw [borassiHyperbolicity, hyperbolicity_eq_twiceHyperbolicity_div_two]
  congr 1
  norm_cast
  apply le_antisymm (borassiLoop_le_twiceHyperbolicity F ∅ 0 (Nat.zero_le _))
  by_cases hzero : twiceHyperbolicity G = 0
  · rw [hzero]; exact Nat.zero_le _
  · obtain ⟨u₁, u₂, v₁, v₂, hfa_u, hfa_v, hdelta, h12, h13⟩ :=
      exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max hconn
    have htd : twiceDeltaFour G u₁ u₂ v₁ v₂ = twiceHyperbolicity G := by
      rw [deltaFour_eq_twiceDeltaFour_div_two,
        hyperbolicity_eq_twiceHyperbolicity_div_two] at hdelta
      have : (twiceDeltaFour G u₁ u₂ v₁ v₂ : ℝ) = (twiceHyperbolicity G : ℝ) := by linarith
      exact Nat.cast_injective this
    have hne_u : u₁ ≠ u₂ := by
      rintro rfl
      rw [twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_v : v₁ ≠ v₂ := by
      rintro rfl
      rw [twiceDeltaFour_swap_pairs, twiceDeltaFour_self_left hconn] at htd
      exact hzero htd.symm
    have hne_pairs : s(u₁, u₂) ≠ s(v₁, v₂) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
      · rw [twiceDeltaFour_swap_right, twiceDeltaFour_pair_self hconn] at htd
        exact hzero htd.symm
    exact twiceHyperbolicity_le_borassiLoop hconn F ∅ 0 hchain u₁ u₂ v₁ v₂ htd h12 h13 hne_pairs
      (Or.inr (hcov u₁ u₂ hne_u hfa_u)) (Or.inr (hcov v₁ v₂ hne_v hfa_v))
      (fun h ↦ absurd h.1 (Finset.notMem_empty _))

/-- Running Algorithm 1 on the stream produced by `enumerateFarApartPairs G` returns exact
`hyperbolicity G`. -/
theorem borassiHyperbolicity_enumerateFarApartPairs_eq [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hconn : G.Connected) (c : V) :
    borassiHyperbolicity G (enumerateFarApartPairs G) c = hyperbolicity G := by
  obtain ⟨_, hchain, hmem⟩ := enumerateFarApartPairs_spec hconn
  refine borassiHyperbolicity_eq_hyperbolicity hconn c hchain fun u v hne hfa ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨(u, v), (hmem (u, v)).mpr ⟨hlt, hfa⟩, rfl⟩
  · exact ⟨(v, u), (hmem (v, u)).mpr ⟨hgt, hfa.symm⟩, Sym2.eq_swap⟩

end SkippableValuableAndAlg1

end Papers.arxiv_2104_12523
