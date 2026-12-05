module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "K_4-free graphs have
   sparse halves", arXiv:2108.07297, https://arxiv.org/abs/2108.07297, DOI:
   https://doi.org/10.1112/blms.12782. Original paper copyright (c) 2022 Christian Reiher,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07297.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Papers.arxiv_2108_07297.Density
import Papers.arxiv_2108_07297.Parity
import Papers.arxiv_2108_07297.Partitions

/-!
# The Sparse Halves Conjecture for `K₄`-Free Graphs: Main Theorem

This module completes the proof of the sparse halves conjecture for `K₄`-free graphs and
characterizes all sparse-halves extremal graphs as balanced tripartite Turán graphs whose order is
divisible by `6`:

1. **Even-order classification**: every even-order sparse-halves extremal graph `G` has order
   divisible by `3` and is isomorphic to `turanGraph (Fintype.card V) 3`
   (`IsSparseHalvesExtremal.three_dvd_card_and_nonempty_iso_turanGraph_of_even`).
   The proof chooses a minimal-remainder partition `V = V₁ ⊔ V₂ ⊔ V₃ ⊔ Z` into three independent
   sets and a remainder `Z`, establishes the pairwise size bound `|V| / 2 ≤ |Vᵢ| + |Vⱼ|`, combines
   the three-independent-set partition edge lower bound with a neighborhood-stability degree bound
   and Nesbitt's inequality to force `|Z| ≤ (3 / 29) * |V|`, shows every `x ∈ Z` has at most
   `(2 / 17) * |V|` neighbors in some `Vᵢ`, absorbs `Z` into an almost-independent tripartition to
   deduce `Z = ∅` and `|V|² / 3 ≤ e(G)`, and concludes via Turán's theorem.
2. **Main sparse-halves theorem and full characterization**: combining the even-order classification
   with the parity reduction yields that any finite graph whose `⌊|V| / 2⌋`-vertex subsets all
   induce at least `|V|² / 18` edges either contains a `K₄` or is isomorphic to
   `turanGraph (Fintype.card V) 3` with `6 ∣ Fintype.card V` (`sparse_halves_main`),
   giving the equivalence `isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph`.
3. **Sparse halves for `K₄`-free graphs**: every `K₄`-free finite graph on `n` vertices contains a
   subset of `⌊n / 2⌋` vertices inducing at most `n² / 18` edges
   (`exists_half_card_edgeFinset_le`), and strictly fewer than `n² / 18`
   edges unless `6 ∣ n` and `G ≃g turanGraph n 3`
   (`exists_half_card_edgeFinset_lt_of_not_turan`).

## Main declarations

- `IsSparseHalvesExtremal.three_dvd_card_and_nonempty_iso_turanGraph_of_even`:
  classification of even-order sparse-halves extremal graphs.
- `sparse_halves_main`: dichotomy between containing a `K₄` and being a tripartite
  Turán graph of order divisible by `6`.
- `isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph`: full `iff` characterization
  of `IsSparseHalvesExtremal`.
- `exists_half_card_edgeFinset_le`: every `K₄`-free graph on `n` vertices
  has a `⌊n / 2⌋`-element subset spanning at most `n² / 18` edges.
- `exists_half_card_edgeFinset_lt_of_not_turan`: strict inequality outside
  tripartite Turán graphs of order divisible by `6`.

## Source correspondence

Corresponds to `main.tex`:
- Abstract (lines 223–228): `exists_half_card_edgeFinset_le`.
- `\label{thm:main}` (lines 263–268): `sparse_halves_main`,
  `isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph`,
  `exists_half_card_edgeFinset_lt_of_not_turan`.
- `\label{p:main}` (lines 288–291 & 1324–1599):
  `IsSparseHalvesExtremal.three_dvd_card_and_nonempty_iso_turanGraph_of_even`
  (incorporating `\label{clm:1}` on lines 1340–1389, `\label{clm:0044}` on lines 1403–1444, and
  the unlabelled third claim on lines 1512–1561).

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph Finset

namespace Papers.arxiv_2108_07297

/-! ### 1. Algebraic and Combinatorial Helpers for the Even-Order Classification -/

section Helpers

private lemma cast_div_two_of_even {n : ℕ} (heven : Even n) :
    ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
  obtain ⟨m, hm⟩ := heven
  have h1 : n / 2 = m := by omega
  have h2 : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (show n = 2 * m by omega)
  rw [h1]; linarith

private lemma nesbitt_three {a b c : ℝ}
    (hbc : 0 < b + c) (hca : 0 < c + a) (hab : 0 < a + b) :
    (3 / 2 : ℝ) ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have hid :
      a / (b + c) + b / (c + a) + c / (a + b) - 3 / 2 =
        ((a - b) ^ 2 / ((c + a) * (b + c)) +
          (b - c) ^ 2 / ((a + b) * (c + a)) +
          (c - a) ^ 2 / ((b + c) * (a + b))) / 2 := by
    field_simp [hbc.ne', hca.ne', hab.ne']
    ring
  have h1 : 0 ≤ (a - b) ^ 2 / ((c + a) * (b + c)) :=
    div_nonneg (sq_nonneg _) (mul_pos hca hbc).le
  have h2 : 0 ≤ (b - c) ^ 2 / ((a + b) * (c + a)) :=
    div_nonneg (sq_nonneg _) (mul_pos hab hca).le
  have h3 : 0 ≤ (c - a) ^ 2 / ((b + c) * (a + b)) :=
    div_nonneg (sq_nonneg _) (mul_pos hbc hab).le
  linarith

private lemma exists_max_three_disjoint_isIndepSet {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ V₁ V₂ V₃ : Finset V,
      Disjoint V₁ V₂ ∧ Disjoint V₂ V₃ ∧ Disjoint V₃ V₁ ∧
      G.IsIndepSet (V₁ : Set V) ∧ G.IsIndepSet (V₂ : Set V) ∧ G.IsIndepSet (V₃ : Set V) ∧
      ∀ W₁ W₂ W₃ : Finset V,
        Disjoint W₁ W₂ → Disjoint W₂ W₃ → Disjoint W₃ W₁ →
        G.IsIndepSet (W₁ : Set V) → G.IsIndepSet (W₂ : Set V) → G.IsIndepSet (W₃ : Set V) →
        W₁.card + W₂.card + W₃.card ≤ V₁.card + V₂.card + V₃.card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let P := (Finset.univ : Finset V).powerset
  let T : Finset (Finset V × Finset V × Finset V) :=
    (P ×ˢ P ×ˢ P).filter fun q ↦
      Disjoint q.1 q.2.1 ∧ Disjoint q.2.1 q.2.2 ∧ Disjoint q.2.2 q.1 ∧
      G.IsIndepSet (q.1 : Set V) ∧ G.IsIndepSet (q.2.1 : Set V) ∧ G.IsIndepSet (q.2.2 : Set V)
  have hmem_T : ∀ W₁ W₂ W₃ : Finset V,
      Disjoint W₁ W₂ → Disjoint W₂ W₃ → Disjoint W₃ W₁ →
      G.IsIndepSet (W₁ : Set V) → G.IsIndepSet (W₂ : Set V) → G.IsIndepSet (W₃ : Set V) →
      (W₁, W₂, W₃) ∈ T := fun W₁ W₂ W₃ h12 h23 h31 hI1 hI2 hI3 ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (subset_univ _),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (subset_univ _),
        Finset.mem_powerset.mpr (subset_univ _)⟩⟩, h12, h23, h31, hI1, hI2, hI3⟩
  have hT_ne : T.Nonempty := ⟨(∅, ∅, ∅), hmem_T ∅ ∅ ∅ (Finset.disjoint_empty_left ∅)
    (Finset.disjoint_empty_left ∅) (Finset.disjoint_empty_left ∅) (by simp) (by simp) (by simp)⟩
  obtain ⟨⟨V₁, V₂, V₃⟩, hmem, hmax⟩ :=
    T.exists_max_image (fun q ↦ q.1.card + q.2.1.card + q.2.2.card) hT_ne
  obtain ⟨_, h12, h23, h31, hI1, hI2, hI3⟩ := Finset.mem_filter.mp hmem
  exact ⟨V₁, V₂, V₃, h12, h23, h31, hI1, hI2, hI3,
    fun W₁ W₂ W₃ w12 w23 w31 wI1 wI2 wI3 ↦
      hmax (W₁, W₂, W₃) (hmem_T W₁ W₂ W₃ w12 w23 w31 wI1 wI2 wI3)⟩

private lemma claim1_two_exceptions_false {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hγ_lo : (7 / 24 : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 3)
    {A B C : Finset V} (hBC : Disjoint B C)
    (hIB : G.IsIndepSet (B : Set V)) (hIC : G.IsIndepSet (C : Set V))
    (hsum_ge : (Fintype.card V : ℝ) / (3 * (1 - 2 * γ)) ≤ ((A.card + B.card + C.card : ℕ) : ℝ))
    (hAB_lt : A.card + B.card < Fintype.card V / 2)
    (hAC_lt : A.card + C.card < Fintype.card V / 2) : False := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have h1m2γ_pos : 0 < 1 - 2 * γ := by linarith
  have hAB_r : (A.card : ℝ) + (B.card : ℝ) < (n : ℝ) / 2 := by
    rw [← cast_div_two_of_even heven]; exact_mod_cast hAB_lt
  have hAC_r : (A.card : ℝ) + (C.card : ℝ) < (n : ℝ) / 2 := by
    rw [← cast_div_two_of_even heven]; exact_mod_cast hAC_lt
  have hsum_r : (n : ℝ) / (3 * (1 - 2 * γ)) ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by
    push_cast at hsum_ge; exact hsum_ge
  have hBC_gt : 2 * (n : ℝ) / (3 * (1 - 2 * γ)) - (n : ℝ) < (B.card : ℝ) + (C.card : ℝ) := by
    have h2 : 2 * ((A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ)) =
        ((A.card : ℝ) + (B.card : ℝ)) + ((A.card : ℝ) + (C.card : ℝ)) +
          ((B.card : ℝ) + (C.card : ℝ)) := by ring
    have hmul : 2 * (n : ℝ) / (3 * (1 - 2 * γ)) ≤
        2 * ((A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ)) := by
      have : 2 * ((n : ℝ) / (3 * (1 - 2 * γ))) = 2 * (n : ℝ) / (3 * (1 - 2 * γ)) := by ring
      linarith
    linarith
  have halg : 2 * γ * (n : ℝ) ≤ 2 * (n : ℝ) / (3 * (1 - 2 * γ)) - (n : ℝ) := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (1 - 2 * γ))]
    have hpoly : 0 ≤ (1 - 3 * γ) * (4 * γ - 1) := by nlinarith
    nlinarith
  have hle := hG.card_add_card_le_two_mul_gamma heven hγ_eq hBC hIB hIC
  push_cast at hle
  linarith

private lemma cutEdgeCount_ge_of_indep_sum_ge_half {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {A B : Finset V} (hAB : Disjoint A B)
    (hIA : G.IsIndepSet (A : Set V)) (hIB : G.IsIndepSet (B : Set V))
    (hge : Fintype.card V / 2 ≤ A.card + B.card) :
    (B.card : ℝ) * (Fintype.card V : ℝ) ^ 2 / (9 * ((Fintype.card V : ℝ) - 2 * (A.card : ℝ))) ≤
      (G.cutEdgeCount A B : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨m, hm⟩ := heven
  have h6 : 6 ≤ n := hG.six_le_card_of_even_pos ⟨m, hm⟩ hpos
  have hm_eq : n = 2 * m := by omega
  have hdiv : n / 2 = m := by omega
  have h3A : 3 * A.card ≤ n := hG.card_le_div_three_of_isIndepSet ⟨m, hm⟩ hIA
  set k : ℕ := m - A.card
  have hk_ge1 : 1 ≤ k := by omega
  have hk_le_B : k ≤ B.card := by omega
  have hB_ge1 : 1 ≤ B.card := hk_ge1.trans hk_le_B
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_ge1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hk_real : 2 * (k : ℝ) = (n : ℝ) - 2 * (A.card : ℝ) := by
    have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
    have hkR : (k : ℝ) = (m : ℝ) - (A.card : ℝ) := Nat.cast_sub (by omega)
    linarith
  have hA0 : (G.induce (A : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hIA
  have hB0 : (G.induce (B : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hIB
  have hP : ∀ P ∈ B.powersetCard k,
      (n : ℝ) ^ 2 / 18 ≤ ((G.induce ((A ∪ P : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    intro P hP
    obtain ⟨hPB, hPcard⟩ := Finset.mem_powersetCard.mp hP
    exact hG.card_edgeFinset_induce_ge
      (by rw [Finset.card_union_of_disjoint (hAB.mono_right hPB), hPcard, hdiv]; omega)
  have havg : (n : ℝ) ^ 2 / 18 ≤ ((k : ℝ) / (B.card : ℝ)) * (G.cutEdgeCount A B : ℝ) := by
    rcases eq_or_lt_of_le hk_ge1 with hk1 | hk2
    · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one hAB hB_ge1
        (by simpa [← hk1] using hP)
      rw [hA0, Nat.cast_zero, zero_add] at h1
      have hk_r1 : (k : ℝ) = 1 := by exact_mod_cast hk1.symm
      rw [hk_r1, one_div_mul_eq_div]
      exact h1
    · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard hAB hk2
        hk_le_B hP
      rw [hA0, hB0, Nat.cast_zero, mul_zero, add_zero, zero_add] at h2
      exact h2
  have hden_pos : (0 : ℝ) < 9 * ((n : ℝ) - 2 * (A.card : ℝ)) := by linarith
  rw [div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_left havg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hB_pos.le)
  have hcancel : (B.card : ℝ) * ((k : ℝ) / (B.card : ℝ)) = (k : ℝ) :=
    mul_div_cancel₀ _ hB_pos.ne'
  have hrhs : 18 * (B.card : ℝ) * ((k : ℝ) / (B.card : ℝ) * (G.cutEdgeCount A B : ℝ)) =
      (G.cutEdgeCount A B : ℝ) * (9 * (2 * (k : ℝ))) := by
    calc 18 * (B.card : ℝ) * ((k : ℝ) / (B.card : ℝ) * (G.cutEdgeCount A B : ℝ))
        = 18 * ((B.card : ℝ) * ((k : ℝ) / (B.card : ℝ))) * (G.cutEdgeCount A B : ℝ) := by ring
      _ = 18 * (k : ℝ) * (G.cutEdgeCount A B : ℝ) := by rw [hcancel]
      _ = (G.cutEdgeCount A B : ℝ) * (9 * (2 * (k : ℝ))) := by ring
  rw [hrhs, hk_real] at hmul
  linarith

private lemma claim1_one_exception_false {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    (hpos : 0 < Fintype.card V) {γ : ℝ}
    (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    (hγ_lo : (7 / 24 : ℝ) ≤ γ) (hγ_hi : γ ≤ 1 / 3)
    {A B C : Finset V} (hAB : Disjoint A B) (hCA : Disjoint C A)
    (hIA : G.IsIndepSet (A : Set V)) (hIB : G.IsIndepSet (B : Set V))
    (hIC : G.IsIndepSet (C : Set V))
    (hsum_ge : (Fintype.card V : ℝ) / (3 * (1 - 2 * γ)) ≤ ((A.card + B.card + C.card : ℕ) : ℝ))
    (hAB_ge : Fintype.card V / 2 ≤ A.card + B.card)
    (hAC_ge : Fintype.card V / 2 ≤ A.card + C.card)
    (hBC_lt : B.card + C.card < Fintype.card V / 2) : False := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have h1m2γ_pos : 0 < 1 - 2 * γ := by linarith
  have h3A : 3 * A.card ≤ n := hG.card_le_div_three_of_isIndepSet heven hIA
  have hden_pos : (0 : ℝ) < (n : ℝ) - 2 * (A.card : ℝ) := by
    have : 3 * (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3A
    linarith
  have hcutB := cutEdgeCount_ge_of_indep_sum_ge_half hG heven hpos hAB hIA hIB hAB_ge
  have hcutC := cutEdgeCount_ge_of_indep_sum_ge_half hG heven hpos hCA.symm hIA hIC hAC_ge
  have hleB := hG.cutEdgeCount_le_card_edgeFinset_sub heven hAB hIA hIB
  have hleC := hG.cutEdgeCount_le_card_edgeFinset_sub heven hCA.symm hIA hIC
  rw [hγ_eq] at hleB hleC
  set t : ℝ := (B.card : ℝ) + (C.card : ℝ) with ht_def
  have hratio : t / ((n : ℝ) - 2 * (A.card : ℝ)) ≤ 18 * γ - 4 := by
    have hsum_cut : t * (n : ℝ) ^ 2 / (9 * ((n : ℝ) - 2 * (A.card : ℝ))) ≤
        (2 * γ - 4 / 9) * (n : ℝ) ^ 2 := by
      have hadd : (B.card : ℝ) * (n : ℝ) ^ 2 / (9 * ((n : ℝ) - 2 * (A.card : ℝ))) +
            (C.card : ℝ) * (n : ℝ) ^ 2 / (9 * ((n : ℝ) - 2 * (A.card : ℝ))) =
          t * (n : ℝ) ^ 2 / (9 * ((n : ℝ) - 2 * (A.card : ℝ))) := by
        rw [ht_def]; ring
      linarith
    rw [div_le_iff₀ hden_pos]
    have hmul : t * (n : ℝ) ^ 2 ≤ (18 * γ - 4) * ((n : ℝ) - 2 * (A.card : ℝ)) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 9 * ((n : ℝ) - 2 * (A.card : ℝ)))] at hsum_cut
      linarith
    nlinarith
  have hsum_r : (n : ℝ) / (3 * (1 - 2 * γ)) ≤ (A.card : ℝ) + t := by
    push_cast at hsum_ge; rw [ht_def]; linarith
  have hden_le : (n : ℝ) - 2 * (A.card : ℝ) ≤
      2 * t + (n : ℝ) - 2 * (n : ℝ) / (3 * (1 - 2 * γ)) := by
    have : 2 * ((n : ℝ) / (3 * (1 - 2 * γ))) = 2 * (n : ℝ) / (3 * (1 - 2 * γ)) := by ring
    linarith
  have ht_lt : t < (n : ℝ) / 2 := by
    rw [ht_def, ← cast_div_two_of_even heven]
    exact_mod_cast hBC_lt
  have h18γ_pos : 0 < 18 * γ - 4 := by linarith
  have hstep1 : t ≤ (18 * γ - 4) * (2 * t + (n : ℝ) - 2 * (n : ℝ) / (3 * (1 - 2 * γ))) := by
    have h1 : t ≤ (18 * γ - 4) * ((n : ℝ) - 2 * (A.card : ℝ)) :=
      (div_le_iff₀ hden_pos).mp hratio
    nlinarith
  have hstep2 : (2 * (n : ℝ) / (3 * (1 - 2 * γ)) - (n : ℝ)) * (18 * γ - 4) ≤
      9 * (4 * γ - 1) * t := by
    linarith
  have hstep3 : (2 * (n : ℝ) / (3 * (1 - 2 * γ)) - (n : ℝ)) * (18 * γ - 4) <
      9 * (4 * γ - 1) * ((n : ℝ) / 2) := by
    have h4γ_pos : 0 < 9 * (4 * γ - 1) := by linarith
    nlinarith
  have hstrict : (6 * γ - 1) * (18 * γ - 4) / (3 * (1 - 2 * γ)) < 9 * (4 * γ - 1) / 2 := by
    have hrew : (2 * (n : ℝ) / (3 * (1 - 2 * γ)) - (n : ℝ)) * (18 * γ - 4) =
        ((6 * γ - 1) * (18 * γ - 4) / (3 * (1 - 2 * γ))) * (n : ℝ) := by
      field_simp [h1m2γ_pos.ne']; ring
    rw [hrew] at hstep3
    nlinarith
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 3 * (1 - 2 * γ))] at hstrict
  have hcontra : (24 * γ - 7) * (18 * γ - 5) < 0 := by linarith
  have hnonneg : 0 ≤ (24 * γ - 7) * (18 * γ - 5) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma claim2_degree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V)
    {V₁ V₂ V₃ : Finset V}
    (hI₁ : G.IsIndepSet (V₁ : Set V))
    (hmax : ∀ W₁ W₂ W₃ : Finset V,
      Disjoint W₁ W₂ → Disjoint W₂ W₃ → Disjoint W₃ W₁ →
      G.IsIndepSet (W₁ : Set V) → G.IsIndepSet (W₂ : Set V) → G.IsIndepSet (W₃ : Set V) →
      W₁.card + W₂.card + W₃.card ≤ V₁.card + V₂.card + V₃.card)
    (h23 : Fintype.card V / 2 ≤ V₂.card + V₃.card) {x : V} (hx : x ∈ V₁) :
    (G.degree x : ℝ) ≤
      (Fintype.card V : ℝ) / 3 + (5 * ((V₂.card + V₃.card : ℕ) : ℝ)) / 8 -
        (Fintype.card V : ℝ) ^ 2 / (18 * ((V₂.card + V₃.card : ℕ) : ℝ)) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  set s : ℝ := ((V₂.card + V₃.card : ℕ) : ℝ) with hs_def
  have hs_ge : (n : ℝ) / 2 ≤ s := by
    rw [hs_def, ← cast_div_two_of_even heven]; exact Nat.cast_le.mpr h23
  have hs_pos : 0 < s := by linarith
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      (n : ℝ) / 3 + 5 * a / 8 - (n : ℝ) ^ 2 / (18 * a) ≤
        (n : ℝ) / 3 + 5 * b / 8 - (n : ℝ) ^ 2 / (18 * b) := fun a b ha hab ↦ by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hinv : (n : ℝ) ^ 2 / (18 * b) ≤ (n : ℝ) ^ 2 / (18 * a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [sq_nonneg (n : ℝ)]
    linarith
  rcases lt_or_ge (G.degree x) (n / 2) with hlt | hge
  · have hd_le : (G.degree x : ℝ) ≤ (n : ℝ) / 2 := by
      rw [← cast_div_two_of_even heven]; exact Nat.cast_le.mpr hlt.le
    have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) / 3 + 5 * ((n : ℝ) / 2) / 8 -
        (n : ℝ) ^ 2 / (18 * ((n : ℝ) / 2)) := by
      have hdiv : (n : ℝ) ^ 2 / (18 * ((n : ℝ) / 2)) = (n : ℝ) / 9 := by
        field_simp [hn_pos.ne']; ring
      rw [hdiv]; linarith
    exact hd_le.trans (hhalf.trans (hmono ((n : ℝ) / 2) s (by linarith) hs_ge))
  · obtain ⟨A, B, hAB, hAN, hBN, hIA, hIB, hAB_pos, hsharp, _⟩ :=
      hG.exists_disjoint_isIndepSet_subset_neighborFinset heven hge
    have hV1A : Disjoint V₁ A := Finset.disjoint_left.mpr fun v hv1 hvA ↦ by
      have hadj : G.Adj x v := (G.mem_neighborFinset x v).mp (hAN hvA)
      exact hI₁ hx hv1 hadj.ne hadj
    have hV1B : Disjoint V₁ B := Finset.disjoint_left.mpr fun v hv1 hvB ↦ by
      have hadj : G.Adj x v := (G.mem_neighborFinset x v).mp (hBN hvB)
      exact hI₁ hx hv1 hadj.ne hadj
    have hle_sum : V₁.card + A.card + B.card ≤ V₁.card + V₂.card + V₃.card :=
      hmax V₁ A B hV1A hAB hV1B.symm hI₁ hIA hIB
    have ht_le : ((A.card + B.card : ℕ) : ℝ) ≤ s := by
      rw [hs_def]
      exact Nat.cast_le.mpr (by omega)
    have ht_pos : (0 : ℝ) < ((A.card + B.card : ℕ) : ℝ) := Nat.cast_pos.mpr hAB_pos
    exact hsharp.trans (hmono ((A.card + B.card : ℕ) : ℝ) s ht_pos ht_le)

private lemma card_nonAdj_prod_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    (((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2).card : ℝ) =
      (X.card : ℝ) * (Y.card : ℝ) - (G.cutEdgeCount X Y : ℝ) := by
  have hcut_eq : G.cutEdgeCount X Y = ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.degreeIn_def, G.neighborFinsetIn_def, Finset.card_filter]
  have htot := Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
    (p := fun p : V × V ↦ G.Adj p.1 p.2)
  rw [Finset.card_product, ← hcut_eq] at htot
  have hcast : (G.cutEdgeCount X Y : ℝ) +
      (((X ×ˢ Y).filter fun p ↦ ¬ G.Adj p.1 p.2).card : ℝ) = (X.card : ℝ) * (Y.card : ℝ) := by
    exact_mod_cast htot
  linarith

private lemma missing_cut_le_of_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V))
    {A B L₁ L₂ : Finset V} (hAB : Disjoint A B)
    (hIA : G.IsIndepSet (A : Set V)) (hIB : G.IsIndepSet (B : Set V))
    (hL₁A : L₁ ⊆ A) (hL₂B : L₂ ⊆ B)
    (hAB_ge : Fintype.card V / 2 ≤ A.card + B.card)
    (hL₁_le : L₁.card ≤ Fintype.card V / 2 - B.card) :
    (L₁.card : ℝ) * (L₂.card : ℝ) - (G.cutEdgeCount L₁ L₂ : ℝ) ≤
      ((Fintype.card V : ℝ) / 2 - (B.card : ℝ)) * (B.card : ℝ) - (Fintype.card V : ℝ) ^ 2 / 18 := by
  classical
  set n : ℕ := Fintype.card V
  have h3B : 3 * B.card ≤ n := hG.card_le_div_three_of_isIndepSet heven hIB
  have hneed : n / 2 - B.card - L₁.card ≤ (A \ L₁).card := by
    rw [Finset.card_sdiff_of_subset hL₁A]; omega
  obtain ⟨R, hRA, hRcard⟩ := Finset.exists_subset_card_eq hneed
  let M : Finset V := L₁ ∪ R
  have hL₁R : Disjoint L₁ R := disjoint_sdiff_self_right.mono_right hRA
  have hMA : M ⊆ A := Finset.union_subset hL₁A (hRA.trans Finset.sdiff_subset)
  have hMB : Disjoint M B := hAB.mono_left hMA
  have hM_card : M.card = n / 2 - B.card := by
    rw [Finset.card_union_of_disjoint hL₁R, hRcard]; omega
  have hIM : G.IsIndepSet (M : Set V) := hIA.mono (Finset.coe_subset.mpr hMA)
  have hMB_card : (M ∪ B).card = n / 2 := by
    rw [Finset.card_union_of_disjoint hMB, hM_card]
    obtain ⟨m, hm⟩ := heven; omega
  have hMB_ge : (n : ℝ) ^ 2 / 18 ≤ (G.cutEdgeCount M B : ℝ) := by
    have h := hG.card_edgeFinset_induce_ge hMB_card
    rwa [G.card_edgeFinset_induce_union_of_isIndepSet hMB hIM hIB] at h
  have hL₁M : L₁ ⊆ M := Finset.subset_union_left
  have hmiss_r : (L₁.card : ℝ) * (L₂.card : ℝ) - (G.cutEdgeCount L₁ L₂ : ℝ) ≤
      (M.card : ℝ) * (B.card : ℝ) - (G.cutEdgeCount M B : ℝ) := by
    rw [← card_nonAdj_prod_eq G L₁ L₂, ← card_nonAdj_prod_eq G M B]
    exact Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.product_subset_product hL₁M hL₂B)))
  have hM_r : (M.card : ℝ) = (n : ℝ) / 2 - (B.card : ℝ) := by
    rw [hM_card, Nat.cast_sub (by obtain ⟨m, hm⟩ := heven; omega), cast_div_two_of_even heven]
  rw [hM_r] at hmiss_r
  linarith

private lemma exists_triangle_of_sum_missing_lt {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {L₁ L₂ L₃ : Finset V}
    (hbad_lt :
      (L₃.card : ℝ) * ((L₁.card : ℝ) * (L₂.card : ℝ) - (G.cutEdgeCount L₁ L₂ : ℝ)) +
      (L₁.card : ℝ) * ((L₂.card : ℝ) * (L₃.card : ℝ) - (G.cutEdgeCount L₂ L₃ : ℝ)) +
      (L₂.card : ℝ) * ((L₃.card : ℝ) * (L₁.card : ℝ) - (G.cutEdgeCount L₃ L₁ : ℝ)) <
        (L₁.card : ℝ) * (L₂.card : ℝ) * (L₃.card : ℝ)) :
    ∃ a ∈ L₁, ∃ b ∈ L₂, ∃ c ∈ L₃, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  let U : Finset (V × V × V) := L₁ ×ˢ L₂ ×ˢ L₃
  let B12 := U.filter fun p ↦ ¬ G.Adj p.1 p.2.1
  let B23 := U.filter fun p ↦ ¬ G.Adj p.2.1 p.2.2
  let B31 := U.filter fun p ↦ ¬ G.Adj p.2.2 p.1
  have hB12 : (B12.card : ℝ) =
      (L₃.card : ℝ) * ((L₁.card : ℝ) * (L₂.card : ℝ) - (G.cutEdgeCount L₁ L₂ : ℝ)) := by
    have hbij : B12.card = L₃.card * ((L₁ ×ˢ L₂).filter fun p ↦ ¬ G.Adj p.1 p.2).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ (p.2.2, (p.1, p.2.1))) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpU, hnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hpU
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
        exact Finset.mem_product.mpr
          ⟨h3, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hnot⟩⟩
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; rfl
      · intro ⟨c, a, b⟩ hq
        obtain ⟨hc, hab⟩ := Finset.mem_product.mp hq
        obtain ⟨hab', hnot⟩ := Finset.mem_filter.mp hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab'
        exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,
          Finset.mem_product.mpr ⟨hb, hc⟩⟩, hnot⟩, rfl⟩
    rw [hbij, Nat.cast_mul, card_nonAdj_prod_eq G L₁ L₂]
  have hB23 : (B23.card : ℝ) =
      (L₁.card : ℝ) * ((L₂.card : ℝ) * (L₃.card : ℝ) - (G.cutEdgeCount L₂ L₃ : ℝ)) := by
    have hbij : B23.card = L₁.card * ((L₂ ×ˢ L₃).filter fun p ↦ ¬ G.Adj p.1 p.2).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ (p.1, (p.2.1, p.2.2))) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpU, hnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hpU
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨h23', hnot⟩⟩
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; rfl
      · intro ⟨a, b, c⟩ hq
        obtain ⟨ha, hbc⟩ := Finset.mem_product.mp hq
        obtain ⟨hbc', hnot⟩ := Finset.mem_filter.mp hbc
        exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hbc'⟩, hnot⟩, rfl⟩
    rw [hbij, Nat.cast_mul, card_nonAdj_prod_eq G L₂ L₃]
  have hB31 : (B31.card : ℝ) =
      (L₂.card : ℝ) * ((L₃.card : ℝ) * (L₁.card : ℝ) - (G.cutEdgeCount L₃ L₁ : ℝ)) := by
    have hbij : B31.card = L₂.card * ((L₃ ×ˢ L₁).filter fun p ↦ ¬ G.Adj p.1 p.2).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ (p.2.1, (p.2.2, p.1))) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpU, hnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hpU
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
        exact Finset.mem_product.mpr
          ⟨h2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h3, h1⟩, hnot⟩⟩
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; rfl
      · intro ⟨b, c, a⟩ hq
        obtain ⟨hb, hca⟩ := Finset.mem_product.mp hq
        obtain ⟨hca', hnot⟩ := Finset.mem_filter.mp hca
        obtain ⟨hc, ha⟩ := Finset.mem_product.mp hca'
        exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,
          Finset.mem_product.mpr ⟨hb, hc⟩⟩, hnot⟩, rfl⟩
    rw [hbij, Nat.cast_mul, card_nonAdj_prod_eq G L₃ L₁]
  have hunion_lt : (B12 ∪ B23 ∪ B31).card < U.card := by
    have hU_card : (U.card : ℝ) = (L₁.card : ℝ) * (L₂.card : ℝ) * (L₃.card : ℝ) := by
      have : U.card = L₁.card * (L₂.card * L₃.card) := by simp only [U, Finset.card_product]
      rw [this]; push_cast; ring
    have hle : ((B12 ∪ B23 ∪ B31).card : ℝ) ≤ (B12.card : ℝ) + (B23.card : ℝ) + (B31.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le (B12 ∪ B23) B31).trans
        (Nat.add_le_add_right (Finset.card_union_le B12 B23) _)
    exact Nat.cast_lt.mp (by rw [hU_card]; linarith [hB12, hB23, hB31])
  have hsub : B12 ∪ B23 ∪ B31 ⊆ U :=
    Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U))
      (Finset.filter_subset _ U)
  have hne : (U \ (B12 ∪ B23 ∪ B31)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_pos_of_lt hunion_lt
  obtain ⟨⟨a, b, c⟩, hp⟩ := hne
  obtain ⟨hpU, hp_not⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨haL, hbcL⟩ := Finset.mem_product.mp hpU
  obtain ⟨hbL, hcL⟩ := Finset.mem_product.mp hbcL
  have hab : G.Adj a b := by
    by_contra h
    exact hp_not
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpU, h⟩)))
  have hbc : G.Adj b c := by
    by_contra h
    exact hp_not
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, h⟩)))
  have hca : G.Adj c a := by
    by_contra h
    exact hp_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, h⟩))
  exact ⟨a, haL, b, hbL, c, hcL, hab, hbc, hca⟩

private lemma claim3_algebraic_bound {n v₁ v₂ v₃ z l₁ l₂ l₃ m₁₂ m₂₃ m₃₁ : ℝ}
    (hn : 0 < n) (hz_hi : z ≤ 3 / 29)
    (hsum : v₁ + v₂ + v₃ = (1 - z) * n)
    (hl₁ : (2 / 17 : ℝ) * n < l₁) (hl₂ : (2 / 17 : ℝ) * n < l₂) (hl₃ : (2 / 17 : ℝ) * n < l₃)
    (hm₁₂_nn : 0 ≤ m₁₂) (hm₂₃_nn : 0 ≤ m₂₃) (hm₃₁_nn : 0 ≤ m₃₁)
    (hm₁₂ : m₁₂ ≤ (n / 2 - v₂) * v₂ - n ^ 2 / 18)
    (hm₂₃ : m₂₃ ≤ (n / 2 - v₃) * v₃ - n ^ 2 / 18)
    (hm₃₁ : m₃₁ ≤ (n / 2 - v₁) * v₁ - n ^ 2 / 18) :
    l₃ * m₁₂ + l₁ * m₂₃ + l₂ * m₃₁ < l₁ * l₂ * l₃ := by
  have hl₁_pos : 0 < l₁ := by linarith
  have hl₂_pos : 0 < l₂ := by linarith
  have hl₃_pos : 0 < l₃ := by linarith
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hfrac : ∀ a b m r : ℝ, (2 / 17 : ℝ) * n < a → (2 / 17 : ℝ) * n < b →
      0 ≤ m → m ≤ r → m / (a * b) ≤ (289 / (4 * n ^ 2)) * r := fun a b m r ha hb hm hmr ↦ by
    have hab_pos : 0 < a * b := mul_pos (by linarith) (by linarith)
    have hprod_gt : 4 * n ^ 2 / 289 < a * b := by nlinarith
    have hge1 : 1 ≤ (289 / (4 * n ^ 2)) * (a * b) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]
      linarith
    rw [div_le_iff₀ hab_pos]
    have h1 : m ≤ ((289 / (4 * n ^ 2)) * (a * b)) * m := le_mul_of_one_le_left hm hge1
    have h2 : (289 / (4 * n ^ 2)) * m * (a * b) ≤ (289 / (4 * n ^ 2)) * r * (a * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmr (by positivity)) hab_pos.le
    linarith
  have hf12 := hfrac l₁ l₂ m₁₂ _ hl₁ hl₂ hm₁₂_nn hm₁₂
  have hf23 := hfrac l₂ l₃ m₂₃ _ hl₂ hl₃ hm₂₃_nn hm₂₃
  have hf31 := hfrac l₃ l₁ m₃₁ _ hl₃ hl₁ hm₃₁_nn hm₃₁
  have hsq_sum : ((1 - z) * n) ^ 2 / 3 ≤ v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := by
    have hid : 3 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) - (v₁ + v₂ + v₃) ^ 2 =
        (v₁ - v₂) ^ 2 + (v₂ - v₃) ^ 2 + (v₃ - v₁) ^ 2 := by ring
    have hnn : 0 ≤ (v₁ - v₂) ^ 2 + (v₂ - v₃) ^ 2 + (v₃ - v₁) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    rw [hsum] at hid
    linarith
  have hsum_rhs :
      ((n / 2 - v₂) * v₂ - n ^ 2 / 18) + ((n / 2 - v₃) * v₃ - n ^ 2 / 18) +
        ((n / 2 - v₁) * v₁ - n ^ 2 / 18) ≤ z * (1 - 2 * z) / 6 * n ^ 2 := by
    have hrew :
        ((n / 2 - v₂) * v₂ - n ^ 2 / 18) + ((n / 2 - v₃) * v₃ - n ^ 2 / 18) +
          ((n / 2 - v₁) * v₁ - n ^ 2 / 18) =
          n / 2 * (v₁ + v₂ + v₃) - (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) - n ^ 2 / 6 := by ring
    rw [hrew, hsum]
    nlinarith
  have h289_lt : 289 * z * (1 - 2 * z) / 24 < 1 := by
    have hid : (3 / 29 : ℝ) * (1 - 2 * (3 / 29 : ℝ)) - z * (1 - 2 * z) =
        (3 / 29 - z) * (1 - 6 / 29 - 2 * z) := by ring
    have hpos_f : 0 ≤ (3 / 29 - z) * (1 - 6 / 29 - 2 * z) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hsum_frac_lt : m₁₂ / (l₁ * l₂) + m₂₃ / (l₂ * l₃) + m₃₁ / (l₃ * l₁) < 1 := by
    have hmul_le :
        (289 / (4 * n ^ 2)) * (((n / 2 - v₂) * v₂ - n ^ 2 / 18) +
          ((n / 2 - v₃) * v₃ - n ^ 2 / 18) + ((n / 2 - v₁) * v₁ - n ^ 2 / 18)) ≤
        (289 / (4 * n ^ 2)) * (z * (1 - 2 * z) / 6 * n ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_rhs (by positivity)
    have hsimp : (289 / (4 * n ^ 2)) * (z * (1 - 2 * z) / 6 * n ^ 2) =
        289 * z * (1 - 2 * z) / 24 := by
      have h1 : (289 / (4 * n ^ 2)) * (z * (1 - 2 * z) / 6 * n ^ 2) =
          (289 * z * (1 - 2 * z) / 24) * (n ^ 2 / n ^ 2) := by ring
      rw [h1, div_self hn2.ne', mul_one]
    linarith
  have hprod_pos : 0 < l₁ * l₂ * l₃ := mul_pos (mul_pos hl₁_pos hl₂_pos) hl₃_pos
  have hmul := mul_lt_mul_of_pos_right hsum_frac_lt hprod_pos
  have h1 : m₁₂ / (l₁ * l₂) * (l₁ * l₂ * l₃) = l₃ * m₁₂ := by
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos hl₁_pos hl₂_pos).ne', mul_comm]
  have h2 : m₂₃ / (l₂ * l₃) * (l₁ * l₂ * l₃) = l₁ * m₂₃ := by
    rw [show l₁ * l₂ * l₃ = (l₂ * l₃) * l₁ by ring, ← mul_assoc,
      div_mul_cancel₀ _ (mul_pos hl₂_pos hl₃_pos).ne', mul_comm]
  have h3 : m₃₁ / (l₃ * l₁) * (l₁ * l₂ * l₃) = l₂ * m₃₁ := by
    rw [show l₁ * l₂ * l₃ = (l₃ * l₁) * l₂ by ring, ← mul_assoc,
      div_mul_cancel₀ _ (mul_pos hl₃_pos hl₁_pos).ne', mul_comm]
  rw [add_mul, add_mul, h1, h2, h3] at hmul
  linarith

private lemma claim3_exists_small_degreeIn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V)
    {V₁ V₂ V₃ Z : Finset V}
    (hdisj12 : Disjoint V₁ V₂) (hdisj23 : Disjoint V₂ V₃) (hdisj31 : Disjoint V₃ V₁)
    (hdisj1Z : Disjoint V₁ Z) (hdisj2Z : Disjoint V₂ Z) (hdisj3Z : Disjoint V₃ Z)
    (hcover : V₁ ∪ V₂ ∪ V₃ ∪ Z = Finset.univ)
    (hI₁ : G.IsIndepSet (V₁ : Set V)) (hI₂ : G.IsIndepSet (V₂ : Set V))
    (hI₃ : G.IsIndepSet (V₃ : Set V))
    (h12 : Fintype.card V / 2 ≤ V₁.card + V₂.card)
    (h23 : Fintype.card V / 2 ≤ V₂.card + V₃.card)
    (h31 : Fintype.card V / 2 ≤ V₃.card + V₁.card)
    (hz_le : (Z.card : ℝ) ≤ (3 / 29 : ℝ) * (Fintype.card V : ℝ)) (x : V) :
    (G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (Fintype.card V : ℝ) ∨
      (G.degreeIn V₂ x : ℝ) ≤ (2 / 17 : ℝ) * (Fintype.card V : ℝ) ∨
      (G.degreeIn V₃ x : ℝ) ≤ (2 / 17 : ℝ) * (Fintype.card V : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hK1_gt, hK2_gt, hK3_gt⟩ := hlt
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have h12_3 : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨hdisj31.symm, hdisj23⟩
  have h123_Z : Disjoint (V₁ ∪ V₂ ∪ V₃) Z :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj1Z, hdisj2Z⟩, hdisj3Z⟩
  have hsum_nat : V₁.card + V₂.card + V₃.card + Z.card = n := by
    have hcard := congrArg Finset.card hcover
    rw [Finset.card_union_of_disjoint h123_Z, Finset.card_union_of_disjoint h12_3,
      Finset.card_union_of_disjoint hdisj12, Finset.card_univ] at hcard
    exact hcard
  have h3V₁ : 3 * V₁.card ≤ n := hG.card_le_div_three_of_isIndepSet heven hI₁
  have h3V₂ : 3 * V₂.card ≤ n := hG.card_le_div_three_of_isIndepSet heven hI₂
  have h3V₃ : 3 * V₃.card ≤ n := hG.card_le_div_three_of_isIndepSet heven hI₃
  have hmkL : ∀ A B : Finset V, 3 * B.card ≤ n →
      (2 / 17 : ℝ) * (n : ℝ) < (G.degreeIn A x : ℝ) →
      ∃ L : Finset V, L ⊆ G.neighborFinsetIn A x ∧
        (2 / 17 : ℝ) * (n : ℝ) < (L.card : ℝ) ∧ L.card ≤ n / 2 - B.card := fun A B h3B hgt ↦ by
    set K := G.neighborFinsetIn A x
    have hK_card : K.card = G.degreeIn A x := (G.degreeIn_def A x).symm
    obtain ⟨L, hLK, hLcard⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_left K.card (n / 2 - B.card))
    refine ⟨L, hLK, ?_, hLcard ▸ Nat.min_le_right _ _⟩
    rw [hLcard]
    rcases le_total K.card (n / 2 - B.card) with hle | hle
    · rw [Nat.min_eq_left hle, hK_card]; exact hgt
    · rw [Nat.min_eq_right hle, Nat.cast_sub (by obtain ⟨m, hm⟩ := heven; omega),
        cast_div_two_of_even heven]
      have h3B_r : 3 * (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3B
      linarith
  obtain ⟨L₁, hL₁K, hL₁_gt, hL₁_le⟩ := hmkL V₁ V₂ h3V₂ hK1_gt
  obtain ⟨L₂, hL₂K, hL₂_gt, hL₂_le⟩ := hmkL V₂ V₃ h3V₃ hK2_gt
  obtain ⟨L₃, hL₃K, hL₃_gt, hL₃_le⟩ := hmkL V₃ V₁ h3V₁ hK3_gt
  have hm12 := missing_cut_le_of_pair hG heven hdisj12 hI₁ hI₂
    (hL₁K.trans (G.neighborFinsetIn_subset V₁ x)) (hL₂K.trans (G.neighborFinsetIn_subset V₂ x))
    h12 hL₁_le
  have hm23 := missing_cut_le_of_pair hG heven hdisj23 hI₂ hI₃
    (hL₂K.trans (G.neighborFinsetIn_subset V₂ x)) (hL₃K.trans (G.neighborFinsetIn_subset V₃ x))
    h23 hL₂_le
  have hm31 := missing_cut_le_of_pair hG heven hdisj31 hI₃ hI₁
    (hL₃K.trans (G.neighborFinsetIn_subset V₃ x)) (hL₁K.trans (G.neighborFinsetIn_subset V₁ x))
    h31 hL₃_le
  set z : ℝ := (Z.card : ℝ) / (n : ℝ) with hz_def
  have hZ_eq : (Z.card : ℝ) = z * (n : ℝ) := by
    rw [hz_def]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
  have hz_hi : z ≤ 3 / 29 := by rw [hz_def, div_le_iff₀ hn_pos]; linarith
  have hsum_r : (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) = (1 - z) * (n : ℝ) := by
    have hcast : (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) + (Z.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hZ_eq] at hcast; linarith
  have hbad_lt := claim3_algebraic_bound hn_pos hz_hi hsum_r hL₁_gt hL₂_gt hL₃_gt
    (by rw [← card_nonAdj_prod_eq G L₁ L₂]; exact Nat.cast_nonneg _)
    (by rw [← card_nonAdj_prod_eq G L₂ L₃]; exact Nat.cast_nonneg _)
    (by rw [← card_nonAdj_prod_eq G L₃ L₁]; exact Nat.cast_nonneg _)
    hm12 hm23 hm31
  obtain ⟨a, haL, b, hbL, c, hcL, hab, hbc, hca⟩ := exists_triangle_of_sum_missing_lt hbad_lt
  have hxa : G.Adj x a := (G.mem_neighborFinsetIn.mp (hL₁K haL)).2
  have hxb : G.Adj x b := (G.mem_neighborFinsetIn.mp (hL₂K hbL)).2
  have hxc : G.Adj x c := (G.mem_neighborFinsetIn.mp (hL₃K hcL)).2
  let K : Finset V := {x, a, b, c}
  have hK_card : K.card = 4 := by
    simp [K, hxa.ne, hxb.ne, hxc.ne, hab.ne, hca.ne', hbc.ne]
  have hK_cl : G.IsClique (K : Set V) := by
    intro u hu v hv huv
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | exact hxa | exact hxa.symm | exact hxb | exact hxb.symm |
        exact hxc | exact hxc.symm | exact hab | exact hab.symm | exact hbc | exact hbc.symm |
        exact hca | exact hca.symm
  exact hG.cliqueFree K ⟨hK_cl, hK_card⟩

private lemma gamma_upper_and_z_le_three_div_29 {n a b c γ z : ℝ}
    (hn : 0 < n) (hz_nn : 0 ≤ z) (hz_fifth : z ≤ 1 / 5)
    (habc : a + b + c = (1 - z) * n)
    (hbc : 0 < b + c) (hca : 0 < c + a) (hab : 0 < a + b)
    (hγ_lo : (1 + z + z ^ 2) / (3 * (1 + 2 * z)) ≤ γ)
    (hdeg_tot :
      2 * γ * n ^ 2 ≤
        a * (n / 3 + 5 * (b + c) / 8 - n ^ 2 / (18 * (b + c))) +
        b * (n / 3 + 5 * (c + a) / 8 - n ^ 2 / (18 * (c + a))) +
        c * (n / 3 + 5 * (a + b) / 8 - n ^ 2 / (18 * (a + b))) +
        (z * n) * (((3 / 2 : ℝ) * γ + 1 / 6) * n)) :
    γ ≤ 1 / 3 - z / 4 + z ^ 2 / 36 ∧ z ≤ 3 / 29 := by
  have hn2 : 0 < n ^ 2 := sq_pos_of_pos hn
  have hnesb := nesbitt_three hbc hca hab
  have hpair_prod : a * b + b * c + c * a ≤ ((1 - z) * n) ^ 2 / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hrew_sum :
      a * (n / 3 + 5 * (b + c) / 8 - n ^ 2 / (18 * (b + c))) +
      b * (n / 3 + 5 * (c + a) / 8 - n ^ 2 / (18 * (c + a))) +
      c * (n / 3 + 5 * (a + b) / 8 - n ^ 2 / (18 * (a + b))) =
      (a + b + c) * (n / 3) + (5 / 4 : ℝ) * (a * b + b * c + c * a) -
        (n ^ 2 / 18) * (a / (b + c) + b / (c + a) + c / (a + b)) := by
    have h1 : a * (n ^ 2 / (18 * (b + c))) = (n ^ 2 / 18) * (a / (b + c)) := by
      field_simp [hbc.ne']
    have h2 : b * (n ^ 2 / (18 * (c + a))) = (n ^ 2 / 18) * (b / (c + a)) := by
      field_simp [hca.ne']
    have h3 : c * (n ^ 2 / (18 * (a + b))) = (n ^ 2 / 18) * (c / (a + b)) := by
      field_simp [hab.ne']
    linarith
  have hγ_upper_lin : (2 - (3 / 2 : ℝ) * z) * γ ≤
      (2 - (3 / 2 : ℝ) * z) * (1 / 3 - z / 4) + z ^ 2 / 24 := by
    rw [hrew_sum, habc] at hdeg_tot
    have hstep1 : 2 * γ * n ^ 2 ≤
        (1 - z) * n * (n / 3) + (5 / 4 : ℝ) * (((1 - z) * n) ^ 2 / 3) -
          (n ^ 2 / 18) * (3 / 2 : ℝ) + (z * n) * (((3 / 2 : ℝ) * γ + 1 / 6) * n) := by
      have hne_mul : (n ^ 2 / 18) * (3 / 2 : ℝ) ≤
          (n ^ 2 / 18) * (a / (b + c) + b / (c + a) + c / (a + b)) :=
        mul_le_mul_of_nonneg_left hnesb (by positivity)
      linarith
    have hmul_n2 : (2 - (3 / 2 : ℝ) * z) * γ * n ^ 2 ≤
        ((2 - (3 / 2 : ℝ) * z) * (1 / 3 - z / 4) + z ^ 2 / 24) * n ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul_n2 hn2
  have h48_pos : 0 < 48 - 36 * z := by linarith
  have hγ_upper_z : γ ≤ 1 / 3 - z / 4 + z ^ 2 / (48 - 36 * z) := by
    have hden : 0 < 2 - (3 / 2 : ℝ) * z := by linarith
    have hrew : (2 - (3 / 2 : ℝ) * z) * (1 / 3 - z / 4 + z ^ 2 / (48 - 36 * z)) =
        (2 - (3 / 2 : ℝ) * z) * (1 / 3 - z / 4) + z ^ 2 / 24 := by
      rw [mul_add]
      congr 1
      have hfact : (2 - (3 / 2 : ℝ) * z) * (z ^ 2 / (48 - 36 * z)) =
          (z ^ 2 / 24) * ((48 - 36 * z) / (48 - 36 * z)) := by ring
      rw [hfact, div_self h48_pos.ne', mul_one]
    exact le_of_mul_le_mul_left (hrew ▸ hγ_upper_lin) hden
  have hγ_upper_36 : γ ≤ 1 / 3 - z / 4 + z ^ 2 / 36 := by
    have hdiv_le : z ^ 2 / (48 - 36 * z) ≤ z ^ 2 / 36 := by
      rw [div_le_div_iff₀ h48_pos (by norm_num)]
      nlinarith [sq_nonneg z]
    linarith
  refine ⟨hγ_upper_36, ?_⟩
  have hcomb : (1 + z + z ^ 2) / (3 * (1 + 2 * z)) ≤ 1 / 3 - z / 4 + z ^ 2 / (48 - 36 * z) :=
    hγ_lo.trans hγ_upper_z
  have h12z_pos : 0 < 1 + 2 * z := by linarith
  have hpoly : 0 ≤ z * (2 - 21 * z + 16 * z ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 12) h12z_pos) h48_pos).le
    have hlhs : (1 + z + z ^ 2) / (3 * (1 + 2 * z)) * (12 * (1 + 2 * z) * (48 - 36 * z)) =
        4 * (1 + z + z ^ 2) * (48 - 36 * z) := by
      have h1 : 12 * (1 + 2 * z) * (48 - 36 * z) = (3 * (1 + 2 * z)) * (4 * (48 - 36 * z)) := by
        ring
      rw [h1, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    have hrhs : (1 / 3 - z / 4 + z ^ 2 / (48 - 36 * z)) * (12 * (1 + 2 * z) * (48 - 36 * z)) =
        (4 - 3 * z) * (1 + 2 * z) * (48 - 36 * z) + 12 * z ^ 2 * (1 + 2 * z) := by
      rw [add_mul]
      have h1 : (1 / 3 - z / 4) * (12 * (1 + 2 * z) * (48 - 36 * z)) =
          (4 - 3 * z) * (1 + 2 * z) * (48 - 36 * z) := by ring
      have h2 : z ^ 2 / (48 - 36 * z) * (12 * (1 + 2 * z) * (48 - 36 * z)) =
          12 * z ^ 2 * (1 + 2 * z) := by
        rw [show 12 * (1 + 2 * z) * (48 - 36 * z) = (48 - 36 * z) * (12 * (1 + 2 * z)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ h48_pos.ne']
        ring
      rw [h1, h2]
    rw [hlhs, hrhs] at hmul
    linarith
  by_contra hgt
  push Not at hgt
  have hquad_neg : 2 - 21 * z + 16 * z ^ 2 < 0 := by
    have hid : 2 - 21 * z + 16 * z ^ 2 =
        -(1 / 841 : ℝ) - (z - 3 / 29) * (21 - 16 * (z + 3 / 29)) := by ring
    have hprod_pos : 0 < (z - 3 / 29) * (21 - 16 * (z + 3 / 29)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  nlinarith

private lemma absorb_remainder_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsSparseHalvesExtremal G) (heven : Even (Fintype.card V)) (hpos : 0 < Fintype.card V)
    {γ z : ℝ} (hγ_eq : (G.edgeFinset.card : ℝ) = γ * (Fintype.card V : ℝ) ^ 2)
    {V₁ V₂ V₃ Z : Finset V}
    (hdisj12 : Disjoint V₁ V₂) (hdisj23 : Disjoint V₂ V₃) (hdisj31 : Disjoint V₃ V₁)
    (hdisj1Z : Disjoint V₁ Z) (hdisj2Z : Disjoint V₂ Z) (hdisj3Z : Disjoint V₃ Z)
    (hcover : V₁ ∪ V₂ ∪ V₃ ∪ Z = Finset.univ)
    (hI₁ : G.IsIndepSet (V₁ : Set V)) (hI₂ : G.IsIndepSet (V₂ : Set V))
    (hI₃ : G.IsIndepSet (V₃ : Set V))
    (h12 : Fintype.card V / 2 ≤ V₁.card + V₂.card)
    (h23 : Fintype.card V / 2 ≤ V₂.card + V₃.card)
    (h31 : Fintype.card V / 2 ≤ V₃.card + V₁.card)
    (hZ_eq : (Z.card : ℝ) = z * (Fintype.card V : ℝ))
    (hz_nn : 0 ≤ z) (hz_le : z ≤ 3 / 29)
    (hγ_upper : γ ≤ 1 / 3 - z / 4 + z ^ 2 / 36) :
    z = 0 := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hZ_r_le : (Z.card : ℝ) ≤ (3 / 29 : ℝ) * (n : ℝ) := by rw [hZ_eq]; nlinarith
  have hclaim3 : ∀ x ∈ Z,
      (G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ) ∨
        (G.degreeIn V₂ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ) ∨
        (G.degreeIn V₃ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ) := fun x _ ↦
    claim3_exists_small_degreeIn hG heven hpos hdisj12 hdisj23 hdisj31 hdisj1Z hdisj2Z
      hdisj3Z hcover hI₁ hI₂ hI₃ h12 h23 h31 hZ_r_le x
  let Z₁ : Finset V := Z.filter fun x ↦ (G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)
  let Z₂ : Finset V := Z.filter fun x ↦
    ¬ ((G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)) ∧
      (G.degreeIn V₂ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)
  let Z₃ : Finset V := Z.filter fun x ↦
    ¬ ((G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)) ∧
      ¬ ((G.degreeIn V₂ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ))
  have hZ1_sub : Z₁ ⊆ Z := Finset.filter_subset _ Z
  have hZ2_sub : Z₂ ⊆ Z := Finset.filter_subset _ Z
  have hZ3_sub : Z₃ ⊆ Z := Finset.filter_subset _ Z
  have hZ12 : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hZ23 : Disjoint Z₂ Z₃ := Finset.disjoint_left.mpr fun x h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  have hZ31 : Disjoint Z₃ Z₁ := Finset.disjoint_left.mpr fun x h3 h1 ↦
    (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h1).2
  have hZ_union : Z₁ ∪ Z₂ ∪ Z₃ = Z := by
    ext x
    simp only [Z₁, Z₂, Z₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h1 : (G.degreeIn V₁ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · by_cases h2 : (G.degreeIn V₂ x : ℝ) ≤ (2 / 17 : ℝ) * (n : ℝ)
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h1, h2⟩
  have hZ_card_sum : Z₁.card + Z₂.card + Z₃.card = Z.card := by
    have h12_3Z : Disjoint (Z₁ ∪ Z₂) Z₃ := Finset.disjoint_union_left.mpr ⟨hZ31.symm, hZ23⟩
    rw [← Finset.card_union_of_disjoint hZ12, ← Finset.card_union_of_disjoint h12_3Z, hZ_union]
  let A₁ : Finset V := V₁ ∪ Z₁
  let A₂ : Finset V := V₂ ∪ Z₂
  let A₃ : Finset V := V₃ ∪ Z₃
  have hA12 : Disjoint A₁ A₂ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj12, hdisj1Z.mono_right hZ2_sub⟩,
     Finset.disjoint_union_right.mpr ⟨(hdisj2Z.mono_right hZ1_sub).symm, hZ12⟩⟩
  have hA23 : Disjoint A₂ A₃ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj23, hdisj2Z.mono_right hZ3_sub⟩,
     Finset.disjoint_union_right.mpr ⟨(hdisj3Z.mono_right hZ2_sub).symm, hZ23⟩⟩
  have hA31 : Disjoint A₃ A₁ := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hdisj31, hdisj3Z.mono_right hZ1_sub⟩,
     Finset.disjoint_union_right.mpr ⟨(hdisj1Z.mono_right hZ3_sub).symm, hZ31⟩⟩
  have hAcover : A₁ ∪ A₂ ∪ A₃ = Finset.univ := by
    rw [← hcover, ← hZ_union]
    ext x
    simp only [A₁, A₂, A₃, Finset.mem_union]
    tauto
  have heA1 : (G.induce (A₁ : Set V)).edgeFinset.card =
      G.cutEdgeCount V₁ Z₁ + (G.induce (Z₁ : Set V)).edgeFinset.card := by
    rw [G.card_edgeFinset_induce_union (hdisj1Z.mono_right hZ1_sub),
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hI₁, zero_add]
  have heA2 : (G.induce (A₂ : Set V)).edgeFinset.card =
      G.cutEdgeCount V₂ Z₂ + (G.induce (Z₂ : Set V)).edgeFinset.card := by
    rw [G.card_edgeFinset_induce_union (hdisj2Z.mono_right hZ2_sub),
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hI₂, zero_add]
  have heA3 : (G.induce (A₃ : Set V)).edgeFinset.card =
      G.cutEdgeCount V₃ Z₃ + (G.induce (Z₃ : Set V)).edgeFinset.card := by
    rw [G.card_edgeFinset_induce_union (hdisj3Z.mono_right hZ3_sub),
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hI₃, zero_add]
  have hcutZ1 : (G.cutEdgeCount V₁ Z₁ : ℝ) ≤ (Z₁.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_right, Nat.cast_sum]
    calc ∑ x ∈ Z₁, (G.degreeIn V₁ x : ℝ)
        ≤ ∑ _x ∈ Z₁, ((2 / 17 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcutZ2 : (G.cutEdgeCount V₂ Z₂ : ℝ) ≤ (Z₂.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_right, Nat.cast_sum]
    calc ∑ x ∈ Z₂, (G.degreeIn V₂ x : ℝ)
        ≤ ∑ _x ∈ Z₂, ((2 / 17 : ℝ) * (n : ℝ)) :=
          Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcutZ3 : (G.cutEdgeCount V₃ Z₃ : ℝ) ≤ (Z₃.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_right, Nat.cast_sum]
    calc ∑ x ∈ Z₃, (G.degreeIn V₃ x : ℝ)
        ≤ ∑ _x ∈ Z₃, ((2 / 17 : ℝ) * (n : ℝ)) := Finset.sum_le_sum fun x hx ↦ by
          obtain ⟨hxZ, hnot1, hnot2⟩ := Finset.mem_filter.mp hx
          rcases hclaim3 x hxZ with h1 | h2 | h3
          · exact (hnot1 h1).elim
          · exact (hnot2 h2).elim
          · exact h3
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have heZ_parts : (G.induce (Z₁ : Set V)).edgeFinset.card +
      (G.induce (Z₂ : Set V)).edgeFinset.card +
      (G.induce (Z₃ : Set V)).edgeFinset.card ≤
      (G.induce (Z : Set V)).edgeFinset.card := by
    have h12_3Z : Disjoint (Z₁ ∪ Z₂) Z₃ := Finset.disjoint_union_left.mpr ⟨hZ31.symm, hZ23⟩
    rw [← hZ_union, G.card_edgeFinset_induce_union h12_3Z, G.card_edgeFinset_induce_union hZ12]
    omega
  have hturZ : ((G.induce (Z : Set V)).edgeFinset.card : ℝ) ≤ (Z.card : ℝ) ^ 2 / 3 :=
    hG.cliqueFree.card_edgeFinset_induce_le_sq_div_three_real Z
  set ω : ℝ := (((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (A₃ : Set V)).edgeFinset.card : ℝ)) / (n : ℝ) ^ 2 with hω_def
  have hω_eq : ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ) +
      ((G.induce (A₃ : Set V)).edgeFinset.card : ℝ) = ω * (n : ℝ) ^ 2 := by
    rw [hω_def]; exact (div_mul_cancel₀ _ hn2_pos.ne').symm
  have hω_le_quad : ω ≤ (2 / 17 : ℝ) * z + z ^ 2 / 3 := by
    have hZ_sum_r : (Z₁.card : ℝ) + (Z₂.card : ℝ) + (Z₃.card : ℝ) = z * (n : ℝ) := by
      rw [← hZ_eq]; exact_mod_cast hZ_card_sum
    have heZ_r : ((G.induce (Z₁ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (Z₂ : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (Z₃ : Set V)).edgeFinset.card : ℝ) ≤ (z * (n : ℝ)) ^ 2 / 3 := by
      have hcast : ((G.induce (Z₁ : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (Z₂ : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (Z₃ : Set V)).edgeFinset.card : ℝ) ≤
          ((G.induce (Z : Set V)).edgeFinset.card : ℝ) := by exact_mod_cast heZ_parts
      rw [hZ_eq] at hturZ
      linarith
    have hnum : ω * (n : ℝ) ^ 2 ≤ ((2 / 17 : ℝ) * z + z ^ 2 / 3) * (n : ℝ) ^ 2 := by
      rw [← hω_eq]
      have h1 : ((G.induce (A₁ : Set V)).edgeFinset.card : ℝ) =
          (G.cutEdgeCount V₁ Z₁ : ℝ) + ((G.induce (Z₁ : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast heA1
      have h2 : ((G.induce (A₂ : Set V)).edgeFinset.card : ℝ) =
          (G.cutEdgeCount V₂ Z₂ : ℝ) + ((G.induce (Z₂ : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast heA2
      have h3 : ((G.induce (A₃ : Set V)).edgeFinset.card : ℝ) =
          (G.cutEdgeCount V₃ Z₃ : ℝ) + ((G.induce (Z₃ : Set V)).edgeFinset.card : ℝ) := by
        exact_mod_cast heA3
      have hcut_tot : (G.cutEdgeCount V₁ Z₁ : ℝ) + (G.cutEdgeCount V₂ Z₂ : ℝ) +
          (G.cutEdgeCount V₃ Z₃ : ℝ) ≤ (2 / 17 : ℝ) * z * (n : ℝ) ^ 2 := by
        have hadd : (Z₁.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) +
            (Z₂.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) +
            (Z₃.card : ℝ) * ((2 / 17 : ℝ) * (n : ℝ)) =
            ((Z₁.card : ℝ) + (Z₂.card : ℝ) + (Z₃.card : ℝ)) * ((2 / 17 : ℝ) * (n : ℝ)) := by ring
        rw [hZ_sum_r] at hadd
        linarith
      linarith
    exact le_of_mul_le_mul_right hnum hn2_pos
  have hω_le_lin : ω ≤ (7 / 46 : ℝ) * z := by nlinarith
  have hω_le_60 : ω ≤ 1 / 60 := by linarith
  have hγ_almost : 1 / 3 - (29 / 18 : ℝ) * ω ≤ γ := by
    have h := hG.card_edgeFinset_ge_of_almost_indep_partition heven hA12 hA23 hA31 hAcover
      hω_eq hω_le_60
    rw [hγ_eq] at h
    exact le_of_mul_le_mul_right h hn2_pos
  have hprod_le : z * (4 / 23 - z) ≤ 0 := by linarith
  rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
  · exact hz0.symm
  · exfalso
    have : 0 < z * (4 / 23 - z) := mul_pos hz_pos (by linarith)
    linarith

end Helpers

/-! ### 2. Classification of Even-Order Sparse-Halves Extremal Graphs -/

section EvenOrderClassification

variable {V : Type*} [Fintype V]

/-- **Classification of even-order sparse-halves extremal graphs.** If `G` is a sparse-halves
extremal graph on an even number of vertices, then `3 ∣ Fintype.card V` and `G` is isomorphic to
the tripartite Turán graph `turanGraph (Fintype.card V) 3`. -/
theorem IsSparseHalvesExtremal.three_dvd_card_and_nonempty_iso_turanGraph_of_even
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSparseHalvesExtremal G)
    (heven : Even (Fintype.card V)) :
    3 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3) := by
  classical
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · refine ⟨hn0 ▸ dvd_zero 3, ⟨?_⟩⟩
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    let e : V ≃ Fin n := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    exact ⟨e, fun {a} ↦ hemp.elim a⟩
  · have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_r_pos
    set γ : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 with hγ_def
    have hγ_eq : (G.edgeFinset.card : ℝ) = γ * (n : ℝ) ^ 2 := by
      rw [hγ_def]; exact (div_mul_cancel₀ _ hn2_pos.ne').symm
    have hγ_lo : (7 / 24 : ℝ) ≤ γ := by
      have h := hG.card_edgeFinset_ge_seven_div_24 heven
      rw [hγ_eq] at h; nlinarith
    have hγ_hi : γ ≤ 1 / 3 := by
      have h := hG.card_edgeFinset_le_sq_div_three
      rw [hγ_eq] at h; nlinarith
    -- Step 1: Choose three pairwise disjoint independent sets maximizing `|V₁| + |V₂| + |V₃|`.
    obtain ⟨V₁, V₂, V₃, hdisj12, hdisj23, hdisj31, hI₁, hI₂, hI₃, hmax⟩ :=
      exists_max_three_disjoint_isIndepSet G
    let Z : Finset V := (V₁ ∪ V₂ ∪ V₃)ᶜ
    have h12_3 : Disjoint (V₁ ∪ V₂) V₃ := Finset.disjoint_union_left.mpr ⟨hdisj31.symm, hdisj23⟩
    have h123_Z : Disjoint (V₁ ∪ V₂ ∪ V₃) Z := disjoint_compl_right
    have hdisj1Z : Disjoint V₁ Z :=
      h123_Z.mono_left (Finset.subset_union_left.trans Finset.subset_union_left)
    have hdisj2Z : Disjoint V₂ Z :=
      h123_Z.mono_left (Finset.subset_union_right.trans Finset.subset_union_left)
    have hdisj3Z : Disjoint V₃ Z := h123_Z.mono_left Finset.subset_union_right
    have hcover : V₁ ∪ V₂ ∪ V₃ ∪ Z = Finset.univ := Finset.union_compl _
    have hsum_nat : V₁.card + V₂.card + V₃.card + Z.card = n := by
      have hcard := congrArg Finset.card hcover
      rw [Finset.card_union_of_disjoint h123_Z, Finset.card_union_of_disjoint h12_3,
        Finset.card_union_of_disjoint hdisj12, Finset.card_univ] at hcard
      exact hcard
    have hsum_ge : (n : ℝ) / (3 * (1 - 2 * γ)) ≤ ((V₁.card + V₂.card + V₃.card : ℕ) : ℝ) := by
      obtain ⟨W₁, W₂, W₃, w12, w23, w31, wI1, wI2, wI3, hW⟩ :=
        hG.exists_three_disjoint_isIndepSet_sum_ge heven hγ_eq
      exact hW.trans (Nat.cast_le.mpr (hmax W₁ W₂ W₃ w12 w23 w31 wI1 wI2 wI3))
    set z : ℝ := (Z.card : ℝ) / (n : ℝ) with hz_def
    have hZ_eq : (Z.card : ℝ) = z * (n : ℝ) := by
      rw [hz_def]; exact (div_mul_cancel₀ _ hn_r_pos.ne').symm
    have hz_nn : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hn_r_pos.le
    have hz_le_fifth : z ≤ 1 / 5 := by
      have h1 : (n : ℝ) / (3 * (1 - 2 * γ)) ≤ (1 - z) * (n : ℝ) := by
        have hcast : ((V₁.card + V₂.card + V₃.card : ℕ) : ℝ) + (Z.card : ℝ) = (n : ℝ) := by
          exact_mod_cast hsum_nat
        rw [hZ_eq] at hcast; linarith
      have h2 : (1 / (3 * (1 - 2 * γ))) * (n : ℝ) ≤ (1 - z) * (n : ℝ) := by
        have : (1 / (3 * (1 - 2 * γ))) * (n : ℝ) = (n : ℝ) / (3 * (1 - 2 * γ)) := by ring
        linarith
      have h3 : 1 / (3 * (1 - 2 * γ)) ≤ 1 - z := le_of_mul_le_mul_right h2 hn_r_pos
      have h45 : (4 / 5 : ℝ) ≤ 1 / (3 * (1 - 2 * γ)) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (1 - 2 * γ))]
        linarith
      linarith
    -- Step 2: Claim 1 (`|Vᵢ| + |Vⱼ| ≥ n / 2` for all distinct `i, j`).
    have hclaim1 : n / 2 ≤ V₁.card + V₂.card ∧ n / 2 ≤ V₂.card + V₃.card ∧
        n / 2 ≤ V₃.card + V₁.card := by
      by_cases h12 : n / 2 ≤ V₁.card + V₂.card
      · by_cases h23 : n / 2 ≤ V₂.card + V₃.card
        · by_cases h31 : n / 2 ≤ V₃.card + V₁.card
          · exact ⟨h12, h23, h31⟩
          · push Not at h31
            exact (claim1_one_exception_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
              hdisj23 hdisj12 hI₂ hI₃ hI₁ (by rw [show V₂.card + V₃.card + V₁.card =
                V₁.card + V₂.card + V₃.card by omega]; exact hsum_ge)
              h23 (by omega) h31).elim
        · push Not at h23
          by_cases h31 : n / 2 ≤ V₃.card + V₁.card
          · exact (claim1_one_exception_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
              hdisj12 hdisj31 hI₁ hI₂ hI₃ hsum_ge h12 (by omega) h23).elim
          · push Not at h31
            exact (claim1_two_exceptions_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
              hdisj12 hI₁ hI₂ (by rw [show V₃.card + V₁.card + V₂.card =
                V₁.card + V₂.card + V₃.card by omega]; exact hsum_ge)
              h31 (by omega)).elim
      · push Not at h12
        by_cases h23 : n / 2 ≤ V₂.card + V₃.card
        · by_cases h31 : n / 2 ≤ V₃.card + V₁.card
          · exact (claim1_one_exception_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
              hdisj31 hdisj23 hI₃ hI₁ hI₂ (by rw [show V₃.card + V₁.card + V₂.card =
                V₁.card + V₂.card + V₃.card by omega]; exact hsum_ge)
              h31 (by omega) h12).elim
          · push Not at h31
            exact (claim1_two_exceptions_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
              hdisj23 hI₂ hI₃ hsum_ge h12 (by omega)).elim
        · push Not at h23
          exact (claim1_two_exceptions_false hG heven hn_pos hγ_eq hγ_lo hγ_hi
            hdisj31.symm hI₁ hI₃ (by rw [show V₂.card + V₁.card + V₃.card =
              V₁.card + V₂.card + V₃.card by omega]; exact hsum_ge)
            (by omega) h23).elim
    obtain ⟨h12, h23, h31⟩ := hclaim1
    -- Step 3: Partition edge lower bound `(1 + z + z²) / (3 * (1 + 2 * z)) ≤ γ`.
    have hγ_lower_z : (1 + z + z ^ 2) / (3 * (1 + 2 * z)) ≤ γ := by
      have hpart := hG.card_edgeFinset_ge_of_three_indep_partition heven hdisj12 hdisj23 hdisj31
        hdisj1Z hdisj2Z hdisj3Z hcover hI₁ hI₂ hI₃ h12 h23 h31
      rw [hγ_eq, hZ_eq] at hpart
      have hrew : (n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) * (z * (n : ℝ)) + (z * (n : ℝ)) ^ 2) /
            (3 * ((n : ℝ) + 2 * (z * (n : ℝ)))) =
          ((1 + z + z ^ 2) / (3 * (1 + 2 * z))) * (n : ℝ) ^ 2 := by
        have hnum : (n : ℝ) * ((n : ℝ) ^ 2 + (n : ℝ) * (z * (n : ℝ)) + (z * (n : ℝ)) ^ 2) =
            (1 + z + z ^ 2) * (n : ℝ) ^ 2 * (n : ℝ) := by ring
        have hden : 3 * ((n : ℝ) + 2 * (z * (n : ℝ))) = (3 * (1 + 2 * z)) * (n : ℝ) := by ring
        rw [hnum, hden, mul_div_mul_right _ _ hn_r_pos.ne', div_mul_eq_mul_div]
      rw [hrew] at hpart
      exact le_of_mul_le_mul_right hpart hn2_pos
    -- Step 4: Claim 2 degree bounds, upper bound on `γ`, and `z ≤ 3 / 29`.
    have hdeg1 : ∀ x ∈ V₁, (G.degree x : ℝ) ≤ (n : ℝ) / 3 +
        (5 * ((V₂.card + V₃.card : ℕ) : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₂.card + V₃.card : ℕ) : ℝ)) := fun x hx ↦
      claim2_degree_le hG heven hn_pos hI₁ hmax h23 hx
    have hdeg2 : ∀ x ∈ V₂, (G.degree x : ℝ) ≤ (n : ℝ) / 3 +
        (5 * ((V₃.card + V₁.card : ℕ) : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₃.card + V₁.card : ℕ) : ℝ)) := fun x hx ↦
      claim2_degree_le hG heven hn_pos hI₂
        (fun W₁ W₂ W₃ w12 w23 w31 wI1 wI2 wI3 ↦ by
          have := hmax W₃ W₁ W₂ w31 w12 w23 wI3 wI1 wI2; omega) h31 hx
    have hdeg3 : ∀ x ∈ V₃, (G.degree x : ℝ) ≤ (n : ℝ) / 3 +
        (5 * ((V₁.card + V₂.card : ℕ) : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₁.card + V₂.card : ℕ) : ℝ)) := fun x hx ↦
      claim2_degree_le hG heven hn_pos hI₃
        (fun W₁ W₂ W₃ w12 w23 w31 wI1 wI2 wI3 ↦ by
          have := hmax W₂ W₃ W₁ w23 w31 w12 wI2 wI3 wI1; omega) h12 hx
    have hsum_deg_eq : 2 * γ * (n : ℝ) ^ 2 =
        (∑ x ∈ V₁, (G.degree x : ℝ)) + (∑ x ∈ V₂, (G.degree x : ℝ)) +
          (∑ x ∈ V₃, (G.degree x : ℝ)) + (∑ x ∈ Z, (G.degree x : ℝ)) := by
      have hhand : (∑ x : V, (G.degree x : ℝ)) = 2 * γ * (n : ℝ) ^ 2 := by
        have h : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [h, hγ_eq]; ring
      rw [← hhand, ← hcover, Finset.sum_union h123_Z, Finset.sum_union h12_3,
        Finset.sum_union hdisj12]
    have hsum1 : ∑ x ∈ V₁, (G.degree x : ℝ) ≤ (V₁.card : ℝ) * ((n : ℝ) / 3 +
        5 * ((V₂.card : ℝ) + (V₃.card : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₂.card : ℝ) + (V₃.card : ℝ)))) := by
      calc ∑ x ∈ V₁, (G.degree x : ℝ)
          ≤ ∑ _x ∈ V₁, ((n : ℝ) / 3 + 5 * ((V₂.card : ℝ) + (V₃.card : ℝ)) / 8 -
              (n : ℝ) ^ 2 / (18 * ((V₂.card : ℝ) + (V₃.card : ℝ)))) :=
            Finset.sum_le_sum fun x hx ↦ by simpa only [Nat.cast_add] using hdeg1 x hx
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ x ∈ V₂, (G.degree x : ℝ) ≤ (V₂.card : ℝ) * ((n : ℝ) / 3 +
        5 * ((V₃.card : ℝ) + (V₁.card : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₃.card : ℝ) + (V₁.card : ℝ)))) := by
      calc ∑ x ∈ V₂, (G.degree x : ℝ)
          ≤ ∑ _x ∈ V₂, ((n : ℝ) / 3 + 5 * ((V₃.card : ℝ) + (V₁.card : ℝ)) / 8 -
              (n : ℝ) ^ 2 / (18 * ((V₃.card : ℝ) + (V₁.card : ℝ)))) :=
            Finset.sum_le_sum fun x hx ↦ by simpa only [Nat.cast_add] using hdeg2 x hx
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum3 : ∑ x ∈ V₃, (G.degree x : ℝ) ≤ (V₃.card : ℝ) * ((n : ℝ) / 3 +
        5 * ((V₁.card : ℝ) + (V₂.card : ℝ)) / 8 -
        (n : ℝ) ^ 2 / (18 * ((V₁.card : ℝ) + (V₂.card : ℝ)))) := by
      calc ∑ x ∈ V₃, (G.degree x : ℝ)
          ≤ ∑ _x ∈ V₃, ((n : ℝ) / 3 + 5 * ((V₁.card : ℝ) + (V₂.card : ℝ)) / 8 -
              (n : ℝ) ^ 2 / (18 * ((V₁.card : ℝ) + (V₂.card : ℝ)))) :=
            Finset.sum_le_sum fun x hx ↦ by simpa only [Nat.cast_add] using hdeg3 x hx
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsumZ : ∑ x ∈ Z, (G.degree x : ℝ) ≤
        (z * (n : ℝ)) * (((3 / 2 : ℝ) * γ + 1 / 6) * (n : ℝ)) := by
      rw [← hZ_eq]
      calc ∑ x ∈ Z, (G.degree x : ℝ)
          ≤ ∑ _x ∈ Z, (((3 / 2 : ℝ) * γ + 1 / 6) * (n : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hG.degree_le_three_halves_gamma_add_sixth heven hγ_eq x
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have habc_sum : (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) = (1 - z) * (n : ℝ) := by
      have hcast : (V₁.card : ℝ) + (V₂.card : ℝ) + (V₃.card : ℝ) + (Z.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_nat
      rw [hZ_eq] at hcast; linarith
    have hbc_pos : 0 < (V₂.card : ℝ) + (V₃.card : ℝ) := by
      have h : (n : ℝ) / 2 ≤ (V₂.card : ℝ) + (V₃.card : ℝ) := by
        rw [← cast_div_two_of_even heven]; exact_mod_cast h23
      linarith
    have hca_pos : 0 < (V₃.card : ℝ) + (V₁.card : ℝ) := by
      have h : (n : ℝ) / 2 ≤ (V₃.card : ℝ) + (V₁.card : ℝ) := by
        rw [← cast_div_two_of_even heven]; exact_mod_cast h31
      linarith
    have hab_pos : 0 < (V₁.card : ℝ) + (V₂.card : ℝ) := by
      have h : (n : ℝ) / 2 ≤ (V₁.card : ℝ) + (V₂.card : ℝ) := by
        rw [← cast_div_two_of_even heven]; exact_mod_cast h12
      linarith
    obtain ⟨hγ_upper_36, hz_le_329⟩ := gamma_upper_and_z_le_three_div_29
      hn_r_pos hz_nn hz_le_fifth habc_sum hbc_pos hca_pos hab_pos hγ_lower_z (by linarith)
    -- Step 5: Absorb `Z` into an almost-independent tripartition to force `z = 0` and `γ ≥ 1 / 3`.
    have hz_zero : z = 0 := absorb_remainder_eq_zero hG heven hn_pos hγ_eq hdisj12 hdisj23
      hdisj31 hdisj1Z hdisj2Z hdisj3Z hcover hI₁ hI₂ hI₃ h12 h23 h31 hZ_eq hz_nn hz_le_329
      hγ_upper_36
    have hγ_ge_third : (1 / 3 : ℝ) ≤ γ := by
      rw [hz_zero] at hγ_lower_z
      norm_num at hγ_lower_z
      exact hγ_lower_z
    -- Step 6: Conclude `3 ∣ n` and `G ≃g turanGraph n 3` via Turán's theorem.
    have hG_ge : (n : ℝ) ^ 2 / 3 ≤ (G.edgeFinset.card : ℝ) := by
      rw [hγ_eq]; nlinarith
    have hG_le_tur : G.edgeFinset.card ≤ turanNumber n 3 := hG.cliqueFree.card_edgeFinset_le
    have htur_le : ((turanGraph n 3).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 3 := by
      have h := card_edgeFinset_turanGraph_le_real n 3 (by norm_num)
      have hrew : (1 - 1 / ((3 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) ^ 2 / 3 := by norm_num
      linarith
    have hG_le_tur_r : (G.edgeFinset.card : ℝ) ≤ ((turanGraph n 3).edgeFinset.card : ℝ) :=
      Nat.cast_le.mpr hG_le_tur
    have htur_eq : ((turanGraph n 3).edgeFinset.card : ℝ) =
        (1 - 1 / ((3 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
      have hrew : (1 - 1 / ((3 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) = (n : ℝ) ^ 2 / 3 := by norm_num
      linarith
    have h3dvd : 3 ∣ n := (card_edgeFinset_turanGraph_eq_iff_dvd n 3 (by norm_num)).mp htur_eq
    have hG_eq_tur : G.edgeFinset.card = turanNumber n 3 := by
      have hcast : (G.edgeFinset.card : ℝ) = ((turanGraph n 3).edgeFinset.card : ℝ) := by linarith
      exact Nat.cast_injective (R := ℝ) hcast
    have hmax_tur : G.IsTuranMaximal 3 := by
      refine ⟨hG.cliqueFree, fun H _ hHcf ↦ ?_⟩
      rw [hG_eq_tur]
      exact hHcf.card_edgeFinset_le
    exact ⟨h3dvd, hmax_tur.nonempty_iso_turanGraph⟩

end EvenOrderClassification

/-! ### 3. Main Sparse Halves Theorem and Full Characterization -/

section MainTheorems

variable {V : Type*} [Fintype V]

/-- **Sparse halves main theorem.** If every `⌊|V| / 2⌋`-element vertex subset of a finite simple
graph `G` induces at least `|V|² / 18` edges, then either `G` contains a `K₄` or `6 ∣ |V|` and `G`
is isomorphic to the tripartite Turán graph `turanGraph |V| 3`. -/
theorem sparse_halves_main (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdense : ∀ X : Finset V, X.card = Fintype.card V / 2 →
      (Fintype.card V : ℝ) ^ 2 / 18 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    ¬ G.CliqueFree 4 ∨
      (6 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3)) :=
  sparse_halves_main_of_even
    (fun _ _ hH heven ↦ hH.three_dvd_card_and_nonempty_iso_turanGraph_of_even heven) G hdense

/-- **Full characterization of sparse-halves extremal graphs.** A finite simple graph `G` is
sparse-halves extremal if and only if `6 ∣ Fintype.card V` and `G` is isomorphic to
`turanGraph (Fintype.card V) 3`. -/
theorem isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    IsSparseHalvesExtremal G ↔
      6 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3) := by
  constructor
  · intro hG
    rcases sparse_halves_main G (fun X hX ↦ hG.card_edgeFinset_induce_ge hX) with hnot | hres
    · exact (hnot hG.cliqueFree).elim
    · exact hres
  · rintro ⟨⟨k, hk⟩, ⟨e⟩⟩
    have htur : IsSparseHalvesExtremal (turanGraph (6 * k) 3) :=
      isSparseHalvesExtremal_turanGraph_six_mul k
    let φ : turanGraph (Fintype.card V) 3 ≃g turanGraph (6 * k) 3 :=
      { toEquiv := finCongr hk
        map_rel_iff' := by
          intro a b
          simp only [turanGraph_adj, finCongr_apply, Fin.val_cast] }
    exact (isSparseHalvesExtremal_iff_of_iso (e.trans φ)).mpr htur

/-- **Strict sparse halves theorem outside the extremal graphs.** Every `K₄`-free finite graph `G`
that is not isomorphic to `turanGraph |V| 3` with `6 ∣ |V|` contains a vertex subset of size
`⌊|V| / 2⌋` inducing strictly fewer than `|V|² / 18` edges. -/
theorem exists_half_card_edgeFinset_lt_of_not_turan {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (hnot : ¬ (6 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3))) :
    ∃ X : Finset V, X.card = Fintype.card V / 2 ∧
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) < (Fintype.card V : ℝ) ^ 2 / 18 := by
  by_contra hall
  push Not at hall
  rcases sparse_halves_main G hall with hcf | htur
  · exact hcf hG
  · exact hnot htur

private lemma exists_half_card_edgeFinset_eq_turanGraph_six_mul (k : ℕ) :
    ∃ X : Finset (Fin (6 * k)), X.card = (6 * k) / 2 ∧
      ((turanGraph (6 * k) 3).induce (X : Set (Fin (6 * k)))).edgeFinset.card = 2 * k ^ 2 := by
  classical
  let A : Finset (Fin (6 * k)) := (Finset.univ : Finset (Fin (2 * k))).image
    fun i ↦ ⟨3 * i.1, by omega⟩
  let B : Finset (Fin (6 * k)) := (Finset.univ : Finset (Fin k)).image
    fun j ↦ ⟨3 * j.1 + 1, by omega⟩
  have hA_card : A.card = 2 * k := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro i₁ i₂ h
      have hv : 3 * i₁.1 = 3 * i₂.1 := congrArg Fin.val h
      exact Fin.ext (by omega)
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_fin]
    · intro j₁ j₂ h
      have hv : 3 * j₁.1 + 1 = 3 * j₂.1 + 1 := congrArg Fin.val h
      exact Fin.ext (by omega)
  have hA_mod : ∀ u ∈ A, u.1 % 3 = 0 := fun u hu ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    dsimp; omega
  have hB_mod : ∀ v ∈ B, v.1 % 3 = 1 := fun v hv ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    dsimp; omega
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦ by
    have h0 := hA_mod u huA
    have h1 := hB_mod u huB
    omega
  have hIA : (turanGraph (6 * k) 3).IsIndepSet (A : Set (Fin (6 * k))) := fun u hu v hv _ hadj ↦ by
    rw [turanGraph_adj] at hadj
    exact hadj ((hA_mod u (Finset.mem_coe.mp hu)).trans (hA_mod v (Finset.mem_coe.mp hv)).symm)
  have hIB : (turanGraph (6 * k) 3).IsIndepSet (B : Set (Fin (6 * k))) := fun u hu v hv _ hadj ↦ by
    rw [turanGraph_adj] at hadj
    exact hadj ((hB_mod u (Finset.mem_coe.mp hu)).trans (hB_mod v (Finset.mem_coe.mp hv)).symm)
  refine ⟨A ∪ B, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]; omega
  · rw [(turanGraph (6 * k) 3).card_edgeFinset_induce_union_of_isIndepSet hdisj hIA hIB,
      (turanGraph (6 * k) 3).cutEdgeCount_eq_sum_degreeIn_left]
    have hdeg : ∀ u ∈ A, (turanGraph (6 * k) 3).degreeIn B u = B.card := fun u hu ↦ by
      rw [(turanGraph (6 * k) 3).degreeIn_def, (turanGraph (6 * k) 3).neighborFinsetIn_def]
      have hfilt : B.filter ((turanGraph (6 * k) 3).Adj u) = B := by
        refine Finset.filter_true_of_mem fun v hv ↦ ?_
        rw [turanGraph_adj]
        have h0 := hA_mod u hu
        have h1 := hB_mod v hv
        omega
      rw [hfilt]
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, hA_card, hB_card]
    ring

/-- **Sparse halves conjecture for `K₄`-free graphs.** Every `K₄`-free finite simple graph `G`
contains a vertex subset `X` of size `⌊|V| / 2⌋` inducing at most `|V|² / 18` edges. -/
theorem exists_half_card_edgeFinset_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) :
    ∃ X : Finset V, X.card = Fintype.card V / 2 ∧
      ((G.induce (X : Set V)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 18 := by
  by_cases htur : 6 ∣ Fintype.card V ∧ Nonempty (G ≃g turanGraph (Fintype.card V) 3)
  · obtain ⟨⟨k, hk⟩, ⟨e⟩⟩ := htur
    obtain ⟨Y, hYcard, hYedges⟩ := exists_half_card_edgeFinset_eq_turanGraph_six_mul k
    let φ : G ≃g turanGraph (6 * k) 3 := e.trans
      { toEquiv := finCongr hk
        map_rel_iff' := by
          intro a b
          simp only [turanGraph_adj, finCongr_apply, Fin.val_cast] }
    let X : Finset V := Y.map φ.symm.toEquiv.toEmbedding
    refine ⟨X, ?_, ?_⟩
    · rw [Finset.card_map, hYcard, hk]
    · let f : G.induce (X : Set V) ≃g (turanGraph (6 * k) 3).induce (Y : Set (Fin (6 * k))) :=
        { toFun := fun v ↦ ⟨φ v.1, by
            obtain ⟨y, hyY, hyEq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.2)
            have : φ v.1 = y := by rw [← hyEq]; exact φ.apply_symm_apply y
            exact this ▸ Finset.mem_coe.mpr hyY⟩
          invFun := fun y ↦ ⟨φ.symm y.1, Finset.mem_coe.mpr
            (Finset.mem_map.mpr ⟨y.1, Finset.mem_coe.mp y.2, rfl⟩)⟩
          left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
          right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
          map_rel_iff' := fun {u v} ↦ φ.map_rel_iff }
      rw [f.card_edgeFinset_eq, hYedges, hk]
      push_cast
      linarith
  · obtain ⟨X, hXcard, hXlt⟩ := exists_half_card_edgeFinset_lt_of_not_turan hG htur
    exact ⟨X, hXcard, hXlt.le⟩

end MainTheorems

end Papers.arxiv_2108_07297
