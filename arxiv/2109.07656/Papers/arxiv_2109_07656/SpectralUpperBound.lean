module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.SpectralFamily

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perron Variation Bound and Strict Spectral Upper Bound on $\mathcal{A}_2(n, k, \delta)$

This module establishes the Perron-vector variation bound across $Y \cup Z$ and the strict
signless Laplacian spectral upper bound $q(G) < 2(n - \delta + k - 3)$ for graphs in the
boundary deletion family $\mathcal{A}_2(n, k, \delta)$ from Zhang, Feng, Liu, and Zhang
("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`).

We analyze the two cases $Y_1 = \emptyset$ and $Y_1 \neq \emptyset$ for an extremal graph in
$\mathcal{A}_2(n, k, \delta)$ to bound $1 - x_j$ for every $j \in Y \cup Z$, deduce the
supremum-minus-infimum inequality $\max_{i \in V(G)} x_i - \min_{j \in Y \cup Z} x_j$, and
combine the resulting lower bound on $Y \cup Z$ entries with the $X$-entry bound and the
quadratic-form comparison against $K_{n - \delta + k - 2} \cup \overline{K_{\delta - k + 2}}$.
All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Coordinatewise and max-min Perron variation bounds on $Y \cup Z$ -/

section PerronVariationBound

private lemma mem_inFamilyA2_of_mem_validEdgesA2 {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ) :
    InFamilyA2 n k δ ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) := by
  rw [inFamilyA2_def]
  exact ⟨E', hE', ⟨SimpleGraph.Iso.refl⟩⟩

private lemma signlessLapSpectralRadius_sub_add_one_pos {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E' ∈ validEdgesA2 n k δ) :
    0 < ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius - (n : ℝ) + 1 := by
  have hq := add_one_lt_signlessLapSpectralRadius_of_inFamilyA2 hk hkδ hn
    (mem_inFamilyA2_of_mem_validEdgesA2 hE')
  linarith

private lemma four_mul_delThreshold_add_one_le_real {k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) :
    4 * ((delThreshold k δ + 1 : ℕ) : ℝ) ≤ ((δ : ℝ) - k + 2) * (k - 1) + 4 := by
  have hnat := four_mul_delThreshold_le k δ
  have hcast : (4 : ℝ) * (delThreshold k δ : ℝ) ≤
      ((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have ha : ((δ - k + 2 : ℕ) : ℝ) = (δ : ℝ) - k + 2 := by
    have : δ - k + 2 = (δ - k) + 2 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; ring
  have hb : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [ha, hb] at hcast
  push_cast
  linarith

/-- Case $Y_1 = \emptyset$: for an extremal deletion set `E'` in $\mathcal{A}_2(n, k, \delta)$
and max-one Perron vector `x`, every `j ∈ vertYZ n k δ` satisfies the strict variation bound. -/
private lemma one_sub_lt_of_partY1_eq_empty {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    (hY1 : partY1 n k δ E' = ∅) {j : ExtVert n k δ} (hj : j ∈ vertYZ n k δ) :
    1 - x j < (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius - n + 1)) := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hE' := hMax.mem_validEdgesA2
  obtain ⟨_, hcard⟩ := mem_validEdgesA2_iff.mp hE'
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hq_pos : 0 < G.signlessLapSpectralRadius - (n : ℝ) + 1 :=
    signlessLapSpectralRadius_sub_add_one_pos hk hkδ hn hE'
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkδR : (k : ℝ) ≤ δ := by exact_mod_cast hkδ
  have hnum_pos : 0 < ((δ : ℝ) - k + 2) * (k + 3) + 4 := by nlinarith
  have hrhs_pos : 0 < (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (G.signlessLapSpectralRadius - n + 1)) :=
    div_pos hnum_pos (by linarith)
  obtain ⟨i, hi⟩ := partZ1_nonempty hk hkδ hn hcard.le
  have hxi : x i = 1 := eq_one_of_mem_partZ1_of_partY1_eq_empty hk hkδ hn hMax hx hY1 hi
  obtain ⟨hiZ, hdegi⟩ := mem_partZ1_iff.mp hi
  have hdegiR : (G.degree i : ℝ) = (n : ℝ) - δ + k - 3 := by
    rw [hdegi]
    have h1 : n - δ + k - 3 = (n + k) - (δ + 3) := by omega
    rw [h1, Nat.cast_sub (by omega)]
    push_cast; ring
  suffices hcase : j ∈ partZ1 n k δ E' ∨
      (G.Adj i j ∧ G.degree i ≤ (extGraphA n k δ).degree j ∧
        (G.neighborFinset i).erase j ⊆ (extGraphA n k δ).neighborFinset j) by
    rcases hcase with hjZ1 | ⟨hij, hdeg_ij, hnb_sub⟩
    · have hxj : x j = 1 := eq_one_of_mem_partZ1_of_partY1_eq_empty hk hkδ hn hMax hx hY1 hjZ1
      linarith
    · have hdiff := adj_eigenvector_diff_identity G hx.mulVec_eq hij
      have hsub_nonneg : 0 ≤ ∑ l ∈ (G.neighborFinset j).erase i \ G.neighborFinset i, x l :=
        Finset.sum_nonneg fun l _ ↦ (hx.pos l).le
      have hdeg_drop : G.degree i ≤ G.degree j + E'.card :=
        hdeg_ij.trans (degree_le_degree_deleteEdges_add_card (extGraphA n k δ) E' j)
      have hdeg_diff_le : (G.degree i : ℝ) - (G.degree j : ℝ) ≤ (E'.card : ℝ) := by
        have hcast : (G.degree i : ℝ) ≤ (G.degree j : ℝ) + (E'.card : ℝ) := by
          exact_mod_cast hdeg_drop
        linarith
      have hterm1 : ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j ≤ (E'.card : ℝ) := by
        by_cases hsign : (G.degree i : ℝ) - (G.degree j : ℝ) ≤ 0
        · have h1 : ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hsign (hx.pos j).le
          exact h1.trans (Nat.cast_nonneg _)
        · push Not at hsign
          calc ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j
              ≤ ((G.degree i : ℝ) - (G.degree j : ℝ)) * 1 :=
                mul_le_mul_of_nonneg_left (hx.le_one j) hsign.le
            _ ≤ (E'.card : ℝ) := by linarith
      have hsdiff_sub : (G.neighborFinset i).erase j \ G.neighborFinset j ⊆
          (extGraphA n k δ).neighborFinset j \ G.neighborFinset j :=
        Finset.sdiff_subset_sdiff hnb_sub Finset.Subset.rfl
      have hsdiff_card :
          ((G.neighborFinset i).erase j \ G.neighborFinset j).card ≤ E'.card :=
        (Finset.card_le_card hsdiff_sub).trans (card_sdiff_neighborFinset_deleteEdges_le E' j)
      have hterm2 :
          (∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w) ≤ (E'.card : ℝ) := by
        calc ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w
            ≤ ∑ _w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, (1 : ℝ) :=
              Finset.sum_le_sum fun w _ ↦ hx.le_one w
          _ = (((G.neighborFinset i).erase j \ G.neighborFinset j).card : ℝ) := by simp
          _ ≤ (E'.card : ℝ) := by exact_mod_cast hsdiff_card
      have hlhs_le : (G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1) * (1 - x j) ≤
          2 * (E'.card : ℝ) := by
        rw [hxi] at hdiff
        linarith
      have hcardR : (E'.card : ℝ) = ((delThreshold k δ + 1 : ℕ) : ℝ) := by rw [hcard]
      have h4 := four_mul_delThreshold_add_one_le_real hk hkδ
      have h2E_lt : 4 * (E'.card : ℝ) < ((δ : ℝ) - k + 2) * (k + 3) + 4 := by
        rw [hcardR]
        nlinarith
      have h1xj_nonneg : 0 ≤ 1 - x j := by linarith [hx.le_one j]
      have hcoeff_ge : G.signlessLapSpectralRadius - (n : ℝ) + 1 ≤
          G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1 := by
        rw [hdegiR]; linarith
      have hmul_le : (G.signlessLapSpectralRadius - (n : ℝ) + 1) * (1 - x j) ≤
          (G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1) * (1 - x j) :=
        mul_le_mul_of_nonneg_right hcoeff_ge h1xj_nonneg
      rw [lt_div_iff₀ (by linarith : 0 < 2 * (G.signlessLapSpectralRadius - n + 1))]
      linarith
  rcases mem_vertYZ_iff.mp hj with hjY | hjZ
  · right
    have hij_ne : i ≠ j :=
      fun h ↦ Finset.disjoint_right.mp (disjoint_vertY_vertZ n k δ) hiZ (h ▸ hjY)
    refine ⟨adj_deleteEdges_of_mem_partZ1 (by omega) hi hj hij_ne, ?_, ?_⟩
    · rw [hdegi, degree_extGraphA_vertY hkδ (by omega) hjY]; omega
    · rw [neighborFinset_extGraphA_vertY hjY]
      intro w hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩
  · rw [← partZ1_union_partZ2 (by omega) hδn E', Finset.mem_union] at hjZ
    rcases hjZ with hjZ1 | hjZ2
    · exact Or.inl hjZ1
    · right
      have hij_ne : i ≠ j :=
        fun h ↦ Finset.disjoint_left.mp (disjoint_partZ1_partZ2 (by omega) hδn E') hi (h ▸ hjZ2)
      have hjZ' : j ∈ vertZ n k δ := partZ2_subset_vertZ n k δ E' hjZ2
      refine ⟨adj_deleteEdges_of_mem_partZ1 (by omega) hi hj hij_ne, ?_, ?_⟩
      · rw [hdegi, degree_extGraphA_vertZ (by omega) hjZ']
      · rw [neighborFinset_deleteEdges_of_mem_partZ1 (by omega) hi,
          neighborFinset_extGraphA_vertZ hiZ, neighborFinset_extGraphA_vertZ hjZ']
        intro w hw
        obtain ⟨hwj, hw_mem⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_union.mp hw_mem with hwZ | hwY
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwj, Finset.mem_of_mem_erase hwZ⟩)
        · exact Finset.mem_union_right _ hwY

/-- Case $Y_1 \neq \emptyset$: for an extremal deletion set `E'` in $\mathcal{A}_2(n, k, \delta)$
and max-one Perron vector `x`, every `j ∈ vertYZ n k δ` satisfies the strict variation bound. -/
private lemma one_sub_lt_of_partY1_nonempty {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    (hY1 : (partY1 n k δ E').Nonempty) {j : ExtVert n k δ} (hj : j ∈ vertYZ n k δ) :
    1 - x j < (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius - n + 1)) := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hE' := hMax.mem_validEdgesA2
  obtain ⟨_, hcard⟩ := mem_validEdgesA2_iff.mp hE'
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hq_pos : 0 < G.signlessLapSpectralRadius - (n : ℝ) + 1 :=
    signlessLapSpectralRadius_sub_add_one_pos hk hkδ hn hE'
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkδR : (k : ℝ) ≤ δ := by exact_mod_cast hkδ
  have hnum_pos : 0 < ((δ : ℝ) - k + 2) * (k + 3) + 4 := by nlinarith
  have hrhs_pos : 0 < (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (G.signlessLapSpectralRadius - n + 1)) :=
    div_pos hnum_pos (by linarith)
  obtain ⟨i, hi⟩ := hY1
  have hxi : x i = 1 := eq_one_of_mem_partY1 hk hkδ hn hMax hx hi
  by_cases hij_eq : i = j
  · subst hij_eq; linarith
  · obtain ⟨hiY, hdegi⟩ := mem_partY1_iff.mp hi
    have hij : G.Adj i j := adj_deleteEdges_of_mem_partY1 hkδ (by omega) hi hij_eq
    have hdiff := adj_eigenvector_diff_identity G hx.mulVec_eq hij
    have hsub_nonneg : 0 ≤ ∑ l ∈ (G.neighborFinset j).erase i \ G.neighborFinset i, x l :=
      Finset.sum_nonneg fun l _ ↦ (hx.pos l).le
    have hnb_j_sub : G.neighborFinset j ⊆ Finset.univ.erase j := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset j w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hcard_univ : Fintype.card (ExtVert n k δ) = n :=
      card_extVert (by omega) hkδ (by omega)
    have hdegj_le : G.degree j ≤ n - 1 := by
      have hc := Finset.card_le_card hnb_j_sub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, hcard_univ] at hc
      exact hc
    have hsdiff_eq : (G.neighborFinset i).erase j \ G.neighborFinset j =
        Finset.univ.erase j \ G.neighborFinset j := by
      rw [neighborFinset_deleteEdges_of_mem_partY1 hkδ (by omega) hi,
        neighborFinset_extGraphA_vertY hiY]
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨⟨hwj, _⟩, hnot⟩ ↦ ⟨hwj, hnot⟩, fun ⟨hwj, hnot⟩ ↦ ⟨⟨hwj, ?_⟩, hnot⟩⟩
      rintro rfl
      exact hnot ((G.mem_neighborFinset j w).mpr hij.symm)
    have hsdiff_card :
        ((G.neighborFinset i).erase j \ G.neighborFinset j).card = n - 1 - G.degree j := by
      rw [hsdiff_eq]
      have hsp := Finset.card_sdiff_add_card_eq_card hnb_j_sub
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, hcard_univ] at hsp
      omega
    have hdrop_le : n - 1 - G.degree j ≤ (δ - k + 2) + (delThreshold k δ + 1) := by
      have hA : (extGraphA n k δ).degree j ≤ G.degree j + E'.card :=
        degree_le_degree_deleteEdges_add_card (extGraphA n k δ) E' j
      rw [hcard] at hA
      rcases mem_vertYZ_iff.mp hj with hjY | hjZ
      · rw [degree_extGraphA_vertY hkδ (by omega) hjY] at hA; omega
      · rw [degree_extGraphA_vertZ (by omega) hjZ] at hA; omega
    have hdegiR : (G.degree i : ℝ) = (n : ℝ) - 1 := by
      rw [hdegi, Nat.cast_sub (by omega), Nat.cast_one]
    have hdiff_deg_nonneg : 0 ≤ (G.degree i : ℝ) - (G.degree j : ℝ) := by
      have : (G.degree j : ℝ) ≤ (G.degree i : ℝ) := by rw [hdegi]; exact_mod_cast hdegj_le
      linarith
    have hdiff_deg_eq :
        (G.degree i : ℝ) - (G.degree j : ℝ) = ((n - 1 - G.degree j : ℕ) : ℝ) := by
      rw [hdegi, Nat.cast_sub hdegj_le, Nat.cast_sub (by omega), Nat.cast_one]
    have hterm1 :
        ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j ≤ ((n - 1 - G.degree j : ℕ) : ℝ) := by
      calc ((G.degree i : ℝ) - (G.degree j : ℝ)) * x j
          ≤ ((G.degree i : ℝ) - (G.degree j : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (hx.le_one j) hdiff_deg_nonneg
        _ = ((n - 1 - G.degree j : ℕ) : ℝ) := by rw [mul_one, hdiff_deg_eq]
    have hterm2 :
        (∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w) ≤
          ((n - 1 - G.degree j : ℕ) : ℝ) := by
      calc ∑ w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, x w
          ≤ ∑ _w ∈ (G.neighborFinset i).erase j \ G.neighborFinset j, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ hx.le_one w
        _ = (((G.neighborFinset i).erase j \ G.neighborFinset j).card : ℝ) := by simp
        _ = ((n - 1 - G.degree j : ℕ) : ℝ) := by rw [hsdiff_card]
    have hdropR : ((n - 1 - G.degree j : ℕ) : ℝ) ≤
        ((δ : ℝ) - k + 2) + ((delThreshold k δ + 1 : ℕ) : ℝ) := by
      have hcast : ((n - 1 - G.degree j : ℕ) : ℝ) ≤
          (((δ - k + 2) + (delThreshold k δ + 1) : ℕ) : ℝ) := by exact_mod_cast hdrop_le
      have ha : ((δ - k + 2 : ℕ) : ℝ) = (δ : ℝ) - k + 2 := by
        have : δ - k + 2 = (δ - k) + 2 := rfl
        rw [this, Nat.cast_add, Nat.cast_sub hkδ]; ring
      rw [Nat.cast_add, ha] at hcast
      exact hcast
    have h4 := four_mul_delThreshold_add_one_le_real hk hkδ
    have hlhs_le : 2 * (G.signlessLapSpectralRadius - (n : ℝ) + 2) * (1 - x j) ≤
        ((δ : ℝ) - k + 2) * (k + 3) + 4 := by
      rw [hxi] at hdiff
      change (G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1) * (1 - x j) = _ at hdiff
      have hlhs_eq : G.signlessLapSpectralRadius - (G.degree i : ℝ) + 1 =
          G.signlessLapSpectralRadius - (n : ℝ) + 2 := by rw [hdegiR]; ring
      rw [hlhs_eq] at hdiff
      have hid : 4 * ((δ : ℝ) - k + 2) + (((δ : ℝ) - k + 2) * (k - 1) + 4) =
          ((δ : ℝ) - k + 2) * (k + 3) + 4 := by ring
      linarith
    by_cases hxj1 : x j = 1
    · linarith
    · have h1xj_pos : 0 < 1 - x j := by
        have := hx.le_one j
        exact sub_pos.mpr (lt_of_le_of_ne this hxj1)
      have hstrict : 2 * (G.signlessLapSpectralRadius - (n : ℝ) + 1) * (1 - x j) <
          2 * (G.signlessLapSpectralRadius - (n : ℝ) + 2) * (1 - x j) :=
        mul_lt_mul_of_pos_right (by linarith) h1xj_pos
      rw [lt_div_iff₀ (by linarith : 0 < 2 * (G.signlessLapSpectralRadius - n + 1))]
      linarith

/-- Coordinatewise variation bound on $Y \cup Z$: for an extremal deletion set `E'` satisfying
`IsMaximalInA2 n k δ E'` and a max-one Perron vector `x` of `extGraphA n k δ - E'`, every vertex
`j ∈ vertYZ n k δ` satisfies
`1 - x j ≤ (((δ - k + 2) * (k + 3) + 4) / (2 * (q(G) - n + 1)))`. -/
theorem lemma37_sub {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x)
    {j : ExtVert n k δ} (hj : j ∈ vertYZ n k δ) :
    1 - x j ≤ (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius - n + 1)) := by
  rcases Finset.eq_empty_or_nonempty (partY1 n k δ E') with hY1 | hY1
  · exact (one_sub_lt_of_partY1_eq_empty hk hkδ hn hMax hx hY1 hj).le
  · exact (one_sub_lt_of_partY1_nonempty hk hkδ hn hMax hx hY1 hj).le

/-- Bound on $\max_{i \in V(G)} x_i - \min_{j \in Y \cup Z} x_j$ for an extremal graph
`G = extGraphA n k δ - E'` (`IsMaximalInA2 n k δ E'`) and max-one Perron vector `x`. -/
theorem lemma37 {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hMax : IsMaximalInA2 n k δ E')
    {x : ExtVert n k δ → ℝ}
    (hx : IsMaxOnePerronVec
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))) x) :
    (⨆ i : ExtVert n k δ, x i) - (⨅ j : ↥(vertYZ n k δ), x j) ≤
      (((δ : ℝ) - k + 2) * (k + 3) + 4) /
        (2 * (((extGraphA n k δ).deleteEdges
          (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius - n + 1)) := by
  have hy0 : (Sum.inl ⟨0, by omega⟩ : ExtVert n k δ) ∈ vertYZ n k δ := by simp
  have hneV : Nonempty (ExtVert n k δ) := ⟨.inl ⟨0, by omega⟩⟩
  have hneYZ : Nonempty ↥(vertYZ n k δ) := ⟨⟨.inl ⟨0, by omega⟩, hy0⟩⟩
  have hsup : (⨆ i : ExtVert n k δ, x i) = 1 := by
    apply le_antisymm
    · exact ciSup_le hx.le_one
    · obtain ⟨i₀, hi₀⟩ := hx.exists_eq_one
      exact hi₀ ▸ le_ciSup (Set.finite_range x).bddAbove i₀
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ :=
    Finset.exists_min_image (vertYZ n k δ) x ⟨.inl ⟨0, by omega⟩, hy0⟩
  have hinf : (⨅ j : ↥(vertYZ n k δ), x j) = x j₀ := by
    apply le_antisymm
    · exact ciInf_le (Set.finite_range fun j : ↥(vertYZ n k δ) ↦ x j).bddBelow ⟨j₀, hj₀_mem⟩
    · exact le_ciInf fun j ↦ hj₀_min j.1 j.2
  rw [hsup, hinf]
  exact lemma37_sub hk hkδ hn hMax hx hj₀_mem

end PerronVariationBound

/-! ### Strict signless Laplacian spectral upper bound on $\mathcal{A}_2(n, k, \delta)$ -/

section SpectralUpperBoundA2

/-- Algebraic comparison bounding the positive quadratic-form terms on $X$ and $X \times Y$
strictly below the deleted $Y \cup Z$ edge contribution under $n \ge F(k, \delta)$ and
$q > 2(n - \delta + k - 3) - 1$. -/
private lemma quadForm_diff_neg_aux {A B M q D1 : ℝ}
    (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hM : A ^ 2 * (B ^ 2 + 4 * B) + A * (B ^ 2 + 5 * B + 6) + B + 7 ≤ M)
    (hqM : M < q) (hD1_lb : 2 * M + 3 - B < D1) :
    2 * A * (A - 1) * (B / D1) ^ 2 + A * B * (1 + B / D1) ^ 2 -
      (A * B + 1) * (1 - (A * (B + 4) + 4) / (2 * q)) ^ 2 < 0 ∧
      0 < 1 - (A * (B + 4) + 4) / (2 * q) := by
  have hM_decomp :
      (A * B + 1) * (A * (B + 4) + 4) + A * B ^ 2 + (2 * A + B + 3) ≤ M := by
    have hid : (A * B + 1) * (A * (B + 4) + 4) + A * B ^ 2 + (2 * A + B + 3) =
        A ^ 2 * (B ^ 2 + 4 * B) + A * (B ^ 2 + 5 * B + 6) + B + 7 := by ring
    linarith
  have hnum_pos : 0 < A * (B + 4) + 4 := by nlinarith
  have hM_pos : 0 < M := by nlinarith
  have hq_pos : 0 < q := by linarith
  have h2q_pos : 0 < 2 * q := by linarith
  set d : ℝ := (A * (B + 4) + 4) / (2 * q)
  have hd_pos : 0 < d := div_pos hnum_pos h2q_pos
  have h2d_lt_M : 2 * d < (A * (B + 4) + 4) / M := by
    have h1 : 2 * d = (A * (B + 4) + 4) / q := by
      dsimp [d]; field_simp
    rw [h1]
    exact div_lt_div_of_pos_left hnum_pos hM_pos hqM
  have hM_gt_num : A * (B + 4) + 4 < M := by nlinarith
  have h2d_lt_one : 2 * d < 1 :=
    h2d_lt_M.trans ((div_lt_one hM_pos).mpr hM_gt_num)
  have h1d_pos : 0 < 1 - d := by linarith
  have h1d_sq : 1 - (A * (B + 4) + 4) / M < (1 - d) ^ 2 := by
    have hsq : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    have hexp : (1 - d) ^ 2 = 1 - 2 * d + d ^ 2 := by ring
    linarith
  have hAB1_pos : 0 < A * B + 1 := by nlinarith
  have hlower_M : A * B + (A * B ^ 2 + 2 * A + B + 3) / M < (A * B + 1) * (1 - d) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left h1d_sq hAB1_pos
    have hdiv_le : (A * B + 1) * (A * (B + 4) + 4) + (A * B ^ 2 + 2 * A + B + 3) ≤ M := by
      linarith
    have hrew : (A * B + 1) * (1 - (A * (B + 4) + 4) / M) =
        A * B + (M - (A * B + 1) * (A * (B + 4) + 4)) / M := by
      field_simp; ring
    have hfrac : (A * B ^ 2 + 2 * A + B + 3) / M ≤
        (M - (A * B + 1) * (A * (B + 4) + 4)) / M :=
      div_le_div_of_nonneg_right (by linarith) hM_pos.le
    linarith
  have hM_gt_3AB2 : 3 * A * B ^ 2 + B ≤ M := by
    have hA2 : 2 * A ≤ A ^ 2 := by nlinarith
    have hA2B2 : 2 * A * B ^ 2 ≤ A ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_right hA2 (sq_nonneg B)
    have hAB_pos : 0 ≤ A ^ 2 * (4 * B) + A * (5 * B + 6) := by positivity
    nlinarith
  have hD1_gt_M : M < D1 := by
    have h0 : 0 ≤ 3 * A * B ^ 2 := by positivity
    linarith
  have hD1_pos : 0 < D1 := hM_pos.trans hD1_gt_M
  have h6AB2_lt_D1 : 6 * A * B ^ 2 < D1 := by linarith
  have hAB2_nonneg : 0 ≤ A * B ^ 2 := by positivity
  have htermA : 6 * (A * B ^ 2 * (B - 3) * D1) ≤ B * D1 ^ 2 := by
    have h1 : A * B ^ 2 * (B - 3) * D1 ≤ A * B ^ 2 * B * D1 := by
      have : A * B ^ 2 * D1 * (B - 3) ≤ A * B ^ 2 * D1 * B :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hAB2_nonneg hD1_pos.le)
      linarith
    have h2 : (6 * A * B ^ 2) * (B * D1) ≤ D1 * (B * D1) :=
      mul_le_mul_of_nonneg_right h6AB2_lt_D1.le (by positivity)
    nlinarith
  have htermB : 6 * (A * B ^ 2 * (2 * A + B - 2) * M) ≤ (2 * A + B - 2) * D1 ^ 2 := by
    have h2AB_nonneg : 0 ≤ 2 * A + B - 2 := by linarith
    have h1 : (6 * A * B ^ 2) * M ≤ D1 * D1 :=
      mul_le_mul h6AB2_lt_D1.le hD1_gt_M.le hM_pos.le hD1_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 h2AB_nonneg
    linarith
  have hsum_le : A * B ^ 2 * (B - 3) * D1 + A * B ^ 2 * (2 * A + B - 2) * M ≤
      (2 * A + B + 3) * D1 ^ 2 := by
    have hsq_pos : 0 ≤ D1 ^ 2 := sq_nonneg D1
    nlinarith
  have hnum_ineq : M * (2 * A * B ^ 2 * D1 + A * B ^ 2 * (2 * A + B - 2)) ≤
      D1 ^ 2 * (A * B ^ 2 + 2 * A + B + 3) := by
    have hD1_2M : A * B ^ 2 * D1 * (3 - B) ≤ A * B ^ 2 * D1 * (D1 - 2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hAB2_nonneg hD1_pos.le)
    nlinarith
  have hupper_M :
      2 * A * (A - 1) * (B / D1) ^ 2 + A * B * (1 + B / D1) ^ 2 - A * B ≤
        (A * B ^ 2 + 2 * A + B + 3) / M := by
    have hlhs_eq :
        2 * A * (A - 1) * (B / D1) ^ 2 + A * B * (1 + B / D1) ^ 2 - A * B =
          (2 * A * B ^ 2 * D1 + A * B ^ 2 * (2 * A + B - 2)) / D1 ^ 2 := by
      field_simp; ring
    rw [hlhs_eq, div_le_div_iff₀ (sq_pos_of_pos hD1_pos) hM_pos]
    linarith
  exact ⟨by linarith, h1d_pos⟩

/-- Every graph `G` in $\mathcal{A}_2(n, k, \delta)$ with `3 ≤ k ≤ δ` and
`thresholdOrder k δ ≤ n` has signless Laplacian spectral radius strictly less than
`2 * (n - δ + k - 3)`. -/
theorem lemma38 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : thresholdOrder k δ ≤ (n : ℤ))
    (hG : InFamilyA2 n k δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ + k - 3) := by
  obtain ⟨E₀, hE₀, ⟨e⟩⟩ := (inFamilyA2_def n k δ G).mp hG
  obtain ⟨E', hMax⟩ := exists_isMaximalInA2 hk hkδ hn
  have hle_max : G.signlessLapSpectralRadius ≤
      ((extGraphA n k δ).deleteEdges
        (E' : Set (Sym2 (ExtVert n k δ)))).signlessLapSpectralRadius := by
    rw [e.signlessLapSpectralRadius_eq]
    exact hMax.signlessLapSpectralRadius_le hE₀
  refine hle_max.trans_lt ?_
  let G_ext := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hE' := hMax.mem_validEdgesA2
  obtain ⟨hsub, hcard⟩ := mem_validEdgesA2_iff.mp hE'
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hconn : G_ext.Connected := connected_deleteEdges_extGraphA hk hkδ hn hsub (by omega)
  obtain ⟨x, hx⟩ := exists_isMaxOnePerronVec hconn
  set A : ℝ := (δ : ℝ) - k + 2
  set B : ℝ := (k : ℝ) - 1
  set q1 : ℝ := G_ext.signlessLapSpectralRadius - (n : ℝ) + 1
  set D1 : ℝ := G_ext.signlessLapSpectralRadius - (2 * (δ : ℝ) - k + 1)
  set M : ℝ := (n : ℝ) - 2 * A - 2
  have hA_nat : ((δ - k + 2 : ℕ) : ℝ) = A := by
    dsimp [A]
    have : δ - k + 2 = (δ - k) + 2 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; ring
  have hB_nat : ((k - 1 : ℕ) : ℝ) = B := by
    dsimp [B]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hA : 2 ≤ A := by
    have hkδR : (k : ℝ) ≤ δ := by exact_mod_cast hkδ
    dsimp [A]; linarith
  have hB : 2 ≤ B := by
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [B]; linarith
  have hM : A ^ 2 * (B ^ 2 + 4 * B) + A * (B ^ 2 + 5 * B + 6) + B + 7 ≤ M := by
    have hF := hn
    rw [thresholdOrder_eq_ab (by omega) hkδ] at hF
    have hF_real :
        (((δ - k + 2 : ℕ) : ℝ) ^ 2 * (((k - 1 : ℕ) : ℝ) ^ 2 + 4 * ((k - 1 : ℕ) : ℝ)) +
          ((δ - k + 2 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) ^ 2 + 5 * ((k - 1 : ℕ) : ℝ) + 8) +
          ((k - 1 : ℕ) : ℝ) + 9) ≤ (n : ℝ) := by
      exact_mod_cast hF
    rw [hA_nat, hB_nat] at hF_real
    dsimp [M]; linarith
  have hq32 := lemma32 hk hkδ hn (mem_inFamilyA2_of_mem_validEdgesA2 hE')
  have hqM : M < q1 := by
    dsimp [M, q1, A]
    linarith
  have hD1_lb : 2 * M + 3 - B < D1 := by
    dsimp [M, D1, A, B]
    linarith
  obtain ⟨hstrict_alg, h1d_pos⟩ :=
    quadForm_diff_neg_aux hA hB hM hqM hD1_lb
  have hD1_pos : 0 < D1 := signlessLapSpectralRadius_sub_two_mul_pos hk hkδ hn hE'
  have hBD1_nonneg : 0 ≤ B / D1 := div_nonneg (by linarith) hD1_pos.le
  have hX_le : ∀ u ∈ vertX n k δ, x u ≤ B / D1 := by
    intro u hu
    have h33 := lemma33 hk hkδ hn hE' hx hu
    rwa [hB_nat] at h33
  have hsum_XX :
      (1 / 2 : ℝ) * (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) ≤
        2 * A * (A - 1) * (B / D1) ^ 2 := by
    have hinner : ∀ i ∈ vertX n k δ,
        (∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) ≤ (A - 1) * (2 * (B / D1)) ^ 2 := by
      intro i hi
      calc ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2
          ≤ ∑ _j ∈ (vertX n k δ).erase i, (2 * (B / D1)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hxi := hX_le i hi
            have hxj := hX_le j (Finset.mem_of_mem_erase hj)
            exact pow_le_pow_left₀ (by linarith [hx.pos i, hx.pos j]) (by linarith) 2
        _ = (((vertX n k δ).erase i).card : ℝ) * (2 * (B / D1)) ^ 2 := by simp
        _ = (A - 1) * (2 * (B / D1)) ^ 2 := by
            rw [Finset.card_erase_of_mem hi, card_vertX]
            have hc : ((δ - k + 2 - 1 : ℕ) : ℝ) = A - 1 := by
              rw [Nat.cast_sub (by omega), hA_nat, Nat.cast_one]
            rw [hc]
    have houter :
        (∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2) ≤
          A * ((A - 1) * (2 * (B / D1)) ^ 2) := by
      calc ∑ i ∈ vertX n k δ, ∑ j ∈ (vertX n k δ).erase i, (x i + x j) ^ 2
          ≤ ∑ _i ∈ vertX n k δ, (A - 1) * (2 * (B / D1)) ^ 2 := Finset.sum_le_sum hinner
        _ = ((vertX n k δ).card : ℝ) * ((A - 1) * (2 * (B / D1)) ^ 2) := by simp
        _ = A * ((A - 1) * (2 * (B / D1)) ^ 2) := by rw [card_vertX, hA_nat]
    linarith [show (1 / 2 : ℝ) * (A * ((A - 1) * (2 * (B / D1)) ^ 2)) =
      2 * A * (A - 1) * (B / D1) ^ 2 by ring]
  have hsum_XY :
      (∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2) ≤
        A * B * (1 + B / D1) ^ 2 := by
    have hinner : ∀ i ∈ vertX n k δ,
        (∑ j ∈ vertY n k δ, (x i + x j) ^ 2) ≤ B * (1 + B / D1) ^ 2 := by
      intro i hi
      calc ∑ j ∈ vertY n k δ, (x i + x j) ^ 2
          ≤ ∑ _j ∈ vertY n k δ, (1 + B / D1) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hxi := hX_le i hi
            have hxj := hx.le_one j
            exact pow_le_pow_left₀ (by linarith [hx.pos i, hx.pos j]) (by linarith) 2
        _ = ((vertY n k δ).card : ℝ) * (1 + B / D1) ^ 2 := by simp
        _ = B * (1 + B / D1) ^ 2 := by rw [card_vertY, hB_nat]
    calc ∑ i ∈ vertX n k δ, ∑ j ∈ vertY n k δ, (x i + x j) ^ 2
        ≤ ∑ _i ∈ vertX n k δ, B * (1 + B / D1) ^ 2 := Finset.sum_le_sum hinner
      _ = ((vertX n k δ).card : ℝ) * (B * (1 + B / D1) ^ 2) := by simp
      _ = A * B * (1 + B / D1) ^ 2 := by rw [card_vertX, hA_nat]; ring
  set d : ℝ := (A * (B + 4) + 4) / (2 * q1)
  have hd_eq : d = (((δ : ℝ) - k + 2) * (k + 3) + 4) /
      (2 * (G_ext.signlessLapSpectralRadius - n + 1)) := by
    dsimp [d, A, B, q1]; ring_nf
  have hsum_E :
      (A * B + 1) * (1 - d) ^ 2 ≤ ∑ e ∈ E', edgeQuadSum x e := by
    have he_ge : ∀ e ∈ E', 4 * (1 - d) ^ 2 ≤ edgeQuadSum x e := by
      intro e he
      have he_yz := (mem_yzEdges_iff.mp (hsub he)).2
      induction e using Sym2.ind with | _ u v =>
      have hu : 1 - d ≤ x u := by
        have h37 := lemma37_sub hk hkδ hn hMax hx (he_yz u (Sym2.mem_mk_left u v))
        rw [← hd_eq] at h37; linarith
      have hv : 1 - d ≤ x v := by
        have h37 := lemma37_sub hk hkδ hn hMax hx (he_yz v (Sym2.mem_mk_right u v))
        rw [← hd_eq] at h37; linarith
      rw [edgeQuadSum_mk]
      have hsq : (2 * (1 - d)) ^ 2 ≤ (x u + x v) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith [show (2 * (1 - d)) ^ 2 = 4 * (1 - d) ^ 2 by ring]
    have h4E : A * B + 1 ≤ 4 * (E'.card : ℝ) := by
      rw [hcard]
      have hnat := add_one_le_four_mul_delThreshold_add_one k δ
      have hcast : (((δ - k + 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) + 1 ≤
          4 * ((delThreshold k δ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [hA_nat, hB_nat] at hcast
    calc (A * B + 1) * (1 - d) ^ 2
        ≤ (4 * (E'.card : ℝ)) * (1 - d) ^ 2 :=
          mul_le_mul_of_nonneg_right h4E (sq_nonneg _)
      _ = ∑ _e ∈ E', 4 * (1 - d) ^ 2 := by simp [mul_assoc, mul_comm (E'.card : ℝ)]
      _ ≤ ∑ e ∈ E', edgeQuadSum x e := Finset.sum_le_sum he_ge
  have hquad_id := dotProduct_signlessLapMatrix_deleteEdges_sub_baseGraphYZ hsub x
  change x ⬝ᵥ (G_ext.signlessLapMatrix ℝ *ᵥ x) -
      x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) = _ at hquad_id
  have hquad_lt :
      x ⬝ᵥ (G_ext.signlessLapMatrix ℝ *ᵥ x) <
        x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) := by
    linarith
  have hbase_le :
      x ⬝ᵥ ((baseGraphYZ n k δ).signlessLapMatrix ℝ *ᵥ x) ≤
        2 * ((n : ℝ) - δ + k - 3) * (x ⬝ᵥ x) := by
    have hray := (baseGraphYZ n k δ).signlessLapSpectralRadius_dotProduct_mulVec_le x
    rwa [signlessLapSpectralRadius_baseGraphYZ (by omega) (by omega)] at hray
  have hG_ray :
      x ⬝ᵥ (G_ext.signlessLapMatrix ℝ *ᵥ x) = G_ext.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
    rw [hx.mulVec_eq, dotProduct_smul, smul_eq_mul]
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := hx.exists_eq_one
    change 0 < ∑ i : ExtVert n k δ, x i * x i
    have hge : x i₀ * x i₀ ≤ ∑ i : ExtVert n k δ, x i * x i :=
      Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)
    rw [hi₀, mul_one] at hge
    linarith
  have hmul_lt : G_ext.signlessLapSpectralRadius * (x ⬝ᵥ x) <
      2 * ((n : ℝ) - δ + k - 3) * (x ⬝ᵥ x) := by
    linarith
  exact lt_of_mul_lt_mul_right hmul_lt hxx_pos.le

end SpectralUpperBoundA2

end Papers.arxiv_2109_07656
