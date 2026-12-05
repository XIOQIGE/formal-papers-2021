module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Wang, Vincent K. N. Lau, "Multi-Level
   Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks",
   arXiv:2105.00471 (v1), https://arxiv.org/abs/2105.00471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00471.NetworkTopology
public import Papers.arxiv_2105_00471.CommonCoeffOpt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Multi-Level Over-the-Air Aggregation Protocol, MSE, and Power Constraints

This module formalizes Sections III and IV-A/B of Feng Wang and Vincent K. N. Lau,
"Multi-Level Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks"
(`arXiv:2105.00471v1`):

1. **Effective multihop channel gain (`effChannel`, `effChannel_mul_of_isAncestor`,
   `hop_mul_inv_effChannel_eq`)**: inductive product of one-hop D2D channel coefficients along
   unique tree paths (`\eqref{eq.x_leaf}`–`\eqref{eq.y-j}`), multiplicative splitting along
   ancestors, and one-hop channel inversion cancellation.
2. **Multi-level OTA aggregation protocol and inductive tree expansion (`leafTxSignal`,
   `interRxSignal`, `interTxSignal`, `interTxSignal_eq_expanded`, `interRxSignal_eq_expanded`,
   `rootRxSignal`, `aggNoise`, `reconstructedIVA`, `rootRxSignal_eq_expanded`,
   `reconstructedIVA_eq_expanded`)**: recursive slot-by-slot analog OTA transmission from leaf
   and intermediate WDs to the root destination `o`, closed-form subtree expansion, and exact
   decomposition of `\hat{a} - \sum_i a_i` into signal-misalignment and noise-induced error.
3. **Digital QAM vs multi-level OTA resource blocks (`uniformQuantizeBitSum`,
   `digitalResourceBlocks`, `otaResourceBlocks`, `otaResourceBlocks_le_digitalResourceBlocks`,
   `otaResourceBlocks_lt_digitalResourceBlocks`)**: uniform `Q`-bit quantization message
   Eq. `(4)` and comparison between `2 \sum_{i \neq o} \mathrm{dist}_T(o, i)`
   digital resource blocks and `L = \max_v \mathrm{dist}_T(o, v)` OTA resource blocks.
4. **Probabilistic AWGN MSE derivation (`effNoiseVar`, `aggNoise_normSq_integral_eq`,
   `reconstructedIVA_mse_integral_eq`)**: exact Bochner-integral second-moment identity for
   uncorrelated zero-mean AWGN across intermediate WDs and root `o`, recovering
   `{\rm MSE}(\bm\eta, \gamma)` (`\eqref{eq.MSE}`).
5. **Source WDs' transmit power constraints (`powerSupportVec`, `effPowerBudget`,
   `decoupledPowerBound`, `leaf_txPower_iff`, `inter_expected_txPower_eq`,
   `inter_expected_txPower_le_iff_coupled`, `inter_coupled_iff_decoupled_of_const_and_equal_iva`)**:
   equivalence between physical transmit power budgets and Lemma 2.

## Main declarations

* `effChannel`, `effChannel_self`, `effChannel_of_ne`, `treeParent_eq_of_isAncestor_ne`,
  `effChannel_mul_of_isAncestor`, `hop_mul_inv_effChannel_eq`
* `leafTxSignal`, `interRxSignal`, `interTxSignal`, `interTxSignal_of_leaf`,
  `interTxSignal_of_inter`, `interTxSignal_eq_expanded`, `interRxSignal_eq_expanded`
* `rootRxSignal`, `aggNoise`, `reconstructedIVA`, `rootRxSignal_eq_expanded`,
  `reconstructedIVA_eq_expanded`
* `uniformQuantizeBitSum`, `digitalResourceBlocks`, `otaResourceBlocks`,
  `otaResourceBlocks_le_digitalResourceBlocks`, `otaResourceBlocks_lt_digitalResourceBlocks`
* `effNoiseVar`, `aggNoise_normSq_integral_eq`, `reconstructedIVA_mse_integral_eq`
* `powerSupportVec`, `effPowerBudget`, `decoupledPowerBound`, `leaf_txPower_iff`,
  `inter_expected_txPower_eq`, `inter_expected_txPower_le_iff_coupled`,
  `inter_coupled_iff_decoupled_of_const_and_equal_iva`

## Source correspondence

Compiled source `main-single-column.tex` (`arXiv:2105.00471v1`):
* Sec. III-A Eq. `(4)` (L223–236): `uniformQuantizeBitSum`, `digitalResourceBlocks`.
* Sec. III-B Eq. `(6)` (L259–263): `effChannel`, `effChannel_mul_of_isAncestor`,
  `hop_mul_inv_effChannel_eq`.
* Sec. III-B.1–2 `\eqref{eq.x_leaf}`–`\eqref{eq.x_intermediate}` (L268–282): `leafTxSignal`,
  `interTxSignal_of_leaf`, `interTxSignal_of_inter`.
* Sec. III-B.3–4 & Remark 1 `\eqref{eq.level-l-OTA}`–`\eqref{eq.a-hat}` (L288–335):
  `interRxSignal`, `interTxSignal`, `interTxSignal_eq_expanded`, `interRxSignal_eq_expanded`,
  `rootRxSignal`, `aggNoise`, `reconstructedIVA`, `rootRxSignal_eq_expanded`,
  `reconstructedIVA_eq_expanded`, `otaResourceBlocks`,
  `otaResourceBlocks_le_digitalResourceBlocks`, `otaResourceBlocks_lt_digitalResourceBlocks`.
* Sec. IV-A `\eqref{eq.error}`–`\eqref{eq.MSE}` (L344–357): `effNoiseVar`,
  `aggNoise_normSq_integral_eq`, `reconstructedIVA_mse_integral_eq`.
* Sec. IV-B `\eqref{eq.bar-power}` & Lemma 2 `\label{lem:Tx-power}` (L366–381):
  `powerSupportVec`, `effPowerBudget`, `decoupledPowerBound`, `leaf_txPower_iff`,
  `inter_expected_txPower_eq`, `inter_expected_txPower_le_iff_coupled`,
  `inter_coupled_iff_decoupled_of_const_and_equal_iva`.

## Formalization Notes

* Eq. `(4)` (L224) writes `\sum_{i=1}^Q` for the summation dummy variable
  while indexing `b^R_{i,q}` and `2^{-q}`; the true summation index is `q`
  (`uniformQuantizeBitSum`).
* Equation `\eqref{eq.x_leaf}` (L269) writes `\eta` for `\eta_i` (defined on L271).
* Equation `\eqref{eq.L-OTA}` (L318) writes `\mathcal{N}_K^+` under the first sum instead of
  the direct-neighbor set `\mathcal{N}_K = \mathcal{K}_1` stated on L316 (`rootRxSignal`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_00471

/-! ### Section III-B: Effective Multihop Channel Gain -/

section EffectiveChannel

variable {V : Type*}

/-- Effective multihop channel coefficient `h_{v \to u}` from source WD `v` to ancestor WD `u`
along the unique geodesic path in tree `T` (Sec. III-B, Eq. `(6)`). -/
noncomputable def effChannel {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) (u v : V) : ℂ :=
  Nat.strongRecOn (motive := fun d ↦ ∀ v' : V, T.dist u v' = d → ℂ) (T.dist u v)
    (fun d ih v' hd ↦ by
      classical
      exact if hv : v' = u then 1
      else
        have hlt : T.dist u (hT.treeParent u v') < d := by
          have h1 := hT.vertexLength_treeParent_add_one (o := u) hv
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1
          omega
        h (hT.treeParent u v') v' *
          ih (T.dist u (hT.treeParent u v')) hlt (hT.treeParent u v') rfl)
    v rfl

@[simp]
theorem effChannel_self {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) (u : V) :
    effChannel hT h u u = 1 := by
  classical
  rw [effChannel, Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

theorem effChannel_of_ne {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) {u v : V}
    (hv : v ≠ u) :
    effChannel hT h u v = h (hT.treeParent u v) v * effChannel hT h u (hT.treeParent u v) := by
  classical
  conv_lhs => rw [effChannel, Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs with h
  · exact (hv h).elim
  · rfl

theorem effChannel_of_isChild {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) {o j i : V}
    (hchild : hT.IsChild o j i) :
    effChannel hT h o i = h j i * effChannel hT h o j := by
  rw [effChannel_of_ne hT h hchild.ne_root, hT.isAncestor_treeParent_of_isChild hchild]

/-- When `j` is a strict ancestor of `v` in `(T, o)`, the direct parent of `v` rooted at `j`
coincides with the direct parent of `v` rooted at `o`. -/
theorem treeParent_eq_of_isAncestor_ne {T : SimpleGraph V} (hT : T.IsTree) {o j v : V}
    (hjv : hT.IsAncestor o j v) (hvj : v ≠ j) :
    hT.treeParent j v = hT.treeParent o v := by
  have hvo : v ≠ o := by
    rintro rfl
    exact hvj (hT.isAncestor_root_iff.mp hjv).symm
  let w := hT.treeParent o v
  have hchild_o : hT.IsChild o w v := hT.isChild_treeParent hvo
  have hjw : hT.IsAncestor o j w := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvo).mp hjv with rfl | h
    · exact (hvj rfl).elim
    · exact h
  have hd_ojv : T.dist o j + T.dist j v = T.dist o v :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hjv
  have hd_ojw : T.dist o j + T.dist j w = T.dist o w :=
    hT.isAncestor_iff_dist_add_dist_eq.mp hjw
  have hd_ov : T.dist o v = T.dist o w + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp hchild_o).2
  have hchild_j : hT.IsChild j w v :=
    (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hchild_o.adj, by omega⟩
  exact hT.isAncestor_treeParent_of_isChild hchild_j

/-- Multiplicative splitting of effective channel gains along an ancestor `j` of `v`:
`h_{v \to o} = h_{v \to j} h_{j \to o}`. -/
theorem effChannel_mul_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ)
    {o j v : V} (hjv : hT.IsAncestor o j v) :
    effChannel hT h o v = effChannel hT h j v * effChannel hT h o j := by
  induction hd : T.dist j v using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases hvj : v = j
    · subst hvj
      simp
    · have hvo : v ≠ o := by
        rintro rfl
        exact hvj (hT.isAncestor_root_iff.mp hjv).symm
      have hjw : hT.IsAncestor o j (hT.treeParent o v) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hvo).mp hjv with rfl | h'
        · exact (hvj rfl).elim
        · exact h'
      have hpar : hT.treeParent j v = hT.treeParent o v :=
        treeParent_eq_of_isAncestor_ne hT hjv hvj
      have hlt : T.dist j (hT.treeParent j v) < d := by
        have h1 := hT.vertexLength_treeParent_add_one (o := j) hvj
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h1
        omega
      rw [effChannel_of_ne hT h hvo, effChannel_of_ne hT h hvj, hpar,
        ih (T.dist j (hT.treeParent o v)) (hpar ▸ hlt) hjw rfl, mul_assoc]

/-- One-hop channel gain times effective inverse channel gain at child `i` cancels to the
effective inverse channel gain at parent `j`:
`h_{j, i} (h_{i \to o}^* / |h_{i \to o}|^2) = h_{j \to o}^* / |h_{j \to o}|^2`. -/
theorem hop_mul_inv_effChannel_eq {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ)
    {o j i : V} (hchild : hT.IsChild o j i) (hchan : effChannel hT h o i ≠ 0) :
    h j i * (star (effChannel hT h o i) / ((‖effChannel hT h o i‖ ^ 2 : ℝ) : ℂ)) =
      star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ) := by
  have hsplit : effChannel hT h o i = h j i * effChannel hT h o j :=
    effChannel_of_isChild hT h hchild
  have hh_ne : h j i ≠ 0 := by
    intro h0
    apply hchan
    rw [hsplit, h0, zero_mul]
  have hnorm_sq_ne : ((‖h j i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hh_ne)).ne'
  have hmul_conj : h j i * star (h j i) = ((‖h j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    apply Complex.ext <;> simp [Complex.normSq_apply]
    ring
  rw [hsplit, star_mul, norm_mul, mul_pow, Complex.ofReal_mul]
  calc
    h j i * (star (effChannel hT h o j) * star (h j i) /
        (((‖h j i‖ ^ 2 : ℝ) : ℂ) * ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)))
      = ((h j i * star (h j i)) / ((‖h j i‖ ^ 2 : ℝ) : ℂ)) *
          (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) := by ring
    _ = 1 * (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hmul_conj, div_self hnorm_sq_ne]
    _ = star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ) := one_mul _

end EffectiveChannel

/-! ### Section III-B: Multi-Level OTA Protocol and Inductive Subtree Expansion -/

section LeafSignal

variable {V : Type*}

/-- Analog transmit signal of a leaf WD `i \in \mathcal{K}_{\mathrm{leaf}}` (`\eqref{eq.x_leaf}`):
`x_i = (h_{i \to o}^* / |h_{i \to o}|^2) \eta_i a_i`. -/
noncomputable def leafTxSignal {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) (o : V)
    (η a : V → ℂ) (i : V) : ℂ :=
  (star (effChannel hT h o i) / ((‖effChannel hT h o i‖ ^ 2 : ℝ) : ℂ)) * η i * a i

theorem leafTxSignal_def {T : SimpleGraph V} (hT : T.IsTree) (h : V → V → ℂ) (o : V)
    (η a : V → ℂ) (i : V) :
    leafTxSignal hT h o η a i =
      (star (effChannel hT h o i) / ((‖effChannel hT h o i‖ ^ 2 : ℝ) : ℂ)) * η i * a i := by
  unfold leafTxSignal; rfl

end LeafSignal

section ProtocolExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transmit signal `x_j` of WD `j` defined bottom-up along the rooted tree `(T, o)`
(`\eqref{eq.x_leaf}`–`\eqref{eq.x-i}`): leaf WDs transmit `leafTxSignal`, while intermediate WDs
add their received child superposition and local AWGN to `leafTxSignal`. -/
noncomputable def interTxSignal {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (j : V) : ℂ :=
  Nat.strongRecOn (motive := fun d ↦ ∀ j' : V, maxTreeDepth T o - T.dist o j' = d → ℂ)
    (maxTreeDepth T o - T.dist o j)
    (fun d ih j' hd ↦
      if hch : hT.childrenFinset o j' = ∅ then
        leafTxSignal hT h o η a j'
      else
        ((∑ c ∈ hT.childrenFinset o j',
          h j' c *
            (if hc : c ∈ hT.childrenFinset o j' then
              have hlt : maxTreeDepth T o - T.dist o c < d := by
                have hchild : hT.IsChild o j' c :=
                  (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hc
                have hdist : T.dist o c = T.dist o j' + 1 :=
                  (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
                have hmax : T.dist o c ≤ maxTreeDepth T o := dist_le_maxTreeDepth T o c
                omega
              ih (maxTreeDepth T o - T.dist o c) hlt c rfl
            else 0)) + n j') + leafTxSignal hT h o η a j')
    j rfl

/-- Received signal `y_j = \sum_{c \in \mathcal{N}_j \setminus \{\pi(j)\}} h_{j,c} x_c + n_j`
at WD `j` during multi-level OTA aggregation (`\eqref{eq.level-l-OTA}`). -/
noncomputable def interRxSignal {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (j : V) : ℂ :=
  (∑ c ∈ hT.childrenFinset o j, h j c * interTxSignal hT h o η a n c) + n j

theorem interRxSignal_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (j : V) :
    interRxSignal hT h o η a n j =
      (∑ c ∈ hT.childrenFinset o j, h j c * interTxSignal hT h o η a n c) + n j := by
  unfold interRxSignal; rfl

/-- At a leaf WD `i \in \mathcal{K}_{\mathrm{leaf}}`, `interTxSignal` reduces to `leafTxSignal`
(`\eqref{eq.x_leaf}`). -/
theorem interTxSignal_of_leaf {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) {i : V} (hi : i ∈ leafWDs hT o) :
    interTxSignal hT h o η a n i = leafTxSignal hT h o η a i := by
  rw [mem_leafWDs_iff] at hi
  rw [interTxSignal, Nat.strongRecOn, WellFounded.fix_eq]
  split_ifs with h
  · rfl
  · exact (h hi.2).elim

/-- At an intermediate WD `j \in \mathcal{K}_{\mathrm{inter}}`, `interTxSignal` equals
`interRxSignal + leafTxSignal` (`\eqref{eq.x_intermediate}`). -/
theorem interTxSignal_of_inter {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) {j : V} (hj : j ∈ interWDs hT o) :
    interTxSignal hT h o η a n j =
      interRxSignal hT h o η a n j + leafTxSignal hT h o η a j := by
  rw [mem_interWDs_iff] at hj
  rw [interTxSignal, Nat.strongRecOn, WellFounded.fix_eq, interRxSignal_def]
  split_ifs with h
  · exact (hj.2.ne_empty h).elim
  · congr 2
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    congr 1
    split_ifs
    rfl

/-- Unified subtree expansion of `interTxSignal` for every source WD `j \neq o` (both leaf and
intermediate WDs):
`x_j = (h_{j \to o}^* / |h_{j \to o}|^2) \sum_{i \in \{j\} \cup \mathcal{N}_j^+} \eta_i a_i +
\sum_{m \in (\{j\} \cup \mathcal{N}_j^+) \cap \mathcal{K}_{\mathrm{inter}}} h_{m \to j} n_m`. -/
theorem interTxSignal_eq_unified {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a n : V → ℂ) {j : V} (hjo : j ≠ o) :
    interTxSignal hT h o η a n j =
      (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) *
          (∑ i ∈ insert j (strictDescendants hT o j), η i * a i) +
        ∑ m ∈ insert j (strictDescendants hT o j) ∩ interWDs hT o,
          effChannel hT h j m * n m := by
  induction hd : maxTreeDepth T o - T.dist o j using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    have hpart : j ∈ leafWDs hT o ∨ j ∈ interWDs hT o := by
      have hmem : j ∈ leafWDs hT o ∪ interWDs hT o := by
        rw [leafWDs_union_interWDs]
        exact Finset.mem_erase.mpr ⟨hjo, Finset.mem_univ j⟩
      exact Finset.mem_union.mp hmem
    rcases hpart with hleaf | hinter
    · rw [interTxSignal_of_leaf hT h o η a n hleaf, leafTxSignal_def,
        strictDescendants_eq_empty_of_mem_leafWDs hT hleaf, insert_empty_eq]
      have hnot_inter : j ∉ interWDs hT o :=
        Finset.disjoint_left.mp (disjoint_leafWDs_interWDs hT o) hleaf
      have hinter_empty : ({j} : Finset V) ∩ interWDs hT o = ∅ := by
        ext x
        simp [hnot_inter]
      have hsum0 : (∑ m ∈ (∅ : Finset V), effChannel hT h j m * n m) = 0 := Finset.sum_empty
      rw [hinter_empty, Finset.sum_singleton, hsum0, add_zero]
      ring
    · rw [interTxSignal_of_inter hT h o η a n hinter, interRxSignal_def, leafTxSignal_def]
      have hch_eq : ∀ c ∈ hT.childrenFinset o j,
          h j c * interTxSignal hT h o η a n c =
            (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) *
                (∑ i ∈ insert c (strictDescendants hT o c), η i * a i) +
              ∑ m ∈ insert c (strictDescendants hT o c) ∩ interWDs hT o,
                effChannel hT h j m * n m := by
        intro c hc
        have hchild : hT.IsChild o j c :=
          (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hc
        have hlt : maxTreeDepth T o - T.dist o c < d := by
          have hdist : T.dist o c = T.dist o j + 1 :=
            (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
          have hmax : T.dist o c ≤ maxTreeDepth T o := dist_le_maxTreeDepth T o c
          omega
        rw [ih (maxTreeDepth T o - T.dist o c) hlt hchild.ne_root rfl, mul_add, ← mul_assoc,
          hop_mul_inv_effChannel_eq hT h hchild (hchan c hchild.ne_root)]
        simp_rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_anc_c : hT.IsAncestor o c m := by
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hm).1 with rfl | hdesc
          · exact hT.isAncestor_refl o m
          · exact ((mem_strictDescendants_iff hT).mp hdesc).1
        have hm_anc_j : hT.IsAncestor o j m :=
          hT.isAncestor_trans hchild.isAncestor hm_anc_c
        have hm_anc_jc : hT.IsAncestor j c m := by
          have hd1 := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
          have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hm_anc_c
          have hd3 := hT.isAncestor_iff_dist_add_dist_eq.mp hm_anc_j
          have hdjc : T.dist j c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hchild.adj
          exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        have hsplit : effChannel hT h j m = effChannel hT h c m * effChannel hT h j c :=
          effChannel_mul_of_isAncestor hT h hm_anc_jc
        have hchild_jc : hT.IsChild j j c :=
          (hT.isChild_iff_adj_and_dist_eq).mpr
            ⟨hchild.adj,
              by rw [T.dist_self, zero_add, SimpleGraph.dist_eq_one_iff_adj.mpr hchild.adj]⟩
        have hjc : effChannel hT h j c = h j c := by
          rw [effChannel_of_isChild hT h hchild_jc, effChannel_self, mul_one]
        rw [hsplit, hjc]
        ring
      rw [Finset.sum_congr rfl hch_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_sig :
          (∑ c ∈ hT.childrenFinset o j,
            ∑ i ∈ insert c (strictDescendants hT o c), η i * a i) =
              ∑ i ∈ strictDescendants hT o j, η i * a i := by
        rw [strictDescendants_eq_biUnion_children hT o j,
          Finset.sum_biUnion (pairwiseDisjoint_child_subtrees hT o j)]
      have hdisj_inter :
          ((hT.childrenFinset o j : Set V)).PairwiseDisjoint
            (fun c ↦ insert c (strictDescendants hT o c) ∩ interWDs hT o) := by
        intro c₁ hc₁ c₂ hc₂ hne
        exact (pairwiseDisjoint_child_subtrees hT o j hc₁ hc₂ hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hbi_inter :
          strictDescendants hT o j ∩ interWDs hT o =
            (hT.childrenFinset o j).biUnion
              (fun c ↦ insert c (strictDescendants hT o c) ∩ interWDs hT o) := by
        rw [strictDescendants_eq_biUnion_children hT o j, Finset.biUnion_inter]
      have hsum_noise :
          (∑ c ∈ hT.childrenFinset o j,
            ∑ m ∈ insert c (strictDescendants hT o c) ∩ interWDs hT o,
              effChannel hT h j m * n m) =
              ∑ m ∈ strictDescendants hT o j ∩ interWDs hT o,
                effChannel hT h j m * n m := by
        rw [hbi_inter, Finset.sum_biUnion hdisj_inter]
      have hj_not_desc : j ∉ strictDescendants hT o j := by
        simp [mem_strictDescendants_iff]
      have hins_sig :
          (∑ i ∈ insert j (strictDescendants hT o j), η i * a i) =
            η j * a j + ∑ i ∈ strictDescendants hT o j, η i * a i :=
        Finset.sum_insert hj_not_desc
      have hj_not_desc_inter : j ∉ strictDescendants hT o j ∩ interWDs hT o := by
        simp [hj_not_desc]
      have hins_inter :
          insert j (strictDescendants hT o j) ∩ interWDs hT o =
            insert j (strictDescendants hT o j ∩ interWDs hT o) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hinter_x⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hinter_x⟩
        · rintro (rfl | ⟨hx, hinter_x⟩)
          · exact ⟨Or.inl rfl, hinter⟩
          · exact ⟨Or.inr hx, hinter_x⟩
      rw [hsum_sig, hsum_noise, hins_sig, hins_inter,
        Finset.sum_insert hj_not_desc_inter, effChannel_self, one_mul]
      ring

/-- Closed-form subtree expansion of the received signal `y_j` at an intermediate WD
`j \in \mathcal{K}_{\mathrm{inter}}` (`\eqref{eq.y-j}`). -/
theorem interRxSignal_eq_expanded {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a n : V → ℂ) {j : V} (hj : j ∈ interWDs hT o) :
    interRxSignal hT h o η a n j =
      (∑ i ∈ strictDescendants hT o j,
        (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) * η i * a i) +
        (∑ m ∈ strictDescendants hT o j ∩ interWDs hT o, effChannel hT h j m * n m) + n j := by
  have hjo : j ≠ o := ((mem_interWDs_iff hT).mp hj).1
  have htx := interTxSignal_eq_unified hT hchan η a n hjo
  rw [interTxSignal_of_inter hT h o η a n hj, leafTxSignal_def] at htx
  have hj_not_desc : j ∉ strictDescendants hT o j := by
    simp [mem_strictDescendants_iff]
  have hj_not_desc_inter : j ∉ strictDescendants hT o j ∩ interWDs hT o := by
    simp [hj_not_desc]
  have hins_inter :
      insert j (strictDescendants hT o j) ∩ interWDs hT o =
        insert j (strictDescendants hT o j ∩ interWDs hT o) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hinter_x⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hinter_x⟩
    · rintro (rfl | ⟨hx, hinter_x⟩)
      · exact ⟨Or.inl rfl, hj⟩
      · exact ⟨Or.inr hx, hinter_x⟩
  rw [Finset.sum_insert hj_not_desc, hins_inter, Finset.sum_insert hj_not_desc_inter,
    effChannel_self, one_mul, mul_add] at htx
  have hsum_eq :
      (∑ i ∈ strictDescendants hT o j,
        (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) * η i * a i) =
      (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) *
        ∑ i ∈ strictDescendants hT o j, η i * a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq]
  linear_combination htx

/-- Closed-form subtree expansion of the transmit signal `x_j` at an intermediate WD
`j \in \mathcal{K}_{\mathrm{inter}}` (`\eqref{eq.x-j}`). -/
theorem interTxSignal_eq_expanded {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a n : V → ℂ) {j : V} (hj : j ∈ interWDs hT o) :
    interTxSignal hT h o η a n j =
      (∑ i ∈ strictDescendants hT o j,
        (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) * η i * a i) +
        (star (effChannel hT h o j) / ((‖effChannel hT h o j‖ ^ 2 : ℝ) : ℂ)) * η j * a j +
        (∑ m ∈ strictDescendants hT o j ∩ interWDs hT o, effChannel hT h j m * n m) + n j := by
  rw [interTxSignal_of_inter hT h o η a n hj, interRxSignal_eq_expanded hT hchan η a n hj,
    leafTxSignal_def]
  ring

/-- Aggregate effective noise `\tilde{n} = \sum_{j \in \mathcal{K}_{\mathrm{inter}}}
h_{j \to o} n_j + n_o` accumulated at destination WD `o` (`Section III-B.3`, L322). -/
noncomputable def aggNoise {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (n : V → ℂ) : ℂ :=
  (∑ j ∈ interWDs hT o, effChannel hT h o j * n j) + n o

theorem aggNoise_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (n : V → ℂ) :
    aggNoise hT h o n = (∑ j ∈ interWDs hT o, effChannel hT h o j * n j) + n o := by
  unfold aggNoise; rfl

/-- Received signal `y_o = \gamma^{-1} (\sum_{c \in \mathcal{N}_o} h_{o, c} x_c + n_o)`
after receive filtering at destination WD `o` (`\eqref{eq.L-OTA}`). -/
noncomputable def rootRxSignal {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (γ : ℝ) : ℂ :=
  ((γ : ℂ))⁻¹ *
    ((∑ c ∈ hT.childrenFinset o o, h o c * interTxSignal hT h o η a n c) + n o)

theorem rootRxSignal_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (γ : ℝ) :
    rootRxSignal hT h o η a n γ =
      ((γ : ℂ))⁻¹ *
        ((∑ c ∈ hT.childrenFinset o o, h o c * interTxSignal hT h o η a n c) + n o) := by
  unfold rootRxSignal; rfl

/-- Reconstructed aggregated IVA `\hat{a} = y_o + a_o` at destination WD `o`
(`\eqref{eq.a-hat}`). -/
noncomputable def reconstructedIVA {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (γ : ℝ) : ℂ :=
  rootRxSignal hT h o η a n γ + a o

theorem reconstructedIVA_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (η a n : V → ℂ) (γ : ℝ) :
    reconstructedIVA hT h o η a n γ = rootRxSignal hT h o η a n γ + a o := by
  unfold reconstructedIVA; rfl

/-- End-to-end expansion of the root received signal (`\eqref{eq.L-OTA}`):
`y_o = \sum_{i \neq o} (\eta_i / \gamma) a_i + \gamma^{-1} \tilde{n}`. -/
theorem rootRxSignal_eq_expanded {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a n : V → ℂ) (γ : ℝ) :
    rootRxSignal hT h o η a n γ =
      (∑ i ∈ Finset.univ.erase o, (η i / (γ : ℂ)) * a i) +
        ((γ : ℂ))⁻¹ * aggNoise hT h o n := by
  rw [rootRxSignal_def, aggNoise_def]
  have hch_eq : ∀ c ∈ hT.childrenFinset o o,
      h o c * interTxSignal hT h o η a n c =
        (∑ i ∈ insert c (strictDescendants hT o c), η i * a i) +
          ∑ m ∈ insert c (strictDescendants hT o c) ∩ interWDs hT o,
            effChannel hT h o m * n m := by
    intro c hc
    have hchild : hT.IsChild o o c :=
      (SimpleGraph.IsTree.mem_childrenFinset_iff hT).mp hc
    rw [interTxSignal_eq_unified hT hchan η a n hchild.ne_root, mul_add, ← mul_assoc,
      hop_mul_inv_effChannel_eq hT h hchild (hchan c hchild.ne_root), effChannel_self]
    simp only [star_one, norm_one, one_pow, Complex.ofReal_one, div_one, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_anc_c : hT.IsAncestor o c m := by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hm).1 with rfl | hdesc
      · exact hT.isAncestor_refl o m
      · exact ((mem_strictDescendants_iff hT).mp hdesc).1
    have hsplit : effChannel hT h o m = effChannel hT h c m * effChannel hT h o c :=
      effChannel_mul_of_isAncestor hT h hm_anc_c
    have hoc : effChannel hT h o c = h o c := by
      rw [effChannel_of_isChild hT h hchild, effChannel_self, mul_one]
    rw [hsplit, hoc]
    ring
  have hdesc_root : strictDescendants hT o o = Finset.univ.erase o := by
    ext v
    simp [mem_strictDescendants_iff]
  have hinter_sub : interWDs hT o ⊆ Finset.univ.erase o := fun x hx ↦
    Finset.mem_erase.mpr ⟨((mem_interWDs_iff hT).mp hx).1, Finset.mem_univ x⟩
  have hdisj_inter :
      ((hT.childrenFinset o o : Set V)).PairwiseDisjoint
        (fun c ↦ insert c (strictDescendants hT o c) ∩ interWDs hT o) := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact (pairwiseDisjoint_child_subtrees hT o o hc₁ hc₂ hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [Finset.sum_congr rfl hch_eq, Finset.sum_add_distrib,
    ← Finset.sum_biUnion (pairwiseDisjoint_child_subtrees hT o o),
    ← Finset.sum_biUnion hdisj_inter, ← strictDescendants_eq_biUnion_children hT o o,
    ← Finset.biUnion_inter, ← strictDescendants_eq_biUnion_children hT o o,
    hdesc_root, Finset.inter_eq_right.mpr hinter_sub, add_assoc, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Error decomposition (`\eqref{eq.error}`):
`\hat{a} - \sum_i a_i = \sum_{i \neq o} (\eta_i / \gamma - 1) a_i + \gamma^{-1} \tilde{n}`. -/
theorem reconstructedIVA_eq_expanded {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a n : V → ℂ) (γ : ℝ) :
    reconstructedIVA hT h o η a n γ - ∑ i : V, a i =
      (∑ i ∈ Finset.univ.erase o, (η i / (γ : ℂ) - 1) * a i) +
        ((γ : ℂ))⁻¹ * aggNoise hT h o n := by
  rw [reconstructedIVA_def, rootRxSignal_eq_expanded hT hchan η a n γ,
    ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ o)]
  have hsub :
      (∑ i ∈ Finset.univ.erase o, (η i / (γ : ℂ)) * a i) -
        ∑ i ∈ Finset.univ.erase o, a i =
          ∑ i ∈ Finset.univ.erase o, (η i / (γ : ℂ) - 1) * a i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linear_combination hsub

end ProtocolExpansion

/-! ### Section III-A & Remark 1: Digital QAM vs Multi-Level OTA Resource Blocks -/

section ResourceComparison

/-- Discrete complex message generated by uniform `Q`-bit quantization of real and imaginary
parts over `[0, A]` (Eq. `(4)`, L224). -/
noncomputable def uniformQuantizeBitSum (A : ℝ) (Q : ℕ) (bR bI : Fin Q → Fin 2) : ℂ :=
  let Δ : ℝ := A / ((2 : ℝ) ^ Q - 1)
  ⟨∑ q : Fin Q, ((bR q).1 : ℝ) * (2 : ℝ) ^ (-(q.1 + 1 : ℤ)) * Δ,
    ∑ q : Fin Q, ((bI q).1 : ℝ) * (2 : ℝ) ^ (-(q.1 + 1 : ℤ)) * Δ⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of radio resource blocks `2 \sum_{i \neq o} \mathrm{dist}_T(o, i)` required by the
conventional multihop digital QAM scheme in the Shuffle phase (Sec. III-A, L233). -/
noncomputable def digitalResourceBlocks (T : SimpleGraph V) (o : V) : ℕ :=
  2 * ∑ i ∈ Finset.univ.erase o, T.dist o i

/-- Number of radio resource blocks `L = \max_{v \in V} \mathrm{dist}_T(o, v)` required by the
proposed multi-level OTA aggregation protocol (Sec. III-B & Remark 1, L256, L325). -/
noncomputable def otaResourceBlocks (T : SimpleGraph V) (o : V) : ℕ :=
  Finset.univ.sup fun v ↦ T.dist o v

/-- Multi-level OTA uses at most as many resource blocks as multihop digital QAM (`Remark 1`). -/
theorem otaResourceBlocks_le_digitalResourceBlocks (T : SimpleGraph V) (o : V) :
    otaResourceBlocks T o ≤ digitalResourceBlocks T o := by
  unfold otaResourceBlocks digitalResourceBlocks
  have hsup : (Finset.univ.sup fun v ↦ T.dist o v) ≤ ∑ i ∈ Finset.univ.erase o, T.dist o i := by
    refine Finset.sup_le fun v _ ↦ ?_
    by_cases hvo : v = o
    · subst hvo
      simp
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hvo, Finset.mem_univ v⟩)
  omega

/-- On any nontrivial tree `(T, o)`, multi-level OTA requires strictly fewer resource blocks than
multihop digital QAM (`Remark 1`). -/
theorem otaResourceBlocks_lt_digitalResourceBlocks [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    otaResourceBlocks T o < digitalResourceBlocks T o := by
  obtain ⟨w, hwo⟩ := exists_ne o
  have hpos_w : 0 < T.dist o w := hT.connected.pos_dist_of_ne hwo.symm
  have hle_sum : T.dist o w ≤ ∑ i ∈ Finset.univ.erase o, T.dist o i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hwo, Finset.mem_univ w⟩)
  have hsup : (Finset.univ.sup fun v ↦ T.dist o v) ≤ ∑ i ∈ Finset.univ.erase o, T.dist o i := by
    refine Finset.sup_le fun v _ ↦ ?_
    by_cases hvo : v = o
    · subst hvo
      simp
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hvo, Finset.mem_univ v⟩)
  unfold otaResourceBlocks digitalResourceBlocks
  omega

omit [DecidableEq V] in
/-- `otaResourceBlocks T o` coincides with `maxTreeDepth T o` from `NetworkTopology`. -/
theorem otaResourceBlocks_eq_maxTreeDepth (T : SimpleGraph V) (o : V) :
    otaResourceBlocks T o = maxTreeDepth T o := by
  unfold otaResourceBlocks
  rw [maxTreeDepth_def]

end ResourceComparison

/-! ### Section IV-A: Probabilistic AWGN MSE Derivation -/

section ProbabilisticMSE

open MeasureTheory

private theorem mul_star_self_eq_normSq_ofReal (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply]
  ring

private theorem normSq_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 =
      (∑ i ∈ s, ‖f i‖ ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, (f i * star (f j)).re := by
  have hcomplex :
      ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) +
          ∑ i ∈ s, ∑ j ∈ s.erase i, f i * star (f j) := by
    rw [← mul_star_self_eq_normSq_ofReal, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase s (fun j ↦ f i * star (f j)) hi,
      mul_star_self_eq_normSq_ofReal]
  have hre := congrArg Complex.re hcomplex
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] using hre

private theorem normSq_add_eq (z₁ z₂ : ℂ) :
    ‖z₁ + z₂‖ ^ 2 = ‖z₁‖ ^ 2 + 2 * (z₁ * star z₂).re + ‖z₂‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem integrable_sum {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_mul_star_of_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X Y : Ω → ℂ} (hmX : AEStronglyMeasurable X μ) (hmY : AEStronglyMeasurable Y μ)
    (hintX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hintY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ X ω * star (Y ω)) μ := by
  refine Integrable.mono' ((hintX.add hintY).div_const 2) (hmX.mul hmY.star) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_star]
  have hamgm : 2 * (‖X ω‖ * ‖Y ω‖) ≤ ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2 := by
    have hsq := sq_nonneg (‖X ω‖ - ‖Y ω‖)
    nlinarith
  linarith

private theorem integral_normSq_weighted_sum {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (c : ι → ℂ) {n : ι → Ω → ℂ} {σ_sq : ι → ℝ}
    (hint1 : ∀ j, Integrable (n j) μ)
    (hint2 : ∀ j, Integrable (fun ω ↦ ‖n j ω‖ ^ 2) μ)
    (huncorr : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, n j₁ ω * star (n j₂ ω) ∂μ = 0)
    (hvar : ∀ j, ∫ ω, ‖n j ω‖ ^ 2 ∂μ = σ_sq j) :
    ∫ ω, ‖∑ j ∈ s, c j * n j ω‖ ^ 2 ∂μ = ∑ j ∈ s, ‖c j‖ ^ 2 * σ_sq j := by
  classical
  simp_rw [normSq_finset_sum]
  have hint_diag : ∀ j ∈ s, Integrable (fun ω ↦ ‖c j * n j ω‖ ^ 2) μ := by
    intro j _
    simp_rw [norm_mul, mul_pow]
    exact (hint2 j).const_mul _
  have hint_off_c : ∀ j₁ ∈ s, ∀ j₂ ∈ s.erase j₁,
      Integrable (fun ω ↦ (c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)) μ := by
    intro j₁ _ j₂ _
    have heq : (fun ω ↦ (c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)) =
        fun ω ↦ (c j₁ * star (c j₂)) * (n j₁ ω * star (n j₂ ω)) := by
      ext ω
      rw [star_mul]
      ring
    rw [heq]
    exact (integrable_mul_star_of_sq μ (hint1 j₁).aestronglyMeasurable
      (hint1 j₂).aestronglyMeasurable (hint2 j₁) (hint2 j₂)).const_mul _
  have hint_off : ∀ j₁ ∈ s, ∀ j₂ ∈ s.erase j₁,
      Integrable (fun ω ↦ ((c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)).re) μ := fun j₁ hj₁ j₂ hj₂ ↦
    Complex.reCLM.integrable_comp (hint_off_c j₁ hj₁ j₂ hj₂)
  have hoff_inner :
      (∑ j₁ ∈ s, ∫ ω, ∑ j₂ ∈ s.erase j₁, ((c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)).re ∂μ) =
        ∑ j₁ ∈ s, ∑ j₂ ∈ s.erase j₁,
          ∫ ω, ((c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)).re ∂μ :=
    Finset.sum_congr rfl fun j₁ hj₁ ↦ integral_sum μ (s.erase j₁) (hint_off j₁ hj₁)
  rw [integral_add (integrable_sum μ s hint_diag)
      (integrable_sum μ s fun j₁ hj₁ ↦ integrable_sum μ (s.erase j₁) (hint_off j₁ hj₁)),
    integral_sum μ s hint_diag,
    integral_sum μ s (fun j₁ hj₁ ↦ integrable_sum μ (s.erase j₁) (hint_off j₁ hj₁)),
    hoff_inner]
  have hdiag_val :
      (∑ j ∈ s, ∫ ω, ‖c j * n j ω‖ ^ 2 ∂μ) = ∑ j ∈ s, ‖c j‖ ^ 2 * σ_sq j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [norm_mul, mul_pow]
    rw [integral_const_mul, hvar j]
  have hoff_val :
      (∑ j₁ ∈ s, ∑ j₂ ∈ s.erase j₁,
        ∫ ω, ((c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)).re ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
    have hne : j₁ ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm (hint_off_c j₁ hj₁ j₂ hj₂)]
    have heq : (fun ω ↦ (c j₁ * n j₁ ω) * star (c j₂ * n j₂ ω)) =
        fun ω ↦ (c j₁ * star (c j₂)) * (n j₁ ω * star (n j₂ ω)) := by
      ext ω
      rw [star_mul]
      ring
    rw [heq, integral_const_mul, huncorr j₁ j₂ hne, mul_zero, map_zero]
  rw [hdiag_val, hoff_val, add_zero]

private theorem integral_normSq_const_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : ℂ) {Z : Ω → ℂ}
    (hintZ : Integrable Z μ) (hintZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ)
    (hmeanZ : ∫ ω, Z ω ∂μ = 0) :
    ∫ ω, ‖D + Z ω‖ ^ 2 ∂μ = ‖D‖ ^ 2 + ∫ ω, ‖Z ω‖ ^ 2 ∂μ := by
  simp_rw [normSq_add_eq]
  have hint_cross_c : Integrable (fun ω ↦ D * star (Z ω)) μ :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hintZ).const_mul D
  have hint_cross : Integrable (fun ω ↦ 2 * (D * star (Z ω)).re) μ :=
    (Complex.reCLM.integrable_comp hint_cross_c).const_mul 2
  have h1 : ∫ ω, (‖D‖ ^ 2 + 2 * (D * star (Z ω)).re) + ‖Z ω‖ ^ 2 ∂μ =
      (∫ ω, ‖D‖ ^ 2 + 2 * (D * star (Z ω)).re ∂μ) + ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    integral_add ((integrable_const (‖D‖ ^ 2)).add hint_cross) hintZ2
  have h2 : ∫ ω, ‖D‖ ^ 2 + 2 * (D * star (Z ω)).re ∂μ =
      (∫ _ : Ω, ‖D‖ ^ 2 ∂μ) + ∫ ω, 2 * (D * star (Z ω)).re ∂μ :=
    integral_add (integrable_const (‖D‖ ^ 2)) hint_cross
  have hstar : ∫ ω, star (Z ω) ∂μ = 0 := by
    change ∫ ω, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (Z ω) ∂μ = 0
    rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hintZ, hmeanZ, map_zero]
  have hre0 : ∫ ω, (D * star (Z ω)).re ∂μ = 0 := by
    simp_rw [← Complex.reCLM_apply]
    rw [Complex.reCLM.integral_comp_comm hint_cross_c, integral_const_mul, hstar,
      mul_zero, map_zero]
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul, hre0,
    mul_zero, add_zero]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Effective aggregate noise variance `\sigma^2 = \sum_{j \in \mathcal{K}_{\mathrm{inter}}}
|h_{j \to o}|^2 \sigma_j^2 + \sigma_o^2` at destination WD `o` (`Section III-B.3`, L322). -/
noncomputable def effNoiseVar {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (σ_sq : V → ℝ) : ℝ :=
  (∑ j ∈ interWDs hT o, ‖effChannel hT h o j‖ ^ 2 * σ_sq j) + σ_sq o

theorem effNoiseVar_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (σ_sq : V → ℝ) :
    effNoiseVar hT h o σ_sq =
      (∑ j ∈ interWDs hT o, ‖effChannel hT h o j‖ ^ 2 * σ_sq j) + σ_sq o := by
  unfold effNoiseVar; rfl

/-- Second moment `\mathbb{E}[|\tilde{n}|^2] = \sum_{j \in \mathcal{K}_{\mathrm{inter}}}
|h_{j \to o}|^2 \sigma_j^2 + \sigma_o^2` of the aggregate AWGN `\tilde{n}` (`Section III-B.3` &
`Section IV-A`, L322, L356). -/
theorem aggNoise_normSq_integral_eq {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : V → Ω → ℂ} {σ_sq : V → ℝ}
    (hint1 : ∀ j, Integrable (n j) μ)
    (hint2 : ∀ j, Integrable (fun ω ↦ ‖n j ω‖ ^ 2) μ)
    (huncorr : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, n j₁ ω * star (n j₂ ω) ∂μ = 0)
    (hvar : ∀ j, ∫ ω, ‖n j ω‖ ^ 2 ∂μ = σ_sq j) :
    ∫ ω, ‖aggNoise hT h o (fun j ↦ n j ω)‖ ^ 2 ∂μ = effNoiseVar hT h o σ_sq := by
  have ho_not_inter : o ∉ interWDs hT o := by
    simp [mem_interWDs_iff]
  have hagg_eq : ∀ ω, aggNoise hT h o (fun j ↦ n j ω) =
      ∑ j ∈ insert o (interWDs hT o), effChannel hT h o j * n j ω := by
    intro ω
    rw [aggNoise_def, Finset.sum_insert ho_not_inter, effChannel_self, one_mul, add_comm]
  have hvar_eq : effNoiseVar hT h o σ_sq =
      ∑ j ∈ insert o (interWDs hT o), ‖effChannel hT h o j‖ ^ 2 * σ_sq j := by
    rw [effNoiseVar_def, Finset.sum_insert ho_not_inter, effChannel_self, norm_one, one_pow,
      one_mul, add_comm]
  simp_rw [hagg_eq]
  rw [hvar_eq]
  exact integral_normSq_weighted_sum μ (insert o (interWDs hT o))
    (fun j ↦ effChannel hT h o j) hint1 hint2 huncorr hvar

/-- Computation MSE identity (`\eqref{eq.MSE}`, L350–355):
`\mathbb{E}[|\hat{a} - \sum_i a_i|^2] = |\gamma^{-1} \bm\eta^T \bm a - \bm 1^T \bm a|^2 +
\sigma^2 / \gamma^2`. -/
theorem reconstructedIVA_mse_integral_eq {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a : V → ℂ) {γ : ℝ} (hγ : γ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : V → Ω → ℂ} {σ_sq : V → ℝ}
    (hint1 : ∀ j, Integrable (n j) μ)
    (hint2 : ∀ j, Integrable (fun ω ↦ ‖n j ω‖ ^ 2) μ)
    (hmean : ∀ j, ∫ ω, n j ω ∂μ = 0)
    (huncorr : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, n j₁ ω * star (n j₂ ω) ∂μ = 0)
    (hvar : ∀ j, ∫ ω, ‖n j ω‖ ^ 2 ∂μ = σ_sq j) :
    ∫ ω, ‖reconstructedIVA hT h o η a (fun j ↦ n j ω) γ - ∑ i : V, a i‖ ^ 2 ∂μ =
      mseObj (fun i : {i : V // i ≠ o} ↦ a i.1) (effNoiseVar hT h o σ_sq)
        (fun i : {i : V // i ≠ o} ↦ η i.1) γ := by
  let D : ℂ := ∑ i ∈ Finset.univ.erase o, (η i / (γ : ℂ) - 1) * a i
  let Z : Ω → ℂ := fun ω ↦ ((γ : ℂ))⁻¹ * aggNoise hT h o (fun j ↦ n j ω)
  have herr : ∀ ω, reconstructedIVA hT h o η a (fun j ↦ n j ω) γ - ∑ i : V, a i = D + Z ω :=
    fun ω ↦ reconstructedIVA_eq_expanded hT hchan η a (fun j ↦ n j ω) γ
  have hint_agg : Integrable (fun ω ↦ aggNoise hT h o (fun j ↦ n j ω)) μ := by
    simp_rw [aggNoise_def]
    exact (integrable_sum μ _ fun j _ ↦ (hint1 j).const_mul _).add (hint1 o)
  have hintZ : Integrable Z μ := hint_agg.const_mul _
  have hint_agg2 : Integrable (fun ω ↦ ‖aggNoise hT h o (fun j ↦ n j ω)‖ ^ 2) μ := by
    have hZ_sum : ∀ ω, aggNoise hT h o (fun j ↦ n j ω) =
        ∑ j ∈ insert o (interWDs hT o), effChannel hT h o j * n j ω := by
      intro ω
      have ho_not : o ∉ interWDs hT o := by simp [mem_interWDs_iff]
      rw [aggNoise_def, Finset.sum_insert ho_not, effChannel_self, one_mul, add_comm]
    simp_rw [hZ_sum, normSq_finset_sum]
    refine (integrable_sum μ _ fun j _ ↦ ?_).add
      (integrable_sum μ _ fun j₁ _ ↦ integrable_sum μ _ fun j₂ _ ↦ ?_)
    · simp_rw [norm_mul, mul_pow]
      exact (hint2 j).const_mul _
    · have heq : (fun ω ↦ ((effChannel hT h o j₁ * n j₁ ω) *
          star (effChannel hT h o j₂ * n j₂ ω)).re) =
          fun ω ↦ ((effChannel hT h o j₁ * star (effChannel hT h o j₂)) *
            (n j₁ ω * star (n j₂ ω))).re := by
        ext ω
        rw [star_mul]
        congr 1
        ring
      rw [heq]
      exact Complex.reCLM.integrable_comp
        ((integrable_mul_star_of_sq μ (hint1 j₁).aestronglyMeasurable
          (hint1 j₂).aestronglyMeasurable (hint2 j₁) (hint2 j₂)).const_mul _)
  have hintZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
    simp_rw [Z, norm_mul, mul_pow]
    exact hint_agg2.const_mul _
  have hmeanZ : ∫ ω, Z ω ∂μ = 0 := by
    simp_rw [Z, aggNoise_def]
    rw [integral_const_mul, integral_add (integrable_sum μ _ fun j _ ↦ (hint1 j).const_mul _)
      (hint1 o), integral_sum μ _ fun j _ ↦ (hint1 j).const_mul _]
    simp [integral_const_mul, hmean]
  simp_rw [herr]
  rw [integral_normSq_const_add μ D hintZ hintZ2 hmeanZ, mseObj_def]
  have hZ2_int : ∫ ω, ‖Z ω‖ ^ 2 ∂μ = effNoiseVar hT h o σ_sq / γ ^ 2 := by
    simp_rw [Z, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
    rw [integral_const_mul, aggNoise_normSq_integral_eq hT h o μ hint1 hint2 huncorr hvar]
    field_simp [hγ]
  have hD_eq : D =
      ((γ : ℂ))⁻¹ * (∑ i : {i : V // i ≠ o}, η i.1 * a i.1) - ∑ i : {i : V // i ≠ o}, a i.1 := by
    have hmem_iff : ∀ i : V, i ∈ Finset.univ.erase o ↔ i ≠ o := fun i ↦ by simp
    have hsub1 : (∑ i : {i : V // i ≠ o}, η i.1 * a i.1) =
        ∑ i ∈ Finset.univ.erase o, η i * a i :=
      (Finset.sum_subtype (Finset.univ.erase o) hmem_iff (fun i ↦ η i * a i)).symm
    have hsub2 : (∑ i : {i : V // i ≠ o}, a i.1) = ∑ i ∈ Finset.univ.erase o, a i :=
      (Finset.sum_subtype (Finset.univ.erase o) hmem_iff (fun i ↦ a i)).symm
    rw [hsub1, hsub2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_inv_mul]
    ring
  rw [hZ2_int, hD_eq]

end ProbabilisticMSE

/-! ### Section IV-B: Source WDs' Transmit Power Constraints (Lemma 2) -/

section PowerConstraints

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subtree support vector `\bm{b}_i \in \mathbb{C}^{K-1}` for source WD `i` (`Section IV-B`,
L366): entry `j` equals `a_i` if `j \in \{i\} \cup \mathcal{N}_i^+`, and `0` otherwise. -/
noncomputable def powerSupportVec {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (a : V → ℂ) (i j : V) : ℂ :=
  if j ∈ insert i (strictDescendants hT o i) then a i else 0

theorem powerSupportVec_def {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (a : V → ℂ) (i j : V) :
    powerSupportVec hT o a i j =
      if j ∈ insert i (strictDescendants hT o i) then a i else 0 := by
  unfold powerSupportVec; rfl

/-- Sum of entries `\bm{1}_{K-1}^T \bm{b}_i` of the support vector `\bm{b}_i` for `i \neq o`. -/
theorem sum_powerSupportVec_eq {T : SimpleGraph V} (hT : T.IsTree) {o i : V} (hio : i ≠ o)
    (a : V → ℂ) :
    ∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j =
      ((insert i (strictDescendants hT o i)).card : ℂ) * a i := by
  simp_rw [powerSupportVec_def, ← Finset.sum_filter]
  have hsub : insert i (strictDescendants hT o i) ⊆ Finset.univ.erase o := by
    intro j hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    rcases Finset.mem_insert.mp hj with rfl | hdesc
    · exact hio rfl
    · exact hio (hT.isAncestor_root_iff.mp ((mem_strictDescendants_iff hT).mp hdesc).1)
  have hfilt : (Finset.univ.erase o).filter (fun j ↦ j ∈ insert i (strictDescendants hT o i)) =
      insert i (strictDescendants hT o i) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Effective transmit power budget `\bar{P}_i` of source WD `i` (`\eqref{eq.bar-power}`,
L367): equal to `P_i` for leaf WDs and
`P_i - \sum_{j \in \mathcal{N}_i^+ \cap \mathcal{K}_{\mathrm{inter}}} |h_{j \to i}|^2 \sigma_j^2 -
\sigma_i^2` for intermediate WDs. -/
noncomputable def effPowerBudget {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (P σ_sq : V → ℝ) (i : V) : ℝ :=
  if i ∈ leafWDs hT o then P i
  else P i -
    (∑ j ∈ strictDescendants hT o i ∩ interWDs hT o, ‖effChannel hT h i j‖ ^ 2 * σ_sq j) -
    σ_sq i

theorem effPowerBudget_of_leaf {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (P σ_sq : V → ℝ) {i : V} (hi : i ∈ leafWDs hT o) :
    effPowerBudget hT h o P σ_sq i = P i := by
  unfold effPowerBudget
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim

theorem effPowerBudget_of_inter {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (P σ_sq : V → ℝ) {i : V} (hi : i ∈ interWDs hT o) :
    effPowerBudget hT h o P σ_sq i =
      P i -
        (∑ j ∈ strictDescendants hT o i ∩ interWDs hT o, ‖effChannel hT h i j‖ ^ 2 * σ_sq j) -
        σ_sq i := by
  unfold effPowerBudget
  have hnot : i ∉ leafWDs hT o :=
    Finset.disjoint_right.mp (disjoint_leafWDs_interWDs hT o) hi
  exact ite_eq_right_iff.mpr fun hleaf ↦ (hnot hleaf).elim

/-- Decoupled transmit coefficient power bound
`(|h_{i \to o}|^2 / |\bm{1}^T \bm{b}_i|^2) \bar{P}_i` for source WD `i`
(`Lemma 2`, `\eqref{eq:power-x}`, L379). -/
noncomputable def decoupledPowerBound {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (a : V → ℂ) (P σ_sq : V → ℝ) (i : V) : ℝ :=
  (‖effChannel hT h o i‖ ^ 2 / ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2) *
    effPowerBudget hT h o P σ_sq i

theorem decoupledPowerBound_def {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    (h : V → V → ℂ) (o : V) (a : V → ℂ) (P σ_sq : V → ℝ) (i : V) :
    decoupledPowerBound hT h o a P σ_sq i =
      (‖effChannel hT h o i‖ ^ 2 / ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2) *
        effPowerBudget hT h o P σ_sq i := by
  unfold decoupledPowerBound; rfl

/-- Lemma 2 (`\label{lem:Tx-power}`, leaf case): for a leaf WD `i \in \mathcal{K}_{\mathrm{leaf}}`,
the transmit power constraint `|x_i|^2 \le P_i` (`\eqref{eq.power-x-leaf}`) is equivalent to
`|\eta_i|^2 \le (|h_{i \to o}|^2 / |\bm{1}^T \bm{b}_i|^2) \bar{P}_i`. -/
theorem leaf_txPower_iff {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (a η : V → ℂ) (P σ_sq : V → ℝ) {i : V}
    (hi : i ∈ leafWDs hT o) (hchan : effChannel hT h o i ≠ 0) (ha : a i ≠ 0) :
    ‖leafTxSignal hT h o η a i‖ ^ 2 ≤ P i ↔
      ‖η i‖ ^ 2 ≤ decoupledPowerBound hT h o a P σ_sq i := by
  have hio : i ≠ o := ((mem_leafWDs_iff hT).mp hi).1
  have hch_pos : 0 < ‖effChannel hT h o i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hchan)
  have ha_pos : 0 < ‖a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hinv_norm :
      ‖star (effChannel hT h o i) / ((‖effChannel hT h o i‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
        (‖effChannel hT h o i‖ ^ 2)⁻¹ := by
    rw [norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), div_pow, sq (‖effChannel hT h o i‖ ^ 2)]
    have hne : ‖effChannel hT h o i‖ ^ 2 ≠ 0 := hch_pos.ne'
    field_simp [hne]
  have htx_norm : ‖leafTxSignal hT h o η a i‖ ^ 2 =
      (‖effChannel hT h o i‖ ^ 2)⁻¹ * ‖η i‖ ^ 2 * ‖a i‖ ^ 2 := by
    rw [leafTxSignal_def, norm_mul, norm_mul, mul_pow, mul_pow, hinv_norm]
  have hb_sum : ∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j = a i := by
    rw [sum_powerSupportVec_eq hT hio a, strictDescendants_eq_empty_of_mem_leafWDs hT hi]
    simp
  rw [htx_norm, decoupledPowerBound_def, effPowerBudget_of_leaf hT h o P σ_sq hi, hb_sum]
  constructor
  · intro hle
    calc
      ‖η i‖ ^ 2 = ((‖effChannel hT h o i‖ ^ 2)⁻¹ * ‖η i‖ ^ 2 * ‖a i‖ ^ 2) *
          (‖effChannel hT h o i‖ ^ 2 / ‖a i‖ ^ 2) := by
        field_simp [hch_pos.ne', ha_pos.ne']
      _ ≤ P i * (‖effChannel hT h o i‖ ^ 2 / ‖a i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg hch_pos.le ha_pos.le)
      _ = (‖effChannel hT h o i‖ ^ 2 / ‖a i‖ ^ 2) * P i := mul_comm _ _
  · intro hle
    calc
      (‖effChannel hT h o i‖ ^ 2)⁻¹ * ‖η i‖ ^ 2 * ‖a i‖ ^ 2
        ≤ (‖effChannel hT h o i‖ ^ 2)⁻¹ *
            ((‖effChannel hT h o i‖ ^ 2 / ‖a i‖ ^ 2) * P i) * ‖a i‖ ^ 2 := by
          gcongr
      _ = P i := by field_simp [hch_pos.ne', ha_pos.ne']

/-- Expected transmit power `\mathbb{E}[|x_i|^2]` of an intermediate WD
`i \in \mathcal{K}_{\mathrm{inter}}` under uncorrelated zero-mean AWGN (`\eqref{eq.power-x-inter}`,
L310). -/
theorem inter_expected_txPower_eq {T : SimpleGraph V} (hT : T.IsTree) [T.LocallyFinite]
    {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a : V → ℂ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : V → Ω → ℂ} {σ_sq : V → ℝ}
    (hint1 : ∀ j, Integrable (n j) μ)
    (hint2 : ∀ j, Integrable (fun ω ↦ ‖n j ω‖ ^ 2) μ)
    (hmean : ∀ j, ∫ ω, n j ω ∂μ = 0)
    (huncorr : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, n j₁ ω * star (n j₂ ω) ∂μ = 0)
    (hvar : ∀ j, ∫ ω, ‖n j ω‖ ^ 2 ∂μ = σ_sq j)
    {i : V} (hi : i ∈ interWDs hT o) :
    ∫ ω, ‖interTxSignal hT h o η a (fun j ↦ n j ω) i‖ ^ 2 ∂μ =
      (‖∑ j ∈ insert i (strictDescendants hT o i), η j * a j‖ ^ 2) / ‖effChannel hT h o i‖ ^ 2 +
        (∑ m ∈ strictDescendants hT o i ∩ interWDs hT o, ‖effChannel hT h i m‖ ^ 2 * σ_sq m) +
        σ_sq i := by
  have hio : i ≠ o := ((mem_interWDs_iff hT).mp hi).1
  have hi_not_desc : i ∉ strictDescendants hT o i := by simp [mem_strictDescendants_iff]
  have hi_not_desc_inter : i ∉ strictDescendants hT o i ∩ interWDs hT o := by simp [hi_not_desc]
  let S : ℂ := (star (effChannel hT h o i) / ((‖effChannel hT h o i‖ ^ 2 : ℝ) : ℂ)) *
    ∑ j ∈ insert i (strictDescendants hT o i), η j * a j
  let N : Ω → ℂ := fun ω ↦
    ∑ m ∈ insert i (strictDescendants hT o i ∩ interWDs hT o), effChannel hT h i m * n m ω
  have htx_eq : ∀ ω, interTxSignal hT h o η a (fun j ↦ n j ω) i = S + N ω := by
    intro ω
    rw [interTxSignal_eq_unified hT hchan η a (fun j ↦ n j ω) hio]
    have hins : insert i (strictDescendants hT o i) ∩ interWDs hT o =
        insert i (strictDescendants hT o i ∩ interWDs hT o) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hinter_x⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hinter_x⟩
      · rintro (rfl | ⟨hx, hinter_x⟩)
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr hx, hinter_x⟩
    rw [hins]
  have hintN : Integrable N μ :=
    integrable_sum μ _ fun m _ ↦ (hint1 m).const_mul _
  have hintN2 : Integrable (fun ω ↦ ‖N ω‖ ^ 2) μ := by
    simp_rw [N, normSq_finset_sum]
    refine (integrable_sum μ _ fun m _ ↦ ?_).add
      (integrable_sum μ _ fun m₁ _ ↦ integrable_sum μ _ fun m₂ _ ↦ ?_)
    · simp_rw [norm_mul, mul_pow]
      exact (hint2 m).const_mul _
    · have heq : (fun ω ↦ ((effChannel hT h i m₁ * n m₁ ω) *
          star (effChannel hT h i m₂ * n m₂ ω)).re) =
          fun ω ↦ ((effChannel hT h i m₁ * star (effChannel hT h i m₂)) *
            (n m₁ ω * star (n m₂ ω))).re := by
        ext ω
        rw [star_mul]
        congr 1
        ring
      rw [heq]
      exact Complex.reCLM.integrable_comp
        ((integrable_mul_star_of_sq μ (hint1 m₁).aestronglyMeasurable
          (hint1 m₂).aestronglyMeasurable (hint2 m₁) (hint2 m₂)).const_mul _)
  have hmeanN : ∫ ω, N ω ∂μ = 0 := by
    simp_rw [N]
    rw [integral_sum μ _ fun m _ ↦ (hint1 m).const_mul _]
    simp [integral_const_mul, hmean]
  have hS_norm : ‖S‖ ^ 2 =
      (‖∑ j ∈ insert i (strictDescendants hT o i), η j * a j‖ ^ 2) / ‖effChannel hT h o i‖ ^ 2 := by
    have hch_pos : 0 < ‖effChannel hT h o i‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hchan i hio))
    simp_rw [S, norm_mul, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow, div_pow, sq (‖effChannel hT h o i‖ ^ 2)]
    have hne : ‖effChannel hT h o i‖ ^ 2 ≠ 0 := hch_pos.ne'
    field_simp [hne]
  have hN2_int : ∫ ω, ‖N ω‖ ^ 2 ∂μ =
      (∑ m ∈ strictDescendants hT o i ∩ interWDs hT o, ‖effChannel hT h i m‖ ^ 2 * σ_sq m) +
        σ_sq i := by
    rw [integral_normSq_weighted_sum μ _ (fun m ↦ effChannel hT h i m) hint1 hint2 huncorr hvar,
      Finset.sum_insert hi_not_desc_inter, effChannel_self, norm_one, one_pow, one_mul, add_comm]
  simp_rw [htx_eq]
  rw [integral_normSq_const_add μ S hintN hintN2 hmeanN, hS_norm, hN2_int, add_assoc]

/-- Lemma 2 (`\label{lem:Tx-power}`, intermediate WD coupled power form): the expected transmit
power constraint `\mathbb{E}[|x_i|^2] \le P_i` is equivalent to
`|\sum_{j \in \{i\} \cup \mathcal{N}_i^+} \eta_j a_j|^2 \le |h_{i \to o}|^2 \bar{P}_i`. -/
theorem inter_expected_txPower_le_iff_coupled {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] {h : V → V → ℂ} {o : V} (hchan : ∀ v ≠ o, effChannel hT h o v ≠ 0)
    (η a : V → ℂ) (P : V → ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : V → Ω → ℂ} {σ_sq : V → ℝ}
    (hint1 : ∀ j, Integrable (n j) μ)
    (hint2 : ∀ j, Integrable (fun ω ↦ ‖n j ω‖ ^ 2) μ)
    (hmean : ∀ j, ∫ ω, n j ω ∂μ = 0)
    (huncorr : ∀ j₁ j₂, j₁ ≠ j₂ → ∫ ω, n j₁ ω * star (n j₂ ω) ∂μ = 0)
    (hvar : ∀ j, ∫ ω, ‖n j ω‖ ^ 2 ∂μ = σ_sq j)
    {i : V} (hi : i ∈ interWDs hT o) :
    ∫ ω, ‖interTxSignal hT h o η a (fun j ↦ n j ω) i‖ ^ 2 ∂μ ≤ P i ↔
      ‖∑ j ∈ insert i (strictDescendants hT o i), η j * a j‖ ^ 2 ≤
        ‖effChannel hT h o i‖ ^ 2 * effPowerBudget hT h o P σ_sq i := by
  have hio : i ≠ o := ((mem_interWDs_iff hT).mp hi).1
  have hch_pos : 0 < ‖effChannel hT h o i‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (hchan i hio))
  rw [inter_expected_txPower_eq hT hchan η a μ hint1 hint2 hmean huncorr hvar hi,
    effPowerBudget_of_inter hT h o P σ_sq hi, ← div_le_iff₀' hch_pos]
  constructor <;> intro hle <;> linarith

/-- Lemma 2 (`\label{lem:Tx-power}`, decoupled bound specialization): when `\eta_j = \eta_0` and
`a_j = a_i` for all `j \in \{i\} \cup \mathcal{N}_i^+` (with `a_i \neq 0`), the intermediate WD
power constraint reduces to `|\eta_0|^2 \le (|h_{i \to o}|^2 / |\bm{1}^T \bm{b}_i|^2) \bar{P}_i`. -/
theorem inter_coupled_iff_decoupled_of_const_and_equal_iva {T : SimpleGraph V} (hT : T.IsTree)
    [T.LocallyFinite] (h : V → V → ℂ) (o : V) (η a : V → ℂ) (P σ_sq : V → ℝ)
    {i : V} (hi : i ∈ interWDs hT o) (ha : a i ≠ 0) (η₀ : ℂ)
    (hη_const : ∀ j ∈ insert i (strictDescendants hT o i), η j = η₀)
    (ha_eq : ∀ j ∈ insert i (strictDescendants hT o i), a j = a i) :
    ‖∑ j ∈ insert i (strictDescendants hT o i), η j * a j‖ ^ 2 ≤
      ‖effChannel hT h o i‖ ^ 2 * effPowerBudget hT h o P σ_sq i ↔
      ‖η₀‖ ^ 2 ≤ decoupledPowerBound hT h o a P σ_sq i := by
  have hio : i ≠ o := ((mem_interWDs_iff hT).mp hi).1
  have hcard_pos : 0 < (insert i (strictDescendants hT o i)).card :=
    Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  have hcard_ne : ((insert i (strictDescendants hT o i)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hb_sum : ∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j =
      ((insert i (strictDescendants hT o i)).card : ℂ) * a i :=
    sum_powerSupportVec_eq hT hio a
  have hb_ne : ∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j ≠ 0 := by
    rw [hb_sum]
    exact mul_ne_zero hcard_ne ha
  have hb_pos : 0 < ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
  have hsum_eq : ∑ j ∈ insert i (strictDescendants hT o i), η j * a j =
      η₀ * ∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j := by
    have hcongr : ∑ j ∈ insert i (strictDescendants hT o i), η j * a j =
        ∑ _j ∈ insert i (strictDescendants hT o i), η₀ * a i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hη_const j hj, ha_eq j hj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hb_sum]
    ring
  rw [hsum_eq, norm_mul, mul_pow, decoupledPowerBound_def]
  constructor
  · intro hle
    calc
      ‖η₀‖ ^ 2 = (‖η₀‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2) /
          ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2 := by
        field_simp [hb_pos.ne']
      _ ≤ (‖effChannel hT h o i‖ ^ 2 * effPowerBudget hT h o P σ_sq i) /
          ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2 :=
        div_le_div_of_nonneg_right hle hb_pos.le
      _ = (‖effChannel hT h o i‖ ^ 2 /
          ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2) *
          effPowerBudget hT h o P σ_sq i := by ring
  · intro hle
    calc
      ‖η₀‖ ^ 2 * ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2
        ≤ ((‖effChannel hT h o i‖ ^ 2 /
            ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2) *
            effPowerBudget hT h o P σ_sq i) *
            ‖∑ j ∈ Finset.univ.erase o, powerSupportVec hT o a i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hb_pos.le
      _ = ‖effChannel hT h o i‖ ^ 2 * effPowerBudget hT h o P σ_sq i := by
        field_simp [hb_pos.ne']

end PowerConstraints

end Papers.arxiv_2105_00471
