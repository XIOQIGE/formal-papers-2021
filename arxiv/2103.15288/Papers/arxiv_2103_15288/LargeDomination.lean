module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Sharp bounds on
   the zeroth-order general Randić index of trees in terms of domination number",
   arXiv:2103.15288v1, https://arxiv.org/abs/2103.15288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15288.LargeDominationStructural

/-!
# Large-Domination Bounds on $^0R_\alpha$ of Trees (`arXiv:2103.15288v1`)

Formalization (under standard Lean axioms) of Section 3 Theorem 3.2(ii), Section 3 Figure 2
(``), and Section 4 Theorem 4.1(ii) (``(ii)) of Chang Liu and
Jianping Li, *Sharp bounds on the zeroth-order general Randić index of trees in terms of
domination number* (`Zeroth-order.tex`, `arXiv:2103.15288v1`).

## Main declarations

- **Leaf-excess identity, partition quotients, and converse attainment**:
  - `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_tree_leaf_excess_eq`,
    `Papers.arxiv_2103_15288.domComplQuotient_eq_one_or_two`,
    `Papers.arxiv_2103_15288.domPartitionBound_one_sub_eq_boundF2`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2Literal`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2`.
- **Section 3 Theorem 3.2(ii) ($0 < \alpha < 1$) and Section 4 Theorem 4.1(ii)
  ($\alpha < 0 \lor 1 < \alpha$, ``(ii))**:
  - `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_le_boundF2`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff_literal`,
    `Papers.arxiv_2103_15288.boundF2_le_genZerothOrderRandicIndex`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff_of_compl`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph_of_compl`,
    `Papers.arxiv_2103_15288.genZerothOrderRandicIndex_eq_boundF2_iff_literal_of_compl`.
- **Section 3 Figure 2 (``) concrete non-isomorphic witnesses in
  $\mathcal{F}_2(9, 4)$**:
  - `Papers.arxiv_2103_15288.treeF2NineA`, `Papers.arxiv_2103_15288.treeF2NineB`,
    `Papers.arxiv_2103_15288.exists_two_noniso_inTreeFamilyF2_nine_four`.

## Source correspondence

- `Zeroth-order.tex` (`arXiv:2103.15288v1`):
  - Section 3, Figure 2 (``, lines 355–360): `treeF2NineA`, `treeF2NineB`,
    `exists_two_noniso_inTreeFamilyF2_nine_four`.
  - Section 3, Theorem 3.2(ii) and proof (lines 270–278, 362–485):
    `genZerothOrderRandicIndex_tree_leaf_excess_eq`, `domComplQuotient_eq_one_or_two`,
    `domPartitionBound_one_sub_eq_boundF2`, `genZerothOrderRandicIndex_le_boundF2`,
    `genZerothOrderRandicIndex_eq_boundF2_iff`,
    `genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph`,
    `genZerothOrderRandicIndex_eq_boundF2_iff_literal`.
  - Section 4, Theorem 4.1(ii) (``, lines 543–551):
    `boundF2_le_genZerothOrderRandicIndex`, `genZerothOrderRandicIndex_eq_boundF2_iff_of_compl`,
    `genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph_of_compl`,
    `genZerothOrderRandicIndex_eq_boundF2_iff_literal_of_compl`.
-/

public section

namespace Papers.arxiv_2103_15288

open SimpleGraph
open scoped Finset

/-! ### 1. Exact Tree Leaf-Excess Expansion, Section 3 Partition Quotients, and Converse -/

section LeafExcessAndConverse

/-- Exact leaf-excess decomposition of $^0R_\alpha(G)$ valid for every finite tree $G$ on at least
$2$ vertices and every real exponent $\alpha \in \mathbb{R}$, expressing $^0R_\alpha(G)$ in terms
of $|V|$, $|L(G)|$, and the higher-degree excess over vertices of degree at least $3$. -/
theorem genZerothOrderRandicIndex_tree_leaf_excess_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) (α : ℝ) :
    G.genZerothOrderRandicIndex α =
      ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (G.leaves.card : ℝ) +
        (2 : ℝ) ^ α * (Fintype.card V : ℝ) +
        2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α) +
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
          ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
            ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) := by
  classical
  let L := G.leaves
  let D₂ := Finset.univ.filter (fun v : V ↦ G.degree v = 2)
  let B := Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v)
  have hdisjLD : Disjoint L D₂ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    rw [mem_leaves_iff] at h1; rw [Finset.mem_filter] at h2; omega
  have hdisjLDB : Disjoint (L ∪ D₂) B := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    rw [Finset.mem_filter] at h2
    rcases Finset.mem_union.mp h1 with hL | hD
    · rw [mem_leaves_iff] at hL; omega
    · rw [Finset.mem_filter] at hD; omega
  have huniv : L ∪ D₂ ∪ B = Finset.univ := by
    ext v
    simp only [L, D₂, B, Finset.mem_union, mem_leaves_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have := hT.one_le_degree hn v
    omega
  have hcard_sum : (L.card : ℝ) + (D₂.card : ℝ) + (B.card : ℝ) = (Fintype.card V : ℝ) := by
    have h1 : L.card + D₂.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisjLD, ← Finset.card_union_of_disjoint hdisjLDB,
        huniv, Finset.card_univ]
    exact_mod_cast h1
  have hsumL : ∑ v ∈ L, (G.degree v : ℝ) ^ α = (L.card : ℝ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [mem_leaves_iff.mp hv, Nat.cast_one, Real.one_rpow],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumD : ∑ v ∈ D₂, (G.degree v : ℝ) ^ α = (D₂.card : ℝ) * (2 : ℝ) ^ α := by
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2, Nat.cast_ofNat],
      Finset.sum_const, nsmul_eq_mul]
  have hsumB_split :
      ∑ v ∈ B, (G.degree v : ℝ) ^ α =
        (B.card : ℝ) * (2 : ℝ) ^ α +
          (∑ v ∈ B, ((G.degree v - 2 : ℕ) : ℝ)) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) +
          ∑ v ∈ B, ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
            ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) := by
    have hpt : ∀ v ∈ B, (G.degree v : ℝ) ^ α =
        (2 : ℝ) ^ α + ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) +
          ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
            ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have hexcess : ∑ v ∈ B, ((G.degree v - 2 : ℕ) : ℝ) = (L.card : ℝ) - 2 := by
    have hnat := hT.sum_degree_sub_two_eq_card_leaves_sub_two hn
    have h2le : 2 ≤ L.card := hT.two_le_card_leaves hn
    rw [← Nat.cast_sum, hnat, Nat.cast_sub h2le, Nat.cast_ofNat]
  conv_lhs =>
    rw [genZerothOrderRandicIndex_eq_sum, ← huniv, Finset.sum_union hdisjLDB,
      Finset.sum_union hdisjLD, hsumL, hsumD, hsumB_split, hexcess]
  change (L.card : ℝ) + (D₂.card : ℝ) * (2 : ℝ) ^ α +
      ((B.card : ℝ) * (2 : ℝ) ^ α + ((L.card : ℝ) - 2) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) +
        ∑ v ∈ B, ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
          ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α))) =
    ((3 : ℝ) ^ α - 2 * (2 : ℝ) ^ α + 1) * (L.card : ℝ) + (2 : ℝ) ^ α * (Fintype.card V : ℝ) +
      2 * ((2 : ℝ) ^ α - (3 : ℝ) ^ α) +
      ∑ v ∈ B, ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α))
  linear_combination (2 : ℝ) ^ α * hcard_sum

/-- For any finite tree $G$ of order $n$ and any dominating set $D$ of cardinality $\gamma$ with
$2 \gamma \le n$, the balanced-degree floor quotient $q' = \lfloor (n - 1 + l_3 - l_2)/(n - \gamma)
\rfloor$ on $\overline{D}$ equals either $1$ or $2$. -/
theorem domComplQuotient_eq_one_or_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = γ) (h2γ : 2 * γ ≤ n) :
    let d : ℤ := ((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)
    Int.toNat ((n : ℤ) - 1 - d) / (n - γ) = 1 ∨
      Int.toNat ((n : ℤ) - 1 - d) / (n - γ) = 2 := by
  have : Nonempty V := hT.connected.nonempty
  have hγ1 : 1 ≤ γ := by
    have h1 := G.one_le_dominationNumber_of_nonempty
    have h2 := G.dominationNumber_le_of_isDominatingSet hD
    omega
  have hl : (domInternalEdges G D).card + (domComplEdges G D).card ≤ γ - 1 := by
    simpa [hDcard] using add_domInternal_domCompl_le hT hD
  dsimp only
  set N := Int.toNat ((n : ℤ) - 1 -
    (((domInternalEdges G D).card : ℤ) - ((domComplEdges G D).card : ℤ)))
  have hN_lo : 1 * (n - γ) ≤ N := by omega
  have hN_hi : N < 3 * (n - γ) := by omega
  have hq_lo : 1 ≤ N / (n - γ) := (Nat.le_div_iff_mul_le (by omega)).mpr hN_lo
  have hq_hi : N / (n - γ) < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hN_hi
  omega

/-- At the boundary difference $d = 1 - \gamma$ ($l_2 = 0$, $l_3 = \gamma - 1$) in the large
domination regime $n + 3 \le 3 \gamma$ and $2 \gamma \le n$, the two-part balanced bound
`domPartitionBound n γ α (1 - (γ : ℤ))` coincides with `boundF2 n γ α`. -/
theorem domPartitionBound_one_sub_eq_boundF2 {n γ : ℕ} (hn3 : n + 3 ≤ 3 * γ) (h2γ : 2 * γ ≤ n)
    (α : ℝ) :
    domPartitionBound n γ α (1 - (γ : ℤ)) = boundF2 n γ α := by
  have hne : γ ≠ (n + 2) / 3 := by omega
  rw [domPartitionBound_def, boundF2_of_ne_ceil hne]
  have ht1 : Int.toNat ((n : ℤ) - 1 + (1 - (γ : ℤ))) = n - γ := by omega
  have ht2 : Int.toNat ((n : ℤ) - 1 - (1 - (γ : ℤ))) = n + γ - 2 := by omega
  rw [ht1, ht2, Real.balancedRpowSum_def, Real.balancedRpowSum_def]
  have hq1 : (n - γ) / γ = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr1 : (n - γ) % γ = n - 2 * γ := by
    have h := Nat.div_add_mod (n - γ) γ
    rw [hq1] at h
    omega
  have hq2 : (n + γ - 2) / (n - γ) = 2 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hr2 : (n + γ - 2) % (n - γ) = 3 * γ - n - 2 := by
    have h := Nat.div_add_mod (n + γ - 2) (n - γ)
    rw [hq2] at h
    omega
  rw [hq1, hr1, hq2, hr2]
  have hc1 : ((n - 2 * γ : ℕ) : ℝ) = (n : ℝ) - 2 * (γ : ℝ) := by
    rw [Nat.cast_sub h2γ, Nat.cast_mul, Nat.cast_ofNat]
  have hc2 : ((γ - (n - 2 * γ) : ℕ) : ℝ) = 3 * (γ : ℝ) - (n : ℝ) := by
    have heq : γ - (n - 2 * γ) = 3 * γ - n := by omega
    rw [heq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hc3 : ((3 * γ - n - 2 : ℕ) : ℝ) = 3 * (γ : ℝ) - (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hc4 : ((n - γ - (3 * γ - n - 2) : ℕ) : ℝ) = 2 * (n : ℝ) - 4 * (γ : ℝ) + 2 := by
    have heq : n - γ - (3 * γ - n - 2) = 2 * n + 2 - 4 * γ := by omega
    rw [heq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    norm_num
    ring
  rw [hc1, hc2, hc3, hc4]
  norm_num [Real.one_rpow]
  ring

/-- Every tree in `InTreeFamilyF2Literal G n γ` attains $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma,
\alpha)$ for every real exponent $\alpha \in \mathbb{R}$. -/
theorem genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2Literal
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (h : InTreeFamilyF2Literal G n γ) (α : ℝ) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α := by
  obtain ⟨hT, hn, _, hn2, hdeg, heq⟩ :=
    (inTreeFamilyF2Literal_iff_three_mul_dominationNumber_eq G n γ).mp h
  have hn_ge2 : 2 ≤ n := two_le_card_of_isTree_three_mul_eq hT hn heq
  rw [genZerothOrderRandicIndex_tree_leaf_excess_eq hT (hn ▸ hn_ge2) α, hn]
  have hex0 : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      have hv3 : G.degree v = 3 := le_antisymm (hdeg v) (Finset.mem_filter.mp hv).2
      rw [hv3]
      exact Real.rpow_sub_two_mul_rpow_three_sub_two_three α
  have hleaves_r : (G.leaves.card : ℝ) = 3 * (γ : ℝ) - (n : ℝ) := by
    have hr : 3 * (γ : ℝ) = (n : ℝ) + (G.leaves.card : ℝ) := by exact_mod_cast heq
    linarith
  rw [hex0, hleaves_r]
  by_cases hceil : γ = (n + 2) / 3
  · rw [boundF2_of_eq_ceil hceil,
      boundF2_branches_agree_of_three_mul_eq_add_two (γ := γ) (by omega) α]
    ring
  · rw [boundF2_of_ne_ceil hceil]
    ring

/-- Every tree in `InTreeFamilyF2 G n γ` attains $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma,
\alpha)$ for every real exponent $\alpha \in \mathbb{R}$. -/
theorem genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n γ : ℕ} (h : InTreeFamilyF2 G n γ) (α : ℝ) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α := by
  rw [inTreeFamilyF2_iff] at h
  rcases h with ⟨hn2, _, hceil, ⟨e⟩⟩ | hlit
  · rw [e.genZerothOrderRandicIndex_eq, genZerothOrderRandicIndex_pathGraph hn2,
      boundF2_of_eq_ceil hceil]
  · exact genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2Literal hlit α

end LeafExcessAndConverse

/-! ### 2. Section 3 Theorem 3.2(ii) and Section 4 Theorem 4.1(ii) (``) -/

section MainBounds

/-- Sharp upper bound on $^0R_\alpha(G)$ for $0 < \alpha < 1$ on $n$-vertex trees ($n \ge 2$) of
domination number $\gamma$ with $\gamma = \lceil n / 3 \rceil = (n + 2) / 3$ or
$n + 3 \le 3 \gamma$ and $2 \gamma \le n$. -/
theorem genZerothOrderRandicIndex_le_boundF2
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ)
    (hγ : γ = (n + 2) / 3 ∨ (n + 3 ≤ 3 * γ ∧ 2 * γ ≤ n))
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α ≤ boundF2 n γ α := by
  have hc_lt := Real.three_rpow_sub_two_mul_two_rpow_add_one_lt_zero h0 h1
  have hex_le : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) ≤ 0 :=
    Finset.sum_nonpos fun v hv ↦
      Real.rpow_sub_two_mul_rpow_three_sub_two_le_zero (Finset.mem_filter.mp hv).2 h0 h1
  rw [genZerothOrderRandicIndex_tree_leaf_excess_eq hT (hn ▸ hn2) α, hn]
  rcases hγ with hceil | ⟨hn3, _⟩
  · rw [boundF2_of_eq_ceil hceil]
    have h2le : (2 : ℝ) ≤ (G.leaves.card : ℝ) := by
      exact_mod_cast hT.two_le_card_leaves (hn ▸ hn2)
    nlinarith
  · rw [boundF2_of_ne_ceil (by omega)]
    have h3le : 3 * (γ : ℝ) - (n : ℝ) ≤ (G.leaves.card : ℝ) := by
      have hnat := hT.three_mul_dominationNumber_le_card_add_card_leaves (hn ▸ hn2)
      rw [hn, hdom] at hnat
      have hr : 3 * (γ : ℝ) ≤ (n : ℝ) + (G.leaves.card : ℝ) := by exact_mod_cast hnat
      linarith
    nlinarith

/-- Equality characterization for `genZerothOrderRandicIndex_le_boundF2` when $0 < \alpha < 1$:
$^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma, \alpha)$ holds if and only if
`InTreeFamilyF2 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ)
    (hγ : γ = (n + 2) / 3 ∨ (n + 3 ≤ 3 * γ ∧ 2 * γ ≤ n))
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ InTreeFamilyF2 G n γ := by
  refine ⟨fun heq ↦ ?_, fun hF2 ↦ genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2 hF2 α⟩
  have hc_lt := Real.three_rpow_sub_two_mul_two_rpow_add_one_lt_zero h0 h1
  have hex_pt : ∀ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      (G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) ≤ 0 := fun v hv ↦
    Real.rpow_sub_two_mul_rpow_three_sub_two_le_zero (Finset.mem_filter.mp hv).2 h0 h1
  have hex_le : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) ≤ 0 :=
    Finset.sum_nonpos hex_pt
  rw [genZerothOrderRandicIndex_tree_leaf_excess_eq hT (hn ▸ hn2) α, hn] at heq
  rcases hγ with hceil | ⟨hn3, _⟩
  · rw [boundF2_of_eq_ceil hceil] at heq
    have h2le_nat := hT.two_le_card_leaves (hn ▸ hn2)
    have h2le : (2 : ℝ) ≤ (G.leaves.card : ℝ) := by exact_mod_cast h2le_nat
    have hleaves_r : (G.leaves.card : ℝ) = 2 := by nlinarith
    have hleaves : G.leaves.card = 2 := by exact_mod_cast hleaves_r
    exact (inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil hn hn2 hceil).mpr
      (nonempty_iso_pathGraph_of_leaves_eq_two hT hn hn2 hleaves)
  · rw [boundF2_of_ne_ceil (by omega)] at heq
    have h3le_nat := hT.three_mul_dominationNumber_le_card_add_card_leaves (hn ▸ hn2)
    rw [hn, hdom] at h3le_nat
    have h3le : 3 * (γ : ℝ) - (n : ℝ) ≤ (G.leaves.card : ℝ) := by
      have hr : 3 * (γ : ℝ) ≤ (n : ℝ) + (G.leaves.card : ℝ) := by exact_mod_cast h3le_nat
      linarith
    have hleaves_r : (G.leaves.card : ℝ) = 3 * (γ : ℝ) - (n : ℝ) := by nlinarith
    have hex_eq : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
        ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
          ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) = 0 := by nlinarith
    have h3eq : 3 * γ = n + G.leaves.card := by
      have hr : 3 * (γ : ℝ) = (n : ℝ) + (G.leaves.card : ℝ) := by linarith
      exact_mod_cast hr
    have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v ↦ by
      by_contra hlt4
      have hv_mem : v ∈ Finset.univ.filter (fun w : V ↦ 3 ≤ G.degree w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      have hv_zero := (Finset.sum_eq_zero_iff_of_nonpos hex_pt).mp hex_eq v hv_mem
      have hv_neg := Real.rpow_sub_two_mul_rpow_three_sub_two_lt_zero (by omega : 4 ≤ G.degree v)
        h0 h1
      linarith
    rw [inTreeFamilyF2_iff]
    exact Or.inr (inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq hT hn hdom (by omega)
      hdeg_le3 h3eq)

/-- Path-branch equality specialization for $0 < \alpha < 1$: at $\gamma = (n + 2) / 3$ with
$n \ge 2$, $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma, \alpha)$ holds if and only if
$G \cong P_n$. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ) (hγ : γ = (n + 2) / 3)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ Nonempty (G ≃g pathGraph n) := by
  rw [genZerothOrderRandicIndex_eq_boundF2_iff hT hn hn2 hdom (Or.inl hγ) h0 h1,
    inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil hn hn2 hγ]

/-- Large-domination equality specialization for $0 < \alpha < 1$: when $n + 3 \le 3 \gamma$ and
$2 \gamma \le n$ with $n \ge 2$, $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma, \alpha)$ holds if
and only if `InTreeFamilyF2Literal G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff_literal
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ) (hn3 : n + 3 ≤ 3 * γ) (h2γ : 2 * γ ≤ n)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ InTreeFamilyF2Literal G n γ := by
  rw [genZerothOrderRandicIndex_eq_boundF2_iff hT hn hn2 hdom (Or.inr ⟨hn3, h2γ⟩) h0 h1,
    inTreeFamilyF2_iff_literal_of_three_add_le G hn3]

/-- Sharp lower bound on $^0R_\alpha(G)$ for $\alpha < 0$ or $1 < \alpha$ on $n$-vertex trees
($n \ge 2$) of domination number $\gamma$ with $\gamma = \lceil n / 3 \rceil = (n + 2) / 3$ or
$n + 3 \le 3 \gamma$ and $2 \gamma \le n$. -/
theorem boundF2_le_genZerothOrderRandicIndex
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ)
    (hγ : γ = (n + 2) / 3 ∨ (n + 3 ≤ 3 * γ ∧ 2 * γ ≤ n))
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    boundF2 n γ α ≤ G.genZerothOrderRandicIndex α := by
  have hc_pos := Real.three_rpow_sub_two_mul_two_rpow_add_one_pos hα
  have hex_ge : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) :=
    Finset.sum_nonneg fun v hv ↦
      Real.rpow_sub_two_mul_rpow_three_sub_two_nonneg (Finset.mem_filter.mp hv).2 hα
  rw [genZerothOrderRandicIndex_tree_leaf_excess_eq hT (hn ▸ hn2) α, hn]
  rcases hγ with hceil | ⟨hn3, _⟩
  · rw [boundF2_of_eq_ceil hceil]
    have h2le : (2 : ℝ) ≤ (G.leaves.card : ℝ) := by
      exact_mod_cast hT.two_le_card_leaves (hn ▸ hn2)
    nlinarith
  · rw [boundF2_of_ne_ceil (by omega)]
    have h3le : 3 * (γ : ℝ) - (n : ℝ) ≤ (G.leaves.card : ℝ) := by
      have hnat := hT.three_mul_dominationNumber_le_card_add_card_leaves (hn ▸ hn2)
      rw [hn, hdom] at hnat
      have hr : 3 * (γ : ℝ) ≤ (n : ℝ) + (G.leaves.card : ℝ) := by exact_mod_cast hnat
      linarith
    nlinarith

/-- Equality characterization for `boundF2_le_genZerothOrderRandicIndex` when $\alpha < 0$ or
$1 < \alpha$: $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma, \alpha)$ holds if and only if
`InTreeFamilyF2 G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff_of_compl
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ)
    (hγ : γ = (n + 2) / 3 ∨ (n + 3 ≤ 3 * γ ∧ 2 * γ ≤ n))
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ InTreeFamilyF2 G n γ := by
  refine ⟨fun heq ↦ ?_, fun hF2 ↦ genZerothOrderRandicIndex_eq_boundF2_of_inTreeFamilyF2 hF2 α⟩
  have hc_pos := Real.three_rpow_sub_two_mul_two_rpow_add_one_pos hα
  have hex_pt : ∀ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      0 ≤ (G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α) := fun v hv ↦
    Real.rpow_sub_two_mul_rpow_three_sub_two_nonneg (Finset.mem_filter.mp hv).2 hα
  have hex_ge : 0 ≤ ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
      ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
        ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) :=
    Finset.sum_nonneg hex_pt
  rw [genZerothOrderRandicIndex_tree_leaf_excess_eq hT (hn ▸ hn2) α, hn] at heq
  rcases hγ with hceil | ⟨hn3, _⟩
  · rw [boundF2_of_eq_ceil hceil] at heq
    have h2le_nat := hT.two_le_card_leaves (hn ▸ hn2)
    have h2le : (2 : ℝ) ≤ (G.leaves.card : ℝ) := by exact_mod_cast h2le_nat
    have hleaves_r : (G.leaves.card : ℝ) = 2 := by nlinarith
    have hleaves : G.leaves.card = 2 := by exact_mod_cast hleaves_r
    exact (inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil hn hn2 hceil).mpr
      (nonempty_iso_pathGraph_of_leaves_eq_two hT hn hn2 hleaves)
  · rw [boundF2_of_ne_ceil (by omega)] at heq
    have h3le_nat := hT.three_mul_dominationNumber_le_card_add_card_leaves (hn ▸ hn2)
    rw [hn, hdom] at h3le_nat
    have h3le : 3 * (γ : ℝ) - (n : ℝ) ≤ (G.leaves.card : ℝ) := by
      have hr : 3 * (γ : ℝ) ≤ (n : ℝ) + (G.leaves.card : ℝ) := by exact_mod_cast h3le_nat
      linarith
    have hleaves_r : (G.leaves.card : ℝ) = 3 * (γ : ℝ) - (n : ℝ) := by nlinarith
    have hex_eq : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 3 ≤ G.degree v),
        ((G.degree v : ℝ) ^ α - (2 : ℝ) ^ α -
          ((G.degree v - 2 : ℕ) : ℝ) * ((3 : ℝ) ^ α - (2 : ℝ) ^ α)) = 0 := by nlinarith
    have h3eq : 3 * γ = n + G.leaves.card := by
      have hr : 3 * (γ : ℝ) = (n : ℝ) + (G.leaves.card : ℝ) := by linarith
      exact_mod_cast hr
    have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v ↦ by
      by_contra hlt4
      have hv_mem : v ∈ Finset.univ.filter (fun w : V ↦ 3 ≤ G.degree w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      have hv_zero := (Finset.sum_eq_zero_iff_of_nonneg hex_pt).mp hex_eq v hv_mem
      have hv_pos := Real.rpow_sub_two_mul_rpow_three_sub_two_pos (by omega : 4 ≤ G.degree v) hα
      linarith
    rw [inTreeFamilyF2_iff]
    exact Or.inr (inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq hT hn hdom (by omega)
      hdeg_le3 h3eq)

/-- Path-branch equality specialization for $\alpha < 0$ or $1 < \alpha$: at $\gamma = (n + 2) / 3$
with $n \ge 2$, $^0R_\alpha(G) = \mathrm{boundF2}(n, \gamma, \alpha)$ holds if and only if
$G \cong P_n$. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff_iso_pathGraph_of_compl
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ) (hγ : γ = (n + 2) / 3)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ Nonempty (G ≃g pathGraph n) := by
  rw [genZerothOrderRandicIndex_eq_boundF2_iff_of_compl hT hn hn2 hdom (Or.inl hγ) hα,
    inTreeFamilyF2_iff_iso_pathGraph_of_eq_ceil hn hn2 hγ]

/-- Large-domination equality specialization for $\alpha < 0$ or $1 < \alpha$: when
$n + 3 \le 3 \gamma$ and $2 \gamma \le n$ with $n \ge 2$, $^0R_\alpha(G) =
\mathrm{boundF2}(n, \gamma, \alpha)$ holds if and only if `InTreeFamilyF2Literal G n γ`. -/
theorem genZerothOrderRandicIndex_eq_boundF2_iff_literal_of_compl
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {n γ : ℕ} (hn : Fintype.card V = n) (hn2 : 2 ≤ n)
    (hdom : G.dominationNumber = γ) (hn3 : n + 3 ≤ 3 * γ) (h2γ : 2 * γ ≤ n)
    {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    G.genZerothOrderRandicIndex α = boundF2 n γ α ↔ InTreeFamilyF2Literal G n γ := by
  rw [genZerothOrderRandicIndex_eq_boundF2_iff_of_compl hT hn hn2 hdom (Or.inr ⟨hn3, h2γ⟩) hα,
    inTreeFamilyF2_iff_literal_of_three_add_le G hn3]

end MainBounds

/-! ### 3. Concrete Non-Isomorphic Witnesses in $\mathcal{F}_2(9, 4)$
(Section 3, Figure 2, ``) -/

section Witnesses

/-- The $9$-vertex spider tree $S(5, 2, 1)$ on `Fin 9` with hub `0` and three paths of lengths $5$
($0 - 1 - 2 - 3 - 4 - 5$), $2$ ($0 - 6 - 7$), and $1$ ($0 - 8$). -/
@[expose] def treeF2NineA : SimpleGraph (Fin 9) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 6), (6, 7), (0, 8)] :
      List (Fin 9 × Fin 9)).any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) =
      true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

/-- Decidable adjacency relation on `treeF2NineA`. -/
instance instDecidableRelTreeF2NineAAdj : DecidableRel treeF2NineA.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 6), (6, 7), (0, 8)] :
      List (Fin 9 × Fin 9)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true))

/-- The $9$-vertex spider tree $S(4, 2, 2)$ on `Fin 9` with hub `0` and three paths of lengths $4$
($0 - 1 - 2 - 3 - 4$), $2$ ($0 - 5 - 6$), and $2$ ($0 - 7 - 8$). -/
@[expose] def treeF2NineB : SimpleGraph (Fin 9) where
  Adj u v :=
    ([(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (5, 6), (0, 7), (7, 8)] :
      List (Fin 9 × Fin 9)).any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) =
      true
  symm := ⟨fun u v h ↦ by revert u v; decide⟩
  loopless := ⟨fun u h ↦ by revert u; decide⟩

/-- Decidable adjacency relation on `treeF2NineB`. -/
instance instDecidableRelTreeF2NineBAdj : DecidableRel treeF2NineB.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (([(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (5, 6), (0, 7), (7, 8)] :
      List (Fin 9 × Fin 9)).any
        (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true))

private lemma connected_of_exists_lt_adj_fin9 (G : SimpleGraph (Fin 9))
    (h : ∀ x : Fin 9, x ≠ 0 → ∃ y : Fin 9, y < x ∧ G.Adj y x) : G.Connected := by
  refine Connected.mk fun u v ↦ ?_
  suffices h0 : ∀ k : ℕ, ∀ x : Fin 9, x.val = k → G.Reachable 0 x from
    (h0 u.val u rfl).symm.trans (h0 v.val v rfl)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hxk
    by_cases hx0 : x = 0
    · subst hx0; exact Reachable.refl 0
    · obtain ⟨y, hylt, hadj⟩ := h x hx0
      exact (ih y.val (hxk ▸ hylt) y rfl).trans hadj.reachable

private lemma isTree_of_connected_card_edges_fin9 (G : SimpleGraph (Fin 9))
    [DecidableRel G.Adj] (hconn : G.Connected) (hedges : G.edgeFinset.card = 8) : G.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← G.edgeFinset_card, hedges]
  exact ⟨hconn, rfl⟩

private lemma isDominatingSet_of_forall_filter_pos {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (h : ∀ w : V, w ∉ D → 0 < (D.filter fun c ↦ G.Adj w c).card) :
    G.IsDominatingSet (D : Set V) := by
  intro w hw
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (h w (Finset.mem_coe.not.mp hw))
  exact ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩

private lemma dominationNumber_eq_four_of_packing (G : SimpleGraph (Fin 9))
    {D₀ : Finset (Fin 9)} (hD₀_card : D₀.card = 4)
    (hdom_set : G.IsDominatingSet (D₀ : Set (Fin 9)))
    {a b c d : Fin 9} {Sa Sb Sc Sd : Finset (Fin 9)}
    (hab : Disjoint Sa Sb) (hac : Disjoint Sa Sc) (had : Disjoint Sa Sd)
    (hbc : Disjoint Sb Sc) (hbd : Disjoint Sb Sd) (hcd : Disjoint Sc Sd)
    (ha : ∀ u, u = a ∨ G.Adj a u → u ∈ Sa)
    (hb : ∀ u, u = b ∨ G.Adj b u → u ∈ Sb)
    (hc : ∀ u, u = c ∨ G.Adj c u → u ∈ Sc)
    (hd : ∀ u, u = d ∨ G.Adj d u → u ∈ Sd) :
    G.dominationNumber = 4 := by
  refine le_antisymm ((G.dominationNumber_le_of_isDominatingSet hdom_set).trans_eq hD₀_card) ?_
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hDcard]
  have hex : ∀ x : Fin 9, ∃ u ∈ D, u = x ∨ G.Adj x u := fun x ↦ by
    by_cases hx : x ∈ D
    · exact ⟨x, hx, Or.inl rfl⟩
    · obtain ⟨u, hu, hadj⟩ := hD x (Finset.mem_coe.not.mp hx)
      exact ⟨u, Finset.mem_coe.mp hu, Or.inr hadj⟩
  obtain ⟨u₁, hu₁D, hu₁⟩ := hex a
  obtain ⟨u₂, hu₂D, hu₂⟩ := hex b
  obtain ⟨u₃, hu₃D, hu₃⟩ := hex c
  obtain ⟨u₄, hu₄D, hu₄⟩ := hex d
  have h12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hab (ha u₁ hu₁) (h ▸ hb u₂ hu₂)
  have h13 : u₁ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hac (ha u₁ hu₁) (h ▸ hc u₃ hu₃)
  have h14 : u₁ ≠ u₄ := fun h ↦ Finset.disjoint_left.mp had (ha u₁ hu₁) (h ▸ hd u₄ hu₄)
  have h23 : u₂ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hbc (hb u₂ hu₂) (h ▸ hc u₃ hu₃)
  have h24 : u₂ ≠ u₄ := fun h ↦ Finset.disjoint_left.mp hbd (hb u₂ hu₂) (h ▸ hd u₄ hu₄)
  have h34 : u₃ ≠ u₄ := fun h ↦ Finset.disjoint_left.mp hcd (hc u₃ hu₃) (h ▸ hd u₄ hu₄)
  have hsub : ({u₁, u₂, u₃, u₄} : Finset (Fin 9)) ⊆ D := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({u₁, u₂, u₃, u₄} : Finset (Fin 9)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact hcard4 ▸ Finset.card_le_card hsub

/-- The two $9$-vertex spider trees `treeF2NineA` ($S(5, 2, 1)$) and `treeF2NineB` ($S(4, 2, 2)$)
both belong to `InTreeFamilyF2Literal · 9 4` and are non-isomorphic. -/
theorem exists_two_noniso_inTreeFamilyF2_nine_four :
    InTreeFamilyF2Literal treeF2NineA 9 4 ∧
      InTreeFamilyF2Literal treeF2NineB 9 4 ∧
      IsEmpty (treeF2NineA ≃g treeF2NineB) := by
  have hTA : treeF2NineA.IsTree :=
    isTree_of_connected_card_edges_fin9 treeF2NineA
      (connected_of_exists_lt_adj_fin9 treeF2NineA (by decide)) (by decide)
  have hTB : treeF2NineB.IsTree :=
    isTree_of_connected_card_edges_fin9 treeF2NineB
      (connected_of_exists_lt_adj_fin9 treeF2NineB (by decide)) (by decide)
  have hγA : treeF2NineA.dominationNumber = 4 :=
    dominationNumber_eq_four_of_packing treeF2NineA (D₀ := {2, 5, 7, 8}) (by decide)
      (isDominatingSet_of_forall_filter_pos (by decide))
      (a := 5) (b := 2) (c := 7) (d := 8)
      (Sa := {4, 5}) (Sb := {1, 2, 3}) (Sc := {6, 7}) (Sd := {0, 8})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hγB : treeF2NineB.dominationNumber = 4 :=
    dominationNumber_eq_four_of_packing treeF2NineB (D₀ := {1, 4, 6, 8}) (by decide)
      (isDominatingSet_of_forall_filter_pos (by decide))
      (a := 4) (b := 6) (c := 8) (d := 1)
      (Sa := {3, 4}) (Sb := {5, 6}) (Sc := {7, 8}) (Sd := {0, 1, 2})
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine ⟨inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq hTA
      (Fintype.card_fin 9) hγA (by decide) (by decide) (by decide),
    inTreeFamilyF2Literal_of_three_mul_dominationNumber_eq hTB
      (Fintype.card_fin 9) hγB (by decide) (by decide) (by decide),
    ⟨fun e ↦ ?_⟩⟩
  have hdeg_e0 : treeF2NineB.degree (e 0) = 3 := by rw [e.degree_eq 0]; decide
  have he0_eq : e 0 = 0 :=
    (by decide : ∀ v : Fin 9, treeF2NineB.degree v = 3 → v = 0) (e 0) hdeg_e0
  have hadjB : treeF2NineB.Adj 0 (e 8) := by
    simpa [he0_eq] using (e.map_adj_iff).mpr (by decide : treeF2NineA.Adj 0 8)
  have hdegB : treeF2NineB.degree (e 8) = 1 := by rw [e.degree_eq 8]; decide
  exact (by decide : ∀ w : Fin 9, ¬(treeF2NineB.Adj 0 w ∧ treeF2NineB.degree w = 1))
    (e 8) ⟨hadjB, hdegB⟩

end Witnesses

end Papers.arxiv_2103_15288
