module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.Preliminaries

/-!
# Forbidden Equicuts and 3-Edge-Connectivity of `GP(n, k)` (`arXiv:2110.03264`, Section 3)

This module formalizes Section 3 of `arXiv:2110.03264` on forbidden equicuts and edge-connectivity
of the generalized Petersen graph `SimpleGraph.generalizedPetersenGraph n k` under standard Lean
axioms:

1. **Induced-subgraph handshaking bridge**:
   `Papers.arxiv_2110_03264.three_mul_card_eq_two_mul_induce_add_cut` and
   `Papers.arxiv_2110_03264.card_edgeBoundaryFinset_gp_mod_two`.
2. **Forbidden equicuts (Lemmas 1–3)**:
   - `Papers.arxiv_2110_03264.gp_no_equicut_three`: no equicut of size `3` for `4 ≤ n`.
   - `Papers.arxiv_2110_03264.gp_even_equicut_of_even` and
     `Papers.arxiv_2110_03264.gp_not_odd_equicut_of_even`: no odd equicut for even `n ≥ 4`.
   - `Papers.arxiv_2110_03264.gp_odd_equicut_of_odd` and
     `Papers.arxiv_2110_03264.gp_not_even_equicut_of_odd`: no even equicut for odd `n ≥ 5`.
3. **3-edge-connectivity of `GP(n, k)`**:
   `Papers.arxiv_2110_03264.isEdgeConnected_three_generalizedPetersenGraph` and
   `Papers.arxiv_2110_03264.edgeConnectivity_generalizedPetersenGraph`.

## Main declarations

* `Papers.arxiv_2110_03264.three_mul_card_eq_two_mul_induce_add_cut`
* `Papers.arxiv_2110_03264.card_edgeBoundaryFinset_gp_mod_two`
* `Papers.arxiv_2110_03264.gp_no_equicut_three`
* `Papers.arxiv_2110_03264.gp_even_equicut_of_even`,
  `Papers.arxiv_2110_03264.gp_not_odd_equicut_of_even`
* `Papers.arxiv_2110_03264.gp_odd_equicut_of_odd`,
  `Papers.arxiv_2110_03264.gp_not_even_equicut_of_odd`
* `Papers.arxiv_2110_03264.isEdgeConnected_three_generalizedPetersenGraph`
* `Papers.arxiv_2110_03264.edgeConnectivity_generalizedPetersenGraph`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`), Section 3:

* Lemma 1 (``): `Papers.arxiv_2110_03264.gp_no_equicut_three`.
* Lemma 2 (``):
  `Papers.arxiv_2110_03264.gp_even_equicut_of_even`,
  `Papers.arxiv_2110_03264.gp_not_odd_equicut_of_even`.
* Lemma 3 (``):
  `Papers.arxiv_2110_03264.gp_odd_equicut_of_odd`,
  `Papers.arxiv_2110_03264.gp_not_even_equicut_of_odd`.
* Cited 3-edge-connectivity of `P(n, k)` (`κ'(P(n, k)) = 3`):
  `Papers.arxiv_2110_03264.isEdgeConnected_three_generalizedPetersenGraph`,
  `Papers.arxiv_2110_03264.edgeConnectivity_generalizedPetersenGraph`.

## Formalization Notes

None for Section 3.
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2110_03264

/-! ### 1. Induced-Subgraph Handshaking Bridge on `GP(n, k)` -/

section Handshaking

/-- **Induced-subgraph handshaking identity on `GP(n, k)`**: for `3 ≤ n`, `1 ≤ k`, `2 * k < n`,
and any `A ⊆ V(GP(n, k))`, `3 * |A| = 2 * |E(GP(n, k)[A])| + |∂ A|`. -/
theorem three_mul_card_eq_two_mul_induce_add_cut {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) (A : Finset (ZMod n ⊕ ZMod n)) :
    3 * A.card =
      2 * ((generalizedPetersenGraph n k).induce (A : Set _)).edgeFinset.card +
        ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  have hsum := sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset
    (generalizedPetersenGraph n k) A
  have hreg := isRegularOfDegree_generalizedPetersenGraph (k := k) hn hk hnk
  have hdeg : ∑ v ∈ A, (generalizedPetersenGraph n k).degree v = 3 * A.card := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- The edge-boundary cardinality of `A` in `GP(n, k)` has the same parity as `A.card`. -/
theorem card_edgeBoundaryFinset_gp_mod_two {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) (A : Finset (ZMod n ⊕ ZMod n)) :
    ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card % 2 = A.card % 2 := by
  have h := three_mul_card_eq_two_mul_induce_add_cut hn hk hnk A
  omega

end Handshaking

/-! ### 2. Step-Cycle Invariance and Forbidden Equicuts (Lemmas 1–3) -/

section ForbiddenCuts

private lemma mem_iff_add_of_card_edgeBoundaryFinset_stepGraph_eq_zero {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) {X : Finset (Fin n)}
    (h0 : ((stepGraph n j).edgeBoundaryFinset X).card = 0) (x : Fin n) :
    x ∈ X ↔ x + ⟨j, by omega⟩ ∈ X := by
  have hexit0 : stepExitFinset n j (by omega) X = ∅ := by
    rw [← Finset.card_eq_zero]
    have h := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 hj2 X
    omega
  have hentry0 : stepEntryFinset n j (by omega) X = ∅ := by
    rw [← Finset.card_eq_zero, ← card_stepExitFinset_eq_card_stepEntryFinset (by omega) X,
      Finset.card_eq_zero]
    exact hexit0
  constructor
  · intro hx
    by_contra hnot
    have hmem : x ∈ stepExitFinset n j (by omega) X :=
      mem_stepExitFinset_iff.mpr ⟨hx, hnot⟩
    simp [hexit0] at hmem
  · intro hx
    by_contra hnot
    have hmem : x ∈ stepEntryFinset n j (by omega) X :=
      mem_stepEntryFinset_iff.mpr ⟨hnot, hx⟩
    simp [hentry0] at hmem

private lemma spoke_cross_of_outer_inner_xor {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} {x y : Fin n}
    (hyU : y ∈ gpOuterSet n A) (hxU : x ∉ gpOuterSet n A)
    (hVxy : x ∈ gpInnerSet n A ↔ y ∈ gpInnerSet n A) :
    (ZMod.finEquiv n x ∈ gpSpokeCrossFinset n A) ∨
      (ZMod.finEquiv n y ∈ gpSpokeCrossFinset n A) := by
  rw [mem_gpOuterSet_iff] at hyU hxU
  rw [mem_gpInnerSet_iff, mem_gpInnerSet_iff] at hVxy
  rw [mem_gpSpokeCrossFinset_iff, mem_gpSpokeCrossFinset_iff]
  by_cases hxV : Sum.inr (ZMod.finEquiv n x) ∈ A
  · exact Or.inl (Or.inr ⟨hxV, hxU⟩)
  · exact Or.inr (Or.inl ⟨hyU, fun hyV ↦ hxV (hVxy.mpr hyV)⟩)

private lemma gp_no_equicut_three_odd_subcase {n k : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n)
    (hU2 : ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card = 2)
    (hV0 : ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card = 0)
    (hsp1 : (gpSpokeCrossFinset n A).card = 1)
    (hcop : Nat.gcd n k ≠ 1) : False := by
  let U := gpOuterSet n A
  let V := gpInnerSet n A
  have hgcd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hgcd_ge : 2 ≤ Nat.gcd n k := by omega
  have hk2 : 2 ≤ k := hgcd_ge.trans (Nat.le_of_dvd hk (Nat.gcd_dvd_right n k))
  have hk_half : k ≤ n / 2 := by
    obtain ⟨l, rfl⟩ := hodd
    omega
  obtain ⟨a, hUeq⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (by omega) (by omega) (Nat.gcd_one_right n) hU2
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hdiff := natAbs_sub_card_gpOuter_inner_le_spokes A
  change U.card + V.card = A.card at hsum
  change Int.natAbs ((U.card : ℤ) - (V.card : ℤ)) ≤ (gpSpokeCrossFinset n A).card at hdiff
  have hU_bounds : 2 ≤ U.card ∧ U.card ≤ n / 2 + 1 := by
    obtain ⟨l, rfl⟩ := hodd
    have : U.card = l ∨ U.card = l + 1 := by omega
    rcases this with h | h <;> omega
  have hVshift := mem_iff_add_of_card_edgeBoundaryFinset_stepGraph_eq_zero hk hnk hV0
  have hinj : Set.InjOn (stepAdvance 1 a) (Finset.range n : Set ℕ) := by
    simpa [Nat.gcd_one_right n] using stepAdvance_injOn_range_div_gcd 1 a
  have hmem_lt : ∀ t < n, stepAdvance 1 a t ∈ U ↔ t < U.card := fun t htn ↦ by
    have hU_lt : U.card < n := by omega
    conv_lhs =>
      dsimp only [U]
      rw [hUeq]
    rw [mem_stepArc_iff]
    constructor
    · rintro ⟨s, hs, hs_eq⟩
      change s < U.card at hs
      have hst : s = t := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr htn)) hs_eq
      omega
    · intro hlt
      exact ⟨t, hlt, rfl⟩
  have hstep0 : stepAdvance 1 a (n - k) + ⟨k, by omega⟩ = stepAdvance 1 a 0 := by
    apply Fin.ext
    simp only [stepAdvance_def, mul_one, add_zero, Fin.val_add, Nat.mod_add_mod]
    rw [add_assoc, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have hstep1 : stepAdvance 1 a (n + 1 - k) + ⟨k, by omega⟩ = stepAdvance 1 a 1 := by
    apply Fin.ext
    simp only [stepAdvance_def, mul_one, Fin.val_add, Nat.mod_add_mod]
    rw [add_assoc, Nat.sub_add_cancel (by omega),
      show a.val + (n + 1) = a.val + 1 + n by omega, Nat.add_mod_right]
  let x₀ := stepAdvance 1 a (n - k)
  let y₀ := stepAdvance 1 a 0
  let x₁ := stepAdvance 1 a (n + 1 - k)
  let y₁ := stepAdvance 1 a 1
  have hy₀U : y₀ ∈ U := (hmem_lt 0 (by omega)).mpr (by omega)
  have hx₀U : x₀ ∉ U := by
    rw [hmem_lt (n - k) (by omega)]
    omega
  have hy₁U : y₁ ∈ U := (hmem_lt 1 (by omega)).mpr (by omega)
  have hx₁U : x₁ ∉ U := by
    rw [hmem_lt (n + 1 - k) (by omega)]
    omega
  have hV0_iff : x₀ ∈ V ↔ y₀ ∈ V := by
    simpa only [x₀, y₀, hstep0] using hVshift x₀
  have hV1_iff : x₁ ∈ V ↔ y₁ ∈ V := by
    simpa only [x₁, y₁, hstep1] using hVshift x₁
  obtain hz₀ := spoke_cross_of_outer_inner_xor hy₀U hx₀U hV0_iff
  obtain hz₁ := spoke_cross_of_outer_inner_xor hy₁U hx₁U hV1_iff
  have hneq : ∀ {s t : ℕ}, s < n → t < n → s ≠ t →
      stepAdvance 1 a s ≠ stepAdvance 1 a t := fun hs ht hst heq ↦
    hst (hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hs))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr ht)) heq)
  have hx₀x₁ : x₀ ≠ x₁ := hneq (by omega) (by omega) (by omega)
  have hx₀y₁ : x₀ ≠ y₁ := hneq (by omega) (by omega) (by omega)
  have hy₀x₁ : y₀ ≠ x₁ := hneq (by omega) (by omega) (by omega)
  have hy₀y₁ : y₀ ≠ y₁ := hneq (by omega) (by omega) (by omega)
  have htwo_le : ∃ u v : ZMod n, u ≠ v ∧
      u ∈ gpSpokeCrossFinset n A ∧ v ∈ gpSpokeCrossFinset n A := by
    rcases hz₀ with h0 | h0 <;> rcases hz₁ with h1 | h1
    · exact ⟨ZMod.finEquiv n x₀, ZMod.finEquiv n x₁,
        (ZMod.finEquiv n).injective.ne hx₀x₁, h0, h1⟩
    · exact ⟨ZMod.finEquiv n x₀, ZMod.finEquiv n y₁,
        (ZMod.finEquiv n).injective.ne hx₀y₁, h0, h1⟩
    · exact ⟨ZMod.finEquiv n y₀, ZMod.finEquiv n x₁,
        (ZMod.finEquiv n).injective.ne hy₀x₁, h0, h1⟩
    · exact ⟨ZMod.finEquiv n y₀, ZMod.finEquiv n y₁,
        (ZMod.finEquiv n).injective.ne hy₀y₁, h0, h1⟩
  obtain ⟨u, v, huv, hu, hv⟩ := htwo_le
  have hsub : ({u, v} : Finset (ZMod n)) ⊆ gpSpokeCrossFinset n A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hcard_le : 2 ≤ (gpSpokeCrossFinset n A).card := by
    calc 2 = ({u, v} : Finset (ZMod n)).card := (Finset.card_pair huv).symm
      _ ≤ (gpSpokeCrossFinset n A).card := Finset.card_le_card hsub
  omega

/-- For `4 ≤ n`, `1 ≤ k`, and `2 * k < n`, `GP(n, k)` admits no equal-sided cut (`|A| = n`) of
cardinality `3`. -/
theorem gp_no_equicut_three {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (hk : 1 ≤ k) (hnk : 2 * k < n)
    {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card ≠ 3 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn
    have hhand := three_mul_card_eq_two_mul_induce_add_cut hn3 hk hnk A
    obtain ⟨l, rfl⟩ := heven
    omega
  · have hn5 : 5 ≤ n := by
      obtain ⟨l, rfl⟩ := hodd
      omega
    intro hcut
    have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) hk hnk A
    have hsp_lt : (gpSpokeCrossFinset n A).card < n := by omega
    obtain ⟨hU, hUc, hV, hVc⟩ := gpOuter_inner_proper_nonempty_of_spokes_lt hA hsp_lt
    have hU_ge : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
        (Nat.gcd_one_right n) hU hUc
    by_cases hcop : Nat.gcd n k = 1
    · have hV_ge : 2 ≤ ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card :=
        two_le_card_edgeBoundaryFinset_stepGraph_of_coprime hk hnk hcop hV hVc
      omega
    · have hV_even := even_card_edgeBoundaryFinset_stepGraph hk hnk (gpInnerSet n A)
      have hU_even := even_card_edgeBoundaryFinset_stepGraph (n := n) (j := 1)
        (by omega) (by omega) (gpOuterSet n A)
      have hsp_mod : (gpSpokeCrossFinset n A).card % 2 = 1 := by
        rw [card_gpSpokeCrossFinset_mod_two, hA]
        exact Nat.odd_iff.mp hodd
      obtain ⟨mV, hmV⟩ := hV_even
      obtain ⟨mU, hmU⟩ := hU_even
      have hU2 : ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card = 2 := by omega
      have hV0 : ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card = 0 := by omega
      have hsp1 : (gpSpokeCrossFinset n A).card = 1 := by omega
      exact gp_no_equicut_three_odd_subcase hn5 hodd hk hnk hA hU2 hV0 hsp1 hcop

/-- For even `n ≥ 4`, `1 ≤ k`, and `2 * k < n`, every equal-sided cut (`|A| = n`) of `GP(n, k)`
has even cardinality. -/
theorem gp_even_equicut_of_even {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (heven : Even n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    Even ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn
  have hhand := three_mul_card_eq_two_mul_induce_add_cut hn3 hk hnk A
  rw [hA] at hhand
  obtain ⟨l, rfl⟩ := heven
  refine ⟨3 * l - ((generalizedPetersenGraph (l + l) k).induce (A : Set _)).edgeFinset.card, ?_⟩
  omega

/-- For even `n ≥ 4`, `1 ≤ k`, and `2 * k < n`, `GP(n, k)` has no odd cut with equal sides. -/
theorem gp_not_odd_equicut_of_even {n k : ℕ} [NeZero n] (hn : 4 ≤ n) (heven : Even n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    ¬ Odd ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card :=
  Nat.not_odd_iff_even.mpr (gp_even_equicut_of_even hn heven hk hnk hA)

/-- For odd `n ≥ 5`, `1 ≤ k`, and `2 * k < n`, every equal-sided cut (`|A| = n`) of `GP(n, k)`
has odd cardinality. -/
theorem gp_odd_equicut_of_odd {n k : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    Odd ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  have hn3 : 3 ≤ n := Nat.le_trans (by decide) hn
  have hhand := three_mul_card_eq_two_mul_induce_add_cut hn3 hk hnk A
  rw [hA] at hhand
  obtain ⟨l, rfl⟩ := hodd
  refine ⟨3 * l + 1 - ((generalizedPetersenGraph (2 * l + 1) k).induce
    (A : Set _)).edgeFinset.card, ?_⟩
  omega

/-- For odd `n ≥ 5`, `1 ≤ k`, and `2 * k < n`, `GP(n, k)` has no even cut with equal sides. -/
theorem gp_not_even_equicut_of_odd {n k : ℕ} [NeZero n] (hn : 5 ≤ n) (hodd : Odd n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.card = n) :
    ¬ Even ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card :=
  Nat.not_even_iff_odd.mpr (gp_odd_equicut_of_odd hn hodd hk hnk hA)

end ForbiddenCuts

/-! ### 3. 3-Edge-Connectivity of Generalized Petersen Graphs -/

section EdgeConnectivity

private lemma three_le_card_stepCoset {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (v : Fin n) :
    3 ≤ (stepCoset n k (v.val % Nat.gcd n k)).card := by
  let m : ℕ := n / Nat.gcd n k
  have hgcd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hgcd_le : Nat.gcd n k ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hm_mul : m * Nat.gcd n k = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  have hm_ge : 3 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 2 := by omega
    have hle : m * Nat.gcd n k ≤ 2 * Nat.gcd n k := Nat.mul_le_mul_right _ hm_le
    omega
  let S : Finset (Fin n) := (Finset.range m).image (stepAdvance k v)
  have hS_sub : S ⊆ stepCoset n k (v.val % Nat.gcd n k) := by
    intro w hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_stepCoset_iff, stepAdvance_mod_gcd]
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn (stepAdvance_injOn_range_div_gcd k v), Finset.card_range]
  exact hm_ge.trans (hS_card ▸ Finset.card_le_card hS_sub)

private lemma two_le_cut_of_small_nonempty {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    {V : Finset (Fin n)} (hV : V.Nonempty) (hVle : V.card ≤ 2) :
    2 ≤ ((stepGraph n k).edgeBoundaryFinset V).card := by
  obtain ⟨v, hv⟩ := hV
  let r : ℕ := v.val % Nat.gcd n k
  have hgcd_pos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
  have hr_lt : r < Nat.gcd n k := Nat.mod_lt _ hgcd_pos
  have hv_mem : v ∈ V ∩ stepCoset n k r :=
    Finset.mem_inter.mpr ⟨hv, mem_stepCoset_iff.mpr rfl⟩
  have hcoset_ge : 3 ≤ (stepCoset n k r).card := three_le_card_stepCoset hk hnk v
  have hnot_sub : ¬ stepCoset n k r ⊆ V := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwC, hwV⟩ := Finset.not_subset.mp hnot_sub
  have hw_mem : w ∈ Vᶜ ∩ stepCoset n k r :=
    Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hwV, hwC⟩
  have hfilt : 1 ≤ ((Finset.range (Nat.gcd n k)).filter fun s ↦
      (V ∩ stepCoset n k s).Nonempty ∧ (Vᶜ ∩ stepCoset n k s).Nonempty).card :=
    Finset.one_le_card.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hr_lt, ⟨v, hv_mem⟩, ⟨w, hw_mem⟩⟩⟩
  have hbd := two_mul_card_split_cosets_le_card_edgeBoundaryFinset_stepGraph hk hnk V
  omega

private lemma card_gpInnerSet_le_spokes_of_outer_empty {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hU : gpOuterSet n A = ∅) :
    (gpInnerSet n A).card ≤ (gpSpokeCrossFinset n A).card := by
  let f : Fin n ↪ ZMod n := (ZMod.finEquiv n).toEquiv.toEmbedding
  have hsub : (gpInnerSet n A).map f ⊆ gpSpokeCrossFinset n A := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    rw [mem_gpInnerSet_iff] at hi
    have hiU : i ∉ gpOuterSet n A := by simp [hU]
    rw [mem_gpOuterSet_iff] at hiU
    exact mem_gpSpokeCrossFinset_iff.mpr (Or.inr ⟨hi, hiU⟩)
  rw [← Finset.card_map f]
  exact Finset.card_le_card hsub

private lemma card_gpOuterSet_le_spokes_of_inner_empty {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hV : gpInnerSet n A = ∅) :
    (gpOuterSet n A).card ≤ (gpSpokeCrossFinset n A).card := by
  let f : Fin n ↪ ZMod n := (ZMod.finEquiv n).toEquiv.toEmbedding
  have hsub : (gpOuterSet n A).map f ⊆ gpSpokeCrossFinset n A := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    rw [mem_gpOuterSet_iff] at hi
    have hiV : i ∉ gpInnerSet n A := by simp [hV]
    rw [mem_gpInnerSet_iff] at hiV
    exact mem_gpSpokeCrossFinset_iff.mpr (Or.inl ⟨hi, hiV⟩)
  rw [← Finset.card_map f]
  exact Finset.card_le_card hsub

private lemma gpOuterSet_eq_gpInnerSet_of_spokes_zero {n : ℕ} [NeZero n]
    {A : Finset (ZMod n ⊕ ZMod n)} (hsp : (gpSpokeCrossFinset n A).card = 0) :
    gpOuterSet n A = gpInnerSet n A := by
  have hsp_empty : gpSpokeCrossFinset n A = ∅ := Finset.card_eq_zero.mp hsp
  ext i
  rw [mem_gpOuterSet_iff, mem_gpInnerSet_iff]
  have hi : ZMod.finEquiv n i ∉ gpSpokeCrossFinset n A := by simp [hsp_empty]
  rw [mem_gpSpokeCrossFinset_iff] at hi
  tauto

private lemma not_stepArc_step_invariant {n k m : ℕ} (hk : 1 ≤ k) (hnk : 2 * k < n)
    (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin n)
    (hinv : ∀ x : Fin n, x ∈ stepArc 1 a m ↔ x + ⟨k, by omega⟩ ∈ stepArc 1 a m) : False := by
  have hinj : Set.InjOn (stepAdvance 1 a) (Finset.range n : Set ℕ) := by
    simpa [Nat.gcd_one_right n] using stepAdvance_injOn_range_div_gcd 1 a
  have hmem_lt : ∀ t < n, stepAdvance 1 a t ∈ stepArc 1 a m ↔ t < m := fun t htn ↦ by
    rw [mem_stepArc_iff]
    constructor
    · rintro ⟨s, hs, hs_eq⟩
      have hst : s = t := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr htn)) hs_eq
      omega
    · intro hlt
      exact ⟨t, hlt, rfl⟩
  by_cases hmk : m ≤ n - k
  · have hm1_lt : m - 1 < n := by omega
    have hmk_lt : m - 1 + k < n := by omega
    have hin : stepAdvance 1 a (m - 1) ∈ stepArc 1 a m := (hmem_lt (m - 1) hm1_lt).mpr (by omega)
    have hout : stepAdvance 1 a (m - 1 + k) ∉ stepArc 1 a m := by
      rw [hmem_lt (m - 1 + k) hmk_lt]
      omega
    have hadd : stepAdvance 1 a (m - 1) + ⟨k, by omega⟩ = stepAdvance 1 a (m - 1 + k) := by
      apply Fin.ext
      simp only [stepAdvance_def, mul_one, Fin.val_add, Nat.mod_add_mod]
      rw [add_assoc]
    exact hout (hadd ▸ (hinv _).mp hin)
  · have hn1_not : stepAdvance 1 a (n - 1) ∉ stepArc 1 a m := by
      rw [hmem_lt (n - 1) (by omega)]
      omega
    have hk1_lt : k - 1 < n := by omega
    have hk1_in : stepAdvance 1 a (k - 1) ∈ stepArc 1 a m :=
      (hmem_lt (k - 1) hk1_lt).mpr (by omega)
    have hadd : stepAdvance 1 a (n - 1) + ⟨k, by omega⟩ = stepAdvance 1 a (k - 1) := by
      apply Fin.ext
      simp only [stepAdvance_def, mul_one, Fin.val_add, Nat.mod_add_mod]
      have hwrap : a.val + (n - 1) + k = a.val + (k - 1) + n := by omega
      rw [hwrap, Nat.add_mod_right]
    exact hn1_not ((hinv _).mpr (hadd ▸ hk1_in))

private lemma three_le_cut_of_outer_empty {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.Nonempty)
    (hU : gpOuterSet n A = ∅) :
    3 ≤ ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph hn hk hnk A
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hV_pos : 1 ≤ (gpInnerSet n A).card := by
    have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr hA
    rw [hU, Finset.card_empty, zero_add] at hsum
    omega
  have hV_le_sp : (gpInnerSet n A).card ≤ (gpSpokeCrossFinset n A).card :=
    card_gpInnerSet_le_spokes_of_outer_empty hU
  by_cases hV3 : 3 ≤ (gpInnerSet n A).card
  · omega
  · have hV2 : 2 ≤ ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card :=
      two_le_cut_of_small_nonempty hk hnk (Finset.card_pos.mp (by omega)) (by omega)
    omega

private lemma three_le_cut_of_inner_empty {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.Nonempty)
    (hV : gpInnerSet n A = ∅) :
    3 ≤ ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph hn hk hnk A
  have hsum := card_gpOuterSet_add_card_gpInnerSet A
  have hU_pos : 1 ≤ (gpOuterSet n A).card := by
    have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr hA
    rw [hV, Finset.card_empty, add_zero] at hsum
    omega
  have hU_le_sp : (gpOuterSet n A).card ≤ (gpSpokeCrossFinset n A).card :=
    card_gpOuterSet_le_spokes_of_inner_empty hV
  by_cases hU3 : 3 ≤ (gpOuterSet n A).card
  · omega
  · have hUc : (gpOuterSet n A)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      omega
    have hU2 : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
        (Nat.gcd_one_right n) (Finset.card_pos.mp (by omega)) hUc
    omega

private lemma three_le_card_edgeBoundaryFinset_gp {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) {A : Finset (ZMod n ⊕ ZMod n)} (hA : A.Nonempty)
    (hAc : Aᶜ.Nonempty) :
    3 ≤ ((generalizedPetersenGraph n k).edgeBoundaryFinset A).card := by
  by_cases hU : gpOuterSet n A = ∅
  · exact three_le_cut_of_outer_empty hn hk hnk hA hU
  · by_cases hUc : (gpOuterSet n A)ᶜ = ∅
    · rw [← edgeBoundaryFinset_compl]
      have hUc' : gpOuterSet n Aᶜ = ∅ := by rw [gpOuterSet_compl, hUc]
      exact three_le_cut_of_outer_empty hn hk hnk hAc hUc'
    · by_cases hV : gpInnerSet n A = ∅
      · exact three_le_cut_of_inner_empty hn hk hnk hA hV
      · by_cases hVc : (gpInnerSet n A)ᶜ = ∅
        · rw [← edgeBoundaryFinset_compl]
          have hVc' : gpInnerSet n Aᶜ = ∅ := by rw [gpInnerSet_compl, hVc]
          exact three_le_cut_of_inner_empty hn hk hnk hAc hVc'
        · have hUne : (gpOuterSet n A).Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
          have hUcne : (gpOuterSet n A)ᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUc
          have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph hn hk hnk A
          have hU_ge : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
            two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
              (Nat.gcd_one_right n) hUne hUcne
          by_cases hsp0 : (gpSpokeCrossFinset n A).card = 0
          · have hUV := gpOuterSet_eq_gpInnerSet_of_spokes_zero hsp0
            by_cases hU2 : ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card = 2
            · have hV_even := even_card_edgeBoundaryFinset_stepGraph hk hnk (gpInnerSet n A)
              by_cases hV0 : ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card = 0
              · exfalso
                obtain ⟨a, hUeq⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
                  (by omega) (by omega) (Nat.gcd_one_right n) hU2
                have hm1 : 1 ≤ (gpOuterSet n A).card := Finset.one_le_card.mpr hUne
                have hmn : (gpOuterSet n A).card < n := by
                  have := Finset.card_pos.mpr hUcne
                  rw [Finset.card_compl, Fintype.card_fin] at this
                  omega
                have hinv := mem_iff_add_of_card_edgeBoundaryFinset_stepGraph_eq_zero hk hnk hV0
                rw [← hUV, hUeq] at hinv
                exact not_stepArc_step_invariant hk hnk hm1 hmn a hinv
              · obtain ⟨m, hm⟩ := hV_even
                omega
            · have hU4 := four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two
                (by omega) (by omega) (Nat.gcd_one_right n) hUne hUcne hU2
              omega
          · omega

/-- **3-edge-connectivity of `GP(n, k)`**: for `3 ≤ n`, `1 ≤ k`, and `2 * k < n`, `GP(n, k)` is
`3`-edge-connected. -/
theorem isEdgeConnected_three_generalizedPetersenGraph {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).IsEdgeConnected 3 :=
  isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr fun _ hA hAc ↦
    three_le_card_edgeBoundaryFinset_gp hn hk hnk hA hAc

/-- **Exact edge-connectivity of `GP(n, k)`**: for `3 ≤ n`, `1 ≤ k`, and `2 * k < n`,
`(generalizedPetersenGraph n k).edgeConnectivity = 3`. -/
theorem edgeConnectivity_generalizedPetersenGraph {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).edgeConnectivity = 3 := by
  have : Nontrivial (ZMod n ⊕ ZMod n) := ⟨.inl 0, .inr 0, Sum.inl_ne_inr⟩
  refine le_antisymm ?_ ?_
  · refine ((generalizedPetersenGraph n k).edgeConnectivity_le_degree (.inl 0)).trans ?_
    rw [isRegularOfDegree_generalizedPetersenGraph hn hk hnk (.inl 0)]
    rfl
  · exact isEdgeConnected_iff_le_edgeConnectivity.mp
      (isEdgeConnected_three_generalizedPetersenGraph hn hk hnk)

end EdgeConnectivity

end Papers.arxiv_2110_03264
