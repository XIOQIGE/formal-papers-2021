module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl and Janos Pach, "On
   well-connected sets of strings", arXiv:2102.10704 (v2), https://arxiv.org/abs/2102.10704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinExactness
public import Papers.arxiv_2102_10704.ChainSubspaces

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exactness of the Join Boundary Complex and Well-Connected String Sets

Exactness of the $\mathrm{GF}(2)$ simplicial boundary sequence on the indexed join complex
$K_1 * \dots * K_n$, alternating dimension formulas for boundary kernels, and sharp existence and
tightness theorems for well-connected and odd-well-connected subsets of Cartesian string products
(`arXiv:2102.10704v2`).

## Main declarations

- `Papers.arxiv_2102_10704.not_isWellConnected_of_subset_avoidingComplSet`,
  `Papers.arxiv_2102_10704.not_exists_wellConnected_subset_avoidingComplSet`,
  `Papers.arxiv_2102_10704.not_exists_oddWellConnected_subset_avoidingComplSet`: no nonempty
  subset of the extremal avoiding complement $T_0(y)$ is well-connected or odd-well-connected.
- `Papers.arxiv_2102_10704.joinBoundary_comp_joinBoundary`,
  `Papers.arxiv_2102_10704.joinBoundary_joinBoundary_apply`,
  `Papers.arxiv_2102_10704.range_joinBoundary_le_ker`: the boundary operators satisfy
  $\partial_m \circ \partial_{m+1} = 0$, hence
  $\mathrm{im}(\partial_{m+1}) \subseteq \ker(\partial_m)$.
- `Papers.arxiv_2102_10704.range_joinBoundary_eq_ker`,
  `Papers.arxiv_2102_10704.exact_joinBoundary`: exactness
  $\mathrm{im}(\partial_{m+1}) = \ker(\partial_m)$ for $m < n$ when all factor sets are nonempty.
- `Papers.arxiv_2102_10704.finrank_joinChain_eq_finrank_ker_add_range`,
  `Papers.arxiv_2102_10704.finrank_ker_joinBoundary`,
  `Papers.arxiv_2102_10704.finrank_ker_joinBoundary_top`,
  `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker`: rank-nullity and alternating-sum
  formulas for $\dim_{\mathrm{GF}(2)} \ker(\partial_k)$, yielding
  $\dim_{\mathrm{GF}(2)} \ker(\partial_n) = \prod_i (|X_i| - 1)$ and
  $\dim_{\mathrm{GF}(2)} V_n - \dim_{\mathrm{GF}(2)} \ker(\partial_n) =
    \prod_i |X_i| - \prod_i (|X_i| - 1)$.
- `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt`,
  `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_oddWellConnected_subset`,
  `Papers.arxiv_2102_10704.exists_wellConnected_subset_of_ncard_gt`,
  `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_wellConnected_subset`: sharp existence
  and tightness of nonempty odd-well-connected and well-connected subsets above the threshold
  $\prod_i |X_i| - \prod_i (|X_i| - 1)$.

## Source correspondence

- `main.tex`, Section 1 (``, ``, Theorem 1):
  `Papers.arxiv_2102_10704.not_isWellConnected_of_subset_avoidingComplSet`,
  `Papers.arxiv_2102_10704.not_exists_wellConnected_subset_avoidingComplSet`,
  `Papers.arxiv_2102_10704.not_exists_oddWellConnected_subset_avoidingComplSet`,
  `Papers.arxiv_2102_10704.exists_wellConnected_subset_of_ncard_gt`,
  `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_wellConnected_subset`.
- `main.tex`, Section 2 (``, Lemma 3, ``,
  Corollary 4, Corollary 5, Theorem 6):
  `Papers.arxiv_2102_10704.joinBoundary_comp_joinBoundary`,
  `Papers.arxiv_2102_10704.range_joinBoundary_le_ker`,
  `Papers.arxiv_2102_10704.range_joinBoundary_eq_ker`,
  `Papers.arxiv_2102_10704.exact_joinBoundary`,
  `Papers.arxiv_2102_10704.finrank_joinChain_eq_finrank_ker_add_range`,
  `Papers.arxiv_2102_10704.finrank_ker_joinBoundary`,
  `Papers.arxiv_2102_10704.finrank_ker_joinBoundary_top`,
  `Papers.arxiv_2102_10704.finrank_joinChain_sub_finrank_ker`,
  `Papers.arxiv_2102_10704.exists_oddWellConnected_subset_of_ncard_gt`,
  `Papers.arxiv_2102_10704.exists_ncard_eq_and_not_exists_oddWellConnected_subset`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10704

open AlgebraicTopology

section TightnessAvoidingComplSet

/-- No nonempty subset of `avoidingComplSet y` is well-connected. -/
theorem not_isWellConnected_of_subset_avoidingComplSet {n : ℕ} {X : Fin n → Type*}
    {y : (i : Fin n) → X i} {W : Set ((i : Fin n) → X i)} (hW : W ⊆ avoidingComplSet y)
    (hne : W.Nonempty) : ¬ IsWellConnected W := by
  classical
  intro hwc
  have hex : ∃ m : ℕ, ∃ x ∈ W, coordMatchCount y x = m := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨coordMatchCount y x₀, x₀, hx₀, rfl⟩
  obtain ⟨x, hxW, hxm⟩ := Nat.find_spec hex
  obtain ⟨k, hxk⟩ := exists_eq_of_mem_avoidingComplSet (hW hxW)
  obtain ⟨x', hx'W, hdiff⟩ := isWellConnected_iff.mp hwc x hxW k
  have hne_xx' : x' ≠ x := fun heq ↦ (hdiff k).mpr rfl (congrFun heq k)
  have hsame : ∀ j : Fin n, j ≠ k → x' j = x j :=
    fun j hj ↦ not_ne_iff.mp (mt (hdiff j).mp hj)
  have hdec : coordMatchCount y x' + 1 = Nat.find hex :=
    (coordMatchCount_add_one_eq_of_ne_of_sameExcept hxk hne_xx' hsame).trans hxm
  exact Nat.find_min hex (Nat.lt_of_succ_le hdec.le) ⟨x', hx'W, rfl⟩

/-- The extremal avoiding complement `avoidingComplSet y` contains no nonempty well-connected
subset. -/
theorem not_exists_wellConnected_subset_avoidingComplSet {n : ℕ} {X : Fin n → Type*}
    (y : (i : Fin n) → X i) : ¬ ∃ W ⊆ avoidingComplSet y, W.Nonempty ∧ IsWellConnected W := by
  rintro ⟨W, hW, hne, hwc⟩
  exact not_isWellConnected_of_subset_avoidingComplSet hW hne hwc

/-- The extremal avoiding complement `avoidingComplSet y` contains no nonempty odd-well-connected
subset. -/
theorem not_exists_oddWellConnected_subset_avoidingComplSet {n : ℕ} {X : Fin n → Type*}
    (y : (i : Fin n) → X i) : ¬ ∃ W ⊆ avoidingComplSet y, W.Nonempty ∧ IsOddWellConnected W := by
  rintro ⟨W, hW, hne, howc⟩
  exact not_isWellConnected_of_subset_avoidingComplSet hW hne howc.isWellConnected

end TightnessAvoidingComplSet

section ChainComplexAndExactSequence

/-- Composing consecutive simplicial boundary maps over `ZMod 2` yields the zero homomorphism. -/
theorem joinBoundary_comp_joinBoundary {n : ℕ} (X : Fin n → Type*) (m : ℕ) :
    (joinBoundary X m).comp (joinBoundary X (m + 1)) = 0 :=
  indexedJoinBoundary_comp_indexedJoinBoundary X m

/-- Applying consecutive simplicial boundary maps to any `(m + 1)`-chain gives `0`. -/
theorem joinBoundary_joinBoundary_apply {n : ℕ} {X : Fin n → Type*} (m : ℕ)
    (v : JoinChain X (m + 1)) : joinBoundary X m (joinBoundary X (m + 1) v) = 0 :=
  indexedJoinBoundary_indexedJoinBoundary_apply m v

/-- The image of `(m + 1)`-dimensional join chains under `joinBoundary` is contained in the kernel
of `joinBoundary X m`. -/
theorem range_joinBoundary_le_ker {n : ℕ} (X : Fin n → Type*) (m : ℕ) :
    LinearMap.range (joinBoundary X (m + 1)) ≤ LinearMap.ker (joinBoundary X m) :=
  range_indexedJoinBoundary_le_ker X m

/-- On the indexed join complex of nonempty factors `X i`, the image of `joinBoundary X (m + 1)`
equals the kernel of `joinBoundary X m` in every degree `m < n`. -/
theorem range_joinBoundary_eq_ker {n : ℕ} (X : Fin n → Type*) [∀ i, Nonempty (X i)] {m : ℕ}
    (hm : m < n) :
    LinearMap.range (joinBoundary X (m + 1)) = LinearMap.ker (joinBoundary X m) :=
  range_indexedJoinBoundary_eq_ker X hm

/-- For nonempty factor sets `X i`, the consecutive boundary maps `joinBoundary X (m + 1)` and
`joinBoundary X m` form an exact pair in every degree `m < n`. -/
theorem exact_joinBoundary {n : ℕ} (X : Fin n → Type*) [∀ i, Nonempty (X i)] {m : ℕ}
    (hm : m < n) : Function.Exact (joinBoundary X (m + 1)) (joinBoundary X m) :=
  exact_indexedJoinBoundary X hm

/-- Rank-nullity decomposition for the `k`-th simplicial boundary map over `ZMod 2`. -/
theorem finrank_joinChain_eq_finrank_ker_add_range {n : ℕ} (X : Fin n → Type*)
    [∀ i, Finite (X i)] (k : ℕ) :
    Module.finrank (ZMod 2) (JoinChain X k) =
      Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X k)) +
        Module.finrank (ZMod 2) (LinearMap.range (joinBoundary X k)) :=
  finrank_indexedJoinChain_eq_finrank_ker_add_range X k

/-- Alternating-sum formula for the $\mathrm{GF}(2)$-dimension of $\ker(\partial_k)$ in degrees
$k \le n$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_ker_joinBoundary {n : ℕ} (X : Fin n → Type*) [∀ i, Finite (X i)]
    [∀ i, Nonempty (X i)] {k : ℕ} (hk : k ≤ n) :
    (Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X k)) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - i) * (Module.finrank (ZMod 2) (JoinChain X i) : ℤ) :=
  finrank_ker_indexedJoinBoundary X hk

/-- The $\mathrm{GF}(2)$-dimension of the top boundary kernel $\ker(\partial_n)$ equals
$\prod_i (|X_i| - 1)$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_ker_joinBoundary_top {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] :
    Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X n)) =
      ∏ i : Fin n, (Fintype.card (X i) - 1) :=
  finrank_ker_indexedJoinBoundary_top X

/-- The codimension of $\ker(\partial_n)$ inside `JoinChain X n` equals
$\prod_i |X_i| - \prod_i (|X_i| - 1)$ when all factor sets `X i` are finite and nonempty. -/
theorem finrank_joinChain_sub_finrank_ker {n : ℕ} (X : Fin n → Type*) [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] :
    Module.finrank (ZMod 2) (JoinChain X n) -
        Module.finrank (ZMod 2) (LinearMap.ker (joinBoundary X n)) =
      (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) :=
  finrank_indexedJoinChain_sub_finrank_ker X

end ChainComplexAndExactSequence

section MainTheorems

/-- Every set `T` of strings in a finite product with `|X i| > 1` and cardinality strictly
exceeding `∏ i, |X i| - ∏ i, (|X i| - 1)` contains a nonempty odd-well-connected subset. -/
theorem exists_oddWellConnected_subset_of_ncard_gt {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] {T : Set ((i : Fin n) → X i)} (hX : ∀ i, 1 < Fintype.card (X i))
    (hT : (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) < T.ncard) :
    ∃ W ⊆ T, W.Nonempty ∧ IsOddWellConnected W := by
  let _ : ∀ i, Nonempty (X i) := fun i ↦ Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i))
  let VT : Submodule (ZMod 2) (JoinChain X n) :=
    Submodule.span (ZMod 2) ((fun x ↦ joinBasisVec (stringEquivJoinSimplex X x)) '' T)
  let K : Submodule (ZMod 2) (JoinChain X n) := LinearMap.ker (joinBoundary X n)
  have hVT : Module.finrank (ZMod 2) VT = T.ncard := finrank_span_joinBasisVec_image T
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq VT K
  have hsup_le : Module.finrank (ZMod 2) ↥(VT ⊔ K) ≤ Module.finrank (ZMod 2) (JoinChain X n) :=
    Submodule.finrank_le (VT ⊔ K)
  have hK_le : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) (JoinChain X n) :=
    Submodule.finrank_le K
  have hcodim :
      Module.finrank (ZMod 2) (JoinChain X n) - Module.finrank (ZMod 2) K =
        (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) :=
    finrank_joinChain_sub_finrank_ker X
  have hinf_pos : 0 < Module.finrank (ZMod 2) ↥(VT ⊓ K) := by omega
  have hne_bot : VT ⊓ K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact Nat.lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff (VT ⊓ K)).mp hne_bot
  obtain ⟨W, hWT, rfl⟩ := mem_span_joinBasisVec_image_iff.mp hv_mem.1
  exact ⟨W, hWT, stringSetChain_ne_zero_iff.mp hv_ne,
    (joinBoundary_stringSetChain_eq_zero_iff W).mp hv_mem.2⟩

/-- When `|X i| > 1` for every coordinate `i`, there exists a set `T₀` of strings of cardinality
`∏ i, |X i| - ∏ i, (|X i| - 1)` containing no nonempty odd-well-connected subset. -/
theorem exists_ncard_eq_and_not_exists_oddWellConnected_subset {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] (hX : ∀ i, 1 < Fintype.card (X i)) :
    ∃ T₀ : Set ((i : Fin n) → X i),
      T₀.ncard = (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) ∧
        ¬ ∃ W ⊆ T₀, W.Nonempty ∧ IsOddWellConnected W := by
  let y : (i : Fin n) → X i := fun i ↦ (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i))).some
  exact ⟨avoidingComplSet y, ncard_avoidingComplSet y,
    not_exists_oddWellConnected_subset_avoidingComplSet y⟩

/-- Every set `T` of strings in a finite product with `|X i| > 1` and cardinality strictly
exceeding `∏ i, |X i| - ∏ i, (|X i| - 1)` contains a nonempty well-connected subset. -/
theorem exists_wellConnected_subset_of_ncard_gt {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] {T : Set ((i : Fin n) → X i)} (hX : ∀ i, 1 < Fintype.card (X i))
    (hT : (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) < T.ncard) :
    ∃ W ⊆ T, W.Nonempty ∧ IsWellConnected W := by
  obtain ⟨W, hWT, hne, howc⟩ := exists_oddWellConnected_subset_of_ncard_gt hX hT
  exact ⟨W, hWT, hne, howc.isWellConnected⟩

/-- When `|X i| > 1` for every coordinate `i`, there exists a set `T₀` of strings of cardinality
`∏ i, |X i| - ∏ i, (|X i| - 1)` containing no nonempty well-connected subset. -/
theorem exists_ncard_eq_and_not_exists_wellConnected_subset {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] (hX : ∀ i, 1 < Fintype.card (X i)) :
    ∃ T₀ : Set ((i : Fin n) → X i),
      T₀.ncard = (∏ i : Fin n, Fintype.card (X i)) - (∏ i : Fin n, (Fintype.card (X i) - 1)) ∧
        ¬ ∃ W ⊆ T₀, W.Nonempty ∧ IsWellConnected W := by
  let y : (i : Fin n) → X i := fun i ↦ (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hX i))).some
  exact ⟨avoidingComplSet y, ncard_avoidingComplSet y,
    not_exists_wellConnected_subset_avoidingComplSet y⟩

end MainTheorems

end Papers.arxiv_2102_10704
