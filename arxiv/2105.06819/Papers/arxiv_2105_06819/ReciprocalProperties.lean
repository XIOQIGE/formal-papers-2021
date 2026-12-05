module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06819.ShadowTwistOne
public import Papers.arxiv_2105_06819.ShadowTwistTwo
public import PaperLib.Combinatorics.VertexSpan.Metric

import Mathlib.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Reciprocal and Anti-Reciprocal Properties of Shadow-Twist Graphs

Formalizes Section 5 ("Application") of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Odd `m`, `F_1^m(G)` (Theorems 5.1 & 5.2)**: `thm_5_1_hasPropNegR`,
   `thm_5_1_hasPropNegSR_iff`, `thm_5_1_sharp`, `thm_5_2_hasPropR`, `thm_5_2_hasPropSR_iff`, and
   `thm_5_2_sharp`, characterizing exactly when `F_1^m(G)` inherits `(-SR)` or `(SR)`.
2. **Even `m`, `F_1^m(G)` (Theorems 5.3 & 5.4)**: `thm_5_3_iff` (`(SR) ↔ (-SR)`) and
   `thm_5_4_iff` (`(-SR) ↔ (SR)`), using a max-modulus finite-support argument for the converse.
3. **All `2 ≤ m`, `F_2^m(G)` (Theorems 5.5 & 5.6)**: `thm_5_5_iff` and `thm_5_6_iff` (plus
   `thm_5_6_hasPropNegR_iff`), characterizing `(R)` and `(-SR)` on `F_2^m(G)` for connected `G` via
   `G.IsBipartite`.
4. **Concrete Examples 5.1–5.5**: `fig6Graph` (Figure 6), `(completeGraph (Fin 3)).coronaK1`
   (`K_3 ∘ K_1`), `SimpleGraph.pathGraph 4` (`P_4`), and explicit sharpness witnesses at `m = 3`.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 5 (L2022–L2291):
- Theorem 5.1 (L2029–L2040) → `thm_5_1_hasPropNegR`, `thm_5_1_hasPropNegSR_iff`,
  `thm_5_1_sharp`, `not_hasPropNegSR_shadowTwistOne_of_odd`.
- Example 5.1 (L2043–L2064, Figure 6) → `fig6Graph`, `charpoly_adjMatrix_fig6Graph`,
  `hasPropSR_fig6Graph`, `example_5_1_fig6Graph`.
- Theorem 5.2 (L2065–L2070) → `thm_5_2_hasPropR`, `thm_5_2_hasPropSR_iff`, `thm_5_2_sharp`,
  `not_hasPropSR_shadowTwistOne_of_odd`.
- Theorem 5.3 (L2072–L2086) & Example 5.2 (L2095–L2105) → `thm_5_3_iff`, `example_5_2_fig6Graph`.
- Theorem 5.4 (L2106–L2111) & Example 5.3 (L2113–L2144) → `thm_5_4_iff`,
  `charpoly_adjMatrix_coronaK1_completeGraph_fin_three`,
  `hasPropNegSR_coronaK1_completeGraph_fin_three`, `example_5_3_coronaK1_K3`.
- Theorem 5.5 (L2218–L2231) & Example 5.4 (L2240–L2249) → `thm_5_5_iff`,
  `charpoly_adjMatrix_pathGraph_four`, `hasPropR_pathGraph_four`, `example_5_4_pathGraph_four`.
- Example 5.5 (L2251–L2269) → `example_5_5_not_hasPropR_shadowTwistTwo_three_fig6Graph`.
- Theorem 5.6 (L2285–L2290) → `thm_5_6_hasPropNegR_iff`, `thm_5_6_iff`.

## Formalization Notes

1. Operation 4.1 (`subdivision_final.tex` L1531) introduces `F_1^m(G)` for `m > 3`. For `m = 3`
   (the smallest odd `m ≥ 2`), `1` has multiplicity `(3 - 3) / 2 = 0` in the Kronecker base matrix,
   so `F_1^3(G)` can fail `(-R)` (for `fig6Graph`, `-1` is an eigenvalue but `1` is not; see
   `not_hasPropNegR_shadowTwistOne_three_fig6Graph`) and `(R)` (for `K_3 ∘ K_1`, `-(1 + √2)` is
   an eigenvalue but `1 - √2` is not; see `not_hasPropR_shadowTwistOne_three_coronaK1_K3`). Thus
   `3 < m` (matching `m > 3`) is required for `thm_5_1_hasPropNegR` and `thm_5_2_hasPropR`, while
   `thm_5_1_hasPropNegSR_iff` and `thm_5_2_hasPropSR_iff` hold for all odd `2 ≤ m`.
2. Theorems 5.1 and 5.2 (L2029–L2040, L2065–L2070) assert unconditionally that `F_1^m(G)` does
   not satisfy `(-SR)` (resp. `(SR)`), assuming `λ` and `-λ` have different multiplicities in
   `F_1^m(G)`. In fact, `F_1^m(G)` satisfies `(-SR)` (resp. `(SR)`) if and only if `G` has
   symmetric spectrum (`∀ r, G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r)`), which
   holds whenever `G` is bipartite; sharp non-bipartite repairs are given in `thm_5_1_sharp` and
   `thm_5_2_sharp` under `G.Connected` and `¬ G.IsBipartite`.
3. Theorems 5.3–5.4 require `2 ≤ m`, and Theorems 5.5–5.6 require `2 ≤ m` (`F_2^1(G) ≃g G`) and
   `G.Connected` for the `→` direction.
4. `fig6Graph` corresponds to Figure 6 (`pict8.jpg`) and matches the displayed exact spectrum of
   Example 5.1 (L2053–L2056), also serving as a non-bipartite `(R)` witness in
   `example_5_5_not_hasPropR_shadowTwistTwo_three_fig6Graph`. For the exact 10-vertex Figure 9
   graph (`pict40.jpg`) of Example 5.5 (L2252–L2269), see `FigureNineExample.lean` (`fig9Graph`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_06819

/-! ### 1. Odd `m` Shadow-Twist `F_1^m(G)` (Theorems 5.1 & 5.2) -/

section OddShadowTwistOne

private lemma odd_nat_sub_div_two {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    (m - 1) / 2 = (m - 2) / 2 + 1 := by
  obtain ⟨k, rfl⟩ := hodd; omega

private lemma one_le_sub_two_div_two_of_odd {m : ℕ} (hm : 3 < m) (hodd : Odd m) :
    1 ≤ (m - 2) / 2 := by
  obtain ⟨k, rfl⟩ := hodd; omega

private lemma div_shadowTwistOneAlphaPos_inv {m : ℕ} (hm : 2 ≤ m) (r : ℝ) :
    (r / shadowTwistOneAlphaPos m)⁻¹ = (-r⁻¹) / shadowTwistOneAlphaNeg m := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  have hn := (shadowTwistOneAlphaNeg_neg m).ne
  rw [← neg_inv_shadowTwistOneAlphaPos m]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [hp, hn, hr]

private lemma div_shadowTwistOneAlphaNeg_inv {m : ℕ} (hm : 2 ≤ m) (r : ℝ) :
    (r / shadowTwistOneAlphaNeg m)⁻¹ = (-r⁻¹) / shadowTwistOneAlphaPos m := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  have hn := (shadowTwistOneAlphaNeg_neg m).ne
  rw [← neg_inv_shadowTwistOneAlphaNeg m]
  by_cases hr : r = 0
  · simp [hr]
  · field_simp [hp, hn, hr]

private lemma neg_div_shadowTwistOneAlphaPos_inv {m : ℕ} (hm : 2 ≤ m) (r : ℝ) :
    -(r / shadowTwistOneAlphaPos m)⁻¹ = r⁻¹ / shadowTwistOneAlphaNeg m := by
  rw [div_shadowTwistOneAlphaPos_inv hm r, neg_div, neg_neg]

private lemma neg_div_shadowTwistOneAlphaNeg_inv {m : ℕ} (hm : 2 ≤ m) (r : ℝ) :
    -(r / shadowTwistOneAlphaNeg m)⁻¹ = r⁻¹ / shadowTwistOneAlphaPos m := by
  rw [div_shadowTwistOneAlphaNeg_inv hm r, neg_div, neg_neg]

private lemma not_symm_eigenvalueMultiplicity_of_connected_not_isBipartite
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ∃ r : ℝ, G.eigenvalueMultiplicity r ≠ G.eigenvalueMultiplicity (-r) := by
  have hne : Nonempty V := hconn.nonempty
  refine ⟨G.adjSpectralRadius, ?_⟩
  have hpos_mem : G.adjSpectralRadius ∈ G.spectrumMultiset := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hneg_notMem : -G.adjSpectralRadius ∉ G.spectrumMultiset := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
    rintro ⟨i, _, hi⟩
    exact (hconn.neg_adjSpectralRadius_lt_adjEigenvalues hnb i).ne hi.symm
  have h1 : 0 < G.eigenvalueMultiplicity G.adjSpectralRadius :=
    (G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _).mp hpos_mem
  have h2 : G.eigenvalueMultiplicity (-G.adjSpectralRadius) = 0 := by
    rwa [G.eigenvalueMultiplicity_def, Multiset.count_eq_zero]
  omega

private lemma eigenvalueMultiplicity_shadowTwistOne_neg_inv_of_hasPropSR
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hSR : HasPropSR G) (hodd : Odd m) (hm : 2 ≤ m) (r : ℝ) :
    (shadowTwistOne m G).eigenvalueMultiplicity (-r⁻¹) =
      G.eigenvalueMultiplicity (r / shadowTwistOneAlphaPos m) +
        G.eigenvalueMultiplicity (r / shadowTwistOneAlphaNeg m) +
        ((m - 2) / 2) * G.eigenvalueMultiplicity (-r) +
        ((m - 2) / 2 + 1) * G.eigenvalueMultiplicity r := by
  rw [hasPropSR_iff] at hSR
  rw [eigenvalueMultiplicity_shadowTwistOne hm G (-r⁻¹), odd_nat_sub_div_two hm hodd, neg_neg,
    hSR.2 (r / shadowTwistOneAlphaPos m), div_shadowTwistOneAlphaPos_inv hm r,
    hSR.2 (r / shadowTwistOneAlphaNeg m), div_shadowTwistOneAlphaNeg_inv hm r,
    hSR.2 (-r), inv_neg, hSR.2 r]
  ring

private lemma eigenvalueMultiplicity_shadowTwistOne_of_odd
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hodd : Odd m) (hm : 2 ≤ m) (r : ℝ) :
    (shadowTwistOne m G).eigenvalueMultiplicity r =
      G.eigenvalueMultiplicity (r / shadowTwistOneAlphaPos m) +
        G.eigenvalueMultiplicity (r / shadowTwistOneAlphaNeg m) +
        ((m - 2) / 2) * G.eigenvalueMultiplicity r +
        ((m - 2) / 2 + 1) * G.eigenvalueMultiplicity (-r) := by
  rw [eigenvalueMultiplicity_shadowTwistOne hm G r, odd_nat_sub_div_two hm hodd]

/-- **Theorem 5.1 (`(-R)` part, `m > 3`)**: if `G` satisfies `(SR)` and `m > 3` is odd, then
`shadowTwistOne m G` satisfies `(-R)`. -/
theorem thm_5_1_hasPropNegR {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hSR : HasPropSR G) (hodd : Odd m) (hm : 3 < m) :
    HasPropNegR (shadowTwistOne m G) := by
  have hm2 : 2 ≤ m := by omega
  have hk : 1 ≤ (m - 2) / 2 := one_le_sub_two_div_two_of_odd hm hodd
  rw [hasPropNegR_iff]
  refine ⟨(isNonsingular_shadowTwistOne_iff hm2 G).mpr ((hasPropSR_iff G).mp hSR).1, fun r hr ↦ ?_⟩
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity] at hr ⊢
  rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm2 r] at hr
  rw [eigenvalueMultiplicity_shadowTwistOne_neg_inv_of_hasPropSR hSR hodd hm2 r]
  nlinarith

/-- **Theorem 5.1 (`(-SR)` characterization)**: for `G` satisfying `(SR)` and odd `2 ≤ m`,
`shadowTwistOne m G` satisfies `(-SR)` if and only if `G` has symmetric eigenvalue multiplicities
(`∀ r, G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r)`). -/
theorem thm_5_1_hasPropNegSR_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hSR : HasPropSR G) (hodd : Odd m) (hm : 2 ≤ m) :
    HasPropNegSR (shadowTwistOne m G) ↔
      ∀ r : ℝ, G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r) := by
  rw [hasPropNegSR_iff,
    and_iff_right ((isNonsingular_shadowTwistOne_iff hm G).mpr ((hasPropSR_iff G).mp hSR).1)]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have hr := h r
    rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm r,
      eigenvalueMultiplicity_shadowTwistOne_neg_inv_of_hasPropSR hSR hodd hm r] at hr
    simp only [add_mul, one_mul] at hr
    omega
  · rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm r,
      eigenvalueMultiplicity_shadowTwistOne_neg_inv_of_hasPropSR hSR hodd hm r, h r]

/-- If `G` is connected, non-bipartite, and satisfies `(SR)`, then for every odd `2 ≤ m`,
`shadowTwistOne m G` does not satisfy `(-SR)`. -/
theorem not_hasPropNegSR_shadowTwistOne_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hSR : HasPropSR G) (hodd : Odd m)
    (hm : 2 ≤ m) (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ¬ HasPropNegSR (shadowTwistOne m G) := by
  rw [thm_5_1_hasPropNegSR_iff hSR hodd hm]
  intro hsymm
  obtain ⟨r, hr⟩ := not_symm_eigenvalueMultiplicity_of_connected_not_isBipartite hconn hnb
  exact hr (hsymm r)

/-- **Theorem 5.1 (sharp non-bipartite form, `m > 3`)**: if `G` is connected, non-bipartite, and
satisfies `(SR)`, and `m > 3` is odd, then `shadowTwistOne m G` satisfies `(-R)` and not
`(-SR)`. -/
theorem thm_5_1_sharp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hSR : HasPropSR G) (hodd : Odd m) (hm : 3 < m)
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    HasPropNegR (shadowTwistOne m G) ∧ ¬ HasPropNegSR (shadowTwistOne m G) :=
  ⟨thm_5_1_hasPropNegR hSR hodd hm,
    not_hasPropNegSR_shadowTwistOne_of_odd hSR hodd (by omega) hconn hnb⟩

private lemma eigenvalueMultiplicity_shadowTwistOne_inv_of_hasPropNegSR
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ} (hNegSR : HasPropNegSR G) (hodd : Odd m) (hm : 2 ≤ m) (r : ℝ) :
    (shadowTwistOne m G).eigenvalueMultiplicity r⁻¹ =
      G.eigenvalueMultiplicity (r / shadowTwistOneAlphaPos m) +
        G.eigenvalueMultiplicity (r / shadowTwistOneAlphaNeg m) +
        ((m - 2) / 2) * G.eigenvalueMultiplicity (-r) +
        ((m - 2) / 2 + 1) * G.eigenvalueMultiplicity r := by
  rw [hasPropNegSR_iff] at hNegSR
  rw [eigenvalueMultiplicity_shadowTwistOne hm G r⁻¹, odd_nat_sub_div_two hm hodd,
    hNegSR.2 (r / shadowTwistOneAlphaPos m), neg_div_shadowTwistOneAlphaPos_inv hm r,
    hNegSR.2 (r / shadowTwistOneAlphaNeg m), neg_div_shadowTwistOneAlphaNeg_inv hm r,
    hNegSR.2 (-r), inv_neg, neg_neg, hNegSR.2 r]
  ring

/-- **Theorem 5.2 (`(R)` part, `m > 3`)**: if `G` satisfies `(-SR)` and `m > 3` is odd, then
`shadowTwistOne m G` satisfies `(R)`. -/
theorem thm_5_2_hasPropR {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hNegSR : HasPropNegSR G) (hodd : Odd m) (hm : 3 < m) :
    HasPropR (shadowTwistOne m G) := by
  have hm2 : 2 ≤ m := by omega
  have hk : 1 ≤ (m - 2) / 2 := one_le_sub_two_div_two_of_odd hm hodd
  rw [hasPropR_iff]
  refine ⟨(isNonsingular_shadowTwistOne_iff hm2 G).mpr ((hasPropNegSR_iff G).mp hNegSR).1,
    fun r hr ↦ ?_⟩
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity] at hr ⊢
  rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm2 r] at hr
  rw [eigenvalueMultiplicity_shadowTwistOne_inv_of_hasPropNegSR hNegSR hodd hm2 r]
  nlinarith

/-- **Theorem 5.2 (`(SR)` characterization)**: for `G` satisfying `(-SR)` and odd `2 ≤ m`,
`shadowTwistOne m G` satisfies `(SR)` if and only if `G` has symmetric eigenvalue multiplicities
(`∀ r, G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r)`). -/
theorem thm_5_2_hasPropSR_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hNegSR : HasPropNegSR G) (hodd : Odd m) (hm : 2 ≤ m) :
    HasPropSR (shadowTwistOne m G) ↔
      ∀ r : ℝ, G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r) := by
  rw [hasPropSR_iff,
    and_iff_right ((isNonsingular_shadowTwistOne_iff hm G).mpr ((hasPropNegSR_iff G).mp hNegSR).1)]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have hr := h r
    rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm r,
      eigenvalueMultiplicity_shadowTwistOne_inv_of_hasPropNegSR hNegSR hodd hm r] at hr
    simp only [add_mul, one_mul] at hr
    omega
  · rw [eigenvalueMultiplicity_shadowTwistOne_of_odd hodd hm r,
      eigenvalueMultiplicity_shadowTwistOne_inv_of_hasPropNegSR hNegSR hodd hm r, h r]

/-- If `G` is connected, non-bipartite, and satisfies `(-SR)`, then for every odd `2 ≤ m`,
`shadowTwistOne m G` does not satisfy `(SR)`. -/
theorem not_hasPropSR_shadowTwistOne_of_odd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hNegSR : HasPropNegSR G) (hodd : Odd m)
    (hm : 2 ≤ m) (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ¬ HasPropSR (shadowTwistOne m G) := by
  rw [thm_5_2_hasPropSR_iff hNegSR hodd hm]
  intro hsymm
  obtain ⟨r, hr⟩ := not_symm_eigenvalueMultiplicity_of_connected_not_isBipartite hconn hnb
  exact hr (hsymm r)

/-- **Theorem 5.2 (sharp non-bipartite form, `m > 3`)**: if `G` is connected, non-bipartite, and
satisfies `(-SR)`, and `m > 3` is odd, then `shadowTwistOne m G` satisfies `(R)` and not `(SR)`. -/
theorem thm_5_2_sharp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hNegSR : HasPropNegSR G) (hodd : Odd m) (hm : 3 < m)
    (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    HasPropR (shadowTwistOne m G) ∧ ¬ HasPropSR (shadowTwistOne m G) :=
  ⟨thm_5_2_hasPropR hNegSR hodd hm,
    not_hasPropSR_shadowTwistOne_of_odd hNegSR hodd (by omega) hconn hnb⟩

end OddShadowTwistOne

/-! ### 2. Even `m` Shadow-Twist `F_1^m(G)` (Theorems 5.3 & 5.4) -/

section EvenShadowTwistOne

private lemma even_nat_sub_div_two {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    (m - 1) / 2 = (m - 2) / 2 := by
  obtain ⟨k, rfl⟩ := heven; omega

private lemma signed_inv_involutive (s : ℝ) (hs : s = 1 ∨ s = -1) (x : ℝ) :
    s * (s * x⁻¹)⁻¹ = x := by
  rcases hs with rfl | rfl <;> simp

private lemma signed_inv_multiplicity_eq_of_quad_rec
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α : ℝ} (hα : 1 < α) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ)
    (heq : ∀ lam : ℝ,
      ((G.eigenvalueMultiplicity lam : ℤ) - G.eigenvalueMultiplicity (s * lam⁻¹)) +
        ((G.eigenvalueMultiplicity (-(α ^ 2) * lam) : ℤ) -
          G.eigenvalueMultiplicity (s * (-(α ^ 2) * lam)⁻¹)) +
        (k : ℤ) * ((G.eigenvalueMultiplicity (α * lam) : ℤ) -
          G.eigenvalueMultiplicity (s * (α * lam)⁻¹)) +
        (k : ℤ) * ((G.eigenvalueMultiplicity (-α * lam) : ℤ) -
          G.eigenvalueMultiplicity (s * (-α * lam)⁻¹)) = 0) :
    ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity (s * lam⁻¹) := by
  classical
  let delta : ℝ → ℤ := fun x ↦
    (G.eigenvalueMultiplicity x : ℤ) - G.eigenvalueMultiplicity (s * x⁻¹)
  have hdelta_symm (x : ℝ) : delta (s * x⁻¹) = -delta x := by
    simp only [delta, signed_inv_involutive s hs x]; ring
  have hdelta_zero : delta 0 = 0 := by simp [delta]
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hdx : delta x ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hx)
  have hx_ne : x ≠ 0 := by rintro rfl; exact hdx hdelta_zero
  obtain ⟨x₀, hx₀_ge, hx₀_ne⟩ : ∃ x₀ : ℝ, 1 ≤ |x₀| ∧ delta x₀ ≠ 0 := by
    by_cases h1 : 1 ≤ |x|
    · exact ⟨x, h1, hdx⟩
    · have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      refine ⟨s * x⁻¹, ?_, by rw [hdelta_symm]; exact neg_ne_zero.mpr hdx⟩
      rw [abs_mul, hs1, one_mul, abs_inv]
      exact (one_lt_inv₀ (abs_pos.mpr hx_ne) |>.mpr (lt_of_not_ge h1)).le
  let cand : Finset ℝ :=
    G.spectrumMultiset.toFinset ∪ G.spectrumMultiset.toFinset.image (fun z ↦ s * z⁻¹)
  let S : Finset ℝ := cand.filter (fun z ↦ 1 ≤ |z| ∧ delta z ≠ 0)
  have hmemS {z : ℝ} (hz1 : 1 ≤ |z|) (hzd : delta z ≠ 0) : z ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨?_, hz1, hzd⟩
    rw [Finset.mem_union]
    by_cases hc : G.eigenvalueMultiplicity z ≠ 0
    · left
      rw [Multiset.mem_toFinset, G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity]
      exact Nat.pos_of_ne_zero hc
    · right
      have hc1 : G.eigenvalueMultiplicity z = 0 := not_ne_iff.mp hc
      have hc2 : G.eigenvalueMultiplicity (s * z⁻¹) ≠ 0 := fun h0 ↦
        hzd (by simp [delta, hc1, h0])
      refine Finset.mem_image.mpr ⟨s * z⁻¹, ?_, signed_inv_involutive s hs z⟩
      rw [Multiset.mem_toFinset, G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity]
      exact Nat.pos_of_ne_zero hc2
  obtain ⟨lam₀, hlam₀S, hlam₀_max⟩ := S.exists_max_image (fun z ↦ |z|) ⟨x₀, hmemS hx₀_ge hx₀_ne⟩
  have hlam₀_spec := (Finset.mem_filter.mp hlam₀S).2
  have hzero_of_lt (y : ℝ) (hy1 : 1 ≤ |y|) (hyl : |lam₀| < |y|) : delta y = 0 := by
    by_contra hy0
    exact absurd (hlam₀_max y (hmemS hy1 hy0)) (not_le_of_gt hyl)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα2 : 1 < α ^ 2 := by nlinarith
  have h1 := hzero_of_lt (-(α ^ 2) * lam₀)
    (by rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hα0)]; nlinarith [hlam₀_spec.1])
    (by rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hα0)]; nlinarith [hlam₀_spec.1])
  have h2 := hzero_of_lt (α * lam₀)
    (by rw [abs_mul, abs_of_pos hα0]; nlinarith [hlam₀_spec.1])
    (by rw [abs_mul, abs_of_pos hα0]; nlinarith [hlam₀_spec.1])
  have h3 := hzero_of_lt (-α * lam₀)
    (by rw [abs_mul, abs_neg, abs_of_pos hα0]; nlinarith [hlam₀_spec.1])
    (by rw [abs_mul, abs_neg, abs_of_pos hα0]; nlinarith [hlam₀_spec.1])
  have hsum := heq lam₀
  change delta lam₀ + delta (-(α ^ 2) * lam₀) + (k : ℤ) * delta (α * lam₀) +
    (k : ℤ) * delta (-α * lam₀) = 0 at hsum
  rw [h1, h2, h3] at hsum
  apply hlam₀_spec.2
  linarith

private lemma mul_alpha_div_alphaNeg {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    shadowTwistOneAlphaPos m * lam / shadowTwistOneAlphaNeg m =
      -(shadowTwistOneAlphaPos m ^ 2) * lam := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  rw [← neg_inv_shadowTwistOneAlphaPos m]
  field_simp [hp]

private lemma neg_mul_alpha_inv_div_alphaPos {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    -(shadowTwistOneAlphaPos m * lam)⁻¹ / shadowTwistOneAlphaPos m =
      (-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹ := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  by_cases hlam : lam = 0
  · simp [hlam]
  · field_simp [hp, hlam]

private lemma neg_mul_alpha_inv_div_alphaNeg {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    -(shadowTwistOneAlphaPos m * lam)⁻¹ / shadowTwistOneAlphaNeg m = lam⁻¹ := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  rw [← neg_inv_shadowTwistOneAlphaPos m]
  by_cases hlam : lam = 0
  · simp [hlam]
  · field_simp [hp, hlam]

private lemma mul_alpha_inv_div_alphaPos {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    (shadowTwistOneAlphaPos m * lam)⁻¹ / shadowTwistOneAlphaPos m =
      -(-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹ := by
  rw [← neg_mul_alpha_inv_div_alphaPos hm lam, neg_div, neg_neg]

private lemma mul_alpha_inv_div_alphaNeg {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) :
    (shadowTwistOneAlphaPos m * lam)⁻¹ / shadowTwistOneAlphaNeg m = -lam⁻¹ := by
  rw [← neg_mul_alpha_inv_div_alphaNeg hm lam, neg_div, neg_neg]

/-- **Theorem 5.3**: for even `2 ≤ m`, `G` satisfies `(SR)` if and only if `shadowTwistOne m G`
satisfies `(-SR)`. -/
theorem thm_5_3_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (heven : Even m) (hm : 2 ≤ m) :
    HasPropSR G ↔ HasPropNegSR (shadowTwistOne m G) := by
  have hk_eq := even_nat_sub_div_two hm heven
  have hnonsing : IsNonsingular (shadowTwistOne m G) ↔ IsNonsingular G :=
    isNonsingular_shadowTwistOne_iff hm G
  rw [hasPropSR_iff, hasPropNegSR_iff]
  refine ⟨fun hSR ↦ ⟨hnonsing.mpr hSR.1, fun r ↦ ?_⟩,
    fun hNegSR ↦ ⟨hnonsing.mp hNegSR.1, fun r ↦ ?_⟩⟩
  · rw [eigenvalueMultiplicity_shadowTwistOne hm G r,
      eigenvalueMultiplicity_shadowTwistOne hm G (-r⁻¹), hk_eq, neg_neg,
      hSR.2 (r / shadowTwistOneAlphaPos m), div_shadowTwistOneAlphaPos_inv hm r,
      hSR.2 (r / shadowTwistOneAlphaNeg m), div_shadowTwistOneAlphaNeg_inv hm r,
      hSR.2 (-r), inv_neg, hSR.2 r]
    ring
  · set k := (m - 2) / 2
    have hmul : ∀ lam : ℝ,
        ((G.eigenvalueMultiplicity lam : ℤ) - G.eigenvalueMultiplicity (1 * lam⁻¹)) +
          ((G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m ^ 2) * lam) : ℤ) -
            G.eigenvalueMultiplicity (1 * (-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹)) +
          (k : ℤ) *
            ((G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam) : ℤ) -
              G.eigenvalueMultiplicity (1 * (shadowTwistOneAlphaPos m * lam)⁻¹)) +
          (k : ℤ) *
            ((G.eigenvalueMultiplicity (-shadowTwistOneAlphaPos m * lam) : ℤ) -
              G.eigenvalueMultiplicity (1 * (-shadowTwistOneAlphaPos m * lam)⁻¹)) = 0 := by
      intro lam
      have h1 := hNegSR.2 (shadowTwistOneAlphaPos m * lam)
      rw [eigenvalueMultiplicity_shadowTwistOne hm G (shadowTwistOneAlphaPos m * lam),
        eigenvalueMultiplicity_shadowTwistOne hm G (-(shadowTwistOneAlphaPos m * lam)⁻¹), hk_eq,
        mul_div_cancel_left₀ _ (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne',
        mul_alpha_div_alphaNeg hm lam, neg_mul_alpha_inv_div_alphaPos hm lam,
        neg_mul_alpha_inv_div_alphaNeg hm lam, neg_neg,
        show -(shadowTwistOneAlphaPos m * lam) = -shadowTwistOneAlphaPos m * lam by ring,
        show -(shadowTwistOneAlphaPos m * lam)⁻¹ = (-shadowTwistOneAlphaPos m * lam)⁻¹ by
          rw [neg_inv, neg_mul]] at h1
      have h1z : (((G.eigenvalueMultiplicity lam +
          G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m ^ 2) * lam) +
          k * G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam) +
          k * G.eigenvalueMultiplicity (-shadowTwistOneAlphaPos m * lam) : ℕ) : ℤ)) =
        (((G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹ +
          G.eigenvalueMultiplicity lam⁻¹ +
          k * G.eigenvalueMultiplicity (-shadowTwistOneAlphaPos m * lam)⁻¹ +
          k * G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam)⁻¹ : ℕ) : ℤ)) :=
        congrArg Nat.cast h1
      simp only [Nat.cast_add, Nat.cast_mul] at h1z
      simp only [one_mul]
      linarith
    simpa only [one_mul] using
      signed_inv_multiplicity_eq_of_quad_rec (one_lt_shadowTwistOneAlphaPos hm) (.inl rfl)
        k hmul r

/-- **Theorem 5.4**: for even `2 ≤ m`, `G` satisfies `(-SR)` if and only if `shadowTwistOne m G`
satisfies `(SR)`. -/
theorem thm_5_4_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (heven : Even m) (hm : 2 ≤ m) :
    HasPropNegSR G ↔ HasPropSR (shadowTwistOne m G) := by
  have hk_eq := even_nat_sub_div_two hm heven
  have hnonsing : IsNonsingular (shadowTwistOne m G) ↔ IsNonsingular G :=
    isNonsingular_shadowTwistOne_iff hm G
  rw [hasPropNegSR_iff, hasPropSR_iff]
  refine ⟨fun hNegSR ↦ ⟨hnonsing.mpr hNegSR.1, fun r ↦ ?_⟩,
    fun hSR ↦ ⟨hnonsing.mp hSR.1, fun r ↦ ?_⟩⟩
  · rw [eigenvalueMultiplicity_shadowTwistOne hm G r,
      eigenvalueMultiplicity_shadowTwistOne hm G r⁻¹, hk_eq,
      hNegSR.2 (r / shadowTwistOneAlphaPos m), neg_div_shadowTwistOneAlphaPos_inv hm r,
      hNegSR.2 (r / shadowTwistOneAlphaNeg m), neg_div_shadowTwistOneAlphaNeg_inv hm r,
      hNegSR.2 (-r), inv_neg, neg_neg, hNegSR.2 r]
    ring
  · set k := (m - 2) / 2
    have hmul : ∀ lam : ℝ,
        ((G.eigenvalueMultiplicity lam : ℤ) - G.eigenvalueMultiplicity (-1 * lam⁻¹)) +
          ((G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m ^ 2) * lam) : ℤ) -
            G.eigenvalueMultiplicity (-1 * (-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹)) +
          (k : ℤ) *
            ((G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam) : ℤ) -
              G.eigenvalueMultiplicity (-1 * (shadowTwistOneAlphaPos m * lam)⁻¹)) +
          (k : ℤ) *
            ((G.eigenvalueMultiplicity (-shadowTwistOneAlphaPos m * lam) : ℤ) -
              G.eigenvalueMultiplicity (-1 * (-shadowTwistOneAlphaPos m * lam)⁻¹)) = 0 := by
      intro lam
      have h1 := hSR.2 (shadowTwistOneAlphaPos m * lam)
      have heq3 : G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam)⁻¹ =
          G.eigenvalueMultiplicity (-(-shadowTwistOneAlphaPos m * lam)⁻¹) := by
        congr 2; rw [neg_mul, inv_neg, neg_neg]
      rw [eigenvalueMultiplicity_shadowTwistOne hm G (shadowTwistOneAlphaPos m * lam),
        eigenvalueMultiplicity_shadowTwistOne hm G (shadowTwistOneAlphaPos m * lam)⁻¹, hk_eq,
        mul_div_cancel_left₀ _ (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne',
        mul_alpha_div_alphaNeg hm lam, mul_alpha_inv_div_alphaPos hm lam,
        mul_alpha_inv_div_alphaNeg hm lam,
        show -(shadowTwistOneAlphaPos m * lam) = -shadowTwistOneAlphaPos m * lam by ring,
        heq3] at h1
      have h1z : (((G.eigenvalueMultiplicity lam +
          G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m ^ 2) * lam) +
          k * G.eigenvalueMultiplicity (shadowTwistOneAlphaPos m * lam) +
          k * G.eigenvalueMultiplicity (-shadowTwistOneAlphaPos m * lam) : ℕ) : ℤ)) =
        (((G.eigenvalueMultiplicity (-(-(shadowTwistOneAlphaPos m ^ 2) * lam)⁻¹) +
          G.eigenvalueMultiplicity (-lam⁻¹) +
          k * G.eigenvalueMultiplicity (-(-shadowTwistOneAlphaPos m * lam)⁻¹) +
          k * G.eigenvalueMultiplicity (-(shadowTwistOneAlphaPos m * lam)⁻¹) : ℕ) : ℤ)) :=
        congrArg Nat.cast h1
      simp only [Nat.cast_add, Nat.cast_mul] at h1z
      simp only [neg_one_mul]
      linarith
    simpa only [neg_one_mul] using
      signed_inv_multiplicity_eq_of_quad_rec (one_lt_shadowTwistOneAlphaPos hm) (.inr rfl)
        k hmul r

end EvenShadowTwistOne

/-! ### 3. Shadow-Twist `F_2^m(G)` and Bipartiteness (Theorems 5.5 & 5.6) -/

section ShadowTwistTwoReciprocal

private lemma one_lt_shadowTwistTwoAlphaPos {m : ℕ} (hm : 2 ≤ m) :
    1 < shadowTwistTwoAlphaPos m := by
  nlinarith [neg_one_lt_shadowTwistTwoAlphaNeg hm, shadowTwistTwoAlphaNeg_neg m,
    shadowTwistTwoAlphaPos_mul_neg m, shadowTwistTwoAlphaPos_pos m]

private lemma adjSpectralRadius_pos_of_isNonsingular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hne : Nonempty V) (hG : IsNonsingular G) :
    0 < G.adjSpectralRadius := by
  refine G.adjSpectralRadius_nonneg.lt_of_ne' fun h0 ↦ ?_
  have hle : |G.adjEigenvalues ⟨0, Fintype.card_pos⟩| ≤ 0 :=
    (G.abs_adjEigenvalues_le_adjSpectralRadius ⟨0, Fintype.card_pos⟩).trans_eq h0
  have heig : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 0 := abs_nonpos_iff.mp hle
  have hmem : (0 : ℝ) ∈ G.spectrumMultiset := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
    exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), heig⟩
  exact (isNonsingular_iff_zero_notMem G).mp hG hmem

private lemma isBipartite_of_shadowTwistTwo_closed {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (hconn : G.Connected)
    (hns : IsNonsingular G) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hG : ∀ r ∈ G.spectrumMultiset, s * r⁻¹ ∈ G.spectrumMultiset)
    (hF2 : s * (shadowTwistTwoAlphaPos m * G.adjSpectralRadius)⁻¹ ∈
      (shadowTwistTwo m G).spectrumMultiset) :
    G.IsBipartite := by
  have hne : Nonempty V := hconn.nonempty
  have hρ_pos := adjSpectralRadius_pos_of_isNonsingular hne hns
  have hα1_gt := one_lt_shadowTwistTwoAlphaPos hm
  have hα1_pos := zero_lt_one.trans hα1_gt
  have hα2_neg := shadowTwistTwoAlphaNeg_neg m
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hρ_mem : G.adjSpectralRadius ∈ G.spectrumMultiset := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.spectrumMultiset_eq_map_adjEigenvalues,
      Multiset.mem_map]
    exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hle_spec {r : ℝ} (hr : r ∈ G.spectrumMultiset) : |r| ≤ G.adjSpectralRadius := by
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    exact G.abs_adjEigenvalues_le_adjSpectralRadius i
  rw [spectrumMultiset_shadowTwistTwo hm G, Multiset.mem_add, Multiset.mem_add] at hF2
  rcases hF2 with (h1 | h2) | h3
  · rcases Multiset.mem_map.mp h1 with ⟨lam, hlam, heq⟩
    have hlam_inv : s * lam⁻¹ = shadowTwistTwoAlphaPos m ^ 2 * G.adjSpectralRadius := by
      have : lam = s * (shadowTwistTwoAlphaPos m ^ 2 * G.adjSpectralRadius)⁻¹ := by
        field_simp [hα1_pos.ne', hρ_pos.ne'] at heq ⊢
        nlinarith [hs2]
      have hss : s * s⁻¹ = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [this, mul_inv, inv_inv, ← mul_assoc, hss, one_mul]
    have hle := (le_abs_self _).trans (hle_spec (hG _ hlam))
    rw [hlam_inv] at hle
    nlinarith [show 1 < shadowTwistTwoAlphaPos m ^ 2 by nlinarith]
  · rcases Multiset.mem_map.mp h2 with ⟨lam, hlam, heq⟩
    have hlam_eq : lam = -(s * G.adjSpectralRadius⁻¹) := by
      have hinv1 : s * (shadowTwistTwoAlphaPos m * G.adjSpectralRadius)⁻¹ =
          shadowTwistTwoAlphaNeg m * (-(s * G.adjSpectralRadius⁻¹)) := by
        rw [mul_inv, inv_shadowTwistTwoAlphaPos m]; ring
      exact mul_left_cancel₀ hα2_neg.ne (heq.trans hinv1)
    have hneg_mem : -G.adjSpectralRadius ∈ G.spectrumMultiset := by
      have hmem := hG _ hlam
      rw [hlam_eq, inv_neg, mul_neg, signed_inv_involutive s hs] at hmem
      exact hmem
    by_contra hnb
    rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hneg_mem
    obtain ⟨i, _, hi⟩ := hneg_mem
    exact (hconn.neg_adjSpectralRadius_lt_adjEigenvalues hnb i).ne hi.symm
  · obtain ⟨_, h3m⟩ := Multiset.mem_nsmul.mp h3
    rcases Multiset.mem_map.mp h3m with ⟨lam, hlam, heq⟩
    have hlam_inv : s * lam⁻¹ = -(shadowTwistTwoAlphaPos m * G.adjSpectralRadius) := by
      have : lam = -(s * (shadowTwistTwoAlphaPos m * G.adjSpectralRadius)⁻¹) := by linarith
      rw [this, inv_neg, mul_neg, mul_inv, inv_inv, ← mul_assoc,
        show s * s⁻¹ = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    have hle := hle_spec (hG _ hlam)
    rw [hlam_inv, abs_neg, abs_of_pos (mul_pos hα1_pos hρ_pos)] at hle
    nlinarith

private lemma eigenvalueMultiplicity_shadowTwistTwo {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (shadowTwistTwo m G).eigenvalueMultiplicity μ =
      G.eigenvalueMultiplicity (μ / shadowTwistTwoAlphaPos m) +
        G.eigenvalueMultiplicity (μ / shadowTwistTwoAlphaNeg m) +
        (m - 2) * G.eigenvalueMultiplicity (-μ) := by
  have hc (S : Multiset ℝ) {c : ℝ} (hc0 : c ≠ 0) (y : ℝ) :
      (S.map (c * ·)).count y = S.count (y / c) := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      simp [Multiset.map_cons, Multiset.count_cons, ih, mul_comm c a, eq_div_iff hc0, eq_comm]
  rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_shadowTwistTwo hm G,
    show (-· : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun _ ↦ neg_eq_neg_one_mul _]
  simp only [Multiset.count_add, Multiset.count_nsmul,
    hc _ (shadowTwistTwoAlphaPos_pos m).ne', hc _ (shadowTwistTwoAlphaNeg_neg m).ne,
    hc _ (by norm_num : (-1 : ℝ) ≠ 0), div_neg, div_one,
    SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity]

/-- **Theorem 5.5**: for `2 ≤ m` and a connected graph `G` satisfying `(R)`, `shadowTwistTwo m G`
satisfies `(R)` if and only if `G` is bipartite. -/
theorem thm_5_5_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (hconn : G.Connected) (hR : HasPropR G) :
    HasPropR (shadowTwistTwo m G) ↔ G.IsBipartite := by
  rw [hasPropR_iff]
  refine ⟨fun hRF2 ↦ ?_, fun hbip ↦ ⟨(isNonsingular_shadowTwistTwo_iff hm G).mpr hR.isNonsingular,
      fun μ hμ ↦ ?_⟩⟩
  · have hρ_mem : G.adjSpectralRadius ∈ G.spectrumMultiset := by
      have hne := hconn.nonempty
      rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.spectrumMultiset_eq_map_adjEigenvalues,
        Multiset.mem_map]
      exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    have hmem : shadowTwistTwoAlphaPos m * G.adjSpectralRadius ∈
        (shadowTwistTwo m G).spectrumMultiset := by
      rw [spectrumMultiset_shadowTwistTwo hm G, Multiset.mem_add, Multiset.mem_add]
      exact .inl (.inl (Multiset.mem_map.mpr ⟨_, hρ_mem, rfl⟩))
    exact isBipartite_of_shadowTwistTwo_closed hm hconn hR.isNonsingular (.inl rfl)
      (fun r hr ↦ by simpa using hR.inv_mem hr) (by simpa using hRF2.2 _ hmem)
  · rw [spectrumMultiset_shadowTwistTwo hm G, Multiset.mem_add, Multiset.mem_add] at hμ ⊢
    rcases hμ with (hpos | hneg) | hrep
    · rcases Multiset.mem_map.mp hpos with ⟨lam, hlam, rfl⟩
      left; right; refine Multiset.mem_map.mpr ⟨-lam⁻¹,
        (hbip.neg_mem_spectrumMultiset_iff _).mpr (hR.inv_mem hlam), ?_⟩
      rw [mul_inv, inv_shadowTwistTwoAlphaPos m]; ring
    · rcases Multiset.mem_map.mp hneg with ⟨lam, hlam, rfl⟩
      left; left; refine Multiset.mem_map.mpr ⟨-lam⁻¹,
        (hbip.neg_mem_spectrumMultiset_iff _).mpr (hR.inv_mem hlam), ?_⟩
      rw [mul_inv, inv_shadowTwistTwoAlphaNeg m]; ring
    · obtain ⟨hm2, hmem⟩ := Multiset.mem_nsmul.mp hrep
      rcases Multiset.mem_map.mp hmem with ⟨lam, hlam, rfl⟩
      right; refine Multiset.mem_nsmul.mpr ⟨hm2, Multiset.mem_map.mpr
        ⟨lam⁻¹, hR.inv_mem hlam, by rw [inv_neg]⟩⟩

/-- **Theorem 5.6 (`(-R)` characterization)**: for `2 ≤ m` and a connected graph `G` satisfying
`(-SR)`, `shadowTwistTwo m G` satisfies `(-R)` if and only if `G` is bipartite. -/
theorem thm_5_6_hasPropNegR_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (hconn : G.Connected) (hNegSR : HasPropNegSR G) :
    HasPropNegR (shadowTwistTwo m G) ↔ G.IsBipartite := by
  have hNegR := hNegSR.hasPropNegR
  rw [hasPropNegR_iff] at hNegR ⊢
  refine ⟨fun hNegRF2 ↦ ?_, fun hbip ↦
      ⟨(isNonsingular_shadowTwistTwo_iff hm G).mpr hNegR.1, fun μ hμ ↦ ?_⟩⟩
  · have hρ_mem : G.adjSpectralRadius ∈ G.spectrumMultiset := by
      have hne := hconn.nonempty
      rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.spectrumMultiset_eq_map_adjEigenvalues,
        Multiset.mem_map]
      exact ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    have hmem : shadowTwistTwoAlphaPos m * G.adjSpectralRadius ∈
        (shadowTwistTwo m G).spectrumMultiset := by
      rw [spectrumMultiset_shadowTwistTwo hm G, Multiset.mem_add, Multiset.mem_add]
      exact .inl (.inl (Multiset.mem_map.mpr ⟨_, hρ_mem, rfl⟩))
    exact isBipartite_of_shadowTwistTwo_closed hm hconn hNegR.1 (.inr rfl)
      (fun r hr ↦ by simpa using hNegR.2 r hr) (by simpa using hNegRF2.2 _ hmem)
  · rw [spectrumMultiset_shadowTwistTwo hm G, Multiset.mem_add, Multiset.mem_add] at hμ ⊢
    rcases hμ with (hpos | hneg) | hrep
    · rcases Multiset.mem_map.mp hpos with ⟨lam, hlam, rfl⟩
      left; right
      refine Multiset.mem_map.mpr
        ⟨lam⁻¹, (hbip.neg_mem_spectrumMultiset_iff _).mp (hNegR.2 _ hlam), ?_⟩
      rw [mul_inv, inv_shadowTwistTwoAlphaPos m]; ring
    · rcases Multiset.mem_map.mp hneg with ⟨lam, hlam, rfl⟩
      left; left
      refine Multiset.mem_map.mpr
        ⟨lam⁻¹, (hbip.neg_mem_spectrumMultiset_iff _).mp (hNegR.2 _ hlam), ?_⟩
      rw [mul_inv, inv_shadowTwistTwoAlphaNeg m]; ring
    · obtain ⟨hm2, hmem⟩ := Multiset.mem_nsmul.mp hrep
      rcases Multiset.mem_map.mp hmem with ⟨lam, hlam, rfl⟩
      right; refine Multiset.mem_nsmul.mpr ⟨hm2, Multiset.mem_map.mpr
        ⟨-lam⁻¹, hNegR.2 _ hlam, by rw [inv_neg]⟩⟩

/-- **Theorem 5.6**: for `2 ≤ m` and a connected graph `G` satisfying `(-SR)`, `shadowTwistTwo m G`
satisfies `(-SR)` if and only if `G` is bipartite. -/
theorem thm_5_6_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (hconn : G.Connected) (hNegSR : HasPropNegSR G) :
    HasPropNegSR (shadowTwistTwo m G) ↔ G.IsBipartite := by
  refine ⟨fun hNegSR2 ↦ (thm_5_6_hasPropNegR_iff hm hconn hNegSR).mp hNegSR2.hasPropNegR, ?_⟩
  intro hbip
  rw [hasPropNegSR_iff] at hNegSR ⊢
  refine ⟨(isNonsingular_shadowTwistTwo_iff hm G).mpr hNegSR.1, fun μ ↦ ?_⟩
  have hc_inv (x : ℝ) : G.eigenvalueMultiplicity x⁻¹ = G.eigenvalueMultiplicity x := by
    calc G.eigenvalueMultiplicity x⁻¹
        = G.eigenvalueMultiplicity (-x⁻¹) := (hbip.eigenvalueMultiplicity_neg _).symm
      _ = G.eigenvalueMultiplicity x := (hNegSR.2 x).symm
  have h1 : (-μ⁻¹) / shadowTwistTwoAlphaPos m = (μ / shadowTwistTwoAlphaNeg m)⁻¹ := by
    rw [div_eq_mul_inv, inv_shadowTwistTwoAlphaPos m, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h2 : (-μ⁻¹) / shadowTwistTwoAlphaNeg m = (μ / shadowTwistTwoAlphaPos m)⁻¹ := by
    rw [div_eq_mul_inv, inv_shadowTwistTwoAlphaNeg m, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eigenvalueMultiplicity_shadowTwistTwo hm G μ,
    eigenvalueMultiplicity_shadowTwistTwo hm G (-μ⁻¹), h1, h2, hc_inv, hc_inv, neg_neg,
    show μ⁻¹ = -(-μ)⁻¹ by rw [inv_neg, neg_neg], ← hNegSR.2 (-μ)]
  ring

end ShadowTwistTwoReciprocal

/-! ### 4. Polynomial Reversal Criteria for `(SR)` and `(-SR)` -/

section PolynomialReversal

private lemma reverse_X_sub_C {r : ℝ} (hr : r ≠ 0) :
    (Polynomial.X - Polynomial.C r).reverse =
      Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reverse_add_C, Polynomial.natDegree_X,
    pow_one, show (Polynomial.X : ℝ[X]).reverse = 1 from by
      rw [Polynomial.reverse, Polynomial.natDegree_X]; exact Polynomial.reflect_one_X,
    mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr]
  simp [add_comm]

private lemma reverse_multiset_prod_X_sub_C (S : Multiset ℝ) (h0 : (0 : ℝ) ∉ S) :
    ((S.map fun r ↦ Polynomial.X - Polynomial.C r).prod).reverse =
      Polynomial.C ((S.map fun r ↦ -r).prod) *
        ((S.map (·⁻¹)).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_mul]
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  | @cons a S ih =>
    have ha : a ≠ 0 := fun h ↦ h0 (h ▸ Multiset.mem_cons_self _ _)
    have hS0 : (0 : ℝ) ∉ S := fun h ↦ h0 (Multiset.mem_cons_of_mem h)
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain,
      reverse_X_sub_C ha, ih hS0, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.prod_cons, map_mul]
    ring

private lemma eval_zero_multiset_prod_X_sub_C (S : Multiset ℝ) :
    ((S.map fun r ↦ Polynomial.X - Polynomial.C r).prod).eval 0 = (S.map fun r ↦ -r).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

private lemma hasPropSR_of_reverse_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : (G.adjMatrix ℝ).charpoly.eval 0 ≠ 0)
    (hrev : (G.adjMatrix ℝ).charpoly.reverse =
      Polynomial.C ((G.adjMatrix ℝ).charpoly.eval 0) * (G.adjMatrix ℝ).charpoly) :
    HasPropSR G := by
  have hns : IsNonsingular G := by
    rw [isNonsingular_iff_zero_notMem, G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero]
    exact h0
  have h0S : (0 : ℝ) ∉ G.spectrumMultiset := (isNonsingular_iff_zero_notMem G).mp hns
  have hP : (G.adjMatrix ℝ).charpoly =
      (G.spectrumMultiset.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [G.charpoly_adjMatrix_real_eq_prod, G.spectrumMultiset_eq_map_adjEigenvalues,
      Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [hP, reverse_multiset_prod_X_sub_C _ h0S, eval_zero_multiset_prod_X_sub_C] at hrev
  have hP0 : (G.spectrumMultiset.map fun r ↦ -r).prod ≠ 0 := by
    simpa [hP, eval_zero_multiset_prod_X_sub_C] using h0
  have hroots := congrArg Polynomial.roots (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hP0) hrev)
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  rw [hasPropSR_iff]
  refine ⟨hns, fun r ↦ ?_⟩
  rw [← G.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    ← G.count_spectrumMultiset_eq_eigenvalueMultiplicity]
  have hc := Multiset.count_map_eq_count' (·⁻¹ : ℝ → ℝ) G.spectrumMultiset inv_injective r⁻¹
  rw [inv_inv, hroots] at hc
  exact hc

private lemma hasPropNegSR_of_reverse_eq_comp_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : (G.adjMatrix ℝ).charpoly.eval 0 ≠ 0)
    (hrev : (G.adjMatrix ℝ).charpoly.reverse =
      Polynomial.C ((G.adjMatrix ℝ).charpoly.eval 0) *
        ((G.adjMatrix ℝ).charpoly.comp (-Polynomial.X))) :
    HasPropNegSR G := by
  have hns : IsNonsingular G := by
    rw [isNonsingular_iff_zero_notMem, G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero]
    exact h0
  have h0S : (0 : ℝ) ∉ G.spectrumMultiset := (isNonsingular_iff_zero_notMem G).mp hns
  have hP : (G.adjMatrix ℝ).charpoly =
      (G.spectrumMultiset.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [G.charpoly_adjMatrix_real_eq_prod, G.spectrumMultiset_eq_map_adjEigenvalues,
      Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  have hprod0 : (G.spectrumMultiset.map fun r ↦ -r).prod ≠ 0 := by
    simpa [hP, eval_zero_multiset_prod_X_sub_C] using h0
  have hrev1 := congrArg Polynomial.roots hrev
  rw [hP, reverse_multiset_prod_X_sub_C _ h0S, Polynomial.roots_C_mul _ hprod0,
    Polynomial.roots_C_mul _ (hP ▸ h0), Polynomial.roots_multiset_prod_X_sub_C,
    Polynomial.roots_comp_neg_X, Polynomial.roots_multiset_prod_X_sub_C] at hrev1
  rw [hasPropNegSR_iff]
  refine ⟨hns, fun r ↦ ?_⟩
  rw [← G.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    ← G.count_spectrumMultiset_eq_eigenvalueMultiplicity]
  have hc1 := Multiset.count_map_eq_count' (-· : ℝ → ℝ) G.spectrumMultiset neg_injective r
  have hc2 := Multiset.count_map_eq_count' (·⁻¹ : ℝ → ℝ) G.spectrumMultiset inv_injective (-r⁻¹)
  rw [inv_neg, inv_inv] at hc2
  rw [← hc1, ← hrev1, hc2]

private lemma reverse_eq_mul_compat {p q : ℝ[X]}
    (hp : p.reverse = Polynomial.C (p.eval 0) * p)
    (hq : q.reverse = Polynomial.C (q.eval 0) * q) :
    (p * q).reverse = Polynomial.C ((p * q).eval 0) * (p * q) := by
  rw [Polynomial.reverse_mul_of_domain, hp, hq, Polynomial.eval_mul, map_mul]; ring

private lemma reverse_eq_comp_neg_mul_compat {p q : ℝ[X]}
    (hp : p.reverse = Polynomial.C (p.eval 0) * p.comp (-Polynomial.X))
    (hq : q.reverse = Polynomial.C (q.eval 0) * q.comp (-Polynomial.X)) :
    (p * q).reverse = Polynomial.C ((p * q).eval 0) * (p * q).comp (-Polynomial.X) := by
  rw [Polynomial.reverse_mul_of_domain, hp, hq, Polynomial.eval_mul, map_mul,
    Polynomial.mul_comp]; ring

private lemma reverse_quad_palindromic (b : ℝ) :
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1
    p.reverse = Polynomial.C (p.eval 0) * p := by
  intro p
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hev : p.eval 0 = 1 := by simp [p]
  rw [hev, map_one, one_mul, Polynomial.reverse, hd]
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | _ | n
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private lemma reverse_quartic_palindromic (b c : ℝ) :
    let p : ℝ[X] :=
      Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + 1
    p.reverse = Polynomial.C (p.eval 0) * p := by
  intro p
  have hd : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hev : p.eval 0 = 1 := by simp [p]
  rw [hev, map_one, one_mul, Polynomial.reverse, hd]
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | _ | _ | _ | n
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

private lemma reverse_quad_skew_palindromic (b : ℝ) :
    let p : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - 1
    p.reverse = Polynomial.C (p.eval 0) * p.comp (-Polynomial.X) := by
  intro p
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hev : p.eval 0 = -1 := by simp [p]
  rw [hev, map_neg, map_one, neg_one_mul, Polynomial.reverse, hd]
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | _ | n
  · simp [p, Polynomial.revAt_le, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.mul_comp, Polynomial.coeff_one]
  · simp [p, Polynomial.revAt_le, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.mul_comp, Polynomial.coeff_one]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    simp [p, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.coeff_one]

end PolynomialReversal

/-! ### 5. Concrete Examples (Examples 5.1–5.5) -/

section Examples

/-- The 8-vertex graph of Figure 6 (`pict8.jpg` in Section 5), having exact characteristic
polynomial `(X - 1)^2 * (X^2 + 3X + 1) * (X^4 - X^3 - 6X^2 - X + 1)`. -/
def fig6Graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 6), s(0, 7), s(1, 4), s(1, 5), s(1, 6), s(2, 4), s(2, 6), s(2, 7), s(3, 4), s(3, 6),
      s(0, 1)} : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8)))

/-- Definitional expansion of `fig6Graph`. -/
theorem fig6Graph_def :
    fig6Graph = SimpleGraph.fromEdgeSet
      (({s(0, 6), s(0, 7), s(1, 4), s(1, 5), s(1, 6), s(2, 4), s(2, 6), s(2, 7), s(3, 4),
        s(3, 6), s(0, 1)} : Finset (Sym2 (Fin 8))) : Set (Sym2 (Fin 8))) := by
  rfl

/-- Adjacency characterization of `fig6Graph`. -/
@[simp, grind =]
theorem fig6Graph_adj (u v : Fin 8) :
    fig6Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 6), s(0, 7), s(1, 4), s(1, 5), s(1, 6), s(2, 4), s(2, 6), s(2, 7),
        s(3, 4), s(3, 6), s(0, 1)} : Finset (Sym2 (Fin 8))) ∧ u ≠ v := by
  simp [fig6Graph_def, SimpleGraph.fromEdgeSet_adj]

/-- Decidable adjacency instance for `fig6Graph`. -/
instance instDecidableRelFig6GraphAdj : DecidableRel fig6Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig6Graph_adj u v).symm

/-- `fig6Graph` is connected. -/
theorem connected_fig6Graph : fig6Graph.Connected := by
  have hadj0 : ∀ v : Fin 8, fig6Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : fig6Graph.Adj 0 6)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : fig6Graph.Adj 0 6)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : fig6Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : fig6Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact SimpleGraph.connected_iff _ |>.mpr ⟨fun u v ↦ (hadj0 u).symm.trans (hadj0 v), ⟨0⟩⟩

/-- `fig6Graph` is not bipartite (witnessed by triangle `0 - 1 - 6`). -/
theorem not_isBipartite_fig6Graph : ¬ fig6Graph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h16 : c 1 ≠ c 6 := c.valid (by decide)
  have h06 : c 0 ≠ c 6 := c.valid (by decide)
  omega

private def fig6Equiv : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv

private def fig6TopLeft : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private def fig6Cross : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if fig6Graph.Adj (fig6Equiv (.inl i)) (fig6Equiv (.inr j)) then 1 else 0

private lemma adjMatrix_reindex_fig6Graph :
    (fig6Graph.adjMatrix ℝ).reindex fig6Equiv.symm fig6Equiv.symm =
      Matrix.fromBlocks fig6TopLeft fig6Cross fig6Crossᵀ 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [fig6TopLeft, fig6Equiv, SimpleGraph.adjMatrix_apply, finSumFinEquiv, fig6Graph_adj]
  · simp [fig6Cross, SimpleGraph.adjMatrix_apply]
  · simp [fig6Cross, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  · fin_cases i <;> fin_cases j <;>
      simp [fig6Equiv, SimpleGraph.adjMatrix_apply, finSumFinEquiv, fig6Graph_adj]

private lemma charpoly_fromBlocks_bipartite_plus {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [IsDomain R] (C B : Matrix n n R) :
    (Matrix.fromBlocks C B Bᵀ (0 : Matrix n n R)).charpoly =
      ((Polynomial.X ^ 2 : R[X]) • (1 : Matrix n n R[X]) -
        (Polynomial.X : R[X]) • C.map Polynomial.C -
        (B.map Polynomial.C) * (Bᵀ.map Polynomial.C)).det := by
  let C' : Matrix n n R[X] := C.map Polynomial.C
  let B' : Matrix n n R[X] := B.map Polynomial.C
  let L : Matrix (n ⊕ n) (n ⊕ n) R[X] := Matrix.fromBlocks ((Polynomial.X : R[X]) • 1) B' 0 1
  let M : Matrix (n ⊕ n) (n ⊕ n) R[X] :=
    Matrix.fromBlocks ((Polynomial.X : R[X]) • 1 - C') (-B') (-B'ᵀ) ((Polynomial.X : R[X]) • 1)
  have hM : (Matrix.fromBlocks C B Bᵀ (0 : Matrix n n R)).charmatrix = M := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero, Matrix.charmatrix,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.transpose_map]
    rfl
  have hXdet : ((Polynomial.X : R[X]) • (1 : Matrix n n R[X])).det =
      Polynomial.X ^ Fintype.card n := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hLdet : L.det = Polynomial.X ^ Fintype.card n := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, hXdet]
  have hLM : L * M =
      Matrix.fromBlocks
        ((Polynomial.X ^ 2 : R[X]) • 1 - (Polynomial.X : R[X]) • C' - B' * B'ᵀ)
        0 (-B'ᵀ) ((Polynomial.X : R[X]) • 1) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_sub, Matrix.smul_mul, one_mul, Matrix.smul_mul, one_mul, smul_smul, ← sq,
        Matrix.mul_neg, ← sub_eq_add_neg]
    · rw [Matrix.mul_neg, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one, neg_add_cancel]
    · simp
    · simp
  have hdet := congrArg Matrix.det hLM
  rw [Matrix.det_mul, hLdet, ← hM, ← Matrix.charpoly,
    Matrix.det_fromBlocks_zero₁₂, hXdet, mul_comm _ (Polynomial.X ^ Fintype.card n)] at hdet
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hdet

/-- Exact characteristic polynomial of `fig6Graph` over `ℝ`. -/
theorem charpoly_adjMatrix_fig6Graph :
    (fig6Graph.adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 3 * Polynomial.X + 1) *
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 - Polynomial.X + 1) := by
  rw [← Matrix.charpoly_reindex fig6Equiv.symm (fig6Graph.adjMatrix ℝ),
    adjMatrix_reindex_fig6Graph, charpoly_fromBlocks_bipartite_plus]
  let D : Matrix (Fin 4) (Fin 4) ℝ[X] :=
    (Polynomial.X ^ 2 : ℝ[X]) • 1 - (Polynomial.X : ℝ[X]) • fig6TopLeft.map Polynomial.C -
      fig6Cross.map Polynomial.C * fig6Crossᵀ.map Polynomial.C
  change D.det = _
  rw [Matrix.det_fin_four]
  have hentry (i j : Fin 4) :
      D i j = (if i = j then Polynomial.X ^ 2 else 0) -
        Polynomial.X * Polynomial.C (fig6TopLeft i j) -
        ∑ k : Fin 4, Polynomial.C (fig6Cross i k) * Polynomial.C (fig6Cross j k) := by
    simp [D, Matrix.mul_apply, Matrix.one_apply, apply_ite]
  simp only [hentry, Fin.sum_univ_four, fig6TopLeft, fig6Cross, fig6Equiv, Matrix.of_apply,
    finSumFinEquiv, Equiv.coe_fn_mk, fig6Graph_adj]
  norm_num [Sym2.eq_iff]
  ring

/-- `fig6Graph` satisfies the strong reciprocal eigenvalue property `(SR)`. -/
theorem hasPropSR_fig6Graph : HasPropSR fig6Graph := by
  refine hasPropSR_of_reverse_eq fig6Graph ?_ ?_
  · rw [charpoly_adjMatrix_fig6Graph]; norm_num
  · rw [charpoly_adjMatrix_fig6Graph]
    have h1 : (Polynomial.X - 1 : ℝ[X]).reverse =
        Polynomial.C ((Polynomial.X - 1 : ℝ[X]).eval 0) * (Polynomial.X - 1) := by
      simpa using reverse_X_sub_C (one_ne_zero : (1 : ℝ) ≠ 0)
    have h2 := reverse_quad_palindromic 3
    have h3 := reverse_quartic_palindromic (-1) (-6)
    dsimp only at h2 h3
    rw [show Polynomial.X ^ 2 + Polynomial.C (3 : ℝ) * Polynomial.X + 1 =
        Polynomial.X ^ 2 + 3 * Polynomial.X + 1 by simp only [map_ofNat]] at h2
    rw [show Polynomial.X ^ 4 + Polynomial.C (-1 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (-6 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (-1 : ℝ) * Polynomial.X + 1 =
        Polynomial.X ^ 4 - Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 - Polynomial.X + 1 by
        simp only [map_neg, map_one, map_ofNat]; ring] at h3
    have h12 := reverse_eq_mul_compat h1 h1
    rw [← sq] at h12
    exact reverse_eq_mul_compat (reverse_eq_mul_compat h12 h2) h3

/-- **Example 5.1**: `shadowTwistOne 5 fig6Graph` satisfies `(-R)` and not `(-SR)`. -/
theorem example_5_1_fig6Graph :
    HasPropNegR (shadowTwistOne 5 fig6Graph) ∧ ¬ HasPropNegSR (shadowTwistOne 5 fig6Graph) :=
  thm_5_1_sharp hasPropSR_fig6Graph (by decide : Odd 5) (by omega)
    connected_fig6Graph not_isBipartite_fig6Graph

/-- Sharpness witness for `3 < m` in Theorem 5.1: at `m = 3`, `shadowTwistOne 3 fig6Graph` has
eigenvalue `-1` (from `1 ∈ spec(fig6Graph)`) but not `1`, so it fails `(-R)`. -/
theorem not_hasPropNegR_shadowTwistOne_three_fig6Graph :
    ¬ HasPropNegR (shadowTwistOne 3 fig6Graph) := by
  intro hNegR
  rw [hasPropNegR_iff] at hNegR
  have h1_mem : (1 : ℝ) ∈ fig6Graph.spectrumMultiset := by
    rw [fig6Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, charpoly_adjMatrix_fig6Graph]
    norm_num
  have hneg1_mem : (-1 : ℝ) ∈ (shadowTwistOne 3 fig6Graph).spectrumMultiset := by
    rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
      eigenvalueMultiplicity_shadowTwistOne (by omega) fig6Graph (-1)]
    have := (fig6Graph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity 1).mp h1_mem
    norm_num at this ⊢
    omega
  have hpos_mem : (1 : ℝ) ∈ (shadowTwistOne 3 fig6Graph).spectrumMultiset := by
    simpa using hNegR.2 (-1) hneg1_mem
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_shadowTwistOne (by omega) fig6Graph 1] at hpos_mem
  have hnot_root : ∀ x : ℝ, x ^ 2 + 2 * x - 1 = 0 →
      (fig6Graph.adjMatrix ℝ).charpoly.eval x ≠ 0 := by
    intro x hx
    rw [charpoly_adjMatrix_fig6Graph]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have ha : x - 1 ≠ 0 := fun h ↦ by nlinarith
    have hb : x ^ 2 + 3 * x + 1 ≠ 0 := fun h ↦ by nlinarith
    have hc : x ^ 4 - x ^ 3 - 6 * x ^ 2 - x + 1 ≠ 0 := fun h ↦ by
      have hx_eq : x ^ 4 - x ^ 3 - 6 * x ^ 2 - x + 1 -
          (x ^ 2 + 2 * x - 1) * (x ^ 2 - 3 * x + 1) = -6 * x + 2 := by ring
      rw [h, hx, zero_mul, sub_zero] at hx_eq
      have : x = 1 / 3 := by linarith
      subst this; norm_num at hx
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hb) hc
  have hsq3 : Real.sqrt ((3 : ℝ) ^ 2 - 2 * 3 + 5) ^ 2 = 8 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h1a : 1 / shadowTwistOneAlphaPos 3 = -shadowTwistOneAlphaNeg 3 := by
    rw [one_div, ← neg_inv_shadowTwistOneAlphaPos 3, neg_neg]
  have h1b : 1 / shadowTwistOneAlphaNeg 3 = -shadowTwistOneAlphaPos 3 := by
    rw [one_div, ← neg_inv_shadowTwistOneAlphaNeg 3, neg_neg]
  have hz1 : fig6Graph.eigenvalueMultiplicity (1 / shadowTwistOneAlphaPos 3) = 0 := by
    rw [fig6Graph.eigenvalueMultiplicity_def, Multiset.count_eq_zero,
      fig6Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, h1a]
    exact hnot_root _ (by
      simp only [shadowTwistOneAlphaNeg_apply, Nat.cast_ofNat]
      linear_combination (1 / 4 : ℝ) * hsq3)
  have hz2 : fig6Graph.eigenvalueMultiplicity (1 / shadowTwistOneAlphaNeg 3) = 0 := by
    rw [fig6Graph.eigenvalueMultiplicity_def, Multiset.count_eq_zero,
      fig6Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, h1b]
    exact hnot_root _ (by
      simp only [shadowTwistOneAlphaPos_apply, Nat.cast_ofNat]
      linear_combination (1 / 4 : ℝ) * hsq3)
  have hz3 : fig6Graph.eigenvalueMultiplicity (-1) = 0 := by
    rw [fig6Graph.eigenvalueMultiplicity_def, Multiset.count_eq_zero,
      fig6Graph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, charpoly_adjMatrix_fig6Graph]
    norm_num
  rw [hz1, hz2, hz3] at hpos_mem
  omega

/-- **Example 5.2**: `shadowTwistOne 4 fig6Graph` satisfies `(-SR)`. -/
theorem example_5_2_fig6Graph : HasPropNegSR (shadowTwistOne 4 fig6Graph) :=
  (thm_5_3_iff (by decide : Even 4) (by omega) (G := fig6Graph)).mp hasPropSR_fig6Graph

private lemma charpoly_adjMatrix_coronaK1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Type*} [CommRing R] :
    (G.coronaK1.adjMatrix R).charpoly =
      ((Polynomial.X ^ 2 - 1 : R[X]) • (1 : Matrix V V R[X]) -
        (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C).det := by
  have hadj : G.coronaK1.adjMatrix R = Matrix.fromBlocks (G.adjMatrix R) 1 1 0 := by
    refine Matrix.ext fun a b ↦ ?_
    rcases a with a | a <;> rcases b with b | b <;>
      simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply]
  rw [hadj]
  let A' : Matrix V V R[X] := (G.adjMatrix R).map Polynomial.C
  let M : Matrix (V ⊕ V) (V ⊕ V) R[X] :=
    Matrix.fromBlocks ((Polynomial.X : R[X]) • 1 - A') (-1) (-1) ((Polynomial.X : R[X]) • 1)
  have h1 : (1 : Matrix V V R).map Polynomial.C = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hM : (Matrix.fromBlocks (G.adjMatrix R) 1 1 (0 : Matrix V V R)).charmatrix = M := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.charmatrix_zero, Matrix.charmatrix,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, RingHom.mapMatrix_apply, h1]
  let L₁ : Matrix (V ⊕ V) (V ⊕ V) R[X] :=
    Matrix.fromBlocks 1 0 ((Polynomial.X : R[X]) • 1) 1
  let R₁ : Matrix (V ⊕ V) (V ⊕ V) R[X] := Matrix.fromBlocks 0 (-1) 1 0
  have hR₁_fac : R₁ = Matrix.fromBlocks 1 (-1) 0 1 * Matrix.fromBlocks 1 0 1 1 *
      Matrix.fromBlocks 1 (-1) 0 1 := by
    simp only [R₁, Matrix.fromBlocks_multiply]
    refine Matrix.ext fun a b ↦ ?_
    rcases a with a | a <;> rcases b with b | b <;> simp
  have hR₁_det : R₁.det = 1 := by
    rw [hR₁_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]; ring
  have hL₁_det : L₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hprod : L₁ * M * R₁ =
      Matrix.fromBlocks (-1) (-((Polynomial.X : R[X]) • 1 - A')) 0
        (-((Polynomial.X ^ 2 : R[X]) • 1 - (Polynomial.X : R[X]) • A' - 1)) := by
    simp only [L₁, M, R₁, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · rw [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg,
        Matrix.mul_one, Matrix.mul_sub, Matrix.smul_mul, one_mul, Matrix.smul_mul, one_mul,
        smul_smul, ← sq, ← sub_eq_add_neg]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hL₁_det, one_mul, hR₁_det, mul_one,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_neg, Matrix.det_one, mul_one,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    ← hM, ← Matrix.charpoly] at hdet
  rw [hdet]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [A', Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    sub_smul, smul_eq_mul]
  split_ifs <;> ring

/-- Exact characteristic polynomial of `(SimpleGraph.completeGraph (Fin 3)).coronaK1` over `ℝ`. -/
theorem charpoly_adjMatrix_coronaK1_completeGraph_fin_three :
    ((SimpleGraph.completeGraph (Fin 3)).coronaK1.adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - 2 * Polynomial.X - 1) * (Polynomial.X ^ 2 + Polynomial.X - 1) ^ 2 := by
  rw [charpoly_adjMatrix_coronaK1, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj,
    smul_eq_mul]
  norm_num
  ring

/-- `(SimpleGraph.completeGraph (Fin 3)).coronaK1` satisfies `(-SR)`. -/
theorem hasPropNegSR_coronaK1_completeGraph_fin_three :
    HasPropNegSR (SimpleGraph.completeGraph (Fin 3)).coronaK1 := by
  refine hasPropNegSR_of_reverse_eq_comp_neg (SimpleGraph.completeGraph (Fin 3)).coronaK1 ?_ ?_
  · rw [charpoly_adjMatrix_coronaK1_completeGraph_fin_three]; norm_num
  · rw [charpoly_adjMatrix_coronaK1_completeGraph_fin_three]
    have h1 := reverse_quad_skew_palindromic (-2)
    have h2 := reverse_quad_skew_palindromic 1
    dsimp only at h1 h2
    rw [show Polynomial.X ^ 2 + Polynomial.C (-2 : ℝ) * Polynomial.X - 1 =
        Polynomial.X ^ 2 - 2 * Polynomial.X - 1 by
        simp only [map_neg, map_ofNat]; ring] at h1
    rw [show Polynomial.X ^ 2 + Polynomial.C (1 : ℝ) * Polynomial.X - 1 =
        Polynomial.X ^ 2 + Polynomial.X - 1 by simp only [map_one, one_mul]] at h2
    have h22 := reverse_eq_comp_neg_mul_compat h2 h2
    rw [← sq] at h22
    exact reverse_eq_comp_neg_mul_compat h1 h22

/-- **Example 5.3**: `shadowTwistOne 4 ((SimpleGraph.completeGraph (Fin 3)).coronaK1)` satisfies
`(SR)`. -/
theorem example_5_3_coronaK1_K3 :
    HasPropSR (shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3)).coronaK1) :=
  (thm_5_4_iff (by decide : Even 4) (by omega)
    (G := (SimpleGraph.completeGraph (Fin 3)).coronaK1)).mp
      hasPropNegSR_coronaK1_completeGraph_fin_three

/-- Sharpness witness for `3 < m` in Theorem 5.2: at `m = 3`,
`shadowTwistOne 3 ((SimpleGraph.completeGraph (Fin 3)).coronaK1)` fails `(R)`. -/
theorem not_hasPropR_shadowTwistOne_three_coronaK1_K3 :
    ¬ HasPropR (shadowTwistOne 3 (SimpleGraph.completeGraph (Fin 3)).coronaK1) := by
  intro hR
  let G := (SimpleGraph.completeGraph (Fin 3)).coronaK1
  have hsq3 : Real.sqrt ((3 : ℝ) ^ 2 - 2 * 3 + 5) ^ 2 = 8 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hα1_sq : shadowTwistOneAlphaPos 3 ^ 2 - 2 * shadowTwistOneAlphaPos 3 - 1 = 0 := by
    simp only [shadowTwistOneAlphaPos_apply, Nat.cast_ofNat]
    linear_combination (1 / 4 : ℝ) * hsq3
  have hα2_sq : shadowTwistOneAlphaNeg 3 ^ 2 - 2 * shadowTwistOneAlphaNeg 3 - 1 = 0 := by
    simp only [shadowTwistOneAlphaNeg_apply, Nat.cast_ofNat]
    linear_combination (1 / 4 : ℝ) * hsq3
  have hα1_mem : shadowTwistOneAlphaPos 3 ∈ G.spectrumMultiset := by
    rw [G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero,
      charpoly_adjMatrix_coronaK1_completeGraph_fin_three]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    rw [hα1_sq, zero_mul]
  have hneg_mem : -shadowTwistOneAlphaPos 3 ∈ (shadowTwistOne 3 G).spectrumMultiset := by
    rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
      eigenvalueMultiplicity_shadowTwistOne (by omega) G (-shadowTwistOneAlphaPos 3)]
    have := (G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _).mp hα1_mem
    norm_num at this ⊢
    omega
  have hinv_mem : shadowTwistOneAlphaNeg 3 ∈ (shadowTwistOne 3 G).spectrumMultiset := by
    have heq : (-shadowTwistOneAlphaPos 3)⁻¹ = shadowTwistOneAlphaNeg 3 := by
      rw [inv_neg, neg_inv_shadowTwistOneAlphaPos 3]
    rw [← heq]
    exact hR.inv_mem hneg_mem
  rw [SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
    eigenvalueMultiplicity_shadowTwistOne (by omega) G (shadowTwistOneAlphaNeg 3)] at hinv_mem
  have hnot_root (x : ℝ) (hx1 : x ^ 2 - 2 * x - 1 ≠ 0) (hx2 : x ^ 2 + x - 1 ≠ 0) :
      (G.adjMatrix ℝ).charpoly.eval x ≠ 0 := by
    rw [charpoly_adjMatrix_coronaK1_completeGraph_fin_three]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    exact mul_ne_zero hx1 (pow_ne_zero 2 hx2)
  have hdiv1 : shadowTwistOneAlphaNeg 3 / shadowTwistOneAlphaPos 3 =
      -(2 * shadowTwistOneAlphaNeg 3 + 1) := by
    have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos (by omega : 2 ≤ 3))).ne'
    rw [div_eq_iff hp]
    nlinarith [shadowTwistOneAlphaPos_mul_shadowTwistOneAlphaNeg 3, hα2_sq]
  have hz1 :
      G.eigenvalueMultiplicity (shadowTwistOneAlphaNeg 3 / shadowTwistOneAlphaPos 3) = 0 := by
    rw [G.eigenvalueMultiplicity_def, Multiset.count_eq_zero,
      G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero, hdiv1]
    refine hnot_root _ (fun h ↦ ?_) (fun h ↦ ?_)
    · have : shadowTwistOneAlphaNeg 3 = -3 / 8 := by linarith
      rw [this] at hα2_sq; norm_num at hα2_sq
    · have : shadowTwistOneAlphaNeg 3 = -3 / 10 := by linarith
      rw [this] at hα2_sq; norm_num at hα2_sq
  have hz2 :
      G.eigenvalueMultiplicity (shadowTwistOneAlphaNeg 3 / shadowTwistOneAlphaNeg 3) = 0 := by
    rw [div_self (shadowTwistOneAlphaNeg_neg 3).ne, G.eigenvalueMultiplicity_def,
      Multiset.count_eq_zero, G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero,
      charpoly_adjMatrix_coronaK1_completeGraph_fin_three]
    norm_num
  have hz3 : G.eigenvalueMultiplicity (-shadowTwistOneAlphaNeg 3) = 0 := by
    rw [G.eigenvalueMultiplicity_def, Multiset.count_eq_zero,
      G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero]
    have hne0 := (shadowTwistOneAlphaNeg_neg 3).ne
    refine hnot_root _ (fun h ↦ hne0 (by linarith)) (fun h ↦ hne0 (by linarith))
  rw [hz1, hz2, hz3] at hinv_mem
  omega

/-- Exact characteristic polynomial of `SimpleGraph.pathGraph 4` over `ℝ`. -/
theorem charpoly_adjMatrix_pathGraph_four :
    ((SimpleGraph.pathGraph 4).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 2,
    SimpleGraph.charpoly_adjMatrix_pathGraph_add_two ℝ 1,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two,
    SimpleGraph.charpoly_adjMatrix_pathGraph_one]
  ring

/-- `SimpleGraph.pathGraph 4` satisfies reciprocal eigenvalue property `(R)`. -/
theorem hasPropR_pathGraph_four : HasPropR (SimpleGraph.pathGraph 4) := by
  refine (hasPropSR_of_reverse_eq (SimpleGraph.pathGraph 4) ?_ ?_).hasPropR
  · rw [charpoly_adjMatrix_pathGraph_four]; norm_num
  · rw [charpoly_adjMatrix_pathGraph_four]
    have hq := reverse_quartic_palindromic 0 (-3)
    dsimp only at hq
    rw [show Polynomial.X ^ 4 + Polynomial.C (0 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (-3 : ℝ) * Polynomial.X ^ 2 + Polynomial.C (0 : ℝ) * Polynomial.X + 1 =
        Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 by
        simp only [map_zero, zero_mul, add_zero, map_neg, map_ofNat]; ring] at hq
    exact hq

/-- **Example 5.4**: `shadowTwistTwo 3 (SimpleGraph.pathGraph 4)` satisfies `(R)`. -/
theorem example_5_4_pathGraph_four : HasPropR (shadowTwistTwo 3 (SimpleGraph.pathGraph 4)) :=
  (thm_5_5_iff (by omega : 2 ≤ 3) (SimpleGraph.connected_pathGraph_add_one 3)
    hasPropR_pathGraph_four).mpr (SimpleGraph.isBipartite_pathGraph 4)

/-- **Example 5.5 (non-bipartite witness from the paper)**: `fig6Graph` is non-bipartite and
satisfies `(R)`, while `shadowTwistTwo 3 fig6Graph` does not satisfy `(R)`. -/
theorem example_5_5_not_hasPropR_shadowTwistTwo_three_fig6Graph :
    HasPropR fig6Graph ∧ ¬ HasPropR (shadowTwistTwo 3 fig6Graph) := by
  have hR := hasPropSR_fig6Graph.hasPropR
  refine ⟨hR, ?_⟩
  rw [thm_5_5_iff (by omega : 2 ≤ 3) connected_fig6Graph hR]
  exact not_isBipartite_fig6Graph

end Examples

end Papers.arxiv_2105_06819
