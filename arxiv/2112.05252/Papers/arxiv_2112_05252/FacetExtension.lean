module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengqiao Luo, "Polyhedral Analysis of a
   Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer
   Demand", arXiv:2112.05252, https://arxiv.org/abs/2112.05252. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2112_05252.PolytopeFormulation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2112_05252.AffineIndependenceLemmas

/-!
# Full-Dimensionality, Sub-Instance Embedding, and Facet Extension

This module establishes the full affine dimension of the lifted facility-location polytope
$\mathrm{conv}(\chi^L)$, its projected $[x, y]$ polytope $\mathrm{conv}(\chi)$, and the restricted
convex hull $\mathcal{C}(I, J)$, constructs the canonical continuous linear embedding identifying
$\mathcal{C}(I, J)$ with a sub-instance of $\mathrm{conv}(\chi^L)$ of size $|I| \times |J|$, and
proves the facet-extension theorem lifting facet-defining inequalities from $\mathcal{C}(I, J)$ to
$\mathrm{conv}(\chi^L)$, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.05252».affineDim_convexHull_chiL`,
  `Papers.«arxiv-2112.05252».affineDim_convexHull_chi`: full-dimensionality
  $\dim \mathrm{conv}(\chi^L) = (2m + 1) n$ and $\dim \mathrm{conv}(\chi) = (m + 1) n$ for positive
  capacities $c_j > 0$ and demands $d_{ij} > 0$.
- `Papers.«arxiv-2112.05252».subEmbedXYQ`,
  `Papers.«arxiv-2112.05252».subEmbedXYQ_injective`,
  `Papers.«arxiv-2112.05252».restrictedHull_eq_image_subEmbedXYQ`,
  `Papers.«arxiv-2112.05252».affineDim_restrictedHull`,
  `Papers.«arxiv-2112.05252».isValidInequality_restrictedHull_iff_subInstance`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_restrictedHull_iff_subInstance`:
  continuous linear coordinate embedding of `XYQSpace I.card J.card` into `XYQSpace m n`,
  sub-instance representation of $\mathcal{C}(I, J)$, affine dimension
  $\dim \mathcal{C}(I, J) = (2 |I| + 1) |J|$, and equivalence of valid and facet-defining
  inequalities between $\mathcal{C}(I, J)$ and the $|I| \times |J|$ sub-instance.
- `Papers.«arxiv-2112.05252».liftedSubFunctional`,
  `Papers.«arxiv-2112.05252».liftedSubFunctional_apply`,
  `Papers.«arxiv-2112.05252».liftedSubFunctional_comp_subEmbedXYQ`: sub-supported lifted linear
  functional $\sum_{j \in J} \alpha_j y_j + \sum_{i \in I} \sum_{j \in J} (x_{ij} + \beta_{ij}
  q_{ij})$ and its compatibility with `subEmbedXYQ`.
- `Papers.«arxiv-2112.05252».isFacetDefiningInequality_convexHull_chiL_of_restrictedHull`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_convexHull_chiL_of_restrictedHull_finset`:
  facet-extension theorem (indexed-family and finite-set forms) lifting facets of
  $\mathcal{C}(I, J)$ to facets of $\mathrm{conv}(\chi^L)$.

## Source correspondence

Source file: `article.tex` (`arXiv:2112.05252v1`), Section 2.2:

- Eq. `\label{def:ZIJ}` and lines 702–716: `affineDim_convexHull_chiL`,
  `affineDim_convexHull_chi`, `subEmbedXYQ`, `restrictedHull_eq_image_subEmbedXYQ`,
  `affineDim_restrictedHull`, `isFacetDefiningInequality_restrictedHull_iff_subInstance`.
- Eq. `\label{eqn:gen-facet}`: `liftedSubFunctional`, `liftedSubFunctional_def`,
  `liftedSubFunctional_apply`.
- Theorem 1 (`\label{thm:facet-extension}`, lines 680–774):
  `isFacetDefiningInequality_convexHull_chiL_of_restrictedHull`,
  `isFacetDefiningInequality_convexHull_chiL_of_restrictedHull_finset`.
-/

@[expose] public section

open Set Finset

namespace Papers.arxiv_2112_05252

/-! ### Coordinate basis helpers in `XYQSpace` -/

private def matSingle {m n : ℕ} (i : Fin m) (j : Fin n) (r : ℝ) : Fin m → Fin n → ℝ :=
  Pi.single i (Pi.single j r)

private lemma matSingle_apply {m n : ℕ} (i i' : Fin m) (j j' : Fin n) (r : ℝ) :
    matSingle i j r i' j' = if i' = i ∧ j' = j then r else 0 := by
  dsimp [matSingle]
  by_cases hi : i' = i
  · subst hi
    rw [Pi.single_eq_same]
    by_cases hj : j' = j
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj]; simp [hj]
  · rw [Pi.single_eq_of_ne hi]; simp [hi]

private lemma sum_col_matSingle {m n : ℕ} (i : Fin m) (j j' : Fin n) (r : ℝ) :
    (∑ i' : Fin m, matSingle i j r i' j') = if j' = j then r else 0 := by
  rw [Finset.sum_eq_single i
    (fun i' _ hne ↦ by simp [matSingle_apply, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  simp [matSingle_apply]

private lemma sum_row_matSingle {m n : ℕ} (i i' : Fin m) (j : Fin n) (r : ℝ) :
    (∑ j' : Fin n, matSingle i j r i' j') = if i' = i then r else 0 := by
  rw [Finset.sum_eq_single j
    (fun j' _ hne ↦ by simp [matSingle_apply, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  simp [matSingle_apply]

private lemma sum_row_mul_matSingle {m n : ℕ} (d : Fin m → Fin n → ℝ)
    (i i' : Fin m) (j : Fin n) (r : ℝ) :
    (∑ j' : Fin n, d i' j' * matSingle i j r i' j') = if i' = i then d i j * r else 0 := by
  rw [Finset.sum_eq_single j
    (fun j' _ hne ↦ by simp [matSingle_apply, hne])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  by_cases hi : i' = i
  · subst hi; simp [matSingle_apply]
  · simp [matSingle_apply, hi]

private lemma pi_eq_sum_matSingle {m n : ℕ} (M : Fin m → Fin n → ℝ) :
    M = ∑ i : Fin m, ∑ j : Fin n, M i j • matSingle i j 1 := by
  ext i' j'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matSingle_apply]
  rw [Finset.sum_eq_single i'
    (fun i _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hne.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ i')))]
  rw [Finset.sum_eq_single j'
    (fun j _ hne ↦ by simp [hne.symm])
    (fun h ↦ False.elim (h (Finset.mem_univ j')))]
  simp

private def mkDelta {m n : ℕ} (i : Fin m) (j : Fin n) (sx sq : ℝ) (y : Fin n → ℝ) :
    XYQSpace m n :=
  (matSingle i j sx, y, matSingle i j sq)

private def singleY {m n : ℕ} (j : Fin n) (r : ℝ) : XYQSpace m n :=
  (0, Pi.single j r, 0)

/-! ### Full-dimensionality of `convexHull ℝ (chiL c d)` and `convexHull ℝ (chi c d)` -/

/-- When all capacities $c_j > 0$ and demands $d_{ij} > 0$, the lifted polytope
$\mathrm{conv}(\chi^L)$ has full affine dimension $(2m + 1) n$ in `XYQSpace m n`. -/
theorem affineDim_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) :
    Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n := by
  classical
  let S_vals : Finset ℝ :=
    insert 1 ((Finset.univ.image c) ∪ (Finset.univ.biUnion fun i ↦ Finset.univ.image (d i)))
  have hS_ne : S_vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hS_pos : ∀ r ∈ S_vals, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hr' with hc_mem | hd_mem
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc_mem; exact hc j
      · obtain ⟨i, -, hd_i⟩ := Finset.mem_biUnion.mp hd_mem
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd_i; exact hd i j
  let ε : ℝ := S_vals.min' hS_ne / 2
  have hmin_pos : 0 < S_vals.min' hS_ne := hS_pos _ (Finset.min'_mem S_vals hS_ne)
  have hε_pos : 0 < ε := half_pos hmin_pos
  have hε_lt_c : ∀ j, ε < c j := fun j ↦ by
    have hle : S_vals.min' hS_ne ≤ c j := Finset.min'_le S_vals (c j)
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem c (Finset.mem_univ j))))
    dsimp [ε]; linarith
  have hε_lt_d : ∀ i j, ε < d i j := fun i j ↦ by
    have hle : S_vals.min' hS_ne ≤ d i j := Finset.min'_le S_vals (d i j)
      (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image_of_mem (d i) (Finset.mem_univ j)⟩)))
    dsimp [ε]; linarith
  let W : Submodule ℝ (XYQSpace m n) := vectorSpan ℝ (convexHull ℝ (chiL c d))
  have h0_mem : (0 : XYQSpace m n) ∈ convexHull ℝ (chiL c d) :=
    subset_convexHull ℝ (chiL c d) (zero_mem_chiL c d)
  have hpY_mem : ∀ j : Fin n, singleY (m := m) j 1 ∈ chiL c d := fun j ↦ by
    rw [mem_chiL_iff]
    refine ⟨fun k ↦ ?_, fun _ ↦ by simp [singleY], fun _ ↦ by simp [singleY],
      fun _ k ↦ (isBinaryVec_single j).nonneg k, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      isBinaryVec_single j⟩
    by_cases hkj : k = j
    · subst hkj; simp [singleY, (hc k).le]
    · dsimp [singleY]; rw [Pi.single_eq_of_ne hkj]; simp
  have hpDelta_mem : ∀ (i : Fin m) (j : Fin n) {sx : ℝ},
      0 ≤ sx → sx ≤ c j → sx ≤ d i j →
      mkDelta i j sx 1 (Pi.single j 1) ∈ chiL c d := fun i j {sx} hsx_nn hsx_c hsx_d ↦ by
    rw [mem_chiL_iff]
    refine ⟨fun k ↦ ?_, fun i' ↦ ?_, fun i' ↦ ?_, fun i' k ↦ ?_,
      fun i' k ↦ ?_, fun i' k ↦ ?_, isBinaryVec_single j⟩
    · change (∑ i', matSingle i j sx i' k) ≤ c k * (Pi.single j 1 : Fin n → ℝ) k
      rw [sum_col_matSingle]
      by_cases hkj : k = j
      · subst hkj; simpa using hsx_c
      · rw [Pi.single_eq_of_ne hkj]; simp [hkj]
    · change (∑ k, matSingle i j sx i' k) ≤ ∑ k, d i' k * matSingle i j 1 i' k
      rw [sum_row_matSingle, sum_row_mul_matSingle]
      split_ifs <;> linarith
    · change (∑ k, matSingle i j 1 i' k) ≤ 1
      rw [sum_row_matSingle]; split_ifs <;> norm_num
    · change matSingle i j 1 i' k ≤ (Pi.single j 1 : Fin n → ℝ) k
      rw [matSingle_apply]
      split_ifs with h
      · rw [h.2, Pi.single_eq_same]
      · exact (isBinaryVec_single j).nonneg k
    · change 0 ≤ matSingle i j sx i' k
      rw [matSingle_apply]; split_ifs <;> linarith
    · change 0 ≤ matSingle i j 1 i' k
      rw [matSingle_apply]; split_ifs <;> norm_num
  have hY_W : ∀ j : Fin n, singleY j 1 ∈ W := fun j ↦ by
    simpa using vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (hpY_mem j)) h0_mem
  have hQ_W : ∀ (i : Fin m) (j : Fin n), mkDelta i j 0 1 0 ∈ W := fun i j ↦ by
    have h := vsub_mem_vectorSpan ℝ
      (subset_convexHull ℝ _ (hpDelta_mem i j le_rfl (hc j).le (hd i j).le))
      (subset_convexHull ℝ _ (hpY_mem j))
    have heq : mkDelta i j 0 1 (Pi.single j 1) - singleY j 1 = mkDelta i j 0 1 0 := by
      refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
        (Prod.ext (funext fun j' ↦ by simp [mkDelta, singleY])
          (funext fun i' ↦ funext fun j' ↦ by simp [mkDelta, singleY]))
      simp [mkDelta, singleY, matSingle_apply]
    rwa [vsub_eq_sub, heq] at h
  have hX_W : ∀ (i : Fin m) (j : Fin n), mkDelta i j 1 0 0 ∈ W := fun i j ↦ by
    have h := vsub_mem_vectorSpan ℝ
      (subset_convexHull ℝ _ (hpDelta_mem i j hε_pos.le (hε_lt_c j).le (hε_lt_d i j).le))
      (subset_convexHull ℝ _ (hpDelta_mem i j le_rfl (hc j).le (hd i j).le))
    have heq : mkDelta i j ε 1 (Pi.single j 1) - mkDelta i j 0 1 (Pi.single j 1) =
        mkDelta i j ε 0 0 := by
      refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
        (Prod.ext (funext fun j' ↦ by simp [mkDelta])
          (funext fun i' ↦ funext fun j' ↦ by simp [mkDelta, matSingle_apply]))
      change matSingle i j ε i' j' - matSingle i j 0 i' j' = matSingle i j ε i' j'
      simp only [matSingle_apply]; split_ifs <;> ring
    rw [vsub_eq_sub, heq] at h
    have hscale : ε⁻¹ • mkDelta i j ε 0 0 = mkDelta i j 1 0 0 := by
      refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
        (Prod.ext (funext fun j' ↦ by simp [mkDelta])
          (funext fun i' ↦ funext fun j' ↦ by simp [mkDelta, matSingle_apply]))
      change ε⁻¹ * matSingle i j ε i' j' = matSingle i j 1 i' j'
      rw [matSingle_apply, matSingle_apply]
      split_ifs
      · exact inv_mul_cancel₀ hε_pos.ne'
      · simp
    rw [← hscale]
    exact W.smul_mem ε⁻¹ h
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp_decomp : p =
        (∑ i : Fin m, ∑ j : Fin n, p.1 i j • mkDelta i j 1 0 0) +
        (∑ j : Fin n, p.2.1 j • singleY j 1) +
        (∑ i : Fin m, ∑ j : Fin n, p.2.2 i j • mkDelta i j 0 1 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · have h0 : ∀ i : Fin m, ∀ j : Fin n, (mkDelta i j 0 1 0 : XYQSpace m n).1 = 0 :=
          fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [mkDelta, matSingle_apply]
        simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, singleY, h0,
          smul_zero, Finset.sum_const_zero, add_zero]
        exact pi_eq_sum_matSingle p.1
      · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
          Prod.smul_fst, mkDelta, singleY, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
        ext j'
        rw [Finset.sum_apply, Finset.sum_eq_single j'
          (fun j _ hne ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hne), smul_zero])
          (fun h ↦ False.elim (h (Finset.mem_univ j')))]
        simp
      · have h0 : ∀ i : Fin m, ∀ j : Fin n, (mkDelta i j 1 0 0 : XYQSpace m n).2.2 = 0 :=
          fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [mkDelta, matSingle_apply]
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, singleY, h0,
          smul_zero, Finset.sum_const_zero, zero_add]
        exact pi_eq_sum_matSingle p.2.2
    rw [hp_decomp]
    exact W.add_mem
      (W.add_mem
        (W.sum_mem fun i _ ↦ W.sum_mem fun j _ ↦ W.smul_mem (p.1 i j) (hX_W i j))
        (W.sum_mem fun j _ ↦ W.smul_mem (p.2.1 j) (hY_W j)))
      (W.sum_mem fun i _ ↦ W.sum_mem fun j _ ↦ W.smul_mem (p.2.2 i j) (hQ_W i j))
  change Module.finrank ℝ W = (2 * m + 1) * n
  rw [htop, finrank_top, finrank_xyqSpace]

/-- When all capacities $c_j > 0$ and demands $d_{ij} > 0$, the $[x, y]$ polytope
$\mathrm{conv}(\chi)$ has full affine dimension $(m + 1) n$ in `XYSpace m n`. -/
theorem affineDim_convexHull_chi {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j) :
    Convex.affineDim (convexHull ℝ (chi c d)) = (m + 1) * n :=
  affineDim_of_projXY_image_eq_finrank (affineDim_convexHull_chiL hc hd)
    (convexHull_chi_eq_projXY_convexHull_chiL fun i j ↦ (hd i j).le)

/-! ### Sub-instance continuous linear embedding for `restrictedHull` -/

private def subEmbedMat {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (M : Fin I.card → Fin J.card → ℝ) : Fin m → Fin n → ℝ :=
  ∑ i : Fin I.card, ∑ j : Fin J.card,
    Pi.single (I.orderEmbOfFin rfl i) (Pi.single (J.orderEmbOfFin rfl j) (M i j))

private lemma subEmbedMat_add {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (M N : Fin I.card → Fin J.card → ℝ) :
    subEmbedMat I J (M + N) = subEmbedMat I J M + subEmbedMat I J N := by
  ext i' j'
  simp only [subEmbedMat, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change matSingle _ _ (M i j + N i j) i' j' =
    matSingle _ _ (M i j) i' j' + matSingle _ _ (N i j) i' j'
  simp only [matSingle_apply]; split_ifs <;> ring

private lemma subEmbedMat_smul {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (r : ℝ) (M : Fin I.card → Fin J.card → ℝ) :
    subEmbedMat I J (r • M) = r • subEmbedMat I J M := by
  ext i' j'
  simp only [subEmbedMat, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change matSingle _ _ (r * M i j) i' j' = r * matSingle _ _ (M i j) i' j'
  simp only [matSingle_apply]; split_ifs <;> ring

private lemma subEmbedMat_orderEmbOfFin {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (M : Fin I.card → Fin J.card → ℝ) (i : Fin I.card) (j : Fin J.card) :
    subEmbedMat I J M (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) = M i j := by
  simp only [subEmbedMat, Finset.sum_apply]
  rw [Finset.sum_eq_single i
    (fun i' _ hne ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [Pi.single_eq_of_ne ((I.orderEmbOfFin rfl).injective.ne hne.symm), Pi.zero_apply])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  rw [Finset.sum_eq_single j
    (fun j' _ hne ↦ by
      rw [Pi.single_eq_same, Pi.single_eq_of_ne ((J.orderEmbOfFin rfl).injective.ne hne.symm)])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  simp

private lemma subEmbedMat_of_notMem {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (M : Fin I.card → Fin J.card → ℝ) {i' : Fin m} {j' : Fin n} (hij : ¬ (i' ∈ I ∧ j' ∈ J)) :
    subEmbedMat I J M i' j' = 0 := by
  simp only [subEmbedMat, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  change matSingle (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) (M i j) i' j' = 0
  rw [matSingle_apply, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩
  exact False.elim (hij ⟨Finset.orderEmbOfFin_mem I rfl i, Finset.orderEmbOfFin_mem J rfl j⟩)

/-- Continuous linear coordinate embedding from `XYQSpace I.card J.card` into `XYQSpace m n`
via `I.orderEmbOfFin rfl` and `J.orderEmbOfFin rfl`, extending by zero outside $I \times J$
and $J$. -/
def subEmbedXYQ {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) :
    XYQSpace I.card J.card →L[ℝ] XYQSpace m n :=
  let f : XYQSpace I.card J.card →ₗ[ℝ] XYQSpace m n :=
    { toFun := fun q ↦
        (∑ i : Fin I.card, ∑ j : Fin J.card,
          Pi.single (I.orderEmbOfFin rfl i) (Pi.single (J.orderEmbOfFin rfl j) (q.1 i j)),
         ∑ j : Fin J.card, Pi.single (J.orderEmbOfFin rfl j) (q.2.1 j),
         ∑ i : Fin I.card, ∑ j : Fin J.card,
          Pi.single (I.orderEmbOfFin rfl i) (Pi.single (J.orderEmbOfFin rfl j) (q.2.2 i j)))
      map_add' := by
        intro p q
        refine Prod.ext (subEmbedMat_add I J p.1 q.1)
          (Prod.ext ?_ (subEmbedMat_add I J p.2.2 q.2.2))
        ext j'
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Finset.sum_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : j' = J.orderEmbOfFin rfl j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      map_smul' := by
        intro r q
        refine Prod.ext (subEmbedMat_smul I J r q.1)
          (Prod.ext ?_ (subEmbedMat_smul I J r q.2.2))
        ext j'
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : j' = J.orderEmbOfFin rfl j
        · subst h; simp
        · simp [Pi.single_eq_of_ne h] }
  { toLinearMap := f
    cont := by exact f.continuous_of_finiteDimensional }

/-- Definitional unfolding of `subEmbedXYQ`. -/
lemma subEmbedXYQ_def {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (q : XYQSpace I.card J.card) :
    subEmbedXYQ I J q =
      (∑ i : Fin I.card, ∑ j : Fin J.card,
        Pi.single (I.orderEmbOfFin rfl i) (Pi.single (J.orderEmbOfFin rfl j) (q.1 i j)),
       ∑ j : Fin J.card, Pi.single (J.orderEmbOfFin rfl j) (q.2.1 j),
       ∑ i : Fin I.card, ∑ j : Fin J.card,
        Pi.single (I.orderEmbOfFin rfl i) (Pi.single (J.orderEmbOfFin rfl j) (q.2.2 i j))) := rfl

/-- Evaluation of the $x$-component of `subEmbedXYQ` on indexed elements of $I \times J$. -/
@[simp, grind =]
lemma subEmbedXYQ_fst_orderEmbOfFin {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (q : XYQSpace I.card J.card) (i : Fin I.card) (j : Fin J.card) :
    (subEmbedXYQ I J q).1 (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) = q.1 i j :=
  subEmbedMat_orderEmbOfFin I J q.1 i j

/-- Evaluation of the $y$-component of `subEmbedXYQ` on indexed elements of $J$. -/
@[simp, grind =]
lemma subEmbedXYQ_snd_fst_orderEmbOfFin {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (q : XYQSpace I.card J.card) (j : Fin J.card) :
    (subEmbedXYQ I J q).2.1 (J.orderEmbOfFin rfl j) = q.2.1 j := by
  rw [subEmbedXYQ_def]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j
    (fun j' _ hne ↦ by
      rw [Pi.single_eq_of_ne ((J.orderEmbOfFin rfl).injective.ne hne.symm)])
    (fun h ↦ False.elim (h (Finset.mem_univ j)))]
  simp

/-- Evaluation of the $q$-component of `subEmbedXYQ` on indexed elements of $I \times J$. -/
@[simp, grind =]
lemma subEmbedXYQ_snd_snd_orderEmbOfFin {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (q : XYQSpace I.card J.card) (i : Fin I.card) (j : Fin J.card) :
    (subEmbedXYQ I J q).2.2 (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j) = q.2.2 i j :=
  subEmbedMat_orderEmbOfFin I J q.2.2 i j

/-- Outside $J$, the $y$-component of `subEmbedXYQ I J q` vanishes. -/
lemma subEmbedXYQ_snd_fst_of_notMem {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (q : XYQSpace I.card J.card) {j' : Fin n} (hj' : j' ∉ J) :
    (subEmbedXYQ I J q).2.1 j' = 0 := by
  rw [subEmbedXYQ_def]
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Pi.single_eq_of_ne
    (fun h ↦ hj' (by rw [h]; exact Finset.orderEmbOfFin_mem J rfl j)) _

/-- Outside $I \times J$, the $x$-component of `subEmbedXYQ I J q` vanishes. -/
lemma subEmbedXYQ_fst_of_notMem {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (q : XYQSpace I.card J.card) {i' : Fin m} {j' : Fin n} (hij : ¬ (i' ∈ I ∧ j' ∈ J)) :
    (subEmbedXYQ I J q).1 i' j' = 0 :=
  subEmbedMat_of_notMem q.1 hij

/-- Outside $I \times J$, the $q$-component of `subEmbedXYQ I J q` vanishes. -/
lemma subEmbedXYQ_snd_snd_of_notMem {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (q : XYQSpace I.card J.card) {i' : Fin m} {j' : Fin n} (hij : ¬ (i' ∈ I ∧ j' ∈ J)) :
    (subEmbedXYQ I J q).2.2 i' j' = 0 :=
  subEmbedMat_of_notMem q.2.2 hij

/-- The sub-instance coordinate embedding `subEmbedXYQ I J` is injective. -/
@[simp]
theorem subEmbedXYQ_injective {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Function.Injective (subEmbedXYQ I J) := by
  intro p q hpq
  refine Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
    (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_))
  · simpa using congrFun (congrFun (congrArg Prod.fst hpq) (I.orderEmbOfFin rfl i))
      (J.orderEmbOfFin rfl j)
  · simpa using congrFun (congrArg (fun z : XYQSpace m n ↦ z.2.1) hpq) (J.orderEmbOfFin rfl j)
  · simpa using congrFun (congrFun (congrArg (fun z : XYQSpace m n ↦ z.2.2) hpq)
      (I.orderEmbOfFin rfl i)) (J.orderEmbOfFin rfl j)

private lemma sum_fin_eq_sum_orderEmbOfFin {k : ℕ} {α : Type*} [LinearOrder α]
    (s : Finset α) (hs : s.card = k) (f : α → ℝ) :
    (∑ i : Fin k, f (s.orderEmbOfFin hs i)) = ∑ a ∈ s, f a := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
  rfl

private lemma mem_orderEmbOfFin_of_mem {k : ℕ} {α : Type*} [LinearOrder α]
    {s : Finset α} (hs : s.card = k) {a : α} (ha : a ∈ s) :
    ∃ i : Fin k, s.orderEmbOfFin hs i = a := by
  have hr : a ∈ Set.range (s.orderEmbOfFin hs) := by rwa [Finset.range_orderEmbOfFin]
  exact hr

/-- The restricted hull $\mathcal{C}(I, J)$ is the image under `subEmbedXYQ I J` of the
$|I| \times |J|$ sub-instance $\mathrm{conv}(\chi^L(c_J, d_{I, J}))$. -/
theorem restrictedHull_eq_image_subEmbedXYQ {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    restrictedHull c d I J =
      subEmbedXYQ I J '' convexHull ℝ
        (chiL (fun j ↦ c (J.orderEmbOfFin rfl j))
          (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j))) := by
  let cSub : Fin J.card → ℝ := fun j ↦ c (J.orderEmbOfFin rfl j)
  let dSub : Fin I.card → Fin J.card → ℝ :=
    fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)
  rw [restrictedHull_eq_convexHull_inter]
  refine Eq.trans ?_ ((subEmbedXYQ I J).toLinearMap.image_convexHull (chiL cSub dSub)).symm
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨hpL, hy0, hxq0⟩ ↦ ?_, fun ⟨q, hqL, hpq⟩ ↦ ?_⟩
  · let q : XYQSpace I.card J.card :=
      (fun i j ↦ p.1 (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j),
       fun j ↦ p.2.1 (J.orderEmbOfFin rfl j),
       fun i j ↦ p.2.2 (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j))
    have hqp : subEmbedXYQ I J q = p := by
      refine Prod.ext (funext fun i' ↦ funext fun j' ↦ ?_)
        (Prod.ext (funext fun j' ↦ ?_) (funext fun i' ↦ funext fun j' ↦ ?_))
      · by_cases hij : i' ∈ I ∧ j' ∈ J
        · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.1
          obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.2
          simp [q]
        · rw [subEmbedXYQ_fst_of_notMem q hij, (hxq0 i' j' hij).1]
      · by_cases hj' : j' ∈ J
        · obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hj'
          simp [q]
        · rw [subEmbedXYQ_snd_fst_of_notMem q hj', hy0 j' hj']
      · by_cases hij : i' ∈ I ∧ j' ∈ J
        · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.1
          obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.2
          simp [q]
        · rw [subEmbedXYQ_snd_snd_of_notMem q hij, (hxq0 i' j' hij).2]
    rw [mem_chiL_iff] at hpL
    rcases hpL with ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩
    refine ⟨q, ?_, hqp⟩
    rw [mem_chiL_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ hqy _ _,
      fun i j ↦ hxnn _ _, fun i j ↦ hqnn _ _, fun j ↦ hbin _⟩
    · dsimp [q, cSub]
      rw [sum_fin_eq_sum_orderEmbOfFin I rfl (fun i' ↦ p.1 i' (J.orderEmbOfFin rfl j)),
        Finset.sum_subset (Finset.subset_univ I) fun i' _ hi' ↦
          (hxq0 i' _ (fun h ↦ hi' h.1)).1]
      exact hcap (J.orderEmbOfFin rfl j)
    · dsimp [q, dSub]
      rw [sum_fin_eq_sum_orderEmbOfFin J rfl (fun j' ↦ p.1 (I.orderEmbOfFin rfl i) j'),
        sum_fin_eq_sum_orderEmbOfFin J rfl
          (fun j' ↦ d (I.orderEmbOfFin rfl i) j' * p.2.2 (I.orderEmbOfFin rfl i) j'),
        Finset.sum_subset (Finset.subset_univ J) fun j' _ hj' ↦
          (hxq0 _ j' (fun h ↦ hj' h.2)).1,
        Finset.sum_subset (Finset.subset_univ J) fun j' _ hj' ↦ by
          rw [(hxq0 _ j' (fun h ↦ hj' h.2)).2, mul_zero]]
      exact hdmd (I.orderEmbOfFin rfl i)
    · dsimp [q]
      rw [sum_fin_eq_sum_orderEmbOfFin J rfl (fun j' ↦ p.2.2 (I.orderEmbOfFin rfl i) j'),
        Finset.sum_subset (Finset.subset_univ J) fun j' _ hj' ↦
          (hxq0 _ j' (fun h ↦ hj' h.2)).2]
      exact hq1 (I.orderEmbOfFin rfl i)
  · subst hpq
    rw [mem_chiL_iff] at hqL
    rcases hqL with ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩
    refine ⟨?_, fun j' hj' ↦ subEmbedXYQ_snd_fst_of_notMem q hj',
      fun i' j' hij ↦ ⟨subEmbedXYQ_fst_of_notMem q hij, subEmbedXYQ_snd_snd_of_notMem q hij⟩⟩
    rw [mem_chiL_iff]
    refine ⟨fun j' ↦ ?_, fun i' ↦ ?_, fun i' ↦ ?_, fun i' j' ↦ ?_,
      fun i' j' ↦ ?_, fun i' j' ↦ ?_, fun j' ↦ ?_⟩
    · by_cases hj' : j' ∈ J
      · obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hj'
        have hsum_eq : (∑ i' : Fin m, (subEmbedXYQ I J q).1 i' (J.orderEmbOfFin rfl j)) =
            ∑ i : Fin I.card, q.1 i j := by
          rw [← Finset.sum_subset (Finset.subset_univ I) (fun i' _ hi' ↦
            subEmbedXYQ_fst_of_notMem q (fun h ↦ hi' h.1)),
            ← sum_fin_eq_sum_orderEmbOfFin I rfl]
          exact Finset.sum_congr rfl fun i _ ↦ subEmbedXYQ_fst_orderEmbOfFin I J q i j
        rw [hsum_eq, subEmbedXYQ_snd_fst_orderEmbOfFin]; exact hcap j
      · rw [Finset.sum_eq_zero fun i' _ ↦ subEmbedXYQ_fst_of_notMem q (fun h ↦ hj' h.2),
          subEmbedXYQ_snd_fst_of_notMem q hj', mul_zero]
    · by_cases hi' : i' ∈ I
      · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hi'
        have h1 : (∑ j' : Fin n, (subEmbedXYQ I J q).1 (I.orderEmbOfFin rfl i) j') =
            ∑ j : Fin J.card, q.1 i j := by
          rw [← Finset.sum_subset (Finset.subset_univ J) (fun j' _ hj' ↦
            subEmbedXYQ_fst_of_notMem q (fun h ↦ hj' h.2)),
            ← sum_fin_eq_sum_orderEmbOfFin J rfl]
          exact Finset.sum_congr rfl fun j _ ↦ subEmbedXYQ_fst_orderEmbOfFin I J q i j
        have h2 : (∑ j' : Fin n, d (I.orderEmbOfFin rfl i) j' *
              (subEmbedXYQ I J q).2.2 (I.orderEmbOfFin rfl i) j') =
            ∑ j : Fin J.card, dSub i j * q.2.2 i j := by
          rw [← Finset.sum_subset (Finset.subset_univ J) (fun j' _ hj' ↦ by
            rw [subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hj' h.2), mul_zero]),
            ← sum_fin_eq_sum_orderEmbOfFin J rfl]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [subEmbedXYQ_snd_snd_orderEmbOfFin]
        rw [h1, h2]; exact hdmd i
      · rw [Finset.sum_eq_zero fun j' _ ↦ subEmbedXYQ_fst_of_notMem q (fun h ↦ hi' h.1),
          Finset.sum_eq_zero fun j' _ ↦ by
            rw [subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hi' h.1), mul_zero]]
    · by_cases hi' : i' ∈ I
      · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hi'
        have h1 : (∑ j' : Fin n, (subEmbedXYQ I J q).2.2 (I.orderEmbOfFin rfl i) j') =
            ∑ j : Fin J.card, q.2.2 i j := by
          rw [← Finset.sum_subset (Finset.subset_univ J) (fun j' _ hj' ↦
            subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hj' h.2)),
            ← sum_fin_eq_sum_orderEmbOfFin J rfl]
          exact Finset.sum_congr rfl fun j _ ↦ subEmbedXYQ_snd_snd_orderEmbOfFin I J q i j
        rw [h1]; exact hq1 i
      · rw [Finset.sum_eq_zero fun j' _ ↦ subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hi' h.1)]
        norm_num
    · by_cases hj' : j' ∈ J
      · obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hj'
        rw [subEmbedXYQ_snd_fst_orderEmbOfFin]
        by_cases hi' : i' ∈ I
        · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hi'
          rw [subEmbedXYQ_snd_snd_orderEmbOfFin]; exact hqy i j
        · rw [subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hi' h.1)]; exact hbin.nonneg j
      · rw [subEmbedXYQ_snd_snd_of_notMem q (fun h ↦ hj' h.2),
          subEmbedXYQ_snd_fst_of_notMem q hj']
    · by_cases hij : i' ∈ I ∧ j' ∈ J
      · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.1
        obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.2
        rw [subEmbedXYQ_fst_orderEmbOfFin]; exact hxnn i j
      · rw [subEmbedXYQ_fst_of_notMem q hij]
    · by_cases hij : i' ∈ I ∧ j' ∈ J
      · obtain ⟨i, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.1
        obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hij.2
        rw [subEmbedXYQ_snd_snd_orderEmbOfFin]; exact hqnn i j
      · rw [subEmbedXYQ_snd_snd_of_notMem q hij]
    · by_cases hj' : j' ∈ J
      · obtain ⟨j, rfl⟩ := mem_orderEmbOfFin_of_mem rfl hj'
        rw [subEmbedXYQ_snd_fst_orderEmbOfFin]; exact hbin j
      · rw [subEmbedXYQ_snd_fst_of_notMem q hj']; exact Or.inl rfl

private lemma affineDim_image_of_injective {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (f : E₁ →ₗ[ℝ] E₂) (hf : Function.Injective f) (S : Set E₁) :
    Convex.affineDim (f '' S) = Convex.affineDim S := by
  have hspan : vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, vsub_mem_vectorSpan ℝ ha hb, map_sub f a b⟩
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change f (a - b) ∈ vectorSpan ℝ (f '' S)
      rw [map_sub]; exact vsub_mem_vectorSpan ℝ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [Convex.affineDim_def, Convex.affineDim_def, hspan]
  let W := vectorSpan ℝ S
  have hinjW : Function.Injective (f.domRestrict W) := fun a b hab ↦ Subtype.ext (hf hab)
  have hrangeW : LinearMap.range (f.domRestrict W) = W.map f := by ext y; simp
  rw [← hrangeW]
  exact (LinearEquiv.ofInjective (f.domRestrict W) hinjW).finrank_eq.symm

/-- When all capacities $c_j > 0$ and demands $d_{ij} > 0$, the restricted hull $\mathcal{C}(I, J)$
has affine dimension $(2 |I| + 1) |J|$. -/
theorem affineDim_restrictedHull {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hc : ∀ j, 0 < c j) (hd : ∀ i j, 0 < d i j)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Convex.affineDim (restrictedHull c d I J) = (2 * I.card + 1) * J.card := by
  rw [restrictedHull_eq_image_subEmbedXYQ,
    show (subEmbedXYQ I J : XYQSpace I.card J.card → XYQSpace m n) =
      (subEmbedXYQ I J).toLinearMap from rfl,
    affineDim_image_of_injective _ (subEmbedXYQ_injective I J)]
  exact affineDim_convexHull_chiL (fun j ↦ hc _) (fun i j ↦ hd _ _)

private lemma isFacetDefiningInequality_image_iff_of_injective {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    (f : E₁ →L[ℝ] E₂) (hf : Function.Injective f) (P : Set E₁)
    (L : StrongDual ℝ E₂) (γ : ℝ) :
    IsFacetDefiningInequality (f '' P) L γ ↔ IsFacetDefiningInequality P (L.comp f) γ := by
  have hval_iff : IsValidInequality (f '' P) L γ ↔ IsValidInequality P (L.comp f) γ := by
    rw [isValidInequality_iff, isValidInequality_iff, Set.forall_mem_image]; rfl
  have hF_eq : {z ∈ f '' P | L z = γ} = f '' {q ∈ P | (L.comp f) q = γ} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨⟨q, hqP, rfl⟩, hLq⟩; exact ⟨q, ⟨hqP, hLq⟩, rfl⟩
    · rintro ⟨q, ⟨hqP, hLq⟩, rfl⟩; exact ⟨⟨q, hqP, rfl⟩, hLq⟩
  rw [isFacetDefiningInequality_iff, isFacetDefiningInequality_iff]
  refine ⟨fun ⟨hval, _, hne, hne_self, hdim⟩ ↦ ?_, fun ⟨hval, _, hne, hne_self, hdim⟩ ↦ ?_⟩
  · have hval' := hval_iff.mp hval
    rw [hF_eq] at hne hne_self hdim
    rw [show (f : E₁ → E₂) = f.toLinearMap from rfl,
      affineDim_image_of_injective f.toLinearMap hf,
      affineDim_image_of_injective f.toLinearMap hf] at hdim
    obtain ⟨_, q₀, hq₀, rfl⟩ := hne
    exact ⟨hval', isFace_activeHyperplane hval', ⟨q₀, hq₀⟩,
      fun heq ↦ hne_self (by rw [heq]), hdim⟩
  · have hval' := hval_iff.mpr hval
    refine ⟨hval', isFace_activeHyperplane hval', ?_, ?_, ?_⟩
    · rw [hF_eq]; exact hne.image f
    · rw [hF_eq]; exact fun heq ↦ hne_self (hf.image_injective heq)
    · rw [hF_eq, show (f : E₁ → E₂) = f.toLinearMap from rfl,
        affineDim_image_of_injective f.toLinearMap hf,
        affineDim_image_of_injective f.toLinearMap hf]
      exact hdim

/-- Equivalence of valid inequalities on $\mathcal{C}(I, J)$ and pulled-back valid inequalities on
the $|I| \times |J|$ sub-instance $\mathrm{conv}(\chi^L(c_J, d_{I, J}))$. -/
theorem isValidInequality_restrictedHull_iff_subInstance {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (L : StrongDual ℝ (XYQSpace m n)) (γ : ℝ) :
    IsValidInequality (restrictedHull c d I J) L γ ↔
      IsValidInequality
        (convexHull ℝ (chiL (fun j ↦ c (J.orderEmbOfFin rfl j))
          (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j))))
        (L.comp (subEmbedXYQ I J)) γ := by
  rw [restrictedHull_eq_image_subEmbedXYQ, isValidInequality_iff, isValidInequality_iff,
    Set.forall_mem_image]
  rfl

/-- An inequality $L(z) \le \gamma$ on `XYQSpace m n` is facet-defining for $\mathcal{C}(I, J)$
if and only if its pullback $L \circ \mathrm{subEmbedXYQ}(I, J) \le \gamma$ is facet-defining for
the $|I| \times |J|$ sub-instance $\mathrm{conv}(\chi^L(c_J, d_{I, J}))$. -/
theorem isFacetDefiningInequality_restrictedHull_iff_subInstance {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (L : StrongDual ℝ (XYQSpace m n)) (γ : ℝ) :
    IsFacetDefiningInequality (restrictedHull c d I J) L γ ↔
      IsFacetDefiningInequality
        (convexHull ℝ (chiL (fun j ↦ c (J.orderEmbOfFin rfl j))
          (fun i j ↦ d (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j))))
        (L.comp (subEmbedXYQ I J)) γ := by
  rw [restrictedHull_eq_image_subEmbedXYQ]
  exact isFacetDefiningInequality_image_iff_of_injective (subEmbedXYQ I J)
    (subEmbedXYQ_injective I J) _ L γ

/-! ### Sub-supported lifted linear functional -/

private lemma sum_ite_mem_prod {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n))
    (w M : Fin m → Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, (if i ∈ I ∧ j ∈ J then w i j else 0) * M i j) =
      ∑ i ∈ I, ∑ j ∈ J, w i j * M i j := by
  have h1 : ∀ (i : Fin m) (j : Fin n),
      (if i ∈ I ∧ j ∈ J then w i j else 0) * M i j =
        if i ∈ I then (if j ∈ J then w i j * M i j else 0) else 0 := fun i j ↦ by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]
  simp_rw [h1]
  have h2 : ∀ i : Fin m,
      (∑ j : Fin n, if i ∈ I then (if j ∈ J then w i j * M i j else 0) else 0) =
        if i ∈ I then ∑ j ∈ J, w i j * M i j else 0 := fun i ↦ by
    by_cases hi : i ∈ I
    · simp [hi, Finset.sum_ite_mem]
    · simp [hi]
  simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]

/-- Sub-supported lifted continuous linear functional
$p \mapsto \sum_{j \in J} \alpha_j y_j + \sum_{i \in I} \sum_{j \in J} (x_{ij} + \beta_{ij} q_{ij})$
on `XYQSpace m n`. -/
noncomputable def liftedSubFunctional {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (α : Fin n → ℝ) (β : Fin m → Fin n → ℝ) : StrongDual ℝ (XYQSpace m n) :=
  xyqLinearFunctional
    (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0)
    (fun j ↦ if j ∈ J then α j else 0)
    (fun i j ↦ if i ∈ I ∧ j ∈ J then β i j else 0)

/-- Definitional unfolding of `liftedSubFunctional`. -/
lemma liftedSubFunctional_def {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (α : Fin n → ℝ) (β : Fin m → Fin n → ℝ) :
    liftedSubFunctional I J α β =
      xyqLinearFunctional
        (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0)
        (fun j ↦ if j ∈ J then α j else 0)
        (fun i j ↦ if i ∈ I ∧ j ∈ J then β i j else 0) := rfl

/-- Evaluation of `liftedSubFunctional` as the sum over $J$ and $I \times J$. -/
@[simp, grind =]
theorem liftedSubFunctional_apply {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (α : Fin n → ℝ) (β : Fin m → Fin n → ℝ) (p : XYQSpace m n) :
    liftedSubFunctional I J α β p =
      (∑ j ∈ J, α j * p.2.1 j) + ∑ i ∈ I, ∑ j ∈ J, (p.1 i j + β i j * p.2.2 i j) := by
  rw [liftedSubFunctional_def, xyqLinearFunctional_apply,
    sum_ite_mem_prod I J (fun _ _ ↦ 1) p.1, sum_ite_mem_prod I J β p.2.2]
  have hy : (∑ j : Fin n, (if j ∈ J then α j else 0) * p.2.1 j) = ∑ j ∈ J, α j * p.2.1 j := by
    have h1 : ∀ j : Fin n, (if j ∈ J then α j else 0) * p.2.1 j =
        if j ∈ J then α j * p.2.1 j else 0 := fun j ↦ by split_ifs <;> ring
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hy]
  have hxq : (∑ i ∈ I, ∑ j ∈ J, (1 : ℝ) * p.1 i j) + (∑ i ∈ I, ∑ j ∈ J, β i j * p.2.2 i j) =
      ∑ i ∈ I, ∑ j ∈ J, (p.1 i j + β i j * p.2.2 i j) := by
    simp_rw [one_mul, ← Finset.sum_add_distrib]
  linarith

/-- Pulling back `liftedSubFunctional I J α β` along `subEmbedXYQ I J` yields the full-support
functional `liftedSubFunctional univ univ` on the $|I| \times |J|$ sub-instance. -/
theorem liftedSubFunctional_comp_subEmbedXYQ {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n))
    (α : Fin n → ℝ) (β : Fin m → Fin n → ℝ) :
    (liftedSubFunctional I J α β).comp (subEmbedXYQ I J) =
      liftedSubFunctional Finset.univ Finset.univ
        (fun j ↦ α (J.orderEmbOfFin rfl j))
        (fun i j ↦ β (I.orderEmbOfFin rfl i) (J.orderEmbOfFin rfl j)) := by
  apply ContinuousLinearMap.ext
  intro q
  simp only [ContinuousLinearMap.comp_apply, liftedSubFunctional_apply]
  congr 1
  · rw [← sum_fin_eq_sum_orderEmbOfFin J rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [subEmbedXYQ_snd_fst_orderEmbOfFin]
  · rw [← sum_fin_eq_sum_orderEmbOfFin I rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sum_fin_eq_sum_orderEmbOfFin J rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [subEmbedXYQ_fst_orderEmbOfFin, subEmbedXYQ_snd_snd_orderEmbOfFin]

/-- When $\beta = 0$, `liftedSubFunctional I J α 0` factors through `projXY m n`. -/
theorem liftedSubFunctional_zero_eq_comp_projXY {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) (α : Fin n → ℝ) :
    liftedSubFunctional I J α 0 =
      (xyLinearFunctional (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0)
        (fun j ↦ if j ∈ J then α j else 0)).comp (projXY m n) := by
  rw [liftedSubFunctional_def]
  convert xyqLinearFunctional_zero_eq_comp_projXY
    (fun i j ↦ if i ∈ I ∧ j ∈ J then 1 else 0) (fun j ↦ if j ∈ J then α j else 0) using 2
  ext i j; simp

/-! ### Facet extension from `restrictedHull` to `convexHull ℝ (chiL c d)` -/

private lemma false_of_forall_chiL_linear_zero {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (φ : Module.Dual ℝ (XYQSpace m n)) (hφ_ne : φ ≠ 0)
    (hzero : ∀ p ∈ convexHull ℝ (chiL c d), φ p = 0) : False := by
  have hspan_le : vectorSpan ℝ (convexHull ℝ (chiL c d)) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change φ (a - b) = 0
    rw [map_sub, hzero a ha, hzero b hb, sub_zero]
  have hle : Convex.affineDim (convexHull ℝ (chiL c d)) ≤ Module.finrank ℝ (LinearMap.ker φ) :=
    Submodule.finrank_mono hspan_le
  have hker : Module.finrank ℝ (LinearMap.ker φ) + 1 = (2 * m + 1) * n := by
    rw [← finrank_xyqSpace m n]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
  omega

private lemma c_nonneg_of_affineDim_convexHull_chiL {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n) (j : Fin n) :
    0 ≤ c j := by
  by_contra hlt; push Not at hlt
  have hy0_chiL : ∀ p ∈ chiL c d, p.2.1 j = 0 := fun p hp ↦ by
    rw [mem_chiL_iff] at hp
    rcases hp.2.2.2.2.2.2 j with h0 | h1
    · exact h0
    · exfalso
      have hcap := hp.1 j
      have hnn : 0 ≤ ∑ i : Fin m, p.1 i j := Finset.sum_nonneg fun i _ ↦ hp.2.2.2.2.1 i j
      rw [h1, mul_one] at hcap; linarith
  let φ : Module.Dual ℝ (XYQSpace m n) :=
    { toFun := fun z ↦ z.2.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hev : φ (singleY j 1) = 0 := LinearMap.congr_fun h0 (singleY j 1)
    simp [φ, singleY] at hev
  exact false_of_forall_chiL_linear_zero hdim φ hφ_ne fun p hp ↦
    le_antisymm (convexHull_min (fun z hz ↦ (hy0_chiL z hz).le)
      ((convex_Iic 0).linear_preimage φ) hp) (y_mem_Icc_of_mem_convexHull_chiL hp j).1

private lemma c_pos_of_affineDim_convexHull_chiL {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (i₀ : Fin m) (j : Fin n) :
    0 < c j := by
  by_contra hle; push Not at hle
  have hx0_chiL : ∀ p ∈ chiL c d, p.1 i₀ j = 0 := fun p hp ↦ by
    rw [mem_chiL_iff] at hp
    have hcy : c j * p.2.1 j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hp.2.2.2.2.2.2.nonneg j)
    have hsingle : p.1 i₀ j ≤ ∑ i : Fin m, p.1 i j :=
      Finset.single_le_sum (fun i _ ↦ hp.2.2.2.2.1 i j) (Finset.mem_univ i₀)
    exact le_antisymm (hsingle.trans ((hp.1 j).trans hcy)) (hp.2.2.2.2.1 i₀ j)
  let ψ : Module.Dual ℝ (XYQSpace m n) :=
    { toFun := fun z ↦ z.1 i₀ j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have hev : ψ (mkDelta i₀ j 1 0 0) = 0 := LinearMap.congr_fun h0 (mkDelta i₀ j 1 0 0)
    simp [ψ, mkDelta, matSingle_apply] at hev
  exact false_of_forall_chiL_linear_zero hdim ψ hψ_ne fun p hp ↦
    le_antisymm (convexHull_min (fun z hz ↦ (hx0_chiL z hz).le)
      ((convex_Iic 0).linear_preimage ψ) hp) (x_nonneg_of_mem_convexHull_chiL hp i₀ j)

private lemma nonempty_of_isFacet_restrictedHull {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} {F : Set (XYQSpace m n)}
    (hfacet : Convex.IsFacet (restrictedHull c d I J) F) :
    J.Nonempty := by
  by_contra hJ
  rw [Finset.not_nonempty_iff_eq_empty] at hJ; subst hJ
  have hzero : restrictedHull c d I ∅ = {0} := by
    refine Subset.antisymm (fun p hp ↦ ?_)
      (Set.singleton_subset_iff.mpr (zero_mem_restrictedHull c d I ∅))
    rw [mem_restrictedHull_iff] at hp
    refine Prod.ext (funext fun i ↦ funext fun j ↦ (hp.2.2 i j (by simp)).1)
      (Prod.ext (funext fun j ↦ hp.2.1 j (by simp))
        (funext fun i ↦ funext fun j ↦ (hp.2.2 i j (by simp)).2))
  have hdim_eq := hfacet.2.2.2
  rw [hzero, Convex.affineDim_singleton] at hdim_eq
  omega

private lemma liftedSubFunctional_eq_zero_of_ext {m n : ℕ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    (α : Fin n → ℝ) (β : Fin m → Fin n → ℝ) {δ : XYQSpace m n}
    (hy : ∀ j ∈ J, δ.2.1 j = 0)
    (hxq : ∀ i ∈ I, ∀ j ∈ J, δ.1 i j = 0 ∧ δ.2.2 i j = 0) :
    liftedSubFunctional I J α β δ = 0 := by
  rw [liftedSubFunctional_apply,
    Finset.sum_eq_zero fun j hj ↦ by rw [hy j hj, mul_zero],
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [(hxq i hi j hj).1, (hxq i hi j hj).2, mul_zero, add_zero],
    add_zero]

private lemma perturbation_V1a_mem_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} {b : XYQSpace m n}
    (hbL : b ∈ chiL c d) (hbR : b ∈ restrictedHull c d I J)
    {j : Fin n} (hj : j ∉ J) (hcj : 0 ≤ c j) :
    b + singleY j 1 ∈ chiL c d := by
  rw [mem_restrictedHull_iff] at hbR
  rw [mem_chiL_iff] at hbL ⊢
  rcases hbL with ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩
  refine ⟨fun j' ↦ ?_, fun i' ↦ by simpa [singleY] using hdmd i',
    fun i' ↦ by simpa [singleY] using hq1 i', fun i' j' ↦ ?_,
    fun i' j' ↦ by simpa [singleY] using hxnn i' j',
    fun i' j' ↦ by simpa [singleY] using hqnn i' j', fun j' ↦ ?_⟩
  · by_cases hjj' : j' = j
    · subst hjj'
      have hx0 : ∀ i', b.1 i' j' = 0 := fun i' ↦ (hbR.2.2 i' j' (fun h ↦ hj h.2)).1
      simp [singleY, hx0, hbR.2.1 j' hj, hcj]
    · simpa [singleY, Pi.single_eq_of_ne hjj'] using hcap j'
  · by_cases hjj' : j' = j
    · subst hjj'
      simp [singleY, (hbR.2.2 i' j' (fun h ↦ hj h.2)).2, hbR.2.1 j' hj]
    · simpa [singleY, Pi.single_eq_of_ne hjj'] using hqy i' j'
  · by_cases hjj' : j' = j
    · subst hjj'; simp [singleY, hbR.2.1 j' hj]
    · simpa [singleY, Pi.single_eq_of_ne hjj'] using hbin j'

private lemma perturbation_mkDelta_notMem_J_mem_chiL {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} {b : XYQSpace m n}
    (hbL : b ∈ chiL c d) (hbR : b ∈ restrictedHull c d I J)
    {i : Fin m} {j : Fin n} (hj : j ∉ J)
    {sq sx : ℝ} (hsq_nn : 0 ≤ sq) (hsq_le1 : sq ≤ 1)
    (hsq_sum : (∑ j' : Fin n, b.2.2 i j') + sq ≤ 1)
    (hsx_nn : 0 ≤ sx) (hsx_c : sx ≤ c j) (hsx_d : sx ≤ d i j * sq) :
    b + mkDelta i j sx sq (Pi.single j 1) ∈ chiL c d := by
  rw [mem_restrictedHull_iff] at hbR
  rw [mem_chiL_iff] at hbL ⊢
  rcases hbL with ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩
  refine ⟨fun j' ↦ ?_, fun i' ↦ ?_, fun i' ↦ ?_, fun i' j' ↦ ?_,
    fun i' j' ↦ ?_, fun i' j' ↦ ?_, fun j' ↦ ?_⟩
  · change (∑ i', (b.1 i' j' + matSingle i j sx i' j')) ≤
      c j' * (b.2.1 j' + (Pi.single j 1 : Fin n → ℝ) j')
    rw [Finset.sum_add_distrib, sum_col_matSingle]
    by_cases hjj' : j' = j
    · subst hjj'
      have hx0 : (∑ i' : Fin m, b.1 i' j') = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ (hbR.2.2 i' j' (fun h ↦ hj h.2)).1
      rw [hx0, hbR.2.1 j' hj]; simpa using hsx_c
    · rw [Pi.single_eq_of_ne hjj']; simpa [hjj'] using hcap j'
  · change (∑ j', (b.1 i' j' + matSingle i j sx i' j')) ≤
      ∑ j', d i' j' * (b.2.2 i' j' + matSingle i j sq i' j')
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_row_matSingle, sum_row_mul_matSingle]
    by_cases hii' : i' = i
    · subst hii'; simp only [↓reduceIte]; linarith [hdmd i']
    · simp [hii', hdmd i']
  · change (∑ j', (b.2.2 i' j' + matSingle i j sq i' j')) ≤ 1
    rw [Finset.sum_add_distrib, sum_row_matSingle]
    by_cases hii' : i' = i
    · subst hii'; simpa using hsq_sum
    · simp [hii', hq1 i']
  · change b.2.2 i' j' + matSingle i j sq i' j' ≤ b.2.1 j' + (Pi.single j 1 : Fin n → ℝ) j'
    rw [matSingle_apply]
    by_cases hjj' : j' = j
    · subst hjj'
      rw [(hbR.2.2 i' j' (fun h ↦ hj h.2)).2, hbR.2.1 j' hj, Pi.single_eq_same]
      split_ifs <;> linarith
    · rw [Pi.single_eq_of_ne hjj']; split_ifs with h
      · exact False.elim (hjj' h.2)
      · simpa using hqy i' j'
  · change 0 ≤ b.1 i' j' + matSingle i j sx i' j'
    rw [matSingle_apply]; split_ifs <;> linarith [hxnn i' j']
  · change 0 ≤ b.2.2 i' j' + matSingle i j sq i' j'
    rw [matSingle_apply]; split_ifs <;> linarith [hqnn i' j']
  · change b.2.1 j' + (Pi.single j 1 : Fin n → ℝ) j' = 0 ∨
      b.2.1 j' + (Pi.single j 1 : Fin n → ℝ) j' = 1
    by_cases hjj' : j' = j
    · subst hjj'; simp [hbR.2.1 j' hj]
    · rw [Pi.single_eq_of_ne hjj', add_zero]; exact hbin j'

private lemma perturbation_V2_mem_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} {b : XYQSpace m n}
    (hbL : b ∈ chiL c d) (hbR : b ∈ restrictedHull c d I J)
    {i : Fin m} {j : Fin n} (hi : i ∉ I) (hy1 : b.2.1 j = 1)
    {sx : ℝ} (hsx_nn : 0 ≤ sx) (hsx_c : (∑ i' : Fin m, b.1 i' j) + sx ≤ c j)
    (hsx_d : sx ≤ d i j) :
    b + mkDelta i j sx 1 0 ∈ chiL c d := by
  rw [mem_restrictedHull_iff] at hbR
  rw [mem_chiL_iff] at hbL ⊢
  rcases hbL with ⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hbin⟩
  refine ⟨fun j' ↦ ?_, fun i' ↦ ?_, fun i' ↦ ?_, fun i' j' ↦ ?_,
    fun i' j' ↦ ?_, fun i' j' ↦ ?_, fun j' ↦ by simpa [mkDelta] using hbin j'⟩
  · change (∑ i', (b.1 i' j' + matSingle i j sx i' j')) ≤ c j' * (b.2.1 j' + 0)
    rw [Finset.sum_add_distrib, sum_col_matSingle, add_zero]
    by_cases hjj' : j' = j
    · subst hjj'; simpa [hy1] using hsx_c
    · simp [hjj', hcap j']
  · change (∑ j', (b.1 i' j' + matSingle i j sx i' j')) ≤
      ∑ j', d i' j' * (b.2.2 i' j' + matSingle i j 1 i' j')
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_row_matSingle, sum_row_mul_matSingle]
    by_cases hii' : i' = i
    · subst hii'
      have hx0 : (∑ j' : Fin n, b.1 i' j') = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ (hbR.2.2 i' j' (fun h ↦ hi h.1)).1
      have hq0 : (∑ j' : Fin n, d i' j' * b.2.2 i' j') = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by rw [(hbR.2.2 i' j' (fun h ↦ hi h.1)).2, mul_zero]
      simp [hx0, hq0, hsx_d]
    · simp [hii', hdmd i']
  · change (∑ j', (b.2.2 i' j' + matSingle i j 1 i' j')) ≤ 1
    rw [Finset.sum_add_distrib, sum_row_matSingle]
    by_cases hii' : i' = i
    · subst hii'
      have hq0 : (∑ j' : Fin n, b.2.2 i' j') = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ (hbR.2.2 i' j' (fun h ↦ hi h.1)).2
      simp [hq0]
    · simp [hii', hq1 i']
  · change b.2.2 i' j' + matSingle i j 1 i' j' ≤ b.2.1 j' + 0
    rw [matSingle_apply, add_zero]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [(hbR.2.2 i' j' (fun h ↦ hi h.1)).2, zero_add, hy1]
    · simpa using hqy i' j'
  · change 0 ≤ b.1 i' j' + matSingle i j sx i' j'
    rw [matSingle_apply]; split_ifs <;> linarith [hxnn i' j']
  · change 0 ≤ b.2.2 i' j' + matSingle i j 1 i' j'
    rw [matSingle_apply]; split_ifs <;> linarith [hqnn i' j']

private abbrev ExtCoord {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) : Type :=
  ↥(Jᶜ) ⊕ ↥((I ×ˢ J)ᶜ) ⊕ ↥((I ×ˢ J)ᶜ)

private lemma not_mem_prod_of_mem_compl {m n : ℕ} {I : Finset (Fin m)} {J : Finset (Fin n)}
    (p : ↥((I ×ˢ J)ᶜ)) : ¬ (p.1.1 ∈ I ∧ p.1.2 ∈ J) :=
  fun h ↦ (Finset.mem_compl.mp p.2) (Finset.mem_product.mpr h)

private lemma card_int_add_card_extCoord {m n : ℕ} (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (2 * I.card + 1) * J.card + Fintype.card (ExtCoord I J) = (2 * m + 1) * n := by
  have hI : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
  have hJ : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
  have hIJ : I.card * J.card ≤ m * n := Nat.mul_le_mul hI hJ
  have hcard : Fintype.card (ExtCoord I J) =
      (n - J.card) + ((m * n - I.card * J.card) + (m * n - I.card * J.card)) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
      Finset.card_compl, Finset.card_compl, Finset.card_product, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rw [hcard, show (2 * I.card + 1) * J.card = 2 * (I.card * J.card) + J.card by ring,
    show (2 * m + 1) * n = 2 * (m * n) + n by ring]
  omega

/-- Facet extension: if $\mathrm{conv}(\chi^L)$ has full dimension $(2m + 1) n$, all demands
$d_{ij} > 0$, a sub-supported inequality $\mathrm{liftedSubFunctional}(I, J, \alpha, \beta)(p) \le
\gamma$ is facet-defining for $\mathcal{C}(I, J)$ and valid for $\mathrm{conv}(\chi^L)$, and there
exist $(2 |I| + 1) |J|$ affinely independent points in the active facet of $\mathcal{C}(I, J)$
with binary $y_J$ coordinates, strict capacity slack for each $j \in J$, and strict $q$-simplex
slack for each $i \in I$, then the inequality is facet-defining for $\mathrm{conv}(\chi^L)$. -/
theorem isFacetDefiningInequality_convexHull_chiL_of_restrictedHull {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    {α : Fin n → ℝ} {β : Fin m → Fin n → ℝ} {γ : ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (hd : ∀ i j, 0 < d i j)
    (hfacet_sub : IsFacetDefiningInequality (restrictedHull c d I J)
      (liftedSubFunctional I J α β) γ)
    (hvalid : IsValidInequality (convexHull ℝ (chiL c d))
      (liftedSubFunctional I J α β) γ)
    (hV : ∃ v : Fin ((2 * I.card + 1) * J.card) → XYQSpace m n,
      AffineIndependent ℝ v ∧
      (∀ k, v k ∈ restrictedHull c d I J ∧ liftedSubFunctional I J α β (v k) = γ) ∧
      (∀ k, ∀ j ∈ J, (v k).2.1 j = 0 ∨ (v k).2.1 j = 1) ∧
      (∀ j ∈ J, ∃ k, (v k).2.1 j = 1 ∧ ∑ i ∈ I, (v k).1 i j < c j) ∧
      (∀ i ∈ I, ∃ k, ∑ j ∈ J, (v k).2.2 i j < 1)) :
    IsFacetDefiningInequality (convexHull ℝ (chiL c d))
      (liftedSubFunctional I J α β) γ := by
  classical
  obtain ⟨v, hv_ind, hv_mem, hv_bin, hv_cap, hv_q⟩ := hV
  have hJ_pos : 0 < J.card := Finset.card_pos.mpr (nonempty_of_isFacet_restrictedHull hfacet_sub.2)
  have hd_int_pos : 0 < (2 * I.card + 1) * J.card := Nat.mul_pos (by omega) hJ_pos
  have hd_full_ge : 1 ≤ (2 * m + 1) * n :=
    Nat.mul_pos (by omega)
      (lt_of_lt_of_le hJ_pos ((Finset.card_le_univ J).trans_eq (Fintype.card_fin n)))
  have hstrict : ∃ z₀ ∈ convexHull ℝ (chiL c d), liftedSubFunctional I J α β z₀ < γ := by
    obtain ⟨hval_sub, _, _, hF_ne, _⟩ := hfacet_sub
    have hex : ∃ z₀ ∈ restrictedHull c d I J, liftedSubFunctional I J α β z₀ ≠ γ := by
      by_contra hall; push Not at hall
      exact hF_ne (Set.Subset.antisymm (fun _ hz ↦ hz.1) fun z hz ↦ ⟨hz, hall z hz⟩)
    obtain ⟨z₀, hz₀R, hz₀ne⟩ := hex
    exact ⟨z₀, restrictedHull_subset_convexHull_chiL c d I J hz₀R,
      lt_of_le_of_ne (hval_sub z₀ hz₀R) hz₀ne⟩
  have hv_chiL : ∀ k, v k ∈ chiL c d := fun k ↦ by
    have hR := (hv_mem k).1; rw [mem_restrictedHull_iff] at hR
    refine mem_chiL_of_mem_convexHull_chiL_of_isBinaryVec hR.1 fun j ↦ ?_
    by_cases hj : j ∈ J
    · exact hv_bin k j hj
    · exact Or.inl (hR.2.1 j hj)
  let k₀ : Fin ((2 * I.card + 1) * J.card) := ⟨0, hd_int_pos⟩
  let basePt : ↥((I ×ˢ J)ᶜ) → XYQSpace m n := fun p ↦
    if hi : p.1.1 ∈ I then v (hv_q p.1.1 hi).choose
    else if hj : p.1.2 ∈ J then v (hv_cap p.1.2 hj).choose
    else v k₀
  let qStep : ↥((I ×ˢ J)ᶜ) → ℝ := fun p ↦
    if hi : p.1.1 ∈ I then (1 - ∑ j' : Fin n, (v (hv_q p.1.1 hi).choose).2.2 p.1.1 j') / 2 else 1
  let xStep : ↥((I ×ˢ J)ᶜ) → ℝ := fun p ↦
    if p.1.1 ∈ I then min (c p.1.2) (d p.1.1 p.1.2 * qStep p) / 2
    else if hj : p.1.2 ∈ J then
      min (c p.1.2 - ∑ i' : Fin m, (v (hv_cap p.1.2 hj).choose).1 i' p.1.2) (d p.1.1 p.1.2) / 2
    else min (c p.1.2) (d p.1.1 p.1.2) / 2
  let yPart : ↥((I ×ˢ J)ᶜ) → Fin n → ℝ := fun p ↦
    if p.1.2 ∈ J then 0 else Pi.single p.1.2 1
  have hbase_mem : ∀ p : ↥((I ×ˢ J)ᶜ),
      basePt p ∈ chiL c d ∧ basePt p ∈ restrictedHull c d I J ∧
        liftedSubFunctional I J α β (basePt p) = γ := fun p ↦ by
    dsimp [basePt]; split_ifs <;> exact ⟨hv_chiL _, (hv_mem _).1, (hv_mem _).2⟩
  have hqStep_pos : ∀ p : ↥((I ×ˢ J)ᶜ), 0 < qStep p := fun p ↦ by
    dsimp [qStep]; split_ifs with hi
    · set kp := (hv_q p.1.1 hi).choose
      have hspec : ∑ j ∈ J, (v kp).2.2 p.1.1 j < 1 := (hv_q p.1.1 hi).choose_spec
      have hR := (hv_mem kp).1; rw [mem_restrictedHull_iff] at hR
      have hsum_eq : (∑ j' : Fin n, (v kp).2.2 p.1.1 j') = ∑ j ∈ J, (v kp).2.2 p.1.1 j :=
        (Finset.sum_subset (Finset.subset_univ J) fun j' _ hj' ↦
          (hR.2.2 p.1.1 j' (fun h ↦ hj' h.2)).2).symm
      rw [hsum_eq]; linarith
    · exact zero_lt_one
  have hxStep_pos : ∀ p : ↥((I ×ˢ J)ᶜ), 0 < xStep p := fun p ↦ by
    have hcj_pos : 0 < c p.1.2 := c_pos_of_affineDim_convexHull_chiL hdim p.1.1 p.1.2
    have hd_pos : 0 < d p.1.1 p.1.2 := hd p.1.1 p.1.2
    have hq_pos : 0 < qStep p := hqStep_pos p
    dsimp [xStep]; split_ifs with hi hj
    · exact half_pos (lt_min hcj_pos (mul_pos hd_pos hq_pos))
    · set kp := (hv_cap p.1.2 hj).choose
      have hspec := (hv_cap p.1.2 hj).choose_spec.2
      have hR := (hv_mem kp).1; rw [mem_restrictedHull_iff] at hR
      have hsum_eq : (∑ i' : Fin m, (v kp).1 i' p.1.2) = ∑ i ∈ I, (v kp).1 i p.1.2 :=
        (Finset.sum_subset (Finset.subset_univ I) fun i' _ hi' ↦
          (hR.2.2 i' p.1.2 (fun h ↦ hi' h.1)).1).symm
      rw [hsum_eq]; exact half_pos (lt_min (sub_pos.mpr hspec) hd_pos)
    · exact half_pos (lt_min hcj_pos hd_pos)
  have hpert_mem : ∀ (p : ↥((I ×ˢ J)ᶜ)) {sx : ℝ}, 0 ≤ sx → sx ≤ xStep p →
      basePt p + mkDelta p.1.1 p.1.2 sx (qStep p) (yPart p) ∈ convexHull ℝ (chiL c d) ∧
        liftedSubFunctional I J α β
          (basePt p + mkDelta p.1.1 p.1.2 sx (qStep p) (yPart p)) = γ := by
    intro ⟨⟨i, j⟩, hij_mem⟩ sx hsx_nn hsx_le
    set p : ↥((I ×ˢ J)ᶜ) := ⟨(i, j), hij_mem⟩
    have hij : ¬ (i ∈ I ∧ j ∈ J) := not_mem_prod_of_mem_compl p
    have hchi : basePt p + mkDelta i j sx (qStep p) (yPart p) ∈ chiL c d := by
      by_cases hi : i ∈ I
      · have hj : j ∉ J := fun hj ↦ hij ⟨hi, hj⟩
        set kp := (hv_q i hi).choose
        have hspec : ∑ j' ∈ J, (v kp).2.2 i j' < 1 := (hv_q i hi).choose_spec
        have hR := (hv_mem kp).1
        have hR' := hR; rw [mem_restrictedHull_iff] at hR'
        have hsum_eq : (∑ j' : Fin n, (v kp).2.2 i j') = ∑ j' ∈ J, (v kp).2.2 i j' :=
          (Finset.sum_subset (Finset.subset_univ J) fun j' _ hj' ↦
            (hR'.2.2 i j' (fun h ↦ hj' h.2)).2).symm
        have hsum_nn : 0 ≤ ∑ j' : Fin n, (v kp).2.2 i j' :=
          Finset.sum_nonneg fun j' _ ↦ q_nonneg_of_mem_convexHull_chiL hR'.1 i j'
        have hq_pos : 0 < qStep p := hqStep_pos p
        have hq_def : qStep p = (1 - ∑ j' : Fin n, (v kp).2.2 i j') / 2 := by
          simp [qStep, p, hi, kp]
        have hx_def : xStep p = min (c j) (d i j * qStep p) / 2 := by simp [xStep, p, hi]
        have hbase_eq : basePt p = v kp := by simp [basePt, p, hi, kp]
        have hy_eq : yPart p = Pi.single j 1 := by simp [yPart, p, hj]
        have hx_pos : 0 < xStep p := hxStep_pos p
        rw [hbase_eq, hy_eq]
        exact perturbation_mkDelta_notMem_J_mem_chiL (hv_chiL kp) hR hj hq_pos.le
          (by linarith [hq_def]) (by linarith [hq_def, hsum_eq]) hsx_nn
          (by linarith [hx_def, min_le_left (c j) (d i j * qStep p), hx_pos])
          (by linarith [hx_def, min_le_right (c j) (d i j * qStep p), hx_pos])
      · by_cases hj : j ∈ J
        · set kp := (hv_cap j hj).choose
          have hspec := (hv_cap j hj).choose_spec
          have hR := (hv_mem kp).1
          have hbase_eq : basePt p = v kp := by simp [basePt, p, hi, hj, kp]
          have hy_eq : yPart p = 0 := by simp [yPart, p, hj]
          have hq_eq : qStep p = 1 := by simp [qStep, p, hi]
          have hx_def : xStep p = min (c j - ∑ i' : Fin m, (v kp).1 i' j) (d i j) / 2 := by
            simp [xStep, p, hi, hj, kp]
          have hx_pos : 0 < xStep p := hxStep_pos p
          rw [hbase_eq, hy_eq, hq_eq]
          exact perturbation_V2_mem_chiL (hv_chiL kp) hR hi hspec.1 hsx_nn
            (by linarith [hx_def, min_le_left (c j - ∑ i' : Fin m, (v kp).1 i' j) (d i j), hx_pos])
            (by linarith [hx_def, min_le_right (c j - ∑ i' : Fin m, (v kp).1 i' j) (d i j),
              hx_pos])
        · have hbase_eq : basePt p = v k₀ := by simp [basePt, p, hi, hj]
          have hy_eq : yPart p = Pi.single j 1 := by simp [yPart, p, hj]
          have hq_eq : qStep p = 1 := by simp [qStep, p, hi]
          have hx_def : xStep p = min (c j) (d i j) / 2 := by simp [xStep, p, hi, hj]
          have hx_pos : 0 < xStep p := hxStep_pos p
          have hR₀ := (hv_mem k₀).1; rw [mem_restrictedHull_iff] at hR₀
          have hq0_sum : (∑ j' : Fin n, (v k₀).2.2 i j') + 1 ≤ 1 := by
            rw [Finset.sum_eq_zero fun j' _ ↦ (hR₀.2.2 i j' (fun h ↦ hi h.1)).2, zero_add]
          rw [hbase_eq, hy_eq, hq_eq]
          exact perturbation_mkDelta_notMem_J_mem_chiL (hv_chiL k₀) (hv_mem k₀).1 hj
            zero_le_one le_rfl hq0_sum hsx_nn
            (by linarith [hx_def, min_le_left (c j) (d i j), hx_pos])
            (by rw [mul_one]; linarith [hx_def, min_le_right (c j) (d i j), hx_pos])
    have hL0 : liftedSubFunctional I J α β (mkDelta i j sx (qStep p) (yPart p)) = 0 := by
      refine liftedSubFunctional_eq_zero_of_ext α β (fun j' hj' ↦ ?_) (fun i' hi' j' hj' ↦ ?_)
      · dsimp [mkDelta, yPart, p]
        split_ifs with hj
        · rfl
        · exact Pi.single_eq_of_ne (fun h ↦ hj (by rw [← h]; exact hj')) 1
      · have hne : ¬ (i' = i ∧ j' = j) := fun ⟨rfl, rfl⟩ ↦ hij ⟨hi', hj'⟩
        exact ⟨by simp [mkDelta, matSingle_apply, hne], by simp [mkDelta, matSingle_apply, hne]⟩
    exact ⟨subset_convexHull ℝ _ hchi,
      by rw [map_add, (hbase_mem p).2.2, hL0, add_zero]⟩
  let u_raw : ExtCoord I J → XYQSpace m n
    | Sum.inl j => v k₀ + singleY j.1 1
    | Sum.inr (Sum.inl p) => basePt p + mkDelta p.1.1 p.1.2 0 (qStep p) (yPart p)
    | Sum.inr (Sum.inr p) => basePt p + mkDelta p.1.1 p.1.2 (xStep p) (qStep p) (yPart p)
  have hu_mem : ∀ idx : ExtCoord I J,
      u_raw idx ∈ convexHull ℝ (chiL c d) ∧ liftedSubFunctional I J α β (u_raw idx) = γ := by
    rintro (⟨j, hj_mem⟩ | p | p)
    · have hj : j ∉ J := Finset.mem_compl.mp hj_mem
      have hchi := perturbation_V1a_mem_chiL (hv_chiL k₀) (hv_mem k₀).1 hj
        (c_nonneg_of_affineDim_convexHull_chiL hdim j)
      have hL0 : liftedSubFunctional I J α β (singleY j 1) = 0 :=
        liftedSubFunctional_eq_zero_of_ext α β
          (fun j' hj' ↦ Pi.single_eq_of_ne (fun h ↦ hj (by rw [← h]; exact hj')) 1)
          (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)
      exact ⟨subset_convexHull ℝ _ hchi, by rw [map_add, (hv_mem k₀).2, hL0, add_zero]⟩
    · exact hpert_mem p le_rfl (hxStep_pos p).le
    · exact hpert_mem p (hxStep_pos p).le le_rfl
  -- Upper-triangular vanishing on external coordinates
  have hu_coeff_zero : ∀ g : ExtCoord I J → ℝ,
      (∀ j : ↥(Jᶜ), (∑ idx, g idx • u_raw idx).2.1 j.1 = 0) →
      (∀ p : ↥((I ×ˢ J)ᶜ), (∑ idx, g idx • u_raw idx).1 p.1.1 p.1.2 = 0 ∧
        (∑ idx, g idx • u_raw idx).2.2 p.1.1 p.1.2 = 0) →
      ∀ idx, g idx = 0 := by
    intro g hy_ext hxq_ext
    have hbase_x0 : ∀ (b : XYQSpace m n), b ∈ restrictedHull c d I J →
        ∀ p : ↥((I ×ˢ J)ᶜ), b.1 p.1.1 p.1.2 = 0 ∧ b.2.2 p.1.1 p.1.2 = 0 := fun b hb p ↦ by
      rw [mem_restrictedHull_iff] at hb
      exact hb.2.2 p.1.1 p.1.2 (not_mem_prod_of_mem_compl p)
    have hbase_y0 : ∀ (b : XYQSpace m n), b ∈ restrictedHull c d I J →
        ∀ j : ↥(Jᶜ), b.2.1 j.1 = 0 := fun b hb j ↦ by
      rw [mem_restrictedHull_iff] at hb
      exact hb.2.1 j.1 (Finset.mem_compl.mp j.2)
    have hg_x : ∀ p : ↥((I ×ˢ J)ᶜ), g (Sum.inr (Sum.inr p)) = 0 := fun p ↦ by
      have hx_eq := (hxq_ext p).1
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx_eq
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hx_eq
      have h_inl : (∑ j : ↥(Jᶜ), g (Sum.inl j) * (u_raw (Sum.inl j)).1 p.1.1 p.1.2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [u_raw, singleY, (hbase_x0 (v k₀) (hv_mem k₀).1 p).1]
      have h_inrl : (∑ q : ↥((I ×ˢ J)ᶜ),
          g (Sum.inr (Sum.inl q)) * (u_raw (Sum.inr (Sum.inl q))).1 p.1.1 p.1.2) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          simp [u_raw, mkDelta, matSingle_apply, (hbase_x0 (basePt q) (hbase_mem q).2.1 p).1]
      have h_inrr : (∑ q : ↥((I ×ˢ J)ᶜ),
          g (Sum.inr (Sum.inr q)) * (u_raw (Sum.inr (Sum.inr q))).1 p.1.1 p.1.2) =
            g (Sum.inr (Sum.inr p)) * xStep p := by
        rw [Finset.sum_eq_single p
          (fun q _ hqp ↦ by
            have hne : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
              hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
            simp [u_raw, mkDelta, matSingle_apply, hne,
              (hbase_x0 (basePt q) (hbase_mem q).2.1 p).1])
          (fun h ↦ False.elim (h (Finset.mem_univ p)))]
        simp [u_raw, mkDelta, matSingle_apply, (hbase_x0 (basePt p) (hbase_mem p).2.1 p).1]
      rw [h_inl, h_inrl, h_inrr, zero_add, zero_add] at hx_eq
      exact (mul_eq_zero.mp hx_eq).resolve_right (hxStep_pos p).ne'
    have hg_q : ∀ p : ↥((I ×ˢ J)ᶜ), g (Sum.inr (Sum.inl p)) = 0 := fun p ↦ by
      have hq_eq := (hxq_ext p).2
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hq_eq
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hg_x, zero_mul, Finset.sum_const_zero, add_zero] at hq_eq
      have h_inl : (∑ j : ↥(Jᶜ), g (Sum.inl j) * (u_raw (Sum.inl j)).2.2 p.1.1 p.1.2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          simp [u_raw, singleY, (hbase_x0 (v k₀) (hv_mem k₀).1 p).2]
      have h_inrl : (∑ q : ↥((I ×ˢ J)ᶜ),
          g (Sum.inr (Sum.inl q)) * (u_raw (Sum.inr (Sum.inl q))).2.2 p.1.1 p.1.2) =
            g (Sum.inr (Sum.inl p)) * qStep p := by
        rw [Finset.sum_eq_single p
          (fun q _ hqp ↦ by
            have hne : ¬ (p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
              hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
            simp [u_raw, mkDelta, matSingle_apply, hne,
              (hbase_x0 (basePt q) (hbase_mem q).2.1 p).2])
          (fun h ↦ False.elim (h (Finset.mem_univ p)))]
        simp [u_raw, mkDelta, matSingle_apply, (hbase_x0 (basePt p) (hbase_mem p).2.1 p).2]
      rw [h_inl, h_inrl, zero_add] at hq_eq
      exact (mul_eq_zero.mp hq_eq).resolve_right (hqStep_pos p).ne'
    have hg_y : ∀ j : ↥(Jᶜ), g (Sum.inl j) = 0 := fun j ↦ by
      have hy_eq := hy_ext j
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hy_eq
      simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
        Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hg_x, hg_q, zero_mul, Finset.sum_const_zero, add_zero] at hy_eq
      rw [Finset.sum_eq_single j
        (fun j' _ hjj' ↦ by
          have hne : j.1 ≠ j'.1 := Subtype.coe_injective.ne hjj'.symm
          simp [u_raw, singleY, Pi.single_eq_of_ne hne, hbase_y0 (v k₀) (hv_mem k₀).1 j])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))] at hy_eq
      simpa [u_raw, singleY, hbase_y0 (v k₀) (hv_mem k₀).1 j] using hy_eq
    rintro (j | p | p)
    · exact hg_y j
    · exact hg_q p
    · exact hg_x p
  let eExt : ExtCoord I J ≃ Fin (Fintype.card (ExtCoord I J)) := Fintype.equivFin (ExtCoord I J)
  let u : Fin (Fintype.card (ExtCoord I J)) → XYQSpace m n := u_raw ∘ eExt.symm
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    let g' : ExtCoord I J → ℝ := g ∘ eExt
    have hg'_sum : ∑ idx, g' idx • u_raw idx = 0 := by
      rw [← eExt.symm.sum_comp]; simpa [u, g'] using hg
    have hg'0 := hu_coeff_zero g' (fun j ↦ by simp [hg'_sum]) (fun p ↦ by simp [hg'_sum])
    simpa [g'] using hg'0 (eExt.symm k)
  have hdisj : Disjoint (Submodule.span ℝ (Set.range u)) (Submodule.span ℝ (Set.range v)) := by
    rw [Submodule.disjoint_def]
    intro z hzu hzv
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzu
    obtain ⟨f, hzf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzv
    let g' : ExtCoord I J → ℝ := g ∘ eExt
    have hsum_eq : ∑ idx, g' idx • u_raw idx = ∑ k, f k • v k := by
      rw [← eExt.symm.sum_comp]; simpa [u, g'] using hzf.symm
    have hg'0 : ∀ idx, g' idx = 0 := hu_coeff_zero g'
      (fun j ↦ by
        rw [hsum_eq]
        simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Prod.smul_snd, Prod.smul_fst,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun k _ ↦ by
          have hR := (hv_mem k).1; rw [mem_restrictedHull_iff] at hR
          rw [hR.2.1 j.1 (Finset.mem_compl.mp j.2), mul_zero])
      (fun p ↦ by
        have hij := not_mem_prod_of_mem_compl p
        rw [hsum_eq]
        refine ⟨?_, ?_⟩
        · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun k _ ↦ by
            have hR := (hv_mem k).1; rw [mem_restrictedHull_iff] at hR
            rw [(hR.2.2 p.1.1 p.1.2 hij).1, mul_zero]
        · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun k _ ↦ by
            have hR := (hv_mem k).1; rw [mem_restrictedHull_iff] at hR
            rw [(hR.2.2 p.1.1 p.1.2 hij).2, mul_zero])
    have hg0 : ∀ k, g k = 0 := fun k ↦ by simpa [g'] using hg'0 (eExt.symm k)
    simp [hg0]
  have hsum_ind : AffineIndependent ℝ (Sum.elim v u) :=
    affineIndependent_sumElim_of_disjoint_span hv_ind hu_li hdisj
  let eTot : Fin ((2 * m + 1) * n) ≃
      Fin ((2 * I.card + 1) * J.card) ⊕ Fin (Fintype.card (ExtCoord I J)) :=
    (Fin.castOrderIso (card_int_add_card_extCoord I J).symm).toEquiv.trans finSumFinEquiv.symm
  let w : Fin ((2 * m + 1) * n) → XYQSpace m n := Sum.elim v u ∘ eTot
  have hw_ind : AffineIndependent ℝ w := hsum_ind.comp_embedding eTot.toEmbedding
  have hw_mem : ∀ r, w r ∈ convexHull ℝ (chiL c d) ∧
      liftedSubFunctional I J α β (w r) = γ := fun r ↦ by
    dsimp only [w, Function.comp_apply]
    rcases eTot r with k | k
    · exact ⟨restrictedHull_subset_convexHull_chiL c d I J (hv_mem k).1, (hv_mem k).2⟩
    · exact hu_mem (eExt.symm k)
  exact isFacetDefiningInequality_of_affineIndependent hdim hd_full_ge hvalid hstrict hw_ind hw_mem

/-- Finite-set (`Finset`) formulation of facet extension from $\mathcal{C}(I, J)$ to
$\mathrm{conv}(\chi^L)$. -/
theorem isFacetDefiningInequality_convexHull_chiL_of_restrictedHull_finset {m n : ℕ}
    {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)}
    {α : Fin n → ℝ} {β : Fin m → Fin n → ℝ} {γ : ℝ}
    (hdim : Convex.affineDim (convexHull ℝ (chiL c d)) = (2 * m + 1) * n)
    (hd : ∀ i j, 0 < d i j)
    (hfacet_sub : IsFacetDefiningInequality (restrictedHull c d I J)
      (liftedSubFunctional I J α β) γ)
    (hvalid : IsValidInequality (convexHull ℝ (chiL c d))
      (liftedSubFunctional I J α β) γ)
    {V : Finset (XYQSpace m n)}
    (hV_card : V.card = (2 * I.card + 1) * J.card)
    (hV_ind : AffineIndependent ℝ ((↑) : V → XYQSpace m n))
    (hV_sub : (V : Set (XYQSpace m n)) ⊆
      {p ∈ restrictedHull c d I J | liftedSubFunctional I J α β p = γ})
    (hV_bin : ∀ p ∈ V, ∀ j ∈ J, p.2.1 j = 0 ∨ p.2.1 j = 1)
    (hV_cap : ∀ j ∈ J, ∃ p ∈ V, p.2.1 j = 1 ∧ ∑ i ∈ I, p.1 i j < c j)
    (hV_q : ∀ i ∈ I, ∃ p ∈ V, ∑ j ∈ J, p.2.2 i j < 1) :
    IsFacetDefiningInequality (convexHull ℝ (chiL c d))
      (liftedSubFunctional I J α β) γ := by
  let e : V ≃ Fin ((2 * I.card + 1) * J.card) := V.equivFinOfCardEq hV_card
  refine isFacetDefiningInequality_convexHull_chiL_of_restrictedHull hdim hd hfacet_sub hvalid
    ⟨fun k ↦ (e.symm k : V), hV_ind.comp_embedding e.symm.toEmbedding,
      fun k ↦ hV_sub (e.symm k).2,
      fun k j hj ↦ hV_bin (e.symm k).1 (e.symm k).2 j hj,
      fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨p, hp, hp_spec⟩ := hV_cap j hj
    refine ⟨e ⟨p, hp⟩, ?_⟩; simpa using hp_spec
  · obtain ⟨p, hp, hp_spec⟩ := hV_q i hi
    refine ⟨e ⟨p, hp⟩, ?_⟩; simpa using hp_spec

end Papers.arxiv_2112_05252
