module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Area, diameter, and cylinder estimates for the Rauzy gasket

This module establishes the geometric estimates of Section 3 and Appendix A of Pollicott–Sewell:

* `wordArea` and `wordDiam`: the 2-dimensional area and Euclidean diameter of cylinder triangles
  $\Delta_{\underline{i}}$.
* **Lemma 3.1 (`wordArea_cons_le_of_bound`)**: the area contraction bound
  $\mathrm{area}(\Delta_{j\underline{i}}) \le M^3 \mathrm{area}(\Delta_{\underline{i}})$ when
  $(2 - x_j)^{-1} \le M$ on $\Delta_{\underline{i}}$.
* **Appendix A (`appendix_norm_sq_bound`)**: monotonicity of $g(t) = f(t)(2-t)^{2\lambda}$ on
  $[0, 1]$, yielding $g(t) \le g(1) = 1$ for $\lambda = \frac{3}{2} - \frac{1}{\sqrt{3}}$.
* **Lemma 3.3 (`wordDiam_cons_le_of_bound`)**: the diameter contraction bound
  $\mathrm{diam}(\Delta_{j\underline{i}}) \le M^{\lambda}\,\mathrm{diam}(\Delta_{\underline{i}})$.
* **Lemma 3.4 (`numCyl_inv_le_first`, `numCyl_inv_le_other`, `numCyl_sum_rpow_le`)**: explicit
  coordinate bounds on the cylinder sets $A_{n, k} = \{\underline{i} \in \{0,1,2\}^n :
  i_0 = \cdots = i_{k-1} \neq i_k\}$.

## Source correspondence

* Section 3 (`Rauzypaper-rev-6-rerev.tex`, lines 347–631): Lemma 3.1,
  Lemma 3.3, and Lemma 3.4.
* Appendix A (`Rauzypaper-rev-6-rerev.tex`, lines 1402–1507): Lemma A.1.
-/

@[expose] public section

namespace Papers.arxiv_2110_07264

open Set Finset
open scoped Matrix

/-- The 2-dimensional Euclidean area $\frac{\sqrt{3}}{2} |\det(p_0, p_1, p_2)|$ of a triangle in
the plane $x_0 + x_1 + x_2 = 1$ with vertices $p_0, p_1, p_2 \in \Delta$. -/
noncomputable def triangleArea (p : Fin 3 → Vec3) : ℝ :=
  (Real.sqrt 3 / 2) * |Matrix.det (Matrix.of fun i r : Fin 3 ↦ p r i)|

/-- The area $\mathrm{area}(\Delta_{\underline{i}})$ of the cylinder triangle associated to a
word `w : Fin n → Fin 3`. -/
noncomputable def wordArea {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  triangleArea fun r ↦ wordMap w (simplexVertex r)

@[simp]
lemma wordArea_zero (w : Fin 0 → Fin 3) : wordArea w = Real.sqrt 3 / 2 := by
  have hmat : (Matrix.of fun i r : Fin 3 ↦ wordMap w (simplexVertex r) i) = 1 := by
    ext i r
    simp only [wordMap_zero, Matrix.of_apply, Matrix.one_apply]
    by_cases h : i = r
    · subst h; simp
    · simp [h]
  simp only [wordArea, triangleArea, hmat, Matrix.det_one, abs_one, mul_one]

/-- Projective linear matrix $N_j$ satisfying $N_j x = (2 - x_j) T_j(x)$ on $\Delta$. -/
private def projMatrix (j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ if i = j then 1 else if i = k then 1 else 0

private lemma det_projMatrix (j : Fin 3) : Matrix.det (projMatrix j) = 1 := by
  fin_cases j <;>
    simp [projMatrix, Matrix.det_fin_three]

private lemma projMatrix_mulVec_eq (j : Fin 3) {x : Vec3} (hx : x ∈ stdSimplex3) (i : Fin 3) :
    (projMatrix j *ᵥ (fun k ↦ x k)) i = (2 - x j) * (rauzyMap j x i) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx.2
  have hden : 2 - x j ≠ 0 := (two_sub_coord_pos hx j).ne'
  simp only [projMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, rauzyMap_apply_self]
    field_simp [hden]
    linarith
  · simp only [hij, ↓reduceIte, rauzyMap_apply_of_ne hij]
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        zero_mul, one_mul, add_zero, zero_add] at hden ⊢ <;>
      field_simp [hden]

/-- Exact vertex-determinant recursion for `wordArea`:
$\mathrm{area}(\Delta_{j\underline{i}}) = \left(\prod_{r=0}^2 (2 - (T_{\underline{i}} e_r)_j)^{-1}
\right) \mathrm{area}(\Delta_{\underline{i}})$. -/
theorem wordArea_cons (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    wordArea (Fin.cons j w) =
      (∏ r : Fin 3, (2 - wordMap w (simplexVertex r) j)⁻¹) * wordArea w := by
  let p : Fin 3 → Vec3 := fun r ↦ wordMap w (simplexVertex r)
  have hp : ∀ r, p r ∈ stdSimplex3 := fun r ↦
    wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 r)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i r ↦ p r i
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun r ↦ (2 - p r j)⁻¹
  have hmat :
      (Matrix.of fun i r : Fin 3 ↦ wordMap (Fin.cons j w) (simplexVertex r) i) =
        projMatrix j * M * D := by
    ext i r
    simp only [wordMap_cons, Matrix.of_apply, Matrix.mul_apply, D, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hmul : (∑ k, projMatrix j i k * M k r) = (projMatrix j *ᵥ fun k ↦ p r k) i := rfl
    rw [hmul, projMatrix_mulVec_eq j (hp r) i]
    have hden : 2 - p r j ≠ 0 := (two_sub_coord_pos (hp r) j).ne'
    dsimp only [p] at hden ⊢
    field_simp [hden]
  have hdet :
      Matrix.det (Matrix.of fun i r : Fin 3 ↦ wordMap (Fin.cons j w) (simplexVertex r) i) =
        (∏ r : Fin 3, (2 - p r j)⁻¹) * Matrix.det M := by
    rw [hmat, Matrix.det_mul, Matrix.det_mul, det_projMatrix, one_mul, Matrix.det_diagonal,
      mul_comm]
  have hprod_nonneg : 0 ≤ ∏ r : Fin 3, (2 - p r j)⁻¹ :=
    Finset.prod_nonneg fun r _ ↦ inv_nonneg.2 (two_sub_coord_pos (hp r) j).le
  simp only [wordArea, triangleArea, hdet, abs_mul, abs_of_nonneg hprod_nonneg]
  ring

/-- Every cylinder triangle has strictly positive area. -/
theorem wordArea_pos {n : ℕ} (w : Fin n → Fin 3) : 0 < wordArea w := by
  induction n with
  | zero =>
    rw [wordArea_zero]
    positivity
  | succ n ih =>
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, wordArea_cons]
    refine mul_pos (Finset.prod_pos fun r _ ↦ inv_pos.2 ?_) (ih (Fin.tail w))
    exact two_sub_coord_pos (wordMap_mem_stdSimplex3 _ (simplexVertex_mem_stdSimplex3 r)) (w 0)

/-- Area is invariant under $S_3$ permutations of letters. -/
theorem wordArea_perm (σ : Equiv.Perm (Fin 3)) {n : ℕ} (w : Fin n → Fin 3) :
    wordArea (fun k ↦ σ (w k)) = wordArea w := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i r : Fin 3 ↦ wordMap w (simplexVertex r) i
  have hmat : (Matrix.of fun i r : Fin 3 ↦ wordMap (fun k ↦ σ (w k)) (simplexVertex r) i) =
      (M.submatrix σ.symm id).submatrix id σ.symm := by
    ext i r
    have hv : simplexVertex r = permVec σ (simplexVertex (σ.symm r)) := by
      refine mkVec3_ext fun a ↦ ?_
      simp only [simplexVertex_def, mkVec3_apply, permVec_apply]
      by_cases ha : a = r
      · subst ha; simp
      · have hne : σ.symm a ≠ σ.symm r := fun h ↦ ha (σ.symm.injective h)
        simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hne]
    have hwm : wordMap (fun k ↦ σ (w k)) (simplexVertex r) =
        permVec σ (wordMap w (simplexVertex (σ.symm r))) := by
      rw [hv, wordMap_perm]
    simp [Matrix.of_apply, hwm, permVec_apply, M]
  have hsign : ∀ τ : Equiv.Perm (Fin 3), |(Equiv.Perm.sign τ : ℝ)| = 1 := by
    intro τ
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hdet_col : |Matrix.det ((M.submatrix σ.symm id).submatrix id σ.symm)| =
      |Matrix.det (M.submatrix σ.symm id)| := by
    have htr : ((M.submatrix σ.symm id).submatrix id σ.symm)ᵀ =
        (M.submatrix σ.symm id)ᵀ.submatrix σ.symm id := rfl
    rw [← Matrix.det_transpose, htr, Matrix.det_permute, Matrix.det_transpose, abs_mul,
      hsign σ.symm, one_mul]
  have hdet_row : |Matrix.det (M.submatrix σ.symm id)| = |Matrix.det M| := by
    rw [Matrix.det_permute, abs_mul, hsign σ.symm, one_mul]
  simp only [wordArea, triangleArea, hmat, hdet_col, hdet_row]
  rfl

/-- **Lemma 3.1 (Area estimate)**: if $M \ge 0$ bounds $(2 - x_j)^{-1}$ for all
$x \in \Delta_{\underline{i}}$, then $\mathrm{area}(\Delta_{j\underline{i}}) \le M^3
\mathrm{area}(\Delta_{\underline{i}})$. -/
theorem wordArea_cons_le_of_bound (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ wordSimplex w, (2 - x j)⁻¹ ≤ M) :
    wordArea (Fin.cons j w) ≤ M ^ 3 * wordArea w := by
  rw [wordArea_cons]
  refine mul_le_mul_of_nonneg_right ?_ (wordArea_pos w).le
  rw [Fin.prod_univ_three]
  have h0 : 0 ≤ (2 - wordMap w (simplexVertex 0) j)⁻¹ :=
    inv_nonneg.2 (two_sub_coord_pos
      (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 0)) j).le
  have h1 : 0 ≤ (2 - wordMap w (simplexVertex 1) j)⁻¹ :=
    inv_nonneg.2 (two_sub_coord_pos
      (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 1)) j).le
  have h2 : 0 ≤ (2 - wordMap w (simplexVertex 2) j)⁻¹ :=
    inv_nonneg.2 (two_sub_coord_pos
      (wordMap_mem_stdSimplex3 w (simplexVertex_mem_stdSimplex3 2)) j).le
  have hb0 : (2 - wordMap w (simplexVertex 0) j)⁻¹ ≤ M :=
    hb _ ⟨simplexVertex 0, simplexVertex_mem_stdSimplex3 0, rfl⟩
  have hb1 : (2 - wordMap w (simplexVertex 1) j)⁻¹ ≤ M :=
    hb _ ⟨simplexVertex 1, simplexVertex_mem_stdSimplex3 1, rfl⟩
  have hb2 : (2 - wordMap w (simplexVertex 2) j)⁻¹ ≤ M :=
    hb _ ⟨simplexVertex 2, simplexVertex_mem_stdSimplex3 2, rfl⟩
  have h01 : (2 - wordMap w (simplexVertex 0) j)⁻¹ * (2 - wordMap w (simplexVertex 1) j)⁻¹ ≤
      M * M := mul_le_mul hb0 hb1 h1 hM
  calc (2 - wordMap w (simplexVertex 0) j)⁻¹ * (2 - wordMap w (simplexVertex 1) j)⁻¹ *
        (2 - wordMap w (simplexVertex 2) j)⁻¹
      ≤ M * M * M := mul_le_mul h01 hb2 h2 (mul_nonneg hM hM)
    _ = M ^ 3 := by ring

/-- The Euclidean diameter $\mathrm{diam}(\Delta_{\underline{i}})$ of a cylinder triangle. -/
noncomputable def wordDiam {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  Metric.diam (wordSimplex w)

lemma wordDiam_nonneg {n : ℕ} (w : Fin n → Fin 3) : 0 ≤ wordDiam w :=
  Metric.diam_nonneg

/-- The diameter of a cylinder triangle is bounded by any upper bound on the pairwise distances
between its three vertices. -/
theorem wordDiam_le_of_vertex_dist {n : ℕ} (w : Fin n → Fin 3) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ r s : Fin 3, dist (wordMap w (simplexVertex r)) (wordMap w (simplexVertex s)) ≤ D) :
    wordDiam w ≤ D := by
  rw [wordDiam]
  refine Metric.diam_le_of_forall_dist_le hD fun x hx y hy ↦ ?_
  rw [wordSimplex_eq_convexHull, mem_convexHull_iff_exists_fintype] at hx hy
  obtain ⟨ι₁, _, t, p, ht0, ht1, hp, rfl⟩ := hx
  obtain ⟨ι₂, _, u, q, hu0, hu1, hq, rfl⟩ := hy
  choose rp hrp using hp
  choose rq hrq using hq
  rw [dist_eq_norm]
  have hdiff : (∑ i, t i • p i) - (∑ j, u j • q j) =
      ∑ i, ∑ j, (t i * u j) • (p i - q j) := by
    have h1 : ∑ i, t i • p i = ∑ i, ∑ j, (t i * u j) • p i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, hu1, mul_one]
    have h2 : ∑ j, u j • q j = ∑ i, ∑ j, (t i * u j) • q j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, ht1, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  rw [hdiff]
  calc ‖∑ i, ∑ j, (t i * u j) • (p i - q j)‖
      ≤ ∑ i, ‖∑ j, (t i * u j) • (p i - q j)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖(t i * u j) • (p i - q j)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (t i * u j) * D := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (ht0 i) (hu0 j)), ← dist_eq_norm,
          ← hrp i, ← hrq j]
        exact mul_le_mul_of_nonneg_left (hv (rp i) (rq j)) (mul_nonneg (ht0 i) (hu0 j))
    _ = D := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hu1, mul_one, ht1, one_mul]

/-- The diameter of a cylinder triangle is at least the distance between any two of its
vertices. -/
theorem vertex_dist_le_wordDiam {n : ℕ} (w : Fin n → Fin 3) (r s : Fin 3) :
    dist (wordMap w (simplexVertex r)) (wordMap w (simplexVertex s)) ≤ wordDiam w := by
  refine Metric.dist_le_diam_of_mem (isCompact_wordSimplex w).isBounded ?_ ?_
  · exact ⟨simplexVertex r, simplexVertex_mem_stdSimplex3 r, rfl⟩
  · exact ⟨simplexVertex s, simplexVertex_mem_stdSimplex3 s, rfl⟩

/-- Every cylinder triangle has strictly positive diameter. -/
theorem wordDiam_pos {n : ℕ} (w : Fin n → Fin 3) : 0 < wordDiam w := by
  by_contra! hle
  have hd0 : wordDiam w = 0 := le_antisymm hle (wordDiam_nonneg w)
  have h01 : wordMap w (simplexVertex 0) = wordMap w (simplexVertex 1) := by
    rw [← dist_eq_zero]
    exact le_antisymm (hd0 ▸ vertex_dist_le_wordDiam w 0 1) dist_nonneg
  have hinj := wordMap_injOn w (simplexVertex_mem_stdSimplex3 0)
    (simplexVertex_mem_stdSimplex3 1) h01
  have h01' := congrFun (congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) hinj) 0
  simp at h01'

/-- Diameter of the standard 2-simplex $\Delta$ is $\sqrt{2}$. -/
theorem wordDiam_zero (w : Fin 0 → Fin 3) : wordDiam w = Real.sqrt 2 := by
  apply le_antisymm
  · refine wordDiam_le_of_vertex_dist w (Real.sqrt_nonneg 2) fun r s ↦ ?_
    fin_cases r <;> fin_cases s <;>
    · simp only [wordMap_zero, EuclideanSpace.dist_eq, Fin.sum_univ_three, simplexVertex_def,
        mkVec3_apply, Pi.single_apply, Real.dist_eq]
      norm_num
  · have h01 := vertex_dist_le_wordDiam w 0 1
    simp only [wordMap_zero, EuclideanSpace.dist_eq, Fin.sum_univ_three, simplexVertex_def,
      mkVec3_apply, Pi.single_apply, Real.dist_eq] at h01
    norm_num at h01
    exact h01

/-- Diameter is invariant under $S_3$ permutations of letters. -/
theorem wordDiam_perm (σ : Equiv.Perm (Fin 3)) {n : ℕ} (w : Fin n → Fin 3) :
    wordDiam (fun k ↦ σ (w k)) = wordDiam w := by
  simp only [wordDiam, wordSimplex_perm]
  exact (isometry_permVec σ).diam_image (wordSimplex w)

/-- The contraction exponent $\lambda := \frac{3}{2} - \frac{1}{\sqrt{3}} \approx 0.9226$. -/
noncomputable def lambdaConst : ℝ :=
  3 / 2 - 1 / Real.sqrt 3

lemma sqrt_three_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma sqrt_three_lt : Real.sqrt 3 < 9 / 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma lambdaConst_pos : 0 < lambdaConst := by
  have h1 : 1 / Real.sqrt 3 < 10 / 17 := by
    rw [one_div, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [sqrt_three_gt]
  unfold lambdaConst
  linarith

lemma lambdaConst_lt_one : lambdaConst < 1 := by
  have h1 : (5 / 9 : ℝ) < 1 / Real.sqrt 3 := by
    rw [one_div, lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith [sqrt_three_lt]
  unfold lambdaConst
  linarith

lemma delta_lower_bound_pos : 0 < (1 - lambdaConst) / (3 - lambdaConst) := by
  have h1 := lambdaConst_lt_one
  exact div_pos (by linarith) (by linarith)

lemma delta_lower_bound_lt_one : (1 - lambdaConst) / (3 - lambdaConst) < 1 := by
  have h0 := lambdaConst_pos
  have h1 := lambdaConst_lt_one
  rw [div_lt_one (by linarith)]
  linarith

/-- Auxiliary function $\alpha(t) = \sqrt{t^2 - 5t + 7}$ from Appendix A. -/
private noncomputable def appendixAlpha (t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 - 5 * t + 7)

private lemma appendixAlpha_radicand_pos {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < t ^ 2 - 5 * t + 7 := by
  nlinarith

private lemma appendixAlpha_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < appendixAlpha t :=
  Real.sqrt_pos.2 (appendixAlpha_radicand_pos ht0 ht1)

/-- Upper polynomial bound on $\alpha(t)$ for $t \in [0, 1]$ (Appendix A). -/
private lemma appendixAlpha_le {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    appendixAlpha t ≤ (t ^ 2 - 14 * t + 37) / (8 * Real.sqrt 3) := by
  have hnum : 0 ≤ t ^ 2 - 14 * t + 37 := by nlinarith
  have hden : 0 < 8 * Real.sqrt 3 := by positivity
  rw [appendixAlpha, Real.sqrt_le_iff]
  refine ⟨div_nonneg hnum hden.le, ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), le_div_iff₀ (by norm_num)]
  have hid : (t ^ 2 - 14 * t + 37) ^ 2 - (t ^ 2 - 5 * t + 7) * (8 ^ 2 * 3) =
      (1 - t) ^ 3 * (25 - t) := by ring
  have hnonneg : 0 ≤ (1 - t) ^ 3 * (25 - t) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  linarith

/-- Lower polynomial bound on $\alpha(t)$ for $t \in [0, 1]$ (Appendix A). -/
private lemma appendixAlpha_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3) ≤ appendixAlpha t := by
  have hnum : 0 ≤ t ^ 3 - t ^ 2 - 25 * t + 73 := by nlinarith [sq_nonneg t]
  have hden : 0 < 16 * Real.sqrt 3 := by positivity
  rw [appendixAlpha, Real.le_sqrt (div_nonneg hnum hden.le) (appendixAlpha_radicand_pos ht0 ht1).le,
    div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), div_le_iff₀ (by norm_num)]
  have hid : (t ^ 2 - 5 * t + 7) * (16 ^ 2 * 3) - (t ^ 3 - t ^ 2 - 25 * t + 73) ^ 2 =
      (1 - t) ^ 4 * (47 - 2 * t - t ^ 2) := by ring
  have hnonneg : 0 ≤ (1 - t) ^ 4 * (47 - 2 * t - t ^ 2) :=
    mul_nonneg (pow_nonneg (by linarith) 4) (by nlinarith)
  linarith

/-- Polynomial expression $h(t)$ appearing in the numerator of $g'(t)$ in Appendix A. -/
private noncomputable def appendixH (t : ℝ) : ℝ :=
  (6 - 4 * Real.sqrt 3) * t ^ 3 +
    ((4 * Real.sqrt 3 - 6) * appendixAlpha t + 24 * Real.sqrt 3 - 39) * t ^ 2 +
    ((24 - 14 * Real.sqrt 3) * appendixAlpha t - 48 * Real.sqrt 3 + 87) * t +
    (16 * Real.sqrt 3 - 18) * appendixAlpha t + 28 * Real.sqrt 3 - 72

/-- Positivity of $h(t)$ on $(0, 1)$ (Appendix A). -/
private lemma appendixH_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < appendixH t := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc1 : 0 < 4 * Real.sqrt 3 - 6 := by linarith [sqrt_three_gt]
  have hc2 : 24 - 14 * Real.sqrt 3 < 0 := by
    have h12 : (12 : ℝ) < 7 * Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12),
        show (7 : ℝ) * Real.sqrt 3 = Real.sqrt (7 ^ 2 * 3) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hc3 : 0 < 16 * Real.sqrt 3 - 18 := by linarith [sqrt_three_gt]
  have hlo := appendixAlpha_ge ht0.le ht1.le
  have hhi := appendixAlpha_le ht0.le ht1.le
  have h1 : (4 * Real.sqrt 3 - 6) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) * t ^ 2 ≤
      (4 * Real.sqrt 3 - 6) * appendixAlpha t * t ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hc1.le) (sq_nonneg t)
  have h2 : (24 - 14 * Real.sqrt 3) * ((t ^ 2 - 14 * t + 37) / (8 * Real.sqrt 3)) * t ≤
      (24 - 14 * Real.sqrt 3) * appendixAlpha t * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hhi hc2.le) ht0.le
  have h3 : (16 * Real.sqrt 3 - 18) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) ≤
      (16 * Real.sqrt 3 - 18) * appendixAlpha t :=
    mul_le_mul_of_nonneg_left hlo hc3.le
  have hlower :
      (1 - t) ^ 2 *
        ((4 * Real.sqrt 3 - 6) * (t ^ 3 + t ^ 2) -
          (12 * Real.sqrt 3 + 18) * t + (30 + 16 * Real.sqrt 3)) ≤
      (16 * Real.sqrt 3) * appendixH t := by
    have hdiv16 : ∀ A : ℝ, (16 * Real.sqrt 3) * (A / (16 * Real.sqrt 3)) = A := fun A ↦
      mul_div_cancel₀ A (by positivity)
    have hdiv8 : ∀ A : ℝ, (16 * Real.sqrt 3) * (A / (8 * Real.sqrt 3)) = 2 * A := fun A ↦ by
      have hd8 : 8 * Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hd8]
      ring
    have hid :
        (16 * Real.sqrt 3) *
          ((6 - 4 * Real.sqrt 3) * t ^ 3 +
            ((4 * Real.sqrt 3 - 6) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) +
              24 * Real.sqrt 3 - 39) * t ^ 2 +
            ((24 - 14 * Real.sqrt 3) * ((t ^ 2 - 14 * t + 37) / (8 * Real.sqrt 3)) -
              48 * Real.sqrt 3 + 87) * t +
            (16 * Real.sqrt 3 - 18) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) +
            28 * Real.sqrt 3 - 72) =
        (1 - t) ^ 2 *
          ((4 * Real.sqrt 3 - 6) * (t ^ 3 + t ^ 2) -
            (12 * Real.sqrt 3 + 18) * t + (30 + 16 * Real.sqrt 3)) := by
      calc (16 * Real.sqrt 3) *
            ((6 - 4 * Real.sqrt 3) * t ^ 3 +
              ((4 * Real.sqrt 3 - 6) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) +
                24 * Real.sqrt 3 - 39) * t ^ 2 +
              ((24 - 14 * Real.sqrt 3) * ((t ^ 2 - 14 * t + 37) / (8 * Real.sqrt 3)) -
                48 * Real.sqrt 3 + 87) * t +
              (16 * Real.sqrt 3 - 18) * ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3)) +
              28 * Real.sqrt 3 - 72)
          = (16 * Real.sqrt 3) * (6 - 4 * Real.sqrt 3) * t ^ 3 +
              ((4 * Real.sqrt 3 - 6) * ((16 * Real.sqrt 3) *
                  ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3))) +
                (16 * Real.sqrt 3) * (24 * Real.sqrt 3 - 39)) * t ^ 2 +
              ((24 - 14 * Real.sqrt 3) * ((16 * Real.sqrt 3) *
                  ((t ^ 2 - 14 * t + 37) / (8 * Real.sqrt 3))) +
                (16 * Real.sqrt 3) * (-48 * Real.sqrt 3 + 87)) * t +
              (16 * Real.sqrt 3 - 18) * ((16 * Real.sqrt 3) *
                ((t ^ 3 - t ^ 2 - 25 * t + 73) / (16 * Real.sqrt 3))) +
              (16 * Real.sqrt 3) * (28 * Real.sqrt 3 - 72) := by ring
        _ = (16 * Real.sqrt 3) * (6 - 4 * Real.sqrt 3) * t ^ 3 +
              ((4 * Real.sqrt 3 - 6) * (t ^ 3 - t ^ 2 - 25 * t + 73) +
                (16 * Real.sqrt 3) * (24 * Real.sqrt 3 - 39)) * t ^ 2 +
              ((24 - 14 * Real.sqrt 3) * (2 * (t ^ 2 - 14 * t + 37)) +
                (16 * Real.sqrt 3) * (-48 * Real.sqrt 3 + 87)) * t +
              (16 * Real.sqrt 3 - 18) * (t ^ 3 - t ^ 2 - 25 * t + 73) +
              (16 * Real.sqrt 3) * (28 * Real.sqrt 3 - 72) := by
            rw [hdiv16, hdiv8]
        _ = (1 - t) ^ 2 *
              ((4 * Real.sqrt 3 - 6) * (t ^ 3 + t ^ 2) -
                (12 * Real.sqrt 3 + 18) * t + (30 + 16 * Real.sqrt 3)) := by
            linear_combination (-64 * t ^ 3 + 384 * t ^ 2 - 768 * t + 448) * hs3_sq
    rw [← hid]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold appendixH
    linarith
  have hfac1 : 0 < (4 * Real.sqrt 3 - 6) * (t ^ 3 + t ^ 2) -
      (12 * Real.sqrt 3 + 18) * t + (30 + 16 * Real.sqrt 3) := by
    have h4s : 0 < 4 * Real.sqrt 3 - 6 := by linarith [sqrt_three_gt]
    have ht_term : 0 ≤ (4 * Real.sqrt 3 - 6) * (t ^ 3 + t ^ 2) := by positivity
    have hlin : (12 * Real.sqrt 3 + 18) * t < (12 * Real.sqrt 3 + 18) * 1 :=
      mul_lt_mul_of_pos_left ht1 (by positivity)
    linarith [sqrt_three_gt]
  have hfac2 : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
  have hpos_mul : 0 < (16 * Real.sqrt 3) * appendixH t :=
    lt_of_lt_of_le (mul_pos hfac2 hfac1) hlower
  exact pos_of_mul_pos_right hpos_mul (by positivity)

/-- The function $g(t) = \frac{1}{3}(2-t)^{-1 - 2/\sqrt{3}}(2t^2 - 7t + 8 +
2(1-t)\sqrt{t^2 - 5t + 7})$ from Appendix A. -/
private noncomputable def appendixG (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (2 - t) ^ (-1 - 2 / Real.sqrt 3) *
    (2 * t ^ 2 - 7 * t + 8 + 2 * (1 - t) * appendixAlpha t)

private lemma hasDerivAt_appendixG {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt appendixG
      ((appendixH t / appendixAlpha t) * (1 / 9 : ℝ) * (2 - t) ^ (-2 - 2 / Real.sqrt 3)) t := by
  have h2t : 0 < 2 - t := by linarith
  have hrad : 0 < t ^ 2 - 5 * t + 7 := appendixAlpha_radicand_pos ht0.le ht1.le
  have hα_pos : 0 < appendixAlpha t := appendixAlpha_pos ht0.le ht1.le
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
    convert (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext s; simp
    · ring
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ (-1 - 2 / Real.sqrt 3))
      ((-1 - 2 / Real.sqrt 3) * (2 - t) ^ (-1 - 2 / Real.sqrt 3 - 1) * (-1)) t := by
    convert hd_sub.rpow_const (Or.inl h2t.ne') using 1
    ring
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).mul (hasDerivAt_id t) using 1
    · ext s; simp [sq]
    · simp; ring
  have hd_rad : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 5 * s + 7) (2 * t - 5) t := by
    convert (hd_sq.sub ((hasDerivAt_id t).const_mul 5)).add_const 7 using 1
    · ext s; simp
    · ring
  have hd_alpha : HasDerivAt appendixAlpha ((2 * t - 5) / (2 * appendixAlpha t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 5 * s + 7) ^ (1 / 2 : ℝ))
        ((2 * t - 5) * (1 / 2 : ℝ) * (t ^ 2 - 5 * t + 7) ^ ((1 / 2 : ℝ) - 1)) t :=
      hd_rad.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad.ne')
    convert h1 using 1
    · ext s; simp [appendixAlpha, Real.sqrt_eq_rpow]
    · have hpow_half : (t ^ 2 - 5 * t + 7) ^ ((1 / 2 : ℝ) - 1) = (appendixAlpha t)⁻¹ := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hrad.le,
          ← Real.sqrt_eq_rpow, appendixAlpha]
      rw [hpow_half]
      ring
  have hd_poly : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - 7 * s + 8) (4 * t - 7) t := by
    convert ((hd_sq.const_mul 2).sub ((hasDerivAt_id t).const_mul 7)).add_const 8 using 1
    · ext s; simp
    · ring
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
    have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · ext s; simp
      · ring
    convert h1s.const_mul 2 using 1
    ring
  have hd_bracket : HasDerivAt
      (fun s : ℝ ↦ 2 * s ^ 2 - 7 * s + 8 + 2 * (1 - s) * appendixAlpha s)
      ((4 * t - 7) + (-2 * appendixAlpha t + 2 * (1 - t) * ((2 * t - 5) / (2 * appendixAlpha t))))
      t :=
    hd_poly.add (hd_lin.mul hd_alpha)
  have hd_all := (hd_pow.const_mul (1 / 3 : ℝ)).mul hd_bracket
  convert hd_all using 1
  · ext s
    simp [appendixG, mul_assoc]
  · have hpow_rel : (2 - t) ^ (-1 - 2 / Real.sqrt 3) =
        (2 - t) * (2 - t) ^ (-2 - 2 / Real.sqrt 3) := by
      have hexp : -1 - 2 / Real.sqrt 3 = 1 + (-2 - 2 / Real.sqrt 3) := by ring
      rw [hexp, Real.rpow_add h2t, Real.rpow_one]
    have hexp2 : -1 - 2 / Real.sqrt 3 - 1 = -2 - 2 / Real.sqrt 3 := by ring
    rw [hexp2, hpow_rel]
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hα_sq : appendixAlpha t ^ 2 = t ^ 2 - 5 * t + 7 := Real.sq_sqrt hrad.le
    unfold appendixH
    field_simp [hs3_ne, hα_pos.ne']
    ring_nf
    simp only [hs3_sq, hα_sq]
    ring

/-- **Lemma A.1**: $g(t) \le g(1) = 1$ for all $t \in [0, 1]$, and hence
$f(t) \le (2 - t)^{-2\lambda}$ for all $t \in [0, 1]$. -/
theorem appendix_norm_sq_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (2 * t ^ 2 - 7 * t + 8 + 2 * (1 - t) * Real.sqrt (t ^ 2 - 5 * t + 7)) /
      (3 * (2 - t) ^ 4) ≤ (2 - t) ^ (-2 * lambdaConst) := by
  have h2t : 0 < 2 - t := by linarith
  have hmono : StrictMonoOn appendixG (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · have hcont_pow : ContinuousOn (fun s : ℝ ↦ (2 - s) ^ (-1 - 2 / Real.sqrt 3)) (Icc 0 1) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by dsimp; linarith [hs.2])
      have hcont_alpha : ContinuousOn appendixAlpha (Icc 0 1) :=
        (((continuous_pow 2).sub (continuous_const.mul continuous_id)).add
          continuous_const).sqrt.continuousOn
      have hcont_br : ContinuousOn
          (fun s : ℝ ↦ 2 * s ^ 2 - 7 * s + 8 + 2 * (1 - s) * appendixAlpha s) (Icc 0 1) :=
        ((((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id)).add
          continuous_const).continuousOn).add
          (((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).mul
            hcont_alpha)
      exact (continuousOn_const.mul hcont_pow).mul hcont_br
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hasDerivAt_appendixG hs.1 hs.2).deriv]
      have hH := appendixH_pos hs.1 hs.2
      have hα := appendixAlpha_pos hs.1.le hs.2.le
      have hpow : 0 < (2 - s) ^ (-2 - 2 / Real.sqrt 3) :=
        Real.rpow_pos_of_pos (by linarith [hs.2]) _
      positivity
  have hg1 : appendixG 1 = 1 := by
    simp [appendixG]
    norm_num
  have hgt : appendixG t ≤ 1 := by
    rw [← hg1]
    exact hmono.monotoneOn ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  have hrel : (2 * t ^ 2 - 7 * t + 8 + 2 * (1 - t) * Real.sqrt (t ^ 2 - 5 * t + 7)) /
      (3 * (2 - t) ^ 4) = appendixG t * (2 - t) ^ (-2 * lambdaConst) := by
    unfold appendixG appendixAlpha lambdaConst
    have hexp : (-1 - 2 / Real.sqrt 3) + (-2 * (3 / 2 - 1 / Real.sqrt 3)) = (-4 : ℝ) := by ring
    have hpow4 : (2 - t) ^ (-4 : ℝ) = ((2 - t) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg h2t.le, Real.rpow_natCast]
    set num := 2 * t ^ 2 - 7 * t + 8 + 2 * (1 - t) * Real.sqrt (t ^ 2 - 5 * t + 7)
    calc num / (3 * (2 - t) ^ 4)
        = (1 / 3 : ℝ) * ((2 - t) ^ 4)⁻¹ * num := by
          rw [div_eq_mul_inv, mul_inv]
          ring
      _ = (1 / 3 : ℝ) * (2 - t) ^ (-4 : ℝ) * num := by rw [← hpow4]
      _ = ((1 / 3 : ℝ) * (2 - t) ^ (-1 - 2 / Real.sqrt 3) * num) *
            (2 - t) ^ (-2 * (3 / 2 - 1 / Real.sqrt 3)) := by
          rw [← hexp, Real.rpow_add h2t]
          ring
  rw [hrel]
  exact mul_le_of_le_one_left (Real.rpow_nonneg h2t.le _) hgt

/-- Directional derivative linear map $DT_0(x)$ of `rauzyMap 0` at $x$. -/
private noncomputable def derivRauzyZero (x : Vec3) : Vec3 →L[ℝ] Vec3 :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦
      if i = 0 then
        ((2 - x 0) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      else
        (x i / (2 - x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          ((2 - x 0)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3)))

private lemma hasFDerivAt_rauzyMap_zero {x : Vec3} (hx : x ∈ stdSimplex3) :
    HasFDerivAt (rauzyMap 0) (derivRauzyZero x) x := by
  have hden : 2 - x 0 ≠ 0 := (two_sub_coord_pos hx 0).ne'
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun y : Vec3 ↦ (rauzyMap 0 y).ofLp i)
      (if i = 0 then
        ((2 - x 0) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
      else
        (x i / (2 - x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
          ((2 - x 0)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3))) x := by
    intro i
    have hd0 : HasFDerivAt (fun y : Vec3 ↦ y.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hd_inv1 : HasDerivAt (fun u : ℝ ↦ (2 - u)⁻¹) (((2 - x 0) ^ 2)⁻¹) (x 0) := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 2 - u) (-1) (x 0) := by
        convert (hasDerivAt_const (x 0) (2 : ℝ)).sub (hasDerivAt_id (x 0)) using 1
        · ext u; simp
        · norm_num
      convert hsub.inv hden using 1
      ring
    have hd_inv : HasFDerivAt (fun y : Vec3 ↦ (2 - y.ofLp 0)⁻¹)
        (((2 - x 0) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
      simpa [Function.comp_def] using hd_inv1.comp_hasFDerivAt x hd0
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      exact hd_inv
    · simp only [hi0, ↓reduceIte]
      have hdi : HasFDerivAt (fun y : Vec3 ↦ y.ofLp i)
          (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3)).hasFDerivAt
      convert hdi.mul hd_inv using 1
      · ext v
        exact rauzyMap_apply_of_ne hi0 v
      · ext v
        simp [div_eq_mul_inv]
        ring
  have hpi : HasFDerivAt (fun y : Vec3 ↦ fun i : Fin 3 ↦ (rauzyMap 0 y).ofLp i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        if i = 0 then
          ((2 - x 0) ^ 2)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
        else
          (x i / (2 - x 0) ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) +
            ((2 - x 0)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin 3))) x :=
    hasFDerivAt_pi.2 hcoord
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x hpi

/-- Pure scalar quadratic-form bound for $DT_0(x)|_{H_0}$ (Lemma 3.3). -/
private lemma tangential_quad_bound {x0 x1 x2 v0 v1 v2 : ℝ}
    (_hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hxsum : x0 + x1 + x2 = 1)
    (hvsum : v0 + v1 + v2 = 0) :
    v0 ^ 2 + (x1 * v0 + (2 - x0) * v1) ^ 2 + (x2 * v0 + (2 - x0) * v2) ^ 2 ≤
      ((2 * x0 ^ 2 - 7 * x0 + 8 + 2 * (1 - x0) * Real.sqrt (x0 ^ 2 - 5 * x0 + 7)) / 3) *
        (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
  have hx0_1 : x0 ≤ 1 := by linarith
  have hden : 0 < 2 - x0 := by linarith
  set a : ℝ := (x1 - x2) ^ 2 / 3
  set b : ℝ := (2 - x0) ^ 2
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have ha_le : a ≤ (1 - x0) ^ 2 / 3 := by
    have hdiff_sq : (x1 - x2) ^ 2 ≤ (x1 + x2) ^ 2 := by nlinarith [mul_nonneg hx1 hx2]
    have hx12 : x1 + x2 = 1 - x0 := by linarith
    dsimp [a]
    nlinarith
  have hnorm_id : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = (3 * v0 ^ 2 + (v1 - v2) ^ 2) / 2 := by
    linear_combination ((v1 + v2 - v0) / 2) * hvsum
  have hdv_id : v0 ^ 2 + (x1 * v0 + (2 - x0) * v1) ^ 2 + (x2 * v0 + (2 - x0) * v2) ^ 2 =
      ((1 + a) * (3 * v0 ^ 2) + 2 * (x1 - x2) * (2 - x0) * v0 * (v1 - v2) +
        b * (v1 - v2) ^ 2) / 2 := by
    dsimp [a, b]
    have hv2 : v2 = -v0 - v1 := by linarith
    have hx2_eq : x2 = 1 - x0 - x1 := by linarith
    rw [hv2, hx2_eq]
    ring
  set K : ℝ := (1 + a + b + Real.sqrt ((1 + a + b) ^ 2 - 4 * b)) / 2
  have hdisc : 0 ≤ (1 + a + b) ^ 2 - 4 * b := by
    have hid : (1 + a + b) ^ 2 - 4 * b = (1 + a - b) ^ 2 + 4 * a * b := by ring
    rw [hid]
    positivity
  have hK_char : K ^ 2 - (1 + a + b) * K + b = 0 := by
    dsimp [K]
    have hsq := Real.sq_sqrt hdisc
    linear_combination (1 / 4 : ℝ) * hsq
  have hK_ge_b : b ≤ K := by
    dsimp [K]
    have h1 : b - (1 + a) ≤ Real.sqrt ((1 + a + b) ^ 2 - 4 * b) := by
      rcases le_or_gt (b - (1 + a)) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · rw [← Real.sqrt_sq hgt.le]
        refine Real.sqrt_le_sqrt ?_
        have hid : (1 + a + b) ^ 2 - 4 * b - (b - (1 + a)) ^ 2 = 4 * a * b := by ring
        linarith [show 0 ≤ 4 * a * b by positivity]
    linarith
  have hquad : v0 ^ 2 + (x1 * v0 + (2 - x0) * v1) ^ 2 + (x2 * v0 + (2 - x0) * v2) ^ 2 ≤
      K * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
    have hmul_nonneg : 0 ≤ 2 * (K - b) *
        (K * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) -
          (v0 ^ 2 + (x1 * v0 + (2 - x0) * v1) ^ 2 + (x2 * v0 + (2 - x0) * v2) ^ 2)) := by
      rw [hnorm_id, hdv_id]
      have hcross : (x1 - x2) ^ 2 = 3 * a := by dsimp [a]; ring
      have hb_eq : (2 - x0) ^ 2 = b := rfl
      have hsq_term :
          2 * (K - b) * (K * ((3 * v0 ^ 2 + (v1 - v2) ^ 2) / 2) -
            ((1 + a) * (3 * v0 ^ 2) + 2 * (x1 - x2) * (2 - x0) * v0 * (v1 - v2) +
              b * (v1 - v2) ^ 2) / 2) =
          ((K - b) * (v1 - v2) - (x1 - x2) * (2 - x0) * v0) ^ 2 +
            3 * v0 ^ 2 * ((K ^ 2 - (1 + a + b) * K + b) + b * (1 + a) - a * b - b) := by
        linear_combination (-v0 ^ 2 * b) * hcross - (v0 ^ 2 * (x1 - x2) ^ 2) * hb_eq
      rw [hsq_term, hK_char]
      have hcancel : (0 : ℝ) + b * (1 + a) - a * b - b = 0 := by ring
      rw [hcancel, mul_zero, add_zero]
      exact sq_nonneg _
    rcases eq_or_lt_of_le hK_ge_b with hKb | hKb
    · have hK_char' : b ^ 2 - (1 + a + b) * b + b = 0 := by rwa [← hKb] at hK_char
      have hab0 : a * b = 0 := by linear_combination -hK_char'
      have ha0 : a = 0 := (mul_eq_zero.1 hab0).resolve_right hb_pos.ne'
      have hx12_eq : x1 = x2 := by
        have : (x1 - x2) ^ 2 = 0 := by dsimp [a] at ha0; linarith
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 this)
      rw [← hKb, hnorm_id, hdv_id, ha0, hx12_eq]
      have hb1 : 1 ≤ b := by dsimp [b]; nlinarith
      have hdiff : b * ((3 * v0 ^ 2 + (v1 - v2) ^ 2) / 2) -
          ((1 + 0) * (3 * v0 ^ 2) + 2 * (x2 - x2) * (2 - x0) * v0 * (v1 - v2) +
            b * (v1 - v2) ^ 2) / 2 = (3 / 2 : ℝ) * (b - 1) * v0 ^ 2 := by ring
      have : 0 ≤ (3 / 2 : ℝ) * (b - 1) * v0 ^ 2 := by positivity
      linarith
    · have hpos : 0 < 2 * (K - b) := by linarith
      have : 0 ≤ K * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) -
          (v0 ^ 2 + (x1 * v0 + (2 - x0) * v1) ^ 2 + (x2 * v0 + (2 - x0) * v2) ^ 2) :=
        nonneg_of_mul_nonneg_right hmul_nonneg hpos
      linarith
  set aMax : ℝ := (1 - x0) ^ 2 / 3
  have hdisc_max : (1 + aMax + b) ^ 2 - 4 * b =
      (16 / 9 : ℝ) * (1 - x0) ^ 2 * (x0 ^ 2 - 5 * x0 + 7) := by
    dsimp [aMax, b]
    ring
  have hsqrt_le : Real.sqrt ((1 + a + b) ^ 2 - 4 * b) ≤
      (4 / 3 : ℝ) * (1 - x0) * Real.sqrt (x0 ^ 2 - 5 * x0 + 7) := by
    have h1 : (1 + a + b) ^ 2 - 4 * b ≤ (1 + aMax + b) ^ 2 - 4 * b := by
      have hpos1 : 0 ≤ 1 + a + b := by positivity
      have hpos2 : 0 ≤ 1 + aMax + b := by dsimp [aMax]; positivity
      have hle1 : 1 + a + b ≤ 1 + aMax + b := by linarith [ha_le]
      nlinarith
    calc Real.sqrt ((1 + a + b) ^ 2 - 4 * b)
        ≤ Real.sqrt ((1 + aMax + b) ^ 2 - 4 * b) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (((4 / 3 : ℝ) * (1 - x0)) ^ 2 * (x0 ^ 2 - 5 * x0 + 7)) := by
          rw [hdisc_max]; ring_nf
      _ = (4 / 3 : ℝ) * (1 - x0) * Real.sqrt (x0 ^ 2 - 5 * x0 + 7) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hK_le : K ≤
      (2 * x0 ^ 2 - 7 * x0 + 8 + 2 * (1 - x0) * Real.sqrt (x0 ^ 2 - 5 * x0 + 7)) / 3 := by
    have h1ab : 1 + a + b ≤ 1 + aMax + b := by linarith [ha_le]
    have hid : (1 + aMax + b) / 2 = (2 * x0 ^ 2 - 7 * x0 + 8) / 3 := by
      dsimp [aMax, b]; ring
    dsimp [K]
    linarith
  exact hquad.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))

/-- Tangential operator norm bound for $DT_0(x)$ on $\{v : v_0 + v_1 + v_2 = 0\}$ (Lemma 3.3). -/
private lemma norm_derivRauzyZero_le {x : Vec3} (hx : x ∈ stdSimplex3) {v : Vec3}
    (hv : v 0 + v 1 + v 2 = 0) :
    ‖derivRauzyZero x v‖ ≤ (2 - x 0)⁻¹ ^ lambdaConst * ‖v‖ := by
  have hx0_0 : 0 ≤ x 0 := hx.1 0
  have hx0_1 : x 0 ≤ 1 := stdSimplex3_coord_le_one hx 0
  have hden : 0 < 2 - x 0 := two_sub_coord_pos hx 0
  have hsum_x : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx.2
  have hv_norm_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hdv_norm_sq : ‖derivRauzyZero x v‖ ^ 2 =
      ((v 0) ^ 2 + (x 1 * v 0 + (2 - x 0) * v 1) ^ 2 +
        (x 2 * v 0 + (2 - x 0) * v 2) ^ 2) / (2 - x 0) ^ 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [derivRauzyZero, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Real.norm_eq_abs, sq_abs]
    change (((2 - x 0) ^ 2)⁻¹ * v 0) ^ 2 +
        ((x 1 / (2 - x 0) ^ 2) * v 0 + (2 - x 0)⁻¹ * v 1) ^ 2 +
        ((x 2 / (2 - x 0) ^ 2) * v 0 + (2 - x 0)⁻¹ * v 2) ^ 2 = _
    field_simp [hden.ne']
  have hscal := tangential_quad_bound hx0_0 (hx.1 1) (hx.1 2) hsum_x hv
  have hsq_bound : ‖derivRauzyZero x v‖ ^ 2 ≤ ((2 - x 0)⁻¹ ^ lambdaConst * ‖v‖) ^ 2 := by
    have h1 : ‖derivRauzyZero x v‖ ^ 2 ≤
        ((2 * x 0 ^ 2 - 7 * x 0 + 8 + 2 * (1 - x 0) * Real.sqrt (x 0 ^ 2 - 5 * x 0 + 7)) /
          (3 * (2 - x 0) ^ 4)) * ‖v‖ ^ 2 := by
      rw [hdv_norm_sq, hv_norm_sq, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hden 4)
        (mul_pos (by norm_num) (pow_pos hden 4))]
      have h4 : 0 ≤ (2 - x 0) ^ 4 := pow_nonneg hden.le 4
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right (appendix_norm_sq_bound hx0_0 hx0_1) (sq_nonneg ‖v‖)
    have hpow_eq : (2 - x 0) ^ (-2 * lambdaConst) * ‖v‖ ^ 2 =
        ((2 - x 0)⁻¹ ^ lambdaConst * ‖v‖) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 - x 0)⁻¹ ^ lambdaConst) 2,
        ← Real.rpow_mul (inv_nonneg.2 hden.le), Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
      congr 2
      ring
    linarith [h1.trans h2]
  have hrhs_nonneg : 0 ≤ (2 - x 0)⁻¹ ^ lambdaConst * ‖v‖ :=
    mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 hden.le) _) (norm_nonneg v)
  nlinarith [norm_nonneg (derivRauzyZero x v)]

/-- **Lemma 3.3 (Diameter estimate)**: if $M \ge 0$ bounds $(2 - x_j)^{-1}$ for all
$x \in \Delta_{\underline{i}}$, then $\mathrm{diam}(\Delta_{j\underline{i}}) \le
M^{\lambda}\,\mathrm{diam}(\Delta_{\underline{i}})$. -/
theorem wordDiam_cons_le_of_bound (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ wordSimplex w, (2 - x j)⁻¹ ≤ M) :
    wordDiam (Fin.cons j w) ≤ M ^ lambdaConst * wordDiam w := by
  suffices h0 : ∀ (u : Fin n → Fin 3) (hb0 : ∀ x ∈ wordSimplex u, (2 - x 0)⁻¹ ≤ M),
      wordDiam (Fin.cons 0 u) ≤ M ^ lambdaConst * wordDiam u by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
    let u : Fin n → Fin 3 := fun k ↦ σ (w k)
    let jw : Fin (n + 1) → Fin 3 := Fin.cons j w
    have hperm_cons : (fun k : Fin (n + 1) ↦ σ (jw k)) =
        Fin.cons (0 : Fin 3) u := by
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [jw, σ]
      · intro m; simp [jw, u]
    have hbu : ∀ x ∈ wordSimplex u, (2 - x 0)⁻¹ ≤ M := by
      intro x hx
      rw [wordSimplex_perm] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hcoord : permVec σ y 0 = y j := by simp [permVec_apply, σ]
      rw [hcoord]
      exact hb y hy
    calc wordDiam (Fin.cons j w) = wordDiam jw := rfl
      _ = wordDiam (fun k ↦ σ (jw k)) := (wordDiam_perm σ jw).symm
      _ = wordDiam (Fin.cons (0 : Fin 3) u) := by rw [hperm_cons]
      _ ≤ M ^ lambdaConst * wordDiam u := h0 u hbu
      _ = M ^ lambdaConst * wordDiam w := by rw [wordDiam_perm]
  intro u hbu
  rw [wordDiam, wordSimplex_cons]
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (Real.rpow_nonneg hM _) (wordDiam_nonneg u)) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hsub : wordSimplex u ⊆ stdSimplex3 := wordSimplex_subset_stdSimplex3 u
  have hx_mem := hsub hx
  have hy_mem := hsub hy
  have hconv := convex_wordSimplex u
  have hC_nonneg : 0 ≤ M ^ lambdaConst := Real.rpow_nonneg hM _
  have hv_sum : (y - x) 0 + (y - x) 1 + (y - x) 2 = 0 := by
    have hxs : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx_mem.2
    have hys : y 0 + y 1 + y 2 = 1 := by simpa [Fin.sum_univ_three] using hy_mem.2
    simp only [WithLp.ofLp_sub, Pi.sub_apply]
    linarith
  let γ : ℝ → Vec3 := fun t ↦ x + t • (y - x)
  let φ : ℝ → Vec3 := fun t ↦ rauzyMap 0 (γ t)
  have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ wordSimplex u := by
    intro t ht
    have hseg : γ t = (1 - t) • x + t • y := by
      unfold γ; module
    rw [hseg]
    exact hconv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (derivRauzyZero (γ t) (y - x)) t := by
    intro t ht
    have hdγ : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact (hasFDerivAt_rauzyMap_zero (hsub (hγ_seg t ht))).comp_hasDerivAt t hdγ
  have hmvt : ‖rauzyMap 0 y - rauzyMap 0 x‖ ≤ M ^ lambdaConst * ‖y - x‖ := by
    have h01 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun t ↦ derivRauzyZero (γ t) (y - x))
      (s := Icc (0 : ℝ) 1) (C := M ^ lambdaConst * ‖y - x‖)
      (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by
        refine (norm_derivRauzyZero_le (hsub (hγ_seg t ht)) hv_sum).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Real.rpow_le_rpow (inv_nonneg.2 (two_sub_coord_pos (hsub (hγ_seg t ht)) 0).le)
          (hbu (γ t) (hγ_seg t ht)) lambdaConst_pos.le)
      (convex_Icc 0 1) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have hφ1 : φ 1 = rauzyMap 0 y := by simp [φ, γ]
    have hφ0 : φ 0 = rauzyMap 0 x := by simp [φ, γ]
    rw [hφ0, hφ1, zero_sub, norm_neg, Real.norm_of_nonneg zero_le_one, mul_one] at h01
    rw [norm_sub_rev]
    exact h01
  rw [dist_comm, dist_eq_norm]
  calc ‖rauzyMap 0 y - rauzyMap 0 x‖
      ≤ M ^ lambdaConst * ‖y - x‖ := hmvt
    _ = M ^ lambdaConst * dist y x := by rw [dist_eq_norm]
    _ ≤ M ^ lambdaConst * wordDiam u := by
        refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
        exact Metric.dist_le_diam_of_mem (isCompact_wordSimplex u).isBounded hy hx

/-- Prepending any letter does not increase triangle diameter:
$\mathrm{diam}(\Delta_{j\underline{i}}) \le \mathrm{diam}(\Delta_{\underline{i}})$. -/
theorem wordDiam_cons_le (j : Fin 3) {n : ℕ} (w : Fin n → Fin 3) :
    wordDiam (Fin.cons j w) ≤ wordDiam w := by
  have hbound : ∀ x ∈ wordSimplex w, (2 - x j)⁻¹ ≤ 1 := by
    intro x hx
    have hx_mem := wordSimplex_subset_stdSimplex3 w hx
    rw [← inv_one]
    exact inv_anti₀ zero_lt_one (one_le_two_sub_coord hx_mem j)
  calc wordDiam (Fin.cons j w)
      ≤ (1 : ℝ) ^ lambdaConst * wordDiam w :=
        wordDiam_cons_le_of_bound j w zero_le_one hbound
    _ = wordDiam w := by simp

/-- Every cylinder triangle has diameter at most $\sqrt{2}$. -/
theorem wordDiam_le_sqrt_two {n : ℕ} (w : Fin n → Fin 3) :
    wordDiam w ≤ Real.sqrt 2 := by
  induction n with
  | zero => simp [wordDiam_zero]
  | succ n ih =>
    rw [(Fin.cons_self_tail w).symm]
    exact (wordDiam_cons_le (w 0) (Fin.tail w)).trans (ih (Fin.tail w))

/-- Prepending a letter distinct from the first letter shrinks diameter by $(2/3)^\lambda$. -/
theorem wordDiam_cons_ne_le {n : ℕ} (w : Fin (n + 1) → Fin 3) {j : Fin 3} (hj : j ≠ w 0) :
    wordDiam (Fin.cons j w) ≤ (2 / 3 : ℝ) ^ lambdaConst * wordDiam w := by
  refine wordDiam_cons_le_of_bound j w (by norm_num) ?_
  intro x hx
  rw [(Fin.cons_self_tail w).symm, wordSimplex_cons] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy_mem := wordSimplex_subset_stdSimplex3 _ hy
  have hx_mem := rauzyMap_mem_stdSimplex3 (w 0) hy_mem
  have hw0_ge : (1 / 2 : ℝ) ≤ rauzyMap (w 0) y (w 0) := by
    simp only [rauzyMap_apply_self]
    rw [one_div]
    exact inv_anti₀ (two_sub_coord_pos hy_mem (w 0)) (two_sub_coord_le_two hy_mem (w 0))
  have hxj_le : rauzyMap (w 0) y j ≤ 1 / 2 := by
    have hsum : rauzyMap (w 0) y 0 + rauzyMap (w 0) y 1 + rauzyMap (w 0) y 2 = 1 := by
      simpa [Fin.sum_univ_three] using hx_mem.2
    have h0 := hx_mem.1 0
    have h1 := hx_mem.1 1
    have h2 := hx_mem.1 2
    generalize hw0 : w 0 = a at hj hw0_ge hsum h0 h1 h2
    fin_cases j <;> fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hj <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hw0_ge hsum h0 h1 h2 ⊢ <;>
      linarith
  have hfrac : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
  rw [← hfrac]
  exact inv_anti₀ (by norm_num) (by linarith)

/-- Definitional unfolding lemma for `triangleArea`. -/
lemma triangleArea_def (p : Fin 3 → Vec3) :
    triangleArea p = (Real.sqrt 3 / 2) * |Matrix.det (Matrix.of fun i r : Fin 3 ↦ p r i)| := by
  dsimp only [triangleArea]

/-- Definitional unfolding lemma for `wordArea`. -/
lemma wordArea_def {n : ℕ} (w : Fin n → Fin 3) :
    wordArea w = triangleArea fun r ↦ wordMap w (simplexVertex r) := by
  dsimp only [wordArea]

/-- Definitional unfolding lemma for `wordDiam`. -/
lemma wordDiam_def {n : ℕ} (w : Fin n → Fin 3) :
    wordDiam w = Metric.diam (wordSimplex w) := by
  dsimp only [wordDiam]

/-- Definitional unfolding lemma for `lambdaConst`. -/
lemma lambdaConst_def : lambdaConst = 3 / 2 - 1 / Real.sqrt 3 := by
  dsimp only [lambdaConst]

end Papers.arxiv_2110_07264
