module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.LatticeDetAndDualBound
public import Papers.arxiv_2110_02893.Pyramids

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simplex Pyramid Geometry, Facet Rows, and Hilbert Basis of `(C(A), Λ)`

Geometry of simplex pyramids `P(A, a, b, b_a)` (`IsSimplexPyramid A a b b_a v`), vertex
convex-hull representation `conv {v, v - λ_1 h^1, ..., v - λ_n h^n}`, facet-row verification
for all `n + 1` inequalities, directional/facet width identities, and characterization of the
Hilbert basis of `(C(A), rhsLattice A)` as the columns of `A⁻¹` for Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Private matrix and cone helpers -/

section Helpers

private lemma map_ratCast_mul {k l p : ℕ}
    (A : Matrix (Fin k) (Fin l) ℚ) (B : Matrix (Fin l) (Fin p) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_ratCast {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = A.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp

private lemma map_one_cast {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (r : ℕ) :
    (1 : Matrix (Fin r) (Fin r) R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hf0, hf1]

private lemma det_map_intCast {R : Type*} [CommRing R] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    (A.map (Int.cast : ℤ → R)).det = (A.det : R) := by
  have h := RingHom.map_det (Int.castRingHom R) A
  rw [RingHom.mapMatrix_apply] at h
  simpa [Int.coe_castRingHom] using h.symm

private lemma inv_ratCast_mul_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hdet : A.det ≠ 0) :
    let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    A.map (Int.cast : ℤ → ℝ) * B_R = 1 ∧ B_R * A.map (Int.cast : ℤ → ℝ) = 1 := by
  intro B_R
  let A_Q : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ : A_Q.det ≠ 0 := by rw [det_map_intCast (R := ℚ)]; exact Int.cast_ne_zero.mpr hdet
  refine ⟨?_, ?_⟩
  · have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.mul_nonsing_inv A_Q hAQ.isUnit)
    rwa [map_ratCast_mul, map_intCast_ratCast, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n]
      at h
  · have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.nonsing_inv_mul A_Q hAQ.isUnit)
    rwa [map_ratCast_mul, map_intCast_ratCast, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n]
      at h

private lemma mulVec_col_inv_eq_single {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) (i : Fin n) :
    (A.map (Int.cast : ℤ → ℝ)) *ᵥ
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i =
      Pi.single i (1 : ℝ) := by
  have hmul := (inv_ratCast_mul_eq_one hdet).1
  ext k
  have hk := congrFun (congrFun hmul k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.col_apply]
  rw [Matrix.mul_apply, Matrix.one_apply] at hk
  by_cases hki : k = i
  · subst hki; simpa using hk
  · simpa [Pi.single_eq_of_ne hki, hki] using hk

private lemma sum_smul_col_eq_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i • M.col i = M *ᵥ s := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma pos_dot_of_mem_interior_coneDual {n : ℕ} {A_R : Matrix (Fin n) (Fin n) ℝ}
    {c d : Fin n → ℝ} (hc : c ∈ interior (Matrix.coneDual A_R.nonnegCone))
    (hd : d ∈ A_R.nonnegCone) (hd_ne : d ≠ 0) : 0 < d ⬝ᵥ c := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd_ne
  have hδ : 0 < ε / 2 := half_pos hε
  let sg : ℝ := if 0 < d j₀ then -1 else 1
  let c' : Fin n → ℝ := c + (sg * (ε / 2)) • Pi.single j₀ 1
  have hc'_ball : c' ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm, show c' - c = (sg * (ε / 2)) • Pi.single j₀ (1 : ℝ) by
      dsimp [c']; abel]
    refine ((pi_norm_le_iff_of_nonneg (abs_nonneg (sg * (ε / 2)))).mpr fun k ↦ ?_).trans_lt ?_
    · rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      by_cases hkj : k = j₀
      · rw [hkj, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne hkj, mul_zero, abs_zero]; exact abs_nonneg _
    · have hsg : |sg| = 1 := by dsimp [sg]; split_ifs <;> norm_num
      rw [abs_mul, hsg, one_mul, abs_of_pos hδ]; exact half_lt_self hε
  have hdual := Matrix.mem_coneDual_iff.mp (hball hc'_ball) d hd
  have hsingle : d ⬝ᵥ Pi.single j₀ (1 : ℝ) = d j₀ := by
    rw [dotProduct, Finset.sum_eq_single j₀
      (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
    simp
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hsingle] at hdual
  have hneg : sg * (ε / 2) * d j₀ < 0 := by
    dsimp [sg]; split_ifs with hp
    · nlinarith
    · have hj_neg : d j₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj₀
      nlinarith
  linarith

private lemma neg_fin_pos_of_ne_zero {n : ℕ} {α : Type*} [Zero α] (a : Fin n → α) (ha : a ≠ 0) :
    1 ≤ n := by
  by_contra hlt; have hn0 : n = 0 := by omega
  subst hn0; exact ha (funext fun i ↦ Fin.elim0 i)

private lemma polyhedron_snoc_eq_pyramid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ)
    (b_a : ℤ) :
    polyhedron ((Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a)).map (Int.cast : ℤ → ℝ))
      (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) = pyramid A a b b_a := by
  rw [pyramid_def, intPolyhedron_def]

private lemma apex_mem_pyramid_aux {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hPyr : IsPyramid A a b b_a v) :
    v ∈ pyramid A a b b_a := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  exact mem_pyramid_iff.mpr ⟨le_of_eq hPyr'.2.2.1, hPyr'.2.2.2.2.2.le⟩

private lemma sub_mem_nonnegCone_of_mem_pyramid_aux {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v x : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hx : x ∈ pyramid A a b b_a) :
    v - x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  rw [Matrix.mem_nonnegCone_iff, Matrix.mulVec_sub, sub_nonneg, hPyr'.2.2.1]
  exact (mem_pyramid_iff.mp hx).1

end Helpers

/-! ### Dimension positivity, nonsingularity, and `2 ≤ |det A|` -/

section SimplexBasic

/-- Every `IsSimplexPyramid` has `1 ≤ n`, `A.det ≠ 0`, and nonempty interior of `C(A)`. -/
theorem simplex_pyramid_pos_and_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v) :
    1 ≤ n ∧ A.det ≠ 0 ∧ (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty := by
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hn : 1 ≤ n := neg_fin_pos_of_ne_zero a hPyr'.2.2.2.1
  have hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin :=
    (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hPyr'.2.1)
  have hdet : A.det ≠ 0 := fun h0 ↦ by
    have h0R : (A.map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [det_map_intCast (R := ℝ), h0, Int.cast_zero]
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0R
    exact hw_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hw0))
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hdetR : A_R.det ≠ 0 := by
    rw [show A_R = A.map (Int.cast : ℤ → ℝ) from rfl, det_map_intCast (R := ℝ)]
    exact Int.cast_ne_zero.mpr hdet
  let x₀ : Fin n → ℝ := A_R⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have hx₀ : x₀ ∈ interior A_R.nonnegCone := by
    rw [Matrix.mem_interior_nonnegCone_iff]
    intro i _
    have hmul : (A_R *ᵥ x₀) i = 1 := by
      dsimp only [x₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A_R hdetR.isUnit, Matrix.one_mulVec]
    rw [hmul]; exact zero_lt_one
  exact ⟨hn, hdet, ⟨x₀, hx₀⟩⟩

/-- For a lattice-free simplex pyramid `P(A, a, b, b_a)`, we have `1 ≤ n`, `A.det ≠ 0`,
`2 ≤ A.det.natAbs`, and `(interior C(A)).Nonempty`. -/
theorem simplex_pyramid_pos_and_two_le_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    1 ≤ n ∧ A.det ≠ 0 ∧ 2 ≤ A.det.natAbs ∧
      (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty := by
  obtain ⟨hn, hdet, hint⟩ := simplex_pyramid_pos_and_det_ne_zero hSimp
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have h2 : 2 ≤ A.det.natAbs := by
    rw [← colMinorGcd_eq_natAbs_det A]
    exact two_le_colMinorGcd_of_isLatticeFree_pyramid hPyr hlf
  exact ⟨hn, hdet, h2, hint⟩

end SimplexBasic

/-! ### Simplex vertices, convex hull, facet rows, and facet width bounds -/

section SimplexVertices

private lemma simplex_vertices_mem_and_hull {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v) :
    let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    let hRay := fun i : Fin n ↦ B_R.col i
    let μ := fun i : Fin n ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i)
    let lam := fun i : Fin n ↦ ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / μ i
    let w := fun i : Fin n ↦ v - lam i • hRay i
    (∀ i : Fin n, 0 < μ i ∧ 0 < lam i) ∧
      (∀ i : Fin n, w i ∈ pyramid A a b b_a ∧ (fun j ↦ (a j : ℝ)) ⬝ᵥ w i = (b_a : ℝ)) ∧
      pyramid A a b b_a = convexHull ℝ (insert v (Set.range w)) := by
  intro B_R hRay μ lam w
  obtain ⟨_, hdet, _⟩ := simplex_pyramid_pos_and_det_ne_zero hSimp
  have hFull := isSimplexPyramid_def A a b b_a v ▸ hSimp
  obtain ⟨hPyr, ha_int⟩ := isFullDimPyramid_def A a b b_a v ▸ hFull
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  obtain ⟨hAB_R, hBA_R⟩ := inv_ratCast_mul_eq_one hdet
  have hAhRay : ∀ i : Fin n, A_R *ᵥ hRay i = Pi.single i (1 : ℝ) :=
    mulVec_col_inv_eq_single hdet
  have hhRay_C : ∀ i : Fin n, hRay i ∈ A_R.nonnegCone := fun i ↦
    Matrix.mem_nonnegCone_iff.mpr fun k ↦ by
      rw [hAhRay i]; by_cases hki : k = i <;> simp [hki]
  have hhRay_ne : ∀ i : Fin n, hRay i ≠ 0 := fun i h0 ↦ by
    have h1 := congrFun (hAhRay i) i
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  have hgap : 0 < (b_a : ℝ) - aR ⬝ᵥ v := sub_pos.mpr hPyr'.2.2.2.2.2
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i ↦ by
    have hpos := pos_dot_of_mem_interior_coneDual ha_int (hhRay_C i) (hhRay_ne i)
    rwa [show hRay i ⬝ᵥ (fun j ↦ -(a j : ℝ)) = μ i by simp [μ, dotProduct, mul_comm]] at hpos
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ div_pos hgap (hμ_pos i)
  have hw_mem : ∀ i : Fin n, w i ∈ pyramid A a b b_a ∧ aR ⬝ᵥ w i = (b_a : ℝ) := fun i ↦ by
    have hAw : A_R *ᵥ w i ≤ fun k ↦ (b k : ℝ) := fun k ↦ by
      rw [show w i = v - lam i • hRay i from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, congrFun hPyr'.2.2.1 k, hAhRay i]
      by_cases hki : k = i
      · subst hki; simp only [Pi.single_eq_same, mul_one]; linarith [hlam_pos k]
      · simp [hki]
    have haw : aR ⬝ᵥ w i = (b_a : ℝ) := by
      rw [show w i = v - lam i • hRay i from rfl, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hmul : lam i * -(aR ⬝ᵥ hRay i) = (b_a : ℝ) - aR ⬝ᵥ v :=
        div_mul_cancel₀ _ (hμ_pos i).ne'
      linarith
    exact ⟨mem_pyramid_iff.mpr ⟨hAw, haw.le⟩, haw⟩
  have hsub1 : convexHull ℝ (insert v (Set.range w)) ⊆ pyramid A a b b_a := by
    rw [pyramid_def, intPolyhedron_def]
    refine convexHull_min ?_ (convex_polyhedron _ _)
    rintro x (rfl | ⟨i, rfl⟩)
    · exact (intPolyhedron_def _ _ ▸ pyramid_def A a b b_a ▸ apex_mem_pyramid_aux hPyr)
    · exact (intPolyhedron_def _ _ ▸ pyramid_def A a b b_a ▸ (hw_mem i).1)
  have hsub2 : pyramid A a b b_a ⊆ convexHull ℝ (insert v (Set.range w)) := by
    intro x hx
    let s : Fin n → ℝ := A_R *ᵥ (v - x)
    have hs_nn : ∀ i : Fin n, 0 ≤ s i := Matrix.mem_nonnegCone_iff.mp
      (sub_mem_nonnegCone_of_mem_pyramid_aux hPyr hx)
    have hvx_eq : v - x = ∑ i : Fin n, s i • hRay i := by
      rw [sum_smul_col_eq_mulVec B_R s]
      dsimp only [s]
      rw [Matrix.mulVec_mulVec, hBA_R, Matrix.one_mulVec]
    have hax : aR ⬝ᵥ x = aR ⬝ᵥ v + ∑ i : Fin n, s i * μ i := by
      have hx_eq : x = v - ∑ i : Fin n, s i • hRay i := by rw [← hvx_eq]; abel
      conv_lhs => rw [hx_eq]
      rw [dotProduct_sub, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
      have hsub_eq : -∑ i : Fin n, s i * (aR ⬝ᵥ hRay i) = ∑ i : Fin n, s i * μ i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μ, aR]; ring
      linarith
    have hsum_le : ∑ i : Fin n, s i * μ i ≤ (b_a : ℝ) - aR ⬝ᵥ v := by
      have hx_le := (mem_pyramid_iff.mp hx).2
      linarith
    let α : Fin n → ℝ := fun i ↦ (s i * μ i) / ((b_a : ℝ) - aR ⬝ᵥ v)
    let α₀ : ℝ := 1 - ∑ i : Fin n, α i
    have hα_nn : ∀ i : Fin n, 0 ≤ α i := fun i ↦
      div_nonneg (mul_nonneg (hs_nn i) (hμ_pos i).le) hgap.le
    have hα_sum_le : ∑ i : Fin n, α i ≤ 1 := by
      have hdiv : ∑ i : Fin n, α i = (∑ i : Fin n, s i * μ i) / ((b_a : ℝ) - aR ⬝ᵥ v) := by
        simp only [α, Finset.sum_div]
      rw [hdiv, div_le_one hgap]; exact hsum_le
    have hα₀_nn : 0 ≤ α₀ := sub_nonneg.mpr hα_sum_le
    let wt : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) α α₀
    let pts : Fin (n + 1) → Fin n → ℝ := Fin.snoc (α := fun _ ↦ Fin n → ℝ) w v
    have hwt_nn : ∀ k ∈ Finset.univ, 0 ≤ wt k := fun k _ ↦
      Fin.lastCases (by simpa [wt] using hα₀_nn) (fun i ↦ by simpa [wt] using hα_nn i) k
    have hwt_sum : ∑ k : Fin (n + 1), wt k = 1 := by
      rw [Fin.sum_univ_castSucc]; simp [wt, α₀]
    have hpts_mem : ∀ k ∈ Finset.univ, pts k ∈ insert v (Set.range w) := fun k _ ↦
      Fin.lastCases (by simp [pts]) (fun i ↦ by simp [pts]) k
    have hcm : Finset.univ.centerMass wt pts = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt_sum, Fin.sum_univ_castSucc]
      simp only [wt, pts, Fin.snoc_castSucc, Fin.snoc_last]
      have hsum_w : ∑ i : Fin n, α i • w i =
          (∑ i : Fin n, α i) • v - ∑ i : Fin n, s i • hRay i := by
        have hterm (i : Fin n) : α i • w i = α i • v - s i • hRay i := by
          dsimp only [w, α, lam]
          rw [smul_sub, smul_smul]
          have hmul : ((s i * μ i) / ((b_a : ℝ) - aR ⬝ᵥ v)) *
              (((b_a : ℝ) - aR ⬝ᵥ v) / μ i) = s i := by
            field_simp [hgap.ne', (hμ_pos i).ne']
          rw [hmul]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsum_w]
      calc (∑ i : Fin n, α i) • v - ∑ i : Fin n, s i • hRay i + α₀ • v
          = ((∑ i : Fin n, α i) + α₀) • v - ∑ i : Fin n, s i • hRay i := by
            rw [add_smul]; abel
        _ = v - (v - x) := by simp [α₀, hvx_eq]
        _ = x := sub_sub_cancel v x
    exact hcm ▸ Finset.centerMass_mem_convexHull Finset.univ hwt_nn (by linarith) hpts_mem
  exact ⟨fun i ↦ ⟨hμ_pos i, hlam_pos i⟩, hw_mem, Set.Subset.antisymm hsub2 hsub1⟩

private lemma simplex_facetRow_castSucc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hdet : A.det ≠ 0)
    (hw_mem : ∀ i : Fin n, v - ((((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) /
      (-((fun j ↦ (a j : ℝ)) ⬝ᵥ
        (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i))) •
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i) ∈ pyramid A a b b_a)
    (hlam_pos : ∀ i : Fin n, 0 < ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) /
      (-((fun j ↦ (a j : ℝ)) ⬝ᵥ
        (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i)))
    (k : Fin n) :
    IsFacetRow (Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a))
      (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) k.castSucc := by
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let M : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a)
  let bM : Fin (n + 1) → ℝ := fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
  let hRay : Fin n → Fin n → ℝ := fun i ↦ B_R.col i
  let μ : Fin n → ℝ := fun i ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i)
  let lam : Fin n → ℝ := fun i ↦ ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / μ i
  let w : Fin n → Fin n → ℝ := fun i ↦ v - lam i • hRay i
  have hM_row : M k.castSucc = A k := Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℤ) a A k
  have hbM_row : bM k.castSucc = (b k : ℝ) := by
    dsimp [bM]; rw [Fin.snoc_castSucc (α := fun _ ↦ ℤ) b_a b k]
  have hAk_ne : M k.castSucc ≠ 0 := by
    rw [hM_row]; intro h0; exact hdet (Matrix.det_eq_zero_of_row_eq_zero k (congrFun h0))
  have hF_eq : {x ∈ polyhedron (M.map (Int.cast : ℤ → ℝ)) bM |
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) k.castSucc = bM k.castSucc} =
      {x ∈ pyramid A a b b_a | (A_R *ᵥ x) k = (b k : ℝ)} := by
    ext x
    have hdot : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) k.castSucc = (A_R *ᵥ x) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hM_row]; rfl
    rw [Set.mem_sep_iff, Set.mem_sep_iff, polyhedron_snoc_eq_pyramid, hdot, hbM_row]
  let F := {x ∈ polyhedron (M.map (Int.cast : ℤ → ℝ)) bM |
    ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) k.castSucc = bM k.castSucc}
  have hF_mem (x : Fin n → ℝ) : x ∈ F ↔ x ∈ pyramid A a b b_a ∧ (A_R *ᵥ x) k = (b k : ℝ) := by
    dsimp only [F]; rw [hF_eq]; rfl
  have hv_F : v ∈ F := (hF_mem v).mpr ⟨apex_mem_pyramid_aux hPyr, congrFun hPyr'.2.2.1 k⟩
  have hAhRay : ∀ i : Fin n, A_R *ᵥ hRay i = Pi.single i (1 : ℝ) :=
    mulVec_col_inv_eq_single hdet
  have hw_F : ∀ j : Fin n, j ≠ k → w j ∈ F := fun j hjk ↦ (hF_mem _).mpr ⟨hw_mem j, by
    rw [show w j = v - lam j • hRay j from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, congrFun hPyr'.2.2.1 k, hAhRay j,
      Pi.single_eq_of_ne hjk.symm, mul_zero, sub_zero]⟩
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (A_R *ᵥ x) k
      map_add' := fun x y ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
  have hφ_surj : Function.Surjective φ := fun r ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, A_R k j₀ ≠ 0 :=
      Function.ne_iff.mp fun h0 ↦ hAk_ne (by
        rw [hM_row]; ext j; exact Int.cast_eq_zero.mp (congrFun h0 j))
    refine ⟨(r / A_R k j₀) • Pi.single j₀ (1 : ℝ), ?_⟩
    have h1 : φ (Pi.single j₀ (1 : ℝ)) = A_R k j₀ := by
      dsimp [φ]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      simp
    rw [map_smul, smul_eq_mul, h1, div_mul_cancel₀ _ hj₀]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  have hdir_eq : (affineSpan ℝ F).direction = LinearMap.ker φ := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [hF_mem] at hx hy
      change φ (x -ᵥ y) = 0
      rw [vsub_eq_sub, map_sub, show φ x = (b k : ℝ) from hx.2,
        show φ y = (b k : ℝ) from hy.2, sub_self]
    · intro z hz
      change (A_R *ᵥ z) k = 0 at hz
      let c : Fin n → ℝ := A_R *ᵥ z
      have hz_eq : z = ∑ j : Fin n, c j • hRay j := by
        rw [sum_smul_col_eq_mulVec B_R c]
        dsimp only [c]; rw [Matrix.mulVec_mulVec, (inv_ratCast_mul_eq_one hdet).2,
          Matrix.one_mulVec]
      rw [hz_eq]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; have hck : c j = 0 := hz; rw [hck, zero_smul]; exact Submodule.zero_mem _
      · have hray_mem : hRay j ∈ vectorSpan ℝ F := by
          have hsub : hRay j = (lam j)⁻¹ • (v -ᵥ w j) := by
            rw [vsub_eq_sub, show w j = v - lam j • hRay j from rfl, sub_sub_cancel,
              inv_smul_smul₀ (hlam_pos j).ne']
          rw [hsub]
          exact Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hv_F (hw_F j hjk))
        exact Submodule.smul_mem _ _ hray_mem
  rw [isFacetRow_iff]
  exact ⟨hAk_ne, ⟨v, hv_F⟩, hdir_eq ▸ hker_dim⟩

private lemma simplex_facetRow_last {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hn : 1 ≤ n) (hdet : A.det ≠ 0)
    (hw_mem : ∀ i : Fin n, v - ((((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) /
      (-((fun j ↦ (a j : ℝ)) ⬝ᵥ
        (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i))) •
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i) ∈ pyramid A a b b_a)
    (hw_dot : ∀ i : Fin n, (fun j ↦ (a j : ℝ)) ⬝ᵥ (v - ((((b_a : ℝ) -
      (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (-((fun j ↦ (a j : ℝ)) ⬝ᵥ
        (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i))) •
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i)) = (b_a : ℝ))
    (hμ_pos : ∀ i : Fin n, 0 < -((fun j ↦ (a j : ℝ)) ⬝ᵥ
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i)) :
    IsFacetRow (Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a))
      (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) (Fin.last n) := by
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let M : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a)
  let bM : Fin (n + 1) → ℝ := fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
  let hRay : Fin n → Fin n → ℝ := fun i ↦ B_R.col i
  let μ : Fin n → ℝ := fun i ↦ -(aR ⬝ᵥ hRay i)
  let lam : Fin n → ℝ := fun i ↦ ((b_a : ℝ) - aR ⬝ᵥ v) / μ i
  let w : Fin n → Fin n → ℝ := fun i ↦ v - lam i • hRay i
  have hM_row : M (Fin.last n) = a := Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) a A
  have hbM_row : bM (Fin.last n) = (b_a : ℝ) := by
    dsimp [bM]; rw [Fin.snoc_last (α := fun _ ↦ ℤ) b_a b]
  have hF_eq : {x ∈ polyhedron (M.map (Int.cast : ℤ → ℝ)) bM |
      ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Fin.last n) = bM (Fin.last n)} =
      {x ∈ pyramid A a b b_a | aR ⬝ᵥ x = (b_a : ℝ)} := by
    ext x
    have hdot : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Fin.last n) = aR ⬝ᵥ x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hM_row]
    rw [Set.mem_sep_iff, Set.mem_sep_iff, polyhedron_snoc_eq_pyramid, hdot, hbM_row]
  let F := {x ∈ polyhedron (M.map (Int.cast : ℤ → ℝ)) bM |
    ((M.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Fin.last n) = bM (Fin.last n)}
  have hF_mem (x : Fin n → ℝ) : x ∈ F ↔ x ∈ pyramid A a b b_a ∧ aR ⬝ᵥ x = (b_a : ℝ) := by
    dsimp only [F]; rw [hF_eq]; rfl
  let j₀ : Fin n := ⟨0, hn⟩
  have hw_F : ∀ j : Fin n, w j ∈ F := fun j ↦ (hF_mem _).mpr ⟨hw_mem j, hw_dot j⟩
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ aR ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add aR x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hφ_surj : Function.Surjective φ := fun r ↦ by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, aR k₀ ≠ 0 := Function.ne_iff.mp fun h0 ↦
      hPyr'.2.2.2.1 (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h0 j))
    refine ⟨(r / aR k₀) • Pi.single k₀ (1 : ℝ), ?_⟩
    have h1 : φ (Pi.single k₀ (1 : ℝ)) = aR k₀ := by
      dsimp [φ]
      rw [dotProduct, Finset.sum_eq_single k₀
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
      simp
    rw [map_smul, smul_eq_mul, h1, div_mul_cancel₀ _ hk₀]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  have hgap : (b_a : ℝ) - aR ⬝ᵥ v ≠ 0 := (sub_pos.mpr hPyr'.2.2.2.2.2).ne'
  have hdir_eq : (affineSpan ℝ F).direction = LinearMap.ker φ := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [hF_mem] at hx hy
      change φ (x -ᵥ y) = 0
      rw [vsub_eq_sub, map_sub, show φ x = (b_a : ℝ) from hx.2,
        show φ y = (b_a : ℝ) from hy.2, sub_self]
    · intro z hz
      change aR ⬝ᵥ z = 0 at hz
      let c : Fin n → ℝ := A_R *ᵥ z
      have hz_eq : z = ∑ j : Fin n, c j • hRay j := by
        rw [sum_smul_col_eq_mulVec B_R c]
        dsimp only [c]; rw [Matrix.mulVec_mulVec, (inv_ratCast_mul_eq_one hdet).2,
          Matrix.one_mulVec]
      let t : Fin n → ℝ := fun j ↦ (c j * μ j) / ((b_a : ℝ) - aR ⬝ᵥ v)
      have ht_sum : ∑ j : Fin n, t j = 0 := by
        have hdot_z : ∑ j : Fin n, c j * μ j = 0 := by
          have h1 : aR ⬝ᵥ z = - ∑ j : Fin n, c j * μ j := by
            conv_lhs => rw [hz_eq]
            rw [dotProduct_sum]
            simp only [dotProduct_smul, smul_eq_mul, μ]
            simp [Finset.sum_neg_distrib]
          linarith
        simp only [t, ← Finset.sum_div, hdot_z, zero_div]
      have hz_comb : z = ∑ j : Fin n, (-t j) • (w j -ᵥ w j₀) := by
        have h1 : ∑ j : Fin n, (-t j) • (w j -ᵥ w j₀) =
            -(∑ j : Fin n, t j • w j) + (∑ j : Fin n, t j) • w j₀ := by
          simp_rw [vsub_eq_sub, smul_sub, neg_smul, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib, ← Finset.sum_smul]
          abel
        rw [h1, ht_sum, zero_smul, add_zero]
        have hterm (j : Fin n) : t j • w j = t j • v - c j • hRay j := by
          dsimp only [w, t, lam]
          rw [smul_sub, smul_smul]
          have hmul : ((c j * μ j) / ((b_a : ℝ) - aR ⬝ᵥ v)) *
              (((b_a : ℝ) - aR ⬝ᵥ v) / μ j) = c j := by
            field_simp [hgap]
            exact mul_div_cancel_right₀ (c j) (hμ_pos j).ne'
          rw [hmul]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, ht_sum, zero_smul, zero_sub,
          neg_neg, ← hz_eq]
      rw [hz_comb]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (hw_F j) (hw_F j₀))
  rw [isFacetRow_iff]
  exact ⟨show M (Fin.last n) ≠ 0 by rw [hM_row]; exact hPyr'.2.2.2.1,
    ⟨w j₀, hw_F j₀⟩, hdir_eq ▸ hker_dim⟩

/-- Complete vertex convex-hull description, boundedness, interior nonemptiness, coordinate
widths `w^{A_i}(P) = λ_i`, facet-row certification for all `n + 1` rows, and facet width bounds
for a simplex pyramid `P(A, a, b, b_a)`. -/
theorem simplex_pyramid_vertices_and_facetWidth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v) :
    let B_R : Matrix (Fin n) (Fin n) ℝ :=
      ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    let hRay : Fin n → Fin n → ℝ := fun i ↦ B_R.col i
    let μ : Fin n → ℝ := fun i ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i)
    let lam : Fin n → ℝ := fun i ↦ ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / μ i
    let w : Fin n → Fin n → ℝ := fun i ↦ v - lam i • hRay i
    let M : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a)
    let bM : Fin (n + 1) → ℝ := fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)
    (∀ i : Fin n, 0 < μ i ∧ 0 < lam i) ∧
      pyramid A a b b_a = convexHull ℝ (insert v (Set.range w)) ∧
      Bornology.IsBounded (pyramid A a b b_a) ∧
      (interior (pyramid A a b b_a)).Nonempty ∧
      (∀ i : Fin n, singleWidth (fun j ↦ (A i j : ℝ)) (pyramid A a b b_a) = lam i) ∧
      (∀ i : Fin (n + 1), IsFacetRow M bM i) ∧
      (∀ i : Fin n, facetWidth M bM ≤ lam i) ∧
      facetWidth M bM ≤ singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) := by
  intro B_R hRay μ lam w M bM
  obtain ⟨hn, hdet, hcone_int⟩ := simplex_pyramid_pos_and_det_ne_zero hSimp
  have hFull := isSimplexPyramid_def A a b b_a v ▸ hSimp
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸ hFull).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨hpos, hw_mem, hhull⟩ := simplex_vertices_mem_and_hull hSimp
  have hbdd := isBounded_pyramid_of_isFullDimPyramid hFull
  have hint := (interior_nonnegCone_iff_interior_pyramid hPyr).mp hcone_int
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hAhRay := mulVec_col_inv_eq_single hdet
  have hsingle : ∀ i : Fin n, singleWidth (fun j ↦ (A i j : ℝ)) (pyramid A a b b_a) = lam i := by
    intro i
    let row : Fin n → ℝ := fun j ↦ (A i j : ℝ)
    have hrow_dot (x : Fin n → ℝ) : row ⬝ᵥ x = (A_R *ᵥ x) i := by
      simp [row, A_R, Matrix.mulVec, dotProduct]
    have hlo_all : ∀ x ∈ pyramid A a b b_a, (b i : ℝ) - lam i ≤ row ⬝ᵥ x := by
      intro x hx
      rw [hhull] at hx
      refine convexHull_min (t := {y : Fin n → ℝ | (b i : ℝ) - lam i ≤ row ⬝ᵥ y}) ?_ ?_ hx
      · rintro y (rfl | ⟨k, rfl⟩)
        · rw [Set.mem_ofPred_eq, hrow_dot, congrFun hPyr'.2.2.1 i]
          linarith [(hpos i).2]
        · rw [Set.mem_ofPred_eq]
          change (b i : ℝ) - lam i ≤ row ⬝ᵥ (v - lam k • hRay k)
          rw [hrow_dot, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, congrFun hPyr'.2.2.1 i, hAhRay k]
          by_cases hik : i = k
          · subst hik; rw [Pi.single_eq_same, mul_one]
          · rw [Pi.single_eq_of_ne hik, mul_zero, sub_zero]; linarith [(hpos i).2]
      · intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha12
        rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hcomb : a₁ * ((b i : ℝ) - lam i) + a₂ * ((b i : ℝ) - lam i) = (b i : ℝ) - lam i := by
          rw [← add_mul, ha12, one_mul]
        nlinarith
    have hhi_all : ∀ x ∈ pyramid A a b b_a, row ⬝ᵥ x ≤ (b i : ℝ) := fun x hx ↦ by
      rw [hrow_dot]; exact (mem_pyramid_iff.mp hx).1 i
    have hv_dot : row ⬝ᵥ v = (b i : ℝ) := by
      rw [hrow_dot, congrFun hPyr'.2.2.1 i]
    have hw_dot : row ⬝ᵥ w i = (b i : ℝ) - lam i := by
      rw [hrow_dot, show w i = v - lam i • hRay i from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, congrFun hPyr'.2.2.1 i, hAhRay i,
        Pi.single_eq_same, mul_one]
    have hne_im : ((fun x : Fin n → ℝ ↦ row ⬝ᵥ x) '' pyramid A a b b_a).Nonempty :=
      ⟨row ⬝ᵥ v, v, apex_mem_pyramid_aux hPyr, rfl⟩
    have hsup : sSup ((fun x : Fin n → ℝ ↦ row ⬝ᵥ x) '' pyramid A a b b_a) = (b i : ℝ) :=
      le_antisymm (csSup_le hne_im (by rintro _ ⟨x, hx, rfl⟩; exact hhi_all x hx))
        (le_csSup ⟨(b i : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact hhi_all x hx⟩
          ⟨v, apex_mem_pyramid_aux hPyr, hv_dot⟩)
    have hinf : sInf ((fun y : Fin n → ℝ ↦ row ⬝ᵥ y) '' pyramid A a b b_a) =
        (b i : ℝ) - lam i :=
      le_antisymm (csInf_le ⟨(b i : ℝ) - lam i, by rintro _ ⟨x, hx, rfl⟩; exact hlo_all x hx⟩
          ⟨w i, (hw_mem i).1, hw_dot⟩)
        (le_csInf hne_im (by rintro _ ⟨x, hx, rfl⟩; exact hlo_all x hx))
    rw [singleWidth_apply, hsup, hinf]
    ring
  have hfacet : ∀ i : Fin (n + 1), IsFacetRow M bM i := Fin.lastCases
    (simplex_facetRow_last hSimp hn hdet (fun j ↦ (hw_mem j).1) (fun j ↦ (hw_mem j).2)
      (fun j ↦ (hpos j).1))
    (simplex_facetRow_castSucc hSimp hdet (fun j ↦ (hw_mem j).1) (fun j ↦ (hpos j).2))
  have hpoly_eq : polyhedron (M.map (Int.cast : ℤ → ℝ)) bM = pyramid A a b b_a :=
    polyhedron_snoc_eq_pyramid A a b b_a
  have hbdd' : Bornology.IsBounded (polyhedron (M.map (Int.cast : ℤ → ℝ)) bM) :=
    hpoly_eq ▸ hbdd
  have hne' : (polyhedron (M.map (Int.cast : ℤ → ℝ)) bM).Nonempty :=
    hpoly_eq ▸ ⟨v, apex_mem_pyramid_aux hPyr⟩
  have hfw_i : ∀ i : Fin n, facetWidth M bM ≤ lam i := fun i ↦ by
    have hmem : A i ∈ facetNormals M bM := mem_facetNormals_iff.mpr
      ⟨i.castSucc, hfacet i.castSucc, (Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℤ) a A i).symm⟩
    have h := (latticeWidth_le_facetWidth_le_singleWidth hbdd' hne' hmem).2
    rwa [hpoly_eq, hsingle i] at h
  have hfw_a : facetWidth M bM ≤ singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) := by
    have hmem : a ∈ facetNormals M bM := mem_facetNormals_iff.mpr
      ⟨Fin.last n, hfacet (Fin.last n), (Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) a A).symm⟩
    have h := (latticeWidth_le_facetWidth_le_singleWidth hbdd' hne' hmem).2
    rwa [hpoly_eq] at h
  exact ⟨hpos, hhull, hbdd, hint, hsingle, hfacet, hfw_i, hfw_a⟩

end SimplexVertices

/-! ### Hilbert basis of `(C(A), Λ)` and quotient generation by `hRay` -/

section SimplexHilbertBasis

/-- For the identity matrix `1 : Matrix (Fin n) (Fin n) ℤ`, the Hilbert basis of
`(1.nonnegCone, ℤ^n)` consists precisely of the standard basis vectors `Pi.single i 1`. -/
theorem coneHilbertBasis_one_intLatticeReal (n : ℕ) :
    Optimization.coneHilbertBasis
        ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal (Fin n)) =
      Set.range fun i : Fin n ↦ Pi.single i (1 : ℝ) := by
  let I : Matrix (Fin n) (Fin n) ℤ := 1
  have hI : I.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) :=
    map_one_cast Int.cast Int.cast_zero Int.cast_one n
  ext h
  refine ⟨fun hh ↦ ?_, ?_⟩
  · obtain ⟨hh0, hhC, hhΛ, hirr⟩ := (Optimization.isHilbertBasisElem_iff).mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)
    obtain ⟨z, hz⟩ := Optimization.mem_intLatticeReal_iff.mp hhΛ
    have hz_eq : h = fun j ↦ (z j : ℝ) := hz.symm
    have hz_nn (j : Fin n) : 0 ≤ z j := by
      rw [Matrix.mem_nonnegCone_iff] at hhC
      have hj := hhC j
      rw [hI, Matrix.one_mulVec, hz_eq] at hj
      exact Int.cast_nonneg_iff.mp hj
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, z i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hh0 (by ext j; simp [hz_eq, hall j])
    let e₀ : Fin n → ℤ := Pi.single i₀ 1
    let zr : Fin n → ℤ := z - e₀
    have hC_nn (w : Fin n → ℤ) (hw : ∀ j, 0 ≤ w j) :
        (fun j ↦ (w j : ℝ)) ∈ (I.map (Int.cast : ℤ → ℝ)).nonnegCone := by
      rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec, Pi.le_def]
      exact fun j ↦ Int.cast_nonneg (hw j)
    have he₀_C := hC_nn e₀ fun j ↦ by by_cases hj : j = i₀ <;> simp [e₀, hj]
    have hzr_C := hC_nn zr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [zr, e₀]; have := hz_nn j; omega
      · simp [zr, e₀, hj, hz_nn j]
    have he₀_ne : (fun j ↦ (e₀ j : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 i₀; simp [e₀] at this
    have hsum : h = (fun j ↦ (e₀ j : ℝ)) + (fun j ↦ (zr j : ℝ)) := by
      ext j; simp [hz_eq, zr]
    have hzr0 := (hirr _ _ he₀_C
      (Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints e₀))
      hzr_C (Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints zr))
      hsum).resolve_left he₀_ne
    have hze : z = e₀ := sub_eq_zero.mp <| funext fun j ↦ Int.cast_eq_zero.mp (congrFun hzr0 j)
    refine ⟨i₀, ?_⟩
    rw [hz_eq, hze]
    ext j; by_cases hj : j = i₀ <;> simp [e₀, hj]
  · rintro ⟨i₀, rfl⟩
    rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 i₀; simp at this
    · rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec, Pi.le_def]
      intro j; by_cases hj : j = i₀ <;> simp [hj]
    · rw [Optimization.mem_intLatticeReal_iff]
      refine ⟨Pi.single i₀ 1, funext fun j ↦ ?_⟩
      by_cases hj : j = i₀ <;> simp [Pi.intCastAddMonoidHom_apply, hj]
    · intro z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ hsum
      obtain ⟨w₁, hw₁⟩ := Optimization.mem_intLatticeReal_iff.mp hz₁Λ
      obtain ⟨w₂, hw₂⟩ := Optimization.mem_intLatticeReal_iff.mp hz₂Λ
      have hw1_eq : z₁ = fun j ↦ (w₁ j : ℝ) := hw₁.symm
      have hw2_eq : z₂ = fun j ↦ (w₂ j : ℝ) := hw₂.symm
      have hw1_nn (j : Fin n) : 0 ≤ w₁ j := by
        rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec] at hz₁C
        exact Int.cast_nonneg_iff.mp (hw1_eq ▸ hz₁C j)
      have hw2_nn (j : Fin n) : 0 ≤ w₂ j := by
        rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec] at hz₂C
        exact Int.cast_nonneg_iff.mp (hw2_eq ▸ hz₂C j)
      have hsum_Z (j : Fin n) : (if j = i₀ then (1 : ℤ) else 0) = w₁ j + w₂ j := by
        refine Int.cast_injective (α := ℝ) ?_
        have hj := congrFun hsum j
        rw [hw1_eq, hw2_eq] at hj
        by_cases hij : j = i₀ <;> simpa [hij] using hj
      have hi0 : (1 : ℤ) = w₁ i₀ + w₂ i₀ := by simpa using hsum_Z i₀
      have hother (j : Fin n) (hj : j ≠ i₀) : w₁ j = 0 ∧ w₂ j = 0 := by
        have h : (0 : ℤ) = w₁ j + w₂ j := by simpa [hj] using hsum_Z j
        have := hw1_nn j; have := hw2_nn j; omega
      rcases (by have := hw1_nn i₀; have := hw2_nn i₀; omega : w₁ i₀ = 0 ∨ w₂ i₀ = 0) with
        h1 | h2
      · left; ext j; rw [hw1_eq]; by_cases hj : j = i₀
        · simp [hj, h1]
        · simp [(hother j hj).1]
      · right; ext j; rw [hw2_eq]; by_cases hj : j = i₀
        · simp [hj, h2]
        · simp [(hother j hj).2]

/-- For nonsingular square `A : Matrix (Fin n) (Fin n) ℤ`, the Hilbert basis of
`(C(A), rhsLattice A)` equals the set of columns of `(A.map ℚ)⁻¹`. -/
theorem coneHilbertBasis_rhsLattice_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) :
    let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A) =
      Set.range fun i : Fin n ↦ B_R.col i := by
  intro B_R
  let B_Q : Matrix (Fin n) (Fin n) ℚ := (A.map (Int.cast : ℤ → ℚ))⁻¹
  have hB : IsLatticeBasis (rhsLattice A) B_R := (isLatticeBasis_inv_of_det_ne_zero hdet).1
  have hAQ : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [det_map_intCast (R := ℚ)]; exact Int.cast_ne_zero.mpr hdet
  have hAB : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℚ) =
      A.map (Int.cast : ℤ → ℚ) * B_Q := by
    rw [map_one_cast Int.cast Int.cast_zero Int.cast_one n,
      (Matrix.mul_nonsing_inv _ (Ne.isUnit hAQ)).symm]
  rw [coneHilbertBasis_rhsLattice_eq_image_of_isLatticeBasis hB hAB,
    coneHilbertBasis_one_intLatticeReal n]
  ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun i ↦ Eq.congr_left ?_
  ext j
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp [B_R]

/-- The quotient `rhsLattice A / intLattice n` is generated by the images of the columns of
`B_R = ((A.map ℚ)⁻¹).map ℝ`. -/
theorem rhsLattice_closure_hRay_quotient {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) :
    let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
    let q : ↥(rhsLattice A) →+ G := QuotientAddGroup.mk' _
    let H : Set G := q '' {x : ↥(rhsLattice A) | ∃ i : Fin n, (x : Fin n → ℝ) = B_R.col i}
    AddSubgroup.closure H = ⊤ := by
  intro B_R G q H
  have hB := isLatticeBasis_def (rhsLattice A) B_R ▸ (isLatticeBasis_inv_of_det_ne_zero hdet).1
  have hcol_mem : ∀ i : Fin n, B_R.col i ∈ rhsLattice A := fun i ↦ by
    rw [← SetLike.mem_coe, hB.2]
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp
  rw [eq_top_iff]; intro g _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ g
  obtain ⟨z, hz⟩ := (hB.2 ▸ SetLike.mem_coe.mpr x.2 : ∃ z : Fin n → ℤ, _)
  have hx_eq : x = ∑ i : Fin n, z i • (⟨B_R.col i, hcol_mem i⟩ : ↥(rhsLattice A)) := by
    apply Subtype.ext
    change (x : Fin n → ℝ) = (rhsLattice A).subtype
      (∑ i : Fin n, z i • (⟨B_R.col i, hcol_mem i⟩ : ↥(rhsLattice A)))
    dsimp only at hz
    rw [map_sum, ← hz, ← sum_smul_col_eq_mulVec B_R (fun i ↦ (z i : ℝ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext k; simp [zsmul_eq_mul]
  rw [hx_eq, map_sum]
  refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
  rw [map_zsmul]
  refine AddSubgroup.zsmul_mem (AddSubgroup.closure H) (AddSubgroup.subset_closure ?_) _
  exact ⟨⟨B_R.col i, hcol_mem i⟩, Set.mem_ofPred_eq.mpr ⟨i, rfl⟩, rfl⟩

end SimplexHilbertBasis

end Papers.arxiv_2110_02893
