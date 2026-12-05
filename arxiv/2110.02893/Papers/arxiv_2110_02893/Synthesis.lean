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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_02893.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_02893.BimodularCones
import Papers.arxiv_2110_02893.FewRowsAndExamples
import Papers.arxiv_2110_02893.LatticeDetAndDualBound
import Papers.arxiv_2110_02893.Pyramids
import Papers.arxiv_2110_02893.SimplicialAndTransform
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Synthesis Results for Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`)

This module assembles the headline synthesis results and concrete non-vacuity witnesses for
"On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases" (`arXiv:2110.02893`,
*SIAM J. Discrete Math.* 36(3), 1895–1911, 2022) under standard Lean axioms.

## Main declarations

- `coneSatisfiesSHC_of_minors_in_zero_k_two_k`, `coneSatisfiesSHC_of_theorem1_1`:
  Theorem 1.1, establishing the Strong Hilbert Basis Conjecture when
  `m ≤ n + 1` or when all `n × n` minors lie in `{0, ±k, ±2k}` for some `k ≥ 1`.
- `facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor`,
  `facetWidthPyramid_le_sub_two_of_minors_half_maxFullColMinor`,
  `facetWidthPyramid_le_sub_two_of_cor1_7`:
  Corollary 1.7, establishing `w^a(P) ≤ Δ - 2` for lattice-free
  pyramids when `Δ(A)` is prime or all `n × n` minors lie in `{0, ±Δ(A)/2, ±Δ(A)}`.
- `coneSatisfiesSHC_fin_two`: unconditional validity of SHC for all two-dimensional cones (`n = 2`).
- `hilbertBasisHeight_normalized_le_primitive`: monotonicity comparison showing that the normalized
  Hilbert basis height is bounded above by the primitive Hilbert basis height.
- `nonvacuity_theorem1_4_bimodular`, `nonvacuity_cor1_7_prime_pyramid`: concrete non-vacuity
  witnesses inhabiting the bimodular Hilbert-basis characterization and prime-minor pyramid bound.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Section 1: Theorem 1.1 (`coneSatisfiesSHC_of_theorem1_1`) -/

section Theorem11

/-- If a full-column-rank integer matrix `A` has all `n × n` minors in `{0, ±k, ±2k}` for some
positive integer `k`, then `C(A)` satisfies the Strong Hilbert Basis Conjecture. -/
theorem coneSatisfiesSHC_of_minors_in_zero_k_two_k {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {k : ℕ} (hk : 1 ≤ k)
    (hminors : ∀ e : Fin n ↪ Fin m,
      (A.submatrix e id).det ∈
        ({0, (k : ℤ), -(k : ℤ), 2 * (k : ℤ), -(2 * (k : ℤ))} : Set ℤ)) :
    Optimization.ConeSatisfiesSHC A := by
  obtain ⟨A', B, hA'_gcd, hB_det, hrA', hfac⟩ := exists_colMinorGcd_eq_one_factorization hr
  have hk_dvd : k ∣ A.colMinorGcd := Matrix.dvd_colMinorGcd_iff.mpr fun e ↦ by
    rcases hminors e with h | h | h | h | h
    · exact h ▸ dvd_zero _
    · exact h ▸ dvd_rfl
    · exact h ▸ dvd_neg.mpr dvd_rfl
    · exact h ▸ dvd_mul_left (k : ℤ) 2
    · exact h ▸ dvd_neg.mpr (dvd_mul_left (k : ℤ) 2)
  have hgcd_eq : A.colMinorGcd = B.det.natAbs := by
    rw [hfac, Matrix.colMinorGcd_mul_right, hA'_gcd, mul_one]
  have hk_le_det : (k : ℤ) ≤ |B.det| := by
    have hk_le : k ≤ B.det.natAbs :=
      hgcd_eq ▸ Nat.le_of_dvd (Matrix.colMinorGcd_pos_of_rank_eq hr) hk_dvd
    rw [← Int.natCast_natAbs]; exact_mod_cast hk_le
  have hmax_le : A.maxFullColMinor ≤ 2 * (k : ℤ) := by
    classical
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨by omega, fun e _ ↦ ?_⟩
    rcases hminors e with h | h | h | h | h
    · rw [h, abs_zero]; omega
    · rw [h, abs_of_nonneg (Nat.cast_nonneg k)]; omega
    · rw [h, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]; omega
    · rw [h, abs_of_nonneg (by omega)]
    · rw [h, abs_neg, abs_of_nonneg (by omega)]
  have hmax_fac : A.maxFullColMinor = |B.det| * A'.maxFullColMinor := by
    rw [hfac, Matrix.maxFullColMinor_mul_right]
  have hA'_le2 : A'.maxFullColMinor ≤ 2 :=
    le_of_mul_le_mul_left (by nlinarith : |B.det| * A'.maxFullColMinor ≤ |B.det| * 2)
      (abs_pos.mpr hB_det)
  exact hfac ▸ coneSatisfiesSHC_mul_right hB_det hrA'
    (coneSatisfiesSHC_of_maxFullColMinor_le_two hrA' hA'_le2)

/-- Every full-column-rank integer matrix `A` with either `m ≤ n + 1` or all `n × n` minors in
`{0, ±k, ±2k}` for some `k ≥ 1` satisfies the Strong Hilbert Basis Conjecture. -/
theorem coneSatisfiesSHC_of_theorem1_1 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (h : m ≤ n + 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ ∀ e : Fin n ↪ Fin m,
      (A.submatrix e id).det ∈
        ({0, (k : ℤ), -(k : ℤ), 2 * (k : ℤ), -(2 * (k : ℤ))} : Set ℤ)) :
    Optimization.ConeSatisfiesSHC A := by
  rcases h with hmn | ⟨k, hk, hminors⟩
  · exact coneSatisfiesSHC_of_card_le_add_one hmn hr
  · exact coneSatisfiesSHC_of_minors_in_zero_k_two_k hr hk hminors

end Theorem11

/-! ### Section 2: Corollary 1.7 (`facetWidthPyramid_le_sub_two_of_cor1_7`) -/

section Corollary17

private lemma maxFullColMinor_mul_colMinorGcd_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) :
    AB.maxFullColMinor * (A.colMinorGcd : ℤ) = A.maxFullColMinor := by
  have hgcd_pos : (0 : ℝ) < (A.colMinorGcd : ℝ) :=
    Nat.cast_pos.mpr (Matrix.colMinorGcd_pos_of_rank_eq hr)
  have hAB_R : AB.map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simpa [Matrix.mul_apply] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hAB i) j)
  have hdet_B : |(B.map (Rat.cast : ℚ → ℝ)).det| = (A.colMinorGcd : ℝ)⁻¹ :=
    (latticeDet_def _).symm ▸ latticeDet_eq_inv_colMinorGcd_of_isLatticeBasis hm hr hB
  have hmax_R : (AB.maxFullColMinor : ℝ) = (A.colMinorGcd : ℝ)⁻¹ * (A.maxFullColMinor : ℝ) := by
    rw [← Matrix.maxFullColMinor_map_intCast AB, hAB_R, Matrix.maxFullColMinor_mul_right,
      hdet_B, Matrix.maxFullColMinor_map_intCast]
  have hmul_R : (AB.maxFullColMinor : ℝ) * (A.colMinorGcd : ℝ) = (A.maxFullColMinor : ℝ) := by
    rw [hmax_R, mul_comm ((A.colMinorGcd : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hgcd_pos.ne', mul_one]
  exact_mod_cast hmul_R

private lemma facetWidthPyramid_le_sub_two_of_maxFullColMinor_le_two_mul_gcd {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v)
    (hint : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hle : A.maxFullColMinor ≤ 2 * (A.colMinorGcd : ℤ)) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨B, _, _, _, hB, _, _⟩ := exists_rat_latticeBasis_rhsLattice A hPyr'.1 hPyr'.2.1
  obtain ⟨AB, hAB, hAB_rank⟩ := exists_int_mul_of_isLatticeBasis_rhsLattice hPyr'.1 hPyr'.2.1 hB
  have hmul := maxFullColMinor_mul_colMinorGcd_eq hPyr'.1 hPyr'.2.1 hB hAB
  have hgcd_pos : (0 : ℤ) < (A.colMinorGcd : ℤ) :=
    Nat.cast_pos.mpr (Matrix.colMinorGcd_pos_of_rank_eq hPyr'.2.1)
  have hAB_le2 : AB.maxFullColMinor ≤ 2 := by nlinarith
  exact facetWidthPyramid_le_sub_two_of_coneSatisfiesSHC hPyr hlf hint hB hAB
    (coneSatisfiesSHC_of_maxFullColMinor_le_two hAB_rank hAB_le2)

/-- For any lattice-free pyramid `P(A, a, b, b_a)` whose cone `C(A)` has nonempty interior and
whose maximal column minor `Δ(A)` is prime, the facet width satisfies `w^a(P) ≤ Δ - 2`. -/
theorem facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v)
    (hint : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hprime : Nat.Prime A.maxFullColMinor.natAbs) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have h2 : 2 ≤ A.colMinorGcd := two_le_colMinorGcd_of_isLatticeFree_pyramid hPyr hlf
  have hdvd : A.colMinorGcd ∣ A.maxFullColMinor.natAbs :=
    Int.natCast_dvd.mp A.colMinorGcd_dvd_maxFullColMinor
  have hgcd_eq : A.colMinorGcd = A.maxFullColMinor.natAbs :=
    (hprime.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
  have habs : (A.maxFullColMinor.natAbs : ℤ) = A.maxFullColMinor :=
    Int.natAbs_of_nonneg A.maxFullColMinor_nonneg
  exact facetWidthPyramid_le_sub_two_of_maxFullColMinor_le_two_mul_gcd hPyr hint hlf (by omega)

/-- For any lattice-free pyramid `P(A, a, b, b_a)` whose cone `C(A)` has nonempty interior and all
of whose `n × n` column minors lie in `{0, ±Δ(A)/2, ±Δ(A)}`, the facet width satisfies
`w^a(P) ≤ Δ - 2`. -/
theorem facetWidthPyramid_le_sub_two_of_minors_half_maxFullColMinor {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v)
    (hint : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hminors : ∀ e : Fin n ↪ Fin m,
      ((A.submatrix e id).det : ℚ) ∈
        ({0, (A.maxFullColMinor : ℚ) / 2, -(A.maxFullColMinor : ℚ) / 2,
          (A.maxFullColMinor : ℚ), -(A.maxFullColMinor : ℚ)} : Set ℚ)) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hgcd_pos : 0 < A.colMinorGcd := Matrix.colMinorGcd_pos_of_rank_eq hPyr'.2.1
  have hΔ_eq : (A.maxFullColMinor.natAbs : ℤ) = A.maxFullColMinor :=
    Int.natAbs_of_nonneg A.maxFullColMinor_nonneg
  have hle : A.maxFullColMinor ≤ 2 * (A.colMinorGcd : ℤ) := by
    by_cases heven : 2 ∣ A.maxFullColMinor.natAbs
    · obtain ⟨k, hk⟩ := heven
      have hΔ_k : A.maxFullColMinor = 2 * (k : ℤ) := by omega
      have hk_dvd : k ∣ A.colMinorGcd := Matrix.dvd_colMinorGcd_iff.mpr fun e ↦ by
        have he := hminors e
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hΔ_k, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast] at he
        rcases he with h | h | h | h | h
        · have hz : (A.submatrix e id).det = 0 := by exact_mod_cast h
          exact hz ▸ dvd_zero _
        · have hz : (A.submatrix e id).det = (k : ℤ) := by
            exact_mod_cast (show ((A.submatrix e id).det : ℚ) = (k : ℚ) by linarith)
          exact hz ▸ dvd_rfl
        · have hz : (A.submatrix e id).det = -(k : ℤ) := by
            exact_mod_cast (show ((A.submatrix e id).det : ℚ) = -(k : ℚ) by linarith)
          exact hz ▸ dvd_neg.mpr dvd_rfl
        · have hz : (A.submatrix e id).det = 2 * (k : ℤ) := by
            exact_mod_cast (show ((A.submatrix e id).det : ℚ) = 2 * (k : ℚ) by linarith)
          exact hz ▸ dvd_mul_left (k : ℤ) 2
        · have hz : (A.submatrix e id).det = -(2 * (k : ℤ)) := by
            exact_mod_cast (show ((A.submatrix e id).det : ℚ) = -(2 * (k : ℚ)) by linarith)
          exact hz ▸ dvd_neg.mpr (dvd_mul_left (k : ℤ) 2)
      have hk_le : k ≤ A.colMinorGcd := Nat.le_of_dvd hgcd_pos hk_dvd
      omega
    · have hΔ_dvd : A.maxFullColMinor.natAbs ∣ A.colMinorGcd :=
        Matrix.dvd_colMinorGcd_iff.mpr fun e ↦ by
          have he := hminors e
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with h | h | h | h | h
          · have hz : (A.submatrix e id).det = 0 := by exact_mod_cast h
            exact hz ▸ dvd_zero _
          · exfalso
            have hz : 2 * (A.submatrix e id).det = A.maxFullColMinor := by
              exact_mod_cast (show (2 * (A.submatrix e id).det : ℚ) = (A.maxFullColMinor : ℚ) by
                linarith)
            exact heven ⟨((A.submatrix e id).det).natAbs, by omega⟩
          · exfalso
            have hz : 2 * (A.submatrix e id).det = -A.maxFullColMinor := by
              exact_mod_cast (show (2 * (A.submatrix e id).det : ℚ) = -(A.maxFullColMinor : ℚ) by
                linarith)
            exact heven ⟨((A.submatrix e id).det).natAbs, by omega⟩
          · have hz : (A.submatrix e id).det = A.maxFullColMinor := by exact_mod_cast h
            rw [hz, hΔ_eq]
          · have hz : (A.submatrix e id).det = -A.maxFullColMinor := by exact_mod_cast h
            rw [hz, hΔ_eq]; exact dvd_neg.mpr dvd_rfl
      have hΔ_le : A.maxFullColMinor.natAbs ≤ A.colMinorGcd := Nat.le_of_dvd hgcd_pos hΔ_dvd
      omega
  exact facetWidthPyramid_le_sub_two_of_maxFullColMinor_le_two_mul_gcd hPyr hint hlf hle

/-- Combined facet-width bound `w^a(P) ≤ Δ - 2` for lattice-free pyramids whose maximal column
minor `Δ(A)` is prime or whose `n × n` column minors all lie in `{0, ±Δ(A)/2, ±Δ(A)}`. -/
theorem facetWidthPyramid_le_sub_two_of_cor1_7 {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v)
    (hint : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (h : Nat.Prime A.maxFullColMinor.natAbs ∨
      ∀ e : Fin n ↪ Fin m,
        ((A.submatrix e id).det : ℚ) ∈
          ({0, (A.maxFullColMinor : ℚ) / 2, -(A.maxFullColMinor : ℚ) / 2,
            (A.maxFullColMinor : ℚ), -(A.maxFullColMinor : ℚ)} : Set ℚ)) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  rcases h with hprime | hminors
  · exact facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor hPyr hint hlf hprime
  · exact facetWidthPyramid_le_sub_two_of_minors_half_maxFullColMinor hPyr hint hlf hminors

end Corollary17

/-! ### Section 3: Two-dimensional cones (`coneSatisfiesSHC_fin_two`) -/

section DimTwoSHC

private lemma coneSatisfiesSHC_of_primitiveRayGens_subsingleton {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hsub : A.primitiveRayGens.Subsingleton) :
    Optimization.ConeSatisfiesSHC A := by
  have hinj := mulVecLin_injective_of_rank_eq hr
  rw [Optimization.coneSatisfiesSHC_iff]
  intro h hh
  have hh' := Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)
  have hh_hull : h ∈ PointedCone.hull ℝ A.normalizedRayGensReal := by
    rw [Matrix.hull_normalizedRayGensReal_eq hinj, Matrix.mem_nonnegPointedCone_iff]
    exact Matrix.mem_nonnegCone_iff.mp hh'.2.1
  rcases A.primitiveRayGens.eq_empty_or_nonempty with hemp | ⟨r, hr_mem⟩
  · have hnorm_emp : A.normalizedRayGensReal = ∅ := by
      simp [Matrix.normalizedRayGensReal_def, Matrix.normalizedRayGens_def, hemp]
    rw [hnorm_emp] at hh_hull
    obtain ⟨w, hw_supp, -, hw_sum⟩ := PointedCone.mem_hull_set.mp hh_hull
    have h0 : h = 0 := hw_sum.symm.trans (Finset.sum_eq_zero fun x hx ↦ (hw_supp hx).elim)
    exact (hh'.1 h0).elim
  · obtain ⟨hr_prim, hr_ext⟩ := Matrix.mem_primitiveRayGens_iff.mp hr_mem
    have hprim_eq : A.primitiveRayGens = {r} := Set.Subset.antisymm
      (fun r' hr' ↦ Set.mem_singleton_iff.mpr (hsub hr' hr_mem))
      (Set.singleton_subset_iff.mpr hr_mem)
    let s : ℕ := A.rayScaleFactor r
    have hs_pos : 0 < s := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr_mem
    let u : Fin n → ℤ := (s : ℤ) • r
    have hu_norm : u ∈ A.normalizedRayGens := Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr_mem, rfl⟩
    let uR : Fin n → ℝ := fun j ↦ (u j : ℝ)
    have hnorm_eq : A.normalizedRayGensReal = {uR} := by
      ext y
      simp only [Matrix.mem_normalizedRayGensReal_iff, Matrix.mem_normalizedRayGens_iff, hprim_eq,
        Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; rfl, by rintro rfl; exact ⟨u, ⟨r, rfl, rfl⟩, rfl⟩⟩
    rw [hnorm_eq] at hh_hull
    obtain ⟨t, ht_nn, htu⟩ := PointedCone.mem_hull_singleton.mp hh_hull
    obtain ⟨z, hz_eq⟩ := Optimization.mem_intLatticeReal_iff.mp hh'.2.2.1
    have hz_ne : z ≠ 0 := fun h0 ↦ hh'.1 (by rw [← hz_eq, h0, map_zero])
    obtain ⟨hz'_prim, hz'_mul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hz_ne
    let d : ℕ := Matrix.intVecGcd z
    let z' : Fin n → ℤ := fun j ↦ z j / (d : ℤ)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Matrix.intVecGcd_pos_iff.mpr hz_ne)
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nn fun h0 ↦ hh'.1 (by rw [← htu, ← h0, zero_smul])
    have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
    have hz'_eq : (fun j ↦ (z' j : ℝ)) = ((t * (s : ℝ)) / (d : ℝ)) • fun j ↦ (r j : ℝ) := by
      ext j
      have h1 : (d : ℝ) * (z' j : ℝ) = h j := by
        have := congrFun hz_eq j; simp only [Pi.intCastAddMonoidHom_apply] at this
        rw [← this]; exact_mod_cast congrFun hz'_mul j
      have h2 : h j = t * ((s : ℝ) * (r j : ℝ)) := by
        simpa [uR, u] using (congrFun htu j).symm
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hd_pos.ne']; linarith
    obtain ⟨hc1, hz'r⟩ := hz'_prim.eq_of_real_smul hr_prim
      (div_pos (mul_pos ht_pos hsR_pos) hd_pos) hz'_eq
    have hz_eq_dr : z = (d : ℤ) • r := (hz'r ▸ hz'_mul).symm
    have hd_eq_one : d = 1 := by
      have hd1 : 1 ≤ d := Matrix.intVecGcd_pos_iff.mpr hz_ne
      have hrC : (fun j ↦ (r j : ℝ)) ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone :=
        Matrix.mem_nonnegCone_iff.mpr (Matrix.mem_nonnegPointedCone_iff.mp hr_ext.mem)
      have hremC : ((d - 1 : ℕ) : ℝ) • (fun j ↦ (r j : ℝ)) ∈
          (A.map (Int.cast : ℤ → ℝ)).nonnegCone :=
        Matrix.mem_nonnegCone_iff.mpr (Matrix.mem_nonnegPointedCone_iff.mp
          (((A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone).smul_mem (Nat.cast_nonneg _) hr_ext.mem))
      have hrΛ : (fun j ↦ (r j : ℝ)) ∈ Optimization.intLatticeReal (Fin n) :=
        Optimization.mem_intLatticeReal_iff.mpr ⟨r, rfl⟩
      have hremΛ : ((d - 1 : ℕ) : ℝ) • (fun j ↦ (r j : ℝ)) ∈
          Optimization.intLatticeReal (Fin n) :=
        Optimization.mem_intLatticeReal_iff.mpr ⟨((d - 1 : ℕ) : ℤ) • r, by
          ext j; simp [Pi.intCastAddMonoidHom_apply]⟩
      have hsum : h = (fun j ↦ (r j : ℝ)) + ((d - 1 : ℕ) : ℝ) • (fun j ↦ (r j : ℝ)) := by
        ext j
        have hj : h j = (d : ℝ) * (r j : ℝ) := by
          rw [← hz_eq, Pi.intCastAddMonoidHom_apply, hz_eq_dr]; simp
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd1, Nat.cast_one]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj, hcast]; ring
      rcases hh'.2.2.2 _ _ hrC hrΛ hremC hremΛ hsum with hr0 | hrem0
      · exact (hr_ext.ne_zero hr0).elim
      · have : d - 1 = 0 :=
          Nat.cast_eq_zero.mp ((smul_eq_zero.mp hrem0).resolve_right hr_ext.ne_zero)
        omega
    have ht_eq : t = (s : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rwa [hd_eq_one, Nat.cast_one, div_one] at hc1)
    have ht_le1 : t ≤ 1 := ht_eq ▸ inv_le_one_of_one_le₀ (by exact_mod_cast hs_pos)
    have hcomb : h = t • uR + (1 - t) • (0 : Fin n → ℝ) := by rw [smul_zero, add_zero, htu]
    rw [hcomb]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
        (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u, hu_norm, rfl⟩)))
      (subset_convexHull ℝ _ (Set.mem_insert 0 _)) ht_nn (by linarith) (by ring)

private lemma rayScaleFactor_submatrix_two_le {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℤ)
    (i₁ i₂ : Fin m) (r : Fin 2 → ℤ) :
    (A.submatrix ![i₁, i₂] id).rayScaleFactor r ≤ A.rayScaleFactor r := by
  classical
  rw [Matrix.rayScaleFactor_def, Matrix.rayScaleFactor_def]
  refine Finset.sup_le fun e he ↦ ?_
  let e' : Fin (Fintype.card (Fin 2) - 1) ↪ Fin m :=
    ⟨fun k ↦ ![i₁, i₂] (e k), fun k₁ k₂ _ ↦ by
      have h1 : k₁.1 < 1 := by simpa using k₁.2
      have h2 : k₂.1 < 1 := by simpa using k₂.2
      exact Fin.ext (by omega)⟩
  have hsub_eq : (A.submatrix ![i₁, i₂] id).submatrix e id = A.submatrix e' id := by ext k j; rfl
  rw [hsub_eq]
  exact Finset.le_sup (f := fun e₀ : Fin (Fintype.card (Fin 2) - 1) ↪ Fin m ↦
    (A.submatrix e₀ id).minorGcd.natAbs)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ e', hsub_eq ▸ (Finset.mem_filter.mp he).2⟩)

private lemma pos_dot_of_linIndep_fin_two {w v₁ v₂ : Fin 2 → ℝ} (hw : w ≠ 0)
    (hdet : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) (h0 : w ⬝ᵥ v₁ = 0) (hnn : 0 ≤ w ⬝ᵥ v₂) :
    0 < w ⬝ᵥ v₂ := by
  refine lt_of_le_of_ne hnn fun h2 ↦ hw ?_
  have e1 : w 0 * v₁ 0 + w 1 * v₁ 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h0
  have e2 : w 0 * v₂ 0 + w 1 * v₂ 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using h2.symm
  have hw0 : w 0 = 0 :=
    (mul_eq_zero.mp (show w 0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 by
      linear_combination v₂ 1 * e1 - v₁ 1 * e2)).resolve_right hdet
  have hw1 : w 1 = 0 :=
    (mul_eq_zero.mp (show w 1 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 by
      linear_combination v₁ 0 * e2 - v₂ 0 * e1)).resolve_right hdet
  ext j; fin_cases j <;> assumption

/-- Every two-dimensional full-column-rank integer cone satisfies the Strong Hilbert Basis
Conjecture. -/
theorem coneSatisfiesSHC_fin_two {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = 2) :
    Optimization.ConeSatisfiesSHC A := by
  by_cases hsub : A.primitiveRayGens.Subsingleton
  · exact coneSatisfiesSHC_of_primitiveRayGens_subsingleton hr hsub
  · simp only [Set.Subsingleton, not_forall] at hsub
    obtain ⟨r₁, hr₁, r₂, hr₂, hr₁₂⟩ := hsub
    obtain ⟨hr₁_prim, hr₁_ext⟩ := Matrix.mem_primitiveRayGens_iff.mp hr₁
    obtain ⟨hr₂_prim, hr₂_ext⟩ := Matrix.mem_primitiveRayGens_iff.mp hr₂
    let A_R : Matrix (Fin m) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
    let v₁ : Fin 2 → ℝ := fun j ↦ (r₁ j : ℝ)
    let v₂ : Fin 2 → ℝ := fun j ↦ (r₂ j : ℝ)
    have hSal := Matrix.salient_nonnegPointedCone_of_injective (mulVecLin_injective_of_rank_eq hr)
    have hdet12 : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
      intro hdet0
      have hprop : ∃ c : ℝ, v₁ = c • v₂ := by
        by_cases h0 : v₂ 0 ≠ 0
        · refine ⟨v₁ 0 / v₂ 0, ?_⟩
          ext j; fin_cases j
          · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
          · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
        · push Not at h0
          have h1 : v₂ 1 ≠ 0 := fun h1 ↦ hr₂_ext.ne_zero (by ext j; fin_cases j <;> assumption)
          have hv₁0 : v₁ 0 = 0 :=
            (mul_eq_zero.mp (by rw [h0, mul_zero, sub_zero] at hdet0; exact hdet0)).resolve_right h1
          refine ⟨v₁ 1 / v₂ 1, ?_⟩
          ext j; fin_cases j
          · simp [hv₁0, h0]
          · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1]
      obtain ⟨c, hc⟩ := hprop
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · exact hSal v₁ hr₁_ext.mem hr₁_ext.ne_zero
          ((show -v₁ = (-c) • v₂ by rw [hc, neg_smul]) ▸
            A_R.nonnegPointedCone.smul_mem (by linarith) hr₂_ext.mem)
      · exact hr₁_ext.ne_zero (by simpa using hc)
      · exact hr₁₂ (hr₁_prim.eq_of_real_smul hr₂_prim hgt hc).2
    obtain ⟨hs₁_pos, e₁, he₁_zero, he₁_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr₁
    obtain ⟨hs₂_pos, e₂, he₂_zero, he₂_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr₂
    let k₀ : Fin (Fintype.card (Fin 2) - 1) := ⟨0, by simp⟩
    let i₁ : Fin m := e₁ k₀
    let i₂ : Fin m := e₂ k₀
    have hrow_ne (e : Fin (Fintype.card (Fin 2) - 1) ↪ Fin m)
        (hpos : 0 < (A.submatrix e id).minorGcd.natAbs) : A_R (e k₀) ≠ 0 := fun h0 ↦ by
      have hm0 : (A.submatrix e id).minorGcd = 0 :=
        Matrix.minorGcd_eq_zero_iff.mpr fun c ↦ Matrix.det_eq_zero_of_row_eq_zero k₀ fun j ↦
          Int.cast_eq_zero (α := ℝ).mp (by simpa [A_R] using congrFun h0 (c j))
      rw [hm0, Int.natAbs_zero] at hpos; omega
    have hdot11 : A_R i₁ ⬝ᵥ v₁ = 0 := by
      have h0 : (A *ᵥ r₁) i₁ = 0 := congrFun he₁_zero k₀
      have : A_R i₁ ⬝ᵥ v₁ = ((A *ᵥ r₁) i₁ : ℝ) := by simp [A_R, v₁, Matrix.mulVec, dotProduct]
      rw [this, h0, Int.cast_zero]
    have hdot22 : A_R i₂ ⬝ᵥ v₂ = 0 := by
      have h0 : (A *ᵥ r₂) i₂ = 0 := congrFun he₂_zero k₀
      have : A_R i₂ ⬝ᵥ v₂ = ((A *ᵥ r₂) i₂ : ℝ) := by simp [A_R, v₂, Matrix.mulVec, dotProduct]
      rw [this, h0, Int.cast_zero]
    have hdot12_pos : 0 < A_R i₁ ⬝ᵥ v₂ :=
      pos_dot_of_linIndep_fin_two (hrow_ne e₁ (he₁_eq.symm ▸ hs₁_pos)) hdet12 hdot11
        (Matrix.mem_nonnegPointedCone_iff.mp hr₂_ext.mem i₁)
    have hdot21_pos : 0 < A_R i₂ ⬝ᵥ v₁ :=
      pos_dot_of_linIndep_fin_two (hrow_ne e₂ (he₂_eq.symm ▸ hs₂_pos))
        (fun h ↦ hdet12 (by linarith)) hdot22
        (Matrix.mem_nonnegPointedCone_iff.mp hr₁_ext.mem i₂)
    let A' : Matrix (Fin 2) (Fin 2) ℤ := A.submatrix ![i₁, i₂] id
    let A'_R : Matrix (Fin 2) (Fin 2) ℝ := A'.map (Int.cast : ℤ → ℝ)
    have hA'_mul (x : Fin 2 → ℝ) :
        (A'_R *ᵥ x) 0 = A_R i₁ ⬝ᵥ x ∧ (A'_R *ᵥ x) 1 = A_R i₂ ⬝ᵥ x := by
      constructor <;>
        (simp only [A'_R, A_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply];
         simp [A'])
    have hA'_det_R : A'_R.det ≠ 0 := by
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
      have hM00 : (A'_R * M) 0 0 = 0 := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using
          (hA'_mul v₁).1.trans hdot11
      have hM01 : (A'_R * M) 0 1 = A_R i₁ ⬝ᵥ v₂ := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using
          (hA'_mul v₂).1
      have hM10 : (A'_R * M) 1 0 = A_R i₂ ⬝ᵥ v₁ := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using
          (hA'_mul v₁).2
      have hM11 : (A'_R * M) 1 1 = 0 := by
        simpa [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct] using
          (hA'_mul v₂).2.trans hdot22
      intro h0
      have hdetM : (A'_R * M).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
      rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11] at hdetM
      linarith [mul_pos hdot12_pos hdot21_pos]
    have hA'_det : A'.det ≠ 0 := fun h0 ↦ hA'_det_R (by
      rw [show A'_R = (Int.castRingHom ℝ).mapMatrix A' from rfl, ← RingHom.map_det, h0, map_zero])
    have hA'_inj : Function.Injective A'_R.mulVecLin := fun x y hxy ↦ by
      have h0 : A'_R *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
      have h1 := congrArg (A'_R⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A'_R (Ne.isUnit hA'_det_R),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact sub_eq_zero.mp h1
    have hcone_eq : A'_R.nonnegCone = A_R.nonnegCone := by
      ext x
      rw [Matrix.mem_nonnegCone_iff, Matrix.mem_nonnegCone_iff]
      refine ⟨fun hx ↦ ?_, fun hx j ↦ by
        fin_cases j
        · exact (hA'_mul x).1.symm ▸ hx i₁
        · exact (hA'_mul x).2.symm ▸ hx i₂⟩
      let y : Fin 2 → ℝ :=
        ((A'_R *ᵥ x) 1 / (A_R i₂ ⬝ᵥ v₁)) • v₁ + ((A'_R *ᵥ x) 0 / (A_R i₁ ⬝ᵥ v₂)) • v₂
      have hy_eq : A'_R *ᵥ y = A'_R *ᵥ x := by
        ext j; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        fin_cases j
        · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hA'_mul v₁).1,
            (hA'_mul v₂).1, hdot11, mul_zero, zero_add]
          exact div_mul_cancel₀ _ hdot12_pos.ne'
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hA'_mul v₁).2,
            (hA'_mul v₂).2, hdot22, mul_zero, add_zero]
          exact div_mul_cancel₀ _ hdot21_pos.ne'
      rw [(hA'_inj hy_eq).symm]
      exact Matrix.mem_nonnegPointedCone_iff.mp (A_R.nonnegPointedCone.add_mem
        (A_R.nonnegPointedCone.smul_mem (div_nonneg (hx 1) hdot21_pos.le) hr₁_ext.mem)
        (A_R.nonnegPointedCone.smul_mem (div_nonneg (hx 0) hdot12_pos.le) hr₂_ext.mem))
    have hpointed_eq : A'_R.nonnegPointedCone = A_R.nonnegPointedCone :=
      SetLike.ext' (by rw [← Matrix.nonnegCone_def, ← Matrix.nonnegCone_def, hcone_eq])
    have hprim_eq : A'.primitiveRayGens = A.primitiveRayGens := by
      ext r; simp only [Matrix.mem_primitiveRayGens_iff]; rw [hpointed_eq]
    have hhull_sub :
        convexHull ℝ (insert (0 : Fin 2 → ℝ) A'.normalizedRayGensReal) ⊆
          convexHull ℝ (insert (0 : Fin 2 → ℝ) A.normalizedRayGensReal) := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro y (rfl | hy)
      · exact subset_convexHull ℝ _ (Set.mem_insert 0 _)
      · obtain ⟨u', hu', rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hy
        obtain ⟨r, hr', rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hu'
        have hrA : r ∈ A.primitiveRayGens := hprim_eq ▸ hr'
        let s' : ℕ := A'.rayScaleFactor r
        let s : ℕ := A.rayScaleFactor r
        have hs_pos : (0 : ℝ) < (s : ℝ) :=
          Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hrA)
        have hs_le : (s' : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast rayScaleFactor_submatrix_two_le A i₁ i₂ r
        let u : Fin 2 → ℤ := (s : ℤ) • r
        have hrepr : (fun j ↦ (((s' : ℤ) • r) j : ℝ)) =
            ((s' : ℝ) / (s : ℝ)) • (fun j ↦ (u j : ℝ)) +
              (1 - (s' : ℝ) / (s : ℝ)) • (0 : Fin 2 → ℝ) := by
          ext j
          simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
            add_zero, Int.cast_mul, Int.cast_natCast]
          field_simp [hs_pos.ne']
        rw [hrepr]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
            (Matrix.mem_normalizedRayGensReal_iff.mpr
              ⟨u, Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hrA, rfl⟩, rfl⟩)))
          (subset_convexHull ℝ _ (Set.mem_insert 0 _))
          (div_nonneg (Nat.cast_nonneg _) hs_pos.le)
          (sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_le)) (by ring)
    have hSHC' := coneSatisfiesSHC_simplicial hA'_det
    rw [Optimization.coneSatisfiesSHC_iff] at hSHC' ⊢
    exact fun h hh ↦ hhull_sub (hSHC' h (hcone_eq.symm ▸ hh))

end DimTwoSHC

/-! ### Section 4: Primitive vs. normalized Hilbert basis height -/

section HeightComparison

/-- The Hilbert basis height with respect to normalized extreme-ray generators is bounded above
by the Hilbert basis height with respect to primitive extreme-ray generators. -/
theorem hilbertBasisHeight_normalized_le_primitive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Optimization.hilbertBasisHeight A.normalizedRayGensReal
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) ≤
    Optimization.hilbertBasisHeight
      ((fun r : Fin n → ℤ ↦ fun j ↦ (r j : ℝ)) '' A.primitiveRayGens)
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) := by
  let R_prim : Set (Fin n → ℝ) := (fun r : Fin n → ℤ ↦ fun j ↦ (r j : ℝ)) '' A.primitiveRayGens
  let C : Set (Fin n → ℝ) := (A.map (Int.cast : ℤ → ℝ)).nonnegCone
  let Λ : AddSubgroup (Fin n → ℝ) := Optimization.intLatticeReal (Fin n)
  have hinj := mulVecLin_injective_of_rank_eq hr
  have hfin : (Optimization.coneHilbertBasis C Λ).Finite :=
    (Optimization.coneHilbertBasis_intLatticeReal_finite_and_closure hinj).1
  rw [Optimization.hilbertBasisHeight_le_iff A.normalizedRayGensReal hfin
    (Optimization.hilbertBasisHeight_nonneg R_prim C Λ)]
  intro h hh
  refine le_trans ?_ (Optimization.genHeight_le_hilbertBasisHeight R_prim hfin hh)
  have hnorm_le_prim : PointedCone.hull ℝ A.normalizedRayGensReal ≤ PointedCone.hull ℝ R_prim := by
    rw [Submodule.span_le]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hv
    obtain ⟨r, hr_prim, rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hu
    have hv_eq : (fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : ℝ)) =
        (A.rayScaleFactor r : ℝ) • fun j ↦ (r j : ℝ) := by ext j; simp
    rw [hv_eq]
    exact (PointedCone.hull ℝ R_prim).smul_mem (Nat.cast_nonneg _)
      (PointedCone.subset_hull ⟨r, hr_prim, rfl⟩)
  have hh_prim : h ∈ PointedCone.hull ℝ R_prim := by
    apply hnorm_le_prim
    rw [Matrix.hull_normalizedRayGensReal_eq hinj, Matrix.mem_nonnegPointedCone_iff]
    exact Matrix.mem_nonnegCone_iff.mp
      (Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)).2.1
  obtain ⟨k, g, w, hg_mem, hw_nn, hgw_sum, hw_eq⟩ :=
    Optimization.exists_nonneg_comb_eq_genHeight (A.primitiveRayGens_finite.image _) hh_prim
  choose r hr_prim hr_eq using hg_mem
  let s : Fin k → ℕ := fun i ↦ A.rayScaleFactor (r i)
  have hs_pos (i : Fin k) : 0 < s i := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens (hr_prim i)
  let u : Fin k → Fin n → ℝ := fun i j ↦ ((((s i : ℤ) • r i) j : ℤ) : ℝ)
  let w' : Fin k → ℝ := fun i ↦ w i / (s i : ℝ)
  have hu_mem (i : Fin k) : u i ∈ A.normalizedRayGensReal :=
    Matrix.mem_normalizedRayGensReal_iff.mpr
      ⟨(s i : ℤ) • r i, Matrix.mem_normalizedRayGens_iff.mpr ⟨r i, hr_prim i, rfl⟩, rfl⟩
  have huw'_sum : ∑ i : Fin k, w' i • u i = h := by
    rw [← hgw_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j
    have hsi_ne : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
    simp only [w', u, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      congrFun (hr_eq i) j]
    field_simp [hsi_ne]
  have hsum_le : ∑ i : Fin k, w' i ≤ ∑ i : Fin k, w i :=
    Finset.sum_le_sum fun i _ ↦ div_le_self (hw_nn i) (by exact_mod_cast hs_pos i)
  exact (Optimization.genHeight_le_of_comb hu_mem (fun i ↦ div_nonneg (hw_nn i) (Nat.cast_nonneg _))
    huw'_sum).trans (hsum_le.trans_eq hw_eq)

end HeightComparison

/-! ### Section 5: Joint non-vacuity witnesses -/

section NonVacuity

private lemma maxFullColMinor_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.maxFullColMinor = |A.det| := by
  classical
  refine le_antisymm ?_ (A.abs_det_submatrix_le_maxFullColMinor (Function.Embedding.refl (Fin 2)))
  rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
  refine ⟨abs_nonneg _, fun e _ ↦ ?_⟩
  let π : Equiv.Perm (Fin 2) :=
    Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  rw [show A.submatrix e id = A.submatrix π id from rfl, Matrix.det_permute π, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private lemma rank_fin_two_of_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det ≠ 0) :
    (A.map (Int.cast : ℤ → ℝ)).rank = 2 := by
  have hdetR : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [show A.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix A from rfl,
      ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hinj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin := fun x y hxy ↦ by
    have h0 : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
    have h1 := congrArg ((A.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdetR), Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact sub_eq_zero.mp h1
  exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).trans (Fintype.card_fin 2)

/-- Concrete `2 × 2` bimodular non-vacuity witness inhabiting all hypotheses of Theorem 1.4
(`bimodular_nontrivial_hilbert_eq_half_add_half`) with `A = ![![1, 1], ![-1, 1]]` and
nontrivial Hilbert basis element `h = ![0, 1] = (1/2) • ![1, 1] + (1/2) • ![-1, 1]`. -/
theorem nonvacuity_theorem1_4_bimodular :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 1], ![-1, 1]]
    let h : Fin 2 → ℝ := ![0, 1]
    (A.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      A.maxFullColMinor = 2 ∧
      IsNontrivialHilbertElem A (Optimization.intLatticeReal (Fin 2)) h ∧
      (![1, 1] : Fin 2 → ℤ) ∈ A.normalizedRayGens ∧
      (![-1, 1] : Fin 2 → ℤ) ∈ A.normalizedRayGens ∧
      (![1, 1] : Fin 2 → ℤ) ≠ ![-1, 1] ∧
      h = (1 / 2 : ℝ) • (fun j ↦ ((![1, 1] : Fin 2 → ℤ) j : ℝ)) +
        (1 / 2 : ℝ) • (fun j ↦ ((![-1, 1] : Fin 2 → ℤ) j : ℝ)) := by
  intro A h
  have hdet : A.det = 2 := by decide
  have hrank : (A.map (Int.cast : ℤ → ℝ)).rank = 2 := rank_fin_two_of_det_ne_zero (by omega)
  have hbimod : A.maxFullColMinor = 2 := by rw [maxFullColMinor_fin_two, hdet]; norm_num
  have hmul_A (x : Fin 2 → ℝ) :
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) 0 = x 0 + x 1 ∧
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) 1 = -x 0 + x 1 := by
    constructor <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]; simp [A])
  have hC_iff (x : Fin 2 → ℝ) :
      x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone ↔ 0 ≤ x 0 + x 1 ∧ 0 ≤ -x 0 + x 1 := by
    rw [Matrix.mem_nonnegPointedCone_iff, Pi.le_def]
    refine ⟨fun hx ↦ ⟨(hmul_A x).1 ▸ hx 0, (hmul_A x).2 ▸ hx 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
    fin_cases i
    · exact (hmul_A x).1.symm ▸ h0
    · exact (hmul_A x).2.symm ▸ h1
  have hCone_iff (x : Fin 2 → ℝ) :
      x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone ↔ 0 ≤ x 0 + x 1 ∧ 0 ≤ -x 0 + x 1 := by
    rw [Matrix.nonnegCone_def, SetLike.mem_coe, hC_iff]
  have hh_hb : Optimization.IsHilbertBasisElem (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin 2)) h := by
    rw [Optimization.isHilbertBasisElem_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 1; norm_num [h] at this,
      (hCone_iff h).mpr (by norm_num [h]),
      Optimization.mem_intLatticeReal_iff.mpr ⟨![0, 1], by ext j; fin_cases j <;> simp [h]⟩, ?_⟩
    intro z₁ z₂ hz₁C hz₁Λ hz₂C hz₂Λ hsum
    obtain ⟨w₁, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₁Λ
    obtain ⟨w₂, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₂Λ
    obtain ⟨hw₁0, hw₁1⟩ := (hCone_iff _).mp hz₁C
    obtain ⟨hw₂0, hw₂1⟩ := (hCone_iff _).mp hz₂C
    simp only [Pi.intCastAddMonoidHom_apply] at hw₁0 hw₁1 hw₂0 hw₂1
    have hs1 : (w₁ 1 : ℝ) + (w₂ 1 : ℝ) = 1 := by
      have := congrFun hsum 1; simpa [h, Pi.intCastAddMonoidHom_apply] using this.symm
    have hw₁_0 : 0 ≤ w₁ 0 + w₁ 1 := by exact_mod_cast hw₁0
    have hw₁_1 : 0 ≤ -w₁ 0 + w₁ 1 := by exact_mod_cast hw₁1
    have hw₂_0 : 0 ≤ w₂ 0 + w₂ 1 := by exact_mod_cast hw₂0
    have hw₂_1 : 0 ≤ -w₂ 0 + w₂ 1 := by exact_mod_cast hw₂1
    have hsum1 : w₁ 1 + w₂ 1 = 1 := by exact_mod_cast hs1
    rcases (by omega : (w₁ 0 = 0 ∧ w₁ 1 = 0) ∨ (w₂ 0 = 0 ∧ w₂ 1 = 0)) with ⟨a, b⟩ | ⟨a, b⟩
    · left; ext j; fin_cases j <;> simp [Pi.intCastAddMonoidHom_apply, a, b]
    · right; ext j; fin_cases j <;> simp [Pi.intCastAddMonoidHom_apply, a, b]
  have hh_not_triv : ¬ IsTrivialHilbertElem A h := by
    rw [isTrivialHilbertElem_def]
    intro hex
    have hu₁C : (![1, 1] : Fin 2 → ℝ) ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone :=
      (hC_iff ![1, 1]).mpr (by norm_num)
    have hu₂C : (![-1, 1] : Fin 2 → ℝ) ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone :=
      (hC_iff ![-1, 1]).mpr (by norm_num)
    have hmem : (1 : ℝ) • (![1, 1] : Fin 2 → ℝ) + ![-1, 1] ∈ PointedCone.hull ℝ {h} :=
      PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, by ext j; fin_cases j <;> norm_num [h]⟩
    obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.mp
      (hex.isFaceOf.mem_of_smul_add_mem hu₁C hu₂C zero_lt_one hmem)
    have h0 := congrFun ht 0; norm_num [h] at h0
  have hu₁_prim : Matrix.IsPrimitiveIntVec (![1, 1] : Fin 2 → ℤ) := by
    rw [Matrix.isPrimitiveIntVec_iff, Matrix.intVecGcd_def]; decide
  have hu₂_prim : Matrix.IsPrimitiveIntVec (![-1, 1] : Fin 2 → ℤ) := by
    rw [Matrix.isPrimitiveIntVec_iff, Matrix.intVecGcd_def]; decide
  have hu₁_ext : (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen
      (fun j ↦ ((![1, 1] : Fin 2 → ℤ) j : ℝ)) := by
    rw [PointedCone.isExtremalRayGen_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 0; norm_num at this,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ((hC_iff _).mpr (by norm_num)), ?_⟩
    intro x y c hx hy hc hxy
    obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.mp hxy
    obtain ⟨hx0, hx1⟩ := (hC_iff x).mp hx
    obtain ⟨_, hy1⟩ := (hC_iff y).mp hy
    have ht0 : c * x 0 + y 0 = t := by simpa using (congrFun ht 0).symm
    have ht1 : c * x 1 + y 1 = t := by simpa using (congrFun ht 1).symm
    have hcx : c * (-x 0 + x 1) = 0 := le_antisymm (by linarith) (mul_nonneg hc.le hx1)
    have hx_eq : x 1 = x 0 := by linarith [(mul_eq_zero.mp hcx).resolve_left hc.ne']
    exact PointedCone.mem_hull_singleton.mpr
      ⟨x 0, by linarith, by ext j; fin_cases j <;> simp [hx_eq]⟩
  have hu₂_ext : (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen
      (fun j ↦ ((![-1, 1] : Fin 2 → ℤ) j : ℝ)) := by
    rw [PointedCone.isExtremalRayGen_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 1; norm_num at this,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ((hC_iff _).mpr (by norm_num)), ?_⟩
    intro x y c hx hy hc hxy
    obtain ⟨t, -, ht⟩ := PointedCone.mem_hull_singleton.mp hxy
    obtain ⟨hx0, hx1⟩ := (hC_iff x).mp hx
    obtain ⟨hy0, _⟩ := (hC_iff y).mp hy
    have ht0 : c * x 0 + y 0 = -t := by simpa using (congrFun ht 0).symm
    have ht1 : c * x 1 + y 1 = t := by simpa using (congrFun ht 1).symm
    have hcx : c * (x 0 + x 1) = 0 := le_antisymm (by linarith) (mul_nonneg hc.le hx0)
    have hx_eq : x 0 = -x 1 := by linarith [(mul_eq_zero.mp hcx).resolve_left hc.ne']
    exact PointedCone.mem_hull_singleton.mpr
      ⟨x 1, by linarith, by ext j; fin_cases j <;> simp [hx_eq]⟩
  have hscale_one (r : Fin 2 → ℤ) (hr_prim : r ∈ A.primitiveRayGens) :
      A.rayScaleFactor r = 1 := by
    obtain ⟨hpos, e, -, he_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr_prim
    let c₀ : Fin (Fintype.card (Fin 2) - 1) ↪ Fin 2 :=
      ⟨fun _ ↦ 1, fun a b _ ↦ by
        have ha : a.1 < 1 := by simpa using a.2
        have hb : b.1 < 1 := by simpa using b.2
        exact Fin.ext (by omega)⟩
    have hsub_one : (A.submatrix e id).submatrix id c₀ = 1 := by
      ext i j
      have hij : i = j := by
        have ha : i.1 < 1 := by simpa using i.2
        have hb : j.1 < 1 := by simpa using j.2
        exact Fin.ext (by omega)
      subst hij
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq]
      change A (e i) 1 = 1
      generalize e i = k; fin_cases k <;> rfl
    have hdvd : (A.submatrix e id).minorGcd ∣ (1 : ℤ) := by
      simpa [hsub_one, Matrix.det_one] using Matrix.minorGcd_dvd (A.submatrix e id) c₀
    have hle1 : (A.submatrix e id).minorGcd.natAbs ≤ 1 :=
      Nat.le_of_dvd Nat.zero_lt_one (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
    omega
  have hu₁_ray : (![1, 1] : Fin 2 → ℤ) ∈ A.primitiveRayGens :=
    Matrix.mem_primitiveRayGens_iff.mpr ⟨hu₁_prim, hu₁_ext⟩
  have hu₂_ray : (![-1, 1] : Fin 2 → ℤ) ∈ A.primitiveRayGens :=
    Matrix.mem_primitiveRayGens_iff.mpr ⟨hu₂_prim, hu₂_ext⟩
  refine ⟨hrank, hbimod, (isNontrivialHilbertElem_def A _ h).mpr ⟨hh_hb, hh_not_triv⟩,
    Matrix.mem_normalizedRayGens_iff.mpr ⟨![1, 1], hu₁_ray, by simp [hscale_one _ hu₁_ray]⟩,
    Matrix.mem_normalizedRayGens_iff.mpr ⟨![-1, 1], hu₂_ray, by simp [hscale_one _ hu₂_ray]⟩,
    by decide, by ext j; fin_cases j <;> norm_num [h]⟩

/-- Concrete `2 × 2` lattice-free pyramid non-vacuity witness inhabiting all hypotheses of
Corollary 1.7 (prime `Δ(A) = 3`) with `A = ![![3, 0], ![0, 1]]`, `b = ![-1, 0]`,
`v = ![-(1/3), 0]`, `a = ![-3, -1]`, `b_a = 2`. -/
theorem nonvacuity_cor1_7_prime_pyramid :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![3, 0], ![0, 1]]
    let a : Fin 2 → ℤ := ![-3, -1]
    let b : Fin 2 → ℤ := ![-1, 0]
    let b_a : ℤ := 2
    let v : Fin 2 → ℝ := ![-(1 / 3 : ℝ), 0]
    IsPyramid A a b b_a v ∧
      (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty ∧
      IsLatticeFreePolyhedron (pyramid A a b b_a) ∧
      Nat.Prime A.maxFullColMinor.natAbs ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
        ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  intro A a b b_a v
  have hdet : A.det = 3 := by decide
  have hrank : (A.map (Int.cast : ℤ → ℝ)).rank = 2 := rank_fin_two_of_det_ne_zero (by omega)
  have hmul_A (x : Fin 2 → ℝ) :
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) 0 = 3 * x 0 ∧
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) 1 = x 1 := by
    constructor <;>
      (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]; simp [A])
  have hAv : (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = fun i ↦ (b i : ℝ) := by
    ext i; fin_cases i
    · change ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) 0 = (b 0 : ℝ)
      rw [(hmul_A v).1]; norm_num [v, b]
    · change ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) 1 = (b 1 : ℝ)
      rw [(hmul_A v).2]; norm_num [v, b]
  have hdual : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_coneDual_iff]
    intro y hy
    have hy' := Matrix.mem_nonnegCone_iff.mp hy
    have h0 : 0 ≤ 3 * y 0 := (hmul_A y).1 ▸ hy' 0
    have h1 : 0 ≤ y 1 := (hmul_A y).2 ▸ hy' 1
    simp only [a, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_ofNat, Int.cast_one, neg_neg]
    linarith
  have hav : (fun j ↦ (a j : ℝ)) ⬝ᵥ v < (b_a : ℝ) := by
    simp only [a, v, b_a, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    norm_num
  have hPyr : IsPyramid A a b b_a v :=
    (isPyramid_def A a b b_a v).mpr ⟨le_rfl, hrank, hAv, by decide, hdual, hav⟩
  have hint : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty := by
    refine ⟨![1, 1], Matrix.mem_interior_nonnegCone_iff.mpr fun i _ ↦ ?_⟩
    fin_cases i
    · change 0 < ((A.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 1]) 0
      rw [(hmul_A ![1, 1]).1]; norm_num
    · change 0 < ((A.map (Int.cast : ℤ → ℝ)) *ᵥ ![1, 1]) 1
      rw [(hmul_A ![1, 1]).2]; norm_num
  have hlf : IsLatticeFreePolyhedron (pyramid A a b b_a) := by
    rw [isLatticeFreePolyhedron_iff]
    intro x hx hxZ
    obtain ⟨z, rfl⟩ := hxZ
    obtain ⟨hAx, hax⟩ := mem_pyramid_iff.mp hx
    have h0 : 3 * (z 0 : ℝ) ≤ -1 := by
      have := hAx 0; rw [(hmul_A _).1] at this; simpa [b, Pi.intCastAddMonoidHom_apply] using this
    have h1 : (z 1 : ℝ) ≤ 0 := by
      have := hAx 1; rw [(hmul_A _).2] at this; simpa [b, Pi.intCastAddMonoidHom_apply] using this
    have ha : -3 * (z 0 : ℝ) + -(z 1 : ℝ) ≤ 2 := by
      simpa [a, b_a, dotProduct, Fin.sum_univ_two, Pi.intCastAddMonoidHom_apply] using hax
    have hz0 : 3 * z 0 ≤ -1 := by exact_mod_cast h0
    have hz1 : z 1 ≤ 0 := by exact_mod_cast h1
    have hza : -3 * z 0 + -z 1 ≤ 2 := by exact_mod_cast ha
    omega
  have hprime : Nat.Prime A.maxFullColMinor.natAbs := by
    rw [maxFullColMinor_fin_two, hdet]; exact Nat.prime_three
  exact ⟨hPyr, hint, hlf, hprime,
    facetWidthPyramid_le_sub_two_of_prime_maxFullColMinor hPyr hint hlf hprime⟩

end NonVacuity

end Papers.arxiv_2110_02893
