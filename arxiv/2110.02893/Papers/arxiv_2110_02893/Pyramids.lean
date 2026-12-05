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

public import PaperLib.GroupTheory.FiniteAbelian.GeneratingDiameter
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.LatticeDetAndDualBound

import PaperLib.LinearAlgebra.Matrix.IntegerLattice
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Facet Width of Lattice-Free Pyramids (Section 1 & Section 2: Theorem 1.2)

Formalization of Section 1 and Section 2 pyramid results from Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms:

- Interior correspondence `(interior C(A)).Nonempty ↔ (interior P(A, a, b, b_a)).Nonempty`,
  pyramid width attainment `w^a(P) = b_a - a ⬝ᵥ v`, boundedness of full-dimensional dual-interior
  pyramids, and `2 ≤ A.colMinorGcd` for lattice-free pyramids.
- Quotient generation of `Λ / ℤ^n` by the Hilbert basis of `(C(A), Λ)` and basis transfer to
  `(C(AB), ℤ^n)`.
- Theorem 1.2: the sharp `genDiamWith H` bound, the
  group-diameter bound `(3)`, and the SHC/WHC bound `(4)`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Private matrix, cone, and quotient helpers -/

section Helpers

private lemma map_ratCast_mul {k l p : ℕ}
    (A : Matrix (Fin k) (Fin l) ℚ) (B : Matrix (Fin l) (Fin p) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_ratCast {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = A.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp

private lemma maxFullColMinor_map_intCast_rat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) :
    ((M.map (Int.cast : ℤ → ℚ)).maxFullColMinor : ℝ) = (M.maxFullColMinor : ℝ) := by
  rw [← Matrix.maxFullColMinor_map_ratCast, map_intCast_ratCast,
    Matrix.maxFullColMinor_map_intCast]

private lemma mulVecLin_inj_of_rank_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (hr : (M.map (Int.cast : ℤ → ℝ)).rank = n) :
    Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVecLin :=
  (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hr)

private lemma rank_eq_of_int_mul_ratBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) :
    (AB.map (Int.cast : ℤ → ℝ)).rank = n := by
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Rat.cast : ℚ → ℝ)
  have hB' := isLatticeBasis_def (rhsLattice A) B_R ▸ hB
  have hAB_R : AB.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B_R := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAB
    rwa [map_intCast_ratCast, map_ratCast_mul, map_intCast_ratCast] at h
  have hB_inj : Function.Injective B_R.mulVecLin :=
    (Matrix.rank_eq_card_iff_mulVec_injective B_R).mp <|
      Matrix.rank_of_isUnit B_R ((Matrix.isUnit_iff_isUnit_det B_R).mpr hB'.1.isUnit)
  have hAB_inj : Function.Injective (AB.map (Int.cast : ℤ → ℝ)).mulVecLin := fun x y hxy ↦
    hB_inj ((mulVecLin_inj_of_rank_eq hr) (by simpa [hAB_R, Matrix.mulVec_mulVec] using hxy))
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective (AB.map (Int.cast : ℤ → ℝ))).mpr hAB_inj

private lemma sub_mem_nonnegCone_of_mem_pyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v x : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hx : x ∈ pyramid A a b b_a) :
    v - x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  rw [Matrix.mem_nonnegCone_iff, Matrix.mulVec_sub, sub_nonneg, hPyr'.2.2.1]
  exact (mem_pyramid_iff.mp hx).1

private lemma apex_mem_pyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hPyr : IsPyramid A a b b_a v) :
    v ∈ pyramid A a b b_a := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  exact mem_pyramid_iff.mpr ⟨le_of_eq hPyr'.2.2.1, hPyr'.2.2.2.2.2.le⟩

private lemma apex_dotProduct_le_of_mem_pyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v x : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hx : x ∈ pyramid A a b b_a) :
    (fun j ↦ (a j : ℝ)) ⬝ᵥ v ≤ (fun j ↦ (a j : ℝ)) ⬝ᵥ x := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hsub := Matrix.mem_coneDual_iff.mp hPyr'.2.2.2.2.1 (v - x)
    (sub_mem_nonnegCone_of_mem_pyramid hPyr hx)
  have hcalc : (v - x) ⬝ᵥ (fun j ↦ -(a j : ℝ)) =
      (fun j ↦ (a j : ℝ)) ⬝ᵥ x - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
    simp [dotProduct, sub_mul, mul_comm]
  linarith

private lemma neg_dotProduct_nonneg_of_coneDual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ}
    (ha : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone)
    {d : Fin n → ℝ} (hd : d ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    0 ≤ -((fun j ↦ (a j : ℝ)) ⬝ᵥ d) := by
  have h := Matrix.mem_coneDual_iff.mp ha d hd
  rwa [show d ⬝ᵥ (fun j ↦ -(a j : ℝ)) = -((fun j ↦ (a j : ℝ)) ⬝ᵥ d) by
    simp [dotProduct, mul_comm]] at h

end Helpers

/-! ### Section 1: Pyramid interior, width attainment, boundedness, and index nontriviality -/

section PyramidGeometry

/-- Upper bound `w^a(P(A, a, b, b_a)) ≤ b_a - a ⬝ᵥ v` for any pyramid. -/
theorem singleWidth_pyramid_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hPyr : IsPyramid A a b b_a v) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  let P : Set (Fin n → ℝ) := pyramid A a b b_a
  have hne : ((fun x : Fin n → ℝ ↦ aR ⬝ᵥ x) '' P).Nonempty :=
    ⟨aR ⬝ᵥ v, v, apex_mem_pyramid hPyr, rfl⟩
  have hsup : sSup ((fun x : Fin n → ℝ ↦ aR ⬝ᵥ x) '' P) ≤ (b_a : ℝ) :=
    csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact (mem_pyramid_iff.mp hx).2)
  have hinf : aR ⬝ᵥ v ≤ sInf ((fun y : Fin n → ℝ ↦ aR ⬝ᵥ y) '' P) :=
    le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact apex_dotProduct_le_of_mem_pyramid hPyr hx)
  rw [singleWidth_apply]
  linarith

/-- The cone `C(A)` has nonempty interior if and only if the pyramid `P(A, a, b, b_a)` has
nonempty interior (handling possible zero rows of `A`). -/
theorem interior_nonnegCone_iff_interior_pyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) :
    (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty ↔
      (interior (pyramid A a b b_a)).Nonempty := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  let P : Set (Fin n → ℝ) := pyramid A a b b_a
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hd_pos : ∀ i : Fin m, A_R i ≠ 0 → 0 < (A_R *ᵥ d) i :=
      Matrix.mem_interior_nonnegCone_iff.mp hd
    have hgap : 0 < (b_a : ℝ) - aR ⬝ᵥ v := sub_pos.mpr hPyr'.2.2.2.2.2
    let t : ℝ := ((b_a : ℝ) - aR ⬝ᵥ v) / (2 * (|aR ⬝ᵥ d| + 1))
    have ht_pos : 0 < t := div_pos hgap (by positivity)
    let U : Set (Fin n → ℝ) :=
      {y : Fin n → ℝ | (∀ i : Fin m, A_R i ≠ 0 → (A_R *ᵥ y) i < (b i : ℝ)) ∧
        aR ⬝ᵥ y < (b_a : ℝ)}
    have hU_open : IsOpen U := by
      let U₁ : Set (Fin n → ℝ) :=
        ⋂ i : Fin m, if A_R i = 0 then Set.univ else {y | (A_R *ᵥ y) i < (b i : ℝ)}
      let φa : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, aR j • ContinuousLinearMap.proj j
      have hU_eq : U = U₁ ∩ (φa ⁻¹' Set.Iio (b_a : ℝ)) := by
        ext y; simp only [U, U₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
          Set.mem_Iio, Set.mem_ofPred_eq]
        refine and_congr (forall_congr' fun i ↦ ?_) (by simp [φa, dotProduct, mul_comm])
        by_cases hAi : A_R i = 0 <;> simp [hAi]
      rw [hU_eq]
      refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_)
        (isOpen_Iio.preimage φa.continuous)
      by_cases hAi : A_R i = 0
      · simp [hAi]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hAi h).elim)]
        let φi : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j : Fin n, A_R i j • ContinuousLinearMap.proj j
        have hpre : {y : Fin n → ℝ | (A_R *ᵥ y) i < (b i : ℝ)} = φi ⁻¹' Set.Iio (b i : ℝ) := by
          ext y; simp [φi, Matrix.mulVec, dotProduct, mul_comm]
        rw [hpre]; exact isOpen_Iio.preimage φi.continuous
    have hU_sub : U ⊆ P := fun y hy ↦ mem_pyramid_iff.mpr ⟨fun i ↦ by
      by_cases hAi : A_R i = 0
      · have hbi : (b i : ℝ) = 0 := by
          have h1 := congrFun hPyr'.2.2.1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
          rw [← h1]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [show (A i j : ℝ) = A_R i j from rfl, hAi, Pi.zero_apply, zero_mul]
        have hyi : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i = 0 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [show (A i j : ℝ) = A_R i j from rfl, hAi, Pi.zero_apply, zero_mul]
        dsimp only; rw [hyi, hbi]
      · exact (hy.1 i hAi).le, hy.2.le⟩
    have hx_U : v - t • d ∈ U := ⟨fun i hAi ↦ by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        congrFun hPyr'.2.2.1 i]
      linarith [mul_pos ht_pos (hd_pos i hAi)], by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hle : t * |aR ⬝ᵥ d| < (b_a : ℝ) - aR ⬝ᵥ v := by
        dsimp only [t]
        calc (((b_a : ℝ) - aR ⬝ᵥ v) / (2 * (|aR ⬝ᵥ d| + 1))) * |aR ⬝ᵥ d|
            = ((b_a : ℝ) - aR ⬝ᵥ v) * (|aR ⬝ᵥ d| / (2 * (|aR ⬝ᵥ d| + 1))) := by ring
          _ < ((b_a : ℝ) - aR ⬝ᵥ v) * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith [abs_nonneg (aR ⬝ᵥ d)])) hgap
          _ = (b_a : ℝ) - aR ⬝ᵥ v := mul_one _
      nlinarith [neg_abs_le (aR ⬝ᵥ d)]⟩
    exact ⟨v - t • d, interior_maximal hU_sub hU_open hx_U⟩
  · refine ⟨v - x, Matrix.mem_interior_nonnegCone_iff.mpr fun i hAi ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨j, hAij⟩ := Function.ne_iff.mp hAi
    have hδ : 0 < ε / 2 := half_pos hε
    let s : ℝ := if 0 < A_R i j then ε / 2 else -(ε / 2)
    let y : Fin n → ℝ := x + s • Pi.single j 1
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = s • Pi.single j (1 : ℝ) by dsimp [y]; abel]
      refine ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr fun k ↦ ?_).trans_lt ?_
      · by_cases hkj : k = j <;> simp [hkj]
      · have hs : |s| = ε / 2 := by dsimp [s]; split_ifs <;> simp [abs_of_pos hδ]
        rw [hs]; exact half_lt_self hε
    have hy_le : (A_R *ᵥ y) i ≤ (b i : ℝ) := (mem_pyramid_iff.mp (hball hy_ball)).1 i
    have hsingle : (A_R *ᵥ Pi.single j (1 : ℝ)) i = A_R i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    have hpos : 0 < s * A_R i j := by
      dsimp [s]; split_ifs with hp
      · exact mul_pos hδ hp
      · exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hδ) (lt_of_le_of_ne (le_of_not_gt hp) hAij)
    have hyi : (A_R *ᵥ y) i = (A_R *ᵥ x) i + s * A_R i j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hsingle, mul_comm]
    rw [Matrix.mulVec_sub, Pi.sub_apply, congrFun hPyr'.2.2.1 i, sub_pos]
    linarith

/-- On a pyramid whose recession cone `C(A)` has nonempty interior, there exists a ray
direction `d ∈ C(A)` with `a ⬝ᵥ d < 0`, and the width in direction `a` is attained:
`w^a(P(A, a, b, b_a)) = b_a - a ⬝ᵥ v`. -/
theorem singleWidth_pyramid_eq_of_interior_nonempty {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v)
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty) :
    (∃ d ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone, (fun j ↦ (a j : ℝ)) ⬝ᵥ d < 0) ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) =
        (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let aR : Fin n → ℝ := fun j ↦ (a j : ℝ)
  let P : Set (Fin n → ℝ) := pyramid A a b b_a
  obtain ⟨d₀, hd₀⟩ := hfull
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hd₀)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, aR j₀ ≠ 0 :=
    Function.ne_iff.mp fun h0 ↦ hPyr'.2.2.2.1 (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h0 j))
  have hδ : 0 < ε / 2 := half_pos hε
  let s : ℝ := if 0 < aR j₀ then -(ε / 2) else ε / 2
  let d : Fin n → ℝ := d₀ + s • Pi.single j₀ 1
  have hd_C : d ∈ A_R.nonnegCone := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show d - d₀ = s • Pi.single j₀ (1 : ℝ) by dsimp [d]; abel]
    refine ((pi_norm_le_iff_of_nonneg (abs_nonneg s)).mpr fun k ↦ ?_).trans_lt ?_
    · by_cases hkj : k = j₀ <;> simp [hkj]
    · have hs : |s| = ε / 2 := by dsimp [s]; split_ifs <;> simp [abs_of_pos hδ]
      rw [hs]; exact half_lt_self hε
  have hd_dot : aR ⬝ᵥ d < 0 := by
    have hd₀_le : aR ⬝ᵥ d₀ ≤ 0 := by
      have h0 := neg_dotProduct_nonneg_of_coneDual hPyr'.2.2.2.2.1 (interior_subset hd₀)
      linarith
    have hsingle : aR ⬝ᵥ Pi.single j₀ (1 : ℝ) = aR j₀ := by
      rw [dotProduct, Finset.sum_eq_single j₀
        (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      simp
    have hneg : aR j₀ * s < 0 := by
      dsimp [s]; split_ifs with hp
      · exact mul_neg_of_pos_of_neg hp (neg_lt_zero.mpr hδ)
      · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hp) hj₀) hδ
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hsingle, mul_comm s (aR j₀)]
    linarith
  refine ⟨⟨d, hd_C, hd_dot⟩, le_antisymm (singleWidth_pyramid_le hPyr) ?_⟩
  let t : ℝ := ((b_a : ℝ) - aR ⬝ᵥ v) / (-(aR ⬝ᵥ d))
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hPyr'.2.2.2.2.2) (neg_pos.mpr hd_dot)
  let w : Fin n → ℝ := v - t • d
  have hmul : t * -(aR ⬝ᵥ d) = (b_a : ℝ) - aR ⬝ᵥ v :=
    div_mul_cancel₀ _ (neg_pos.mpr hd_dot).ne'
  have hwP : w ∈ P := mem_pyramid_iff.mpr ⟨fun i ↦ by
    have hdi : 0 ≤ (A.map (Int.cast : ℤ → ℝ) *ᵥ d) i := Matrix.mem_nonnegCone_iff.mp hd_C i
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      congrFun hPyr'.2.2.1 i]
    dsimp only
    nlinarith, by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith⟩
  have hsup_ge : (b_a : ℝ) ≤ sSup ((fun x : Fin n → ℝ ↦ aR ⬝ᵥ x) '' P) := by
    have hw_dot : aR ⬝ᵥ w = (b_a : ℝ) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
    exact hw_dot ▸ le_csSup ⟨(b_a : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact (mem_pyramid_iff.mp hx).2⟩
      ⟨w, hwP, rfl⟩
  have hinf_le : sInf ((fun y : Fin n → ℝ ↦ aR ⬝ᵥ y) '' P) ≤ aR ⬝ᵥ v :=
    csInf_le ⟨aR ⬝ᵥ v, by rintro _ ⟨y, hy, rfl⟩; exact apex_dotProduct_le_of_mem_pyramid hPyr hy⟩
      ⟨v, apex_mem_pyramid hPyr, rfl⟩
  rw [singleWidth_apply]
  linarith

/-- Every `IsFullDimPyramid` (having `-a ∈ interior C(A)*`) is bounded. -/
theorem isBounded_pyramid_of_isFullDimPyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hFull : IsFullDimPyramid A a b b_a v) :
    Bornology.IsBounded (pyramid A a b b_a) := by
  obtain ⟨hPyr, ha_int⟩ := isFullDimPyramid_def A a b b_a v ▸ hFull
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let c : Fin n → ℝ := fun j ↦ -(a j : ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha_int)
  have hδ : 0 < ε / 2 := half_pos hε
  let M : ℝ := ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (ε / 2)
  have hM_nn : 0 ≤ M := div_nonneg (sub_pos.mpr hPyr'.2.2.2.2.2).le hδ.le
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖v‖ + M, fun x hx ↦ ?_⟩
  have hy_C : v - x ∈ A_R.nonnegCone := sub_mem_nonnegCone_of_mem_pyramid hPyr hx
  have hc_dot : (v - x) ⬝ᵥ c ≤ (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
    have hx_dot := (mem_pyramid_iff.mp hx).2
    have heq : (v - x) ⬝ᵥ c = (fun j ↦ (a j : ℝ)) ⬝ᵥ x - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
      simp [c, dotProduct, sub_mul, mul_comm]
    linarith
  have hy_norm : ‖v - x‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun j ↦ ?_
    have hball_pm (sg : ℝ) (hsg : |sg| = 1) :
        c + (sg * (ε / 2)) • Pi.single j 1 ∈ Matrix.coneDual A_R.nonnegCone := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm,
        show (c + (sg * (ε / 2)) • Pi.single j (1 : ℝ)) - c =
          (sg * (ε / 2)) • Pi.single j (1 : ℝ) by abel]
      refine ((pi_norm_le_iff_of_nonneg (abs_nonneg (sg * (ε / 2)))).mpr fun k ↦ ?_).trans_lt ?_
      · rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        by_cases hkj : k = j
        · rw [hkj, Pi.single_eq_same, mul_one]
        · rw [Pi.single_eq_of_ne hkj, mul_zero, abs_zero]; exact abs_nonneg _
      · rw [abs_mul, hsg, one_mul, abs_of_pos hδ]; exact half_lt_self hε
    have hp := Matrix.mem_coneDual_iff.mp (hball_pm 1 (by norm_num)) (v - x) hy_C
    have hm := Matrix.mem_coneDual_iff.mp (hball_pm (-1) (by norm_num)) (v - x) hy_C
    have hsingle : (v - x) ⬝ᵥ Pi.single j (1 : ℝ) = (v - x) j := by
      rw [dotProduct, Finset.sum_eq_single j
        (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hsingle] at hp hm
    have habs : (ε / 2) * |(v - x) j| ≤ (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
      rw [← abs_of_pos hδ, ← abs_mul]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hc_dot
    exact (le_div_iff₀' hδ).mpr habs
  calc ‖x‖ = ‖v - (v - x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖v‖ + ‖v - x‖ := norm_sub_le v (v - x)
    _ ≤ ‖v‖ + M := add_le_add_right hy_norm ‖v‖

/-- Every lattice-free pyramid satisfies `2 ≤ A.colMinorGcd`. -/
theorem two_le_colMinorGcd_of_isLatticeFree_pyramid {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    2 ≤ A.colMinorGcd := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hpos : 0 < A.colMinorGcd := Matrix.colMinorGcd_pos_of_rank_eq hPyr'.2.1
  by_contra hlt
  have hgcd1 : A.colMinorGcd = 1 := by omega
  have hcard1 :
      Nat.card (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) = 1 := by
    rw [natCard_quotient_rhsLattice A hPyr'.1 hPyr'.2.1, hgcd1]
  obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard1
  have hv_rhs : v ∈ rhsLattice A := by
    rw [mem_rhsLattice_iff, hPyr'.2.2.1]
    exact mem_intPoints_iff.mpr fun i ↦ ⟨b i, rfl⟩
  have hq0 : QuotientAddGroup.mk' ((intLattice n).addSubgroupOf (rhsLattice A)) ⟨v, hv_rhs⟩ = 0 :=
    @Subsingleton.elim _ hsub _ 0
  have hv_int : v ∈ intPoints (Fin n) := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hq0
    exact hq0
  exact isLatticeFreePolyhedron_iff.mp hlf v (apex_mem_pyramid hPyr) hv_int

end PyramidGeometry

/-! ### Section 2: Quotient generation, Hilbert basis transfer, and Theorem 1.2 -/

section Theorem12

/-- Given any rational lattice basis `B : Matrix (Fin n) (Fin n) ℚ` of `rhsLattice A`, there
exists a full-column-rank integer matrix `AB : Matrix (Fin m) (Fin n) ℤ` with
`AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B`. -/
theorem exists_int_mul_of_isLatticeBasis_rhsLattice {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (_hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ))) :
    ∃ AB : Matrix (Fin m) (Fin n) ℤ,
      AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B ∧
      (AB.map (Int.cast : ℤ → ℝ)).rank = n := by
  have hB' := isLatticeBasis_def _ _ ▸ hB
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Rat.cast : ℚ → ℝ)
  have hcol_rhs : ∀ j : Fin n, B_R.col j ∈ rhsLattice A := fun j ↦ by
    rw [← SetLike.mem_coe, hB'.2]
    refine ⟨Pi.single j 1, ?_⟩
    ext i; dsimp only [B_R]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hentry : ∀ (i : Fin m) (j : Fin n),
      ∃ z : ℤ, (z : ℝ) = (((A.map (Int.cast : ℤ → ℚ) * B) i j : ℚ) : ℝ) := fun i j ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp (mem_rhsLattice_iff.mp (hcol_rhs j)) i
    exact ⟨z, hz.trans (by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, B_R])⟩
  choose f hf using hentry
  let AB : Matrix (Fin m) (Fin n) ℤ := Matrix.of f
  have hAB_Q : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B := by
    ext i j; exact Rat.cast_injective (α := ℝ) (by simpa [AB] using hf i j)
  exact ⟨AB, hAB_Q, rank_eq_of_int_mul_ratBasis hr hB hAB_Q⟩

/-- Transfer of Hilbert basis elements between `(C(A), rhsLattice A)` and `(C(AB), ℤ^n)` under a
rational lattice basis `B` of `rhsLattice A` with `AB = A * B`. -/
theorem coneHilbertBasis_rhsLattice_eq_image_of_isLatticeBasis {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) :
    Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A) =
      ((B.map (Rat.cast : ℚ → ℝ)) *ᵥ ·) ''
        Optimization.coneHilbertBasis (AB.map (Int.cast : ℤ → ℝ)).nonnegCone
          (Optimization.intLatticeReal (Fin n)) := by
  have hB' := isLatticeBasis_def _ _ ▸ hB
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Rat.cast : ℚ → ℝ)
  have hmul₁ : B_R⁻¹ * B_R = 1 := Matrix.nonsing_inv_mul B_R hB'.1.isUnit
  have hmul₂ : B_R * B_R⁻¹ = 1 := Matrix.mul_nonsing_inv B_R hB'.1.isUnit
  let e : (Fin n → ℝ) ≃+ (Fin n → ℝ) :=
    { toFun := fun x ↦ B_R *ᵥ x, invFun := fun y ↦ B_R⁻¹ *ᵥ y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hmul₁, Matrix.one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hmul₂, Matrix.one_mulVec]
      map_add' := fun x y ↦ Matrix.mulVec_add B_R x y }
  have hAB_R : AB.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B_R := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAB
    rwa [map_intCast_ratCast, map_ratCast_mul, map_intCast_ratCast] at h
  have hC : e '' (AB.map (Int.cast : ℤ → ℝ)).nonnegCone =
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Matrix.mem_nonnegCone_iff]
      change 0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ (B_R *ᵥ x)
      rw [Matrix.mulVec_mulVec, ← hAB_R]
      exact Matrix.mem_nonnegCone_iff.mp hx
    · rw [Matrix.mem_nonnegCone_iff, hAB_R, ← Matrix.mulVec_mulVec]
      change 0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ (e (e.symm y))
      rw [e.apply_symm_apply]
      exact Matrix.mem_nonnegCone_iff.mp hy
  have hΛ : (Optimization.intLatticeReal (Fin n)).map e.toAddMonoidHom = rhsLattice A := by
    ext y; rw [AddSubgroup.mem_map, ← SetLike.mem_coe, hB'.2]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨z, hz⟩ ↦
      ⟨fun j ↦ (z j : ℝ), Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints z), hz⟩⟩
    choose z hz using mem_intPoints_iff.mp (Optimization.mem_intLatticeReal_iff.mp hx)
    have hxz : x = fun j ↦ (z j : ℝ) := funext fun j ↦ (hz j).symm
    have hxy' : B.map (Rat.cast : ℚ → ℝ) *ᵥ x = y := hxy
    exact ⟨z, by dsimp only; rw [← hxz]; exact hxy'⟩
  have hHB := Optimization.coneHilbertBasis_map_addEquiv e
    (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n))
  rwa [hC, hΛ] at hHB

private lemma coneHilbertBasis_rhsLattice_closure {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hm : m ≥ n)
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    ∀ x ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone, x ∈ rhsLattice A →
      x ∈ AddSubmonoid.closure (Optimization.coneHilbertBasis
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A)) := by
  obtain ⟨B, _, _, _, hB, _, ⟨AB, hAB⟩⟩ := exists_rat_latticeBasis_rhsLattice A hm hr
  have hB' := isLatticeBasis_def _ _ ▸ hB
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Rat.cast : ℚ → ℝ)
  have hAB_rank : (AB.map (Int.cast : ℤ → ℝ)).rank = n := rank_eq_of_int_mul_ratBasis hr hB hAB
  have hAB_HB := Optimization.coneHilbertBasis_intLatticeReal_finite_and_closure
    (mulVecLin_inj_of_rank_eq hAB_rank)
  have hHB_eq := coneHilbertBasis_rhsLattice_eq_image_of_isLatticeBasis hB hAB
  have hAB_R : AB.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B_R := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAB
    rwa [map_intCast_ratCast, map_ratCast_mul, map_intCast_ratCast] at h
  intro x hxC hxΛ
  let φ : (Fin n → ℝ) →+ (Fin n → ℝ) :=
    { toFun := fun y ↦ B_R *ᵥ y, map_zero' := Matrix.mulVec_zero _,
      map_add' := fun u v ↦ Matrix.mulVec_add B_R u v }
  obtain ⟨z, hz⟩ := (hB'.2 ▸ SetLike.mem_coe.mpr hxΛ : ∃ z : Fin n → ℤ, _)
  let x' : Fin n → ℝ := fun j ↦ (z j : ℝ)
  have hz' : B_R *ᵥ x' = x := hz
  have hx'_C : x' ∈ (AB.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_nonnegCone_iff, hAB_R, ← Matrix.mulVec_mulVec]
    change 0 ≤ (A.map (Int.cast : ℤ → ℝ)) *ᵥ (B_R *ᵥ x')
    rw [hz']; exact Matrix.mem_nonnegCone_iff.mp hxC
  have hcl := hAB_HB.2 x' hx'_C
    (Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints z))
  rw [hHB_eq, ← hz', show ((B_R *ᵥ ·) '' _) = φ '' _ from rfl, ← AddMonoidHom.map_mclosure]
  exact ⟨x', hcl, rfl⟩

/-- When `C(A)` has nonempty interior, the image of the Hilbert basis of `(C(A), rhsLattice A)`
generates `rhsLattice A / intLattice n`. -/
theorem coneHilbertBasis_rhsLattice_closure_quotient {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty) :
    let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
    let q : ↥(rhsLattice A) →+ G := QuotientAddGroup.mk' _
    let H : Set G :=
      q '' {x : ↥(rhsLattice A) | (x : Fin n → ℝ) ∈ Optimization.coneHilbertBasis
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A)}
    AddSubgroup.closure H = ⊤ := by
  intro G q H
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  obtain ⟨x₀, hx₀⟩ := hfull
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hδ : 0 < ε / 2 := half_pos hε
  have hrat : ∀ j : Fin n, ∃ r : ℚ, x₀ j - ε / 2 < (r : ℝ) ∧ (r : ℝ) < x₀ j + ε / 2 :=
    fun j ↦ exists_rat_btwn (by linarith)
  choose r hr_lt using hrat
  have hr_ball : (fun j ↦ (r j : ℝ)) ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun j ↦ ?_).trans_lt (half_lt_self hε)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hr_lt j).1], by linarith [(hr_lt j).2]⟩
  have hr_int : (fun j ↦ (r j : ℝ)) ∈ interior A_R.nonnegCone := hball hr_ball
  let D : ℕ := ∏ j : Fin n, (r j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (r j).pos
  let z : Fin n → ℤ := fun j ↦ (r j).num * ↑(D / (r j).den)
  have hz_eq (j : Fin n) : (z j : ℝ) = (D : ℝ) * (r j : ℝ) := by
    have hden : ((r j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).pos.ne'
    have hD_eq : (D : ℚ) = (r j).den * ((D / (r j).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).symm
    have hzQ : (z j : ℚ) = (D : ℚ) * r j := by
      simp only [z, Int.cast_mul, Int.cast_natCast]
      calc ((r j).num : ℚ) * ↑(D / (r j).den)
          = (↑(r j).den * ↑(D / (r j).den)) * ((r j).num / (r j).den) := by field_simp [hden]
        _ = (D : ℚ) * r j := by rw [← hD_eq, Rat.num_div_den]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hzQ
  let zR : Fin n → ℝ := fun j ↦ (z j : ℝ)
  have hzR_int : zR ∈ interior A_R.nonnegCone := by
    rw [Matrix.mem_interior_nonnegCone_iff]
    intro i hAi
    have hri := (Matrix.mem_interior_nonnegCone_iff.mp hr_int) i hAi
    have hmul : (A_R *ᵥ zR) i = (D : ℝ) * (A_R *ᵥ fun j ↦ (r j : ℝ)) i := by
      simp [zR, hz_eq, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [hmul]; exact mul_pos (Nat.cast_pos.mpr hD_pos) hri
  have hzR_intLat : zR ∈ intLattice n := mem_intLattice_iff.mpr (intCast_mem_intPoints z)
  have hzR_rhs : zR ∈ rhsLattice A := intLattice_le_rhsLattice A hzR_intLat
  have hq_zR : q ⟨zR, hzR_rhs⟩ = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hzR_intLat
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ g
  have hK_each : ∀ i : Fin m, ∃ k : ℕ, 0 ≤ (A_R *ᵥ ((x : Fin n → ℝ) + (k : ℕ) • zR)) i := by
    intro i
    by_cases hAi : A_R i = 0
    · exact ⟨0, by simp [Matrix.mulVec, dotProduct, hAi]⟩
    · have hpos := (Matrix.mem_interior_nonnegCone_iff.mp hzR_int) i hAi
      obtain ⟨k, hk⟩ := exists_nat_gt (-(A_R *ᵥ (x : Fin n → ℝ)) i / (A_R *ᵥ zR) i)
      refine ⟨k, ?_⟩
      rw [Matrix.mulVec_add, show A_R *ᵥ (k • zR) = k • (A_R *ᵥ zR) from
        map_nsmul A_R.mulVecLin k zR, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      linarith [(div_lt_iff₀ hpos).mp hk]
  choose k hk_each using hK_each
  let K : ℕ := Finset.univ.sup k
  let y : ↥(rhsLattice A) := x + K • ⟨zR, hzR_rhs⟩
  have hy_C : (y : Fin n → ℝ) ∈ A_R.nonnegCone := Matrix.mem_nonnegCone_iff.mpr fun i ↦ by
    have hz_nn : 0 ≤ (A_R *ᵥ zR) i := Matrix.mem_nonnegCone_iff.mp (interior_subset hzR_int) i
    have hk_le : (A_R *ᵥ ((x : Fin n → ℝ) + (k i : ℕ) • zR)) i ≤
        (A_R *ᵥ ((x : Fin n → ℝ) + (K : ℕ) • zR)) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add,
        show A_R *ᵥ (k i • zR) = k i • (A_R *ᵥ zR) from map_nsmul A_R.mulVecLin (k i) zR,
        show A_R *ᵥ (K • zR) = K • (A_R *ᵥ zR) from map_nsmul A_R.mulVecLin K zR]
      have hnat : ((k i : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ i))
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [nsmul_eq_mul, nsmul_eq_mul]
      nlinarith
    exact (hk_each i).trans hk_le
  have hy_cl := coneHilbertBasis_rhsLattice_closure hm hr (y : Fin n → ℝ) hy_C y.2
  have hq_y : q y = q x := by
    change q (x + K • ⟨zR, hzR_rhs⟩) = q x
    rw [map_add, map_nsmul, hq_zR, smul_zero, add_zero]
  rw [← hq_y]
  have hcl_q : ∀ w ∈ AddSubmonoid.closure (Optimization.coneHilbertBasis A_R.nonnegCone
      (rhsLattice A)), ∃ hw : w ∈ rhsLattice A, q ⟨w, hw⟩ ∈ AddSubgroup.closure H := by
    intro w hw
    induction hw using AddSubmonoid.closure_induction with
    | mem u hu =>
      have hu' := Optimization.isHilbertBasisElem_iff.mp
        (Optimization.mem_coneHilbertBasis_iff.mp hu)
      exact ⟨hu'.2.2.1, AddSubgroup.subset_closure ⟨⟨u, hu'.2.2.1⟩, hu, rfl⟩⟩
    | zero => exact ⟨(rhsLattice A).zero_mem, by
        rw [show (⟨0, (rhsLattice A).zero_mem⟩ : ↥(rhsLattice A)) = 0 from rfl, map_zero]
        exact (AddSubgroup.closure H).zero_mem⟩
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      obtain ⟨hu₁, hq₁⟩ := ih₁; obtain ⟨hu₂, hq₂⟩ := ih₂
      refine ⟨(rhsLattice A).add_mem hu₁ hu₂, ?_⟩
      rw [show (⟨u₁ + u₂, (rhsLattice A).add_mem hu₁ hu₂⟩ : ↥(rhsLattice A)) =
        ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ from rfl, map_add]
      exact (AddSubgroup.closure H).add_mem hq₁ hq₂
  exact (hcl_q (y : Fin n → ℝ) hy_cl).2

private lemma dual_snoc_transfer {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    (hm : m ≥ n) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B)
    (ha_dual : (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone) :
    let B_R := B.map (Rat.cast : ℚ → ℝ)
    let a' : Fin n → ℚ := Bᵀ *ᵥ fun j ↦ (a j : ℚ)
    (AB.map (Int.cast : ℤ → ℝ)).rank = n ∧
      (fun j ↦ -(a' j : ℝ)) ∈ Matrix.coneDual (AB.map (Int.cast : ℤ → ℝ)).nonnegCone ∧
      ((Matrix.of (Fin.snoc (AB.map (Int.cast : ℤ → ℚ)) a')).maxFullColMinor : ℝ) =
        ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) ∧
      (∀ h' : Fin n → ℝ, (fun j ↦ (a j : ℝ)) ⬝ᵥ (B_R *ᵥ h') =
        (fun j ↦ (a' j : ℝ)) ⬝ᵥ h') := by
  intro B_R a'
  let aQ : Fin n → ℚ := fun j ↦ (a j : ℚ)
  have hAB_R : AB.map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B_R := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAB
    rwa [map_intCast_ratCast, map_ratCast_mul, map_intCast_ratCast] at h
  have hdot' (h' : Fin n → ℝ) :
      (fun j ↦ (a j : ℝ)) ⬝ᵥ (B_R *ᵥ h') = (fun j ↦ (a' j : ℝ)) ⬝ᵥ h' := by
    have ha'R : (fun j ↦ (a' j : ℝ)) = B_Rᵀ *ᵥ fun j ↦ (a j : ℝ) := by
      ext j; simp [a', B_R, Matrix.mulVec, dotProduct]
    rw [ha'R, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have ha'_dual : (fun j ↦ -(a' j : ℝ)) ∈
      Matrix.coneDual (AB.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    rw [Matrix.mem_coneDual_iff]; intro y hy
    have hBy_C : B_R *ᵥ y ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
      rw [Matrix.mem_nonnegCone_iff, Matrix.mulVec_mulVec, ← hAB_R]
      exact Matrix.mem_nonnegCone_iff.mp hy
    have hdot : y ⬝ᵥ (fun j ↦ -(a' j : ℝ)) = (B_R *ᵥ y) ⬝ᵥ fun j ↦ -(a j : ℝ) := by
      have h1 : y ⬝ᵥ (fun j ↦ -(a' j : ℝ)) = -((fun j ↦ (a' j : ℝ)) ⬝ᵥ y) := by
        simp [dotProduct, mul_comm]
      have h2 : (B_R *ᵥ y) ⬝ᵥ (fun j ↦ -(a j : ℝ)) =
          -((fun j ↦ (a j : ℝ)) ⬝ᵥ (B_R *ᵥ y)) := by
        simp [dotProduct, mul_comm]
      rw [h1, h2, hdot' y]
    rw [hdot]; exact Matrix.mem_coneDual_iff.mp ha_dual _ hBy_C
  have hdet_inv : |((B.det : ℚ) : ℝ)| = (A.colMinorGcd : ℝ)⁻¹ := by
    have hdetB : B_R.det = ((B.det : ℚ) : ℝ) :=
      (RingHom.map_det (algebraMap ℚ ℝ) B).symm
    rw [← hdetB, ← latticeDet_def B_R]
    exact latticeDet_eq_inv_colMinorGcd_of_isLatticeBasis hm hr hB
  have hΔ_snoc :
      ((Matrix.of (Fin.snoc (AB.map (Int.cast : ℤ → ℚ)) a')).maxFullColMinor : ℝ) =
        ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) := by
    rw [show a' = Bᵀ *ᵥ aQ from rfl, maxFullColMinor_snoc_mul_rat A B AB hAB aQ, hdet_inv]
    have hsnoc : Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) aQ) =
        (Matrix.of (Fin.snoc A a)).map (Int.cast : ℤ → ℚ) := by
      ext i j; refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · change Fin.snoc (α := fun _ ↦ Fin n → ℚ) (fun r ↦ (A.map Int.cast) r) aQ
            (Fin.last m) j =
          (Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun r ↦ A r) a (Fin.last m) j : ℚ)
        rw [Fin.snoc_last, Fin.snoc_last]
      · change Fin.snoc (α := fun _ ↦ Fin n → ℚ) (fun r ↦ (A.map Int.cast) r) aQ
            k.castSucc j =
          (Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun r ↦ A r) a k.castSucc j : ℚ)
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [hsnoc, maxFullColMinor_map_intCast_rat]
    ring
  exact ⟨rank_eq_of_int_mul_ratBasis hr hB hAB, ha'_dual, hΔ_snoc, hdot'⟩

private lemma facetWidthPyramid_le_of_dual_bound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM_bound : ∀ h ∈ Optimization.coneHilbertBasis
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A), -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤ M) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      M * (AddCommGroup.genDiamWith (QuotientAddGroup.mk'
        ((intLattice n).addSubgroupOf (rhsLattice A)) ''
          {x : ↥(rhsLattice A) | (x : Fin n → ℝ) ∈ Optimization.coneHilbertBasis
            (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A)}) : ℝ) - 1 := by
  let q := QuotientAddGroup.mk' ((intLattice n).addSubgroupOf (rhsLattice A))
  let H := q '' {x : ↥(rhsLattice A) | (x : Fin n → ℝ) ∈
    Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A)}
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hfin : Finite (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) :=
    finite_quotient_rhsLattice A hPyr'.1 hPyr'.2.1
  have hcl : AddSubgroup.closure H = ⊤ :=
    coneHilbertBasis_rhsLattice_closure_quotient hPyr'.1 hPyr'.2.1 hfull
  have hv_rhs : v ∈ rhsLattice A := by
    rw [mem_rhsLattice_iff, hPyr'.2.2.1]; exact mem_intPoints_iff.mpr fun i ↦ ⟨b i, rfl⟩
  have hmem : q ⟨v, hv_rhs⟩ ∈ AddCommGroup.boundedSums H (AddCommGroup.genDiamWith H) := by
    rw [AddCommGroup.boundedSums_genDiamWith_eq_univ hcl]; trivial
  obtain ⟨l, hl_le, f, hf_mem, hf_sum⟩ := AddCommGroup.mem_boundedSums_iff.mp hmem
  choose x_sub hx_hb hqx using fun i : Fin l ↦ hf_mem i
  let z_sub : ↥(rhsLattice A) := ⟨v, hv_rhs⟩ - ∑ i : Fin l, x_sub i
  have hqz : q z_sub = 0 := by
    change q (⟨v, hv_rhs⟩ - ∑ i : Fin l, x_sub i) = 0
    rw [map_sub, map_sum, show (∑ i : Fin l, q (x_sub i)) = ∑ i : Fin l, f i from
      Finset.sum_congr rfl fun i _ ↦ hqx i, hf_sum, sub_self]
  have hz_int : (z_sub : Fin n → ℝ) ∈ intPoints (Fin n) := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hqz
    exact hqz
  choose zZ hzZ using mem_intPoints_iff.mp hz_int
  have hz_eq : (z_sub : Fin n → ℝ) = fun j ↦ (zZ j : ℝ) := funext fun j ↦ (hzZ j).symm
  have hA_le : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (z_sub : Fin n → ℝ) ≤ fun i ↦ (b i : ℝ) := by
    have hz_val : (z_sub : Fin n → ℝ) = v - ∑ i : Fin l, (x_sub i : Fin n → ℝ) := by simp [z_sub]
    rw [hz_val, Matrix.mulVec_sub, hPyr'.2.2.1, sub_le_self_iff, Matrix.mulVec_sum]
    refine Finset.sum_nonneg fun i _ ↦ Matrix.mem_nonnegCone_iff.mp ?_
    exact (Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp (hx_hb i))).2.1
  have hz_not_mem : (z_sub : Fin n → ℝ) ∉ pyramid A a b b_a :=
    fun hmem ↦ isLatticeFreePolyhedron_iff.mp hlf _ hmem hz_int
  have ha_gt : (b_a : ℝ) < (fun j ↦ (a j : ℝ)) ⬝ᵥ (z_sub : Fin n → ℝ) := by
    by_contra hle; push Not at hle; exact hz_not_mem (mem_pyramid_iff.mpr ⟨hA_le, hle⟩)
  have ha_Z_gt : b_a < a ⬝ᵥ zZ := by
    rw [hz_eq, show (fun j ↦ (a j : ℝ)) ⬝ᵥ (fun j ↦ (zZ j : ℝ)) = ((a ⬝ᵥ zZ : ℤ) : ℝ) by
      simp [dotProduct]] at ha_gt
    exact Int.cast_lt.mp ha_gt
  have ha_ge : (b_a : ℝ) + 1 ≤ (fun j ↦ (a j : ℝ)) ⬝ᵥ (z_sub : Fin n → ℝ) := by
    rw [hz_eq, show (fun j ↦ (a j : ℝ)) ⬝ᵥ (fun j ↦ (zZ j : ℝ)) = ((a ⬝ᵥ zZ : ℤ) : ℝ) by
      simp [dotProduct]]
    exact_mod_cast (show b_a + 1 ≤ a ⬝ᵥ zZ by omega)
  have hz_diff : (fun j ↦ (a j : ℝ)) ⬝ᵥ (z_sub : Fin n → ℝ) -
      (fun j ↦ (a j : ℝ)) ⬝ᵥ v =
      ∑ i : Fin l, -((fun j ↦ (a j : ℝ)) ⬝ᵥ (x_sub i : Fin n → ℝ)) := by
    have hz_val : (z_sub : Fin n → ℝ) = v - ∑ i : Fin l, (x_sub i : Fin n → ℝ) := by simp [z_sub]
    rw [hz_val, dotProduct_sub, dotProduct_sum]; simp [Finset.sum_neg_distrib]
  have hsum_le : ∑ i : Fin l, -((fun j ↦ (a j : ℝ)) ⬝ᵥ (x_sub i : Fin n → ℝ)) ≤ (l : ℝ) * M := by
    calc ∑ i : Fin l, -((fun j ↦ (a j : ℝ)) ⬝ᵥ (x_sub i : Fin n → ℝ))
        ≤ ∑ _ : Fin l, M := Finset.sum_le_sum fun i _ ↦ hM_bound _ (hx_hb i)
      _ = (l : ℝ) * M := by simp
  have hl_mul : (l : ℝ) * M ≤ M * (AddCommGroup.genDiamWith H : ℝ) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl_le) hM_nn
  rw [(singleWidth_pyramid_eq_of_interior_nonempty hPyr hfull).2]
  linarith

/-- **Sharp Theorem 1.2** (`genDiamWith H` version, used for simplex width bounds): for any
lattice-free pyramid `P(A, a, b, b_a)` with `(interior C(A)).Nonempty`, lattice basis `B` of
`rhsLattice A`, and `AB = A * B`,
`w^a(P) ≤ (Δ / gcd(A)) * hilbertBasisHeight R(AB) C(AB) ℤ^n * genDiamWith H - 1`. -/
theorem facetWidthPyramid_le_genDiamWith {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) :
    let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
    let q : ↥(rhsLattice A) →+ G := QuotientAddGroup.mk' _
    let H : Set G :=
      q '' {x : ↥(rhsLattice A) | (x : Fin n → ℝ) ∈ Optimization.coneHilbertBasis
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (rhsLattice A)}
    let Δ := (Matrix.of (Fin.snoc A a)).maxFullColMinor
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Δ : ℝ) / (A.colMinorGcd : ℝ)) *
        Optimization.hilbertBasisHeight AB.normalizedRayGensReal
          (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) *
        (AddCommGroup.genDiamWith H : ℝ) - 1 := by
  intro G q H Δ
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨hAB_rank, ha'_dual, hΔ_snoc, hdot'⟩ :=
    dual_snoc_transfer hPyr'.1 hPyr'.2.1 hB hAB hPyr'.2.2.2.2.1
  have hHB_eq := coneHilbertBasis_rhsLattice_eq_image_of_isLatticeBasis hB hAB
  have hM_nn : 0 ≤ ((Δ : ℝ) / (A.colMinorGcd : ℝ)) *
      Optimization.hilbertBasisHeight AB.normalizedRayGensReal
        (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) :=
    mul_nonneg (div_nonneg (Int.cast_nonneg (Matrix.maxFullColMinor_nonneg _))
      (Nat.cast_nonneg _)) (Optimization.hilbertBasisHeight_nonneg _ _ _)
  refine facetWidthPyramid_le_of_dual_bound hPyr hlf hfull hM_nn fun h hh ↦ ?_
  obtain ⟨h', hh', rfl⟩ := hHB_eq ▸ hh
  rw [hdot' h']
  have hlem := neg_dotProduct_le_hilbertBasisHeight_mul_maxFullColMinor hAB_rank ha'_dual hh'
  rw [hΔ_snoc] at hlem
  linarith

/-- **Theorem 1.2 (3)**:
`w^a(P) ≤ (Δ / gcd(A)) * hilbertBasisHeight R(AB) C(AB) ℤ^n * diam(Λ / ℤ^n) - 1`. -/
theorem facetWidthPyramid_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hPyr : IsPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) :
    let Δ := (Matrix.of (Fin.snoc A a)).maxFullColMinor
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Δ : ℝ) / (A.colMinorGcd : ℝ)) *
        Optimization.hilbertBasisHeight AB.normalizedRayGensReal
          (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) *
        (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
          (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 := by
  intro Δ
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hsharp := facetWidthPyramid_le_genDiamWith hPyr hlf hfull hB hAB
  have hfin : Finite (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) :=
    finite_quotient_rhsLattice A hPyr'.1 hPyr'.2.1
  have hcl := coneHilbertBasis_rhsLattice_closure_quotient hPyr'.1 hPyr'.2.1 hfull
  have hdiam : (AddCommGroup.genDiamWith _ : ℝ) ≤
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) :=
    Nat.cast_le.mpr (AddCommGroup.genDiamWith_le_genDiam hcl)
  have hcoeff_nn : 0 ≤ ((Δ : ℝ) / (A.colMinorGcd : ℝ)) *
      Optimization.hilbertBasisHeight AB.normalizedRayGensReal
        (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) :=
    mul_nonneg (div_nonneg (Int.cast_nonneg (Matrix.maxFullColMinor_nonneg _))
      (Nat.cast_nonneg _)) (Optimization.hilbertBasisHeight_nonneg _ _ _)
  exact hsharp.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hdiam hcoeff_nn) 1)

/-- Basis-only version of Theorem 1.2 (3): given only `B` a lattice basis of `rhsLattice A`,
produces `AB` and proves `(3)`. -/
theorem facetWidthPyramid_le_of_isLatticeBasis {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ))) :
    ∃ AB : Matrix (Fin m) (Fin n) ℤ,
      AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
        (((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ)) *
          Optimization.hilbertBasisHeight AB.normalizedRayGensReal
            (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) *
          (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
            (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨AB, hAB, _⟩ := exists_int_mul_of_isLatticeBasis_rhsLattice hPyr'.1 hPyr'.2.1 hB
  exact ⟨AB, hAB, facetWidthPyramid_le hPyr hlf hfull hB hAB⟩

private lemma colMinorGcd_le_maxFullColMinor_snoc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) (a : Fin n → ℤ) :
    (A.colMinorGcd : ℤ) ≤ (Matrix.of (Fin.snoc A a)).maxFullColMinor := by
  obtain ⟨hmin_pos, e, he⟩ := Matrix.minInvColMinor_pos_of_rank_eq hr
  have hdet_ne : (A.submatrix e id).det ≠ 0 := fun h0 ↦ by
    rw [h0, Int.natAbs_zero] at he; omega
  have hA_pos : 0 < A.maxFullColMinor := lt_of_lt_of_le (abs_pos.mpr hdet_ne)
    (A.abs_det_submatrix_le_maxFullColMinor e)
  have hdvd_le : (A.colMinorGcd : ℤ) ≤ A.maxFullColMinor :=
    Int.le_of_dvd hA_pos (Matrix.colMinorGcd_dvd_maxFullColMinor A)
  have hsnoc_le : A.maxFullColMinor ≤ (Matrix.of (Fin.snoc A a)).maxFullColMinor := by
    classical
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨Matrix.maxFullColMinor_nonneg _, fun e' _ ↦ ?_⟩
    let e'' : Fin n ↪ Fin (m + 1) := e'.trans Fin.castSuccEmb
    have hsub : (Matrix.of (Fin.snoc A a)).submatrix e'' id = A.submatrix e' id := by
      ext i j
      change Fin.snoc (α := fun _ ↦ Fin n → ℤ) (fun r ↦ A r) a (e' i).castSucc j = A (e' i) j
      rw [Fin.snoc_castSucc]
    rw [← hsub]
    exact (Matrix.of (Fin.snoc A a)).abs_det_submatrix_le_maxFullColMinor e''
  exact hdvd_le.trans hsnoc_le

private lemma diam_bound_le_sub_two {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin n → ℤ}
    {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hPyr : IsPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    let Δ := (Matrix.of (Fin.snoc A a)).maxFullColMinor
    ((Δ : ℝ) / (A.colMinorGcd : ℝ)) *
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 ≤ (Δ : ℝ) - 2 := by
  intro Δ
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hfin : Finite (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) :=
    finite_quotient_rhsLattice A hPyr'.1 hPyr'.2.1
  have h2 : 2 ≤ A.colMinorGcd := two_le_colMinorGcd_of_isLatticeFree_pyramid hPyr hlf
  have hgcd_pos : (0 : ℝ) < (A.colMinorGcd : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : Nat.card (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) =
      A.colMinorGcd := natCard_quotient_rhsLattice A hPyr'.1 hPyr'.2.1
  have hdiam_le : (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
      (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) ≤ (A.colMinorGcd : ℝ) - 1 := by
    have hle : AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) ≤ A.colMinorGcd - 1 :=
      hcard ▸ AddCommGroup.genDiam_le_card_sub_one _
    have hcast : ((A.colMinorGcd - 1 : ℕ) : ℝ) = (A.colMinorGcd : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact hcast ▸ Nat.cast_le.mpr hle
  have hΔ_ge : (A.colMinorGcd : ℝ) ≤ (Δ : ℝ) := by
    exact_mod_cast colMinorGcd_le_maxFullColMinor_snoc A hPyr'.2.1 a
  have hΔ_nn : 0 ≤ (Δ : ℝ) := Int.cast_nonneg (Matrix.maxFullColMinor_nonneg _)
  have hstep1 : ((Δ : ℝ) / (A.colMinorGcd : ℝ)) * (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
      (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 ≤
      ((Δ : ℝ) / (A.colMinorGcd : ℝ)) * ((A.colMinorGcd : ℝ) - 1) - 1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left hdiam_le (div_nonneg hΔ_nn hgcd_pos.le)) 1
  have hid : ((Δ : ℝ) / (A.colMinorGcd : ℝ)) * ((A.colMinorGcd : ℝ) - 1) - 1 =
      (Δ : ℝ) - (Δ : ℝ) / (A.colMinorGcd : ℝ) - 1 := by
    field_simp [hgcd_pos.ne']
  have hratio : 1 ≤ (Δ : ℝ) / (A.colMinorGcd : ℝ) := (one_le_div hgcd_pos).mpr hΔ_ge
  linarith

/-- **Theorem 1.2 (4)**, local SHC version: if `AB` satisfies
`ConeSatisfiesSHC AB`, then `w^a(P) ≤ Δ - 2`. -/
theorem facetWidthPyramid_le_sub_two_of_coneSatisfiesSHC {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty)
    {B : Matrix (Fin n) (Fin n) ℚ}
    (hB : IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)))
    {AB : Matrix (Fin m) (Fin n) ℤ}
    (hAB : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B)
    (hSHC : Optimization.ConeSatisfiesSHC AB) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hAB_rank : (AB.map (Int.cast : ℤ → ℝ)).rank = n :=
    rank_eq_of_int_mul_ratBasis hPyr'.2.1 hB hAB
  have hht : Optimization.hilbertBasisHeight AB.normalizedRayGensReal
      (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) ≤ 1 :=
    (Optimization.coneSatisfiesSHC_iff_hilbertBasisHeight_le_one
      (mulVecLin_inj_of_rank_eq hAB_rank)).mp hSHC
  have h3 := facetWidthPyramid_le hPyr hlf hfull hB hAB
  have hratio_nn : 0 ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) :=
    div_nonneg (Int.cast_nonneg (Matrix.maxFullColMinor_nonneg _)) (Nat.cast_nonneg _)
  have hdiam_nn : 0 ≤ (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
      (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) := Nat.cast_nonneg _
  have hstep : (((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ)) *
      Optimization.hilbertBasisHeight AB.normalizedRayGensReal
        (AB.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)) *
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 ≤
      (((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ)) *
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) - 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hht hratio_nn) hdiam_nn
    linarith
  exact h3.trans (hstep.trans (diam_bound_le_sub_two hPyr hlf))

/-- **Theorem 1.2 (4)**, Strong HBC version. -/
theorem facetWidthPyramid_le_sub_two_of_strongHBC
    (hSHC : Optimization.StrongHilbertBasisConjecture) {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨B, _, _, _, hB, _, ⟨AB, hAB⟩⟩ := exists_rat_latticeBasis_rhsLattice A hPyr'.1 hPyr'.2.1
  have hAB_rank : (AB.map (Int.cast : ℤ → ℝ)).rank = n :=
    rank_eq_of_int_mul_ratBasis hPyr'.2.1 hB hAB
  rw [Optimization.strongHilbertBasisConjecture_iff] at hSHC
  exact facetWidthPyramid_le_sub_two_of_coneSatisfiesSHC hPyr hlf hfull hB hAB
    (hSHC m n AB hPyr'.1 hAB_rank)

/-- **Theorem 1.2 (4)**, Weak HBC version. -/
theorem facetWidthPyramid_le_sub_two_of_weakHBC
    (hWHC : Optimization.WeakHilbertBasisConjecture) {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {a : Fin n → ℤ} {b : Fin m → ℤ} {b_a : ℤ} {v : Fin n → ℝ}
    (hPyr : IsPyramid A a b b_a v) (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a))
    (hfull : (interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty) :
    singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) ≤
      ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) - 2 := by
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  obtain ⟨B, _, _, _, hB, _, ⟨AB, hAB⟩⟩ := exists_rat_latticeBasis_rhsLattice A hPyr'.1 hPyr'.2.1
  obtain ⟨hAB_rank, ha'_dual, hΔ_snoc, hdot'⟩ :=
    dual_snoc_transfer hPyr'.1 hPyr'.2.1 hB hAB hPyr'.2.2.2.2.1
  have hHB_eq := coneHilbertBasis_rhsLattice_eq_image_of_isLatticeBasis hB hAB
  have hM_nn : 0 ≤ ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) :=
    div_nonneg (Int.cast_nonneg (Matrix.maxFullColMinor_nonneg _)) (Nat.cast_nonneg _)
  have hsharp := facetWidthPyramid_le_of_dual_bound hPyr hlf hfull hM_nn fun h hh ↦ by
    obtain ⟨h', hh', rfl⟩ := hHB_eq ▸ hh
    rw [hdot' h']
    exact hΔ_snoc ▸ weakHilbertBasisConjecture_rat_of_weak hWHC AB hPyr'.1 hAB_rank ha'_dual hh'
  have hfin : Finite (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)) :=
    finite_quotient_rhsLattice A hPyr'.1 hPyr'.2.1
  have hcl := coneHilbertBasis_rhsLattice_closure_quotient hPyr'.1 hPyr'.2.1 hfull
  have hdiam : (AddCommGroup.genDiamWith _ : ℝ) ≤
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) :=
    Nat.cast_le.mpr (AddCommGroup.genDiamWith_le_genDiam hcl)
  exact hsharp.trans ((sub_le_sub_right (mul_le_mul_of_nonneg_left hdiam hM_nn) 1).trans
    (diam_bound_le_sub_two hPyr hlf))

end Theorem12

end Papers.arxiv_2110_02893
