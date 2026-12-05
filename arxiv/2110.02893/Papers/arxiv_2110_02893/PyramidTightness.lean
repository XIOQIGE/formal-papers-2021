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
public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.LatticeDetAndDualBound
public import Papers.arxiv_2110_02893.Pyramids

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pyramid Non-Full-Dimensional Counterexample and `S^G` Tightness Family

Formalization of the sharpness and boundary witnesses for Theorem 1.2 of Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms:

- `nonFullDim_pyramid_counterexample`: compiled-source counterexample showing that
  `(interior C(A)).Nonempty` cannot be omitted in Theorem 1.2 even when `-a ∈ interior C(A)*`.
- `tightnessPyramidMatrix`, `tightnessPyramidRhs`, `tightnessPyramidNormal`,
  `tightnessPyramidTopRhs`, `tightnessPyramidApex`, and `tightnessPyramid_singleWidth_eq`:
  the tightness family `S^G` (`hilbert_paper.tex` lines 575–630) realizing equality in `(3)`
  for every finite abelian group `G`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Private helpers -/

section Helpers

private lemma mulVec_intCast_real_eq {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℤ) (v : Fin l → ℤ) :
    (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (v j : ℝ)) = fun i ↦ ((M *ᵥ v) i : ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma diag_intCast_mulVec_apply {N : ℕ} (s : Fin N → ℕ) (x : Fin N → ℝ) (i : Fin N) :
    ((Matrix.diagonal (fun k ↦ (s k : ℤ))).map (Int.cast : ℤ → ℝ) *ᵥ x) i =
      (s i : ℝ) * x i := by
  have hdiag : (Matrix.diagonal (fun k ↦ (s k : ℤ))).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun k ↦ (s k : ℝ) := by
    ext a b; by_cases h : a = b <;> simp [h]
  rw [hdiag, Matrix.mulVec_diagonal]

end Helpers

/-! ### Non-full-dimensional pyramid counterexample -/

section Counterexample

/-- **Compiled-source counterexample for Theorem 1.2**:
Even when `IsFullDimPyramid A a b b_a v` holds (hence `-a ∈ interior C(A)*`, boundedness holds,
and `P` is lattice-free), if `(interior C(A)).Nonempty` fails, then `w^a(P)` can exceed both
`Δ - 2` and the bound `(3)` of Theorem 1.2 (here `w^a(P) = 10` while `Δ = 2`, `gcd(A) = 2`,
and `AB` satisfies `ConeSatisfiesSHC AB`). -/
theorem nonFullDim_pyramid_counterexample :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![2, 0], ![-2, 0], ![0, 1]]
    let b : Fin 3 → ℤ := ![1, -1, 0]
    let v : Fin 2 → ℝ := ![(1 / 2 : ℝ), 0]
    let a : Fin 2 → ℤ := ![0, -1]
    let b_a : ℤ := 10
    IsFullDimPyramid A a b b_a v ∧
      IsLatticeFreePolyhedron (pyramid A a b b_a) ∧
      (Matrix.of (Fin.snoc A a)).maxFullColMinor = 2 ∧
      A.colMinorGcd = 2 ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℚ,
        IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)) ∧
        ∃ AB : Matrix (Fin 3) (Fin 2) ℤ,
          AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B ∧
          Optimization.ConeSatisfiesSHC AB) ∧
      ((interior (A.map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty → False) ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) = 10 := by
  intro A b v a b_a
  let A_R : Matrix (Fin 3) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hrank : A_R.rank = 2 := by
    refine le_antisymm (by simpa using Matrix.rank_le_width A_R) ?_
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨⟨![0, 2], by decide⟩, Function.Embedding.refl (Fin 2), ?_⟩
    have hdet : (A_R.submatrix (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
        (Function.Embedding.refl (Fin 2))).det = 2 := by
      rw [Matrix.det_fin_two]; simp [A_R, A]
    rw [hdet]; norm_num
  have hAv : A_R *ᵥ v = fun i ↦ (b i : ℝ) := by
    ext i; fin_cases i <;> simp [A_R, A, b, v, Matrix.mulVec, dotProduct]
  have ha_ne : a ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num [a] at this
  have hC_char (y : Fin 2 → ℝ) : y ∈ A_R.nonnegCone ↔ y 0 = 0 ∧ 0 ≤ y 1 := by
    rw [Matrix.mem_nonnegCone_iff]
    refine ⟨fun h ↦ ?_, fun ⟨hy0, hy1⟩ i ↦ ?_⟩
    · have h0 : 0 ≤ 2 * y 0 := by simpa [A_R, A, Matrix.mulVec, dotProduct] using h 0
      have h1 : 0 ≤ -2 * y 0 := by simpa [A_R, A, Matrix.mulVec, dotProduct] using h 1
      have h2 : 0 ≤ y 1 := by simpa [A_R, A, Matrix.mulVec, dotProduct] using h 2
      exact ⟨by linarith, h2⟩
    · fin_cases i <;> simp [A_R, A, Matrix.mulVec, dotProduct, hy0, hy1]
  have ha_int_dual :
      (fun j ↦ -(a j : ℝ)) ∈ interior (Matrix.coneDual A_R.nonnegCone) := by
    have hsub : Metric.ball (fun j ↦ -(a j : ℝ)) (1 / 2) ⊆ Matrix.coneDual A_R.nonnegCone := by
      intro c' hc'
      rw [Metric.mem_ball, dist_eq_norm] at hc'
      have h1 : |c' 1 - 1| < 1 / 2 := by
        have hle := norm_le_pi_norm (c' - fun j ↦ -(a j : ℝ)) 1
        have hlt : ‖(c' - fun j ↦ -(a j : ℝ)) 1‖ < 1 / 2 := lt_of_le_of_lt hle hc'
        rw [Pi.sub_apply, Real.norm_eq_abs] at hlt
        have ha1 : (-(a 1 : ℝ)) = 1 := by simp [a]
        rwa [ha1] at hlt
      have hc'1 : 0 < c' 1 := by linarith [(abs_lt.mp h1).1]
      rw [Matrix.mem_coneDual_iff]
      intro y hy
      obtain ⟨hy0, hy1⟩ := (hC_char y).mp hy
      simp [dotProduct, hy0, mul_nonneg hy1 hc'1.le]
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  have hdot_v : (fun j ↦ (a j : ℝ)) ⬝ᵥ v < (b_a : ℝ) := by
    simp [a, v, b_a, dotProduct]
  have hFull : IsFullDimPyramid A a b b_a v := by
    rw [isFullDimPyramid_def, isPyramid_def]
    exact ⟨⟨by decide, hrank, hAv, ha_ne, interior_subset ha_int_dual, hdot_v⟩, ha_int_dual⟩
  have hP_char (x : Fin 2 → ℝ) :
      x ∈ pyramid A a b b_a ↔ x 0 = 1 / 2 ∧ -10 ≤ x 1 ∧ x 1 ≤ 0 := by
    rw [mem_pyramid_iff]
    refine ⟨fun ⟨hA, ha⟩ ↦ ?_, fun ⟨hx0, hx1_lo, hx1_hi⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have h0 : 2 * x 0 ≤ 1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hA 0
      have h1 : -2 * x 0 ≤ -1 := by simpa [A, b, Matrix.mulVec, dotProduct] using hA 1
      have h2 : x 1 ≤ 0 := by simpa [A, b, Matrix.mulVec, dotProduct] using hA 2
      have ha' : -x 1 ≤ 10 := by simpa [a, b_a, dotProduct] using ha
      exact ⟨by linarith, by linarith, h2⟩
    · fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, hx0, hx1_hi]
    · simp [a, b_a, dotProduct]; linarith
  have hlf : IsLatticeFreePolyhedron (pyramid A a b b_a) := by
    rw [isLatticeFreePolyhedron_iff]
    intro x hx hx_int
    have hx0 : x 0 = 1 / 2 := ((hP_char x).mp hx).1
    obtain ⟨z0, hz0⟩ := mem_intPoints_iff.mp hx_int 0
    have h2 : (2 * z0 : ℤ) = 1 :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith [hz0, hx0])
    omega
  have hmax : (Matrix.of (Fin.snoc A a)).maxFullColMinor = 2 := by
    classical
    let M := Matrix.of (Fin.snoc A a)
    have hle_each : ∀ i j : Fin 4, i ≠ j → |(Matrix.of ![M i, M j]).det| ≤ 2 := by decide
    have hle : M.maxFullColMinor ≤ 2 := by
      rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
      refine ⟨by decide, fun e _ ↦ ?_⟩
      have hsub : M.submatrix e id = Matrix.of ![M (e 0), M (e 1)] := by
        ext r c; fin_cases r <;> rfl
      rw [hsub]; exact hle_each (e 0) (e 1) (e.injective.ne (by decide))
    have hge : 2 ≤ M.maxFullColMinor := by
      let e : Fin 2 ↪ Fin 4 := ⟨![0, 2], by decide⟩
      have hdet : |(M.submatrix e id).det| = 2 := by decide
      exact hdet ▸ M.abs_det_submatrix_le_maxFullColMinor e
    exact le_antisymm hle hge
  have hgcd : A.colMinorGcd = 2 := by
    have hdvd1 : A.colMinorGcd ∣ 2 := by
      let e : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
      have hdet : ((A.submatrix e id).det : ℤ) = ((2 : ℕ) : ℤ) := by decide
      exact Int.ofNat_dvd.mp (hdet ▸ Matrix.colMinorGcd_dvd_det_submatrix A e)
    have hdvd2 : 2 ∣ A.colMinorGcd := by
      rw [Matrix.dvd_colMinorGcd_iff]; intro e
      have hpair : ∀ i j : Fin 3, (2 : ℤ) ∣ (Matrix.of ![A i, A j]).det := by decide
      have hsub : A.submatrix e id = Matrix.of ![A (e 0), A (e 1)] := by
        ext r c; fin_cases r <;> rfl
      rw [hsub]; exact hpair (e 0) (e 1)
    exact Nat.dvd_antisymm hdvd1 hdvd2
  have hex_B : ∃ B : Matrix (Fin 2) (Fin 2) ℚ,
      IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)) ∧
      ∃ AB : Matrix (Fin 3) (Fin 2) ℤ,
        AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B ∧
        Optimization.ConeSatisfiesSHC AB := by
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1 / 2, 0], ![0, 1]]
    let B_R : Matrix (Fin 2) (Fin 2) ℝ := B.map (Rat.cast : ℚ → ℝ)
    let AB : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-1, 0], ![0, 1]]
    have hB_det : B_R.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [B_R, B]
    have hB_range : (rhsLattice A : Set (Fin 2 → ℝ)) =
        Set.range fun z : Fin 2 → ℤ ↦ B_R *ᵥ fun j ↦ (z j : ℝ) := by
      ext x; rw [SetLike.mem_coe, mem_rhsLattice_iff, mem_intPoints_iff]
      refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ i ↦ ?_⟩
      · obtain ⟨k0, hk0⟩ := h 0; obtain ⟨k1, hk1⟩ := h 2
        simp [A, Matrix.mulVec, dotProduct] at hk0 hk1
        refine ⟨![k0, k1], funext fun j ↦ ?_⟩
        fin_cases j <;> simp [B_R, B, Matrix.mulVec, dotProduct] <;> linarith
      · rw [← hz]; fin_cases i
        · refine ⟨z 0, ?_⟩; simp [A, B_R, B, Matrix.mulVec, dotProduct]
        · refine ⟨-z 0, ?_⟩; simp [A, B_R, B, Matrix.mulVec, dotProduct]
        · refine ⟨z 1, ?_⟩; simp [A, B_R, B, Matrix.mulVec, dotProduct]
    have hAB_eq : AB.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [AB, A, B, Matrix.mul_apply]
    have hAB_SHC : Optimization.ConeSatisfiesSHC AB := by
      rw [Optimization.coneSatisfiesSHC_iff]
      intro h hh
      rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff] at hh
      choose z hz using mem_intPoints_iff.mp (Optimization.mem_intLatticeReal_iff.mp hh.2.2.1)
      have hz_eq_h : h = fun j ↦ (z j : ℝ) := funext fun j ↦ (hz j).symm
      have hz_nn : ∀ i : Fin 3, 0 ≤ (AB *ᵥ z) i := fun i ↦ by
        have hi := Matrix.mem_nonnegCone_iff.mp hh.2.1 i
        rw [hz_eq_h, mulVec_intCast_real_eq] at hi
        exact Int.cast_nonneg_iff.mp hi
      have hz0 : z 0 = 0 := by
        have h0 := hz_nn 0; have h1 := hz_nn 1
        simp [AB, Matrix.mulVec, dotProduct] at h0 h1; omega
      have hz1 : 0 ≤ z 1 := by
        have h2 := hz_nn 2; simp [AB, Matrix.mulVec, dotProduct] at h2; omega
      have hz_ne : z ≠ 0 := fun h0 ↦ hh.1 (by rw [hz_eq_h, h0]; ext j; simp)
      have hz1_pos : 0 < z 1 := by
        by_contra hle
        have hz1_0 : z 1 = 0 := by omega
        apply hz_ne; ext j; fin_cases j <;> [exact hz0; exact hz1_0]
      have hz_eq : z = ![0, 1] := by
        by_contra hne
        have hz1_ge : 2 ≤ z 1 := by
          have : z 1 ≠ 1 := fun h1 ↦ hne (by ext j; fin_cases j <;> [exact hz0; exact h1])
          omega
        let z₁ : Fin 2 → ℤ := ![0, 1]
        let z₂ : Fin 2 → ℤ := ![0, z 1 - 1]
        have hz_C (w : Fin 2 → ℤ) (hw0 : w 0 = 0) (hw1 : 0 ≤ w 1) :
            (fun j ↦ (w j : ℝ)) ∈ (AB.map (Int.cast : ℤ → ℝ)).nonnegCone := by
          rw [Matrix.mem_nonnegCone_iff]; intro i
          rw [mulVec_intCast_real_eq]; apply Int.cast_nonneg
          fin_cases i <;> simp [AB, Matrix.mulVec, dotProduct, hw0, hw1]
        have hsum : h = (fun j ↦ (z₁ j : ℝ)) + (fun j ↦ (z₂ j : ℝ)) := by
          rw [hz_eq_h]; ext j; fin_cases j <;> simp [z₁, z₂, hz0]
        rcases hh.2.2.2 _ _ (hz_C z₁ rfl (by dsimp [z₁]; norm_num))
            (Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints z₁))
            (hz_C z₂ rfl (by dsimp [z₂]; omega))
            (Optimization.mem_intLatticeReal_iff.mpr (intCast_mem_intPoints z₂)) hsum with
          h0 | h0
        · have := congrFun h0 1; dsimp [z₁] at this; norm_num at this
        · have := congrFun h0 1; dsimp [z₂] at this
          have h0Z : z 1 - 1 = 0 := Int.cast_injective (α := ℝ) (by simpa using this)
          omega
      let r₀ : Fin 2 → ℤ := ![0, 1]
      have h_eq_r0 : h = fun j ↦ (r₀ j : ℝ) := by rw [hz_eq_h, hz_eq]
      have hr₀_prim : Matrix.IsPrimitiveIntVec r₀ := by
        rw [Matrix.isPrimitiveIntVec_iff]
        exact Nat.dvd_one.mp
          (Int.ofNat_dvd_left.mp (by simpa [r₀] using Matrix.intVecGcd_dvd r₀ 1))
      have hr₀_ext :
          (AB.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen
            (fun j ↦ (r₀ j : ℝ)) := by
        have hv_mem : (fun j ↦ (r₀ j : ℝ)) ∈ (AB.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
          rw [Matrix.mem_nonnegPointedCone_iff]; intro i
          fin_cases i <;> simp [AB, r₀, Matrix.mulVec, dotProduct]
        have hv_ne : (fun j ↦ (r₀ j : ℝ)) ≠ 0 := fun h0 ↦ by
          have := congrFun h0 1; norm_num [r₀] at this
        rw [PointedCone.isExtremalRayGen_iff_forall_add_mem hv_mem hv_ne]
        intro x y hx hy hxy
        have hx_nn := Matrix.mem_nonnegPointedCone_iff.mp hx
        have hy_nn := Matrix.mem_nonnegPointedCone_iff.mp hy
        have hzero (w : Fin 2 → ℝ) (hw : ∀ i : Fin 3, 0 ≤ (AB.map (Int.cast : ℤ → ℝ) *ᵥ w) i) :
            w 0 = 0 ∧ 0 ≤ w 1 := by
          have h0 : 0 ≤ w 0 := by simpa [AB, Matrix.mulVec, dotProduct] using hw 0
          have h1 : 0 ≤ -w 0 := by simpa [AB, Matrix.mulVec, dotProduct] using hw 1
          have h2 : 0 ≤ w 1 := by simpa [AB, Matrix.mulVec, dotProduct] using hw 2
          exact ⟨by linarith, h2⟩
        have hpt (w : Fin 2 → ℝ) (hw0 : w 0 = 0) (hw1 : 0 ≤ w 1) :
            w ∈ PointedCone.hull ℝ {fun j ↦ (r₀ j : ℝ)} :=
          PointedCone.mem_hull_singleton.mpr ⟨w 1, hw1, funext fun j ↦ by
            fin_cases j <;> simp [r₀, hw0]⟩
        exact ⟨hpt x (hzero x hx_nn).1 (hzero x hx_nn).2,
          hpt y (hzero y hy_nn).1 (hzero y hy_nn).2⟩
      have hr₀_ray : r₀ ∈ AB.primitiveRayGens :=
        Matrix.mem_primitiveRayGens_iff.mpr ⟨hr₀_prim, hr₀_ext⟩
      have hmaxAB : AB.maxFullColMinor ≤ 1 := by
        classical
        have hle_each : ∀ i j : Fin 3, i ≠ j → |(Matrix.of ![AB i, AB j]).det| ≤ 1 := by decide
        rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
        refine ⟨zero_le_one, fun e _ ↦ ?_⟩
        have hsub : AB.submatrix e id = Matrix.of ![AB (e 0), AB (e 1)] := by
          ext r c; fin_cases r <;> rfl
        rw [hsub]; exact hle_each (e 0) (e 1) (e.injective.ne (by decide))
      have hs1 : AB.rayScaleFactor r₀ = 1 := by
        have hpos := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₀_ray
        have hle := (Matrix.mulVec_mem_normalizedRayGens_bounds
          (Matrix.mem_normalizedRayGens_iff.mpr ⟨r₀, hr₀_ray, rfl⟩) 2).2.1.trans hmaxAB
        have hmul : (AB *ᵥ ((AB.rayScaleFactor r₀ : ℤ) • r₀)) 2 =
            (AB.rayScaleFactor r₀ : ℤ) := by
          simp [AB, r₀, Matrix.mulVec, dotProduct]
        rw [hmul] at hle; omega
      rw [h_eq_r0]
      exact subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
        (Matrix.mem_normalizedRayGensReal_iff.mpr
          ⟨r₀, Matrix.mem_normalizedRayGens_iff.mpr ⟨r₀, hr₀_ray, by simp [hs1]⟩, rfl⟩))
    exact ⟨B, (isLatticeBasis_def _ _).mpr ⟨hB_det, hB_range⟩, AB, hAB_eq, hAB_SHC⟩
  have hno_int : (interior A_R.nonnegCone).Nonempty → False := fun ⟨x, hx⟩ ↦ by
    have hx' := Matrix.mem_interior_nonnegCone_iff.mp hx
    have h0 := hx' 0 (fun h ↦ by have := congrFun h 0; norm_num [A_R, A] at this)
    have h1 := hx' 1 (fun h ↦ by have := congrFun h 0; norm_num [A_R, A] at this)
    simp [A_R, A, Matrix.mulVec, dotProduct] at h0 h1; linarith
  have hwidth : singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) = 10 := by
    have him : (fun x : Fin 2 → ℝ ↦ (fun j ↦ (a j : ℝ)) ⬝ᵥ x) '' pyramid A a b b_a =
        Set.Icc (0 : ℝ) 10 := by
      ext y; refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨_, hx1_lo, hx1_hi⟩ := (hP_char x).mp hx
        simp only [a, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add]
        exact ⟨by linarith, by linarith⟩
      · refine ⟨![1 / 2, -y], (hP_char ![1 / 2, -y]).mpr ⟨rfl, by dsimp; linarith [hy.2],
          by dsimp; linarith [hy.1]⟩, ?_⟩
        simp [a, dotProduct]
    rw [singleWidth_apply, him, csSup_Icc (by norm_num), csInf_Icc (by norm_num)]
    norm_num
  exact ⟨hFull, hlf, hmax, hgcd, hex_B, hno_int, hwidth⟩

end Counterexample

/-! ### Tightness family `S^G` for arbitrary finite abelian groups -/

section TightnessFamily

/-- Constraint matrix `diagonal (s_1, ..., s_N)` for the tightness family `S^G`. -/
def tightnessPyramidMatrix {N : ℕ} (s : Fin N → ℕ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.diagonal fun i ↦ (s i : ℤ)

/-- Definitional unfolding of `tightnessPyramidMatrix`. -/
lemma tightnessPyramidMatrix_def {N : ℕ} (s : Fin N → ℕ) :
    tightnessPyramidMatrix s = Matrix.diagonal fun i ↦ (s i : ℤ) := by rfl

/-- Entrywise formula for `tightnessPyramidMatrix`. -/
@[simp]
lemma tightnessPyramidMatrix_apply {N : ℕ} (s : Fin N → ℕ) (i j : Fin N) :
    tightnessPyramidMatrix s i j = if i = j then (s i : ℤ) else 0 := by
  simp [tightnessPyramidMatrix_def, Matrix.diagonal_apply]

/-- Right-hand side `(-1, ..., -1)` for `S^G`. -/
def tightnessPyramidRhs (N : ℕ) : Fin N → ℤ := fun _ ↦ (-1 : ℤ)

/-- Definitional unfolding of `tightnessPyramidRhs`. -/
lemma tightnessPyramidRhs_def (N : ℕ) :
    tightnessPyramidRhs N = fun _ ↦ (-1 : ℤ) := by rfl

/-- Entrywise evaluation of `tightnessPyramidRhs`. -/
@[simp]
lemma tightnessPyramidRhs_apply (N : ℕ) (i : Fin N) : tightnessPyramidRhs N i = -1 := by rfl

/-- Facet normal `(-s_1, ..., -s_N)` for `S^G`. -/
def tightnessPyramidNormal {N : ℕ} (s : Fin N → ℕ) : Fin N → ℤ := fun i ↦ -(s i : ℤ)

/-- Definitional unfolding of `tightnessPyramidNormal`. -/
lemma tightnessPyramidNormal_def {N : ℕ} (s : Fin N → ℕ) :
    tightnessPyramidNormal s = fun i ↦ -(s i : ℤ) := by rfl

/-- Entrywise evaluation of `tightnessPyramidNormal`. -/
@[simp]
lemma tightnessPyramidNormal_apply {N : ℕ} (s : Fin N → ℕ) (i : Fin N) :
    tightnessPyramidNormal s i = -(s i : ℤ) := by rfl

/-- Top right-hand side `(∑ i, s_i) - 1` for `S^G`. -/
def tightnessPyramidTopRhs {N : ℕ} (s : Fin N → ℕ) : ℤ := (∑ i : Fin N, (s i : ℤ)) - 1

/-- Definitional unfolding of `tightnessPyramidTopRhs`. -/
lemma tightnessPyramidTopRhs_def {N : ℕ} (s : Fin N → ℕ) :
    tightnessPyramidTopRhs s = (∑ i : Fin N, (s i : ℤ)) - 1 := by rfl

/-- Apex `(-1/s_1, ..., -1/s_N)` for `S^G`. -/
noncomputable def tightnessPyramidApex {N : ℕ} (s : Fin N → ℕ) : Fin N → ℝ :=
  fun i ↦ -((s i : ℝ)⁻¹)

/-- Definitional unfolding of `tightnessPyramidApex`. -/
lemma tightnessPyramidApex_def {N : ℕ} (s : Fin N → ℕ) :
    tightnessPyramidApex s = fun i ↦ -((s i : ℝ)⁻¹) := by rfl

/-- Entrywise evaluation of `tightnessPyramidApex`. -/
@[simp]
lemma tightnessPyramidApex_apply {N : ℕ} (s : Fin N → ℕ) (i : Fin N) :
    tightnessPyramidApex s i = -((s i : ℝ)⁻¹) := by rfl

private lemma tightnessPyramid_det {N : ℕ} (s : Fin N → ℕ) :
    (tightnessPyramidMatrix s).det = ∏ i : Fin N, (s i : ℤ) := by
  rw [tightnessPyramidMatrix_def, Matrix.det_diagonal]

private lemma tightnessPyramidMatrix_mulVec_apply {N : ℕ} (s : Fin N → ℕ) (x : Fin N → ℝ)
    (i : Fin N) :
    ((tightnessPyramidMatrix s).map (Int.cast : ℤ → ℝ) *ᵥ x) i = (s i : ℝ) * x i := by
  rw [tightnessPyramidMatrix_def, diag_intCast_mulVec_apply]

private lemma one_snoc_neg_one_maxFullColMinor (N : ℕ) :
    (Matrix.of (Fin.snoc (α := fun _ ↦ Fin N → ℤ)
      (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℤ) i) (fun _ ↦ (-1 : ℤ)))).maxFullColMinor = 1 := by
  classical
  let E : Matrix (Fin (N + 1)) (Fin N) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin N → ℤ)
    (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℤ) i) (fun _ ↦ (-1 : ℤ)))
  have hle : E.maxFullColMinor ≤ 1 := by
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨zero_le_one, fun e _ ↦ ?_⟩
    by_cases hlast : Fin.last N ∈ Set.range e
    · obtain ⟨i_last, hi_last⟩ := hlast
      let miss : Finset (Fin (N + 1)) := Finset.univ \ Finset.univ.image e
      have hmiss_card : miss.card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hmiss_card
      have hk₀_not : k₀ ∉ Set.range e := by
        have hm : k₀ ∈ miss := hk₀ ▸ Finset.mem_singleton_self k₀
        simpa [miss] using hm
      have hk₀_ne : k₀ ≠ Fin.last N := fun h ↦ hk₀_not ⟨i_last, hi_last.trans h.symm⟩
      obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hk₀_ne
      have hf (i : Fin N) (hi : i ≠ i_last) :
          ∃ j : Fin N, e i = j.castSucc ∧ j ≠ j₀ := by
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr
          fun h ↦ hi (e.injective (h.trans hi_last.symm))
        exact ⟨j, hj.symm, fun heq ↦ hk₀_not ⟨i, hj.symm.trans (by rw [heq, hj₀])⟩⟩
      let τ_fun : Fin N → Fin N := fun i ↦ if hi : i = i_last then j₀ else (hf i hi).choose
      have hτ_inj : Function.Injective τ_fun := fun a b hab ↦ by
        by_cases ha : a = i_last <;> by_cases hb : b = i_last
        · exact ha.trans hb.symm
        · exfalso; have hsp := (hf b hb).choose_spec
          simp only [τ_fun, ha, hb, ↓reduceDIte] at hab; exact hsp.2 hab.symm
        · exfalso; have hsp := (hf a ha).choose_spec
          simp only [τ_fun, ha, hb, ↓reduceDIte] at hab; exact hsp.2 hab
        · have ha_sp := (hf a ha).choose_spec; have hb_sp := (hf b hb).choose_spec
          simp only [τ_fun, ha, hb, ↓reduceDIte] at hab
          exact e.injective (ha_sp.1.trans (by rw [hab, ← hb_sp.1]))
      let τ : Equiv.Perm (Fin N) :=
        Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      have hM_last (c : Fin N) : (E.submatrix e id) i_last c = -1 := by
        change E (e i_last) c = -1
        rw [hi_last]; simp [E, Fin.snoc_last]
      have hM_ne {i : Fin N} (hi : i ≠ i_last) (c : Fin N) :
          (E.submatrix e id) i c = if τ i = c then 1 else 0 := by
        have hsp := (hf i hi).choose_spec
        have hτi : τ i = (hf i hi).choose := by simp [τ, τ_fun, hi]
        change E (e i) c = _
        rw [hsp.1, ← hτi]
        simp [E, Fin.snoc_castSucc, Matrix.one_apply]
      rw [← Matrix.det_transpose (E.submatrix e id), Matrix.det_apply]
      have hsum_single :
          (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N,
            (E.submatrix e id) i (σ i)) =
          Equiv.Perm.sign τ • ∏ i : Fin N, (E.submatrix e id) i (τ i) := by
        refine Finset.sum_eq_single τ (fun σ _ hστ ↦ ?_) (fun h ↦ (h (Finset.mem_univ τ)).elim)
        suffices hzero : ∃ i : Fin N, i ≠ i_last ∧ σ i ≠ τ i by
          obtain ⟨i, hi, hne⟩ := hzero
          have hfac : (E.submatrix e id) i (σ i) = 0 := by
            rw [hM_ne hi, ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac, smul_zero]
        by_contra! hall
        apply hστ; ext i
        by_cases hi : i = i_last
        · subst hi
          have hinv : σ.symm (τ i) = i := by
            by_contra hne
            have heq := hall (σ.symm (τ i)) hne
            rw [σ.apply_symm_apply] at heq
            exact hne (τ.injective heq.symm)
          have hσeq : σ i = τ i := by
            calc σ i = σ (σ.symm (τ i)) := congrArg σ hinv.symm
              _ = τ i := σ.apply_symm_apply (τ i)
          exact congrArg Fin.val hσeq
        · exact congrArg Fin.val (hall i hi)
      simp only [Matrix.transpose_apply]
      rw [hsum_single]
      have hprod : ∏ i : Fin N, (E.submatrix e id) i (τ i) = -1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_last), hM_last]
        have hrest : ∏ i ∈ Finset.univ.erase i_last, (E.submatrix e id) i (τ i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            rw [hM_ne (Finset.mem_erase.mp hi).1, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        rw [hrest, mul_one]
      rw [hprod, Units.smul_def, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · have hf (i : Fin N) : ∃ j : Fin N, e i = j.castSucc :=
        let ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr fun h ↦ hlast ⟨i, h⟩
        ⟨j, hj.symm⟩
      let π_fun : Fin N → Fin N := fun i ↦ (hf i).choose
      have hπ_inj : Function.Injective π_fun := fun a b hab ↦
        e.injective ((hf a).choose_spec.trans (by rw [show (hf a).choose = π_fun a from rfl,
          hab, show π_fun b = (hf b).choose from rfl, ← (hf b).choose_spec]))
      let π : Equiv.Perm (Fin N) :=
        Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
      have hsub : E.submatrix e id = (1 : Matrix (Fin N) (Fin N) ℤ).submatrix π id := by
        ext i c
        change E (e i) c = (1 : Matrix (Fin N) (Fin N) ℤ) (π i) c
        rw [(hf i).choose_spec]
        simp only [E, Matrix.of_apply, Fin.snoc_castSucc]
        rfl
      rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hge : 1 ≤ E.maxFullColMinor := by
    let e : Fin N ↪ Fin (N + 1) := Fin.castSuccEmb
    have hsub : E.submatrix e id = (1 : Matrix (Fin N) (Fin N) ℤ) := by
      ext i c; change E i.castSucc c = _; simp [E, Fin.snoc_castSucc]
    have hdet : |(E.submatrix e id).det| = 1 := by rw [hsub, Matrix.det_one]; simp
    exact hdet ▸ E.abs_det_submatrix_le_maxFullColMinor e
  exact le_antisymm hle hge

/-- `S^G` is a full-dimensional simplex pyramid (`IsFullDimPyramid` & `IsSimplexPyramid`) with
nonempty cone interior whenever `|G| = ∏ i, s i ≥ 3` (every finite abelian group except
`ℤ / 2 ℤ`, where `S^{ℤ/2ℤ} = {-1/2}` is a single point with `b_a = a ⬝ᵥ v`). -/
theorem tightnessPyramid_isFullDimPyramid {N : ℕ} (hN : 1 ≤ N) (s : Fin N → ℕ)
    (hs_ge : ∀ i, 2 ≤ s i) (hcard : 3 ≤ ∏ i : Fin N, s i) :
    IsFullDimPyramid (tightnessPyramidMatrix s) (tightnessPyramidNormal s)
      (tightnessPyramidRhs N) (tightnessPyramidTopRhs s) (tightnessPyramidApex s) ∧
      IsSimplexPyramid (tightnessPyramidMatrix s) (tightnessPyramidNormal s)
        (tightnessPyramidRhs N) (tightnessPyramidTopRhs s) (tightnessPyramidApex s) ∧
      (interior ((tightnessPyramidMatrix s).map (Int.cast : ℤ → ℝ)).nonnegCone).Nonempty := by
  let A := tightnessPyramidMatrix s
  let a := tightnessPyramidNormal s
  let b := tightnessPyramidRhs N
  let b_a := tightnessPyramidTopRhs s
  let v := tightnessPyramidApex s
  let A_R := A.map (Int.cast : ℤ → ℝ)
  have hs_pos : ∀ i : Fin N, (0 : ℝ) < (s i : ℝ) := fun i ↦
    Nat.cast_pos.mpr (by have := hs_ge i; omega)
  have hrank : A_R.rank = N := by
    have hdet : A_R.det ≠ 0 := by
      have h : A_R.det = (A.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) A).symm
      rw [h, tightnessPyramid_det, Int.cast_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs_pos i).ne'
    rw [Matrix.rank_of_isUnit A_R ((Matrix.isUnit_iff_isUnit_det A_R).mpr hdet.isUnit),
      Fintype.card_fin]
  have hAv : A_R *ᵥ v = fun i ↦ (b i : ℝ) := by
    ext i
    rw [show (A_R *ᵥ v) i = (s i : ℝ) * v i from diag_intCast_mulVec_apply s v i]
    simp [v, b, mul_inv_cancel₀ (hs_pos i).ne']
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    let i₀ : Fin N := ⟨0, hN⟩
    have h := congrFun h0 i₀
    have := hs_ge i₀
    simp only [a, tightnessPyramidNormal_apply, Pi.zero_apply] at h
    omega
  have hC_iff (y : Fin N → ℝ) : y ∈ A_R.nonnegCone ↔ ∀ i : Fin N, 0 ≤ y i := by
    rw [Matrix.mem_nonnegCone_iff]
    refine forall_congr' fun i ↦ ?_
    rw [show (A_R *ᵥ y) i = (s i : ℝ) * y i from diag_intCast_mulVec_apply s y i]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h (hs_pos i), fun h ↦ mul_nonneg (hs_pos i).le h⟩
  have ha_int_dual : (fun j ↦ -(a j : ℝ)) ∈ interior (Matrix.coneDual A_R.nonnegCone) := by
    have hsub : Metric.ball (fun j ↦ -(a j : ℝ)) 1 ⊆ Matrix.coneDual A_R.nonnegCone := by
      intro c' hc'
      rw [Metric.mem_ball, dist_eq_norm] at hc'
      rw [Matrix.mem_coneDual_iff]
      intro y hy
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hC_iff y).mp hy i) ?_
      have hi : |c' i - (s i : ℝ)| < 1 := by
        have hle := norm_le_pi_norm (c' - fun j ↦ -(a j : ℝ)) i
        have hlt : ‖(c' - fun j ↦ -(a j : ℝ)) i‖ < 1 := lt_of_le_of_lt hle hc'
        simp only [Pi.sub_apply, a, tightnessPyramidNormal_apply, Int.cast_neg, Int.cast_natCast,
          neg_neg, Real.norm_eq_abs] at hlt
        exact hlt
      have hge2 : (2 : ℝ) ≤ (s i : ℝ) := by exact_mod_cast hs_ge i
      linarith [(abs_lt.mp hi).1]
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  have hdot_v : (fun j ↦ (a j : ℝ)) ⬝ᵥ v < (b_a : ℝ) := by
    have hdv : (fun j ↦ (a j : ℝ)) ⬝ᵥ v = (N : ℝ) := by
      simp only [a, v, dotProduct, tightnessPyramidNormal_apply, tightnessPyramidApex_apply,
        Int.cast_neg, Int.cast_natCast, neg_mul_neg]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_inv_cancel₀ (hs_pos i).ne']
      simp
    have hba : (b_a : ℝ) = (∑ i : Fin N, (s i : ℝ)) - 1 := by
      simp [b_a, tightnessPyramidTopRhs_def]
    have hN_lt_sum : N + 1 < ∑ i : Fin N, s i := by
      by_cases hN1 : N = 1
      · subst hN1
        simp only [Fin.prod_univ_one] at hcard
        simp only [Fin.sum_univ_one]
        omega
      · have hN2 : 2 ≤ N := by omega
        have hsum_nat : 2 * N ≤ ∑ i : Fin N, s i := by
          calc 2 * N = ∑ _ : Fin N, 2 := by simp; ring
            _ ≤ ∑ i : Fin N, s i := Finset.sum_le_sum fun i _ ↦ hs_ge i
        omega
    have hltR : (N : ℝ) + 1 < ∑ i : Fin N, (s i : ℝ) := by exact_mod_cast hN_lt_sum
    rw [hdv, hba]; linarith
  have hFull : IsFullDimPyramid A a b b_a v := by
    rw [isFullDimPyramid_def, isPyramid_def]
    exact ⟨⟨le_rfl, hrank, hAv, ha_ne, interior_subset ha_int_dual, hdot_v⟩, ha_int_dual⟩
  have hint : (interior A_R.nonnegCone).Nonempty := by
    refine ⟨fun _ ↦ 1, Matrix.mem_interior_nonnegCone_iff.mpr fun i _ ↦ ?_⟩
    rw [show (A_R *ᵥ fun _ : Fin N ↦ (1 : ℝ)) i = (s i : ℝ) * 1 from
      diag_intCast_mulVec_apply s (fun _ ↦ 1) i]
    simpa using hs_pos i
  refine ⟨hFull, ?_, hint⟩
  rw [isSimplexPyramid_def]
  exact hFull

/-- For `G = ℤ / 2 ℤ` (`N = 1`, `s = ![2]`), `S^{ℤ/2ℤ}` reduces to the single point `{-1/2}`,
so `b_a = a ⬝ᵥ v` and `IsPyramid` fails (though `tightnessPyramid_singleWidth_eq` still holds). -/
theorem tightnessPyramid_zmod2_degenerate :
    let s : Fin 1 → ℕ := ![2]
    pyramid (tightnessPyramidMatrix s) (tightnessPyramidNormal s)
      (tightnessPyramidRhs 1) (tightnessPyramidTopRhs s) = {![-(2 : ℝ)⁻¹]} ∧
      ¬ IsPyramid (tightnessPyramidMatrix s) (tightnessPyramidNormal s)
        (tightnessPyramidRhs 1) (tightnessPyramidTopRhs s) (tightnessPyramidApex s) := by
  intro s
  refine ⟨Set.ext fun x ↦ ?_, fun hPyr ↦ ?_⟩
  · rw [mem_pyramid_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hA, ha⟩ ↦ ?_, fun h ↦ ?_⟩
    · have h0 := hA 0
      rw [tightnessPyramidMatrix_mulVec_apply] at h0
      simp only [s, Matrix.cons_val_zero, Nat.cast_ofNat, tightnessPyramidRhs_apply,
        Int.cast_neg, Int.cast_one] at h0
      simp only [dotProduct, Fin.sum_univ_one, tightnessPyramidNormal_apply, s,
        Int.cast_neg, tightnessPyramidTopRhs_def] at ha
      simp only [Matrix.cons_val_zero] at h0 ha
      norm_num at ha
      ext j; fin_cases j; change x 0 = -(2 : ℝ)⁻¹; linarith
    · subst h
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        rw [tightnessPyramidMatrix_mulVec_apply]
        simp [s]
      · simp [dotProduct, tightnessPyramidNormal_apply, tightnessPyramidTopRhs_def, s]
  · have hlt := (isPyramid_def _ _ _ _ _ ▸ hPyr).2.2.2.2.2
    simp [dotProduct, tightnessPyramidNormal_apply, tightnessPyramidApex_apply,
      tightnessPyramidTopRhs_def, s] at hlt

/-- `S^G` is lattice-free whenever `∀ i, 2 ≤ s i`. -/
theorem tightnessPyramid_isLatticeFree {N : ℕ} (s : Fin N → ℕ) (hs_ge : ∀ i, 2 ≤ s i) :
    IsLatticeFreePolyhedron (pyramid (tightnessPyramidMatrix s) (tightnessPyramidNormal s)
      (tightnessPyramidRhs N) (tightnessPyramidTopRhs s)) := by
  rw [isLatticeFreePolyhedron_iff]
  intro x hx hx_int
  choose z hz using mem_intPoints_iff.mp hx_int
  have hx_eq : x = fun j ↦ (z j : ℝ) := funext fun j ↦ (hz j).symm
  obtain ⟨hA, ha⟩ := mem_pyramid_iff.mp hx
  have hz_le : ∀ i : Fin N, z i ≤ -1 := fun i ↦ by
    have hi := hA i
    rw [hx_eq, mulVec_intCast_real_eq] at hi
    dsimp only at hi
    rw [tightnessPyramidRhs_apply] at hi
    have hiZ : (tightnessPyramidMatrix s *ᵥ z) i ≤ -1 := Int.cast_le.mp hi
    have hdiag : (tightnessPyramidMatrix s *ᵥ z) i = (s i : ℤ) * z i := by
      simp [tightnessPyramidMatrix_def, Matrix.mulVec_diagonal]
    rw [hdiag] at hiZ
    have hsi : (2 : ℤ) ≤ (s i : ℤ) := by exact_mod_cast hs_ge i
    nlinarith
  have ha_ge : (∑ i : Fin N, (s i : ℤ)) ≤ tightnessPyramidNormal s ⬝ᵥ z := by
    calc (∑ i : Fin N, (s i : ℤ))
        = ∑ i : Fin N, (s i : ℤ) * 1 := by simp
      _ ≤ ∑ i : Fin N, (s i : ℤ) * (-z i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by have := hz_le i; omega) (Int.natCast_nonneg _)
      _ = tightnessPyramidNormal s ⬝ᵥ z := by simp [dotProduct, tightnessPyramidNormal_apply]
  have haZ : tightnessPyramidNormal s ⬝ᵥ z ≤ tightnessPyramidTopRhs s := by
    rw [hx_eq, show (fun j ↦ (tightnessPyramidNormal s j : ℝ)) ⬝ᵥ (fun j ↦ (z j : ℝ)) =
      ((tightnessPyramidNormal s ⬝ᵥ z : ℤ) : ℝ) by simp [dotProduct]] at ha
    exact Int.cast_le.mp ha
  rw [tightnessPyramidTopRhs_def] at haZ
  omega

/-- Minor gcd and maximum full column minor of `S^G` both equal `∏ i, s i`. -/
theorem tightnessPyramid_colMinorGcd_and_maxFullColMinor {N : ℕ} (s : Fin N → ℕ) :
    (tightnessPyramidMatrix s).colMinorGcd = ∏ i : Fin N, s i ∧
      (Matrix.of (Fin.snoc (tightnessPyramidMatrix s)
        (tightnessPyramidNormal s))).maxFullColMinor = ∏ i : Fin N, (s i : ℤ) := by
  let A := tightnessPyramidMatrix s
  let a := tightnessPyramidNormal s
  have hgcd : A.colMinorGcd = ∏ i : Fin N, s i := by
    rw [colMinorGcd_eq_natAbs_det A, tightnessPyramid_det,
      show (∏ i : Fin N, (s i : ℤ)) = ((∏ i : Fin N, s i : ℕ) : ℤ) by simp, Int.natAbs_natCast]
  let E : Matrix (Fin (N + 1)) (Fin N) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin N → ℤ)
    (fun i ↦ (1 : Matrix (Fin N) (Fin N) ℤ) i) (fun _ ↦ (-1 : ℤ)))
  have hEA : Matrix.of (Fin.snoc A a) = E * A := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · change Fin.snoc (α := fun _ ↦ Fin N → ℤ) (fun r ↦ A r) a (Fin.last N) j =
        (E * A) (Fin.last N) j
      rw [Fin.snoc_last, Matrix.mul_apply]
      simp only [E, Matrix.of_apply, Fin.snoc_last, neg_mul, one_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single j (fun t _ htj ↦ by simp [A, htj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [A, a]
    · change Fin.snoc (α := fun _ ↦ Fin N → ℤ) (fun r ↦ A r) a k.castSucc j =
        (E * A) k.castSucc j
      rw [Fin.snoc_castSucc, Matrix.mul_apply]
      simp only [E, Matrix.of_apply, Fin.snoc_castSucc, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hEA, Matrix.maxFullColMinor_mul_right, one_snoc_neg_one_maxFullColMinor, mul_one,
    tightnessPyramid_det, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Int.natCast_nonneg _)]
  exact ⟨hgcd, rfl⟩

/-- Explicit additive group isomorphism `Λ / ℤ^N ≃+ ∏ i, ZMod (s i)` for `S^G`. -/
noncomputable def tightnessPyramidQuotientAddEquiv {N : ℕ} (s : Fin N → ℕ)
    (hs_pos : ∀ i, 0 < s i) :
    (↥(rhsLattice (tightnessPyramidMatrix s)) ⧸
      (intLattice N).addSubgroupOf (rhsLattice (tightnessPyramidMatrix s))) ≃+
      ((i : Fin N) → ZMod (s i)) :=
  let A := tightnessPyramidMatrix s
  let hcoeff (x : ↥(rhsLattice A)) (i : Fin N) :
      ∃ k : ℤ, (k : ℝ) = (s i : ℝ) * (x : Fin N → ℝ) i := by
    obtain ⟨k, hk⟩ := mem_intPoints_iff.mp (mem_rhsLattice_iff.mp x.2) i
    exact ⟨k, hk.trans (diag_intCast_mulVec_apply s (x : Fin N → ℝ) i)⟩
  let kFun (x : ↥(rhsLattice A)) (i : Fin N) : ℤ := (hcoeff x i).choose
  let hk_spec (x : ↥(rhsLattice A)) (i : Fin N) :
      (kFun x i : ℝ) = (s i : ℝ) * (x : Fin N → ℝ) i := (hcoeff x i).choose_spec
  let ψ : ↥(rhsLattice A) →+ ((i : Fin N) → ZMod (s i)) :=
    { toFun := fun x i ↦ (kFun x i : ZMod (s i))
      map_zero' := funext fun i ↦ by
        have h0 : (kFun 0 i : ℝ) = 0 := by rw [hk_spec]; simp
        change (kFun 0 i : ZMod (s i)) = 0
        rw [Int.cast_eq_zero.mp h0, Int.cast_zero]
      map_add' := fun x y ↦ funext fun i ↦ by
        have ha : kFun (x + y) i = kFun x i + kFun y i := Int.cast_injective (α := ℝ) <| by
          rw [hk_spec, Int.cast_add, hk_spec, hk_spec]
          change (s i : ℝ) * ((x : Fin N → ℝ) i + (y : Fin N → ℝ) i) = _
          ring
        change (kFun (x + y) i : ZMod (s i)) = (kFun x i : ZMod (s i)) + (kFun y i : ZMod (s i))
        rw [ha, Int.cast_add] }
  have hsurj : Function.Surjective ψ := fun α ↦ by
    choose z hz using fun i ↦ ZMod.intCast_surjective (α i)
    let xR : Fin N → ℝ := fun i ↦ (z i : ℝ) / (s i : ℝ)
    have hx_rhs : xR ∈ rhsLattice A := by
      rw [mem_rhsLattice_iff, mem_intPoints_iff]
      intro i; refine ⟨z i, ?_⟩
      dsimp only [A]; rw [tightnessPyramidMatrix_mulVec_apply]
      have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
      simp [xR, mul_div_cancel₀ _ hsi]
    refine ⟨⟨xR, hx_rhs⟩, funext fun i ↦ ?_⟩
    have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
    have hkeq : kFun ⟨xR, hx_rhs⟩ i = z i := Int.cast_injective (α := ℝ) <| by
      rw [hk_spec]; change (s i : ℝ) * ((z i : ℝ) / (s i : ℝ)) = _; exact mul_div_cancel₀ _ hsi
    simp [ψ, hkeq, hz i]
  have hker : ψ.ker = (intLattice N).addSubgroupOf (rhsLattice A) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff,
      mem_intPoints_iff, funext_iff]
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · obtain ⟨w, hw⟩ := h i
      have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
      have hmul : (s i : ℝ) * (w : ℝ) = (s i : ℝ) * (x : Fin N → ℝ) i := by
        rw [← hk_spec, hw, Int.cast_mul, Int.cast_natCast]
      exact ⟨w, mul_left_cancel₀ hsi hmul⟩
    · obtain ⟨w, hw⟩ := h i
      refine ⟨w, Int.cast_injective (α := ℝ) ?_⟩
      rw [hk_spec, ← hw, Int.cast_mul, Int.cast_natCast]
  (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

private lemma single_mem_normalizedRayGensReal_one {N : ℕ} (j : Fin N) :
    Pi.single j (1 : ℝ) ∈ (1 : Matrix (Fin N) (Fin N) ℤ).normalizedRayGensReal := by
  let I : Matrix (Fin N) (Fin N) ℤ := 1
  let e₀ : Fin N → ℤ := Pi.single j 1
  have hI : I.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext a b; by_cases h : a = b <;> simp [I, Matrix.one_apply, h]
  have he₀_prim : Matrix.IsPrimitiveIntVec e₀ := by
    rw [Matrix.isPrimitiveIntVec_iff]
    exact Nat.dvd_one.mp (Int.ofNat_dvd_left.mp (by simpa [e₀] using Matrix.intVecGcd_dvd e₀ j))
  have he₀_ext : (I.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen
      (fun k ↦ (e₀ k : ℝ)) := by
    have hv_mem : (fun k ↦ (e₀ k : ℝ)) ∈ (I.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
      rw [Matrix.mem_nonnegPointedCone_iff, hI, Matrix.one_mulVec]
      intro k; by_cases hk : k = j <;> simp [e₀, hk]
    have hv_ne : (fun k ↦ (e₀ k : ℝ)) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 j; simp [e₀] at this
    rw [PointedCone.isExtremalRayGen_iff_forall_add_mem hv_mem hv_ne]
    intro x y hx hy hsum
    obtain ⟨t, -, htv⟩ := PointedCone.mem_hull_singleton.mp hsum
    have hx_nn : 0 ≤ x := by simpa [hI] using Matrix.mem_nonnegPointedCone_iff.mp hx
    have hy_nn : 0 ≤ y := by simpa [hI] using Matrix.mem_nonnegPointedCone_iff.mp hy
    have hpt (v : Fin N → ℝ) (hv : 0 ≤ v) (hz : ∀ k, k ≠ j → v k = 0) :
        v ∈ PointedCone.hull ℝ {fun k ↦ (e₀ k : ℝ)} :=
      PointedCone.mem_hull_singleton.mpr ⟨v j, hv j, funext fun k ↦ by
        by_cases hk : k = j <;> simp [e₀, hk, hz k]⟩
    have hzero (k : Fin N) (hk : k ≠ j) : x k = 0 ∧ y k = 0 := by
      have hxk := congrFun htv k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, Pi.single_eq_of_ne hk,
        Int.cast_zero, mul_zero] at hxk
      have hx_k : 0 ≤ x k := hx_nn k
      have hy_k : 0 ≤ y k := hy_nn k
      exact ⟨by linarith, by linarith⟩
    exact ⟨hpt x hx_nn fun k hk ↦ (hzero k hk).1, hpt y hy_nn fun k hk ↦ (hzero k hk).2⟩
  have he₀_ray : e₀ ∈ I.primitiveRayGens :=
    Matrix.mem_primitiveRayGens_iff.mpr ⟨he₀_prim, he₀_ext⟩
  have hmax1 : I.maxFullColMinor ≤ 1 := by
    classical
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨zero_le_one, fun e _ ↦ ?_⟩
    let π := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
    rw [show I.submatrix e id = I.submatrix π id from rfl, Matrix.det_permute,
      show I = 1 from rfl, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hs1 : (1 : Matrix (Fin N) (Fin N) ℤ).rayScaleFactor e₀ = 1 := by
    have hpos := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens he₀_ray
    have hle := (Matrix.mulVec_mem_normalizedRayGens_bounds
      (Matrix.mem_normalizedRayGens_iff.mpr ⟨e₀, he₀_ray, rfl⟩) j).2.1.trans hmax1
    have hmul : (I *ᵥ ((I.rayScaleFactor e₀ : ℤ) • e₀)) j = (I.rayScaleFactor e₀ : ℤ) := by
      simp [I, e₀, Matrix.one_mulVec]
    rw [hmul] at hle; change I.rayScaleFactor e₀ = 1; omega
  refine Matrix.mem_normalizedRayGensReal_iff.mpr
    ⟨e₀, Matrix.mem_normalizedRayGens_iff.mpr ⟨e₀, he₀_ray, by simp [hs1]⟩, funext fun k ↦ ?_⟩
  by_cases hk : k = j <;> simp [e₀, hk]

private lemma hilbertBasisHeight_one_eq_one {N : ℕ} (hN : 1 ≤ N) :
    Optimization.hilbertBasisHeight (1 : Matrix (Fin N) (Fin N) ℤ).normalizedRayGensReal
      ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin N)) = 1 := by
  let I : Matrix (Fin N) (Fin N) ℤ := 1
  have hI : I.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin N) (Fin N) ℝ) := by
    ext a b; by_cases h : a = b <;> simp [I, Matrix.one_apply, h]
  have hinj : Function.Injective (I.map (Int.cast : ℤ → ℝ)).mulVecLin := by
    intro x y hxy; simpa [hI] using hxy
  have hle : Optimization.hilbertBasisHeight I.normalizedRayGensReal
      (I.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin N)) ≤ 1 :=
    (Optimization.coneSatisfiesSHC_iff_hilbertBasisHeight_le_one hinj).mp
      (Optimization.coneSatisfiesSHC_one N)
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : Fin N → ℝ := Pi.single i₀ 1
  have he₀_hb : e₀ ∈ Optimization.coneHilbertBasis (I.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin N)) := by
    rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 i₀; simp [e₀] at this, ?_,
      Optimization.mem_intLatticeReal_iff.mpr ⟨Pi.single i₀ 1, funext fun j ↦ by
        by_cases hj : j = i₀ <;> simp [e₀, hj]⟩, ?_⟩
    · rw [Matrix.mem_nonnegCone_iff, hI, Matrix.one_mulVec]
      intro j; by_cases hj : j = i₀ <;> simp [e₀, hj]
    · intro z₁ z₂ hz₁ hz₁Λ hz₂ hz₂Λ hsum
      choose u₁ hu₁ using mem_intPoints_iff.mp (Optimization.mem_intLatticeReal_iff.mp hz₁Λ)
      choose u₂ hu₂ using mem_intPoints_iff.mp (Optimization.mem_intLatticeReal_iff.mp hz₂Λ)
      have hz₁_eq : z₁ = fun j ↦ (u₁ j : ℝ) := funext fun j ↦ (hu₁ j).symm
      have hz₂_eq : z₂ = fun j ↦ (u₂ j : ℝ) := funext fun j ↦ (hu₂ j).symm
      have hnn (u : Fin N → ℤ) (hC : (fun j ↦ (u j : ℝ)) ∈
          (I.map (Int.cast : ℤ → ℝ)).nonnegCone) (j : Fin N) : 0 ≤ u j := by
        have := Matrix.mem_nonnegCone_iff.mp hC j
        rw [hI, Matrix.one_mulVec] at this
        exact Int.cast_nonneg_iff.mp this
      have hu₁_nn := hnn u₁ (hz₁_eq ▸ hz₁)
      have hu₂_nn := hnn u₂ (hz₂_eq ▸ hz₂)
      have hadd (j : Fin N) : u₁ j + u₂ j = if j = i₀ then 1 else 0 :=
        Int.cast_injective (α := ℝ) <| by
          have := congrFun hsum j
          rw [hz₁_eq, hz₂_eq] at this
          simpa [e₀, Pi.single_apply] using this.symm
      rcases (by have hs0 := hadd i₀; have h1 := hu₁_nn i₀; have h2 := hu₂_nn i₀
                 rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hs0
                 omega : u₁ i₀ = 0 ∨ u₂ i₀ = 0) with h1 | h2
      · left; rw [hz₁_eq]; ext j
        by_cases hj : j = i₀
        · subst hj; simp [h1]
        · have hsj := hadd j; have hn1 := hu₁_nn j; have hn2 := hu₂_nn j
          rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)] at hsj
          have hzero : u₁ j = 0 := by omega
          rw [hzero, Int.cast_zero]; rfl
      · right; rw [hz₂_eq]; ext j
        by_cases hj : j = i₀
        · subst hj; simp [h2]
        · have hsj := hadd j; have hn1 := hu₁_nn j; have hn2 := hu₂_nn j
          rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)] at hsj
          have hzero : u₂ j = 0 := by omega
          rw [hzero, Int.cast_zero]; rfl
  have hmax1 : I.maxFullColMinor ≤ 1 := by
    classical
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨zero_le_one, fun e _ ↦ ?_⟩
    let π := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
    rw [show I.submatrix e id = I.submatrix π id from rfl, Matrix.det_permute,
      show I = 1 from rfl, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hr_le : ∀ r ∈ I.normalizedRayGensReal, r i₀ ≤ 1 := fun r hr ↦ by
    obtain ⟨u, hu, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hr
    have hbd := (Matrix.mulVec_mem_normalizedRayGens_bounds hu i₀).2.1.trans hmax1
    have hmul : (I *ᵥ u) i₀ = u i₀ := by simp [I, Matrix.one_mulVec]
    rw [hmul] at hbd; simpa using (Int.cast_le (R := ℝ)).mpr hbd
  have hge_gen : 1 ≤ Optimization.genHeight I.normalizedRayGensReal e₀ := by
    rw [Optimization.genHeight_def]
    refine le_csInf ⟨1, 1, fun _ ↦ e₀, fun _ ↦ 1, fun _ ↦ single_mem_normalizedRayGensReal_one i₀,
      fun _ ↦ zero_le_one, by simp, by simp⟩ ?_
    rintro s ⟨k, r, w, hr, hw, hsum, rfl⟩
    have hcoord := congrFun hsum i₀
    simp only [e₀, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
    calc (1 : ℝ) = ∑ i : Fin k, w i * r i i₀ := hcoord.symm
      _ ≤ ∑ i : Fin k, w i * 1 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hr_le (r i) (hr i)) (hw i)
      _ = ∑ i : Fin k, w i := by simp
  have hfin := (Optimization.coneHilbertBasis_intLatticeReal_finite_and_closure hinj).1
  exact le_antisymm hle
    (hge_gen.trans (Optimization.genHeight_le_hilbertBasisHeight _ hfin he₀_hb))

/-- **Tightness of Theorem 1.2 (3) for every finite abelian group**:
`w^a(S^G) = diam(G) - 1 = (Δ / gcd(A)) * H_{R(I), ℤ^N}(C(I)) * diam(Λ / ℤ^N) - 1`,
where `Λ / ℤ^N ≃+ G` and `I` satisfies `ConeSatisfiesSHC I`. -/
theorem tightnessPyramid_singleWidth_eq {N : ℕ} (hN : 1 ≤ N) (s : Fin N → ℕ)
    (hs_ge : ∀ i, 2 ≤ s i) (hs_dvd : ∀ ⦃i j : Fin N⦄, i ≤ j → s i ∣ s j) :
    let A := tightnessPyramidMatrix s
    let a := tightnessPyramidNormal s
    let b := tightnessPyramidRhs N
    let b_a := tightnessPyramidTopRhs s
    let G := (i : Fin N) → ZMod (s i)
    Nonempty ((↥(rhsLattice A) ⧸ (intLattice N).addSubgroupOf (rhsLattice A)) ≃+ G) ∧
      AddCommGroup.genDiam (↥(rhsLattice A) ⧸ (intLattice N).addSubgroupOf (rhsLattice A)) =
        AddCommGroup.genDiam G ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) =
        (AddCommGroup.genDiam G : ℝ) - 1 ∧
      Optimization.ConeSatisfiesSHC (1 : Matrix (Fin N) (Fin N) ℤ) ∧
      (∃ B : Matrix (Fin N) (Fin N) ℚ,
        IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)) ∧
        (1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B) ∧
      singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) =
        (((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ)) *
          Optimization.hilbertBasisHeight (1 : Matrix (Fin N) (Fin N) ℤ).normalizedRayGensReal
            ((1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
            (Optimization.intLatticeReal (Fin N)) *
          (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
            (intLattice N).addSubgroupOf (rhsLattice A)) : ℝ) - 1 := by
  intro A a b b_a G
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by have := hs_ge i; omega
  let _ : ∀ i : Fin N, NeZero (s i) := fun i ↦ ⟨(hs_pos i).ne'⟩
  let eG := tightnessPyramidQuotientAddEquiv s hs_pos
  have hdiam_congr : AddCommGroup.genDiam
      (↥(rhsLattice A) ⧸ (intLattice N).addSubgroupOf (rhsLattice A)) =
      AddCommGroup.genDiam G := AddCommGroup.genDiam_congr eG
  have hinv_factors : AddCommGroup.invariantFactors G = List.ofFn s := by
    rw [AddCommGroup.invariantFactors_eq_iff, AddCommGroup.isInvariantFactorChain_iff]
    refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ⟨?_⟩⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hs_ge i
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      exact hs_dvd (Fin.mk_le_mk.mpr (Nat.le_succ i))
    · let e' : Fin N ≃ Fin (List.ofFn s).length := (finCongr List.length_ofFn).symm
      let φ : ((j : Fin N) → ZMod (List.ofFn s)[e' j]) ≃
          ((i : Fin (List.ofFn s).length) → ZMod (List.ofFn s)[i]) :=
        Equiv.piCongrLeft (fun i : Fin (List.ofFn s).length ↦ ZMod (List.ofFn s)[i]) e'
      let φ_add : ((j : Fin N) → ZMod (List.ofFn s)[e' j]) ≃+
          ((i : Fin (List.ofFn s).length) → ZMod (List.ofFn s)[i]) :=
        { toEquiv := φ
          map_add' := fun x y ↦ φ.symm.injective <| funext fun j ↦ by
            change φ.symm (φ (x + y)) j = φ.symm (φ x + φ y) j
            have h1 : φ.symm (φ (x + y)) j = (x + y) j := by rw [φ.symm_apply_apply]
            have h2 : φ.symm (φ x + φ y) j = (φ x + φ y) (e' j) :=
              Equiv.piCongrLeft_symm_apply _ _ _ _
            have h3 : (φ.symm (φ x)) j = x j := by rw [φ.symm_apply_apply]
            have h4 : (φ.symm (φ y)) j = y j := by rw [φ.symm_apply_apply]
            have h5 : φ.symm (φ x) j = (φ x) (e' j) := Equiv.piCongrLeft_symm_apply _ _ _ _
            have h6 : φ.symm (φ y) j = (φ y) (e' j) := Equiv.piCongrLeft_symm_apply _ _ _ _
            rw [h1, h2, Pi.add_apply, Pi.add_apply, ← h5, ← h6, h3, h4] }
      exact (AddEquiv.piCongrRight fun j : Fin N ↦
        (ZMod.ringEquivCongr (by simp [e'])).toAddEquiv).trans φ_add
  have hdiam_G : AddCommGroup.genDiam G = ∑ i : Fin N, (s i - 1) := by
    rw [AddCommGroup.genDiam_eq_sum_invariantFactors_sub_one, hinv_factors, List.map_ofFn]
    simpa [Function.comp_def] using List.sum_ofFn (f := fun i : Fin N ↦ s i - 1)
  have hw : singleWidth (fun j ↦ (a j : ℝ)) (pyramid A a b b_a) =
      (AddCommGroup.genDiam G : ℝ) - 1 := by
    let P := pyramid A a b b_a
    have hs_posR : ∀ i : Fin N, (0 : ℝ) < (s i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hs_pos i)
    have hdv : (fun j ↦ (a j : ℝ)) ⬝ᵥ tightnessPyramidApex s = (N : ℝ) := by
      simp only [a, dotProduct, tightnessPyramidNormal_apply, tightnessPyramidApex_apply,
        Int.cast_neg, Int.cast_natCast, neg_mul_neg]
      rw [Finset.sum_congr rfl fun i _ ↦ mul_inv_cancel₀ (hs_posR i).ne']
      simp
    have hbaR : (b_a : ℝ) = (∑ i : Fin N, (s i : ℝ)) - 1 := by
      dsimp only [b_a]; simp [tightnessPyramidTopRhs_def]
    have hsum_ge : (2 : ℝ) * (N : ℝ) ≤ ∑ i : Fin N, (s i : ℝ) := by
      calc (2 : ℝ) * (N : ℝ) = ∑ _ : Fin N, (2 : ℝ) := by simp; ring
        _ ≤ ∑ i : Fin N, (s i : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hs_ge i
    have hN_le_ba : (N : ℝ) ≤ (b_a : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hvP : tightnessPyramidApex s ∈ P := mem_pyramid_iff.mpr ⟨fun i ↦ by
      rw [show (A.map (Int.cast : ℤ → ℝ) *ᵥ tightnessPyramidApex s) i =
        (s i : ℝ) * tightnessPyramidApex s i from tightnessPyramidMatrix_mulVec_apply s _ i]
      simp [b, mul_inv_cancel₀ (hs_posR i).ne'], hdv.le.trans hN_le_ba⟩
    let i₀ : Fin N := ⟨0, hN⟩
    let w : Fin N → ℝ := fun i ↦
      if i = i₀ then -(((b_a : ℝ) - (N : ℝ) + 1) / (s i₀ : ℝ)) else -((s i : ℝ)⁻¹)
    have hw_dot : (fun j ↦ (a j : ℝ)) ⬝ᵥ w = (b_a : ℝ) := by
      simp only [a, dotProduct, tightnessPyramidNormal_apply, Int.cast_neg, Int.cast_natCast]
      have hterm (i : Fin N) : -(s i : ℝ) * w i =
          if i = i₀ then (b_a : ℝ) - (N : ℝ) + 1 else 1 := by
        dsimp only [w]; split_ifs with hi
        · subst hi; rw [neg_mul_neg, mul_div_cancel₀ _ (hs_posR i₀).ne']
        · rw [neg_mul_neg, mul_inv_cancel₀ (hs_posR i).ne']
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hfirst : (if i₀ = i₀ then (b_a : ℝ) - (N : ℝ) + 1 else 1) =
          (b_a : ℝ) - (N : ℝ) + 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then (b_a : ℝ) - (N : ℝ) + 1 else 1) =
            (N : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
          ((Finset.mem_erase.mp hi).1 h).elim, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
      linarith
    have hwP : w ∈ P := mem_pyramid_iff.mpr ⟨fun i ↦ by
      rw [show (A.map (Int.cast : ℤ → ℝ) *ᵥ w) i = (s i : ℝ) * w i from
        tightnessPyramidMatrix_mulVec_apply s w i]
      dsimp only [w]
      split_ifs with hi
      · subst hi
        rw [mul_neg, mul_div_cancel₀ _ (hs_posR i₀).ne']
        simp only [b, tightnessPyramidRhs_apply, Int.cast_neg, Int.cast_one]
        linarith
      · simp [b, mul_inv_cancel₀ (hs_posR i).ne'], hw_dot.le⟩
    have hlo : ∀ x ∈ P, (N : ℝ) ≤ (fun j ↦ (a j : ℝ)) ⬝ᵥ x := fun x hx ↦ by
      have hA := (mem_pyramid_iff.mp hx).1
      calc (N : ℝ) = ∑ _ : Fin N, (1 : ℝ) := by simp
        _ ≤ (fun j ↦ (a j : ℝ)) ⬝ᵥ x := Finset.sum_le_sum fun i _ ↦ by
            have hi := hA i
            rw [show (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = (s i : ℝ) * x i from
              tightnessPyramidMatrix_mulVec_apply s x i] at hi
            simp only [b, tightnessPyramidRhs_apply, Int.cast_neg, Int.cast_one] at hi
            simp only [a, tightnessPyramidNormal_apply, Int.cast_neg, Int.cast_natCast]
            linarith
    have hsup : sSup ((fun x : Fin N → ℝ ↦ (fun j ↦ (a j : ℝ)) ⬝ᵥ x) '' P) = (b_a : ℝ) := by
      refine le_antisymm
        (csSup_le ⟨_, ⟨tightnessPyramidApex s, hvP, rfl⟩⟩
          (by rintro _ ⟨x, hx, rfl⟩; exact (mem_pyramid_iff.mp hx).2)) ?_
      exact hw_dot ▸ le_csSup
        ⟨(b_a : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact (mem_pyramid_iff.mp hx).2⟩ ⟨w, hwP, rfl⟩
    have hinf : sInf ((fun y : Fin N → ℝ ↦ (fun j ↦ (a j : ℝ)) ⬝ᵥ y) '' P) = (N : ℝ) := by
      refine le_antisymm
        (hdv ▸ csInf_le ⟨(N : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx⟩
          ⟨tightnessPyramidApex s, hvP, rfl⟩)
        (le_csInf ⟨_, ⟨tightnessPyramidApex s, hvP, rfl⟩⟩
          (by rintro _ ⟨x, hx, rfl⟩; exact hlo x hx))
    have hsum_R : ((∑ i : Fin N, (s i - 1) : ℕ) : ℝ) = ∑ i : Fin N, ((s i : ℝ) - 1) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sub (by have := hs_ge i; omega), Nat.cast_one]
    rw [singleWidth_apply, show pyramid A a b b_a = P from rfl, hsup, hinf, hdiam_G, hsum_R,
      hbaR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have hB_ex : ∃ B : Matrix (Fin N) (Fin N) ℚ,
      IsLatticeBasis (rhsLattice A) (B.map (Rat.cast : ℚ → ℝ)) ∧
      (1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B := by
    let B : Matrix (Fin N) (Fin N) ℚ := Matrix.diagonal fun i ↦ (s i : ℚ)⁻¹
    let B_R : Matrix (Fin N) (Fin N) ℝ := B.map (Rat.cast : ℚ → ℝ)
    have hB_R : B_R = Matrix.diagonal fun i ↦ (s i : ℝ)⁻¹ := by
      ext i j; by_cases h : i = j <;> simp [B_R, B, h]
    have hB_det : B_R.det ≠ 0 := by
      rw [hB_R, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        inv_ne_zero (Nat.cast_ne_zero.mpr (hs_pos i).ne')
    have hB_range : (rhsLattice A : Set (Fin N → ℝ)) =
        Set.range fun z : Fin N → ℤ ↦ B_R *ᵥ fun j ↦ (z j : ℝ) := by
      ext x; rw [SetLike.mem_coe, mem_rhsLattice_iff, mem_intPoints_iff]
      refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ i ↦ ?_⟩
      · choose z hz using h
        refine ⟨z, funext fun i ↦ ?_⟩
        dsimp only; rw [hB_R, Matrix.mulVec_diagonal]
        have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
        have hi := (diag_intCast_mulVec_apply s x i).symm.trans (hz i).symm
        calc (s i : ℝ)⁻¹ * (z i : ℝ) = (s i : ℝ)⁻¹ * ((s i : ℝ) * x i) := by rw [hi]
          _ = x i := inv_mul_cancel_left₀ hsi (x i)
      · refine ⟨z i, ?_⟩
        dsimp only at hz
        dsimp only [A]
        rw [← hz, tightnessPyramidMatrix_mulVec_apply, hB_R, Matrix.mulVec_diagonal]
        have hsi : (s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
        rw [mul_inv_cancel_left₀ hsi]
    have hAB_eq :
        (1 : Matrix (Fin N) (Fin N) ℤ).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B := by
      ext i j; by_cases h : i = j
      · subst h
        have hsi : (s i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hs_pos i).ne'
        simp [A, B, hsi]
      · simp [A, B, h]
    exact ⟨B, (isLatticeBasis_def _ _).mpr ⟨hB_det, hB_range⟩, hAB_eq⟩
  obtain ⟨hgcd, hmax⟩ := tightnessPyramid_colMinorGcd_and_maxFullColMinor s
  have hgcd_pos : (A.colMinorGcd : ℝ) ≠ 0 := by
    rw [hgcd, Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hs_pos i).ne'
  have hratio : ((Matrix.of (Fin.snoc A a)).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) = 1 := by
    rw [hmax, hgcd]
    have heq : ((∏ i : Fin N, (s i : ℤ) : ℤ) : ℝ) = ((∏ i : Fin N, s i : ℕ) : ℝ) := by simp
    rw [heq]
    rw [hgcd] at hgcd_pos
    exact div_self hgcd_pos
  refine ⟨⟨eG⟩, hdiam_congr, hw, Optimization.coneSatisfiesSHC_one N, hB_ex, ?_⟩
  rw [hratio, hilbertBasisHeight_one_eq_one hN, mul_one, one_mul, hdiam_congr, hw]

end TightnessFamily

end Papers.arxiv_2110_02893
