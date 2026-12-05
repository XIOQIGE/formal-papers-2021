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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.LatticeDetAndDualBound
public import Papers.arxiv_2110_02893.Pyramids
public import Papers.arxiv_2110_02893.SimplexGeometry

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Width and Facet Width of Lattice-Free Simplices (Corollary 1.3, Lemma 2.4, Theorem 1.3)

Formalization of the simplex facet-width and lattice-width bounds from Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms:

- Corollary 1.3: `facetWidth_simplex_lt_genDiamWith` and
  `facetWidth_simplex_lt_genDiam` (`w^F(P) < diam(Λ / ℤ^n) ≤ δ - 1`).
- Lemma 2.4: `genDiam_le_floor_div_pow_add` and the
  non-cyclic bound `genDiam_le_half_of_two_le_length_invariantFactors` (`diam(G) ≤ |G| / 2` for
  `N ≥ 2`).
- Theorem 1.3: `latticeWidth_simplex_lt_nat_div_two` and
  `latticeWidth_simplex_lt_half_det` (`w(P) < ⌊δ / 2⌋`).
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Private matrix, minor, and group helpers -/

section Helpers

private lemma map_intCast_ratCast {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = A.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp

private lemma map_ratCast_mul {k l p : ℕ}
    (A : Matrix (Fin k) (Fin l) ℚ) (B : Matrix (Fin l) (Fin p) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_one_cast {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (r : ℕ) :
    (1 : Matrix (Fin r) (Fin r) R).map f = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, hf0, hf1]

private lemma det_map_intCast {R : Type*} [CommRing R] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    (A.map (Int.cast : ℤ → R)).det = (A.det : R) := by
  have h := RingHom.map_det (Int.castRingHom R) A
  rw [RingHom.mapMatrix_apply] at h; simpa [Int.coe_castRingHom] using h.symm

private lemma mulVec_col_inv_eq_single {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) (i : Fin n) :
    (A.map (Int.cast : ℤ → ℝ)) *ᵥ
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i = Pi.single i (1 : ℝ) := by
  let A_Q := A.map (Int.cast : ℤ → ℚ)
  have hAQ : A_Q.det ≠ 0 := by rw [det_map_intCast (R := ℚ)]; exact Int.cast_ne_zero.mpr hdet
  have hmul : A.map (Int.cast : ℤ → ℝ) *
      (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)) = 1 := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.mul_nonsing_inv A_Q hAQ.isUnit)
    rwa [map_ratCast_mul, map_intCast_ratCast, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n]
      at h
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

private lemma inv_ratCast_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (hdet : A.det ≠ 0) :
    (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)) * A.map (Int.cast : ℤ → ℝ) = 1 := by
  let A_Q := A.map (Int.cast : ℤ → ℚ)
  have hAQ : A_Q.det ≠ 0 := by rw [det_map_intCast (R := ℚ)]; exact Int.cast_ne_zero.mpr hdet
  have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.nonsing_inv_mul A_Q hAQ.isUnit)
  rwa [map_ratCast_mul, map_intCast_ratCast, map_one_cast Rat.cast Rat.cast_zero Rat.cast_one n]
    at h

private lemma natCard_nsmul_eq_zero {G : Type*} [AddGroup G] (g : G) :
    Nat.card G • g = 0 := by
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard g
  rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]

private lemma abs_sign_perm_int {n : ℕ} (π : Equiv.Perm (Fin n)) :
    |((Equiv.Perm.sign π : ℤˣ) : ℤ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private lemma maxFullColMinor_snoc_neg_sum {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.of (Fin.snoc A (fun j ↦ -∑ i : Fin n, A i j))).maxFullColMinor = |A.det| := by
  classical
  let a' : Fin n → ℤ := fun j ↦ -∑ i : Fin n, A i j
  let M' : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc A a')
  have hM'_cast (k : Fin n) : M' k.castSucc = A k := by
    ext j; exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℤ) a' A k) j
  have hM'_last : M' (Fin.last n) = a' := by
    ext j; exact congrFun (Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) a' A) j
  have he_abs : ∀ e : Fin n ↪ Fin (n + 1), |(M'.submatrix e id).det| = |A.det| := by
    intro e
    by_cases hlast : Fin.last n ∈ Set.range e
    · obtain ⟨i₀, hi₀⟩ := hlast
      let s : Finset (Fin n) := Finset.univ.erase i₀
      let f : Fin n → Fin n := fun j ↦
        if h : e j = Fin.last n then ⟨0, hn⟩ else Fin.castPred (e j) h
      have hf_cast {j : Fin n} (hj : j ≠ i₀) : (f j).castSucc = e j := by
        have hne : e j ≠ Fin.last n := fun h ↦ hj (e.injective (h.trans hi₀.symm))
        dsimp only [f]; rw [dite_eq_right hne, Fin.castSucc_castPred]
      have hf_inj : Set.InjOn f s := fun j₁ hj₁ j₂ hj₂ h12 ↦ e.injective
        ((hf_cast (Finset.mem_erase.mp hj₁).1).symm.trans
          ((congrArg Fin.castSucc h12).trans (hf_cast (Finset.mem_erase.mp hj₂).1)))
      have hcard_lt : (s.image f).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      let πFun : Fin n → Fin n := fun j ↦ if j = i₀ then r₀ else f j
      have hπ_inj : Function.Injective πFun := fun j₁ j₂ h12 ↦ by
        dsimp only [πFun] at h12
        split_ifs at h12 with h1 h2 h2
        · exact h1.trans h2.symm
        · exact (hr₀ (Finset.mem_image.mpr
            ⟨j₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, h12.symm⟩)).elim
        · exact (hr₀ (Finset.mem_image.mpr
            ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, h12⟩)).elim
        · exact e.injective ((hf_cast h1).symm.trans
            ((congrArg Fin.castSucc h12).trans (hf_cast h2)))
      let π : Equiv.Perm (Fin n) :=
        Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
      let S : Matrix (Fin n) (Fin n) ℤ := A.submatrix π id
      have hupd : M'.submatrix e id = S.updateRow i₀ (∑ k : Fin n, (-1 : ℤ) • S k) := by
        ext j c; by_cases hj : j = i₀
        · subst hj
          simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_self, hi₀, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, S]
          rw [congrFun hM'_last c]
          change -∑ i : Fin n, A i c = ∑ k : Fin n, -(A (π k) c)
          rw [Finset.sum_neg_distrib]
          exact congrArg (- ·) (Equiv.sum_comp π (fun r ↦ A r c)).symm
        · simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_ne hj, S]
          rw [← hf_cast hj, congrFun (hM'_cast (f j)) c]
          simp [π, πFun, hj]
      rw [hupd, Matrix.det_updateRow_sum, show (-1 : ℤ) • S.det = -S.det by simp, abs_neg,
        show S = A.submatrix π id from rfl, Matrix.det_permute, abs_mul, Int.cast_id,
        abs_sign_perm_int, one_mul]
    · have hex : ∀ i : Fin n, ∃ k : Fin n, k.castSucc = e i := fun i ↦
        Fin.exists_castSucc_eq.mpr fun h ↦ hlast ⟨i, h⟩
      choose f hf using hex
      have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
        e.injective ((hf i₁).symm.trans ((congrArg Fin.castSucc h).trans (hf i₂)))
      let π : Equiv.Perm (Fin n) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hsub : M'.submatrix e id = A.submatrix π id := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq]
        rw [← hf i, congrFun (hM'_cast (f i)) j]; rfl
      rw [hsub, Matrix.det_permute, abs_mul, Int.cast_id, abs_sign_perm_int, one_mul]
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    exact ⟨abs_nonneg _, fun e _ ↦ (he_abs e).le⟩
  · simpa only [he_abs Fin.castSuccEmb] using
      M'.abs_det_submatrix_le_maxFullColMinor Fin.castSuccEmb

end Helpers

/-! ### Corollary 1.3: Facet width of a lattice-free simplex -/

section Corollary13

/-- Sharp **Corollary 1.3**: for any lattice-free simplex pyramid
`P(A, a, b, b_a)`, `w^F(P) < diam_H(Λ / ℤ^n)` where `H` is the image of the columns of `A⁻¹`. -/
theorem facetWidth_simplex_lt_genDiamWith {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
    let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
    let q : ↥(rhsLattice A) →+ G := QuotientAddGroup.mk' _
    let H : Set G := q '' {x : ↥(rhsLattice A) | ∃ i : Fin n, (x : Fin n → ℝ) = B_R.col i}
    facetWidth (Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a))
        (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) <
      (AddCommGroup.genDiamWith H : ℝ) := by
  intro B_R G q H
  obtain ⟨hn, hdet, h2, hcone_int⟩ := simplex_pyramid_pos_and_two_le_det hSimp hlf
  obtain ⟨hpos, _, _, _, _, _, hfw_i, _⟩ := simplex_pyramid_vertices_and_facetWidth hSimp
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  have hfin : Finite G := finite_quotient_rhsLattice A le_rfl hPyr'.2.1
  have hcard : Nat.card G = A.det.natAbs := (isLatticeBasis_inv_of_det_ne_zero hdet).2
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcl : AddSubgroup.closure H = ⊤ := rhsLattice_closure_hRay_quotient hdet
  have hdiam_pos : 0 < AddCommGroup.genDiamWith H := by
    by_contra h0
    have huniv := AddCommGroup.boundedSums_genDiamWith_eq_univ hcl
    rw [show AddCommGroup.genDiamWith H = 0 by omega, AddCommGroup.boundedSums_zero] at huniv
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    exact hg (Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ g))
  by_contra hnot
  have h_ge : (AddCommGroup.genDiamWith H : ℝ) ≤
      facetWidth (Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a))
        (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) := by linarith
  let dH : ℕ := AddCommGroup.genDiamWith H
  let a' : Fin n → ℤ := fun j ↦ -∑ i : Fin n, A i j
  let ba' : ℤ := (dH : ℤ) - ∑ i : Fin n, b i
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let hRay : Fin n → Fin n → ℝ := fun i ↦ B_R.col i
  have hAhRay := mulVec_col_inv_eq_single hdet
  have ha'R_dot (y : Fin n → ℝ) :
      y ⬝ᵥ (fun j ↦ -(a' j : ℝ)) = ∑ i : Fin n, (A_R *ᵥ y) i := by
    have hneg (j : Fin n) : -(a' j : ℝ) = ∑ i : Fin n, (A i j : ℝ) := by simp [a']
    simp only [dotProduct, hneg, Finset.mul_sum, Matrix.mulVec, A_R, Matrix.map_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have ha'_ne : a' ≠ 0 := fun h0 ↦ by
    let i₀ : Fin n := ⟨0, hn⟩
    have h1 := ha'R_dot (hRay i₀)
    have hzero : hRay i₀ ⬝ᵥ (fun j ↦ -(a' j : ℝ)) = 0 := by simp [h0]
    rw [hzero, hAhRay i₀] at h1; simp at h1
  have ha'_dual : (fun j ↦ -(a' j : ℝ)) ∈ Matrix.coneDual A_R.nonnegCone :=
    Matrix.mem_coneDual_iff.mpr fun y hy ↦ by
      rw [ha'R_dot y]; exact Finset.sum_nonneg fun i _ ↦ Matrix.mem_nonnegCone_iff.mp hy i
  have ha'v : (fun j ↦ (a' j : ℝ)) ⬝ᵥ v = -∑ i : Fin n, (b i : ℝ) := by
    have h1 := ha'R_dot v; rw [hPyr'.2.2.1] at h1
    have h2 : v ⬝ᵥ (fun j ↦ -(a' j : ℝ)) = -((fun j ↦ (a' j : ℝ)) ⬝ᵥ v) := by
      simp [dotProduct, mul_comm]
    linarith
  have hdH_pos : (0 : ℝ) < (dH : ℝ) := Nat.cast_pos.mpr hdiam_pos
  have hba'_lt : (fun j ↦ (a' j : ℝ)) ⬝ᵥ v < (ba' : ℝ) := by
    have hcast : (ba' : ℝ) = (dH : ℝ) - ∑ i : Fin n, (b i : ℝ) := by simp [ba']
    linarith
  have hPyr_M : IsPyramid A a' b ba' v :=
    isPyramid_def A a' b ba' v ▸ ⟨le_rfl, hPyr'.2.1, hPyr'.2.2.1, ha'_ne, ha'_dual, hba'_lt⟩
  have hP_sub : pyramid A a' b ba' ⊆ pyramid A a b b_a := fun x hx ↦ by
    rw [mem_pyramid_iff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    let s : Fin n → ℝ := A_R *ᵥ (v - x)
    have hs_nn : ∀ i : Fin n, 0 ≤ s i := fun i ↦ by
      dsimp only [s]; rw [Matrix.mulVec_sub, Pi.sub_apply, congrFun hPyr'.2.2.1 i, sub_nonneg]
      exact hx.1 i
    have hs_sum : ∑ i : Fin n, s i ≤ (dH : ℝ) := by
      have hsub := ha'R_dot (v - x)
      have hdot : (v - x) ⬝ᵥ (fun j ↦ -(a' j : ℝ)) =
          (fun j ↦ (a' j : ℝ)) ⬝ᵥ x - (fun j ↦ (a' j : ℝ)) ⬝ᵥ v := by
        simp [dotProduct, sub_mul, mul_comm]
      have hcast : (ba' : ℝ) = (dH : ℝ) - ∑ i : Fin n, (b i : ℝ) := by simp [ba']
      linarith [hx.2]
    have hvx_eq : v - x = ∑ i : Fin n, s i • hRay i := by
      rw [sum_smul_col_eq_mulVec B_R s]
      dsimp only [s]; rw [Matrix.mulVec_mulVec, inv_ratCast_mul_self hdet, Matrix.one_mulVec]
    let μ : Fin n → ℝ := fun i ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i)
    have hax : (fun j ↦ (a j : ℝ)) ⬝ᵥ x = (fun j ↦ (a j : ℝ)) ⬝ᵥ v + ∑ i : Fin n, s i * μ i := by
      have hx_eq : x = v - ∑ i : Fin n, s i • hRay i := by rw [← hvx_eq]; abel
      conv_lhs => rw [hx_eq]
      rw [dotProduct_sub, dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul]
      have hneg_sum : -∑ i : Fin n, s i * ((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i) =
          ∑ i : Fin n, s i * μ i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; ring
      linarith
    have hμ_bound : ∀ i : Fin n, μ i ≤ ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (dH : ℝ) := by
      intro i
      rw [le_div_iff₀ hdH_pos, mul_comm]
      exact (le_div_iff₀ (hpos i).1).mp (h_ge.trans (hfw_i i))
    have hsum_bound : ∑ i : Fin n, s i * μ i ≤ (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := by
      calc ∑ i : Fin n, s i * μ i
          ≤ ∑ i : Fin n, s i * (((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (dH : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hμ_bound i) (hs_nn i)
        _ = (∑ i : Fin n, s i) * (((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (dH : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ (dH : ℝ) * (((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / (dH : ℝ)) :=
            mul_le_mul_of_nonneg_right hs_sum (div_nonneg (sub_pos.mpr hPyr'.2.2.2.2.2).le
              hdH_pos.le)
        _ = (b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v := mul_div_cancel₀ _ hdH_pos.ne'
    linarith
  have hlf' : IsLatticeFreePolyhedron (pyramid A a' b ba') :=
    isLatticeFreePolyhedron_iff.mpr fun x hx ↦ isLatticeFreePolyhedron_iff.mp hlf x (hP_sub hx)
  let B_Q : Matrix (Fin n) (Fin n) ℚ := (A.map (Int.cast : ℤ → ℚ))⁻¹
  have hB : IsLatticeBasis (rhsLattice A) (B_Q.map (Rat.cast : ℚ → ℝ)) :=
    (isLatticeBasis_inv_of_det_ne_zero hdet).1
  have hAQ : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [det_map_intCast (R := ℚ)]; exact Int.cast_ne_zero.mpr hdet
  have hAB : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℚ) =
      A.map (Int.cast : ℤ → ℚ) * B_Q := by
    rw [map_one_cast Int.cast Int.cast_zero Int.cast_one n,
      (Matrix.mul_nonsing_inv _ hAQ.isUnit).symm]
  have hthm := facetWidthPyramid_le_genDiamWith hPyr_M hlf' hcone_int hB hAB
  dsimp only at hthm
  have hwid : singleWidth (fun j ↦ (a' j : ℝ)) (pyramid A a' b ba') = (dH : ℝ) := by
    rw [(singleWidth_pyramid_eq_of_interior_nonempty hPyr_M hcone_int).2, ha'v]; simp [ba']
  have hΔ : ((Matrix.of (Fin.snoc A a')).maxFullColMinor : ℝ) / (A.colMinorGcd : ℝ) = 1 := by
    rw [maxFullColMinor_snoc_neg_sum hn A, colMinorGcd_eq_natAbs_det A, ← Int.natCast_natAbs]
    exact div_self (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (A.det.natAbs : ℝ)).ne'
  have hSHC : Optimization.hilbertBasisHeight (1 : Matrix (Fin n) (Fin n) ℤ).normalizedRayGensReal
      ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)) ≤ 1 := by
    refine (Optimization.coneSatisfiesSHC_iff_hilbertBasisHeight_le_one ?_).mp
      (Optimization.coneSatisfiesSHC_one n)
    rw [map_one_cast Int.cast Int.cast_zero Int.cast_one n]
    intro x y hxy; simpa [Matrix.mulVecLin_apply] using hxy
  have hH_eq : q '' {x : ↥(rhsLattice A) | (x : Fin n → ℝ) ∈
      Optimization.coneHilbertBasis A_R.nonnegCone (rhsLattice A)} = H := by
    have hHB := coneHilbertBasis_rhsLattice_of_det_ne_zero hdet
    ext g; simp only [Set.mem_image, Set.mem_ofPred_eq, H]
    refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
    rw [hHB, Set.mem_range]; simp [B_R, eq_comm]
  rw [hwid, hΔ, hH_eq, one_mul] at hthm
  have hmul_le : Optimization.hilbertBasisHeight
      (1 : Matrix (Fin n) (Fin n) ℤ).normalizedRayGensReal
      ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)) * (dH : ℝ) ≤ (dH : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hSHC (Nat.cast_nonneg dH)
  linarith

/-- **Corollary 1.3**: for any lattice-free simplex pyramid
`P(A, a, b, b_a)` with `|det A| = δ`, `w^F(P) < diam(Λ / ℤ^n) ≤ δ - 1`. -/
theorem facetWidth_simplex_lt_genDiam {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    facetWidth (Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a))
        (fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)) <
      (AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) : ℝ) ∧
      AddCommGroup.genDiam (↥(rhsLattice A) ⧸
        (intLattice n).addSubgroupOf (rhsLattice A)) ≤ A.det.natAbs - 1 := by
  obtain ⟨_, hdet, _, _⟩ := simplex_pyramid_pos_and_two_le_det hSimp hlf
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
  have hfin : Finite G := finite_quotient_rhsLattice A le_rfl hPyr'.2.1
  have hcl := rhsLattice_closure_hRay_quotient hdet
  have hsharp := facetWidth_simplex_lt_genDiamWith hSimp hlf
  have hdiam_le : (AddCommGroup.genDiamWith _ : ℝ) ≤ (AddCommGroup.genDiam G : ℝ) :=
    Nat.cast_le.mpr (AddCommGroup.genDiamWith_le_genDiam hcl)
  refine ⟨lt_of_lt_of_le hsharp hdiam_le, ?_⟩
  rw [← (isLatticeBasis_inv_of_det_ne_zero hdet).2]
  exact AddCommGroup.genDiam_le_card_sub_one G

end Corollary13

/-! ### Lemma 2.4: Invariant-factor upper bound on `genDiam G` -/

section Lemma24

private lemma pow_le_list_prod (L : List ℕ) (h2 : ∀ x ∈ L, 2 ≤ x) : 2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons s t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h2 s List.mem_cons_self)
      (ih fun x hx ↦ h2 x (List.mem_cons_of_mem s hx))

private lemma list_sum_sub_one_nat_bound :
    ∀ L : List ℕ, L ≠ [] → (∀ x ∈ L, 2 ≤ x) →
      2 ^ (L.length - 1) * (L.map (· - 1)).sum + 2 ^ L.length ≤
        L.prod + 2 ^ (L.length - 1) * L.length
  | [], hne, _ => (hne rfl).elim
  | [s], _, h2 => by
    have hs : 2 ≤ s := h2 s List.mem_cons_self
    simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.prod_cons, List.prod_nil, mul_one, pow_one]
    omega
  | s :: b :: t, _, h2 => by
    let L := b :: t
    have hL_2 : ∀ x ∈ L, 2 ≤ x := fun x hx ↦ h2 x (List.mem_cons_of_mem s hx)
    have hs : 2 ≤ s := h2 s List.mem_cons_self
    have ih := list_sum_sub_one_nat_bound L (List.cons_ne_nil b t) hL_2
    have hpow := pow_le_list_prod L hL_2
    have ih2 : 2 ^ L.length * (L.map (· - 1)).sum + 2 * 2 ^ L.length ≤
        2 * L.prod + 2 ^ L.length * L.length := by
      have h2eq : 2 ^ L.length = 2 * 2 ^ (L.length - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by simp [L] : 1 ≤ L.length)]
      rw [h2eq]; nlinarith
    have hstep : 2 ^ L.length * (s - 2) ≤ L.prod * (s - 2) := Nat.mul_le_mul_right _ hpow
    rw [show (s :: L).length = L.length + 1 from rfl, Nat.add_sub_cancel, List.map_cons,
      List.sum_cons, List.prod_cons, show 2 ^ (L.length + 1) = 2 * 2 ^ L.length by ring]
    have hs_eq : s = (s - 2) + 2 := (Nat.sub_add_cancel hs).symm
    have hs1_eq : s - 1 = (s - 2) + 1 := by omega
    calc 2 ^ L.length * (s - 1 + (L.map (· - 1)).sum) + 2 * 2 ^ L.length
        = 2 ^ L.length * (s - 2) + 2 ^ L.length +
            (2 ^ L.length * (L.map (· - 1)).sum + 2 * 2 ^ L.length) := by
          rw [hs1_eq]; ring
      _ ≤ L.prod * (s - 2) + 2 ^ L.length + (2 * L.prod + 2 ^ L.length * L.length) := by gcongr
      _ = s * L.prod + 2 ^ L.length * (L.length + 1) := by
          calc L.prod * (s - 2) + 2 ^ L.length + (2 * L.prod + 2 ^ L.length * L.length)
              = ((s - 2) + 2) * L.prod + 2 ^ L.length * (L.length + 1) := by ring
            _ = s * L.prod + 2 ^ L.length * (L.length + 1) := by rw [← hs_eq]

/-- **Lemma 2.4**: for any nontrivial finite abelian group
`G` with `N` invariant factors and order `δ = Nat.card G`,
`diam(G) ≤ ⌊δ / 2^(N - 1) + N - 2⌋`. -/
theorem genDiam_le_floor_div_pow_add (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    let N := (AddCommGroup.invariantFactors G).length
    let δ := Nat.card G
    AddCommGroup.genDiam G ≤ Nat.floor ((δ : ℝ) / (2 : ℝ) ^ (N - 1) + (N : ℝ) - 2) := by
  intro N δ
  let L := AddCommGroup.invariantFactors G
  have hchain := AddCommGroup.isInvariantFactorChain_invariantFactors G
  have hne : L ≠ [] := fun h0 ↦ by
    have hprod := AddCommGroup.prod_invariantFactors G
    rw [show AddCommGroup.invariantFactors G = L from rfl, h0, List.prod_nil] at hprod
    have h1lt : 1 < Nat.card G := Finite.one_lt_card
    omega
  have hN_pos : 1 ≤ N := List.length_pos_iff_ne_nil.mpr hne
  have hnat := list_sum_sub_one_nat_bound L hne fun x hx ↦ hchain.one_lt hx
  rw [AddCommGroup.prod_invariantFactors G] at hnat
  have hnat' : 2 ^ (N - 1) * (L.map fun s : ℕ ↦ s - 1).sum + 2 ^ N ≤ δ + 2 ^ (N - 1) * N := hnat
  have hR : (2 : ℝ) ^ (N - 1) * (((L.map fun s : ℕ ↦ s - 1).sum : ℕ) : ℝ) + (2 : ℝ) ^ N ≤
      (δ : ℝ) + (2 : ℝ) ^ (N - 1) * (N : ℝ) := by exact_mod_cast hnat'
  have h2pow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 from (Nat.sub_add_cancel hN_pos).symm, pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
  rw [h2pow] at hR
  have hdiv := (le_div_iff₀ hpos).mpr (show ((((L.map fun s : ℕ ↦ s - 1).sum : ℕ) : ℝ) +
      2 - (N : ℝ)) * (2 : ℝ) ^ (N - 1) ≤ (δ : ℝ) by linarith)
  rw [AddCommGroup.genDiam_eq_sum_invariantFactors_sub_one G]
  exact Nat.le_floor (by linarith [hdiv])

private lemma nat_le_two_pow_sub_one (N : ℕ) : N ≤ 2 ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk : m + 1 ≤ 2 ^ m := ih
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
      change m + 2 ≤ 2 ^ (m + 1); rw [pow_succ']; omega

/-- Non-cyclic specialization of Lemma 2.4: if `G` has at least two invariant factors
(`2 ≤ (invariantFactors G).length`), then `diam(G) ≤ Nat.card G / 2`. -/
theorem genDiam_le_half_of_two_le_length_invariantFactors (G : Type*) [AddCommGroup G]
    [Finite G] (hN : 2 ≤ (AddCommGroup.invariantFactors G).length) :
    AddCommGroup.genDiam G ≤ Nat.card G / 2 := by
  let L := AddCommGroup.invariantFactors G
  let N := L.length
  let δ := Nat.card G
  let S := (L.map fun s : ℕ ↦ s - 1).sum
  have hchain := AddCommGroup.isInvariantFactorChain_invariantFactors G
  have hN' : 2 ≤ N := hN
  have hne : L ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have h2 : ∀ x ∈ L, 2 ≤ x := fun x hx ↦ hchain.one_lt hx
  have hnat : 2 ^ (N - 1) * S + 2 ^ N ≤ δ + 2 ^ (N - 1) * N := by
    have h := list_sum_sub_one_nat_bound L hne h2
    rwa [AddCommGroup.prod_invariantFactors G] at h
  have hpow : 2 ^ N ≤ δ := by
    rw [show δ = L.prod from (AddCommGroup.prod_invariantFactors G).symm]
    exact pow_le_list_prod L h2
  have h2eq : 2 ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hle_2pow : 2 ≤ 2 ^ (N - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ N - 1)
  have hmul2 : 2 ^ N * S + 2 * 2 ^ N ≤ 2 * δ + 2 ^ N * N := by
    calc 2 ^ N * S + 2 * 2 ^ N = 2 * (2 ^ (N - 1) * S + 2 ^ N) := by rw [h2eq]; ring
      _ ≤ 2 * (δ + 2 ^ (N - 1) * N) := Nat.mul_le_mul_left 2 hnat
      _ = 2 * δ + 2 ^ N * N := by rw [h2eq]; ring
  have hstep1 : 2 ^ N * S ≤ 2 * δ + 2 ^ N * (N - 2) := by
    have hsub : 2 ^ N * N = 2 ^ N * (N - 2) + 2 * 2 ^ N := by
      conv_lhs => arg 2; rw [show N = (N - 2) + 2 from (Nat.sub_add_cancel hN').symm]
      ring
    omega
  have hstep2 : 2 ^ N * (N - 2) ≤ (2 ^ (N - 1) - 2) * δ :=
    calc 2 ^ N * (N - 2)
        ≤ 2 ^ N * (2 ^ (N - 1) - 2) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (nat_le_two_pow_sub_one N) 2)
      _ = (2 ^ (N - 1) - 2) * 2 ^ N := mul_comm _ _
      _ ≤ (2 ^ (N - 1) - 2) * δ := Nat.mul_le_mul_left _ hpow
  have hstep3 : 2 ^ (N - 1) * (2 * S) ≤ 2 ^ (N - 1) * δ := by
    have hsplit : 2 ^ (N - 1) * δ = 2 * δ + (2 ^ (N - 1) - 2) * δ := by
      conv_lhs => arg 1; rw [show 2 ^ (N - 1) = 2 + (2 ^ (N - 1) - 2) from
        (Nat.add_sub_of_le hle_2pow).symm]
      rw [add_mul]
    rw [hsplit]
    calc 2 ^ (N - 1) * (2 * S) = 2 ^ N * S := by rw [h2eq]; ring
      _ ≤ 2 * δ + 2 ^ N * (N - 2) := hstep1
      _ ≤ 2 * δ + (2 ^ (N - 1) - 2) * δ := Nat.add_le_add_left hstep2 _
  have h2S : 2 * S ≤ δ := Nat.le_of_mul_le_mul_left hstep3 (Nat.pow_pos (by omega))
  rw [AddCommGroup.genDiam_eq_sum_invariantFactors_sub_one G]
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by dsimp only [S, L, δ] at h2S; omega)

end Lemma24

/-! ### Theorem 1.3: Lattice width of lattice-free simplices -/

section Theorem13

private lemma cyclic_gen_exists_nat_lt {G : Type*} [AddCommGroup G]
    (hcard_pos : 0 < Nat.card G) {g₀ x : G} (hgen : AddSubgroup.closure {g₀} = ⊤) (hx0 : x ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Nat.card G - 1 ∧ t • g₀ = x := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.mp (hgen ▸ AddSubgroup.mem_top x)
  let δ := Nat.card G
  have hδ_pos : (0 : ℤ) < (δ : ℤ) := Int.natCast_pos.mpr hcard_pos
  let t : ℕ := (k % (δ : ℤ)).toNat
  have ht_cast : (t : ℤ) = k % (δ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hδ_pos.ne')
  have ht_lt : t < δ := by
    have : (t : ℤ) < (δ : ℤ) := ht_cast ▸ Int.emod_lt_of_pos k hδ_pos
    exact_mod_cast this
  have ht_smul : t • g₀ = x := by
    have hg₀ : (δ : ℤ) • g₀ = 0 := by rw [natCast_zsmul, natCard_nsmul_eq_zero]
    rw [← hk, ← Int.mul_ediv_add_emod k (δ : ℤ), add_zsmul, mul_comm (δ : ℤ), mul_zsmul, hg₀,
      smul_zero, zero_add, ← ht_cast, natCast_zsmul]
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at ht_smul; exact hx0 ht_smul.symm
  exact ⟨t, Nat.one_le_iff_ne_zero.mpr ht_ne, by omega, ht_smul⟩

private lemma cyclic_half_add_one_gen_structure {G : Type*} [AddCommGroup G] [Finite G]
    (hcyc : IsAddCyclic G) {δ : ℕ} (hδ : 3 ≤ δ) (hcard : Nat.card G = δ)
    {H : Set G} (hcl : AddSubgroup.closure H = ⊤)
    (hdiam : δ / 2 + 1 ≤ AddCommGroup.genDiamWith H) :
    ∃ g₀ : G, g₀ ≠ 0 ∧ AddSubgroup.closure {g₀} = ⊤ ∧ H ⊆ {0, g₀} := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hinv := AddCommGroup.invariantFactors_eq_singleton_card_of_isAddCyclic (G := G)
  rw [hcard] at hinv
  obtain ⟨e₀⟩ := AddCommGroup.nonempty_addEquiv_invariantFactors G
  have hlen : (AddCommGroup.invariantFactors G).length = 1 := by simp [hinv]
  have h0 : (AddCommGroup.invariantFactors G)[0]'(by omega) = δ := by simp [hinv]
  let e₁ : (∀ i : Fin (AddCommGroup.invariantFactors G).length,
      ZMod (AddCommGroup.invariantFactors G)[i]) ≃+ ZMod δ :=
    { toFun := fun f ↦ cast (congrArg ZMod h0) (f ⟨0, by omega⟩)
      invFun := fun z i ↦
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        cast (by rw [hi]; exact congrArg ZMod h0.symm) z
      left_inv := fun f ↦ funext fun i ↦ by
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi; simp
      right_inv := fun z ↦ by simp
      map_add' := fun f g ↦ by
        have hadd : ∀ (a b : ℕ) (h : a = b) (x y : ZMod a),
            cast (congrArg ZMod h) (x + y) =
            cast (congrArg ZMod h) x + cast (congrArg ZMod h) y := by
          rintro a _ rfl x y; rfl
        exact hadd _ _ h0 _ _ }
  let e : G ≃+ ZMod δ := e₀.trans e₁
  have hneZ : NeZero δ := ⟨by omega⟩
  have hcl_ins : AddSubgroup.closure (e '' insert (0 : G) H) = ⊤ := by
    have htop_ins : AddSubgroup.closure (insert (0 : G) H) = ⊤ := by
      rw [eq_top_iff, ← hcl]; exact AddSubgroup.closure_mono (Set.subset_insert (0 : G) H)
    rw [show e '' insert (0 : G) H = e.toAddMonoidHom '' insert (0 : G) H from rfl,
      ← AddMonoidHom.map_closure, htop_ins]
    exact AddSubgroup.map_top_of_surjective e.toAddMonoidHom e.surjective
  have hdiam_ins : δ / 2 + 1 ≤ AddCommGroup.genDiamWith (e '' insert (0 : G) H) := by
    rwa [AddCommGroup.genDiamWith_image_addEquiv e (insert (0 : G) H),
      AddCommGroup.genDiamWith_insert_zero H]
  have hcard_le : Nat.card ↥(insert (0 : G) H) ≤ 2 := by
    have h1 := AddCommGroup.card_le_maxGenSetCardAtDiam hcl_ins hdiam_ins
    rwa [ZMod.maxGenSetCardAtDiam_half_add_one hδ,
      Nat.card_image_of_injective e.injective (insert (0 : G) H)] at h1
  have hex_nz : ∃ g₀ ∈ H, g₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : (⊤ : AddSubgroup G) ≤ ⊥ := by
      rw [← hcl, AddSubgroup.closure_le]
      intro g hg; simp [hall g hg]
    obtain ⟨g, hg⟩ := exists_ne (0 : G)
    exact hg (AddSubgroup.mem_bot.mp (hbot (AddSubgroup.mem_top g)))
  obtain ⟨g₀, hg₀_H, hg₀_ne⟩ := hex_nz
  have hH_sub : H ⊆ {0, g₀} := fun g hg ↦ by
    by_cases h0 : g = 0
    · simp [h0]
    · by_cases hgg₀ : g = g₀
      · simp [hgg₀]
      · exfalso
        let f : Fin 3 → ↥(insert (0 : G) H) :=
          ![⟨0, Set.mem_insert 0 H⟩, ⟨g₀, Set.mem_insert_of_mem 0 hg₀_H⟩,
            ⟨g, Set.mem_insert_of_mem 0 hg⟩]
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have hv := congrArg Subtype.val hij
          fin_cases i <;> fin_cases j <;> simp only [f] at hv <;> first
            | rfl | exact (hg₀_ne hv.symm).elim | exact (h0 hv.symm).elim
            | exact (hg₀_ne hv).elim | exact (h0 hv).elim
            | exact (hgg₀ hv.symm).elim | exact (hgg₀ hv).elim
        have h3 := Nat.card_le_card_of_injective f hf_inj
        rw [Nat.card_fin] at h3; omega
  refine ⟨g₀, hg₀_ne, ?_, hH_sub⟩
  rw [eq_top_iff, ← hcl, AddSubgroup.closure_le]
  intro g hg
  rcases hH_sub hg with h0 | hgg₀
  · rw [Set.mem_singleton_iff.mp h0]; exact (AddSubgroup.closure {g₀}).zero_mem
  · rw [Set.mem_singleton_iff.mp hgg₀]; exact AddSubgroup.subset_closure (Set.mem_singleton g₀)

private lemma cyclic_flat_dir_width_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) (hn : 1 ≤ n) (hdet : A.det ≠ 0)
    (h3 : 3 ≤ A.det.natAbs)
    (hcyc : IsAddCyclic (↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)))
    (hdiam : A.det.natAbs / 2 + 1 ≤ AddCommGroup.genDiamWith (QuotientAddGroup.mk'
      ((intLattice n).addSubgroupOf (rhsLattice A)) '' {x : ↥(rhsLattice A) | ∃ i : Fin n,
        (x : Fin n → ℝ) = (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i})) :
    ∃ d : Fin n → ℤ, d ≠ 0 ∧ singleWidth (fun j ↦ (d j : ℝ)) (pyramid A a b b_a) < 1 := by
  classical
  obtain ⟨hpos, hhull, _, _, _, _, _, _⟩ := simplex_pyramid_vertices_and_facetWidth hSimp
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let B_R := ((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)
  let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
  let q : ↥(rhsLattice A) →+ G := QuotientAddGroup.mk' _
  let hRay : Fin n → Fin n → ℝ := fun i ↦ B_R.col i
  let H : Set G := q '' {x : ↥(rhsLattice A) | ∃ i : Fin n, (x : Fin n → ℝ) = hRay i}
  have hfin : Finite G := finite_quotient_rhsLattice A le_rfl hPyr'.2.1
  have hcard : Nat.card G = A.det.natAbs := (isLatticeBasis_inv_of_det_ne_zero hdet).2
  have hcl : AddSubgroup.closure H = ⊤ := rhsLattice_closure_hRay_quotient hdet
  obtain ⟨g₀, hg₀_ne, hg₀_gen, hH_sub⟩ :=
    cyclic_half_add_one_gen_structure hcyc h3 hcard hcl hdiam
  have hB := isLatticeBasis_def (rhsLattice A) B_R ▸ (isLatticeBasis_inv_of_det_ne_zero hdet).1
  have hcol_mem : ∀ i : Fin n, hRay i ∈ rhsLattice A := fun i ↦ by
    rw [← SetLike.mem_coe, hB.2]; refine ⟨Pi.single i 1, ?_⟩
    ext j; simp only [Matrix.mulVec, dotProduct, hRay, Matrix.col_apply]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp
  let qRay : Fin n → G := fun i ↦ q ⟨hRay i, hcol_mem i⟩
  let I_nz : Finset (Fin n) := Finset.univ.filter fun i ↦ qRay i = g₀
  have hi₀_ex : ∃ i₀ : Fin n, i₀ ∈ I_nz := by
    by_contra hall; push Not at hall
    have hH0 : H ⊆ ({0} : Set G) := by
      rintro g ⟨x, ⟨i, hi⟩, rfl⟩
      have hne : qRay i ≠ g₀ := fun h ↦ hall i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      rcases hH_sub ⟨x, ⟨i, hi⟩, rfl⟩ with h0 | hg
      · exact h0
      · exfalso
        have hx : x = ⟨hRay i, hcol_mem i⟩ := Subtype.ext hi
        exact hne (by simpa [qRay, ← hx] using hg)
    have hbot : (⊤ : AddSubgroup G) ≤ ⊥ := by
      rw [← hcl, AddSubgroup.closure_le]; intro g hg; simp [hH0 hg]
    exact hg₀_ne (AddSubgroup.mem_bot.mp (hbot (AddSubgroup.mem_top g₀)))
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  have hqi₀ : qRay i₀ = g₀ := (Finset.mem_filter.mp hi₀).2
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ i₀
  let U_R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r k ↦
    if r = k then 1 else if r = ⟨0, hn⟩ ∧ σ k ∈ I_nz then -1 else 0
  let D_R : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k : Fin n ↦
    if k = ⟨0, hn⟩ then (A.det.natAbs : ℝ) else 1
  let M_R : Matrix (Fin n) (Fin n) ℝ := (B_R.submatrix id σ) * U_R * D_R
  have hM_col0 : M_R.col ⟨0, hn⟩ = (A.det.natAbs : ℝ) • hRay i₀ := by
    ext r
    simp only [M_R, Matrix.col_apply, Matrix.mul_apply, D_R, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk ↦ by simp [hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [ite_true]
    rw [Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk ↦ by simp [U_R, hk])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [U_R, σ, hRay, mul_comm]
  have hM_col_ne (k : Fin n) (hk0 : k ≠ ⟨0, hn⟩) :
      M_R.col k = if σ k ∈ I_nz then hRay (σ k) - hRay i₀ else hRay (σ k) := by
    ext r
    simp only [M_R, Matrix.col_apply, Matrix.mul_apply, D_R, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single k (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp only [ite_true, hk0, ite_false, mul_one]
    by_cases hσ : σ k ∈ I_nz
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hσ).elim]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      have hrest := Finset.sum_eq_single k (s := Finset.univ.erase ⟨0, hn⟩)
        (f := fun x ↦ B_R.submatrix id σ r x * U_R x k)
        (fun x hx hxk ↦ by simp [U_R, hxk, (Finset.mem_erase.mp hx).1])
        (fun h ↦ (h (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩)).elim)
      rw [hrest]; simp [U_R, hk0.symm, hσ, σ, hRay, sub_eq_add_neg, add_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hσ h).elim]
      rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [U_R, hxk, hσ])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp [U_R, σ, hRay]
  have hM_col_int : ∀ k : Fin n, M_R.col k ∈ intPoints (Fin n) := fun k ↦ by
    by_cases hk0 : k = ⟨0, hn⟩
    · subst hk0; rw [hM_col0]
      have hq0 : q (A.det.natAbs • (⟨hRay i₀, hcol_mem i₀⟩ : ↥(rhsLattice A))) = 0 := by
        rw [map_nsmul, ← hcard]; exact natCard_nsmul_eq_zero _
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hq0
      rw [Nat.cast_smul_eq_nsmul]; exact hq0
    · rw [hM_col_ne k hk0]
      by_cases hσ : σ k ∈ I_nz
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hσ).elim]
        have hq0 : q (⟨hRay (σ k), hcol_mem (σ k)⟩ - ⟨hRay i₀, hcol_mem i₀⟩) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr ((Finset.mem_filter.mp hσ).2.trans hqi₀.symm)
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hq0
        simpa using hq0
      · rw [ite_eq_right_iff.mpr fun h ↦ (hσ h).elim]
        have hq0 : qRay (σ k) = 0 :=
          (hH_sub ⟨⟨hRay (σ k), hcol_mem (σ k)⟩, ⟨σ k, rfl⟩, rfl⟩).resolve_right
            fun hg ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
        rw [show qRay (σ k) = q ⟨hRay (σ k), hcol_mem (σ k)⟩ from rfl,
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hq0
        exact hq0
  choose mZ hmZ using fun r k ↦ mem_intPoints_iff.mp (hM_col_int k) r
  let M_Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of mZ
  have hU_ut : U_R.IsUpperTriangular := fun r k hkr ↦ by
    have hr0 : r ≠ ⟨0, hn⟩ := fun h0 ↦ by
      have hk : k.val < r.val := hkr; rw [h0] at hk; exact Nat.not_lt_zero _ hk
    have hrk : r ≠ k := ne_of_gt hkr
    simp [U_R, hrk, hr0]
  have hU_det : U_R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_ut]
    exact Finset.prod_eq_one fun r _ ↦ by simp [U_R]
  have hD_det : D_R.det = (A.det.natAbs : ℝ) := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hn⟩
      (fun k _ hk ↦ by simp [hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hBR_sub_det : (B_R.submatrix id σ).det = ((Equiv.Perm.sign σ : ℤ) : ℝ) * B_R.det := by
    have hT : B_R.submatrix id σ = (B_Rᵀ.submatrix σ id)ᵀ := by ext; rfl
    rw [hT, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose]
  have hpos_d : (0 : ℝ) < (A.det.natAbs : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMZ_abs : |M_Z.det| = 1 := by
    have hR_abs : |(M_Z.det : ℝ)| = 1 := by
      have hM_map : M_Z.map (Int.cast : ℤ → ℝ) = M_R := Matrix.ext fun r k ↦ hmZ r k
      rw [← det_map_intCast (R := ℝ), hM_map]
      simp only [M_R, Matrix.det_mul, hBR_sub_det, hU_det, hD_det, mul_one, abs_mul]
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by exact_mod_cast abs_sign_perm_int σ
      have hdetB : |B_R.det| = (A.det.natAbs : ℝ)⁻¹ := by
        rw [← latticeDet_def B_R]; exact latticeDet_inv_of_det_ne_zero hdet
      rw [hsign, hdetB, one_mul, abs_of_pos hpos_d, inv_mul_cancel₀ hpos_d.ne']
    exact_mod_cast hR_abs
  have hMZ_unit : IsUnit M_Z.det := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hMZ_abs with h1 | h1
    · exact h1 ▸ isUnit_one
    · exact h1 ▸ isUnit_neg_one
  let d : Fin n → ℤ := M_Z⁻¹ ⟨0, hn⟩
  let dR : Fin n → ℝ := fun j ↦ (d j : ℝ)
  have hd_mul_M : ∀ k : Fin n, dR ⬝ᵥ M_R.col k = if k = ⟨0, hn⟩ then 1 else 0 := fun k ↦ by
    have h0k := congrFun (congrFun (Matrix.nonsing_inv_mul M_Z hMZ_unit) ⟨0, hn⟩) k
    have h0k_R : ((M_Z⁻¹ * M_Z) ⟨0, hn⟩ k : ℝ) = if ⟨0, hn⟩ = k then 1 else 0 := by
      rw [h0k]; by_cases hk : (⟨0, hn⟩ : Fin n) = k <;> simp [Matrix.one_apply, hk]
    rw [Matrix.mul_apply, Int.cast_sum] at h0k_R
    have hdot : dR ⬝ᵥ M_R.col k = ∑ j : Fin n, ((M_Z⁻¹ ⟨0, hn⟩ j * M_Z j k : ℤ) : ℝ) := by
      simp only [dotProduct, Matrix.col_apply, Int.cast_mul, dR, d]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show M_Z j k = mZ j k from rfl, hmZ j k]; rfl
    rw [hdot, h0k_R]; by_cases hk : k = ⟨0, hn⟩ <;> simp [hk, eq_comm]
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    have h1 := hd_mul_M ⟨0, hn⟩
    have hd0 : dR = 0 := funext fun j ↦ by simp [dR, h0]
    rw [hd0, zero_dotProduct] at h1; simp at h1
  have hd_hRay_i0 : dR ⬝ᵥ hRay i₀ = (A.det.natAbs : ℝ)⁻¹ := by
    have h1 := hd_mul_M ⟨0, hn⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hM_col0, dotProduct_smul, smul_eq_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hd_hRay : ∀ i : Fin n, dR ⬝ᵥ hRay i =
      if i ∈ I_nz then (A.det.natAbs : ℝ)⁻¹ else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [hi₀, hd_hRay_i0]
    · let k := σ i
      have hk0 : k ≠ ⟨0, hn⟩ := fun hk ↦
        hi (σ.injective (hk.trans (Equiv.swap_apply_right _ _).symm))
      have h1 := hd_mul_M k
      rw [ite_eq_right_iff.mpr (fun h ↦ (hk0 h).elim), hM_col_ne k hk0,
        Equiv.swap_apply_self _ _ i] at h1
      by_cases hi_mem : i ∈ I_nz
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hi_mem).elim] at h1 ⊢
        rw [dotProduct_sub, hd_hRay_i0] at h1; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi_mem h).elim] at h1 ⊢; exact h1
  let μ : Fin n → ℝ := fun i ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ hRay i)
  let lam : Fin n → ℝ := fun i ↦ ((b_a : ℝ) - (fun j ↦ (a j : ℝ)) ⬝ᵥ v) / μ i
  let w : Fin n → Fin n → ℝ := fun i ↦ v - lam i • hRay i
  have hvP : v ∈ pyramid A a b b_a :=
    mem_pyramid_iff.mpr ⟨le_of_eq hPyr'.2.2.1, hPyr'.2.2.2.2.2.le⟩
  have hlam_lt : ∀ i ∈ I_nz, lam i < (A.det.natAbs : ℝ) - 1 := fun i hi ↦ by
    have hv_rhs : v ∈ rhsLattice A := by
      rw [mem_rhsLattice_iff, hPyr'.2.2.1]; exact mem_intPoints_iff.mpr fun j ↦ ⟨b j, rfl⟩
    have hv_nz : q ⟨v, hv_rhs⟩ ≠ 0 := fun h0 ↦ by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at h0
      exact isLatticeFreePolyhedron_iff.mp hlf v hvP h0
    obtain ⟨t, ht1, ht_le, ht_smul⟩ :=
      cyclic_gen_exists_nat_lt (by rw [hcard]; omega) hg₀_gen hv_nz
    have hz_int : v - (t : ℝ) • hRay i ∈ intPoints (Fin n) := by
      have hqi : q ⟨hRay i, hcol_mem i⟩ = g₀ := (Finset.mem_filter.mp hi).2
      have hqz : q (⟨v, hv_rhs⟩ - t • ⟨hRay i, hcol_mem i⟩) = 0 := by
        rw [map_sub, map_nsmul, hqi, ht_smul, sub_self]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf, mem_intLattice_iff] at hqz
      simpa [Nat.cast_smul_eq_nsmul] using hqz
    have hlam_lt_t : lam i < (t : ℝ) := by
      by_contra hle; push Not at hle
      let θ : ℝ := (t : ℝ) / lam i
      have hlam_pos : 0 < lam i := (hpos i).2
      have hcomb : (1 - θ) • v + θ • w i = v - (t : ℝ) • hRay i := by
        dsimp only [w, θ]
        rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hlam_pos.ne']; abel
      have hwP : w i ∈ pyramid A a b b_a := by
        rw [hhull]; exact subset_convexHull ℝ _ (Set.mem_insert_of_mem v ⟨i, rfl⟩)
      have hconv : Convex ℝ (pyramid A a b b_a) := by
        rw [pyramid_def, intPolyhedron_def]; exact convex_polyhedron _ _
      have hzP : v - (t : ℝ) • hRay i ∈ pyramid A a b b_a := by
        rw [← hcomb]
        exact hconv hvP hwP (sub_nonneg.mpr ((div_le_one hlam_pos).mpr hle))
          (div_nonneg (Nat.cast_nonneg t) hlam_pos.le) (sub_add_cancel 1 θ)
      exact isLatticeFreePolyhedron_iff.mp hlf _ hzP hz_int
    have ht_cast : (t : ℝ) ≤ (A.det.natAbs : ℝ) - 1 := by
      have : (t : ℝ) ≤ ((A.det.natAbs - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hcard ▸ ht_le)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  obtain ⟨i_max, hi_max_mem, hi_max⟩ := I_nz.exists_max_image lam ⟨i₀, hi₀⟩
  have hdw (i : Fin n) : dR ⬝ᵥ w i =
      dR ⬝ᵥ v - (if i ∈ I_nz then lam i / (A.det.natAbs : ℝ) else 0) := by
    dsimp only [w]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hd_hRay i]
    by_cases hi : i ∈ I_nz <;> simp [hi, div_eq_mul_inv]
  have hhi_all : ∀ x ∈ pyramid A a b b_a, dR ⬝ᵥ x ≤ dR ⬝ᵥ v := fun x hx ↦ by
    rw [hhull] at hx
    refine convexHull_min (t := {y : Fin n → ℝ | dR ⬝ᵥ y ≤ dR ⬝ᵥ v}) ?_ ?_ hx
    · rintro y (rfl | ⟨i, rfl⟩)
      · exact Set.mem_ofPred_eq.mpr le_rfl
      · rw [Set.mem_ofPred_eq]; change dR ⬝ᵥ w i ≤ dR ⬝ᵥ v; rw [hdw i]
        split_ifs with hi
        · linarith [div_pos (hpos i).2 hpos_d]
        · linarith
    · intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha12
      rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [show a₁ * (dR ⬝ᵥ v) + a₂ * (dR ⬝ᵥ v) = dR ⬝ᵥ v by rw [← add_mul, ha12, one_mul]]
  have hlo_all : ∀ x ∈ pyramid A a b b_a,
      dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ) ≤ dR ⬝ᵥ x := fun x hx ↦ by
    rw [hhull] at hx
    refine convexHull_min (t := {y : Fin n → ℝ |
        dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ) ≤ dR ⬝ᵥ y}) ?_ ?_ hx
    · rintro y (rfl | ⟨i, rfl⟩)
      · rw [Set.mem_ofPred_eq]; linarith [div_pos (hpos i_max).2 hpos_d]
      · rw [Set.mem_ofPred_eq]; change dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ) ≤ dR ⬝ᵥ w i
        rw [hdw i]; split_ifs with hi
        · linarith [div_le_div_of_nonneg_right (hi_max i hi) hpos_d.le]
        · linarith [div_pos (hpos i_max).2 hpos_d]
    · intro x₁ hx₁ x₂ hx₂ a₁ a₂ ha₁ ha₂ ha12
      rw [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith [show a₁ * (dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ)) +
          a₂ * (dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ)) =
          dR ⬝ᵥ v - lam i_max / (A.det.natAbs : ℝ) by rw [← add_mul, ha12, one_mul]]
  have hne_im : ((fun x : Fin n → ℝ ↦ dR ⬝ᵥ x) '' pyramid A a b b_a).Nonempty :=
    ⟨dR ⬝ᵥ v, v, hvP, rfl⟩
  have hsup := csSup_le hne_im (by rintro _ ⟨x, hx, rfl⟩; exact hhi_all x hx)
  have hinf := le_csInf hne_im (by rintro _ ⟨x, hx, rfl⟩; exact hlo_all x hx)
  have hwid_le : singleWidth dR (pyramid A a b b_a) ≤ lam i_max / (A.det.natAbs : ℝ) := by
    rw [singleWidth_apply]; linarith
  have hquot_lt : lam i_max / (A.det.natAbs : ℝ) < 1 := by
    rw [div_lt_one hpos_d]; linarith [hlam_lt i_max hi_max_mem]
  exact ⟨d, hd_ne, hwid_le.trans_lt hquot_lt⟩

/-- **Theorem 1.3**, integer division form:
for any lattice-free simplex pyramid `P(A, a, b, b_a)`, `w(P) < A.det.natAbs / 2`. -/
theorem latticeWidth_simplex_lt_nat_div_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    latticeWidth (pyramid A a b b_a) < ((A.det.natAbs / 2 : ℕ) : ℝ) := by
  classical
  obtain ⟨hn, hdet, h2, _⟩ := simplex_pyramid_pos_and_two_le_det hSimp hlf
  obtain ⟨_, _, hbdd, _, _, hfacet, _, _⟩ := simplex_pyramid_vertices_and_facetWidth hSimp
  have hPyr := (isFullDimPyramid_def A a b b_a v ▸
    (isSimplexPyramid_def A a b b_a v ▸ hSimp)).1
  have hPyr' := isPyramid_def A a b b_a v ▸ hPyr
  let M : Matrix (Fin (n + 1)) (Fin n) ℤ := Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ) A a)
  let bM : Fin (n + 1) → ℝ := fun i ↦ (Fin.snoc (α := fun _ ↦ ℤ) b b_a i : ℝ)
  have hpoly_eq : polyhedron (M.map (Int.cast : ℤ → ℝ)) bM = pyramid A a b b_a := by
    rw [pyramid_def, intPolyhedron_def]
  have hvP : v ∈ pyramid A a b b_a :=
    mem_pyramid_iff.mpr ⟨le_of_eq hPyr'.2.2.1, hPyr'.2.2.2.2.2.le⟩
  have hfw_le : latticeWidth (pyramid A a b b_a) ≤ facetWidth M bM := by
    have hmem : a ∈ facetNormals M bM := mem_facetNormals_iff.mpr
      ⟨Fin.last n, hfacet (Fin.last n), (Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) a A).symm⟩
    have h := (latticeWidth_le_facetWidth_le_singleWidth (hpoly_eq ▸ hbdd)
      (hpoly_eq ▸ ⟨v, hvP⟩) hmem).1
    rwa [hpoly_eq] at h
  let G := ↥(rhsLattice A) ⧸ (intLattice n).addSubgroupOf (rhsLattice A)
  have hfin : Finite G := finite_quotient_rhsLattice A le_rfl hPyr'.2.1
  have hcard : Nat.card G = A.det.natAbs := (isLatticeBasis_inv_of_det_ne_zero hdet).2
  by_cases hδ2 : A.det.natAbs = 2
  · obtain ⟨hflt, hdle⟩ := facetWidth_simplex_lt_genDiam hSimp hlf
    exact lt_of_le_of_lt hfw_le (lt_of_lt_of_le hflt (Nat.cast_le.mpr (by omega)))
  · have h3 : 3 ≤ A.det.natAbs := by omega
    by_cases hcyc : IsAddCyclic G
    · by_cases hdiam : AddCommGroup.genDiamWith (QuotientAddGroup.mk'
          ((intLattice n).addSubgroupOf (rhsLattice A)) '' {x : ↥(rhsLattice A) | ∃ i : Fin n,
            (x : Fin n → ℝ) = (((A.map (Int.cast : ℤ → ℚ))⁻¹).map (Rat.cast : ℚ → ℝ)).col i}) ≤
          A.det.natAbs / 2
      · exact lt_of_le_of_lt hfw_le
          (lt_of_lt_of_le (facetWidth_simplex_lt_genDiamWith hSimp hlf) (Nat.cast_le.mpr hdiam))
      · obtain ⟨d, hd_ne, hlt1⟩ := cyclic_flat_dir_width_lt_one hSimp hlf hn hdet h3 hcyc
          (by omega)
        have hlat_le : latticeWidth (pyramid A a b b_a) ≤
            singleWidth (fun j ↦ (d j : ℝ)) (pyramid A a b b_a) := by
          rw [latticeWidth_def]
          have hclosed : IsClosed (pyramid A a b b_a) := by
            rw [pyramid_def, intPolyhedron_def]; exact isClosed_polyhedron _ _
          exact directionalWidth_le_singleWidth hclosed hbdd ⟨v, hvP⟩
            (Set.mem_ofPred_eq.mpr hd_ne)
        have h1_le : (1 : ℝ) ≤ ((A.det.natAbs / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ A.det.natAbs / 2 by omega)
        exact (hlat_le.trans_lt hlt1).trans_le h1_le
    · have hN2 : 2 ≤ (AddCommGroup.invariantFactors G).length := by
        by_contra hlt
        exact hcyc (AddCommGroup.isAddCyclic_iff_length_invariantFactors_le_one.mpr (by omega))
      obtain ⟨hflt, _⟩ := facetWidth_simplex_lt_genDiam hSimp hlf
      have hdiam_le : AddCommGroup.genDiam G ≤ A.det.natAbs / 2 :=
        hcard ▸ genDiam_le_half_of_two_le_length_invariantFactors G hN2
      exact lt_of_le_of_lt hfw_le (lt_of_lt_of_le hflt (Nat.cast_le.mpr hdiam_le))

/-- **Theorem 1.3**: for any lattice-free simplex pyramid
`P(A, a, b, b_a)` with `|det A| = δ`, `w(P) < ⌊δ / 2⌋`. -/
theorem latticeWidth_simplex_lt_half_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {a b : Fin n → ℤ} {b_a : ℤ} {v : Fin n → ℝ} (hSimp : IsSimplexPyramid A a b b_a v)
    (hlf : IsLatticeFreePolyhedron (pyramid A a b b_a)) :
    latticeWidth (pyramid A a b b_a) < (Nat.floor ((A.det.natAbs : ℝ) / 2) : ℝ) := by
  have hfloor : Nat.floor ((A.det.natAbs : ℝ) / 2) = A.det.natAbs / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have h1 : (2 : ℝ) * ((A.det.natAbs / 2 : ℕ) : ℝ) ≤ (A.det.natAbs : ℝ) := by
      exact_mod_cast Nat.mul_div_le A.det.natAbs 2
    have h2 : (A.det.natAbs : ℝ) < (2 : ℝ) * (((A.det.natAbs / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : A.det.natAbs < 2 * (A.det.natAbs / 2 + 1))
    exact ⟨by linarith, by linarith⟩
  rw [hfloor]; exact latticeWidth_simplex_lt_nat_div_two hSimp hlf

end Theorem13

end Papers.arxiv_2110_02893
