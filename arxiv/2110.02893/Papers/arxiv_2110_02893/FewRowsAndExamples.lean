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

public import Papers.arxiv_2110_02893.SimplicialAndTransform
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.IntegerProgramming.DiophantineMinimalHeight
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simplicial Equivalence, Few-Row SHC (`m ≤ n + 1`), and Maximal-Scaling Example

Formalization of:
- the simplicial equivalence between the Strong and Weak Hilbert Basis Conjectures (Section 2),
- Theorem 1.1, Part 1: `ConeSatisfiesSHC A` whenever `m ≤ n + 1` via
  Sissokho's minimal Diophantine circuit theorem,
- Appendix A.1: the explicit `6 × 4` example demonstrating that the
  maximal normalization scaling in `rayScaleFactor` cannot be replaced by smaller active minor
  gcds.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix Pointwise

private lemma isExtremalRayGen_of_zero_rows {m n : ℕ} {A_R : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin n → ℝ} (huC : u ∈ A_R.nonnegPointedCone) (hu0 : u ≠ 0)
    (hline : ∀ v : Fin n → ℝ, 0 ≤ A_R *ᵥ v →
      (∀ i : Fin m, (A_R *ᵥ u) i = 0 → (A_R *ᵥ v) i = 0) → v ∈ ℝ ∙₊ u) :
    A_R.nonnegPointedCone.IsExtremalRayGen u := by
  rw [PointedCone.isExtremalRayGen_iff_forall_add_mem huC hu0]
  intro x y hx hy hsum
  obtain ⟨t, -, htv⟩ := PointedCone.mem_hull_singleton.mp hsum
  have hx_nn := Matrix.mem_nonnegPointedCone_iff.mp hx
  have hy_nn := Matrix.mem_nonnegPointedCone_iff.mp hy
  have hzero (i : Fin m) (hi : (A_R *ᵥ u) i = 0) : (A_R *ᵥ x) i = 0 ∧ (A_R *ᵥ y) i = 0 := by
    have hxy := congrFun (congrArg (A_R *ᵥ ·) htv) i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, hi, smul_zero] at hxy
    have hx0 : 0 ≤ (A_R *ᵥ x) i := hx_nn i; have hy0 : 0 ≤ (A_R *ᵥ y) i := hy_nn i
    exact ⟨by linarith, by linarith⟩
  exact ⟨hline x hx_nn fun i hi ↦ (hzero i hi).1, hline y hy_nn fun i hi ↦ (hzero i hi).2⟩

/-! ### Simplicial equivalence between Strong and Weak HBC -/

section SimplicialEquiv

private lemma single_mem_normalizedRayGensReal_one {n : ℕ} (j : Fin n) :
    Pi.single j (1 : ℝ) ∈ (1 : Matrix (Fin n) (Fin n) ℤ).normalizedRayGensReal := by
  let I : Matrix (Fin n) (Fin n) ℤ := 1
  let e₀ : Fin n → ℤ := Pi.single j 1
  have hI : I.map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext a b; by_cases h : a = b <;> simp [I, Matrix.one_apply, h]
  have he₀_prim : Matrix.IsPrimitiveIntVec e₀ := by
    rw [Matrix.isPrimitiveIntVec_iff]
    exact Nat.dvd_one.mp (Int.ofNat_dvd_left.mp
      (by simpa [e₀] using Matrix.intVecGcd_dvd e₀ j))
  have hv_mem : (fun k ↦ (e₀ k : ℝ)) ∈ (I.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff, hI, Matrix.one_mulVec]
    intro k; by_cases hk : k = j <;> simp [e₀, hk]
  have hv_ne : (fun k ↦ (e₀ k : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 j; simp [e₀] at this
  have he₀_ext := isExtremalRayGen_of_zero_rows hv_mem hv_ne fun v hv_nn hv0 ↦
    PointedCone.mem_hull_singleton.mpr ⟨v j, by simpa [hI] using hv_nn j, funext fun k ↦ by
      by_cases hk : k = j
      · subst hk; simp [e₀]
      · have hk0 := hv0 k (by simp [hI, e₀, hk])
        simp only [hI, Matrix.one_mulVec] at hk0; simp [e₀, hk, hk0]⟩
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
  have hs1 : (1 : Matrix (Fin n) (Fin n) ℤ).rayScaleFactor e₀ = 1 := by
    have hpos := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens he₀_ray
    have hle := (Matrix.mulVec_mem_normalizedRayGens_bounds
      (Matrix.mem_normalizedRayGens_iff.mpr ⟨e₀, he₀_ray, rfl⟩) j).2.1.trans hmax1
    have hmul : (I *ᵥ ((I.rayScaleFactor e₀ : ℤ) • e₀)) j = (I.rayScaleFactor e₀ : ℤ) := by
      simp [I, e₀, Matrix.one_mulVec]
    rw [hmul] at hle; change I.rayScaleFactor e₀ = 1; omega
  refine Matrix.mem_normalizedRayGensReal_iff.mpr
    ⟨e₀, Matrix.mem_normalizedRayGens_iff.mpr ⟨e₀, he₀_ray, by simp [hs1]⟩, funext fun k ↦ ?_⟩
  by_cases hk : k = j <;> simp [e₀, hk]

/-- **Simplicial Strong ↔ Weak HBC equivalence (Section 2, L543)**:
for a square invertible integer matrix `A`, `ConeSatisfiesSHC A` is equivalent to the Weak HBC
bound over all rational vectors `-a ∈ C(A)*`. -/
theorem coneSatisfiesSHC_iff_weak_of_simplicial {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hdet : A.det ≠ 0) :
    Optimization.ConeSatisfiesSHC A ↔
      ∀ a : Fin n → ℚ,
        (fun j ↦ -(a j : ℝ)) ∈ Matrix.coneDual (A.map (Int.cast : ℤ → ℝ)).nonnegCone →
        ∀ h ∈ Optimization.coneHilbertBasis
          (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin n)),
          -((fun j ↦ (a j : ℝ)) ⬝ᵥ h) ≤
            ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)).maxFullColMinor : ℝ) := by
  refine ⟨fun hSHC a _ h hh ↦ ?_, fun hWeak ↦ ?_⟩
  · let M_Q : Matrix (Fin (n + 1)) (Fin n) ℚ :=
      Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) a)
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ -((fun j ↦ (a j : ℝ)) ⬝ᵥ x)
        map_add' := fun x y ↦ by simp [dotProduct_add, neg_add_rev]; ring
        map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
    refine convexHull_min (s := insert 0 A.normalizedRayGensReal)
      (t := {x | φ x ≤ (M_Q.maxFullColMinor : ℝ)}) ?_
      ((convex_Iic _).linear_preimage φ) ((Optimization.coneSatisfiesSHC_iff.mp hSHC) h hh)
    rintro x (rfl | hx)
    · simp [φ, M_Q.maxFullColMinor_nonneg]
    · obtain ⟨u, hu, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hx
      obtain ⟨-, e', ε, hε, -, hlap⟩ :=
        Matrix.exists_sign_det_snoc_eq_dotProduct_mem_normalizedRayGens hu
      have hQ_abs : |a ⬝ᵥ (fun j ↦ (u j : ℚ))| ≤ M_Q.maxFullColMinor := by
        rw [hlap a, abs_mul, (by rcases hε with rfl | rfl <;> rfl : |(ε : ℚ)| = 1), one_mul]
        exact M_Q.abs_det_submatrix_le_maxFullColMinor e'
      have hR_le : -((fun j ↦ (a j : ℝ)) ⬝ᵥ (fun j ↦ (u j : ℝ))) ≤
          |(((a ⬝ᵥ (fun j ↦ (u j : ℚ))) : ℚ) : ℝ)| := by
        have heq : (fun j ↦ (a j : ℝ)) ⬝ᵥ (fun j ↦ (u j : ℝ)) =
            (((a ⬝ᵥ (fun j ↦ (u j : ℚ))) : ℚ) : ℝ) := by simp [dotProduct]
        rw [heq]; exact neg_le_abs _
      exact hR_le.trans (by exact_mod_cast hQ_abs)
  · cases n with
    | zero =>
      rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
      exact False.elim ((Optimization.isHilbertBasisElem_iff.mp
        (Optimization.mem_coneHilbertBasis_iff.mp hh)).1 (Subsingleton.elim h 0))
    | succ k =>
      let A_R := A.map (Int.cast : ℤ → ℝ)
      have hA_R : A_R.det ≠ 0 := map_intCast_det_ne_zero hdet
      let aZ : Fin (k + 1) → ℤ := fun j ↦ -∑ i : Fin (k + 1), A i j
      let aQ : Fin (k + 1) → ℚ := fun j ↦ (aZ j : ℚ)
      have hdot_sum (v : Fin (k + 1) → ℝ) :
          -((fun j ↦ (aQ j : ℝ)) ⬝ᵥ v) = ∑ i : Fin (k + 1), (A_R *ᵥ v) i := by
        calc -((fun j ↦ (aQ j : ℝ)) ⬝ᵥ v)
            = ∑ j, (∑ i, (A i j : ℝ)) * v j := by
                simp [dotProduct, aQ, aZ, Finset.sum_neg_distrib]
          _ = ∑ i, ∑ j, (A i j : ℝ) * v j := by simp_rw [Finset.sum_mul]; exact Finset.sum_comm
          _ = ∑ i, (A_R *ᵥ v) i := by simp [A_R, Matrix.mulVec, dotProduct]
      have ha_dual : (fun j ↦ -(aQ j : ℝ)) ∈ Matrix.coneDual A_R.nonnegCone := by
        rw [Matrix.coneDual_def]; intro y hy
        have heq : y ⬝ᵥ (fun j ↦ -(aQ j : ℝ)) = -((fun j ↦ (aQ j : ℝ)) ⬝ᵥ y) := by
          simp [dotProduct, Finset.sum_neg_distrib, mul_comm]
        rw [heq, hdot_sum]; exact Finset.sum_nonneg fun i _ ↦ Matrix.mem_nonnegCone_iff.mp hy i
      let M_Z : Matrix (Fin (k + 2)) (Fin (k + 1)) ℤ := Matrix.of (Fin.snoc (fun i ↦ A i) aZ)
      have hM_Q : Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) aQ) =
          M_Z.map (Int.cast : ℤ → ℚ) := by
        ext r c; simp only [Matrix.of_apply, Matrix.map_apply, M_Z]
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · rw [congrFun (Fin.snoc_last (α := fun _ ↦ Fin (k + 1) → ℚ) aQ
              (A.map (Int.cast : ℤ → ℚ))) c,
            congrFun (Fin.snoc_last (α := fun _ ↦ Fin (k + 1) → ℤ) aZ (fun i ↦ A i)) c]
        · rw [congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 1) → ℚ) aQ
              (A.map (Int.cast : ℤ → ℚ)) i) c,
            congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 1) → ℤ) aZ (fun i ↦ A i) i) c]
          simp
      have hmax_le : M_Z.maxFullColMinor ≤ |A.det| := by
        classical
        rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
        refine ⟨abs_nonneg _, fun e _ ↦ ?_⟩
        by_cases hlast : Fin.last (k + 1) ∈ Set.range e
        · obtain ⟨i₀, hi₀⟩ := hlast
          have hcard : ((Finset.univ.erase i₀).image fun r ↦ (e r).1).card <
              (Finset.range (k + 1)).card := by
            calc ((Finset.univ.erase i₀).image fun r ↦ (e r).1).card
                ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
              _ < k + 1 := by simp
              _ = (Finset.range (k + 1)).card := (Finset.card_range (k + 1)).symm
          obtain ⟨m, hm, hm_not⟩ := Finset.not_subset.mp
            fun h ↦ absurd (Finset.card_le_card h) (not_le_of_gt hcard)
          let miss : Fin (k + 1) := ⟨m, Finset.mem_range.mp hm⟩
          have h_lt (r : Fin (k + 1)) (hr : r ≠ i₀) : (e r).1 < k + 1 :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (e r).isLt) fun hv ↦
              hr (e.injective ((Fin.ext hv).trans hi₀.symm))
          let g : Fin (k + 1) → Fin (k + 1) := fun r ↦
            if hr : r = i₀ then miss else ⟨(e r).1, h_lt r hr⟩
          have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦ by
            by_cases h₁ : r₁ = i₀ <;> by_cases h₂ : r₂ = i₀ <;>
              simp only [g, h₁, h₂, ↓reduceDIte] at heq
            · exact h₁.trans h₂.symm
            · exact False.elim (hm_not (Finset.mem_image.mpr
                ⟨r₂, Finset.mem_erase.mpr ⟨h₂, Finset.mem_univ _⟩, congrArg Fin.val heq.symm⟩))
            · exact False.elim (hm_not (Finset.mem_image.mpr
                ⟨r₁, Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ _⟩, congrArg Fin.val heq⟩))
            · exact e.injective (Fin.ext (by simpa using congrArg Fin.val heq))
          let π := Equiv.ofBijective g ⟨hg_inj, Finite.surjective_of_injective hg_inj⟩
          have hsub_eq : M_Z.submatrix e id = (A.submatrix π id).updateRow i₀
              (∑ s : Fin (k + 1), (-1 : ℤ) • (A.submatrix π id) s) := by
            ext r c; by_cases hr : r = i₀
            · subst hr
              have h1 : (M_Z.submatrix e id) r c = -∑ s : Fin (k + 1), A s c := by
                simp [M_Z, hi₀, aZ]
              have h2 : ((A.submatrix π id).updateRow r
                  (∑ s : Fin (k + 1), (-1 : ℤ) • (A.submatrix π id) s)) r c =
                  -∑ s : Fin (k + 1), A (π s) c := by
                rw [Matrix.updateRow_self, Finset.sum_apply]; simp [Finset.sum_neg_distrib]
              rw [h1, h2, Equiv.sum_comp π fun s ↦ A s c]
            · have her : e r = (π r).castSucc :=
                Fin.ext (by change (e r).1 = (g r).1; simp [g, hr])
              rw [Matrix.updateRow_ne hr]; simp [M_Z, her]
          rw [hsub_eq, Matrix.det_updateRow_sum, Matrix.det_permute, smul_eq_mul]
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
        · have h_lt (r : Fin (k + 1)) : (e r).1 < k + 1 :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (e r).isLt)
              fun hv ↦ hlast ⟨r, Fin.ext (by simpa using hv)⟩
          let g : Fin (k + 1) → Fin (k + 1) := fun r ↦ ⟨(e r).1, h_lt r⟩
          have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦
            e.injective (Fin.ext (by simpa [g] using congrArg Fin.val heq))
          let π := Equiv.ofBijective g ⟨hg_inj, Finite.surjective_of_injective hg_inj⟩
          have hsub_eq : M_Z.submatrix e id = A.submatrix π id := by
            ext r c; have her : e r = (π r).castSucc := Fin.ext rfl; simp [M_Z, her]
          rw [hsub_eq, Matrix.det_permute]
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
      have himg_eq :=
        normalizedRayGensReal_mul_right (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) hdet
      rw [Matrix.one_mul] at himg_eq
      have hrays (j : Fin (k + 1)) : ∃ r ∈ A.normalizedRayGensReal,
          A_R *ᵥ r = (A.det.natAbs : ℝ) • Pi.single j (1 : ℝ) := by
        have hmem : (A.det.natAbs : ℝ) • Pi.single j (1 : ℝ) ∈ (A.det.natAbs : ℝ) •
            (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ).normalizedRayGensReal :=
          ⟨Pi.single j 1, single_mem_normalizedRayGensReal_one j, rfl⟩
        rw [← himg_eq] at hmem; obtain ⟨r, hr, hreq⟩ := hmem
        exact ⟨r, hr, by simpa [A_R, Matrix.mulVecLin_apply] using hreq⟩
      let ray : Fin (k + 1) → Fin (k + 1) → ℝ := fun j ↦ (hrays j).choose
      have hray_eq (j : Fin (k + 1)) :
          A_R *ᵥ ray j = (A.det.natAbs : ℝ) • Pi.single j (1 : ℝ) := (hrays j).choose_spec.2
      rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
      have hsum_le_det : ∑ i : Fin (k + 1), (A_R *ᵥ h) i ≤ (A.det.natAbs : ℝ) := by
        have hw := hWeak aQ ha_dual h hh
        have hminor_le : ((Matrix.of (Fin.snoc (A.map (Int.cast : ℤ → ℚ)) aQ)).maxFullColMinor :
            ℝ) ≤ (A.det.natAbs : ℝ) := by
          rw [hM_Q, ← Matrix.maxFullColMinor_map_ratCast,
            show (M_Z.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
              M_Z.map (Int.cast : ℤ → ℝ) by ext; simp, Matrix.maxFullColMinor_map_intCast]
          have hleZ : M_Z.maxFullColMinor ≤ (A.det.natAbs : ℤ) := by
            simpa [Int.natCast_natAbs] using hmax_le
          simpa using (by exact_mod_cast hleZ :
            (M_Z.maxFullColMinor : ℝ) ≤ ((A.det.natAbs : ℤ) : ℝ))
        linarith [hdot_sum h]
      let D : ℝ := (A.det.natAbs : ℝ)
      have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hdet)
      have hAh_nn : ∀ j : Fin (k + 1), 0 ≤ (A_R *ᵥ h) j := Matrix.mem_nonnegCone_iff.mp
        (Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)).2.1
      let w : Option (Fin (k + 1)) → ℝ
        | none => 1 - (∑ j, (A_R *ᵥ h) j) / D | some j => (A_R *ᵥ h) j / D
      let z : Option (Fin (k + 1)) → Fin (k + 1) → ℝ | none => 0 | some j => ray j
      have hw_nn : ∀ o, 0 ≤ w o := by
        rintro (_ | j)
        · have hdiv : (∑ j, (A_R *ᵥ h) j) / D ≤ 1 := (div_le_one hD_pos).mpr hsum_le_det
          dsimp [w]; linarith
        · exact div_nonneg (hAh_nn j) hD_pos.le
      have hw_sum : ∑ o : Option (Fin (k + 1)), w o = 1 := by
        rw [Fintype.sum_option]; dsimp [w]; rw [← Finset.sum_div]; ring
      have hcomb_eq : ∑ o : Option (Fin (k + 1)), w o • z o = h := by
        apply Matrix.mulVec_injective_of_det_ne_zero hA_R
        rw [Matrix.mulVec_sum, Fintype.sum_option]
        simp only [w, z, Matrix.mulVec_smul, Matrix.mulVec_zero, smul_zero, zero_add, hray_eq]
        ext i; rw [Finset.sum_apply]
        have hterm (j : Fin (k + 1)) :
            (((A_R *ᵥ h) j / D) • (D • Pi.single j (1 : ℝ))) i =
              if j = i then (A_R *ᵥ h) i else 0 := by
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          by_cases hj : j = i
          · subst hj; simp [div_mul_cancel₀ _ hD_pos.ne']
          · simp [hj, Ne.symm hj]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun hmem ↦ (hmem (Finset.mem_univ i)).elim]
      rw [← hcomb_eq]
      refine (convex_convexHull ℝ _).sum_mem (fun o _ ↦ hw_nn o) hw_sum fun o _ ↦
        subset_convexHull ℝ _ ?_
      cases o with
      | none => exact Set.mem_insert 0 _
      | some j => exact Set.mem_insert_of_mem 0 (hrays j).choose_spec.1

end SimplicialEquiv

/-! ### Theorem 1.1, Part 1: Strong Hilbert Basis Conjecture for `m ≤ n + 1` -/

section FewRowsSHC

private lemma minorGcd_natAbs_submatrix_equiv' {a b c : ℕ} (σ : Fin a ≃ Fin b)
    (M : Matrix (Fin b) (Fin c) ℤ) :
    (M.submatrix σ id).minorGcd.natAbs = M.minorGcd.natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]; intro f
    have hsub : M.submatrix id f =
        ((M.submatrix σ id).submatrix id (σ.toEmbedding.trans f)).submatrix σ.symm σ.symm := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact Int.natAbs_dvd.mpr (Matrix.minorGcd_dvd (M.submatrix σ id) _)
  · rw [← Int.ofNat_dvd_left, Matrix.dvd_minorGcd_iff]; intro f'
    have hsub : (M.submatrix σ id).submatrix id f' =
        (M.submatrix id (σ.symm.toEmbedding.trans f')).submatrix σ σ := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact Int.natAbs_dvd.mpr (Matrix.minorGcd_dvd M _)

private lemma exists_mulVec_eq_of_dotProduct_rowCofactorVec_eq_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin n) ℤ} (hgcd : A.colMinorGcd = 1)
    {y : Fin (n + 1) → ℤ} (hy : rowCofactorVec Aᵀ ⬝ᵥ y = 0) :
    ∃ x : Fin n → ℤ, A *ᵥ x = y := by
  have hAT_gcd : Aᵀ.minorGcd = 1 := by
    have hdvd : Aᵀ.minorGcd.natAbs ∣ A.colMinorGcd := by
      rw [Matrix.dvd_colMinorGcd_iff]; intro e; rw [← Matrix.det_transpose]
      exact Int.natAbs_dvd.mpr (Matrix.minorGcd_dvd Aᵀ e)
    rw [hgcd, Nat.dvd_one] at hdvd
    rw [← Int.natAbs_of_nonneg (Matrix.minorGcd_nonneg Aᵀ), hdvd]; rfl
  obtain ⟨r, hrn, -, U, V, d, hd_pos, -, hSNF⟩ := Matrix.exists_rect_smith_normal_form Aᵀ
  obtain rfl : r = n := le_antisymm hrn (not_lt.mp fun hrlt ↦ by
    have h0 : Aᵀ.minorGcd = 0 := by
      rw [← Matrix.minorGcd_unit_mul_unit U Aᵀ V, hSNF, Matrix.minorGcd_rectDiagonal_of_lt hrlt d]
    rw [hAT_gcd] at h0; cases h0)
  have hprod : ∏ i : Fin r, d i = 1 := by
    rw [← Matrix.minorGcd_eq_prod_of_rect_smith_normal_form (Nat.le_succ r)
      (fun i ↦ (hd_pos i).le) hSNF, hAT_gcd]
  have hd_one (i : Fin r) : d i = 1 := by
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, d j := by
      refine Finset.induction_on (Finset.univ.erase i) (by simp) fun j s hjs ih ↦ ?_
      rw [Finset.prod_insert hjs]
      have hdj : 1 ≤ d j := hd_pos j
      nlinarith
    have hsplit := (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
    have hdi := hd_pos i; have : d i ≤ 1 := by nlinarith
    omega
  let U_M : Matrix (Fin r) (Fin r) ℤ := U
  let V_M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := V
  let Vinv_M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := ↑V⁻¹
  have hVVinv : V_M * Vinv_M = 1 := by simp [V_M, Vinv_M]
  let w : Fin (r + 1) → ℤ := rowCofactorVec Aᵀ
  let w' : Fin (r + 1) → ℤ := Vinv_M *ᵥ w
  have hw'_rect : Matrix.rectDiagonal r (r + 1) d *ᵥ w' = 0 := by
    rw [← hSNF]
    calc (U_M * Aᵀ * V_M) *ᵥ (Vinv_M *ᵥ w)
        = U_M *ᵥ (Aᵀ *ᵥ ((V_M * Vinv_M) *ᵥ w)) := by simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by
          rw [hVVinv, Matrix.one_mulVec, mulVec_rowCofactorVec_eq_zero Aᵀ, Matrix.mulVec_zero]
  have hw'_cast (i : Fin r) : w' i.castSucc = 0 := by
    have hi := congrFun hw'_rect i
    rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left (by simp [i.isLt]), hd_one, one_mul] at hi
    exact hi
  have hw_eq : V_M *ᵥ w' = w := by
    dsimp [w']; rw [Matrix.mulVec_mulVec, hVVinv, Matrix.one_mulVec]
  have hw_gcd : Matrix.intVecGcd w = 1 := by
    rw [intVecGcd_rowCofactorVec_eq_minorGcd Aᵀ, hAT_gcd]; rfl
  have hw'_gcd : Matrix.intVecGcd w' = 1 := by
    have hdvd : Matrix.intVecGcd w' ∣ Matrix.intVecGcd w :=
      Matrix.dvd_intVecGcd_iff.mpr fun j ↦ by
        rw [← hw_eq]; exact Matrix.intVecGcd_dvd_mulVec_apply V_M w' j
    rw [hw_gcd] at hdvd; exact Nat.dvd_one.mp hdvd
  have hw'_last_ne : w' (Fin.last r) ≠ 0 := Int.natAbs_ne_zero.mp <| by
    have h1 : (w' (Fin.last r)).natAbs ∣ Matrix.intVecGcd w' :=
      Matrix.dvd_intVecGcd_iff.mpr (Fin.lastCases (by simp) fun i ↦ by simp [hw'_cast i])
    rw [hw'_gcd] at h1
    have h2 : 1 ∣ (w' (Fin.last r)).natAbs := by
      have hdvd := Int.ofNat_dvd_left.mp (Matrix.intVecGcd_dvd w' (Fin.last r))
      rwa [hw'_gcd] at hdvd
    have habs : (w' (Fin.last r)).natAbs = 1 := Nat.dvd_antisymm h1 h2
    omega
  let y' : Fin (r + 1) → ℤ := V_Mᵀ *ᵥ y
  have hy'_last : y' (Fin.last r) = 0 := by
    have hdot0 : w' ⬝ᵥ y' = 0 := by
      dsimp [y']; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw_eq]; exact hy
    rw [dotProduct, Fin.sum_univ_castSucc] at hdot0
    have hsum0 : ∑ i : Fin r, w' i.castSucc * y' i.castSucc = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hw'_cast i]
    rw [hsum0, zero_add] at hdot0; exact (mul_eq_zero.mp hdot0).resolve_left hw'_last_ne
  let x' : Fin r → ℤ := fun i ↦ y' i.castSucc
  have hx'_rect : (Matrix.rectDiagonal r (r + 1) d)ᵀ *ᵥ x' = y' := by
    rw [Matrix.rectDiagonal_transpose]; ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_right (fun h ↦ by simp at h), hy'_last]
    · rw [Matrix.rectDiagonal_mulVec_apply, dite_eq_left (by simp [i.isLt]), hd_one, one_mul]; rfl
  refine ⟨U_Mᵀ *ᵥ x', ?_⟩
  have hVx : V_Mᵀ *ᵥ (A *ᵥ (U_Mᵀ *ᵥ x')) = V_Mᵀ *ᵥ y := by
    have hSNFT : V_Mᵀ * A * U_Mᵀ = (Matrix.rectDiagonal r (r + 1) d)ᵀ := by
      have := congrArg Matrix.transpose hSNF
      simpa [U_M, V_M, Matrix.transpose_mul, Matrix.mul_assoc] using this
    calc V_Mᵀ *ᵥ (A *ᵥ (U_Mᵀ *ᵥ x'))
        = (V_Mᵀ * A * U_Mᵀ) *ᵥ x' := by simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = y' := by rw [hSNFT, hx'_rect]
  have hVt : Vinv_Mᵀ * V_Mᵀ = 1 := by rw [← Matrix.transpose_mul, hVVinv, Matrix.transpose_one]
  calc A *ᵥ (U_Mᵀ *ᵥ x')
      = (Vinv_Mᵀ * V_Mᵀ) *ᵥ (A *ᵥ (U_Mᵀ *ᵥ x')) := by rw [hVt, Matrix.one_mulVec]
    _ = Vinv_Mᵀ *ᵥ (V_Mᵀ *ᵥ (A *ᵥ (U_Mᵀ *ᵥ x'))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Vinv_Mᵀ *ᵥ (V_Mᵀ *ᵥ y) := by rw [hVx]
    _ = (Vinv_Mᵀ * V_Mᵀ) *ᵥ y := by simp only [Matrix.mulVec_mulVec]
    _ = y := by rw [hVt, Matrix.one_mulVec]

/-- **Theorem 1.1, Part 1**:
the Strong Hilbert Basis Conjecture holds whenever `m ≤ n + 1`. -/
theorem coneSatisfiesSHC_of_card_le_add_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hmn : m ≤ n + 1) (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Optimization.ConeSatisfiesSHC A := by
  have hle : n ≤ m := by
    have := Matrix.rank_le_height (A.map (Int.cast : ℤ → ℝ)); rwa [hr] at this
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · have hdetR : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := fun h0 ↦ by
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hv0 ((mulVecLin_injective_of_rank_eq hr) (by simpa [Matrix.mulVec_zero] using hAv))
    have hdet : A.det ≠ 0 := fun h0 ↦ hdetR (by
      rw [show A.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix A from rfl,
        ← RingHom.map_det, h0, map_zero])
    exact coneSatisfiesSHC_simplicial hdet
  obtain rfl : m = n + 1 := by omega
  suffices hred : ∀ {A' : Matrix (Fin (n + 1)) (Fin n) ℤ},
      (A'.map (Int.cast : ℤ → ℝ)).rank = n → A'.colMinorGcd = 1 →
        Optimization.ConeSatisfiesSHC A' by
    obtain ⟨A', B, hgcd, hB, hrA', rfl⟩ := exists_colMinorGcd_eq_one_factorization hr
    exact coneSatisfiesSHC_mul_right hB hrA' (hred hrA' hgcd)
  intro A' hr' hgcd
  cases n with
  | zero =>
    rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
    exact False.elim ((Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)).1 (Subsingleton.elim h 0))
  | succ k =>
    let A_R := A'.map (Int.cast : ℤ → ℝ)
    have hinj : Function.Injective A_R.mulVecLin := mulVecLin_injective_of_rank_eq hr'
    let w : Fin (k + 2) → ℤ := rowCofactorVec A'ᵀ
    have hA_R_cast (v : Fin (k + 1) → ℤ) :
        A_R *ᵥ (fun t ↦ (v t : ℝ)) = fun l ↦ ((A' *ᵥ v) l : ℝ) := by
      ext l; simp [A_R, Matrix.mulVec, dotProduct]
    have hw_mul (x : Fin (k + 1) → ℤ) : w ⬝ᵥ (A' *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        mulVec_rowCofactorVec_eq_zero A'ᵀ, zero_dotProduct]
    have hw_mulR (v : Fin (k + 1) → ℝ) : (fun l ↦ (w l : ℝ)) ⬝ᵥ (A_R *ᵥ v) = 0 := by
      have hAT : A_Rᵀ *ᵥ (fun l ↦ (w l : ℝ)) = 0 := by
        ext t
        have ht : (A_Rᵀ *ᵥ fun l ↦ (w l : ℝ)) t = (((A'ᵀ *ᵥ w) t : ℤ) : ℝ) := by
          simp [A_R, Matrix.mulVec, dotProduct]
        rw [ht, mulVec_rowCofactorVec_eq_zero A'ᵀ]; simp
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, zero_dotProduct]
    have hcirc : ∀ c ∈ Optimization.diophantineCircuitSet w,
        c ∈ A_R.mulVecLin '' convexHull ℝ (insert 0 A'.normalizedRayGensReal) := by
      intro c hc
      rcases Optimization.mem_diophantineCircuitSet_iff.mp hc with
          ⟨z, hwz, rfl⟩ | ⟨i, j, hwi, hwj, rfl⟩
      · let cZ : Fin (k + 2) → ℤ := Pi.single z 1
        have hwc : w ⬝ᵥ cZ = 0 := by simp [dotProduct, cZ, Pi.single_apply, hwz]
        obtain ⟨u, hu⟩ := exists_mulVec_eq_of_dotProduct_rowCofactorVec_eq_zero hgcd hwc
        have hu_prim : Matrix.IsPrimitiveIntVec u := by
          rw [Matrix.isPrimitiveIntVec_iff]
          exact Nat.dvd_one.mp (Int.ofNat_dvd_left.mp (by
            simpa [hu, cZ] using Matrix.intVecGcd_dvd_mulVec_apply A' u z))
        let uR : Fin (k + 1) → ℝ := fun t ↦ (u t : ℝ)
        have hAuR : A_R *ᵥ uR = Pi.single z (1 : ℝ) := by
          rw [hA_R_cast, hu]; ext l; by_cases hl : l = z <;> simp [cZ, hl]
        have hu_C : uR ∈ A_R.nonnegPointedCone := by
          rw [Matrix.mem_nonnegPointedCone_iff, hAuR]; intro l; by_cases hl : l = z <;> simp [hl]
        have hu_ne : uR ≠ 0 := fun h0 ↦ by
          have := congrFun hAuR z; simp [h0, Matrix.mulVec_zero] at this
        have hu_ext := isExtremalRayGen_of_zero_rows hu_C hu_ne fun v hv_nn hv0 ↦
          PointedCone.mem_hull_singleton.mpr ⟨(A_R *ᵥ v) z, hv_nn z, hinj <| by
            rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, hAuR]
            ext l; by_cases hl : l = z
            · subst hl; simp
            · have hl0 := hv0 l (by rw [hAuR]; simp [hl])
              simp [hl, hl0]⟩
        have hu_ray : u ∈ A'.primitiveRayGens :=
          Matrix.mem_primitiveRayGens_iff.mpr ⟨hu_prim, hu_ext⟩
        let s : ℕ := A'.rayScaleFactor u
        have hs_pos : (0 : ℝ) < s :=
          Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hu_ray)
        let s_uR : Fin (k + 1) → ℝ := fun t ↦ (((s : ℤ) • u) t : ℝ)
        have hs_uR_mem : s_uR ∈ A'.normalizedRayGensReal :=
          Matrix.mem_normalizedRayGensReal_iff.mpr
            ⟨_, Matrix.mem_normalizedRayGens_iff.mpr ⟨u, hu_ray, rfl⟩, rfl⟩
        have hs_inv_le : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
          exact_mod_cast Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hu_ray)
        let wt : Fin 2 → ℝ := ![1 - (s : ℝ)⁻¹, (s : ℝ)⁻¹]
        let pt : Fin 2 → Fin (k + 1) → ℝ := ![0, s_uR]
        have hcomb : ∑ q : Fin 2, wt q • pt q = uR := by
          ext t; simp [wt, pt, s_uR, uR, Fin.sum_univ_two]; field_simp [hs_pos.ne']
        have huR_hull : uR ∈
            convexHull ℝ (insert (0 : Fin (k + 1) → ℝ) A'.normalizedRayGensReal) :=
          hcomb ▸ (convex_convexHull ℝ _).sum_mem
            (fun q _ ↦ by
              fin_cases q <;> dsimp [wt]
              · exact sub_nonneg.mpr hs_inv_le
              · exact inv_nonneg.mpr hs_pos.le)
            (by simp [wt]) fun q _ ↦ subset_convexHull ℝ _ (by
              fin_cases q <;> [exact Set.mem_insert 0 _; exact Set.mem_insert_of_mem 0 hs_uR_mem])
        exact ⟨uR, huR_hull, by simpa [Matrix.mulVecLin_apply] using hAuR⟩
      · have hij : i ≠ j := by rintro rfl; omega
        let cZ : Fin (k + 2) → ℤ := (-w j) • Pi.single i 1 + (w i) • Pi.single j 1
        have hwc : w ⬝ᵥ cZ = 0 := by
          simp only [dotProduct, cZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        obtain ⟨u₀, hu₀⟩ := exists_mulVec_eq_of_dotProduct_rowCofactorVec_eq_zero hgcd hwc
        have hu₀_i : (A' *ᵥ u₀) i = -w j := by simp [hu₀, cZ, hij.symm]
        have hu₀_j : (A' *ᵥ u₀) j = w i := by simp [hu₀, cZ, hij]
        have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
          rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hu₀_i; omega
        let g : ℕ := Matrix.intVecGcd u₀
        have hg_pos : 0 < g := Matrix.intVecGcd_pos_iff.mpr hu₀_ne
        obtain ⟨hu_prim, hu_mul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hu₀_ne
        let u : Fin (k + 1) → ℤ := fun t ↦ u₀ t / (g : ℤ)
        have hAu_other (l : Fin (k + 2)) (hli : l ≠ i) (hlj : l ≠ j) : (A' *ᵥ u) l = 0 := by
          have hl := congrFun (congrArg (A' *ᵥ ·) hu_mul) l
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hu₀] at hl
          simp only [cZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hli,
            Pi.single_eq_of_ne hlj, mul_zero, add_zero] at hl
          exact (mul_eq_zero.mp hl).resolve_left (by exact_mod_cast hg_pos.ne')
        have hAu_pos (l : Fin (k + 2)) (hl_pos : 0 < (A' *ᵥ u₀) l) : 0 < (A' *ᵥ u) l := by
          have hl := congrFun (congrArg (A' *ᵥ ·) hu_mul) l
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hl
          have hgZ : (0 : ℤ) < g := by exact_mod_cast hg_pos
          nlinarith
        have hAu_i : 0 < (A' *ᵥ u) i := hAu_pos i (by omega)
        have hAu_j : 0 < (A' *ᵥ u) j := hAu_pos j (by omega)
        let uR : Fin (k + 1) → ℝ := fun t ↦ (u t : ℝ)
        have hAuR_other (l : Fin (k + 2)) (hli : l ≠ i) (hlj : l ≠ j) : (A_R *ᵥ uR) l = 0 := by
          rw [hA_R_cast]; dsimp only; rw [hAu_other l hli hlj, Int.cast_zero]
        have hAuR_i : 0 < (A_R *ᵥ uR) i := by rw [hA_R_cast]; exact Int.cast_pos.mpr hAu_i
        have hAuR_j : 0 < (A_R *ᵥ uR) j := by rw [hA_R_cast]; exact Int.cast_pos.mpr hAu_j
        have hu_C : uR ∈ A_R.nonnegPointedCone := Matrix.mem_nonnegPointedCone_iff.mpr fun l ↦ by
          by_cases hli : l = i
          · subst hli; exact hAuR_i.le
          · by_cases hlj : l = j
            · subst hlj; exact hAuR_j.le
            · exact (hAuR_other l hli hlj).ge
        have hu_ne : uR ≠ 0 := fun h0 ↦ by
          rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hAuR_i; linarith
        have hw_pair (v : Fin (k + 1) → ℝ) (hv_o : ∀ l, l ≠ i → l ≠ j → (A_R *ᵥ v) l = 0) :
            (w i : ℝ) * (A_R *ᵥ v) i + (w j : ℝ) * (A_R *ᵥ v) j = 0 := by
          rw [← hw_mulR v, dotProduct]
          exact (Finset.sum_eq_add (f := fun l ↦ (w l : ℝ) * (A_R *ᵥ v) l) i j hij
            (fun l _ hl ↦ mul_eq_zero.mpr (Or.inr (hv_o l hl.1 hl.2)))
            (fun h ↦ (h (Finset.mem_univ i)).elim)
            (fun h ↦ (h (Finset.mem_univ j)).elim)).symm
        have hu_ext := isExtremalRayGen_of_zero_rows hu_C hu_ne fun v hv_nn hv0 ↦ by
          have hv_o (l : Fin (k + 2)) (hli : l ≠ i) (hlj : l ≠ j) : (A_R *ᵥ v) l = 0 :=
            hv0 l (hAuR_other l hli hlj)
          have hwij := hw_pair v hv_o; have hwui := hw_pair uR hAuR_other
          have hwjR : (w j : ℝ) ≠ 0 := by exact_mod_cast hwj.ne
          let s : ℝ := (A_R *ᵥ v) i / (A_R *ᵥ uR) i
          refine PointedCone.mem_hull_singleton.mpr
            ⟨s, div_nonneg (hv_nn i) hAuR_i.le, hinj <| (funext fun l ↦ ?_).symm⟩
          rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul]
          by_cases hli : l = i
          · subst hli; dsimp [s]; field_simp [hAuR_i.ne']
          · by_cases hlj : l = j
            · rw [hlj]; apply mul_left_cancel₀ hwjR
              calc (w j : ℝ) * (A_R *ᵥ v) j = -((w i : ℝ) * (A_R *ᵥ v) i) := by linarith
                _ = s * (-((w i : ℝ) * (A_R *ᵥ uR) i)) := by dsimp [s]; field_simp [hAuR_i.ne']
                _ = s * ((w j : ℝ) * (A_R *ᵥ uR) j) := by rw [neg_eq_of_add_eq_zero_right hwui]
                _ = (w j : ℝ) * (s * (A_R *ᵥ uR) j) := by ring
            · rw [hv_o l hli hlj, hAuR_other l hli hlj, mul_zero]
        have hu_ray : u ∈ A'.primitiveRayGens :=
          Matrix.mem_primitiveRayGens_iff.mpr ⟨hu_prim, hu_ext⟩
        obtain ⟨hs_pos, e, he_zero, he_eq⟩ :=
          Matrix.exists_active_submatrix_eq_rayScaleFactor hu_ray
        let σ : Fin k ≃ Fin (Fintype.card (Fin (k + 1)) - 1) := finCongr (by simp)
        let e' : Fin k ↪ Fin (k + 2) := σ.toEmbedding.trans e
        have he'_zero : (A'.submatrix e' id) *ᵥ u = 0 := funext fun t ↦ congrFun he_zero (σ t)
        have he'_gcd : (A'.submatrix e' id).minorGcd.natAbs = A'.rayScaleFactor u := by
          simpa [e', he_eq] using minorGcd_natAbs_submatrix_equiv' σ (A'.submatrix e id)
        have hnot (l : Fin (k + 2)) (hl : 0 < (A' *ᵥ u) l) : l ∉ Set.range e' := fun ⟨t, ht⟩ ↦ by
          have h0 : (A' *ᵥ u) (e' t) = 0 := congrFun he'_zero t
          rw [ht] at h0; omega
        have hi_not := hnot i hAu_i; have hj_not := hnot j hAu_j
        let e_i : Fin (k + 1) ↪ Fin (k + 2) :=
          ⟨Fin.snoc (fun t ↦ e' t) i, fun a b hab ↦ by
            rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
              rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
            · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (e'.injective hab)
            · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact False.elim (hi_not ⟨a', hab⟩)
            · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact False.elim (hi_not ⟨b', hab.symm⟩)
            · rfl⟩
        have he_i_ne_j (t : Fin (k + 1)) : e_i t ≠ j := by
          refine Fin.lastCases ?_ (fun t' ↦ ?_) t
          · rw [show e_i (Fin.last k) = i from
              Fin.snoc_last (α := fun _ ↦ Fin (k + 2)) i e']; exact hij
          · rw [show e_i t'.castSucc = e' t' from
              Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 2)) i e' t']
            exact fun h ↦ hj_not ⟨t', h⟩
        let gπ := fun t ↦ (Fin.exists_succAbove_eq (he_i_ne_j t)).choose
        have hgπ (t) : j.succAbove (gπ t) = e_i t :=
          (Fin.exists_succAbove_eq (he_i_ne_j t)).choose_spec
        let π := Equiv.ofBijective gπ ⟨fun a b h ↦ e_i.injective (by rw [← hgπ a, ← hgπ b, h]),
          Finite.surjective_of_injective fun a b h ↦ e_i.injective (by rw [← hgπ a, ← hgπ b, h])⟩
        have hsub_ei : A'.submatrix e_i id = (A'.submatrix j.succAboveEmb id).submatrix π id := by
          ext t c; exact congrArg (fun r ↦ A' r c) (hgπ t).symm
        have hdet_ei : |(A'.submatrix e_i id).det| = -w j := by
          have hdet_j : |(A'.submatrix j.succAbove id).det| = |w j| := by
            rw [← Matrix.det_transpose]
            have hwj_eq : w j = (-1 : ℤ) ^ (k + 1 + j.1) *
                (A'ᵀ.submatrix id j.succAboveEmb).det := rowCofactorVec_apply A'ᵀ j
            rw [hwj_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; rfl
          rw [hsub_ei, Matrix.det_permute]
          have hdet_abs : |(A'.submatrix j.succAbove id).det| = -w j := by
            rw [hdet_j, abs_of_neg hwj]
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
            simpa [h] using hdet_abs
        obtain ⟨ε, hε, hvc⟩ := rowCofactorVec_eq_sign_smul (A'.submatrix e' id) hu_prim
          he'_zero (he'_gcd.symm ▸ hs_pos)
        rw [he'_gcd] at hvc
        have hdot_ei :
            A' i ⬝ᵥ rowCofactorVec (A'.submatrix e' id) = (A'.submatrix e_i id).det := by
          rw [dotProduct_rowCofactorVec]; congr 1; ext r c
          refine Fin.lastCases ?_ (fun t ↦ ?_) r
          · have hL := congrFun
              (Fin.snoc_last (α := fun _ ↦ Fin (k + 1) → ℤ) (A' i) (A'.submatrix e' id)) c
            have hR : (A'.submatrix e_i id) (Fin.last k) c = A' i c :=
              congrArg (fun r ↦ A' r c) (Fin.snoc_last (α := fun _ ↦ Fin (k + 2)) i e')
            exact hL.trans hR.symm
          · have hL := congrFun
              (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 1) → ℤ) (A' i) (A'.submatrix e' id) t) c
            have hR : (A'.submatrix e_i id) t.castSucc c = (A'.submatrix e' id) t c :=
              congrArg (fun r ↦ A' r c) (Fin.snoc_castSucc (α := fun _ ↦ Fin (k + 2)) i e' t)
            exact hL.trans hR.symm
        have hs_eq_g : A'.rayScaleFactor u = g := by
          have h1 : (A'.rayScaleFactor u : ℤ) * (A' *ᵥ u) i = -w j := by
            rw [← hdet_ei, ← hdot_ei, hvc, dotProduct_smul, dotProduct_smul]
            have hAi : A' i ⬝ᵥ u = (A' *ᵥ u) i := rfl
            rw [hAi, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
              (by rcases hε with rfl | rfl <;> rfl : |ε| = 1), one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hAu_i]
          have h2 : (g : ℤ) * (A' *ᵥ u) i = -w j := by
            have hl := congrFun (congrArg (A' *ᵥ ·) hu_mul) i
            rwa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hu₀_i] at hl
          exact Int.ofNat.inj (mul_right_cancel₀ hAu_i.ne' (h1.trans h2.symm))
        have hu₀_norm : u₀ ∈ A'.normalizedRayGens :=
          Matrix.mem_normalizedRayGens_iff.mpr ⟨u, hu_ray, by rw [hs_eq_g]; exact hu_mul⟩
        refine ⟨fun t ↦ (u₀ t : ℝ), subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
          (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u₀, hu₀_norm, rfl⟩)), ?_⟩
        rw [Matrix.mulVecLin_apply, hA_R_cast, hu₀]
        ext l; rcases eq_or_ne l i with rfl | hli <;> rcases eq_or_ne l j with rfl | hlj
        · exact False.elim (hij rfl)
        · simp [cZ, hij]
        · simp [cZ, hij.symm]
        · simp [cZ, hli, hlj]
    rw [Optimization.coneSatisfiesSHC_iff]; intro h hh
    obtain ⟨hh0, hhC, hhΛ, hh_irr⟩ := Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)
    obtain ⟨hZ, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hhΛ
    let hR := Pi.intCastAddMonoidHom (Fin (k + 1)) hZ
    have hAh_nn (l : Fin (k + 2)) : 0 ≤ (A' *ᵥ hZ) l := Int.cast_nonneg_iff.mp <| by
      have hl : (0 : ℝ) ≤ (A_R *ᵥ fun t ↦ (hZ t : ℝ)) l := (Matrix.mem_nonnegCone_iff.mp hhC) l
      rwa [hA_R_cast] at hl
    let y : Fin (k + 2) → ℕ := fun l ↦ ((A' *ᵥ hZ) l).toNat
    have hy_coe (l : Fin (k + 2)) : (y l : ℤ) = (A' *ᵥ hZ) l := Int.toNat_of_nonneg (hAh_nn l)
    have hy_min : Optimization.IsMinimalDiophantineSol w y := by
      rw [Optimization.isMinimalDiophantineSol_iff]; refine ⟨?_, ?_, ?_⟩
      · intro hy0; apply hh0; apply hinj; rw [map_zero]; ext l; rw [Matrix.mulVecLin_apply]
        have hyl : (A' *ᵥ hZ) l = 0 := by simpa [hy0] using (hy_coe l).symm
        change (A_R *ᵥ fun t ↦ (hZ t : ℝ)) l = 0
        rw [hA_R_cast]; dsimp only; rw [hyl, Int.cast_zero]
      · rw [Optimization.isDiophantineSol_iff]
        exact (Finset.sum_congr rfl fun l _ ↦ by rw [hy_coe l]).trans (hw_mul hZ)
      · intro z₁ z₂ hz₁ hz₂ hsum
        obtain ⟨x₁, hx₁⟩ := exists_mulVec_eq_of_dotProduct_rowCofactorVec_eq_zero hgcd
          (Optimization.isDiophantineSol_iff.mp hz₁)
        obtain ⟨x₂, hx₂⟩ := exists_mulVec_eq_of_dotProduct_rowCofactorVec_eq_zero hgcd
          (Optimization.isDiophantineSol_iff.mp hz₂)
        have hC (x : Fin (k + 1) → ℤ) (z : Fin (k + 2) → ℕ) (hx : A' *ᵥ x = fun l ↦ (z l : ℤ)) :
            (fun t ↦ (x t : ℝ)) ∈ A_R.nonnegCone := Matrix.mem_nonnegCone_iff.mpr fun l ↦ by
          rw [hA_R_cast, hx]; exact Nat.cast_nonneg _
        have hsumR : hR = (fun t ↦ (x₁ t : ℝ)) + (fun t ↦ (x₂ t : ℝ)) := hinj <| by
          rw [map_add, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
            show hR = fun t ↦ (hZ t : ℝ) from rfl, hA_R_cast, hA_R_cast, hA_R_cast, hx₁, hx₂]
          ext l; simp only [Pi.add_apply, Int.cast_natCast, ← hy_coe l]
          exact_mod_cast congrFun hsum l
        have hzero (x : Fin (k + 1) → ℤ) (z : Fin (k + 2) → ℕ) (hx : A' *ᵥ x = fun l ↦ (z l : ℤ))
            (h0 : (fun t ↦ (x t : ℝ)) = 0) : z = 0 := funext fun l ↦
          Nat.cast_injective (R := ℝ) <| by
            have := congrFun (hA_R_cast x) l; rw [h0, Matrix.mulVec_zero, hx] at this
            simpa using this.symm
        rcases hh_irr _ _ (hC x₁ z₁ hx₁) (Optimization.mem_intLatticeReal_iff.mpr ⟨x₁, rfl⟩)
            (hC x₂ z₂ hx₂) (Optimization.mem_intLatticeReal_iff.mpr ⟨x₂, rfl⟩) hsumR with h0 | h0
        · exact Or.inl (hzero x₁ z₁ hx₁ h0)
        · exact Or.inr (hzero x₂ z₂ hx₂ h0)
    have hy_hull := Optimization.mem_convexHull_insert_zero_diophantineCircuitSet hy_min
    have hmem_img : (fun l ↦ (y l : ℝ)) ∈
        A_R.mulVecLin '' convexHull ℝ (insert 0 A'.normalizedRayGensReal) := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_image A_R.mulVecLin) hy_hull
      rintro c (rfl | hc)
      · exact ⟨0, subset_convexHull ℝ _ (Set.mem_insert 0 _), map_zero _⟩
      · exact hcirc c hc
    have hyR_eq : (fun l ↦ (y l : ℝ)) = A_R.mulVecLin hR := by
      ext l; rw [Matrix.mulVecLin_apply]
      change (y l : ℝ) = (A_R *ᵥ fun t ↦ (hZ t : ℝ)) l
      rw [hA_R_cast]; dsimp only; rw [← hy_coe l, Int.cast_natCast]
    rw [hyR_eq] at hmem_img; obtain ⟨v, hv, hv_eq⟩ := hmem_img; rwa [hinj hv_eq] at hv

end FewRowsSHC

/-! ### Appendix A.1: Necessity of maximal normalization scaling -/

section AppendixExample

/-- The `6 × 4` integer constraint matrix of Appendix A.1. -/
def appendixScalingExampleMatrix : Matrix (Fin 6) (Fin 4) ℤ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 8, 4, 11],
    ![1, 4, 3, 6], ![-1, -7, -3, -10], ![-1, -7, -2, -9]]

/-- Definitional unfolding of `appendixScalingExampleMatrix`. -/
lemma appendixScalingExampleMatrix_def : appendixScalingExampleMatrix =
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 8, 4, 11],
      ![1, 4, 3, 6], ![-1, -7, -3, -10], ![-1, -7, -2, -9]] := by rfl

/-- The primitive extreme-ray generator `(7, 0, 1, -1)` whose normalized scaling is `2`. -/
def appendixScalingExampleRay : Fin 4 → ℤ := ![7, 0, 1, -1]

/-- Definitional unfolding of `appendixScalingExampleRay`. -/
lemma appendixScalingExampleRay_def : appendixScalingExampleRay = ![7, 0, 1, -1] := by rfl

/-- The normalized extreme-ray generator `r¹ = (14, 0, 2, -2) = 2 • (7, 0, 1, -1)`. -/
def appendixScalingExampleNormRay : Fin 4 → ℤ := ![14, 0, 2, -2]

/-- Definitional unfolding of `appendixScalingExampleNormRay`. -/
lemma appendixScalingExampleNormRay_def :
    appendixScalingExampleNormRay = ![14, 0, 2, -2] := by rfl

/-- The Hilbert basis element `h = (6, 1, 2, -2)` of Appendix A.1. -/
def appendixScalingExampleElem : Fin 4 → ℤ := ![6, 1, 2, -2]

/-- Definitional unfolding of `appendixScalingExampleElem`. -/
lemma appendixScalingExampleElem_def : appendixScalingExampleElem = ![6, 1, 2, -2] := by rfl

private def cofVec3 (r₀ r₁ r₂ : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![ -(r₀ 1 * r₁ 2 * r₂ 3 - r₀ 1 * r₁ 3 * r₂ 2 - r₀ 2 * r₁ 1 * r₂ 3 +
         r₀ 2 * r₁ 3 * r₂ 1 + r₀ 3 * r₁ 1 * r₂ 2 - r₀ 3 * r₁ 2 * r₂ 1),
      r₀ 0 * r₁ 2 * r₂ 3 - r₀ 0 * r₁ 3 * r₂ 2 - r₀ 2 * r₁ 0 * r₂ 3 +
        r₀ 2 * r₁ 3 * r₂ 0 + r₀ 3 * r₁ 0 * r₂ 2 - r₀ 3 * r₁ 2 * r₂ 0,
     -(r₀ 0 * r₁ 1 * r₂ 3 - r₀ 0 * r₁ 3 * r₂ 1 - r₀ 1 * r₁ 0 * r₂ 3 +
         r₀ 1 * r₁ 3 * r₂ 0 + r₀ 3 * r₁ 0 * r₂ 1 - r₀ 3 * r₁ 1 * r₂ 0),
      r₀ 0 * r₁ 1 * r₂ 2 - r₀ 0 * r₁ 2 * r₂ 1 - r₀ 1 * r₁ 0 * r₂ 2 +
        r₀ 1 * r₁ 2 * r₂ 0 + r₀ 2 * r₁ 0 * r₂ 1 - r₀ 2 * r₁ 1 * r₂ 0 ]

private lemma rowCofactorVec_of3 (r₀ r₁ r₂ : Fin 4 → ℤ) :
    rowCofactorVec (Matrix.of ![r₀, r₁, r₂]) = cofVec3 r₀ r₁ r₂ := by
  ext j; fin_cases j <;>
    simp [rowCofactorVec_apply, Matrix.det_fin_three, cofVec3, Fin.succAbove, Fin.lt_def]

private def gcd4 (x : Fin 4 → ℤ) : ℕ :=
  Nat.gcd (x 0).natAbs (Nat.gcd (x 1).natAbs (Nat.gcd (x 2).natAbs (x 3).natAbs))

private lemma intVecGcd_fin4 (x : Fin 4 → ℤ) : Matrix.intVecGcd x = gcd4 x := by
  refine Nat.dvd_antisymm ?_ ?_
  · exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Matrix.intVecGcd_dvd x 0))
      (Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Matrix.intVecGcd_dvd x 1))
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Matrix.intVecGcd_dvd x 2))
          (Int.ofNat_dvd_left.mp (Matrix.intVecGcd_dvd x 3))))
  · rw [Matrix.dvd_intVecGcd_iff]; intro j; rw [Int.ofNat_dvd_left]
    fin_cases j <;> dsimp [gcd4]
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right (x 0).natAbs _).trans (Nat.gcd_dvd_left (x 1).natAbs _)
    · exact (Nat.gcd_dvd_right (x 0).natAbs _).trans
        ((Nat.gcd_dvd_right (x 1).natAbs _).trans (Nat.gcd_dvd_left (x 2).natAbs _))
    · exact (Nat.gcd_dvd_right (x 0).natAbs _).trans
        ((Nat.gcd_dvd_right (x 1).natAbs _).trans (Nat.gcd_dvd_right (x 2).natAbs _))

private lemma appendix_mulVec_cast (z : Fin 4 → ℤ) (i : Fin 6) :
    ((appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (z j : ℝ)) i =
      ((appendixScalingExampleMatrix *ᵥ z) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma appendix_submatrix_cofactor (e : Fin (Fintype.card (Fin 4) - 1) ↪ Fin 6)
    (r : Fin 4 → ℤ) :
    let σ : Fin 3 ≃ Fin (Fintype.card (Fin 4) - 1) := finCongr (by simp)
    let e' : Fin 3 ↪ Fin 6 := σ.toEmbedding.trans e
    (appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs =
      gcd4 (cofVec3 (appendixScalingExampleMatrix (e' 0))
        (appendixScalingExampleMatrix (e' 1)) (appendixScalingExampleMatrix (e' 2))) ∧
    ((appendixScalingExampleMatrix.submatrix e' id) *ᵥ r = 0 →
      r ∈ appendixScalingExampleMatrix.primitiveRayGens →
      0 < (appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ((appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs : ℤ) • r =
          ε • cofVec3 (appendixScalingExampleMatrix (e' 0))
            (appendixScalingExampleMatrix (e' 1)) (appendixScalingExampleMatrix (e' 2))) := by
  intro σ e'
  have hm1 :=
    (minorGcd_natAbs_submatrix_equiv' σ (appendixScalingExampleMatrix.submatrix e id)).symm
  have hmat : appendixScalingExampleMatrix.submatrix e' id =
      Matrix.of ![appendixScalingExampleMatrix (e' 0), appendixScalingExampleMatrix (e' 1),
        appendixScalingExampleMatrix (e' 2)] := by ext t col; fin_cases t <;> rfl
  have hmg : (appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs =
      gcd4 (cofVec3 (appendixScalingExampleMatrix (e' 0))
        (appendixScalingExampleMatrix (e' 1)) (appendixScalingExampleMatrix (e' 2))) := by
    rw [show (appendixScalingExampleMatrix.submatrix e id).submatrix σ id =
        appendixScalingExampleMatrix.submatrix e' id from rfl,
      ← intVecGcd_rowCofactorVec_eq_minorGcd, hmat, rowCofactorVec_of3, intVecGcd_fin4] at hm1
    exact hm1
  refine ⟨hmg, fun he'_zero hr he_pos ↦ ?_⟩
  have he'_eq : appendixScalingExampleMatrix.submatrix e' id =
      (appendixScalingExampleMatrix.submatrix e id).submatrix σ id := rfl
  have he'_pos : 0 < (appendixScalingExampleMatrix.submatrix e' id).minorGcd.natAbs := by
    rw [he'_eq, ← hm1]; exact he_pos
  obtain ⟨ε, hε, hvc⟩ := rowCofactorVec_eq_sign_smul
    (appendixScalingExampleMatrix.submatrix e' id)
    (Matrix.mem_primitiveRayGens_iff.mp hr).1 he'_zero he'_pos
  have hrhs : (appendixScalingExampleMatrix.submatrix e' id).minorGcd.natAbs =
      (appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs := by
    rw [he'_eq, ← hm1]
  have hlhs : rowCofactorVec (appendixScalingExampleMatrix.submatrix e' id) =
      cofVec3 (appendixScalingExampleMatrix (e' 0))
        (appendixScalingExampleMatrix (e' 1)) (appendixScalingExampleMatrix (e' 2)) := by
    rw [hmat, rowCofactorVec_of3]
  rw [hlhs, hrhs] at hvc
  refine ⟨ε, hε, ?_⟩
  rw [hvc, smul_smul, (by rcases hε with rfl | rfl <;> rfl : ε * ε = 1), one_smul]

private lemma appendix_mem_primitiveRayGens_of_active {r : Fin 4 → ℤ} {a b c m : Fin 6}
    (hprim : gcd4 r = 1) (hnn : ∀ i : Fin 6, 0 ≤ appendixScalingExampleMatrix i ⬝ᵥ r)
    (hm : 0 < appendixScalingExampleMatrix m ⬝ᵥ r)
    (habc : appendixScalingExampleMatrix a ⬝ᵥ r = 0 ∧
      appendixScalingExampleMatrix b ⬝ᵥ r = 0 ∧ appendixScalingExampleMatrix c ⬝ᵥ r = 0)
    (hgcd_pos : 0 < gcd4 (cofVec3 (appendixScalingExampleMatrix a)
      (appendixScalingExampleMatrix b) (appendixScalingExampleMatrix c))) :
    r ∈ appendixScalingExampleMatrix.primitiveRayGens := by
  have hr_prim : Matrix.IsPrimitiveIntVec r :=
    Matrix.isPrimitiveIntVec_iff.mpr ((intVecGcd_fin4 r).trans hprim)
  have hr_C : (fun j ↦ (r j : ℝ)) ∈
      (appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)).nonnegPointedCone := by
    rw [Matrix.mem_nonnegPointedCone_iff]; intro i; rw [appendix_mulVec_cast]
    exact Int.cast_nonneg (hnn i)
  have hr_ne : (fun j ↦ (r j : ℝ)) ≠ 0 := fun h0 ↦ hr_prim.ne_zero (funext fun j ↦
    Int.cast_injective (α := ℝ) (by simpa using congrFun h0 j))
  rw [Matrix.mem_primitiveRayGens_iff]; refine ⟨hr_prim, ?_⟩
  let A_R := appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of ![appendixScalingExampleMatrix a,
    appendixScalingExampleMatrix b, appendixScalingExampleMatrix c]
  have hMr : M *ᵥ r = 0 := by ext t; fin_cases t <;> simp [M, habc]
  have hMgcd : 0 < M.minorGcd.natAbs := by
    rwa [← intVecGcd_rowCofactorVec_eq_minorGcd M, rowCofactorVec_of3, intVecGcd_fin4]
  obtain ⟨ε, hε, hvc⟩ := rowCofactorVec_eq_sign_smul M hr_prim hMr hMgcd
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hr_prim.ne_zero
  have hdet_ne : (M.submatrix id k₀.succAboveEmb).det ≠ 0 := fun h0 ↦ by
    have h1 := congrFun hvc k₀
    simp only [rowCofactorVec_apply, h0, mul_zero, Pi.smul_apply, smul_eq_mul] at h1
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hM0 : (M.minorGcd.natAbs : ℤ) ≠ 0 := by exact_mod_cast hMgcd.ne'
    exact hk₀ ((mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hε0)).resolve_left hM0)
  have hdetR : ((M.map (Int.cast : ℤ → ℝ)).submatrix id k₀.succAboveEmb).det ≠ 0 := by
    rw [show (M.map (Int.cast : ℤ → ℝ)).submatrix id k₀.succAboveEmb =
      (Int.castRingHom ℝ).mapMatrix (M.submatrix id k₀.succAboveEmb) by ext; simp,
      ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet_ne
  refine isExtremalRayGen_of_zero_rows hr_C hr_ne fun v hv_nn hv0 ↦ ?_
  have hz (k : Fin 6) (hk : appendixScalingExampleMatrix k ⬝ᵥ r = 0) : (A_R *ᵥ v) k = 0 :=
    hv0 k (by rw [appendix_mulVec_cast]; exact_mod_cast hk)
  let w : Fin 4 → ℝ := (r k₀ : ℝ) • v - (v k₀) • fun j ↦ (r j : ℝ)
  have hMw : (M.map (Int.cast : ℤ → ℝ)) *ᵥ w = 0 := by
    have hMv : (M.map (Int.cast : ℤ → ℝ)) *ᵥ v = 0 := by
      ext t; fin_cases t <;> simpa [M, A_R, Matrix.mulVec, dotProduct] using
        (by first | exact hz a habc.1 | exact hz b habc.2.1 | exact hz c habc.2.2)
    have hMrR : (M.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (r j : ℝ)) = 0 := by
      ext t; have := congrArg (Int.cast : ℤ → ℝ) (congrFun hMr t)
      simpa [Matrix.mulVec, dotProduct] using this
    simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hMv, hMrR]
  have hw_sub : ((M.map (Int.cast : ℤ → ℝ)).submatrix id k₀.succAboveEmb) *ᵥ
      (fun s : Fin 3 ↦ w (k₀.succAbove s)) = 0 := by
    ext t
    let f : Fin 4 → ℝ := fun j ↦ (M.map (Int.cast : ℤ → ℝ)) t j * w j
    have ht : ∑ j : Fin 4, f j = 0 := by simpa [f, Matrix.mulVec, dotProduct] using congrFun hMw t
    have hwk0 : f k₀ = 0 := by simp [f, w, mul_comm]
    rw [Fin.sum_univ_succAbove f k₀, hwk0, zero_add] at ht
    simpa [f, Matrix.mulVec, dotProduct] using ht
  have hw_s := Matrix.eq_zero_of_mulVec_eq_zero hdetR hw_sub
  have hw0 : w = 0 := funext fun j ↦ by
    by_cases hj : j = k₀
    · subst hj; simp [w, mul_comm]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hj; exact congrFun hw_s s
  have hv_eq : v = (v k₀ / (r k₀ : ℝ)) • fun j ↦ (r j : ℝ) := funext fun j ↦ by
    have hj := sub_eq_zero.mp (congrFun hw0 j)
    have hrk : (r k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢; field_simp [hrk]; linarith
  have hc_nn : 0 ≤ v k₀ / (r k₀ : ℝ) := by
    have hAm := hv_nn m
    have hmR : (0 : ℝ) < (A_R *ᵥ fun j ↦ (r j : ℝ)) m := by
      rw [appendix_mulVec_cast]; exact_mod_cast hm
    rw [hv_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hAm
    exact nonneg_of_mul_nonneg_left hAm hmR
  exact PointedCone.mem_hull_singleton.mpr ⟨_, hc_nn, hv_eq.symm⟩

private lemma appendix_mem_normalizedRayGens {r : Fin 4 → ℤ} {a b c m : Fin 6} {s : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hprim : gcd4 r = 1)
    (hnn : ∀ i : Fin 6, 0 ≤ appendixScalingExampleMatrix i ⬝ᵥ r)
    (hm : 0 < appendixScalingExampleMatrix m ⬝ᵥ r)
    (habc : appendixScalingExampleMatrix a ⬝ᵥ r = 0 ∧
      appendixScalingExampleMatrix b ⬝ᵥ r = 0 ∧ appendixScalingExampleMatrix c ⬝ᵥ r = 0)
    (hgcd_eq : gcd4 (cofVec3 (appendixScalingExampleMatrix a)
      (appendixScalingExampleMatrix b) (appendixScalingExampleMatrix c)) = s)
    (hs_pos : 0 < s)
    (hmax : ∀ i j k : Fin 6, (appendixScalingExampleMatrix i ⬝ᵥ r = 0 ∧
      appendixScalingExampleMatrix j ⬝ᵥ r = 0 ∧ appendixScalingExampleMatrix k ⬝ᵥ r = 0) →
      gcd4 (cofVec3 (appendixScalingExampleMatrix i)
        (appendixScalingExampleMatrix j) (appendixScalingExampleMatrix k)) ≤ s) :
    r ∈ appendixScalingExampleMatrix.primitiveRayGens ∧
      appendixScalingExampleMatrix.rayScaleFactor r = s ∧
      (s : ℤ) • r ∈ appendixScalingExampleMatrix.normalizedRayGens := by
  have hr_prim :=
    appendix_mem_primitiveRayGens_of_active hprim hnn hm habc (hgcd_eq.symm ▸ hs_pos)
  classical
  let σ : Fin 3 ≃ Fin (Fintype.card (Fin 4) - 1) := finCongr (by simp)
  let e₀' : Fin 3 ↪ Fin 6 := ⟨![a, b, c], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  let e₀ : Fin (Fintype.card (Fin 4) - 1) ↪ Fin 6 := σ.symm.toEmbedding.trans e₀'
  have he₀_zero : (appendixScalingExampleMatrix.submatrix e₀ id) *ᵥ r = 0 := by
    ext t; change appendixScalingExampleMatrix (e₀' (σ.symm t)) ⬝ᵥ r = 0
    have : ∃ i : Fin 3, σ.symm t = i := ⟨σ.symm t, rfl⟩
    obtain ⟨i, hi⟩ := this; rw [hi]
    fin_cases i <;> [exact habc.1; exact habc.2.1; exact habc.2.2]
  have he₀_gcd : (appendixScalingExampleMatrix.submatrix e₀ id).minorGcd.natAbs = s := by
    have hmg := (appendix_submatrix_cofactor e₀ r).1
    have h00 : (σ.toEmbedding.trans e₀) 0 = a := by simp [e₀, e₀']; rfl
    have h01 : (σ.toEmbedding.trans e₀) 1 = b := by simp [e₀, e₀']; rfl
    have h02 : (σ.toEmbedding.trans e₀) 2 = c := by simp [e₀, e₀']; rfl
    rw [h00, h01, h02, hgcd_eq] at hmg
    exact hmg
  have hscale : appendixScalingExampleMatrix.rayScaleFactor r = s := by
    rw [Matrix.rayScaleFactor_def]
    refine le_antisymm (Finset.sup_le fun e he ↦ ?_) ?_
    · have he_zero := (Finset.mem_filter.mp he).2
      let e' := σ.toEmbedding.trans e
      rw [(appendix_submatrix_cofactor e r).1]
      exact hmax (e' 0) (e' 1) (e' 2) ⟨congrFun he_zero (σ 0),
        congrFun he_zero (σ 1), congrFun he_zero (σ 2)⟩
    · exact le_trans he₀_gcd.ge (Finset.le_sup (s := Finset.univ.filter fun e :
          Fin (Fintype.card (Fin 4) - 1) ↪ Fin 6 ↦
            (appendixScalingExampleMatrix.submatrix e id) *ᵥ r = 0)
        (f := fun e ↦ (appendixScalingExampleMatrix.submatrix e id).minorGcd.natAbs)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_zero⟩))
  exact ⟨hr_prim, hscale, Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr_prim, by rw [hscale]⟩⟩

/-- `appendixScalingExampleMatrix` has full column rank `4`. -/
theorem appendixScalingExampleMatrix_rank :
    (appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)).rank = 4 := by
  let A_R := appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)
  refine le_antisymm (by simpa using Matrix.rank_le_width A_R) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  let r : Fin 4 ↪ Fin 6 := ⟨![0, 1, 2, 3], by decide⟩
  let c : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  refine ⟨r, c, ?_⟩
  have hsub : appendixScalingExampleMatrix.submatrix r c =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 8, 4, 11], ![1, 4, 3, 6]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : (appendixScalingExampleMatrix.submatrix r c).det = -9 := by
    rw [hsub, Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [Matrix.det_fin_three]
  have hmap :
      (A_R.submatrix r c).det = ((appendixScalingExampleMatrix.submatrix r c).det : ℝ) := by
    rw [show A_R.submatrix r c =
        (Int.castRingHom ℝ).mapMatrix (appendixScalingExampleMatrix.submatrix r c) by
          ext; simp [A_R], ← RingHom.map_det]; simp
  rw [hmap, hdet]; norm_num

/-- `appendixScalingExampleElem = (6, 1, 2, -2)` is a Hilbert basis element of `C(A)` with
respect to `ℤ^4`. -/
theorem appendixScalingExampleElem_mem_coneHilbertBasis :
    (fun j ↦ (appendixScalingExampleElem j : ℝ)) ∈ Optimization.coneHilbertBasis
      (appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin 4)) := by
  rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
  refine ⟨fun h0 ↦ by have := congrFun h0 1; simp [appendixScalingExampleElem] at this, ?_,
    Optimization.mem_intLatticeReal_iff.mpr ⟨appendixScalingExampleElem, rfl⟩, ?_⟩
  · rw [Matrix.mem_nonnegCone_iff]; intro i
    have hmul :
        ∀ i : Fin 6, 0 ≤ (appendixScalingExampleMatrix *ᵥ appendixScalingExampleElem) i := by
      decide
    rw [appendix_mulVec_cast]; exact Int.cast_nonneg (hmul i)
  · intro xR yR hxC hxΛ hyC hyΛ hsum
    obtain ⟨x, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hxΛ
    obtain ⟨y, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hyΛ
    have hxy (j : Fin 4) : x j + y j = appendixScalingExampleElem j :=
      Int.cast_injective (α := ℝ) (by
        simpa [Pi.intCastAddMonoidHom_apply] using (congrFun hsum j).symm)
    have hnn (z : Fin 4 → ℤ) (hzC : (fun j ↦ (z j : ℝ)) ∈
        (appendixScalingExampleMatrix.map (Int.cast : ℤ → ℝ)).nonnegCone) (i : Fin 6) :
        0 ≤ (appendixScalingExampleMatrix *ᵥ z) i := by
      have hl := (Matrix.mem_nonnegCone_iff.mp hzC) i
      rw [appendix_mulVec_cast] at hl; exact Int.cast_nonneg_iff.mp hl
    have hx_nn := hnn x hxC; have hy_nn := hnn y hyC
    have hm0 : appendixScalingExampleMatrix 0 = ![1, 0, 0, 0] := by decide
    have hm1 : appendixScalingExampleMatrix 1 = ![0, 1, 0, 0] := by decide
    have hm2 : appendixScalingExampleMatrix 2 = ![1, 8, 4, 11] := by decide
    have hm4 : appendixScalingExampleMatrix 4 = ![-1, -7, -3, -10] := by decide
    have hm5 : appendixScalingExampleMatrix 5 = ![-1, -7, -2, -9] := by decide
    have hr0 (z : Fin 4 → ℤ) : (appendixScalingExampleMatrix *ᵥ z) 0 = z 0 := by
      change appendixScalingExampleMatrix 0 ⬝ᵥ z = _
      rw [hm0]; simp [dotProduct, Fin.sum_univ_four]
    have hr1 (z : Fin 4 → ℤ) : (appendixScalingExampleMatrix *ᵥ z) 1 = z 1 := by
      change appendixScalingExampleMatrix 1 ⬝ᵥ z = _
      rw [hm1]; simp [dotProduct, Fin.sum_univ_four]
    have hr2 (z : Fin 4 → ℤ) : (appendixScalingExampleMatrix *ᵥ z) 2 =
        z 0 + 8 * z 1 + 4 * z 2 + 11 * z 3 := by
      change appendixScalingExampleMatrix 2 ⬝ᵥ z = _
      rw [hm2]; simp [dotProduct, Fin.sum_univ_four]
    have hr4 (z : Fin 4 → ℤ) : (appendixScalingExampleMatrix *ᵥ z) 4 =
        -z 0 - 7 * z 1 - 3 * z 2 - 10 * z 3 := by
      change appendixScalingExampleMatrix 4 ⬝ᵥ z = _
      rw [hm4]; simp [dotProduct, Fin.sum_univ_four]; ring
    have hr5 (z : Fin 4 → ℤ) : (appendixScalingExampleMatrix *ᵥ z) 5 =
        -z 0 - 7 * z 1 - 2 * z 2 - 9 * z 3 := by
      change appendixScalingExampleMatrix 5 ⬝ᵥ z = _
      rw [hm5]; simp [dotProduct, Fin.sum_univ_four]; ring
    have hkill (z : Fin 4 → ℤ) (hz_nn : ∀ i, 0 ≤ (appendixScalingExampleMatrix *ᵥ z) i)
        (hz0_le : z 0 ≤ 6) (hz1 : z 1 = 0) (hz2 : (appendixScalingExampleMatrix *ᵥ z) 2 = 0)
        (hz5_le : (appendixScalingExampleMatrix *ᵥ z) 5 ≤ 1) : z = 0 := by
      have ha := hz_nn 0; have hb := hz_nn 4; have hc := hz_nn 5
      rw [hr0] at ha; rw [hr2, hz1] at hz2; rw [hr4, hz1] at hb; rw [hr5, hz1] at hc hz5_le
      have h0 : z 0 = 0 := by omega
      have h2 : z 2 = 0 := by omega
      have h3 : z 3 = 0 := by omega
      ext j; fin_cases j <;> simp [h0, hz1, h2, h3]
    have hx1 := hx_nn 1; have hy1 := hy_nn 1; rw [hr1] at hx1 hy1
    have hx0 := hx_nn 0; have hy0 := hy_nn 0; rw [hr0] at hx0 hy0
    have hsum1 : x 1 + y 1 = 1 := by simpa [appendixScalingExampleElem] using hxy 1
    have hsum0 : x 0 + y 0 = 6 := by simpa [appendixScalingExampleElem] using hxy 0
    have hsumA (i : Fin 6) : (appendixScalingExampleMatrix *ᵥ x) i +
        (appendixScalingExampleMatrix *ᵥ y) i =
        (appendixScalingExampleMatrix *ᵥ appendixScalingExampleElem) i := by
      have : appendixScalingExampleMatrix *ᵥ x + appendixScalingExampleMatrix *ᵥ y =
          appendixScalingExampleMatrix *ᵥ appendixScalingExampleElem := by
        rw [← Matrix.mulVec_add]; congr 1; ext j; exact hxy j
      exact congrFun this i
    have hv2 : (appendixScalingExampleMatrix *ᵥ appendixScalingExampleElem) 2 = 0 := by decide
    have hv5 : (appendixScalingExampleMatrix *ᵥ appendixScalingExampleElem) 5 = 1 := by decide
    have hx2_0 : (appendixScalingExampleMatrix *ᵥ x) 2 = 0 := by
      have := hx_nn 2; have := hy_nn 2; have := hsumA 2; omega
    have hy2_0 : (appendixScalingExampleMatrix *ᵥ y) 2 = 0 := by
      have := hx_nn 2; have := hy_nn 2; have := hsumA 2; omega
    have hsum5 := hsumA 5; rw [hv5] at hsum5
    rcases (by omega : x 1 = 0 ∨ y 1 = 0) with hx1_0 | hy1_0
    · left; have := hy_nn 5; rw [hkill x hx_nn (by omega) hx1_0 hx2_0 (by omega)]
      ext j; simp [Pi.intCastAddMonoidHom_apply]
    · right; have := hx_nn 5; rw [hkill y hy_nn (by omega) hy1_0 hy2_0 (by omega)]
      ext j; simp [Pi.intCastAddMonoidHom_apply]

/-- `appendixScalingExampleRay = (7, 0, 1, -1)` is a primitive extreme-ray generator of `C(A)`
with `rayScaleFactor = 2`, so `(14, 0, 2, -2)` is normalized while `(7, 0, 1, -1)` is not. -/
theorem appendixScalingExampleRay_scale_and_norm :
    appendixScalingExampleRay ∈ appendixScalingExampleMatrix.primitiveRayGens ∧
      appendixScalingExampleMatrix.rayScaleFactor appendixScalingExampleRay = 2 ∧
      appendixScalingExampleNormRay ∈ appendixScalingExampleMatrix.normalizedRayGens ∧
      appendixScalingExampleRay ∉ appendixScalingExampleMatrix.normalizedRayGens := by
  have hmain := appendix_mem_normalizedRayGens (r := appendixScalingExampleRay) (a := 1) (b := 2)
    (c := 5) (m := 0) (s := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnorm_eq : (2 : ℤ) • appendixScalingExampleRay = appendixScalingExampleNormRay := by decide
  have hnot_mem : appendixScalingExampleRay ∉ appendixScalingExampleMatrix.normalizedRayGens := by
    intro hmem; obtain ⟨r, hr, heq⟩ := Matrix.mem_normalizedRayGens_iff.mp hmem
    have hgcd := congrArg Matrix.intVecGcd heq
    rw [Matrix.intVecGcd_rayScaleFactor_smul hr,
      Matrix.isPrimitiveIntVec_iff.mp (Matrix.mem_primitiveRayGens_iff.mp hmain.1).1] at hgcd
    have hr_eq : r = appendixScalingExampleRay := by simpa [hgcd] using heq
    subst hr_eq; omega
  exact ⟨hmain.1, hmain.2.1, hnorm_eq ▸ hmain.2.2, hnot_mem⟩

/-- `appendixScalingExampleElem = (6, 1, 2, -2)` lies in `conv({0} ∪ A.normalizedRayGensReal)`
via `(3/7) r¹ + (1/9) r⁵ + (4/63) r⁷`, with `r⁵ = (0, 9, 4, -8)` and `r⁷ = (0, 0, 11, -4)`. -/
theorem appendixScalingExampleElem_mem_convexHull :
    (fun j ↦ (appendixScalingExampleElem j : ℝ)) ∈ convexHull ℝ
      (insert (0 : Fin 4 → ℝ) appendixScalingExampleMatrix.normalizedRayGensReal) := by
  let r5 : Fin 4 → ℤ := ![0, 9, 4, -8]
  let r7 : Fin 4 → ℤ := ![0, 0, 11, -4]
  have hr5 := (appendix_mem_normalizedRayGens (r := r5) (a := 0) (b := 2) (c := 3) (m := 1)
    (s := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  have hr7 := (appendix_mem_normalizedRayGens (r := r7) (a := 0) (b := 1) (c := 2) (m := 3)
    (s := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).2.2
  simp only [Nat.cast_one, one_smul] at hr5 hr7
  have hr1 := appendixScalingExampleRay_scale_and_norm.2.2.1
  let w : Fin 4 → ℝ := ![3 / 7, 1 / 9, 4 / 63, 25 / 63]
  let z : Fin 4 → Fin 4 → ℝ := ![fun j ↦ (appendixScalingExampleNormRay j : ℝ),
    fun j ↦ (r5 j : ℝ), fun j ↦ (r7 j : ℝ), 0]
  have hw_nn : ∀ i : Fin 4, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 4, w i = 1 := by simp [w, Fin.sum_univ_four]; norm_num
  have hcomb : ∑ i : Fin 4, w i • z i = fun j ↦ (appendixScalingExampleElem j : ℝ) := by
    ext j; fin_cases j <;>
      simp [w, z, Fin.sum_univ_four, appendixScalingExampleNormRay, appendixScalingExampleElem,
        r5, r7] <;> norm_num
  rw [← hcomb]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum fun i _ ↦
    subset_convexHull ℝ _ ?_
  fin_cases i
  · exact Set.mem_insert_of_mem 0 (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨_, hr1, rfl⟩)
  · exact Set.mem_insert_of_mem 0 (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨_, hr5, rfl⟩)
  · exact Set.mem_insert_of_mem 0 (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨_, hr7, rfl⟩)
  · exact Set.mem_insert 0 _

/-- Replacing `r¹ = (14, 0, 2, -2)` by its un-maximized half `(7, 0, 1, -1)` violates the
convex-hull property for `h = (6, 1, 2, -2)`. -/
theorem appendixScalingExampleElem_notMem_convexHull_unscaled :
    (fun j ↦ (appendixScalingExampleElem j : ℝ)) ∉
      convexHull ℝ (insert (0 : Fin 4 → ℝ)
        (insert (fun j ↦ (appendixScalingExampleRay j : ℝ))
          (appendixScalingExampleMatrix.normalizedRayGensReal \
            {fun j ↦ (appendixScalingExampleNormRay j : ℝ)}))) := by
  let W : Fin 4 → ℤ := ![-81, -770, -378, -1071]
  let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (fun j ↦ (W j : ℝ)) ⬝ᵥ x
      map_add' := fun x y ↦ by simp [dotProduct_add]
      map_smul' := fun c x ↦ by simp [dotProduct_smul, smul_eq_mul] }
  have hsep : ∀ (i j k : Fin 6) (b : Bool),
      let v := (if b then (1 : ℤ) else -1) •
        cofVec3 (appendixScalingExampleMatrix i) (appendixScalingExampleMatrix j)
          (appendixScalingExampleMatrix k)
      (∀ t : Fin 6, 0 ≤ appendixScalingExampleMatrix t ⬝ᵥ v) →
        v ≠ 0 → v ≠ appendixScalingExampleNormRay → W ⬝ᵥ v ≤ 126 := by
    decide
  have hWh : φ (fun j ↦ (appendixScalingExampleElem j : ℝ)) = 130 := by
    have hd : W ⬝ᵥ appendixScalingExampleElem = 130 := by decide
    have hc : φ (fun j ↦ (appendixScalingExampleElem j : ℝ)) =
        ((W ⬝ᵥ appendixScalingExampleElem : ℤ) : ℝ) := by simp [φ, dotProduct]
    rw [hc, hd]; norm_num
  intro hmem
  have hle : φ (fun j ↦ (appendixScalingExampleElem j : ℝ)) ≤ 126 := by
    refine convexHull_min (t := {x | φ x ≤ 126}) ?_ ((convex_Iic _).linear_preimage φ) hmem
    rintro x (rfl | rfl | ⟨hx_mem, hne⟩)
    · simp [φ]
    · have hd : W ⬝ᵥ appendixScalingExampleRay = 126 := by decide
      have hc : φ (fun j ↦ (appendixScalingExampleRay j : ℝ)) =
          ((W ⬝ᵥ appendixScalingExampleRay : ℤ) : ℝ) := by simp [φ, dotProduct]
      change φ _ ≤ 126; rw [hc, hd]; norm_num
    · obtain ⟨u, hu, rfl⟩ := Matrix.mem_normalizedRayGensReal_iff.mp hx_mem
      have hu_ne_norm : u ≠ appendixScalingExampleNormRay := fun h0 ↦ hne (by subst h0; rfl)
      have hu_ne_zero : u ≠ 0 := Matrix.ne_zero_of_mem_normalizedRayGens hu
      obtain ⟨r, hr, rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hu
      obtain ⟨hs_pos, e, he_zero, he_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr
      let σ : Fin 3 ≃ Fin (Fintype.card (Fin 4) - 1) := finCongr (by simp)
      let e' : Fin 3 ↪ Fin 6 := σ.toEmbedding.trans e
      have he'_zero : (appendixScalingExampleMatrix.submatrix e' id) *ᵥ r = 0 :=
        funext fun t ↦ congrFun he_zero (σ t)
      obtain ⟨ε, hε, hu_eq⟩ := (appendix_submatrix_cofactor e r).2 he'_zero hr
        (he_eq.symm ▸ hs_pos)
      rw [he_eq] at hu_eq
      have hu_nn (t : Fin 6) : 0 ≤ appendixScalingExampleMatrix t ⬝ᵥ
          ((appendixScalingExampleMatrix.rayScaleFactor r : ℤ) • r) :=
        (Matrix.mulVec_mem_normalizedRayGens_bounds
          (Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr, rfl⟩) t).1
      have hWu : W ⬝ᵥ ((appendixScalingExampleMatrix.rayScaleFactor r : ℤ) • r) ≤ 126 := by
        rw [hu_eq]
        rcases hε with rfl | rfl
        · exact hsep (e' 0) (e' 1) (e' 2) true (fun t ↦ hu_eq ▸ hu_nn t)
            (hu_eq ▸ hu_ne_zero) (hu_eq ▸ hu_ne_norm)
        · exact hsep (e' 0) (e' 1) (e' 2) false (fun t ↦ hu_eq ▸ hu_nn t)
            (hu_eq ▸ hu_ne_zero) (hu_eq ▸ hu_ne_norm)
      have hc : φ (fun j ↦ (((appendixScalingExampleMatrix.rayScaleFactor r : ℤ) • r) j : ℝ)) =
          ((W ⬝ᵥ ((appendixScalingExampleMatrix.rayScaleFactor r : ℤ) • r) : ℤ) : ℝ) := by
        simp [φ, dotProduct]
      change φ _ ≤ 126; rw [hc]; exact_mod_cast hWu
  linarith

end AppendixExample

end Papers.arxiv_2110_02893
