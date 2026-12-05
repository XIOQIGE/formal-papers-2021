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
public import Papers.arxiv_2110_02893.Defs

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Compiled-Source Counterexample to the Scaling Equality Claim in Proposition 3.1

Formalization of the explicit `4 × 3` counterexample demonstrating that in the proof of
Proposition 3.1 (`\label{pointinterior}`, `L813` & `L818–826`) of Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022), a lifted primitive ray generator may attain
a strictly larger scaling factor than `|det H|` times the projected ray's scaling factor
(though the convex-hull containment still holds via the inequality `|det H| * s_tail ≤ s_full`).

## Main declarations

- `prop3_1_scaling_counterexample`: `4 × 3` witness `A`, Hilbert basis element
  `h = ![0, 1, 1]` on the 2-face `I = {0}` with `|det H| = 2`,
  `A_tail.rayScaleFactor ![1, 2] = 1`, and `A.rayScaleFactor ![0, 1, 2] = 3 > 2`,
  so `![0, 2, 4] ∉ A.normalizedRayGens`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

section ScalingCounterexample

private lemma mulVec_intCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) (i : Fin m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (v j : ℝ)) i = ((A *ᵥ v) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma minorGcd_submatrix_equiv_left {m n d d' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (σ : Fin d ≃ Fin d') (e : Fin d' ↪ Fin m) :
    (A.submatrix (σ.toEmbedding.trans e) id).minorGcd = (A.submatrix e id).minorGcd := by
  refine Int.dvd_antisymm (Matrix.minorGcd_nonneg _) (Matrix.minorGcd_nonneg _) ?_ ?_
  · rw [Matrix.dvd_minorGcd_iff]
    intro c
    let c' : Fin d ↪ Fin n := σ.toEmbedding.trans c
    have hsub : (A.submatrix e id).submatrix id c =
        ((A.submatrix (σ.toEmbedding.trans e) id).submatrix id c').submatrix σ.symm σ.symm := by
      ext i j; simp [c']
    rw [hsub, Matrix.det_submatrix_equiv_self σ.symm]
    exact Matrix.minorGcd_dvd (A.submatrix (σ.toEmbedding.trans e) id) c'
  · rw [Matrix.dvd_minorGcd_iff]
    intro c'
    let c : Fin d' ↪ Fin n := σ.symm.toEmbedding.trans c'
    have hsub : (A.submatrix (σ.toEmbedding.trans e) id).submatrix id c' =
        ((A.submatrix e id).submatrix id c).submatrix σ σ := by
      ext i j; simp [c]
    rw [hsub, Matrix.det_submatrix_equiv_self σ]
    exact Matrix.minorGcd_dvd (A.submatrix e id) c

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- **Counterexample for the scaling equality in Proposition 3.1 (`L813` & `L818–826`)**:
For `A = ![![2,0,0], ![3,2,-1], ![0,2,-1], ![0,-1,2]]` and Hilbert basis element
`h = ![0, 1, 1]` on the 2-face `I = {0}`, `|det H| = 2` and `A_tail.rayScaleFactor ![1, 2] = 1`,
whereas `A.rayScaleFactor ![0, 1, 2] = 3 > 2 = |det H| * 1`. Consequently, `(0, 2 • ![1, 2])`
is not in `A.normalizedRayGens`, falsifying the paper's equality claim `r = (0, |det H| r̃)`. -/
theorem prop3_1_scaling_counterexample :
    let A : Matrix (Fin 4) (Fin 3) ℤ :=
      Matrix.of ![![2, 0, 0], ![3, 2, -1], ![0, 2, -1], ![0, -1, 2]]
    let A_tail : Matrix (Fin 4) (Fin 2) ℤ :=
      A.submatrix id Fin.succ
    let H : Matrix (Fin 1) (Fin 1) ℤ :=
      A.submatrix (fun _ ↦ 0) (fun _ ↦ 0)
    let h : Fin 3 → ℤ := ![0, 1, 1]
    (A.map (Int.cast : ℤ → ℝ)).rank = 3 ∧
      (fun j ↦ (h j : ℝ)) ∈ Optimization.coneHilbertBasis
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin 3)) ∧
      (∀ i : Fin 4, (A *ᵥ h) i = 0 ↔ i = 0) ∧
      H.det.natAbs = 2 ∧
      (![1, 2] : Fin 2 → ℤ) ∈ A_tail.primitiveRayGens ∧
      A_tail.rayScaleFactor ![1, 2] = 1 ∧
      (![0, 1, 2] : Fin 3 → ℤ) ∈ A.primitiveRayGens ∧
      A.rayScaleFactor ![0, 1, 2] = 3 ∧
      H.det.natAbs * A_tail.rayScaleFactor ![1, 2] < A.rayScaleFactor ![0, 1, 2] ∧
      (![0, 2, 4] : Fin 3 → ℤ) ∉ A.normalizedRayGens ∧
      (![0, 3, 6] : Fin 3 → ℤ) ∈ A.normalizedRayGens := by
  intro A A_tail H h
  have hrank : (A.map (Int.cast : ℤ → ℝ)).rank = 3 := by
    change (A.map (Int.cast : ℤ → ℝ)).rank = Fintype.card (Fin 3)
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    intro x y hxy
    have h0 := congrFun hxy 0
    have h2 := congrFun hxy 2
    have h3 := congrFun hxy 3
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2 h3
    ext i
    fin_cases i <;> dsimp <;> linarith
  have hhb : (fun j ↦ (h j : ℝ)) ∈ Optimization.coneHilbertBasis
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal (Fin 3)) := by
    rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 1; norm_num [h] at this, ?_, ?_, ?_⟩
    · rw [Matrix.mem_nonnegCone_iff]
      intro i
      fin_cases i <;> simp [A, h, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · exact Optimization.mem_intLatticeReal_iff.mpr ⟨h, rfl⟩
    · intro z₁ z₂ hz₁ hz₁Λ hz₂ hz₂Λ hsum
      obtain ⟨u₁, hu₁⟩ := Optimization.mem_intLatticeReal_iff.mp hz₁Λ
      obtain ⟨u₂, hu₂⟩ := Optimization.mem_intLatticeReal_iff.mp hz₂Λ
      have hsum_Z : h = u₁ + u₂ := funext fun i ↦ Int.cast_injective (α := ℝ) <| by
        have hi := congrFun hsum i
        have h1 := congrFun hu₁ i
        have h2 := congrFun hu₂ i
        simp only [Pi.add_apply, Pi.intCastAddMonoidHom_apply, Int.cast_add] at hi h1 h2 ⊢
        linarith
      have hC₁ : ∀ i : Fin 4, 0 ≤ (A *ᵥ u₁) i := fun i ↦ by
        have hmem : (0 : ℝ) ≤ ((A *ᵥ u₁) i : ℝ) := by
          have hz₁_eq : z₁ = fun j ↦ (u₁ j : ℝ) := funext fun j ↦ (congrFun hu₁ j).symm
          simpa [hz₁_eq, mulVec_intCast_apply] using Matrix.mem_nonnegCone_iff.mp hz₁ i
        exact Int.cast_nonneg_iff.mp hmem
      have hC₂ : ∀ i : Fin 4, 0 ≤ (A *ᵥ u₂) i := fun i ↦ by
        have hmem : (0 : ℝ) ≤ ((A *ᵥ u₂) i : ℝ) := by
          have hz₂_eq : z₂ = fun j ↦ (u₂ j : ℝ) := funext fun j ↦ (congrFun hu₂ j).symm
          simpa [hz₂_eq, mulVec_intCast_apply] using Matrix.mem_nonnegCone_iff.mp hz₂ i
        exact Int.cast_nonneg_iff.mp hmem
      have h10 := hC₁ 0; have h12 := hC₁ 2; have h13 := hC₁ 3
      have h20 := hC₂ 0; have h22 := hC₂ 2; have h23 := hC₂ 3
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h10 h12 h13 h20 h22 h23
      have hs0 : u₁ 0 + u₂ 0 = 0 := (congrFun hsum_Z 0).symm
      have hs1 : u₁ 1 + u₂ 1 = 1 := (congrFun hsum_Z 1).symm
      have hs2 : u₁ 2 + u₂ 2 = 1 := (congrFun hsum_Z 2).symm
      have hu_cases : (u₁ 0 = 0 ∧ u₁ 1 = 0 ∧ u₁ 2 = 0) ∨ (u₂ 0 = 0 ∧ u₂ 1 = 0 ∧ u₂ 2 = 0) := by
        omega
      rcases hu_cases with ⟨a0, a1, a2⟩ | ⟨b0, b1, b2⟩
      · left; ext j; fin_cases j <;> simp [← hu₁, a0, a1, a2]
      · right; ext j; fin_cases j <;> simp [← hu₂, b0, b1, b2]
  have hact : ∀ i : Fin 4, (A *ᵥ h) i = 0 ↔ i = 0 := by intro i; fin_cases i <;> decide
  have hH : H.det.natAbs = 2 := by rw [Matrix.det_unique]; decide
  have hrTail_prim : (![1, 2] : Fin 2 → ℤ) ∈ A_tail.primitiveRayGens := by
    rw [Matrix.mem_primitiveRayGens_iff, Matrix.isPrimitiveIntVec_iff,
      PointedCone.isExtremalRayGen_iff]
    have hgcd12 : Matrix.intVecGcd (![1, 2] : Fin 2 → ℤ) = 1 := by
      refine Nat.dvd_antisymm ?_ (one_dvd _)
      have hd := Matrix.intVecGcd_dvd (![1, 2] : Fin 2 → ℤ) 0
      exact Int.ofNat_dvd_left.mp (by simpa using hd)
    refine ⟨hgcd12, fun h0 ↦ by have := congrFun h0 0; norm_num at this,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ?_, fun {x y a} hx hy ha hxy ↦ ?_⟩
    · rw [Matrix.mem_nonnegPointedCone_iff]
      intro i
      fin_cases i <;> simp [A_tail, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
      have hx_nn := Matrix.mem_nonnegPointedCone_iff.mp hx
      have hy_nn := Matrix.mem_nonnegPointedCone_iff.mp hy
      have hx2 := hx_nn 2; have hx3 := hx_nn 3
      have hy2 := hy_nn 2; have hy3 := hy_nn 3
      have h0 := congrFun htv 0; have h1 := congrFun htv 1
      simp only [Fin.isValue, Pi.zero_apply, Matrix.mulVec, dotProduct, Int.reduceNeg,
        Matrix.map_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.sum_univ_two, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, le_add_neg_iff_add_le, zero_add, le_neg_add_iff_add_le, add_zero,
        Pi.smul_apply, smul_eq_mul, mul_one, Pi.add_apply, A_tail, A] at hx2 hx3 hy2 hy3 h0 h1
      have hcomb2 : a * (2 * x 0 - x 1) + (2 * y 0 - y 1) = 0 := by linarith
      have hzero2 : 2 * x 0 - x 1 = 0 := by nlinarith
      have hx0_nn : 0 ≤ x 0 := by linarith
      refine PointedCone.mem_hull_singleton.mpr ⟨x 0, hx0_nn, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [smul_eq_mul]; linarith
  have hs_tail : A_tail.rayScaleFactor ![1, 2] = 1 := by
    let σ1 : Fin 1 ≃ Fin (Fintype.card (Fin 2) - 1) := finCongr (by simp)
    refine le_antisymm ?_ ?_
    · rw [Matrix.rayScaleFactor_def, Finset.sup_le_iff]
      intro e he
      have he0 : (A_tail.submatrix e id) *ᵥ ![1, 2] = 0 := (Finset.mem_filter.mp he).2
      let e' : Fin 1 ↪ Fin 4 := σ1.toEmbedding.trans e
      rw [← minorGcd_submatrix_equiv_left A_tail σ1 e]
      change (A_tail.submatrix e' id).minorGcd.natAbs ≤ 1
      have h0 : ((A_tail.submatrix e' id) *ᵥ ![1, 2]) 0 = 0 := congrFun he0 (σ1 0)
      have he_val : e' 0 = 0 ∨ e' 0 = 1 ∨ e' 0 = 2 := by
        rcases fin4_cases (e' 0) with hr | hr | hr | hr
        · exact Or.inl hr
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr hr)
        · exfalso
          simp [A_tail, A, hr, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      rcases he_val with h0' | h1' | h2'
      · have hm0 : (A_tail.submatrix e' id).minorGcd = 0 := by
          rw [Matrix.minorGcd_eq_zero_iff]
          intro c
          refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_
          change A_tail (e' 0) (c j) = 0
          rw [h0']
          rcases fin2_cases (c j) with hcj | hcj <;> rw [hcj] <;> simp [A_tail, A]
        rw [hm0]; decide
      · let c : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        have hc0 : c 0 = 1 := rfl
        have hdvd := Matrix.minorGcd_dvd (A_tail.submatrix e' id) c
        have hdet : ((A_tail.submatrix e' id).submatrix id c).det = -1 := by
          rw [Matrix.det_unique]
          change A_tail (e' 0) (c 0) = -1
          rw [h1', hc0]
          simp [A_tail, A]
        rw [hdet] at hdvd
        exact (Int.natAbs_le_of_dvd_ne_zero hdvd (by decide)).trans_eq (by decide)
      · let c : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        have hc0 : c 0 = 1 := rfl
        have hdvd := Matrix.minorGcd_dvd (A_tail.submatrix e' id) c
        have hdet : ((A_tail.submatrix e' id).submatrix id c).det = -1 := by
          rw [Matrix.det_unique]
          change A_tail (e' 0) (c 0) = -1
          rw [h2', hc0]
          simp [A_tail, A]
        rw [hdet] at hdvd
        exact (Int.natAbs_le_of_dvd_ne_zero hdvd (by decide)).trans_eq (by decide)
    · let e' : Fin 1 ↪ Fin 4 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      let e : Fin (Fintype.card (Fin 2) - 1) ↪ Fin 4 := σ1.symm.toEmbedding.trans e'
      have he_act : (A_tail.submatrix e id) *ᵥ ![1, 2] = 0 := by
        ext i
        have hi : e i = 1 := rfl
        simp [A_tail, A, hi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have he'_gcd : (A_tail.submatrix e' id).minorGcd.natAbs = 1 := by
        let c : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
        have hc0 : c 0 = 1 := rfl
        have he'0 : e' 0 = 1 := rfl
        have hne : (A_tail.submatrix e' id).minorGcd ≠ 0 := by
          intro h0
          rw [Matrix.minorGcd_eq_zero_iff] at h0
          have hc := h0 c
          rw [Matrix.det_unique] at hc
          change A_tail (e' 0) (c 0) = 0 at hc
          rw [he'0, hc0] at hc
          simp [A_tail, A] at hc
        have hdvd := Matrix.minorGcd_dvd (A_tail.submatrix e' id) c
        have hdet : ((A_tail.submatrix e' id).submatrix id c).det = -1 := by
          rw [Matrix.det_unique]
          change A_tail (e' 0) (c 0) = -1
          rw [he'0, hc0]
          simp [A_tail, A]
        rw [hdet] at hdvd
        have hle : (A_tail.submatrix e' id).minorGcd.natAbs ≤ 1 :=
          (Int.natAbs_le_of_dvd_ne_zero hdvd (by decide)).trans_eq (by decide)
        have hpos : 0 < (A_tail.submatrix e' id).minorGcd.natAbs := Int.natAbs_pos.mpr hne
        omega
      have he_gcd : (A_tail.submatrix e id).minorGcd.natAbs = 1 := by
        have hsub : e' = σ1.toEmbedding.trans e := by
          ext i; simp [e]
        rw [hsub, minorGcd_submatrix_equiv_left] at he'_gcd
        exact he'_gcd
      conv_lhs => rw [← he_gcd]
      classical
      let φ : (Fin (Fintype.card (Fin 2) - 1) ↪ Fin 4) → ℕ :=
        fun e' ↦ (A_tail.submatrix e' id).minorGcd.natAbs
      rw [Matrix.rayScaleFactor_def]
      exact Finset.le_sup (f := φ) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_act⟩)
  have hr_prim : (![0, 1, 2] : Fin 3 → ℤ) ∈ A.primitiveRayGens := by
    rw [Matrix.mem_primitiveRayGens_iff, Matrix.isPrimitiveIntVec_iff,
      PointedCone.isExtremalRayGen_iff]
    have hgcd012 : Matrix.intVecGcd (![0, 1, 2] : Fin 3 → ℤ) = 1 := by
      refine Nat.dvd_antisymm ?_ (one_dvd _)
      have hd := Matrix.intVecGcd_dvd (![0, 1, 2] : Fin 3 → ℤ) 1
      exact Int.ofNat_dvd_left.mp (by simpa using hd)
    refine ⟨hgcd012, fun h0 ↦ by have := congrFun h0 1; norm_num at this,
      (Submodule.span_singleton_le_iff_mem _ _).mpr ?_, fun {x y a} hx hy ha hxy ↦ ?_⟩
    · rw [Matrix.mem_nonnegPointedCone_iff]
      intro i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
      have hx_nn := Matrix.mem_nonnegPointedCone_iff.mp hx
      have hy_nn := Matrix.mem_nonnegPointedCone_iff.mp hy
      have hx0 := hx_nn 0; have hx2 := hx_nn 2; have hx3 := hx_nn 3
      have hy0 := hy_nn 0; have hy2 := hy_nn 2; have hy3 := hy_nn 3
      have h0 := congrFun htv 0; have h1 := congrFun htv 1; have h2 := congrFun htv 2
      simp only [Fin.isValue, Pi.zero_apply, Matrix.mulVec, dotProduct, Int.reduceNeg,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Fin.sum_univ_three, Int.cast_ofNat, Matrix.cons_val_one,
        Int.cast_zero, zero_mul, add_zero, Matrix.cons_val, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        le_add_neg_iff_add_le, le_neg_add_iff_add_le, A] at hx0 hx2 hx3 hy0 hy2 hy3
      simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, Int.cast_zero, smul_eq_mul,
        mul_zero, Pi.add_apply, Matrix.cons_val_one, Int.cast_one, mul_one, Matrix.cons_val,
        Int.cast_ofNat] at h0 h1 h2
      have hcomb0 : a * (2 * x 0) + 2 * y 0 = 0 := by linarith
      have hx0_eq : x 0 = 0 := by nlinarith
      have hcomb2 : a * (2 * x 1 - x 2) + (2 * y 1 - y 2) = 0 := by linarith
      have hx2_eq : 2 * x 1 - x 2 = 0 := by nlinarith
      have hx1_nn : 0 ≤ x 1 := by linarith
      refine PointedCone.mem_hull_singleton.mpr ⟨x 1, hx1_nn, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [smul_eq_mul] <;> linarith
  have hs_full : A.rayScaleFactor ![0, 1, 2] = 3 := by
    let σ2 : Fin 2 ≃ Fin (Fintype.card (Fin 3) - 1) := finCongr (by simp)
    refine le_antisymm ?_ ?_
    · rw [Matrix.rayScaleFactor_def, Finset.sup_le_iff]
      intro e he
      have he0 : (A.submatrix e id) *ᵥ ![0, 1, 2] = 0 := (Finset.mem_filter.mp he).2
      let e' : Fin 2 ↪ Fin 4 := σ2.toEmbedding.trans e
      rw [← minorGcd_submatrix_equiv_left A σ2 e]
      change (A.submatrix e' id).minorGcd.natAbs ≤ 3
      have hrow3 (t : Fin 2) : e' t ≠ 3 := fun ht3 ↦ by
        have h3 := congrFun he0 (σ2 t)
        change ((A.submatrix e' id) *ᵥ ![0, 1, 2]) t = 0 at h3
        simp [A, ht3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h3
      have he_ne : e' 0 ≠ e' 1 := fun h01 ↦ by exact absurd (e'.injective h01) (by decide)
      let c : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
      have hc0 : c 0 = 0 := rfl
      have hc1 : c 1 = 2 := rfl
      have hdvd := Matrix.minorGcd_dvd (A.submatrix e' id) c
      have hdet_le : ((A.submatrix e' id).submatrix id c).det.natAbs ≤ 3 ∧
          ((A.submatrix e' id).submatrix id c).det ≠ 0 := by
        have h30 := hrow3 0; have h31 := hrow3 1
        rcases fin4_cases (e' 0) with h0 | h0 | h0 | h0 <;>
          rcases fin4_cases (e' 1) with h1 | h1 | h1 | h1 <;>
          simp [h0, h1] at he_ne h30 h31 <;>
          · rw [Matrix.det_fin_two]
            simp only [Matrix.submatrix_apply, id_eq]
            rw [h0, h1, hc0, hc1]
            simp [A]
      have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hdet_le.2
      exact hle.trans hdet_le.1
    · let e' : Fin 2 ↪ Fin 4 := ⟨![1, 2], by decide⟩
      let e : Fin (Fintype.card (Fin 3) - 1) ↪ Fin 4 := σ2.symm.toEmbedding.trans e'
      have he'0 : e' 0 = 1 := rfl
      have he'1 : e' 1 = 2 := rfl
      have he_act : (A.submatrix e id) *ᵥ ![0, 1, 2] = 0 := by
        ext i
        change (A.submatrix e id *ᵥ ![0, 1, 2]) i = 0
        have he_eq : e i = e' (σ2.symm i) := rfl
        rcases fin2_cases (σ2.symm i) with h0 | h1
        · have hrow : e i = 1 := by rw [he_eq, h0, he'0]
          simp [A, hrow, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        · have hrow : e i = 2 := by rw [he_eq, h1, he'1]
          simp [A, hrow, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have he'_gcd : (A.submatrix e' id).minorGcd.natAbs = 3 := by
        have h3dvd : (3 : ℤ) ∣ (A.submatrix e' id).minorGcd := by
          rw [Matrix.dvd_minorGcd_iff]
          intro c
          have hc_ne : c 0 ≠ c 1 := fun h01 ↦ by exact absurd (c.injective h01) (by decide)
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, id_eq]
          rw [he'0, he'1]
          rcases fin3_cases (c 0) with h0 | h0 | h0 <;>
            rcases fin3_cases (c 1) with h1 | h1 | h1 <;>
            simp [h0, h1] at hc_ne <;>
            · rw [h0, h1]; simp [A]
        let c : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
        have hc0 : c 0 = 0 := rfl
        have hc1 : c 1 = 2 := rfl
        have hdvd3 := Matrix.minorGcd_dvd (A.submatrix e' id) c
        have hdet : ((A.submatrix e' id).submatrix id c).det = -3 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, id_eq]
          rw [he'0, he'1, hc0, hc1]
          simp [A]
        rw [hdet] at hdvd3
        have h1 : (A.submatrix e' id).minorGcd.natAbs ≤ 3 :=
          (Int.natAbs_le_of_dvd_ne_zero hdvd3 (by decide)).trans_eq (by decide)
        have hne0 : (A.submatrix e' id).minorGcd ≠ 0 := by
          intro h0
          rw [Matrix.minorGcd_eq_zero_iff] at h0
          have hc := h0 c
          rw [Matrix.det_fin_two] at hc
          simp only [Matrix.submatrix_apply, id_eq] at hc
          rw [he'0, he'1, hc0, hc1] at hc
          simp [A] at hc
        have h2 : 3 ≤ (A.submatrix e' id).minorGcd.natAbs := by
          simpa using Int.natAbs_le_of_dvd_ne_zero h3dvd hne0
        omega
      have he_gcd : (A.submatrix e id).minorGcd.natAbs = 3 := by
        have hsub : e' = σ2.toEmbedding.trans e := by
          ext i; simp [e]
        rw [hsub, minorGcd_submatrix_equiv_left] at he'_gcd
        exact he'_gcd
      conv_lhs => rw [← he_gcd]
      classical
      let φ : (Fin (Fintype.card (Fin 3) - 1) ↪ Fin 4) → ℕ :=
        fun e' ↦ (A.submatrix e' id).minorGcd.natAbs
      rw [Matrix.rayScaleFactor_def]
      exact Finset.le_sup (f := φ) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_act⟩)
  have hnot_norm : (![0, 2, 4] : Fin 3 → ℤ) ∉ A.normalizedRayGens := by
    rw [Matrix.mem_normalizedRayGens_iff]
    rintro ⟨r, hr, heq⟩
    have hg := congrArg Matrix.intVecGcd heq
    rw [Matrix.intVecGcd_rayScaleFactor_smul hr] at hg
    have hg2 : Matrix.intVecGcd (![0, 2, 4] : Fin 3 → ℤ) = 2 := by
      refine Nat.dvd_antisymm ?_ ?_
      · have hd := Matrix.intVecGcd_dvd (![0, 2, 4] : Fin 3 → ℤ) 1
        exact Int.ofNat_dvd_left.mp (by simpa using hd)
      · rw [Matrix.dvd_intVecGcd_iff]
        intro i; fin_cases i <;> decide
    have hs2 : A.rayScaleFactor r = 2 := hg.trans hg2
    rw [hs2] at heq
    have hr_eq : r = ![0, 1, 2] := funext fun i ↦ by
      have hi := congrFun heq i
      fin_cases i <;> simp at hi ⊢ <;> omega
    rw [hr_eq, hs_full] at hs2
    exact absurd hs2 (by decide)
  have hmem_norm : (![0, 3, 6] : Fin 3 → ℤ) ∈ A.normalizedRayGens := by
    rw [Matrix.mem_normalizedRayGens_iff]
    refine ⟨![0, 1, 2], hr_prim, ?_⟩
    rw [hs_full]
    ext i; fin_cases i <;> decide
  exact ⟨hrank, hhb, hact, hH, hrTail_prim, hs_tail, hr_prim, hs_full,
    by rw [hH, hs_tail, hs_full]; decide, hnot_norm, hmem_norm⟩

end ScalingCounterexample

end Papers.arxiv_2110_02893
