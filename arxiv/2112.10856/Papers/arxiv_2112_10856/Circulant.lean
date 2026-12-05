module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Mariela Morillas, "Expressions and
   characterizations for the Moore-Penrose inverse", arXiv:2112.10856,
   https://arxiv.org/abs/2112.10856, DOI: https://doi.org/10.13001/ela.2023.7315. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10856.CirculantTwoTerm
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourier Diagonalization and Sum Formulas for Circulant Pseudoinverses

Formalization of the second half of Section 4 ("Moore--Penrose inverse of circulant matrices")
from Patricia Mariela Morillas, "Expressions and characterizations for the Moore--Penrose inverse"
(`arXiv:2112.10856`, `main.tex`, lines 1134--1258). All theorems
hold under standard Lean axioms. (Shift algebra, `R MPI rol`, `L circ 2,0,1, ...,1`,
`P MPI circulant dos`, and Formalization Note 1 live in
`Papers/arxiv_2112_10856/CirculantTwoTerm.lean`.)

## Main declarations

* Fourier diagonalization (`main.tex:1134-1143`):
  `morillasEig`, `vecSupport`, `morillasEig_eq_dftCirculantEigenvalue`, `morillasEig_circRho`,
  `vec_eq_inv_sqrt_smul_dftMatrix_mulVec`, `rowCirculant_eq_map_star_dftMatrix_mul_diagonal`,
  `pinv_diagonal`, `pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal`,
  `pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite`.
* Sum theorem (`T MPI expression sum circulant`, `main.tex:1151-1163`) and Formalization Note 2:
  `refuted_circulant_sum_pinv_of_disjoint_eig_rho`,
  `pinv_rowCirculant_sum_of_pairwise_disjoint_support`,
  `isUnit_rowCirculant_sum_of_pairwise_disjoint_support`,
  `inv_rowCirculant_sum_of_pairwise_disjoint_support`,
  `pinv_rowCirculant_sum_ofReal_of_disjoint_eig_rho`,
  `isUnit_rowCirculant_sum_ofReal_of_disjoint_eig_rho`,
  `pinv_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ`,
  `isUnit_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ`.
* Applications (`main.tex:1165-1257`):
  `Ex MPI circulant mas menos` (`ex_mpi_circulant_mas_menos`),
  `P MPI circulant suma cero` (`pinv_rowCirculant_eq_sub_mean_add_allOnes`,
  `pinv_rowCirculant_eq_add_const_sub_allOnes`), and
  `P MPI circulant abbb` (`circAbbbPat`, `circAbbb_mul_self`, `pinv_circAbbb_unit`,
  `pinv_circAbbbPat_alpha_beta`, `pinv_circAbbbPat`).
-/

public section

namespace Papers.arxiv_2112_10856

open scoped BigOperators ComplexOrder Matrix

section CirculantFourier

/-- Morillas's Fourier eigenvalue vector `λ = √n • Fᴴ *ᵥ c` (`E MPI circulant lambda c`,
`main.tex:1140`), where `F = Matrix.dftMatrix n` is complex symmetric (`Fᴴ = F.map star`). -/
noncomputable def morillasEig {n : ℕ} (c : Fin n → ℂ) : Fin n → ℂ :=
  (Real.sqrt n : ℂ) • ((Matrix.dftMatrix n)ᴴ *ᵥ c)

theorem morillasEig_def {n : ℕ} (c : Fin n → ℂ) :
    morillasEig c = (Real.sqrt n : ℂ) • ((Matrix.dftMatrix n)ᴴ *ᵥ c) := by rfl

@[simp, grind =]
theorem morillasEig_apply {n : ℕ} (c : Fin n → ℂ) (r : Fin n) :
    morillasEig c r = (Real.sqrt n : ℂ) * ((Matrix.dftMatrix n)ᴴ *ᵥ c) r := by rfl

@[simp]
theorem morillasEig_zero {n : ℕ} : morillasEig (0 : Fin n → ℂ) = 0 := by
  ext r; simp [morillasEig_apply, Matrix.mulVec_zero]

@[simp]
theorem morillasEig_add {n : ℕ} (c d : Fin n → ℂ) :
    morillasEig (c + d) = morillasEig c + morillasEig d := by
  ext r; simp [morillasEig_apply, Matrix.mulVec_add, mul_add]

@[simp]
theorem morillasEig_smul {n : ℕ} (z : ℂ) (c : Fin n → ℂ) :
    morillasEig (z • c) = z • morillasEig c := by
  ext r; simp [morillasEig_apply, Matrix.mulVec_smul]; ring

theorem morillasEig_sum {ι : Type*} (s : Finset ι) {n : ℕ} (c : ι → Fin n → ℂ) :
    morillasEig (∑ k ∈ s, c k) = ∑ k ∈ s, morillasEig (c k) := by
  ext r; simp [morillasEig_apply, Matrix.mulVec_sum, Finset.mul_sum]

/-- Index support `{r | x r ≠ 0}` of a finite vector `x : Fin n → R` (`main.tex:1148-1149`). -/
def vecSupport {R : Type*} {n : ℕ} [Zero R] (x : Fin n → R) : Set (Fin n) := {r | x r ≠ 0}

theorem vecSupport_def {R : Type*} {n : ℕ} [Zero R] (x : Fin n → R) :
    vecSupport x = {r | x r ≠ 0} := by rfl

@[simp, grind =]
theorem mem_vecSupport {R : Type*} {n : ℕ} [Zero R] (x : Fin n → R) (r : Fin n) :
    r ∈ vecSupport x ↔ x r ≠ 0 := by rfl

private lemma exp_pos_two_pi_I_mul_eq_neg {n : ℕ} (r j : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin n) : ℂ) * (j : ℂ) / (n : ℂ)) := by
  have : NeZero n := r.neZero
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hr : (r : ℕ) = 0
  · have hr0 : r = 0 := Fin.ext hr
    subst hr0; simp
  · have hrpos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr
    have hneg_val : ((-r : Fin n) : ℂ) = (n : ℂ) - (r : ℂ) := by
      rw [Fin.val_neg' r, Nat.mod_eq_of_lt (by omega), Nat.cast_sub r.isLt.le]
    rw [hneg_val, show -2 * Real.pi * Complex.I * ((n : ℂ) - (r : ℂ)) * (j : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hn0]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_conj_dft {n : ℕ} (a b : Fin n) :
    starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (n : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (n : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- Bridge between Morillas's Fourier eigenvalue `morillasEig c r` and
`Matrix.dftCirculantEigenvalue c (-r)`. -/
theorem morillasEig_eq_dftCirculantEigenvalue {n : ℕ} (c : Fin n → ℂ) (r : Fin n) :
    morillasEig c r = Matrix.dftCirculantEigenvalue c (-r) := by
  have : NeZero n := r.neZero
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [morillasEig_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Matrix.dftCirculantEigenvalue_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, RCLike.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, exp_conj_dft, ← exp_pos_two_pi_I_mul_eq_neg]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul, mul_comm _ (c j)]
  congr 2; ring

/-- Reversal in physical space negates the frequency index of `morillasEig` (`main.tex:1154`). -/
theorem morillasEig_circRho {n : ℕ} (c : Fin n → ℂ) (r : Fin n) :
    morillasEig (circRho c) r = morillasEig c (-r) := by
  rw [morillasEig_eq_dftCirculantEigenvalue, circRho_def,
    Matrix.dftCirculantEigenvalue_comp_neg, neg_neg, morillasEig_eq_dftCirculantEigenvalue]
  simp

/-- Inverse Fourier formula `c = (√n)⁻¹ • (F *ᵥ morillasEig c)` (`E MPI circulant lambda c`,
`main.tex:1141`). -/
theorem vec_eq_inv_sqrt_smul_dftMatrix_mulVec {n : ℕ} (c : Fin n → ℂ) :
    c = ((Real.sqrt n : ℂ)⁻¹) • (Matrix.dftMatrix n *ᵥ morillasEig c) := by
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    have hsqrt : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    rw [morillasEig_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.dftMatrix_mul_conjTranspose_self, Matrix.one_mulVec, smul_smul,
      inv_mul_cancel₀ hsqrt, one_smul]

theorem dftMatrix_map_star_eq_conjTranspose (n : ℕ) :
    (Matrix.dftMatrix n).map star = (Matrix.dftMatrix n)ᴴ := by
  ext i j
  rw [Matrix.map_apply, Matrix.conjTranspose_apply]
  have hsymm : Matrix.dftMatrix n i j = Matrix.dftMatrix n j i := by
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (Matrix.transpose_dftMatrix n) j) i
  rw [hsymm]

private lemma dftMatrix_map_star_mem_unitaryGroup (n : ℕ) [NeZero n] :
    (Matrix.dftMatrix n).map star ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [dftMatrix_map_star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.dftMatrix_conjTranspose_mul_self n

/-- Morillas's spectral factorization `rowCirculant c = F.map star * diagonal (morillasEig c) * F`
(`main.tex:1137`). -/
theorem rowCirculant_eq_map_star_dftMatrix_mul_diagonal {n : ℕ} [NeZero n] (c : Fin n → ℂ) :
    Matrix.rowCirculant c =
      (Matrix.dftMatrix n).map star * Matrix.diagonal (morillasEig c) * Matrix.dftMatrix n := by
  rw [Matrix.rowCirculant_eq_dftMatrix_mul_diagonal, dftMatrix_map_star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun r ↦ ?_).symm
  simp only [Equiv.neg_apply, Matrix.mul_diagonal, morillasEig_eq_dftCirculantEigenvalue]
  have h1 : (Matrix.dftMatrix n)ᴴ a r = Matrix.dftMatrix n a (-r) := by
    rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, Matrix.dftMatrix_apply,
      RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, exp_conj_dft,
      exp_pos_two_pi_I_mul_eq_neg]
    congr 2; ring
  have h2 : Matrix.dftMatrix n r b = (Matrix.dftMatrix n)ᴴ (-r) b := by
    rw [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, Matrix.dftMatrix_apply,
      RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, exp_conj_dft]
    congr 1
    conv_lhs => rw [← neg_neg r, ← exp_pos_two_pi_I_mul_eq_neg (-r) b]
    congr 1; ring
  rw [h1, h2]

/-- Explicit zero-guarded formula for the Moore--Penrose pseudoinverse of a diagonal matrix. -/
theorem pinv_diagonal {n : ℕ} (d : Fin n → ℂ) :
    (Matrix.diagonal d).pinv =
      Matrix.diagonal (fun r ↦ if d r = 0 then 0 else (d r)⁻¹) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h hdi
    · simp [hdi]
    · simp [hdi]
    · rfl
  · ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h hdi
    · simp [hdi]
    · simp [hdi]
    · rfl
  · rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_diagonal_iff]
    intro i; by_cases hd : d i = 0 <;> simp [hd]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.isHermitian_diagonal_iff]
    intro i; by_cases hd : d i = 0 <;> simp [hd]

/-- Morillas's Fourier pseudoinverse formula
`(rowCirculant c).pinv = F.map star * (diagonal (morillasEig c)).pinv * F`
(`main.tex:1138`, corresponding to `C† = \overline{F} Λ† F`). -/
theorem pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal {n : ℕ} [NeZero n] (c : Fin n → ℂ) :
    (Matrix.rowCirculant c).pinv =
      (Matrix.dftMatrix n).map star *
        (Matrix.diagonal (morillasEig c)).pinv * Matrix.dftMatrix n := by
  let U : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨(Matrix.dftMatrix n).map star, dftMatrix_map_star_mem_unitaryGroup n⟩
  have hU : (U : Matrix (Fin n) (Fin n) ℂ) = (Matrix.dftMatrix n).map star := rfl
  have hUadj : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = Matrix.dftMatrix n := by
    rw [hU, dftMatrix_map_star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h := Matrix.pinv_unitaryGroup_conj U U (Matrix.diagonal (morillasEig c))
  rw [hU, hUadj, ← rowCirculant_eq_map_star_dftMatrix_mul_diagonal] at h
  exact h

/-- Explicit zero-guarded entrywise Fourier pseudoinverse formula for a circulant matrix
(`main.tex:1138`). -/
theorem pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite {n : ℕ} [NeZero n]
    (c : Fin n → ℂ) :
    (Matrix.rowCirculant c).pinv =
      (Matrix.dftMatrix n).map star *
        Matrix.diagonal (fun r ↦ if morillasEig c r = 0 then 0 else (morillasEig c r)⁻¹) *
        Matrix.dftMatrix n := by
  rw [pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal, pinv_diagonal]

end CirculantFourier

section CirculantSumTheorem

private lemma diagonal_sum {ι α R : Type*} [DecidableEq α] [NonAssocSemiring R]
    (s : Finset ι) (f : ι → α → R) :
    Matrix.diagonal (∑ k ∈ s, f k) = ∑ k ∈ s, Matrix.diagonal (f k) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.sum_apply, Finset.sum_apply, h]

/-- Disproof of the literal `T MPI expression sum circulant` hypothesis (`main.tex:1151-1163`):
at `n = 3` and `K = 2`, complex vectors `c₁ = c₂ = (√3)⁻¹ • (F *ᵥ ![0, 1, 0])` satisfy
`supp(λ_k) ∩ supp(λ̃_{k'}) = ∅` for all `k ≠ k'`, yet `(rowCirculant (c₁ + c₂))† ≠ C₁† + C₂†`. -/
theorem refuted_circulant_sum_pinv_of_disjoint_eig_rho :
    ∃ c : Fin 2 → Fin 3 → ℂ,
      (∀ k k', k ≠ k' →
        Disjoint (vecSupport (morillasEig (c k)))
          (vecSupport (morillasEig (circRho (c k'))))) ∧
      (Matrix.rowCirculant (∑ k, c k)).pinv ≠
        ∑ k, (Matrix.rowCirculant (c k)).pinv := by
  let v : Fin 3 → ℂ := ![0, 1, 0]
  let c₀ : Fin 3 → ℂ := ((Real.sqrt 3 : ℂ)⁻¹) • (Matrix.dftMatrix 3 *ᵥ v)
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heig : morillasEig c₀ = v := by
    dsimp [c₀]
    rw [morillasEig_def, Nat.cast_ofNat, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec, smul_smul,
      mul_inv_cancel₀ hsqrt3, one_smul]
  have hrho : ∀ r : Fin 3, morillasEig (circRho c₀) r = v (-r) := fun r ↦ by
    rw [morillasEig_circRho, heig]
  refine ⟨fun _ ↦ c₀, fun k k' _ ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro r hr1 hr2
    rw [mem_vecSupport, heig] at hr1
    rw [mem_vecSupport, hrho] at hr2
    fin_cases r <;> simp [v] at hr1 hr2
  · have hsum_c : ∑ _k : Fin 2, c₀ = (2 : ℂ) • c₀ := by simp [two_smul]
    rw [hsum_c, pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite] at h
    simp only [Fin.sum_univ_two, pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite,
      morillasEig_smul, heig] at h
    have hconj := congrArg (fun M ↦ Matrix.dftMatrix 3 * M * (Matrix.dftMatrix 3).map star) h
    have hU1 : Matrix.dftMatrix 3 * (Matrix.dftMatrix 3).map star = 1 := by
      rw [dftMatrix_map_star_eq_conjTranspose]; exact Matrix.dftMatrix_mul_conjTranspose_self 3
    have hstrip : ∀ D : Matrix (Fin 3) (Fin 3) ℂ,
        Matrix.dftMatrix 3 * ((Matrix.dftMatrix 3).map star * D * Matrix.dftMatrix 3) *
          (Matrix.dftMatrix 3).map star = D := fun D ↦ by
      calc Matrix.dftMatrix 3 * ((Matrix.dftMatrix 3).map star * D * Matrix.dftMatrix 3) *
            (Matrix.dftMatrix 3).map star
          = (Matrix.dftMatrix 3 * (Matrix.dftMatrix 3).map star) * D *
              (Matrix.dftMatrix 3 * (Matrix.dftMatrix 3).map star) := by
            simp only [Matrix.mul_assoc]
        _ = D := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, hstrip, hstrip] at hconj
    have h11 := congrFun (congrFun hconj 1) 1
    simp only [Matrix.diagonal_apply, Matrix.add_apply, v, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h11
    norm_num at h11

/-- Sharp repair of `T MPI expression sum circulant` (`main.tex:1151-1163`):
pairwise disjoint eigenvalue supports `supp(λ_k) ∩ supp(λ_{k'}) = ∅` (`k ≠ k'`) imply
`(rowCirculant (∑ k, c k))† = ∑ k, (rowCirculant (c k))†`. -/
theorem pinv_rowCirculant_sum_of_pairwise_disjoint_support {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (c : ι → Fin n → ℂ)
    (hdisj : Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k'))))) :
    (Matrix.rowCirculant (∑ k, c k)).pinv = ∑ k, (Matrix.rowCirculant (c k)).pinv := by
  rw [pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite]
  simp_rw [pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite, ← Matrix.sum_mul,
    ← Matrix.mul_sum, ← diagonal_sum Finset.univ, morillasEig_sum]
  congr 3; ext r
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases hex : ∃ k₀ : ι, morillasEig (c k₀) r ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hzero : ∀ k : ι, k ≠ k₀ → morillasEig (c k) r = 0 := fun k hk ↦ by
      by_contra hne
      exact (Set.disjoint_left.mp (hdisj hk)) hne hk₀
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero k hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp only [hzero k hk, ↓reduceIte])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  · push Not at hex
    simp only [hex, ↓reduceIte, Finset.sum_const_zero]

private lemma sum_morillasEig_ne_zero_of_disjoint_univ {ι : Type*} [Fintype ι]
    {n : ℕ} (c : ι → Fin n → ℂ)
    (hdisj : Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) (r : Fin n) :
    ∑ k, morillasEig (c k) r ≠ 0 := by
  have hr : r ∈ (⋃ k, vecSupport (morillasEig (c k))) := huniv ▸ Set.mem_univ r
  rw [Set.mem_iUnion] at hr
  obtain ⟨k₀, hk₀⟩ := hr
  have hzero : ∀ k : ι, k ≠ k₀ → morillasEig (c k) r = 0 := fun k hk ↦ by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hk)) hne hk₀
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hzero k hk)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact hk₀

private lemma conj_dft_mul_conj_dft {n : ℕ} [NeZero n] (D₁ D₂ : Matrix (Fin n) (Fin n) ℂ) :
    ((Matrix.dftMatrix n).map star * D₁ * Matrix.dftMatrix n) *
        ((Matrix.dftMatrix n).map star * D₂ * Matrix.dftMatrix n) =
      (Matrix.dftMatrix n).map star * (D₁ * D₂) * Matrix.dftMatrix n := by
  have hU2 : Matrix.dftMatrix n * (Matrix.dftMatrix n).map star = 1 := by
    rw [dftMatrix_map_star_eq_conjTranspose]; exact Matrix.dftMatrix_mul_conjTranspose_self n
  calc ((Matrix.dftMatrix n).map star * D₁ * Matrix.dftMatrix n) *
        ((Matrix.dftMatrix n).map star * D₂ * Matrix.dftMatrix n)
      = (Matrix.dftMatrix n).map star *
          (D₁ * ((Matrix.dftMatrix n * (Matrix.dftMatrix n).map star) * D₂)) *
          Matrix.dftMatrix n := by simp only [Matrix.mul_assoc]
    _ = (Matrix.dftMatrix n).map star * (D₁ * D₂) * Matrix.dftMatrix n := by
        rw [hU2, Matrix.one_mul]

/-- Invertibility part of `T MPI expression sum circulant` under sharp eigenvalue support
disjointness and `⋃ k, supp(λ_k) = Fin n`. -/
theorem isUnit_rowCirculant_sum_of_pairwise_disjoint_support {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (c : ι → Fin n → ℂ)
    (hdisj : Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) :
    IsUnit (Matrix.rowCirculant (∑ k, c k)) := by
  let S := Matrix.rowCirculant (∑ k, c k)
  let T := S.pinv
  have hU1 : (Matrix.dftMatrix n).map star * Matrix.dftMatrix n = 1 := by
    rw [dftMatrix_map_star_eq_conjTranspose]; exact Matrix.dftMatrix_conjTranspose_mul_self n
  have hdiag : ∀ r : Fin n,
      morillasEig (∑ k, c k) r *
        (if morillasEig (∑ k, c k) r = 0 then 0 else (morillasEig (∑ k, c k) r)⁻¹) = 1 :=
    fun r ↦ by
      have hne : morillasEig (∑ k, c k) r ≠ 0 := by
        rw [morillasEig_sum, Finset.sum_apply]
        exact sum_morillasEig_ne_zero_of_disjoint_univ c hdisj huniv r
      simp only [hne, ↓reduceIte, mul_inv_cancel₀ hne]
  have hdiag_one : ∀ d₁ d₂ : Fin n → ℂ, (∀ r, d₁ r * d₂ r = 1) →
      Matrix.diagonal d₁ * Matrix.diagonal d₂ = 1 := fun d₁ d₂ h ↦ by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, h]
  have hST : S * T = 1 := by
    dsimp [S, T]
    rw [pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite,
      rowCirculant_eq_map_star_dftMatrix_mul_diagonal, conj_dft_mul_conj_dft,
      hdiag_one _ _ hdiag, Matrix.mul_one, hU1]
  have hTS : T * S = 1 := by
    dsimp [S, T]
    rw [pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite,
      rowCirculant_eq_map_star_dftMatrix_mul_diagonal, conj_dft_mul_conj_dft,
      hdiag_one _ _ (fun r ↦ by rw [mul_comm]; exact hdiag r), Matrix.mul_one, hU1]
  exact ⟨⟨S, T, hST, hTS⟩, rfl⟩

/-- Explicit inverse formula when `⋃ k, supp(λ_k) = Fin n` and supports are pairwise disjoint. -/
theorem inv_rowCirculant_sum_of_pairwise_disjoint_support {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (c : ι → Fin n → ℂ)
    (hdisj : Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) :
    (Matrix.rowCirculant (∑ k, c k))⁻¹ = ∑ k, (Matrix.rowCirculant (c k)).pinv := by
  have hunit := isUnit_rowCirculant_sum_of_pairwise_disjoint_support c hdisj huniv
  have hmul : Matrix.rowCirculant (∑ k, c k) * (Matrix.rowCirculant (∑ k, c k)).pinv = 1 := by
    have hinv_eq : (Matrix.rowCirculant (∑ k, c k)).pinv =
        (Matrix.rowCirculant (∑ k, c k))⁻¹ := by
      have hu : IsUnit (Matrix.rowCirculant (∑ k, c k)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hunit
      refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
      rw [Matrix.isMoorePenroseInverse_iff]
      have hlr : Matrix.rowCirculant (∑ k, c k) * (Matrix.rowCirculant (∑ k, c k))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ hu
      have hrl : (Matrix.rowCirculant (∑ k, c k))⁻¹ * Matrix.rowCirculant (∑ k, c k) = 1 :=
        Matrix.nonsing_inv_mul _ hu
      refine ⟨by rw [hlr, Matrix.one_mul], by rw [hrl, Matrix.one_mul],
        hlr ▸ Matrix.isHermitian_one, hrl ▸ Matrix.isHermitian_one⟩
    rw [hinv_eq, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
  rw [← pinv_rowCirculant_sum_of_pairwise_disjoint_support c hdisj]
  exact Matrix.inv_eq_right_inv hmul

private lemma morillasEig_circRho_ofReal {n : ℕ} (a : Fin n → ℝ) (r : Fin n) :
    morillasEig (circRho (Complex.ofReal ∘ a)) r = star (morillasEig (Complex.ofReal ∘ a) r) := by
  rw [morillasEig_circRho, morillasEig_eq_dftCirculantEigenvalue,
    morillasEig_eq_dftCirculantEigenvalue, neg_neg, Matrix.star_dftCirculantEigenvalue, neg_neg]
  congr 1; ext j; simp

private lemma pairwise_disjoint_ofReal_of_rho {ι : Type*} {n : ℕ} (a : ι → Fin n → ℝ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (Complex.ofReal ∘ a k)))
        (vecSupport (morillasEig (circRho (Complex.ofReal ∘ a k'))))) :
    Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (Complex.ofReal ∘ a k)))
        (vecSupport (morillasEig (Complex.ofReal ∘ a k')))) := by
  intro k k' hk
  have hsupp : vecSupport (morillasEig (circRho (Complex.ofReal ∘ a k'))) =
      vecSupport (morillasEig (Complex.ofReal ∘ a k')) := by
    ext r
    simp only [mem_vecSupport, morillasEig_circRho_ofReal, star_ne_zero]
  simpa only [hsupp] using hdisj k k' hk

/-- Literal `T MPI expression sum circulant` holds for all **real** circulant families. -/
theorem pinv_rowCirculant_sum_ofReal_of_disjoint_eig_rho {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (a : ι → Fin n → ℝ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (Complex.ofReal ∘ a k)))
        (vecSupport (morillasEig (circRho (Complex.ofReal ∘ a k'))))) :
    (Matrix.rowCirculant (∑ k, (Complex.ofReal ∘ a k))).pinv =
      ∑ k, (Matrix.rowCirculant (Complex.ofReal ∘ a k)).pinv :=
  pinv_rowCirculant_sum_of_pairwise_disjoint_support (fun k ↦ Complex.ofReal ∘ a k)
    (pairwise_disjoint_ofReal_of_rho a hdisj)

/-- Invertibility part of `T MPI expression sum circulant` for real circulant families. -/
theorem isUnit_rowCirculant_sum_ofReal_of_disjoint_eig_rho {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (a : ι → Fin n → ℝ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (Complex.ofReal ∘ a k)))
        (vecSupport (morillasEig (circRho (Complex.ofReal ∘ a k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (Complex.ofReal ∘ a k))) = Set.univ) :
    IsUnit (Matrix.rowCirculant (∑ k, (Complex.ofReal ∘ a k))) :=
  isUnit_rowCirculant_sum_of_pairwise_disjoint_support (fun k ↦ Complex.ofReal ∘ a k)
    (pairwise_disjoint_ofReal_of_rho a hdisj) huniv

private lemma pairwise_disjoint_of_rho_of_iUnion_univ {ι : Type*} {n : ℕ} (c : ι → Fin n → ℂ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (circRho (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) :
    Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k')))) := by
  intro k k' hk
  rw [Set.disjoint_left]
  intro r hrk hrk'
  have hneg : -r ∈ (⋃ m, vecSupport (morillasEig (c m))) := huniv ▸ Set.mem_univ (-r)
  rw [Set.mem_iUnion] at hneg
  obtain ⟨m, hm⟩ := hneg
  have hm_rho : r ∈ vecSupport (morillasEig (circRho (c m))) := by
    rw [mem_vecSupport, morillasEig_circRho]; exact hm
  by_cases hmk : k = m
  · subst hmk
    exact (Set.disjoint_left.mp (hdisj k' k hk.symm)) hrk' hm_rho
  · exact (Set.disjoint_left.mp (hdisj k m hmk)) hrk hm_rho

/-- Under the literal `ρ` disjointness condition PLUS full union `⋃ k, supp(λ_k) = Fin n`,
`T MPI expression sum circulant` holds literally for arbitrary **complex** vectors `c k`. -/
theorem pinv_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (c : ι → Fin n → ℂ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (circRho (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) :
    (Matrix.rowCirculant (∑ k, c k)).pinv = ∑ k, (Matrix.rowCirculant (c k)).pinv :=
  pinv_rowCirculant_sum_of_pairwise_disjoint_support c
    (pairwise_disjoint_of_rho_of_iUnion_univ c hdisj huniv)

/-- Invertibility and explicit inverse under literal `ρ` disjointness + full union. -/
theorem isUnit_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ {ι : Type*} [Fintype ι]
    {n : ℕ} [NeZero n] (c : ι → Fin n → ℂ)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (circRho (c k')))))
    (huniv : (⋃ k, vecSupport (morillasEig (c k))) = Set.univ) :
    IsUnit (Matrix.rowCirculant (∑ k, c k)) ∧
      (Matrix.rowCirculant (∑ k, c k))⁻¹ = ∑ k, (Matrix.rowCirculant (c k)).pinv :=
  ⟨isUnit_rowCirculant_sum_of_pairwise_disjoint_support c
      (pairwise_disjoint_of_rho_of_iUnion_univ c hdisj huniv) huniv,
    inv_rowCirculant_sum_of_pairwise_disjoint_support c
      (pairwise_disjoint_of_rho_of_iUnion_univ c hdisj huniv) huniv⟩

end CirculantSumTheorem

section CirculantApplications

private lemma exp_two_pi_I_fin_add_one {n : ℕ} [NeZero n] (r l₀ : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((l₀ + 1 : Fin n) : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((l₀ : ℂ) + 1) / (n : ℂ)) := by
  by_cases hn1 : n = 1
  · subst hn1; simp [Subsingleton.elim r 0]
  · have hn2 : 1 < n := Nat.lt_of_le_of_ne (NeZero.pos n) (Ne.symm hn1)
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have h1val : ((1 : Fin n) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt hn2]
    let q : ℕ := ((l₀ : ℕ) + 1) / n
    have hmod : (((l₀ + 1 : Fin n) : ℕ) : ℤ) = (l₀ : ℤ) + 1 - (n : ℤ) * (q : ℤ) := by
      have hdiv : (n : ℤ) * (q : ℤ) + ((((l₀ : ℕ) + 1) % n : ℕ) : ℤ) = (l₀ : ℤ) + 1 := by
        exact_mod_cast Nat.div_add_mod ((l₀ : ℕ) + 1) n
      rw [Fin.val_add, h1val]
      omega
    have hmul : 2 * Real.pi * Complex.I * (r : ℂ) * ((l₀ + 1 : Fin n) : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (r : ℂ) * ((l₀ : ℂ) + 1) / (n : ℂ) +
          ((-(r : ℤ) * (q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hc : (((l₀ + 1 : Fin n) : ℕ) : ℂ) = (l₀ : ℂ) + 1 - (n : ℂ) * (q : ℂ) := by
        exact_mod_cast hmod
      rw [hc]; push_cast; field_simp [hn0]; ring
    rw [hmul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_two_pi_I_div_eq_neg_one_iff {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) (r : Fin n) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) = -1 ↔
      r = ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro hexp
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ) -
        Real.pi * Complex.I) = 1 := by
      rw [Complex.exp_sub, hexp, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hdiv : (r : ℂ) / (n : ℂ) - 1 / 2 = (m : ℂ) :=
      mul_left_cancel₀ h2piI <| by linear_combination hm
    have hint : (2 * (r : ℤ) - (n : ℤ) : ℤ) = 2 * (n : ℤ) * m := by
      exact_mod_cast (show 2 * (r : ℂ) - (n : ℂ) = 2 * (n : ℂ) * (m : ℂ) by
        calc 2 * (r : ℂ) - (n : ℂ) = 2 * (n : ℂ) * ((r : ℂ) / (n : ℂ) - 1 / 2) := by
              field_simp [hn0]
          _ = 2 * (n : ℂ) * (m : ℂ) := by rw [hdiv])
    have hr_lt : (r : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr r.isLt
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    have hm0 : m = 0 := by
      rcases le_or_gt m (-1) with hm1 | hm1
      · nlinarith
      · rcases le_or_gt 1 m with hm2 | hm2
        · nlinarith
        · omega
    subst hm0
    ext; dsimp; omega
  · intro hr
    subst hr
    obtain ⟨k, hk⟩ := hn
    have hhalf : ((n / 2 : ℕ) : ℂ) = (n : ℂ) / 2 := by
      rw [show n / 2 = k by omega, show n = 2 * k by omega]
      push_cast; ring
    rw [show ((⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ : Fin n) : ℂ) = (n / 2 : ℕ) from
          rfl,
      hhalf, show 2 * Real.pi * Complex.I * ((n : ℂ) / 2) / (n : ℂ) = Real.pi * Complex.I by
        field_simp [hn0],
      Complex.exp_pi_mul_I]

private lemma exp_neg_two_pi_I_fin_eq_pos {n : ℕ} (r j : Fin n) :
    Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin n) : ℂ) * (j : ℂ) / (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) :=
  (exp_pos_two_pi_I_mul_eq_neg r j).symm

private lemma neg_one_pow_fin_sub {n : ℕ} (hn : Even n) (i j : Fin n) :
    (-1 : ℂ) ^ ((j - i : Fin n) : ℕ) = (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ) := by
  have hsq : ∀ m : ℕ, (-1 : ℂ) ^ (2 * m) = 1 := fun m ↦ by rw [pow_mul]; simp
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rw [Fin.coe_sub_iff_le.mpr hij]
    have hmul : (-1 : ℂ) ^ ((j : ℕ) - (i : ℕ)) * (-1 : ℂ) ^ (2 * (i : ℕ)) =
        (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    simpa [hsq (i : ℕ)] using hmul
  · have hji : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_le hij
    rw [Fin.coe_sub_iff_lt.mpr hji]
    obtain ⟨m, rfl⟩ := hn
    have hmul : (-1 : ℂ) ^ (m + m + (j : ℕ) - (i : ℕ)) * (-1 : ℂ) ^ (2 * (i : ℕ)) =
        (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (i : ℕ) := by
      rw [← pow_add, ← pow_add]
      have hsub : m + m + (j : ℕ) - (i : ℕ) + 2 * (i : ℕ) =
          2 * m + ((j : ℕ) + (i : ℕ)) := by
        have := i.isLt; omega
      rw [hsub, pow_add, hsq m, one_mul]
    simpa [hsq (i : ℕ)] using hmul

/-- `Ex MPI circulant mas menos` (`main.tex:1165-1188`): for even `n ≥ 2`, nonzero `α, β : ℂ`,
`l₀ : Fin n`, `c_α k = α * (-1)^k`, and `c_β` equal to `β` at `l₀, l₀ + 1` and `0` elsewhere:
their Fourier supports partition `Fin n`, `rowCirculant (c_α + c_β)` is invertible with inverse
`(rowCirculant c_α)† + (rowCirculant c_β)†`, and both pseudoinverses match Morillas's closed
forms. -/
theorem ex_mpi_circulant_mas_menos {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (hn : Even n)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (l₀ : Fin n) :
    let c_α : Fin n → ℂ := fun k ↦ α * (-1 : ℂ) ^ (k : ℕ)
    let c_β : Fin n → ℂ := fun k ↦ if k = l₀ then β else if k = l₀ + 1 then β else 0
    let r₀ : Fin n := ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩
    vecSupport (morillasEig c_α) = {r₀} ∧
      vecSupport (morillasEig c_β) = ({r₀} : Set (Fin n))ᶜ ∧
      IsUnit (Matrix.rowCirculant (c_α + c_β)) ∧
      (Matrix.rowCirculant (c_α + c_β))⁻¹ =
        (Matrix.rowCirculant c_α).pinv + (Matrix.rowCirculant c_β).pinv ∧
      (Matrix.rowCirculant c_α).pinv =
        (α * (n : ℂ) ^ 2)⁻¹ • Matrix.rowCirculant (fun k : Fin n ↦ (-1 : ℂ) ^ (k : ℕ)) ∧
      (Matrix.rowCirculant c_β).pinv =
        β⁻¹ • (1 + circShift ℂ n).pinv * circShift ℂ n ^ ((n - (l₀ : ℕ)) % n) := by
  intro c_α c_β r₀
  have h10 : (1 : Fin n) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this
  have hl_ne : l₀ ≠ l₀ + 1 := fun h ↦ h10 (by simpa using congrArg (· - l₀) h.symm)
  have heig_beta : ∀ r : Fin n, morillasEig c_β r =
      β * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l₀ : ℂ) / (n : ℂ)) *
        (1 + Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))) := fun r ↦ by
    rw [morillasEig_eq_dftCirculantEigenvalue, Matrix.dftCirculantEigenvalue_def]
    have hsplit : (∑ j : Fin n, c_β j *
        Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin n) : ℂ) * (j : ℂ) / (n : ℂ))) =
        c_β l₀ *
          Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin n) : ℂ) * (l₀ : ℂ) / (n : ℂ)) +
        c_β (l₀ + 1) *
          Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin n) : ℂ) * ((l₀ + 1 : Fin n) : ℂ) /
            (n : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
        Finset.sum_eq_single (l₀ + 1)]
      · intro j hj hjl1
        have hjl0 : j ≠ l₀ := (Finset.mem_erase.mp hj).1
        simp [c_β, hjl0, hjl1]
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hl_ne.symm, Finset.mem_univ _⟩) h
    rw [hsplit]
    simp only [c_β, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hl_ne.symm,
      exp_neg_two_pi_I_fin_eq_pos, exp_two_pi_I_fin_add_one]
    have hexp_add :
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * ((l₀ : ℂ) + 1) / (n : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (l₀ : ℂ) / (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_add]; ring
  have hsupp_beta : vecSupport (morillasEig c_β) = ({r₀} : Set (Fin n))ᶜ := by
    ext r
    simp only [mem_vecSupport, Set.mem_compl_iff, Set.mem_singleton_iff, heig_beta,
      ne_eq, mul_eq_zero, hβ, Complex.exp_ne_zero, or_self, false_or]
    rw [add_eq_zero_iff_neg_eq, eq_comm, exp_two_pi_I_div_eq_neg_one_iff hn2 hn r]
  have heig_alpha : ∀ r : Fin n,
      morillasEig c_α r = if r = r₀ then α * (n : ℂ) else 0 := fun r ↦ by
    rw [morillasEig_eq_dftCirculantEigenvalue, Matrix.dftCirculantEigenvalue_def]
    simp_rw [c_α, exp_neg_two_pi_I_fin_eq_pos]
    set ω : ℂ := -Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ))
    have hterm : ∀ j : Fin n,
        α * (-1 : ℂ) ^ (j : ℕ) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (n : ℂ)) =
        α * ω ^ (j : ℕ) := fun j ↦ by
      dsimp [ω]
      conv_rhs => rw [neg_pow, ← Complex.exp_nat_mul]
      rw [← mul_assoc]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    split_ifs with hr
    · have hω1 : ω = 1 := by
        dsimp [ω]; rw [(exp_two_pi_I_div_eq_neg_one_iff hn2 hn r).mpr hr, neg_neg]
      simp [hω1]
    · have hωne : ω ≠ 1 := fun h1 ↦ hr <| (exp_two_pi_I_div_eq_neg_one_iff hn2 hn r).mp <| by
        dsimp [ω] at h1; linear_combination -h1
      have hωn : ω ^ n = 1 := by
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [ω]
        rw [neg_pow, hn.neg_one_pow, one_mul, ← Complex.exp_nat_mul,
          show (n : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) =
            ((r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn0],
          Complex.exp_int_mul_two_pi_mul_I]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) n, geom_sum_eq hωne, hωn, sub_self, zero_div,
        mul_zero]
  have hsupp_alpha : vecSupport (morillasEig c_α) = {r₀} := by
    ext r
    simp only [mem_vecSupport, Set.mem_singleton_iff, heig_alpha]
    split_ifs with hr
    · simp [hr, hα, show n ≠ 0 by omega]
    · simp [hr]
  let c : Bool → Fin n → ℂ := fun b ↦ cond b c_α c_β
  have hsum_c : ∑ b : Bool, c b = c_α + c_β := by simp [c]
  have hdisj : Pairwise (fun k k' ↦
      Disjoint (vecSupport (morillasEig (c k))) (vecSupport (morillasEig (c k')))) := by
    intro k k' hk
    cases k <;> cases k'
    · exact absurd rfl hk
    · simp [c, hsupp_alpha, hsupp_beta]
    · simp [c, hsupp_alpha, hsupp_beta]
    · exact absurd rfl hk
  have huniv : (⋃ b : Bool, vecSupport (morillasEig (c b))) = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Bool.exists_bool, Set.mem_univ, iff_true, c, Bool.cond_false,
      Bool.cond_true, hsupp_alpha, hsupp_beta]
    by_cases hr : r = r₀ <;> simp [hr]
  have hunit := isUnit_rowCirculant_sum_of_pairwise_disjoint_support c hdisj huniv
  have hinv := inv_rowCirculant_sum_of_pairwise_disjoint_support c hdisj huniv
  rw [hsum_c] at hunit hinv
  simp only [Fintype.sum_bool, c, Bool.cond_true, Bool.cond_false] at hinv
  have hpinv_alpha : (Matrix.rowCirculant c_α).pinv =
      (α * (n : ℂ) ^ 2)⁻¹ • Matrix.rowCirculant (fun k : Fin n ↦ (-1 : ℂ) ^ (k : ℕ)) := by
    let v : Fin n → ℂ := fun k ↦ (-1 : ℂ) ^ (k : ℕ)
    have hcirc_v : Matrix.vecMulVec v (star v) = Matrix.rowCirculant v := by
      ext i j
      simp [Matrix.vecMulVec_apply, Matrix.rowCirculant_apply, v, neg_one_pow_fin_sub hn]
      ring
    have hmat : Matrix.rowCirculant c_α = α • Matrix.vecMulVec v (star v) := by
      rw [hcirc_v, ← Matrix.rowCirculant_smul]; rfl
    rw [hmat, pinv_smul, pinv_vecMulVec_star, hcirc_v]
    have hnorm : ((∑ _i : Fin n, ‖v _i‖ ^ 2) * (∑ _j : Fin n, ‖v _j‖ ^ 2) : ℝ) = (n : ℝ) ^ 2 := by
      simp [v, sq]
    rw [hnorm]
    push_cast
    rw [smul_smul, ← mul_inv]
  have hpinv_beta : (Matrix.rowCirculant c_β).pinv =
      β⁻¹ • (1 + circShift ℂ n).pinv * circShift ℂ n ^ ((n - (l₀ : ℕ)) % n) := by
    have hcb : Matrix.rowCirculant c_β =
        circShift ℂ n ^ (l₀ : ℕ) * (β • (1 + circShift ℂ n)) := by
      rw [rowCirculant_eq_sum_smul_circShift_pow c_β]
      have hsum_beta : ∑ k : Fin n, c_β k • circShift ℂ n ^ (k : ℕ) =
          β • (circShift ℂ n ^ (l₀ : ℕ) + circShift ℂ n ^ ((l₀ : ℕ) + 1)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
          Finset.sum_eq_single (l₀ + 1)]
        · have hpow_l1 : circShift ℂ n ^ ((l₀ + 1 : Fin n) : ℕ) =
              circShift ℂ n ^ ((l₀ : ℕ) + 1) := by
            rw [circShift_pow_mod, Fin.val_add, Fin.val_one' n]
            by_cases hn1 : n = 1
            · omega
            · have hn2' : 1 < n := by omega
              rw [Nat.mod_eq_of_lt hn2', Nat.mod_mod, ← circShift_pow_mod]
          simp only [c_β, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hl_ne.symm,
            hpow_l1, smul_add]
        · intro j hj hjl1
          have hjl0 : j ≠ l₀ := (Finset.mem_erase.mp hj).1
          simp [c_β, hjl0, hjl1]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hl_ne.symm, Finset.mem_univ _⟩) h
      rw [hsum_beta, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, pow_succ]
    have hc_eq : β • (1 + circShift ℂ n) =
        Matrix.rowCirculant (Pi.single 0 β + Pi.single 1 β) := by
      rw [← Matrix.rowCirculant_single_one, circShift_def, ← Matrix.rowCirculant_add,
        ← Matrix.rowCirculant_smul]
      congr 1; ext k; simp [Pi.single_apply, mul_add]
    rw [hcb, hc_eq, pinv_circShift_pow_mul_rowCirculant, ← hc_eq, pinv_smul,
      Nat.mod_eq_of_lt l₀.isLt, circShift_pow_mod (R := ℂ) n (n - (l₀ : ℕ))]
  exact ⟨hsupp_alpha, hsupp_beta, hunit, hinv, hpinv_alpha, hpinv_beta⟩

private lemma morillasEig_const {n : ℕ} [NeZero n] (α : ℂ) (r : Fin n) :
    morillasEig (fun _ : Fin n ↦ α) r = if r = 0 then α * (n : ℂ) else 0 := by
  rw [morillasEig_eq_dftCirculantEigenvalue,
    show (fun _ : Fin n ↦ α) = α • (fun _ : Fin n ↦ (1 : ℂ)) by ext; simp,
    Matrix.dftCirculantEigenvalue_smul, Matrix.dftCirculantEigenvalue_const_one]
  simp only [neg_eq_zero]
  split_ifs <;> ring

private lemma pinv_smul_allOnes {n : ℕ} {α : ℂ} (hα : α ≠ 0) :
    (Matrix.rowCirculant (fun _ : Fin n ↦ α)).pinv =
      (α * (n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ))
        (fun _ : Fin n ↦ (1 : ℂ)) := by
  let e : Fin n → ℂ := fun _ ↦ 1
  have hrc : Matrix.rowCirculant (fun _ : Fin n ↦ α) = α • Matrix.vecMulVec e (star e) := by
    ext i j; simp [Matrix.rowCirculant_apply, Matrix.vecMulVec_apply, e]
  have hstar : star e = e := by ext; simp [e]
  have hnorm : ((∑ _i : Fin n, ‖e _i‖ ^ 2) * (∑ _j : Fin n, ‖e _j‖ ^ 2) : ℝ) =
      (n : ℝ) ^ 2 := by
    simp [e, sq]
  rw [hrc, pinv_smul_of_ne_zero hα, pinv_vecMulVec_star, hstar, hnorm]
  push_cast
  rw [smul_smul, ← mul_inv]

private lemma morillasEig_const_disjoint {n : ℕ} [NeZero n] (a : Fin n → ℂ)
    (ha0 : morillasEig a 0 = 0) (α : ℂ) :
    Pairwise (fun k k' : Bool ↦
      Disjoint (vecSupport (morillasEig (cond k a (fun _ ↦ α))))
        (vecSupport (morillasEig (cond k' a (fun _ ↦ α))))) := by
  have hdisj :
      Disjoint (vecSupport (morillasEig a)) (vecSupport (morillasEig (fun _ ↦ α))) := by
    rw [Set.disjoint_left]
    intro r hra hrb
    rw [mem_vecSupport, morillasEig_const] at hrb
    split_ifs at hrb with hr0
    · subst hr0; exact hra ha0
    · exact hrb rfl
  intro k k' hk
  cases k <;> cases k'
  · exact absurd rfl hk
  · exact hdisj.symm
  · exact hdisj
  · exact absurd rfl hk

/-- Part (i) of `P MPI circulant suma cero` (`main.tex:1198-1201`):
when `∑ j, c j ≠ 0`, subtracting the mean shifts `(rowCirculant c)†` by `(n ∑ c_j)⁻¹ e e^t`. -/
theorem pinv_rowCirculant_eq_sub_mean_add_allOnes {n : ℕ} [NeZero n] (c : Fin n → ℂ)
    (hs : ∑ j : Fin n, c j ≠ 0) :
    (Matrix.rowCirculant c).pinv =
      (Matrix.rowCirculant (fun j ↦ c j - (∑ i, c i) / (n : ℂ))).pinv +
        ((n : ℂ) * ∑ i, c i)⁻¹ • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ))
          (fun _ : Fin n ↦ (1 : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let s : ℂ := ∑ i, c i
  let a : Fin n → ℂ := fun j ↦ c j - s / (n : ℂ)
  have hsum_a : ∑ j : Fin n, a j = 0 := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn0]
    exact sub_self s
  have ha0 : morillasEig a 0 = 0 := by
    rw [morillasEig_eq_dftCirculantEigenvalue, neg_zero,
      Matrix.dftCirculantEigenvalue_apply_zero]
    exact hsum_a
  let f : Bool → Fin n → ℂ := fun t ↦ cond t a (fun _ ↦ s / (n : ℂ))
  have hsum_f : ∑ t : Bool, f t = c := by ext j; simp [f, a]
  have hpinv := pinv_rowCirculant_sum_of_pairwise_disjoint_support f
    (morillasEig_const_disjoint a ha0 (s / (n : ℂ)))
  rw [hsum_f] at hpinv
  simp only [Fintype.sum_bool, f, Bool.cond_true, Bool.cond_false] at hpinv
  rw [hpinv, pinv_smul_allOnes (div_ne_zero hs hn0)]
  congr 2; field_simp [hn0]

/-- Part (ii) of `P MPI circulant suma cero` (`main.tex:1202-1205`):
when `∑ j, c j = 0` and `α ≠ 0`, shifting by `α` shifts `(rowCirculant c)†` by
`-(n^2 α)⁻¹ e e^t`. -/
theorem pinv_rowCirculant_eq_add_const_sub_allOnes {n : ℕ} [NeZero n] (c : Fin n → ℂ)
    (hs : ∑ j : Fin n, c j = 0) {α : ℂ} (hα : α ≠ 0) :
    (Matrix.rowCirculant c).pinv =
      (Matrix.rowCirculant (fun j ↦ c j + α)).pinv -
        ((n : ℂ) ^ 2 * α)⁻¹ • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ))
          (fun _ : Fin n ↦ (1 : ℂ)) := by
  have hc0 : morillasEig c 0 = 0 := by
    rw [morillasEig_eq_dftCirculantEigenvalue, neg_zero,
      Matrix.dftCirculantEigenvalue_apply_zero]
    exact hs
  let f : Bool → Fin n → ℂ := fun t ↦ cond t c (fun _ ↦ α)
  have hsum_f : ∑ t : Bool, f t = fun j ↦ c j + α := by ext j; simp [f]
  have hpinv := pinv_rowCirculant_sum_of_pairwise_disjoint_support f
    (morillasEig_const_disjoint c hc0 α)
  rw [hsum_f] at hpinv
  simp only [Fintype.sum_bool, f, Bool.cond_true, Bool.cond_false] at hpinv
  rw [hpinv, pinv_smul_allOnes hα, mul_comm α ((n : ℂ) ^ 2), add_sub_cancel_right]

/-- Periodic `(a, b, ..., b)` vector of length `q * (k + 1)` with `a` at multiples of `k + 1`
and `k` copies of `b` between them (`P MPI circulant abbb`, `main.tex:1218-1236`). -/
def circAbbbPat (k q : ℕ) (a b : ℂ) : Fin (q * (k + 1)) → ℂ :=
  fun j ↦ if (j : ℕ) % (k + 1) = 0 then a else b

theorem circAbbbPat_def (k q : ℕ) (a b : ℂ) :
    circAbbbPat k q a b = fun j : Fin (q * (k + 1)) ↦
      if (j : ℕ) % (k + 1) = 0 then a else b := by rfl

@[simp, grind =]
theorem circAbbbPat_apply (k q : ℕ) (a b : ℂ) (j : Fin (q * (k + 1))) :
    circAbbbPat k q a b j = if (j : ℕ) % (k + 1) = 0 then a else b := by rfl

private lemma fin_sub_mod_eq_zero_iff {k q : ℕ} (hq : 0 < q) (l x : Fin (q * (k + 1))) :
    ((l - x : Fin (q * (k + 1))) : ℕ) % (k + 1) = 0 ↔
      (x : ℕ) % (k + 1) = (l : ℕ) % (k + 1) := by
  have _ : NeZero (q * (k + 1)) := ⟨Nat.mul_ne_zero hq.ne' (Nat.succ_ne_zero k)⟩
  by_cases hxl : (x : ℕ) ≤ (l : ℕ)
  · rw [Fin.coe_sub_iff_le.mpr hxl]
    constructor <;> intro h
    · exact (Nat.modEq_iff_dvd' hxl).mpr (Nat.dvd_of_mod_eq_zero h)
    · exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hxl).mp h)
  · have hlx : (l : ℕ) < (x : ℕ) := Nat.lt_of_not_le hxl
    rw [Fin.coe_sub_iff_lt.mpr hlx]
    have hle : (x : ℕ) ≤ q * (k + 1) + (l : ℕ) := by have := x.isLt; omega
    have hmod_add : (q * (k + 1) + (l : ℕ)) % (k + 1) = (l : ℕ) % (k + 1) := by
      simp [Nat.add_mod, Nat.mul_mod_left]
    constructor <;> intro h
    · have hdvd : k + 1 ∣ q * (k + 1) + (l : ℕ) - (x : ℕ) := Nat.dvd_of_mod_eq_zero h
      have hme := (Nat.modEq_iff_dvd' hle).mpr hdvd
      exact hme.trans hmod_add
    · have hme : (x : ℕ) ≡ q * (k + 1) + (l : ℕ) [MOD k + 1] := h.trans hmod_add.symm
      exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hle).mp hme)

private lemma sum_fin_mul_mod {k q : ℕ} (f : ℕ → ℂ) :
    (∑ j : Fin (q * (k + 1)), f ((j : ℕ) % (k + 1))) =
      (q : ℂ) * ∑ r : Fin (k + 1), f (r : ℕ) := by
  have hprod :
      (∑ j : Fin (q * (k + 1)), f ((j : ℕ) % (k + 1))) =
        ∑ p : Fin q × Fin (k + 1), f (p.2 : ℕ) := by
    refine (Fintype.sum_equiv (finProdFinEquiv (m := q) (n := k + 1)) _ _ fun p ↦ ?_).symm
    change f (p.2 : ℕ) = f (((p.2 : ℕ) + (k + 1) * (p.1 : ℕ)) % (k + 1))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  rw [hprod, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `C^2 = n • C` from Part (i) of `P MPI circulant abbb` (`main.tex:1228-1231`). -/
theorem circAbbb_mul_self {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    let C : Matrix (Fin (q * (k + 1))) (Fin (q * (k + 1))) ℂ :=
      Matrix.rowCirculant (circAbbbPat k q (k : ℂ) (-1))
    C * C = ((q * (k + 1) : ℕ) : ℂ) • C := by
  intro C
  have _ : NeZero (q * (k + 1)) := ⟨Nat.mul_ne_zero hq.ne' (Nat.succ_ne_zero k)⟩
  dsimp [C]
  rw [rowCirculant_mul, ← Matrix.rowCirculant_smul]
  congr 1; ext l
  simp only [Pi.smul_apply, smul_eq_mul, circAbbbPat_apply]
  have hrewrite :
      ∑ x : Fin (q * (k + 1)),
          (if (x : ℕ) % (k + 1) = 0 then (k : ℂ) else -1) *
            (if ((l - x : Fin (q * (k + 1))) : ℕ) % (k + 1) = 0 then (k : ℂ) else -1) =
        ∑ x : Fin (q * (k + 1)),
          (if (x : ℕ) % (k + 1) = 0 then (k : ℂ) else -1) *
            (if (x : ℕ) % (k + 1) = (l : ℕ) % (k + 1) then (k : ℂ) else -1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [fin_sub_mod_eq_zero_iff hq l x]
  have hprod := sum_fin_mul_mod (k := k) (q := q) fun m ↦
    (if m = 0 then (k : ℂ) else -1) * (if m = (l : ℕ) % (k + 1) then (k : ℂ) else -1)
  rw [hrewrite, hprod]
  let l₀ : Fin (k + 1) := ⟨(l : ℕ) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hl₀ : (l₀ : ℕ) = (l : ℕ) % (k + 1) := rfl
  have hsum_r :
      (∑ r : Fin (k + 1),
          (if (r : ℕ) = 0 then (k : ℂ) else -1) *
            (if (r : ℕ) = (l : ℕ) % (k + 1) then (k : ℂ) else -1)) =
        ((k : ℂ) + 1) * (if (l : ℕ) % (k + 1) = 0 then (k : ℂ) else -1) := by
    by_cases hl : (l : ℕ) % (k + 1) = 0
    · rw [hl]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      have hrest : ∑ r ∈ Finset.univ.erase (0 : Fin (k + 1)),
          (if (r : ℕ) = 0 then (k : ℂ) else -1) *
            (if (r : ℕ) = 0 then (k : ℂ) else -1) = (k : ℂ) := by
        have hterm : ∀ r ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (if (r : ℕ) = 0 then (k : ℂ) else -1) *
              (if (r : ℕ) = 0 then (k : ℂ) else -1) = 1 := fun r hr ↦ by
          have hr0 : (r : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          simp [hr0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      rw [hrest]; simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
      have hl₀0 : l₀ ≠ 0 := fun h ↦ hl (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hl₀0, Finset.mem_univ l₀⟩)]
      have h0_term : (if ((0 : Fin (k + 1)) : ℕ) = 0 then (k : ℂ) else -1) *
          (if ((0 : Fin (k + 1)) : ℕ) = (l : ℕ) % (k + 1) then (k : ℂ) else -1) =
          -(k : ℂ) := by
        simp [Ne.symm hl]
      have hl_term : (if (l₀ : ℕ) = 0 then (k : ℂ) else -1) *
          (if (l₀ : ℕ) = (l : ℕ) % (k + 1) then (k : ℂ) else -1) = -(k : ℂ) := by
        simp [hl₀, hl]
      have hcard : (((Finset.univ.erase (0 : Fin (k + 1))).erase l₀).card : ℂ) =
          (k : ℂ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hl₀0, Finset.mem_univ l₀⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
        simp only [Nat.add_sub_cancel]
        rw [Nat.cast_sub hk1, Nat.cast_one]
      have hrest : ∑ r ∈ (Finset.univ.erase (0 : Fin (k + 1))).erase l₀,
          (if (r : ℕ) = 0 then (k : ℂ) else -1) *
            (if (r : ℕ) = (l : ℕ) % (k + 1) then (k : ℂ) else -1) = (k : ℂ) - 1 := by
        have hterm : ∀ r ∈ (Finset.univ.erase (0 : Fin (k + 1))).erase l₀,
            (if (r : ℕ) = 0 then (k : ℂ) else -1) *
              (if (r : ℕ) = (l : ℕ) % (k + 1) then (k : ℂ) else -1) = 1 := fun r hr ↦ by
          have hrl : r ≠ l₀ := (Finset.mem_erase.mp hr).1
          have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hrv0 : (r : ℕ) ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hrvl : (r : ℕ) ≠ (l : ℕ) % (k + 1) := fun h ↦ hrl (Fin.ext h)
          simp [hrv0, hrvl]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
      rw [h0_term, hl_term, hrest]; ring
  rw [hsum_r]
  push_cast
  ring

/-- Part (i) of `P MPI circulant abbb` (`main.tex:1228-1231`):
`C = rowCirculant (circAbbbPat k q k (-1))` satisfies `C† = (n^2)⁻¹ • C`. -/
theorem pinv_circAbbb_unit {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    let C : Matrix (Fin (q * (k + 1))) (Fin (q * (k + 1))) ℂ :=
      Matrix.rowCirculant (circAbbbPat k q (k : ℂ) (-1))
    C.pinv = (((q * (k + 1) : ℕ) : ℂ) ^ 2)⁻¹ • C := by
  intro C
  let n : ℕ := q * (k + 1)
  have _ : NeZero n := ⟨Nat.mul_ne_zero hq.ne' (Nat.succ_ne_zero k)⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsq : C * C = (n : ℂ) • C := circAbbb_mul_self hk hq
  have hsymm : Cᴴ = C := by
    dsimp [C]
    rw [rowCirculant_conjTranspose_eq]
    congr 1; ext j
    simp only [circRho_apply, circAbbbPat_apply]
    have hmod_neg : ((-j : Fin n) : ℕ) % (k + 1) = 0 ↔ (j : ℕ) % (k + 1) = 0 := by
      simpa using fin_sub_mod_eq_zero_iff hq 0 j
    by_cases hj : (j : ℕ) % (k + 1) = 0
    · have hj' : ((-j : Fin n) : ℕ) % (k + 1) = 0 := hmod_neg.mpr hj
      simp [hj, hj']
    · have hj' : ((-j : Fin n) : ℕ) % (k + 1) ≠ 0 := fun h ↦ hj (hmod_neg.mp h)
      simp [hj, hj']
  have hmul : C * (((n : ℂ) ^ 2)⁻¹ • C) = (n : ℂ)⁻¹ • C := by
    rw [Matrix.mul_smul, hsq, smul_smul]
    congr 1; field_simp [hn0]
  have hmul' : (((n : ℂ) ^ 2)⁻¹ • C) * C = (n : ℂ)⁻¹ • C := by
    rw [Matrix.smul_mul, hsq, smul_smul]
    congr 1; field_simp [hn0]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul, Matrix.smul_mul, hsq, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  · rw [hmul', Matrix.smul_mul, hmul, smul_smul, ← mul_inv, ← sq]
  · rw [hmul, Matrix.IsHermitian, Matrix.conjTranspose_smul, hsymm, star_inv₀,
      RCLike.star_def, Complex.conj_natCast]
  · rw [hmul', Matrix.IsHermitian, Matrix.conjTranspose_smul, hsymm, star_inv₀,
      RCLike.star_def, Complex.conj_natCast]

/-- Part (ii) of `P MPI circulant abbb` (`main.tex:1232-1237`): for `α, β ≠ 0`,
`(rowCirculant (circAbbbPat k q (α + k * β) (α - β)))† = (α n^2)⁻¹ e e^t + (β n^2)⁻¹ C`. -/
theorem pinv_circAbbbPat_alpha_beta {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    let n : ℕ := q * (k + 1)
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.rowCirculant (circAbbbPat k q (k : ℂ) (-1))
    (Matrix.rowCirculant (circAbbbPat k q (α + (k : ℂ) * β) (α - β))).pinv =
      (α * (n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ))
          (fun _ : Fin n ↦ (1 : ℂ)) +
        (β * (n : ℂ) ^ 2)⁻¹ • C := by
  intro n C
  have _ : NeZero n := ⟨Nat.mul_ne_zero hq.ne' (Nat.succ_ne_zero k)⟩
  let c₀ : Fin n → ℂ := β • circAbbbPat k q (k : ℂ) (-1)
  have hsum_c0 : ∑ j : Fin n, c₀ j = 0 := by
    simp only [c₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, circAbbbPat_apply]
    have hsum_pat : ∑ j : Fin (q * (k + 1)),
        (if (j : ℕ) % (k + 1) = 0 then (k : ℂ) else -1) = 0 := by
      have hprod := sum_fin_mul_mod (k := k) (q := q)
        (fun m ↦ if m = 0 then (k : ℂ) else -1)
      rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      have hrest : ∑ r ∈ Finset.univ.erase (0 : Fin (k + 1)),
          (if (r : ℕ) = 0 then (k : ℂ) else -1) = -(k : ℂ) := by
        have hterm : ∀ r ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (if (r : ℕ) = 0 then (k : ℂ) else -1) = (-1 : ℂ) := fun r hr ↦ by
          have hr0 : (r : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          simp [hr0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
      rw [hrest]; simp
    rw [hsum_pat, mul_zero]
  have hpat : circAbbbPat k q (α + (k : ℂ) * β) (α - β) = fun j ↦ c₀ j + α := by
    ext j; simp only [circAbbbPat_apply, c₀, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hadd := pinv_rowCirculant_eq_add_const_sub_allOnes c₀ hsum_c0 hα
  have hpinv_c0 : (Matrix.rowCirculant c₀).pinv = (β * (n : ℂ) ^ 2)⁻¹ • C := by
    have hrc : Matrix.rowCirculant c₀ = β • C := Matrix.rowCirculant_smul β _
    rw [hrc, pinv_smul_of_ne_zero hβ, pinv_circAbbb_unit hk hq, smul_smul, ← mul_inv]
  rw [← hpat] at hadd
  have hfinal := eq_add_of_sub_eq hadd.symm
  have hcomm : (n : ℂ) ^ 2 * α = α * (n : ℂ) ^ 2 := by ring
  rw [hfinal, hpinv_c0, hcomm, add_comm ((β * (n : ℂ) ^ 2)⁻¹ • C)]

/-- General `(a, b, ..., b)` corollary of `P MPI circulant abbb` (`main.tex:1217-1221`):
when `a + k * b ≠ 0` and `a - b ≠ 0`, setting `α = (a + k * b) / (k + 1)` and
`β = (a - b) / (k + 1)` gives the explicit closed-form Moore--Penrose inverse. -/
theorem pinv_circAbbbPat {k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    {a b : ℂ} (hab1 : a + (k : ℂ) * b ≠ 0) (hab2 : a - b ≠ 0) :
    let n : ℕ := q * (k + 1)
    let α : ℂ := (a + (k : ℂ) * b) / ((k : ℂ) + 1)
    let β : ℂ := (a - b) / ((k : ℂ) + 1)
    let C : Matrix (Fin n) (Fin n) ℂ := Matrix.rowCirculant (circAbbbPat k q (k : ℂ) (-1))
    (Matrix.rowCirculant (circAbbbPat k q a b)).pinv =
      (α * (n : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℂ))
          (fun _ : Fin n ↦ (1 : ℂ)) +
        (β * (n : ℂ) ^ 2)⁻¹ • C := by
  intro n α β C
  have hk1 : (k : ℂ) + 1 ≠ 0 := by positivity
  have hα : α ≠ 0 := div_ne_zero hab1 hk1
  have hβ : β ≠ 0 := div_ne_zero hab2 hk1
  have ha : α + (k : ℂ) * β = a := by dsimp [α, β]; field_simp [hk1]; ring
  have hb : α - β = b := by dsimp [α, β]; field_simp [hk1]; ring
  simpa only [ha, hb] using pinv_circAbbbPat_alpha_beta hk hq hα hβ

end CirculantApplications

end Papers.arxiv_2112_10856
