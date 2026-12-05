module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2102_10458.Defs
public import Papers.arxiv_2102_10458.ErrorAnalysis

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Section 3.2: Entrywise Bounds, Counterexamples, and Spectral Projection

This module completes the deterministic perturbation theory of Section 3.2 (`subsec:completing`)
of Scott Aaronson and Sabee Grewal, *"Efficient Learning of Non-Interacting Fermion Distributions"*
(`arXiv:2102.10458`):

* **Fact 3.6 (`fact:eig`, `main.tex:931`)**: the literal claim `‖K̂ - K‖₂ ≤ √m γ` under entrywise
  error `≤ γ` is disproved both for general PSD matrices (`counterexample_fact_eig_psd`) and for
  genuine rank-`1` fermionic projectors (`counterexample_fact_eig_fermion_projector`,
  `m = 6, n = 1`),
  paired with the sharp deterministic bound `‖E‖₂ ≤ m γ` (`spectralOpNorm_le_mul_of_entry_le`).
* **Theorem 3.7 (deterministic entrywise reading, `main.tex:717, 942`)**: the literal bound
  `d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n √m γ` under entrywise error `≤ γ` is disproved on genuine fermionic
  distributions (`counterexample_thm_3_7_deterministic`, `m = 18, n = 1, γ = 1/9`), paired with the
  sharp deterministic bound `d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n m γ` (`theorem_3_7_deterministic_repaired`).
  (The probabilistic `2 n √m γ` bound for Algorithm 1 is proved in `Algorithm.lean`.)
* **Top-`n` spectral projection (`spectralProject`)**: projects any Hermitian matrix `H` to a
  genuine rank-`n` fermionic kernel (`isFermionKernel_spectralProject`) while at most doubling the
  spectral distance to any rank-`n` fermionic kernel `K` (`spectralOpNorm_spectralProject_sub_le`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset
open scoped MatrixOrder ComplexOrder BigOperators Matrix.Norms.Frobenius
open scoped Cslib.Probability.PMF

private theorem toEuclideanLin_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (Matrix.toEuclideanLin M x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-! ### Fact 3.6 (`fact:eig`): counterexamples and sharp repair -/

/-- Counterexample 1 to Fact 3.6 (`fact:eig`, `main.tex:931`): for every `m ≥ 2` and `γ > 0`,
`K = 0` and `K̂ = γ J_m` are Hermitian positive semidefinite matrices with all entries of `K̂ - K`
bounded in magnitude by `γ`, yet `‖K̂ - K‖₂ = m γ > √m γ`. -/
theorem counterexample_fact_eig_psd {m : ℕ} (hm : 2 ≤ m) {γ : ℝ} (hγ : 0 < γ) :
    ∃ K Khat : Matrix (Fin m) (Fin m) ℂ,
      K.IsHermitian ∧ K.PosSemidef ∧ Khat.IsHermitian ∧ Khat.PosSemidef ∧
        (∀ i j, ‖(Khat - K) i j‖ ≤ γ) ∧
        Real.sqrt (m : ℝ) * γ < Matrix.OrderedSVD.spectralOpNorm (Khat - K) := by
  let v : Fin m → ℂ := fun _ => (Real.sqrt γ : ℂ)
  let Khat : Matrix (Fin m) (Fin m) ℂ := Matrix.vecMulVec v (star v)
  let K : Matrix (Fin m) (Fin m) ℂ := 0
  have hKhat_entry : ∀ i j, Khat i j = (γ : ℂ) := fun i j => by
    simp [Khat, v, Matrix.vecMulVec_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ.le]
  have hKhat_psd : Khat.PosSemidef := Matrix.posSemidef_vecMulVec_self_star v
  refine ⟨K, Khat, Matrix.isHermitian_zero, Matrix.PosSemidef.zero, hKhat_psd.isHermitian,
    hKhat_psd, fun i j => ?_, ?_⟩
  · simp [K, hKhat_entry, Real.norm_of_nonneg hγ.le]
  · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    let u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun _ : Fin m => ((1 / Real.sqrt m : ℝ) : ℂ))
    have hu : ‖u‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin m, ‖u.ofLp i‖ ^ 2 = (m : ℝ)⁻¹ := fun i => by
        simp [u, Complex.norm_real, Real.sq_sqrt hm_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hm_pos.ne', Real.sqrt_one]
    have hKu : ‖Matrix.toEuclideanLin (Khat - K) u‖ = (m : ℝ) * γ := by
      have happly : ∀ i : Fin m,
          (Matrix.toEuclideanLin (Khat - K) u).ofLp i = (((Real.sqrt m * γ : ℝ)) : ℂ) := by
        intro i
        rw [toEuclideanLin_ofLp]
        simp only [K, sub_zero, hKhat_entry, u, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_cast
        have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        field_simp
        rw [Real.sq_sqrt hm_pos.le]
      rw [EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin m,
          ‖(Matrix.toEuclideanLin (Khat - K) u).ofLp i‖ ^ 2 = (m : ℝ) * γ ^ 2 := fun i => by
        rw [happly i, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          Real.sq_sqrt hm_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (m : ℝ) * ((m : ℝ) * γ ^ 2) = ((m : ℝ) * γ) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hle := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul (Khat - K) u
    rw [hKu, hu, mul_one] at hle
    have hsqrt_lt : Real.sqrt (m : ℝ) < (m : ℝ) := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ)]
    have hstrict : Real.sqrt (m : ℝ) * γ < (m : ℝ) * γ := by nlinarith
    exact lt_of_lt_of_le hstrict hle

/-- Counterexample 2 to Fact 3.6 (`fact:eig`, `main.tex:931`) even restricted to genuine
non-interacting fermion projectors (`m = 6, n = 1, γ = 1/3`): `K = u uᴴ` and `K̂ = v vᴴ` with
orthogonal unit vectors `u = (1,1,1,1,1,1)/√6` and `v = (1,-1,1,-1,1,-1)/√6` satisfy
`‖(K̂ - K) i j‖ ≤ 1/3` for all `i, j`, yet `‖K̂ - K‖₂ = 1 > √6 / 3 = √m γ`. -/
theorem counterexample_fact_eig_fermion_projector :
    ∃ K Khat : Matrix (Fin 6) (Fin 6) ℂ,
      IsFermionKernel 6 1 K ∧ IsFermionKernel 6 1 Khat ∧
        (∀ i j, ‖(Khat - K) i j‖ ≤ (1 / 3 : ℝ)) ∧
        Real.sqrt (6 : ℝ) * (1 / 3 : ℝ) < Matrix.OrderedSVD.spectralOpNorm (Khat - K) := by
  let u : Matrix (Fin 6) (Fin 1) ℂ := Matrix.of fun _ _ => ((1 / Real.sqrt 6 : ℝ) : ℂ)
  let v : Matrix (Fin 6) (Fin 1) ℂ :=
    Matrix.of fun i _ => (((if i.val % 2 = 0 then (1 : ℝ) else -1) / Real.sqrt 6 : ℝ) : ℂ)
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hsqrt6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt h6.le
  have hinv_sq : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
    rw [← sq, inv_pow, hsqrt6]; ring
  have hu : IsColOrthonormal u := by
    rw [isColOrthonormal_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_six]
    norm_cast
    simp only [one_div, hinv_sq]
    norm_num
  have hv : IsColOrthonormal v := by
    rw [isColOrthonormal_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_six]
    norm_cast
    norm_num [div_eq_mul_inv]
    nlinarith [hinv_sq]
  refine ⟨u * uᴴ, v * vᴴ, hu.isFermionKernel, hv.isFermionKernel, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, u, v,
      Matrix.of_apply, Fin.sum_univ_one, Complex.star_def, Complex.conj_ofReal]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real]
      have hval : (1 : ℝ) / Real.sqrt 6 * (-1 / Real.sqrt 6) - 1 / Real.sqrt 6 * (1 / Real.sqrt 6) =
          -(1 / 3 : ℝ) := by
        simp only [div_eq_mul_inv]; nlinarith [hinv_sq]
      rw [hval]; norm_num
    · simp only [hi, hj, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real]
      have hval : (-1 : ℝ) / Real.sqrt 6 * (1 / Real.sqrt 6) - 1 / Real.sqrt 6 * (1 / Real.sqrt 6) =
          -(1 / 3 : ℝ) := by
        simp only [div_eq_mul_inv]; nlinarith [hinv_sq]
      rw [hval]; norm_num
    · simp only [hi, hj, ↓reduceIte, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real]
      have hval :
          (-1 : ℝ) / Real.sqrt 6 * (-1 / Real.sqrt 6) -
            1 / Real.sqrt 6 * (1 / Real.sqrt 6) = 0 := by
        ring
      rw [hval]; norm_num
  · have huv : uᴴ * v = 0 := by
      ext a b; fin_cases a; fin_cases b
      simp only [u, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.zero_apply, Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_six]
      norm_cast
      norm_num
      ring
    let e0 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (1 : ℂ)
    let x : EuclideanSpace ℂ (Fin 6) := Matrix.toEuclideanLin v e0
    have hx : ‖x‖ = 1 := by simp [x, hv.norm_toEuclideanLin, e0]
    have hMx : Matrix.toEuclideanLin (v * vᴴ - u * uᴴ) x = x := by
      have hmat : (v * vᴴ - u * uᴴ) * v = v := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hv.conjTranspose_mul_self, Matrix.mul_one,
          Matrix.mul_assoc, huv, Matrix.mul_zero, sub_zero]
      change Matrix.toLpLin 2 2 (v * vᴴ - u * uᴴ) (Matrix.toLpLin 2 2 v e0) =
        Matrix.toLpLin 2 2 v e0
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmat]
    have hge1 : 1 ≤ Matrix.OrderedSVD.spectralOpNorm (v * vᴴ - u * uᴴ) := by
      have hle := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul (v * vᴴ - u * uᴴ) x
      rwa [hMx, hx, mul_one] at hle
    have hlt1 : Real.sqrt (6 : ℝ) * (1 / 3 : ℝ) < 1 := by
      nlinarith [hsqrt6, Real.sqrt_nonneg 6]
    exact lt_of_lt_of_le hlt1 hge1

/-- Sharp deterministic repair of Fact 3.6 (`fact:eig`, `main.tex:931`): if every entry of an
`m × m` complex matrix `E` has magnitude at most `γ` (`γ ≥ 0`), then `‖E‖₂ ≤ ‖E‖_F ≤ m γ`. -/
theorem spectralOpNorm_le_mul_of_entry_le {m : ℕ} (E : Matrix (Fin m) (Fin m) ℂ) {γ : ℝ}
    (hγ : 0 ≤ γ) (hE : ∀ i j, ‖E i j‖ ≤ γ) :
    Matrix.OrderedSVD.spectralOpNorm E ≤ (m : ℝ) * γ := by
  have hle_frob : Matrix.OrderedSVD.spectralOpNorm E ≤ ‖E‖ := by
    have hsq : Matrix.OrderedSVD.spectralOpNorm E ^ 2 ≤ ‖E‖ ^ 2 := by
      rw [← Matrix.OrderedSVD.sum_sq_singVal_eq_frobenius_norm_sq]
      by_cases hm : 0 < min m m
      · rw [Matrix.OrderedSVD.spectralOpNorm_eq_singVal_zero E hm]
        exact Finset.single_le_sum (f := fun k : Fin (min m m) => Matrix.OrderedSVD.singVal E k ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ (⟨0, hm⟩ : Fin (min m m)))
      · rw [Matrix.OrderedSVD.spectralOpNorm_def, dite_eq_right hm, zero_pow two_ne_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [Matrix.OrderedSVD.spectralOpNorm_nonneg E, norm_nonneg E]
  have hfrob_le : ‖E‖ ≤ (m : ℝ) * γ := by
    rw [Matrix.frobenius_norm_def]
    have hsum : ∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℝ) ≤ ((m : ℝ) * γ) ^ 2 := by
      calc ∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℝ)
          = ∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℕ) := by
            simp_rw [Real.rpow_two]
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, γ ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hE i j) 2
        _ = ((m : ℝ) * γ) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hrpow : (∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        Real.sqrt (∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
    rw [hrpow]
    calc Real.sqrt (∑ i : Fin m, ∑ j : Fin m, ‖E i j‖ ^ (2 : ℝ))
        ≤ Real.sqrt (((m : ℝ) * γ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (m : ℝ) * γ := Real.sqrt_sq (by positivity)
  exact hle_frob.trans hfrob_le

/-! ### Theorem 3.7 (deterministic entrywise form): counterexample and sharp repair -/

/-- Counterexample to the deterministic entrywise reading of Theorem 3.7 (`main.tex:717, 942–950`):
for `m = 18, n = 1, γ = 1/9`, there exist genuine non-interacting fermion kernels `K, K̂` whose
entries differ by at most `γ = 1/9` everywhere, yet `d_TV(𝒟_{K̂}, 𝒟_K) = 1 > 2 n √m γ`. -/
theorem counterexample_thm_3_7_deterministic :
    ∃ (A Ahat : Matrix (Fin 18) (Fin 1) ℂ) (hA : IsColOrthonormal A)
      (hAhat : IsColOrthonormal Ahat),
      (∀ i j, ‖(Ahat * Ahatᴴ - A * Aᴴ) i j‖ ≤ (1 / 9 : ℝ)) ∧
        2 * (1 : ℝ) * Real.sqrt (18 : ℝ) * (1 / 9 : ℝ) <
          dist (fermionDist Ahat hAhat) (fermionDist A hA) := by
  let A : Matrix (Fin 18) (Fin 1) ℂ :=
    Matrix.of fun i _ => if i.val % 2 = 0 then ((1 / 3 : ℝ) : ℂ) else 0
  let Ahat : Matrix (Fin 18) (Fin 1) ℂ :=
    Matrix.of fun i _ => if i.val % 2 = 1 then ((1 / 3 : ℝ) : ℂ) else 0
  have hA : IsColOrthonormal A := by
    rw [isColOrthonormal_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq]
    have hsum : (∑ i : Fin 18,
        star (if i.val % 2 = 0 then ((1 / 3 : ℝ) : ℂ) else 0) *
          (if i.val % 2 = 0 then ((1 / 3 : ℝ) : ℂ) else 0)) =
        ((∑ i : Fin 18, if i.val % 2 = 0 then (1 / 9 : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val % 2 = 0 <;> simp [h]
      norm_num
    rw [hsum]
    have hcount : (∑ i : Fin 18, if i.val % 2 = 0 then (1 / 9 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun i : Fin 18 => i.val % 2 = 0).card = 9 := by decide
      rw [hc]; norm_num
    rw [hcount]; simp
  have hAhat : IsColOrthonormal Ahat := by
    rw [isColOrthonormal_iff]
    ext a b; fin_cases a; fin_cases b
    simp only [Ahat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq]
    have hsum : (∑ i : Fin 18,
        star (if i.val % 2 = 1 then ((1 / 3 : ℝ) : ℂ) else 0) *
          (if i.val % 2 = 1 then ((1 / 3 : ℝ) : ℂ) else 0)) =
        ((∑ i : Fin 18, if i.val % 2 = 1 then (1 / 9 : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val % 2 = 1 <;> simp [h]
      norm_num
    rw [hsum]
    have hcount : (∑ i : Fin 18, if i.val % 2 = 1 then (1 / 9 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun i : Fin 18 => i.val % 2 = 1).card = 9 := by decide
      rw [hc]; norm_num
    rw [hcount]; simp
  refine ⟨A, Ahat, hA, hAhat, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, Ahat,
      Matrix.of_apply, Fin.sum_univ_one]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · simp [hi, hj]; norm_num
    · simp [hi, hj]
    · simp [hi, hj]
    · have hi1 : i.val % 2 = 1 := by omega
      have hj1 : j.val % 2 = 1 := by omega
      simp [hi1, hj1]; norm_num
  · have hdisj : Disjoint (fermionDist Ahat hAhat).support (fermionDist A hA).support := by
      rw [Set.disjoint_left]
      intro S hShat hS
      rw [PMF.mem_support_iff] at hShat hS
      have h1 : (fermionDist Ahat hAhat S).toReal ≠ 0 := by
        intro hz
        exact hShat ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right
          ((fermionDist Ahat hAhat).apply_ne_top S))
      have h2 : (fermionDist A hA S).toReal ≠ 0 := by
        intro hz
        exact hS ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right
          ((fermionDist A hA).apply_ne_top S))
      rw [fermionDist_toReal, Matrix.det_fin_one, Matrix.submatrix_apply] at h1 h2
      simp only [Ahat, Matrix.of_apply] at h1
      simp only [A, Matrix.of_apply] at h2
      by_cases hmod : (configEnum S 0).val % 2 = 0
      · have hmod1 : (configEnum S 0).val % 2 ≠ 1 := by omega
        simp [hmod1] at h1
      · simp [hmod] at h2
    rw [Cslib.Probability.PMF.dist_eq_one_of_disjoint_support hdisj]
    have hsqrt18 : Real.sqrt 18 ^ 2 = 18 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 18]

/-- Sharp deterministic repair of Theorem 3.7 (`main.tex:717, 942–950`): if two non-interacting
fermion kernels `K, K̂` agree entrywise to within `γ ≥ 0`, then
`d_TV(𝒟_{K̂}, 𝒟_K) ≤ 2 n m γ`. -/
theorem theorem_3_7_deterministic_repaired {m n : ℕ} {A Ahat : Matrix (Fin m) (Fin n) ℂ}
    (hA : IsColOrthonormal A) (hAhat : IsColOrthonormal Ahat) {γ : ℝ} (hγ : 0 ≤ γ)
    (hEntry : ∀ i j, ‖(Ahat * Ahatᴴ - A * Aᴴ) i j‖ ≤ γ) :
    dist (fermionDist Ahat hAhat) (fermionDist A hA) ≤ 2 * (n : ℝ) * (m : ℝ) * γ := by
  calc dist (fermionDist Ahat hAhat) (fermionDist A hA)
      ≤ 2 * (n : ℝ) * Matrix.OrderedSVD.spectralOpNorm (Ahat * Ahatᴴ - A * Aᴴ) :=
        dist_fermionDist_le_two_mul_spectralOpNorm hA hAhat
    _ ≤ 2 * (n : ℝ) * ((m : ℝ) * γ) := by
        gcongr
        exact spectralOpNorm_le_mul_of_entry_le _ hγ hEntry
    _ = 2 * (n : ℝ) * (m : ℝ) * γ := by ring

/-! ### Top-`n` spectral projection of a Hermitian estimate -/

/-- The orthogonal projection onto the top-`n` eigenspace of a Hermitian matrix `H` (or the
canonical rank-`n` diagonal projection if `H` is not Hermitian). Used to turn an empirical
Hermitian estimate `H` into a genuine rank-`n` fermionic kernel. -/
noncomputable def spectralProject (m n : ℕ) (H : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ := by
  classical
  exact if hH : H.IsHermitian then
    let perm : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -hH.eigenvalues i)
    let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
    U * Matrix.diagonal (fun i : Fin m => if (perm.symm i).val < n then (1 : ℂ) else 0) * Uᴴ
  else
    Matrix.diagonal (fun i : Fin m => if i.val < n then (1 : ℂ) else 0)

private theorem card_fin_lt_eq {m n : ℕ} (hnm : n ≤ m) :
    (Finset.univ.filter fun j : Fin m => j.val < n).card = n := by
  have hbij : (Finset.univ.filter fun j : Fin m => j.val < n).card =
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, lt_of_lt_of_le y.isLt hnm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_fin]

/-- `spectralProject m n H` is always a valid rank-`n` fermionic kernel whenever `n ≤ m`. -/
theorem isFermionKernel_spectralProject {m n : ℕ} (hnm : n ≤ m)
    (H : Matrix (Fin m) (Fin m) ℂ) :
    IsFermionKernel m n (spectralProject m n H) := by
  classical
  rw [isFermionKernel_iff, spectralProject]
  split_ifs with hH
  · let perm : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -hH.eigenvalues i)
    let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.property
    let D : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal (fun i : Fin m => if (perm.symm i).val < n then (1 : ℂ) else 0)
    have hD_herm : D.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; ext i; split_ifs with h <;> simp [h]
    have hD2 : D * D = D := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; split_ifs <;> simp
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD_herm.eq, Matrix.mul_assoc]
    · calc (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D * Uᴴ := by rw [hD2]
    · rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
      have hsum : ∑ i : Fin m, (if (perm.symm i).val < n then (1 : ℂ) else 0) =
          ∑ j : Fin m, (if j.val < n then (1 : ℂ) else 0) :=
        Fintype.sum_equiv perm.symm _ _ (fun _ => rfl)
      rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_fin_lt_eq hnm]
  · refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; ext i; split_ifs with h <;> simp [h]
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; split_ifs <;> simp
    · rw [Matrix.trace_diagonal, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one, card_fin_lt_eq hnm]

private theorem hermitian_sorted_eigenvalues_eq_singVal_add_shift {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) {c : ℝ}
    (hc : ∀ i : Fin m, 0 ≤ hH.eigenvalues i + c) :
    let perm : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -hH.eigenvalues i)
    ∀ k : Fin (min m m),
      Matrix.OrderedSVD.singVal (H + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) k =
        hH.eigenvalues (perm ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left m m)⟩) + c := by
  intro perm
  let U : Matrix.unitaryGroup (Fin m) ℂ := hH.eigenvectorUnitary
  let W : Matrix.unitaryGroup (Fin m) ℂ := U * permUnit perm
  let d : Fin (min m m) → ℝ := fun k =>
    hH.eigenvalues (perm ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left m m)⟩) + c
  have hd_nn : ∀ k, 0 ≤ d k := fun k => hc _
  have hd_anti : Antitone d := by
    intro a b hab
    have hmono := Tuple.monotone_sort (fun i : Fin m => -hH.eigenvalues i)
    have hle : -hH.eigenvalues (perm ⟨a.val, lt_of_lt_of_le a.isLt (Nat.min_le_left m m)⟩) ≤
        -hH.eigenvalues (perm ⟨b.val, lt_of_lt_of_le b.isLt (Nat.min_le_left m m)⟩) :=
      hmono hab
    dsimp only [d]; linarith
  have hSVD : H + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      (W : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.OrderedSVD.rectDiag m m (fun k => (d k : ℂ)) *
        (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
    have hUU : (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp U.property
    have hSpec : H = (U : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    have hPconj : (permUnit perm : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.OrderedSVD.rectDiag m m (fun k => (d k : ℂ)) *
        (permUnit perm : Matrix (Fin m) (Fin m) ℂ)ᴴ =
        Matrix.diagonal (fun i : Fin m => ((hH.eigenvalues i + c : ℝ) : ℂ)) := by
      rw [permUnit_conj_rectDiag]
      congr 1; ext i; simp [d]
    have hdiag_add :
        Matrix.diagonal (fun i : Fin m => ((hH.eigenvalues i + c : ℝ) : ℂ)) =
          Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) + (c : ℂ) • 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    have hH_add : H + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
        (U : Matrix (Fin m) (Fin m) ℂ) *
          (Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) + (c : ℂ) • 1) *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      conv_lhs => rw [hSpec]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    calc H + (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
        = (U : Matrix (Fin m) (Fin m) ℂ) *
            (Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) + (c : ℂ) • 1) *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := hH_add
      _ = (U : Matrix (Fin m) (Fin m) ℂ) *
            ((permUnit perm : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.OrderedSVD.rectDiag m m (fun k => (d k : ℂ)) *
              (permUnit perm : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by rw [← hdiag_add, ← hPconj]
      _ = (W : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.OrderedSVD.rectDiag m m (fun k => (d k : ℂ)) *
            (W : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
          change _ = ((U : Matrix (Fin m) (Fin m) ℂ) *
            (permUnit perm : Matrix (Fin m) (Fin m) ℂ)) * _ *
            ((U : Matrix (Fin m) (Fin m) ℂ) * (permUnit perm : Matrix (Fin m) (Fin m) ℂ))ᴴ
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  have heq := Matrix.OrderedSVD.singVal_eq_of_svd_factorization
    (H + (c : ℂ) • 1) d hd_nn hd_anti W W hSVD
  intro k
  exact congrFun heq k

/-- Stability of top-`n` spectral projection: for any Hermitian matrix `H` and any rank-`n`
fermionic kernel `K`, `‖spectralProject m n H - K‖₂ ≤ 2 ‖H - K‖₂`. -/
theorem spectralOpNorm_spectralProject_sub_le {m n : ℕ} {H K : Matrix (Fin m) (Fin m) ℂ}
    (hH : H.IsHermitian) (hK : IsFermionKernel m n K) :
    Matrix.OrderedSVD.spectralOpNorm (spectralProject m n H - K) ≤
      2 * Matrix.OrderedSVD.spectralOpNorm (H - K) := by
  classical
  have hK_props := (isFermionKernel_iff K).mp hK
  have hKHerm : K.IsHermitian := hK_props.1
  have hKIdem : K * K = K := hK_props.2.1
  have hKTr : K.trace = (n : ℂ) := hK_props.2.2
  have hK_eig01 : ∀ i : Fin m, hKHerm.eigenvalues i = 0 ∨ hKHerm.eigenvalues i = 1 := by
    intro i
    have hD := hKHerm.conjStarAlgAut_star_eigenvectorUnitary
    have hD2 :
        Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hKHerm.eigenvalues) *
          Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hKHerm.eigenvalues) =
        Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hKHerm.eigenvalues) := by
      rw [← hD, ← map_mul, hKIdem]
    have hii := congrFun (congrFun hD2 i) i
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal] at hii
    have hre : hKHerm.eigenvalues i * hKHerm.eigenvalues i = hKHerm.eigenvalues i := by
      exact_mod_cast hii
    rcases mul_eq_zero.mp (by linarith : hKHerm.eigenvalues i * (hKHerm.eigenvalues i - 1) = 0) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let permH : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -hH.eigenvalues i)
  let permK : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m => -hKHerm.eigenvalues i)
  have hK_sorted : ∀ k : Fin m,
      hKHerm.eigenvalues (permK k) = if k.val < n then 1 else 0 := by
    have hsum1 :
        (Finset.univ.filter fun j : Fin m => hKHerm.eigenvalues (permK j) = 1).card = n := by
      have htr : ∑ j : Fin m, hKHerm.eigenvalues (permK j) = (n : ℝ) := by
        have h1 : ∑ j : Fin m, hKHerm.eigenvalues (permK j) = ∑ i : Fin m, hKHerm.eigenvalues i :=
          Fintype.sum_equiv permK _ _ (fun _ => rfl)
        rw [h1]
        have h2 := hKHerm.trace_eq_sum_eigenvalues
        rw [hKTr] at h2
        have h3 := congrArg Complex.re h2
        simpa [Complex.re_sum, RCLike.ofReal_eq_complex_ofReal] using h3.symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j => hKHerm.eigenvalues (permK j) = 1)] at htr
      have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬hKHerm.eigenvalues (permK j) = 1),
          hKHerm.eigenvalues (permK j) = 0 :=
        Finset.sum_eq_zero fun j hj =>
          (hK_eig01 (permK j)).resolve_right (Finset.mem_filter.mp hj).2
      have h1s : ∑ j ∈ Finset.univ.filter (fun j => hKHerm.eigenvalues (permK j) = 1),
          hKHerm.eigenvalues (permK j) =
          ((Finset.univ.filter fun j => hKHerm.eigenvalues (permK j) = 1).card : ℝ) := by
        calc _ = ∑ _j ∈ _, (1 : ℝ) := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
          _ = _ := by simp
      rw [h0, add_zero, h1s] at htr
      exact_mod_cast htr
    have hantiK : Antitone (fun j : Fin m => hKHerm.eigenvalues (permK j)) := by
      intro a b hab
      have hmono := Tuple.monotone_sort (fun i : Fin m => -hKHerm.eigenvalues i)
      have hle : -hKHerm.eigenvalues (permK a) ≤ -hKHerm.eigenvalues (permK b) := hmono hab
      linarith
    intro k
    by_cases hk : k.val < n
    · rw [ite_eq_left hk]
      by_contra hne
      have hk0 : hKHerm.eigenvalues (permK k) = 0 := (hK_eig01 (permK k)).resolve_right hne
      have hsub : (Finset.univ.filter fun j : Fin m => hKHerm.eigenvalues (permK j) = 1) ⊆
          Finset.univ.filter (fun j : Fin m => j.val < k.val) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hge
        have hle := hantiK (show k ≤ j from Fin.le_iff_val_le_val.mpr (by omega))
        linarith [hj.2]
      have hcard_le := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun j : Fin m => j.val < k.val).card = k.val :=
        card_fin_lt_eq (le_of_lt k.isLt)
      omega
    · rw [ite_eq_right hk]
      by_contra hne
      have hk1 : hKHerm.eigenvalues (permK k) = 1 := (hK_eig01 (permK k)).resolve_left hne
      have hsub : Finset.univ.filter (fun j : Fin m => j.val ≤ k.val) ⊆
          Finset.univ.filter (fun j : Fin m => hKHerm.eigenvalues (permK j) = 1) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        have hle := hantiK (show j ≤ k from Fin.le_iff_val_le_val.mpr hj.2)
        rcases hK_eig01 (permK j) with h0 | h1
        · linarith
        · exact h1
      have hcard_le := Finset.card_le_card hsub
      have hcard_le_k :
          (Finset.univ.filter fun j : Fin m => j.val ≤ k.val).card = k.val + 1 := by
        have hlt_eq :
            Finset.univ.filter (fun j : Fin m => j.val ≤ k.val) =
              Finset.univ.filter (fun j : Fin m => j.val < k.val + 1) := by
          ext j; simp
        rw [hlt_eq]
        exact card_fin_lt_eq (Nat.succ_le_of_lt k.isLt)
      omega
  let c : ℝ := Matrix.OrderedSVD.spectralOpNorm H + 1
  have hH_eig_bound : ∀ i : Fin m, |hH.eigenvalues i| ≤ Matrix.OrderedSVD.spectralOpNorm H := by
    intro i
    let u : EuclideanSpace ℂ (Fin m) := hH.eigenvectorBasis i
    have hu_eq : Matrix.toEuclideanLin H u = (hH.eigenvalues i : ℂ) • u := by
      ext j
      rw [toEuclideanLin_ofLp]
      have hmv := congrFun (hH.mulVec_eigenvectorBasis i) j
      simpa [u, Matrix.mulVec, dotProduct, RCLike.ofReal_eq_complex_ofReal] using hmv
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hle := Matrix.OrderedSVD.norm_toEuclideanLin_le_spectralOpNorm_mul H u
    rw [hu_eq, norm_smul, hu_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle
    exact hle
  have hcH : ∀ i : Fin m, 0 ≤ hH.eigenvalues i + c := fun i => by
    have := (abs_le.mp (hH_eig_bound i)).1; dsimp only [c]; linarith
  have hcK : ∀ i : Fin m, 0 ≤ hKHerm.eigenvalues i + c := fun i => by
    have hnn : 0 ≤ hKHerm.eigenvalues i := by rcases hK_eig01 i with h | h <;> linarith
    have hsp := Matrix.OrderedSVD.spectralOpNorm_nonneg H
    dsimp only [c]; linarith
  have hweyl : ∀ k : Fin m,
      |hH.eigenvalues (permH k) - (if k.val < n then (1 : ℝ) else 0)| ≤
        Matrix.OrderedSVD.spectralOpNorm (H - K) := by
    intro k
    have hk : k.val < min m m := lt_min k.isLt k.isLt
    have h1 := hermitian_sorted_eigenvalues_eq_singVal_add_shift hH hcH ⟨k.val, hk⟩
    have h2 := hermitian_sorted_eigenvalues_eq_singVal_add_shift hKHerm hcK ⟨k.val, hk⟩
    have hw := abs_singVal_sub_le_spectralOpNorm
      (H + (c : ℂ) • 1) (K + (c : ℂ) • 1) ⟨k.val, hk⟩
    rw [h1, h2, show (H + (c : ℂ) • 1) - (K + (c : ℂ) • 1) = H - K by abel] at hw
    change |hH.eigenvalues (permH k) + c - (hKHerm.eigenvalues (permK k) + c)| ≤ _ at hw
    rw [add_sub_add_right_eq_sub, hK_sorted k] at hw
    exact hw
  have hproj_sub :
      Matrix.OrderedSVD.spectralOpNorm (spectralProject m n H - H) ≤
        Matrix.OrderedSVD.spectralOpNorm (H - K) := by
    let U : Matrix.unitaryGroup (Fin m) ℂ := hH.eigenvectorUnitary
    have hSpec : H = (U : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) *
        (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    have hproj_eq : spectralProject m n H =
        (U : Matrix (Fin m) (Fin m) ℂ) *
          Matrix.diagonal (fun i : Fin m => if (permH.symm i).val < n then (1 : ℂ) else 0) *
          (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
      rw [spectralProject, dite_eq_left hH]
    let Ddiff : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.diagonal (fun i : Fin m =>
        (((if (permH.symm i).val < n then (1 : ℝ) else 0) - hH.eigenvalues i : ℝ) : ℂ))
    have hdiff :
        spectralProject m n H - H =
          (U : Matrix (Fin m) (Fin m) ℂ) * Ddiff *
            ((star U : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
      calc spectralProject m n H - H
          = (U : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (fun i : Fin m => if (permH.symm i).val < n then (1 : ℂ) else 0) *
              (U : Matrix (Fin m) (Fin m) ℂ)ᴴ -
            (U : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (fun i : Fin m => (hH.eigenvalues i : ℂ)) *
              (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
              rw [hproj_eq]
              conv_lhs => rw [hSpec]
        _ = (U : Matrix (Fin m) (Fin m) ℂ) * Ddiff * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp only [Ddiff, Matrix.sub_apply, Matrix.diagonal_apply_eq]
              split_ifs <;> simp
            · simp [Ddiff, Matrix.diagonal_apply_ne _ hij]
    rw [hdiff, Matrix.OrderedSVD.spectralOpNorm_unitary_mul_mul_unitary,
      Matrix.OrderedSVD.spectralOpNorm_eq_opNorm_toEuclideanLin]
    refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.OrderedSVD.spectralOpNorm_nonneg _)
      fun x => ?_
    have hsq :
        ‖Matrix.toEuclideanLin Ddiff x‖ ^ 2 ≤
          (Matrix.OrderedSVD.spectralOpNorm (H - K) * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi :
          (Matrix.toEuclideanLin Ddiff x).ofLp i =
            (((if (permH.symm i).val < n then (1 : ℝ) else 0) - hH.eigenvalues i : ℝ) : ℂ) *
              x.ofLp i := by
        rw [toEuclideanLin_ofLp]
        simp [Ddiff, Matrix.diagonal_apply]
      rw [hxi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have hw := hweyl (permH.symm i)
      rw [Equiv.apply_symm_apply, abs_sub_comm] at hw
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg _)
    have hrhs_nn : 0 ≤ Matrix.OrderedSVD.spectralOpNorm (H - K) * ‖x‖ :=
      mul_nonneg (Matrix.OrderedSVD.spectralOpNorm_nonneg _) (norm_nonneg x)
    change ‖Matrix.toEuclideanLin Ddiff x‖ ≤ _
    nlinarith [norm_nonneg (Matrix.toEuclideanLin Ddiff x)]
  have htri : spectralProject m n H - K = (spectralProject m n H - H) + (H - K) := by abel
  rw [htri]
  calc Matrix.OrderedSVD.spectralOpNorm ((spectralProject m n H - H) + (H - K))
      ≤ Matrix.OrderedSVD.spectralOpNorm (spectralProject m n H - H) +
          Matrix.OrderedSVD.spectralOpNorm (H - K) :=
        Matrix.OrderedSVD.spectralOpNorm_add_le _ _
    _ ≤ Matrix.OrderedSVD.spectralOpNorm (H - K) + Matrix.OrderedSVD.spectralOpNorm (H - K) := by
        linarith
    _ = 2 * Matrix.OrderedSVD.spectralOpNorm (H - K) := by ring

end Papers.arxiv_2102_10458
