module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yan Xi, Fuzhen Zhang, "Some matrix
   inequalities of log-majorization type", arXiv:2103.06174, https://arxiv.org/abs/2103.06174,
   DOI: https://doi.org/10.4153/s0008439521000102. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Scalar Product Bounds, Hartfiel's Inequality, and Partial-Isometry Block Reduction

This module formalizes the scalar product-of-sums inequality, Hartfiel's determinant inequality for
positive-semidefinite matrices, and the partial-isometry determinant reduction step from Xi and
Zhang.

## Main declarations

* `Papers.«arxiv-2103.06174».prod_add_ge_prod_add_prod_add_geom`: for nonnegative reals
  `a₁, …, aₙ` and `b₁, …, bₙ` (`n ≥ 1`),
  `∏ t, a t + ∏ t, b t + (2 ^ n - 2) * √(∏ t, a t * b t) ≤ ∏ t, (a t + b t)`.
* `Papers.«arxiv-2103.06174».rpow_add_rpow_pow_ge`: specialization to equal summands, giving
  `x + y + (2 ^ n - 2) * √(x * y) ≤ (x ^ (1 / n) + y ^ (1 / n)) ^ n`.
* `Papers.«arxiv-2103.06174».hartfiel_det_add_ge`: Hartfiel's determinant inequality for
  positive-semidefinite matrices `A` and `B`.
* `Papers.«arxiv-2103.06174».partial_isometry_diag_det_ge`: determinant lower bound for a partial
  isometry whose first column is supported on the first `m` coordinates.

## Source correspondence

* `main.tex` (Lemma 2.3, `\label{lem5Z}`, `\label{lem2.3-1}`,
  `\label{lem-5-1}`, lines 174–195; Hartfiel's inequality `\label{Hartfiel-1}`, lines 243–250;
  Lemma 3.1, `\label{lem2-N}`, `\label{lem2-N-1}`, lines 261–292) of `arXiv:2103.06174`.

## Formalization notes

None.
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder Topology

namespace Papers.arxiv_2103_06174

section ScalarProducts

/-- Elementary AM-GM inequality `2 * √(u * v) ≤ u + v` for nonnegative reals `u, v`. -/
private lemma two_mul_sqrt_mul_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2 * √(u * v) ≤ u + v := by
  rw [Real.sqrt_mul hu v]
  nlinarith [sq_nonneg (√u - √v), Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- For nonnegative real sequences `a₁, …, aₙ` and `b₁, …, bₙ` (`n ≥ 1`),
`∏ t, a t + ∏ t, b t + (2 ^ n - 2) * √(∏ t, a t * b t) ≤ ∏ t, (a t + b t)`. -/
theorem prod_add_ge_prod_add_prod_add_geom {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∏ t, a t + ∏ t, b t + ((2 : ℝ) ^ n - 2) * √(∏ t, a t * b t) ≤ ∏ t, (a t + b t) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc]
    set a' : Fin k → ℝ := fun t ↦ a t.castSucc
    set b' : Fin k → ℝ := fun t ↦ b t.castSucc
    set x : ℝ := a (Fin.last k)
    set y : ℝ := b (Fin.last k)
    have ha' : ∀ t, 0 ≤ a' t := fun t ↦ ha t.castSucc
    have hb' : ∀ t, 0 ≤ b' t := fun t ↦ hb t.castSucc
    have hprod_ab' : ∏ t : Fin k, a' t * b' t = (∏ t : Fin k, a' t) * ∏ t : Fin k, b' t :=
      Finset.prod_mul_distrib
    have hih := ih ha' hb'
    rw [hprod_ab'] at hih ⊢
    set A : ℝ := ∏ t : Fin k, a' t
    set B : ℝ := ∏ t : Fin k, b' t
    have hA : 0 ≤ A := Finset.prod_nonneg fun t _ ↦ ha' t
    have hB : 0 ≤ B := Finset.prod_nonneg fun t _ ↦ hb' t
    have hx : 0 ≤ x := ha (Fin.last k)
    have hy : 0 ≤ y := hb (Fin.last k)
    have hmul : (A + B + ((2 : ℝ) ^ k - 2) * √(A * B)) * (x + y) ≤
        (∏ t : Fin k, (a' t + b' t)) * (x + y) :=
      mul_le_mul_of_nonneg_right hih (add_nonneg hx hy)
    have hG_prod : √((A * B) * (x * y)) = √((A * x) * (B * y)) := by
      congr 1
      ring
    have hG_eq : √(A * B) * √(x * y) = √((A * x) * (B * y)) := by
      rw [← Real.sqrt_mul (mul_nonneg hA hB) (x * y), hG_prod]
    have h1 : 2 * √((A * x) * (B * y)) ≤ A * y + B * x := by
      have h := two_mul_sqrt_mul_le (mul_nonneg hA hy) (mul_nonneg hB hx)
      have heq : (A * x) * (B * y) = (A * y) * (B * x) := by ring
      simpa only [heq] using h
    have h2 : 2 * √(x * y) ≤ x + y := two_mul_sqrt_mul_le hx hy
    have hk2 : 0 ≤ (2 : ℝ) ^ k - 2 := by
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
      linarith
    have hstep2 :
        ((2 : ℝ) ^ k - 2) * (2 * √((A * x) * (B * y))) ≤
          ((2 : ℝ) ^ k - 2) * (√(A * B) * (x + y)) := by
      have hnonneg : 0 ≤ √(A * B) := Real.sqrt_nonneg _
      have h2' : √(A * B) * (2 * √(x * y)) ≤ √(A * B) * (x + y) :=
        mul_le_mul_of_nonneg_left h2 hnonneg
      have h2'' : 2 * √((A * x) * (B * y)) ≤ √(A * B) * (x + y) := by
        linarith [hG_eq]
      exact mul_le_mul_of_nonneg_left h2'' hk2
    have hpow_succ : (2 : ℝ) ^ (k + 1) - 2 = 2 + ((2 : ℝ) ^ k - 2) * 2 := by
      rw [pow_succ']
      ring
    rw [hG_prod]
    ring_nf at hmul h1 hstep2 hpow_succ ⊢
    linarith [hmul, h1, hstep2, hpow_succ]

/-- Specialization of `prod_add_ge_prod_add_prod_add_geom` to equal summands: for `n ≥ 1` and
`x, y ≥ 0`, `x + y + (2 ^ n - 2) * √(x * y) ≤ (x ^ (1 / n) + y ^ (1 / n)) ^ n`. -/
theorem rpow_add_rpow_pow_ge {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y + ((2 : ℝ) ^ n - 2) * √(x * y) ≤ (x ^ ((1 : ℝ) / n) + y ^ ((1 : ℝ) / n)) ^ n := by
  have hxpow : (x ^ ((1 : ℝ) / n)) ^ n = x := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hx (by omega)
  have hypow : (y ^ ((1 : ℝ) / n)) ^ n = y := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hy (by omega)
  have h := prod_add_ge_prod_add_prod_add_geom hn
    (a := fun _ : Fin n ↦ x ^ ((1 : ℝ) / n))
    (b := fun _ : Fin n ↦ y ^ ((1 : ℝ) / n))
    (fun _ ↦ Real.rpow_nonneg hx _)
    (fun _ ↦ Real.rpow_nonneg hy _)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, hxpow, hypow] at h
  exact h

end ScalarProducts

section Hartfiel

/-- Hartfiel's determinant inequality when `A` is positive definite, proved via simultaneous
`*`-congruence diagonalization. -/
private lemma hartfiel_det_add_ge_of_posDef {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (hB : B.PosSemidef) :
    RCLike.re A.det + RCLike.re B.det +
        ((2 : ℝ) ^ n - 2) * √(RCLike.re A.det * RCLike.re B.det) ≤
      RCLike.re (A + B).det := by
  obtain ⟨P, d, hP, hPAP, hPBP⟩ :=
    hA.exists_simultaneous_conjTranspose_congruence_diag hB.isHermitian
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := by
    have hdiag_psd : (diagonal (RCLike.ofReal ∘ d)).PosSemidef :=
      hPBP ▸ hB.conjTranspose_mul_mul_same P
    intro i
    exact RCLike.ofReal_nonneg.mp (posSemidef_diagonal_iff.mp hdiag_psd i)
  let c : ℝ := ‖P.det‖ ^ 2
  have hPdet_ne : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hc_pos : 0 < c := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hPdet_ne)
  have hcongr_det (M : Matrix (Fin n) (Fin n) 𝕜) :
      RCLike.re (Pᴴ * M * P).det = c * RCLike.re M.det := by
    have hdet : (Pᴴ * M * P).det = ((c : ℝ) : 𝕜) * M.det := by
      rw [det_mul, det_mul, det_conjTranspose]
      have hstar : star P.det * P.det = ((c : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      calc
        star P.det * M.det * P.det = (star P.det * P.det) * M.det := by ring
        _ = ((c : ℝ) : 𝕜) * M.det := by rw [hstar]
    rw [hdet]
    simp
  have hA_det : c * RCLike.re A.det = 1 := by
    rw [← hcongr_det A, hPAP]
    simp
  have hB_det : c * RCLike.re B.det = ∏ i : Fin n, d i := by
    rw [← hcongr_det B, hPBP, det_diagonal]
    change RCLike.re (∏ i : Fin n, ((d i : ℝ) : 𝕜)) = ∏ i : Fin n, d i
    rw [← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hAB_det : c * RCLike.re (A + B).det = ∏ i : Fin n, (1 + d i) := by
    have hsum : Pᴴ * (A + B) * P = diagonal fun i : Fin n ↦ ((1 + d i : ℝ) : 𝕜) := by
      calc
        Pᴴ * (A + B) * P = Pᴴ * A * P + Pᴴ * B * P := by noncomm_ring
        _ = 1 + diagonal (RCLike.ofReal ∘ d) := by rw [hPAP, hPBP]
        _ = diagonal fun i : Fin n ↦ ((1 + d i : ℝ) : 𝕜) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
    rw [← hcongr_det (A + B), hsum, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  have hprod_ineq :
      1 + ∏ i : Fin n, d i + ((2 : ℝ) ^ n - 2) * √(1 * ∏ i : Fin n, d i) ≤
        ∏ i : Fin n, (1 + d i) := by
    simpa using prod_add_ge_prod_add_prod_add_geom hn (fun _ ↦ zero_le_one) hd_nonneg
  rw [← hAB_det] at hprod_ineq
  rw [← hA_det, ← hB_det] at hprod_ineq
  have hsqrt :
      √((c * RCLike.re A.det) * (c * RCLike.re B.det)) =
        c * √(RCLike.re A.det * RCLike.re B.det) := by
    have heq :
        (c * RCLike.re A.det) * (c * RCLike.re B.det) =
          c ^ 2 * (RCLike.re A.det * RCLike.re B.det) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
  rw [hsqrt] at hprod_ineq
  have hmul :
      c * (RCLike.re A.det + RCLike.re B.det +
          ((2 : ℝ) ^ n - 2) * √(RCLike.re A.det * RCLike.re B.det)) ≤
        c * RCLike.re (A + B).det := by
    linarith
  exact le_of_mul_le_mul_left hmul hc_pos

/-- **Hartfiel's determinant inequality.** For `n × n` positive-semidefinite matrices `A` and `B`
(`n ≥ 1`), `RCLike.re A.det + RCLike.re B.det + (2 ^ n - 2) * √(RCLike.re A.det * RCLike.re B.det)`
is at most `RCLike.re (A + B).det`. -/
theorem hartfiel_det_add_ge {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re A.det + RCLike.re B.det +
        ((2 : ℝ) ^ n - 2) * √(RCLike.re A.det * RCLike.re B.det) ≤
      RCLike.re (A + B).det := by
  let f : ℝ → Matrix (Fin n) (Fin n) 𝕜 :=
    fun ε ↦ A + (ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)
  have hf_cont : Continuous f := by fun_prop
  have hlhs_cont :
      Continuous fun ε : ℝ ↦
        RCLike.re (f ε).det + RCLike.re B.det +
          ((2 : ℝ) ^ n - 2) * √(RCLike.re (f ε).det * RCLike.re B.det) := by
    have hdet : Continuous fun ε : ℝ ↦ RCLike.re (f ε).det :=
      RCLike.continuous_re.comp hf_cont.matrix_det
    fun_prop
  have hrhs_cont : Continuous fun ε : ℝ ↦ RCLike.re (f ε + B).det :=
    RCLike.continuous_re.comp (hf_cont.add continuous_const).matrix_det
  have hev :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        RCLike.re (f ε).det + RCLike.re B.det +
            ((2 : ℝ) ^ n - 2) * √(RCLike.re (f ε).det * RCLike.re B.det) ≤
          RCLike.re (f ε + B).det := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεI : ((ε : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).PosDef :=
      Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
    exact hartfiel_det_add_ge_of_posDef hn (Matrix.PosDef.posSemidef_add hA hεI) hB
  have hlim :=
    le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt hrhs_cont.continuousWithinAt hev
  simpa [f] using hlim

end Hartfiel

section PartialIsometry

/-- For `D = diag(λ₁, …, λₙ)` with `λ₁ ≥ ⋯ ≥ λₙ ≥ 0` and an `n × (k + 1)` partial isometry
`U = (u₁, V)` (`Uᴴ * U = 1`) whose first column `u₁` vanishes below row `m`,
`λ_m * Re det(Vᴴ * D_m * V) ≤ Re det(Uᴴ * D * U)` where
`D_m = diag(λ_m, …, λ_m, λ_{m+1}, …, λₙ)`. -/
theorem partial_isometry_diag_det_ge {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}
    {lam : Fin n → ℝ} (hanti : Antitone lam) (hnonneg : ∀ i, 0 ≤ lam i)
    {U : Matrix (Fin n) (Fin (k + 1)) 𝕜} (hU : Uᴴ * U = 1)
    {m : Fin n} (hm : ∀ i : Fin n, m < i → U i 0 = 0) :
    let D : Matrix (Fin n) (Fin n) 𝕜 := diagonal (fun i ↦ (lam i : 𝕜))
    let D_m : Matrix (Fin n) (Fin n) 𝕜 :=
      diagonal (fun i : Fin n ↦ ((if i ≤ m then lam m else lam i : ℝ) : 𝕜))
    let V : Matrix (Fin n) (Fin k) 𝕜 := U.submatrix id Fin.succ
    lam m * RCLike.re (Vᴴ * D_m * V).det ≤ RCLike.re (Uᴴ * D * U).det := by
  intro D D_m V
  have hDm_psd : D_m.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    split_ifs
    · exact RCLike.ofReal_nonneg.mpr (hnonneg m)
    · exact RCLike.ofReal_nonneg.mpr (hnonneg i)
  have hsub_psd : (D - D_m).PosSemidef := by
    have heq :
        D - D_m =
          diagonal (fun i : Fin n ↦ ((lam i - if i ≤ m then lam m else lam i : ℝ) : 𝕜)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, D_m, hij]
    rw [heq, posSemidef_diagonal_iff]
    intro i
    split_ifs with him
    · exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hanti him))
    · simp
  have hUDm_psd : (Uᴴ * D_m * U).PosSemidef := hDm_psd.conjTranspose_mul_mul_same U
  have hle : Uᴴ * D_m * U ≤ Uᴴ * D * U := by
    rw [Matrix.le_iff]
    have heq : Uᴴ * D * U - Uᴴ * D_m * U = Uᴴ * (D - D_m) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    exact hsub_psd.conjTranspose_mul_mul_same U
  have hdet_le : RCLike.re (Uᴴ * D_m * U).det ≤ RCLike.re (Uᴴ * D * U).det :=
    (RCLike.le_iff_re_im.mp (hUDm_psd.det_le_det hle)).1
  have hcol0 (i : Fin n) :
      ((if i ≤ m then lam m else lam i : ℝ) : 𝕜) * U i 0 = (lam m : 𝕜) * U i 0 := by
    by_cases him : i ≤ m
    · simp [him]
    · have hlt : m < i := lt_of_not_ge him
      simp [him, hm i hlt]
  have hM_entry {p : ℕ} (W : Matrix (Fin n) (Fin p) 𝕜) (a b : Fin p) :
      (Wᴴ * D_m * W) a b =
        ∑ i : Fin n, star (W i a) * (((if i ≤ m then lam m else lam i : ℝ) : 𝕜) * W i b) := by
    simp [D_m, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_assoc]
  have hM00 : (Uᴴ * D_m * U) 0 0 = (lam m : 𝕜) := by
    rw [hM_entry]
    have hsum :
        (∑ i : Fin n, star (U i 0) * (((if i ≤ m then lam m else lam i : ℝ) : 𝕜) * U i 0)) =
          (lam m : 𝕜) * ∑ i : Fin n, star (U i 0) * U i 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcol0 i]
      ring
    rw [hsum]
    have h00 : ∑ i : Fin n, star (U i 0) * U i 0 = 1 := by
      have h := congr_fun (congr_fun hU 0) 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
      exact h
    rw [h00, mul_one]
  have hMi0 (j : Fin k) : (Uᴴ * D_m * U) j.succ 0 = 0 := by
    rw [hM_entry]
    have hsum :
        (∑ i : Fin n, star (U i j.succ) * (((if i ≤ m then lam m else lam i : ℝ) : 𝕜) * U i 0)) =
          (lam m : 𝕜) * ∑ i : Fin n, star (U i j.succ) * U i 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcol0 i]
      ring
    rw [hsum]
    have hj0 : ∑ i : Fin n, star (U i j.succ) * U i 0 = 0 := by
      have h := congr_fun (congr_fun hU j.succ) 0
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j)] at h
      exact h
    rw [hj0, mul_zero]
  have hMsub : (Uᴴ * D_m * U).submatrix Fin.succ Fin.succ = Vᴴ * D_m * V := by
    ext i j
    rw [Matrix.submatrix_apply, hM_entry, hM_entry]
    simp [V]
  have hMdet : (Uᴴ * D_m * U).det = (lam m : 𝕜) * (Vᴴ * D_m * V).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [hM00, hMi0, hMsub]
  have hdet_eq : RCLike.re (Uᴴ * D_m * U).det = lam m * RCLike.re (Vᴴ * D_m * V).det := by
    rw [hMdet]
    simp
  linarith

end PartialIsometry

end Papers.arxiv_2103_06174
