module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2106_06084.ArtinHasseSeries
public import Papers.arxiv_2106_06084.ConvolutionDeterminant

import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Artin–Hasse Determinant and $p$-Adic Unit Theorem

This module formalizes the Main Theorem (`\label{thm:main}`, lines 149–155) and Corollary 4.5
(`\label{corr:hass_nonzero}`, lines 438–458, including the Legendre floor-sum valuation identity
on line 455) of Matthew Schmidt, *A determinant of the Artin-Hasse exponential coefficients*
(`arXiv:2106.06084v1`), proved under standard Lean axioms.

Combining the binomial–$p$-element determinant evaluation
$\det\bigl(\binom{p i}{j} h_{p i - j}\bigr)_{1 \le i, j \le \ell} = p^{\sum_{k=1}^{\ell} k}$
(`ConvolutionDeterminant`) with the relation $u_n = h_n / n!$, we establish:
1. The closed-form rational determinant evaluation
   $$\det(u_{p i - j})_{1 \le i, j \le \ell}
     = \prod_{k=1}^{\ell} \frac{k!\, p^k}{(p k)!} > 0$$
   for every prime $p$ and $\ell \ge 0$ (`det_artinHasseMinorMatrix_of_one_le`,
   `det_artinHasseMinorMatrix`, `det_artinHasseMinorMatrix_pos`).
2. Legendre's factorial valuation identity $\mathrm{ord}_p((p k)!) = k + \mathrm{ord}_p(k!)$ and
   vanishing of the $p$-adic valuation $\mathrm{ord}_p\bigl(\det(u_{p i - j})\bigr) = 0$
   (`padicValNat_factorial_mul_prime`, `padicValRat_det_artinHasseMinorMatrix`,
   `norm_det_artinHasseMinorMatrix_padic`).
3. Invertibility of $\det(u_{p i - j})_{1 \le i, j \le \ell}$ in both $\mathbb{Z}_{(p)} =
   \mathbb{Z}_p \cap \mathbb{Q}$ (`Rat.locSubring p`) and $\mathbb{Z}_p$ (`ℤ_[p]`), together with
   the $(\ell + 1) \times (\ell + 1)$ leading principal minors of the transpose of the
   Cartier-twisted operator matrix `artinHassePhiMatrix`
   (`isUnit_det_artinHasseMinorMatrix_locSubring`, `isUnit_det_artinHasseMinorMatrixPadic`,
   `det_artinHasseMinorMatrixPadic_eq_and_isUnit`,
   `isUnit_det_transpose_artinHassePhiMatrix_succ`).
4. Concrete intended-domain benchmarks at $(p, \ell) = (3, 2)$ and $(p, \ell) = (2, 3)$.

## Main declarations

* `Papers.arxiv_2106_06084.artinHasseMinorMatrixPadic`,
  `Papers.arxiv_2106_06084.coe_det_artinHasseMinorMatrixPadic`,
  `Papers.arxiv_2106_06084.det_transpose_artinHassePhiMatrix_succ_eq`: $p$-adic minor matrix
  over $\mathbb{Z}_p$, cast compatibility to $\mathbb{Q}_p$, and identification with the leading
  principal minor of `artinHassePhiMatrix`.
* `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix_of_one_le`,
  `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix`,
  `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix_pos`: closed-form rational evaluation and
  strict positivity of $\det(u_{p i - j})_{1 \le i, j \le \ell}$.
* `Papers.arxiv_2106_06084.sum_Icc_div_pow_add_eq`,
  `Papers.arxiv_2106_06084.tsum_div_pow_succ_add_eq`,
  `Papers.arxiv_2106_06084.padicValNat_factorial_mul_prime`,
  `Papers.arxiv_2106_06084.padicValRat_factor_eq_zero`,
  `Papers.arxiv_2106_06084.padicValRat_det_artinHasseMinorMatrix`,
  `Papers.arxiv_2106_06084.norm_det_artinHasseMinorMatrix_padic`: Legendre valuation shift
  identities and $p$-adic norm $1$.
* `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix_mem_locSubring`,
  `Papers.arxiv_2106_06084.isUnit_det_artinHasseMinorMatrix_locSubring`,
  `Papers.arxiv_2106_06084.isUnit_det_artinHasseMinorMatrixPadic`,
  `Papers.arxiv_2106_06084.det_artinHasseMinorMatrixPadic_eq_and_isUnit`,
  `Papers.arxiv_2106_06084.det_artinHasseMinorMatrixPadic_eq_and_isUnit_of_one_le`,
  `Papers.arxiv_2106_06084.isUnit_det_transpose_artinHassePhiMatrix_succ`: invertibility in
  $\mathbb{Z}_{(p)}^{\times}$ and $\mathbb{Z}_p^{\times}$.
* `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix_three_two`,
  `Papers.arxiv_2106_06084.isUnit_det_artinHasseMinorMatrixPadic_three_two`,
  `Papers.arxiv_2106_06084.artinHasseMinorMatrix_two_three_zero_two`,
  `Papers.arxiv_2106_06084.det_artinHasseMinorMatrix_two_three`,
  `Papers.arxiv_2106_06084.isUnit_det_artinHasseMinorMatrixPadic_two_three`: concrete benchmarks
  at $(p, \ell) = (3, 2)$ and $(p, \ell) = (2, 3)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06084

open scoped Finset

/-! ### 1. Artin–Hasse minor matrices, closed-form determinant, and $p$-adic unit theorem -/

/-- The `ℓ × ℓ` Artin–Hasse determinant matrix `(u_{p i - j})_{1 ≤ i, j ≤ ℓ}` over `ℤ_[p]`, with
`u_n = 0` for `n < 0`. -/
def artinHasseMinorMatrixPadic (p : ℕ) [Fact p.Prime] (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) ℤ_[p] :=
  Matrix.of fun i j ↦ artinHasseUIntPadic p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))

/-- Unfolding lemma for `artinHasseMinorMatrixPadic`. -/
theorem artinHasseMinorMatrixPadic_def (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    artinHasseMinorMatrixPadic p ℓ =
      Matrix.of fun i j : Fin ℓ ↦ artinHasseUIntPadic p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
  rw [artinHasseMinorMatrixPadic]

/-- Entry formula for `artinHasseMinorMatrixPadic`. -/
@[simp, grind =]
theorem artinHasseMinorMatrixPadic_apply (p : ℕ) [Fact p.Prime] {ℓ : ℕ} (i j : Fin ℓ) :
    artinHasseMinorMatrixPadic p ℓ i j =
      artinHasseUIntPadic p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
  rw [artinHasseMinorMatrixPadic_def, Matrix.of_apply]

/-- Mapping `artinHasseMinorMatrixPadic p ℓ` from `ℤ_[p]` to `ℚ_[p]` agrees with casting
`artinHasseMinorMatrix p ℓ` from `ℚ` to `ℚ_[p]`. -/
theorem map_coe_artinHasseMinorMatrixPadic (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    (artinHasseMinorMatrixPadic p ℓ).map PadicInt.Coe.ringHom =
      (artinHasseMinorMatrix p ℓ).map (Rat.castHom ℚ_[p]) := by
  ext i j; simp

/-- Coercing `(artinHasseMinorMatrixPadic p ℓ).det` from `ℤ_[p]` to `ℚ_[p]` yields the cast of
`(artinHasseMinorMatrix p ℓ).det`. -/
@[simp]
theorem coe_det_artinHasseMinorMatrixPadic (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    (((artinHasseMinorMatrixPadic p ℓ).det : ℤ_[p]) : ℚ_[p]) =
      ((artinHasseMinorMatrix p ℓ).det : ℚ_[p]) := by
  rw [← PadicInt.Coe.ringHom_apply, RingHom.map_det, RingHom.mapMatrix_apply,
    map_coe_artinHasseMinorMatrixPadic, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Rat.coe_castHom]

/-- Identification of `(artinHasseMinorMatrixPadic p ℓ).det` with the `(ℓ + 1) × (ℓ + 1)`
leading principal minor of the transpose of `artinHassePhiMatrix`. -/
theorem det_transpose_artinHassePhiMatrix_succ_eq (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    (artinHassePhiMatrix p (ℓ + 1)).transpose.det = (artinHasseMinorMatrixPadic p ℓ).det := by
  rw [det_transpose_artinHassePhiMatrix_succ, artinHasseMinorMatrixPadic_def]

private lemma prod_fin_succ_eq_prod_Icc {M : Type*} [CommMonoid M] (ℓ : ℕ) (f : ℕ → M) :
    (∏ i : Fin ℓ, f (i.1 + 1)) = ∏ k ∈ Finset.Icc 1 ℓ, f k := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Closed-form rational formula for `det (u_{p i - j})_{1 ≤ i, j ≤ ℓ}` when `p` is prime and
`1 ≤ ℓ`:
`(artinHasseMinorMatrix p ℓ).det = ∏ k ∈ Finset.Icc 1 ℓ, (k! * p ^ k) / (p * k)!`. -/
theorem det_artinHasseMinorMatrix_of_one_le {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (artinHasseMinorMatrix p ℓ).det =
      ∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ) * (p : ℚ) ^ k) / ((p * k).factorial : ℚ) := by
  let B : Matrix (Fin ℓ) (Fin ℓ) ℚ :=
    Matrix.of fun r c ↦ ((c.1 + 1).factorial : ℚ)⁻¹ * artinHasseMinorMatrix p ℓ r c
  have hscaled :
      (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).factorial : ℚ) * B i j).det =
        (Matrix.of fun i j : Fin ℓ ↦
          (((p * (i.1 + 1)).choose (j.1 + 1) *
            pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)).det := by
    congr 1; ext i j
    simp only [Matrix.of_apply, B, artinHasseMinorMatrix_apply]
    have hcast : (p : ℤ) * ((i.1 : ℤ) + 1) - ((j.1 : ℤ) + 1) =
        ((p * (i.1 + 1) : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, ← factorial_div_mul_artinHasseUInt hp]; ring
  have hB : B.det = (∏ j : Fin ℓ, ((j.1 + 1).factorial : ℚ)⁻¹) *
      (artinHasseMinorMatrix p ℓ).det := Matrix.det_mul_row _ _
  rw [Matrix.det_mul_column, hB,
    det_choose_mul_pElementCount_eq_pow_mul_card hp hℓ, card_staircaseTableau, Nat.cast_pow,
    ← pow_add] at hscaled
  have hsum : ℓ + ∑ k ∈ Finset.Icc 1 (ℓ - 1), k = ∑ k ∈ Finset.Icc 1 ℓ, k := by
    have htop : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
    rw [← htop, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (ℓ - 1)), htop, add_comm]
  rw [hsum, ← Finset.prod_pow_eq_pow_sum,
    prod_fin_succ_eq_prod_Icc ℓ (fun k ↦ ((p * k).factorial : ℚ)),
    prod_fin_succ_eq_prod_Icc ℓ (fun k ↦ ((k.factorial : ℚ))⁻¹)] at hscaled
  have hden_ne : (∏ k ∈ Finset.Icc 1 ℓ, ((p * k).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hinv_ne : (∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ))⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, eq_div_iff hden_ne]
  apply mul_left_cancel₀ hinv_ne
  calc
    (∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ))⁻¹) *
        ((artinHasseMinorMatrix p ℓ).det * ∏ k ∈ Finset.Icc 1 ℓ, ((p * k).factorial : ℚ))
      = (∏ k ∈ Finset.Icc 1 ℓ, ((p * k).factorial : ℚ)) *
          ((∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ))⁻¹) *
            (artinHasseMinorMatrix p ℓ).det) := by ring
    _ = ∏ k ∈ Finset.Icc 1 ℓ, (p : ℚ) ^ k := hscaled
    _ = (∏ k ∈ Finset.Icc 1 ℓ, (((k.factorial : ℚ))⁻¹ * (k.factorial : ℚ))) *
          ∏ k ∈ Finset.Icc 1 ℓ, (p : ℚ) ^ k := by
        have hone : (∏ k ∈ Finset.Icc 1 ℓ, (((k.factorial : ℚ))⁻¹ * (k.factorial : ℚ))) = 1 :=
          Finset.prod_eq_one fun k _ ↦
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        rw [hone, one_mul]
    _ = (∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ))⁻¹) *
          ((∏ k ∈ Finset.Icc 1 ℓ, (k.factorial : ℚ)) *
            ∏ k ∈ Finset.Icc 1 ℓ, (p : ℚ) ^ k) := by
        rw [Finset.prod_mul_distrib, mul_assoc]

/-- Closed-form rational formula for `det (u_{p i - j})_{1 ≤ i, j ≤ ℓ}` for every prime `p` and
every `ℓ : ℕ`:
`(artinHasseMinorMatrix p ℓ).det = ∏ k ∈ Finset.Icc 1 ℓ, (k! * p ^ k) / (p * k)!`. -/
theorem det_artinHasseMinorMatrix {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (artinHasseMinorMatrix p ℓ).det =
      ∏ k ∈ Finset.Icc 1 ℓ, ((k.factorial : ℚ) * (p : ℚ) ^ k) / ((p * k).factorial : ℚ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [artinHasseMinorMatrix_def]
  · exact det_artinHasseMinorMatrix_of_one_le hp hℓ

/-- Strict positivity `(artinHasseMinorMatrix p ℓ).det > 0` for every prime `p` and `ℓ : ℕ`. -/
theorem det_artinHasseMinorMatrix_pos {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    0 < (artinHasseMinorMatrix p ℓ).det := by
  rw [det_artinHasseMinorMatrix hp ℓ]
  refine Finset.prod_pos fun k _ ↦ ?_
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hk_pos : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpk_pos : (0 : ℚ) < ((p * k).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (p * k))
  positivity

/-- Finite Legendre floor-sum shift identity: for `0 < p` and `k, N : ℕ`,
`∑ j ∈ Finset.Icc 1 N, k / p ^ j + k = ∑ j ∈ Finset.Icc 1 (N + 1), (k * p) / p ^ j`. -/
theorem sum_Icc_div_pow_add_eq {p : ℕ} (hp : 0 < p) (k N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, k / p ^ j + k = ∑ j ∈ Finset.Icc 1 (N + 1), (k * p) / p ^ j := by
  induction N with
  | zero => simp [Nat.mul_div_cancel k hp]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1 + 1)]
    have hdiv : (k * p) / p ^ (N + 1 + 1) = k / p ^ (N + 1) := by
      rw [pow_succ (a := p) (n := N + 1), Nat.mul_div_mul_right k (p ^ (N + 1)) hp]
    rw [hdiv]; omega

/-- Infinite Legendre floor-sum shift identity: for `1 < p` and `k : ℕ`,
`(∑' j : ℕ, k / p ^ (j + 1)) + k = ∑' j : ℕ, (k * p) / p ^ (j + 1)`. -/
theorem tsum_div_pow_succ_add_eq {p : ℕ} (hp : 1 < p) (k : ℕ) :
    (∑' j : ℕ, k / p ^ (j + 1)) + k = ∑' j : ℕ, (k * p) / p ^ (j + 1) := by
  have hvan1 : ∀ j ∉ Finset.range k, k / p ^ (j + 1) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hlt : k < p ^ (j + 1) :=
      lt_of_le_of_lt hj ((Nat.lt_succ_self j).trans (Nat.lt_pow_self hp))
    exact Nat.div_eq_zero_iff.mpr (Or.inr hlt)
  have hvan2 : ∀ j ∉ Finset.range (k + 1), (k * p) / p ^ (j + 1) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have hlt : k < p ^ j :=
      lt_of_lt_of_le (Nat.lt_pow_self hp) (Nat.pow_le_pow_right (by omega) (by omega : k ≤ j))
    have hmul : k * p < p ^ (j + 1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
    exact Nat.div_eq_zero_iff.mpr (Or.inr hmul)
  rw [tsum_eq_sum hvan1, tsum_eq_sum hvan2]
  have hreindex : ∀ M (g : ℕ → ℕ),
      (∑ j ∈ Finset.range M, g (j + 1)) = ∑ j ∈ Finset.Icc 1 M, g j := by
    intro M g
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 M), ih]
  rw [hreindex k (fun j ↦ k / p ^ j), hreindex (k + 1) (fun j ↦ (k * p) / p ^ j)]
  exact sum_Icc_div_pow_add_eq (by omega) k k

/-- Legendre factorial valuation identity: for a prime `p` and any `k : ℕ`,
`padicValNat p (p * k).factorial = k + padicValNat p k.factorial`. -/
theorem padicValNat_factorial_mul_prime {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicValNat p (p * k).factorial = k + padicValNat p k.factorial := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Nat.padicValNat_def]
  · rw [Nat.padicValNat_def, Nat.padicValNat_def, mul_comm p k]
    set N : ℕ := Nat.log p k + 1
    have hlog1 : Nat.log p k < N + 1 := by omega
    have hlog2 : Nat.log p (k * p) < N + 2 := by
      have hlt_k : k < p ^ N := Nat.lt_pow_succ_log_self hp.one_lt k
      have hlt_kp : k * p < p ^ (N + 1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_right hlt_k hp.pos
      have hkp_ne : k * p ≠ 0 := mul_ne_zero hk hp.ne_zero
      exact Nat.lt_succ_of_le (Nat.le_of_lt (Nat.log_lt_of_lt_pow hkp_ne hlt_kp))
    rw [multiplicity_factorial hlog1, multiplicity_factorial hlog2]
    have hIco1 : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
    have hIco2 : Finset.Ico 1 (N + 2) = Finset.Icc 1 (N + 1) := rfl
    rw [hIco1, hIco2, ← sum_Icc_div_pow_add_eq hp.pos k N, add_comm]

/-- Each factor `(k! * p ^ k) / (p * k)!` in the Artin–Hasse determinant product has `p`-adic
valuation `0`. -/
theorem padicValRat_factor_eq_zero {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicValRat p (((k.factorial : ℚ) * (p : ℚ) ^ k) / ((p * k).factorial : ℚ)) = 0 := by
  have hp : p.Prime := Fact.out
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpk_pow_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpk_ne : ((p * k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p * k))
  rw [padicValRat.div (mul_ne_zero hk_ne hpk_pow_ne) hpk_ne, padicValRat.mul hk_ne hpk_pow_ne,
    padicValRat.pow, padicValRat.self hp.one_lt, mul_one, padicValRat.of_nat, padicValRat.of_nat,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def, padicValNat_factorial_mul_prime]
  push_cast; ring

private lemma padicValRat_prod_of_ne_zero {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ℚ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValRat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValRat p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    rw [Finset.prod_insert ha, padicValRat.mul ha_ne hs_ne, Finset.sum_insert ha,
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

/-- The `p`-adic valuation of `(artinHasseMinorMatrix p ℓ).det` vanishes for every prime `p` and
`ℓ : ℕ`. -/
theorem padicValRat_det_artinHasseMinorMatrix {p : ℕ} [Fact p.Prime] (ℓ : ℕ) :
    padicValRat p (artinHasseMinorMatrix p ℓ).det = 0 := by
  have hp : p.Prime := Fact.out
  rw [det_artinHasseMinorMatrix hp ℓ, padicValRat_prod_of_ne_zero]
  · exact Finset.sum_eq_zero fun k _ ↦ padicValRat_factor_eq_zero k
  · intro k _
    exact div_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p * k)))

/-- In `ℚ_[p]`, `(artinHasseMinorMatrix p ℓ).det` has `p`-adic norm equal to `1`. -/
theorem norm_det_artinHasseMinorMatrix_padic {p : ℕ} [Fact p.Prime] (ℓ : ℕ) :
    ‖((artinHasseMinorMatrix p ℓ).det : ℚ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hne : (artinHasseMinorMatrix p ℓ).det ≠ 0 := (det_artinHasseMinorMatrix_pos hp ℓ).ne'
  rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hne, padicValRat_det_artinHasseMinorMatrix,
    neg_zero, zpow_zero, Rat.cast_one]

/-- `(artinHasseMinorMatrix p ℓ).det` belongs to the `p`-local subring `Rat.locSubring p`. -/
theorem det_artinHasseMinorMatrix_mem_locSubring {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (artinHasseMinorMatrix p ℓ).det ∈ Rat.locSubring p := by
  let _ : Fact p.Prime := ⟨hp⟩
  set q : ℚ := (artinHasseMinorMatrix p ℓ).det
  have hval : padicValRat p q = 0 := padicValRat_det_artinHasseMinorMatrix ℓ
  have hden_val : multiplicity p q.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
    · rw [padicValRat_def, hnum] at hval; omega
    · exact hden
  rw [Nat.multiplicity_eq_zero_iff] at hden_val
  rcases hden_val with hp1 | hden0 | hndvd
  · exact absurd hp1 hp.ne_one
  · exact absurd hden0 q.den_nz
  · exact (Rat.mem_locSubring_iff_not_dvd hp).mpr hndvd

/-- `(artinHasseMinorMatrix p ℓ).det` is a unit of the `p`-local rational subring
`Rat.locSubring p = ℤ_p ∩ ℚ`. -/
theorem isUnit_det_artinHasseMinorMatrix_locSubring {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    ∃ u : (Rat.locSubring p)ˣ, (u : ℚ) = (artinHasseMinorMatrix p ℓ).det := by
  let _ : Fact p.Prime := ⟨hp⟩
  set q : ℚ := (artinHasseMinorMatrix p ℓ).det
  have hq_ne : q ≠ 0 := (det_artinHasseMinorMatrix_pos hp ℓ).ne'
  have hq_mem : q ∈ Rat.locSubring p := det_artinHasseMinorMatrix_mem_locSubring hp ℓ
  have hval : padicValRat p q = 0 := padicValRat_det_artinHasseMinorMatrix ℓ
  have hnum_val : padicValInt p q.num = 0 := by
    rcases Rat.num_or_den_zero_padicVal q hp with hnum | hden
    · exact hnum
    · rw [padicValRat_def, hden] at hval; omega
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne)
  have hndvd_num : ¬ p ∣ q.num.natAbs := by
    change multiplicity p q.num.natAbs = 0 at hnum_val
    rw [Nat.multiplicity_eq_zero_iff] at hnum_val
    rcases hnum_val with hp1 | h0 | hndvd
    · exact absurd hp1 hp.ne_one
    · exact absurd h0 hnum_ne
    · exact hndvd
  have hqinv_mem : q⁻¹ ∈ Rat.locSubring p :=
    Rat.inv_mem_locSubring_of_coprime_num
      (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hndvd_num))
  exact ⟨⟨⟨q, hq_mem⟩, ⟨q⁻¹, hqinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hq_ne),
    Subtype.ext (inv_mul_cancel₀ hq_ne)⟩, rfl⟩

/-- The `p`-adic Artin–Hasse determinant `(artinHasseMinorMatrixPadic p ℓ).det` is a unit in
`ℤ_[p]` (`(artinHasseMinorMatrixPadic p ℓ).det ∈ ℤ_[p]ˣ`). -/
theorem isUnit_det_artinHasseMinorMatrixPadic (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    IsUnit (artinHasseMinorMatrixPadic p ℓ).det := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def, coe_det_artinHasseMinorMatrixPadic]
  exact norm_det_artinHasseMinorMatrix_padic ℓ

/-- Closed-form formula and `p`-adic unit theorem for `(artinHasseMinorMatrixPadic p ℓ).det` for
all `ℓ : ℕ`: in `ℚ_[p]`,
`((artinHasseMinorMatrixPadic p ℓ).det : ℚ_[p]) = ∏_{k=1}^ℓ (k! * p ^ k) / (p * k)!`, and
`(artinHasseMinorMatrixPadic p ℓ).det` is a unit in `ℤ_[p]`. -/
theorem det_artinHasseMinorMatrixPadic_eq_and_isUnit (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    (((artinHasseMinorMatrixPadic p ℓ).det : ℤ_[p]) : ℚ_[p]) =
        (∏ k ∈ Finset.Icc 1 ℓ,
          ((k.factorial : ℚ_[p]) * (p : ℚ_[p]) ^ k) / ((p * k).factorial : ℚ_[p])) ∧
      IsUnit (artinHasseMinorMatrixPadic p ℓ).det := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, isUnit_det_artinHasseMinorMatrixPadic p ℓ⟩
  rw [coe_det_artinHasseMinorMatrixPadic, det_artinHasseMinorMatrix hp ℓ]
  push_cast; rfl

/-- Closed-form formula and `p`-adic unit theorem for `(artinHasseMinorMatrixPadic p ℓ).det` for
any `1 ≤ ℓ`:
`((artinHasseMinorMatrixPadic p ℓ).det : ℚ_[p]) = ∏_{k=1}^ℓ (k! * p ^ k) / (p * k)!` and
`IsUnit (artinHasseMinorMatrixPadic p ℓ).det`. -/
theorem det_artinHasseMinorMatrixPadic_eq_and_isUnit_of_one_le (p : ℕ) [Fact p.Prime] {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (((artinHasseMinorMatrixPadic p ℓ).det : ℤ_[p]) : ℚ_[p]) =
        (∏ k ∈ Finset.Icc 1 ℓ,
          ((k.factorial : ℚ_[p]) * (p : ℚ_[p]) ^ k) / ((p * k).factorial : ℚ_[p])) ∧
      IsUnit (artinHasseMinorMatrixPadic p ℓ).det := by
  have hp : p.Prime := Fact.out
  refine ⟨?_, isUnit_det_artinHasseMinorMatrixPadic p ℓ⟩
  rw [coe_det_artinHasseMinorMatrixPadic, det_artinHasseMinorMatrix_of_one_le hp hℓ]
  push_cast; rfl

/-- Every `(ℓ + 1) × (ℓ + 1)` leading principal minor of the transpose of the Cartier-twisted
Artin–Hasse operator matrix `artinHassePhiMatrix p (ℓ + 1)` is a unit in `ℤ_[p]`. -/
theorem isUnit_det_transpose_artinHassePhiMatrix_succ (p : ℕ) [Fact p.Prime] (ℓ : ℕ) :
    IsUnit (artinHassePhiMatrix p (ℓ + 1)).transpose.det := by
  rw [det_transpose_artinHassePhiMatrix_succ_eq]
  exact isUnit_det_artinHasseMinorMatrixPadic p ℓ

/-! ### 2. Concrete intended-domain benchmarks (`p = 3, ℓ = 2` and `p = 2, ℓ = 3`) -/

/-- At `p = 3, ℓ = 2`, the `2 × 2` Artin–Hasse determinant `det (u_{3 i - j})_{1 ≤ i, j ≤ 2}`
equals `1 / 80`. -/
theorem det_artinHasseMinorMatrix_three_two : (artinHasseMinorMatrix 3 2).det = 1 / 80 := by
  rw [det_artinHasseMinorMatrix Nat.prime_three 2]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_pair (by decide)]
  norm_num [Nat.factorial]

/-- At `p = 3, ℓ = 2`, `(artinHasseMinorMatrixPadic 3 2).det` is a `3`-adic unit in `ℤ_[3]`. -/
theorem isUnit_det_artinHasseMinorMatrixPadic_three_two :
    IsUnit (artinHasseMinorMatrixPadic 3 2).det :=
  isUnit_det_artinHasseMinorMatrixPadic 3 2

/-- At `p = 2, ℓ = 3`, entry `(0, 2)` of `artinHasseMinorMatrix 2 3` has negative index
`2 * 1 - 3 = -1` and vanishes. -/
theorem artinHasseMinorMatrix_two_three_zero_two : artinHasseMinorMatrix 2 3 0 2 = 0 := by
  rw [artinHasseMinorMatrix_apply]
  exact artinHasseUInt_of_neg (by norm_num)

/-- At `p = 2, ℓ = 3`, the `3 × 3` Artin–Hasse determinant `det (u_{2 i - j})_{1 ≤ i, j ≤ 3}`
equals `1 / 45`. -/
theorem det_artinHasseMinorMatrix_two_three : (artinHasseMinorMatrix 2 3).det = 1 / 45 := by
  rw [det_artinHasseMinorMatrix Nat.prime_two 3]
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc]
  simp [Nat.factorial]
  norm_num

/-- At `p = 2, ℓ = 3`, `(artinHasseMinorMatrixPadic 2 3).det` is a `2`-adic unit in `ℤ_[2]`. -/
theorem isUnit_det_artinHasseMinorMatrixPadic_two_three :
    IsUnit (artinHasseMinorMatrixPadic 2 3).det :=
  isUnit_det_artinHasseMinorMatrixPadic 2 3

end Papers.arxiv_2106_06084

end
