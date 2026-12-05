module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dion Gijswijt, "Excluding affine
   configurations over a finite field", arXiv:2112.12620, https://arxiv.org/abs/2112.12620, DOI:
   https://doi.org/10.19086/da.91186. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12620.BalancedSystems

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian Binomial Bounds, Affine Subspace Counting, and Supersaturation

This module formalizes the Gaussian binomial product representation and exponential bounds,
containment enumeration for linear and affine subspaces of `F^n`, and the subspace-sampling
supersaturation theorem for row-balanced homogeneous linear systems from Dion Gijswijt,
*Excluding affine configurations over a finite field* (`arXiv:2112.12620`).

## Main declarations

- `Papers.arxiv_2112_12620.qBinom_cast_eq_prod`,
  `Papers.arxiv_2112_12620.qBinom_cast_eq_ite_prod`,
  `Papers.arxiv_2112_12620.pow_le_qBinom`, `Papers.arxiv_2112_12620.qBinom_le_four_mul_pow`,
  `Papers.arxiv_2112_12620.qBinom_cast_bounds`, `Papers.arxiv_2112_12620.card_pow_le_qBinom`,
  `Papers.arxiv_2112_12620.qBinom_le_four_mul_card_pow`,
  `Papers.arxiv_2112_12620.qBinom_card_cast_bounds`: multiplicative product formulas and two-sided
  exponential bounds `q ^ (d * (n - d)) ≤ qBinom q n d ≤ 4 * q ^ (d * (n - d))`.
- `Papers.arxiv_2112_12620.card_subspaces_ge_finrank_eq`,
  `Papers.arxiv_2112_12620.IsAffineSubspaceDim`,
  `Papers.arxiv_2112_12620.image_add_left_submodule_eq_iff`,
  `Papers.arxiv_2112_12620.isAffineSubspaceDim_iff_exists_linearIndependent`,
  `Papers.arxiv_2112_12620.IsAffineSubspaceDim.card_eq`,
  `Papers.arxiv_2112_12620.card_isAffineSubspaceDim`,
  `Papers.arxiv_2112_12620.card_affineSubspaces_containing_eq_qBinom`,
  `Papers.arxiv_2112_12620.card_affineSubspaces_containing_tuple_le_qBinom`: linear and affine
  subspace parameterization and containment enumeration over finite fields.
- `Papers.arxiv_2112_12620.supersatThreshold`, `Papers.arxiv_2112_12620.supersatEps`,
  `Papers.arxiv_2112_12620.supersatConst`,
  `Papers.arxiv_2112_12620.card_solutionsRankGeFinset_ge_of_supersat`: quantitative
  supersaturation for solutions of affine rank at least `r` to a row-balanced linear system.

## Source correspondence

- Section 4, Gaussian binomial product display (lines 586–589) and Lemma 4.2
  (lines 606–628): `qBinom_cast_eq_prod`, `qBinom_cast_eq_ite_prod`,
  `pow_le_qBinom`, `qBinom_le_four_mul_pow`, `qBinom_cast_bounds`, `card_pow_le_qBinom`,
  `qBinom_le_four_mul_card_pow`, `qBinom_card_cast_bounds`.
- Section 4, Lemma 4.1 (lines 591–603) and Section 6 affine-subspace
  definition (line 1028): `card_subspaces_ge_finrank_eq`, `IsAffineSubspaceDim`,
  `image_add_left_submodule_eq_iff`, `isAffineSubspaceDim_iff_exists_linearIndependent`,
  `IsAffineSubspaceDim.card_eq`, `card_isAffineSubspaceDim`,
  `card_affineSubspaces_containing_eq_qBinom`, `card_affineSubspaces_containing_tuple_le_qBinom`.
- Section 4, Proposition 4.3 (lines 716–752): `supersatThreshold`,
  `supersatEps`, `supersatConst`, `supersatEps_pos`, `supersatConst_pos`,
  `supersatConst_card_pos`, `card_solutionsRankGeFinset_ge_of_supersat`,
  `supersat_zmod_two_four_var_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12620

open Function

/-! ### 1. Gaussian Binomial Product Formula and Exponential Bounds -/

private lemma two_le_card_field (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma pow_sub_one_pos_of_two_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (0 : ℝ) < (q : ℝ) ^ k - 1 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hpow : (2 : ℝ) ≤ (q : ℝ) ^ k :=
    (pow_one (2 : ℝ)).symm.le.trans <|
      (pow_le_pow_right₀ (by norm_num) hk).trans (pow_le_pow_left₀ (by norm_num) hq2 k)
  linarith

private lemma qBinom_cast_eq_div_prod_asc {q n d : ℕ} (hq : 2 ≤ q) :
    (qBinom q n d : ℝ) =
      (∏ i ∈ Finset.range d, ((q : ℝ) ^ (n - i) - 1)) /
        (∏ j ∈ Finset.range d, ((q : ℝ) ^ (j + 1) - 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := qBinom_mul_pow_sub_one_ring (q : ℝ) n d
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ (d + 1) - 1 :=
      pow_sub_one_pos_of_two_le hq (Nat.succ_pos d)
    have hprod_ne : (∏ j ∈ Finset.range d, ((q : ℝ) ^ (j + 1) - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (pow_sub_one_pos_of_two_le hq (Nat.succ_pos j)).ne'
    have hih := (eq_div_iff hprod_ne).mp ih
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      eq_div_iff (mul_ne_zero hprod_ne hden_pos.ne')]
    calc qBinom (q : ℝ) n (d + 1) *
          ((∏ j ∈ Finset.range d, ((q : ℝ) ^ (j + 1) - 1)) * ((q : ℝ) ^ (d + 1) - 1))
        = (qBinom (q : ℝ) n (d + 1) * ((q : ℝ) ^ (d + 1) - 1)) *
            ∏ j ∈ Finset.range d, ((q : ℝ) ^ (j + 1) - 1) := by ring
      _ = (qBinom (q : ℝ) n d * ∏ j ∈ Finset.range d, ((q : ℝ) ^ (j + 1) - 1)) *
            ((q : ℝ) ^ (n - d) - 1) := by rw [hstep]; ring
      _ = (∏ i ∈ Finset.range d, ((q : ℝ) ^ (n - i) - 1)) * ((q : ℝ) ^ (n - d) - 1) := by
          rw [hih]

private lemma prod_range_sub_reflect {α : Type*} [CommMonoid α] (f : ℕ → α) (d : ℕ) :
    (∏ i ∈ Finset.range d, f (d - i)) = ∏ j ∈ Finset.range d, f (j + 1) := by
  have h : (∏ i ∈ Finset.range d, f (d - i)) = ∏ i ∈ Finset.range d, f ((d - 1 - i) + 1) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [show d - 1 - i + 1 = d - i by omega]
  exact h.trans (Finset.prod_range_reflect (fun j ↦ f (j + 1)) d)

/-- Multiplicative product representation of the Gaussian binomial coefficient over `ℝ` for
`2 ≤ q`: `(qBinom q n d : ℝ) = ∏ i ∈ Finset.range d, (q^(n - i) - 1) / (q^(d - i) - 1)`. -/
theorem qBinom_cast_eq_prod {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    (qBinom q n d : ℝ) =
      ∏ i ∈ Finset.range d, (((q : ℝ) ^ (n - i) - 1) / ((q : ℝ) ^ (d - i) - 1)) := by
  rw [qBinom_cast_eq_div_prod_asc hq,
    ← prod_range_sub_reflect (fun k ↦ (q : ℝ) ^ k - 1) d, ← Finset.prod_div_distrib]

/-- Piecewise multiplicative product representation of the Gaussian binomial coefficient over `ℝ`
for `2 ≤ q` and arbitrary `n, d : ℕ`. -/
theorem qBinom_cast_eq_ite_prod {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    (qBinom q n d : ℝ) =
      if d ≤ n then
        ∏ i ∈ Finset.range d, ((1 - (q : ℝ) ^ (n - i)) / (1 - (q : ℝ) ^ (d - i)))
      else 0 := by
  split_ifs with hdn
  · rw [qBinom_cast_eq_prod hq n d]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show (1 - (q : ℝ) ^ (n - i)) / (1 - (q : ℝ) ^ (d - i)) =
      (-((q : ℝ) ^ (n - i) - 1)) / (-((q : ℝ) ^ (d - i) - 1)) by ring_nf, neg_div_neg_eq]
  · exact qBinom_eq_zero_of_lt (q : ℝ) (Nat.lt_of_not_ge hdn)

private lemma exp_two_div_three_le_two : Real.exp (2 / 3 : ℝ) ≤ 2 := by
  have h1 : (14 / 15 : ℝ) ≤ Real.exp (-1 / 15 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 15 : ℝ)]
  have hpow : (14 / 15 : ℝ) ^ 10 ≤ Real.exp (-2 / 3 : ℝ) := by
    calc (14 / 15 : ℝ) ^ 10 ≤ (Real.exp (-1 / 15 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      _ = Real.exp (10 * (-1 / 15 : ℝ)) := (Real.exp_nat_mul (-1 / 15 : ℝ) 10).symm
      _ = Real.exp (-2 / 3 : ℝ) := by ring_nf
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-2 / 3 : ℝ) :=
    le_trans (by norm_num : (1 / 2 : ℝ) ≤ (14 / 15 : ℝ) ^ 10) hpow
  have hprod : Real.exp (-2 / 3 : ℝ) * Real.exp (2 / 3 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 2 * Real.exp (2 / 3 : ℝ))
  linarith

private lemma sum_half_pow_eq (m : ℕ) :
    (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma prod_one_add_inv_two_pow_sub_one_le_four (d : ℕ) :
    (∏ i ∈ Finset.range d, (1 + 1 / ((2 : ℝ) ^ (d - i) - 1))) ≤ 4 := by
  rw [prod_range_sub_reflect (fun k ↦ 1 + 1 / ((2 : ℝ) ^ k - 1)) d]
  cases d with
  | zero => norm_num
  | succ m =>
    rw [Finset.prod_range_succ', show (1 : ℝ) + 1 / ((2 : ℝ) ^ (0 + 1) - 1) = 2 by norm_num]
    have hterm : ∀ k ∈ Finset.range m,
        1 + 1 / ((2 : ℝ) ^ (k + 1 + 1) - 1) ≤ Real.exp ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) := by
      intro k _
      have hk_pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hden : 3 * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 2) - 1 := by
        rw [pow_add]; norm_num at *; linarith
      have hinv : 1 / ((2 : ℝ) ^ (k + 2) - 1) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k :=
        (one_div_le_one_div_of_le (by positivity) hden).trans_eq
          (by simp only [one_div, mul_inv_rev, inv_pow, mul_comm])
      linarith [Real.add_one_le_exp ((1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k)]
    have hprod_le :
        (∏ k ∈ Finset.range m, (1 + 1 / ((2 : ℝ) ^ (k + 1 + 1) - 1))) ≤
          Real.exp (∑ k ∈ Finset.range m, (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) hterm
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1 + 1) - 1 :=
        pow_sub_one_pos_of_two_le (le_refl 2) (Nat.succ_pos (k + 1))
      positivity
    have hsum_le : (∑ k ∈ Finset.range m, (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 2 / 3 := by
      rw [← Finset.mul_sum, sum_half_pow_eq m]
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith
    linarith [(Real.exp_le_exp.mpr hsum_le).trans exp_two_div_three_le_two]

private lemma pow_le_qBinom_cast_aux {q n d : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    (q : ℝ) ^ (d * (n - d)) ≤ (qBinom q n d : ℝ) := by
  rw [qBinom_cast_eq_prod hq n d,
    show (q : ℝ) ^ (d * (n - d)) = ∏ _i ∈ Finset.range d, (q : ℝ) ^ (n - d) by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [le_div_iff₀ (pow_sub_one_pos_of_two_le hq (by omega))]
  have hpow_eq : (q : ℝ) ^ (n - d) * (q : ℝ) ^ (d - i) = (q : ℝ) ^ (n - i) := by
    rw [← pow_add, show n - d + (d - i) = n - i by omega]
  have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) ^ (n - d) :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  linarith

private lemma qBinom_cast_le_four_mul_pow_aux {q n d : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    (qBinom q n d : ℝ) ≤ 4 * (q : ℝ) ^ (d * (n - d)) := by
  rw [qBinom_cast_eq_prod hq n d]
  have hfactor : ∀ i ∈ Finset.range d, ((q : ℝ) ^ (n - i) - 1) / ((q : ℝ) ^ (d - i) - 1) ≤
      (q : ℝ) ^ (n - d) * (1 + 1 / ((2 : ℝ) ^ (d - i) - 1)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hdi : 1 ≤ d - i := by omega
    have hden_q : (0 : ℝ) < (q : ℝ) ^ (d - i) - 1 := pow_sub_one_pos_of_two_le hq hdi
    have hinv_le := one_div_le_one_div_of_le (pow_sub_one_pos_of_two_le (le_refl 2) hdi)
      (sub_le_sub_right (pow_le_pow_left₀ (by norm_num) (Nat.ofNat_le_cast.mpr hq) _) 1)
    have h1 : ((q : ℝ) ^ (n - i) - 1) / ((q : ℝ) ^ (d - i) - 1) ≤
        (q : ℝ) ^ (n - d) * (1 + 1 / ((q : ℝ) ^ (d - i) - 1)) := by
      rw [div_le_iff₀ hden_q]
      have hmul : (q : ℝ) ^ (n - d) * (1 + 1 / ((q : ℝ) ^ (d - i) - 1)) *
          ((q : ℝ) ^ (d - i) - 1) = (q : ℝ) ^ (n - i) := by
        rw [show (q : ℝ) ^ (n - d) * (1 + 1 / ((q : ℝ) ^ (d - i) - 1)) * ((q : ℝ) ^ (d - i) - 1) =
          (q : ℝ) ^ (n - d) * (((q : ℝ) ^ (d - i) - 1) +
            (1 / ((q : ℝ) ^ (d - i) - 1)) * ((q : ℝ) ^ (d - i) - 1)) by ring,
          one_div_mul_cancel hden_q.ne', sub_add_cancel, ← pow_add,
          show n - d + (d - i) = n - i by omega]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hprod := Finset.prod_le_prod₀ (fun i hi ↦ div_nonneg
    (pow_sub_one_pos_of_two_le hq (by rw [Finset.mem_range] at hi; omega)).le
    (pow_sub_one_pos_of_two_le hq (by rw [Finset.mem_range] at hi; omega)).le) hfactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul,
    mul_comm (n - d) d] at hprod
  exact hprod.trans <| (mul_le_mul_of_nonneg_left
    (prod_one_add_inv_two_pow_sub_one_le_four d) (by positivity)).trans_eq (mul_comm _ _)

/-- Combined real two-sided bounds on the Gaussian binomial coefficient for `2 ≤ q` and `d ≤ n`:
`(q : ℝ) ^ (d * (n - d)) ≤ (qBinom q n d : ℝ) ≤ 4 * (q : ℝ) ^ (d * (n - d))`. -/
theorem qBinom_cast_bounds {q n d : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    (q : ℝ) ^ (d * (n - d)) ≤ (qBinom q n d : ℝ) ∧
      (qBinom q n d : ℝ) ≤ 4 * (q : ℝ) ^ (d * (n - d)) :=
  ⟨pow_le_qBinom_cast_aux hq hdn, qBinom_cast_le_four_mul_pow_aux hq hdn⟩

/-- Natural-number lower bound on the Gaussian binomial coefficient: for `2 ≤ q` and `d ≤ n`,
`q ^ (d * (n - d)) ≤ qBinom q n d`. -/
theorem pow_le_qBinom {q n d : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    q ^ (d * (n - d)) ≤ qBinom q n d := by
  have h := pow_le_qBinom_cast_aux hq hdn
  have hmap : ((qBinom q n d : ℕ) : ℝ) = qBinom (q : ℝ) n d :=
    (Nat.castRingHom ℝ).map_qBinom q n d
  rw [← hmap] at h; exact_mod_cast h

/-- Natural-number upper bound on the Gaussian binomial coefficient: for `2 ≤ q` and `d ≤ n`,
`qBinom q n d ≤ 4 * q ^ (d * (n - d))`. -/
theorem qBinom_le_four_mul_pow {q n d : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n) :
    qBinom q n d ≤ 4 * q ^ (d * (n - d)) := by
  have h := qBinom_cast_le_four_mul_pow_aux hq hdn
  have hmap : ((qBinom q n d : ℕ) : ℝ) = qBinom (q : ℝ) n d :=
    (Nat.castRingHom ℝ).map_qBinom q n d
  rw [← hmap] at h; exact_mod_cast h

/-- Finite-field specialization of `pow_le_qBinom`. -/
theorem card_pow_le_qBinom (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    Fintype.card F ^ (d * (n - d)) ≤ qBinom (Fintype.card F) n d :=
  pow_le_qBinom (two_le_card_field F) hdn

/-- Finite-field specialization of `qBinom_le_four_mul_pow`. -/
theorem qBinom_le_four_mul_card_pow (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    qBinom (Fintype.card F) n d ≤ 4 * Fintype.card F ^ (d * (n - d)) :=
  qBinom_le_four_mul_pow (two_le_card_field F) hdn

/-- Finite-field real two-sided bounds on `qBinom (Fintype.card F) n d` for `d ≤ n`. -/
theorem qBinom_card_cast_bounds (F : Type*) [Field F] [Fintype F] {n d : ℕ} (hdn : d ≤ n) :
    (Fintype.card F : ℝ) ^ (d * (n - d)) ≤ (qBinom (Fintype.card F) n d : ℝ) ∧
      (qBinom (Fintype.card F) n d : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ (d * (n - d)) :=
  qBinom_cast_bounds (two_le_card_field F) hdn

/-! ### 2. Subspace Containment Counting and Affine Subspaces -/

/-- Over a finite field `F`, the number of `d`-dimensional linear subspaces of `F^n` containing a
given `k`-dimensional subspace `U` (`k ≤ d`) equals `qBinom (Fintype.card F) (n - k) (d - k)`. -/
theorem card_subspaces_ge_finrank_eq {F : Type*} [Field F] [Fintype F] {k d n : ℕ}
    (hkd : k ≤ d) (U : Submodule F (Fin n → F)) (hU : Module.finrank F U = k)
    [DecidablePred fun W : Submodule F (Fin n → F) ↦ U ≤ W ∧ Module.finrank F W = d] :
    (Finset.univ.filter fun W : Submodule F (Fin n → F) ↦ U ≤ W ∧ Module.finrank F W = d).card =
      qBinom (Fintype.card F) (n - k) (d - k) := by
  classical
  rw [Finset.filter_congr_decidable, show (Finset.univ.filter fun W : Submodule F (Fin n → F) ↦
      U ≤ W ∧ Module.finrank F W = d) = Finset.univ.filter fun W : Submodule F (Fin n → F) ↦
      U ≤ W ∧ W ≤ ⊤ ∧ Module.finrank F W = Module.finrank F U + (d - k) by
    ext W; simp [hU, Nat.add_sub_of_le hkd],
    Submodule.card_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) (d - k), finrank_top,
    Module.finrank_fin_fun, hU]

/-- Two cosets `v₁ + W₁` and `v₂ + W₂` of submodules in an `F`-module `E` coincide as sets if and
only if their direction submodules are equal (`W₁ = W₂`) and `v₁ - v₂ ∈ W₁`. -/
theorem image_add_left_submodule_eq_iff {F E : Type*} [Ring F] [AddCommGroup E] [Module F E]
    {v₁ v₂ : E} {W₁ W₂ : Submodule F E} :
    (fun w ↦ v₁ + w) '' (W₁ : Set E) = (fun w ↦ v₂ + w) '' (W₂ : Set E) ↔
      W₁ = W₂ ∧ v₁ - v₂ ∈ W₁ := by
  constructor
  · intro h
    obtain ⟨u₂, hu₂, hu₂_eq⟩ : v₁ ∈ (fun w ↦ v₂ + w) '' (W₂ : Set E) :=
      h ▸ ⟨0, W₁.zero_mem, add_zero v₁⟩
    have hdiff_W₂ : v₁ - v₂ ∈ W₂ := (eq_sub_of_add_eq' hu₂_eq) ▸ hu₂
    obtain ⟨u₁, hu₁, hu₁_eq⟩ : v₂ ∈ (fun w ↦ v₁ + w) '' (W₁ : Set E) :=
      h.symm ▸ ⟨0, W₂.zero_mem, add_zero v₂⟩
    have hdiff_W₁ : v₁ - v₂ ∈ W₁ := by
      have : -u₁ = v₁ - v₂ := by
        rw [neg_eq_iff_eq_neg, neg_sub]
        exact eq_sub_of_add_eq' hu₁_eq
      exact this ▸ W₁.neg_mem hu₁
    refine ⟨le_antisymm (fun x hx ↦ ?_) (fun y hy ↦ ?_), hdiff_W₁⟩
    · obtain ⟨y, hy, hy_eq⟩ : v₁ + x ∈ (fun w ↦ v₂ + w) '' (W₂ : Set E) := h ▸ ⟨x, hx, rfl⟩
      have hxy : x = y - (v₁ - v₂) := (add_left_cancel (a := v₁)
        (by calc v₁ + (y - (v₁ - v₂)) = v₂ + y := by abel
              _ = v₁ + x := hy_eq)).symm
      exact hxy ▸ W₂.sub_mem hy hdiff_W₂
    · obtain ⟨x, hx, hx_eq⟩ : v₂ + y ∈ (fun w ↦ v₁ + w) '' (W₁ : Set E) := h.symm ▸ ⟨y, hy, rfl⟩
      have hyx : y = (v₁ - v₂) + x := (add_left_cancel (a := v₂)
        (by calc v₂ + ((v₁ - v₂) + x) = v₁ + x := by abel
              _ = v₂ + y := hx_eq)).symm
      exact hyx ▸ W₁.add_mem hdiff_W₁ hx
  · rintro ⟨rfl, hdiff⟩
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨(v₁ - v₂) + w, W₁.add_mem hdiff hw, by rw [← hwz]; abel⟩,
      fun ⟨w, hw, hwz⟩ ↦ ⟨w - (v₁ - v₂), W₁.sub_mem hw hdiff, by rw [← hwz]; abel⟩⟩

/-- A finite subset `V : Finset (Fin n → F)` is a `d`-dimensional affine subspace of `F^n` if its
underlying set is a translate `v₀ + W` of a `d`-dimensional linear subspace `W ≤ F^n`. -/
def IsAffineSubspaceDim {F : Type*} [Field F] {n : ℕ} (d : ℕ) (V : Finset (Fin n → F)) : Prop :=
  ∃ (v₀ : Fin n → F) (W : Submodule F (Fin n → F)),
    Module.finrank F W = d ∧ (V : Set (Fin n → F)) = (fun w ↦ v₀ + w) '' (W : Set (Fin n → F))

theorem isAffineSubspaceDim_def {F : Type*} [Field F] {n : ℕ} (d : ℕ) (V : Finset (Fin n → F)) :
    IsAffineSubspaceDim d V = ∃ (v₀ : Fin n → F) (W : Submodule F (Fin n → F)),
      Module.finrank F W = d ∧ (V : Set (Fin n → F)) = (fun w ↦ v₀ + w) '' (W : Set _) := rfl

@[simp, grind =]
theorem isAffineSubspaceDim_iff {F : Type*} [Field F] {n d : ℕ} {V : Finset (Fin n → F)} :
    IsAffineSubspaceDim d V ↔ ∃ (v₀ : Fin n → F) (W : Submodule F (Fin n → F)),
      Module.finrank F W = d ∧ (V : Set (Fin n → F)) = (fun w ↦ v₀ + w) '' (W : Set _) := Iff.rfl

/-- Equivalence between `IsAffineSubspaceDim d V` and parameterization of `V` by a base point
`b₀ : Fin n → F` plus `F`-linear combinations of `d` linearly independent vectors
`b : Fin d → (Fin n → F)`. -/
theorem isAffineSubspaceDim_iff_exists_linearIndependent {F : Type*} [Field F] {n d : ℕ}
    {V : Finset (Fin n → F)} :
    IsAffineSubspaceDim d V ↔
      ∃ (b₀ : Fin n → F) (b : Fin d → (Fin n → F)),
        LinearIndependent F b ∧
          ∀ x, x ∈ V ↔ ∃ α : Fin d → F, x = b₀ + ∑ i : Fin d, α i • b i := by
  constructor
  · rintro ⟨v₀, W, hdim, hset⟩
    let B : Module.Basis (Fin d) F W := Module.finBasisOfFinrankEq F W hdim
    let b : Fin d → (Fin n → F) := fun i ↦ (B i : Fin n → F)
    have hspan : Submodule.span F (Set.range b) = W := by
      have hmap : (Submodule.span F (Set.range B)).map W.subtype =
          Submodule.span F (Set.range b) := by
        rw [Submodule.map_span]; congr 1; ext x; simp [b]
      rw [← hmap, B.span_eq, Submodule.map_top, Submodule.range_subtype]
    refine ⟨v₀, b, B.linearIndependent.map' W.subtype W.ker_subtype, fun x ↦ ?_⟩
    rw [← Finset.mem_coe, hset]
    simp only [Set.mem_image, SetLike.mem_coe, ← hspan, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun ⟨_, ⟨α, hα⟩, hxw⟩ ↦ ⟨α, by rw [← hxw, ← hα]⟩,
      fun ⟨α, hxα⟩ ↦ ⟨∑ i : Fin d, α i • b i, ⟨α, rfl⟩, hxα.symm⟩⟩
  · rintro ⟨b₀, b, hb_li, hmem⟩
    let W : Submodule F (Fin n → F) := Submodule.span F (Set.range b)
    have hdim : Module.finrank F W = d := by
      simpa [W, Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hb_li).symm
    refine ⟨b₀, W, hdim, ?_⟩
    ext x
    simp only [SetLike.mem_coe, hmem, Set.mem_image, W, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨fun ⟨α, hx⟩ ↦ ⟨∑ i : Fin d, α i • b i, ⟨α, rfl⟩, hx.symm⟩,
      fun ⟨_, ⟨α, hα⟩, hxw⟩ ↦ ⟨α, by rw [← hxw, ← hα]⟩⟩

/-- Every `d`-dimensional affine subspace `V` of `F^n` over a finite field `F` has cardinality
`Fintype.card F ^ d`. -/
theorem IsAffineSubspaceDim.card_eq {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    {V : Finset (Fin n → F)} (hV : IsAffineSubspaceDim d V) :
    V.card = Fintype.card F ^ d := by
  classical
  obtain ⟨b₀, b, hb_li, hmem⟩ := isAffineSubspaceDim_iff_exists_linearIndependent.mp hV
  let φ : (Fin d → F) → (Fin n → F) := fun α ↦ b₀ + ∑ i : Fin d, α i • b i
  have hφ_inj : Injective φ := by
    intro α₁ α₂ h12
    have heq : ∑ i : Fin d, α₁ i • b i = ∑ i : Fin d, α₂ i • b i := add_left_cancel h12
    have hsum : ∑ i : Fin d, (α₁ i - α₂ i) • b i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, heq]
    ext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hb_li) _ hsum i)
  have hV_eq : V = Finset.univ.image φ := by ext x; simp [hmem, φ, eq_comm]
  rw [hV_eq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def cosetFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (v₀ : Fin n → F) (W : Submodule F (Fin n → F)) : Finset (Fin n → F) :=
  @Finset.filter (Fin n → F) (fun x ↦ x - v₀ ∈ W) (Classical.decPred _) Finset.univ

private lemma mem_cosetFinset_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {v₀ x : Fin n → F} {W : Submodule F (Fin n → F)} :
    x ∈ cosetFinset v₀ W ↔ x - v₀ ∈ W := by
  classical simp [cosetFinset]

private lemma coe_cosetFinset_eq_image {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (v₀ : Fin n → F) (W : Submodule F (Fin n → F)) :
    (cosetFinset v₀ W : Set (Fin n → F)) = (fun w ↦ v₀ + w) '' (W : Set (Fin n → F)) := by
  ext x
  simp only [SetLike.mem_coe, mem_cosetFinset_iff, Set.mem_image]
  exact ⟨fun hx ↦ ⟨x - v₀, hx, add_sub_cancel v₀ x⟩,
    fun ⟨w, hw, hwx⟩ ↦ by subst hwx; simpa using hw⟩

private lemma image_sub_image_add_submodule {F : Type*} [Field F] {n : ℕ}
    (s₀ : Fin n → F) (W : Submodule F (Fin n → F)) :
    (fun x ↦ x - s₀) '' ((fun w ↦ s₀ + w) '' (W : Set (Fin n → F))) =
      (W : Set (Fin n → F)) := by
  ext w
  simp only [Set.mem_image, SetLike.mem_coe]
  refine ⟨?_, fun hw ↦ ⟨s₀ + w, ⟨w, hw, rfl⟩, add_sub_cancel_left s₀ w⟩⟩
  rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  rwa [add_sub_cancel_left]

private lemma isAffineSubspaceDim_cosetFinset {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (v₀ : Fin n → F) {W : Submodule F (Fin n → F)} (hW : Module.finrank F W = d) :
    IsAffineSubspaceDim d (cosetFinset v₀ W) :=
  ⟨v₀, W, hW, coe_cosetFinset_eq_image v₀ W⟩

private lemma cosetFinset_eq_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {v₁ v₂ : Fin n → F} {W₁ W₂ : Submodule F (Fin n → F)} :
    cosetFinset v₁ W₁ = cosetFinset v₂ W₂ ↔ W₁ = W₂ ∧ v₁ - v₂ ∈ W₁ := by
  rw [← Finset.coe_inj, coe_cosetFinset_eq_image, coe_cosetFinset_eq_image,
    image_add_left_submodule_eq_iff]

private noncomputable def cosetsOfSubmodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (W : Submodule F (Fin n → F)) : Finset (Finset (Fin n → F)) := by
  classical exact Finset.univ.image (fun v₀ : Fin n → F ↦ cosetFinset v₀ W)

private lemma mem_cosetsOfSubmodule_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {W : Submodule F (Fin n → F)} {V : Finset (Fin n → F)} :
    V ∈ cosetsOfSubmodule W ↔ ∃ v₀ : Fin n → F, cosetFinset v₀ W = V := by
  classical simp [cosetsOfSubmodule]

private lemma pairwiseDisjoint_cosetsOfSubmodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (W : Submodule F (Fin n → F)) :
    (cosetsOfSubmodule W : Set (Finset (Fin n → F))).PairwiseDisjoint id := by
  intro V₁ hV₁ V₂ hV₂ hne
  obtain ⟨v₁, rfl⟩ := mem_cosetsOfSubmodule_iff.mp (Finset.mem_coe.mp hV₁)
  obtain ⟨v₂, rfl⟩ := mem_cosetsOfSubmodule_iff.mp (Finset.mem_coe.mp hV₂)
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| cosetFinset_eq_iff.mpr ⟨rfl, ?_⟩
  change x ∈ cosetFinset v₁ W at hx₁
  change x ∈ cosetFinset v₂ W at hx₂
  rw [mem_cosetFinset_iff] at hx₁ hx₂
  exact (show v₁ - v₂ = (x - v₂) - (x - v₁) by abel) ▸ W.sub_mem hx₂ hx₁

private lemma biUnion_cosetsOfSubmodule {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [DecidableEq (Fin n → F)] (W : Submodule F (Fin n → F)) :
    (cosetsOfSubmodule W).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, mem_cosetsOfSubmodule_iff]
  exact ⟨cosetFinset x W, ⟨x, rfl⟩, mem_cosetFinset_iff.mpr (by simp)⟩

private lemma card_cosetsOfSubmodule {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    {W : Submodule F (Fin n → F)} (hW : Module.finrank F W = d) :
    (cosetsOfSubmodule W).card = Fintype.card F ^ (n - d) := by
  classical
  have hd_le_n : d ≤ n := by simpa [hW, Module.finrank_fin_fun] using Submodule.finrank_le W
  have hpart : (Finset.univ : Finset (Fin n → F)).card = ∑ V ∈ cosetsOfSubmodule W, V.card := by
    rw [← biUnion_cosetsOfSubmodule W, Finset.card_biUnion (pairwiseDisjoint_cosetsOfSubmodule W)]
    rfl
  have hVcard : ∀ V ∈ cosetsOfSubmodule W, V.card = Fintype.card F ^ d := fun V hV ↦ by
    obtain ⟨v₀, rfl⟩ := mem_cosetsOfSubmodule_iff.mp hV
    exact (isAffineSubspaceDim_cosetFinset v₀ hW).card_eq
  rw [Finset.sum_congr rfl hVcard, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show Fintype.card F ^ n = Fintype.card F ^ (n - d) * Fintype.card F ^ d by
      rw [← pow_add, Nat.sub_add_cancel hd_le_n]] at hpart
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Fintype.card_pos) hpart.symm

private lemma card_filter_isAffineSubspaceDim_and {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (Q : Finset (Fin n → F) → Prop) [DecidablePred Q]
    [DecidablePred fun V : Finset (Fin n → F) ↦ IsAffineSubspaceDim d V ∧ Q V]
    [DecidablePred fun W : Submodule F (Fin n → F) ↦ Module.finrank F W = d] :
    (Finset.univ.filter fun V : Finset (Fin n → F) ↦ IsAffineSubspaceDim d V ∧ Q V).card =
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F (Fin n → F) ↦ Module.finrank F W = d),
        ((cosetsOfSubmodule W).filter Q).card := by
  classical
  rw [Finset.filter_congr_decidable]
  let subs := Finset.univ.filter fun W : Submodule F (Fin n → F) ↦ Module.finrank F W = d
  have hpart : (Finset.univ.filter fun V : Finset (Fin n → F) ↦ IsAffineSubspaceDim d V ∧ Q V) =
      subs.biUnion (fun W ↦ (cosetsOfSubmodule W).filter Q) := by
    ext V
    simp only [subs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_cosetsOfSubmodule_iff]
    constructor
    · rintro ⟨⟨v₀, W, hW, hset⟩, hQ⟩
      exact ⟨W, hW, ⟨v₀, Finset.coe_inj.mp ((coe_cosetFinset_eq_image v₀ W).trans hset.symm)⟩, hQ⟩
    · rintro ⟨W, hW, ⟨v₀, rfl⟩, hQ⟩
      exact ⟨isAffineSubspaceDim_cosetFinset v₀ hW, hQ⟩
  have hdisj : (subs : Set (Submodule F (Fin n → F))).PairwiseDisjoint
      (fun W ↦ (cosetsOfSubmodule W).filter Q) := fun W₁ _ W₂ _ hne ↦
    Finset.disjoint_left.mpr fun V hV₁ hV₂ ↦ hne <| by
      have h1 := Finset.mem_of_mem_filter V hV₁; have h2 := Finset.mem_of_mem_filter V hV₂
      obtain ⟨v₁, rfl⟩ := mem_cosetsOfSubmodule_iff.mp h1
      obtain ⟨v₂, heq⟩ := mem_cosetsOfSubmodule_iff.mp h2
      exact (cosetFinset_eq_iff.mp heq.symm).1
  rw [hpart, Finset.card_biUnion hdisj]

/-- Over a finite field `F`, the total number of `d`-dimensional affine subspaces of `F^n` equals
`Fintype.card F ^ (n - d) * qBinom (Fintype.card F) n d`. -/
theorem card_isAffineSubspaceDim {F : Type*} [Field F] [Fintype F] (n d : ℕ) :
    (@Finset.filter (Finset (Fin n → F)) (IsAffineSubspaceDim d)
      (Classical.decPred _) Finset.univ).card =
      Fintype.card F ^ (n - d) * qBinom (Fintype.card F) n d := by
  classical
  rw [Finset.filter_congr_decidable, show Finset.univ.filter (IsAffineSubspaceDim d (F := F)
    (n := n)) = Finset.univ.filter (fun V ↦ IsAffineSubspaceDim d V ∧ True) by simp,
    card_filter_isAffineSubspaceDim_and (fun _ ↦ True),
    Finset.sum_congr rfl (g := fun _ ↦ Fintype.card F ^ (n - d)) fun W hW ↦ by
      rw [Finset.filter_true_of_mem fun _ _ ↦ trivial]
      exact card_cosetsOfSubmodule (by simpa using hW),
    Finset.sum_const, smul_eq_mul, Submodule.card_finrank_eq (F := F) (V := Fin n → F) d,
    Module.finrank_fin_fun, mul_comm]

private lemma affineRank_eq_finrank_span_succ_of_zero_mem {F : Type*} [Field F] {n : ℕ}
    {C : Finset (Fin n → F)} (h0 : (0 : Fin n → F) ∈ C) :
    C.affineRank F = Module.finrank F (Submodule.span F (C : Set (Fin n → F))) + 1 := by
  rw [Finset.affineRank_def]
  let U : Submodule F (Fin n → F) := Submodule.span F (C : Set (Fin n → F))
  let H : Submodule F ((Fin n → F) × F) :=
    Submodule.span F ((fun v : Fin n → F ↦ (v, (1 : F))) '' (C : Set (Fin n → F)))
  let P : Submodule F ((Fin n → F) × F) := U.prod (⊤ : Submodule F F)
  have hHP : H = P := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨v, hv, hx⟩ ↦
      hx ▸ ⟨Submodule.subset_span hv, trivial⟩) ?_
    rintro ⟨u, c⟩ ⟨hu, -⟩
    have h01 : ((0 : Fin n → F), (1 : F)) ∈ H :=
      Submodule.subset_span ⟨0, Finset.mem_coe.mpr h0, rfl⟩
    have hmap : U.map (LinearMap.inl F (Fin n → F) F) ≤ H := by
      rw [Submodule.map_span]; refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, hv, rfl⟩; simpa using H.sub_mem (Submodule.subset_span ⟨v, hv, rfl⟩) h01
    exact (show (u, c) = (u, (0 : F)) + c • ((0 : Fin n → F), (1 : F)) by ext <;> simp) ▸
      H.add_mem (hmap ⟨u, hu, rfl⟩) (H.smul_mem c h01)
  let e : P ≃ₗ[F] U × F :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, x.1.2), invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2, trivial⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  change Module.finrank F H = Module.finrank F U + 1
  rw [hHP, e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Over a finite field `F`, for `1 ≤ r ≤ d + 1` and a subset `S₀ : Finset (Fin n → F)` of affine
rank `S₀.affineRank F = r`, the number of `d`-dimensional affine subspaces of `F^n` containing `S₀`
equals `qBinom (Fintype.card F) (n + 1 - r) (d + 1 - r)`. -/
theorem card_affineSubspaces_containing_eq_qBinom {F : Type*} [Field F] [Fintype F]
    {r d n : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d + 1) {S₀ : Finset (Fin n → F)}
    (hS₀ : S₀.affineRank F = r) :
    (@Finset.filter (Finset (Fin n → F)) (fun V ↦ IsAffineSubspaceDim d V ∧ S₀ ⊆ V)
      (Classical.decPred _) Finset.univ).card =
      qBinom (Fintype.card F) (n + 1 - r) (d + 1 - r) := by
  classical
  rw [Finset.filter_congr_decidable]
  obtain ⟨s₀, hs₀⟩ : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, Finset.affineRank_empty] at hS₀; omega
  let C : Finset (Fin n → F) := S₀.image (· + (-s₀))
  let U : Submodule F (Fin n → F) := Submodule.span F ((fun s ↦ s - s₀) '' (S₀ : Set _))
  have hU_dim : Module.finrank F U = r - 1 := by
    have h1 := affineRank_eq_finrank_span_succ_of_zero_mem
      (Finset.mem_image.mpr ⟨s₀, hs₀, add_neg_cancel s₀⟩ : (0 : Fin n → F) ∈ C)
    have hCU : Submodule.span F (C : Set (Fin n → F)) = U := by
      congr 1; ext x; simp [C, sub_eq_add_neg]
    rw [(Finset.affineRank_image_add_const S₀ (-s₀)).trans hS₀, hCU] at h1; omega
  let dirOf : Finset (Fin n → F) → Submodule F (Fin n → F) :=
    fun V ↦ Submodule.span F ((fun x ↦ x - s₀) '' (V : Set (Fin n → F)))
  have hV_canon : ∀ V, IsAffineSubspaceDim d V → s₀ ∈ V →
      Module.finrank F (dirOf V) = d ∧ cosetFinset s₀ (dirOf V) = V := by
    rintro V ⟨v₀, W, hW_dim, hV_set⟩ hs₀V
    obtain ⟨w₀, hw₀, hw₀_eq⟩ : s₀ ∈ (fun w ↦ v₀ + w) '' (W : Set (Fin n → F)) :=
      hV_set ▸ Finset.mem_coe.mpr hs₀V
    have hV_s₀ : (V : Set (Fin n → F)) = (fun w ↦ s₀ + w) '' (W : Set (Fin n → F)) := by
      rw [hV_set, eq_comm, image_add_left_submodule_eq_iff]
      exact ⟨rfl, (eq_sub_of_add_eq' hw₀_eq) ▸ hw₀⟩
    have hdir_eq : dirOf V = W := by
      simp only [dirOf, hV_s₀, image_sub_image_add_submodule, Submodule.span_eq]
    exact ⟨hdir_eq ▸ hW_dim,
      hdir_eq ▸ Finset.coe_inj.mp ((coe_cosetFinset_eq_image s₀ W).trans hV_s₀.symm)⟩
  have hbij :
      (Finset.univ.filter fun V : Finset (Fin n → F) ↦ IsAffineSubspaceDim d V ∧ S₀ ⊆ V).card =
        (Finset.univ.filter fun W : Submodule F (Fin n → F) ↦
          U ≤ W ∧ Module.finrank F W = d).card := by
    refine Finset.card_bij' (fun V _ ↦ dirOf V) (fun W _ ↦ cosetFinset s₀ W) ?_ ?_ ?_ ?_
    · intro V hV; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      exact ⟨Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hV.2)),
        (hV_canon V hV.1 (hV.2 hs₀)).1⟩
    · intro W hW; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
      exact ⟨isAffineSubspaceDim_cosetFinset s₀ hW.2, fun s hs ↦
        mem_cosetFinset_iff.mpr (hW.1 (Submodule.subset_span ⟨s, Finset.mem_coe.mpr hs, rfl⟩))⟩
    · intro V hV; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
      exact (hV_canon V hV.1 (hV.2 hs₀)).2
    · intro W _
      simp only [dirOf, coe_cosetFinset_eq_image, image_sub_image_add_submodule, Submodule.span_eq]
  rw [hbij, card_subspaces_ge_finrank_eq (by omega : r - 1 ≤ d) U hU_dim]
  congr 1 <;> omega

/-- Over a finite field `F`, if `1 ≤ r ≤ N + 1` and `x : Fin k → (Fin n → F)` satisfies
`r ≤ affineRankTuple x`, then at most `qBinom (Fintype.card F) (n + 1 - r) (N + 1 - r)`
`N`-dimensional affine subspaces of `F^n` contain all components of `x`. -/
theorem card_affineSubspaces_containing_tuple_le_qBinom {F : Type*} [Field F] [Fintype F]
    {r N n k : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N + 1) {x : Fin k → (Fin n → F)}
    (hx : r ≤ affineRankTuple x) :
    (@Finset.filter (Finset (Fin n → F)) (fun V ↦ IsAffineSubspaceDim N V ∧ ContainedInTuple V x)
      (Classical.decPred _) Finset.univ).card ≤
      qBinom (Fintype.card F) (n + 1 - r) (N + 1 - r) := by
  classical
  rw [Finset.filter_congr_decidable]
  let C : Finset (Fin n → F) := Finset.univ.image x
  have hnot_le : ¬ C.affineRank F ≤ r - 1 := by
    rw [← affineRankTuple_eq_affineRank_image]; omega
  rw [Finset.affineRank_le_iff_forall_not_affineIndependent] at hnot_le
  push Not at hnot_le
  obtain ⟨S₀, hS₀_sub, hS₀_card, hS₀_aff⟩ := hnot_le
  rw [Nat.sub_add_cancel hr] at hS₀_card
  have hS₀_arank : S₀.affineRank F = r := by
    have hli : LinearIndependent F (fun s : S₀ ↦ ((s : Fin n → F), (1 : F))) :=
      (linearIndependent_prod_one_iff_affineIndependent _).mpr hS₀_aff
    have hrange : Set.range (fun s : S₀ ↦ ((s : Fin n → F), (1 : F))) =
        (fun v : Fin n → F ↦ (v, (1 : F))) '' (S₀ : Set (Fin n → F)) := by ext p; simp
    have hfin : Module.finrank F
        (Submodule.span F (Set.range fun s : S₀ ↦ ((s : Fin n → F), (1 : F)))) = r := by
      simpa [Set.finrank, Fintype.card_coe, hS₀_card] using
        (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [Finset.affineRank_def, ← hrange, hfin]
  have hsub_filter :
      (Finset.univ.filter fun V : Finset (Fin n → F) ↦
        IsAffineSubspaceDim N V ∧ ContainedInTuple V x) ⊆
        Finset.univ.filter fun V : Finset (Fin n → F) ↦ IsAffineSubspaceDim N V ∧ S₀ ⊆ V := by
    intro V hV; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
    refine ⟨hV.1, hS₀_sub.trans fun v hv ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv; exact hV.2 j
  exact (Finset.card_le_card hsub_filter).trans_eq (by
    simpa [Finset.filter_congr_decidable] using
      card_affineSubspaces_containing_eq_qBinom hr hrN hS₀_arank)

/-! ### 3. Supersaturation by Subspace Sampling -/

/-- Dimension threshold `⌈max((δ / δ') n₀, (2 + δ) / (δ - δ'))⌉` for supersaturation. -/
noncomputable def supersatThreshold (n₀ : ℕ) (δ δ' : ℝ) : ℕ :=
  Nat.ceil (max ((δ / δ') * (n₀ : ℝ)) ((2 + δ) / (δ - δ')))

theorem supersatThreshold_def (n₀ : ℕ) (δ δ' : ℝ) :
    supersatThreshold n₀ δ δ' = Nat.ceil (max ((δ / δ') * (n₀ : ℝ)) ((2 + δ) / (δ - δ'))) := rfl

/-- Exponent loss parameter `ε = δ' · (r - 1 + 2 δ) / δ` in supersaturation. -/
noncomputable def supersatEps (r : ℕ) (δ δ' : ℝ) : ℝ := δ' * (((r : ℝ) - 1 + 2 * δ) / δ)

theorem supersatEps_def (r : ℕ) (δ δ' : ℝ) :
    supersatEps r δ δ' = δ' * (((r : ℝ) - 1 + 2 * δ) / δ) := rfl

/-- Strict positivity of `supersatEps r δ δ'` when `1 ≤ r`, `0 < δ`, and `0 < δ'`. -/
theorem supersatEps_pos {r : ℕ} {δ δ' : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (hδ' : 0 < δ') :
    0 < supersatEps r δ δ' := by
  rw [supersatEps_def]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  exact mul_pos hδ' (div_pos (by linarith) hδ)

/-- Leading constant `((q^2 - 2) / (4 q^2)) · q^{-(r - 1 + δ)(2 + δ) / δ}` in supersaturation. -/
noncomputable def supersatConst (q r : ℕ) (δ : ℝ) : ℝ :=
  (((q : ℝ) ^ 2 - 2) / (4 * (q : ℝ) ^ 2)) * (q : ℝ) ^ (-(((r : ℝ) - 1 + δ) * (2 + δ) / δ))

theorem supersatConst_def (q r : ℕ) (δ : ℝ) :
    supersatConst q r δ =
      (((q : ℝ) ^ 2 - 2) / (4 * (q : ℝ) ^ 2)) * (q : ℝ) ^ (-(((r : ℝ) - 1 + δ) * (2 + δ) / δ)) :=
  rfl

/-- Strict positivity of `supersatConst q r δ` for every `q ≥ 2`, `r : ℕ`, and `δ : ℝ`. -/
theorem supersatConst_pos {q : ℕ} (hq : 2 ≤ q) (r : ℕ) (δ : ℝ) : 0 < supersatConst q r δ := by
  rw [supersatConst_def]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hsq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  exact mul_pos (div_pos (by linarith) (by positivity)) (Real.rpow_pos_of_pos (by linarith) _)

/-- Strict positivity of `supersatConst (Fintype.card F) r δ` over any finite field `F`. -/
theorem supersatConst_card_pos (F : Type*) [Field F] [Fintype F] (r : ℕ) (δ : ℝ) :
    0 < supersatConst (Fintype.card F) r δ :=
  supersatConst_pos (two_le_card_field F) r δ

private lemma nonempty_solutionsRankGeFinset_of_subset_affineSubspace
    {F : Type*} [Field F] [Fintype F] {m k r N n : ℕ} {δ : ℝ} {A : Matrix (Fin m) (Fin k) F}
    (hbal : IsRowBalanced A)
    (hforceN : ∀ S' : Finset (Fin N → F),
      (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) ≤ (S'.card : ℝ) →
        (solutionsRankGeFinset A S' r).Nonempty)
    {V U : Finset (Fin n → F)} (hV : IsAffineSubspaceDim N V) (hUV : U ⊆ V)
    (hU : (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) ≤ (U.card : ℝ)) :
    (solutionsRankGeFinset A U r).Nonempty := by
  classical
  obtain ⟨b₀, b, hb_li, hmem⟩ := isAffineSubspaceDim_iff_exists_linearIndependent.mp hV
  let L : (Fin N → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun α ↦ ∑ i : Fin N, α i • b i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }
  have hL_inj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro α hα; ext i; exact (Fintype.linearIndependent_iff.mp hb_li) α hα i
  let φ : (Fin N → F) → (Fin n → F) := fun α ↦ L α + b₀
  have hφ_inj : Injective φ := fun _ _ h12 ↦ hL_inj (add_right_cancel h12)
  let U' : Finset (Fin N → F) := Finset.univ.filter fun α ↦ φ α ∈ U
  have hU'_img : U'.image φ = U := by
    ext v
    simp only [Finset.mem_image, U', Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨α, hα, hαv⟩ ↦ hαv ▸ hα, fun hv ↦ ?_⟩
    obtain ⟨α, hαv⟩ := (hmem v).mp (hUV hv)
    have hφα : φ α = v := by simp [φ, L, add_comm, ← hαv]
    exact ⟨α, hφα.symm ▸ hv, hφα⟩
  have hU'_card : U'.card = U.card := by
    rw [← hU'_img, Finset.card_image_of_injective _ hφ_inj]
  obtain ⟨y, hy⟩ := hforceN U' (hU'_card.symm ▸ hU)
  rw [mem_solutionsRankGeFinset_iff] at hy
  refine ⟨fun j ↦ φ (y j), mem_solutionsRankGeFinset_iff.mpr ⟨fun j ↦ by simpa [U'] using hy.1 j,
    (hy.2.1.comp_linearMap L).add_const hbal b₀, ?_⟩⟩
  change r ≤ affineRankTuple (fun j ↦ L (y j) + b₀)
  rw [affineRankTuple_add_const, affineRankTuple_comp_linearMap_of_injective y hL_inj]
  exact hy.2.2

private lemma card_solutionsRankGeFinset_rich_affineSubspace
    {F : Type*} [Field F] [Fintype F] {m k r N n : ℕ} [DecidableEq (Fin n → F)] {δ : ℝ}
    {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hk : 1 ≤ k)
    (hforceN : ∀ S' : Finset (Fin N → F),
      (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) ≤ (S'.card : ℝ) →
        (solutionsRankGeFinset A S' r).Nonempty)
    {V S : Finset (Fin n → F)} (hV : IsAffineSubspaceDim N V)
    (hrich : 2 * (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ)) :
    (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) ≤
      ((solutionsRankGeFinset A (V ∩ S) r).card : ℝ) := by
  classical
  let X : ℝ := (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ))
  have hK_lt : (Nat.ceil X : ℝ) < X + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _).le
  have hexists : ∀ t ≤ Nat.ceil X, ∃ Sols : Finset (Fin k → (Fin n → F)),
      Sols ⊆ solutionsRankGeFinset A (V ∩ S) r ∧ Sols.card = t := by
    intro t
    induction t with
    | zero => exact fun _ ↦ ⟨∅, Finset.empty_subset _, rfl⟩
    | succ t ih =>
      intro htK
      obtain ⟨Sols, hSols_sub, hSols_card⟩ := ih (Nat.le_of_succ_le htK)
      let i₀ : Fin k := ⟨0, by omega⟩
      let T : Finset (Fin n → F) := Sols.image (fun x ↦ x i₀)
      have hT_card : (T.card : ℝ) < X := by
        have h1 : (T.card : ℝ) ≤ (t : ℝ) :=
          Nat.cast_le.mpr (Finset.card_image_le.trans_eq hSols_card)
        have h2 : (t : ℝ) + 1 ≤ (Nat.ceil X : ℝ) := by exact_mod_cast htK
        linarith
      let U : Finset (Fin n → F) := (V ∩ S) \ T
      have hU_card : X ≤ (U.card : ℝ) := by
        have hcast : ((V ∩ S).card : ℝ) ≤ (U.card : ℝ) + (T.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card_sdiff_add_card : (V ∩ S).card ≤ U.card + T.card)
        linarith [show 2 * X < ((V ∩ S).card : ℝ) from hrich]
      obtain ⟨x, hx⟩ := nonempty_solutionsRankGeFinset_of_subset_affineSubspace hbal hforceN hV
        (Finset.sdiff_subset.trans Finset.inter_subset_left) hU_card
      have hx_VS : x ∈ solutionsRankGeFinset A (V ∩ S) r := by
        rw [mem_solutionsRankGeFinset_iff] at hx ⊢
        exact ⟨fun j ↦ Finset.sdiff_subset (hx.1 j), hx.2⟩
      have hx_notMem : x ∉ Sols := fun hxS ↦
        (Finset.mem_sdiff.mp ((mem_solutionsRankGeFinset_iff.mp hx).1 i₀)).2
          (Finset.mem_image_of_mem _ hxS)
      exact ⟨insert x Sols, Finset.insert_subset_iff.mpr ⟨hx_VS, hSols_sub⟩,
        (Finset.card_insert_of_notMem hx_notMem).trans (congr_arg (· + 1) hSols_card)⟩
  obtain ⟨Sols, hSols_sub, hSols_card⟩ := hexists (Nat.ceil X) le_rfl
  exact (Nat.le_ceil X).trans <| hSols_card ▸ Nat.cast_le.mpr (Finset.card_le_card hSols_sub)

private lemma card_rich_cosets_ge {F : Type*} [Field F] [Fintype F] {N n : ℕ}
    [DecidableEq (Fin n → F)] {δ δ' : ℝ} {W : Submodule F (Fin n → F)} (hW : Module.finrank F W = N)
    (hδN : (n : ℝ) * δ' + 2 ≤ δ * (N : ℝ)) {S : Finset (Fin n → F)}
    (hS : (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ)) :
    (((Fintype.card F : ℝ) ^ 2 - 2) / (Fintype.card F : ℝ) ^ 2) *
      (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) ≤
      (((@Finset.filter (Finset (Fin n → F))
        (fun V ↦ 2 * (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ))
        (Classical.decPred _) (cosetsOfSubmodule W)).card : ℕ) : ℝ) := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_card_field F)
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hNn : N ≤ n := by simpa [hW, Module.finrank_fin_fun] using Submodule.finrank_le W
  let P : Finset (Fin n → F) → Prop := fun V ↦ 2 * q ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ)
  rw [Finset.filter_congr_decidable (p := P)]
  let rich := (cosetsOfSubmodule W).filter P
  let poor := (cosetsOfSubmodule W).filter (fun V ↦ ¬ P V)
  have hS_part : S = (cosetsOfSubmodule W).biUnion (fun V ↦ V ∩ S) := by
    ext x; simp only [Finset.mem_biUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ (Finset.mem_inter.mp hx).2⟩
    obtain ⟨V, hV, hxV⟩ := Finset.mem_biUnion.mp
      ((biUnion_cosetsOfSubmodule W).symm ▸ Finset.mem_univ x)
    exact ⟨V, hV, Finset.mem_inter.mpr ⟨hxV, hx⟩⟩
  have hScard_eq : (S.card : ℝ) =
      (∑ V ∈ rich, ((V ∩ S).card : ℝ)) + ∑ V ∈ poor, ((V ∩ S).card : ℝ) := by
    have hnat : S.card = ∑ V ∈ cosetsOfSubmodule W, (V ∩ S).card := by
      conv_lhs => rw [hS_part]
      exact Finset.card_biUnion fun _ hV₁ _ hV₂ hne ↦
        ((pairwiseDisjoint_cosetsOfSubmodule W hV₁ hV₂ hne).mono_left
          Finset.inter_subset_left).mono_right Finset.inter_subset_left
    rw [hnat, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not (cosetsOfSubmodule W) P]
  have hrich_le : (∑ V ∈ rich, ((V ∩ S).card : ℝ)) ≤ (rich.card : ℝ) * q ^ (N : ℝ) := by
    refine (Finset.sum_le_sum fun V hV ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hV_mem := Finset.mem_of_mem_filter V hV
    obtain ⟨v₀, rfl⟩ := mem_cosetsOfSubmodule_iff.mp hV_mem
    rw [Real.rpow_natCast]
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr <|
      (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (isAffineSubspaceDim_cosetFinset v₀ hW).card_eq
  have hpoor_le : (∑ V ∈ poor, ((V ∩ S).card : ℝ)) ≤ 2 * q ^ ((n : ℝ) - δ * (N : ℝ)) := by
    have hpoor_card : (poor.card : ℝ) ≤ q ^ ((n : ℝ) - (N : ℝ)) := by
      have hcast : (poor.card : ℝ) ≤ q ^ (n - N) := by
        simpa [q] using (Nat.cast_le (α := ℝ)).mpr
          ((Finset.card_filter_le _ _).trans_eq (card_cosetsOfSubmodule hW))
      rwa [← Real.rpow_natCast, Nat.cast_sub hNn] at hcast
    calc (∑ V ∈ poor, ((V ∩ S).card : ℝ))
        ≤ ∑ _V ∈ poor, 2 * q ^ ((1 - δ) * (N : ℝ)) :=
          Finset.sum_le_sum fun _ hV ↦ le_of_not_gt (Finset.mem_filter.mp hV).2
      _ = (poor.card : ℝ) * (2 * q ^ ((1 - δ) * (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q ^ ((n : ℝ) - (N : ℝ)) * (2 * q ^ ((1 - δ) * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hpoor_card (by positivity)
      _ = 2 * q ^ ((n : ℝ) - δ * (N : ℝ)) := by
          rw [show q ^ ((n : ℝ) - (N : ℝ)) * (2 * q ^ ((1 - δ) * (N : ℝ))) =
            2 * (q ^ ((n : ℝ) - (N : ℝ)) * q ^ ((1 - δ) * (N : ℝ))) by ring,
            ← Real.rpow_add hq_pos]
          congr 2; ring
  have hexp_le : q ^ ((n : ℝ) - δ * (N : ℝ)) ≤ q ^ ((1 - δ') * (n : ℝ)) / q ^ 2 := by
    calc q ^ ((n : ℝ) - δ * (N : ℝ))
        ≤ q ^ ((1 - δ') * (n : ℝ) - 2) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = q ^ ((1 - δ') * (n : ℝ)) / q ^ 2 := by rw [Real.rpow_sub hq_pos _ 2]; norm_num
  have hrich_mul :
      ((q ^ 2 - 2) / q ^ 2) * q ^ ((1 - δ') * (n : ℝ)) ≤ (rich.card : ℝ) * q ^ (N : ℝ) := by
    have halg : q ^ ((1 - δ') * (n : ℝ)) - 2 * (q ^ ((1 - δ') * (n : ℝ)) / q ^ 2) =
        ((q ^ 2 - 2) / q ^ 2) * q ^ ((1 - δ') * (n : ℝ)) := by field_simp
    linarith [hS, hScard_eq, hrich_le, hpoor_le, hexp_le]
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hq_pos (N : ℝ))] at hrich_mul
  exact (by rw [mul_div_assoc, ← Real.rpow_sub hq_pos] : _ = _).le.trans hrich_mul

private lemma card_rich_affineSubspaces_ge {F : Type*} [Field F] [Fintype F] {N n : ℕ}
    [DecidableEq (Fin n → F)] {δ δ' : ℝ} (hNn : N ≤ n) (hδN : (n : ℝ) * δ' + 2 ≤ δ * (N : ℝ))
    {S : Finset (Fin n → F)} (hS : (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ)) :
    (((Fintype.card F : ℝ) ^ 2 - 2) / (Fintype.card F : ℝ) ^ 2) *
      (Fintype.card F : ℝ) ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
      (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) ≤
      (((@Finset.filter (Finset (Fin n → F))
        (fun V ↦ IsAffineSubspaceDim N V ∧
          2 * (Fintype.card F : ℝ) ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ))
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) := by
  classical
  let q_nat : ℕ := Fintype.card F
  let q : ℝ := (q_nat : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (two_le_card_field F)
  let P : Finset (Fin n → F) → Prop := fun V ↦ 2 * q ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ)
  rw [Finset.filter_congr_decidable]
  let subs := Finset.univ.filter fun W : Submodule F (Fin n → F) ↦ Module.finrank F W = N
  have hsum_ge :
      (subs.card : ℝ) * (((q ^ 2 - 2) / q ^ 2) * q ^ ((1 - δ') * (n : ℝ) - (N : ℝ))) ≤
        ((Finset.univ.filter fun V ↦ IsAffineSubspaceDim N V ∧ P V).card : ℝ) := by
    rw [card_filter_isAffineSubspaceDim_and (d := N) P, Nat.cast_sum]
    refine (by rw [Finset.sum_const, nsmul_eq_mul] : _ = _).trans_le <|
      Finset.sum_le_sum fun W hW ↦ ?_
    simpa [Finset.filter_congr_decidable] using
      card_rich_cosets_ge (by simpa [subs] using hW) hδN hS
  have hsubs_ge : q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) ≤ (subs.card : ℝ) := by
    have hcard : subs.card = qBinom q_nat n N := by
      simpa [subs, q_nat, Module.finrank_fin_fun] using
        Submodule.card_finrank_eq (F := F) (V := Fin n → F) N
    have hqb_nat : q_nat ^ (N * (n - N)) ≤ subs.card :=
      hcard ▸ pow_le_qBinom (two_le_card_field F) hNn
    have hqb : q ^ (N * (n - N)) ≤ (subs.card : ℝ) := by
      simpa [q] using (Nat.cast_le (α := ℝ)).mpr hqb_nat
    rwa [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hNn] at hqb
  have hnonneg : 0 ≤ ((q ^ 2 - 2) / q ^ 2) * q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) :=
    mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)
  exact (by ring : _ = q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
    (((q ^ 2 - 2) / q ^ 2) * q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)))).trans_le <|
    (mul_le_mul_of_nonneg_right hsubs_ge hnonneg).trans hsum_ge

/-- **Quantitative Supersaturation for Row-Balanced Systems**: let `A : Matrix (Fin m) (Fin k) F`
be a row-balanced matrix over a finite field `F` of cardinality `q = Fintype.card F`, let `1 ≤ r`,
and let `δ ∈ (0, 1]`. Suppose that for all `n ≥ n₀`, every `S ⊆ F^n` with `|S| ≥ q^{(1 - δ) n}`
contains a solution to `A` of affine rank at least `r`. Then for every `δ' ∈ (0, δ)`, every
`n ≥ supersatThreshold n₀ δ δ'`, and every `S ⊆ F^n` with `|S| ≥ q^{(1 - δ') n}`, `S` contains at
least `supersatConst q r δ · q^{r n - supersatEps r δ δ' · n}` solutions to `A` of affine rank at
least `r`. -/
theorem card_solutionsRankGeFinset_ge_of_supersat {F : Type*} [Field F] [Fintype F]
    {m k r n₀ : ℕ} {A : Matrix (Fin m) (Fin k) F} (hbal : IsRowBalanced A) (hr : 1 ≤ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1)
    (hforce : ∀ n ≥ n₀, ∀ S : Finset (Fin n → F),
      (Fintype.card F : ℝ) ^ ((1 - δ) * (n : ℝ)) ≤ (S.card : ℝ) →
        (solutionsRankGeFinset A S r).Nonempty)
    {δ' : ℝ} (hδ' : δ' ∈ Set.Ioo 0 δ) {n : ℕ} (hn : supersatThreshold n₀ δ δ' ≤ n)
    {S : Finset (Fin n → F)}
    (hS : (Fintype.card F : ℝ) ^ ((1 - δ') * (n : ℝ)) ≤ (S.card : ℝ)) :
    supersatConst (Fintype.card F) r δ *
      (Fintype.card F : ℝ) ^ ((r : ℝ) * (n : ℝ) - supersatEps r δ δ' * (n : ℝ)) ≤
      ((solutionsRankGeFinset A S r).card : ℝ) := by
  classical
  let q_nat : ℕ := Fintype.card F
  let q : ℝ := (q_nat : ℝ)
  have hq_nat2 : 2 ≤ q_nat := two_le_card_field F
  have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq_nat2
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hδ_pos : 0 < δ := hδ.1
  have hδ'_pos : 0 < δ' := hδ'.1
  have hn_cast : max ((δ / δ') * (n₀ : ℝ)) ((2 + δ) / (δ - δ')) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  let N : ℕ := Nat.ceil (((n : ℝ) * δ' + 2) / δ)
  have hfrac_pos : 0 < ((n : ℝ) * δ' + 2) / δ := div_pos (by positivity) hδ_pos
  have hδN : (n : ℝ) * δ' + 2 ≤ δ * (N : ℝ) := by
    linarith [(div_le_iff₀ hδ_pos).mp (Nat.le_ceil (((n : ℝ) * δ' + 2) / δ))]
  have hNn₀ : n₀ ≤ N := by
    have h1 : (δ * (n₀ : ℝ)) / δ' ≤ (n : ℝ) := by
      linarith [(le_max_left _ _).trans hn_cast,
        show (δ / δ') * (n₀ : ℝ) = (δ * (n₀ : ℝ)) / δ' by ring]
    have h2 := (div_le_iff₀ hδ'_pos).mp h1
    exact Nat.cast_le.mp (le_of_mul_le_mul_left (by linarith : δ * (n₀ : ℝ) ≤ δ * (N : ℝ)) hδ_pos)
  have hNn : N ≤ n := by
    have h2 := (div_le_iff₀ (sub_pos.mpr hδ'.2)).mp ((le_max_right _ _).trans hn_cast)
    exact Nat.ceil_le.mpr ((div_le_iff₀ hδ_pos).mpr (by linarith))
  have huniv_card : q ^ ((1 - δ) * (N : ℝ)) ≤
      ((Finset.univ : Finset (Fin N → F)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, ← Real.rpow_natCast]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by nlinarith)
  obtain ⟨y₀, hy₀⟩ := hforce N hNn₀ Finset.univ huniv_card
  have hy₀_rank : r ≤ affineRankTuple y₀ := (mem_solutionsRankGeFinset_iff.mp hy₀).2.2
  have hk : 1 ≤ k := hr.trans (hy₀_rank.trans (affineRankTuple_le_card y₀))
  have hrN : r ≤ N + 1 := hy₀_rank.trans (affineRankTuple_le_dim_succ y₀)
  let richAll := Finset.univ.filter fun V : Finset (Fin n → F) ↦
    IsAffineSubspaceDim N V ∧ 2 * q ^ ((1 - δ) * (N : ℝ)) < ((V ∩ S).card : ℝ)
  have hrichAll_card : ((q ^ 2 - 2) / q ^ 2) * q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
      q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) ≤ (richAll.card : ℝ) := by
    simpa [richAll, q, q_nat, Finset.filter_congr_decidable] using
      card_rich_affineSubspaces_ge hNn hδN hS
  let sols := solutionsRankGeFinset A S r
  have hlhs_ge : (richAll.card : ℝ) * q ^ ((1 - δ) * (N : ℝ)) ≤
      ((∑ V ∈ richAll, (sols.filter (ContainedInTuple V)).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine (by rw [Finset.sum_const, nsmul_eq_mul] : _ = _).trans_le <|
      Finset.sum_le_sum fun V hV ↦ ?_
    simp only [richAll, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    have hsols_eq : sols.filter (ContainedInTuple V) = solutionsRankGeFinset A (V ∩ S) r := by
      ext x
      simp only [sols, Finset.mem_filter, mem_solutionsRankGeFinset_iff, containedInTuple_iff,
        Finset.mem_inter]
      exact ⟨fun ⟨⟨hxS, hsol, hrk⟩, hxV⟩ ↦ ⟨fun j ↦ ⟨hxV j, hxS j⟩, hsol, hrk⟩,
        fun ⟨hxVS, hsol, hrk⟩ ↦ ⟨⟨fun j ↦ (hxVS j).2, hsol, hrk⟩, fun j ↦ (hxVS j).1⟩⟩
    rw [hsols_eq]
    exact card_solutionsRankGeFinset_rich_affineSubspace hbal hk (hforce N hNn₀) hV.1 hV.2
  have hrhs_le : ((∑ x ∈ sols, (richAll.filter (fun V ↦ ContainedInTuple V x)).card : ℕ) : ℝ) ≤
      (sols.card : ℝ) * (4 * q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ)))) := by
    rw [Nat.cast_sum]
    have hqb_le : ((qBinom q_nat (n + 1 - r) (N + 1 - r) : ℕ) : ℝ) ≤
        4 * q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ))) := by
      have h1_nat := qBinom_le_four_mul_pow hq_nat2 (by omega : N + 1 - r ≤ n + 1 - r)
      rw [show n + 1 - r - (N + 1 - r) = n - N by omega] at h1_nat
      have h1 : ((qBinom q_nat (n + 1 - r) (N + 1 - r) : ℕ) : ℝ) ≤
          4 * q ^ ((N + 1 - r) * (n - N)) := by
        simpa [q] using (Nat.cast_le (α := ℝ)).mpr h1_nat
      rwa [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hrN, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub hNn] at h1
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsub_f : richAll.filter (fun V ↦ ContainedInTuple V x) ⊆
        Finset.univ.filter (fun V ↦ IsAffineSubspaceDim N V ∧ ContainedInTuple V x) := fun V hV ↦ by
      simp only [richAll, Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      exact ⟨hV.1.1, hV.2⟩
    have hle_qb : (richAll.filter (fun V ↦ ContainedInTuple V x)).card ≤
        qBinom q_nat (n + 1 - r) (N + 1 - r) :=
      (Finset.card_le_card hsub_f).trans (by
        simpa [Finset.filter_congr_decidable] using
          card_affineSubspaces_containing_tuple_le_qBinom hr hrN
            (mem_solutionsRankGeFinset_iff.mp hx).2.2)
    exact (Nat.cast_le.mpr hle_qb).trans hqb_le
  have hdouble : (∑ V ∈ richAll, (sols.filter (ContainedInTuple V)).card) =
      ∑ x ∈ sols, (richAll.filter (fun V ↦ ContainedInTuple V x)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hmid : (((q ^ 2 - 2) / q ^ 2) * q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
      q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) * q ^ ((1 - δ) * (N : ℝ))) /
      (4 * q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ)))) ≤ (sols.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hrichAll_card (by positivity)).trans <|
      hlhs_ge.trans (hdouble ▸ hrhs_le)
  have hpow_comb : (q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
      q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) * q ^ ((1 - δ) * (N : ℝ))) /
      q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ))) =
      q ^ (((r : ℝ) - δ') * (n : ℝ) - (N : ℝ) * ((r : ℝ) - 1 + δ)) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_sub hq_pos]; congr 1; ring
  have hmid' : ((q ^ 2 - 2) / (4 * q ^ 2)) *
      q ^ (((r : ℝ) - δ') * (n : ℝ) - (N : ℝ) * ((r : ℝ) - 1 + δ)) ≤ (sols.card : ℝ) := by
    rwa [show (((q ^ 2 - 2) / q ^ 2) * q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
        q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) * q ^ ((1 - δ) * (N : ℝ))) /
        (4 * q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ)))) =
      ((q ^ 2 - 2) / (4 * q ^ 2)) *
        ((q ^ ((N : ℝ) * ((n : ℝ) - (N : ℝ))) *
          q ^ ((1 - δ') * (n : ℝ) - (N : ℝ)) * q ^ ((1 - δ) * (N : ℝ))) /
          q ^ (((N : ℝ) + 1 - (r : ℝ)) * ((n : ℝ) - (N : ℝ)))) by ring, hpow_comb] at hmid
  have hN_le : (N : ℝ) ≤ (((n : ℝ) * δ' + 2) / δ) + 1 := (Nat.ceil_lt_add_one hfrac_pos.le).le
  have hr1δ_nonneg : 0 ≤ (r : ℝ) - 1 + δ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr; linarith
  have hexp_ge :
      -(((r : ℝ) - 1 + δ) * (2 + δ) / δ) + ((r : ℝ) * (n : ℝ) - supersatEps r δ δ' * (n : ℝ)) ≤
        ((r : ℝ) - δ') * (n : ℝ) - (N : ℝ) * ((r : ℝ) - 1 + δ) := by
    have hmul_N := mul_le_mul_of_nonneg_right hN_le hr1δ_nonneg
    have hident : ((r : ℝ) - δ') * (n : ℝ) - ((((n : ℝ) * δ' + 2) / δ) + 1) * ((r : ℝ) - 1 + δ) =
        -(((r : ℝ) - 1 + δ) * (2 + δ) / δ) +
          ((r : ℝ) * (n : ℝ) - supersatEps r δ δ' * (n : ℝ)) := by
      rw [supersatEps_def]; field_simp; ring
    linarith
  refine le_trans ?_ hmid'
  rw [supersatConst_def]
  change (((q ^ 2 - 2) / (4 * q ^ 2)) * q ^ (-(((r : ℝ) - 1 + δ) * (2 + δ) / δ))) *
      q ^ ((r : ℝ) * (n : ℝ) - supersatEps r δ δ' * (n : ℝ)) ≤ _
  rw [mul_assoc, ← Real.rpow_add hq_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp_ge)
    (div_nonneg (by nlinarith) (by positivity))

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity witness on the `1 × 4` row-balanced full-rank equation
`x₀ + x₁ + x₂ + x₃ = 0` over `ZMod 2`: every subset `S ⊆ (ZMod 2)^n` (`n ≥ 1`) with
`|S| ≥ 2^{(1 - 1/2) n}` has size at least `2` and hence contains a non-constant solution
`(u, u, v, v)` of affine rank `2`, so `card_solutionsRankGeFinset_ge_of_supersat` yields a
strictly positive quantitative lower bound on rank-`≥ 2` solutions. -/
theorem supersat_zmod_two_four_var_witness :
    let A : Matrix (Fin 1) (Fin 4) (ZMod 2) := Matrix.of (fun _ _ ↦ 1)
    let n : ℕ := supersatThreshold 1 (1 / 2) (1 / 4)
    IsRowBalanced A ∧ A.rank = 1 ∧
      0 < supersatConst (Fintype.card (ZMod 2)) 2 (1 / 2) *
        (Fintype.card (ZMod 2) : ℝ) ^
          ((2 : ℝ) * (n : ℝ) - supersatEps 2 (1 / 2) (1 / 4) * (n : ℝ)) ∧
      supersatConst (Fintype.card (ZMod 2)) 2 (1 / 2) *
        (Fintype.card (ZMod 2) : ℝ) ^
          ((2 : ℝ) * (n : ℝ) - supersatEps 2 (1 / 2) (1 / 4) * (n : ℝ)) ≤
        ((solutionsRankGeFinset A (Finset.univ : Finset (Fin n → ZMod 2)) 2).card : ℝ) := by
  classical
  dsimp only
  let A : Matrix (Fin 1) (Fin 4) (ZMod 2) := Matrix.of (fun _ _ ↦ 1)
  let n₁ : ℕ := supersatThreshold 1 (1 / 2) (1 / 4)
  have hbal : IsRowBalanced A := fun i ↦ by fin_cases i; decide
  have hrank : A.rank = 1 := by
    refine le_antisymm (by simpa using A.rank_le_height) ?_
    rw [Matrix.rank_eq_finrank_span_row]
    have hne : A 0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have h1 := Submodule.finrank_mono
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) :
        Submodule.span (ZMod 2) {A 0} ≤ Submodule.span (ZMod 2) (Set.range A))
    rwa [finrank_span_singleton hne] at h1
  have hforce : ∀ n ≥ 1, ∀ S : Finset (Fin n → ZMod 2),
      (Fintype.card (ZMod 2) : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (n : ℝ)) ≤ (S.card : ℝ) →
        (solutionsRankGeFinset A S 2).Nonempty := by
    intro n hn S hS
    rw [ZMod.card 2] at hS
    have hexp : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
    have hgt1 : (1 : ℝ) < (S.card : ℝ) := (Real.one_lt_rpow (by norm_num) (by norm_num)).trans_le
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hS)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by exact_mod_cast hgt1)
    let x : Fin 4 → (Fin n → ZMod 2) := fun j ↦ if j.1 < 2 then u else v
    refine ⟨x, mem_solutionsRankGeFinset_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩⟩
    · dsimp only [x]; split_ifs <;> assumption
    · fin_cases i; ext c
      simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.zero_apply, A, x, Matrix.of_apply,
        one_smul]
      have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
      simp [hchar]
    · obtain ⟨c, hc⟩ : ∃ c : Fin n, u c ≠ v c := by
        by_contra hall; push Not at hall; exact huv (funext hall)
      have himg_sub : ({u, v} : Finset (Fin n → ZMod 2)) ⊆ Finset.univ.image x := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
        · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩
      have harank_pair : ({u, v} : Finset (Fin n → ZMod 2)).affineRank (ZMod 2) = 2 := by
        simpa using Finset.affineRank_insert_of_linearMap_ne ({v} : Finset (Fin n → ZMod 2)) u
          (LinearMap.proj c) hc.symm (fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; rfl) rfl
      rw [affineRankTuple_eq_affineRank_image]
      exact (le_of_eq harank_pair.symm).trans (Finset.affineRank_mono himg_sub)
  have hpos : 0 < supersatConst (Fintype.card (ZMod 2)) 2 (1 / 2) *
      (Fintype.card (ZMod 2) : ℝ) ^
        ((2 : ℝ) * (n₁ : ℝ) - supersatEps 2 (1 / 2) (1 / 4) * (n₁ : ℝ)) :=
    mul_pos (supersatConst_card_pos (ZMod 2) 2 (1 / 2))
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have huniv : (Fintype.card (ZMod 2) : ℝ) ^ ((1 - (1 / 4 : ℝ)) * (n₁ : ℝ)) ≤
      ((Finset.univ : Finset (Fin n₁ → ZMod 2)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card 2, Nat.cast_pow, ← Real.rpow_natCast]
    have hn0 : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨hbal, hrank, hpos, card_solutionsRankGeFinset_ge_of_supersat hbal (by decide)
    ⟨by norm_num, by norm_num⟩ hforce ⟨by norm_num, by norm_num⟩ le_rfl huniv⟩

end Papers.arxiv_2112_12620
